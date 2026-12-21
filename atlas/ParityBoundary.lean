import ParitySize
namespace DeepThought.ParityBoundary
open DeepThought.TransitionErrors DeepThought.ThermalTape DeepThought.ParitySize
noncomputable section
variable {M : Type} (r : Reader M)

def score (f : M → Bool) (n : ℕ) (m : M) (x : Tape n) :=
  let z := run r n false (x,m)
  parity z.1 ^^ r.guess z.2 false ^^ f z.2

def next (f : M → Bool) (s : M) := r.guess s false ^^ f (r.step false s)
def chain : ℕ → M → Bool
  | 0 => fun s => r.guess s false
  | n+1 => next r (chain n)

def Fits (f L : M → Bool) (n : ℕ) := ∀ m x, score r f n m x = L m
def EndZero (n : ℕ) (L : M → Bool) := ∀ m (x : Tape n), parity (run r n false (x,m)).1 = L m

theorem initial (n : ℕ) (L : M → Bool) :
    EndZero r n L ↔ Fits r (chain r 0) L n := by
  simp [EndZero,Fits,score,chain]

theorem peel (f : M → Bool) (n : ℕ) (m : M) (x : Tape (n+1)) :
    score r f (n+1) m x =
      let z := run r n (x 0) (Fin.tail x,m)
      x 0 ^^ f (r.step (x 0) z.2) ^^ parity z.1 := by
  simp only [score,run,front,Bool.xor_false]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem last (f L : M → Bool) :
    Fits r f L 1 ↔ ∀ m a, (a ^^ f (r.step a m)) = L m := by
  have z (x : Tape 0) : parity x = false := by simp [parity]
  constructor
  · intro h m a
    simpa only [peel,run,Fin.cons_zero,z,Bool.xor_false] using
      h m (fun _ => a)
  · intro h m x
    simp only [peel,run,z,Bool.xor_false,h]

theorem switch (n : ℕ) (m : M) (x : Tape (n+1)) (a : Bool) :
    let z := run r (n+1) false (x,m)
    let w := run r (n+1) a (x,m)
    w.2 = z.2 ∧ (a ^^ parity w.1) =
      (parity z.1 ^^ r.guess z.2 false ^^ r.guess z.2 a) := by
  simp only [run,front,Bool.xor_false]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem peelTwo (n : ℕ) (f : M → Bool) (m : M) (x : Tape (n+2)) :
    let z := run r (n+1) false (Fin.tail x,m)
    score r f (n+2)  m x = ((parity z.1 ^^ r.guess z.2 false) ^^
      (r.guess z.2 (x 0) ^^ f (r.step (x 0) z.2))) := by
  obtain ⟨a,b⟩ := switch r n m (Fin.tail x) (x 0)
  rw [peel]
  dsimp only
  rw [a,Bool.xor_right_comm,b,Bool.xor_assoc (parity _ ^^ _)]

variable [Fintype M]
theorem reduce (n : ℕ) (f L : M → Bool) :
    Fits r f L (n+2) ↔ Fits r (next r f) L (n+1) ∧
      ∀ s a, (r.guess s a ^^ f (r.step a s)) = next r f s := by
  constructor
  · intro h
    have w (m : M) (x : Tape (n+1)) (a : Bool) :
        let z := run r (n+1) false (x,m)
        ((parity z.1 ^^ r.guess z.2 false) ^^ (r.guess z.2 a ^^ f (r.step a z.2))) = L m := by
      simpa only [peelTwo,Fin.cons_zero,Fin.tail_cons] using h m (Fin.cons a x)
    refine ⟨fun m x => w m x false,?_⟩
    intro s a
    obtain ⟨⟨x,m⟩,eq⟩ := (encode r (n+1) false).surjective (fun _ => false,s)
    change run r (n+1) false (x,m) = _ at eq
    have u := (w m x a).trans (w m x false).symm
    rw [eq,Bool.xor_comm,Bool.xor_comm _ (r.guess _ false ^^ _)] at u
    exact cancel _ _ _ u
  · rintro ⟨h,c⟩ m x
    rw [peelTwo]
    rw [c]
    exact h m (Fin.tail x)

theorem criterion (k : ℕ) (f L : M → Bool) :
    Fits r f L (k+1) ↔
    (∀ i < k, ∀ s a, (r.guess s a ^^ ((next r)^[i] f) (r.step a s)) =
      ((next r)^[i+1] f) s) ∧
    (∀ s a, (a ^^ ((next r)^[k] f) (r.step a s)) = L s) := by
  induction k generalizing f with
  | zero => simp [last]
  | succ k ih =>
    rw [reduce,ih]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      refine ⟨?_,v⟩
      intro i hi
      cases i with
      | zero => exact w
      | succ i => exact u i (by omega)
    · rintro ⟨u,v⟩
      exact ⟨⟨fun i hi => u (i+1) (by omega),v⟩,u 0 (by omega)⟩

theorem certify (k : ℕ) (v : ℕ → M → Bool) (L : M → Bool)
    (base : ∀ s, v 0 s = r.guess s false)
    (step : ∀ i < k, ∀ s a, (r.guess s a ^^ v i (r.step a s)) = v (i+1) s)
    (finish : ∀ s a, (a ^^ v k (r.step a s)) = L s) :
    EndZero r (k+1) L := by
  have eq (i : ℕ) (hi : i ≤ k) : (next r)^[i] (chain r 0) = v i := by
    induction i with
    | zero => exact (funext base).symm
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact funext fun s => step i hi s false
  rw [initial,criterion]
  constructor
  · intro i hi s a
    rw [eq i hi.le,eq (i+1) hi]
    exact step i hi s a
  · rw [eq k le_rfl]
    exact finish
end
end DeepThought.ParityBoundary
