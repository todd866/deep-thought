import SlipReslice
namespace DeepThought.SlipJunction
open SlipTransit SlipRotor SlipCascade
open scoped Classical
noncomputable section

def low (x : R) := neutral (height x)
def same (x y : R) := x = y ∨ x = y + 7

theorem same_low {x y : R} (h : same x y) : low x ↔ low y := by
  rcases h with a|a
  · rw [a]
  · rw [a]; unfold low neutral; fin_cases y <;> decide

theorem add_same {x y : R} (h : same x y) (a : R) : same (x+a) (y+a) := by
  unfold same at *
  rw [add_right_comm y a 7]
  rcases h with h|h <;> simp [h]

def onset (p : PathR) (n : ℕ) :=
  (∀ t, t < n → low (p t)) ∧ ¬low (p n)

theorem waiting (u : PathR) (a : R) (r : ℕ)
    (pre : ∀ t, t < r → t%2=r%2 → low (u t)) :
    ∀ t, t ≤ r → same (driven 0 r u a t) a := by
  let p := driven 0 r u a
  have e (t : ℕ) (ht : t ≤ r) : same (p t) a := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      have h := ih (by omega)
      change same (p t + jump 0 r u t) a
      by_cases b : t%2=r%2
      · have l : neutral (height (u t)) := pre t (by omega) b
        simp [jump,b,force,l]
        rcases h with h|h
        · exact Or.inr (by rw [h])
        · left; rw [h,add_assoc,show (7:R)+7=0 by decide,add_zero]
      · simpa [jump,b] using h
  exact e

theorem rise (u : PathR) (a : R) (ha : low a) (r : ℕ)
    (pre : ∀ t, t < r → t%2=r%2 → low (u t)) (pulse : ¬low (u r)) :
    let p := driven 0 r u a
    onset p (r+1) ∧ (∀ t, t ≤ r → same (p t) a) ∧ p (r+1+1) = p (r+1) := by
  let p := driven 0 r u a
  have e := waiting u a r pre
  refine ⟨⟨fun t ht => (same_low (e t (by omega))).mpr ha,?_⟩,e,?_⟩
  · have ne : ¬neutral (height (u r)) := pulse
    change ¬low (p r + jump 0 r u r)
    simpa [jump,force,ne,low] using (first_hit (p r) ((same_low (e r le_rfl)).mpr ha)).1
  · change p (r+1) + jump 0 r u (r+1) = p (r+1)
    simp [jump,show (r+1)%2 ≠ r%2 by omega]

variable (f : ℕ → ℕ) (u : PathR) (z : ℕ → R)
def run : ℕ → PathR
  | 0 => u
  | i+1 => driven 0 (i+f i) (run i) (z i)

def clean := ∀ i, low (z i)

theorem front (h : valid f) (hu : ¬low (u 0)) (hz : clean z) (i : ℕ) :
    let p := run f u z (i+1)
    let r := i+f i
    onset p (r+1) ∧ (∀ t, t ≤ r → same (p t) (z i)) ∧ p (r+1+1) = p (r+1) := by
  induction i with
  | zero =>
    simp only [run,h.1,Nat.zero_add]
    exact rise u _ (hz 0) 0 (by intros; omega) hu
  | succ i ih =>
    obtain ⟨⟨pre,hit⟩,_,hold⟩ := ih
    rw [run]
    apply rise _ _ (hz (i+1))
    · intro t ht he
      have := h.2 i
      exact pre t (by omega)
    · rcases h.2 i with a|a
      · rw [show i+1+f (i+1)=i+f i+1 by omega]; exact hit
      · rw [show i+1+f (i+1)=i+f i+1+1 by omega,hold]; exact hit
theorem update (i t : ℕ) :
    run f u z (i+1) (t+1) = run f u z (i+1) t + jump 0 (i+f i) (run f u z i) t := by
  rw [run,driven]

theorem initial (h : valid f) (hz : clean z) (i : ℕ) :
    ∀ t, t ≤ i+f i → same (run f u z (i+1) t) (z i) := by
  induction i with
  | zero =>
    rw [run]
    exact waiting _ _ _ (by rw [h.1]; intros; omega)
  | succ i ih =>
    rw [run]
    apply waiting
    intro t ht he
    have := h.2 i
    exact (same_low (ih t (by omega))).mpr (hz i)

theorem delayed_any (h : valid f) (hz : clean z) (i t : ℕ) :
    same (run f u z (i+1) (t+f i)) (run (fun _ => 0) u z (i+1) t) := by
  induction i generalizing t with
  | zero =>
    left
    simp [run,h.1]
  | succ i ih =>
    induction t with
    | zero =>
      rw [Nat.zero_add]
      exact initial f u z h hz (i+1) _ (by omega)
    | succ t prev =>
      rw [show t+1+f (i+1) = t+f (i+1)+1 by omega,update,update (fun _ => 0)]
      have eq : jump 0 (i+1+f (i+1)) (run f u z (i+1)) (t+f (i+1)) =
          jump 0 (i+1+0) (run (fun _ => 0) u z (i+1)) t := by
        by_cases on : t%2 = (i+1)%2
        · have a : (t+f (i+1))%2 = (i+1+f (i+1))%2 := by omega
          have hold : run f u z (i+1) (t+f (i+1)) = run f u z (i+1) (t+f i) := by
            rcases h.2 i with b|b
            · rw [b]
            · rw [b,← Nat.add_assoc,update]
              simp [jump,show (t+f i)%2 ≠ (i+f i)%2 by omega]
          have p := same_low (ih t)
          unfold low at p
          simp only [jump,Nat.add_zero,a,on,ite_true,hold,force,p]
          all_goals congr!
        · simp [jump,on,show (t+f (i+1))%2 ≠ (i+1+f (i+1))%2 by omega]
      rw [eq]
      exact add_same prev _

theorem delayed (h : valid f) (_hu : ¬low (u 0)) (hz : clean z) (i t : ℕ) :
    same (run f u z (i+1) (t+f i)) (run (fun _ => 0) u z (i+1) t) :=
  delayed_any f u z h hz i t

def output (i t : ℕ) := low (run f u z (i+1) t)

theorem junction (g : ℕ → ℕ) (hf : valid f) (hg : valid g) (hu : ¬low (u 0))
    (hz : clean z) (i : ℕ) :
    (∀ t, output f u z i t ↔ output g u z i t) ↔ f i = g i := by
  constructor
  · intro e
    obtain ⟨p,q⟩ := (front f u z hf hu hz i).1
    obtain ⟨r,s⟩ := (front g u z hg hu hz i).1
    apply le_antisymm
    · by_contra! h
      exact s ((e _).mp (p _ (by omega)))
    · by_contra! h
      exact q ((e _).mpr (r _ (by omega)))
  · intro eq t
    by_cases ht : t < f i
    · exact iff_of_true ((front f u z hf hu hz i).1.1 t (by omega))
        ((front g u z hg hu hz i).1.1 t (by omega))
    · have p := same_low (delayed_any f u z hf hz i (t-f i))
      have q := same_low (delayed g u z hg hu hz i (t-f i))
      rw [Nat.sub_add_cancel (by omega)] at p
      rw [← eq,Nat.sub_add_cancel (by omega)] at q
      exact p.trans q.symm
-- At a moving update, the preceding rotor is sampled at the same
-- synchronised phase up to half a turn, or it is still neutral.
theorem input_any (hf : valid f) (hz : clean z) (i t : ℕ)
    (on : t%2 = (i+1+f (i+1))%2) :
    low (run f u z (i+1) t) ↔
    (t < f (i+1) ∨ low (run (fun _ => 0) u z (i+1) (t-f (i+1)))) := by
  have e := hf.2 i
  by_cases a : t < f (i+1)
  · exact iff_of_true ((same_low (initial f u z hf hz i t (by omega))).mpr (hz i)) (Or.inl a)
  rw [or_iff_right a]
  have p := same_low (delayed_any f u z hf hz i (t-f i))
  rw [Nat.sub_add_cancel (by omega)] at p
  rw [p]
  rcases e with e|e
  · rw [e]
  · rw [show t-f i = (t-f (i+1))+1 by omega,update]
    simp [jump,show (t-f (i+1))%2 ≠ i%2 by omega]

theorem input (hf : valid f) (_hu : ¬low (u 0)) (hz : clean z) (i t : ℕ)
    (on : t%2 = (i+1+f (i+1))%2) :
    low (run f u z (i+1) t) ↔
    (t < f (i+1) ∨ low (run (fun _ => 0) u z (i+1) (t-f (i+1)))) :=
  input_any f u z hf hz i t on

theorem all_inputs (g : ℕ → ℕ) (hf : valid f) (hg : valid g)
    (hz : clean z) (i : ℕ) (eq : f i = g i) :
    run f u z (i+1) = run g u z (i+1) := by
  cases i with
  | zero => simp [run,eq]
  | succ i =>
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [update,update g,ih,eq]
      by_cases on : t%2 = (i+1+g (i+1))%2
      · have p := input_any f u z hf hz i t (by rw [eq]; exact on)
        rw [eq,← input_any g u z hg hz i t on] at p
        unfold low at p
        simp only [jump,on,ite_true,Nat.add_zero,force,p]
        all_goals congr!
      · simp [jump,on]

theorem full_phase (g : ℕ → ℕ) (hf : valid f) (hg : valid g) (hu : ¬low (u 0))
    (hz : clean z) (i : ℕ) :
    run f u z (i+1) = run g u z (i+1) ↔ f i = g i := by
  constructor
  · intro e
    exact (junction f u z g hf hg hu hz i).mp (fun t => by unfold output; rw [e])
  · intro eq
    exact all_inputs f u z g hf hg hz i eq

def grouped (g : ℕ → ℕ) (i : ℕ) := g ((i+2)/3)

theorem lawful (hf : valid f) : valid (grouped f) := by
  refine ⟨hf.1,?_⟩
  intro i
  unfold grouped
  by_cases e : (i+1+2)/3=(i+2)/3
  · exact Or.inl (congrArg f e)
  rw [show (i+1+2)/3=(i+2)/3+1 by omega]
  exact hf.2 _

def records (u : PathR) (z : ℕ → R) (m : ℕ) :=
  Set.range (fun g : {g // valid g} => run (grouped g.val) u z (3*m+1))

theorem record_count (hu : ¬low (u 0)) (hz : clean z) (m : ℕ) :
    (records u z m).ncard = m+1 := by
  let code := fun k : Fin (m+1) => run (grouped (fun i => min k.val i)) u z (3*m+1)
  have law (k : Fin (m+1)) : valid (fun i => min k.val i) := by
    refine ⟨by simp,?_⟩
    intro i
    dsimp; omega
  have div : (3*m+2)/3=m := by omega
  have inj : Function.Injective code := by
    intro a b e
    have p := (full_phase _ u z _ (lawful _ (law a)) (lawful _ (law b)) hu hz (3*m)).mp e
    simp only [grouped,div] at p
    omega
  have range_eq : records u z m = Set.range code := by
    ext x
    constructor
    · rintro ⟨⟨g,h⟩,rfl⟩
      let k : Fin (m+1) := ⟨g m,by have := bound g h m; omega⟩
      refine ⟨k,(full_phase _ u z _ (lawful _ (law k)) (lawful _ h) hu hz (3*m)).mpr ?_⟩
      simp [grouped,k,div,bound g h m]
    · rintro ⟨k,rfl⟩
      exact ⟨⟨_,law k⟩,rfl⟩
  rw [range_eq,Set.ncard_range_of_injective inj]
  simp
end
end DeepThought.SlipJunction
