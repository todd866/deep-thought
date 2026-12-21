import SlipPalette
namespace DeepThought.SlipOpenLoop
open SlipTransit
noncomputable section

abbrev Sensor := ℕ → R → Bool
def stairs (k : Fin 7) : ℕ → R
  | 0 => 0
  | t+1 => stairs k t + if t<k.val then 1 else 7

theorem cycle : ∀ k : Fin 7, stairs k 6 + 1 = stairs (k+1) 6 + 7 := by
  decide +kernel

theorem miss (a : R) (c : R → Bool) :
    ∃ k, c (a+stairs k 6+1) = c (a+stairs k 6+7) := by
  by_contra! h
  let b (k : Fin 7) := c (a+stairs k 6+7)
  have flip (k : Fin 7) : b (k+1) = !(b k) := by
    have p := h k
    rw [add_assoc,cycle,← add_assoc] at p
    exact Bool.eq_not_of_ne p
  have w : b 0 = !(b 6) := flip 6
  rw [show b 6 = !(b 5) from flip 5, show b 5 = !(b 4) from flip 4,
    show b 4 = !(b 3) from flip 3, show b 3 = !(b 2) from flip 2,
    show b 2 = !(b 1) from flip 1, show b 1 = !(b 0) from flip 0] at w
  cases h0 : b 0 <;> simp [h0] at w

variable (C : Sensor) (a : R)
def pick (n : ℕ) (x : R) := Classical.choose (miss x (C (8*n+7)))
def start : ℕ → R
  | 0 => a
  | n+1 => start n + stairs (pick C n (start n)) 6 + 1 + 7

def segment (n t : ℕ) (b : Bool) : R :=
  let x := start C a n
  let k := pick C n x
  if t=7 then x+stairs k 6+(if b then 1 else 7) else x+stairs k t

def path (v : ℕ → Bool) (t : ℕ) := segment C a (t/8) (t%8) (v (t/8))
def legal (w : PathR) := ∀ t, w (t+1) = w t + 1 ∨ w (t+1) = w t + 7

theorem step (v : ℕ → Bool) : legal (path C a v) := by
  intro t
  by_cases last : t%8=7
  · simp only [path,show (t+1)/8=t/8+1 by omega,show (t+1)%8=0 by omega,
      last,segment,start,show ∀ k, stairs k 0 = 0 from fun _ => rfl,ite_true,show (0:ℕ)≠7 by decide,ite_false,add_zero]
    cases v (t/8)
    · exact Or.inl (add_right_comm _ _ _)
    · exact Or.inr rfl
  have q : (t+1)/8=t/8 := by omega
  have p : (t+1)%8=t%8+1 := by omega
  by_cases end6 : t%8=6
  · simp only [path,q,p,end6,segment]
    cases v (t/8) <;> simp
  simp only [path,q,p,segment,ite_eq_right last,ite_eq_right (show t%8+1≠7 by omega),stairs]
  split <;> simp [add_assoc]

theorem flat (v w : ℕ → Bool) (t : ℕ) :
    C t (path C a v t) = C t (path C a w t) := by
  by_cases e : t%8=7
  · have p := Classical.choose_spec (miss (start C a (t/8)) (C (8*(t/8)+7)))
    change C _ (_ + stairs (pick C (t/8) (start C a (t/8))) 6 + 1) =
      C _ (_ + stairs (pick C (t/8) (start C a (t/8))) 6 + 7) at p
    rw [show 8*(t/8)+7=t by omega] at p
    simp only [path,segment,e,ite_true]
    cases v (t/8) <;> cases w (t/8) <;> simp [p]
  simp only [path,segment,ite_eq_right e]

theorem hidden (v : ℕ → Bool) (n : ℕ) :
    path C a v (8*n+7) = path C a v (8*n+6)+1 ↔ v n = true := by
  simp only [path,show (8*n+7)/8=n by omega,show (8*n+6)/8=n by omega,
    show (8*n+7)%8=7 by omega,show (8*n+6)%8=6 by omega,segment]
  cases v n <;> simp [show (7:R)≠1 by decide]

theorem joins (v : ℕ → Bool) (n : ℕ) : path C a v (8*n) = start C a n := by
  simp [path,segment,stairs]

theorem continuum : Function.Injective (path C a) := by
  intro v w h
  funext n
  have p := hidden C a v n
  rw [h,hidden] at p
  cases e : v n <;> cases d : w n <;> simp_all

def source (w : PathR) (t : ℕ) : R :=
  if w (t/2+1) = w (t/2)+1 then 0 else 2

theorem realise (w : PathR) (h : legal w) (n : ℕ) :
    driven 0 0 (source w) (w 0) (2*n) = w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,(SlipStrobe.held _ _ _ (2*n+1)).2 (by omega),
      driven,ih]
    rcases h n with p|p
    · simp [jump,source,p,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
    · have ne : w (n+1) ≠ w n+1 := by rw [p]; exact fun e => (by decide : (7:R)≠1) (add_left_cancel e)
      rw [p]
      congr 1
      simp [jump,source,ne,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]

theorem physical (v : ℕ → Bool) (n : ℕ) :
    driven 0 0 (source (path C a v)) a (2*n) = path C a v n := by
  have p := realise _ (step C a v) n
  have b : path C a v 0 = a := joins C a v 0
  rw [b] at p
  exact p

def query (a x : R) : Bool := decide ((x-a).val%7%2=1)

theorem six (w : PathR) (h : legal w) (n : ℕ) (hn : n < 6) :
    query (w 0) (w n+1) ≠ query (w 0) (w n+7) := by
  have lemma1 : ∀ x : R, x.val%7 < 6 →
      (x+1).val%7 = x.val%7+1 ∧ (x+7).val%7 = x.val%7 := by decide +kernel
  have b : (w n-w 0).val%7 ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have l := ih (by omega)
      have p := lemma1 (w n-w 0) (by omega)
      rcases h n with e|e <;> rw [e,add_sub_right_comm] <;> omega
  have p := lemma1 (w n-w 0) (by omega)
  unfold query
  rw [add_sub_right_comm,add_sub_right_comm (w n) 7,p.1,p.2]
  simp only [ne_eq,decide_eq_decide]
  omega

-- Each edge joins two columns of equal size. A bijective readout on
-- every edge would force any one output to alternate around an odd cycle.
theorem odd_columns {α : Type} [Finite α] [Nonempty α]
    (F : Fin 7 → Bool × α → Bool × α)
    (seam : ∀ k z, F k (true,z) = F (k+1) (false,z)) :
    ∃ k x y, x ≠ y ∧ F k x = F k y := by
  by_contra! h
  have inj (k : Fin 7) : Function.Injective (F k) := by
    intro x y e
    by_contra b
    exact h k x y b e
  let out : Bool × α := (false,Classical.arbitrary α)
  let P (k : Fin 7) := ∃ z, F k (false,z) = out
  have flip (k : Fin 7) : P k ↔ ¬P (k+1) := by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩
      have q := inj k (hx.trans (hy.symm.trans (seam k y).symm))
      cases q
    intro no
    obtain ⟨⟨b,z⟩,e⟩ := (Finite.injective_iff_surjective.mp (inj k)) out
    cases b
    · exact ⟨z,e⟩
    · exact (no ⟨z,(seam k z).symm.trans e⟩).elim
  have same (k : Fin 7) : P k ↔ P (k+1+1) := by
    exact (flip k).trans ((not_congr (flip (k+1))).trans not_not)
  have e : P 0 ↔ P 6 := (same 0).trans ((same 2).trans (same 4))
  have r : P 6 ↔ ¬P 0 := flip 6
  tauto

abbrev Ensemble (ι : Type) := R × (ι → R)
abbrev Word (ι : Type) := Bool × (ι → Bool)
def inc (b : Bool) : R := if b then 1 else 7
variable {ι : Type}
def move (x : Ensemble ι) (b : Word ι) : Ensemble ι :=
  (x.1+inc b.1,fun i => x.2 i + inc (b.2 i))
def opposite (b : Word ι) : Word ι := (!b.1,fun i => !(b.2 i))
def stage (x : Ensemble ι) (k : Fin 7) : Ensemble ι :=
  (x.1 + stairs k 6,x.2)

theorem joint [Finite ι] (x : Ensemble ι) (sensor : Ensemble ι → Word ι) :
    ∃ k b d, b ≠ d ∧ sensor (move (stage x k) b) = sensor (move (stage x k) d) := by
  apply odd_columns (fun k b => sensor (move (stage x k) b))
  intro k z
  simp [move,stage,inc,add_assoc,cycle]

theorem different (x : Ensemble ι) : Function.Injective (move x) := by
  have h : Function.Injective inc := by
    intro a b
    cases a <;> cases b <;> simp [inc,show (1:R)≠7 by decide,show (7:R)≠1 by decide]
  intro b d e
  exact Prod.ext (h (add_left_cancel (congrArg Prod.fst e)))
    (funext fun i => h (add_left_cancel (congrFun (congrArg Prod.snd e) i)))

theorem rejoin (x : Ensemble ι) (b : Word ι) :
    move (move x b) (opposite b) = (x.1+8,fun i => x.2 i+8) := by
  have h (p : R) (q : Bool) : p + inc q + inc (!q) = p+8 := by
    rw [add_assoc]
    congr 1
    cases q <;> decide
  simp only [move,opposite,h]
end
end DeepThought.SlipOpenLoop
