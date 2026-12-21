import SelectorRing
namespace DeepThought.SelectorSpare
open Finset DeepThought.SelectorHistory DeepThought.SelectorRing
open scoped Fin.CommRing
noncomputable section
variable {t : ℕ}
abbrev State (t : ℕ) := Option (Track (t+1))
def zeroes : Track (t+1) := fun _ => false
def pulse : Track (t+1) := fun j => decide (j = 0)
def word (x : State t) := x.getD zeroes
def read (x : State t) := word x 0
def base : Equiv.Perm (State t) := (Equiv.ofBijective turn turnBij).optionCongr
def step : Equiv.Perm (State t) := (Equiv.swap none (some pulse)).trans base

theorem stepNone : step (t := t) none = some (turn pulse) := by
  simp only [step,Equiv.trans_apply,Equiv.swap_apply_left]
  rfl

theorem stepPulse : step (some (pulse (t := t))) = none := by
  simp only [step,Equiv.trans_apply,Equiv.swap_apply_right]
  rfl

theorem regular (w : Track (t+1)) (h : w ≠ pulse) : step (some w) = some (turn w) := by
  rw [step,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
  rfl

theorem slide (x : State t) (j : Fin t) : word (step x) j.castSucc = word x j.succ := by
  have e : finRotate (t+1) j.castSucc = j.succ := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add_one]
    split <;> simp [Fin.ext_iff] at * <;> omega
  cases x with
  | none => simp [stepNone,word,turn,e,pulse,zeroes]
  | some w =>
    by_cases a : w = pulse
    · subst w; simp [stepPulse,word,zeroes,pulse]
    simp [regular w a,word,turn,e]

theorem windowRead (x : State t) (j : Fin (t+1)) : read (step^[j.val] x) = word x j := by
  induction j using Fin.induction generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Fin.val_succ,Function.iterate_succ_apply,← Fin.val_castSucc j,ih,slide]

theorem firstWindow : history (t := t+1) step read = word (t := t) := by
  funext x j
  exact windowRead x j

theorem breaks : read (step^[t+1] (none : State t)) ≠ read (none : State t) := by
  rw [Function.iterate_succ_apply,stepNone]
  have a := windowRead (some (turn (pulse (t := t)))) (Fin.last t)
  rw [Fin.val_last] at a
  rw [a]
  simp [word,turn,pulse,read,zeroes]

theorem size : Fintype.card (State t) = 2^(t+1)+1 := by simp [State,Track]

variable (q : Bool → ℝ)
def value : State t → ℝ
  | none => mass q (pulse (t := t))
  | some w => mass q w - (if w = zeroes then mass q (pulse (t := t)) else 0)

theorem pulse_ne : pulse (t := t) ≠ zeroes := by
  intro e
  simpa [pulse,zeroes] using congrFun e 0

theorem invariant (x : State t) : value q (step x) = value q x := by
  have z (w : Track (t+1)) : turn w = zeroes ↔ w = zeroes := by
    have a : turn (zeroes (t := t)) = zeroes := rfl
    exact (turnBij.1.eq_iff' a)
  cases x with
  | none => simp [stepNone,value,turnInv,z,pulse_ne]
  | some w =>
    by_cases a : w = pulse
    · subst w; simp [stepPulse,value,pulse_ne]
    simp [regular w a,value,turnInv,z]

theorem positive (pos : ∀ b, 0 < q b) (lt : q true < q false) (x : State t) :
    0 < value q x := by
  have u (w : Track (t+1)) : 0 < mass q w := prod_pos fun _ _ => pos _
  cases x with
  | none => exact u _
  | some w =>
    by_cases a : w = zeroes
    · subst w
      simp only [value,sub_pos,mass]
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => q (zeroes (t := t) i))]
      simp [pulse,zeroes]
      exact mul_lt_mul_of_pos_right lt (pow_pos (pos false) t)
    simpa [value,a] using u w

theorem splitMass (g : Track (t+1) → ℝ) :
    ∑ x : State t, value q x * g (word x) = ∑ w, mass q w * g w := by
  rw [Fintype.sum_option]
  simp [value,word,sub_mul,ite_mul,sum_sub_distrib]

theorem normalizedValue (h : q true + q false = 1) :
    ∑ x : State t, value q x = 1 := by
  simpa [normalized q h] using splitMass q (fun _ : Track (t+1) => 1)

theorem indistinguishable :
    Matches (value q) (history (t := t+1) (step (t := t)) read) q := by
  rw [firstWindow]
  intro y
  exact splitMass q (fun w => ∏ i, (weight (w i) (y i) : ℝ))

theorem deviation (x : State t) :
    read (step^[t+1] x) ≠ read x ↔ x = none ∨ x = some pulse := by
  rw [Function.iterate_succ_apply]
  have a := windowRead (step x) (Fin.last t)
  rw [Fin.val_last] at a
  rw [a]
  cases x with
  | none => simp [stepNone,word,turn,pulse,read,zeroes]
  | some w =>
    by_cases u : w = pulse
    · subst w; simp [stepPulse,word,pulse,read,zeroes]
    simp [regular w u,word,turn,read,u]

theorem mismatch :
    (∑ x : State t, if read (step^[t+1] x) ≠ read x then value q x else 0) =
      2*q true * q false ^ t := by
  simp_rw [deviation]
  rw [Fintype.sum_option]
  have u : mass q (pulse (t := t)) = q true * q false ^ t := by
    unfold mass
    rw [Fin.prod_univ_succ]
    simp [pulse]
  simp [value,pulse_ne,u]
  ring

theorem equalSplit (pos : 0 < q false) (norm : q true + q false = 1) :
    value q (none : State t) = value q (some (zeroes (t := t))) ↔ q true = 1/3 := by
  have a : mass q (pulse (t := t)) = q true * q false ^ t := by
    unfold mass
    rw [Fin.prod_univ_succ]
    simp [pulse]
  have b : mass q (zeroes (t := t)) = q false * q false ^ t := by
    simp [mass,zeroes,pow_succ',Track]
  simp only [value,a,b,↓reduceIte,← sub_mul]
  rw [mul_left_inj' (pow_pos pos t).ne']
  constructor <;> intro h <;> linarith

/-- Count the windows with multiplicity, one per word plus one duplicate. -/
theorem duplicateConstant {X : Type} [Fintype X] (F : Equiv.Perm X) (out : X → Bool)
    (w : Track (t+1)) (cover : ∀ g : Track (t+1) → ℕ,
      ∑ x, g (history F out x) = (∑ r, g r) + g w) :
    ∀ j, w j = w 0 := by
  let g (j : Fin (t+1)) (r : Track (t+1)) : ℕ := if r j then 1 else 0
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have u := Equiv.sum_comp F (fun x => g i.castSucc (history F out x))
    have a : (∑ x, g i.succ (history F out x)) = ∑ x, g i.castSucc (history F out x) := by
      rw [← u]
      apply sum_congr rfl
      intro x _
      have e : history (t := t+1) F out x i.succ = history F out (F x) i.castSucc := by
        simp only [history,Fin.val_succ,Fin.val_castSucc,Function.iterate_succ_apply]
      exact congrArg (fun b : Bool => if b then (1:ℕ) else 0) e
    have b := Equiv.sum_comp (Equiv.ofBijective (turn (t := t)) turnBij) (g i.castSucc)
    have e : (finRotate (t+1) i.castSucc).val = i.val+1 := by
      rw [finRotate_apply,Fin.val_add_one]
      split <;> simp [Fin.ext_iff] at * <;> omega
    have k : finRotate (t+1) i.castSucc = i.succ := Fin.ext e
    change (∑ r, g i.castSucc (turn r)) = ∑ r, g i.castSucc r at b
    have c : (∑ r, g i.succ r) = ∑ r, g i.castSucc r := by simpa [g,turn,k] using b
    rw [cover,cover,c] at a
    have d := Nat.add_left_cancel a
    rw [← ih]
    unfold g at d
    cases h : w i.succ <;> cases l : w i.castSucc <;> simp [h,l] at d ⊢
end
end DeepThought.SelectorSpare
