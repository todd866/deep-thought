import SelectorHistory
namespace DeepThought.SelectorRing
open Finset DeepThought.SelectorHistory
noncomputable section
variable {t : ℕ} {X : Type} [Fintype X]
def law (P : X → ℝ) (f : X → Track t) (y : Track t) :=
  ∑ x, P x * ∏ i, (weight (f x i) (y i) : ℝ)

def mass (q : Bool → ℝ) (r : Track t) := ∏ i, q (r i)
def Matches (P : X → ℝ) (f : X → Track t) (q : Bool → ℝ) :=
  ∀ y, law P f y = law (mass q) id y

theorem extract (P : X → ℝ) (f : X → Track t) (r : Track t) :
    (∑ y, law P f y * ∏ i, (probe (r i) (y i) : ℝ)) =
      (∑ x, if f x = r then P x else 0) * 2^t := by
  unfold law
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_assoc,← prod_mul_distrib]
  rw [← mul_sum]
  have a := congrArg (fun i : ℤ => (i:ℝ)) (isolate (f x) r)
  push_cast at a
  rw [a]
  split <;> simp

variable (P : X → ℝ) (q : Bool → ℝ)
theorem recoverMass (f : X → Track t) (h : Matches P f q) (r : Track t) :
    (∑ x, if f x = r then P x else 0) = mass q r := by
  have a := extract P f r
  rw [show law P f = law (mass q) id from funext h] at a
  rw [extract] at a
  simpa using (mul_right_cancel₀ (by positivity : (2:ℝ)^t ≠ 0) a).symm

theorem onto (f : X → Track t) (h : Matches P f q) (pos : ∀ b, 0 < q b) :
    Function.Surjective f := by
  intro r
  by_contra! no
  have a := recoverMass P q f h r
  have u : 0 < mass q r := prod_pos fun i _ => pos _
  simp [no] at a
  exact u.ne a

theorem lower (f : X → Track t) (h : Matches P f q) (pos : ∀ b, 0 < q b) :
    2^t ≤ Fintype.card X := by
  simpa [Track] using Fintype.card_le_of_surjective f (onto P q f h pos)

theorem unique (f : X → Track t) (h : Matches P f q) (pos : ∀ b, 0 < q b)
    (size : Fintype.card X = 2^t) : Function.Bijective f ∧ ∀ x, P x = mass q (f x) := by
  have b := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto P q f h pos,by simp [Track,size]⟩
  refine ⟨b,fun x => ?_⟩
  have u := recoverMass P q f h (f x)
  rw [sum_eq_single x] at u
  · simpa using u
  · intro y _ ne
    exact ite_eq_right (fun e => ne (b.1 e))
  simp

variable (F : X → X) (read : X → Bool)
omit [Fintype X] in
theorem shiftProduct (x : X) :
    mass q (history (t := t+1) F read x) * q (read (F^[t+1] x)) =
      q (read x) * mass q (history (t := t+1) F read (F x)) := by
  unfold mass history
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc (fun j : Fin (t+1) => q (read (F^[j.val] (F x))))]
  simp only [Fin.val_zero,Function.iterate_zero_apply,Fin.val_succ,Fin.val_castSucc,
    Fin.val_last,Function.iterate_succ_apply,mul_assoc]

theorem periodicRead (pos : ∀ b, 0 < q b) (biased : q true ≠ q false)
    (inv : ∀ x, P (F x) = P x) (size : Fintype.card X = 2^(t+1))
    (h : Matches P (history (t := t+1) F read) q) (x : X) :
    read (F^[t+1] x) = read x := by
  obtain ⟨_,a⟩ := unique P q _ h pos size
  have e := shiftProduct (t := t) q F read x
  rw [← a,← a,inv,mul_comm (q (read x))] at e
  have px : 0 < P x := by rw [a]; exact prod_pos fun i _ => pos _
  have k := mul_left_cancel₀ px.ne' e
  cases u : read (F^[t+1] x) <;> cases v : read x <;> simp_all

theorem periodicState (pos : ∀ b, 0 < q b) (biased : q true ≠ q false)
    (inv : ∀ x, P (F x) = P x) (size : Fintype.card X = 2^(t+1))
    (h : Matches P (history (t := t+1) F read) q) (x : X) :
    F^[t+1] x = x := by
  apply (unique P q _ h pos size).1.1
  funext j
  unfold history
  rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  exact periodicRead P q F read pos biased inv size h _
open scoped Fin.CommRing
def turn (x : Track (t+1)) : Track (t+1) := fun i => x (finRotate (t+1) i)

theorem turnInv (x : Track (t+1)) : mass q (turn x) = mass q x :=
  Equiv.prod_comp (finRotate (t+1)) (fun i => q (x i))

theorem turnBij : Function.Bijective (turn (t := t)) := by
  let back := fun (x : Track (t+1)) i => x ((finRotate (t+1)).symm i)
  have l : Function.LeftInverse back turn := by intro x; funext i; simp [back,turn]
  have r : Function.RightInverse back turn := by intro x; funext i; simp [back,turn]
  exact ⟨l.injective,r.surjective⟩

theorem turnHistory :
    history (t := t+1) (turn (t := t)) (fun x => x 0) = id := by
  have step (x : Track (t+1)) (j : ℕ) (i : Fin (t+1)) :
      turn^[j] x i = x (i+(j : Fin (t+1))) := by
    induction j generalizing i with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',turn,ih,finRotate_apply,Nat.cast_succ]
      congr 1
      ac_rfl
  funext x i
  simp [history,step]

theorem normalized (h : q true + q false = 1) :
    ∑ x : Track t, mass q x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin t) b => q b)]
  simp [h]

theorem attain (t : ℕ) :
    Function.Bijective (turn (t := t)) ∧ (∀ x : Track (t+1), mass q (turn x) = mass q x) ∧
    Matches (mass q) (history (t := t+1) (turn (t := t)) (fun x => x 0)) q ∧
    Fintype.card (Track (t+1)) = 2^(t+1) := by
  rw [turnHistory]
  exact ⟨turnBij,turnInv q,fun _ => rfl,by simp [Track]⟩

theorem conjugate (pos : ∀ b, 0 < q b) (biased : q true ≠ q false)
    (inv : ∀ x, P (F x) = P x) (size : Fintype.card X = 2^(t+1))
    (h : Matches P (history (t := t+1) F read) q) :
    ∃ e : X ≃ Track (t+1), (∀ x, P x = mass q (e x)) ∧
      (∀ x, read x = e x 0) ∧ ∀ x, e (F x) = turn (e x) := by
  obtain ⟨b,a⟩ := unique P q _ h pos size
  refine ⟨Equiv.ofBijective _ b,a,fun x => rfl,fun x => ?_⟩
  change history (t := t+1) F read (F x) = turn (history F read x)
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [history,turn,finRotate_last,Fin.val_last,Fin.val_zero,Function.iterate_zero_apply]
    rw [← Function.iterate_succ_apply,periodicState P q F read pos biased inv size h]
  | cast j =>
    have e : (finRotate (t+1) j.castSucc).val = j.val + 1 := by
      rw [finRotate_apply,Fin.val_add_one]
      split <;> simp [Fin.ext_iff] at * <;> omega
    simp only [history,turn,e,Fin.val_castSucc,Function.iterate_succ_apply]
end
end DeepThought.SelectorRing
