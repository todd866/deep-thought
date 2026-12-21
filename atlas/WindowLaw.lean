import ParityBoundary
namespace DeepThought.WindowLaw
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.ThermalTape
open DeepThought.ReuseEntropy Finset
noncomputable section
variable {M : Type} [Fintype M] (r : Reader M) {n : ℕ} {L : M → Bool}
  (h : EndZero r (n+1) L)

def exchange := (r.step false).trans (r.step true).symm
def prep (L : M → Bool) (g : Bool → ℝ) (s : M) := 2 * g (L s) / Fintype.card M

include h
theorem opposite (s : M) : L (exchange r s) = !(L s) := by
  have f := ((criterion r n _ _).mp ((initial r _ _).mp h)).2
  rw [← f (exchange r s) true,← f s false]
  simp [exchange]

variable [Nonempty M]
theorem normalized (g : Bool → ℝ) (one : g false + g true = 1) :
    ∑ s, prep L g s = 1 := by
  have a := Equiv.sum_comp (exchange r) (fun s => g (L s))
  have b (s : M) : g (L (exchange r s)) + g (L s) = 1 := by
    rw [opposite r h]
    cases L s <;> simp [one,show g true + g false = 1 by linarith]
  have q : ∑ s, (g (L (exchange r s)) + g (L s)) = ∑ _ : M, (1 : ℝ) :=
    sum_congr rfl (fun s _ => b s)
  rw [sum_add_distrib,a,sum_const,card_univ,nsmul_eq_mul] at q
  unfold prep
  rw [← sum_div,← mul_sum,div_eq_one_iff_eq (by positivity)]
  linarith

omit [Nonempty M] in
theorem factor (g : Bool → ℝ) (e : Tape (n+1)) (y : M) :
    law r (n+1) false (prep L g) (e,y) =
      2 * g (parity e) / Fintype.card M / 2^(n+1) := by
  let T := encode r (n+1) false
  let z := T.symm (e,y)
  have a : run r (n+1) false (z.1,z.2) = (e,y) := T.apply_symm_apply _
  have b := h z.2 z.1
  rw [a] at b
  change (2 * g (L z.2) / Fintype.card M) / (Fintype.card (Tape (n+1)) : ℝ) = _
  rw [← b]
  simp [Tape]

omit [Nonempty M] in
theorem hidden (g : Bool → ℝ) (one : g false + g true = 1)
    (e : Tape (n+1)) (i : Fin (n+1)) (y : M) :
    law r (n+1) false (prep L g) (e,y) +
    law r (n+1) false (prep L g) (Function.update e i (!(e i)),y) =
    2 / Fintype.card M / 2^(n+1) := by
  rw [factor r h,factor r h,DeepThought.ThermalTape.flip,← add_div,← add_div,← mul_add]
  cases parity e <;> simp [one,show g true + g false = 1 by linarith]

theorem finalFair [DecidableEq M] (g : Bool → ℝ) (one : g false + g true = 1) (y : M) :
    marginal (law r (n+1) false (prep L g)) Prod.snd y = 1 / Fintype.card M := by
  let q := law r (n+1) false (prep L g)
  have c (s : M) : marginal q Prod.snd s = marginal q Prod.snd y := by
    unfold marginal q
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [sum_ite_eq',mem_univ,ite_true,factor r h]
  have t := mass q Prod.snd
  have z : ∑ x, q x = 1 := outputMass _ _ (normalized r h g one)
  rw [z] at t
  have a : (∑ s, marginal q Prod.snd s) = ∑ _ : M, marginal q Prod.snd y :=
    sum_congr rfl (fun s _ => c s)
  rw [a,sum_const,card_univ,nsmul_eq_mul] at t
  exact (eq_div_iff (by positivity : (Fintype.card M : ℝ) ≠ 0)).mpr (by rw [mul_comm]; exact t)
end
end DeepThought.WindowLaw
