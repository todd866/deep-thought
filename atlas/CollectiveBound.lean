import SharedFrame
import GridFrame
noncomputable section
namespace DeepThought.CollectiveBound
open GridFrame CurvatureTable NormalBudget PairDistance SimplexCost
abbrev R := Row ⊕ Fin 32
abbrev C := Col ⊕ Fin 32

def scale : ℝ := √(7/8)
theorem square : scale * scale = 7/8 := Real.mul_self_sqrt (by norm_num)

def padded : R → C → ℝ
  | .inl i, .inl k => W i k
  | .inr i, .inr k => if i = k then scale else 0
  | _, _ => 0

def weight : C → ℝ
  | .inl _ => 1
  | .inr _ => 7/8

theorem col (k l : C) :
    (∑ i, padded i k * padded i l) = if k = l then weight k else 0 := by
  rw [Fintype.sum_sum_type]
  cases k <;> cases l <;>
    simp [padded,weight,columns,ite_mul]
  split
  · rename_i h; simp [square,h]
  · rename_i h; simp [Ne.symm h]

theorem diag (i : R) : (∑ k, padded i k * padded i k) = 7/8 := by
  rw [Fintype.sum_sum_type]
  cases i <;> simp [padded,GridFrame.norm,ite_mul,square]

theorem off (i j : R) (e : i ≠ j) : |∑ k, padded i k * padded j k| ≤ 1/50 := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : i ≠ j := fun p => e (congrArg Sum.inl p)
      simpa only [padded,zero_mul,Finset.sum_const_zero,add_zero] using small i j h
    | inr j => norm_num [padded]
  | inr i =>
    cases j with
    | inl j => norm_num [padded]
    | inr j =>
      have h : j ≠ i := fun p => e (congrArg Sum.inr p.symm)
      norm_num [padded,ite_mul,Ne.symm h]

theorem nonexpanding {n d : ℕ} (w : Fin n → Vec d) (t : Fin d → ℝ)
    (le : ∀ k, t k ≤ 1)
    (orth : ∀ k l, (∑ i, w i k * w i l) = if k = l then t k else 0) :
    contractive w := by
  intro x y
  let z := fun k => x k-y k
  have m (i) : (dot (w i) x - dot (w i) y)^2 =
      ∑ k, ∑ l, w i k * w i l * (z k * z l) := by
    unfold dot z
    rw [← Finset.sum_sub_distrib,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [m]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,orth,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact (mul_le_mul_of_nonneg_right (le k) (mul_self_nonneg _)).trans_eq
    (by rw [one_mul,pow_two])

def er : Fin 1000 ≃ R := (Fintype.equivFinOfCardEq
  (show Fintype.card R = 1000 by norm_num [R,Row,LineBases.Point,LineBases.F,ZMod.card])).symm
def ec : Fin 879 ≃ C := (Fintype.equivFinOfCardEq
  (show Fintype.card C = 879 by norm_num [C,Col,LineBases.Point,LineBases.F,ZMod.card])).symm

theorem thousand {γ δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin 1000 → Vec 880) (b : Word 1000 → Vec 880)
      (g : Fin 1000 → Word 1000 → Vec 880),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ 1000*(2*γ-9/10*δ) := by
  let w := fun i k => padded (er i) (ec k)
  have h : contractive w := by
    apply nonexpanding w (fun k => weight (ec k))
    · intro k
      cases ec k <;> norm_num [weight]
    · intro k l
      rw [show (∑ i, w i k * w i l) = ∑ i, padded i (ec k) * padded i (ec l)
        from Equiv.sum_comp er (fun i => padded i (ec k) * padded i (ec l)), col]
      simp
  have eq (i j) : dot (w i) (w j) = ∑ k, padded (er i) k * padded (er j) k :=
    Equiv.sum_comp ec (fun k => padded (er i) k * padded (er j) k)
  have a (i) : dot (w i) (w i) = 7/8 := (eq i i).trans (diag _)
  have b (i j) (p : i ≠ j) : |dot (w i) (w j)| ≤ 1/50 := by
    rw [eq]
    exact off _ _ (er.injective.ne p)
  simpa only [Nat.cast_ofNat] using SharedFrame.build (by decide) w h a b lo hi

end DeepThought.CollectiveBound
