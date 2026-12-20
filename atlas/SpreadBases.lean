import Mathlib
noncomputable section
namespace DeepThought.SpreadBases
variable {q m : ℕ}
abbrev Point (q m : ℕ) := Fin q → Fin m

def localRow (U : Fin m → Fin m → ℝ) (s a : Fin q) (i j : Fin m) :=
  if a = s then U i j else if i = j then 1 else 0

def B (U : Fin m → Fin m → ℝ) (s : Fin q) (i j : Point q m) :=
  ∏ a, localRow U s a (i a) (j a)

theorem factor (U : Fin m → Fin m → ℝ) (s t : Fin q) (i j : Point q m) :
    (∑ p, B U s i p * B U t j p) =
      ∏ a, ∑ k, localRow U s a (i a) k * localRow U t a (j a) k := by
  simp only [B,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin q => Fin m)
    (fun a k => localRow U s a (i a) k * localRow U t a (j a) k)).symm

theorem rows (U : Fin m → Fin m → ℝ)
    (h : ∀ i j, (∑ k, U i k * U j k) = if i = j then 1 else 0)
    (s : Fin q) (i j : Point q m) :
    (∑ p, B U s i p * B U s j p) = if i = j then 1 else 0 := by
  have e (a : Fin q) : (∑ k, localRow U s a (i a) k * localRow U s a (j a) k) =
      if i a = j a then 1 else 0 := by
    by_cases p : a = s
    · simp [localRow,p,h]
    · simp [localRow,p,eq_comm]
  rw [factor]
  simp only [e,Fintype.prod_ite_zero,Finset.prod_const_one,← funext_iff]

theorem transpose (U : Fin m → Fin m → ℝ) (s : Fin q) (i j : Point q m) :
    B U s i j = B (fun x y => U y x) s j i := by
  unfold B
  apply Finset.prod_congr rfl
  intro a _
  simp [localRow,eq_comm]

theorem cross (U : Fin m → Fin m → ℝ) (flat : ∀ i j, (U i j)^2 = 1/(m:ℝ))
    (s t : Fin q) (ne : s ≠ t) (i j : Point q m) :
    |∑ p, B U s i p * B U t j p| ≤ 1/(m:ℝ) := by
  rw [factor]
  let f := fun a => ∑ k, localRow U s a (i a) k * localRow U t a (j a) k
  change |∏ a, f a| ≤ _
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ t⟩),
    ← mul_assoc,abs_mul]
  have a : f s = U (i s) (j s) := by simp [f,localRow,ne,mul_ite]
  have b : f t = U (j t) (i t) := by simp [f,localRow,ne.symm,ite_mul]
  have e : |f s * f t| ≤ 1/(m:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,a,b,flat,flat,pow_two]
  have p : |∏ k ∈ (Finset.univ.erase s).erase t, f k| ≤ 1 := by
    have z : (∏ k ∈ (Finset.univ.erase s).erase t, f k) =
        ∏ k ∈ (Finset.univ.erase s).erase t, if i k = j k then (1:ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨kt,ks⟩ := Finset.mem_erase.mp hk
      have h := (Finset.mem_erase.mp ks).1
      simp [f,localRow,Ne.symm kt,Ne.symm h,eq_comm]
    rw [z,Finset.prod_ite_zero]
    split <;> simp
  exact (mul_le_of_le_one_right (abs_nonneg _) p).trans e

theorem dual {I : Type} [Fintype I] [DecidableEq I] (M : I → I → ℝ)
    (h : ∀ i j, (∑ k, M k i * M k j) = if i = j then 1 else 0)
    (i j : I) : (∑ k, M i k * M j k) = if i = j then 1 else 0 := by
  let A : Matrix I I ℝ := Matrix.of M
  have e : A.transpose * A = 1 := by
    ext a b
    simpa [A,Matrix.mul_apply,Matrix.one_apply] using h a b
  have z := congrArg (fun N : Matrix I I ℝ => N i j) (mul_eq_one_comm.mp e)
  simpa [A,Matrix.mul_apply,Matrix.one_apply] using z

variable {r : ℕ}
abbrev R (q m : ℕ) := Fin q × Point q m
abbrev C (q m r : ℕ) := Fin r × Point q m

def W (T : Fin q → Fin r → ℝ) (U : Fin m → Fin m → ℝ)
    (i : R q m) (k : C q m r) := T i.1 k.1 * B U i.1 i.2 k.2

theorem gram (T : Fin q → Fin r → ℝ) (U : Fin m → Fin m → ℝ)
    (i j : R q m) : (∑ k, W T U i k * W T U j k) =
      (∑ k, T i.1 k * T j.1 k) * ∑ p, B U i.1 i.2 p * B U j.1 j.2 p := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold W
  ring

theorem cols (T : Fin q → Fin r → ℝ) (U : Fin m → Fin m → ℝ)
    (ht : ∀ i j, (∑ k, T k i * T k j) = if i = j then 1 else 0)
    (hu : ∀ i j, (∑ k, U k i * U k j) = if i = j then 1 else 0)
    (k l : C q m r) : (∑ i, W T U i k * W T U i l) = if k = l then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have e (s : Fin q) : (∑ i, W T U (s,i) k * W T U (s,i) l) =
      T s k.1 * T s l.1 * (if k.2 = l.2 then 1 else 0) := by
    rw [← rows (fun a b => U b a) hu s,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change T s k.1 * B U s p k.2 * (T s l.1 * B U s p l.2) = _
    rw [transpose U s p k.2,transpose U s p l.2]
    ring
  simp only [e,← Finset.sum_mul,ht]
  by_cases p : k.1 = l.1 <;> simp [Prod.ext_iff,p]

theorem small (T : Fin q → Fin r → ℝ) (U : Fin m → Fin m → ℝ)
    (ht : ∀ i, ∑ k, (T i k)^2 ≤ 1)
    (hu : ∀ i j, (∑ k, U k i * U k j) = if i = j then 1 else 0)
    (flat : ∀ i j, (U i j)^2 = 1/(m:ℝ)) (i j : R q m) (ne : i ≠ j) :
    |∑ k, W T U i k * W T U j k| ≤ 1/(m:ℝ) := by
  rw [gram]
  by_cases e : i.1 = j.1
  · have a : i.2 ≠ j.2 := fun b => ne (Prod.ext e b)
    rw [e,rows U (dual U hu),ite_eq_right a,mul_zero,abs_zero]
    positivity
  · rw [abs_mul]
    have l : |∑ k, T i.1 k * T j.1 k| ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs,one_pow]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i.1) (T j.1)).trans
        ((mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) (ht j.1)).trans (ht i.1))
    exact (mul_le_of_le_one_left (abs_nonneg _) l).trans (cross U flat _ _ e _ _)

end DeepThought.SpreadBases
