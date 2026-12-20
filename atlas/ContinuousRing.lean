import Mathlib

namespace DeepThought.ContinuousRing
open Finset
noncomputable section
variable {N : ℕ}

def path (m : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range m, (x (i+1) - x i)^2

theorem pathBound (m : ℕ) (x : ℕ → ℝ) :
    (x m - x 0)^2 ≤ m * path m x := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) (fun i => x (i+1)-x i)
  simpa [Finset.sum_range_sub x,path] using b

/-- Both arcs are oriented from the first selected vertex to the second. -/
theorem ringBound (a b : ℕ) (x y : ℕ → ℝ) (start : x 0 = y 0) (finish : x a = y b) :
    ((a:ℝ)+b)*(x a-x 0)^2 ≤ a*b*(path a x + path b y) := by
  have f := pathBound a x
  have g := pathBound b y
  rw [← start, ← finish] at g
  nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) a)]

def ramp (m i : ℕ) : ℝ := (i:ℝ)/m

theorem rampCost (m : ℕ) (hm : 0 < m) :
    ramp m 0 = 0 ∧ ramp m m = 1 ∧ path m (ramp m) = (m:ℝ)⁻¹ := by
  have p : (m:ℝ) ≠ 0 := by positivity
  have diff (i : ℕ) : ramp m (i+1) - ramp m i = (m:ℝ)⁻¹ := by
    unfold ramp
    push_cast
    ring
  refine ⟨by simp [ramp], div_self p, ?_⟩
  unfold path
  simp_rw [diff]
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem balanced (a b : ℕ) : a*b ≤ ((a+b)/2)*((a+b+1)/2) := by
  let u := (a+b)/2
  let v := (a+b+1)/2
  change a*b ≤ u*v
  have e : a+b = u+v := by omega
  rcases le_total a b with h|h
  · have p : a ≤ u := by omega
    have q : a ≤ v := by omega
    nlinarith
  · have p : b ≤ u := by omega
    have q : b ≤ v := by omega
    nlinarith

def dense (x : Fin N → ℝ) := ∑ i, ∑ j, (x i - x j)^2

theorem variance (x : Fin N → ℝ) :
    dense x = 2*N*(∑ i, x i^2) - 2*(∑ i, x i)^2 := by
  unfold dense
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem denseBound (x : Fin N → ℝ) (a b : Fin N) (ne : a ≠ b) :
    (N:ℝ)*(x a - x b)^2 ≤ dense x := by
  have hn : 0 < N := by omega
  let c := (∑ i, x i) / N
  let y := fun i => x i - c
  have zero : ∑ i, y i = 0 := by
    simp [y, sum_sub_distrib,c, mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  have e : dense x = dense y := by simp [dense,y]
  have bnd := Finset.sum_le_sum_of_subset_of_nonneg (s := {a,b}) (t := univ)
    (f := fun i => y i ^ 2) (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [sum_insert (by simp [ne] : a ∉ ({b} : Finset (Fin N))), sum_singleton] at bnd
  have sub : x a - x b = y a - y b := by simp [y]
  rw [e, variance, zero, sub]
  have p : (y a - y b)^2 ≤ 2 * ∑ i, y i^2 := by nlinarith [sq_nonneg (y a+y b)]
  nlinarith [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) N)]

def probe (a b i : Fin N) : ℝ := (if i = a then 1 else 0) - (if i = b then 1 else 0)

theorem denseSharp (a b : Fin N) (ne : a ≠ b) : dense (probe a b) = 4*N := by
  have e (i : Fin N) : probe a b i ^ 2 =
      (if i = a then (1:ℝ) else 0) + (if i = b then 1 else 0) := by
    by_cases h : i = a
    · subst i; simp [probe,ne]
    by_cases g : i = b <;> simp [probe,h,g,ne.symm]
  rw [variance]
  simp_rw [e]
  simp [probe,sum_add_distrib,sum_sub_distrib]
  ring

theorem dual (a b i j : Fin N) :
    probe a b i - probe a b j = probe i j a - probe i j b := by
  unfold probe
  simp only [@eq_comm _ i a, @eq_comm _ i b, @eq_comm _ j a, @eq_comm _ j b]
  ring

def score {E : Type} [Fintype E] (u v : E → Fin N) (w : E → ℝ) (x : Fin N → ℝ) :=
  ∑ e, w e * (x (u e) - x (v e))^2

variable {E : Type} [Fintype E]

theorem total (u v : E → Fin N) (w : E → ℝ) (loop : ∀ e, u e ≠ v e)
    (norm : ∑ e, w e = 1) :
    (∑ a, ∑ b, score u v w (probe a b)) = 4*N := by
  unfold score
  have e (a : Fin N) : (∑ b, ∑ j, w j * (probe a b (u j) - probe a b (v j))^2) =
      ∑ j, ∑ b, w j * (probe a b (u j) - probe a b (v j))^2 := sum_comm
  simp_rw [e]
  rw [sum_comm]
  have c (j : E) : (∑ a, ∑ b, w j * (probe a b (u j) - probe a b (v j))^2) =
      w j * (4*N) := by
    simp_rw [dual _ _ (u j) (v j), ← Finset.mul_sum]
    exact congrArg (fun t => w j*t) (denseSharp (u j) (v j) (loop j))
  simp_rw [c]
  rw [← Finset.sum_mul,norm,one_mul]

theorem worst (hN : 2 ≤ N) (u v : E → Fin N) (w : E → ℝ)
    (loop : ∀ e, u e ≠ v e) (norm : ∑ e, w e = 1) :
    ∃ a b : Fin N, a ≠ b ∧ ((N:ℝ)-1) * score u v w (probe a b) ≤ 4 := by
  by_contra! h
  have hn : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩,mem_univ _⟩
  have row (a : Fin N) : 4*((N:ℝ)-1) <
      ((N:ℝ)-1) * ∑ b, score u v w (probe a b) := by
    let b : Fin N := if a.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : a ≠ b := by unfold b; split <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega
    have z (i : Fin N) : (4 - (if i = a then (4:ℝ) else 0)) ≤
        ((N:ℝ)-1)*score u v w (probe a i) := by
      by_cases g : a = i
      · subst i; simp [score,probe]
      simpa [Ne.symm g] using (h a i g).le
    have t := Finset.sum_lt_sum (fun i _ => z i)
      ⟨b,mem_univ b,by simpa [Ne.symm ne] using h a b ne⟩
    rw [sum_sub_distrib, ← mul_sum] at t
    simp at t
    linarith
  have t := Finset.sum_lt_sum_of_nonempty hn (fun a _ => row a)
  conv_rhs at t => rw [← mul_sum, total u v w loop norm]
  simp at t
  linarith

def star (c : Fin N) (x : Fin N → ℝ) := ∑ i, (x i - x c)^2

theorem starBound (x : Fin N → ℝ) (c a b : Fin N) (ne : a ≠ b) :
    (x a - x b)^2 ≤ 2 * star c x := by
  have bnd := Finset.sum_le_sum_of_subset_of_nonneg (s := {a,b}) (t := univ)
    (f := fun i => (x i - x c)^2) (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert (by simp [ne] : a ∉ ({b} : Finset (Fin N))), sum_singleton] at bnd
  unfold star
  nlinarith [sq_nonneg (x a + x b - 2*x c)]

theorem starSharp (c a b : Fin N) (ne : a ≠ b) (ha : c ≠ a) (hb : c ≠ b) :
    star c (probe a b) = 2 := by
  have z : probe a b c = 0 := by simp [probe,ha,hb]
  have e := denseSharp a b ne
  rw [variance] at e
  have s : ∑ i, probe a b i = 0 := by simp [probe,sum_sub_distrib]
  rw [s] at e
  unfold star
  simp only [z,sub_zero]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply mul_left_cancel₀ hn.ne'
  linarith

theorem crossover (h : 8 ≤ N) : 2*(N-1) < (N/2)*((N+1)/2) := by
  have a : 4 ≤ N/2 := by omega
  have b : 4 ≤ (N+1)/2 := by omega
  have e : N/2 + (N+1)/2 = N := by omega
  nlinarith [show N = N-1+1 by omega]

end
end DeepThought.ContinuousRing
