import ScalarReturn

namespace DeepThought.CommonCut
open DeepThought.ScalarReturn Module MeasureTheory Metric
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

theorem pack [FiniteDimensional ℝ X] (x : Fin n → X)
    (small : ∀ i, ‖x i‖ ≤ 5) (apart : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    n ≤ 6 ^ finrank ℝ X := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  let μ : Measure X := Measure.addHaar
  have dis : Pairwise (Function.onFun Disjoint (fun i => ball (x i) 1)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hz hw
    have a : dist z (x i) < 1 := hz
    have b : dist z (x j) < 1 := hw
    linarith [dist_triangle (x i) z (x j), dist_comm z (x i), apart i j ne]
  have sub : (⋃ i, ball (x i) 1) ⊆ ball (0:X) 6 := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have a : dist z (x i) < 1 := hi
    apply mem_ball.mpr
    linarith [dist_triangle z (x i) 0, dist_zero_right (x i), small i]
  have b : μ (⋃ i, ball (x i) 1) ≤ μ (ball (0:X) 6) := measure_mono sub
  rw [measure_iUnion dis (fun _ => measurableSet_ball), tsum_fintype] at b
  simp_rw [Measure.addHaar_ball_center μ _ 1] at b
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Measure.addHaar_ball_of_pos μ (0:X) (by norm_num : (0:ℝ) < 6)] at b
  have pos : 0 < μ (ball (0:X) 1) := measure_ball_pos μ _ (by norm_num)
  have fin : μ (ball (0:X) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have a := (ENNReal.mul_le_mul_iff_left pos.ne' fin).mp b
  have c := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) a
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at c
  exact_mod_cast c

def response (x : Fin n → ℝ → X) (r : Fin n → X → ℝ) (i j : Fin n) :=
  deriv (r i ∘ x j) 0

theorem atCut (x : Fin n → ℝ → X) (r : Fin n → X → ℝ) (a : X)
    (same : ∀ j, x j 0 = a) (hx : ∀ j, DifferentiableAt ℝ (x j) 0)
    (hr : ∀ i, DifferentiableAt ℝ (r i) a) (i j : Fin n) :
    response x r i j = fderiv ℝ (r i) a (deriv (x j) 0) := by
  have d : DifferentiableAt ℝ (r i) (x j 0) := by rw [same]; exact hr i
  simpa only [response, same] using
    (d.hasFDerivAt.comp_hasDerivAt 0 (hx j).hasDerivAt).deriv

theorem precise [FiniteDimensional ℝ X] (x : Fin n → ℝ → X) (r : Fin n → X → ℝ) (a : X)
    (same : ∀ j, x j 0 = a) (hx : ∀ j, DifferentiableAt ℝ (x j) 0)
    (hr : ∀ i, DifferentiableAt ℝ (r i) a) (ε : ℝ) (small : n*ε < 1)
    (near : ∀ i j, |response x r i j - delta i j| ≤ ε) : n ≤ finrank ℝ X := by
  have li := separate (fun j => deriv (x j) 0) (fun i => (fderiv ℝ (r i) a).toLinearMap)
    ε small (by
      intro i j
      change |fderiv ℝ (r i) a (deriv (x j) 0) - delta i j| ≤ ε
      rw [← atCut x r a same hx hr]
      exact near i j)
  simpa using li.fintype_card_le_finrank

theorem fixedError [FiniteDimensional ℝ X] (x : Fin n → ℝ → X)
    (r : Fin n → X → ℝ) (a : X)
    (same : ∀ j, x j 0 = a) (hx : ∀ j, DifferentiableAt ℝ (x j) 0)
    (hr : ∀ i, DifferentiableAt ℝ (r i) a)
    (near : ∀ i j, |response x r i j - delta i j| ≤ 1/4) :
    n ≤ 6 ^ finrank ℝ X := by
  let P : X →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => (fderiv ℝ (r i) a).toLinearMap)
  let y : Fin n → P.range := fun j => P.rangeRestrict (4 • deriv (x j) 0)
  have eq (i j : Fin n) : (y j : Fin n → ℝ) i = 4 * response x r i j := by
    rw [atCut x r a same hx hr]
    change fderiv ℝ (r i) a (4 • deriv (x j) 0) = _
    rw [map_nsmul, nsmul_eq_mul]
    norm_num
  have small (j : Fin n) : ‖y j‖ ≤ 5 := by
    change ‖(y j : Fin n → ℝ)‖ ≤ 5
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
    intro i
    rw [eq, Real.norm_eq_abs, abs_le]
    have h := abs_le.mp (near i j)
    unfold delta at h
    split at h <;> constructor <;> linarith
  have apart (i j : Fin n) (ne : i ≠ j) : 2 ≤ dist (y i) (y j) := by
    rw [dist_eq_norm]
    change 2 ≤ ‖(y i : Fin n → ℝ) - (y j : Fin n → ℝ)‖
    apply le_trans _ (norm_le_pi_norm ((y i : Fin n → ℝ) - (y j : Fin n → ℝ)) i)
    rw [Pi.sub_apply, eq, eq, Real.norm_eq_abs]
    have a1 := abs_le.mp (near i i)
    have a2 := abs_le.mp (near i j)
    simp only [delta, ite_true, ne, ite_false] at a1 a2
    apply le_trans _ (le_abs_self _)
    linarith
  exact (pack y small apart).trans (Nat.pow_le_pow_right (by decide) P.finrank_range_le)

theorem squareLimit [FiniteDimensional ℝ X] (k : ℕ) (hk : 0 < k)
    (x : Fin (2*k-1) → ℝ → X) (r : Fin (2*k-1) → X → ℝ) (a : X)
    (same : ∀ j, x j 0 = a) (hx : ∀ j, DifferentiableAt ℝ (x j) 0)
    (hr : ∀ i, DifferentiableAt ℝ (r i) a)
    (near : ∀ i j, |response x r i j - pulse (i.val + (k*k-j.val))| ≤ 1/4) :
    2*k-1 ≤ 6 ^ finrank ℝ X := by
  apply fixedError x r a same hx hr
  intro i j
  rw [← isolated k hk i j]
  exact near i j

def fits (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Prop :=
  ∃ (x : Fin (2*k-1) → ℝ → E) (r : Fin (2*k-1) → E → ℝ) (a : E),
    (∀ j, x j 0 = a) ∧ (∀ j, DifferentiableAt ℝ (x j) 0) ∧
    (∀ i, DifferentiableAt ℝ (r i) a) ∧
    ∀ i j, |response x r i j - pulse (i.val + (k*k-j.val))| ≤ 1/4

theorem noFinite (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ¬ ∀ k : ℕ, 0 < k → fits E k := by
  intro all
  let k := 6 ^ finrank ℝ E + 1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨x, r, a, same, hx, hr, near⟩ := all k hk
  have lim := squareLimit k hk x r a same hx hr near
  unfold k at lim
  omega

def tagged (j : Fin n) (s : ℝ) : ℝ × ℝ := (j.val,s)
def selectTag (i : Fin n) (z : ℝ × ℝ) :=
  z.2 * ∏ j ∈ Finset.univ.erase i, (z.1 - j.val) / ((i.val:ℝ) - j.val)

theorem smoothTag (i : Fin n) : Differentiable ℝ (selectTag i) := by
  unfold selectTag
  fun_prop

theorem reset (i j : Fin n) : response tagged selectTag i j = delta i j := by
  have c : (∏ l ∈ Finset.univ.erase i, ((j.val:ℝ) - l.val) / ((i.val:ℝ) - l.val)) =
      delta i j := by
    by_cases e : i = j
    · subst j
      simp only [delta, ite_true]
      apply Finset.prod_eq_one
      intro l hl
      apply div_self
      exact sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ l.val from
        fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h.symm)))
    · simp only [delta, e, ite_false]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm e, Finset.mem_univ j⟩)
      simp
  have f : selectTag i ∘ tagged j = fun s => s * delta i j := by
    funext s
    simp only [Function.comp_apply, selectTag, tagged, c]
  unfold response
  rw [f]
  simp

theorem distinct (i j : Fin n) (ne : i ≠ j) : tagged i 0 ≠ tagged j 0 := by
  intro e
  have h : (i.val:ℝ) = j.val := congrArg Prod.fst e
  exact ne (Fin.ext (by exact_mod_cast h))

end
end DeepThought.CommonCut
