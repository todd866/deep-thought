import Mathlib
namespace DeepThought.PeakClock
open Set
noncomputable section

def potential (K r z : ℝ) := r*(K+z) - z^3/3

/-- r denotes squared Bloch radius. U bounds the speed of the reading. -/
structure Window (g U a b : ℝ) (r z v : ℝ → ℝ) : Prop where
  gap : 0 < g
  order : a ≤ b
  inside : ∀ t ∈ Icc a b, z t ^ 2 ≤ r t
  ball : ∀ t ∈ Icc a b, r t ≤ 1
  speed : ∀ t ∈ Icc a b, |v t| ≤ U
  readout : ∀ t ∈ Icc a b, HasDerivAt z (v t) t
  decay : ∀ t ∈ Icc a b, HasDerivAt r (-2*g*(r t - z t^2)) t

variable {g U a b : ℝ} {r z v : ℝ → ℝ}

theorem decrease (w : Window g U a b r z v) : r b ≤ r a := by
  have h : AntitoneOn r (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (w.decay t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (w.decay t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have s := interior_subset ht
    rw [(w.decay t s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [w.gap]) (sub_nonneg.mpr (w.inside t s))
  exact h (left_mem_Icc.mpr w.order) (right_mem_Icc.mpr w.order) w.order

theorem potential_drop (w : Window g U a b r z v) :
    potential (1+U/(2*g)) (r b) (z b) ≤ potential (1+U/(2*g)) (r a) (z a) := by
  let K := 1+U/(2*g)
  let F := fun t => potential K (r t) (z t)
  have d (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt F ((r t - z t^2)*(v t - 2*g*(K+z t))) t := by
    have dz := w.readout t ht
    have da := ((w.decay t ht).mul (dz.const_add K)).sub ((dz.pow 3).div_const 3)
    convert da using 1
    · rfl
    · ring
  have h : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have s := interior_subset ht
    rw [(d t s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (w.inside t s))
    have lower : 0 ≤ 1+z t := by nlinarith [w.inside t s, w.ball t s]
    have e : 2*g*(K+z t) = U + 2*g*(1+z t) := by
      have hg := w.gap
      unfold K
      field_simp
      ring
    rw [e]
    linarith [le_trans (le_abs_self (v t)) (w.speed t s), mul_nonneg w.gap.le lower]
  exact h (left_mem_Icc.mpr w.order) (right_mem_Icc.mpr w.order) w.order

theorem chord (x y A B K : ℝ) (h : x ≤ y) (ha : x^2 ≤ A) (hb : y^2 ≤ B)
    (hy : y ≤ 1) (dec : B ≤ A) (drop : potential K B y ≤ potential K A x) :
    (y-x)^3 ≤ 6*(1+K)*(A-B) := by
  unfold potential at drop
  have e := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2*A-x^2-y^2 by linarith)
  have f := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr dec)
  linarith

theorem increasing (w : Window g U a b r z v) (h : z a ≤ z b) :
    (z b-z a)^3 ≤ 6*(2+U/(2*g))*(r a-r b) := by
  have s := right_mem_Icc.mpr w.order
  have u := chord _ _ _ _ _ h (w.inside a (left_mem_Icc.mpr w.order)) (w.inside b s)
    (by nlinarith [w.inside b s, w.ball b s]) (decrease w) (potential_drop w)
  linarith only [u]

theorem movement (w : Window g U a b r z v) :
    |z b-z a|^3 ≤ 6*(2+U/(2*g))*(r a-r b) := by
  rcases le_total (z a) (z b) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact increasing w h
  have m : Window g U a b r (fun t => -z t) (fun t => -v t) :=
    ⟨w.gap, w.order, fun t s => by simpa using w.inside t s, w.ball,
      fun t s => by simpa using w.speed t s, fun t s => (w.readout t s).neg,
      fun t s => by simpa using w.decay t s⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, ← neg_sub_neg (z b) (z a)]
  exact increasing m (neg_le_neg h)

def radiusSq (x y z : ℝ → ℝ) (t : ℝ) := x t^2 + y t^2 + z t^2

/-- Arbitrary transverse controls and longitudinal detuning in the Bloch equations. -/
theorem bloch (x y z u h d : ℝ → ℝ) (hg : 0 < g) (hab : a ≤ b)
    (ball : ∀ t ∈ Icc a b, radiusSq x y z t ≤ 1)
    (peak : ∀ t ∈ Icc a b, u t^2 + h t^2 ≤ U^2) (hu : 0 ≤ U)
    (dx : ∀ t ∈ Icc a b, HasDerivAt x (h t*z t - d t*y t - g*x t) t)
    (dy : ∀ t ∈ Icc a b, HasDerivAt y (d t*x t - u t*z t - g*y t) t)
    (dz : ∀ t ∈ Icc a b, HasDerivAt z (u t*y t - h t*x t) t) :
    Window g U a b (radiusSq x y z) z (fun t => u t*y t - h t*x t) := by
  refine ⟨hg, hab, ?_, ball, ?_, dz, ?_⟩
  · intro t _
    unfold radiusSq
    nlinarith [sq_nonneg (x t), sq_nonneg (y t)]
  · intro t ht
    have c := ball t ht
    unfold radiusSq at c
    have e := mul_le_mul_of_nonneg_left
      (show x t^2 + y t^2 ≤ 1 by nlinarith [sq_nonneg (z t)])
      (show 0 ≤ u t^2 + h t^2 by positivity)
    apply le_of_sq_le_sq _ hu
    rw [sq_abs]
    nlinarith only [peak t ht, e, sq_nonneg (u t*x t + h t*y t)]
  · intro t ht
    have dr := (((dx t ht).pow 2).add ((dy t ht).pow 2)).add ((dz t ht).pow 2)
    unfold radiusSq
    convert dr using 1
    ring

theorem tick_count (τ : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (w : ∀ k < n, Window g U (τ k) (τ (k+1)) r z v)
    (ticks : ∀ k < n, δ ≤ |z (τ (k+1))-z (τ k)|) (hd : 0 ≤ δ) :
    (n : ℝ)*δ^3 ≤ 6*(2+U/(2*g))*(r (τ 0)-r (τ n)) := by
  have step (k : ℕ) (h : k < n) :
      δ^3 ≤ 6*(2+U/(2*g)) * -(r (τ (k+1))-r (τ k)) := by
    rw [neg_sub]
    exact (pow_le_pow_left₀ hd (ticks k h) 3).trans (movement (w k h))
  have s := Finset.sum_le_sum (s := Finset.range n) (fun k hk => step k (Finset.mem_range.mp hk))
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_range_sub (fun k => r (τ k)), neg_sub] at s
  simpa using s

open Filter Topology

/-- Arbitrarily late readings stabilize even without a lower tick threshold. -/
theorem settles (hu : 0 ≤ U)
    (run : ∀ s t : ℝ, 0 ≤ s → s ≤ t → Window g U s t r z v) :
    ∃ L : ℝ, Tendsto z atTop (𝓝 L) := by
  have hg := (run 0 0 le_rfl le_rfl).gap
  let C := 6*(2+U/(2*g))
  have hc : 0 < C := by unfold C; positivity
  let A := r '' Ici 0
  have ne : A.Nonempty := ⟨r 0, 0, mem_Ici.mpr le_rfl, rfl⟩
  have low : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (sq_nonneg _).trans ((run t t ht le_rfl).inside t ⟨le_rfl,le_rfl⟩)
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro ε he
  obtain ⟨_, ⟨s,hs,rfl⟩, close⟩ := exists_lt_of_csInf_lt ne
    (show sInf A < sInf A + ε^3/C from lt_add_of_pos_right _ (by positivity))
  have tail (t u : ℝ) (ht : s ≤ t) (htu : t ≤ u) : dist (z u) (z t) < ε := by
    rw [Real.dist_eq]
    apply (pow_lt_pow_iff_left₀ (abs_nonneg _) he.le (by decide : 3 ≠ 0)).mp
    apply lt_of_le_of_lt (movement (run t u (le_trans hs ht) htu))
    change C*(r t-r u) < ε^3
    rw [mul_comm, ← lt_div_iff₀ hc]
    have l := csInf_le low (show r u ∈ A from ⟨u, le_trans hs (ht.trans htu), rfl⟩)
    linarith [decrease (run s t hs ht)]
  refine ⟨z '' Ici s, ?_, ?_⟩
  · exact Filter.mem_map.mpr (Filter.mem_of_superset (Ici_mem_atTop s)
      (fun t ht => show z t ∈ z '' Ici s from ⟨t, ht, rfl⟩))
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu',rfl⟩
  rcases le_total t u with h|h
  · rw [dist_comm]; exact tail t u ht h
  exact tail u t hu' h

/-- Zero transverse drive preserves an arbitrary diagonal record. -/
theorem static_record (hg : 0 < g) (hab : a ≤ b) (m : ℝ) (hm : m^2 ≤ 1) :
    Window g 0 a b (fun _ => m^2) (fun _ => m) (fun _ => 0) := by
  refine ⟨hg, hab, fun _ _ => le_rfl, fun _ _ => hm, fun _ _ => by simp,
    fun t _ => hasDerivAt_const t m, ?_⟩
  intro t _
  simpa using hasDerivAt_const t (m^2)

end
end DeepThought.PeakClock
