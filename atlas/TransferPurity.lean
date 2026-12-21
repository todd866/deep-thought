import GraphDephase
namespace DeepThought.TransferPurity
open MeasureTheory
noncomputable section
variable {I : Type*} [Fintype I]

def current (h z : I → ℂ) : ℝ := ∑ i, 2 * (h i * z i).im
def drive (h : I → ℂ) : ℝ := ∑ i, ‖h i‖^2
def cost (r : I → ℝ) (z : I → ℂ) : ℝ := ∑ i, 4*r i*‖z i‖^2

theorem channel (h z : ℂ) (a g r : ℝ) (hg : 0 ≤ g) (hr : g ≤ r) :
    2*a*g * (2*(h*z).im) ≤ a^2 * ‖h‖^2 + g*(4*r*‖z‖^2) := by
  have b := Complex.abs_im_le_norm (h*z)
  rw [norm_mul] at b
  have u := mul_le_mul_of_nonneg_left b (show 0 ≤ 4*|a| * g by positivity)
  have t := le_abs_self (a*(h*z).im)
  rw [abs_mul] at t
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ 4*g by positivity)
  have w := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*g*‖z‖^2 by positivity)
  have q := sq_nonneg (|a| * ‖h‖-2*g*‖z‖)
  rw [sub_sq,mul_pow, sq_abs] at q
  linarith

theorem instantaneous (h z : I → ℂ) (r : I → ℝ) (a g loss : ℝ)
    (hg : 0 ≤ g) (hr : ∀ i, g ≤ r i) (hl : cost r z ≤ loss) :
    2*a*g * current h z ≤ a^2 * drive h + g*loss := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hl hg) (a^2 * drive h))
  unfold current drive cost
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => channel _ _ _ _ _ hg (hr i)

theorem optimize (g E D L : ℝ) (hg : 0 < g) (he : 0 < E)
    (bound : ∀ a : ℝ, 2*a*g*D ≤ a^2*E + g*L) : g*D^2 ≤ E*L := by
  have b := bound (g*D/E)
  field_simp at b
  nlinarith

theorem transfer (T g : ℝ) (ht : 0 ≤ T) (hg : 0 < g)
    (h z : ℝ → I → ℂ) (r : I → ℝ) (hr : ∀ i, g ≤ r i)
    (balance purity loss : ℝ → ℝ)
    (vel : ∀ t ∈ Set.uIcc 0 T, HasDerivAt balance (current (h t) (z t)) t)
    (diss : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun x => -purity x) (loss t) t)
    (budget : ∀ t ∈ Set.Icc 0 T, cost r (z t) ≤ loss t)
    (ic : IntervalIntegrable (fun t => current (h t) (z t)) volume 0 T)
    (il : IntervalIntegrable loss volume 0 T)
    (idrive : IntervalIntegrable (fun t => drive (h t)) volume 0 T)
    (he : 0 < ∫ t in (0:ℝ)..T, drive (h t)) :
    g*(balance T - balance 0)^2 ≤ (∫ t in (0:ℝ)..T, drive (h t)) * (purity 0 - purity T) := by
  apply optimize _ _ _ _ hg he
  intro a
  have v := intervalIntegral.integral_mono_on ht (ic.const_mul (2*a*g))
    ((idrive.const_mul (a^2)).add (il.const_mul g))
    (fun t hT => instantaneous (h t) (z t) r a g (loss t) hg.le hr (budget t hT))
  rw [intervalIntegral.integral_add (idrive.const_mul (a^2)) (il.const_mul g),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt vel ic,
      intervalIntegral.integral_eq_sub_of_hasDerivAt diss il] at v
  linarith

theorem fidelity (g E f s P : ℝ) (hg : 0 < g) (he : 0 < E) (hf : 0 ≤ f)
    (mass : f+s ≤ 1) (pure : f^2 ≤ P)
    (move : g*(f-s-(-1))^2 ≤ E*(1-P)) :
    f^2 ≤ E/(E+4*g) := by
  have a : (2*f)^2 ≤ (f-s-(-1))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left a hg.le,mul_le_mul_of_nonneg_left pure he.le]

theorem impossible (g E : ℝ) (hg : 0 < g) (he : 0 < E) :
    E / (E + 4*g) < 1 := (div_lt_one (by positivity)).mpr (by linarith)

open DeepThought.GraphDephase
variable {V E : Type*} [Fintype E]

/-- Each term acts as identity outside some proper support, so it has a spectator. -/
theorem spectator (H : I → Word V → Word V → ℂ)
    (locality : ∀ k, ∃ j, ∀ x y, x j ≠ y j → H k x y = 0) :
    (∑ k, H k (fun _ => false) (fun _ => true)) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  obtain ⟨_,h⟩ := locality k
  exact h _ _ (by decide)

theorem endpoint_rate (l r : E → V) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e)
    (g : ℝ) (c : ∀ s, split s → g ≤ cut l r w s)
    (b : Bool) (x : Word V) (h : split x) :
    g ≤ rate l r w (fun _ => b) x := by
  apply (gap l r w pos g).mp c
  obtain ⟨i,j,u⟩ := h
  refine ⟨i,j,?_⟩
  unfold delta value
  revert u
  cases b <;> cases x i <;> cases x j <;> norm_num

theorem no_flow (h z : I → ℂ) (silent : ∀ i, z i = 0) : current h z = 0 := by
  simp [current,silent]

theorem required_drive (g E f : ℝ) (hg : 0 < g) (he : 0 < E)
    (a : f^2 ≤ E/(E+4*g)) : 4*g*f^2 ≤ E*(1-f^2) := by
  rw [le_div_iff₀ (by positivity)] at a
  linarith
end
end DeepThought.TransferPurity
