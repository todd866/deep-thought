import ObserverScalar

noncomputable section
namespace DeepThought.ObserverContact
open Real ObserverPrecision ObserverBoundary

-- A receiver can use any function of the exact archive and noisy waveform.
theorem criterion {I R : Type} [Nonempty R] (s : Set ℝ) (f : ℝ → I)
    (g : ℝ → R) (δ : ℝ) :
    (∃ d : I → (ℝ → ℝ) → R, ∀ a ∈ s, ∀ y : ℝ → ℝ,
      (∀ t, |y t - single a t| ≤ δ) → d (f a) y = g a) ↔
    ∀ a ∈ s, ∀ b ∈ s, f a = f b → |a-b| ≤ 2*δ → g a = g b := by
  classical
  constructor
  · rintro ⟨d, hd⟩ a ha b hb e h
    rw [abs_le] at h
    let c := (a+b)/2
    have read (x : ℝ) (hx : x ∈ s) (hc : |c-x| ≤ δ) :
        d (f x) (single c) = g x := by
      apply hd x hx
      intro t
      rw [show single c t - single x t = (c-x)*sin t^2 by unfold single; ring,
        abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (show sin t^2 ≤ 1 by
        nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)])).trans hc
    rw [← read a ha (by unfold c; rw [abs_le]; constructor <;> linarith),
        ← read b hb (by unfold c; rw [abs_le]; constructor <;> linarith), e]
  · intro h
    let P := fun (i : I) (y : ℝ → ℝ) (a : ℝ) =>
      a ∈ s ∧ f a = i ∧ |y (π/2) - (2+a)| ≤ δ
    refine ⟨fun i y => if w : ∃ x, P i y x then g w.choose else Classical.arbitrary R, ?_⟩
    intro a ha y hy
    have u := hy (π/2)
    simp [single] at u
    have w : ∃ x, P (f a) y x := ⟨a, ha, rfl, u⟩
    simp only [dite_eq_left w]
    obtain ⟨hx, he, hv⟩ := w.choose_spec
    apply h _ hx _ ha he
    rw [abs_le] at hv u ⊢
    constructor <;> linarith

theorem rightStable (T : Tree) (c : ℝ) :
    ∃ u > c, ∀ x ∈ Set.Icc c u, run x T = run c T := by
  induction T with
  | leaf y => exact ⟨c+1, by linarith, fun _ _ => rfl⟩
  | ask t h y n iy ino =>
    by_cases e : h ≤ single c t
    · obtain ⟨u,hu,r⟩ := iy
      refine ⟨u,hu,fun x hx => ?_⟩
      simp only [run, ite_eq_left e, ite_eq_left (e.trans (ObserverBoundary.monotone t c x hx.1))]
      exact r x hx
    · obtain ⟨u,hu,r⟩ := ino
      refine ⟨min u (c+(h-single c t)/2), lt_min hu (by linarith), fun x hx => ?_⟩
      have z := (le_min_iff.mp hx.2)
      have v : single x t - single c t ≤ x-c := by
        rw [show single x t - single c t = (x-c)*sin t^2 by unfold single; ring]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hx.1)
          (by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)])
      have no : ¬ h ≤ single x t := by linarith [z.2]
      simp only [run, ite_eq_right no, ite_eq_right e]
      exact r x ⟨hx.1,z.1⟩

def fiber : Set ℝ := {a | a = 0 ∨ (1/2 < a ∧ a ≤ 1)}
def label (a : ℝ) : ℝ := if a = 0 then 0 else 1

theorem strictRead (a : ℝ) (ha : a ∈ fiber) (y : ℝ → ℝ)
    (hy : ∀ t, |y t - single a t| ≤ 1/4) :
    (if 2+1/4 < y (π/2) then (1:ℝ) else 0) = label a := by
  have z := hy (π/2)
  simp [single, abs_le] at z
  rcases ha with h|h
  · rw [ite_eq_right (by linarith), label, ite_eq_left h]
  · rw [ite_eq_left (by linarith [h.1]), label, ite_eq_right (by linarith [h.1])]

-- Even the smaller attack class of amplitude shifts defeats every such tree.
theorem noTree (T : Tree) :
    ¬ ∀ a ∈ fiber, ∀ c : ℝ, |c-a| ≤ 1/4 → run c T = label a := by
  intro h
  obtain ⟨u,hu,r⟩ := rightStable T (1/4)
  let c := min u (3/4)
  have hc : 1/4 < c := lt_min hu (by norm_num)
  have top : c ≤ 3/4 := min_le_right _ _
  have a := h 0 (Or.inl rfl) (1/4) (by norm_num)
  have b := h (c+1/4) (Or.inr ⟨by linarith, by linarith⟩) c
    (by rw [abs_le]; constructor <;> linarith)
  rw [r c ⟨hc.le,min_le_left _ _⟩, a, label, ite_eq_left rfl, label,
    ite_eq_right (by linarith)] at b
  norm_num at b

end DeepThought.ObserverContact
