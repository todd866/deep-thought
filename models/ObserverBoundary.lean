import ObserverPrecision

noncomputable section
namespace DeepThought.ObserverBoundary
open ObserverPrecision Real

-- Leaf stores the reconstruction at π/2. Each node selects phase and threshold.
inductive Tree where
  | leaf (y : ℝ)
  | ask (t h : ℝ) (yes no : Tree)

def depth : Tree → ℕ
  | .leaf _ => 0
  | .ask _ _ y n => 1 + max (depth y) (depth n)

def run (c : ℝ) : Tree → ℝ
  | .leaf y => y
  | .ask t h y n => if h ≤ single c t then run c y else run c n

def safe (a δ ε : ℝ) : Tree → Prop
  | .leaf y => |2+a-y| ≤ ε
  | .ask t h y n =>
      (h-δ ≤ single a t → safe a δ ε y) ∧
      (single a t < h+δ → safe a δ ε n)

theorem follows (T : Tree) (a c δ ε : ℝ) (near : |a-c| ≤ δ)
    (ok : safe a δ ε T) : |2+a-run c T| ≤ ε := by
  induction T with
  | leaf y => exact ok
  | ask t h y n iy ineg =>
    have d : |single a t-single c t| ≤ δ := by
      rw [show single a t-single c t = (a-c)*sin t^2 by unfold single; ring,
        abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)])).trans near
    rw [abs_le] at d
    rw [safe] at ok
    rw [run]
    split
    · apply iy; apply ok.1; linarith
    · apply ineg; apply ok.2; linarith

theorem shrink (T : Tree) (δ ε c : ℝ) (hd : 0 ≤ δ) (hc : |c| ≤ 1-δ)
    (ok : ∀ a, |a| ≤ 1 → safe a δ ε T) :
    |2+c-run c T| ≤ ε-δ := by
  rw [abs_le] at hc
  have z (a : ℝ) (h : |a-c| ≤ δ) := follows T a c δ ε h
    (ok a (by rw [abs_le] at h ⊢; constructor <;> linarith))
  have l := z (c-δ) (by rw [abs_le]; constructor <;> linarith)
  have u := z (c+δ) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at l u ⊢
  constructor <;> linarith

theorem monotone (t a b : ℝ) (h : a ≤ b) : single a t ≤ single b t := by
  unfold single
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (sin t))]

theorem resolution (T : Tree) (l u r : ℝ) (order : l ≤ u)
    (ok : ∀ c, l ≤ c → c ≤ u → |2+c-run c T| ≤ r) :
    u-l ≤ 2*r*2^(depth T) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (ok l le_rfl order)
  induction T generalizing l u with
  | leaf y =>
    have a := ok l le_rfl order
    have b := ok u order le_rfl
    rw [abs_le, run] at a b
    rw [depth, pow_zero]; linarith
  | ask t h y n iy ineg =>
    let m := (l+u)/2
    have hm : l ≤ m ∧ m ≤ u := by unfold m; constructor <;> linarith
    rw [depth, pow_add, pow_one]
    by_cases yes : h ≤ single m t
    · have b := iy m u hm.2 (by
        intro c mc cu
        have w := ok c (hm.1.trans mc) cu
        rw [run, ite_eq_left (yes.trans (monotone t m c mc))] at w
        exact w)
      have z := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left (depth y) (depth n))) hr
      unfold m at b; linarith
    · have b := ineg l m hm.1 (by
        intro c lc cm
        have w := ok c lc (cm.trans hm.2)
        rw [run, ite_eq_right (fun e => yes (e.trans (monotone t c m cm)))] at w
        exact w)
      have z := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right (depth y) (depth n))) hr
      unfold m at b; linarith

theorem necessary (T : Tree) (δ ε : ℝ) (hd : 0 ≤ δ) (hs : δ < 1)
    (ok : ∀ a, |a| ≤ 1 → safe a δ ε T) :
    1-δ ≤ (ε-δ)*2^(depth T) := by
  have b := resolution T (-(1-δ)) (1-δ) (ε-δ) (by linarith)
    (fun c l u => shrink T δ ε c hd (abs_le.mpr ⟨l,u⟩) ok)
  linarith

theorem boundary (T : Tree) (ε : ℝ) (hp : 0 ≤ ε) (hs : ε < 1) :
    ¬ ∀ a, |a| ≤ 1 → safe a ε ε T := by
  intro ok
  have h := necessary T ε ε hp hs ok
  linarith

end DeepThought.ObserverBoundary
