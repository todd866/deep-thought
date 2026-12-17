import SquareReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact phase payoff collisions, cut sensitivity and centered reconstruction. -/
namespace DeepThought.SquarePhaseReadout
open Real SquareReadout
noncomputable section

def payoff (t : ℝ) := 1/2 + √2/8 * (1 + cos ((t - π/2)/2))

private theorem angle {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) π) :
    |(t - π/2)/2| ∈ Set.Icc (0 : ℝ) π := by
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩⟩

theorem collision {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) π)
    (ht : t ∈ Set.Icc (0 : ℝ) π) :
    payoff s = payoff t ↔ s = t ∨ s + t = π := by
  constructor
  · intro eq
    unfold payoff at eq
    have h := mul_left_cancel₀ (show √(2 : ℝ)/8 ≠ 0 by positivity) (add_left_cancel eq)
    have he : cos |(s - π/2)/2| = cos |(t - π/2)/2| := by
      rw [cos_abs, cos_abs]
      exact add_left_cancel h
    rcases abs_eq_abs.mp (strictAntiOn_cos.injOn (angle hs) (angle ht) he) with e | e
    · left; linarith
    · right; linarith
  · rintro (rfl | eq)
    · rfl
    · unfold payoff
      rw [show (s - π/2)/2 = -((t - π/2)/2) by linarith, cos_neg]

theorem sensitive_iff {d a : ℝ} (ha : 0 < a) (lo : a ≤ d) (hi : d+a ≤ π) :
    payoff (d+a) ≠ payoff (d-a) ↔ d ≠ π/2 := by
  rw [Ne, collision (s := d+a) (t := d-a) ⟨by linarith, hi⟩ ⟨by linarith, by linarith⟩]
  constructor
  · intro h e; exact h (Or.inr (by linarith))
  · rintro h (e | e)
    · linarith
    · exact h (by linarith)

theorem local_injective {d u v : ℝ} (hu : d+u ∈ Set.Icc (0 : ℝ) π)
    (hv : d+v ∈ Set.Icc (0 : ℝ) π)
    (bu : |u| < |d-π/2|) (bv : |v| < |d-π/2|)
    (eq : payoff (d+u) = payoff (d+v)) : u = v := by
  rcases (collision hu hv).mp eq with h | h
  · linarith
  · rcases le_total (d-π/2) 0 with lo | hi
    · rw [abs_of_nonpos lo] at bu bv
      linarith [(abs_lt.mp bu).2, (abs_lt.mp bv).2]
    · rw [abs_of_nonneg hi] at bu bv
      linarith [(abs_lt.mp bu).1, (abs_lt.mp bv).1]

theorem recover {V : Type} [Fintype V] {edge : V → V → Prop} (connected : NoCut edge)
    (d : V → V → ℝ) (x y : V → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (valid : ∀ z ∈ ({x,y} : Set (V → ℝ)), ∀ i j, edge i j →
      d i j + (z j - z i) ∈ Set.Icc (0 : ℝ) π ∧ |z j - z i| < |d i j - π/2|)
    (scores : ∀ i j, edge i j →
      payoff (d i j + (x j - x i)) = payoff (d i j + (y j - y i))) :
    x = y := by
  have common := relative connected x y (by
    intro i j e
    obtain ⟨a,b⟩ := valid x (by simp) i j e
    obtain ⟨c,f⟩ := valid y (by simp) i j e
    exact local_injective a c b f (scores i j e))
  funext i
  let _ : Nonempty V := ⟨i⟩
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun j _ => common j i)
  rw [Finset.sum_sub_distrib, hx, hy, sub_self, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero))

/-- A spacing bound turns a pointwise radius into the edge assumptions. -/
theorem branch {r d a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r)
    (lo : 2*r ≤ d) (hi : d+2*r ≤ π) (gap : 2*r < |d-π/2|) :
    d+(a-b) ∈ Set.Icc (0 : ℝ) π ∧ |a-b| < |d-π/2| := by
  have bound := (abs_sub a b).trans (add_le_add ha hb)
  obtain ⟨l,u⟩ := abs_le.mp bound
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem quarter {d a b : ℝ} (ha : |a| ≤ π/32) (hb : |b| ≤ π/32)
    (arc : (3*π/32 ≤ d ∧ d ≤ 13*π/32) ∨ (19*π/32 ≤ d ∧ d ≤ 29*π/32)) :
    d+(a-b) ∈ Set.Icc (0 : ℝ) π ∧ |a-b| < |d-π/2| ∧
    π/32 ≤ |d+(a-b)-π/2| := by
  have h := branch ha hb (d := d)
    (by rcases arc with h|h <;> linarith [h.1,pi_pos])
    (by rcases arc with h|h <;> linarith [h.2,pi_pos])
    (by rcases arc with h|h
        · linarith [h.2, neg_le_abs (d-π/2), pi_pos]
        · linarith [h.1, le_abs_self (d-π/2), pi_pos])
  refine ⟨h.1,h.2,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp ((abs_sub a b).trans (add_le_add ha hb))
  rcases arc with h|h
  · linarith [h.2, neg_le_abs (d+(a-b)-π/2)]
  · linarith [h.1, le_abs_self (d+(a-b)-π/2)]

end
end DeepThought.SquarePhaseReadout
