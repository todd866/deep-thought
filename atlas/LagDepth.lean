import LagContrast

namespace DeepThought.LagDepth
open DeepThought.LagContrast
noncomputable section

def deepen : ℕ → List ℝ → List ℝ
  | 0, u => u
  | n+1, u => let v := deepen n u; v.map Neg.neg ++ v

def gain : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, k, r => (1-r^(2^n*k))*gain n k r

theorem size (n : ℕ) (u : List ℝ) : (deepen n u).length = 2^n*u.length := by
  induction n with
  | zero => simp [deepen]
  | succ n ih => simp [deepen, ih, pow_succ]; ring

lemma shift (r a : ℝ) (u : List ℝ) :
    u.foldl (fun x b => r*x+b) a = r^u.length*a + response r u := by
  induction u generalizing a with
  | nil => simp [response]
  | cons b u ih =>
    simp only [List.length_cons, List.foldl_cons, response, pow_succ]
    rw [ih (r*a+b), ih (r*0+b)]
    ring

lemma join (r : ℝ) (u v : List ℝ) :
    response r (u ++ v) = r^v.length*response r u + response r v := by
  unfold response
  rw [List.foldl_append, shift]
  rfl

lemma negated (r : ℝ) (u : List ℝ) :
    response r (u.map Neg.neg) = -response r u := by
  induction u using List.reverseRecOn with
  | nil => simp [response]
  | append_singleton u x ih =>
    rw [List.map_append, join, join, ih]
    simp [response]
    ring

theorem factorization (n : ℕ) (u : List ℝ) (r : ℝ) :
    response r (deepen n u) = gain n u.length r * response r u := by
  induction n with
  | zero => simp [deepen, gain]
  | succ n ih =>
    simp only [deepen, join, negated, size, ih, gain]
    ring

theorem positiveGain (n k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) :
    0 < gain n k r := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ hr ht (by positivity : 2^n*k ≠ 0))) ih

theorem preserve (n : ℕ) (u v : List ℝ) (hu : 0 < u.length) (he : u.length = v.length)
    {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) :
    response r (deepen n u) = response r (deepen n v) ↔ response r u = response r v := by
  rw [factorization, factorization, ← he]
  exact mul_right_inj' (positiveGain n _ hu hr ht).ne'

lemma deficit (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) :
    1-r^m ≤ m*(1-r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (pow_le_one₀ hr ht : r^m ≤ 1))]

def scale : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, k => (↑(2^n*k : ℕ) : ℝ)*scale n k

theorem suppression (n k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) :
    gain n k r ≤ scale n k * (1-r)^n := by
  induction n with
  | zero => simp [gain, scale]
  | succ n ih =>
    rw [gain, scale, pow_succ]
    calc
      _ ≤ (↑(2^n*k : ℕ) * (1-r)) * (scale n k * (1-r)^n) :=
        mul_le_mul (deficit _ hr ht.le) ih (positiveGain n k hk hr ht).le
          (mul_nonneg (by positivity) (by linarith))
      _ = _ := by ring

end
end DeepThought.LagDepth
