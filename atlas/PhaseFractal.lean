import PhaseBurst

namespace DeepThought.PhaseFractal
open DeepThought.PhaseBranch DeepThought.PhaseSilent DeepThought.PhaseProbe
open DeepThought.PhaseWordFlow DeepThought.PhaseBurst
noncomputable section

def d (w v : Word) (n : ℤ) := |line w n - line v n|

theorem slope (w v : Word) (n : ℤ) (h : w n = v n) :
    64 * d w v n ≤ d w v (n-1) + d w v (n+1) ∧
    |(line w (n-1) - line v (n-1)) + (line w (n+1) - line v (n+1))| ≤
      128 * d w v n := by
  have a := le_abs_self (line w (n-1) - line v (n-1))
  have b := neg_le_abs (line w (n-1) - line v (n-1))
  have c := le_abs_self (line w (n+1) - line v (n+1))
  have e := neg_le_abs (line w (n+1) - line v (n+1))
  have f := le_abs_self (line w n - line v n)
  have g := neg_le_abs (line w n - line v n)
  unfold d
  rw [show (64:ℝ) * |line w n - line v n| = |64 * (line w n - line v n)| by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 64)],abs_le,abs_le]
  rw [(good w n).2,(good v n).2,h] at f g ⊢
  unfold rule at f g ⊢
  cases hv : v n <;> simp [hv] at f g ⊢ <;> constructor <;> constructor <;> linarith

theorem inward (w v : Word) (n s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ)
    (same : ∀ j : ℕ, j < k → w (n+s*j) = v (n+s*j)) :
    d w v n ≤ d w v (n-s)/63 + 3/25 * (1/63:ℝ)^k := by
  induction k generalizing n with
  | zero =>
    have a : 0 ≤ d w v (n-s) := abs_nonneg _
    rw [pow_zero]
    have b : d w v n ≤ 3/25 := spread w v n
    linarith
  | succ k ih =>
    have a := (slope w v n (by simpa using same 0 (by omega))).1
    have b := ih (n+s) (fun j hj => by
      have t := same (j+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one,show n+s*(↑j+1) = n+s+s*↑j by ring] at t
      exact t)
    rw [add_sub_cancel_right] at b
    have c : 0 ≤ d w v n := abs_nonneg _
    rw [pow_succ]
    rcases hs with rfl | rfl <;> simp only [sub_eq_add_neg,neg_neg] at * <;> linarith

def window (k : ℕ) (w : Word) : Fin (2*k) → Bool := fun j => w (j.val - (k:ℤ))

theorem diameter (k : ℕ) (w v : Word) (h : window k w = window k v) :
    dist (seed w) (seed v) ≤ 1/8 * (1/63:ℝ)^k := by
  have same (i : ℤ) (hi : -(k:ℤ) ≤ i ∧ i < k) : w i = v i := by
    have e := congrFun h ⟨(i+k).toNat,by omega⟩
    simp only [window,show ((i+k).toNat:ℤ) - k = i by omega] at e
    exact e
  have a := inward w v 0 1 (.inl rfl) k (fun j hj => same _ (by omega))
  have b := inward w v (-1) (-1) (.inr rfl) k (fun j hj => same _ (by omega))
  norm_num at a b
  have p : 0 < (1/63:ℝ)^k := by positivity
  have c : d w v 0 ≤ 1/8 * (1/63:ℝ)^k := by linarith
  have e : d w v (-1) ≤ 1/8 * (1/63:ℝ)^k := by linarith
  rw [seed,seed,Prod.dist_eq,max_le_iff]
  refine ⟨?_,by simpa [frame,Real.dist_eq,d] using c⟩
  simp only [frame,left,side,Real.dist_eq,zero_sub]
  unfold d at c e
  rw [abs_le] at c e ⊢
  constructor <;> linarith

theorem outward (w v : Word) (n s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ)
    (a : d w v n < 2/25 * (1/129:ℝ)^k)
    (b : d w v (n-s) < 2/25 * (1/129:ℝ)^k) :
    ∀ j : ℕ, j < k → w (n+s*j) = v (n+s*j) := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [pow_succ] at a b
    have p : (1/129:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h : w n = v n := by
      have x := fast (good w) n
      have y := fast (good v) n
      unfold d at a
      rw [abs_lt] at a
      cases e : w n <;> cases f : v n <;> first | rfl | linarith [x.1 e,y.2 f] | linarith [x.2 e,y.1 f]
    have t := (slope w v n h).2
    have c : d w v (n+s) < 2/25 * (1/129:ℝ)^k := by
      unfold d at *
      rw [abs_le] at t
      rw [abs_lt] at b ⊢
      rcases hs with rfl | rfl <;> simp only [sub_eq_add_neg,neg_neg] at * <;> constructor <;> linarith
    have u := ih (n+s) c (by rw [add_sub_cancel_right]; linarith [show 0 < (1/129:ℝ)^k by positivity])
    rintro (_|j) hj
    · simpa using h
    · rw [Nat.cast_succ,show n+s*(↑j+1) = n+s+s*↑j by ring]
      exact u j (by omega)

theorem decode (k : ℕ) (w v : Word)
    (h : dist (seed w) (seed v) < 1/300 * (1/129:ℝ)^k) :
    window k w = window k v := by
  rw [seed,seed,Prod.dist_eq,max_lt_iff] at h
  simp only [frame,left,side,Real.dist_eq,zero_sub,abs_lt] at h
  have p : 0 < (1/129:ℝ)^k := by positivity
  have a : d w v 0 < 2/25 * (1/129:ℝ)^k := by
    rw [d,abs_lt]; constructor <;> linarith
  have b : d w v (-1) < 2/25 * (1/129:ℝ)^k := by
    rw [d,abs_lt]; constructor <;> linarith
  have t := outward w v 0 1 (.inl rfl) k a (by simpa using b)
  have u := outward w v (-1) (-1) (.inr rfl) k b (by simpa using a)
  funext j
  unfold window
  by_cases e : k ≤ j.val
  · have r := t (j.val-k) (by omega)
    rwa [show (0:ℤ)+1*↑(j.val-k) = (j.val:ℤ)-k by omega] at r
  · have r := u (k-1-j.val) (by omega)
    rwa [show (-1:ℤ)+(-1)*↑(k-1-j.val) = (j.val:ℤ)-k by omega] at r

def fill (k : ℕ) (b : Fin (2*k) → Bool) : Word :=
  fun i => if h : -(k:ℤ) ≤ i ∧ i < k then b ⟨(i+k).toNat,by omega⟩ else false

theorem realize (k : ℕ) (b : Fin (2*k) → Bool) : window k (fill k b) = b := by
  funext j
  unfold window fill
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp)

theorem count (k : ℕ) : Fintype.card (Fin (2*k) → Bool) = 4^k := by
  simp [pow_mul]

theorem lower (k : ℕ) {α : Type} [Fintype α] (encode : Word → α)
    (small : ∀ w v, encode w = encode v →
      dist (seed w) (seed v) < 1/300 * (1/129:ℝ)^k) :
    4^k ≤ Fintype.card α := by
  rw [← count]
  apply Fintype.card_le_of_injective (fun b => encode (fill k b))
  intro b c h
  simpa only [realize] using decode k _ _ (small _ _ h)

end
end DeepThought.PhaseFractal
