import Mathlib
import ReferenceClock

namespace DeepThought.BeatClock
noncomputable section

def raw (k : ℕ) (d e x y : ℝ) : Prop :=
  ∃ (c b u v : ℝ) (i j : ℤ), |b| ≤ k*d ∧ |u| ≤ e ∧ |v| ≤ e ∧
    x = c + u + i ∧ y = c + k/2 + b + v + j

def fits (k : ℕ) (d e r : ℝ) : Prop :=
  ∃ m : ℤ, |r - k/2 - m| ≤ k*d + 2*e

theorem eliminate (k : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (x y : ℝ) :
    raw k d e x y ↔ fits k d e (y-x) := by
  have hk : 0 ≤ (k:ℝ)*d := by positivity
  constructor
  · rintro ⟨c,b,u,v,i,j,hb,hu,hv,rfl,rfl⟩
    refine ⟨j-i,?_⟩
    push_cast
    rw [abs_le] at *
    constructor <;> linarith
  · rintro ⟨m,hm⟩
    let a := y-x-k/2-(m:ℝ)
    let b := max (-(k:ℝ)*d) (min ((k:ℝ)*d) a)
    have hb : |b| ≤ (k:ℝ)*d := by
      unfold b
      rw [abs_le]
      constructor
      · rw [← neg_mul]
        exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hr : |a-b| ≤ 2*e := by
      change |a| ≤ _ at hm
      rw [abs_le] at hm ⊢
      unfold b
      rcases le_total ((k:ℝ)*d) a with l|l
      · rw [min_eq_left l,max_eq_right (by linarith)]
        constructor <;> linarith
      · rw [min_eq_right l]
        rcases le_total (-(k:ℝ)*d) a with p|p
        · rw [max_eq_right p]; constructor <;> linarith
        · rw [max_eq_left p]; constructor <;> linarith
    refine ⟨x+(a-b)/2,b,-((a-b)/2),(a-b)/2,0,m,hb,?_,?_,?_,?_⟩
    · rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    · push_cast; ring
    · unfold a; ring

def budget (n : ℕ) (d e : ℝ) := (2*(n:ℝ)+1)*d + 4*e < 1/2

theorem agree {n i j : ℕ} {d e r : ℝ} (hd : 0 ≤ d) (h : budget n d e)
    (hi : i ≤ n+1) (hj : j ≤ n+1) (a : fits i d e r) (b : fits j d e r) :
    i%2 = j%2 := by
  by_contra bad
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  have hs : (i:ℝ)+j ≤ 2*(n:ℝ)+1 := by exact_mod_cast (show i+j ≤ 2*n+1 by omega)
  have ht := mul_le_mul_of_nonneg_right hs hd
  unfold budget at h
  rw [abs_le] at hp hq
  have l : (-1:ℝ) < (i:ℝ)-j+2*((p:ℝ)-q) := by linarith
  have u : (i:ℝ)-j+2*((p:ℝ)-q) < 1 := by linarith
  have ll : (-1:ℤ) < (i:ℤ)-j+2*(p-q) := by exact_mod_cast l
  have uu : (i:ℤ)-j+2*(p-q) < 1 := by exact_mod_cast u
  omega

theorem touch (n : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : ¬ budget n d e) :
    ∃ r, fits n d e r ∧ fits (n+1) d e r := by
  unfold budget at h
  have hn : 0 ≤ (n:ℝ)*d := by positivity
  refine ⟨(n:ℝ)/2 + min (1/2) (n*d+2*e), ⟨0,?_⟩, ⟨0,?_⟩⟩
  all_goals
    push_cast
    rw [abs_le]
    rcases le_total (1/2:ℝ) (n*d+2*e) with l|l
    · rw [min_eq_left l]; constructor <;> linarith
    · rw [min_eq_right l]; constructor <;> linarith

theorem sharp (n : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∃ D : ℝ → ℝ → ℕ, ∀ k ≤ n+1, ∀ x y, raw k d e x y → D x y = k%2) ↔ budget n d e := by
  classical
  constructor
  · rintro ⟨D,hD⟩
    by_contra bad
    obtain ⟨r,a,b⟩ := touch n hd he bad
    have ha := hD n (by omega) 0 r ((eliminate n hd he 0 r).mpr (by simpa using a))
    have hb := hD (n+1) le_rfl 0 r ((eliminate (n+1) hd he 0 r).mpr (by simpa using b))
    omega
  · intro h
    refine ⟨fun x y => if ∃ i ≤ n+1, fits i d e (y-x) ∧ i%2 = 0 then 0 else 1,?_⟩
    intro k hk x y hr
    have f := (eliminate k hd he x y).mp hr
    dsimp only
    split
    · next hx =>
        obtain ⟨i,hi,fi,ei⟩ := hx
        exact ei.symm.trans (agree hd h hi hk fi f)
    · next hx =>
        have hne : k%2 ≠ 0 := fun eq => hx ⟨k,hk,f,eq⟩
        omega

open DeepThought.ReferenceClock

theorem eitherAlone (k : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (r : ℝ) :
    (∃ y, raw k d e r y) ∧ (∃ x, raw k d e x r) := by
  have h : (0:ℝ) ≤ k*d := by positivity
  constructor
  · exact ⟨r+k/2,r,0,0,0,0,0,by simpa,by simpa,by simpa,by simp,by simp⟩
  · exact ⟨r-k/2,r-k/2,0,0,0,0,0,by simpa,by simpa,by simpa,by simp,by simp⟩

theorem parityPow (k : ℕ) : (-1:ℝ)^(k%2) = (-1:ℝ)^k := by
  conv_rhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
  norm_num

theorem signSharp (n : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∃ F : ℝ → ℝ → ℝ → ℝ, ∀ k ≤ n+1, ∀ x y, raw k d e x y →
      ∀ z : ℝ, |z| = 1 → F x y (signal z k) = z) ↔ budget n d e := by
  rw [← sharp n hd he]
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨fun x y => if F x y 1 = 1 then 0 else 1,?_⟩
    intro k hk x y hr
    have h := hF k hk x y hr ((-1:ℝ)^k) (by simp [abs_pow])
    have eq : signal ((-1:ℝ)^k) k = 1 := by simp [signal,← mul_pow]
    rw [eq,← parityPow] at h
    dsimp only
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with p|p <;> norm_num [h,p]
  · rintro ⟨D,hD⟩
    refine ⟨fun x y s => s * (-1:ℝ)^(D x y),?_⟩
    intro k hk x y hr z _
    dsimp only
    rw [hD k hk x y hr,parityPow]
    simpa [signal] using matched z k

theorem noDrift (n : ℕ) (e : ℝ) : budget n 0 e ↔ e < 1/8 := by
  unfold budget
  simp only [mul_zero,zero_add]
  constructor <;> intro h <;> linarith

theorem pair (a : ℝ) (k : ℕ) (u v e : ℝ) (hu : |u| ≤ e) (hv : |v| ≤ e)
    (i j : ℤ) :
    raw k 0 e (k*a + u + i) (k*(a + 1/2) + v + j) := by
  exact ⟨k*a,0,u,v,i,j,by simp,hu,hv,rfl,by ring⟩

theorem bothIrrational (a : ℝ) (ha : Irrational a) : Irrational (a+1/2) := by
  intro h
  obtain ⟨q,hq⟩ := h
  apply ha
  refine ⟨q-1/2,?_⟩
  push_cast
  linarith

end
end DeepThought.BeatClock
