import Mathlib

namespace DeepThought.AnalogOverwrite
noncomputable section

-- k+1 possible inputs indexed 0,...,k. The operating interval is [0,1].
def inside (x : ℝ) := 0 ≤ x ∧ x ≤ 1

def safe (f : ℕ → ℝ → ℝ) (k : ℕ) (e : ℝ) : Prop :=
  (∀ i ≤ k, ∀ x, inside x → ∀ z : ℝ, |z| ≤ e → inside (f i x + z)) ∧
  ∀ i j, i < j → j ≤ k → ∀ x y, inside x → inside y → f i x + e < f j y - e

-- Every input retains at least w times the separation of prior states.
def retains (f : ℕ → ℝ → ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∀ i ≤ k, ∀ x y, inside x → inside y → w * |x-y| ≤ |f i x - f i y|

variable {k : ℕ} {e w : ℝ} {f : ℕ → ℝ → ℝ}

theorem necessary (hk : 0 < k) (he : 0 ≤ e) (h : safe f k e) (r : retains f k w) :
    ((k:ℝ)+1)*(w+2*e) < 1 := by
  have a : inside 0 := by constructor <;> norm_num
  have b : inside 1 := by constructor <;> norm_num
  have wide (i : ℕ) (hi : i ≤ k) : ∃ x y, inside x ∧ inside y ∧ f i x + w ≤ f i y := by
    have q := r i hi 0 1 a b
    norm_num at q
    rcases le_total (f i 0) (f i 1) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at q
      exact ⟨0,1,a,b,by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr l)] at q
      exact ⟨1,0,b,a,by linarith⟩
  have low (i : ℕ) (hi : i ≤ k) (z : ℝ) (hz : inside z) :
      e + i*(w+2*e) ≤ f i z := by
    induction i generalizing z with
    | zero =>
      have t := (h.1 0 hi z hz (-e) (by simp [abs_of_nonneg he])).1
      push_cast; linarith
    | succ i ih =>
      obtain ⟨x,y,hx,hy,l⟩ := wide i (by omega)
      have t := h.2 i (i+1) (by omega) hi y z hy hz
      push_cast
      linarith [ih (by omega) x hx]
  obtain ⟨x,y,hx,hy,l⟩ := wide (k-1) (by omega)
  obtain ⟨u,v,hu,hv,p⟩ := wide k le_rfl
  have t := h.2 (k-1) k (by omega) le_rfl y u hy hu
  have s := (h.1 k le_rfl v hv e (by rw [abs_of_nonneg he])).2
  have q := low (k-1) (by omega) x hx
  rw [Nat.cast_sub hk,Nat.cast_one] at q
  linarith

def write (w e : ℝ) (k i : ℕ) (x : ℝ) := e + (i:ℝ)*((1-w-2*e)/k) + w*x

theorem sufficient (he : 0 ≤ e) (hk : 0 < k) (hw : 0 < w)
    (room : ((k:ℝ)+1)*(w+2*e) < 1) : safe (write w e k) k e := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have gap : w+2*e < (1-w-2*e)/k := (lt_div_iff₀ pos).mpr (by linarith)
  have g : 0 < (1-w-2*e)/k := by linarith
  constructor
  · intro i hi x hx z hz
    obtain ⟨a,b⟩ := abs_le.mp hz
    have l := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ k by exact_mod_cast hi) g.le
    rw [mul_div_cancel₀ _ pos.ne'] at l
    unfold inside write
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) g.le,mul_nonneg hw.le hx.1]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hw.le]
  · intro i j lt _ x y hx hy
    have l := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast lt) g.le
    unfold write
    linarith [mul_le_mul_of_nonneg_left hx.2 hw.le,mul_nonneg hw.le hy.1]

def reversible (hw : 0 < w) (e : ℝ) (k i : ℕ) : Equiv.Perm ℝ where
  toFun := write w e k i
  invFun y := (y - (e + (i:ℝ)*((1-w-2*e)/k))) / w
  left_inv x := by unfold write; field_simp; ring
  right_inv x := by unfold write; field_simp; ring

theorem threshold (he : 0 ≤ e) (hk : 0 < k) (hw : 0 < w) :
    (∃ g : ℕ → Equiv.Perm ℝ, safe (fun i => g i) k e ∧ retains (fun i => g i) k w) ↔
      ((k:ℝ)+1)*(w+2*e) < 1 := by
  constructor
  · rintro ⟨g,h,r⟩
    exact necessary hk he h r
  · intro room
    refine ⟨reversible hw e k,sufficient he hk hw room,?_⟩
    intro i _ x y _ _
    change w * |x-y| ≤ |write w e k i x - write w e k i y|
    unfold write
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hw]

def history (w e : ℝ) (k : ℕ) (s : List ℕ) (x : ℝ) :=
  s.foldl (fun z i => write w e k i z) x

theorem shrink (k : ℕ) (s : List ℕ) (x y w e : ℝ) :
    history w e k s x - history w e k s y = w^s.length * (x-y) := by
  induction s generalizing x y with
  | nil => simp [history]
  | cons i s ih =>
    change history w e k s (write w e k i x) - history w e k s (write w e k i y) = _
    rw [ih,List.length_cons,pow_succ]
    unfold write
    ring

def decode (x : ℝ) : ℕ := if x < 1/3 then 0 else if x < 2/3 then 1 else 2

theorem ternary (i : ℕ) (hi : i ≤ 2) (x z : ℝ) (hx : inside x) (hz : |z| ≤ 1/32) :
    let y := write (1/4) (1/32) 2 i x + z
    inside y ∧ decode y = i := by
  constructor
  · exact (sufficient (by norm_num : (0:ℝ) ≤ 1/32) (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/4)
      (by norm_num)).1 i hi x hx z hz
  · obtain ⟨a,b⟩ := abs_le.mp hz
    obtain ⟨c,d⟩ := hx
    unfold decode write
    interval_cases i <;> split_ifs <;> first | rfl | (norm_num at *; linarith)

end
end DeepThought.AnalogOverwrite
