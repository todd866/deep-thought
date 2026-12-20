import Overwrite
noncomputable section
namespace DeepThought.ScalarMemory

def write (b : Bool) : ℝ ≃ ℝ where
  toFun x := (x + if b then 2 else 0)/3
  invFun y := 3*y - if b then 2 else 0
  left_inv x := by ring
  right_inv y := by ring

def read (x : ℝ) : Bool := decide ((1:ℝ)/2 ≤ x)

theorem bounds (b : Bool) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    write b x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨l,u⟩ := h
  cases b <;> simp [write] <;> constructor <;> linarith

theorem latest (b : Bool) {x y : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1)
    (e : |y - write b x| < 1/6) : read y = b := by
  obtain ⟨l,u⟩ := h
  cases b <;> simp [read,write,abs_lt] at * <;> linarith

theorem forever (n : ℕ) (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) :
    Overwrite.Works (fun b => write b) read n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    intro b
    exact ⟨latest b h (by norm_num),ih _ (bounds b h)⟩

/-- Newest command first. -/
def encode : List Bool → ℝ
  | [] => 0
  | b :: w => write b (encode w)

theorem range (w : List Bool) : encode w ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => simp [encode]
  | cons b w ih => exact bounds b ih

theorem separation (u v : List Bool) (len : u.length = v.length) (ne : u ≠ v) :
    2 / (3:ℝ)^u.length ≤ |encode u - encode v| := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases same : b = c
      · subst c
        have a := ih v len (fun h => ne (by rw [h]))
        have e : encode (b::u) - encode (b::v) = (encode u - encode v)/3 := by
          simp only [encode,write,Equiv.coe_fn_mk]
          ring
        rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),List.length_cons,pow_succ,← div_div]
        exact div_le_div_of_nonneg_right a (by norm_num)
      obtain ⟨l,h⟩ := range u
      obtain ⟨r,k⟩ := range v
      by_cases z : u.length = 0
      · simp at z
        subst u
        have hv : v.length = 0 := len.symm
        simp at hv
        subst v
        cases b <;> cases c <;> norm_num [encode,write] at *
      have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ u.length by omega)
      apply le_trans (b := (1:ℝ)/3)
      · rw [List.length_cons,pow_succ,div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      cases b <;> cases c <;> simp [encode,write,le_abs] at * <;> first | left; linarith | right; linarith

theorem unique (u v : List Bool) (len : u.length = v.length) (y : ℝ)
    (a : |y - encode u| < 1/(3:ℝ)^u.length)
    (b : |y - encode v| < 1/(3:ℝ)^u.length) : u = v := by
  by_contra ne
  have d := separation u v len ne
  rw [abs_lt] at a b
  rw [le_abs] at d
  simp only [div_eq_mul_inv] at a b d
  rcases d with d | d <;> linarith

theorem oldest (n : ℕ) (b : Bool) :
    encode (List.replicate n false ++ [b]) = (if b then 2 else 0)/(3:ℝ)^(n+1) := by
  induction n with
  | zero => simp [encode,write]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih]
    simp only [write,Equiv.coe_fn_mk,Bool.false_eq_true,↓reduceIte,add_zero,pow_succ]
    ring

theorem ambiguous (n : ℕ) :
    ∃ y : ℝ, ∀ b : Bool, |y - encode (List.replicate n false ++ [b])| = 1/(3:ℝ)^(n+1) := by
  refine ⟨1/(3:ℝ)^(n+1),fun b => ?_⟩
  rw [oldest,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^(n+1))]
  cases b <;> norm_num

/-- A fresh perturbation on every update is safe inside this invariant interval. -/
theorem noisy (b : Bool) {x y : ℝ} (h : x ∈ Set.Icc (-(1:ℝ)/6) (7/6))
    (e : |y - write b x| < 1/9) :
    y ∈ Set.Icc (-(1:ℝ)/6) (7/6) ∧ read y = b := by
  obtain ⟨l,u⟩ := h
  cases b <;> simp [read,write,abs_lt] at * <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

end DeepThought.ScalarMemory
