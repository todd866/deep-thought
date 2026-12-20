import ScalarMemory
noncomputable section
namespace DeepThought.SuffixNoise
open ScalarMemory

/-- Lists are newest first. Each physical update is followed by additive noise. -/
def reaches (e : ℝ) : List Bool → ℝ → Prop
  | [], y => y = 0
  | b :: w, y => ∃ x, reaches e w x ∧ |y - write b x| ≤ e

def z (w : List Bool) := (3:ℝ)^w.length * encode w
def gain (n : ℕ) : ℝ := 3 * (3^n - 1) / 2

theorem recur (b : Bool) (w : List Bool) :
    z (b::w) = z w + (if b then 2 else 0) * 3^w.length := by
  simp only [z,List.length_cons,encode,write,Equiv.coe_fn_mk,pow_succ]
  ring

theorem span (w : List Bool) : 0 ≤ z w ∧ z w ≤ 3^w.length - 1 := by
  induction w with
  | nil => simp [z,encode]
  | cons b w ih =>
    rw [recur,List.length_cons,pow_succ]
    have : (0:ℝ) ≤ 3^w.length := by positivity
    cases b <;> simp <;> constructor <;> linarith

theorem gap (k m : ℕ) (u v : List Bool) (hu : u.length = k+m) (hv : v.length = k+m)
    (ne : u.take k ≠ v.take k) : (3:ℝ)^m + 1 ≤ |z u - z v| := by
  induction k generalizing u v with
  | zero => simp at ne
  | succ k ih =>
    rw [Nat.succ_add] at hu hv
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.length_cons,Nat.succ.injEq] at hu hv
        rw [recur,recur,hu,hv]
        by_cases h : a = b
        · subst b
          rw [add_sub_add_right_eq_sub]
          exact ih u v hu hv (by simpa using ne)
        have c := span u
        have d := span v
        rw [hu] at c
        rw [hv] at d
        have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_add_left m k)
        cases a <;> cases b <;> simp [le_abs] at * <;> first | left; linarith | right; linarith

theorem budget (e : ℝ) (w : List Bool) (y : ℝ) (h : reaches e w y) :
    |3^w.length*y - z w| ≤ gain w.length * e := by
  induction w generalizing y with
  | nil => change y = 0 at h; simp [h,z,encode,gain]
  | cons b w ih =>
    obtain ⟨x,hx,a⟩ := h
    have c := ih x hx
    rw [abs_le] at c a ⊢
    have l := mul_le_mul_of_nonneg_left a.1 (show (0:ℝ) ≤ 3^w.length by positivity)
    have r := mul_le_mul_of_nonneg_left a.2 (show (0:ℝ) ≤ 3^w.length by positivity)
    rw [recur,List.length_cons,pow_succ]
    simp only [gain,write,Equiv.coe_fn_mk,pow_succ] at c l r ⊢
    constructor <;> linarith

theorem recover (k m : ℕ) (e y : ℝ) (u v : List Bool)
    (hu : u.length = k+m) (hv : v.length = k+m)
    (a : reaches e u y) (b : reaches e v y)
    (small : 2 * gain (k+m) * e < 3^m + 1) : u.take k = v.take k := by
  by_contra ne
  have c := budget e u y a
  have d := budget e v y b
  rw [hu,abs_le] at c
  rw [hv,abs_le] at d
  have g := gap k m u v hu hv ne
  rw [le_abs] at g
  rcases g with g | g <;> linarith

theorem drift (e t : ℝ) (h : |t| ≤ e) (w : List Bool) :
    ∃ y, reaches e w y ∧ 3^w.length*y = z w + gain w.length * t := by
  induction w with
  | nil => exact ⟨0,rfl,by simp [z,gain,encode]⟩
  | cons b w ih =>
    obtain ⟨x,hx,c⟩ := ih
    refine ⟨write b x + t, ⟨x,hx,by simpa using h⟩,?_⟩
    rw [recur,List.length_cons,pow_succ]
    simp only [gain,write,Equiv.coe_fn_mk,pow_succ] at c ⊢
    linarith

theorem extremes (m : ℕ) :
    z (List.replicate m true) = 3^m-1 ∧ z (List.replicate m false) = 0 := by
  induction m with
  | zero => simp [z,encode]
  | succ m ih =>
    rw [List.replicate_succ,List.replicate_succ,recur,recur]
    simp [ih.1,ih.2,pow_succ]
    ring

theorem pair (k m : ℕ) :
    ∃ u v : List Bool, u.length = k+1+m ∧ v.length = k+1+m ∧
      u.take (k+1) ≠ v.take (k+1) ∧ z v - z u = 3^m+1 := by
  induction k with
  | zero =>
    refine ⟨false :: List.replicate m true,true :: List.replicate m false,?_,?_,?_,?_⟩
    · simp [Nat.add_comm]
    · simp [Nat.add_comm]
    · simp
    · rw [recur,recur]
      simp [(extremes m).1,(extremes m).2]
      ring
  | succ k ih =>
    obtain ⟨u,v,a,b,c,d⟩ := ih
    refine ⟨false::u,false::v,?_,?_,?_,?_⟩
    · rw [List.length_cons,a]; omega
    · rw [List.length_cons,b]; omega
    · simpa using c
    · rw [recur,recur]; simpa using d

theorem collision (k m : ℕ) (t e : ℝ) (h : |t| ≤ e)
    (threshold : 2 * gain (k+1+m) * t = 3^m+1) :
    ∃ u v : List Bool, ∃ y, u.length = k+1+m ∧ v.length = k+1+m ∧
      u.take (k+1) ≠ v.take (k+1) ∧ reaches e u y ∧ reaches e v y := by
  obtain ⟨u,v,a,b,c,d⟩ := pair k m
  obtain ⟨x,hx,f⟩ := drift e t h u
  obtain ⟨y,hy,g⟩ := drift e (-t) (by simpa using h) v
  rw [a] at f
  rw [b] at g
  have eq : x = y := by
    apply mul_left_cancel₀ (show (3:ℝ)^(k+1+m) ≠ 0 by positivity)
    linarith
  subst y
  exact ⟨u,v,x,a,b,c,hx,hy⟩

def Safe (k m : ℕ) (e : ℝ) :=
  ∀ u v : List Bool, ∀ y, u.length = k+m → v.length = k+m →
    reaches e u y → reaches e v y → u.take k = v.take k

theorem sharp (k m : ℕ) (e : ℝ) :
    Safe (k+1) m e ↔ 2 * gain (k+1+m) * e < 3^m+1 := by
  refine ⟨fun safe => ?_,fun h u v y a b c d => recover _ _ e y u v a b c d h⟩
  by_contra! large
  have p : 0 < 2 * gain (k+1+m) := by
    have g := one_lt_pow₀ (by norm_num : (1:ℝ) < 3) (show k+1+m ≠ 0 by omega)
    unfold gain
    linarith
  let t := (3^m+1) / (2 * gain (k+1+m))
  have h : |t| ≤ e := by
    rw [abs_of_pos (by unfold t; positivity : 0 < t)]
    exact (div_le_iff₀ p).mpr (by linarith)
  obtain ⟨u,v,y,a,b,c,d,f⟩ := collision k m t e h (mul_div_cancel₀ _ p.ne')
  exact c (safe u v y a b d f)

theorem uniform (k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∀ m, Safe (k+1) m e) ↔ e ≤ 1 / 3^(k+1+1) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 3^(k+1+1)),pow_succ]
  constructor
  · intro h
    by_contra! large
    have p : 0 < e * (3^(k+1)*3) - 1 := by linarith
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((3*e+1)/(e * (3^(k+1)*3) - 1))
      (by norm_num : (1:ℝ) < 3)
    rw [div_lt_iff₀ p] at hm
    have a := (sharp k m e).mp (h m)
    simp only [gain,pow_add (3:ℝ) (k+1) m] at a
    linarith
  · intro h m
    apply (sharp k m e).mpr
    have a := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 3^m by positivity)
    simp only [gain,pow_add (3:ℝ) (k+1) m]
    linarith

end DeepThought.SuffixNoise
