import SilentShift
namespace DeepThought.SilentPrecision
open DeepThought.SilentShift
noncomputable section

def X (v h : Tape) (k : ℤ) := (frame v h k).1

theorem recursion (v h : Tape) (k : ℤ) :
    X v h k = digit (v k) + digit (h k)/4 + X v h (k+1)/16 := by
  have a (s : Tape) (i : ℤ) : (state s i).1 = digit (s i) + (state s (i+1)).1 / 4 := by
    simpa [state,add_assoc,add_comm,add_left_comm] using head (fun j => s (i+j))
  unfold X frame
  rw [a (weave v h) (2*k),a (weave v h) (2*k+1),show 2*k+1+1 = 2*(k+1) by ring]
  have l : weave v h (2*k) = v k := by simp [weave]
  have r : weave v h (2*k+1) = h k := by
    rw [weave,ite_eq_right (by omega),show (2*k+1)/2=k by omega]
  rw [l,r]
  ring

theorem limit (f : ℕ → ℝ) (bounded : ∀ n, f n ≤ 1)
    (step : ∀ n, f n ≤ 3/16 + f (n+1)/16) : f 0 ≤ 1/5 := by
  by_contra! bad
  have grow (n : ℕ) : (n+1:ℝ)*(f 0 - 1/5) ≤ f n - 1/5 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [step n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr bad.le)]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(f 0 - 1/5))
  rw [div_lt_iff₀ (by linarith : 0 < f 0 - 1/5)] at hn
  linarith [grow n,bounded n]

theorem spread (v h g : Tape) (k : ℤ) : X v h k - X v g k ≤ 1/5 := by
  have u := limit (fun n => X v h (k+n) - X v g (k+n)) (by
    intro n
    exact sub_le_iff_le_add.mpr (by
      have a : X v h (k+n) ≤ 1 := (box _ _).1.2
      have b : 0 ≤ X v g (k+n) := (box _ _).1.1
      linarith)) (by
    intro n
    rw [recursion v h (k+n),recursion v g (k+n)]
    simp only [Nat.cast_succ,← add_assoc,digit]
    split_ifs <;> linarith)
  simpa using u

theorem extremes (v h g : Tape) (k : ℤ) (a : ∀ n : ℕ, h (k+n) = true)
    (b : ∀ n : ℕ, g (k+n) = false) : X v h k - X v g k = 1/5 := by
  have u := limit (fun n => 2/5 - (X v h (k+n) - X v g (k+n))) (by
    intro n
    linarith [spread v g h (k+n)]) (by
    intro n
    rw [recursion v h (k+n),recursion v g (k+n),a,b]
    simp only [Nat.cast_succ,← add_assoc]
    norm_num [digit]
    linarith)
  simp only [Nat.cast_zero,add_zero] at u
  exact le_antisymm (spread v h g k) (by linarith)

def gap (n : ℕ) : ℝ := 7/40 * (1/16:ℝ)^n

theorem immediate (v h g : Tape) (k : ℤ) (a : h k = true) (b : g k = false) :
    7/40 ≤ X v h k - X v g k := by
  rw [recursion v h k,recursion v g k,a,b]
  norm_num [digit]
  linarith [spread v g h (k+1)]

theorem separate (v h g : Tape) (k : ℤ) (n : ℕ) (ne : h (k+n) ≠ g (k+n)) :
    gap n ≤ |X v h k - X v g k| := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at ne
    unfold gap
    rw [pow_zero,mul_one]
    cases a : h k <;> cases b : g k
    · exact False.elim (ne (a.trans b.symm))
    · exact le_trans (immediate v g h k b a) (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact le_trans (immediate v h g k a b) (le_abs_self _)
    · exact False.elim (ne (a.trans b.symm))
  | succ n ih =>
    by_cases e : h k = g k
    · have z := ih (k+1) (by rw [show k+1+n = k+↑(n+1) by push_cast; ring]; exact ne)
      rw [recursion v h k,recursion v g k,e,add_sub_add_left_eq_sub,← sub_div,abs_div]
      rw [gap,pow_succ,← mul_assoc,← div_eq_mul_one_div]
      norm_num
      unfold gap at z
      linarith
    · have p : gap (n+1) ≤ 7/40 := mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
      apply p.trans
      cases a : h k <;> cases b : g k
      · exact False.elim (e (a.trans b.symm))
      · exact le_trans (immediate v g h k b a) (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact le_trans (immediate v h g k a b) (le_abs_self _)
      · exact False.elim (e (a.trans b.symm))

theorem attain (v : Tape) (n : ℕ) :
    ∃ h g : Tape, h n ≠ g n ∧ X v h 0 - X v g 0 = gap n := by
  let h : Tape := fun j => decide (j = n)
  let g : Tape := fun j => decide (j > n)
  refine ⟨h,g,by simp [h,g],?_⟩
  have z := extremes v g h (n+1) (by intro m; simp [g]; omega)
    (by intro m; simp [h]; omega)
  have base : X v h n - X v g n = gap 0 := by
    rw [recursion v h n,recursion v g n]
    norm_num [digit,h,g,gap] at z ⊢
    linarith
  suffices u : ∀ m : ℕ, ∀ k : ℤ, k+m = n → X v h k - X v g k = gap m from
    u n 0 (by simp)
  intro m
  induction m with
  | zero =>
    intro k e
    simp at e
    exact e.symm ▸ base
  | succ m ih =>
    intro k e
    have a : h k = g k := by simp [h,g]; omega
    rw [recursion v h k,recursion v g k,a,add_sub_add_left_eq_sub,← sub_div,ih (k+1) (by omega)]
    unfold gap
    rw [pow_succ]
    ring

def Decodes (v : Tape) (n : ℕ) (r : ℝ) :=
  ∃ D : ℝ → Bool, ∀ (h : Tape) (x : ℝ), |x-X v h 0| < r → D x = h n

theorem sharp (v : Tape) (n : ℕ) (r : ℝ) : Decodes v n r ↔ r ≤ gap n / 2 := by
  classical
  constructor
  · rintro ⟨D,ok⟩
    by_contra! bad
    obtain ⟨h,g,ne,e⟩ := attain v n
    have p : 0 < gap n := by unfold gap; positivity
    let x := (X v h 0 + X v g 0)/2
    have a := ok h x (by unfold x; rw [abs_lt]; constructor <;> linarith)
    have b := ok g x (by unfold x; rw [abs_lt]; constructor <;> linarith)
    exact ne (a.symm.trans b)
  · intro good
    refine ⟨fun x => decide (∃ h : Tape, h n = true ∧ |x-X v h 0| < r),?_⟩
    intro h x hx
    cases e : h n
    · apply decide_eq_false
      rintro ⟨g,t,hg⟩
      have u := separate v h g 0 n (by simp [e,t])
      rw [abs_lt] at hx hg
      exact (not_lt.mpr u) (by rw [abs_lt]; constructor <;> linarith)
    · exact decide_eq_true ⟨h,e,hx⟩

theorem trade (v : Tape) (n : ℕ) (r : ℝ) :
    Decodes v (n+1) r ↔ Decodes v n (16*r) := by
  rw [sharp,sharp,gap,gap,pow_succ]
  constructor <;> intro w <;> linarith
end
end DeepThought.SilentPrecision
