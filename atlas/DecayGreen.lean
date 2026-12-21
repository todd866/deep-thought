import DecayIntervals
namespace DeepThought.DecayGreen
open Finset DeepThought.DecayIntervals
noncomputable section

def inc (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i+1 => f (i+1) - f i

theorem recover (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), inc f i = f k := by
  induction k with
  | zero => simp [inc]
  | succ k ih => rw [sum_range_succ,ih,inc]; ring

def flag (N l r i : ℕ) : ℝ := if l ≤ i ∧ i+r ≤ N then 1 else 0

theorem segment (N l r : ℕ) (s : ℕ → ℤ) :
    ∑ i ∈ range (N+1), flag N l r i * (s i : ℝ) =
      ∑ i ∈ range (N+1-r-l), (s (l+i) : ℝ) := by
  have e : (range (N+1)).filter (fun i => l ≤ i ∧ i+r ≤ N) = Ico l (N+1-r) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp only [flag,ite_mul,one_mul,zero_mul,← sum_filter,e,sum_Ico_eq_sum_range]

theorem rectangle (N i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (f g : ℕ → ℝ) (d : ℝ) :
    (∑ l ∈ range (N+1), ∑ r ∈ range (N+1),
      d * inc f l * inc g r * (flag N l r i * flag N l r j)) =
      d * f (min i j) * g (N-max i j) := by
  have A : (range (N+1)).filter (fun l => l ≤ min i j) = range (min i j+1) := by
    ext l
    simp only [mem_filter,mem_range]
    omega
  have B : (range (N+1)).filter (fun r => r ≤ N-max i j) = range (N-max i j+1) := by
    ext r
    simp only [mem_filter,mem_range]
    omega
  have prod (l r : ℕ) : d * inc f l * inc g r * (flag N l r i * flag N l r j) =
      d * (if l ≤ min i j then inc f l else 0) *
        (if r ≤ N-max i j then inc g r else 0) := by
    unfold flag
    split_ifs <;> first | omega | ring
  simp only [prod,← mul_sum,← sum_filter,B,recover,← sum_mul,A]

def quad (N : ℕ) (K : ℕ → ℕ → ℝ) (s : ℕ → ℤ) : ℝ :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), K i j * ((s i : ℝ) * s j)

def kernel (N : ℕ) (f g : ℕ → ℝ) (d : ℝ) (i j : ℕ) :=
  d * f (min i j) * g (N-max i j)

theorem expand (N : ℕ) (f g : ℕ → ℝ) (d : ℝ) (s : ℕ → ℤ) :
    quad N (kernel N f g d) s =
    ∑ l ∈ range (N+1), ∑ r ∈ range (N+1), d * inc f l * inc g r *
      (∑ i ∈ range (N+1-r-l), (s (l+i) : ℝ))^2 := by
  let I := range (N+1)
  let A := fun (x y : ℕ × ℕ) => d * inc f y.1 * inc g y.2 *
    (flag N y.1 y.2 x.1 * flag N y.1 y.2 x.2) * ((s x.1 : ℝ) * s x.2)
  calc
    _ = ∑ x ∈ I ×ˢ I, ∑ y ∈ I ×ˢ I, A x y := by
      rw [sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [sum_product]
      simp only [A,I,← sum_mul,kernel,rectangle N i j (mem_range.mp hi |> Nat.le_of_lt_succ)
        (mem_range.mp hj |> Nat.le_of_lt_succ)]
    _ = ∑ y ∈ I ×ˢ I, ∑ x ∈ I ×ˢ I, A x y := sum_comm
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro r _
      rw [sum_product,← segment,pow_two,sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      unfold A
      ring

theorem least (N : ℕ) (f g : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (u : ∀ i, 0 ≤ inc f i) (v : ∀ i, 0 ≤ inc g i)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) :
    quad N (kernel N f g d) alt ≤ quad N (kernel N f g d) s := by
  rw [expand,expand]
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hd (u l)) (v r))
  exact_mod_cast optimal s h l (N+1-r-l)

def seq (b d e : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => e/b
  | k+2 => (d*seq b d e (k+1) - b*seq b d e k)/b

theorem increasing {b d e : ℝ} (p : 0 < b) (q : 2*b < d) (t : b < e) (k : ℕ) :
    0 < seq b d e k ∧ seq b d e k < seq b d e (k+1) := by
  induction k with
  | zero => simp only [seq]; exact ⟨one_pos,(one_lt_div p).mpr t⟩
  | succ k ih =>
    have z := ih.1.trans ih.2
    exact ⟨z,growing b d _ _ p q z ih.2⟩

theorem positiveInc {b d e : ℝ} (p : 0 < b) (q : 2*b < d) (t : b < e) (k : ℕ) :
    0 < inc (seq b d e) k := by
  cases k with
  | zero => simp [inc,seq]
  | succ k => exact sub_pos.mpr (increasing p q t k).2

structure Green (N : ℕ) (b d e : ℝ) (H : ℕ → ℕ → ℝ) : Prop where
  symmetric : ∀ i j, i ≤ N → j ≤ N → H i j = H j i
  reflected : ∀ i j, i ≤ N → j ≤ N → H i j = H (N-j) (N-i)
  corner : 0 < H 0 0
  start : ∀ j, 0 < j → j ≤ N → e * H 0 j = b * H 1 j
  interior : ∀ i j, i+1 < j → j ≤ N →
    d * H (i+1) j - b * H i j = b * H (i+2) j

variable {N : ℕ} {b d e : ℝ} {H : ℕ → ℕ → ℝ}

theorem column (A : Green N b d e H) (p : 0 < b) (i j : ℕ) (l : i ≤ j) (u : j ≤ N) :
    H i j = seq b d e i * H 0 j := by
  induction i using Nat.twoStepInduction with
  | zero => simp [seq]
  | one =>
    rw [seq,div_mul_eq_mul_div, A.start j (by omega) u,mul_div_cancel_left₀ _ p.ne']
  | more i ih kh =>
    rw [seq,div_mul_eq_mul_div,sub_mul,mul_assoc,mul_assoc b,← ih (by omega),← kh (by omega),
      A.interior i j (by omega) u,mul_div_cancel_left₀ _ p.ne']

theorem factor (A : Green N b d e H) (p : 0 < b) (i j : ℕ) (l : i ≤ N) (u : j ≤ N) :
    H i j = kernel N (seq b d e) (seq b d e) (H 0 N) i j := by
  have upper (x y : ℕ) (m : x ≤ y) (k : y ≤ N) :
      H x y = H 0 N * seq b d e x * seq b d e (N-y) := by
    rw [column A p x y m k,A.reflected 0 y (by omega) k,Nat.sub_zero,
      column A p (N-y) N (by omega) le_rfl]
    ring
  unfold kernel
  rcases le_total i j with f|f
  · rw [min_eq_left f,max_eq_right f,upper i j f u]
  · rw [min_eq_right f,max_eq_left f,A.symmetric i j l u,upper j i f l]

theorem cornerPositive (A : Green N b d e H) (p : 0 < b) (q : 2*b < d) (t : b < e) : 0 < H 0 N := by
  have z := column A p N N le_rfl le_rfl
  rw [A.reflected N N le_rfl le_rfl,Nat.sub_self] at z
  by_contra! m
  exact (mul_nonpos_of_nonneg_of_nonpos (increasing p q t N).1.le m).not_gt (z ▸ A.corner)

theorem quadFactor (A : Green N b d e H) (p : 0 < b) (r : ℕ → ℤ) : quad N H r = quad N (kernel N (seq b d e) (seq b d e) (H 0 N)) r := by
  apply sum_congr rfl
  intro i l
  apply sum_congr rfl
  intro j u
  rw [factor A p i j (by simpa using l) (by simpa using u)]

theorem greenMinimum (A : Green N b d e H) (p : 0 < b) (q : 2*b < d) (t : b < e)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) : quad N H alt ≤ quad N H s := by
  have c := (cornerPositive A p q t).le
  have eq := quadFactor A p
  rw [eq,eq s]
  exact least _ _ _ _ c (fun i => (positiveInc p q t i).le) (fun i => (positiveInc p q t i).le) s h

theorem strict (N : ℕ) (f g : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (u : ∀ i, 0 < inc f i) (v : ∀ i, 0 < inc g i)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) (l : i < N)
    (tie : s i = s (i+1)) :
    quad N (kernel N f g c) alt < quad N (kernel N f g c) s := by
  rw [expand,expand]
  have step (j k : ℕ) :
      c * inc f j * inc g k * (∑ m ∈ range (N+1-k-j), (alt (j+m) : ℝ))^2 ≤
      c * inc f j * inc g k * (∑ m ∈ range (N+1-k-j), (s (j+m) : ℝ))^2 := by
    apply mul_le_mul_of_nonneg_left _ (mul_pos (mul_pos hc (u j)) (v k)).le
    exact_mod_cast optimal s h j (N+1-k-j)
  apply sum_lt_sum (fun j _ => sum_le_sum (fun k _ => step j k))
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  apply sum_lt_sum (fun k _ => step i k)
  refine ⟨N-(i+1),mem_range.mpr (by omega),?_⟩
  apply mul_lt_mul_of_pos_left _ (mul_pos (mul_pos hc (u i)) (v _))
  rw [show N+1-(N-(i+1))-i = 2 by omega]
  have z : alt (i+1) = -alt i := by simp [alt,pow_succ]
  rcases h i with a|a <;> norm_num [Finset.sum_range_succ,z,← tie,a]

theorem uniquePattern (N : ℕ) (f g : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (u : ∀ i, 0 < inc f i) (v : ∀ i, 0 < inc g i)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1)
    (eq : quad N (kernel N f g c) alt = quad N (kernel N f g c) s) :
    ∀ i ≤ N, s i = s 0 * alt i := by
  intro i l
  induction i with
  | zero => simp [alt]
  | succ i ih =>
    have ne : s i ≠ s (i+1) := fun e => (strict N f g c hc u v s h i l e).ne eq
    have t := h i
    have r := h (i+1)
    have k : s (i+1) = -s i := by omega
    rw [k,ih (by omega)]
    simp [alt,pow_succ]

theorem greenUnique (A : Green N b d e H) (p : 0 < b) (q : 2*b < d) (t : b < e)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) (eq : quad N H alt = quad N H s) :
    ∀ i ≤ N, s i = s 0 * alt i := by
  rw [quadFactor A p alt,quadFactor A p s] at eq
  exact uniquePattern N _ _ _ (cornerPositive A p q t) (positiveInc p q t) (positiveInc p q t) s h eq

end
end DeepThought.DecayGreen
