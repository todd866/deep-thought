import AnalogProgram
namespace DeepThought.Excursion
open AnalogProgram MajorityProgram
noncomputable section

def path (x : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => cell (path x q n) (q (n+1) - q n)

theorem barrier (q x : ℝ) (hq : 0 ≤ q) (hs : q^2 ≤ 3)
    (hx : q < x) (hu : x ≤ 3) : q < f x := by
  have l : 0 < 27 - x^2 - x*q - q^2 := by
    nlinarith [sq_nonneg (x-q),show x^2 ≤ 9 by nlinarith]
  unfold f
  linarith [mul_pos (sub_pos.mpr hx) l, mul_nonneg hq (sub_nonneg.mpr hs)]

theorem track (q : ℕ → ℝ) (h : ∀ n, 0 ≤ q n ∧ (q n)^2 ≤ 3)
    (n : ℕ) : q n < path 3 q n ∧ path 3 q n ≤ 3 := by
  induction n with
  | zero => rw [path]; exact ⟨by nlinarith [(h 0).2], le_rfl⟩
  | succ n ih =>
    have a := barrier _ _ (h n).1 (h n).2 ih.1 ih.2
    rw [path]
    unfold cell clip
    exact ⟨lt_max_of_lt_right (lt_min (by nlinarith [(h (n+1)).2]) (by linarith)),
      max_le (by norm_num) (min_le_left _ _)⟩

def protects (D : ℝ) := ∀ q : ℕ → ℝ, (∀ n, 0 ≤ q n ∧ q n ≤ D) →
  ∀ n, 0 < path 3 q n

/-- The unforced trajectory eventually has a pre-clipping response below D. -/
theorem approach (D : ℝ) (hd : 0 ≤ D) (hs : 3 < D^2) :
    ∃ n, f (path 3 (fun _ => 0) n) < D := by
  let x := path 3 (fun _ => 0)
  have law (n : ℕ) : x (n+1) = max (-3) (min 3 (f (x n))) := by
    simp [x,path,cell,clip]
  by_contra! bad
  have above (n : ℕ) : D ≤ f (x n) := bad n
  have d : D ≤ 3 := by
    have z := above 0
    norm_num [x,path,f] at z
    linarith
  have large (n : ℕ) : D ≤ x n := by
    cases n with
    | zero => exact d
    | succ k => rw [law]; exact le_max_of_le_right (le_min d (above k))
  let δ := D*(D^2-3)/24
  have dp : 0 < δ := by unfold δ; exact div_pos (mul_pos (by nlinarith) (by linarith)) (by norm_num)
  have bound (n : ℕ) : x n ≤ 3 - n*δ := by
    induction n with
    | zero => norm_num [x,path]
    | succ n ih =>
      have a := large n
      have b : D^2 ≤ x n ^ 2 := by nlinarith
      have c := mul_le_mul a (sub_le_sub_right b 3) (by linarith) (by linarith : 0 ≤ x n)
      have t : -3 ≤ min 3 (f (x n)) := le_min (by norm_num) (by linarith [above n])
      rw [law,max_eq_right t,Nat.cast_succ]
      apply le_trans (min_le_right _ _)
      unfold f
      unfold δ at *
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (3/δ)
  rw [div_lt_iff₀ dp] at hn
  linarith [large n,bound n]

def dropAt (D : ℝ) (k n : ℕ) : ℝ := if n ≤ k then D else 0

theorem quiet (D : ℝ) (k n : ℕ) (h : n ≤ k) :
    path 3 (dropAt D k) n = path 3 (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (by omega)]
    simp [dropAt,h,show n ≤ k by omega]

theorem thresholdSq (D : ℝ) (hd : 0 ≤ D) : protects D ↔ D^2 ≤ 3 := by
  constructor
  · intro ok
    by_contra! hs
    obtain ⟨k,hk⟩ := approach D hd hs
    have a := ok (dropAt D k) (by intro n; unfold dropAt; split <;> simp [hd]) (k+1)
    rw [path,quiet D k k le_rfl] at a
    simp only [dropAt, Nat.not_succ_le_self, ite_false, le_refl, ite_true,cell,clip] at a
    exact (not_lt_of_ge (max_le (by norm_num) (le_trans (min_le_right _ _) (by linarith)))) a
  · intro hs q h n
    exact lt_of_le_of_lt (h n).1 (track q (by
      intro k
      exact ⟨(h k).1,by nlinarith [(h k).1,(h k).2]⟩) n).1

def fast (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0
def slow (n : ℕ) : ℝ := |((n % 6 : ℕ) : ℝ) - 3|

theorem alternating (n : ℕ) : 0 < path 3 fast n := by
  apply (thresholdSq 1 (by norm_num)).mpr (by norm_num) fast _ n
  intro k
  unfold fast
  split <;> norm_num

theorem blocked : path 3 slow 3 < 0 := by
  norm_num [path,slow,cell,clip,f,max_def,min_def]

theorem opposite (x D : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    path (-x) (fun k => D - q k) n = -path x q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih,show D - q (n+1) - (D - q n) = -(q (n+1) - q n) by ring,oddCell]

def saturated (p : Bank) (i : Input) : ℝ := if p i then 3 else -3

theorem program (p : Bank) (q : Input → ℕ → ℝ) (D : ℝ)
    (hd : 0 ≤ D) (hs : D^2 ≤ 3) (h : ∀ i n, 0 ≤ q i n ∧ q i n ≤ D)
    (n : ℕ) : read (fun i => bit (path (saturated p i) (q i) n)) = p := by
  funext i
  rw [lookup]
  have ok := (thresholdSq D hd).mpr hs
  unfold saturated
  cases b : p i with
  | true => simp [bit, ok (q i) (h i) n]
  | false =>
    have a := ok (fun k => D - q i k) (by intro k; constructor <;> linarith [(h i k).1,(h i k).2]) n
    have v := opposite 3 D (fun k => D - q i k) n
    simp only [sub_sub_cancel] at v
    simp [bit,v, a.le]

variable {J : Type} [Fintype J]
def total (w : J → ℝ) (z : J → ℕ → ℝ) (n : ℕ) := ∑ j, w j * z j n

theorem population (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ z : J → ℕ → ℝ, (∀ j n, 0 ≤ z j n ∧ z j n ≤ 1) →
       ∀ n, 0 < path 3 (total w z) n) ↔ (∑ j, w j)^2 ≤ 3 := by
  let D := ∑ j, w j
  have hd : 0 ≤ D := Finset.sum_nonneg (fun j _ => hw j)
  constructor
  · intro ok
    by_contra! hs
    obtain ⟨k,hk⟩ := approach D hd hs
    have a := ok (fun _ => dropAt 1 k)
      (by intro j n; unfold dropAt; split <;> norm_num) (k+1)
    have eq : total w (fun _ => dropAt 1 k) = dropAt D k := by
      funext n
      by_cases t : n ≤ k <;> simp [total,dropAt,t,D]
    rw [eq,path,quiet D k k le_rfl] at a
    simp only [dropAt,Nat.not_succ_le_self,ite_false,le_refl,ite_true,cell,clip] at a
    exact (not_lt_of_ge (max_le (by norm_num) (le_trans (min_le_right _ _) (by linarith)))) a
  · intro hs z hz
    apply (thresholdSq D hd).mpr hs
    intro n
    exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hz j n).1),
      Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hw j) (hz j n).2)⟩

/-- One sinusoidal disturbance per coordinate, at arbitrary initial phases. -/
def wave (b ω φ : ℝ) (n : ℕ) :=
  b * (1 + Real.sin (n * ω + φ - ω/2))

theorem increment (b ω φ : ℝ) (n : ℕ) :
    wave b ω φ (n+1) - wave b ω φ n =
      2*b*Real.sin (ω/2)*Real.cos (n*ω+φ) := by
  unfold wave
  rw [Nat.cast_succ,← mul_sub,add_sub_add_left_eq_sub,Real.sin_sub_sin]
  rw [show ((n + 1:ℝ)*ω + φ - ω/2 - (n*ω+φ-ω/2))/2 = ω/2 by ring,
      show ((n + 1:ℝ)*ω + φ - ω/2 + (n*ω+φ-ω/2))/2 = n*ω+φ by ring]
  ring

theorem waves (b ω φ : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (cap : (∑ j, 2*b j)^2 ≤ 3) (x : ℕ → ℝ) (start : x 0 = 3)
    (law : ∀ n : ℕ, x (n+1) = cell (x n)
      (∑ j, 2*b j*Real.sin (ω j/2)*Real.cos (n*ω j+φ j))) (n : ℕ) : 0 < x n := by
  let q := fun k => ∑ j, wave (b j) (ω j) (φ j) k
  have eq : x n = path 3 q n := by
    induction n with
    | zero => exact start
    | succ k ih =>
      rw [law,ih,path]
      unfold q
      rw [← Finset.sum_sub_distrib]
      simp only [increment]
  rw [eq]
  have hd : 0 ≤ ∑ j, 2*b j := Finset.sum_nonneg (fun j _ => by linarith [hb j])
  apply (thresholdSq _ hd).mpr cap q _ n
  intro k
  constructor
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hb j) (by linarith [Real.neg_one_le_sin ((k:ℝ)*ω j+φ j-ω j/2)])
  · apply Finset.sum_le_sum
    intro j _
    unfold wave
    nlinarith [mul_nonneg (hb j) (sub_nonneg.mpr (Real.sin_le_one ((k:ℝ)*ω j+φ j-ω j/2)))]

end
end DeepThought.Excursion
