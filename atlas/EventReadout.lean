import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MixedProbe

namespace DeepThought.EventReadout
open Real MixedProbe ContinuousPulse CosineWindow PairedLoop ThreeSite
noncomputable section

def P (t : ℝ) (i : Fin 2) := intensity (mp (4/5) (3/5)) i t
def N (t : ℝ) (i : Fin 2) := intensity (mm (4/5) (3/5)) i t
def diff (x : Fin 2 → ℝ) := x 0 - x 1
def ε : ℝ := 1/8000000
def fits (x y : Fin 2 → ℝ) := ∀ i, |y i - x i| ≤ ε

def read (y : Fin 2 → ℝ) : Option Bool :=
  if 2*ε < diff y then some true else if diff y < -2*ε then some false else none

theorem positive_gap (t : ℝ) :
    diff (P t) = (48/25)*common t*plus t := by
  norm_num [diff,P,intensity,mp,mix,oppositeP,same,paired,orbit,mode,drive,common,plus]
  ring

theorem negative_gap (t : ℝ) :
    diff (N t) = -(48/25)*common t*minusAmp t := by
  norm_num [diff,N,intensity,mm,mix,oppositeM,same,paired,orbit,mode,drive,common,minusAmp]
  ring

theorem ordered (t : ℝ) (ht : 0 ≤ t) (tu : t ≤ 1/20) :
    0 ≤ common t ∧ 0 ≤ plus t ∧ 0 ≤ minusAmp t := by
  have h (a b : ℝ) (ab : a ≤ b) (ub : b ≤ 5) : 0 ≤ (wave a t - wave b t)/3 := by
    have r : √b ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have u : √b * t ≤ π := by
      have e := mul_le_mul r tu ht (by norm_num : (0:ℝ) ≤ 3)
      linarith [Real.two_le_pi]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      u (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ab) ht))) (by norm_num)
  exact ⟨h 2 (7/2) (by norm_num) (by norm_num),h 1 4 (by norm_num) (by norm_num),
    h 2 5 (by norm_num) (by norm_num)⟩

theorem noise {x y : Fin 2 → ℝ} (h : fits x y) :
    diff x - 2*ε ≤ diff y ∧ diff y ≤ diff x + 2*ε := by
  obtain ⟨a,b⟩ := abs_le.mp (h 0)
  obtain ⟨c,d⟩ := abs_le.mp (h 1)
  unfold diff
  constructor <;> linarith

theorem safe (t : ℝ) (ht : 0 ≤ t) (tu : t ≤ 1/20) (y : Fin 2 → ℝ) :
    (fits (P t) y → read y ≠ some false) ∧ (fits (N t) y → read y ≠ some true) := by
  obtain ⟨x,p,m⟩ := ordered t ht tu
  constructor
  · intro h
    have e := (noise h).1
    rw [positive_gap] at e
    have z : ¬diff y < -2*ε := by linarith [mul_nonneg x p]
    unfold read; rw [ite_eq_right z]; split <;> simp
  · intro h
    have e := (noise h).2
    rw [negative_gap] at e
    have z : ¬2*ε < diff y := by linarith [mul_nonneg x m]
    simp [read,z]

theorem margins (t : ℝ) (ht : 1/25 ≤ t) (tu : t ≤ 1/20) :
    4*ε < diff (P t) ∧ diff (N t) < -4*ε := by
  have h (k : ℝ) (a : 0 ≤ k) (b : k ≤ 5) :=
    abs_le.mp (coarse k t a b (by linarith) tu)
  have lo : 1/625 ≤ t^2 := by nlinarith
  have x : 38/100000 ≤ common t := by
    unfold common
    linarith [(h 2 (by norm_num) (by norm_num)).1, (h (7/2) (by norm_num) (by norm_num)).2]
  have p : 79/100000 ≤ plus t := by
    unfold plus
    linarith [(h 1 (by norm_num) (by norm_num)).1, (h 4 (by norm_num) (by norm_num)).2]
  have m : 79/100000 ≤ minusAmp t := by
    unfold minusAmp
    linarith [(h 2 (by norm_num) (by norm_num)).1, (h 5 (by norm_num) (by norm_num)).2]
  rw [positive_gap,negative_gap]
  unfold ε
  constructor
  · linarith only [mul_le_mul x p (by norm_num) (by linarith)]
  · linarith only [mul_le_mul x m (by norm_num) (by linarith)]

theorem decisive (t : ℝ) (ht : 1/25 ≤ t) (tu : t ≤ 1/20) (y : Fin 2 → ℝ) :
    (fits (P t) y → read y = some true) ∧ (fits (N t) y → read y = some false) := by
  obtain ⟨a,b⟩ := margins t ht tu
  unfold read
  constructor
  · intro h
    exact ite_eq_left (by linarith [(noise h).1])
  · intro h
    have z := (noise h).2
    rw [ite_eq_right (by linarith [show 0 ≤ ε by unfold ε; norm_num]), ite_eq_left (by linarith)]

theorem sharp (δ : ℝ) (small : δ < 2*ε) :
    ∃ y, fits (P 0) y ∧ fits (N 0) y ∧ δ < diff y ∧ read y = none := by
  have zeroP (i : Fin 2) : P 0 i = 0 := by
    simp [P,intensity,(mp (4/5) (3/5)).start,PulseReturn.launch]
  have zeroN (i : Fin 2) : N 0 i = 0 := by
    simp [N,intensity,(mm (4/5) (3/5)).start,PulseReturn.launch]
  refine ⟨fun i => if i = 0 then ε else -ε,?_,?_,?_,?_⟩
  · intro i; rw [zeroP]; fin_cases i <;> norm_num [ε]
  · intro i; rw [zeroN]; fin_cases i <;> norm_num [ε]
  · norm_num [diff]; linarith
  · norm_num [read,diff,ε]

abbrev Sample := Fin 2 → ℝ

def record : List Sample → Option Bool
  | [] => none
  | y :: ys => match read y with
    | none => record ys
    | some b => some b

def signal (b : Bool) := if b then P else N

theorem first_write (b : Bool) (before : List Sample) (y : Sample) (after : List Sample)
    (prior : ∀ x ∈ before, ∃ t, 0 ≤ t ∧ t ≤ 1/20 ∧ fits (signal b t) x)
    (hit : ∃ t, 1/25 ≤ t ∧ t ≤ 1/20 ∧ fits (signal b t) y) :
    record (before ++ y :: after) = some b := by
  induction before with
  | nil =>
    obtain ⟨t,a,u,h⟩ := hit
    have e : read y = some b := by
      cases b
      · exact (decisive t a u y).2 h
      · exact (decisive t a u y).1 h
    simp [record,e]
  | cons x xs ih =>
    obtain ⟨t,a,u,h⟩ := prior x (by simp)
    have e : read x ≠ some (!b) := by
      cases b
      · exact (safe t a u x).2 h
      · exact (safe t a u x).1 h
    have tail := ih (fun z hz => prior z (by simp [hz]))
    cases r : read x with
    | none => simp [record,r,tail]
    | some c =>
      have eq : c = b := by cases c <;> cases b <;> simp_all
      simp [record,r,eq]

end
end DeepThought.EventReadout
