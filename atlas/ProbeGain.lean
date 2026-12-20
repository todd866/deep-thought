import Mathlib
noncomputable section
namespace DeepThought.ProbeGain

-- Three possible initial positions. Weight coordinates follow the known drift.
abbrev W := Fin 3 → ℝ
def Unit (w : W) := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1

-- A transcript is compatible with silence iff both replies lie in [-ε,ε].
-- Detection succeeds iff every such transcript excludes every unit pulse.
def Detect (ε : ℝ) (w : W) (v : ℝ → W) :=
  ∀ i t u, |t| ≤ ε → |u| ≤ ε → |t-w i| ≤ ε → ε < |u-v t i|

def Adaptive (ε : ℝ) := ∃ w v, Unit w ∧ (∀ t, Unit (v t)) ∧ Detect ε w v
def Fixed (ε : ℝ) := ∃ w v, Unit w ∧ Unit v ∧ Detect ε w (fun _ => v)

theorem midpoint {ε a : ℝ} (h : |a| ≤ 2*ε) :
    |a/2| ≤ ε ∧ |a/2-a| ≤ ε := by
  rw [abs_le] at h
  rw [abs_le,abs_le]; constructor <;> constructor <;> linarith

theorem last {ε : ℝ} {w : W} {v : ℝ → W} (h : Detect ε w v)
    (i : Fin 3) (t : ℝ) (ht : |t| ≤ ε) (hi : |t-w i| ≤ ε) :
    2*ε < |v t i| := by
  by_contra! e
  exact (h i t _ ht (midpoint e).1 hi).not_ge (midpoint e).2

theorem single {ε : ℝ} (he : 0 ≤ ε) (big : 1 ≤ 8*ε^2) {w : W} (hw : Unit w)
    {i j : Fin 3} (hi : 2*ε < |w i|) (hj : 2*ε < |w j|) : i = j := by
  have f (a : ℝ) (h : 2*ε < |a|) : 4*ε^2 < a^2 := by
    nlinarith [sq_abs a]
  have a := f _ hi
  have b := f _ hj
  unfold Unit at hw
  fin_cases i <;> fin_cases j <;> norm_num at a b ⊢ <;>
    nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]

theorem clash {ε : ℝ} (he : 0 ≤ ε) (big : 1 ≤ 8*ε^2) {w : W} {v : ℝ → W}
    (hv : ∀ t, Unit (v t)) (h : Detect ε w v)
    {i j : Fin 3} (ne : i ≠ j) {t : ℝ} (ht : |t| ≤ ε)
    (hi : |t-w i| ≤ ε) (hj : |t-w j| ≤ ε) : False :=
  ne (single he big (hv t) (last h i t ht hi) (last h j t ht hj))

theorem fixedThreshold {ε : ℝ} (he : 0 ≤ ε) : Fixed ε ↔ 8*ε^2 < 1 := by
  constructor
  · rintro ⟨w,v,hw,hv,h⟩
    by_contra! big
    have a (i : Fin 3) : 2*ε < |w i| ∨ 2*ε < |v i| := by
      by_cases b : 2*ε < |w i|
      · exact Or.inl b
      · have e := midpoint (le_of_not_gt b)
        exact Or.inr (last h i _ e.1 e.2)
    rcases a 0 with p|p <;> rcases a 1 with q|q <;> rcases a 2 with r|r <;>
      first | exact (by decide : (0:Fin 3) ≠ 1) (single he big hw p q)
            | exact (by decide : (0:Fin 3) ≠ 2) (single he big hw p r)
            | exact (by decide : (1:Fin 3) ≠ 2) (single he big hw q r)
            | exact (by decide : (0:Fin 3) ≠ 1) (single he big hv p q)
            | exact (by decide : (0:Fin 3) ≠ 2) (single he big hv p r)
            | exact (by decide : (1:Fin 3) ≠ 2) (single he big hv q r)
  · intro b
    obtain ⟨r,hr,lt⟩ := exists_between (show 2*ε < Real.sqrt (1/2) by
      rw [Real.lt_sqrt (by positivity)]; linarith)
    have u : r^2 ≤ 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    refine ⟨![r,r,0],![0,0,r],by norm_num [Unit]; nlinarith [sq_abs r,abs_nonneg r],by norm_num [Unit]; nlinarith [sq_abs r,abs_nonneg r],?_⟩
    intro i t z ht hz hi
    rw [abs_le] at ht hz hi
    fin_cases i <;> norm_num at hi ⊢ <;> first | exfalso; linarith | exact lt_of_lt_of_le (by linarith) (neg_le_abs _)


theorem adaptiveThreshold {ε : ℝ} (he : 0 ≤ ε) : Adaptive ε ↔ 6*ε^2 < 1 := by
  constructor
  · rintro ⟨w,v,hw,hv,h⟩
    by_contra! bad
    have big : 1 ≤ 8*ε^2 := by nlinarith
    have pair (i j : Fin 3) (ne : i ≠ j) : 2*ε^2 < w i^2 + w j^2 := by
      by_contra! small
      apply clash he big hv h ne (t := (w i+w j)/2)
      all_goals
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (w i+w j),sq_nonneg (w i-w j)]
    have weak (i : Fin 3) : |w i| ≤ 2*ε := by
      have wi : w i ^ 2 ≤ 4*ε^2 := by
        unfold Unit at hw
        fin_cases i <;> norm_num <;> nlinarith [pair 0 1 (by decide),pair 1 2 (by decide),
          pair 0 2 (by decide)]
      rw [abs_le]; constructor <;> nlinarith
    have sep (i j : Fin 3) (ne : i ≠ j) : (w i < 0 ↔ 0 ≤ w j) := by
      have a := abs_le.mp (weak i)
      have b := abs_le.mp (weak j)
      constructor
      · intro hi; by_contra! hj
        apply clash he big hv h ne (t := -ε) <;> rw [abs_le] <;> constructor <;> linarith
      · intro hj; by_contra! hi
        apply clash he big hv h ne (t := ε) <;> rw [abs_le] <;> constructor <;> linarith
    have x := sep 0 1 (by decide)
    have y := sep 1 2 (by decide)
    have z := sep 2 0 (by decide)
    simp only [← not_lt] at x y z
    tauto
  · intro b
    obtain ⟨r,hr,lt⟩ := exists_between (show ε < Real.sqrt (1/6) by
      rw [Real.lt_sqrt he]; linarith)
    have u : r^2 ≤ 1/6 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6)]
    let v : ℝ → W := fun t => if 0 ≤ t then ![0,1,0] else ![0,0,1]
    refine ⟨![2*r,r,-r],v,by norm_num [Unit]; nlinarith,?_,?_⟩
    · intro t; unfold v; split <;> norm_num [Unit]
    intro i t z ht hz hi
    have l : 2*ε < 1 := by nlinarith
    rw [abs_le] at ht hz hi
    have win : ε < |z-1| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
    fin_cases i <;> norm_num at hi ⊢
    · exfalso; linarith
    · simpa [v,show 0 ≤ t by linarith] using win
    · simpa [v,show ¬ 0 ≤ t by linarith] using win


-- Only the first probe is restricted. The second may still use either sign.
def OneSided (ε : ℝ) := ∃ w v, Unit w ∧ (∀ i, 0 ≤ w i) ∧
  (∀ t, Unit (v t)) ∧ Detect ε w v

theorem oneSidedThreshold {ε : ℝ} (he : 0 ≤ ε) : OneSided ε ↔ 8*ε^2 < 1 := by
  constructor
  · rintro ⟨w,v,hw,pos,hv,h⟩
    apply (fixedThreshold he).mp
    refine ⟨w,v ε,hw,hv ε,?_⟩
    intro i t z ht hz hi
    apply h i ε z (by rw [abs_of_nonneg he]) hz
    rw [abs_le] at ht hi ⊢
    constructor <;> linarith [pos i]
  · intro b
    obtain ⟨r,hr,lt⟩ := exists_between (show 2*ε < Real.sqrt (1/2) by
      rw [Real.lt_sqrt (by positivity)]; linarith)
    have u : r^2 ≤ 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    refine ⟨![r,r,0],fun _ => ![0,0,r],by norm_num [Unit]; nlinarith,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro t; norm_num [Unit]; nlinarith [sq_abs r,abs_nonneg r]
    intro i t z ht hz hi
    rw [abs_le] at ht hz hi
    fin_cases i <;> norm_num at hi ⊢ <;> first | exfalso; linarith | exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem exampleGap : Adaptive (2/5) ∧ ¬ Fixed (2/5) ∧ ¬ OneSided (2/5) := by
  rw [adaptiveThreshold (by norm_num),fixedThreshold (by norm_num),oneSidedThreshold (by norm_num)]
  norm_num

end DeepThought.ProbeGain
