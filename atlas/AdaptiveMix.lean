import Mathlib

namespace DeepThought.AdaptiveMix
noncomputable section

variable {ι : Type}

def orient (a x : ℝ) := if a < 0 then -x else x

def decode [DecidableEq ι] (h : ι) (m s : ι → ℝ) (ε : ℝ) (i : ι) :=
  if i = h then m h else s i - m h - ε

lemma mix (a x : ℝ) : |a+x| = abs (|a| + orient a x) := by
  unfold orient
  split
  · rename_i h
    rw [abs_of_neg h,show -a + -x = -(a+x) by ring,abs_neg]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

lemma scalar (a x m s ε : ℝ) (he : 0 ≤ ε) (hr : |m-a| ≤ ε)
    (hx : |x| ≤ m+ε) (hs : abs (s - |a+x|) ≤ ε) :
    |(s-m-ε)-x| ≤ 3*ε := by
  obtain ⟨l,r⟩ := abs_le.mp hr
  obtain ⟨i,j⟩ := abs_le.mp hx
  rcases le_total 0 (a+x) with h|h
  · rw [abs_of_nonneg h] at hs
    obtain ⟨g,k⟩ := abs_le.mp hs
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonpos h] at hs
    obtain ⟨g,k⟩ := abs_le.mp hs
    rw [abs_le]; constructor <;> linarith

theorem adaptive [DecidableEq ι] (x m s : ι → ℝ) (h : ι) (ε : ℝ) (he : 0 ≤ ε)
    (best : ∀ i, m i ≤ m h) (single : ∀ i, abs (m i - |x i|) ≤ ε)
    (pairs : ∀ i, i ≠ h → abs (s i - |x h+x i|) ≤ ε) :
    ∀ i, |decode h m s ε i - orient (x h) (x i)| ≤ 3*ε := by
  intro i
  unfold decode
  split
  · rename_i hi
    subst i
    have e : orient (x h) (x h) = |x h| := by
      unfold orient
      split
      · exact (abs_of_neg (by assumption)).symm
      · exact (abs_of_nonneg (le_of_not_gt (by assumption))).symm
    rw [e]
    exact (single h).trans (by linarith)
  · rename_i hi
    apply scalar |x h| _ _ _ _ he (single h)
    · have e : |orient (x h) (x i)| = |x i| := by unfold orient; split <;> simp
      rw [e]
      linarith [(abs_le.mp (single i)).1,best i]
    · rw [← mix]
      exact pairs i hi

theorem commonSign (a : ℝ) (x : ι → ℝ) :
    (∀ i, orient a (x i) = x i) ∨ (∀ i, orient a (x i) = -x i) := by
  by_cases h : a < 0
  · exact Or.inr (by simp [orient,h])
  · exact Or.inl (by simp [orient,h])

theorem choose [Fintype ι] [Nonempty ι] (m : ι → ℝ) : ∃ h, ∀ i, m i ≤ m h := by
  obtain ⟨h,_,e⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  exact ⟨h,fun i => e i (Finset.mem_univ _)⟩

-- Even arbitrary pair weights cannot sense the relative sign of an omitted pair.
theorem missingPair [DecidableEq ι] (i j : ι) (h : i ≠ j) :
    ∃ x y : ι → ℝ, x ≠ y ∧ x ≠ -y ∧ (∀ k, |x k| = |y k|) ∧
      ∀ p q : ι, ¬(p=i ∧ q=j) → ¬(p=j ∧ q=i) →
        ∀ a b : ℝ, |a*x p + b*x q| = |a*y p + b*y q| := by
  let x := fun k => if k=i then (1:ℝ) else if k=j then 1 else 0
  let y := fun k => if k=i then (1:ℝ) else if k=j then -1 else 0
  refine ⟨x,y,?_,?_,?_,?_⟩
  · intro he
    have z := congrFun he j
    norm_num [x,y,h.symm] at z
  · intro he
    have z := congrFun he i
    norm_num [x,y] at z
  · intro k
    unfold x y
    split_ifs <;> norm_num
  · intro p q h1 h2 a b
    by_cases g : p = j ∨ q = j
    · have e : x p = -y p ∧ x q = -y q := by
        unfold x y
        split_ifs <;> norm_num <;> grind
      rw [e.1,e.2,show a * -y p + b * -y q = -(a*y p + b*y q) by ring,abs_neg]
    · simp [x,y,not_or.mp g |>.1,not_or.mp g |>.2]

-- A signed sum can be formed by an invertible, norm-preserving two-mode operation.
def mixPair (a b : ℝ) := ((a+b)/Real.sqrt 2,(a-b)/Real.sqrt 2)

theorem reversible (a b : ℝ) :
    mixPair (mixPair a b).1 (mixPair a b).2 = (a,b) ∧
    (mixPair a b).1^2 + (mixPair a b).2^2 = a^2+b^2 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [mixPair,Prod.mk.injEq,div_pow,e]
  constructor
  · constructor <;> field_simp <;> rw [e] <;> ring
  · ring

-- If the sum is measured in the normalised output units, rescale its error too.
theorem normalized [DecidableEq ι] (x m s : ι → ℝ) (h : ι) (ε : ℝ) (he : 0 ≤ ε)
    (best : ∀ i, m i ≤ m h) (single : ∀ i, abs (m i - |x i|) ≤ ε)
    (pairs : ∀ i, i ≠ h → abs (s i - |(mixPair (x h) (x i)).1|) ≤ ε) :
    ∀ i, |decode h m (fun j => Real.sqrt 2*s j) ε i - orient (x h) (x i)| ≤
      (2+Real.sqrt 2)*ε := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have en : 0 ≤ Real.sqrt 2*ε := mul_nonneg hp.le he
  intro i
  unfold decode
  split
  · rename_i hi
    subst i
    have e : orient (x h) (x h) = |x h| := by
      unfold orient
      split
      · exact (abs_of_neg (by assumption)).symm
      · exact (abs_of_nonneg (le_of_not_gt (by assumption))).symm
    rw [e]
    linarith [single h]
  · rename_i hi
    have e : |orient (x h) (x i)| = |x i| := by unfold orient; split <;> simp
    have h1 := (abs_le.mp (single i)).1
    have h2 := best i
    obtain ⟨l,r⟩ := abs_le.mp (single h)
    have hx : |orient (x h) (x i)| ≤ m h + ε := by linarith
    obtain ⟨u,v⟩ := abs_le.mp hx
    have h3 := pairs i hi
    simp only [mixPair,abs_div,abs_of_pos hp] at h3
    rw [mix] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hp.le
    nth_rw 1 [← abs_of_pos hp] at h4
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp.ne'] at h4
    obtain ⟨g,k⟩ := abs_le.mp h4
    rcases le_total 0 (|x h|+orient (x h) (x i)) with b|b
    · rw [abs_of_nonneg b] at g k
      rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonpos b] at g k
      rw [abs_le]; constructor <;> linarith

def fits (ε b : ℝ) :=
  abs (3*ε - |2*ε|) ≤ ε ∧ abs (3*ε - |b|) ≤ ε ∧ abs (3*ε - |4*ε|) ≤ ε ∧
  abs (3*ε - |2*ε+b|) ≤ ε ∧ abs (5*ε - |2*ε+4*ε|) ≤ ε

-- Ignore the reference coordinate itself: the other two already force the bound.
def misses (ε b y z : ℝ) :=
  3*ε ≤ max |y-b| |z-4*ε| ∧ 3*ε ≤ max |y+b| |z+4*ε|

theorem sharp (ε : ℝ) (he : 0 < ε) (y z : ℝ) :
    fits ε (2*ε) ∧ fits ε (-4*ε) ∧
    (misses ε (2*ε) y z ∨ misses ε (-4*ε) y z) := by
  have a : |2*ε| = 2*ε := abs_of_pos (by positivity)
  have b : |4*ε| = 4*ε := abs_of_pos (by positivity)
  have c : |2*ε+4*ε| = 2*ε+4*ε := abs_of_pos (by positivity)
  refine ⟨?_,?_,?_⟩
  · unfold fits
    rw [a,b,c,show 2*ε+2*ε = 4*ε by ring,b]
    simp only [abs_le]
    repeat' apply And.intro
    all_goals linarith
  · unfold fits
    rw [a,b,c,show -4*ε = -(4*ε) by ring,abs_neg,b,
      show 2*ε + -(4*ε) = -(2*ε) by ring,abs_neg,a]
    simp only [abs_le]
    repeat' apply And.intro
    all_goals linarith
  · by_contra! h
    simp only [misses,not_and_or,not_le,max_lt_iff,abs_lt] at h
    rcases h with ⟨h1,h2⟩
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> linarith

end
end DeepThought.AdaptiveMix
