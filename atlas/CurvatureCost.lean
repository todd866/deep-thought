import CurvatureTable
noncomputable section
namespace DeepThought.CurvatureCost
open CurvatureTable

abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ} {γ : ℝ}

def robust (γ : ℝ) (u : Fin n → ℝ) (v : Word n → ℝ) (h : Fin n → Word n → ℝ) :=
  ∀ i w, if w i then γ ≤ u i * v w - h i w ^ 2 else u i * v w - h i w ^ 2 ≤ -γ

def positives (w : Word n) : ℝ := ∑ i, if w i then (1:ℝ) else 0

def toll (γ : ℝ) (i : Fin n) (w : Word n) :=
  if w i = false ∧ ∃ j, w j = true then 2*γ else 0

def share (i j : Fin n) (w : Word n) : ℝ :=
  if w i = false ∧ w j = true then 1 / positives w else 0

def swapWord (i j : Fin n) : Equiv.Perm (Word n) :=
  ⟨fun w k => w (Equiv.swap i j k),fun w k => w (Equiv.swap i j k),
    by intro w; funext k; simp,by intro w; funext k; simp⟩

theorem swapCount (i j : Fin n) (w : Word n) :
    positives (swapWord i j w) = positives w :=
  Equiv.sum_comp (Equiv.swap i j) (fun k => if w k then (1:ℝ) else 0)

theorem swapShare (i j : Fin n) (w : Word n) :
    share j i (swapWord i j w) = share i j w := by
  unfold share
  rw [swapCount]
  simp [swapWord]

theorem mass (i : Fin n) (w : Word n) :
    (∑ j, share i j w) = if w i = false ∧ ∃ j, w j = true then 1 else 0 := by
  by_cases a : w i = false
  · by_cases b : ∃ j, w j = true
    · have k : 0 < positives w := by
        obtain ⟨j,h⟩ := b
        exact Finset.sum_pos' (fun l _ => by split <;> norm_num)
          ⟨j,Finset.mem_univ j,by simp [h]⟩
      simp only [share,a,true_and,ite_eq_left b]
      have e : (∑ j, if w j then 1/positives w else 0) = positives w / positives w := by
        conv => rhs; lhs; unfold positives
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp
      exact e.trans (div_self k.ne')
    · push Not at b
      simp [share,a,b]
  · simp [share,a]

variable {u : Fin n → ℝ} {v : Word n → ℝ} {h : Fin n → Word n → ℝ}

theorem pairCost (pos : 0 < γ) (ok : robust γ u v h) (i j : Fin n)
    (w z : Word n) (a : w i = false) (b : w j = true)
    (c : z i = true) (d : z j = false) : 4*γ ≤ h i w ^ 2 + h j z ^ 2 := by
  have f := ok i w
  have g := ok j w
  have k := ok i z
  have l := ok j z
  simp only [a,b,c,d,Bool.false_eq_true,ite_false,ite_true] at f g k l
  have m : γ ≤ u j*v w := by nlinarith
  have o : γ ≤ u i*v z := by nlinarith
  have all (r : Fin n) : 0 < u r * v (fun _ => true) := by
    have t := ok r (fun _ => true)
    simp at t
    nlinarith
  have same : 0 < u i*u j := by
    have p := mul_pos (all i) (all j)
    exact pos_of_mul_pos_left (show 0 < u i*u j * (v (fun _ => true))^2 by
      convert p using 1; ring) (sq_nonneg _)
  have p : 0 < u i*v w := by
    apply pos_of_mul_pos_left _ (le_of_lt (pos.trans_le m))
    convert mul_pos same (sq_pos_of_ne_zero (right_ne_zero_of_mul (pos.trans_le m).ne')) using 1
    ring
  have prod : γ*γ ≤ (u i*v w)*(u j*v z) := by
    convert mul_le_mul m o pos.le (pos.trans_le m).le using 1
    ring
  have e : 0 ≤ (u i*v w - γ)^2 := sq_nonneg _
  have t : 2*γ ≤ u i*v w + u j*v z := by
    apply le_of_mul_le_mul_left _ p
    nlinarith
  linarith

def debt (γ : ℝ) (h : Fin n → Word n → ℝ) (i j : Fin n) (w : Word n) :=
  share i j w * (h i w ^ 2 - 2*γ)

theorem paired (pos : 0 < γ) (ok : robust γ u v h) (i j : Fin n) (w : Word n) :
    0 ≤ debt γ h i j w + debt γ h j i (swapWord i j w) := by
  unfold debt
  rw [swapShare,← mul_add]
  unfold share
  split
  · next e =>
      have nn : 0 ≤ positives w := Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
      apply mul_nonneg (by positivity)
      have k := pairCost pos ok i j w (swapWord i j w) e.1 e.2
        (by simp [swapWord,e.2]) (by simp [swapWord,e.1])
      linarith
  · simp

theorem balance (pos : 0 < γ) (ok : robust γ u v h) :
    0 ≤ ∑ i, ∑ j, ∑ w, debt γ h i j w := by
  have p (i j : Fin n) : 0 ≤ (∑ w, debt γ h i j w) + ∑ w, debt γ h j i w := by
    rw [← Equiv.sum_comp (swapWord i j) (debt γ h j i),← Finset.sum_add_distrib]
    exact Finset.sum_nonneg (fun w _ => paired pos ok i j w)
  have a := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => p i j))
  simp only [Finset.sum_add_distrib] at a
  rw [Finset.sum_comm (f := fun i j => ∑ w, debt γ h j i w)] at a
  linarith

theorem total (pos : 0 < γ) (ok : robust γ u v h) :
    (∑ i : Fin n, ∑ w, toll γ i w) ≤ ∑ i, ∑ w, h i w ^ 2 := by
  have b := balance pos ok
  have e (i : Fin n) : (∑ j, ∑ w, debt γ h i j w) ≤ ∑ w, (h i w ^ 2 - toll γ i w) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    unfold debt toll
    rw [← Finset.sum_mul,mass]
    split <;> simp [sq_nonneg]
  have k := b.trans (Finset.sum_le_sum (fun i _ => e i))
  simp only [Finset.sum_sub_distrib] at k
  exact sub_nonneg.mp k

def invert (n : ℕ) : Equiv.Perm (Word n) :=
  ⟨fun w i => !(w i),fun w i => !(w i),by intro w; ext; simp,by intro w; ext; simp⟩

theorem rowCost (γ : ℝ) (i : Fin n) :
    (∑ w, toll γ i w) = γ*(2^n-2) := by
  let blank : Word n := fun _ => false
  let charge (w : Word n) : ℝ := if w i then 0 else 2*γ
  have pair (w : Word n) : charge w + charge (invert n w) = 2*γ := by
    cases e : w i <;> simp [charge,invert,e]
  have c := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => pair w)
  rw [Finset.sum_add_distrib,Equiv.sum_comp (invert n) charge] at c
  have card : Fintype.card (Word n) = 2^n := by simp [Word]
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at c
  have t (w : Word n) : toll γ i w = charge w - (if w = blank then 2*γ else 0) := by
    by_cases e : w = blank
    · subst w; simp [blank,toll,charge]
    have a : ∃ j, w j = true := by
      by_contra! h
      exact e (funext fun j => by simp [blank,h j])
    cases k : w i <;> simp [toll,charge,e,k,a]
  simp_rw [t,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ blank)]
  linarith

theorem minimum (pos : 0 < γ) (ok : robust γ u v h) :
    n * (γ*(2^n-2)) ≤ ∑ i, ∑ w, h i w ^ 2 := by
  have t := total pos ok
  simpa [rowCost] using t

theorem attained (n : ℕ) (pos : 0 < γ) :
    ∃ (u : Fin n → ℝ) (v : Word n → ℝ) (h : Fin n → Word n → ℝ),
      robust γ u v h ∧ (∑ i, ∑ w, h i w ^ 2) = n * (γ*(2^n-2)) := by
  refine ⟨fun _ => 1,fun w => if ∃ j, w j = true then γ else -γ,
    fun i w => √(toll γ i w),?_,?_⟩
  · intro i w
    rw [Real.sq_sqrt (by unfold toll; split <;> positivity : 0 ≤ toll γ i w)]
    by_cases b : ∃ j, w j = true
    · cases e : w i <;> simp [e,toll,b]; linarith
    · have a : w i = false := by by_contra! k; exact b ⟨i,by simpa using k⟩
      simp [a,toll,b]
  · have a (i : Fin n) (w : Word n) : 0 ≤ toll γ i w := by
      unfold toll; split <;> positivity
    simp [Real.sq_sqrt (a _ _),rowCost]

/-- Even restricting the observer to one-yes contexts forces a large peak. -/
def single (j : Fin n) : Word n := fun i => decide (i = j)

theorem peak (pos : 0 < γ) (ok : robust γ u v h) (hn : 0 < n) :
    ∃ j, 2*γ*((n:ℝ)-1) ≤ ∑ i, h i (single j)^2 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have bound (j i : Fin n) :
      4*γ - (if i = j then 4*γ else 0) ≤ h i (single j)^2 + h j (single i)^2 := by
    by_cases e : i = j
    · subst i; rw [ite_eq_left rfl,sub_self]; positivity
    rw [ite_eq_right e,sub_zero]
    exact pairCost pos ok i j _ _ (by simp [single,e]) (by simp [single])
      (by simp [single]) (by simp [single,Ne.symm e])
  have a (j : Fin n) :
      (n:ℝ)*(4*γ)-4*γ ≤ (∑ i, h i (single j)^2) + ∑ i, h j (single i)^2 := by
    have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound j i)
    simpa [Finset.sum_sub_distrib,Finset.sum_add_distrib] using k
  have all := Finset.sum_le_sum (s := Finset.univ) (fun j _ => a j)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun j i => h j (single i)^2)] at all
  by_contra! small
  have b := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => small j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all b
  linarith

theorem peakBound (pos : 0 < γ) (hn : 0 < n) (w : Word n) :
    (∑ i, (√(toll γ i w))^2) ≤ 2*γ*((n:ℝ)-1) := by
  have a (i : Fin n) : 0 ≤ toll γ i w := by unfold toll; split <;> positivity
  simp only [Real.sq_sqrt (a _)]
  by_cases b : ∃ j, w j = true
  · obtain ⟨j,hj⟩ := b
    have e (i : Fin n) : toll γ i w ≤ 2*γ - (if i = j then 2*γ else 0) := by
      by_cases z : i = j
      · subst i; simp [toll,hj]
      rw [ite_eq_right z,sub_zero]
      unfold toll
      split <;> linarith
    have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
    simp [Finset.sum_sub_distrib] at t
    linarith
  · have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [toll,b,and_false,ite_false,Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (by linarith)

end DeepThought.CurvatureCost
