import ProbeScale
noncomputable section
namespace DeepThought.ProbeBits
open Finset ProbeScale
variable {S : Finset ℕ} {k d : ℕ}

-- An arbitrary Boolean encoder may be chosen at each node. Each child
-- contains all locations compatible with its bit when silence is possible.
def CanBit : ℕ → Finset ℕ → Prop
  | 0, S => S = ∅
  | d+1, S => ∃ (w : ℕ → ℝ) (q : ℝ → Bool) (T : Bool → Finset ℕ),
    (∑ i ∈ S, w i ^ 2) ≤ 1 ∧
    (∀ t, |t| ≤ 1/10 → CanBit d (T (q t))) ∧
    ∀ t, |t| ≤ 1/10 → ∀ i ∈ S, ∀ u, |u-w i| ≤ 1/10 → q u = q t → i ∈ T (q t)

def Cap (d k : ℕ) := ∀ S, CanBit d S ↔ S.card ≤ k
def nextSize (k : ℕ) := k + max 24 (min k 49)

theorem bound (c : Cap d k) (h : CanBit (d+1) S) : S.card ≤ nextSize k := by
  obtain ⟨w,q,T,b,recH,cover⟩ := h
  have small (t : ℝ) (ht : |t| ≤ 1/10) := (c _).mp (recH t ht)
  have lim : Limits S w (1/10) k := by
    intro t ht
    apply le_trans _ (small t ht)
    apply card_le_card
    intro i hi
    exact cover t ht i (mem_filter.mp hi).1 t (mem_filter.mp hi).2 rfl
  have l : S.card ≤ k+49 := by
    by_cases a : k < S.card
    · have u := (lower (by norm_num) lim a).trans_le b
      have v : (cost S.card k : ℝ) < 100 := by linarith
      have z : cost S.card k < 100 := by exact_mod_cast v
      unfold cost at z; omega
    · omega
  unfold nextSize
  by_cases split : ∃ t, |t| ≤ 1/10 ∧ q t ≠ q 0
  · obtain ⟨t,ht,ne⟩ := split
    have sub : S ⊆ T (q t) ∪ T (q 0) := by
      intro i hi
      by_cases e : q (w i) = q t
      · exact mem_union_left _ (cover t ht i hi _ (by simp) e)
      · have eq : q (w i) = q 0 := by revert e ne; cases q t <;> cases q 0 <;> cases q (w i) <;> decide
        exact mem_union_right _ (cover 0 (by norm_num) i hi _ (by simp) eq)
    have y := (card_le_card sub).trans (card_union_le _ _)
    have x := small t ht
    have z := small 0 (by norm_num)
    omega
  · push Not at split
    let A := S \ T (q 0)
    have e : A.card ≤ 24 := by
      by_contra! big
      have u : A.card * (1/25:ℝ) < ∑ i ∈ A, w i ^ 2 := by
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
        intro i hi
        obtain ⟨s,ne⟩ := mem_sdiff.mp hi
        have v : 1/5 < |w i| := by
          by_contra! a
          have z := abs_le.mp a
          exact ne (cover 0 (by norm_num) i s (w i/2)
            (by rw [abs_le]; constructor <;> linarith)
            (split _ (by rw [abs_le]; constructor <;> linarith)))
        nlinarith [sq_abs (w i)]
      have sm : (∑ i ∈ A, w i ^ 2) ≤ ∑ i ∈ S, w i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      have r : (25:ℝ) ≤ A.card := by exact_mod_cast big
      linarith
    have s := small 0 (by norm_num)
    have f : S ⊆ A ∪ T (q 0) := by intro i hi; simp [A,hi]
    have y := (card_le_card f).trans (card_union_le _ _)
    omega


theorem sumPart {A : Finset ℕ} (sub : A ⊆ S) (x : ℝ) :
    (∑ i ∈ S, if i ∈ A then x else 0) = A.card * x := by
  rw [← sum_filter,show S.filter (fun i => i ∈ A) = A from by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => sub hi)]
  simp

theorem alarm (c : Cap d k) (h : S.card ≤ k+24) : CanBit (d+1) S := by
  obtain ⟨A,a,ca⟩ := exists_subset_card_eq (Nat.sub_le S.card k) (s := S)
  let w : ℕ → ℝ := fun i => if i ∈ A then 201/1000 else 0
  refine ⟨w,fun t => decide (1/10 < t),fun _ => S \ A,?_,?_,?_⟩
  · have l : (A.card:ℝ) ≤ 24 := by exact_mod_cast (show A.card ≤ 24 by omega)
    simp only [w,ite_pow,zero_pow (by decide : 2 ≠ 0),sumPart a]
    linarith
  · intro t _
    apply (c _).mpr
    rw [card_sdiff_of_subset a]; omega
  · intro t ht i hi u hu e
    refine mem_sdiff.mpr ⟨hi,fun ai => ?_⟩
    simp only [w,ite_eq_left ai] at hu
    have x : 1/10 < u := by linarith [(abs_le.mp hu).1]
    have y : ¬ 1/10 < t := by linarith [(abs_le.mp ht).2]
    simp only [x,y,decide_true,decide_false] at e; contradiction

theorem route (c : Cap d k) (h : S.card ≤ k + min k 49) : CanBit (d+1) S := by
  obtain ⟨A,a,ca⟩ := exists_subset_card_eq (Nat.sub_le S.card k) (s := S)
  have r : S.card-k ≤ (S \ A).card := by rw [card_sdiff_of_subset a]; omega
  obtain ⟨B,b,cb⟩ := exists_subset_card_eq r
  let w : ℕ → ℝ := fun i => if i ∈ A then 101/1000 else if i ∈ B then -101/1000 else 0
  let T : Bool → Finset ℕ := fun bit => if bit then S \ B else S \ A
  refine ⟨w,fun t => decide (0 ≤ t),T,?_,?_,?_⟩
  · have part (i : ℕ) : w i ^ 2 ≤ (if i ∈ A then (101/1000:ℝ)^2 else 0) +
        (if i ∈ B then (101/1000:ℝ)^2 else 0) := by
      unfold w; split_ifs <;> norm_num
    apply (sum_le_sum (s := S) (fun i _ => part i)).trans
    rw [sum_add_distrib,sumPart a,sumPart (b.trans sdiff_subset)]
    have l : (A.card:ℝ) ≤ 49 := by exact_mod_cast (show A.card ≤ 49 by omega)
    rw [cb,← ca]; linarith
  · intro t _
    apply (c _).mpr
    unfold T
    split
    · rw [card_sdiff_of_subset (b.trans sdiff_subset)]; omega
    · rw [card_sdiff_of_subset a]; omega
  · intro t _ i hi u hu e
    rw [← e]
    by_cases sign : 0 ≤ u
    · simp only [T,sign,decide_true,ite_true]
      refine mem_sdiff.mpr ⟨hi,fun bi => ?_⟩
      simp only [w,ite_eq_right (mem_sdiff.mp (b bi)).2,ite_eq_left bi] at hu
      linarith [(abs_le.mp hu).2]
    · simp only [T,sign,decide_false,Bool.false_eq_true,ite_false]
      refine mem_sdiff.mpr ⟨hi,fun ai => ?_⟩
      simp only [w,ite_eq_left ai] at hu
      linarith [(abs_le.mp hu).1]

theorem advanceBit (c : Cap d k) : Cap (d+1) (nextSize k) := by
  intro S
  refine ⟨bound c,fun h => ?_⟩
  unfold nextSize at h
  by_cases a : S.card ≤ k+24
  · exact alarm c a
  · exact route c (by omega)

theorem count (d : ℕ) : Cap (d+3) (96+49*d) := by
  induction d with
  | zero =>
    have z : Cap 0 0 := by intro S; simp [CanBit]
    exact advanceBit (advanceBit (advanceBit z))
  | succ n ih =>
    have u := advanceBit ih
    rw [show nextSize (96+49*n) = 96+49*(n+1) by unfold nextSize; omega] at u
    exact u

theorem thousandBit (h : S.card = 1000) (d : ℕ) : CanBit d S ↔ 22 ≤ d := by
  have z : Cap 0 0 := by intro A; simp [CanBit]
  match d with
  | 0 => rw [z S,h]; decide
  | 1 => rw [advanceBit z S,h]; decide
  | 2 => rw [advanceBit (advanceBit z) S,h]; decide
  | n+3 => rw [count n S,h]; omega


theorem gap (S : Finset ℕ) (n : ℕ) :
    (Can (1/10) (n+3) S ∧ ¬ CanBit (n+3) S) ↔
      96+49*n < S.card ∧ S.card ≤ 109+49*n := by
  rw [count n S,tenth (n+1) S]
  omega

end DeepThought.ProbeBits
