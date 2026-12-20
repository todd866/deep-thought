import PhaseProbe

namespace DeepThought.PhaseCantor
open DeepThought.PhaseBranch DeepThought.PhaseSilent DeepThought.PhaseDriver
open DeepThought.PhaseProbe DeepThought.PhaseWordFlow DeepThought.PhaseOrbitLaw
open Filter Topology
noncomputable section

theorem agreement (w v : Word) (k : ℕ) (n : ℤ)
    (h : ∀ i : ℤ, |i-n| < (k : ℤ) → w i = v i) :
    |line w n - line v n| ≤ (1/16:ℝ)^k := by
  induction k generalizing n with
  | zero =>
    have u := (good w n).1
    have t := (good v n).1
    unfold safe at *
    rw [abs_le,pow_zero]
    constructor <;> linarith
  | succ k ih =>
    have a := abs_le.mp (ih (n-1) (fun i hi => h i (by rw [abs_lt] at hi ⊢; omega)))
    have b := abs_le.mp (ih (n+1) (fun i hi => h i (by rw [abs_lt] at hi ⊢; omega)))
    rw [abs_le,(good w n).2,(good v n).2,h n (by simp),pow_succ]
    unfold rule
    split <;> constructor <;> linarith [show 0 < (1/16:ℝ)^k by positivity]

theorem continuousLine (n : ℤ) : Continuous (fun w => line w n) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/16:ℝ) < 1)
  have localEq (i : ℤ) : ∀ᶠ v : Word in 𝓝 w, v i = w i :=
    (continuous_apply i : Continuous (fun v : Word => v i)).continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (w i), x = w i by simp [nhds_discrete])
  have e := (eventually_all_finset (Finset.Icc (n-k) (n+k))).mpr (fun i _ => localEq i)
  filter_upwards [e] with v hv
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (agreement v w k n (fun i hi => hv i (Finset.mem_Icc.mpr (by rw [abs_lt] at hi; omega)))) hk

theorem continuousSeed : Continuous seed := by
  unfold seed frame left side
  have a := continuousLine 0
  have b := continuousLine (0-1)
  fun_prop

theorem embedding : IsEmbedding seed :=
  (continuousSeed.isClosedEmbedding PhaseProbe.injective).isEmbedding

theorem compact : IsCompact (Set.range seed) := isCompact_range continuousSeed

theorem separation {w v : Word} (n : ℤ) (h : w n ≠ v n) :
    2/25 ≤ dist (sample (seed w) n) (sample (seed v) n) := by
  rw [sample,sample,seed,seed,blocks (good w),blocks (good v),Prod.dist_eq]
  apply le_max_of_le_right
  change 2/25 ≤ dist (line w n) (line v n)
  rw [Real.dist_eq]
  have a := fast (good w) n
  have b := fast (good v) n
  cases e : w n <;> cases f : v n <;> simp_all only [ne_eq,not_true_eq_false,
    Bool.false_eq_true,Bool.true_eq_false,forall_const,IsEmpty.forall_iff,and_true,true_and]
  all_goals linarith [le_abs_self (line w n - line v n),neg_le_abs (line w n - line v n)]

def insertBits (w : Word) (k m : ℕ) (b : Fin m → Bool) : Word :=
  fun i => if h : (k:ℤ) ≤ i ∧ i < (k:ℤ)+m then b ⟨(i-k).toNat, by omega⟩ else w i

theorem readBit (w : Word) (k m : ℕ) (b : Fin m → Bool) (j : Fin m) :
    insertBits w k m b ((k:ℤ)+j) = b j := by
  unfold insertBits
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp)

/-- An entire binary tree of futures starts inside an exponentially small ball. -/
theorem nearby (w : Word) (k m : ℕ) (b : Fin m → Bool) :
    dist (seed (insertBits w k m b)) (seed w) ≤ (1/16:ℝ)^k := by
  have h (n : ℤ) (hn : n ≤ 0) :=
    agreement (insertBits w k m b) w k n (fun i hi => by
      rw [abs_lt] at hi
      exact dite_eq_right (by omega : ¬ ((k:ℤ) ≤ i ∧ i < (k:ℤ)+m)))
  have a := h 0 (by norm_num)
  have c := h (0-1) (by norm_num)
  rw [seed,seed,Prod.dist_eq,max_le_iff]
  refine ⟨?_,by simpa [frame,Real.dist_eq] using a⟩
  simp only [frame,left,side,Real.dist_eq]
  rw [abs_le] at a c ⊢
  constructor <;> linarith [show 0 < (1/16:ℝ)^k by positivity]

theorem diverge (w : Word) (k m : ℕ) {b c : Fin m → Bool} (h : b ≠ c) :
    ∃ j : Fin m, 2/25 ≤ dist (sample (seed (insertBits w k m b)) ((k:ℤ)+j))
      (sample (seed (insertBits w k m c)) ((k:ℤ)+j)) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact ⟨j,separation _ (by rw [readBit,readBit]; exact hj)⟩

end
end DeepThought.PhaseCantor
