import PhaseMixing

namespace DeepThought.PhaseTemporalMask
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseRewire DeepThought.PhaseOneStep DeepThought.PhaseMixing
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
theorem linear (σ : Equiv.Perm ι) (a b : Col ι) (i : ι) :
    PhaseOneStep.next σ a b i = a (σ i) + jump σ b i := by
  simp only [PhaseOneStep.next,jump,Pi.add_apply,Pi.sub_apply]
  abel

theorem incoming (σ : Equiv.Perm ι) (x : ι → Word) (k : ℕ) (n : ℤ)
    (hn : 1 ≤ n) (i : ι) : (network σ ^ k) x i n = x i (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,tail σ _ n hn,ih _ (by omega)]
    congr 1
    omega

def supply (σ : Equiv.Perm ι) {k : ℕ} (u : Fin k → Col ι) (x : ι → Word) :=
  ∀ t : Fin k, ∀ i, digit (x i (1+t.val)) = u t ((σ ^ (t.val+1)) i)

theorem response (σ : Equiv.Perm ι) (x : ι → Word) {k : ℕ} (u : Fin k → Col ι)
    (h : supply σ u x) (i : ι) :
    column ((network σ ^ k) x) i = (column x + jump σ (∑ t, u t)) ((σ ^ k) i) := by
  induction k generalizing i with
  | zero => simp [jump]
  | succ k ih =>
    have a : supply σ (fun t : Fin k => u t.castSucc) x := fun t => h t.castSucc
    have b (j : ι) : digit ((network σ ^ k) x j 1) = u (Fin.last k) ((σ ^ (k+1)) j) := by
      rw [incoming σ x k 1 le_rfl]
      exact h (Fin.last k) j
    have c : (σ ^ (k+1)) (σ i) = σ ((σ ^ (k+1)) i) := by
      change ((σ ^ (k+1)) * σ) i = (σ * (σ ^ (k+1))) i
      rw [← pow_succ,← pow_succ']
    rw [pow_succ',Equiv.Perm.mul_apply,actual,linear,ih _ a,Fin.sum_univ_castSucc,
      PhaseOneStep.add]
    simp only [jump,Pi.add_apply,b,c]
    rw [pow_succ σ k,Equiv.Perm.mul_apply]
    abel

omit [DecidableEq ι] [Fintype ι] in
theorem completion {k : ℕ} (u : Fin k → Col ι) (j : Fin k) (c : Col ι) :
    ∃! v : Fin k → Col ι, (∑ t, v t) = c ∧ ∀ t, t ≠ j → v t = u t := by
  let s := Finset.univ.erase j
  let v := Function.update u j (c - ∑ t ∈ s, u t)
  have evalSum (w : Fin k → Col ι) (h : ∀ t, t ≠ j → w t = u t) :
      ∑ t, w t = w j + ∑ t ∈ s, u t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    exact congrArg (w j + ·) (Finset.sum_congr rfl (fun i hi => h i (Finset.mem_erase.mp hi).1))
  have e (t : Fin k) (h : t ≠ j) : v t = u t := Function.update_of_ne h _ _
  refine ⟨v,⟨?_,e⟩,?_⟩
  · rw [evalSum v e]
    simp [v]
  · rintro w ⟨a,b⟩
    rw [evalSum w b] at a
    funext i
    by_cases h : i = j
    · subst i
      simpa [v] using (eq_sub_iff_add_eq.mpr a)
    · exact (b i h).trans (e i h).symm

def tape (σ : Equiv.Perm ι) {k : ℕ} (u : Fin k → Col ι) (a : Col ι) : ι → Word :=
  fun i n => if h : 1 ≤ n ∧ n ≤ k then
    decide (u ⟨(n-1).toNat,by omega⟩ ((σ ^ n.toNat) i) = 1) else decide (a i = 1)

omit [DecidableEq ι] [Fintype ι] in
theorem realize (σ : Equiv.Perm ι) {k : ℕ} (u : Fin k → Col ι) (a : Col ι) :
    column (tape σ u a) = a ∧ supply σ u (tape σ u a) := by
  have dec : ∀ c : Bit, digit (decide (c = 1)) = c := by decide
  constructor
  · funext i
    simp [column,tape,dec]
  · intro t i
    unfold tape
    rw [dite_eq_left (by omega),dec]
    simp [show (1+(t.val:ℤ)).toNat = t.val+1 by omega]

theorem steer (σ : Equiv.Perm ι) {k : ℕ} (u : Fin k → Col ι) (j : Fin k)
    (a y : Col ι) (h : totals {σ} a = totals {σ} y) :
    ∃ v : Fin k → Col ι, (∀ t, t ≠ j → v t = u t) ∧
      ∀ i, column ((network σ ^ k) (tape σ v a)) i = y ((σ ^ k) i) := by
  obtain ⟨b,hb⟩ := (reachable σ a y).mpr h
  obtain ⟨v,⟨e,t⟩,_⟩ := completion u j (b-a)
  obtain ⟨start,feed⟩ := realize σ v a
  refine ⟨v,t,fun i => ?_⟩
  rw [response σ _ v feed,start,e]
  exact congrFun hb _

end
end DeepThought.PhaseTemporalMask
