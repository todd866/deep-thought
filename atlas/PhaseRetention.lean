import PhaseBoxDim

namespace DeepThought.PhaseRetention
open DeepThought.PhaseFractal DeepThought.PhaseProbe DeepThought.PhaseWordFlow
open DeepThought.PhaseDriver DeepThought.PhaseSilent DeepThought.PhaseBranch
open Filter Topology
noncomputable section

def offset (w : Word) (n : ℤ) : Word := fun i => w (i+n)

theorem advance (w : Word) (n : ℤ) : sample (seed w) n = seed (offset w n) := by
  have v : valid (offset w n) (fun i => line w (i+n)) := by
    intro i
    change safe (line w (i+n)) ∧ line w (i+n) =
      rule (w (i+n)) (line w (i-1+n)) (line w (i+1+n))
    rw [show i-1+n = i+n-1 by omega,show i+1+n = i+n+1 by omega]
    exact good w (i+n)
  have e := uniqueLine (good (offset w n)) v
  rw [sample,seed,seed,blocks (good w),e]
  simp [frame,left,show (-1:ℤ)+n = n-1 by omega]

def slot (k : ℕ) (x : ℤ × Fin (2*k)) : ℤ :=
  (x.2.val:ℤ) - k + 2*k*x.1

theorem disjoint (k : ℕ) : Function.Injective (slot k) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  simp only [slot] at h
  have e : i = j := by
    rcases lt_trichotomy i j with u|u|u
    · have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ 2*(k:ℤ) by omega)
      nlinarith [show (a.val:ℤ) < 2*k by omega,show (0:ℤ) ≤ b.val by omega]
    · exact u
    · have := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) (show 0 ≤ 2*(k:ℤ) by omega)
      nlinarith [show (b.val:ℤ) < 2*k by omega,show (0:ℤ) ≤ a.val by omega]
  subst j
  exact Prod.ext rfl (Fin.ext (by simp only; omega))

def weave (k : ℕ) (targets : ℤ → Word) : Word :=
  Function.extend (slot k) (fun x => window k (targets x.1) x.2) (fun _ => false)

theorem visits (k : ℕ) (targets : ℤ → Word) (n : ℤ) :
    dist (sample (seed (weave k targets)) (2*k*n)) (seed (targets n)) ≤
      1/8 * (1/63:ℝ)^k := by
  rw [advance]
  apply diameter
  funext j
  exact (disjoint k).extend_apply (fun x => window k (targets x.1) x.2)
    (fun _ => false) (n,j)

def robust {α : Type} (read : State → α) (k : ℕ) : Prop :=
  ∀ w v, dist (seed w) (seed v) ≤ 1/8 * (1/63:ℝ)^k → read (seed w) = read (seed v)

theorem arbitrary {α : Type} (read : State → α) (k : ℕ) (h : robust read k)
    (targets : ℤ → Word) (n : ℤ) :
    read (sample (seed (weave k targets)) (2*k*n)) = read (seed (targets n)) := by
  have e := visits k targets n
  rw [advance] at e ⊢
  exact h _ _ e

theorem resolution {α : Type} [MetricSpace α] (read : State → α)
    (h : ContinuousOn read (Set.range seed)) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ w v, dist (seed w) (seed v) ≤ 1/8 * (1/63:ℝ)^k →
      dist (read (seed w)) (read (seed v)) < ε := by
  have u := PhaseCantor.compact.uniformContinuousOn_of_continuous h
  obtain ⟨δ,hδ,t⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/63:ℝ) < 1)
  refine ⟨k+1,by omega,fun w v e => ?_⟩
  rw [pow_succ] at e
  exact t _ ⟨w,rfl⟩ _ ⟨v,rfl⟩ (by linarith)

theorem drift {α : Type} [MetricSpace α] (read : State → α) (δ : ℝ)
    (stepBound : ∀ w, dist (read (sample (seed w) 1)) (read (seed w)) ≤ δ)
    (x : Word) (j : ℕ) :
    dist (read (sample (seed x) j)) (read (seed x)) ≤ j * δ := by
  induction j with
  | zero => simp [sample]
  | succ j ih =>
    have e := stepBound (offset x j)
    rw [← advance] at e
    have a : sample (seed x) (↑(j+1:ℕ)) = sample (sample (seed x) j) 1 := by
      simp only [sample,Nat.cast_succ,mul_add,mul_one,
        show 3*(j:ℤ)+3 = 3+3*j by ring,zpow_add,Equiv.Perm.mul_apply]
    rw [a,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact le_trans (dist_triangle _ (read (sample (seed x) j)) _) (add_le_add e ih)

theorem tradeoff {α : Type} [MetricSpace α] (read : State → α) (δ ε : ℝ) (k : ℕ)
    (stepBound : ∀ w, dist (read (sample (seed w) 1)) (read (seed w)) ≤ δ)
    (localBound : ∀ w v, dist (seed w) (seed v) ≤ 1/8 * (1/63:ℝ)^k →
      dist (read (seed w)) (read (seed v)) < ε) (w v : Word) :
    dist (read (seed w)) (read (seed v)) < 2*ε + 2*k*δ := by
  let targets : ℤ → Word := fun n => if n = 0 then w else v
  let x := weave k targets
  have near (n : ℤ) : dist (read (sample (seed x) (2*k*n)))
      (read (seed (targets n))) < ε := by
    have a := visits k targets n
    rw [advance] at a ⊢
    exact localBound _ _ a
  have a := near 0
  have b := near 1
  simp only [mul_zero,mul_one,targets,ite_true,one_ne_zero,ite_false] at a b
  simp [sample] at a
  rw [dist_comm] at a
  have c := drift read δ stepBound x (2*k)
  push_cast at c
  rw [dist_comm] at c
  linarith [dist_triangle (read (seed w)) (read (seed x)) (read (seed v)),
    dist_triangle (read (seed x)) (read (sample (seed x) (2*k))) (read (seed v))]

theorem invariant {α : Type} [MetricSpace α] (read : State → α)
    (h : ContinuousOn read (Set.range seed))
    (fixed : ∀ w, read (sample (seed w) 1) = read (seed w)) (w v : Word) :
    read (seed w) = read (seed v) := by
  by_contra ne
  obtain ⟨k,_,hk⟩ := resolution read h _ (half_pos (dist_pos.mpr ne))
  have u := tradeoff read 0 _ k (fun x => by rw [fixed,dist_self]) hk w v
  linarith

end
end DeepThought.PhaseRetention
