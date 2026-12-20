import PhaseDriver

namespace DeepThought.PhaseFuture
open DeepThought.PhaseDriver DeepThought.PhaseOrbitLaw DeepThought.PhaseWordFlow
open DeepThought.PhaseDensity DeepThought.PhasePath DeepThought.PhaseLocal
noncomputable section

def run (q : ℕ) (p : State) := motion q (trace p)

theorem stepState (q : ℕ) (p : State) (t : ℝ) : run q p (t+1) = run q (update p) t := by
  rw [run,run,step,advance]

theorem observe (q : ℕ) (p : State) (n : ℤ) :
    hasHole (inside (run q p (n+1/2)) (3/4)) (q+1) ↔ bit (((update ^ n) p).2) = false :=
  decode q (trace p) n

theorem counts (q : ℕ) (p : State) (t : ℝ) (v : Node q) :
    ∃ f : Equiv.Perm (Finset (Node q)), ∀ s, (v ∈ f s ↔ v ∈ s) ∧
      (f s).card = s.card ∧ ∀ d : ℝ, 0 < d →
      (inside (motion q (fun _ => false) t) d s ↔ inside (run q p t) d (f s)) :=
  PhaseWordFlow.compare (trace p) t v

def quiet : Word := fun _ => false
def flip (n : ℤ) : Word := fun t => decide (t = n)

theorem gap (n : ℤ) (k : ℕ) :
    position (flip n) (n-k) - position quiet (n-k) = 2*(1/4:ℝ)^k := by
  have e : past (flip n) (n-k-1) = past quiet (n-k-1) := by
    unfold past
    congr 1
    funext i
    simp [flip,quiet,show n-(k:ℤ)-1-i ≠ n by omega]
  have a : ahead (flip n) (n-k) - ahead quiet (n-k) = 2*(1/4:ℝ)^k := by
    unfold ahead series
    rw [← (PhaseOrbitLaw.summable _).tsum_sub (PhaseOrbitLaw.summable _)]
    rw [tsum_eq_single k]
    · simp [digit,flip,quiet]
      ring
    · intro j ne
      simp [flip,quiet,show n-(k:ℤ)+j ≠ n by omega]
  rw [position,position,pastStep,pastStep quiet,e]
  linarith

theorem distance (N : ℕ) :
    dist (state (flip N) 0) (state quiet 0) = 2*(1/4:ℝ)^N := by
  have a := gap (N:ℤ) N
  have b := gap (N:ℤ) (N+1)
  rw [sub_self] at a
  rw [show (N:ℤ)-↑(N+1:ℕ) = 0-1 by omega] at b
  rw [state,state,Prod.dist_eq]
  simp only [Real.dist_eq,a,b,abs_of_nonneg (by positivity : 0 ≤ 2*(1/4:ℝ)^N),
    abs_of_nonneg (by positivity : 0 ≤ 2*(1/4:ℝ)^(N+1))]
  rw [max_eq_right]
  rw [pow_succ]
  linarith [show 0 < (1/4:ℝ)^N by positivity]

theorem samePast (q N : ℕ) (t : ℝ) (ht : t < N) :
    run q (state (flip N) 0) t = run q (state quiet 0) t := by
  have e : ⌊t⌋ < (N:ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht)
  rw [run,run,recover,recover,motion,motion]
  simp [flip,quiet,ne_of_lt e]

theorem reveal (q N : ℕ) :
    hasHole (inside (run q (state quiet 0) ((N:ℤ)+1/2)) (3/4)) (q+1) ∧
    ¬ hasHole (inside (run q (state (flip N) 0) ((N:ℤ)+1/2)) (3/4)) (q+1) := by
  rw [run,run,recover,recover,decode,decode]
  simp [flip,quiet]

end
end DeepThought.PhaseFuture
