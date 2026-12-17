import ObserverOrbit

noncomputable section
namespace DeepThought.ObserverClock
open ObserverOrbit Filter Topology

-- Splice wide pieces of two target states, separated by a multiple of p.
def bridge (x y : State) (p n : ℕ) : State :=
  fun i => if i < (n:ℤ) then x i else y (i-↑(2*n*p))

theorem nearStart (x y : State) (p : ℕ) :
    Tendsto (bridge x y p) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i.natAbs+1)] with n hn
  simp [bridge, show i < (n:ℤ) by omega]

theorem nearEnd (x y : State) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => advance^[2*n*p] (bridge x y p n)) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  have big : 2*n ≤ 2*n*p := Nat.le_mul_of_pos_right _ hp
  rw [iterate, bridge, ite_eq_right (by omega)]
  simp

-- Any closed constraint linking all observations at p-spaced times
-- on one dense trajectory therefore holds on arbitrary pairs of states.
theorem relation (x : State) (denseX : DenseRange (fun n : ℕ => advance^[n] x))
    (p : ℕ) (hp : 0 < p) (R : State → State → Prop)
    (closed : IsClosed {z : State × State | R z.1 z.2})
    (along : ∀ n k : ℕ, R (advance^[n] x) (advance^[k*p+n] x)) (a b : State) :
    R a b := by
  have all (k : ℕ) (z : State) : R z (advance^[k*p] z) := by
    have cl : IsClosed {w : State | R w (advance^[k*p] w)} :=
      closed.preimage (continuous_id.prodMk (advance.continuous.iterate (k*p)))
    refine closure_minimal ?_ cl (denseX z)
    rintro _ ⟨n,rfl⟩
    simpa only [Set.mem_ofPred_eq, Function.iterate_add_apply] using along n k
  exact closed.mem_of_tendsto ((nearStart a b p).prodMk_nhds (nearEnd a b p hp))
    (Eventually.of_forall fun n => all (2*n) (bridge a b p n))

theorem noClock (x : State) (denseX : DenseRange (fun n : ℕ => advance^[n] x))
    (p : ℕ) (hp : 0 < p) (f : State → ℝ) (cont : Continuous f)
    (same : ∀ n k : ℕ, 0 ≤ f (advance^[n] x) * f (advance^[k*p+n] x))
    (a b : State) : 0 ≤ f a * f b :=
  relation x denseX p hp (fun u v => 0 ≤ f u * f v)
    (isClosed_le continuous_const ((cont.comp continuous_fst).mul
      (cont.comp continuous_snd))) same a b

theorem signRigidity (x : State) (denseX : DenseRange (fun n : ℕ => advance^[n] x))
    (p : ℕ) (hp : 0 < p) (f : State → ℝ) (cont : Continuous f)
    (repeatSign : ∀ n : ℕ, 0 < f (advance^[p+n] x) ↔ 0 < f (advance^[n] x))
    (a b : State) : 0 ≤ f a * f b := by
  have rep (n k : ℕ) : 0 < f (advance^[k*p+n] x) ↔ 0 < f (advance^[n] x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show k*p+p+n = p+(k*p+n) by omega]
      exact (repeatSign _).trans ih
  apply noClock x denseX p hp f cont _ a b
  intro n k
  by_cases h : 0 < f (advance^[n] x)
  · exact mul_nonneg h.le ((rep n k).mpr h).le
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h)
      (le_of_not_gt (mt (rep n k).mp h))

theorem approximate (x : State) (denseX : DenseRange (fun n : ℕ => advance^[n] x))
    (p : ℕ) (hp : 0 < p) (f : State → ℝ) (cont : Continuous f)
    (clock : ℕ → ℝ) (period : ∀ n, clock (p+n) = clock n)
    (e : ℝ) (err : ∀ n, |f (advance^[n] x) - clock n| ≤ e) (a b : State) :
    f a - f b ≤ 2*e := by
  apply relation x denseX p hp (fun u v => f u - f v ≤ 2*e)
    (isClosed_le ((cont.comp continuous_fst).sub (cont.comp continuous_snd))
      continuous_const) _ a b
  intro n k
  have rep : clock (k*p+n) = clock n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show k*p+p+n = p+(k*p+n) by omega, period, ih]
  have lower := (abs_le.mp (err (k*p+n))).1
  rw [rep] at lower
  linarith [(abs_le.mp (err n)).2]

end DeepThought.ObserverClock
