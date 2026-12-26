import Mathlib
namespace DeepThought.FaultStop
open Filter Topology Finset
noncomputable section

-- Probability of a specified finite pattern in one new panel.
def cylinder {I : Type} [Fintype I] (p z : I → ℝ) (plus minus : ℕ) : ℝ :=
  ∑ i, p i * ((1+z i)/2)^plus * ((1-z i)/2)^minus

theorem cylinderLimit {I : Type} [Fintype I] (p z : ℕ → I → ℝ) (a b : I → ℝ)
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (a i)))
    (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (b i)))
    (r s : ℕ) :
    Tendsto (fun n => cylinder (p n) (z n) r s) atTop (𝓝 (cylinder a b r s)) := by
  unfold cylinder
  exact tendsto_finsetSum _ fun i _ =>
    ((hp i).mul (((tendsto_const_nhds.add (hz i)).div_const 2).pow r)).mul
      (((tendsto_const_nhds.sub (hz i)).div_const 2).pow s)

-- The observer may randomise its decision on the entire finite array.
theorem decisionLimit {I : Type} [Fintype I] (law : ℕ → I → ℝ) (base vote : I → ℝ)
    (h : ∀ i, Tendsto (fun n => law n i) atTop (𝓝 (base i))) :
    Tendsto (fun n => ∑ i, law n i * vote i) atTop (𝓝 (∑ i, base i * vote i)) := by
  exact tendsto_finsetSum _ fun i _ => (h i).mul_const (vote i)

-- A finite adaptive transcript can be simulated from a prefetched array.
theorem arrayLimit {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (p z : ℕ → I → ℝ) (a b : I → ℝ)
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (a i)))
    (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (b i)))
    (r s : J → K → ℕ) (vote : J → ℝ) :
    Tendsto (fun n => ∑ j, (∏ k, cylinder (p n) (z n) (r j k) (s j k)) * vote j)
      atTop (𝓝 (∑ j, (∏ k, cylinder a b (r j k) (s j k)) * vote j)) := by
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.mul_const
  apply tendsto_finsetProd
  intro k _
  exact cylinderLimit p z a b hp hz _ _

theorem refusalLimit (byTime : ℕ → ℕ → ℝ) (base : ℕ → ℝ) (ever α : ℝ)
    (finite : ∀ t, Tendsto (byTime t) atTop (𝓝 (base t)))
    (deadline : Tendsto base atTop (𝓝 ever))
    (safe : ∀ t n, byTime t n ≤ α) : ever ≤ α := by
  exact le_of_tendsto deadline (Eventually.of_forall fun t =>
    le_of_tendsto (finite t) (Eventually.of_forall (safe t)))

theorem noDecision (yes no α : ℝ) (risk : α < 1/2) (sound : yes ≤ α)
    (closed : no ≤ α) : yes + no < 1 := by
  linarith

theorem abstention (yes no α : ℝ) (sound : yes ≤ α) (closed : no ≤ α) :
    1-2*α ≤ 1-(yes+no) := by
  linarith

theorem stableYes (score estimate : ℕ → ℝ) (limit : ℝ)
    (h : Tendsto score atTop (𝓝 limit)) (gap : 1/3 < limit)
    (err : Tendsto (fun i => estimate i - score i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, 1/3 < estimate i := by
  have t := err.add h
  simp only [sub_add_cancel, zero_add] at t
  exact t.eventually (lt_mem_nhds gap)

end
end DeepThought.FaultStop
