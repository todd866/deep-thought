import Mathlib
namespace DeepThought.FaultStationary
open Filter Topology Finset
noncomputable section

-- A finite collection of possible first-hit times has a common horizon.
theorem horizon {S : Type} [Fintype S] (hit : S → ℕ → Prop) :
    ∃ H : ℕ, ∀ s, (∃ k, hit s k) → ∃ k ≤ H, hit s k := by
  classical
  let f (s : S) := if e : ∃ k, hit s k then Nat.find e else 0
  refine ⟨univ.sup f, fun s e => ⟨f s, le_sup (mem_univ s), ?_⟩⟩
  simp only [f, dif_pos e]
  exact Nat.find_spec e

def window (a : ℕ → ℝ) (H t : ℕ) := ∑ i ∈ range (H+1), a (t+i)

theorem windowLimit (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (H : ℕ) :
    Tendsto (window a H) atTop (𝓝 0) := by
  have h : Tendsto (window a H) atTop (𝓝 (∑ _i ∈ range (H+1), (0:ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    exact ha.comp (tendsto_add_atTop_nat i)
  simpa using h

-- Safe for A now forces errors on B at every later time.
theorem noSafe (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (t : ℕ) (c p : ℝ) (hc : 0 < c) (hp : 0 ≤ p)
    (transfer : ∀ u ≥ t, c*p ≤ b u) : p = 0 := by
  have h := ge_of_tendsto hb (eventually_atTop.2 ⟨t, transfer⟩)
  by_contra ne
  exact (not_lt_of_ge h) (mul_pos hc (lt_of_le_of_ne hp (Ne.symm ne)))

-- Probability that some state has a finite first hit beyond H.
theorem escape (a b safe late : ℕ → ℝ) (H : ℕ) (q : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (pos : ∀ t, 0 ≤ safe t)
    (transfer : ∀ t, ∃ c > 0, ∀ u ≥ t, c * safe t ≤ b u)
    (hq : 0 < q) (bound : ∀ t, q*(1-safe t-late t) ≤ window a H t)
    (cap : ∀ t, late t ≤ 1) : Tendsto late atTop (𝓝 1) := by
  have h := (windowLimit a ha H).div_const q
  have lim : Tendsto (fun t => 1-window a H t/q) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds ?_ cap
  intro t
  obtain ⟨c,hc,ht⟩ := transfer t
  have h0 := noSafe b hb t c (safe t) hc (pos t) ht
  have e := bound t
  rw [h0, sub_zero, mul_comm] at e
  linarith [(le_div_iff₀ hq).mpr e]

theorem stationaryObstruction (late : ℕ → ℕ → ℝ)
    (escapeAll : ∀ H, Tendsto (late H) atTop (𝓝 1))
    (stationary : ∀ H t, late H t = late H 0)
    (finite : Tendsto (fun H => late H 0) atTop (𝓝 0)) : False := by
  have h : ∀ H, late H 0 = 1 := by
    intro H
    have e := escapeAll H
    rw [show late H = fun _ => late H 0 from funext (stationary H)] at e
    exact tendsto_nhds_unique tendsto_const_nhds e
  simp only [h] at finite
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds finite)

end
end DeepThought.FaultStationary
