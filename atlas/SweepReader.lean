import Mathlib
namespace DeepThought.SweepReader
open Filter Topology Finset
noncomputable section

-- Apply to the monoid of Boolean relations on the state set.
theorem stablePower {M : Type} [Monoid M] [Finite M] (r : M) :
    ∃ k : ℕ, 0 < k ∧ r^k * r^k = r^k := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => r^n)
  obtain ⟨a,b,lt,e⟩ : ∃ a b : ℕ, a < b ∧ r^a = r^b := by
    rcases ne.lt_or_gt with h | h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  let d := b-a
  have hd : 0 < d := by unfold d; omega
  let k := (a+1)*d
  have hk : a+1 ≤ k := Nat.le_mul_of_pos_right _ hd
  have shift (n : ℕ) (hn : a ≤ n) : r^n * r^d = r^n := by
    rw [← pow_add, show n+d = (n-a)+b by unfold d; omega, pow_add, ← e,
        ← pow_add, Nat.sub_add_cancel hn]
  have many (l : ℕ) : r^k * r^(l*d) = r^k := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, pow_add, ← mul_assoc, ih, shift k (by omega)]
  exact ⟨k, by omega, many (a+1)⟩

-- Start in a closed class of the persistent graph, potentially leaking mass.
theorem retained (mass leak : ℕ → ℝ) (start : mass 0 = 1)
    (step : ∀ n, mass n - leak n ≤ mass (n+1))
    (tail : ∀ n, ∑ j ∈ range n, leak j ≤ 1/2) (n : ℕ) : 1/2 ≤ mass n := by
  have h : 1 - ∑ j ∈ range n, leak j ≤ mass n := by
    induction n with
    | zero => simp [start]
    | succ n ih => rw [sum_range_succ]; linarith [step n]
  linarith [tail n]

variable {S : Type} [Fintype S]

theorem survives (p : ℕ → S → ℝ) (h : ∀ n, 1/2 ≤ ∑ s, p n s) :
    ∃ s, ¬ Tendsto (fun n => p n s) atTop (𝓝 0) := by
  by_contra! no
  have lim : Tendsto (fun n => ∑ s, p n s) atTop (𝓝 (∑ _s : S, (0:ℝ))) :=
    tendsto_finsetSum _ (fun s _ => no s)
  simp only [sum_const_zero] at lim
  have := ge_of_tendsto lim (Eventually.of_forall h)
  norm_num at this

theorem conflict (p q : ℕ → S → ℝ) (out : S → Bool)
    (mp : ∀ n, 1/2 ≤ ∑ s, p n s) (mq : ∀ n, 1/2 ≤ ∑ s, q n s)
    (reach : ∀ x y, ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n, c*p n x ≤ p (n+k) y)
    (pos : ∀ n x, 0 ≤ p n x)
    (hp : ∀ x, out x = true → Tendsto (fun n => p n x) atTop (𝓝 0))
    (hq : ∀ x, out x = false → Tendsto (fun n => q n x) atTop (𝓝 0)) :
    False := by
  obtain ⟨x,hx⟩ := survives p mp
  obtain ⟨y,hy⟩ := survives q mq
  have h : out y = true := by
    cases e : out y with
    | false => exact False.elim (hy (hq y e))
    | true => rfl
  obtain ⟨k,c,hc,hstep⟩ := reach x y
  have ht : Tendsto (fun n => p (n+k) y/c) atTop (𝓝 0) := by
    simpa using ((hp y h).comp (tendsto_add_atTop_nat k)).div_const c
  exact hx (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => pos n x) (fun n => (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hstep n)))

end
end DeepThought.SweepReader
