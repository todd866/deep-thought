import ScatterShell
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! In the product topology, bounded mass survives passage to a limit
as an inequality. Any deficit can be carried by a single coordinate
beyond the observed prefix. Both scalar sequences are observed. -/
namespace DeepThought.ScatterEscape
open ScatterShell Filter Topology Finset
noncomputable section

def ball (q : ℝ) : Set Pair :=
  {p | ScatterShell.Finite p.1 ∧ ScatterShell.Finite p.2 ∧ mass p.1 + mass p.2 ≤ q}

variable {q : ℝ} {p : Pair}

/-- All finite sums together characterise the mass bound, including
summability of each component. -/
theorem ball_iff : p ∈ ball q ↔
    ∀ s : Finset ℕ, ∑ i ∈ s, ((p.1 i)^2 + (p.2 i)^2) ≤ q := by
  constructor
  · rintro ⟨h₁, h₂, h⟩ s
    rw [sum_add_distrib]
    unfold ScatterShell.Finite at h₁ h₂
    exact (add_le_add (h₁.sum_le_tsum s (fun _ _ => sq_nonneg _))
      (h₂.sum_le_tsum s (fun _ _ => sq_nonneg _))).trans h
  · intro h
    have hs := summable_of_sum_le (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)) h
    have h₁ : Summable (fun i => (p.1 i)^2) :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => le_add_of_nonneg_right (sq_nonneg _)) hs
    have h₂ : Summable (fun i => (p.2 i)^2) :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => le_add_of_nonneg_left (sq_nonneg _)) hs
    refine ⟨h₁, h₂, ?_⟩
    rw [mass, mass, ← h₁.tsum_add h₂]
    exact hs.tsum_le_of_sum_le h

theorem closed_ball (q : ℝ) : IsClosed (ball q) := by
  have eq : ball q = ⋂ s : Finset ℕ, {p : Pair | ∑ i ∈ s, ((p.1 i)^2 + (p.2 i)^2) ≤ q} := by
    ext p
    simp only [ball_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [eq]
  refine isClosed_iInter fun s => isClosed_le (continuous_finsetSum s fun i _ => ?_) continuous_const
  exact (((continuous_apply i).comp continuous_fst).pow 2).add
    (((continuous_apply i).comp continuous_snd).pow 2)

theorem compact_ball (q : ℝ) : IsCompact (ball q) := by
  let v : Scalar := fun _ => Real.sqrt q
  refine (isCompact_Icc (a := (-v,-v)) (b := (v,v))).of_isClosed_subset (closed_ball q) ?_
  intro p hp
  have bounds (n : ℕ) : |p.1 n| ≤ Real.sqrt q ∧ |p.2 n| ≤ Real.sqrt q := by
    have h := ball_iff.mp hp {n}
    rw [sum_singleton] at h
    exact ⟨Real.abs_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
      Real.abs_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans h)⟩
  exact ⟨⟨fun n => (abs_le.mp (bounds n).1).1, fun n => (abs_le.mp (bounds n).2).1⟩,
    ⟨fun n => (abs_le.mp (bounds n).1).2, fun n => (abs_le.mp (bounds n).2).2⟩⟩

private def cut (v : Scalar) (N : ℕ) (a : ℝ) : Scalar :=
  fun i => if i < N then v i else if i = N then a else 0

private theorem cut_mass (v : Scalar) (N : ℕ) (a : ℝ) :
    ScatterShell.Finite (cut v N a) ∧ mass (cut v N a) = (∑ i ∈ range N, (v i)^2) + a^2 := by
  have h : HasSum (fun i => (cut v N a i)^2) (∑ i ∈ range (N+1), (cut v N a i)^2) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [mem_range] at hi
    simp [cut, show ¬ i < N by omega, show i ≠ N by omega]
  refine ⟨h.summable, h.tsum_eq.trans ?_⟩
  rw [sum_range_succ, show cut v N a N = a by simp [cut]]
  apply congrArg (· + a^2)
  exact sum_congr rfl fun i hi => by simp [cut, mem_range.mp hi]

/-- Copy the first N coordinates of each sequence and put the entire
residual mass at index N of the first sequence. -/
def fill (q : ℝ) (p : Pair) (N : ℕ) : Pair :=
  (cut p.1 N (Real.sqrt (q - ∑ i ∈ range N, ((p.1 i)^2 + (p.2 i)^2))), cut p.2 N 0)

theorem fill_mem (hp : p ∈ ball q) (N : ℕ) : fill q p N ∈ shell q := by
  have h := ball_iff.mp hp (range N)
  refine ⟨(cut_mass _ _ _).1, (cut_mass _ _ _).1, ?_⟩
  simp only [fill, (cut_mass _ _ _).2]
  rw [Real.sq_sqrt (sub_nonneg.mpr h), sum_add_distrib]
  ring

theorem fill_tendsto (q : ℝ) (p : Pair) : Tendsto (fill q p) atTop (𝓝 p) := by
  unfold fill
  apply Tendsto.prodMk_nhds <;> apply tendsto_pi_nhds.mpr <;> intro i <;>
    refine tendsto_const_nhds.congr' ?_ <;>
    filter_upwards [eventually_gt_atTop i] with N h <;> simp [cut, h]

theorem shell_closure (q : ℝ) : closure (shell q) = ball q := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun p h => ⟨h.1, h.2.1, h.2.2.le⟩) (closed_ball q)
  · intro p hp
    exact mem_closure_of_tendsto (fill_tendsto q p) (Eventually.of_forall (fill_mem hp))

theorem noncompact (hq : 0 < q) : ¬ IsCompact (shell q) := by
  intro h
  have hz : (0 : Pair) ∈ ball q := ⟨finite_zero, finite_zero, by simp [mass_zero, hq.le]⟩
  rw [← shell_closure, h.isClosed.closure_eq] at hz
  have bad : mass 0 + mass 0 = q := hz.2.2
  simp [mass_zero] at bad
  exact hq.ne bad

private theorem scale (v : Scalar) (hv : ScatterShell.Finite v) (a : ℝ) :
    ScatterShell.Finite (fun i => a * v i) ∧ mass (fun i => a * v i) = a^2 * mass v := by
  unfold ScatterShell.Finite at *
  constructor
  · simpa only [mul_pow] using hv.mul_left (a^2)
  · simp only [mass, mul_pow, tsum_mul_left]

/-- Even within the closed ball the exact positive shell has empty
interior. An arbitrarily slight contraction reduces the mass. -/
theorem empty_interior (hq : 0 < q) :
    interior ((Subtype.val : ball q → Pair) ⁻¹' shell q) = ∅ := by
  let t := (Subtype.val : ball q → Pair) ⁻¹' shell q
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have on : x.val ∈ shell q := show x ∈ t from interior_subset hx
  obtain ⟨V, hV, eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := t))
  have inside : x.val ∈ V := by
    change x ∈ (Subtype.val : ball q → Pair) ⁻¹' V
    rw [eq]
    exact hx
  let f : ℝ → Pair := fun a => (fun i => a * x.val.1 i, fun i => a * x.val.2 i)
  have cont : Continuous f :=
    (continuous_pi fun i => continuous_id.mul continuous_const).prodMk
      (continuous_pi fun i => continuous_id.mul continuous_const)
  have lim : Tendsto f (𝓝[<] 1) (𝓝 x.val) := by
    have one : f 1 = x.val := by simp [f]
    exact one ▸ (cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hit⟩ := (near.and (lim.eventually (hV.mem_nhds inside))).exists
  have h₁ := scale _ on.1 a
  have h₂ := scale _ on.2.1 a
  have smaller : mass (f a).1 + mass (f a).2 < q := by
    dsimp only [f]
    rw [h₁.2, h₂.2, ← mul_add, on.2.2]
    exact mul_lt_of_lt_one_left hq ((sq_lt_one_iff_abs_lt_one a).mpr
      (by rw [abs_of_pos ha.1]; exact ha.2))
  let y : ball q := ⟨f a, h₁.1, h₂.1, smaller.le⟩
  have hy : y ∈ interior t := by rw [← eq]; exact hit
  exact smaller.ne (show y ∈ t from interior_subset hy).2.2

end
end DeepThought.ScatterEscape
