import MomentLens
noncomputable section
namespace DeepThought.MomentTopology
open AlignedTail EchoMoments MomentWidth MomentRoute MomentCascade MomentLens Filter Topology

abbrev Cube := ℕ → Set.Icc (-1:ℝ) 1
abbrev Window (T : ℝ) := Set.Ioo (0:ℝ) T
def state (a : Cube) : Bank := fun j => a j
def trace (L : ℕ) (T : ℝ) (a : Cube) (t : Window T) :=
  read L 0 (evolve 0 (state a) t)

theorem valid (a : Cube) : bounded (state a) := fun j => abs_le.mpr (a j).property

theorem sample (L : ℕ) {T : ℝ} (t : Window T) :
    Continuous (fun a => trace L T a t) := by
  refine continuous_tsum (f:=fun j (a : Cube) => lens L (0+j)*evolve 0 (state a) t j)
    ?_ (total.summable.mul_right 2) ?_
  · intro j
    unfold evolve series state
    fun_prop
  intro j a
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (light L 0 j).1]
  have h : |evolve 0 (state a) t j| ≤ 2 := by
    simpa using controlled (b:=0) (by norm_num) (valid a) t.property.1.le j
  exact mul_le_mul (light L 0 j).2 h (abs_nonneg _) (positive _).le

theorem embedding (L : ℕ) {T : ℝ} (ht : 0 < T) : IsClosedEmbedding (trace L T) := by
  apply (continuous_pi (sample L)).isClosedEmbedding
  intro a b e
  have eq := observable L (valid a) (valid b) ht (fun t h => congrFun e ⟨t,h⟩)
  exact funext (fun j => Subtype.ext (congrFun eq j))

theorem convergence (L : ℕ) {T : ℝ} (ht : 0 < T) (a : Cube) (u : ℕ → Cube) :
    (∀ t, Tendsto (fun i => trace L T (u i) t) atTop (𝓝 (trace L T a t))) ↔
    ∀ j, Tendsto (fun i => u i j) atTop (𝓝 (a j)) := by
  exact (tendsto_pi_nhds (f:=trace L T ∘ u) (g:=trace L T a)).symm.trans
    ((embedding L ht).isEmbedding.tendsto_nhds_iff.symm.trans tendsto_pi_nhds)

abbrev Test (T : ℝ) := Window T × Set.Ioi (0:ℝ)

theorem margin {T : ℝ} (s : Finset (Test T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ i.2.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    refine ⟨min δ i.2.val,lt_min hδ i.2.property,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h j hj)

theorem finiteRead (L : ℕ) {T ε : ℝ} (ht : 0 < T) (he : 0 < ε) (n : ℕ) :
    ∃ (s : Finset (Window T)) (δ : ℝ), 0 < δ ∧ ∀ a b : Cube,
      (∀ t ∈ s, |trace L T a t - trace L T b t| ≤ δ) →
      ∀ j < n, |state a j - state b j| < ε := by
  classical
  let good : Set (Cube × Cube) := {p | ∀ j < n, |state p.1 j - state p.2 j| < ε}
  have go : IsOpen good := by
    have eq : good = ⋂ j ∈ Finset.range n,
        {p : Cube × Cube | |state p.1 j - state p.2 j| < ε} := by
      ext p; simp [good]
    rw [eq]
    apply isOpen_biInter_finset
    intro j _
    apply isOpen_lt _ continuous_const
    unfold state; fun_prop
  let U (i : Test T) := good ∪ {p : Cube × Cube |
      i.2.val < |trace L T p.1 i.1 - trace L T p.2 i.1|}
  have op (i : Test T) : IsOpen (U i) := go.union (isOpen_lt continuous_const
    (((sample L i.1).comp continuous_fst).sub ((sample L i.1).comp continuous_snd)).abs)
  have cover : Set.univ ⊆ ⋃ i, U i := by
    rintro ⟨a,b⟩ _
    apply Set.mem_iUnion.mpr
    by_cases e : a = b
    · subst b
      exact ⟨(⟨T/2,by constructor <;> linarith⟩,⟨1,by simp⟩),Or.inl (by simp [good,he])⟩
    have ne := (embedding L ht).injective.ne e
    obtain ⟨t,h⟩ := Function.ne_iff.mp ne
    have pos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨(t,⟨_,half_pos pos⟩),Or.inr (half_lt_self pos)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  obtain ⟨δ,hδ,m⟩ := margin s
  refine ⟨s.image Prod.fst,δ,hδ,?_⟩
  intro a b h
  obtain ⟨i,hi,r⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (a,b)))
  exact r.resolve_right (not_lt.mpr ((h i.1 (Finset.mem_image_of_mem _ hi)).trans (m i hi)))

theorem prefixBound (L n : ℕ) (a b : Cube) (same : ∀ i < n, a i = b i)
    {t : ℝ} (ht : 0 ≤ t) :
    |read L 0 (evolve 0 (state a) t) - read L 0 (evolve 0 (state b) t)| ≤
      x n * (25/24*4) := by
  let f (c : Cube) := evolve 0 (state c) t
  have h (c : Cube) (i : ℕ) : |f c i| ≤ 2 := by
    simpa [f] using controlled (b:=0) (by norm_num) (valid c) ht i
  have agree (i : ℕ) (hi : i < n) : f a i = f b i := by
    unfold f evolve series
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    unfold state; rw [same (i-j) (by omega)]
  have q (c : Cube) := sums L 0 (a:=f c) (fun i => by linarith [h c i])
  have d := (q a).sub (q b)
  simp only [Nat.zero_add,← mul_sub] at d
  have r := (d.summable.sum_add_tsum_nat_add n).trans d.tsum_eq
  rw [Finset.sum_eq_zero (fun j hj => by rw [agree j (Finset.mem_range.mp hj),sub_self,mul_zero]),
    zero_add] at r
  have u := (summable_nat_add_iff (f:=fun j => lens L j*(f a j-f b j)) n).mpr d.summable
  change |read L 0 (f a) - read L 0 (f b)| ≤ _
  rw [← r,← Real.norm_eq_abs]
  apply u.hasSum.norm_le_of_bounded ((total.mul_right 4).mul_left (x n))
  intro j
  have e := light L 0 (j+n)
  rw [Nat.zero_add] at e
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos e.1,← mul_assoc,
    show x n*x j = x (j+n) by unfold x; rw [← pow_add,Nat.add_comm n j]]
  exact mul_le_mul e.2 ((abs_sub _ _).trans (by linarith [h a (j+n),h b (j+n)]))
    (abs_nonneg _) (positive _).le

theorem hiddenTail {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∀ a b : Cube, (∀ i < n, a i = b i) →
      ∀ L : ℕ, ∀ t : ℝ, 0 ≤ t →
        |read L 0 (evolve 0 (state a) t) - read L 0 (evolve 0 (state b) t)| < δ := by
  have lim : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := lim.mul_const (25/24*4)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hd)).exists
  exact ⟨n,fun a b e L _ ht => lt_of_le_of_lt (prefixBound L n a b e ht) hn⟩

end DeepThought.MomentTopology
