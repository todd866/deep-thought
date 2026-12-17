import SpatialReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Instances.AddCircle.Real

namespace DeepThought.JointReturn
open Real Set EventReadout SpatialReadout MixedProbe CosineWindow
noncomputable section

theorem returns {I : Type*} [CommRing I] [LinearOrder I] [IsStrictOrderedRing I]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (p : I → G)
    (law : ∀ t s u, p (t-s+u) = p t - p s + p u)
    (U : Set G) (ho : IsOpen U) (u : I) (hit : p u ∈ U) :
    ∃ B : I, 0 ≤ B ∧ ∀ T : I, ∃ t ∈ Icc T (T+B), p t ∈ U := by
  let V := fun s : I => (fun x => x - p s + p u) ⁻¹' U
  have cover : closure (range p) ⊆ ⋃ s, V s := by
    intro x hx
    have op := ho.preimage (show Continuous (fun y => x - y + p u) by fun_prop)
    obtain ⟨_,hy,⟨s,rfl⟩⟩ := mem_closure_iff.mp hx _ op (by simpa using hit)
    exact mem_iUnion.mpr ⟨s,hy⟩
  obtain ⟨S,hS⟩ := isClosed_closure.isCompact.elim_finite_subcover V
    (fun s => ho.preimage (by fun_prop)) cover
  obtain ⟨a,ha⟩ := S.bddBelow
  obtain ⟨b,hb⟩ := S.bddAbove
  refine ⟨|b-a|,abs_nonneg _,fun T => ?_⟩
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp (hS (subset_closure (mem_range_self (f := p) (T+b-u))))
  refine ⟨T+b-u-s+u,⟨?_,?_⟩,?_⟩
  · linarith [hb hs]
  · linarith [ha hs,le_abs_self (b-a)]
  · rw [law]; exact h

local instance : CompactSpace Angle := by
  exact @AddCircle.compactSpace (2 * π) ⟨by positivity⟩

abbrev Space := ℝ → Angle
def phases (t : ℝ) : Space := fun k => (↑(√k * t) : Angle)
def C (k : ℝ) (z : Space) := Angle.cos (z k)
def X (z : Space) := (C 2 z - C (7/2) z)/3
def A (z : Space) := (C 1 z - C 4 z)/3
def D (z : Space) := (C 2 z - C 5 z)/3
def target : Set Space :=
  {z | 4*ε < (48/25)*X z*A z} ∩ {z | -(48/25)*X z*D z < -4*ε}

attribute [local fun_prop] Real.Angle.continuous_cos
theorem target_open : IsOpen target := by
  unfold target X A D C
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) continuous_const

theorem at_phase (t : ℝ) : phases t ∈ target ↔
    4*ε < diff (P t) ∧ diff (N t) < -4*ε := by
  rw [positive_gap,negative_gap]
  simp only [target,mem_inter_iff,mem_ofPred_eq,X,A,D,C,phases,Angle.cos_coe,
    common,plus,minusAmp,wave]

def readable (t : ℝ) : Prop :=
  ∀ b r, valid b (4/5) (3/5) t ε r → classify ε r = some b

theorem decode {t : ℝ} (hit : phases t ∈ target) : readable t := by
  obtain ⟨p,n⟩ := (at_phase t).mp hit
  intro b r v
  apply unique_match v
  cases b
  · change 4*ε < |diff (N t)|
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · change 4*ε < |diff (P t)|
    exact lt_of_lt_of_le p (le_abs_self _)

theorem joint :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, ∃ t ∈ Icc T (T+B),
      ∀ b r, valid b (4/5) (3/5) t ε r → classify ε r = some b := by
  have law : ∀ t s u, phases (t-s+u) = phases t - phases s + phases u := by
    intro t s u
    funext k
    simp only [phases,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,Angle.coe_add,Angle.coe_sub]
  obtain ⟨B,hB,h⟩ := returns phases law target target_open (1/20)
    ((at_phase _).mpr (margins _ (by norm_num) le_rfl))
  refine ⟨B,hB,fun T => ?_⟩
  obtain ⟨t,ht,hit⟩ := h T
  exact ⟨t,ht,decode hit⟩

theorem sampled (h offset : ℝ) (pos : 0 < h) (small : h ≤ 1/100) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ T : ℤ, ∃ n ∈ Icc T (T+B), readable (offset + n*h) := by
  let u := ⌈(1/25-offset)/h⌉
  have lower : 1/25 ≤ offset + u*h := by
    linarith [(div_le_iff₀ pos).mp (Int.le_ceil ((1/25-offset)/h))]
  have upper : offset + u*h ≤ 1/20 := by
    have k : (u:ℝ)-1 < (1/25-offset)/h := by
      dsimp [u]
      linarith [Int.ceil_lt_add_one ((1/25-offset)/h)]
    linarith [(lt_div_iff₀ pos).mp k]
  let f := fun n : ℤ => phases (offset + n*h)
  have law : ∀ i j k, f (i-j+k) = f i - f j + f k := by
    intro i j k
    funext w
    simp only [f,phases,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
      ← Angle.coe_add,← Angle.coe_sub]
    congr 1
    ring
  obtain ⟨B,hB,hit⟩ := returns f law target target_open u
    ((at_phase _).mpr (margins _ lower upper))
  refine ⟨B,hB,fun T => ?_⟩
  obtain ⟨n,hn,e⟩ := hit T
  exact ⟨n,hn,decode e⟩

end
end DeepThought.JointReturn
