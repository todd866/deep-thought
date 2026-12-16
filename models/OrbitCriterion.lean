import OrbitScore
import OrbitPaint
import Mathlib.Topology.Metrizable.Basic

/-! Exact scalar collisions for a compact set of admissible starts. -/
namespace DeepThought.OrbitCriterion
open Function Set OrbitStay OrbitScore OrbitPaint
noncomputable section

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  {T : X → X} {K A B : Set X}

theorem decrease (c : Continuous T) (k : IsCompact A) (closed : IsClosed B)
    (disj : Disjoint A B) (out : ¬ Holds T A) :
    ∃ v : C(X,ℝ), (∀ x, 0 ≤ v x) ∧ (∀ x ∈ B, v x = 0) ∧
      ∀ x ∈ A, v (T x) < v x := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨p,hp,one,zero⟩ := paint_spec k.isClosed closed disj
  obtain ⟨v,hv,off,down⟩ := countdown c k out p.continuous hp one
  exact ⟨v,hv,fun x hx => off x ((zero x).mpr hx),down⟩

theorem criterion (c : Continuous T) (k : IsCompact K) :
    Compelled T K ↔ Unsplit T K := by
  refine ⟨fun force A B a b disj cover => ?_,sufficient c k⟩
  by_contra! escapeBoth
  subst K
  obtain ⟨v,hv,offB,downA⟩ := decrease c (k.of_isClosed_subset a subset_union_left)
    b disj escapeBoth.1
  obtain ⟨w,hw,offA,downB⟩ := decrease c (k.of_isClosed_subset b subset_union_right)
    a disj.symm escapeBoth.2
  obtain ⟨x,hx,eq⟩ := force ⟨fun z => v z - w z,v.continuous.sub w.continuous⟩
  change v (T x) - w (T x) = v x - w x at eq
  rcases hx with ha|hb
  · linarith [downA x ha, offA x ha, hw (T x)]
  · linarith [downB x hb, offB x hb, hv (T x)]

theorem connected (c : Continuous T) (k : IsCompact K) (joined : IsPreconnected K) :
    Compelled T K ↔ Holds T K := by
  rw [criterion c k]
  constructor
  · intro h
    rcases h K ∅ k.isClosed isClosed_empty (disjoint_empty _) (union_empty _) with yes|no
    · exact yes
    · exact mono no (empty_subset _)
  rintro ⟨x,hx⟩ A B a b disj cover
  have split : ¬ ((K ∩ A).Nonempty ∧ (K ∩ B).Nonempty) := by
    rintro ⟨l,r⟩
    obtain ⟨y,_,ya,yb⟩ := isPreconnected_closed_iff.mp joined A B a b cover.ge l r
    exact disjoint_left.mp disj ya yb
  by_cases left : (K ∩ A).Nonempty
  · refine Or.inl ⟨x,fun i => ?_⟩
    exact (cover.ge (hx i)).resolve_right (fun e => split ⟨left,_,hx i,e⟩)
  · refine Or.inr ⟨x,fun i => ?_⟩
    exact (cover.ge (hx i)).resolve_left (fun e => left ⟨_,hx i,e⟩)

omit [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] in
theorem two_step (inv : Involutive T) : Holds T K ↔ ∃ x ∈ K, T x ∈ K := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx 0,hx 1⟩
  rintro ⟨x,hx,ht⟩
  refine ⟨x,fun n => ?_⟩
  have both : T^[n] x ∈ K ∧ T (T^[n] x) ∈ K := by
    induction n with
    | zero => exact ⟨hx,ht⟩
    | succ n ih => rw [iterate_succ_apply',inv _]; exact ih.symm
  exact both.1

end
end DeepThought.OrbitCriterion
