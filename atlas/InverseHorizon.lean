import Mathlib
import ChainBoundary
namespace DeepThought.InverseHorizon
open DeepThought.ParityChain DeepThought.ChainBoundary Filter Topology

def viewAt (k : ℕ) (x : Row) : Bits k := fun i => x i.val

theorem approximates (x : Row) : Tendsto (fun n => clip n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [clip,hn]

theorem ontoLimit (F : Row → Row) (hf : Continuous F)
    (lift : ∀ n y, sized n y → ∃ x, F x = y) : Function.Surjective F := by
  intro y
  have closed : IsClosed (Set.range F) := (isCompact_range hf).isClosed
  exact closed.mem_of_tendsto (approximates y)
    (Eventually.of_forall fun n => lift n _ (finite n y))

variable {I : Type} [Fintype I]
def same (F : Row → Row) (k : ℕ) (x : I → Row) :=
  ∀ i j, viewAt k (F (x i)) = viewAt k (F (x j))

private theorem viewCont (k : ℕ) : Continuous (viewAt k) :=
  continuous_pi fun i => continuous_apply i.val

private theorem sameClopen (F : Row → Row) (hf : Continuous F) (k : ℕ) :
    IsClopen {x : I → Row | same F k x} := by
  let obs := fun x : I → Row => fun i => viewAt k (F (x i))
  have c : Continuous obs := continuous_pi fun i =>
    (viewCont k).comp (hf.comp (continuous_apply i))
  let flat := {v : I → Bits k | ∀ i j, v i = v j}
  exact ⟨(isClosed_discrete flat).preimage c,(isOpen_discrete flat).preimage c⟩

-- C can demand any finite observational pattern in the candidate pasts.
theorem collision (F : Row → Row) (hf : Continuous F)
    (C : Set (I → Row)) (hc : IsClopen C) :
    (∃ x ∈ C, ∀ i j, F (x i) = F (x j)) ↔
    ∀ k, ∃ n, ∃ x ∈ C, (∀ i, sized n (x i)) ∧ same F k x := by
  constructor
  · rintro ⟨x,hx,e⟩ k
    have lim : Tendsto (fun n i => clip n (x i)) atTop (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i => approximates (x i)
    have op := hc.isOpen.inter (sameClopen (I:=I) F hf k).isOpen
    have good : x ∈ C ∩ {z | same F k z} := ⟨hx,fun i j => congrArg (viewAt k) (e i j)⟩
    obtain ⟨n,hn⟩ := (lim.eventually (op.eventually_mem good)).exists
    exact ⟨n,_,hn.1,fun i => finite n (x i),hn.2⟩
  · intro approx
    let A := fun k => C ∩ {z | same F k z}
    have closed (k) : IsClosed (A k) := hc.isClosed.inter (sameClopen F hf k).isClosed
    have non (k) : (A k).Nonempty := by
      obtain ⟨_,x,hx,_,a⟩ := approx k
      exact ⟨x,hx,a⟩
    have down (k) : A (k+1) ⊆ A k := by
      intro x h
      refine ⟨h.1,fun i j => ?_⟩
      funext p
      exact congrFun (h.2 i j) ⟨p.val,by omega⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A down non (closed 0).isCompact closed
    have a := Set.mem_iInter.mp hx
    refine ⟨x,(a 0).1,fun i j => ?_⟩
    funext p
    exact congrFun ((a (p+1)).2 i j) ⟨p,by omega⟩


-- Can a finite output window always recover a chosen past observation?
def boundedRead {B : Type} (F : Row → Row) (g : Row → B) :=
  ∃ k, ∀ n x y, sized n x → sized n y → viewAt k (F x) = viewAt k (F y) → g x = g y

theorem observable {B : Type} [TopologicalSpace B] [DiscreteTopology B]
    (F : Row → Row) (hf : Continuous F) (g : Row → B) (hg : Continuous g) :
    boundedRead F g ↔ ∀ x y, F x = F y → g x = g y := by
  let C := {z : Bool → Row | g (z false) ≠ g (z true)}
  have hc : IsClopen C := by
    let obs := fun z : Bool → Row => (g (z false),g (z true))
    have c : Continuous obs := (hg.comp (continuous_apply false)).prodMk
      (hg.comp (continuous_apply true))
    let diff := {p : B × B | p.1 ≠ p.2}
    exact ⟨(isClosed_discrete diff).preimage c,(isOpen_discrete diff).preimage c⟩
  constructor
  · rintro ⟨k,h⟩ x y eq
    by_contra ne
    let z := fun i : Bool => if i then y else x
    have a : ∃ w ∈ C, ∀ i j, F (w i) = F (w j) := by
      refine ⟨z,ne,?_⟩
      intro i j; cases i <;> cases j <;> simp [z,eq]
    obtain ⟨n,w,hw,s,e⟩ := (collision F hf C hc).mp a k
    exact hw (h n _ _ (s false) (s true) (e false true))
  · intro safe
    by_contra unbounded
    unfold boundedRead at unbounded
    push Not at unbounded
    have a : ∃ w ∈ C, ∀ i j, F (w i) = F (w j) := by
      apply (collision F hf C hc).mpr
      intro k
      obtain ⟨n,x,y,hx,hy,e,bad⟩ := unbounded k
      refine ⟨n,fun i => if i then y else x,bad,?_,?_⟩
      · intro i; cases i <;> simp [hx,hy]
      · intro i j; cases i <;> cases j <;> simp [e]
    obtain ⟨w,hw,e⟩ := a
    exact hw (safe _ _ (e false true))

theorem reversibleLimit (F : Row → Row) (hf : Continuous F)
    (lift : ∀ n y, sized n y → ∃ x, F x = y) :
    Function.Bijective F ↔ ∀ i : ℕ, boundedRead F (fun x => x i) := by
  constructor
  · intro b i
    apply (observable F hf _ (continuous_apply i)).mpr
    intro x y h
    rw [b.1 h]
  · intro h
    refine ⟨?_,ontoLimit F hf lift⟩
    intro x y e
    funext i
    exact (observable F hf _ (continuous_apply i)).mp (h i) x y e

theorem stepContinuous : Continuous step := by
  apply continuous_pi
  intro i
  have a : Continuous (fun x : Row => (x i,x (i+1))) :=
    (continuous_apply i).prodMk (continuous_apply (i+1))
  exact (continuous_of_discreteTopology (f:=fun p : Bool × Bool => p.1 ^^ p.2)).comp a

theorem failsEverywhere (i : ℕ) : ¬ boundedRead step (fun x => x i) := by
  intro h
  have e : step (fun _ => false) = step (fun _ => true) := by funext j; rfl
  have bad := (observable step stepContinuous _ (continuous_apply i)).mp h _ _ e
  contradiction

def complement (x : Row) : Row := fun i => !(x i)

theorem fibre (x y : Row) : step x = step y ↔ y = x ∨ y = complement x := by
  constructor
  · intro eq
    have a (i : ℕ) : (y (i+1) ^^ x (i+1)) = (y i ^^ x i) := by
      have b := congrFun eq i
      unfold step at b
      cases e : x i <;> cases f : y i <;> cases g : x (i+1) <;>
        cases h : y (i+1) <;> simp_all
    have c (i : ℕ) : (y i ^^ x i) = (y 0 ^^ x 0) := by
      induction i with
      | zero => rfl
      | succ i ih => exact (a i).trans ih
    cases e : (y 0 ^^ x 0) with
    | false =>
      left; funext i
      have u := (c i).trans e
      simpa using u
    | true =>
      right; funext i
      have u := (c i).trans e
      unfold complement
      revert u
      cases y i <;> cases x i <;> decide
  · rintro (rfl|rfl)
    · rfl
    · funext i; simp [step,complement]

theorem retained {B : Type} [TopologicalSpace B] [DiscreteTopology B]
    (g : Row → B) (hg : Continuous g) :
    boundedRead step g ↔ ∀ x, g x = g (complement x) := by
  rw [observable step stepContinuous g hg]
  constructor
  · exact fun h x => h x _ ((fibre _ _).mpr (.inr rfl))
  · intro h x y e
    rcases (fibre _ _).mp e with rfl|rfl
    · rfl
    · exact h x
end DeepThought.InverseHorizon
