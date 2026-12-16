import ReaderBlocks
import ArrayRoute

/-! A perfect noiseless code can fail even to protect a single decision.
All starts are admissible, and one report may be flipped. -/
namespace DeepThought.ReaderDecision
open Function Finset ReaderTree ReaderDistance ReaderBlocks
variable {X A I : Type*} [Fintype I] {n : ℕ}

def Protects (code : X → I → Bool) (label : X → A) :=
  ∃ judge : (I → Bool) → A, ∀ x r, hammingDist (code x) r ≤ 1 → judge r = label x

theorem indistinguishable {code : X → I → Bool} {label : X → A}
    (ok : Protects code label) {x y : X} (near : hammingDist (code x) (code y) ≤ 2) :
    label x = label y := by
  obtain ⟨judge,h⟩ := ok
  obtain ⟨z,a,b⟩ := overlap (e := 1) (code x) (code y) near
  exact (h x z a).symm.trans (h y z b)

/-- Change one coordinate at a time, staying in the entire product. -/
theorem connected {B J : Type*} [Fintype J] (f : (J → B) → A)
    (step : ∀ u v i, (∀ j, j ≠ i → u j = v j) → f u = f v) (x y : J → B) :
    f x = f y := by
  classical
  let z (s : Finset J) (j : J) := if j ∈ s then y j else x j
  have h (s : Finset J) : f x = f (z s) := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert a s _ ih =>
      refine ih.trans (step _ _ a ?_)
      intro j hj
      simp [z,hj]
  simpa [z] using h univ

theorem saturated {code : X → I → Bool} {label : X → A}
    (full : Surjective code) (ok : Protects code label) (x y : X) : label x = label y := by
  obtain ⟨judge,h⟩ := ok
  have move (u v : I → Bool) (i : I) (eq : ∀ j, j ≠ i → u j = v j) :
      judge u = judge v := by
    obtain ⟨a,rfl⟩ := full u
    have sub : univ.filter (fun j => code a j ≠ v j) ⊆ {i} := by
      intro j hj
      exact mem_singleton.mpr (by_contra fun ne => (mem_filter.mp hj).2 (eq j ne))
    have d : hammingDist (code a) v ≤ 1 := (card_le_card sub).trans (by simp)
    exact (h a _ (by simp : hammingDist (code a) (code a) ≤ 1)).trans (h a _ d).symm
  exact (h x (code x) (by simp)).symm.trans
    ((connected judge move _ _).trans (h y (code y) (by simp)))

/-- Applied to the moving observer of the noiseless ring theorem. -/
theorem mobile {d : Equiv.Perm (Fin n)} {i : Fin n} (len : minimalPeriod d i = n) (m : ℕ)
    {label : ArrayClock.State n → A}
    (ok : Protects (fun x (r : Fin (n.gcd (2^m)) × Fin (2 * (n / n.gcd (2^m)))) =>
      ArrayRoute.route d i m x r.1 r.2) label) (x y : ArrayClock.State n) :
    label x = label y := by
  refine saturated ?_ ok x y
  intro v
  obtain ⟨a,ha⟩ := (ArrayRoute.mobile d i len m).2 (fun j k => v (j,k))
  exact ⟨a,funext (fun r => congrFun (congrFun ha r.1) r.2)⟩

def triples (x : Config n) (r : Fin n × Fin 3) := pulse r.2.val (x r.1)

theorem adjacent (x y : Config n) (i : Fin n) (eq : ∀ j, j ≠ i → x j = y j) :
    hammingDist (triples x) (triples y) ≤ 2 := by
  rw [total,Fintype.sum_prod_type,sum_eq_single i]
  · change (∑ k : Fin 3, gap (x i) (y i) k.val) ≤ 2
    rw [Fin.sum_univ_eq_sum_range]
    by_cases e : x i = y i
    · simp [gap,e,miss]
    · simpa [sum_range_succ] using (ReaderBlocks.triple _ _ e 0).le
  · intro j _ ne
    simp [triples,eq j ne,miss]
  · simp

/-- Three reads at each site detect a single error. Without the two
adaptive reads they cannot protect any nonconstant label on all starts. -/
theorem survey {label : Config n → A} (ok : Protects triples label) (x y : Config n) :
    label x = label y :=
  connected label (fun a b i h => indistinguishable ok (adjacent a b i h)) x y

end DeepThought.ReaderDecision
