import KickAdjacent

/-! Adjacent triples work for up to two ticks. Tick three is the first
collision, even if the entire final array can be inspected. -/
namespace DeepThought.KickThreshold
open ArrayLine ArrayIntegral KickSpread KickCode KickAdjacent Function
variable {t : ℕ}

theorem first (x : Space) (i j : ℤ) : (KickFront.flip x i j).1 = (x j).1 := by
  by_cases e : j = i <;> simp [KickFront.flip,e]

theorem short (p : ℕ) (limit : p ≤ 2) (x : Space) (i j : ℤ) (ne : j+1 ≠ i) :
    (prev^[p] (KickFront.flip x i) j).1 = (prev^[p] x j).1 := by
  have e : KickFront.flip x i (j+1) = x (j+1) := update_of_ne ne _ _
  have cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact first x i j
  · simp [prev,first,e]
  · simp [iterate_succ_apply',prev,first,e]

theorem single (x z : Space) (limit : t ≤ 2) (h : During t x z) :
    ∃ i : ℤ, ∀ j : ℤ, j+1 ≠ i → (prev^[t] z j).1 = (x j).1 := by
  have restore := (show LeftInverse prev ArrayLine.next from undo).iterate
  rcases h with rfl | ⟨p,q,rfl,i,rfl⟩
  · exact ⟨0,fun j _ => congrArg Prod.fst (congrFun (restore t x) j)⟩
  · refine ⟨i,fun j ne => ?_⟩
    rw [iterate_add_apply,restore q,short p (by omega) _ _ _ ne,restore p]

def listen (t : ℕ) (z : Space) (k : ℕ) :=
  let f := fun r : ℕ => (prev^[t] z (↑(3*k+r) : ℤ)).1
  vote (f 0,f 1,f 2)

theorem correct (limit : t ≤ 2) {x z : Space} {u : Bits}
    (code : Adjacent x u) (h : During t x z) : listen t z = u := by
  obtain ⟨i,ok⟩ := single x z limit h
  funext k
  have atSite (r : ℕ) (hr : r < 3) (ne : (↑(3*k+r) : ℤ)+1 ≠ i) :
      (prev^[t] z (↑(3*k+r) : ℤ)).1 = u k := (ok _ ne).trans (code k r hr)
  apply majority
  by_cases a : (↑(3*k+0) : ℤ)+1 = i
  · exact .inr (.inr ⟨atSite 1 (by decide) (by omega),atSite 2 (by decide) (by omega)⟩)
  by_cases b : (↑(3*k+1) : ℤ)+1 = i
  · exact .inr (.inl ⟨atSite 0 (by decide) a,atSite 2 (by decide) (by omega)⟩)
  exact .inl ⟨atSite 0 (by decide) a,atSite 1 (by decide) b⟩

theorem sharp (t : ℕ) :
    (∃ judge : Space → Bits, ∀ x u z, Adjacent x u → During t x z → judge z = u) ↔
      t ≤ 2 := by
  constructor
  · intro ok
    by_contra h
    apply impossible (t-3)
    rwa [show 3+(t-3) = t by omega]
  · exact fun h => ⟨listen t,fun _ _ _ => correct h⟩

end DeepThought.KickThreshold
