import KickFlow

/-! Propagate arbitrary second-row changes to the first row. At a
multiple of a gap the attainable image can only shrink. -/
namespace DeepThought.KickImage
open Function KickFlow
variable {n : ℕ}

def response (d : Equiv.Perm (Fin n)) (t : ℕ) (v : Row n) :=
  (run d t (0,v)).1

theorem add (d : Equiv.Perm (Fin n)) (t : ℕ) (u v : Row n) :
    response d t (u+v) = response d t u + response d t v := by
  have h := congrArg Prod.fst (linear d t (0,u) (0,v))
  simpa only [response,Prod.mk_add_mk,zero_add,Prod.fst_add] using h

theorem move (d : Equiv.Perm (Fin n)) (t : ℕ) (u : Row n) :
    response d t (shift d u) = shift d (response d t u) :=
  congrArg Prod.fst (equivariant d t (0,u))

theorem commute (d : Equiv.Perm (Fin n)) (t k : ℕ) (x : Pair n) :
    run d k (response d t x.1,response d t x.2) =
      (response d t (run d k x).1,response d t (run d k x).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold run at *
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    simp only [tick,move,add]

theorem zero (d : Equiv.Perm (Fin n)) (t : ℕ) : response d t 0 = 0 := by
  simpa using (add d t 0 0).symm

theorem follows (d : Equiv.Perm (Fin n)) (t : ℕ) (x : Pair n)
    (h : x.1 ∈ Set.range (response d t)) :
    (run d t x).1 ∈ Set.range (response d t) := by
  obtain ⟨v,hv⟩ := h
  have split : x = (response d t v,response d t 0) + ((0,x.2) : Pair n) := by
    simp [hv,zero]
  have eq := congrArg Prod.fst (linear d t (response d t v,response d t 0) (0,x.2))
  rw [← split,Prod.fst_add,show (response d t v,response d t 0) =
      (response d t (v, (0 : Row n)).1,response d t (v, (0 : Row n)).2) from rfl,
      commute] at eq
  refine ⟨(run d t (v,0)).1 + x.2,?_⟩
  rw [add,eq]
  rfl

theorem repeats (d : Equiv.Perm (Fin n)) (t k : ℕ) (x : Pair n)
    (h : x.1 ∈ Set.range (response d t)) :
    (run d (t*k) x).1 ∈ Set.range (response d t) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,run,iterate_add_apply]
    exact follows d t _ ih

theorem nested (d : Equiv.Perm (Fin n)) {t u : ℕ} (div : t ∣ u) :
    Set.range (response d u) ⊆ Set.range (response d t) := by
  obtain ⟨k,rfl⟩ := div
  rintro _ ⟨v,rfl⟩
  exact repeats d t k (0,v) ⟨0,zero d t⟩

/-- Finiteness and reversibility give the reverse inclusion for the whole
    invariant cylinder. No period bound is needed here. -/
theorem cylinder (d : Equiv.Perm (Fin n)) (t : ℕ) (x : Pair n) :
    (run d t x).1 ∈ Set.range (response d t) ↔ x.1 ∈ Set.range (response d t) := by
  refine ⟨fun h => ?_,follows d t x⟩
  let e := Equiv.ofBijective (run d t) (invertible d t)
  have per : e^[minimalPeriod e x] x = x := isPeriodicPt_minimalPeriod e x
  have pos := minimalPeriod_pos_of_mem_periodicPts (e.injective.mem_periodicPts x)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hk,iterate_succ_apply] at per
  have step (j : ℕ) : (e^[j] (e x)).1 ∈ Set.range (response d t) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [iterate_succ_apply']
      exact follows d t _ ih
  exact per ▸ step k

end DeepThought.KickImage
