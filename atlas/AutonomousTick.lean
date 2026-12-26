import SilentCounter
namespace DeepThought.AutonomousTick
open SilentCounter
noncomputable section

/-- A deterministic phase-only pause is absorbing. With reversibility,
it cannot even be entered from a different phase. -/
theorem no_entry {X : Type} (f : X → X) (inj : Function.Injective f)
    (x : X) (pause : f (f x) = f x) : f x = x := inj pause

/-- A finite pause followed by departure needs distinct internal states
at all occurrences of that same reading. -/
theorem dwell {X M : Type} (f : X × M → X × M) (s : X × M) (m : ℕ)
    (hold : ∀ i ≤ m, (f^[i] s).1 = s.1)
    (leave : (f^[m+1] s).1 ≠ s.1) : Nonempty (Fin (m+1) ↪ M) := by
  have sep (i j : ℕ) (h : i < j) (hj : j ≤ m) :
      (f^[i] s).2 ≠ (f^[j] s).2 := by
    intro e
    have eq : f^[i] s = f^[j] s :=
      Prod.ext ((hold i (by omega)).trans (hold j hj).symm) e
    let k := m+1-j
    have later := congrArg (f^[k]) eq
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show k+j = m+1 by unfold k; omega] at later
    exact leave ((congrArg Prod.fst later.symm).trans (hold (k+i) (by unfold k; omega)))
  refine ⟨⟨fun i => (f^[i.val] s).2,?_⟩⟩
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (sep _ _ h (by omega) e).elim
  · exact Fin.ext h
  · exact (sep _ _ h (by omega) e.symm).elim

variable {N : ℕ} (z : ZMod N)

def bump : Equiv.Perm (ZMod N × Bool) where
  toFun s := (s.1 + (if s.2 then z else 0),s.2)
  invFun s := (s.1 - (if s.2 then z else 0),s.2)
  left_inv := by intro s; simp
  right_inv := by intro s; simp

def flip : Equiv.Perm (ZMod N × Bool) where
  toFun s := (s.1,if s.1 = 0 then !s.2 else s.2)
  invFun s := (s.1,if s.1 = 0 then !s.2 else s.2)
  left_inv := by rintro ⟨x,b⟩; by_cases h : x = 0 <;> simp [h]
  right_inv := by rintro ⟨x,b⟩; by_cases h : x = 0 <;> simp [h]

def step := (bump z).trans flip

theorem running (i : ℕ) (hi : i < addOrderOf z) :
    (step z)^[i] (0,true) = (i • z,true) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have nz : (i+1) • z ≠ 0 := by
      intro e
      exact (not_le.mpr hi) (Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e))
    rw [Function.iterate_succ_apply',ih (by omega)]
    change (i • z + z,if i • z + z = 0 then !true else true) = _
    rw [← succ_nsmul]; simp only [nz,ite_false]

theorem rest [NeZero N] :
    (step z)^[addOrderOf z] (0,true) = (0,false) := by
  have pos := addOrderOf_pos z
  let i := addOrderOf z - 1
  have last : i+1 = addOrderOf z := by unfold i; omega
  have e : i • z + z = 0 := by
    rw [← succ_nsmul,last,← addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [← last,Function.iterate_succ_apply',running z i (by omega)]
  change (i • z + z,if i • z + z = 0 then !true else true) = _
  rw [e]; simp

theorem restart [NeZero N] :
    (step z)^[addOrderOf z + 1] (0,true) = (0,true) := by
  rw [Function.iterate_succ_apply',rest]
  simp [step,bump,flip]

theorem first [NeZero N] (i : ℕ) (hi : 0 < i) (lt : i < addOrderOf z + 1) :
    (step z)^[i] (0,true) ≠ (0,true) := by
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|h
  · rw [e,rest]; simp
  rw [running z i h]
  intro eq
  have hz : i • z = 0 := congrArg Prod.fst eq
  exact (not_le.mpr h) (Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz))

theorem frozen (hz : z ≠ 0) : step z (z,false) = (z,false) := by
  simp [step,bump,flip,hz]

def choices (s : ZMod N × Bool) (m : ℕ) : List Bool :=
  (List.range m).map fun j => ((step z)^[j] s).2

variable {z} {r : ZMod N} {d : ℕ} (C : Clock r d z)

theorem same_archive (s t : ZMod N × Bool) (m : ℕ) :
    indist C (choices z s m) (choices z t m) := by
  apply trace
  simp [choices]

theorem faithful (s : ZMod N × Bool) (m : ℕ) :
    AffineDepth.act r ((choices z s m).flatMap C.code) s.1 = ((step z)^[m] s).1 := by
  induction m with
  | zero => simp [choices,AffineDepth.act]
  | succ m ih =>
    rw [display] at ih ⊢
    have h : choices z s (m+1) = choices z s m ++ [((step z)^[m] s).2] := by
      simp [choices,List.range_succ]
    rw [h,List.count_append,add_smul,← add_assoc,ih,Function.iterate_succ_apply']
    generalize (step z)^[m] s = t
    rcases t with ⟨x,b⟩
    cases b <;> simp [step,bump,flip]

theorem diverge (hz : z ≠ 0) :
    (step z (z,true)).1 ≠ (step z (z,false)).1 := by
  rw [frozen z hz]
  simpa [step,bump,flip] using hz

end
end DeepThought.AutonomousTick
