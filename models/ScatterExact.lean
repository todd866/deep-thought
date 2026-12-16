import ScatterBlind
import ScatterFibre

/-! With the initial cell budgets fixed, every exact analogue history
in the cube family has a full fibre homeomorphic to Cantor space. No
condition on the output line or on past records needs to be added. -/
namespace DeepThought.ScatterExact
open Function ScatterGate ScatterLine ScatterFibre ScatterCube
noncomputable section

def fibre (p : Cube) : Set (State Bool) :=
  {s | FiniteEnergy s ∧ total s = 178/3 ∧
    (∀ n, ScatterGate.sq (s.2.1 n) = (1/4 : ℝ)^n) ∧
    ∀ n, (step^[n] s).1 = (step^[n] (seed p)).1}

private theorem no_output {u : Line Bool} (hu : finiteLine u) (hz : stored u = 0) : u = 0 := by
  funext n i
  have h : ScatterGate.sq (u n) ≤ stored u :=
    Summable.le_tsum hu n (fun j _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hi : (u n i)^2 ≤ ScatterGate.sq (u n) :=
    Finset.single_le_sum (f := fun k => (u n k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hi.trans (h.trans hz.le)) (sq_nonneg _))

theorem exhausted {p : Cube} {s : State Bool} (h : s ∈ fibre p) : s.2.2 = 0 := by
  obtain ⟨hf, ht, he, hv⟩ := h
  have hi : s.1 = (seed p).1 := hv 0
  have equal : stored s.2.1 = stored (seed p).2.1 := by
    simp only [stored, he, seed, cell]
  have hz : stored (seed p).2.2 = 0 := by simp [seed, stored, ScatterGate.sq]
  apply no_output hf.2
  have e := (budget p).2
  rw [total, hz] at e
  rw [total, hi, equal] at ht
  linarith

private theorem alternatives {v w : Vec Bool} (hc : err v = err w)
    (he : ScatterGate.sq v = ScatterGate.sq w) :
    ∃ b : Bool, ∀ i, (if b then -w (!i) else w i) = v i := by
  rcases two_choices hc he with h | h
  · exact ⟨false, fun i => congrFun h.symm i⟩
  · refine ⟨true, fun i => ?_⟩
    rw [h]
    cases i <;> simp [avg] <;> ring

/-- The independent sign choices exhaust the ambiguity. -/
theorem full (p : Cube) : Set.range (ScatterBlind.seed p) = fibre p := by
  ext s
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(ScatterBlind.budget p b).1, (ScatterBlind.budget p b).2,
      ScatterBlind.cell p b, (ScatterBlind.history p b).1⟩
  · intro h
    have ho := exhausted h
    obtain ⟨_, _, he, hv⟩ := h
    obtain ⟨hi, hc⟩ := (forward_iff _ _).mp hv
    have choose (n : ℕ) := alternatives (hc n) ((he n).trans (cell p n).symm)
    use fun n => (choose n).choose
    refine Prod.ext hi.symm (Prod.ext ?_ ho.symm)
    funext n i
    exact (choose n).choose_spec i

theorem cantor (p : Cube) : Nonempty ((ℕ → Bool) ≃ₜ ↥(fibre p)) :=
  ⟨(ScatterBlind.embedding p).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (full p))⟩

theorem same_past {p : Cube} {s : State Bool} (h : s ∈ fibre p) (n : ℕ) :
    (undo^[n] s).1 = (undo^[n] (seed p)).1 := by
  rw [← full] at h
  obtain ⟨b, rfl⟩ := h
  exact (ScatterBlind.history p b).2 n

end
end DeepThought.ScatterExact
