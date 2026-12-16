import WindingTest

/-! A countable product of twisted phases. Each instrument can combine any
finite set of phases before committing a bit. This uses the product topology,
without taking an infinite product of complex numbers or a sum of energies. -/
namespace DeepThought.WindingTower
open TorusTwist TwistRecord WindingTest CommitTape
noncomputable section

abbrev Wind := ℕ → ℤ
abbrev Phases := ℕ → Circle
abbrev Base := ℕ → ℝ × ℝ

/-- A continuous change of phase references over the same base may use all
coordinates. Its translation rule on each component is the seam ratio. -/
def Gauge (A B : Wind) : Prop :=
  ∃ f : Base → Phases, Continuous f ∧ ∀ (x : Base) (p r : Wind) (j : ℕ),
    f (fun i => ( (x i).1 + p i, (x i).2 + r i)) j =
      seam (A j - B j) (p j) (x j).2 * f x j

theorem gauge_exact (A B : Wind) : Gauge A B ↔ A = B := by
  constructor
  · rintro ⟨f, hc, rule⟩
    funext j
    apply sub_eq_zero.mp
    apply (global_iff _).mp
    refine ⟨fun a => f (fun _ => a) j,
      (continuous_apply j).comp (hc.comp (continuous_pi fun _ => continuous_id)), ?_, ?_⟩
    · intro x y
      simpa using rule (fun _ => (x,y)) (fun _ => 1) (fun _ => 0) j
    · intro x y
      simpa [seam] using rule (fun _ => (x,y)) (fun _ => 0) (fun _ => 1) j
  · rintro rfl
    exact ⟨fun _ _ => 1, continuous_const, by simp [seam]⟩

def advance (q : ℤ) (A p a : Wind) : Equiv.Perm Phases :=
  Equiv.mulLeft (fun i => seam (A i) (p i) ((a i : ℝ)/q))

theorem continuous_both_ways (q : ℤ) (A p a : Wind) :
    Continuous (advance q A p a) ∧ Continuous (advance q A p a).symm := by
  change Continuous (fun z : Phases => _ * z) ∧ Continuous (fun z : Phases => _ * z)
  exact ⟨continuous_const.mul continuous_id, continuous_const.mul continuous_id⟩

def joint (s : Finset ℕ) (z : Phases) := bit (∏ i ∈ s, z i)

def records (q : ℤ) (A : Wind) (tape : Tape) (p a : Wind) (s : Finset ℕ)
    (z : Phases) : Record :=
  future (advance q A p a) (joint s) (tape,z)

/-- Joint tests permit arbitrary finite products, including singletons.
Even their complete futures recover only coordinatewise residues. -/
theorem records_iff {q : ℤ} (hq : 0 < q) (A B : Wind) (tape : Tape) :
    records q A tape = records q B tape ↔ ∀ j, q ∣ A j - B j := by
  constructor
  · intro h j
    apply (grid_iff hq (A j) (B j)).mp
    intro r t
    have obs (z : Circle) : bit (seam (A j) t ((r : ℝ)/q) * z) =
        bit (seam (B j) t ((r : ℝ)/q) * z) := by
      have eq := congrFun (congrFun (congrFun (congrFun h
        (fun _ => t)) (fun _ => r)) {j}) (fun _ => z)
      have e := (same_tape_iff _ _ _ _ _ _).mp eq 1
      simpa [joint, advance] using e
    apply Equiv.ext
    intro z
    rw [integer_return, integer_return, rotations obs]
  · intro h
    funext p a s z
    have eq : advance q A p a = advance q B p a := by
      apply Equiv.ext
      intro v
      funext i
      exact DFunLike.congr_fun ((grid_iff hq _ _).mpr (h i) (a i) (p i)) (v i)
    exact same_initial _ _ _ _ _ eq

/-- Given any proposed coordinatewise ceiling, there is another family above
it in every coordinate with the same observed histories from identical starts. -/
theorem beyond_every_bound {q : ℤ} (hq : 0 < q) (A bound : Wind) :
    ∃ B : Wind, (∀ i, bound i < B i) ∧ ¬ Gauge A B ∧
      ∀ tape, records q A tape = records q B tape := by
  choose B large same distinct using fun i => unbounded hq (A i) (bound i)
  refine ⟨B, large, ?_, fun tape => (records_iff hq A B tape).mpr
    fun i => (grid_iff hq _ _).mp (same i)⟩
  intro h
  exact distinct 0 ((relabel_iff _ _).mpr (congrFun ((gauge_exact _ _).mp h) 0))

end
end DeepThought.WindingTower
