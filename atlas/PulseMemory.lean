import PulseProgram
namespace DeepThought.PulseMemory
open DeepThought.PulseProgram
variable {S A Y : Type} (step : A → S → S) (read : S → Y)

/-- Agreement under every future experiment, including the empty one. -/
def agree (x y : S) := ∀ w, read (act step w x) = read (act step w y)

theorem prependWord (u : List A) {x y : S} (h : agree step read x y) :
    agree step read (act step u x) (act step u y) := by
  intro w
  simpa only [compose, Function.comp_apply] using h (u ++ w)

/-- A finite reversible machine can hide a distinction from the current
readout but cannot destroy its detectability by future pulse words. -/
theorem noErase [Finite S] (rev : ∀ a, Function.Injective (step a))
    (u : List A) (x y : S) :
    agree step read (act step u x) (act step u y) ↔ agree step read x y := by
  let f : S × S → S × S := Prod.map (act step u) (act step u)
  have inj : Function.Injective f := by
    intro p q h
    exact Prod.ext (preserve step rev u (congrArg Prod.fst h))
      (preserve step rev u (congrArg Prod.snd h))
  let R := {p : S × S // agree step read p.1 p.2}
  let g : R → R := fun p => ⟨f p.val, prependWord step read u p.property⟩
  have gi : Function.Injective g := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  refine ⟨fun h => ?_, prependWord step read u⟩
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective gi (⟨f (x,y),h⟩ : R)
  have eq : p.val = (x,y) := inj (congrArg Subtype.val hp)
  have t := p.property
  rw [eq] at t
  exact t
/-- On the integers a reversible shift can move a distinction permanently
past a fixed detector when only forward pulses are available. -/
theorem infiniteShift :
    let shift := fun (_ : Unit) (x : ℤ) => x + 1
    let detect := fun (x : ℤ) => x = 0
    (∀ a, Function.Bijective (shift a)) ∧
    ¬ agree shift detect 0 1 ∧ agree shift detect 1 2 := by
  dsimp only
  refine ⟨fun _ => ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y-1,sub_add_cancel y 1⟩⟩, ?_, ?_⟩
  · intro h
    have t := h []
    simp [act] at t
  · have pos (w : List Unit) (x : ℤ) (h : 0 < x) :
        0 < act (fun _ z => z + 1) w x := by
      induction w generalizing x with
      | nil => exact h
      | cons _ _ ih => exact ih (x+1) (by omega)
    intro w
    exact propext ⟨fun h => False.elim ((pos w 1 (by decide)).ne' h),
      fun h => False.elim ((pos w 2 (by decide)).ne' h)⟩
end DeepThought.PulseMemory
