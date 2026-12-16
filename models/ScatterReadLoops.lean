import ScatterLoops
import ScatterRegister

/-! Even after every observed block is fixed, each unobserved phase
still carries its own integer winding. No uniform bound is needed. -/
namespace DeepThought.ScatterReadLoops
open ScatterPairs ScatterLoops ScatterRegister
noncomputable section

def recorded (N : ℕ) (z : Torus) (m : Circle) : C(Torus, ↥(remaining N z m)) :=
  ⟨tail N z m, (tail N z m).continuous⟩

theorem winding (N : ℕ) (z : Torus) (m : Circle) (k l : ℕ → ℤ) :
    ((loop (recorded N z m) k).Homotopic
      (loop (recorded N z m) l)) ↔ k = l :=
  separate (f := recorded N z m)
    (d := ⟨(tail N z m).symm, (tail N z m).symm.continuous⟩) (tail N z m).left_inv k l

/-- The same loops remain distinct even if we forget the whole
pointer record and allow the first N phases to vary again. -/
def unrecorded (N : ℕ) (z : Torus) (m : Circle) : C(Torus, Torus) :=
  ⟨fun u => (tail N z m u).val, continuous_subtype_val.comp (tail N z m).continuous⟩

theorem after_forgetting (N : ℕ) (z : Torus) (m : Circle) (k l : ℕ → ℤ) :
    (loop (unrecorded N z m) k).Homotopic (loop (unrecorded N z m) l) ↔ k = l := by
  let d : C(Torus,Torus) := ⟨fun u i => u (N+i), continuous_pi (fun i => continuous_apply _)⟩
  exact separate (d := d) (fun u => (tail N z m).left_inv u) k l

end
end DeepThought.ScatterReadLoops
