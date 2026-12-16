import MarkConservative
import CommitSphere
import ScatterReadLoops

/-! The unread torus retains many different loop classes. Its points
nevertheless cannot supply distinct permanent labels in a continuous
encoding into a recurrent memory. The spatial pointer is a direct
example with an exactly readable initial phase. -/
namespace DeepThought.MarkTopology
open MarkRecurrence MarkFactor MarkWrite CommitSphere ScatterPairs
noncomputable section

variable {X : Type*} [MetricSpace X] {g : X ≃ X} {r : ℝ}

/-- All points of any continuously encoded copy of the unread torus
have the same permanent label. Arbitrary distortion of the embedding
and additional memory coordinates are allowed. -/
theorem torus (ret : Recurrent g) (hr : 0 < r) (put : C(Torus,X)) (z w : Torus) :
    ∃ n, ∃ u, u ∈ visit g r (put z) n ∧ u ∈ visit g r (put w) n := by
  let p := PathConnectedSpace.somePath z w
  exact collision ret hr (Path.refl (put z)) (p.map put.continuous)

/-- The domain is the remaining states after any finite dial record. -/
theorem unread (ret : Recurrent g) (hr : 0 < r) (N : ℕ) (z : Torus) (m : Circle)
    (put : C(↥(ScatterRegister.remaining N z m),X)) (a b : ↥(ScatterRegister.remaining N z m)) :
    ∃ n, ∃ u, u ∈ visit g r (put a) n ∧ u ∈ visit g r (put b) n := by
  let h := ScatterRegister.tail N z m
  have aux := torus ret hr (put.comp ⟨h,h.continuous⟩) (h.symm a) (h.symm b)
  simpa using aux

abbrev Surface := {v : Pointer // lengthSq v = 1}

def ready : Surface := ⟨north,by simp [lengthSq,north]⟩
def saved (z : Circle) : Surface := ⟨((z : ℂ),0),by simp [lengthSq]⟩

def stroke (z : Circle) : Path ready (saved z) where
  toFun t := ⟨write (t.val * (Real.pi/2)) z north, by
    rw [fixed_length]; exact ready.property⟩
  source' := by apply Subtype.ext; simp [ready,start]
  target' := by apply Subtype.ext; simp [saved,copy]
  continuous_toFun := (continuous_write
    (continuous_subtype_val.mul continuous_const) continuous_const continuous_const).subtype_mk _

theorem exact : Function.Injective saved := by
  intro z w h
  exact Circle.ext (congrArg (fun p : Surface => p.val.1) h)

theorem lost {h : Surface ≃ Surface} (ret : Recurrent h) (hr : 0 < r) (z w : Circle) :
    ∃ n, ∃ u, u ∈ visit h r (saved z) n ∧ u ∈ visit h r (saved w) n :=
  collision ret hr (stroke z) (stroke w)

end
end DeepThought.MarkTopology
