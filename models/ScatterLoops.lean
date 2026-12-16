import ScatterPhase
import ScatterWinding
import ScatterResolution

/-! Every integer sequence occurs as the winding counts of a single
loop of compatible initial states. In protected pairs the counts survive
any based homotopy, even through states outside the exact torus. -/
namespace DeepThought.ScatterLoops
open ScatterCube ScatterPairs ScatterPhase ScatterWinding
open ScatterTolerance (barrier)
noncomputable section

abbrev Turns := AddCircle (1 : ℝ)

def wheel : Turns ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

variable {X : Type} [TopologicalSpace X]

def start (f : C(Torus, X)) := f (fun _ => wheel 0)

def loop (f : C(Torus, X)) (k : ℕ → ℤ) : Path (start f) (start f) where
  toFun t := f (fun n => wheel (lap (k n) t))
  continuous_toFun := f.continuous.comp
    (continuous_pi fun n => wheel.continuous.comp (lap (k n)).continuous)
  source' := by simp [start]
  target' := by simp [start]

def decode (g : C(X, Circle)) : C(X, Turns) :=
  ⟨fun s => wheel.symm (g s), wheel.symm.continuous.comp g.continuous⟩

variable {f : C(Torus, X)} {g : C(X, Circle)} {n : ℕ}

theorem origin (hg : ∀ z, g (f z) = z n) : 0 = decode g (start f) := by
  change 0 = wheel.symm (g (f (fun _ => wheel 0)))
  rw [hg, Homeomorph.symm_apply_apply]

theorem projected (hg : ∀ z, g (f z) = z n) (k : ℕ → ℤ) :
    ((loop f k).map (decode g).continuous).cast (origin hg) (origin hg) = lap (k n) := by
  ext t
  change wheel.symm (g (f (fun i => wheel (lap (k i) t)))) = _
  rw [hg, Homeomorph.symm_apply_apply]

theorem conserved {k l : ℕ → ℤ} (h : (loop f k).Homotopic (loop f l))
    (hg : ∀ z, g (f z) = z n) : k n = l n := by
  have e := (h.map (decode g)).pathCast (origin hg) (origin hg)
  rw [projected hg, projected hg] at e
  exact lap_injective e

theorem separate {d : C(X, Torus)} (hd : Function.LeftInverse d f) (k l : ℕ → ℤ) :
    (loop f k).Homotopic (loop f l) ↔ k = l := by
  constructor
  · intro h
    funext i
    let proj : C(X, Circle) := ⟨fun x => d x i, (continuous_apply i).comp d.continuous⟩
    exact conserved (g := proj) h (fun z => congrFun (hd z) i)
  · rintro rfl
    exact Path.Homotopic.refl _

variable {ε : ℕ → ℝ}

/-- Even a single protected pair retains a winding regardless of what
happens in the other coordinates. -/
theorem monitored {p : Cube} {J : Set ℕ} {he : ∀ i, 0 ≤ ε i} {k l : ℕ → ℤ}
    (h : (loop (includeAngles p J he) k).Homotopic (loop (includeAngles p J he) l))
    (hn : n ∈ J) (ht : ε n < barrier p n) : k n = l n :=
  conserved h (recover_angle he hn ht)

theorem robust (p : Cube) {he : ∀ i, 0 ≤ ε i} (ht : ∀ n, ε n < barrier p n)
    (k l : ℕ → ℤ) :
    let f := includeAngles p Set.univ he
    (loop f k).Homotopic (loop f l) ↔ k = l := by
  refine ⟨fun h => funext (fun n => monitored h (Set.mem_univ _) (ht n)), ?_⟩
  rintro rfl
  exact Path.Homotopic.refl _

/-- No speed restriction on the loop parameter, which indexes candidate
states, not physical time. The sequence of integers may be unbounded. -/
theorem relative_errors (p : Cube) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1/2)
    (k l : ℕ → ℤ) :
    let he : ∀ n : ℕ, 0 ≤ r * (1/4 : ℝ)^n := fun _ => by positivity
    let f := includeAngles p Set.univ he
    (loop f k).Homotopic (loop f l) ↔ k = l :=
  robust p (relative p lt) k l

/-- One exact paired scan and one scan with any positive uniform absolute
allowance still admit distinct based loop classes for all integer sequences. -/
theorem second_scan (p : Cube) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : C(Torus, ↥(ScatterResolution.relaxed p δ)), ∀ k l : ℕ → ℤ,
      (loop f k).Homotopic (loop f l) ↔ k = l := by
  obtain ⟨f, d, h⟩ := ScatterResolution.retract p hd
  exact ⟨f, separate h⟩

end
end DeepThought.ScatterLoops
