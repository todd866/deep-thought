import MarkRecurrence

/-! The row of a memory lists all states it can never be confused with.
For chain recurrent reversible dynamics, the rows form a canonical
permutation factor. Compactness makes its alphabet finite. -/
namespace DeepThought.MarkFactor
open MarkRecurrence Set Metric
noncomputable section

variable {X : Type*} [MetricSpace X] {r : ℝ} {x y : X}

structure Code (f : X → X) (r : ℝ) {A : Type*} (label : X → A) (p : Equiv.Perm A) : Prop where
  local_eq : ∀ {x y}, dist x y < r → label x = label y
  step : ∀ x, label (f x) = p (label x)

variable {f : X → X} {A : Type*} {label : X → A} {p : Equiv.Perm A}

theorem follows (c : Code f r label p) (n : ℕ) (h : y ∈ visit f r x n) :
    label y = p^[n] (label x) := by
  induction n generalizing y with
  | zero => exact congrArg label (show y = x from h)
  | succ n ih =>
    obtain ⟨w,hw,hy⟩ := h
    rw [c.local_eq (show dist y (f w) < r from hy), c.step, ih hw, Function.iterate_succ_apply']

theorem protects (c : Code f r label p) (hne : label x ≠ label y) : Apart f r x y := by
  intro n
  exact disjoint_left.mpr fun z hx hy => hne ((p.injective.iterate n)
    ((follows c n hx).symm.trans (follows c n hy)))

theorem finite [CompactSpace X] (hr : 0 < r) (c : Code f r label p) :
    (range label).Finite := by
  obtain ⟨t,h⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ball x r)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hr⟩)
  apply (t.finite_toSet.image label).subset
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (h (mem_univ z))
  obtain ⟨ha',d⟩ := mem_iUnion.mp ha
  exact ⟨a,ha',(c.local_eq (mem_ball.mp d)).symm⟩

theorem clopen (hr : 0 < r) (c : Code f r label p) (a : A) :
    IsClopen {x : X | label x = a} := by
  constructor
  · rw [← isOpen_compl_iff]
    refine Metric.isOpen_iff.mpr (fun z hz => ⟨r,hr,fun w hw => ?_⟩)
    exact fun e => hz ((c.local_eq (mem_ball.mp hw)).symm.trans e)
  · refine Metric.isOpen_iff.mpr (fun z hz => ⟨r,hr,fun w hw => ?_⟩)
    exact (c.local_eq (mem_ball.mp hw)).trans hz

def row (f : X → X) (r : ℝ) (x : X) := {y | Apart f r x y}

def push (g : X ≃ X) : Equiv.Perm (Set X) where
  toFun s := g.symm ⁻¹' s
  invFun s := g ⁻¹' s
  left_inv s := by ext; simp
  right_inv s := by ext; simp

variable {g : X ≃ X}

theorem canonical (ret : Recurrent g) (hr : 0 < r) :
    Code g r (row g r) (push g) where
  local_eq := by
    intro a b h
    ext z
    exact ⟨fun hz => nearby ret hz (by rwa [dist_comm]), fun hz => nearby ret hz h⟩
  step := by
    intro a
    ext z
    change Apart g r (g a) z ↔ Apart g r a (g.symm z)
    simpa only [Equiv.apply_symm_apply] using
      (invariant (x := a) (y := g.symm z) ret hr)

theorem sharp (ret : Recurrent g) (hr : 0 < r) :
    Apart g r x y ↔ row g r x ≠ row g r y := by
  refine ⟨fun h eq => ?_, protects (canonical ret hr)⟩
  have hy : y ∈ row g r x := h
  rw [eq] at hy
  exact disjoint_left.mp (hy 0) (show y ∈ visit g r y 0 from rfl) rfl

/-- Every other error-tolerant factor is constant on equal rows. -/
theorem finest (ret : Recurrent g) (hr : 0 < r) (c : Code g r label p)
    (same : row g r x = row g r y) : label x = label y := by
  by_contra h
  exact (sharp ret hr).mp (protects c h) same

theorem connected [PreconnectedSpace X] (ret : Recurrent g) (hr : 0 < r) (x y : X) :
    ∃ n, ∃ z, z ∈ visit g r x n ∧ z ∈ visit g r y n := by
  have hc := clopen hr (canonical ret hr) (row g r x)
  have all := hc.eq_univ (Set.nonempty_of_mem (show x ∈ {u | row g r u = row g r x} from rfl))
  have same : row g r y = row g r x := (Set.eq_univ_iff_forall.mp all) y
  by_contra h
  apply (sharp (x := x) (y := y) ret hr).mp _ same.symm
  exact fun n => disjoint_left.mpr fun z hx hy => h ⟨n,z,hx,hy⟩

end
end DeepThought.MarkFactor
