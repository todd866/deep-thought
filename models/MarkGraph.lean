import MarkFactor

/-! Interpret an arbitrary undirected error graph by an actual metric
and check finite witnesses against the same all-time separation predicate. -/
namespace DeepThought.MarkGraph
open MarkRecurrence MarkFactor
noncomputable section

variable {X A : Type*} [DecidableEq X]

def allowed (edge : X → X → Bool) (x y : X) : Prop :=
  x = y ∨ edge x y = true ∨ edge y x = true

instance (edge : X → X → Bool) (x y : X) : Decidable (allowed edge x y) := by
  unfold allowed
  infer_instance

def weight (edge : X → X → Bool) (x y : X) : ℝ :=
  if x = y then 0 else if allowed edge x y then 1 else 2

@[instance_reducible] def metric (edge : X → X → Bool) : MetricSpace X where
  dist := weight edge
  dist_self x := by simp [weight]
  dist_comm x y := by
    have eq : allowed edge x y ↔ allowed edge y x := by
      unfold allowed
      exact or_congr eq_comm or_comm
    simp only [weight,eq,eq_comm (a := x)]
  dist_triangle x y z := by
    by_cases h : x = y
    · subst x; simp [weight]
    by_cases j : y = z
    · subst y; simp [weight]
    unfold weight
    rw [ite_eq_right h,ite_eq_right j]
    split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra ne
    change weight edge x y = 0 at h
    unfold weight at h
    rw [ite_eq_right ne] at h
    split at h <;> norm_num at h

theorem close (edge : X → X → Bool) (x y : X) :
    weight edge x y < 2 ↔ allowed edge x y := by
  by_cases h : x = y
  · simp [weight,allowed,h]
  · unfold weight
    rw [ite_eq_right h]
    by_cases a : allowed edge x y <;> simp [a]

def Permanent (edge : X → X → Bool) (f : X → X) (x y : X) :=
  letI := metric edge
  Apart f 2 x y

theorem protect (edge : X → X → Bool) (f : X → X) (label : X → A) (p : Equiv.Perm A)
    (x y : X) (same : ∀ a b, allowed edge a b → label a = label b)
    (advance : ∀ a, label (f a) = p (label a)) (ne : label x ≠ label y) :
    Permanent edge f x y := by
  let := metric edge
  have c : Code f 2 label p := ⟨fun {a b} h => same a b ((close edge a b).mp h),advance⟩
  exact protects c ne

theorem meet (edge : X → X → Bool) (f : X → X) (x y : X) (k : ℕ) (a b : ℕ → X)
    (src : a 0 = x ∧ b 0 = y) (last : a k = b k)
    (steps : ∀ i : Fin k, allowed edge (a (i.val+1)) (f (a i.val)) ∧
      allowed edge (b (i.val+1)) (f (b i.val))) :
    ¬ Permanent edge f x y := by
  let := metric edge
  have ha : a k ∈ visit f 2 x k := (MarkReach.paths k).mpr
    ⟨a,src.1,rfl,fun i hi => (close edge _ _).mpr (steps ⟨i,hi⟩).1⟩
  have hb : a k ∈ visit f 2 y k := (MarkReach.paths k).mpr
    ⟨b,src.2,last.symm,fun i hi => (close edge _ _).mpr (steps ⟨i,hi⟩).2⟩
  exact fun h => Set.disjoint_left.mp (h k) ha hb

end
end DeepThought.MarkGraph
