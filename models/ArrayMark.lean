import MarkGraph
import ArraySector

/-! A single overwrite channel permits exactly the separations outside its wiring cycle. -/
namespace DeepThought.ArrayMark
open Function Equiv ArrayTrace ArraySector MarkGraph MarkRecurrence MarkReach
noncomputable section

variable {α : Type*} [DecidableEq α] {n b : ℕ}
  {d : Equiv.Perm (Fin n)} {g : Equiv.Perm (Board α n b)}

def quiet (i : Fin n) (x y : Board α n b) : Prop :=
  ∀ j c, (j, c) ≠ (i, Fin.last b) → x j c = y j c

noncomputable def edge (i : Fin n) (x y : Board α n b) : Bool :=
  by classical exact if quiet i x y then true else false

omit [DecidableEq α] in
theorem allowed_edge (i : Fin n) (x y : Board α n b) :
    MarkGraph.allowed (edge i) x y ↔ quiet i x y := by
  by_cases hq : quiet i x y
  · simp [MarkGraph.allowed, edge, hq]
  · have hne : x ≠ y := by
      intro hxy
      apply hq
      subst y
      intro j c _
      rfl
    have hq' : ¬ quiet i y x := by
      intro hyx
      apply hq
      intro j c h
      exact (hyx j c (by simpa using h)).symm
    simp [MarkGraph.allowed, edge, hq, hq', hne]

omit [DecidableEq α] in
theorem patch_quiet (i : Fin n) (a : α) (x : Board α n b) :
    quiet i (patch i a x) x := by
  intro j c h
  by_cases hj : j = i <;> by_cases hc : c = Fin.last b
  · exact False.elim (h (by simp [hj, hc]))
  · simp [patch, hj, hc]
  · simp [patch, hj, hc]
  · simp [patch, hj, hc]

theorem protected_path (L : Law d g) (i : Fin n) (x : Board α n b) (t : ℕ) :
    letI : MetricSpace (Board α n b) := MarkGraph.metric (edge (α := α) (n := n) (b := b) i)
    ∀ z, z ∈ visit g 2 x t →
      Agree (fun j => ¬ d.SameCycle i j) z (g^[t] x) := by
  classical
  let _ : MetricSpace (Board α n b) :=
    MarkGraph.metric (edge (α := α) (n := n) (b := b) i)
  induction t with
  | zero =>
    intro z hz
    change z ∈ ({x} : Set (Board α n b)) at hz
    have ez : z = x := by simpa using hz
    subst z
    intro j hj
    rfl
  | succ t ih =>
    intro z hz
    obtain ⟨a,ha,e⟩ := hz
    have q := (allowed_edge i _ _).mp
      ((MarkGraph.close (edge (α := α) (n := n) (b := b) i) _ _).mp e)
    have closed : ∀ j, (fun j => ¬ d.SameCycle i j) (d.symm j) ↔
        (fun j => ¬ d.SameCycle i j) j := by
      intro j
      exact not_congr (Equiv.Perm.sameCycle_symm_apply_right (f := d) (x := i) (y := j))
    have fwd := ArraySector.forward L closed (ih a ha)
    rw [iterate_succ_apply']
    intro j hj
    funext c
    have hquiet : (j,c) ≠ (i,Fin.last b) := by
      intro h
      have hji : j = i := congrArg Prod.fst h
      subst j
      exact hj Equiv.Perm.SameCycle.rfl
    exact (q j c hquiet).trans
      (congrFun (fwd j hj) c)

theorem permanent_iff (L : Law d g) (i : Fin n) (x y : Board α n b) :
    Permanent (edge i) g x y ↔
      ¬ Agree (fun j => ¬ d.SameCycle i j) x y := by
  classical
  let S : Fin n → Prop := fun j => ¬ d.SameCycle i j
  have closedS : ∀ j, S (d.symm j) ↔ S j := by
    intro j
    exact not_congr Equiv.Perm.sameCycle_symm_apply_right
  constructor
  · intro permanent hxy
    let _ : MetricSpace (Board α n b) :=
      MarkGraph.metric (edge (α := α) (n := n) (b := b) i)
    let t := (b+1) * minimalPeriod d i
    let a : ℕ → Board α n b := drive g i x (listen g i y)
    let bb : ℕ → Board α n b := fun k => g^[k] y
    have meet : a t = bb t := by
      funext j c
      by_cases hj : d.SameCycle i j
      · exact congrFun ((copy_cycle L i x y t (Nat.le_refl _)) j hj) c
      · have eo := elsewhere L i x (listen g i y) t
        have ex := (fixed_time L closedS t).mpr hxy
        exact (congrFun (eo j hj) c).trans
          (congrFun (ex j hj) c)
    have steps : ∀ r : Fin t,
        MarkGraph.allowed (edge i) (a (r.val+1)) (g (a r.val)) ∧
          MarkGraph.allowed (edge i) (bb (r.val+1)) (g (bb r.val)) := by
      intro r
      constructor
      · rw [show a (r.val+1) = patch i (listen g i y r.val) (g (a r.val)) by rfl]
        exact (allowed_edge i _ _).mpr (patch_quiet i _ _)
      · rw [show bb (r.val+1) = g (bb r.val) by simp [bb,iterate_succ_apply']]
        exact (allowed_edge i _ _).mpr (by intro j c _; rfl)
    exact (MarkGraph.meet (edge i) g x y t a bb ⟨rfl,rfl⟩ meet steps) permanent
  · intro hxy t
    let _ : MetricSpace (Board α n b) :=
      MarkGraph.metric (edge (α := α) (n := n) (b := b) i)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply hxy
    have a := protected_path L i x t z hz
    have bb := protected_path L i y t z hz'
    exact (fixed_time L closedS t).mp (fun j hj => (a j hj).symm.trans (bb j hj))

end
end DeepThought.ArrayMark
