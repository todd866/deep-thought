import PhaseBreath

namespace DeepThought.PhaseWordFlow
open DeepThought.PhaseDensity DeepThought.PhaseLocal DeepThought.PhaseCube
open DeepThought.PhaseBreath DeepThought.PhasePulse DeepThought.PhasePath
open DeepThought.PhaseLocalHole DeepThought.PhaseChain
noncomputable section
open Classical
variable {q : ℕ}

abbrev Word := ℤ → Bool
abbrev Axis (q : ℕ) := Fin (Fintype.card (Node q))
def motion (q : ℕ) (w : Word) (t : ℝ) : Field (Node q) (Fintype.card (Node q)) :=
  cloud (pulse t) (adj (w ⌊t⌋))

def vertex (j : Axis q) : Node q := (Fintype.equivFin (Node q)).symm j
def mask (w : Word) (i : Node q) (j : Axis q) (n : ℤ) :=
  i ≠ vertex j ∧ ¬ adj (w n) i (vertex j)
def velocity (w : Word) (i : Node q) (j : Axis q) (t : ℝ) :=
  -gate (mask w i j) speed t

theorem formula (w : Word) (i : Node q) (j : Axis q) (t : ℝ) :
    motion q w t i j = (if i = vertex j then 1 else 0) - gate (mask w i j) pulse t := by
  unfold motion cloud gate mask vertex
  dsimp only
  split_ifs <;> simp_all

theorem differentiable (w : Word) (i : Node q) (j : Axis q) (t : ℝ) :
    HasDerivAt (fun x => motion q w x i j) (velocity w i j t) t := by
  simp_rw [formula]
  exact (smoothGate (mask w i j) derivative (fun n => (rest n).1)
    (fun n => (rest n).2) t).const_sub _

theorem continuousSpeed (w : Word) (i : Node q) (j : Axis q) :
    Continuous (velocity w i j) := by
  exact (regular (mask w i j) (by unfold speed; fun_prop) (fun n => (rest n).2)).neg

theorem reset (w : Word) (i : Node q) (j : Axis q) (n : ℤ) :
    motion q w n i j = (if i = vertex j then 1 else 0) ∧ velocity w i j n = 0 := by
  rw [formula,zero _ (rest n).1,sub_zero,velocity,zero _ (rest n).2,neg_zero]
  exact ⟨rfl,rfl⟩

theorem distinct (w : Word) (t : ℝ) (q : ℕ) : Function.Injective (motion q w t) := by
  intro i j eq
  by_contra ne
  have h := congrFun eq ((Fintype.equivFin (Node q)) i)
  simp [motion,cloud,Ne.symm ne] at h
  split at h <;> linarith [(PhasePulse.range t).1]

theorem compare (w : Word) (t : ℝ) (v : Node q) :
    ∃ f : Equiv.Perm (Finset (Node q)), ∀ s, (v ∈ f s ↔ v ∈ s) ∧
      (f s).card = s.card ∧ ∀ d : ℝ, 0 < d →
      (inside (motion q (fun _ => false) t) d s ↔ inside (motion q w t) d (f s)) := by
  unfold motion
  cases w ⌊t⌋ with
  | false => exact ⟨Equiv.refl _,fun _ => ⟨Iff.rfl,rfl,fun _ _ => Iff.rfl⟩⟩
  | true =>
    refine ⟨exchange q (pick v),fun s => ⟨marked v s,preserve _ s,?_⟩⟩
    intro d hd
    obtain ⟨a,b⟩ := PhasePulse.range t
    by_cases h : d ≤ 1/2
    · rw [PhaseBreath.small a _ hd h,PhaseBreath.small a _ hd h,preserve]
    by_cases u : 2*d ≤ 1+pulse t
    · rw [middle a b _ (refl _) (by linarith) u,middle a b _ (refl _) (by linarith) u,
        parts,parts,change,Finset.toLeft_disjSum,Finset.toRight_disjSum,(checked _ _).2]
    exact iff_of_true (large a b _ (by linarith) _) (large a b _ (by linarith) _)

theorem readout (q : ℕ) (w : Word) (t : ℝ) :
    hasHole (inside (motion q w t) (3/4)) (q+1) ↔ 1/2 ≤ pulse t ∧ w ⌊t⌋ = false := by
  obtain ⟨a,b⟩ := PhasePulse.range t
  by_cases h : 1/2 ≤ pulse t
  · have eq : inside (motion q w t) (3/4) =
        inside (PhaseGraph.graph (adj (w ⌊t⌋) (q:=q))) (3/4) := by
      funext s
      apply propext
      rw [motion,middle a b _ (refl _) (by norm_num) (by linarith),
        PhaseGraph.middle _ (refl _) (by norm_num) (by norm_num)]
    rw [eq]
    cases w ⌊t⌋
    · exact iff_of_true ⟨cycle q,degree q,supportedJoin (by norm_num) (by norm_num) q,
        closedJoin q,unfilled (by norm_num) (by norm_num) q⟩ ⟨h,rfl⟩
    · refine iff_of_false ?_ (by simp)
      rintro ⟨c,sz,u,z,no⟩
      rw [vanishes (by norm_num) (by norm_num) c sz u z] at no
      exact no ⟨0,by intro s hs; contradiction,by funext s; simp [boundary,term]⟩
  · refine iff_of_false ?_ (fun u => h u.1)
    rintro ⟨c,_,_,z,no⟩
    let v : Node q := .inl 0
    exact no ⟨cone v c,fun s _ => large a b _ (by linarith) s,fill v c z⟩

theorem decode (q : ℕ) (w : Word) (n : ℤ) :
    hasHole (inside (motion q w (n+1/2)) (3/4)) (q+1) ↔ w n = false := by
  rw [readout,peak,Int.floor_eq_iff.mpr (show (n:ℝ) ≤ n+1/2 ∧ (n:ℝ)+1/2 < n+1 by
    constructor <;> linarith)]
  norm_num

def shift : Equiv.Perm Word where
  toFun w n := w (n+1)
  invFun w n := w (n-1)
  left_inv w := by funext n; simp
  right_inv w := by funext n; simp

theorem step (q : ℕ) (w : Word) (t : ℝ) : motion q w (t+1) = motion q (shift w) t := by
  have e : pulse (t+1) = pulse t := by
    simp [pulse,add_mul,Real.sin_add_pi]
  rw [motion,motion,e,Int.floor_add_one]
  rfl

theorem faithful (q : ℕ) : Function.Injective (motion q) := by
  intro w v eq
  funext n
  have h := decode q w n
  rw [eq,decode] at h
  cases a : w n <;> cases b : v n <;> simp_all

end
end DeepThought.PhaseWordFlow
