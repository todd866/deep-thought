import SquareClock
import Mathlib.Algebra.Group.Hom.Basic

/-! A controller owns its complete memory. The only observations of the
plant are through Q, except for an optional initial side label. -/
namespace DeepThought.PhaseChoice
open Function
variable {X Y M I H T : Type*} [AddCommGroup X] [AddCommGroup Y]

def run (A : X →+ X) (Q : X →+ Y) (policy : ℕ → M → Y → X × M)
    (x : X) (m : M) : ℕ → X × M
  | 0 => (x,m)
  | n+1 =>
    let prev := run A Q policy x m n
    let cmd := policy n prev.2 (Q prev.1)
    (A prev.1 + cmd.1,cmd.2)

variable (A : X →+ X) (Q : X →+ Y) (policy : ℕ → M → Y → X × M)
    (blind : ∀ z, Q z = 0 → Q (A z) = 0)

include blind in
theorem twins (x y : X) (m : M) (h : Q x = Q y) (n : ℕ) :
    let l := run A Q policy x m n
    let r := run A Q policy y m n
    Q l.1 = Q r.1 ∧ l.2 = r.2 ∧ l.1-r.1 = A^[n] (x-y) := by
  induction n with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨obs,mem,delta⟩ := ih
    have eq : Q (A (run A Q policy x m n).1) = Q (A (run A Q policy y m n).1) := by
      apply sub_eq_zero.mp
      rw [← map_sub,← map_sub]
      apply blind
      rw [map_sub,obs,sub_self]
    simp only [run,mem,obs,add_sub_add_right_eq_sub,← map_sub A,delta,
      iterate_succ_apply',map_add Q,eq,and_self]

include blind in
theorem budget [Fintype I] [Fintype H] [Fintype T] (inj : Injective A)
    (seed : I → X) (distinct : Injective seed) (same : ∀ i j, Q (seed i) = Q (seed j))
    (label : I → H) (init : H → M) (target : T → X) (out : I → T)
    (n : ℕ) (success : ∀ i, (run A Q policy (seed i) (init (label i)) n).1 = target (out i)) :
    Fintype.card I ≤ Fintype.card H * Fintype.card T := by
  have mono : Injective (fun i => (label i,out i)) := by
    intro i j e
    have a : label i = label j := congrArg Prod.fst e
    have b : out i = out j := congrArg Prod.snd e
    have d := (twins A Q policy blind (seed i) (seed j) (init (label i)) (same i j) n).2.2
    have si := success i
    rw [a] at si d
    rw [si,success j,b,sub_self] at d
    apply distinct
    apply sub_eq_zero.mp
    apply inj.iterate n
    rw [← d]
    clear d
    suffices A^[n] 0 = 0 from this.symm
    exact iterate_fixed (map_zero A) n
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ mono

theorem capture (sectionOf : Y → X) (right : ∀ y, Q (sectionOf y) = y)
    (x : X) : Q (x-sectionOf (Q x)) = 0 := by
  rw [map_sub,right,sub_self]

end DeepThought.PhaseChoice
