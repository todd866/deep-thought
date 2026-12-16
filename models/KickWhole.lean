import KickTail
import KickCode

/-! Put the unrestricted obstruction and the prescribed code under the
same fault model, allowing a change at any one of the t+1 boundaries. -/
namespace DeepThought.KickWhole
open ArrayLine ArrayIntegral KickSpread KickTail
variable {A : Type*} {t : ℕ}

def Robust (t : ℕ) (label : Space → A) :=
  ∃ judge : Space → A, ∀ x z, During t x z → judge z = label x

theorem restrict {f : Space → A} (h : Robust t f) : KickFront.Protected t f := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun x z e => hj x z (endpoints _ _ e)⟩

theorem rigid [TopologicalSpace A] [T2Space A] {f : Space → A} (h : Robust (t+1) f)
    {y : Space} (cont : ContinuousAt f y) (x : Space) : f x = f y :=
  KickDense.rigid (restrict h) cont x

theorem agree (t : ℕ) (x z : Space) (h : During t x z) : Agree (prev^[t] z) x := by
  obtain ⟨i,ok⟩ := block x z h
  exact ⟨i+1,fun j hj => ok j (.inr (by omega))⟩

theorem tail (t : ℕ) : Robust t KickTail.read := by
  refine ⟨KickTail.read ∘ prev^[t],fun x z h => ?_⟩
  have eq := agree t x z h
  have back : Agree x (prev^[t] z) := by
    obtain ⟨b,hb⟩ := eq
    exact ⟨b,fun j hj => (hb j hj).symm⟩
  funext k
  rw [Function.comp_apply]
  unfold KickTail.read
  rw [propext (show eventuallyOn (prev^[t] z) k ↔ eventuallyOn x k from
    ⟨transfer k eq,transfer k back⟩)]

/-- A globally robust extension of the prescribed message would have
to be nowhere continuous. The decoder is continuous on the ambient
space, but is only required to be correct on the code. -/
theorem extension (t : ℕ) (f : Space → Bits) (h : Robust (t+1) f)
    (promised : ∀ x u, KickCode.Carries (t+1) x u → f x = u) (y : Space) :
    ¬ ContinuousAt f y := by
  intro cont
  have eq (u : Bits) : u = f y :=
    (promised _ _ (KickCode.stored (t+1) u (fun _ => false))).symm.trans (rigid h cont _)
  have bad : false = true := congrFun ((eq (fun _ => false)).trans (eq (fun _ => true)).symm) 0
  contradiction

end DeepThought.KickWhole
