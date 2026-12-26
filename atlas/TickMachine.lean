import AutonomousTick
namespace DeepThought.TickMachine
open SilentCounter AffineDepth AutonomousTick
noncomputable section
variable {N : ℕ} {r z : ZMod N} {d : ℕ} (C : Clock r d z)

def gate (i : ℕ) (s : ZMod N × Bool) : ZMod N × Bool :=
  match i with
  | 0 => AutonomousTick.flip s
  | j+1 => (act r [(C.code s.2)[j]?.getD false] s.1,s.2)

theorem injective (unit : IsUnit r) (i : ℕ) : Function.Injective (gate C i) := by
  cases i with
  | zero => exact AutonomousTick.flip.injective
  | succ j =>
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have h : a = b := congrArg Prod.snd eq
    subst b
    have f := congrArg Prod.fst eq
    simp only [gate] at f
    refine Prod.ext ?_ rfl
    cases e : ((C.code a)[j]?.getD false) <;> rw [e] at f
    · exact add_right_cancel f
    · exact unit.mul_right_inj.mp f

variable (L : ℕ)
def micro (s : (ZMod N × Bool) × ZMod (L+1)) :=
  (gate C s.2.val s.1, s.2 - 1)

theorem reversible [NeZero N] (unit : IsUnit r) :
    Function.Bijective (micro C L) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e : i - 1 = j - 1 := congrArg Prod.snd h
  have e2 := congrArg (fun t => t + 1) e
  simp only [sub_add_cancel] at e2
  subst j
  exact Prod.ext (injective C unit i.val (congrArg Prod.fst h)) rfl

theorem part (b : Bool) (x : ZMod N) (i : ℕ) (hi : i ≤ L) (hw : i ≤ (C.code b).length) :
    (micro C L)^[i] ((x,b),i) = ((act r ((C.code b).take i) x,b),0) := by
  induction i generalizing x with
  | zero => simp [act]
  | succ j ih =>
    have hj : j < (C.code b).length := hw
    rw [Function.iterate_succ_apply]
    have one : micro C L ((x,b),↑(j+1 : ℕ)) =
        ((act r [(C.code b)[j]] x,b),(j : ZMod (L+1))) := by
      simp only [micro,ZMod.val_natCast_of_lt (show j+1 < L+1 by omega),gate,
        List.getElem?_eq_getElem hj,Option.getD_some]
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [one,ih _ (by omega) (by omega),List.take_succ_eq_append_getElem hj,AffineDepth.join]

theorem cycle (len : ∀ b, (C.code b).length = L) (s : ZMod N × Bool) :
    (micro C L)^[L+1] (s,L) = (step z s,(L : ZMod (L+1))) := by
  rcases s with ⟨x,b⟩
  rw [Function.iterate_succ_apply',part C L b x L le_rfl (len b).ge,
    List.take_of_length_le (len b).le,C.move]
  have h : (0 : ZMod (L+1)) - 1 = L := by
    apply sub_eq_iff_eq_add.mpr
    simp
  simp only [micro,ZMod.val_zero,gate,h]
  rfl

theorem length_sum (w : List Bool) :
    HiddenOrder.count [false] w + HiddenOrder.count [true] w = w.length := by
  induction w with
  | nil => simp [HiddenOrder.count]
  | cons b w ih =>
    cases b <;> simp [HiddenOrder.count] <;> omega

theorem width (positive : 0 < d) (b : Bool) :
    (C.code b).length = (C.code false).length := by
  rw [← length_sum,← length_sum (C.code false),
    C.equal b false [false] (by simp; omega),C.equal b false [true] (by simp; omega)]

theorem boundaries (positive : 0 < d) (s : ZMod N × Bool) (m : ℕ) :
    let k := (C.code false).length
    (micro C k)^[m*(k+1)] (s,k) = ((step z)^[m] s,(k : ZMod (k+1))) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m * _) _,Function.iterate_add_apply,ih,cycle C _ (width C positive),
      Function.iterate_succ_apply']

end
end DeepThought.TickMachine
