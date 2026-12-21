import SlipWire
namespace DeepThought.SlipWarm
open SlipRotor SlipCoupled SlipCascade SlipParity SlipWire
open SlipReturn (Wire)
open SlipDuplex (send back sensor second record)
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def phaseStep (N t : ℕ) := step (wave N t false)

def rolling (N t : ℕ) : Equiv.Perm (Chain N × Wire N) where
  toFun z := (phaseStep N t z.1, send t (phaseStep N t z.1) z.2)
  invFun z := ((phaseStep N t).symm z.1,back t z.1 z.2)
  left_inv := by
    rintro ⟨x,b⟩
    simp
    funext j; simp [back,send]
  right_inv := by
    rintro ⟨x,b⟩
    simp
    funext j; simp [back,send]

def evolve (z : Chain N × Wire N) : ℕ → Chain N × Wire N
  | 0 => z
  | t+1 => rolling N t (evolve z t)

def calm (x : Chain N) := ∀ j, neutral (height (x j))

omit [NeZero N] in
theorem prepared (a : Prep N) : calm (bank a) :=
  fun j => (calibrated _ _).1.1 j (Nat.zero_le _)

omit [NeZero N] in
theorem remains (x : Chain N) (t : ℕ) (h : calm x) : calm (phaseStep N t x) := by
  have field (j : Fin N) : kick (wave N t false) x j = 7 ∨ kick (wave N t false) x j = 0 := by
    by_cases e : j.val%2=t%2
    · left
      simp only [kick,wave,e,decide_true,ite_true]
      split
      · rfl
      · rename_i a
        let l : Fin N := ⟨j.val-1,by omega⟩
        have eq : drivers (wave N t false) x l = height (x l) := by
          have ne : l.val%2 ≠ t%2 := by simp only [l]; omega
          simp [drivers,wave,ne,obs]
        change (if neutral (drivers (wave N t false) x l) then 7 else 1) = _
        rw [eq,ite_eq_left (h l)]
    · right; simp [kick,wave,e]
  intro j
  change neutral (height (x j + kick (wave N t false) x j))
  rcases field j with e|e
  · rw [e]; exact (first_hit _ (h j)).2
  · rw [e,add_zero]; exact h j

omit [NeZero N] in
theorem transparent (x : Chain N) (t : ℕ) (h : calm x) (u : Wire N) :
    send t x u = idle N u := by
  funext j
  change u (j+1) + sensor t x j = u (j+1)
  unfold sensor
  split
  · rename_i hj
    have z := h ⟨j.val,hj⟩
    split
    · rw [unlit _ z,add_zero]
    · unfold second; unfold neutral at z
      rw [ite_eq_right (by omega),add_zero]
  · rw [add_zero]

omit [NeZero N] in
theorem motion (x : Chain N) (h : calm x) (u : Wire N) (t : ℕ) :
    calm (evolve (x,u) t).1 ∧ (evolve (x,u) t).2 = (idle N)^[t] u := by
  induction t with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    have c := remains _ t ih.1
    refine ⟨c,?_⟩
    change send t (phaseStep N t (evolve (x,u) t).1) (evolve (x,u) t).2 = _
    rw [transparent _ _ c,ih.2,Function.iterate_succ_apply']

omit [NeZero N] in
theorem reversible (t : ℕ) : Function.Injective (fun z : Chain N × Wire N => evolve z t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih => exact (rolling N t).injective.comp ih

def first (z : Chain N × Wire N) : Wire N := fun i => (evolve z i.val).2 0
def after (z : Chain N × Wire N) : Log N := fun i =>
  (line z.1 z.2 (2*i.val+1) 0,line z.1 z.2 (2*i.val+2) 0)
def capture (z : Prep N × Wire N) : Wire N × Log N :=
  let p := (bank z.1,z.2)
  (first p,after (evolve p (2*N)))

theorem observed (x : Chain N) (h : calm x) (u : Wire N) : first (x,u) = u := by
  funext i
  rw [first,(motion x h u i.val).2,passive _ _ _ (by simp; omega)]
  simp

theorem active (x : Chain N) (u : Wire N) : after (x,u) = record x + initial u := by
  funext i
  unfold after
  rw [transit _ _ _ _ (by simp),transit _ _ _ _ (by simp; omega)]
  simp only [Fin.val_zero,zero_add]
  rfl

omit [NeZero N] in
theorem same_schedule (t : ℕ) (x : Chain N) :
    sensor (2*N+t) x = sensor t x := by
  funext j
  simp only [sensor,show (2*N+t)%2=t%2 by omega]

omit [NeZero N] in
theorem same_motion (t : ℕ) (x : Chain N) :
    phaseStep N (2*N+(t+1)) x = SlipParity.next (t+1) x := by
  have e : wave N (2*N+(t+1)) false = wave N (t+1) true := by
    simp [wave,show (2*N+(t+1))%2=(t+1)%2 by omega]
  unfold phaseStep SlipParity.next
  rw [e]

theorem exact (N : ℕ) [NeZero N] : Function.Bijective (capture (N:=N)) := by
  have inj : Function.Injective (capture (N:=N)) := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    change (first (bank a,u),after (evolve (bank a,u) (2*N))) =
      (first (bank b,v),after (evolve (bank b,v) (2*N))) at e
    rw [observed _ (prepared a),observed _ (prepared b)] at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    let p := evolve (bank a,u) (2*N)
    let q := evolve (bank b,u) (2*N)
    have hp : calm p.1 ∧ p.2 = (idle N)^[2*N] u := motion _ (prepared a) u _
    have hq : calm q.1 ∧ q.2 = (idle N)^[2*N] u := motion _ (prepared b) u _
    change after (p.1,p.2) = after (q.1,q.2) at h
    rw [active,active,hp.2,hq.2,add_left_inj] at h
    have eq : p.1 = q.1 := SlipDuplex.recover
      ⟨fun j _ => hp.1 j,fun j l => by omega⟩
      ⟨fun j _ => hq.1 j,fun j l => by omega⟩ h
    have z : (bank a,u) = (bank b,u) :=
      reversible (2*N) (Prod.ext eq (hp.2.trans hq.2.symm))
    have ab : a=b := (SlipDuplex.bijective N).1 (congrArg SlipDuplex.record (Prod.mk.inj z).1)
    rw [ab]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [Prep,Wire,Log,mul_comm]⟩

-- A first circuit polluted by arbitrary rotor contributions still ranges
-- over every possible word when the initial wire is unrestricted.
omit [NeZero N] in
theorem lower {k : ℕ} (effect : Prep N → Wire N)
    (later : Prep N → Wire N → Fin k → Fin 2)
    (identifies : ∀ a b u v, effect a + u = effect b + v → later a u = later b v → a=b) :
    2*N ≤ k := by
  apply SlipDuplex.minimum (fun a => later a (-effect a))
  intro a b e
  exact identifies a b _ _ (by simp) e

theorem no_shorter {T : ℕ} (effect : Prep N → Wire N)
    (log : Prep N → Wire N → Fin T → Fin 2)
    (prefixLaw : ∀ a u (i : Fin T) (h : i.val < 2*N+1),
      log a u i = (effect a + u) ⟨i.val,h⟩)
    (identifies : ∀ a b u v, log a u = log b v → a=b) :
    4*N+1 ≤ T := by
  let later (a : Prep N) (u : Wire N) (j : Fin (T-(2*N+1))) :=
    log a u ⟨j.val+(2*N+1),by omega⟩
  have t : 2*N ≤ T-(2*N+1) := by
    apply lower effect later
    intro a b u v he hl
    apply identifies a b u v
    funext i
    by_cases h : i.val < 2*N+1
    · rw [prefixLaw a u i h,prefixLaw b v i h,he]
    let j : Fin (T-(2*N+1)) := ⟨i.val-(2*N+1),by omega⟩
    have e := congrFun hl j
    unfold later at e
    rw [show (⟨j.val+(2*N+1),by omega⟩ : Fin T)=i from Fin.ext (by simp only [j]; omega)] at e
    exact e
  have np : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  omega
end
end DeepThought.SlipWarm
