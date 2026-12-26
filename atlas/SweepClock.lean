import LapProgram
namespace DeepThought.SweepClock
open Function DeepThought.LapProgram DeepThought.JitterWidth

abbrev Driver := Bool × ℕ × ℕ

def next : Driver → Driver
  | (s,a,b+1) => (s,a+1,b)
  | (true,a,0) => (true,0,a+1)
  | (false,a+1,0) => (false,0,a)
  | (false,0,0) => (true,0,0)

def prev : Driver → Driver
  | (s,a+1,b) => (s,a,b+1)
  | (true,0,b+1) => (true,b,0)
  | (false,0,b) => (false,b+1,0)
  | (true,0,0) => (false,0,0)

def sweep : Equiv.Perm Driver where
  toFun := next
  invFun := prev
  left_inv := by rintro ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> simp [next,prev]
  right_inv := by rintro ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> simp [next,prev]

def seed : Driver := (true,0,0)
def offset (s : Driver) := if s.2.1 = 0 then 0 else 1
def command (n : ℕ) := offset (sweep^[n] seed)

theorem transfer (n k : ℕ) (h : k ≤ n) :
    sweep^[k] (true,0,n) = (true,k,n-k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega),show n-k = n-(k+1)+1 by omega]
    rfl

theorem visit (n : ℕ) : ∃ t ≥ n, sweep^[t] seed = (true,0,n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    refine ⟨n+t+1,by omega,?_⟩
    rw [iterate_succ_apply',iterate_add_apply,h,transfer n n le_rfl,Nat.sub_self]
    rfl

theorem gap (N d : ℕ) (hd : 0 < d) : ∃ t ≥ N, command t = 0 ∧ command (t+d) = 1 := by
  obtain ⟨t,ht,h⟩ := visit (N+d)
  refine ⟨t,by omega,?_,?_⟩
  · rw [command,h]; rfl
  · rw [command,add_comm t d,iterate_add_apply,h,transfer _ _ (by omega)]
    simp [offset,hd.ne']

def gates (a : ℕ) : Equiv.Perm (Fin 2) :=
  if a = 0 then Equiv.swap 0 1 else Equiv.refl _

abbrev System (L : ℕ) := Driver × State L 3 2
variable {L : ℕ}

noncomputable def block (L a : ℕ) : Equiv.Perm (State L 3 2) :=
  ((U L 3 2 ^ a).trans (V L 3 gates ^ 3)).trans (U L 3 2 ^ (3-a))

noncomputable def step (L : ℕ) : Equiv.Perm (System L) where
  toFun z := (sweep z.1,block L (offset z.1) z.2)
  invFun z := (sweep.symm z.1,(block L (offset (sweep.symm z.1))).symm z.2)
  left_inv := by rintro ⟨s,x⟩; simp
  right_inv := by rintro ⟨s,x⟩; simp

theorem legal (s : Driver) : offset s < 3 := by unfold offset; split <;> decide

theorem realize (s : Driver) (x : State L 3 2) :
    block L (offset s) x = advance (U L 3 2) (V L 3 gates) 3 (offset s) 6 x := by
  have h := legal s
  simp only [block,Equiv.trans_apply,Equiv.Perm.coe_pow,advance,
    min_eq_left (by omega : 3 ≤ 6-offset s),min_eq_left (by omega : offset s ≤ 6),
    show 6-(offset s+3) = 3-offset s by omega]

noncomputable def orbit (x : State L 3 2) (t : ℕ) := (step L)^[t] (seed,x)

theorem drive (x : State L 3 2) (t : ℕ) : (orbit x t).1 = sweep^[t] seed := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold orbit at *
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg sweep ih

theorem advance_lap (x : State L 3 2) (t : ℕ) :
    (orbit x (t+1)).2 = advance (U L 3 2) (V L 3 gates) 3 (command t) 6 (orbit x t).2 := by
  unfold orbit
  rw [iterate_succ_apply']
  change block L (offset (orbit x t).1) (orbit x t).2 = _
  rw [realize,drive]; rfl

theorem display (hl : 2 ≤ L) {x : State L 3 2} (hx : Start 0 x) (t : ℕ) :
    Start t (orbit x t).2 := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [advance_lap]
    exact (clock hl (by decide : 0 < 3) (by decide) gates).step _ _ ih _ (legal _)

theorem bit (hl : 2 ≤ L) {x : State L 3 2} (hx : Start 0 x) (t : ℕ) :
    (orbit x (t+1)).2.2 = gates (command t) (orbit x t).2.2 := by
  have inv : ∀ a < 3, Involutive (gates a) := by
    intro a _ b
    unfold gates
    split <;> simp
  rw [advance_lap]
  exact gate hl gates inv (by exact ⟨1,rfl⟩) (display hl hx t) (legal _)

theorem aperiodic (hl : 2 ≤ L) {x : State L 3 2} (hx : Start 0 x)
    (N d : ℕ) (hd : 0 < d) :
    ¬ ∀ t ≥ N, (orbit x (t+d)).2.2 = (orbit x t).2.2 := by
  intro rep
  obtain ⟨t,ht,a,b⟩ := gap N d hd
  have h := rep (t+1) (by omega)
  rw [show t+1+d = t+d+1 by omega,bit hl hx,bit hl hx,b,a,rep t ht] at h
  have ne : ∀ j : Fin 2, gates 1 j ≠ gates 0 j := by decide
  exact ne _ h


theorem positive (n : ℕ) : ∃ a b, sweep^[n+1] seed = (true,a,b) ∧ 0 < a+b := by
  induction n with
  | zero => exact ⟨0,1,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨a,b,h,_⟩ := ih
    rw [iterate_succ_apply',h]
    cases b with
    | zero => exact ⟨0,a+1,rfl,by omega⟩
    | succ b => exact ⟨a+1,b,rfl,by omega⟩

theorem unique_pair (d : ℕ) (hd : 0 < d) (h : command d = 0) : command (d+1) = 1 := by
  obtain ⟨a,b,e,pos⟩ := positive (d-1)
  rw [Nat.sub_add_cancel hd] at e
  rw [command,e,offset] at h
  have ha : a = 0 := by simp_all
  subst a
  rw [command,iterate_succ_apply',e]
  cases b with
  | zero => omega
  | succ b => rfl

theorem replay_floor {S : Type} [Fintype S] (F : Equiv.Perm S) (s : S) (out : S → ℕ)
    (n : ℕ) (matchPrefix : ∀ t < n, out (F^[t] s) = command t) :
    n ≤ Fintype.card S + 1 := by
  by_contra! small
  let d := minimalPeriod F s
  have low : 0 < d := DeepThought.BlindWriter.period_pos F s
  have high : d ≤ Fintype.card S := minimalPeriod_le_card
  have rep : F^[d] s = s := isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_refl _)
  have a := matchPrefix d (by omega)
  rw [rep] at a
  have b := matchPrefix (d+1) (by omega)
  rw [iterate_succ_apply',rep] at b
  have z : command d = 0 := a.symm.trans (matchPrefix 0 (by omega))
  have o : command (d+1) = 0 := b.symm.trans (matchPrefix 1 (by omega))
  exact absurd (unique_pair d low z) (by omega)
end DeepThought.SweepClock
