import SlipOpenLoop
namespace DeepThought.SlipCount
open SlipTransit SlipOpenLoop
noncomputable section
open scoped Classical

abbrev Six := Fin 6 → Bool
abbrev Block := Six × Bool × Bool
abbrev View := Six × Bool × R

def walk (u : Six) : ℕ → R
  | 0 => 0
  | t+1 => walk u t + if h : t<6 then inc (u ⟨t,h⟩) else 7

def ramp (k : Fin 7) : Six := fun i => decide (i.val < k.val)

theorem reach (k : Fin 7) : walk (ramp k) 6 = stairs k 6 := by
  have p (t : ℕ) (ht : t ≤ 6) : walk (ramp k) t = stairs k t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walk,stairs,ih (by omega),dite_eq_left (by omega)]
      simp [inc,ramp]
  exact p 6 le_rfl

-- Grant the observer the first six moves and the exact final phase.
def view (x : R) (c : R → Bool) (b : Block) : View :=
  let y := x + walk b.1 6 + inc b.2.1
  (b.1,c y,y + inc b.2.2)

theorem merge (x : R) (c : R → Bool) :
    ∃ b d, b ≠ d ∧ view x c b = view x c d := by
  obtain ⟨k,h⟩ := miss x c
  refine ⟨(ramp k,true,false),(ramp k,false,true),by simp,?_⟩
  simp [view,inc,reach,h,add_right_comm (x+stairs k 6) 1 7]

theorem size : Fintype.card Block = 256 := by
  simp [Block,Six]

theorem compress (x : R) (c : R → Bool) :
    ∃ f : Block → Fin 255, ∀ b d, f b = f d → view x c b = view x c d := by
  obtain ⟨b,d,ne,eq⟩ := merge x c
  let good := (Finset.univ : Finset Block).erase b
  have sz : Fintype.card (↥good) = 255 := by
    rw [Fintype.card_coe]
    simp [good,Finset.card_erase_of_mem]
  let rep (u : Block) : ↥good :=
    ⟨if u=b then d else u,by simp [good]; split <;> simp_all [Ne.symm ne]⟩
  have p (u : Block) : view x c (rep u).val = view x c u := by
    simp only [rep]; split <;> simp_all
  let e := Fintype.equivFinOfCardEq sz
  exact ⟨fun u => e (rep u),fun u v h => by
    rw [← p u,← p v,e.injective h]⟩

abbrev Policy := List View → R → Bool

def state (a : R) : List View → R
  | [] => a
  | v::_ => v.2.2

variable (a : R) (P : Policy) {n : ℕ}
def logbook (w : Fin n → Block) : ℕ → List View
  | 0 => []
  | t+1 =>
    let past := logbook w t
    if h : t<n then view (state a past) (P past) (w ⟨t,h⟩) :: past else past

def tag (past : List View) : Block → Fin 255 :=
  Classical.choose (compress (state a past) (P past))

def packed (w : Fin n → Block) (i : Fin n) : Fin 255 :=
  let past := logbook a P w i.val
  tag a P past (w i)

theorem same {u v : Fin n → Block} (h : packed a P u = packed a P v) :
    logbook a P u n = logbook a P v n := by
  have e (t : ℕ) (ht : t ≤ n) : logbook a P u t = logbook a P v t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have k := ih (by omega)
      have q := congrFun h ⟨t,ht⟩
      simp only [packed,k] at q
      simp only [logbook,k,dite_eq_left (show t<n by omega)]
      exact congrArg (fun z => z :: logbook a P v t) (Classical.choose_spec
        (compress (state a (logbook a P v t)) (P (logbook a P v t))) _ _ q)
  exact e n le_rfl

theorem population (n : ℕ) : Fintype.card (Fin n → Block) = 256^n := by
  rw [Fintype.card_fun,size,Fintype.card_fin]

theorem ceiling (D : List View → Fin n → Block) :
    Fintype.card {w : Fin n → Block // D (logbook a P w n) = w} ≤ 255^n := by
  let f := fun w : {w : Fin n → Block // D (logbook a P w n) = w} => packed a P w.val
  have inj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    exact u.property.symm.trans ((congrArg D (same a P h)).trans v.property)
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

-- A reading at move t uses the phase decoded at max(0,t-6).
def delayed (w : PathR) (t : ℕ) := query (w (t-6)) (w t)

theorem window (w : PathR) (hw : legal w) (t : ℕ) :
    query (w (t+1-6)) (w t + 1) ≠ query (w (t+1-6)) (w t + 7) := by
  let r := t+1-6
  have p : legal (fun i => w (r+i)) := fun i => hw (r+i)
  have q := six _ p (t-r) (by unfold r; omega)
  simpa only [Nat.add_zero,show r+(t-r)=t by unfold r; omega] using q

-- Explicit causal upper bound. Bits at future times are never inspected.
def decode (bits : ℕ → Bool) : ℕ → R
  | 0 => a
  | t+1 =>
    let x := decode bits t
    let anchor := decode bits (t+1-6)
    if bits (t+1) = query anchor (x+1) then x+1 else x+7
termination_by t => t

theorem perfect (w : PathR) (hw : legal w) (t : ℕ) :
    decode (w 0) (delayed w) t = w t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [decode]
    | succ t =>
      rw [decode,ih t (by omega),ih (t+1-6) (by omega)]
      rcases hw t with p|p
      · have e : delayed w (t+1) = query (w (t+1-6)) (w t+1) := by unfold delayed; rw [p]
        rw [ite_eq_left e]; exact p.symm
      · have e : delayed w (t+1) ≠ query (w (t+1-6)) (w t+1) := by
          unfold delayed; rw [p]; exact Ne.symm (window w hw t)
        rw [ite_eq_right e]; exact p.symm

-- Policy receives newest-first past bits, with the last six withheld.
abbrev Reader := ℕ → List Bool → R → Bool
variable (Q : Reader)
def observe (past : List Bool) (y : R) := Q (past.length+1) (past.drop 6) y :: past
def first (x : R) (u : Six) (past : List Bool) : ℕ → List Bool
  | 0 => past
  | i+1 => observe Q (first x u past i) (x + walk u (i+1))

theorem waitSix (x : R) (u : Six) (past : List Bool) (i : ℕ) :
    (first Q x u past i).drop i = past := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [first,observe] using ih

theorem elapsed (x : R) (u : Six) (past : List Bool) (i : ℕ) :
    (first Q x u past i).length = past.length+i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [first,observe,ih,Nat.add_assoc]

def render : List View → List Bool
  | [] => []
  | v::vs =>
    let prior := render vs
    let sixBits := first Q (state a vs) v.1 prior 6
    observe Q (v.2.1 :: sixBits) v.2.2

def delayedPolicy (vs : List View) := Q ((render a Q vs).length+6+1) (render a Q vs)

theorem simulate (vs : List View) (b : Block) :
    let x := state a vs
    let z := x + walk b.1 6 + inc b.2.1
    let sixBits := first Q x b.1 (render a Q vs) 6
    render a Q (view x (delayedPolicy a Q vs) b :: vs) =
      observe Q (observe Q sixBits z) (z+inc b.2.2) := by
  simp only [render,view,delayedPolicy,observe,waitSix,elapsed]

theorem slow (D : List Bool → Fin n → Block) :
    Fintype.card {w : Fin n → Block //
      D (render a Q (logbook a (delayedPolicy a Q) w n)) = w} ≤ 255^n :=
  ceiling a (delayedPolicy a Q) (fun vs => D (render a Q vs))
end
end DeepThought.SlipCount
