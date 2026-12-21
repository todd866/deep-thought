import SlipOdds
namespace DeepThought.SlipTrim
open SlipTransit SlipOdds SlipRotor
noncomputable section

def bad (d : ℕ) (p : R) : Bool :=
  if d=0 then mark (p+7) == mark (p+1) else mark (p-7) == mark (p-1)

def gate (d : ℕ) : Equiv.Perm (R × Bool) where
  toFun z :=
    let b := xor z.2 (bad d z.1)
    (z.1 + (if b then 2 else 0), b)
  invFun z :=
    let p := z.1 - (if z.2 then 2 else 0)
    (p, xor z.2 (bad d p))
  left_inv := by
    rintro ⟨p,b⟩
    dsimp
    rw [add_sub_cancel_right]
    cases bad d p <;> cases b <;> rfl
  right_inv := by
    rintro ⟨p,b⟩
    dsimp
    rw [show ∀ a b : Bool, xor (xor a b) b = a by decide,sub_add_cancel]

def trim (d : ℕ) (p : R) := (gate d (p,false)).1

theorem separates (d : ℕ) (hd : d ≤ 1) (p u v : R) (diff : mark u ≠ mark v) :
    mark (trim d p + force d u) ≠ mark (trim d p + force d v) := by
  rw [force_mark,force_mark]
  interval_cases d <;> cases hu : mark u <;> cases hv : mark v <;>
    simp only [hu,hv] at diff <;> first | contradiction | revert p; decide +kernel

-- Apply the gate before this site's scheduled kick only. The endpoint
-- can keep its raw phase instead, as shown by raw_end.
def line (d slot r : ℕ) (u : PathR) (a : R) : PathR
  | 0 => a
  | t+1 =>
    let p := line d slot r u a t
    (if t=r then trim d p else p) + jump d slot u t

theorem before (d slot r : ℕ) (u v : PathR) (a : R)
    (gap : ∀ t, t < r → t%2=slot%2 → u (t+d) = v (t+d)) :
    quiet (line d slot r u a) (line d slot r v a) (r+1) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [line,ih (by omega)]
    unfold jump
    split
    · rename_i h
      first | rw [gap t (by omega) h] | omega
    · split
      · rename_i h; rw [gap t (by omega) h]
      · rfl

def contrast (u v : PathR) (n : ℕ) := quiet u v n ∧ mark (u n) ≠ mark (v n) ∧
    u (n+1) = u n ∧ v (n+1) = v n

theorem transmit (d slot r : ℕ) (hd : d ≤ 1) (u v : PathR) (a : R)
    (gap : ∀ t, t < r → t%2=slot%2 → u (t+d) = v (t+d))
    (hit : r%2 = slot%2) (diff : mark (u (r+d)) ≠ mark (v (r+d))) :
    contrast (line d slot r u a) (line d slot r v a) (r+1) := by
  have e := before d slot r u v a gap
  have hold (w : PathR) : line d slot r w a (r+1+1) = line d slot r w a (r+1) := by
    rw [line]
    simp only [Nat.succ_ne_self,ite_false,jump,show (r+1)%2 ≠ slot%2 by omega,add_zero]
  refine ⟨e,?_,hold u,hold v⟩
  simp only [line,jump,hit,ite_true,e r (by omega)]
  exact separates d hd _ _ _ diff

variable (f : ℕ → ℕ) (d : ℕ)
def relay (u : PathR) (z : ℕ → R) : ℕ → PathR
  | 0 => u
  | n+1 => line d (n+f n) (arrival f d n - 1) (relay u z n) (z n)

theorem drive (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (src : mark (u d) ≠ mark (v d)) (z : ℕ → R) (n : ℕ) :
    let r := arrival f d n - 1
    let l := relay f d u z n
    let w := relay f d v z n
    (∀ t, t < r → t%2=(n+f n)%2 → l (t+d) = w (t+d)) ∧
    r%2=(n+f n)%2 ∧ mark (l (r+d)) ≠ mark (w (r+d)) := by
  induction n with
  | zero => simp [arrival,h.1,relay,src]
  | succ i ih =>
    obtain ⟨gap,hit,diff⟩ := ih
    have prev := transmit d _ _ hd _ _ (z i) gap hit diff
    have pos : 0 < arrival f d i := by unfold arrival; split <;> omega
    rw [Nat.sub_add_cancel pos] at prev
    obtain ⟨hr,lo,hi,g⟩ := schedule f h d hd i
    refine ⟨fun t ht he => prev.1 _ (g t ht he),hr,?_⟩
    have a : arrival f d (i+1)-1+d = arrival f d i ∨
        arrival f d (i+1)-1+d = arrival f d i+1 := by omega
    rcases a with a|a
    · rw [a]; exact prev.2.1
    · simp only [relay,a,prev.2.2.1,prev.2.2.2]
      exact prev.2.1
theorem raw_end (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (src : mark (u d) ≠ mark (v d)) (z : ℕ → R) (n : ℕ) :
    let l := driven d (n+f n) (relay f d u z n) (z n)
    let w := driven d (n+f n) (relay f d v z n) (z n)
    quiet l w (arrival f d n) ∧ l (arrival f d n) ≠ w (arrival f d n) := by
  obtain ⟨gap,hit,diff⟩ := drive f d h hd u v src z n
  let r := arrival f d n - 1
  have hr : arrival f d n = r+1 := by unfold r arrival; split <;> omega
  let l := driven d (n+f n) (relay f d u z n) (z n)
  let w := driven d (n+f n) (relay f d v z n) (z n)
  have same : quiet l w (r+1) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      change l t + jump d _ _ t = w t + jump d _ _ t
      rw [ih (by omega)]
      unfold jump
      split
      · rename_i e; rw [gap t (by omega) e]
      · rfl
  change quiet l w _ ∧ l _ ≠ w _
  rw [hr]
  refine ⟨same,?_⟩
  change l r + jump d (n+f n) (relay f d u z n) r ≠
    w r + jump d (n+f n) (relay f d v z n) r
  rw [same r (by omega),ne_eq,add_right_inj]
  have a : ∀ p q : R, mark p ≠ mark q → force d p ≠ force d q := by
    intro p q e
    rw [force_mark,force_mark]
    cases hp : mark p <;> cases hq : mark q <;> simp only [hp,hq] at e <;>
      first | contradiction | by_cases k : d=0 <;> simp only [k,ite_true,ite_false] <;> decide
  simp only [jump,show r%2=(n+f n)%2 from hit,ite_true]
  exact a _ _ diff

theorem same_record (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (src : mark (u d) ≠ mark (v d)) (z : ℕ → R) (n : ℕ) :
    let t := arrival f d n - 1
    bad d (relay f d u z (n+1) t) = bad d (relay f d v z (n+1) t) := by
  obtain ⟨gap,_,_⟩ := drive f d h hd u v src z n
  exact congrArg (bad d) (before d _ _ _ _ (z n) gap _ (Nat.lt_succ_self _))

theorem no_bare_gate (hd : d ≤ 1) (p : Equiv.Perm R) :
    ∃ x, bad d (p x) = true := by
  refine ⟨p.symm 0,?_⟩
  rw [p.apply_symm_apply]
  interval_cases d <;> decide +kernel
end
end DeepThought.SlipTrim
