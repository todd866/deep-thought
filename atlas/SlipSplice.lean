import SlipFeedback
namespace DeepThought.SlipSplice
open SlipTransit SlipJunction SlipFeedback
noncomputable section
variable {f g : ℕ → ℕ} (u : PathR) (z : ℕ → R)

def narrow (f g : ℕ → ℕ) := ∀ i, f i ≤ g i ∧ g i ≤ f i+1

-- Only the initial *drivers* of shifted sites have to be neutral.
def safe (f g : ℕ → ℕ) (z : ℕ → R) :=
  ∀ i, f (i+1) ≠ g (i+1) → low (z i)

theorem adjacent (hf : valid f) (hg : valid g) (h : narrow f g)
    (i t : ℕ) (on : t%2 = (i+1+f (i+1))%2) :
    run g u z (i+1) (t+(g (i+1)-f (i+1))) = run g u z (i+1) (t+(g i-f i)) := by
  have a := h i
  have b := h (i+1)
  have c := hf.2 i
  have d := hg.2 i
  by_cases e : g (i+1)-f (i+1) = g i-f i
  · rw [e]
  have hold : run g u z (i+1) (t+1) = run g u z (i+1) t := by
    rw [update]
    simp [jump,show t%2 ≠ (i+g i)%2 by omega]
  have cases : ∀ j : ℕ, g j - f j = 0 ∨ g j - f j = 1 := by
    intro j; have := h j; omega
  rcases cases i with p|p <;> rcases cases (i+1) with q|q <;> simp [p,q,hold]

theorem equal_kicks (a b : R) (e : low a ↔ low b) : force 0 a = force 0 b := by
  unfold low at e
  by_cases h : SlipCascade.neutral (SlipRotor.height a)
  · simp [force,h,e.mp h]
  · simp [force,h,mt e.mpr h]

theorem splice (hf : valid f) (hg : valid g) (h : narrow f g) (hz : safe f g z)
    (i t : ℕ) :
    let x := run g u z (i+1) (t+(g i-f i))
    let y := run f u z (i+1) t
    same x y ∧ (f i = g i → x = y) := by
  induction i generalizing t with
  | zero =>
    simp [run,hf.1,hg.1,same]
  | succ i ih =>
    have a := h (i+1)
    induction t with
    | zero =>
      by_cases e : f (i+1) = g (i+1)
      · rw [e,Nat.sub_self,Nat.add_zero]; exact ⟨Or.inl rfl,fun _ => rfl⟩
      rw [show g (i+1)-f (i+1)=1 by omega,Nat.zero_add]
      refine ⟨?_,fun b => (e b).elim⟩
      rw [update]
      have l : SlipCascade.neutral (SlipRotor.height (run g u z (i+1) 0)) := hz i e
      change same (z (i+1) + jump 0 _ _ 0) (z (i+1))
      unfold jump
      split
      · right; simp [force,l]
      · left; simp
    | succ t prev =>
      have eq : jump 0 (i+1+g (i+1)) (run g u z (i+1)) (t+(g (i+1)-f (i+1))) =
          jump 0 (i+1+f (i+1)) (run f u z (i+1)) t := by
        by_cases on : t%2 = (i+1+f (i+1))%2
        · have on' : (t+(g (i+1)-f (i+1)))%2=(i+1+g (i+1))%2 := by omega
          have p := same_low (ih t).1
          simp only [jump,Nat.add_zero,on,on',ite_true]
          rw [adjacent u z hf hg h i t on]
          exact equal_kicks _ _ p
        · simp [jump,on,show (t+(g (i+1)-f (i+1)))%2 ≠ (i+1+g (i+1))%2 by omega]
      rw [Nat.add_right_comm t 1,update,update f,eq]
      exact ⟨add_same prev.1 _,fun e => congrArg (· + _) (prev.2 e)⟩
def base (n : ℕ) := n/2
def swapAt (r n : ℕ) :=
  if n=r then (if r%2=0 then r/2-1 else r/2+1) else base n

theorem regular : valid base := by
  refine ⟨rfl,?_⟩
  intro i
  unfold base
  omega

theorem swapped (r : ℕ) (hr : 0 < r) :
    valid (swapAt r) ∧ base r ≠ swapAt r r ∧
      (narrow base (swapAt r) ∨ narrow (swapAt r) base) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp [swapAt,base,show 0 ≠ r by omega]
  · intro i
    unfold swapAt base
    split_ifs <;> omega
  · simp only [base,swapAt,ite_true]
    split <;> omega
  · by_cases h : r%2=0
    · right; intro i; unfold swapAt base; split_ifs <;> omega
    · left; intro i; unfold swapAt base; split_ifs <;> omega

def record (q : ℕ → ℕ) (m : ℕ) (p : Policy) :=
  result (loop (grouped q) z (3*m) p)

theorem identical (m r : ℕ) (hr : 0 < r) (hm : r < m) (p : Policy)
    (hz : ∀ i, (i+3)/3=r → low (z i)) :
    record z base m p = record z (swapAt r) m p := by
  obtain ⟨hv,_,ord⟩ := swapped r hr
  have e : grouped base (3*m) = grouped (swapAt r) (3*m) := by
    simp [grouped,swapAt,show (3*m+2)/3=m by omega,show m ≠ r by omega]
  have safe1 : safe (grouped base) (grouped (swapAt r)) z := by
    intro i hi
    apply hz
    by_contra h
    exact hi (by simp [grouped,swapAt,show (i+1+2)/3 ≠ r by omega])
  unfold record
  apply congrArg result
  funext y t
  change run (grouped base) (control p y) z (3*m+1) t =
    run (grouped (swapAt r)) (control p y) z (3*m+1) t
  rcases ord with a|a
  · have b := (splice (control p y) z (lawful base regular) (lawful _ hv)
      (fun j => a ((j+2)/3)) safe1 (3*m) t).2 e
    rw [← e,Nat.sub_self,Nat.add_zero] at b
    exact b.symm
  · have b := (splice (control p y) z (lawful _ hv) (lawful base regular)
      (fun j => a ((j+2)/3)) (fun i h => safe1 i (Ne.symm h)) (3*m) t).2 e.symm
    rw [← e,Nat.sub_self,Nat.add_zero] at b
    exact b

-- The actual trials on the alternating layout. Their choices may depend
-- on any earlier replies. The total disagreement count is given for free.
theorem must_touch {m : ℕ} {T : Type} (prep : T → ℕ → R) (policy : T → Policy)
    (identifies : ∀ q, valid q → base m = q m →
      (∀ t, record (prep t) base m (policy t) = record (prep t) q m (policy t)) →
      ∀ r, r ≤ m → base r = q r)
    (r : ℕ) (hr : 0 < r) (hm : r < m) :
    ∃ t i, (i+3)/3=r ∧ ¬low (prep t i) := by
  by_contra! miss
  have a := identifies (swapAt r) (swapped r hr).1
    (by simp [swapAt,show m ≠ r by omega])
    (fun t => identical _ m r hr hm _ (miss t)) r hm.le
  exact (swapped r hr).2.1 a

theorem lower {m : ℕ} {T : Type} [Fintype T] (prep : T → ℕ → R) (policy : T → Policy)
    (one : ∀ t i j, ¬low (prep t i) → ¬low (prep t j) → i=j)
    (identifies : ∀ q, valid q → base m = q m →
      (∀ t, record (prep t) base m (policy t) = record (prep t) q m (policy t)) →
      ∀ r, r ≤ m → base r = q r) :
    m-1 ≤ Fintype.card T := by
  have h (r : Fin (m-1)) := must_touch prep policy identifies (r.val+1) (by omega) (by omega)
  choose t i ht using h
  have inj : Function.Injective t := by
    intro a b e
    have u := ht a
    have v := ht b
    rw [e] at u
    have := one _ _ _ u.2 v.2
    omega
  simpa using Fintype.card_le_of_injective _ inj
end
end DeepThought.SlipSplice
