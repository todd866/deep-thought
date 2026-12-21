import SlipFeedback
namespace DeepThought.SlipDouble
open SlipTransit SlipJunction SlipFeedback
noncomputable section

def drivePair (L t : ℕ) : R := if t=0 ∨ t=2*L then 0 else 2
def prep (z : ℕ → R) (i : ℕ) : R := if i=0 then 1 else z i

-- Hot at zero, then neutral until the second pulse.
theorem switch (L : ℕ) (pos : 0 < L) :
    let p := driven 0 0 (drivePair L) 1
    ¬low (p 0) ∧ (∀ t, 0 < t → t ≤ 2*L → low (p t)) ∧ ¬low (p (2*L+1)) := by
  let p := driven 0 0 (drivePair L) 1
  have h (t : ℕ) (hp : 0 < t) (ht : t ≤ 2*L) : low (p t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases e : t=0
      · subst t
        change low ((1:R) + jump 0 0 (drivePair L) 0)
        simp [jump,force,drivePair,low,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
      have a := ih (by omega) (by omega)
      change low (p t + jump 0 0 (drivePair L) t)
      have l : SlipCascade.neutral (SlipRotor.height (drivePair L t)) := by
        rw [drivePair,ite_eq_right (by omega)]; unfold SlipCascade.neutral; decide
      by_cases on : t%2 = 0
      · simpa [jump,force,on,l,low] using (SlipCascade.first_hit _ a).2
      · simpa [jump,on] using a
  refine ⟨by change ¬low (1:R); unfold low SlipCascade.neutral; decide,h,?_⟩
  have q : ¬SlipCascade.neutral (SlipRotor.height (drivePair L (2*L))) := by
    rw [drivePair,ite_eq_left (by omega)]; unfold SlipCascade.neutral; decide
  change ¬low (p (2*L) + jump 0 0 (drivePair L) (2*L))
  simpa [jump,force,q,low] using (SlipCascade.first_hit _ (h _ (by omega) le_rfl)).1

variable (f : ℕ → ℕ) (z : ℕ → R)
def lastKick (L i : ℕ) := if f 1=0 then i+f i+2*L else i+f i-2

theorem travel (hf : valid f) (hz : clean z) (L : ℕ) (pos : 0 < L) (i : ℕ) (hi : 0 < i) :
    let w := run f (drivePair L) (prep z) (i+1)
    let r := lastKick f L i
    onset w (r+1) ∧ w (r+1+1) = w (r+1) := by
  have mono : Monotone f := monotone_nat_of_le_succ (fun j => by have := hf.2 j; omega)
  have c := bound f hf 1
  have e (j : ℕ) (hj : 0 < j) : (j+f j)%2 = lastKick f L j%2 := by
    have := mono (show 1 ≤ j by omega)
    unfold lastKick; split <;> omega
  have a (j : ℕ) (hj : 0 < j) : low (prep z j) := by
    rw [prep,ite_eq_right (by omega)]; exact hz j
  induction i, hi using Nat.le_induction with
  | base =>
    have first : run f (drivePair L) (prep z) 1 = driven 0 0 (drivePair L) 1 := by
      simp [run,hf.1,prep]
    obtain ⟨s,m,w⟩ := switch L pos
    have p := rise (driven 0 0 (drivePair L) 1) _ (a 1 (by omega)) (lastKick f L 1)
      (by intro t ht he; unfold lastKick at ht he; apply m <;> split_ifs at * <;> omega)
      (by unfold lastKick; split
          · rename_i h; rw [show 1+f 1+2*L=2*L+1 by omega]; exact w
          · rw [show 1+f 1-2=0 by omega]; exact s)
    rw [run,first,matchSlot _ _ _ _ (e 1 (by omega))]
    exact ⟨p.1,p.2.2⟩
  | succ j hj ih =>
    obtain ⟨⟨pre,hit⟩,hold⟩ := ih
    have b := hf.2 j
    have := mono (show 1 ≤ j by omega)
    have delta : lastKick f L (j+1) = lastKick f L j + 1 ∨
        lastKick f L (j+1) = lastKick f L j + 2 := by
      unfold lastKick; split <;> omega
    have p := rise (run f (drivePair L) (prep z) (j+1)) _ (a (j+1) (by omega))
      (lastKick f L (j+1)) (by intro t ht he; exact pre t (by omega))
      (by rcases delta with h|h
          · rw [h]; exact hit
          · rw [h,hold]; exact hit)
    rw [run,matchSlot _ _ _ _ (e (j+1) (by omega))]
    exact ⟨p.1,p.2.2⟩

def pairTime (m : ℕ) := (if f 1=0 then 3*m+f m+2*(m/2) else 3*m+f m-2)+1

theorem reading (hf : valid f) (hz : clean z) (m : ℕ) (hm : 2 ≤ m) :
    onset (run (grouped f) (drivePair (m/2)) (prep z) (3*m+1)) (pairTime f m) := by
  have p := (travel (grouped f) z (lawful f hf) hz (m/2) (by omega) (3*m) (by omega)).1
  simpa only [lastKick,grouped,show (3*m+2)/3=m by omega,
    show (1+2)/3=1 by decide,pairTime] using p

def bit (m t : ℕ) := if t < 4*m then 1 else 0
def total (m t : ℕ) := if t < 4*m then t+1-3*m else t-3*m-1-2*(m/2)

theorem decode (hf : valid f) (m : ℕ) (hm : 2 ≤ m) :
    bit m (pairTime f m) = f 1 ∧ total m (pairTime f m) = f m := by
  have a := bound f hf 1
  have b := bound f hf m
  have mono : Monotone f := monotone_nat_of_le_succ (fun j => by have := hf.2 j; omega)
  have := mono (show 1 ≤ m by omega)
  unfold bit total pairTime
  split_ifs <;> omega

def recover (m t : ℕ) (reply : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    if r+1=m then total m t else if r=0 then bit m t else
      let k := recover m t reply r
      let j := chooseSite (r+1) k
      k + (3*m+total m t+2 - (reply j+j+k))/2

theorem complete (hf : valid f) (m : ℕ) (hm : 2 ≤ m) (r : ℕ) (hr : r ≤ m) :
    recover m (pairTime f m) (stamp f m) r = f r := by
  obtain ⟨a,b⟩ := decode f hf m hm
  induction r with
  | zero => exact hf.1.symm
  | succ r ih =>
    rw [recover]
    split
    · rename_i h; rw [h,b]
    split
    · rename_i h; subst r; exact a
    rw [ih (by omega),b]
    have p := (adaptive f hf m (r+1) (by omega) hr).2.2
    simp only [Nat.add_sub_cancel] at p
    have := hf.2 r
    dsimp only
    omega
end
end DeepThought.SlipDouble
