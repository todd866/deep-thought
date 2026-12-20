import BlockMemory
namespace DeepThought.ReversibleBlock
open BlockMemory
variable {Y : Type} {D q b : ℕ}

/-- Each clock phase acts injectively on memory, even if the output is discarded. -/
def reversible (D q : ℕ) (y : ℕ → Y) :=
  ∃ (R : Fin q → ℕ → Fin q × Y) (s : ℕ → Fin q),
    (∀ j, Function.Injective (fun a => (R a j).1)) ∧
    ∀ t, R (s t) (t%D) = (s (t+1), y t)

theorem returns (y : ℕ → Y) (h : reversible D q y) :
    ∃ b, 0 < b ∧ b ≤ q ∧ Function.Periodic y (b*D) := by
  obtain ⟨R,s,inj,e⟩ := h
  obtain ⟨a,b,l,c,r⟩ := MemoryClock.repeatBlock s D
  rw [Fintype.card_fin] at c
  rw [add_mul] at r
  have back (t : ℕ) (u : s (t+b*D) = s t) : s (b*D) = s 0 := by
    induction t with
    | zero => simpa using u
    | succ t ih =>
      apply ih
      apply inj (t%D)
      change (R (s (t+b*D)) (t%D)).1 = (R (s t) (t%D)).1
      have j := e (t+b*D)
      rw [Nat.add_mul_mod_self_right] at j
      rw [j,e t]
      rw [Nat.succ_add] at u
      exact u
  have step (t : ℕ) (eq : s (t+b*D) = s t) :
      (s (t+b*D+1),y (t+b*D)) = (s (t+1),y t) := by
    rw [← e,← e t,eq,Nat.add_mul_mod_self_right]
  have same (t : ℕ) : s (t+b*D) = s t := by
    induction t with
    | zero => simpa using back _ r.symm
    | succ t ih =>
      rw [Nat.succ_add]
      exact congrArg Prod.fst (step _ ih)
  exact ⟨b,l,by omega,fun t => congrArg Prod.snd (step _ (same t))⟩

theorem construct (d : 0 < D) (p : 0 < b) (y : ℕ → Y)
    (per : Function.Periodic y (b*D)) : reversible D b y := by
  let _ : NeZero b := ⟨p.ne'⟩
  let s (t : ℕ) : Fin b := ⟨(t/D)%b,Nat.mod_lt _ p⟩
  let advance (j : ℕ) : Fin b :=
    ⟨(1/D + if D ≤ j+1%D then 1 else 0)%b,Nat.mod_lt _ p⟩
  refine ⟨fun i j => (i + advance j,y (i.val*D+j)),s,fun j i k h => add_right_cancel h,?_⟩
  intro t
  apply Prod.ext
  · apply Fin.ext
    simp only [s,advance,Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_div d (a:=t),Nat.add_assoc]
  · have decomp : ((t/D)%b)*D+t%D + (t/D/b)*(b*D) = t := by
      calc
        _ = ((t/D)%b + (t/D/b)*b)*D+t%D := by ring
        _ = t := by rw [mul_comm (t/D/b) b,Nat.mod_add_div,Nat.div_add_mod']
    have z := per.nat_mul (t/D/b) (((t/D)%b)*D+t%D)
    rw [Nat.cast_id,decomp] at z
    exact z.symm

theorem optimal (d : 0 < D) (y : ℕ → Y) (P : ℕ) (p : 0 < P)
    (per : Function.Periodic y P)
    (least : ∀ k, 0 < k → Function.Periodic y k → P ≤ k) :
    reversible D (cycles P D) y ∧ ∀ q, runs D q y → cycles P D ≤ q := by
  have z : 0 < cycles P D * D := by rw [multiple d]; exact Nat.lcm_pos p d
  constructor
  · apply construct d (Nat.pos_of_mul_pos_right z)
    rw [multiple d]
    obtain ⟨w,e⟩ := Nat.dvd_lcm_left P D
    rw [e,mul_comm P w]
    simpa using per.nat_mul w
  · intro q run
    have bound := (minimal d y 0 P p (fun t => by simpa using per t)
      (fun _ _ _ _ => Nat.zero_le _) (fun k hk e => least k hk (fun t => by simpa using e t))).mp run
    exact (Nat.le_add_left _ _).trans bound

theorem pulse (d : 0 < D) :
    runs D 2 (fun t => decide (t=0)) ∧ ∀ q, ¬ reversible D q (fun t => decide (t=0)) := by
  constructor
  · refine ⟨fun i _ => (1,decide (i=0)),fun t => if t=0 then 0 else 1,?_⟩
    intro t
    cases t <;> simp
  · intro q h
    obtain ⟨b,l,_,per⟩ := returns _ h
    simpa [(Nat.mul_pos l d).ne'] using per 0

/-- A pulse can look unique through tick N exactly when N < qD. -/
theorem horizon (d : 0 < D) (N : ℕ) :
    (∃ y : ℕ → Bool, reversible D q y ∧ ∀ t ≤ N, y t = decide (t=0)) ↔ N < q*D := by
  constructor
  · rintro ⟨y,h,w⟩
    obtain ⟨b,l,c,per⟩ := returns y h
    by_contra! e
    have r := per 0
    rw [zero_add,w _ ((Nat.mul_le_mul_right D c).trans e),w 0 (Nat.zero_le _)] at r
    simp [(Nat.mul_pos l d).ne'] at r
  · intro e
    have p := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) e)
    refine ⟨fun t => decide (t%(q*D)=0),construct d p _ ?_,?_⟩
    · intro t
      simp
    · intro t u
      simp only [Nat.mod_eq_of_lt (lt_of_le_of_lt u e)]

end DeepThought.ReversibleBlock
