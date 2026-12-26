import LaunchDelay
namespace DeepThought.RelativeLaunch
open LaunchDelay Finset
noncomputable section

-- d is the elapsed phase, r is the unknown common starting phase.
variable {H : Type} [AddCommGroup H]

def observe (e : H) : H × H ≃ H × H where
  toFun p := (p.2 + p.1, p.2 + p.1 + p.1 + e)
  invFun q := (q.2 - q.1 - e, q.1 - (q.2 - q.1 - e))
  left_inv := by rintro ⟨d,r⟩; simp only; ext <;> simp <;> abel
  right_inv := by rintro ⟨x,y⟩; simp only; ext <;> simp; abel

def decode (e : H) (q : H × H) := q.2 - q.1 - e

theorem recovery (e d r : H) : decode e (observe e (d,r)) = d := by
  change ((observe e).symm (observe e (d,r))).1 = d
  rw [Equiv.symm_apply_apply]

theorem ambiguity (e f : H) (q : H × H) : decode e q = decode f q ↔ e = f := by
  simp [decode]

variable [Fintype H] [DecidableEq H]
-- Count successes across all equally weighted (d,r) pairs.
theorem single (shift guess : H → H) :
    (∑ d : H, ∑ r : H, if guess (r + shift d) = d then (1:ℕ) else 0) =
    Fintype.card H := by
  have move (d : H) :
      (∑ r : H, if guess (r + shift d) = d then (1:ℕ) else 0) =
      ∑ x : H, if guess x = d then (1:ℕ) else 0 :=
    Equiv.sum_comp (Equiv.addRight (shift d)) (fun x => if guess x = d then (1:ℕ) else 0)
  simp_rw [move]
  rw [sum_comm]
  simp

def score (w : H → ℕ) (guess : H × H → H) :=
  ∑ e : H, ∑ p : H × H, if guess (observe e p) = p.1 then w e else 0

theorem posterior (w : H → ℕ) (guess : H × H → H) :
    score w guess = ∑ q : H × H, w (q.2 - q.1 - guess q) := by
  have step (e : H) :
      (∑ p : H × H, if guess (observe e p) = p.1 then w e else 0) =
      ∑ q : H × H, if q.2 - q.1 - guess q = e then w e else 0 := by
    rw [← Equiv.sum_comp (observe e) (fun q => if q.2 - q.1 - guess q = e then w e else 0)]
    apply sum_congr rfl
    intro p _
    have eq : (observe e p).2 - (observe e p).1 = p.1 + e := by
      change p.2+p.1+p.1+e-(p.2+p.1) = _
      abel
    rw [eq]
    have iff : p.1 + e - guess (observe e p) = e ↔ guess (observe e p) = p.1 := by
      rw [sub_eq_iff_eq_add,add_comm e,add_left_inj,eq_comm]
    simp only [iff]
  unfold score
  simp_rw [step]
  rw [sum_comm]
  simp

theorem attain (w : H → ℕ) (e : H) :
    score w (decode e) = Fintype.card H ^ 2 * w e := by
  rw [posterior]
  simp [decode,pow_two]

theorem optimal (w : H → ℕ) (e : H) (peak : ∀ f, w f ≤ w e) (guess : H × H → H) :
    score w guess ≤ score w (decode e) := by
  rw [posterior,posterior]
  apply sum_le_sum
  intro q _
  simp only [decode,sub_sub_cancel]
  exact peak _

theorem uniform (guess : H × H → H) :
    score (fun _ => 1) guess = Fintype.card H ^ 2 := by
  rw [posterior]; simp [pow_two]

-- Both references advance without any access to the sender.
abbrev Phase := ZMod 4
def drift : Equiv.Perm (Phase × Phase) := Equiv.addRight (1,2)

theorem trajectory (t : ℕ) (r e : Phase) :
    drift^[t] (r,r+e) = observe e (t,r) := by
  induction t with
  | zero => simp [observe]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    change (r + (t : Phase) + 1, r + (t : Phase) + t + e + 2) =
      (r + ((t+1 : ℕ) : Phase), r + ((t+1 : ℕ) : Phase) + ((t+1 : ℕ) : Phase) + e)
    push_cast
    ext <;> ring

theorem elapsed (t : ℕ) (r e : Phase) :
    decode e (drift^[t] (r,r+e)) = (t : Phase) := by
  rw [trajectory,recovery]

theorem wraparound (t : ℕ) (r e : Phase) :
    drift^[t+4] (r,r+e) = drift^[t] (r,r+e) := by
  rw [trajectory,trajectory,Nat.cast_add,show ((4:ℕ) : Phase) = 0 by decide, add_zero]

theorem origin {A Z : Type} (G : Z → Z) (start : A → Z) (delay : A → ℕ)
    (rev : Function.Injective G) (inj : Function.Injective start)
    (limit : ∀ a, delay a ≤ 3) (a b : A) (r s e : Phase)
    (same : launch G start delay a = launch G start delay b)
    (refs : drift^[delay a] (r,r+e) = drift^[delay b] (s,s+e)) : a = b := by
  apply LaunchDelay.recover G start delay rev inj a b same
  have eq := congrArg (decode e) refs
  rw [elapsed,elapsed] at eq
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast,ZMod.val_natCast] at v
  have p := limit a
  have q := limit b
  omega

-- Every pair of observed values has exactly the same total weight,
-- irrespective of the initial phase error distribution.
theorem flat_pair (w : H → ℕ) (q : H × H) :
    (∑ e : H, ∑ p : H × H, if observe e p = q then w e else 0) = ∑ e, w e := by
  apply sum_congr rfl
  intro e _
  rw [Equiv.sum_comp (observe e) (fun v => if v = q then w e else 0)]
  simp

end
end DeepThought.RelativeLaunch
