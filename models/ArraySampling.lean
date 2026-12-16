import ArrayClock

/-! A power-of-two sampling interval gives the same observation problem
on the corresponding power of the wiring permutation. -/
namespace DeepThought.ArraySampling
open Function ArrayTrace ArrayWindow ArraySector ArrayClock
variable {n : ℕ}

def encode (d : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (State n)
  | 0 => Equiv.refl _
  | m+1 => (shear d).trans (encode (d*d) m)

def samples (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ) (x : State n) (k : Fin t) :=
  (round d)^[2^m * (k.val+1)] x i 1

theorem reduce (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ) (x : State n) :
    samples d i (m+1) t x = samples (d*d) i m t (shear d x) := by
  funext k
  unfold samples
  rw [pow_succ',mul_assoc]
  have e := congrArg (fun z : State n => z i 1) (sampled d x (2^m * (k.val+1)))
  exact e

theorem reading (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ) (x : State n) :
    samples d i m t x = scan (round (d^(2^m))) i t (encode d m x) := by
  induction m generalizing d x with
  | zero =>
    funext k
    simp only [samples,pow_zero,pow_one,one_mul]
    rfl
  | succ m ih =>
    rw [reduce,ih,pow_succ' (2:ℕ) m,pow_mul,show d^2 = d*d by rw [pow_two]]
    rfl

theorem period (d : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) :
    minimalPeriod (d^(2^m) : Equiv.Perm (Fin n)) i = minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m) := by
  rw [Equiv.Perm.coe_pow]
  exact minimalPeriod_iterate_eq_div_gcd (by simp)

theorem exact (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ)
    (enough : 2 * (minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m)) ≤ t)
    (x y : State n) :
    samples d i m t x = samples d i m t y ↔
      Agree ((d^(2^m)).SameCycle i) (encode d m x) (encode d m y) := by
  rw [reading,reading]
  rw [← period] at enough
  exact observation (law _) i _ _ t enough

def travel (d : Equiv.Perm (Fin n)) (i : Fin n) (k : Fin (minimalPeriod d i)) :
    {j // d.SameCycle i j} :=
  ⟨d^[k.val] i, ⟨(k.val : ℤ),by rw [zpow_natCast,Equiv.Perm.coe_pow]⟩⟩

theorem positions (d : Equiv.Perm (Fin n)) (i : Fin n) : Bijective (travel d i) := by
  constructor
  · intro a b eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod a.isLt b.isLt).mp
      (congrArg Subtype.val eq))
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := hj.exists_nat_pow_eq
    have bound := minimalPeriod_pos_of_mem_periodicPts (d.injective.mem_periodicPts i)
    exact ⟨⟨k % minimalPeriod d i,Nat.mod_lt _ bound⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩

/-- Coordinates outside the visible cycle remain free, even with unlimited time. -/
noncomputable def rest (p : Fin n → Prop) (x : State n) :
    {y : State n // Agree p y x} ≃ ({j // ¬p j} → Fin 2 → Bool) := by
  classical
  exact {
    toFun := fun y j => y.val j.val
    invFun := fun f => ⟨fun j => if h : p j then x j else f ⟨j,h⟩,
      fun j h => dite_eq_left h⟩
    left_inv := by
      intro y
      apply Subtype.ext
      funext j
      by_cases h : p j
      · exact (dite_eq_left h).trans (y.property j h).symm
      · exact dite_eq_right h
    right_inv := by
      intro f
      funext j
      exact dite_eq_right j.property
  }

noncomputable def alternatives (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ)
    (enough : 2 * (minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m)) ≤ t)
    (x : State n) :
    {y // samples d i m t y = samples d i m t x} ≃
      ({j // ¬ (d^(2^m)).SameCycle i j} → Fin 2 → Bool) :=
  (Equiv.subtypeEquiv (encode d m) (fun y => exact d i m t enough y x)).trans
    (rest _ (encode d m x))

theorem count (d : Equiv.Perm (Fin n)) (i : Fin n) (m t : ℕ)
    (enough : 2 * (minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m)) ≤ t)
    (x : State n) :
    Nat.card {y // samples d i m t y = samples d i m t x} =
      2 ^ (2 * (n - minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m))) := by
  classical
  have len := Fintype.card_congr (Equiv.ofBijective _ (positions (d^(2^m)) i))
  rw [Fintype.card_fin] at len
  rw [Nat.card_congr (alternatives d i m t enough x), Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_subtype_compl,← len,period,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,pow_mul]

end DeepThought.ArraySampling
