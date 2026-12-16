import KickGap

/-! Count the distinct recoverable answers, including attainability. -/
namespace DeepThought.KickCount
open Function KickFlow KickChannel KickGap KickParity
variable {n : ℕ}

theorem everywhere (d : Equiv.Perm (Fin n)) (i : Fin n)
    (len : minimalPeriod d i = n) (j : Fin n) : minimalPeriod d j = n := by
  have full : Surjective (fun k : Fin (minimalPeriod d i) => d^[k.val] i) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
    refine ⟨fun a b e => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      a.isLt b.isLt).mp e),?_⟩
    simp [len]
  obtain ⟨k,rfl⟩ := full j
  exact (minimalPeriod_apply_iterate (d.injective.mem_periodicPts i) k.val).trans len

theorem size (d : Equiv.Perm (Fin n)) (c : Orbit d) :
    Nat.card {i // orbit d i = c} = minimalPeriod d c.out := by
  have eq (i : Fin n) : orbit d i = c ↔ d.SameCycle c.out i := by
    have a : orbit d c.out = c := Quotient.out_eq c
    exact ⟨fun h => Quotient.exact (a.trans h.symm),
      fun h => (Quotient.sound h).symm.trans a⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),
    ← Nat.card_congr (Equiv.ofBijective _ (ArraySampling.positions d c.out)),Nat.card_fin]

theorem count (d : Equiv.Perm (Fin n)) (i : Fin n)
    (len : minimalPeriod d i = n) (s : ℕ) (hs : 0 < s) :
    Nat.card (Orbit (d^s)) = n.gcd s := by
  classical
  let a := d^s
  let : Fintype (Orbit a) := Fintype.ofFinite _
  have each (c : Orbit a) : Fintype.card {j // orbit a j = c} = n / n.gcd s := by
    rw [← Nat.card_eq_fintype_card,size]
    unfold a
    rw [Equiv.Perm.coe_pow,minimalPeriod_iterate_eq_div_gcd hs.ne',everywhere d i len]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (orbit a))
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  have pos : 0 < n := i.pos
  have nonzero := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left n s))
    (Nat.gcd_pos_of_pos_left s pos)
  change Nat.card (Orbit a) = _
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_right_cancel nonzero (h.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)).symm)

/-- The output alphabet has exactly this many elements, every one occurs,
and every other protected decision must agree on each of its fibres. -/
theorem capacity (d : Equiv.Perm (Fin n)) (i : Fin n)
    (len : minimalPeriod d i = n) (m : ℕ) (hn : n = 2^m) (k : ℕ) :
    let a := d^(k.gcd n)
    let summary := fun x : Pair n => parity a x.1
    Protected (run d (3*k)) summary ∧ Surjective summary ∧
    Nat.card (Orbit a → Bit) = 2^(k.gcd n) := by
  classical
  let a := d^(k.gcd n)
  let : Fintype (Orbit a) := Fintype.ofFinite _
  refine ⟨?_,?_,?_⟩
  · rw [ring d i len m hn,ite_eq_left (dvd_mul_right 3 k),Nat.mul_div_cancel_left _ (by decide)]
    exact fun _ _ h => h
  · intro y
    obtain ⟨u,hu⟩ := all_parities a y
    exact ⟨(u,0),hu⟩
  · have h := count d i len (k.gcd n) (Nat.gcd_pos_of_pos_right k i.pos)
    rw [Nat.gcd_eq_right (Nat.gcd_dvd_right k n)] at h
    change Nat.card (Orbit a → Bit) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,← Nat.card_eq_fintype_card (α := Orbit a)]
    unfold a Bit
    rw [h,ZMod.card]

end DeepThought.KickCount
