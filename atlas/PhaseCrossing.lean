import SineClock
namespace DeepThought.PhaseCrossing
open Real DeepThought.SineClock Filter Topology
noncomputable section

def lag (c u : ℝ) := 2 * arctan (c * exp (-u))
def rotor (b : ℕ) (c u : ℝ) := lag c u + b*(2*π) + u

theorem within (c u : ℝ) : |lag c u| < π := by
  unfold lag
  obtain ⟨l,h⟩ := arctan_mem_Ioo (c * exp (-u))
  rw [abs_lt]
  constructor <;> linarith

theorem initial {e : ℝ} (h : |e| < π) : lag (tan (e/2)) 0 = e := by
  rw [abs_lt] at h
  rw [lag,neg_zero,exp_zero,mul_one,arctan_tan (by linarith) (by linarith)]
  ring

theorem locks (c : ℝ) : Tendsto (lag c) atTop (𝓝 0) := by
  have t := (continuousAt_arctan (x := 0)).tendsto.comp
    (show Tendsto (fun u => c * exp (-u)) atTop (𝓝 0) by
      simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul c)
  unfold lag
  simpa [Function.comp_def] using t.const_mul (2:ℝ)

theorem sineLaw (b : ℕ) (c u : ℝ) :
    HasDerivAt (rotor b c) (1 - sin (rotor b c u - u)) u := by
  have h := (((((hasDerivAt_id' u).neg.exp).const_mul c).arctan.const_mul 2).add_const
    ((b : ℝ)*(2*π))).add (hasDerivAt_id' u)
  unfold rotor lag
  rw [add_sub_cancel_right,sin_add_nat_mul_two_pi,sin_two_mul,sin_arctan,cos_arctan]
  convert h using 1
  have z : 0 < 1 + (c * exp (-u))^2 := by positivity
  have sq := Real.sq_sqrt z.le
  simp only [Pi.neg_apply]
  field_simp
  rw [mul_pow] at sq
  rw [sq]
  ring

theorem reparam {g : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt g v t) (b : ℕ) (c : ℝ) :
    HasDerivAt (fun x => rotor b c (g x)) ((1 - sin (rotor b c (g t) - g t))*v) t :=
  (sineLaw b c (g t)).comp t h

theorem event (p b n : ℕ) (c : ℝ) :
    home p (rotor b c (n*(2*π))) ↔ p ∣ n + b := by
  apply sector
  unfold rotor
  push_cast
  convert within c (n*(2*π)) using 2
  ring

theorem pack {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n a : ℕ) :
    (∀ p ∈ s, n ≡ a [MOD p]) ↔ n ≡ a [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]; omega
  | @insert p s fresh ih =>
    have cp : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (hs p (by simp)) (hs q (by simp [hq]))).mpr
        (by rintro rfl; contradiction)
    rw [Finset.prod_insert fresh,← Nat.modEq_and_modEq_iff_modEq_mul cp,
      ← ih (fun q h => hs q (by simp [h]))]
    simp

theorem pattern {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (r : ℕ → ℕ) (hr : ∀ p ∈ s, r p < p) (c : ℕ → ℝ) :
    ∃ a < ∏ p ∈ s, p, ∀ n : ℕ,
      (∀ p ∈ s, home p (rotor (p-r p) (c p) (n*(2*π)))) ↔
      n ≡ a [MOD ∏ p ∈ s, p] := by
  have nz : ∀ p ∈ s, p ≠ 0 := fun p h => (hs p h).ne_zero
  have co : Set.Pairwise (↑s : Set ℕ) Nat.Coprime :=
    fun p hp q hq h => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr h
  let a := Nat.chineseRemainderOfFinset r id s nz co
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod r id nz co,fun n => ?_⟩
  rw [← pack hs]
  have key (p : ℕ) (h : p ∈ s) :
      home p (rotor (p-r p) (c p) (n*(2*π))) ↔ n ≡ a.val [MOD p] := by
    rw [event,← Nat.modEq_zero_iff_dvd]
    have z : r p + (p-r p) ≡ 0 [MOD p] := by
      rw [Nat.add_sub_of_le (hr p h).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have ar : a.val ≡ r p [MOD p] := a.property p h
    constructor
    · intro t
      exact (Nat.ModEq.add_right_cancel' _ (t.trans z.symm)).trans ar.symm
    · intro t
      exact ((t.trans ar).add_right _).trans z
  exact ⟨fun h p hp => (key p hp).mp (h p hp),fun h p hp => (key p hp).mpr (h p hp)⟩

theorem program {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (a n : ℕ) (c : ℕ → ℝ) :
    (∀ p ∈ s, home p (rotor (p - a % p) (c p) (n*(2*π)))) ↔
      n ≡ a [MOD ∏ p ∈ s, p] := by
  rw [← pack hs]
  have key (p : ℕ) (h : p ∈ s) :
      home p (rotor (p-a%p) (c p) (n*(2*π))) ↔ n ≡ a [MOD p] := by
    rw [event,← Nat.modEq_zero_iff_dvd]
    have z : a + (p-a%p) ≡ 0 [MOD p] := by
      have t : a ≡ a%p [MOD p] := by simp [Nat.ModEq]
      apply (t.add_right _).trans
      rw [Nat.add_sub_of_le (Nat.mod_lt a (hs p h).pos).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    exact ⟨fun t => Nat.ModEq.add_right_cancel' _ (t.trans z.symm),
      fun t => (t.add_right _).trans z⟩
  exact ⟨fun h p hp => (key p hp).mp (h p hp),fun h p hp => (key p hp).mpr (h p hp)⟩

theorem crossing (g : ℝ → ℝ) (cont : Continuous g) (inc : StrictMono g)
    (start : g 0 = 0) (unbounded : Tendsto g atTop atTop) (n : ℕ) :
    ∃! t : ℝ, 0 ≤ t ∧ g t = n*(2*π) := by
  obtain ⟨b,hb⟩ := (unbounded.eventually (eventually_ge_atTop ((n:ℝ)*(2*π)))).exists
  have l : g 0 ≤ n*(2*π) := by rw [start]; positivity
  have z : 0 ≤ b := inc.le_iff_le.mp (l.trans hb)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc z cont.continuousOn
    (show (n:ℝ)*(2*π) ∈ Set.Icc (g 0) (g b) from ⟨l,hb⟩)
  exact ⟨t,⟨ht.1,eq⟩,fun u hu => inc.injective (hu.2.trans eq.symm)⟩
end
end DeepThought.PhaseCrossing
