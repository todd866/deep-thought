import PhaseSupply
import LocalReturn
namespace DeepThought.OddMemory
open ClockEcho.HistoryOdd DeepThought.OddSpectrum DeepThought.LocalReturn
variable {A Y B : Type*}

def Resolves (r : ℕ → B) (m d n : ℕ) :=
  ∀ i ≥ d, ∀ j ≥ d, (∀ h ≤ n, r (i+h) = r (j+h)) → i ≡ j [MOD m]

theorem sharp (q b : ℕ) (odd : Odd q) :
    ∃ (u : ℕ → ℕ) (s : ℕ → ZMod (2^b)),
      LocalInput u ∧ (∀ i, s (i+1) = s i + 1) ∧
      Fintype.card (ZMod (2^b)) = 2^b ∧
      (∀ i j, (u i,s i) = (u j,s j) ↔ i ≡ j [MOD q*2^b]) := by
  refine ⟨fun i => i % q,fun i => i,fun i => (localSpectrum q i).mpr odd,
    fun i => by simp,ZMod.card _,?_⟩
  intro i j
  rw [Prod.mk.injEq,ZMod.natCast_eq_natCast_iff]
  exact Nat.modEq_and_modEq_iff_modEq_mul (odd.coprime_two_right.pow_right b)


-- The decoder may take a different finite time at every start.
abbrev Adaptive := @DeepThought.PhaseSupply.Adaptive B

theorem adaptive [Fintype Y] (u : ℕ → A) (s : ℕ → Y) (f : A → Y → Y)
    (read : A → Y → B) (step : ∀ i, s (i+1) = f (u i) (s i))
    (loc : LocalInput u) (q b d : ℕ)
    (dec : Adaptive (fun i => read (u i) (s i)) (q*2^b) d) :
    2^b ≤ Fintype.card Y := by
  apply DeepThought.PhaseSupply.adaptive u s f read step (2^b) d _ (by positivity)
  · intro i di n
    obtain ⟨k,rep⟩ := prefix_period u loc (i+n)
    refine ⟨fun a => period k * a.val + i,fun _ => di.trans (Nat.le_add_left _ _),?_,?_⟩
    · intro a h le
      rw [Nat.add_assoc]
      exact rep _ (dvd_mul_right _ _) _ (by omega)
    · intro a c e
      have h : period k * a.val ≡ period k * c.val [MOD 2^b] :=
        Nat.ModEq.add_right_cancel' i e
      have y : a.val ≡ c.val [MOD 2^b] :=
        Nat.ModEq.cancel_left_of_coprime ((oddPeriod k).coprime_two_left.pow_left b) h
      exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt c.isLt] using y)
  · intro i di
    obtain ⟨n,h⟩ := dec i di
    exact ⟨n,fun j dj e => (h j dj e).of_dvd (dvd_mul_left _ _)⟩

theorem lower [Fintype Y] (u : ℕ → A) (s : ℕ → Y) (f : A → Y → Y)
    (read : A → Y → B) (step : ∀ i, s (i+1) = f (u i) (s i))
    (loc : LocalInput u) (q b d n : ℕ)
    (dec : Resolves (fun i => read (u i) (s i)) (q*2^b) d n) :
    2^b ≤ Fintype.card Y := by
  apply adaptive u s f read step loc q b d
  exact fun i hi => ⟨n,dec i hi⟩

end DeepThought.OddMemory
