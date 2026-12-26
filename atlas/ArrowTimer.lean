import Mathlib
namespace DeepThought.ArrowTimer

def reads (q b t : ℕ) (k : ℕ) : Prop :=
  t % q < b + k - 1 ∨ (t % q) % b < k

theorem wrap (b d : ℕ) (hb : 0 < b) :
    ∃ x < b, b ∣ x+d := by
  by_cases h : d % b = 0
  · exact ⟨0,hb, by simpa using Nat.dvd_of_mod_eq_zero h⟩
  have r := Nat.mod_lt d hb
  have e := Nat.mod_add_div d b
  exact ⟨b-d%b, by omega, 1+d/b, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

theorem paired (q b k d : ℕ) (hb : 0 < b) (hq : b ∣ q) :
    ∃ x < b, ∀ i < k, reads q b (x+i) k ∧ reads q b (x+d+i) k := by
  obtain ⟨x,hx,hd⟩ := wrap b d hb
  refine ⟨x,hx,?_⟩
  intro i hi
  constructor
  · left
    have := Nat.mod_le (x+i) q
    omega
  · right
    rw [Nat.mod_mod_of_dvd _ hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,
      Nat.zero_add, Nat.mod_mod]
    exact lt_of_le_of_lt (Nat.mod_le i b) hi

theorem pairBound (q k : ℕ) [NeZero q] (s : Finset (ZMod q))
    (x : ZMod q → Fin k → ZMod q)
    (inj : ∀ d, Function.Injective (x d))
    (hx : ∀ d i, x d i ∈ s ∧ x d i + d ∈ s) :
    q*k ≤ s.card^2 := by
  let f : ZMod q × Fin k → ↥s × ↥s := fun ⟨d,i⟩ =>
    (⟨x d i, (hx d i).1⟩, ⟨x d i + d, (hx d i).2⟩)
  have hf : Function.Injective f := by
    rintro ⟨d,i⟩ ⟨e,j⟩ h
    have h1 : x d i = x e j := congrArg (fun p => p.1.val) h
    have h2 : x d i + d = x e j + e := congrArg (fun p => p.2.val) h
    rw [h1] at h2
    have hde := add_left_cancel h2
    subst e
    rw [inj d h1]
  simpa [ZMod.card, pow_two] using Fintype.card_le_of_injective f hf

theorem timerSize (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m*k+k-1)+(m-1)*k ≤ 2*m*k ∧ (2*m*k)^2 = 4*(m^2*k)*k := by
  rw [Nat.sub_mul, Nat.one_mul]
  constructor
  · have h : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm
    rw [mul_assoc]
    omega
  · ring
end DeepThought.ArrowTimer
