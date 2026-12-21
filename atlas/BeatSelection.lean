import Mathlib
namespace DeepThought.BeatSelection

-- The gap is read in unit steps, paying C on the transition back to zero.
def ramp : ℕ → ℤ
  | 0 => 0
  | i+1 => ramp i + (2*(i:ℤ)+1)

theorem localSum (n : ℕ) : ramp n = (n:ℤ)^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ramp,ih]; push_cast; ring

def energy (C : ℤ) (xs : List ℕ) := (xs.map (fun l => ramp l + C)).sum

def Band (C : ℤ) (k : ℕ) :=
  0 < k ∧ (k:ℤ)*(k-1:ℤ) < C ∧ C ≤ (k:ℤ)*(k+1:ℤ)

def Allowed (C : ℤ) (k l : ℕ) :=
  l = k ∨ (C = (k:ℤ)*(k+1:ℤ) ∧ l = k+1)

def deficit (C : ℤ) (k l : ℕ) :=
  (k:ℤ)*(ramp l+C) - ((k:ℤ)^2+C)*l

theorem factor (C : ℤ) (k l : ℕ) :
    deficit C k l = ((l:ℤ)-k)*((k:ℤ)*l-C) := by
  unfold deficit; rw [localSum]; ring

theorem one {C : ℤ} {k : ℕ} (h : Band C k) (l : ℕ) :
    0 ≤ deficit C k l ∧ (deficit C k l = 0 ↔ Allowed C k l) := by
  obtain ⟨p,lo,hi⟩ := h
  rw [factor]
  unfold Allowed
  rcases lt_trichotomy l k with a|a|a
  · have u : (k:ℤ)*l < C := by
      have e : (l:ℤ) ≤ (k:ℤ)-1 := by omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by omega)) lo
    have := mul_pos_of_neg_of_neg (show (l:ℤ)-k < 0 by omega)
      (show (k:ℤ)*l-C < 0 by omega)
    omega
  · subst l; simp
  · by_cases eq : l = k+1
    · subst l; push_cast; rw [show (k:ℤ)+1-k = 1 by ring,one_mul]; omega
    · have u : C < (k:ℤ)*l := by
        apply lt_of_le_of_lt hi
        exact mul_lt_mul_of_pos_left (by omega) (by omega)
      have := mul_pos (show 0 < (l:ℤ)-k by omega) (show 0 < (k:ℤ)*l-C by omega)
      omega

theorem ground {C : ℤ} {k : ℕ} (h : Band C k) (xs : List ℕ) :
    ((k:ℤ)^2+C)*xs.sum ≤ (k:ℤ)*energy C xs ∧
    ((k:ℤ)*energy C xs = ((k:ℤ)^2+C)*xs.sum ↔ ∀ l ∈ xs, Allowed C k l) := by
  induction xs with
  | nil => simp [energy]
  | cons l xs ih =>
    have step : energy C (l::xs) = ramp l+C + energy C xs := by simp [energy]
    have g := one h l
    unfold deficit at g
    simp only [step,List.sum_cons,Nat.cast_add,List.forall_mem_cons,← g.2,← ih.2]
    simp only [mul_add] at *
    omega

theorem strict {C : ℤ} {k : ℕ} (h : Band C k) (lt : C < (k:ℤ)*(k+1:ℤ))
    (xs : List ℕ) :
    (k:ℤ)*energy C xs = ((k:ℤ)^2+C)*xs.sum ↔ ∀ l ∈ xs, l = k := by
  rw [(ground h xs).2]
  simp [Allowed,ne_of_lt lt]

theorem tie (k : ℕ) (p : 0 < k) (xs : List ℕ) :
    (k:ℤ)*energy ((k:ℤ)*(k+1:ℤ)) xs =
      ((k:ℤ)^2+(k:ℤ)*(k+1:ℤ))*xs.sum ↔ ∀ l ∈ xs, l = k ∨ l = k+1 := by
  have b : Band ((k:ℤ)*(k+1:ℤ)) k := by
    exact ⟨p, mul_lt_mul_of_pos_left (by omega) (by omega),le_rfl⟩
  rw [(ground b xs).2]
  simp [Allowed]

def encode (k : ℕ) : List Bool → List ℕ
  | [] => []
  | false::bs => k::(k+1)::encode k bs
  | true::bs => (k+1)::k::encode k bs

def decode (k : ℕ) : List ℕ → List Bool
  | i::_::xs => decide (i ≠ k) :: decode k xs
  | _ => []

theorem reversible (k : ℕ) (bs : List Bool) : decode k (encode k bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [encode,decode,ih]

theorem size (k : ℕ) (bs : List Bool) :
    (encode k bs).sum = (2*k+1)*bs.length ∧
    ∀ l ∈ encode k bs, l = k ∨ l = k+1 := by
  induction bs with
  | nil => simp [encode]
  | cons b bs ih =>
    obtain ⟨s,u⟩ := ih
    cases b <;> simp only [encode,List.sum_cons,s,List.length_cons,mul_add,mul_one,
      List.forall_mem_cons] <;> exact ⟨by omega,by simp [u]; exact u⟩

theorem optimal (k : ℕ) (p : 0 < k) (bs : List Bool) (xs : List ℕ)
    (same : xs.sum = (2*k+1)*bs.length) :
    energy ((k:ℤ)*(k+1:ℤ)) (encode k bs) ≤ energy ((k:ℤ)*(k+1:ℤ)) xs := by
  have b : Band ((k:ℤ)*(k+1:ℤ)) k :=
    ⟨p,mul_lt_mul_of_pos_left (by omega) (by omega),le_rfl⟩
  have z := (tie k p _).mpr (size k bs).2
  rw [(size k bs).1,← same] at z
  exact le_of_mul_le_mul_left (z.trans_le (ground b xs).1) (by omega : (0:ℤ) < k)

theorem shift (C : ℤ) (l r : ℕ) :
    energy C [l+1,r] - energy C [l,r+1] = 2*((l:ℤ)-r) := by
  simp [energy,localSum]; ring
end DeepThought.BeatSelection
