import Rate
namespace DeepThought.Partition
open DeepThought.Trio DeepThought.SlipSchedule DeepThought.Rate
noncomputable section

/-- A nonempty group with its actually used alphabet. -/
structure Group where
  n : ℕ
  pos : 0 < n
  m : ℕ
  send : (Fin n → ℝ) → Fin m
  onto : Function.Surjective send
  read : Fin n → ℝ → Fin m → Bool
  correct : localRead (1/10) send read

theorem overhead (G : Group) : 6 * 5^G.n ≤ 5 * (G.m * 2^G.n) := by
  have aux (k : ℕ) : 6 * 5^(k+1) ≤ 5 * (lower (k+1) * 2^(k+1)) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have step : lower (k+1) * 5 ≤ lower (k+1+1) * 2 := by
        have H (j : ℕ) : lower j * 5 ≤ lower (j+1)*2 := by rw [lower]; omega
        exact H _
      calc
        _ = 6 * 5^(k+1) * 5 := by ring
        _ ≤ 5 * (lower (k+1) * 2^(k+1)) * 5 := Nat.mul_le_mul_right _ ih
        _ = (lower (k+1)*5)*(5*2^(k+1)) := by ring
        _ ≤ (lower (k+1+1)*2)*(5*2^(k+1)) := Nat.mul_le_mul_right _ step
        _ = _ := by ring
  have h := aux (G.n-1)
  rw [Nat.sub_add_cancel G.pos] at h
  have v := fixedTenth G.n G.send G.read G.correct
  rw [Fintype.card_fin] at v
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v))

variable {g : ℕ}
def population (G : Fin g → Group) := ∑ i, (G i).n
def labels (G : Fin g → Group) := ∏ i, (G i).m

theorem independent (G : Fin g → Group) :
    6^g * 5^(population G) ≤ 5^g * (labels G * 2^(population G)) := by
  have h := Finset.prod_le_prod (s := Finset.univ) (fun i _ => overhead (G i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Finset.prod_pow_eq_pow_sum] at h
  exact h

theorem allTuples (G : Fin g → Group) :
    Function.Surjective (fun v : (i : Fin g) → Fin (G i).n → ℝ =>
      fun i => (G i).send (v i)) := by
  intro c
  choose v hv using fun i => (G i).onto (c i)
  exact ⟨v,funext hv⟩

theorem four (g k : ℕ) (h : 4*k ≤ g) : 2^k * 5^g ≤ 6^g := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem comparison (G : Fin g → Group) (k : ℕ) (hk : 4*k ≤ g) :
    2^k * 5^(population G) ≤ labels G * 2^(population G) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^g by positivity)
  rw [← mul_assoc, mul_comm (5^g)]
  exact (Nat.mul_le_mul_right _ (four g k hk)).trans (independent G)

def Joint (n m : ℕ) := ∃ enc : (Fin n → ℝ) → Fin m,
    ∃ dec : Fin n → ℝ → Fin m → Bool, localRead (1/10) enc dec

theorem jointUpper (n : ℕ) (hn : 0 < n) :
    ∃ m, Joint n m ∧ m * 2^n ≤ 6*n*5^n := by
  let d := 5^n / 2^n + 1
  have lo : 5^n ≤ d * 2^n := by
    have h := Nat.mod_add_div (5^n) (2^n)
    have l := Nat.mod_lt (5^n) (show 0 < 2^n by positivity)
    unfold d
    rw [add_mul,one_mul,mul_comm]
    omega
  refine ⟨d*(3*n),rate n d hn lo,?_⟩
  have hi : d * 2^n ≤ 5^n + 5^n := by
    unfold d
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = d * 2^n * (3*n) := by ring
    _ ≤ (5^n + 5^n) * (3*n) := Nat.mul_le_mul_right _ hi
    _ = _ := by ring

theorem gap (G : Fin g → Group) (hn : 0 < population G)
    (k t : ℕ) (hk : 4*k ≤ g) (big : 2^t * (6*population G) < 2^k) :
    ∃ m, Joint (population G) m ∧ 2^t * m < labels G := by
  obtain ⟨m,J,U⟩ := jointUpper _ hn
  refine ⟨m,J,?_⟩
  apply Nat.lt_of_mul_lt_mul_right
  calc
    2^t * m * 2^(population G) = 2^t * (m * 2^(population G)) := by ring
    _ ≤ 2^t * (6*population G*5^(population G)) := Nat.mul_le_mul_left _ U
    _ = 2^t * (6*population G) * 5^(population G) := by ring
    _ < 2^k * 5^(population G) := Nat.mul_lt_mul_of_pos_right big (by positivity)
    _ ≤ _ := comparison G k hk

theorem logarithmic (G : Fin g → Group) (hn : 0 < population G)
    (b t : ℕ) (size : population G ≤ 2^b) (many : 4*(b+3+t) ≤ g) :
    ∃ m, Joint (population G) m ∧ 2^t * m < labels G := by
  apply gap G hn (b+3+t) t many
  rw [pow_add,pow_add,mul_comm _ (2^t)]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  have h : 0 < 2^b := by positivity
  norm_num
  omega

theorem square (k : ℕ) (h : 14 ≤ k) : 64*k*k < 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- A sufficient population threshold, without a claim of sharpness. -/
theorem fixedCap (G : Fin g → Group) (K : ℕ) (cap : ∀ i, (G i).n ≤ K)
    (large : max 56 (4*K) * K < population G) :
    ∃ m, Joint (population G) m ∧ 2*m < labels G := by
  have sz : population G ≤ g*K := by
    unfold population
    calc
      _ ≤ ∑ _ : Fin g, K := Finset.sum_le_sum (fun i _ => cap i)
      _ = _ := by simp
  have bound : max 56 (4*K) < g :=
    Nat.lt_of_mul_lt_mul_right (large.trans_le sz)
  let k := g/4
  have a : 14 ≤ k := by unfold k; omega
  have c : K ≤ k := by unfold k; omega
  have b : g ≤ 5*k := by unfold k; omega
  have hs : population G ≤ 5*k*k := sz.trans (Nat.mul_le_mul b c)
  have heavy : 2^1 * (6*population G) < 2^k := by
    have sq := square k a
    nlinarith
  exact gap G (by omega) k 1 (by unfold k; omega) heavy

/-- Any lossless packing of the tuple into B+1 bits can be beaten with B bits. -/
theorem saveBit (G : Fin g → Group) (K B : ℕ) (cap : ∀ i, (G i).n ≤ K)
    (large : max 56 (4*K) * K < population G)
    (pack : ((i : Fin g) → Fin (G i).m) → Fin (2^(B+1))) (inj : Function.Injective pack) :
    ∃ m, Joint (population G) m ∧ m ≤ 2^B := by
  obtain ⟨m,J,h⟩ := fixedCap G K cap large
  have room := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_pi,Fintype.card_fin,pow_succ] at room
  unfold labels at h
  exact ⟨m,J,by omega⟩

set_option exponentiation.threshold 1500 in
theorem thousand (G : Fin g → Group) (hn : population G = 1024) (hg : 47 ≤ g) :
    (∃ m, Joint 1024 m ∧ m ≤ 2^1366) ∧ 2^1366 < labels G := by
  constructor
  · let d := 5^1024 / 2^1024 + 1
    exact ⟨d*(3*1024), rate 1024 d (by decide) (by decide +revert),by decide +revert⟩
  · have h := independent G
    rw [hn] at h
    by_contra! bad
    have small := h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^1024) bad))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [pow_add,pow_add,mul_right_comm,mul_right_comm (5^47)] at small
    have strict : (5:ℕ)^47 * (2^1366 * 2^1024) < 6^47 * 5^1024 := by decide
    exact (Nat.mul_lt_mul_of_lt_of_le strict (Nat.pow_le_pow_left (by decide : 5 ≤ 6) j)
      (by positivity)).not_ge small

end
end DeepThought.Partition
