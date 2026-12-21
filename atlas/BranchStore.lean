import Mathlib
namespace DeepThought.BranchStore
noncomputable section

def mass (b : ℝ) (L : ℕ) := ∑ i ∈ Finset.range L, b^i
def step (b : ℝ) (L : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (f i + b*f (if i+1 < L then i+2 else i+1))/(b+1)

def memory (b : ℝ) (L : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 0 else 1
  | n+1 => step b L (memory b L n)

def profile (b : ℝ) (i : ℕ) := 1 - 1/b^i
def factor (b : ℝ) (L : ℕ) := 1 - 1/((b+1)*mass b L)

variable {b : ℝ} {L : ℕ}

theorem mass_one (hb : 1 < b) (hL : 0 < L) : 1 ≤ mass b L := by
  have h : 0 ≤ b := by linarith
  simpa [mass] using Finset.single_le_sum (f := fun i => b^i)
    (fun i _ => pow_nonneg h i) (Finset.mem_range.mpr hL)

theorem unit_factor (hb : 1 < b) (hL : 0 < L) :
    0 ≤ factor b L ∧ factor b L ≤ 1 := by
  have m := mass_one hb hL
  have h : 1 ≤ (b+1)*mass b L := by nlinarith
  unfold factor
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  · exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

theorem root (b : ℝ) (L n : ℕ) : memory b L n 0 = 0 := by
  cases n <;> simp [memory, step]

theorem compare_step (hb : 1 < b) {f h : ℕ → ℝ} (u : ∀ i ≤ L, f i ≤ h i) :
    ∀ i ≤ L, step b L f i ≤ step b L h i := by
  intro i hi
  cases i with
  | zero => simp [step]
  | succ i =>
    simp only [step]
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply add_le_add (u i (by omega))
    exact mul_le_mul_of_nonneg_left (u _ (by split <;> omega)) (by linarith)

theorem decreasing (hb : 1 < b) (n : ℕ) :
    ∀ i ≤ L, memory b L (n+1) i ≤ memory b L n i := by
  induction n with
  | zero =>
    intro i hi
    cases i with
    | zero => simp [root]
    | succ i =>
      simp only [memory, step, Nat.succ_ne_zero, ↓reduceIte]
      rw [div_le_iff₀ (by linarith)]
      split_ifs <;> linarith
  | succ n ih => exact compare_step hb ih

theorem profile_step (hb : 1 < b) (hL : 0 < L) (i : ℕ) (hi : i ≤ L) :
    factor b L * profile b i ≤ step b L (profile b) i := by
  have hp : 0 < b := by linarith
  cases i with
  | zero => simp [step, profile]
  | succ i =>
    rw [step]
    split
    · have a : (profile b i + b*profile b (i+2))/(b+1) = profile b (i+1) := by
        simp only [profile, pow_succ]
        field_simp
        ring
      rw [a]
      apply mul_le_of_le_one_left _ (unit_factor hb hL).2
      exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb.le) |>.trans_eq (by simp))
    · have h : L = i+1 := by omega
      subst L
      have m : 0 < mass b (i+1) := lt_of_lt_of_le zero_lt_one (mass_one hb hL)
      have e : mass b (i+1)*(b-1) = b^(i+1)-1 := geom_sum_mul b (i+1)
      rw [pow_succ] at e
      apply le_of_eq
      simp only [factor, profile, pow_succ]
      field_simp
      linear_combination e

theorem lower (hb : 1 < b) (hL : 0 < L) (n : ℕ) :
    ∀ i ≤ L, factor b L ^ n * profile b i ≤ memory b L n i := by
  have hp : 0 < b := by linarith
  induction n with
  | zero =>
    intro i _
    simp only [memory, pow_zero, one_mul, profile]
    split
    · subst i; simp
    · exact sub_le_self _ (by positivity)
  | succ n ih =>
    intro i hi
    rw [pow_succ, mul_assoc, memory]
    apply le_trans (mul_le_mul_of_nonneg_left (profile_step hb hL i hi)
      (pow_nonneg (unit_factor hb hL).1 n))
    refine le_trans ?_ (compare_step hb ih i hi)
    cases i <;> simp only [step] <;> exact le_of_eq (by ring)

theorem positive (hb : 1 < b) (hL : 0 < L) (n i : ℕ) (hi : i ≤ L) :
    0 ≤ memory b L n i := by
  have u : 0 ≤ profile b i := sub_nonneg.mpr
    ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb.le)).trans_eq (by simp))
  exact (mul_nonneg (pow_nonneg (unit_factor hb hL).1 n) u).trans (lower hb hL n i hi)

def reserve (b : ℝ) (L n : ℕ) :=
  ∑ i ∈ Finset.range L, b^i*memory b L n (i+1)

theorem flux (hb : 1 < b) (hL : 0 < L) (n : ℕ) :
    (b+1)*(reserve b L n - reserve b L (n+1)) = memory b L n 1 := by
  let f := memory b L n
  let J := fun i : ℕ => b^i*(f i - f (if i < L then i+1 else i))
  unfold reserve
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have a : ∀ i ∈ Finset.range L, (b+1)*(b^i*f (i+1) - b^i*memory b L (n+1) (i+1)) =
      J (i+1) - J i := by
    intro i hi
    have h := Finset.mem_range.mp hi
    simp only [J, h, ↓reduceIte, pow_succ]
    rw [memory, step]
    change (b+1)*(b^i*f (i+1) - b^i*((f i+b*f (if i+1<L then i+2 else i+1))/(b+1))) = _
    have p : 0 < b+1 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl a, Finset.sum_range_sub]
  simp [J, f, hL, root]

theorem account (hb : 1 < b) (hL : 0 < L) (n : ℕ) :
    (∑ k ∈ Finset.range n, memory b L k 1) =
      (b+1)*(mass b L - reserve b L n) := by
  have a : reserve b L 0 = mass b L := by simp [reserve, memory, mass]
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linarith only [flux hb hL n]

theorem upper (hb : 1 < b) (hL : 0 < L) (n : ℕ) :
    ((n : ℝ)+1)*memory b L n 1 ≤ (b+1)*mass b L := by
  have h : Antitone (fun k => memory b L k 1) :=
    antitone_nat_of_succ_le (fun k => decreasing hb k 1 hL)
  have a : ((n : ℝ)+1)*memory b L n 1 ≤ ∑ k ∈ Finset.range (n+1), memory b L k 1 := by
    simpa using Finset.sum_le_sum (s := Finset.range (n+1))
      (fun k hk => h (show k ≤ n from Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  rw [account hb hL] at a
  have hp : 0 ≤ b := by linarith
  have u : 0 ≤ reserve b L (n+1) := Finset.sum_nonneg fun i hi =>
    mul_nonneg (pow_nonneg hp _) (positive hb hL _ _ (Finset.mem_range.mp hi))
  exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ u) (by linarith))

theorem quarter (hb : 2 ≤ b) (hL : 0 < L) (n : ℕ)
    (time : 2*(n : ℝ) ≤ (b+1)*mass b L) : 1/4 ≤ memory b L n 1 := by
  have h : 1 < b := by linarith
  have hm := mass_one h hL
  let D := (b+1)*mass b L
  have hd : 0 < D := by unfold D; nlinarith
  have a : -2 ≤ -(1/D) := by
    have e := (unit_factor h hL).1
    change 0 ≤ 1 - 1/D at e
    linarith
  have u : 1/2 ≤ factor b L ^ n := by
    change 1/2 ≤ (1 - 1/D)^n
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow a n)
    have e : (n : ℝ)/D ≤ 1/2 := (div_le_iff₀ hd).mpr (by unfold D; linarith)
    rw [mul_neg, ← div_eq_mul_one_div]
    linarith
  have v : 1/2 ≤ profile b 1 := by
    rw [profile, pow_one]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hb]
  exact (show (1:ℝ)/4 ≤ factor b L ^ n * profile b 1 by nlinarith).trans (lower h hL n 1 hL)

/-- A signed reading of zero at the centre corresponds to guessing there. -/
theorem cascade (p m : ℝ) :
    p*((1+m)/2) + (1-p)*((1-m)/2) = (1+(2*p-1)*m)/2 := by ring

section Network
variable {S : Type*} [Fintype S] [DecidableEq S]

def survive (K : S → S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => ∑ j, K i j * survive K n j

variable {K : S → S → ℝ} {r : S} {p : ℝ}

omit [DecidableEq S] in
theorem nonnegative (hk : ∀ i j, 0 ≤ K i j) (n : ℕ) (i : S) : 0 ≤ survive K n i := by
  induction n generalizing i with
  | zero => simp [survive]
  | succ n ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (ih j)

theorem network_decay (hk : ∀ i j, 0 ≤ K i j) (hp : 0 ≤ p)
    (rows : ∀ i, ∑ j, K i j = 1 - if i = r then p else 0) (n : ℕ) (i : S) :
    survive K (n+1) i ≤ survive K n i := by
  induction n generalizing i with
  | zero =>
    simp only [survive, mul_one, rows]
    split <;> linarith
  | succ n ih =>
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hk i j)

theorem weighted_flux (μ : S → ℝ) (db : ∀ i j, μ i*K i j = μ j*K j i)
    (rows : ∀ i, ∑ j, K i j = 1 - if i = r then p else 0) (n : ℕ) :
    (∑ i, μ i*survive K (n+1) i) = (∑ i, μ i*survive K n i) - μ r*p*survive K n r := by
  have col (j : S) : (∑ i, μ i*K i j) = μ j*(1 - if j = r then p else 0) := by
    rw [← rows j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => db i j
  simp only [survive, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, col, mul_sub, mul_one, sub_mul, Finset.sum_sub_distrib]
  simp [mul_ite, ite_mul]

theorem weighted_upper (hk : ∀ i j, 0 ≤ K i j) (hp : 0 ≤ p)
    (μ : S → ℝ) (hm : ∀ i, 0 ≤ μ i) (db : ∀ i j, μ i*K i j = μ j*K j i)
    (rows : ∀ i, ∑ j, K i j = 1 - if i = r then p else 0) (n : ℕ) :
    ((n : ℝ)+1)*(μ r*p)*survive K n r ≤ ∑ i, μ i := by
  have h : Antitone (fun k => survive K k r) :=
    antitone_nat_of_succ_le (fun k => network_decay hk hp rows k r)
  let A := fun k => ∑ i, μ i * survive K k i
  have d := Finset.sum_le_sum (s := Finset.range (n+1)) (f := fun _ => μ r*p*survive K n r)
    (g := fun k => -(A (k+1)-A k)) (by
      intro k hk'
      unfold A
      rw [weighted_flux μ db rows]
      linarith only [mul_le_mul_of_nonneg_left (h (show k ≤ n from
        Nat.le_of_lt_succ (Finset.mem_range.mp hk'))) (mul_nonneg (hm r) hp)])
  rw [Finset.sum_neg_distrib, Finset.sum_range_sub, neg_sub] at d
  have v : 0 ≤ A (n+1) := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (nonnegative hk _ i)
  have e : A 0 = ∑ i, μ i := by simp [A, survive]
  rw [e] at d
  simpa [mul_assoc] using d.trans (sub_le_self _ v)

theorem network_upper (hk : ∀ i j, 0 ≤ K i j) (hp : 0 ≤ p)
    (symm : ∀ i j, K i j = K j i)
    (rows : ∀ i, ∑ j, K i j = 1 - if i = r then p else 0) (n : ℕ) :
    ((n : ℝ)+1)*p*survive K n r ≤ Fintype.card S := by
  simpa using weighted_upper hk hp (fun _ => 1) (fun _ => zero_le_one)
    (by simpa using symm) rows n

/-- Full signed observable. The centre can send the walker back into either copy. -/
def signAt (K : S → S → ℝ) (r : S) (p q : ℝ) : ℕ → Option (Bool × S) → ℝ
  | 0, none => 0
  | 0, some (side, _) => if side then 1 else -1
  | n+1, none => (1-2*q)*signAt K r p q n none +
      q*(signAt K r p q n (some (true,r)) + signAt K r p q n (some (false,r)))
  | n+1, some (side,i) => (if i = r then p else 0)*signAt K r p q n none +
      ∑ j, K i j * signAt K r p q n (some (side,j))

theorem recross (K : S → S → ℝ) (r : S) (p q : ℝ) (n : ℕ) :
    signAt K r p q n none = 0 ∧
    (∀ i, signAt K r p q n (some (true,i)) = survive K n i) ∧
    (∀ i, signAt K r p q n (some (false,i)) = -survive K n i) := by
  induction n with
  | zero => simp [signAt, survive]
  | succ n ih =>
    rcases ih with ⟨a,b,c⟩
    simp [signAt, survive, a, b, c, Finset.sum_neg_distrib]

end Network
end
end DeepThought.BranchStore
