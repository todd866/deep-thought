import RingCriterion
namespace DeepThought.RingRate
open DeepThought.RingRelax DeepThought.RingCriterion
noncomputable section

def tracks (x : Profile) (B c : ℝ) := ∀ t i, |err x t i - t*c| ≤ B

/-- A bound for every starting site survives a time translation. -/
theorem translate (x : Profile) (t : ℕ) (L U : ℝ)
    (h : ∀ i, L ≤ err x t i ∧ err x t i ≤ U) (s i : ℕ) :
    L ≤ err x (t+s) i - err x s i ∧ err x (t+s) i - err x s i ≤ U := by
  induction s generalizing i with
  | zero => simpa [zeroErr] using h i
  | succ s ih =>
    rw [Nat.add_succ,recurrence,recurrence x s]
    unfold step
    constructor <;> linarith [ih i,ih (i+1)]

theorem repeatBlock (x : Profile) (t : ℕ) (L U : ℝ)
    (h : ∀ i, L ≤ err x t i ∧ err x t i ≤ U) (n i : ℕ) :
    n*L ≤ err x (n*t) i ∧ err x (n*t) i ≤ n*U := by
  induction n with
  | zero => simp [zeroErr]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*t) t,Nat.cast_succ]
    constructor <;> linarith [translate x t L U h (n*t) i]

def spread (x : Profile) (B : ℝ) := ∀ t a b, |err x t a - err x t b| ≤ B

theorem band (x : Profile) (B : ℝ) (h : spread x B) (t a i : ℕ) :
    err x t a - B ≤ err x t i ∧ err x t i ≤ err x t a + B := by
  constructor <;> linarith [abs_le.mp (h t a i)]

theorem compatible (x : Profile) (B : ℝ) (h : spread x B) (t s a b : ℕ)
    (ht : 0 < t) (hs : 0 < s) :
    (err x t a - B) / t ≤ (err x s b + B) / s := by
  have l := (repeatBlock x t _ _ (band x B h t a) s 0).1
  have u := (repeatBlock x s _ _ (band x B h s b) t 0).2
  rw [Nat.mul_comm] at l
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def lowerRates (x : Profile) (B : ℝ) : Set ℝ :=
  {r | ∃ t a : ℕ, 0 < t ∧ r = (err x t a - B) / t}

theorem shared (x : Profile) (B : ℝ) (h : spread x B) :
    tracks x B (sSup (lowerRates x B)) := by
  have nonempty : (lowerRates x B).Nonempty := ⟨_,1,0,by decide,rfl⟩
  have upper (s b : ℕ) (hs : 0 < s) : (err x s b + B) / s ∈ upperBounds (lowerRates x B) := by
    rintro _ ⟨t,a,ht,rfl⟩
    exact compatible x B h t s a b ht hs
  intro t i
  by_cases ht : 0 < t
  · have lo := le_csSup (show BddAbove (lowerRates x B) from ⟨_,upper 1 0 (by decide)⟩)
      (show (err x t i - B) / t ∈ lowerRates x B from ⟨t,i,ht,rfl⟩)
    have hi := csSup_le nonempty (upper t i ht)
    rw [div_le_iff₀ (by positivity)] at lo
    rw [le_div_iff₀ (by positivity)] at hi
    rw [abs_le]
    constructor <;> linarith
  · have z : t = 0 := by omega
    simpa [z,zeroErr] using h 0 0 0

theorem unique (x : Profile) (B D c d : ℝ) (h : tracks x B c) (g : tracks x D d) :
    c = d := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((B+D)/|c-d|)
  have big := (div_lt_iff₀ pos).mp hn
  have q : |(n:ℝ)*(c-d)| ≤ B+D := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h n 0),abs_le.mp (g n 0)]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at q
  linarith

theorem spatial (x : Profile) (B c : ℝ) (h : tracks x B c) (a m : ℕ) :
    |block x a m - m*c| ≤ B := by
  let y : Profile := fun i => x (a+i) + (-c)
  have tr (t i : ℕ) : err (fun j => x (a+j)) t i = err x t (a+i) := by
    induction t generalizing i with
    | zero => simp [zeroErr]
    | succ t ih =>
      rw [recurrence,recurrence x]
      simp only [step,ih,Nat.add_assoc]
  have ok (t i : ℕ) : |err y t i| ≤ B := by
    unfold y
    rw [common,tr,mul_neg,← sub_eq_add_neg]
    exact h t (a+i)
  have eq (i : ℕ) : step y i = step x (a+i) - c := by
    simp only [step,y,Nat.add_assoc]
    ring
  have u := necessary y B ok m
  simpa only [total,eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,block] using u

theorem interval (x : Profile) (B c : ℝ) (h : tracks x B c) (s t i : ℕ) :
    |err x (s+t) i - err x s i - t*c| ≤ B := by
  have b (j : ℕ) : (t:ℝ)*c - B ≤ err x t j ∧ err x t j ≤ (t:ℝ)*c + B := by
    constructor <;> linarith [abs_le.mp (h t j)]
  have q := translate x t _ _ b s i
  rw [Nat.add_comm t s] at q
  rw [abs_le]
  constructor <;> linarith

theorem estimate (x : Profile) (B c : ℝ) (h : tracks x B c) (s t i a m : ℕ)
    (ht : 0 < t) (hm : 0 < m) :
    |(err x (s+t) i - err x s i) / t - block x a m / m| ≤ B/t + B/m := by
  have div (v : ℝ) (n : ℕ) (hn : 0 < n) (hv : |v - n*c| ≤ B) :
      |v/n - c| ≤ B/n := by
    have p : (0:ℝ) < n := by positivity
    rw [div_sub' p.ne',abs_div,abs_of_pos p]
    apply div_le_div_of_nonneg_right _ p.le
    exact hv
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (div _ t ht (interval x B c h s t i)),
    abs_le.mp (div _ m hm (spatial x B c h a m))]

theorem forwardIff (x : Profile) (B c : ℝ) (h : tracks x B c) :
    0 < c ↔ ∃ n : ℕ, ∀ t ≥ n, ∀ s i, err x s i + 1 ≤ err x (s+t) i := by
  constructor
  · intro pos
    obtain ⟨n,hn⟩ := exists_nat_gt ((B+1)/c)
    refine ⟨n,fun t ht s i => ?_⟩
    have u : (B+1)/c < (t:ℝ) := hn.trans_le (by exact_mod_cast ht)
    linarith [(div_lt_iff₀ pos).mp u,abs_le.mp (interval x B c h s t i)]
  · rintro ⟨n,hn⟩
    by_contra! hc
    have grow (m : ℕ) : (m:ℝ) ≤ err x (m*n) 0 := by
      induction m with
      | zero => simp [zeroErr]
      | succ m ih =>
        rw [Nat.succ_mul,Nat.cast_succ]
        linarith [hn n le_rfl (m*n) 0]
    obtain ⟨m,hm⟩ := exists_nat_gt B
    have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m*n) : (0:ℝ) ≤ ↑(m*n)) hc
    linarith [grow m,abs_le.mp (h (m*n) 0)]

end
end DeepThought.RingRate
