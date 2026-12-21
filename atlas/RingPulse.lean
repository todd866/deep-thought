import RingRate
namespace DeepThought.RingPulse
open DeepThought.RingRelax DeepThought.RingCriterion DeepThought.RingRate
noncomputable section

structure Meter where
  carry : ℝ
  count : ℕ

/-- Only the local carry and a fresh sample enter the decision. -/
def feed (s : Meter) (v : ℝ) : Meter :=
  if 1 ≤ s.carry + v then ⟨s.carry + v - 1,s.count+1⟩
  else ⟨s.carry + v,s.count⟩

def meter (x : Profile) (i : ℕ) : ℕ → Meter
  | 0 => ⟨0,0⟩
  | t+1 => feed (meter x i t) (flow x (t+1) i)

def ticks (x : Profile) (i t : ℕ) : ℝ := (meter x i t).count

theorem ledger (x : Profile) (i t : ℕ) :
    (meter x i t).carry + ticks x i t = err x t i := by
  unfold ticks
  induction t with
  | zero => simp [meter,zeroErr]
  | succ t ih =>
    rw [meter,feed,addErr]
    split <;> simp only [Nat.cast_add,Nat.cast_one] <;> linarith

theorem decision (x : Profile) (i t : ℕ) :
    (ticks x i (t+1) = ticks x i t + 1 ∧ ticks x i (t+1) ≤ err x (t+1) i) ∨
    (ticks x i (t+1) = ticks x i t ∧ err x (t+1) i < ticks x i (t+1) + 1) := by
  have a := ledger x i t
  unfold ticks at *
  rw [meter,feed,addErr]
  split
  · left; exact ⟨Nat.cast_succ _,by simp only [Nat.cast_succ]; linarith⟩
  · right; exact ⟨rfl,by linarith⟩

theorem capacity (x : Profile) (i t : ℕ) : 0 ≤ ticks x i t ∧ ticks x i t ≤ t := by
  induction t with
  | zero => simp [ticks,meter]
  | succ t ih =>
    rw [Nat.cast_succ]
    rcases decision x i t with h|h <;> constructor <;> linarith

def clip (c : ℝ) := max 0 (min 1 c)

theorem record (x : Profile) (B c : ℝ) (h : tracks x B c) (i t : ℕ) :
    (t:ℝ)*clip c - B - 1 < ticks x i t ∧ ticks x i t ≤ (t:ℝ)*clip c + B := by
  have bp : 0 ≤ B := (abs_nonneg _).trans (h 0 0)
  have lo : 0 ≤ clip c := le_max_left _ _
  have hi : clip c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  induction t with
  | zero => simp only [ticks,meter,Nat.cast_zero,zero_mul,zero_add]; exact ⟨by linarith,bp⟩
  | succ t ih =>
    have p := abs_le.mp (h (t+1) i)
    have q := capacity x i (t+1)
    rcases decision x i t with a|a
    · constructor
      · rw [a.1,Nat.cast_succ,add_mul,one_mul]; linarith only [ih.1,hi]
      · by_cases u : c ≤ 1
        · have v : c ≤ clip c := le_trans (le_min u le_rfl) (le_max_right _ _)
          linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (t+1) : (0:ℝ) ≤ ↑(t+1))]
        · rw [show clip c = 1 by simp [clip,min_eq_left (le_of_not_ge u)]]
          linarith
    · constructor
      · by_cases u : 0 ≤ c
        · have v : clip c ≤ c := max_le u (min_le_right _ _)
          linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (t+1) : (0:ℝ) ≤ ↑(t+1))]
        · rw [show clip c = 0 by exact max_eq_left ((min_le_right 1 c).trans (le_of_not_ge u))]
          linarith
      · rw [a.1,Nat.cast_succ,add_mul,one_mul]; linarith only [ih.2,lo]

theorem skew (x : Profile) (B : ℝ) (h : spread x B) (a b t : ℕ) :
    ticks x a t - ticks x b t < B + 1 := by
  induction t with
  | zero =>
    have bp := (abs_nonneg _).trans (h 0 0 0)
    simp [ticks,meter]; linarith
  | succ t ih =>
    have d := abs_le.mp (h (t+1) a b)
    rcases decision x a t with u|u <;> rcases decision x b t with v|v <;> linarith

theorem storage (x : Profile) (B c : ℝ) (h : tracks x B c) (i : ℕ) :
    (∃ D : ℝ, ∀ t, |(meter x i t).carry| ≤ D) ↔ 0 ≤ c ∧ c ≤ 1 := by
  constructor
  · rintro ⟨D,g⟩
    have bound (t : ℕ) : |(t:ℝ)*(c-clip c)| ≤ 2*B+D+1 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (g t),ledger x i t,record x B c h i t,abs_le.mp (h t i)]
    have eq : c = clip c := by
      by_contra ne
      obtain ⟨n,hn⟩ := exists_nat_gt ((2*B+D+1)/|c-clip c|)
      have p := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hn
      have q := bound n
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at q
      linarith
    rw [eq]
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · rintro ⟨lo,hi⟩
    refine ⟨2*B+1,fun t => ?_⟩
    have r := record x B c h i t
    rw [show clip c = c by simp [clip,min_eq_right hi,max_eq_right lo]] at r
    rw [abs_le]
    constructor <;> linarith [ledger x i t,abs_le.mp (h t i)]

theorem live (x : Profile) (B c : ℝ) (h : tracks x B c) :
    0 < c ↔ ∃ n : ℕ, ∀ s i, ticks x i s < ticks x i (s+n) := by
  constructor
  · intro hc
    have p : 0 < clip c := lt_max_of_lt_right (lt_min zero_lt_one hc)
    obtain ⟨n,hn⟩ := exists_nat_gt ((2*B+1)/clip c)
    refine ⟨n,fun s i => ?_⟩
    have q := (record x B c h i (s+n)).1
    rw [Nat.cast_add] at q
    linarith [(div_lt_iff₀ p).mp hn,(record x B c h i s).2]
  · rintro ⟨n,hn⟩
    by_contra! hc
    have z : clip c = 0 := max_eq_left ((min_le_right _ _).trans hc)
    obtain ⟨m,hm⟩ := exists_nat_gt B
    have grow (j : ℕ) : j ≤ (meter x 0 (j*n)).count := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        rw [Nat.succ_mul]
        have p := hn (j*n) 0
        unfold ticks at p
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (by exact_mod_cast p))
    have r := (record x B c h 0 (m*n)).2
    rw [z,mul_zero,zero_add] at r
    exact (not_le.mpr hm) ((Nat.cast_le.mpr (grow m)).trans r)

theorem aligned (x : Profile) (B : ℝ) (h : spread x B) (small : B < 1) (a b t : ℕ) :
    (meter x a t).count ≤ (meter x b t).count + 1 := by
  have p : ticks x a t < ticks x b t + 2 := by linarith [skew x B h a b t]
  unfold ticks at p
  have q : (meter x a t).count < (meter x b t).count + 2 := by exact_mod_cast p
  omega

def emitted (s : Meter) (v : ℝ) : Bool := decide (1 ≤ s.carry + v)

def previous (s : Meter) (v : ℝ) (bit : Bool) : Meter :=
  if bit then ⟨s.carry + 1 - v,s.count - 1⟩ else ⟨s.carry - v,s.count⟩

theorem recover (s : Meter) (v : ℝ) :
    previous (feed s v) v (emitted s v) = s := by
  rcases s with ⟨q,n⟩
  by_cases h : 1 ≤ q + v <;> simp [previous,emitted,feed,h]

/-- Two reachable meter states for signed input streams, with a common final sample. -/
theorem loss :
    let blank : Meter := ⟨0,0⟩
    let a := feed (feed blank 1) (-1)
    let b := feed (feed blank 0) 0
    a ≠ b ∧ feed a 1 = feed b 1 ∧ emitted a 1 ≠ emitted b 1 := by
  norm_num [feed,emitted,Meter.mk.injEq]

theorem chainLoss :
    ∃ x y : Profile, flow x 3 0 = flow y 3 0 ∧
      meter x 0 2 ≠ meter y 0 2 ∧ meter x 0 3 = meter y 0 3 ∧
      emitted (meter x 0 2) (flow x 3 0) ≠ emitted (meter y 0 2) (flow y 3 0) := by
  refine ⟨(fun i => if i = 1 then 2 else if i = 2 then -8 else if i = 3 then 26 else 0),
    (fun i => if i = 3 then 8 else 0), ?_⟩
  norm_num [meter,flow,step,feed,emitted,Meter.mk.injEq]

end
end DeepThought.RingPulse
