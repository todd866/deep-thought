import QuarterExact
import QuarterDesign
namespace DeepThought.QuarterTiming
open DeepThought.QuarterCircle DeepThought.QuarterExact DeepThought.QuarterSchedule DeepThought.QuarterPair
open DeepThought.QuarterDesign DeepThought.QuarterSample DeepThought.QuarterLoop Real
noncomputable section

def timed (τ : ℕ → unitInterval) (n : ℕ) :=
  τ 0 = 0 ∧ τ (n+1) = 1 ∧ ∀ i < n+1, τ i < τ (i+1)

def total (r V : ℝ) := V / √(2*r^2) / π

theorem totalTime {τ : ℕ → unitInterval} {n : ℕ} (r V : ℝ) (h : timed τ n) :
    duration (lengths r V τ (n+1)) n = total r V := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), total r V * ((τ (i+1):ℝ) - τ i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [lengths,ite_eq_left (Finset.mem_range.mp hi)]
      unfold gap total
      ring
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub (fun j => (τ j:ℝ))]; simp [h.1,h.2.1]

theorem place (n : ℕ) (W : ℕ → ℝ) (pos : ∀ i, 0 < W i) :
    ∃ τ, timed τ n ∧ ∀ i < n+1, (τ (i+1):ℝ) - τ i = W i / duration W n := by
  let f (i : ℕ) := travelSum W i / duration W n
  have hp : 0 < duration W n := Finset.sum_pos (fun i _ => pos i)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have h0 : f 0 = 0 := by simp [f,travelSum]
  have hn : f (n+1) = 1 := div_self hp.ne'
  have diff (i : ℕ) : f (i+1) - f i = W i / duration W n := by
    simp [f,travelSum,Finset.sum_range_succ,← sub_div]
  have inc : StrictMono f := strictMono_nat_of_lt_succ fun i =>
    sub_pos.mp ((diff i).symm ▸ div_pos (pos i) hp)
  let τ (i : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one (f i)
  have e (i : ℕ) (hi : i ≤ n+1) : (τ i:ℝ) = f i := by
    have mem : f i ∈ Set.Icc (0:ℝ) 1 :=
      ⟨h0 ▸ inc.monotone (Nat.zero_le i),hn ▸ inc.monotone hi⟩
    unfold τ
    rw [Set.projIcc_of_mem _ mem]
  refine ⟨τ,⟨Subtype.ext ((e 0 (by omega)).trans h0),Subtype.ext ((e _ le_rfl).trans hn),?_⟩,?_⟩
  · intro i hi
    change (τ i:ℝ) < τ (i+1)
    rw [e i hi.le,e _ hi]
    exact inc (Nat.lt_succ_self i)
  · intro i hi
    rw [e i hi.le,e _ hi,diff]

theorem optimal {d V : ℝ} (r : ℝ) (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1)
    (n K : ℕ) :
    (∃ τ, timed τ n ∧ capacity r V d τ (n+1) ≤ K) ↔
    total r V < ceilingFor d n K ∨ 2*⌊total r V/2⌋ ≤ (K:ℤ) := by
  have hs : 0 ≤ total r V := by unfold total; positivity
  constructor
  · rintro ⟨τ,h,p⟩
    exact (closedCriterion d hd cap n K _ hs).mp
      ⟨_,lengthsNonneg hv h.2.2,totalTime r V h,p⟩
  · intro choice
    have hp (i : ℕ) : 0 < weight d n K i := by
      unfold weight
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) K]
    obtain ⟨τ,h,step⟩ := place n _ hp
    refine ⟨τ,h,?_⟩
    rcases choice with small|cl
    · apply (min_le_left _ _).trans
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      rw [Int.cast_add,Int.cast_natCast,Int.cast_one]
      let t := total r V / ceilingFor d n K
      have ht : t < 1 := (div_lt_one (hs.trans_lt small)).mpr small
      have massW : duration (weight d n K) n = ceilingFor d n K := by
        simpa using mass d 1 n K
      have e (i : ℕ) (hi : i ≤ n+1) :
          reach d (lengths r V τ (n+1)) i =
            reach d (fun j => t * weight d n K j) i := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have p : lengths r V τ (n+1) i = t * weight d n K i := by
            rw [lengths,ite_eq_left (show i < n+1 from hi),gap,step i hi,massW]
            unfold t total
            ring
          rw [reach,reach,ih (by omega),p]
      rw [e _ le_rfl,reach]
      apply lt_of_le_of_lt (min_le_left _ _)
      have a := hold d t cap ht n K n le_rfl
      have b : t * weight d n K n < weight d n K n :=
        mul_lt_of_lt_one_left (hp n) ht
      refine lt_of_lt_of_le (add_lt_add_of_le_of_lt a b) ?_
      simp only [weight,ite_true]
      split <;> linarith
    · apply (min_le_right _ _).trans
      change 2*⌊duration (lengths r V τ (n+1)) n / 2⌋ ≤ (K:ℤ)
      rwa [totalTime r V h]

def guarantees {r : ℝ} (hr : 0 < r) (small : r ≤ 1/2) (V d : ℝ)
    (τ : ℕ → unitInterval) (n K : ℕ) :=
  ∀ (A : X (r^2)) (Y : ℕ → M) (a b : ℤ), possible hr small A V d τ (n+1) Y a →
    possible hr small A V d τ (n+1) Y b → b-a ≤ K

theorem designIff {r V d : ℝ} (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1) (n K : ℕ) :
    (∃ τ, timed τ n ∧ guarantees hr small V d τ n K) ↔
    total r V < ceilingFor d n K ∨ 2*⌊total r V/2⌋ ≤ (K:ℤ) := by
  rw [← optimal r hv hd cap n K]
  apply exists_congr
  intro τ
  apply and_congr_right
  intro h
  constructor
  · intro g
    obtain ⟨A,Y,a,b,e,ok⟩ := maximalRecord hr small hv hd cap h.1 h.2.1 h.2.2
    by_cases ab : a ≤ b
    · rw [← e]
      exact g A Y a b ((ok a).mpr ⟨le_rfl,ab⟩) ((ok b).mpr ⟨ab,le_rfl⟩)
    · omega
  · intro b A Y i j p q
    exact (bound hv hd cap p q).trans b

theorem uniqueIff {r V d : ℝ} (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1) (n : ℕ) :
    (∃ τ, timed τ n ∧ guarantees hr small V d τ n 0) ↔
    total r V < 1 + n*(1-2*d) ∨ total r V < 2 := by
  rw [designIff hr small hv hd cap,ceilingFor,Nat.cast_zero,zero_add,Nat.cast_zero]
  apply or_congr_right
  have e : 2*⌊total r V/2⌋ ≤ (0:ℤ) ↔ ⌊total r V/2⌋ < (1:ℤ) := by omega
  rw [e,Int.floor_lt,Int.cast_one]
  constructor <;> intro h <;> linarith

end
end DeepThought.QuarterTiming
