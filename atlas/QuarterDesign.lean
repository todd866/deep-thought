import QuarterSchedule
namespace DeepThought.QuarterDesign
open DeepThought.QuarterSchedule
noncomputable section

-- n is the number of interior observations, hence there are n+1 gaps.
def duration (L : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), L i
def ceilingFor (d : ℝ) (n K : ℕ) : ℝ := (K:ℝ)+1+n*(1-2*d)
def weight (d : ℝ) (n K i : ℕ) : ℝ :=
  (1-2*d) + (if i = 0 then d else 0) + (if i = n then d+K else 0)

theorem loss (d x : ℝ) (cap : 2*d < 1) : x-(1-2*d) ≤ snap d x := by
  unfold snap
  exact le_min (by linarith) (by linarith [Int.lt_floor_add_one (x+d)])

theorem accumulated (d : ℝ) (cap : 2*d < 1) (L : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, L i) ≤ reach d L n + n*(1-2*d) := by
  induction n with
  | zero => simp [reach]
  | succ i ih =>
    rw [Finset.sum_range_succ,reach,Nat.cast_succ]
    linarith [loss d (reach d L i + L i) cap]

theorem necessary (d : ℝ) (hd : 0 ≤ d) (cap : 2*d < 1) (L : ℕ → ℝ) (n K : ℕ)
    (h : reach d L (n+1) < (K:ℝ)+1) : duration L n < ceilingFor d n K := by
  have a : allowed d ((K:ℝ)+1) := ⟨(K:ℤ)+1,by simp [hd]⟩
  have b : reach d L n + L n < (K:ℝ)+1 :=
    lt_of_not_ge fun e => h.not_ge (snapGreatest a e)
  unfold duration ceilingFor
  rw [Finset.sum_range_succ]
  linarith [accumulated d cap L n]

theorem mass (d t : ℝ) (n K : ℕ) :
    duration (fun i => t * weight d n K i) n = t * ceilingFor d n K := by
  unfold duration weight ceilingFor
  rw [← Finset.mul_sum]
  apply congrArg (fun a : ℝ => t * a)
  simp [Finset.sum_add_distrib]
  ring

theorem hold (d t : ℝ) (cap : 2*d < 1) (small : t < 1)
    (n K i : ℕ) (hi : i ≤ n) :
    reach d (fun j => t * weight d n K j) i ≤ if i = 0 then 0 else d := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    let L := fun j => t * weight d n K j
    have prev : reach d L i ≤ if i = 0 then 0 else d := ih (by omega)
    have top : reach d L i + L i + d < 1 := by
      have ne : i ≠ n := by omega
      have pos : 0 < weight d n K i := by
        simp only [weight,ite_eq_right ne]
        split <;> linarith
      have e : L i < weight d n K i := mul_lt_of_lt_one_left pos small
      unfold weight at e
      rw [ite_eq_right ne] at e
      split_ifs at prev e <;> linarith
    have floor : (⌊reach d L i + L i + d⌋:ℝ) ≤ 0 := by
      exact_mod_cast (show ⌊reach d L i + L i + d⌋ ≤ 0 from
        Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by norm_num; exact top)))
    rw [ite_eq_right (Nat.succ_ne_zero i),reach]
    exact (min_le_right _ _).trans (by change (⌊reach d L i + L i + d⌋:ℝ) + d ≤ d; linarith)

theorem design (d : ℝ) (cap : 2*d < 1) (n K : ℕ) (S : ℝ)
    (hs : 0 ≤ S) (small : S < ceilingFor d n K) :
    ∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i) ∧ duration L n = S ∧ reach d L (n+1) < (K:ℝ)+1 := by
  let t := S / ceilingFor d n K
  have pos := hs.trans_lt small
  have ht : t < 1 := (div_lt_one pos).mpr small
  have hn : 0 ≤ t := div_nonneg hs pos.le
  let L := fun i => t * weight d n K i
  have hp (i : ℕ) : 0 < weight d n K i := by
    unfold weight
    split_ifs <;> linarith only [cap,Nat.cast_nonneg (α := ℝ) K]
  refine ⟨L,fun i => mul_nonneg hn (hp i).le,?_,?_⟩
  · exact (mass d t n K).trans (div_mul_cancel₀ S pos.ne')
  · have h : reach d L n ≤ if n = 0 then 0 else d := hold d t cap ht n K n le_rfl
    have g : L n < weight d n K n := mul_lt_of_lt_one_left (hp n) ht
    simp only [weight,ite_true] at g
    rw [reach]
    apply lt_of_le_of_lt (min_le_left _ _)
    split_ifs at h g <;> linarith

theorem criterion (d : ℝ) (hd : 0 ≤ d) (cap : 2*d < 1) (n K : ℕ) (S : ℝ)
    (hs : 0 ≤ S) :
    (∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i) ∧ duration L n = S ∧ reach d L (n+1) < (K:ℝ)+1)
      ↔ S < ceilingFor d n K := by
  constructor
  · rintro ⟨L,_,rfl,h⟩
    exact necessary d hd cap L n K h
  · exact design d cap n K S hs

def diameter (d : ℝ) (L : ℕ → ℝ) (n : ℕ) : ℤ :=
  min ⌊reach d L (n+1)⌋ (2*⌊duration L n / 2⌋)

theorem closedCriterion (d : ℝ) (hd : 0 ≤ d) (cap : 2*d < 1) (n K : ℕ) (S : ℝ)
    (hs : 0 ≤ S) :
    (∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i) ∧ duration L n = S ∧ diameter d L n ≤ K)
      ↔ S < ceilingFor d n K ∨ 2*⌊S/2⌋ ≤ (K:ℤ) := by
  constructor
  · rintro ⟨L,_,rfl,h⟩
    rcases min_le_iff.mp h with a|b
    · left
      apply necessary d hd cap L n K
      have e : ⌊reach d L (n+1)⌋ < (K:ℤ)+1 := by omega
      simpa using Int.floor_lt.mp e
    · exact Or.inr b
  · rintro (h|h)
    · obtain ⟨L,p,q,r⟩ := design d cap n K S hs h
      refine ⟨L,p,q,min_le_iff.mpr (Or.inl ?_)⟩
      have e : ⌊reach d L (n+1)⌋ < (K:ℤ)+1 := Int.floor_lt.mpr (by simpa using r)
      omega
    · let L : ℕ → ℝ := fun i => if i = 0 then S else 0
      have e : duration L n = S := by simp [duration,L]
      refine ⟨L,fun i => by unfold L; split <;> linarith,e,?_⟩
      unfold diameter
      rw [e]
      exact (min_le_right _ _).trans h

end
end DeepThought.QuarterDesign
