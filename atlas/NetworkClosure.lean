import Mathlib
namespace DeepThought.NetworkClosure
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V]
  (inc : E → Finset V) (r : E → ℚ)

def spin (x : Bool) : ℚ := if x then -1 else 1

def phase (s : V → Bool) (e : E) := ∏ v ∈ inc e, spin (s v)

def degree (T : Finset E) (v : V) := (T.filter (fun e => v ∈ inc e)).card
def closed (T : Finset E) := ∀ v, Even (degree inc T v)

def density (A : Finset E) (x : E → Bool) :=
  (∑ s : V → Bool, ∏ e ∈ A, (1 + r e * spin (x e) * phase inc s e)) /
    (2:ℚ)^Fintype.card V

theorem transpose (T : Finset E) (s : V → Bool) :
    ∏ e ∈ T, phase inc s e = ∏ v, spin (s v) ^ degree inc T v := by
  have e (i : E) : phase inc s i = ∏ v, if v ∈ inc i then spin (s v) else 1 := by
    rw [← prod_filter]
    simp [phase]
  simp_rw [e]
  rw [prod_comm]
  apply prod_congr rfl
  intro v _
  rw [← prod_filter,prod_const]
  rfl

theorem cancel (n : Nat) :
    (∑ b : Bool, spin b ^ n) = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd n with h|h
  · norm_num [spin,h,h.neg_one_pow]
  · norm_num [spin,h,h.neg_one_pow]

theorem integrate (T : Finset E) :
    (∑ s : V → Bool, ∏ e ∈ T, phase inc s e) =
      if closed inc T then (2:ℚ)^Fintype.card V else 0 := by
  simp_rw [transpose]
  rw [← Fintype.prod_sum (fun v : V => fun b : Bool => spin b ^ degree inc T v)]
  simp_rw [cancel]
  by_cases h : closed inc T
  · rw [ite_eq_left h]
    simpa using (prod_congr (s₁ := (univ : Finset V)) (s₂ := univ) rfl
      (fun v _ => show (if Even (degree inc T v) then (2:ℚ) else 0) = 2 from ite_eq_left (h v)))
  · rw [ite_eq_right h,prod_eq_zero_iff]
    unfold closed at h
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact ⟨v,mem_univ _,ite_eq_right hv⟩

theorem expansion (A : Finset E) (x : E → Bool) :
    density inc r A x = ∑ T ∈ A.powerset,
      if closed inc T then ∏ e ∈ T, r e * spin (x e) else 0 := by
  unfold density
  simp_rw [prod_one_add,prod_mul_distrib]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro T _
  rw [← mul_sum,integrate]
  split <;> simp

def witness (A : Finset E) := ∃ T ⊆ A, T.Nonempty ∧ closed inc T ∧ ∀ e ∈ T, r e ≠ 0

omit [Fintype V] in
theorem baseline : closed inc ∅ := by simp [closed,degree]

theorem excess (A : Finset E) (h : witness inc r A) :
    1 < density inc r A (fun i => decide (r i < 0)) := by
  obtain ⟨T,ht,ne,c,p⟩ := h
  rw [expansion,← sum_erase_add _ _ (show (∅ : Finset E) ∈ A.powerset by simp),
    ite_eq_left (baseline inc),prod_empty]
  apply lt_add_of_pos_left
  have mag (i : E) : r i * spin (decide (r i < 0)) = |r i| := by
    by_cases a : r i < 0
    · simp [spin,a,abs_of_neg a]
    · simp [spin,a,abs_of_nonneg (le_of_not_gt a)]
  simp_rw [mag]
  apply sum_pos'
  · intro U _
    split
    · exact prod_nonneg (fun _ _ => abs_nonneg _)
    · exact le_rfl
  · refine ⟨T,mem_erase.mpr ⟨ne.ne_empty,mem_powerset.mpr ht⟩,?_⟩
    rw [ite_eq_left c]
    exact prod_pos (fun i hi => abs_pos.mpr (p i hi))

theorem uniform_iff (A : Finset E) :
    (∀ x, density inc r A x = 1) ↔ ¬ witness inc r A := by
  constructor
  · exact fun h e => (excess inc r A e).ne' (h _)
  · intro no x
    rw [expansion,sum_eq_single (∅ : Finset E)]
    · simp [baseline]
    · intro T hT ne
      split
      · rename_i c
        have missing : ¬ ∀ i ∈ T, r i ≠ 0 :=
          fun p => no ⟨T,mem_powerset.mp hT,nonempty_iff_ne_empty.mpr ne,c,p⟩
        push Not at missing
        obtain ⟨i,hi,eq⟩ := missing
        exact prod_eq_zero hi (by rw [eq,zero_mul])
      · rfl
    · simp

theorem minimal (A : Finset E) (ne : A.Nonempty) (full : closed inc A)
    (active : ∀ e ∈ A, r e ≠ 0)
    (small : ∀ T ⊂ A, T.Nonempty → ¬ closed inc T) :
    (¬ ∀ x, density inc r A x = 1) ∧
      ∀ B ⊂ A, ∀ x, density inc r B x = 1 := by
  constructor
  · rw [uniform_iff,not_not]
    exact ⟨A,Subset.rfl,ne,full,active⟩
  · intro B hb
    rw [uniform_iff]
    rintro ⟨T,ht,tne,c,_⟩
    exact small T (lt_of_le_of_lt ht hb) tne c

def aligned (i : E) := decide (r i < 0)

theorem peak (A : Finset E) (x : E → Bool) :
    density inc r A x ≤ density inc r A (aligned r) := by
  rw [expansion,expansion]
  apply sum_le_sum
  intro T _
  split
  · have mag (i : E) : r i * spin (aligned r i) = |r i * spin (x i)| := by
      by_cases p : r i < 0
      · cases x i <;> simp [aligned,spin,p,abs_of_neg p]
      · cases x i <;> simp [aligned,spin,p,abs_of_nonneg (le_of_not_gt p)]
    simp_rw [mag,← Finset.abs_prod]
    exact le_abs_self _
  · exact le_rfl

def novel (B A : Finset E) := ∃ T ⊆ A, ¬T ⊆ B ∧ closed inc T ∧ ∀ e ∈ T, r e ≠ 0

theorem change (B A : Finset E) (sub : B ⊆ A) :
    (∀ x, density inc r B x = density inc r A x) ↔ ¬ novel inc r B A := by
  have p : B.powerset ⊆ A.powerset := powerset_mono.mpr sub
  constructor
  · intro eq h
    obtain ⟨T,ht,ne,c,a⟩ := h
    have e := eq (aligned r)
    rw [expansion,expansion,← sum_sdiff p] at e
    have zero := (add_left_inj _).mp (e.symm.trans (zero_add _).symm)
    have mag (i : E) : r i * spin (aligned r i) = |r i| := by
      by_cases b : r i < 0
      · simp [aligned,spin,b,abs_of_neg b]
      · simp [aligned,spin,b,abs_of_nonneg (le_of_not_gt b)]
    simp_rw [mag] at zero
    apply (ne_of_gt _ ) zero
    apply sum_pos'
    · intro U _
      split
      · exact prod_nonneg (fun _ _ => abs_nonneg _)
      · exact le_rfl
    · refine ⟨T,mem_sdiff.mpr ⟨mem_powerset.mpr ht,fun e => ne (mem_powerset.mp e)⟩,?_⟩
      rw [ite_eq_left c]
      exact prod_pos (fun i hi => abs_pos.mpr (a i hi))
  · intro no x
    rw [expansion,expansion]
    apply sum_subset p
    intro T ht ne
    split
    · rename_i c
      have missing : ¬ ∀ i ∈ T, r i ≠ 0 :=
        fun a => no ⟨T,mem_powerset.mp ht,fun h => ne (mem_powerset.mpr h),c,a⟩
      push Not at missing
      obtain ⟨i,hi,eq⟩ := missing
      exact prod_eq_zero hi (by rw [eq,zero_mul])
    · rfl

end
end DeepThought.NetworkClosure
