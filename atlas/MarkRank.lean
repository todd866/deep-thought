import Mathlib

namespace DeepThought.MarkRank
open Module Finset
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

-- A triangular array of nonzero contrasts certifies independence.
theorem triangular {m : ℕ} (v : Fin m → V) (f : Fin m → V →ₗ[ℝ] ℝ)
    (diag : ∀ i, f i (v i) ≠ 0)
    (early : ∀ i j, i < j → f i (v j) = 0) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e
  by_contra! h
  obtain ⟨k,hk⟩ := h
  let s := univ.filter fun i => a i ≠ 0
  have ne : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let i := s.min' ne
  have nz : a i ≠ 0 := (mem_filter.mp (min'_mem s ne)).2
  have z := congrArg (f i) e
  rw [map_sum,map_zero,sum_eq_single i] at z
  · rw [map_smul,smul_eq_mul] at z
    exact mul_ne_zero nz (diag i) z
  · intro j _ diff
    by_cases b : a j = 0
    · simp [b]
    have le : i ≤ j := min'_le s j (mem_filter.mpr ⟨mem_univ _,b⟩)
    rw [map_smul,early i j (lt_of_le_of_ne le (Ne.symm diff)),smul_zero]
  · simp

variable (T : ℕ → Module.End ℝ V) (v : V) (f : V →ₗ[ℝ] ℝ)
def walk (l : List ℕ) := (l.map T).prod
def moment (l : List ℕ) : ℝ := f (walk T l v)

-- If the first failure of independence is on m+1 observations (m gaps),
-- the space used at a marked time has dimension at least m.
theorem first_failure [FiniteDimensional ℝ V] (p : ℝ) (l : List ℕ)
    (short : ∀ u : List ℕ, u.length < l.length → moment T v f u = p ^ u.length)
    (fail : moment T v f l ≠ p ^ l.length) :
    l.length ≤ finrank ℝ V := by
  let x (j : Fin l.length) := walk T (l.drop (j.val+1)) v
  let y (i : Fin l.length) := f.comp (walk T (l.take (i.val+1))) - p ^ (i.val+1) • f
  have split (i j : Fin l.length) : y i (x j) =
      moment T v f (l.take (i.val+1) ++ l.drop (j.val+1)) -
        p ^ (i.val+1) * moment T v f (l.drop (j.val+1)) := by
    simp [y,x,walk,moment,LinearMap.sub_apply,mul_apply_eq_comp]
  have diag (i : Fin l.length) : y i (x i) ≠ 0 := by
    rw [split,List.take_append_drop,short (l.drop (i.val+1)) (by rw [List.length_drop]; omega),List.length_drop,
      ← pow_add,show i.val + 1 + (l.length - (i.val+1)) = l.length by omega]
    exact sub_ne_zero.mpr fail
  have early (i j : Fin l.length) (lt : i < j) : y i (x j) = 0 := by
    rw [split,short _ (by simp; omega),short _ (by simp; omega),List.length_append,
      List.length_take,min_eq_left (by omega),pow_add,sub_self]
  simpa using (triangular x y diag early).fintype_card_le_finrank

-- Some longer observation fails. No bound on its length is required.
theorem hidden_order [FiniteDimensional ℝ V] (p : ℝ) (r : ℕ)
    (fair : ∀ u : List ℕ, u.length < r → moment T v f u = p ^ u.length)
    (fails : ∃ l : List ℕ, moment T v f l ≠ p ^ l.length) :
    r ≤ finrank ℝ V := by
  classical
  have h : ∃ k, ∃ l : List ℕ, l.length = k ∧ moment T v f l ≠ p ^ l.length := by
    obtain ⟨l,e⟩ := fails
    exact ⟨_,l,rfl,e⟩
  obtain ⟨l,hl,e⟩ := Nat.find_spec h
  have small (u : List ℕ) (hu : u.length < l.length) : moment T v f u = p ^ u.length := by
    by_contra a
    have b := Nat.find_min' h (m := u.length) ⟨u,rfl,a⟩
    omega
  exact le_trans (le_of_not_gt (fun a => e (fair l a))) (first_failure T v f p l small e)


-- For a binary partition, condition first on lit, then on dark. A gap
-- labelled k is k+1 steps. Both conditional moments must eventually
-- depart from independence whenever the recorded law has an arrow.
theorem memory_cost {a b r : ℕ} (p : ℝ)
    (on : ℕ → Module.End ℝ (Fin a → ℝ)) (off : ℕ → Module.End ℝ (Fin b → ℝ))
    (fOn : (Fin a → ℝ) →ₗ[ℝ] ℝ) (fOff : (Fin b → ℝ) →ₗ[ℝ] ℝ)
    (fairOn : ∀ l : List ℕ, l.length < r → moment on 1 fOn l = p ^ l.length)
    (fairOff : ∀ l : List ℕ, l.length < r → moment off 1 fOff l = (1-p) ^ l.length)
    (depOn : ∃ l : List ℕ, moment on 1 fOn l ≠ p ^ l.length)
    (depOff : ∃ l : List ℕ, moment off 1 fOff l ≠ (1-p) ^ l.length) :
    r ≤ a ∧ r ≤ b ∧ 2*r ≤ a+b := by
  have left : r ≤ a := by simpa using hidden_order on 1 fOn p r fairOn depOn
  have right : r ≤ b := by simpa using hidden_order off 1 fOff (1-p) r fairOff depOff
  exact ⟨left,right,by omega⟩

end
end DeepThought.MarkRank
