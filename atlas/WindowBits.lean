import WindowCount
import ParityHalf
namespace DeepThought.WindowBits
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.ParityEnds
open DeepThought.WindowCount Finset Real
open scoped Classical
noncomputable section
variable {M : Type} [Fintype M] (r : Reader M)

theorem sumLoss (i n j m : ℕ) : ∑ s, loss r i n j m s = 2 * (total r m - total r n) := by
  have w := Equiv.sum_comp (swap r) (logSize r i n)
  simp only [loss,sum_sub_distrib,← mul_sum,w,atOffset]
  ring

theorem base : total r 0 = Fintype.card M * log (Fintype.card M) := by
  simp [total,logSize,emptyWindow]

theorem lower (n : ℕ) : 0 ≤ total r n := by
  exact sum_nonneg fun s _ => log_nonneg (by exact_mod_cast pos r 0 n s)

variable {k : ℕ} {L : M → Bool} (h : EndZero r (k+2) L)
include h

theorem middle : (Fintype.card M : ℝ) * log 2 ≤ total r k := by
  have u (s : M) : 2 * log 2 ≤ loss r 0 (k+2) 1 k s := by
    rcases different r h s with a|a
    · exact splitLoss r h s (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) a
    · exact splitLoss r h s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a
  have v := sum_le_sum (s := univ) (fun s _ => u s)
  rw [sumLoss,sum_const,card_univ,nsmul_eq_mul] at v
  linarith [lower r (k+2)]

variable [Nonempty M]
theorem increment (j : ℕ) (hj : j ≤ k) :
    let a := (Fintype.card M : ℝ) * log 2
    a ≤ 2 * (total r j - total r (j+1)) ∧
    (j = 0 → a < 2 * (total r j - total r (j+1))) := by
  dsimp only
  constructor
  · have v := sum_le_sum (s := univ) (fun s _ => (paired r h s j hj).1)
    rw [sum_add_distrib,sumLoss,sumLoss,sum_const,card_univ,nsmul_eq_mul] at v
    linarith
  · intro e
    have v := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      (fun s _ => (paired r h s j hj).2 e)
    rw [sum_add_distrib,sumLoss,sumLoss,sum_const,card_univ,nsmul_eq_mul] at v
    linarith

theorem telescope (j : ℕ) (hj : j ≤ k) (p : 0 < j) :
    (j : ℝ) * (Fintype.card M * log 2) < 2 * (total r 0 - total r j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · subst j
      simpa using (increment r h 0 (by omega)).2 rfl
    rw [Nat.cast_succ]
    linarith [ih (by omega) (by omega), (increment r h j (by omega)).1]

theorem strictBound (p : 0 < k) :
    (k+2 : ℝ) * log 2 < 2 * log (Fintype.card M) := by
  have a := telescope r h k le_rfl p
  rw [base] at a
  have c : (0:ℝ) < Fintype.card M := by positivity
  apply lt_of_mul_lt_mul_left _ c.le
  linarith [middle r h]

theorem capacity (p : 0 < k) (bits : ℕ) (fit : Fintype.card M ≤ 2^bits) :
    k+2 < 2*bits := by
  have a := strictBound r h p
  have b := log_le_log (show (0:ℝ) < Fintype.card M by positivity)
    (show (Fintype.card M : ℝ) ≤ (2:ℝ)^bits by exact_mod_cast fit)
  rw [log_pow] at b
  have c : (0:ℝ) < log 2 := log_pos (by norm_num)
  have z : (k:ℝ)+2 < 2*bits := by
    apply lt_of_mul_lt_mul_right _ c.le
    linarith
  exact_mod_cast z

omit h in
theorem two (small : EndZero r 2 L) : 2 < Fintype.card M := by
  obtain ⟨s⟩ := ‹Nonempty M›
  have flip := (symmetry r 0 L small s).2
  let P := r.step false
  let f := fun t => bit r 0 t
  change (f (swap r s) ^^ f (P (swap r s))) = !(f s ^^ f (P s)) at flip
  have pair : ∃ t u, f t ≠ f (P t) ∧ f u = f (P u) := by
    by_cases e : f s = f (P s)
    · exact ⟨swap r s,s,fun a => by simp [e,a] at flip,e⟩
    · refine ⟨s,swap r s,e,?_⟩
      have o : (f s ^^ f (P s)) = true := by
        revert e
        generalize f s = a; generalize f (P s) = b
        cases a <;> cases b <;> decide
      rw [o] at flip
      simpa using flip
  obtain ⟨t,u,ne,eq⟩ := pair
  by_contra! bound
  have diff : t ≠ P t := fun a => ne (congrArg f a)
  have all : ({t,P t} : Finset M) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa [diff] using bound
  have choices (x : M) : x = t ∨ x = P t := by
    have w : x ∈ ({t,P t} : Finset M) := by rw [all]; exact mem_univ _
    simpa using w
  rcases choices u with a|a
  · exact ne (by rw [a] at eq; exact eq)
  · rcases choices (P u) with b|b
    · rw [b,a] at eq
      exact ne eq.symm
    · exact diff ((P.injective b).symm.trans a)

omit h in
theorem bitLower (d bits : ℕ) (label : M → Bool) (valid : EndZero r (2*d+2) label)
    (fit : Fintype.card M ≤ 2^bits) : d+2 ≤ bits := by
  by_cases z : d = 0
  · subst d
    have gt := two r valid
    by_contra! bad
    have le : 2^bits ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have v := capacity r valid (by omega) bits fit
    omega

omit h in
theorem exactBits (d : ℕ) :
    (∃ label, EndZero (ParityHalf.reader d) (2*d+2) label ∧
      Fintype.card (ParityHalf.Cell d) = 2^(d+2)) ∧
    (∀ label bits, EndZero r (2*d+2) label → Fintype.card M ≤ 2^bits → d+2 ≤ bits) := by
  exact ⟨⟨_,ParityHalf.half d⟩,fun label bits => bitLower r d bits label⟩
end
end DeepThought.WindowBits
