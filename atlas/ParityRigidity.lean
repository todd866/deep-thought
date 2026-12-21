import ParityCurrent
namespace DeepThought.ParityRigidity
open Finset DeepThought.ParityCurrent
noncomputable section
variable {n : ℕ}

/-- Differences of forward and backward weights after dropping one label. -/
def hidden (D : Word n → ℝ) (ε : ℝ) :=
  ∀ i w, |D w + D (ParityCurrent.flip i w)| ≤ ε
def oriented (D : Word n → ℝ) (w : Word n) := if parity w then -D w else D w

private theorem walk (f : Word n → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (edge : ∀ i w, |f w - f (ParityCurrent.flip i w)| ≤ ε) (s : Finset (Fin n))
    (x y : Word n) (ok : ∀ j ∉ s, x j = y j) :
    |f x - f y| ≤ (s.card : ℝ)*ε := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : x = y := funext fun j => ok j (by simp)
    simp [e]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases e : x i = y i
    · have a := ih x (by
        intro j hj
        by_cases ji : j = i
        · exact ji.symm ▸ e
        exact ok j (by simp [ji,hj]))
      linarith
    have b := ih (ParityCurrent.flip i x) (by
      intro j hj
      by_cases ji : j = i
      · subst j; simp [ParityCurrent.flip]; cases h : x i <;> cases k : y i <;> simp_all
      simpa [ParityCurrent.flip,ji] using ok j (by simp [ji,hj]))
    linarith [abs_sub_le (f x) (f (ParityCurrent.flip i x)) (f y),edge i x]

theorem stability {D : Word n → ℝ} {ε : ℝ} (he : 0 ≤ ε) (h : hidden D ε)
    (x y : Word n) : |oriented D x - oriented D y| ≤ n*ε := by
  have edge (i : Fin n) (w : Word n) : |oriented D w - oriented D (ParityCurrent.flip i w)| ≤ ε := by
    unfold oriented
    rw [opposite]
    cases p : parity w <;> simp <;> rw [abs_le] <;> constructor <;> linarith [(abs_le.mp (h i w)).1,(abs_le.mp (h i w)).2]
  simpa using walk _ ε he edge univ x y (by simp)

theorem exactShape {D : Word n → ℝ} (h : hidden D 0) :
    ∃ c : ℝ, ∀ w, D w = if parity w then -c else c := by
  refine ⟨oriented D (fun _ => false),fun w => ?_⟩
  have a := stability le_rfl h w (fun _ => false)
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at a
  rw [← a]; unfold oriented; cases parity w <;> simp

/-- Even a binary statistic preserving only the direction of the
likelihood comparison is forced, up to relabelling. -/
theorem uniqueBit {D : Word n → ℝ} {ε : ℝ} (he : 0 ≤ ε) (h : hidden D ε)
    (anchor : Word n) (gap : n*ε < |D anchor|)
    (code : Word n → Bool)
    (keeps : ∀ x y, code x = code y → 0 ≤ D x * D y) :
    (∀ w, code w = parity w) ∨ (∀ w, code w = !(parity w)) := by
  have bound : n*ε < |oriented D anchor| := by
    unfold oriented; split <;> simpa using gap
  have same (x y : Word n) (e : code x = code y) : parity x = parity y := by
    have sx := abs_le.mp (stability he h x anchor)
    have sy := abs_le.mp (stability he h y anchor)
    have z : 0 < oriented D x * oriented D y := by
      rcases lt_abs.mp bound with pos|neg
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have k := keeps x y e
    unfold oriented at z
    cases p : parity x <;> cases q : parity y <;> simp [p,q] at z ⊢ <;> nlinarith
  have other {a b c : Bool} (u : a ≠ b) (v : a ≠ c) : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have opp {a b : Bool} (u : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    have ne : code anchor ≠ code (ParityCurrent.flip i anchor) := by
      intro e; have u := same _ _ e; rw [opposite] at u; simp at u
    have rel (w : Word n) :
        (code w = code anchor ∧ parity w = parity anchor) ∨
        (code w = code (ParityCurrent.flip i anchor) ∧ parity w = !(parity anchor)) := by
      by_cases k : code w = code anchor
      · exact .inl ⟨k,same _ _ k⟩
      have m : code w = code (ParityCurrent.flip i anchor) := other (Ne.symm k) ne
      exact .inr ⟨m,(same _ _ m).trans (opposite i anchor)⟩
    by_cases a : code anchor = parity anchor
    · left; intro w
      rcases rel w with ⟨k,l⟩|⟨k,l⟩
      · rw [k,l,a]
      · rw [k,l,opp (Ne.symm ne),a]
    · right; intro w
      rcases rel w with ⟨k,l⟩|⟨k,l⟩
      · rw [k,l,opp a]
      · rw [k,l,opp (Ne.symm ne),opp a]
  have all (w : Word n) : w = anchor := funext fun j => (hn ⟨j⟩).elim
  by_cases a : code anchor = parity anchor
  · left; intro w; rw [all w,a]
  right; intro w; rw [all w]; exact opp a
end
end DeepThought.ParityRigidity
