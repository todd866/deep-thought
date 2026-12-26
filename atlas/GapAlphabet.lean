import Mathlib
namespace DeepThought.GapAlphabet
noncomputable section

-- A missing output separates the two sides.
def separates (P : List Bool → ℝ) : Prop :=
  ∀ u v, P (u ++ false::v) + P (u ++ true::v) = P u * P v

theorem binary (P : List Bool → ℝ) (h : separates P) (w : List Bool) :
    P w = P w.reverse := by
  suffices aux : ∀ n : ℕ, ∀ s : List Bool, s.count false ≤ n → P s = P s.reverse from
    aux _ w le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s bound
    by_cases e : false ∈ s
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem e
      simp only [List.count_append,List.count_cons_self] at bound
      have a := ih (u.count false) (by omega) u le_rfl
      have b := ih (v.count false) (by omega) v le_rfl
      have c := ih (u.count false + v.count false) (by omega) (u ++ true::v) (by simp)
      have d := h v.reverse u.reverse
      simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at c ⊢
      rw [← a,← b,mul_comm] at d
      linarith [h u v]
    · have eq : s = List.replicate s.length true := by
        apply List.eq_replicate_of_mem
        intro x hx
        cases x with
        | false => exact (e hx).elim
        | true => rfl
      conv_rhs => rw [eq,List.reverse_replicate]
      exact congrArg P eq

variable {S : Type} [Fintype S] (p : S → ℝ) (f : S → S → Bool)

def advance (a : Bool) (v : S → ℝ) (i : S) :=
  ∑ j : S, if f i j = a then p j * v j else 0

def path (w : List Bool) : S → ℝ := w.foldr (advance p f) (fun _ => 1)
def prob (w : List Bool) := ∑ i : S, p i * path p f w i

theorem combine (u v : List Bool) (i : S) :
    path p f (u ++ false::v) i + path p f (u ++ true::v) i =
    path p f u i * prob p f v := by
  induction u generalizing i with
  | nil =>
    change advance p f false (path p f v) i + advance p f true (path p f v) i = 1 * _
    unfold advance prob
    rw [one_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases e : f i j <;> simp
  | cons a u ih =>
    change advance p f a (path p f (u ++ false::v)) i +
      advance p f a (path p f (u ++ true::v)) i = advance p f a (path p f u) i * _
    unfold advance
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [← mul_add,ih,mul_assoc]
    · ring

theorem iidPairs (w : List Bool) : prob p f w = prob p f w.reverse := by
  apply binary
  intro u v
  unfold prob
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add,combine,mul_assoc]
  rfl

-- Three letters. A = 0*, B = 10, C = 11.
def tri (a b : Bool) : Fin 3 := if a then (if b then 2 else 1) else 0

theorem witness (a b c : Bool) :
    (tri a b = 0 ∧ tri b c = 2) ↔ (a = false ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem forbidden (a b c : Bool) : ¬ (tri a b = 2 ∧ tri b c = 0) := by
  cases a <;> cases b <;> cases c <;> decide
-- Any stationary binary process has reversal-symmetric three-letter words.
theorem short (P : Bool → Bool → Bool → ℝ)
    (balance : ∀ a b, P false a b + P true a b = P a b false + P a b true)
    (a b c : Bool) : P a b c = P c b a := by
  cases a <;> cases b <;> cases c <;> first | rfl | linarith [balance false false,balance true true]

def bit (a b c : Bool) := (!a) && (b == c)

def four (a b c d e g : Bool) :=
  (bit a b c,bit b c d,bit c d e,bit d e g)

theorem signature : ∀ a b c d e g : Bool,
    four a b c d e g = (true,true,false,true) ↔
    (a,b,c,d,e,g) = (false,false,false,false,true,true) := by
  unfold four bit
  decide

theorem noReverse : ∀ a b c d e g : Bool,
    four a b c d e g ≠ (true,false,true,true) := by
  unfold four bit
  decide
end
end DeepThought.GapAlphabet
