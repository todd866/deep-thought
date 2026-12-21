import SelectorReuse
namespace DeepThought.SelectorStream
open DeepThought.SelectorReuse
variable {C : Type}
def block (n i : ℕ) : List W := List.replicate i 2 ++ List.replicate (n-i) 1

theorem length (n i : ℕ) (hi : i ≤ n) : (block n i).length = n := by
  simp [block]; omega

theorem productScore (f : W → ℕ) (n i : ℕ) :
    score f (block n i) = f 2 ^ i * f 1 ^ (n-i) := by
  simp [score,block]

theorem rule (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ 2*n) :
    choose (block n i ++ block (2*n) j) = decide (3^(i+j) > (2:ℕ)^(3*n)) := by
  have cat (f : W → ℕ) (x y : List W) : score f (x ++ y) = score f x * score f y := by
    simp [score]
  unfold choose
  rw [cat,cat,productScore,productScore,productScore,productScore]
  change decide (3^i * 1^(n-i) * (3^j * 1^(2*n-j)) >
    2^i * 2^(n-i) * (2^j * 2^(2*n-j))) = _
  simp only [one_pow,mul_one,← pow_add]
  rw [show i+(n-i)+(j+(2*n-j)) = 3*n by omega]

theorem threshold (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n < k ∧ k ≤ 2*n ∧ ∀ i : ℕ, (3^i > (2:ℕ)^(3*n) ↔ k ≤ i) := by
  have lo : (3:ℕ)^n ≤ 2^(3*n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hi : (2:ℕ)^(3*n) < 3^(2*n) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  have ex : ∃ k : ℕ, 3^k > (2:ℕ)^(3*n) := ⟨2*n,hi⟩
  refine ⟨Nat.find ex,?_,Nat.find_min' ex hi,fun i => ⟨Nat.find_min' ex,fun h => ?_⟩⟩
  · by_contra! h
    exact (Nat.find_spec ex).not_ge ((Nat.pow_le_pow_right (by decide) h).trans lo)
  exact lt_of_lt_of_le (Nat.find_spec ex) (Nat.pow_le_pow_right (by decide) h)

theorem separate (n i j : ℕ) (lt : i < j) (le : j ≤ n) :
    ∃ z : List W, z.length = 2*n ∧ choose (block n i ++ z) = false ∧
      choose (block n j ++ z) = true := by
  obtain ⟨k,lo,hi,h⟩ := threshold n (by omega)
  have b : k-j ≤ 2*n := by omega
  refine ⟨block (2*n) (k-j),length _ _ b,?_,?_⟩
  · rw [rule n i _ (by omega) b,decide_eq_false_iff_not,h]; omega
  rw [rule n j _ le b,decide_eq_true_eq,h]; omega

def Enough (n : ℕ) (mem : List W → C) :=
  ∀ x y : List W, x.length = n → y.length = n → mem x = mem y →
    ∀ z : List W, z.length = 2*n → choose (x ++ z) = choose (y ++ z)

theorem distinct (n : ℕ) (mem : List W → C) (h : Enough n mem) :
    Function.Injective (fun i : Fin (n+1) => mem (block n i.val)) := by
  have forbid (i j : Fin (n+1)) (l : i.val < j.val)
      (e : mem (block n i.val) = mem (block n j.val)) : False := by
    obtain ⟨z,len,a,b⟩ := separate n i j l (by omega)
    have eq := h _ _ (length n i (by omega)) (length n j (by omega)) e z len
    simp [a,b] at eq
  intro i j e
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact (forbid i j l e).elim
  · exact Fin.ext l
  exact (forbid j i l e.symm).elim

theorem capacity [Fintype C] (n : ℕ) (mem : List W → C) (h : Enough n mem) :
    n+1 ≤ Fintype.card C := by
  simpa using Fintype.card_le_of_injective _ (distinct n mem h)

theorem machine [Fintype C] (n : ℕ) (start : C) (step : C → W → C) (read : C → Bool)
    (ok : ∀ xs : List W, xs.length = 3*n → read (xs.foldl step start) = choose xs) :
    n+1 ≤ Fintype.card C := by
  apply capacity n (fun xs => xs.foldl step start)
  intro x y a b e z c
  rw [← ok _ (by rw [List.length_append,a,c]; omega),
      ← ok _ (by rw [List.length_append,b,c]; omega),List.foldl_append,List.foldl_append]
  exact congrArg (fun s => read (z.foldl step s)) e

theorem noFinite [Fintype C] (start : C) (step : C → W → C) (read : C → Bool) :
    ∃ xs : List W, xs.length = 3 * Fintype.card C ∧
      read (xs.foldl step start) ≠ choose xs := by
  by_contra! h
  have := machine (Fintype.card C) start step read h
  omega
end DeepThought.SelectorStream
