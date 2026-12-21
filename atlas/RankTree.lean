import RankSearch
namespace DeepThought.RankTree
open DeepThought.RankSearch DeepThought.PulseRank Real

-- A nonempty rectangle. Each informative question partitions just one alphabet.
-- Coordinates are depth budget, widths, and number of distinguishable leaves.
inductive Tree : ℕ → ℕ → ℕ → ℕ → Prop where
  | leaf {n a b} : 0 < a → 0 < b → Tree n a b 1
  | row {n a c b x y} : Tree n a b x → Tree n c b y → Tree (n+1) (a+c) b (x+y)
  | col {n a b c x y} : Tree n a b x → Tree n a c y → Tree (n+1) a (b+c) (x+y)

theorem basic {n a b x} (t : Tree n a b x) : 0 < a ∧ 0 < b ∧ x ≤ 2^n ∧ x ≤ a*b := by
  induction t with
  | leaf ha hb => exact ⟨ha,hb,by exact Nat.succ_le_of_lt (by positivity),by exact Nat.mul_pos ha hb⟩
  | row _ _ l r => rw [pow_succ,add_mul]; omega
  | col _ _ l r => rw [pow_succ,mul_add]; omega

theorem areaBound {a b x P Q N : ℕ} (k : x ≤ a*b) (h : x ≤ N) (prod : P*Q = N*2)
    (small : a*2 ≤ P) (large : Q ≤ b*2) : x+(P-a)*(Q-b) ≤ N := by
  by_cases e : Q ≤ b
  · simpa [Nat.sub_eq_zero_of_le e] using h
  have pa : a ≤ P := by omega
  have qb : b ≤ Q := by omega
  zify [pa,qb] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr large)]

theorem deficit {n a b x} (t : Tree n a b x) (p q : ℕ) (h : p+q = n+1)
    (big : 2^p ≤ a*2 ∨ 2^q ≤ b*2) : x + (2^p-a)*(2^q-b) ≤ 2^n := by
  induction t generalizing p q with
  | @leaf n a b ha hb =>
    have prod : 2^p*2^q = 2^n*2 := by rw [← pow_add,h,pow_succ]
    have k : 1 ≤ a*b := Nat.mul_pos ha hb
    have w : 1 ≤ 2^n := by exact Nat.succ_le_of_lt (by positivity)
    by_cases hp : 2^p ≤ a
    · simpa [Nat.sub_eq_zero_of_le hp] using w
    by_cases hq : 2^q ≤ b
    · simpa [Nat.sub_eq_zero_of_le hq] using w
    rcases big with l|r
    · have m := Nat.mul_le_mul_right (2^q) (show (2^p-a)*2 ≤ 2^p by omega)
      rw [mul_right_comm,prod] at m
      have v := Nat.mul_le_mul_left (2^p-a) (show 2^q-b ≤ 2^q-1 by omega)
      rw [Nat.mul_sub _ _ 1,mul_one] at v
      omega
    · have m := Nat.mul_le_mul_left (2^p) (show (2^q-b)*2 ≤ 2^q by omega)
      rw [← mul_assoc,prod] at m
      have v := Nat.mul_le_mul_right (2^q-b) (show 2^p-a ≤ 2^p-1 by omega)
      rw [Nat.sub_mul _ 1,one_mul] at v
      omega
  | @row n a c b x y l r il ir =>
    have u := basic (Tree.row l r)
    by_cases hb : 2^q ≤ b*2
    · cases p with
      | zero => simpa [show 1-(a+c)=0 by omega] using u.2.2.1
      | succ p =>
        have z := Nat.mul_le_mul_right (2^q-b)
          (show 2^(p+1)-(a+c) ≤ (2^p-a)+(2^p-c) by rw [pow_succ]; omega)
        rw [add_mul] at z
        specialize il p q (by omega) (.inr hb)
        specialize ir p q (by omega) (.inr hb)
        rw [pow_succ 2 n]
        omega
    · rw [mul_comm (2^p-(a+c))]
      exact areaBound (by rw [mul_comm]; exact u.2.2.2) u.2.2.1
        (by rw [← pow_add,add_comm q,h,pow_succ]) (by omega) (by omega)
  | @col n a b c x y l r il ir =>
    have u := basic (Tree.col l r)
    by_cases ha : 2^p ≤ a*2
    · cases q with
      | zero => simpa [show 1-(b+c)=0 by omega] using u.2.2.1
      | succ q =>
        have z := Nat.mul_le_mul_left (2^p-a)
          (show 2^(q+1)-(b+c) ≤ (2^q-b)+(2^q-c) by rw [pow_succ]; omega)
        rw [mul_add] at z
        specialize il p q (by omega) (.inl ha)
        specialize ir p q (by omega) (.inl ha)
        rw [pow_succ 2 n]
        omega
    · exact areaBound u.2.2.2 u.2.2.1 (by rw [← pow_add,h,pow_succ]) (by omega) (by omega)

theorem seven {x : ℕ} (t : Tree 7 12 12 x) : x ≤ 112 := by
  have z := deficit t 4 4 (by decide) (by decide)
  norm_num at z
  omega

theorem tight : Tree 7 12 12 112 := by
  have i : Tree 0 1 1 1 := .leaf (by decide) (by decide)
  have j : Tree 0 1 2 1 := .leaf (by decide) (by decide)
  have a : Tree 2 1 3 3 := Tree.col (Tree.leaf (n:=1) (a:=1) (b:=1) (by decide) (by decide)) (Tree.col i i)
  have b : Tree 2 2 3 4 := Tree.row (Tree.col i j) (Tree.col i j)
  have c := Tree.row a b
  have d := Tree.col c c
  have e := Tree.row d d
  have f := Tree.col e e
  exact Tree.row f f

theorem eight {G d : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24)
    (a : Fin 128) (R S : Reader)
    (r : Valid R ⟨digit a 0,limit a 0⟩ G d (G*sin d))
    (s : Valid S ⟨digit a 1,limit a 1⟩ G d (G*sin d)) :
    12 * search R 4 0 12 + search S 4 0 12 = a.val := by
  rw [four hG hd hu r, four hG hd hu s]
  simp [digit]
  omega
end DeepThought.RankTree
