import Mathlib
namespace DeepThought.DialHistory

-- Work with an unwrapped dial. The first bit tracks the half turn.
def short (n m x : ℤ) : Prop := x % n < m
def same (n m x y : ℤ) : Prop :=
  (x % (2*n) < n ↔ y % (2*n) < n) ∧ (short n m x ↔ short n m y)

variable {n m d x y : ℤ}

theorem fold (hn : 0 < n) (x : ℤ) :
    x % n = if x % (2*n) < n then x % (2*n) else x % (2*n) - n := by
  have h := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have k := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  rw [← Int.emod_emod_of_dvd x (show n ∣ 2*n from dvd_mul_left _ _)]
  split
  · apply Int.emod_eq_of_lt <;> omega
  · rw [← Int.sub_emod_right (x % (2*n)) n]
    apply Int.emod_eq_of_lt <;> omega

theorem move (hn : 0 < n) (hd : 0 < d) (hu : d ≤ n) (x : ℤ) :
    (x+d) % (2*n) = if x % (2*n)+d < 2*n then x % (2*n)+d else x % (2*n)+d-2*n := by
  have h := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have k := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  rw [← Int.emod_add_emod x (2*n) d]
  split
  · apply Int.emod_eq_of_lt <;> omega
  · rw [← Int.sub_emod_right (x % (2*n)+d) (2*n)]
    apply Int.emod_eq_of_lt <;> omega

theorem descent (hm : 0 < m) (hd : m < d) (hu : d < n)
    (h : same n m x (y+d)) (k : same n m (x+d) y) (s : short n m x) :
    (x+d)%n < x%n := by
  have hn : 0 < n := by omega
  have a := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have b := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  have c := Int.emod_nonneg y (by omega : 2*n ≠ 0)
  have e := Int.emod_lt_of_pos y (by omega : 0 < 2*n)
  have f := (h.2.mp s)
  have i := h.1
  have j := k.1
  unfold short at s f
  rw [fold hn] at s f
  rw [fold hn, fold hn x]
  rw [move hn (by omega) hu.le] at f i j ⊢
  split_ifs at * <;> omega

def hides (n m d x y : ℤ) := ∀ t : ℤ, same n m (x+t*d) (y-t*d)

theorem avoids (hm : 0 < m) (hd : m < d) (hu : d < n)
    (h : hides n m d x y) : ∀ t : ℤ, m ≤ (x+t*d)%n := by
  have aux (r : ℕ) (t : ℤ) (hr : (x+t*d)%n < r) : m ≤ (x+t*d)%n := by
    induction r generalizing t with
    | zero => have := Int.emod_nonneg (x+t*d) (by omega : n ≠ 0); omega
    | succ r ih =>
      by_contra! s
      have k := h (t+1)
      rw [add_mul, one_mul, ← add_assoc, ← sub_sub] at k
      have j := h t
      rw [← sub_add_cancel (y-t*d) d] at j
      have l := descent hm hd hu j k s
      rw [show x+t*d+d = x+(t+1)*d by ring] at l
      have := ih (t+1) (by omega)
      omega
  intro t
  exact aux n.toNat t (by have := Int.emod_lt_of_pos (x+t*d) (by omega : 0 < n); omega)

theorem positive (hn : 0 < n) (d : ℤ) : 0 < (n.gcd d : ℤ) := by
  have h := Int.gcd_dvd_left n d
  have : (n.gcd d : ℤ) ≠ 0 := by intro e; rw [e, zero_dvd_iff] at h; omega
  omega

theorem hit (hn : 0 < n) (d x : ℤ) :
    ∃ t : ℤ, (x+t*d)%n = x % (n.gcd d : ℤ) := by
  let g : ℤ := n.gcd d
  have hg : 0 < g := positive hn d
  have hgn : g ≤ n := Int.le_of_dvd hn (Int.gcd_dvd_left n d)
  refine ⟨-(x/g)*n.gcdB d, ?_⟩
  have eq : x + -(x/g)*n.gcdB d*d = x%g + (x/g*n.gcdA d)*n := by
    have h := Int.emod_add_mul_ediv x g
    have e : g = n*n.gcdA d + d*n.gcdB d := Int.gcd_eq_gcd_ab n d
    linear_combination h.symm + (x/g)*e
  rw [eq,Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ hg.ne') (lt_of_lt_of_le (Int.emod_lt_of_pos _ hg) hgn)

theorem mirror (hm : 0 < m) (hn : 0 < n) (h : m ≤ x%n) : same n m x (n+m-1-x) := by
  have a := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have b := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  have c := Int.emod_nonneg (n+m-1-x) (by omega : 2*n ≠ 0)
  have e := Int.emod_lt_of_pos (n+m-1-x) (by omega : 0 < 2*n)
  have eq : ((n+m-1-x) % (2*n) + x%(2*n)) % (2*n) = (n+m-1) % (2*n) := by
    rw [Int.emod_add_emod, Int.add_emod_emod, sub_add_cancel]
  unfold same short
  rw [fold hn] at h
  rw [fold hn,fold hn (n+m-1-x)]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ n+m-1) (by omega : n+m-1 < 2*n)] at eq
  generalize (n+m-1-x) % (2*n) = u, x % (2*n) = v at *
  by_cases w : u+v < 2*n
  · rw [Int.emod_eq_of_lt (by omega) w] at eq
    split_ifs at * <;> omega
  · rw [← Int.sub_emod_right (u+v) (2*n), Int.emod_eq_of_lt (by omega) (by omega)] at eq
    split_ifs at * <;> omega

theorem criterion (hm : 0 < m) (hd : m < d) (hu : d < n) :
    (∃ y, hides n m d x y) ↔ m ≤ x % (n.gcd d : ℤ) := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,ht⟩ := hit (by omega : 0 < n) d x
    rw [← ht]
    exact avoids hm hd hu h t
  · intro h
    refine ⟨n+m-1-x, ?_⟩
    intro t
    rw [sub_sub]
    apply mirror hm (by omega)
    have e : (x+t*d)%n % (n.gcd d : ℤ) = x % (n.gcd d : ℤ) := by
      rw [Int.emod_emod_of_dvd _ (Int.gcd_dvd_left n d)]
      apply Int.modEq_iff_dvd.mpr
      rw [show x-(x+t*d) = -(t*d) by ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.gcd_dvd_right n d) t)
    by_contra! bad
    have lt := Int.emod_lt_of_pos x (positive (by omega : 0 < n) d)
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega : n ≠ 0)) (by omega)] at e
    omega

theorem blindExists (hm : 0 < m) (hd : m < d) (hu : d < n) :
    (∃ x y, hides n m d x y) ↔ m < (n.gcd d : ℤ) := by
  constructor
  · rintro ⟨x,h⟩
    exact lt_of_le_of_lt ((criterion hm hd hu).mp h)
      (Int.emod_lt_of_pos x (positive (by omega : 0 < n) d))
  · intro h
    refine ⟨m, (criterion hm hd hu).mpr ?_⟩
    rw [Int.emod_eq_of_lt hm.le h]

end DeepThought.DialHistory
