import DialHistory
namespace DeepThought.DialEvent
open DeepThought.DialHistory
variable {n m d x y : ℤ}

def fires (n m x y : ℤ) : Prop := short n m x ∧ ¬ short n m y

def steady (n x y : ℤ) : Prop := x % (2*n) < n ↔ y % (2*n) < n

theorem forward (hm : 0 < m) (hd : m < d) (hu : d < n)
    (h : fires n m x (x+d)) : steady n x (x+d) := by
  have hn : 0 < n := by omega
  have a := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have b := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  unfold fires short at h
  unfold steady
  rw [fold hn, fold hn (x+d), move hn (by omega) hu.le] at h
  rw [move hn (by omega) hu.le]
  split_ifs at * <;> omega

theorem backward (hm : 0 < m) (hd : m < d) (hu : d < n)
    (h : fires n m (x+d) x) : ¬ steady n (x+d) x := by
  have hn : 0 < n := by omega
  have a := Int.emod_nonneg x (by omega : 2*n ≠ 0)
  have b := Int.emod_lt_of_pos x (by omega : 0 < 2*n)
  unfold fires short at h
  unfold steady
  rw [fold hn (x+d), fold hn x, move hn (by omega) hu.le] at h
  rw [move hn (by omega) hu.le]
  split_ifs at * <;> omega

theorem sound (hm : 0 < m) (hd : m < d) (hu : d < n)
    (ev : fires n m x (x+d)) : ¬ ∃ y, hides n m d x y := by
  rintro ⟨y,h⟩
  have a := h 0
  have b := h 1
  simp only [zero_mul,one_mul,add_zero,sub_zero] at a b
  have e : fires n m ((y-d)+d) (y-d) := by
    rw [sub_add_cancel]
    exact ⟨a.2.mp ev.1,fun hy => ev.2 (b.2.mpr hy)⟩
  apply backward hm hd hu e
  unfold steady
  rw [sub_add_cancel]
  exact a.1.symm.trans ((forward hm hd hu ev).trans b.1)

theorem complete (hm : 0 < m) (hd : m < d) (hu : d < n) :
    (¬ ∃ y, hides n m d x y) ↔
    ∃ t : ℤ, 0 ≤ t ∧ t < n ∧ fires n m (x+t*d) (x+t*d+d) := by
  have hn : 0 < n := by omega
  constructor
  · intro h
    rw [criterion hm hd hu, not_le] at h
    obtain ⟨t,ht⟩ := hit hn d x
    refine ⟨t%n,Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn,?_⟩
    have e : (x+t%n*d)%n = x % (n.gcd d : ℤ) := by
      rw [← ht]
      apply Int.modEq_iff_dvd.mpr
      obtain ⟨z,hz⟩ := (Int.modEq_iff_dvd.mp (show t%n ≡ t [ZMOD n] by simp [Int.ModEq]))
      exact ⟨z*d,by linear_combination d*hz⟩
    have g := Int.le_of_dvd (show 0 < n-d by omega)
      (dvd_sub (Int.gcd_dvd_left n d) (Int.gcd_dvd_right n d))
    have lo := Int.emod_nonneg x (positive hn d).ne'
    have hi := Int.emod_lt_of_pos x (positive hn d)
    unfold fires short
    rw [← Int.emod_add_emod (x+t%n*d) n d,e,Int.emod_eq_of_lt
      (by omega : 0 ≤ x%(n.gcd d : ℤ)+d) (by omega : x%(n.gcd d : ℤ)+d < n)]
    omega
  · rintro ⟨t,_,_,ev⟩ ⟨y,h⟩
    apply sound hm hd hu ev
    refine ⟨y-t*d,?_⟩
    intro s
    simpa only [add_mul,← add_assoc,← sub_sub] using h (t+s)

-- A streaming reader keeps only the preceding disagreement and its polarity.
def save (n m x : ℤ) : Option Bool :=
  if x%n < m then some (decide (x%(2*n) < n)) else none

def report (p q : Option Bool) (first : Bool) : ℤ :=
  match p,q with
  | some old, none => if old = first then 1 else -1
  | _,_ => 0

def output (n m x y : ℤ) := report (save n m x) (save n m y) (decide (y%(2*n) < n))

theorem correct (n m x y : ℤ) :
    output n m x y =
      if x%n < m ∧ ¬ y%n < m then
        (if (x%(2*n) < n ↔ y%(2*n) < n) then 1 else -1) else 0 := by
  unfold output save
  split_ifs <;> simp_all [report]

-- All three answers are required at one and the same current sensor reading.
theorem minimal {M : Type} (hm : 0 < m) (hd : m < d) (hu : d < n)
    (store : ℤ → M) (emit : M → Option Bool → Bool → ℤ)
    (ok : ∀ a b : ℤ, (b = a+d ∨ a = b+d) →
      emit (store a) (save n m b) (decide (b%(2*n) < n)) = output n m a b) :
    ∃ a b c : M, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have low (z : ℤ) (hz : m ≤ z) (hz' : z < n) :
      save n m z = none ∧ decide (z%(2*n) < n) = true := by
    simp [save,Int.emod_eq_of_lt (by omega : 0 ≤ z) hz',
      Int.emod_eq_of_lt (by omega : 0 ≤ z) (by omega : z < 2*n), hz', not_lt.mpr hz]
  have a := ok 0 d (Or.inl (by omega))
  have c := ok (-1) (d-1) (Or.inl (by omega))
  have p := low d (by omega) hu
  have r := low (d-1) (by omega) (by omega)
  have b := ok (n+m-1) (n+m-1-d) (Or.inr (by omega))
  have q := low (n+m-1-d) (by omega) (by omega)
  have s : save n m 0 = some true := by simp [save,hm,show 0 < n by omega]
  have t : save n m (n+m-1) = some false := by
    unfold save
    rw [← Int.sub_emod_right (n+m-1) n,Int.emod_eq_of_lt (by omega : 0 ≤ n+m-1-n)
      (by omega : n+m-1-n < n),Int.emod_eq_of_lt (by omega : 0 ≤ n+m-1) (by omega : n+m-1 < 2*n)]
    simp [show n+m-1-n < m by omega,show ¬ n+m-1 < n by omega]
  have u : save n m (-1) = none := by
    unfold save
    rw [← Int.add_emod_right (-1) n,Int.emod_eq_of_lt (by omega : 0 ≤ -1+n) (by omega : -1+n < n)]
    simp [show ¬ -1+n < m by omega]
  unfold output at a b c
  rw [p.1,p.2,s] at a
  rw [q.1,q.2,t] at b
  rw [r.1,r.2,u] at c
  simp only [report, ite_true, Bool.false_eq_true, ite_false] at a b c
  refine ⟨store 0,store (n+m-1),store (-1),?_,?_,?_⟩ <;> intro eq
  · rw [eq] at a; omega
  · rw [eq] at a; omega
  · rw [eq] at b; omega

end DeepThought.DialEvent
