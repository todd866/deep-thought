import AnalogProgram
namespace DeepThought.RunLength
open AnalogProgram
noncomputable section

def fall (r : ℝ) : ℕ → ℝ
  | 0 => 3
  | k+1 => cell (fall r k) (-r)

theorem bounded (r : ℝ) (k : ℕ) : -3 ≤ fall r k ∧ fall r k ≤ 3 := by
  cases k with
  | zero => norm_num [fall]
  | succ k => rw [fall]; exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem saturate (x : ℝ) (h : -3 ≤ x ∧ x ≤ 3) : cell x 6 = 3 := by
  have a : 3 ≤ f x + 6 := by
    unfold f
    linarith [mul_nonneg (sq_nonneg (x+3)) (show 0 ≤ 6-x by linarith)]
  unfold cell clip
  rw [min_eq_left a,max_eq_right (by norm_num)]

theorem continuousFall (k : ℕ) : Continuous (fun r => fall r k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [fall,cell,clip,f]
    fun_prop

theorem floorSafe (k : ℕ) : safe true (fall (1/12) k) := by
  induction k with
  | zero => norm_num [fall,safe]
  | succ k ih => exact holdHigh _ _ ih (by norm_num)

def tuned (r : ℝ) (n : ℕ) :=
  1/12 ≤ r ∧ r ≤ 3 ∧ fall r n = -1/24 ∧ ∀ k < n, 0 < fall r k

theorem tune (n : ℕ) (hn : 0 < n) : ∃ r, tuned r n := by
  have a : fall 3 n ≤ -1/24 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [fall]
    unfold cell clip f
    refine max_le (by norm_num) (le_trans (min_le_right _ _) ?_)
    have h := bounded 3 k
    linarith [mul_nonneg (sq_nonneg (fall 3 k - 3)) (show 0 ≤ fall 3 k + 6 by linarith)]
  have b : -1/24 ≤ fall (1/12) n := by
    have u := floorSafe n
    simp [safe] at u
    linarith
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' (a := (1:ℝ)/12) (b := 3)
    (by norm_num) (continuousFall n).continuousOn (show (-1/24:ℝ) ∈ Set.Icc _ _ from ⟨a,b⟩)
  change fall r n = -1/24 at e
  refine ⟨r,hr.1,hr.2,e,?_⟩
  have stay (k : ℕ) (h : fall r k ≤ 0) : fall r (k+1) ≤ -1/12 := by
    have s := bounded r k
    have neg : f (fall r k) ≤ 0 := by
      unfold f
      have v : 0 ≤ 27 - (fall r k)^2 := by nlinarith [s.1,s.2]
      linarith [mul_nonpos_of_nonpos_of_nonneg h v]
    rw [fall]
    exact max_le (by norm_num) (le_trans (min_le_right _ _) (by linarith [hr.1]))
  intro k hk
  by_contra! u
  have after : ∀ m, k+1 ≤ m → fall r m ≤ -1/12 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact stay k u
    | succ m _ ih => exact stay m (by linarith)
  linarith [after n hk]

def scan (r : ℝ) (matchAt : ℕ → Prop) [DecidablePred matchAt] : ℕ → ℝ
  | 0 => 3
  | k+1 => cell (scan r matchAt k) (if matchAt k then -r else 6)

theorem suffix (r : ℝ) (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ∃ j ≤ m, scan r p m = fall r j ∧ (j = m ↔ ∀ k < m, p k) := by
  induction m with
  | zero => exact ⟨0,le_rfl,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨j,hj,e,u⟩ := ih
    rw [scan,e]
    by_cases h : p m
    · rw [ite_eq_left h]
      refine ⟨j+1,by omega,rfl,?_⟩
      rw [Nat.succ.injEq,u]
      constructor
      · intro w k hk
        by_cases t : k = m
        · exact t.symm ▸ h
        exact w k (by omega)
      · exact fun w k hk => w k (by omega)
    · rw [ite_eq_right h,saturate _ (bounded r j)]
      exact ⟨0,by omega,rfl,iff_of_false (by omega) (fun w => h (w m (by omega)))⟩

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → ZMod 2
def parity (x : Word n) := ∑ i, x i

def agrees (x y : Word n) (k : ℕ) : Prop := ∀ h : k < n, x ⟨k,h⟩ = y ⟨k,h⟩
instance (x y : Word n) : DecidablePred (agrees x y) := by
  intro k
  unfold agrees
  infer_instance

theorem loss (r : ℝ) (h : tuned r n) (x y : Word n) (m : ℕ) (hm : m ≤ n) :
    scan r (agrees x y) m ≤ 0 ↔ m = n ∧ x = y := by
  obtain ⟨j,hj,e,w⟩ := suffix r (agrees x y) m
  rw [e]
  constructor
  · intro bad
    have t : j = n := by
      by_contra ne
      exact (not_lt_of_ge bad) (h.2.2.2 j (by omega))
    refine ⟨by omega,?_⟩
    funext i
    exact w.mp (by omega) i.val (by omega) i.isLt
  · rintro ⟨rfl,rfl⟩
    have q := w.mpr (fun _ _ _ => rfl)
    rw [q,h.2.2.1]
    norm_num

theorem detector (r : ℝ) (h : tuned r n) (x : Word n) :
    (∃ y : Word n, parity y = 0 ∧ ∃ m ≤ n, scan r (agrees x y) m ≤ 0) ↔
      parity x = 0 := by
  constructor
  · rintro ⟨y,a,m,hm,v⟩
    rw [((loss r h x y m hm).mp v).2]
    exact a
  · intro a
    exact ⟨x,a,n,le_rfl,(loss r h x x n le_rfl).mpr ⟨rfl,rfl⟩⟩

def pulse (r : ℝ) (x y : Word n) (i : Fin n) := if x i = y i then -r else 6

theorem fullRead (r : ℝ) (h : tuned r n) (x z y : Word n)
    (e : pulse r x y = pulse r z y) : x = z := by
  funext i
  have a := congrFun e i
  unfold pulse at a
  have b := h.1
  split_ifs at a with u v w
  · exact u.trans v.symm
  · linarith
  · linarith
  · have t : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
    exact t _ _ _ u w

/-- A leaf of an adaptive sampling tree fixes some coordinates of the secret.
The predicate can be any function of those coordinates. -/
theorem equalLeaves (S : Finset (Fin n)) (small : S.card < n) (P : Word n → Prop)
    (locality : ∀ x y, (∀ i ∈ S, x i = y i) → (P x ↔ P y)) :
    Nat.card {x : Word n // P x ∧ parity x = 0} =
    Nat.card {x : Word n // P x ∧ parity x = 1} := by
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin n)).card by simpa)
  let d : Word n := fun j => if j = i then 1 else 0
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight d) ?_)
  intro x
  change P x ∧ parity x = 0 ↔ P (x+d) ∧ parity (x+d) = 1
  have eq := locality x (x+d) (by
    intro j hj
    have ne : j ≠ i := fun e => hi.2 (e ▸ hj)
    simp [d,ne])
  have plus : parity (x+d) = parity x + 1 := by
    simp [parity,Pi.add_apply,Finset.sum_add_distrib,d]
  rw [eq,plus]
  simp

/-- The accepting masks are exactly the accepted words. -/
theorem table (r : ℝ) (h : tuned r n) (allowed : Set (Word n)) (x : Word n) :
    (∃ y ∈ allowed, ∃ m ≤ n, scan r (agrees x y) m ≤ 0) ↔ x ∈ allowed := by
  constructor
  · rintro ⟨y,a,m,hm,v⟩
    rw [((loss r h x y m hm).mp v).2]
    exact a
  · intro a
    exact ⟨x,a,n,le_rfl,(loss r h x x n le_rfl).mpr ⟨rfl,rfl⟩⟩

/-- The latest response comes first. The observer may even request masks
outside the schedule. -/
abbrev Policy (n : ℕ) := List ℝ → Word n × Fin n
def trace (r : ℝ) (q : Policy n) (x : Word n) : List ℝ → Prop
  | [] => True
  | a :: t => trace r q x t ∧ pulse r x (q t).1 (q t).2 = a

def touched (q : Policy n) : List ℝ → Finset (Fin n)
  | [] => ∅
  | _ :: t => insert (q t).2 (touched q t)

theorem budget (q : Policy n) (t : List ℝ) : (touched q t).card ≤ t.length := by
  induction t with
  | nil => simp [touched]
  | cons a t ih =>
    rw [touched,List.length_cons]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)

theorem adaptive (r : ℝ) (q : Policy n) (t : List ℝ) (h : t.length < n) :
    Nat.card {x : Word n // trace r q x t ∧ parity x = 0} =
    Nat.card {x : Word n // trace r q x t ∧ parity x = 1} := by
  apply equalLeaves (touched q t) (lt_of_le_of_lt (budget q t) h)
  clear h
  intro x y eq
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [touched] at eq
    have tail := ih (fun i hi => eq i (Finset.mem_insert_of_mem hi))
    have now := eq (q t).2 (Finset.mem_insert_self _ _)
    simp only [trace,tail,pulse,now]

end
end DeepThought.RunLength
