import Mathlib
namespace DeepThought.SlipSwitch
open Finset
noncomputable section

def L (J : ℝ) (x y : ℤ) : ℝ :=
  (J-3)*((x:ℝ)*(x-1)+(y:ℝ)*(y-1)) + J*((x:ℝ)+y)*(x+y-1)+1-x-y

def raw (a b : ℝ) (x y : ℤ) := a*(1/3-(x:ℝ))^2 + b*(1-x-2*(y:ℝ))^2
def pot (x : ℤ) : ℝ := -3*(x:ℝ)^2+2*x

theorem identity (a b J : ℝ) (h : (b-a/3)*J = 4*b) (x y : ℤ) :
    2*raw a b x y = 5*a/9+b+(b-a/3)*(L J x y + pot x - pot y) := by
  unfold raw L pot
  linear_combination (-2*(x:ℝ)^2-2*(y:ℝ)^2-2*x*y+2*x+2*y)*h

private theorem gap (x : ℤ) : (0:ℝ) ≤ (x:ℝ)*(x-1) := by
  rcases le_or_gt x 0 with l|l
  · have h : (x:ℝ) ≤ 0 := by exact_mod_cast l
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
  · have h : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact mul_nonneg (by linarith) (by linarith)

variable {J : ℝ}
private theorem basic (h : 4 ≤ J) (x y : ℤ) :
    (x:ℝ)*(x-1)+y*(y-1)+4*((x:ℝ)+y)*(x+y-1)+1-x-y ≤ L J x y := by
  have g := gap (x+y)
  push_cast at g
  unfold L
  linarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (add_nonneg (gap x) (gap y)) g)]

theorem positive (h : 4 ≤ J) (x y : ℤ) : 0 ≤ L J x y := by
  have g := gap (x+y)
  push_cast at g
  nlinarith [basic h x y, gap x, gap y, sq_nonneg ((x:ℝ)+y-1)]

theorem costly (h : 4 ≤ J) (x y : ℤ) (hy : y ≠ 0) (bad : x ≠ 0 ∨ y ≠ 1) :
    2 ≤ L J x y := by
  by_cases hh : x+y = 1
  · have e : (x:ℝ)+y=1 := by exact_mod_cast hh
    have d : y ≠ 1 := by omega
    have t := gap (y-1)
    have u := gap (y+1)
    push_cast at t u
    rcases le_or_gt y 0 with q|q
    · have r : (y:ℝ) ≤ -1 := by exact_mod_cast (show y ≤ -1 by omega)
      nlinarith [basic h x y, gap x]
    · have r : (2:ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
      nlinarith [basic h x y, gap x]
  have g := gap (x+y-1)
  have f := gap (x+y)
  push_cast at g f
  rcases le_or_gt (x+y) 0 with q|q
  · have e : (x:ℝ)+y ≤ 0 := by exact_mod_cast q
    have r : 1 ≤ (y:ℝ)^2 := by
      rcases le_or_gt y 0 with l|l
      · have t : (y:ℝ) ≤ -1 := by exact_mod_cast (show y ≤ -1 by omega)
        nlinarith
      · have t : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
        nlinarith
    nlinarith [basic h x y, sq_nonneg (x:ℝ)]
  · have e : (2:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast (show 2 ≤ x+y by omega)
    nlinarith [basic h x y, gap x, gap y]

variable {n : ℕ} [NeZero n]
abbrev State (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)
def s : Equiv.Perm (Fin n) := Equiv.addRight 1
def cost (J : ℝ) (z : State n) :=
  ∑ i, (L J (z.1 i) (z.2 i) + L J (z.1 (s i)) (z.2 i))

theorem whole (a b J : ℝ) (h : (b-a/3)*J = 4*b) (z : State n) :
    2*(∑ i, (raw a b (z.1 i) (z.2 i) + raw a b (z.2 i) (z.1 (s i)))) =
    2*n*(5*a/9+b)+(b-a/3)*cost J z := by
  have symm (x y : ℤ) : L J x y = L J y x := by unfold L; ring
  rw [mul_sum]
  simp_rw [mul_add (2:ℝ) (raw _ _ _ _) _, identity a b J h]
  have swap (i : Fin n) := symm (z.2 i) (z.1 (s i))
  simp_rw [swap]
  unfold cost
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e := Equiv.sum_comp (s (n:=n)) (fun i => pot (z.1 i))
  rw [e]
  ring

def Move (u v : State n) :=
  (u.2 = v.2 ∧ ∃ i, ∀ j, j ≠ i → u.1 j = v.1 j) ∨
  (u.1 = v.1 ∧ ∃ i, ∀ j, j ≠ i → u.2 j = v.2 j)

def Reach (J B : ℝ) := Relation.ReflTransGen (fun u v : State n =>
  Move u v ∧ cost J u ≤ B ∧ cost J v ≤ B)

def start (n : ℕ) : State n := (fun _ => 1, fun _ => 0)
def finish (n : ℕ) : State n := (fun _ => 0, fun _ => 1)

private theorem nextval (hn : 2 ≤ n) (i : Fin n) :
    (s i).val = (i.val+1)%n := by
  change (i + 1 : Fin n).val = _
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem forced (h : 4 ≤ J) (x : ℤ) (a : L J x 0 < 4)
    (b : L J x 1 < 4) : x = 0 := by
  have l := basic h x 0
  have r := basic h x 1
  norm_num at l r
  by_contra ne
  rcases lt_or_gt_of_ne ne with t|t
  · have e : (x:ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
    nlinarith
  · have e : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    nlinarith

private theorem cell (h : 4 ≤ J) (z : State n) (i : Fin n) :
    L J (z.1 i) (z.2 i) + L J (z.1 (s i)) (z.2 i) ≤ cost J z :=
  single_le_sum (f:=fun j => L J (z.1 j) (z.2 j) + L J (z.1 (s j)) (z.2 j))
    (fun _ _ => add_nonneg (positive h _ _) (positive h _ _)) (mem_univ i)

theorem locked (hn : 2 ≤ n) (h : 4 ≤ J) {B : ℝ} (small : B < 4)
    {z : State n} (p : Reach J B (start n) z) : ∀ i, z.2 i = 0 := by
  induction p with
  | refl => exact fun _ => rfl
  | @tail u v _ step ih =>
    obtain ⟨mv, hu, hv⟩ := step
    rcases mv with ⟨e,_⟩|⟨e,_⟩
    · rw [← e]; exact ih
    intro i
    by_contra ne
    have a := cell h u i
    have b := cell h v i
    rw [ih, e] at a
    have one : v.2 i = 1 := by
      by_contra bad
      linarith [costly h (v.1 i) _ ne (Or.inr bad), costly h (v.1 (s i)) _ ne (Or.inr bad)]
    rw [one] at b
    have l := forced h (v.1 i) (by linarith [positive h (v.1 (s i)) 0])
      (by linarith [positive h (v.1 (s i)) 1])
    have r := forced h (v.1 (s i)) (by linarith [positive h (v.1 i) 0])
      (by linarith [positive h (v.1 i) 1])
    have d : i ≠ s i := by
      intro eq
      have t := nextval hn i
      rw [← eq] at t
      by_cases w : i.val+1 < n
      · rw [Nat.mod_eq_of_lt w] at t; omega
      · rw [show i.val+1=n by omega, Nat.mod_self] at t; omega
    have low := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,s i} : Finset (Fin n)))
      (f:=fun j => L J (v.1 j) 0) (fun _ _ _ => positive h _ _)
    rw [sum_pair d, l, r, show L J 0 0 = 1 by simp [L]] at low
    unfold cost at hu
    simp_rw [ih,e] at hu
    rw [sum_add_distrib, Equiv.sum_comp (s (n:=n)) (fun j => L J (v.1 j) 0)] at hu
    linarith

def front (n k m : ℕ) : State n :=
  (fun i => if i.val < k then 0 else 1, fun i => if i.val < m then 1 else 0)

omit [NeZero n] in
theorem front_count (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then (1:ℝ) else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e (i : Fin n) : (if i.val < k+1 then (1:ℝ) else 0) =
        (if i.val < k then 1 else 0) + (if i = (⟨k,hk⟩ : Fin n) then 1 else 0) := by
      simp only [Fin.ext_iff]
      split_ifs <;> first | norm_num; done | omega
    simp_rw [e]
    rw [sum_add_distrib, ih (by omega)]
    simp

theorem front_cost (hn : 2 ≤ n) (J : ℝ) (k m : ℕ) (hk : k ≤ n)
    (hm : m ≤ k) (ok : m < k ∨ m = 0 ∨ k = n) :
    cost J (front n k m) = 2*((k:ℝ)-m) := by
  let f := fun i : Fin n => if i.val < k then (1:ℝ) else 0
  let g := fun i : Fin n => if i.val < m then (1:ℝ) else 0
  have localcost (i : Fin n) :
      L J ((front n k m).1 i) ((front n k m).2 i) +
      L J ((front n k m).1 (s i)) ((front n k m).2 i) =
      f i + f (s i) - 2*g i := by
    by_cases hi : i.val < m
    · have h1 : i.val < k := by omega
      have h2 : (s i).val < k := by
        by_cases w : k = n
        · exact w.symm ▸ (s i).isLt
        rw [nextval hn, Nat.mod_eq_of_lt (show i.val+1 < n by omega)]
        omega
      norm_num [L, front, f, g, hi,h1,h2]
    · simp only [front, f,g, hi, ↓reduceIte]
      split_ifs <;> norm_num [L]
  unfold cost
  simp_rw [localcost]
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp (s (n:=n)) f, ← mul_sum,
    show ∑ i, f i = (k:ℝ) from front_count k hk,
    show ∑ i, g i = (m:ℝ) from front_count m (by omega)]
  ring

omit [NeZero n] in
private theorem remove (k m : ℕ) (hk : k < n) :
    Move (front n k m) (front n (k+1) m) := by
  refine Or.inl ⟨rfl, ⟨k,hk⟩, ?_⟩
  intro j hj
  simp only [ne_eq, Fin.ext_iff] at hj
  simp only [front]
  split_ifs <;> first | rfl | omega

omit [NeZero n] in
private theorem insertOne (k m : ℕ) (hm : m < n) :
    Move (front n k m) (front n k (m+1)) := by
  refine Or.inr ⟨rfl, ⟨m,hm⟩, ?_⟩
  intro j hj
  simp only [ne_eq, Fin.ext_iff] at hj
  simp only [front]
  split_ifs <;> first | rfl | omega

theorem sweep (hn : 2 ≤ n) (J : ℝ) (k : ℕ) (hk : k ≤ n) :
    Reach J 4 (start n) (front n k (k-1)) := by
  induction k with
  | zero =>
    have e : front n 0 (0-1) = start n := by simp [front,start]
    rw [e]; exact .refl
  | succ k ih =>
    have a := ih (by omega)
    have ca : cost J (front n k (k-1)) ≤ 4 := by
      rw [front_cost hn J _ _ (by omega) (by omega) (by omega)]
      have l : (k:ℝ) ≤ ↑(k-1)+1 := by exact_mod_cast (show k ≤ k-1+1 by omega)
      linarith
    have cb : cost J (front n (k+1) (k-1)) ≤ 4 := by
      rw [front_cost hn J _ _ hk (by omega) (by omega)]
      have l : (k:ℝ) ≤ ↑(k-1)+1 := by exact_mod_cast (show k ≤ k-1+1 by omega)
      push_cast; linarith
    have b : Reach J 4 (start n) (front n (k+1) (k-1)) :=
      .tail a ⟨remove k _ hk, ca, cb⟩
    cases k with
    | zero => exact b
    | succ k =>
      refine .tail b ⟨insertOne _ k (by omega), cb, ?_⟩
      rw [front_cost hn J _ _ hk (by omega) (by omega)]
      simp
      linarith

private theorem weaken {u v : State n} {B : ℝ} (big : 4 ≤ B)
    (p : Reach J 4 u v) : Reach J B u v := by
  induction p with
  | refl => exact .refl
  | tail _ t ih => exact .tail ih ⟨t.1, t.2.1.trans big, t.2.2.trans big⟩

theorem switch (hn : 2 ≤ n) (h : 4 ≤ J) (B : ℝ) :
    Reach J B (start n) (finish n) ↔ 4 ≤ B := by
  constructor
  · intro p
    by_contra! low
    have bad := locked hn h low p 0
    norm_num [finish] at bad
  intro big
  have a := sweep hn J n le_rfl
  have e : finish n = front n n n := by
    ext i <;> simp [finish,front]
  rw [e]
  have b : Reach J 4 (start n) (front n n n) := by
    refine .tail a ⟨?_, ?_, ?_⟩
    · have t := insertOne (n:=n) n (n-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at t
    · rw [front_cost hn J _ _ le_rfl (by omega) (by omega)]
      have l : (n:ℝ) ≤ ↑(n-1)+1 := by exact_mod_cast (show n ≤ n-1+1 by omega)
      linarith
    · rw [front_cost hn J _ _ le_rfl le_rfl (by omega)]
      norm_num
  exact weaken big b

theorem minima (h : 4 ≤ J) (z : State n) :
    cost J (start n) = 0 ∧ cost J (finish n) = 0 ∧ 0 ≤ cost J z := by
  refine ⟨?_, ?_, sum_nonneg fun _ _ => add_nonneg (positive h _ _) (positive h _ _)⟩
  · simp [cost,start,L]
  · simp [cost,finish,L]

def excess (a b : ℝ) (z : State n) :=
  (∑ i, (raw a b (z.1 i) (z.2 i) + raw a b (z.2 i) (z.1 (s i)))) - n*(5*a/9+b)

theorem barrier (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : a < 3*b) (E : ℝ) :
    Relation.ReflTransGen (fun u v : State n =>
      Move u v ∧ excess a b u ≤ E ∧ excess a b v ≤ E) (start n) (finish n)
      ↔ 2*(b-a/3) ≤ E := by
  let j := 4*b/(b-a/3)
  have pos : 0 < b-a/3 := by linarith
  have hj : 4 ≤ j := (le_div_iff₀ pos).mpr (by linarith)
  have mul : (b-a/3)*j = 4*b := by unfold j; rw [mul_comm, div_mul_cancel₀ _ pos.ne']
  have q (u : State n) : excess a b u ≤ E ↔ cost j u ≤ 2*E/(b-a/3) := by
    rw [le_div_iff₀ pos]
    unfold excess
    constructor <;> intro t <;> linarith [whole a b j mul u]
  simp_rw [q]
  rw [show (Relation.ReflTransGen _ (start n) (finish n)) ↔ _ from
    switch hn hj (2*E/(b-a/3)), le_div_iff₀ pos]
  constructor <;> intro t <;> linarith
end
end DeepThought.SlipSwitch
