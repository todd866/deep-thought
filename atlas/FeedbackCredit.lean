import Mathlib

namespace DeepThought.FeedbackCredit
open Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S]

-- The two incoming permutations are the inverses of the physical updates.
def mix (a b : S → ℝ) (i : S) := (a i + b i) / 2
def spread (p : S → ℝ) := (∑ i, ∑ j, |p i - p j|) / 2
def distance (a b : S → ℝ) := (∑ i, |a i - b i|) / 2
def reward (a b : S → ℝ) (read : S → Bool) :=
  (∑ i, if read i then b i - a i else a i - b i) / 2

theorem score_bound (a b : S → ℝ) (read : S → Bool) :
    |reward a b read| ≤ distance a b := by
  unfold reward distance
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  apply sum_le_sum
  intro i _
  cases read i <;> simp [abs_sub_comm]

theorem cross_sum (p : S → ℝ) (A B : Equiv.Perm S) :
    ∑ i, ∑ j, |p (A i) - p (B j)| = 2 * spread p := by
  have e : ∀ i, ∑ j, |p (A i) - p (B j)| = ∑ j, |p (A i) - p j| :=
    fun i => Equiv.sum_comp B (fun j => |p (A i) - p j|)
  simp_rw [e]
  rw [Equiv.sum_comp A (fun i => ∑ j, |p i - p j|)]
  unfold spread
  ring

-- The off-diagonal cost is paid for by the triangle inequality.
-- The diagonal leaves exactly the two conditional laws' discrepancy.
def gap (a b : S → ℝ) (i j : S) :=
  |a i - b j| + |b i - a j| - 2 * |mix a b i - mix a b j| -
    if i = j then 2 * |a i - b i| else 0

omit [Fintype S] in
theorem gap_pos (a b : S → ℝ) (i j : S) : 0 ≤ gap a b i j := by
  by_cases h : i = j
  · subst j
    simp [gap,abs_sub_comm]
    linarith
  rw [gap, ite_eq_right h, sub_zero, sub_nonneg, ← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
  rw [show 2 * (mix a b i - mix a b j) = (a i - b j) + (b i - a j) by unfold mix; ring]
  exact abs_add_le _ _

theorem account (p : S → ℝ) (A B : Equiv.Perm S) :
    let a := p ∘ A
    let b := p ∘ B
    spread (mix a b) + distance a b + (∑ i, ∑ j, gap a b i j) / 4 = spread p := by
  dsimp only
  unfold gap
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
  simp only [Function.comp_apply]
  rw [cross_sum p A B,cross_sum p B A]
  unfold spread distance
  simp only [Function.comp_apply]
  ring

theorem budget (p : S → ℝ) (A B : Equiv.Perm S) (read : S → Bool) :
    |reward (p ∘ A) (p ∘ B) read| + spread (mix (p ∘ A) (p ∘ B)) ≤ spread p := by
  have g : 0 ≤ ∑ i, ∑ j, gap (p ∘ A) (p ∘ B) i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => gap_pos _ _ i j
  have ac := account p A B
  dsimp only at ac
  linarith [score_bound (p ∘ A) (p ∘ B) read]

theorem spread_nonneg (p : S → ℝ) : 0 ≤ spread p := by
  unfold spread
  positivity

theorem ceiling (p : S → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    spread p ≤ Fintype.card S - (1:ℝ) := by
  have h : ∑ i, ∑ j, |p i - p j| ≤
      ∑ i, ∑ j, (p i + p j - if i = j then 2 * p i else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp
      linarith
    rw [ite_eq_right e,sub_zero]
    exact abs_sub_le_iff.mpr ⟨by linarith [hp j],by linarith [hp i]⟩
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mass] at h
  unfold spread
  linarith

theorem cumulative (p : ℕ → S → ℝ) (A B : ℕ → Equiv.Perm S) (read : ℕ → S → Bool)
    (law : ∀ t, p (t+1) = mix (p t ∘ A t) (p t ∘ B t)) (n : ℕ) :
    (∑ t ∈ range n, |reward (p t ∘ A t) (p t ∘ B t) (read t)|) + spread (p n) ≤
      spread (p 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,law n]
    linarith [budget (p n) (A n) (B n) (read n)]

theorem finite_credit (p : ℕ → S → ℝ) (A B : ℕ → Equiv.Perm S) (read : ℕ → S → Bool)
    (law : ∀ t, p (t+1) = mix (p t ∘ A t) (p t ∘ B t))
    (hp : ∀ i, 0 ≤ p 0 i) (mass : ∑ i, p 0 i = 1) (n : ℕ) :
    (∑ t ∈ range n, |reward (p t ∘ A t) (p t ∘ B t) (read t)|) ≤
      Fintype.card S - (1:ℝ) := by
  linarith [cumulative p A B read law n,spread_nonneg (p n),ceiling (p 0) hp mass]

-- A stationary state law implies no current-bit evidence even if every
-- hidden coordinate is observable. This says nothing about joint records.
theorem stationary (p : S → ℝ) (A B : Equiv.Perm S)
    (steady : mix (p ∘ A) (p ∘ B) = p) : p ∘ A = p ∧ p ∘ B = p := by
  have c := account p A B
  dsimp only at c
  rw [steady] at c
  have g : 0 ≤ ∑ i, ∑ j, gap (p ∘ A) (p ∘ B) i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => gap_pos _ _ i j
  unfold distance at c
  have same : p ∘ A = p ∘ B := by
    funext i
    have t : |(p ∘ A) i - (p ∘ B) i| ≤ ∑ j, |(p ∘ A) j - (p ∘ B) j| :=
      single_le_sum (f := fun j => |(p ∘ A) j - (p ∘ B) j|)
        (fun _ _ => abs_nonneg _) (mem_univ i)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  rw [same] at steady ⊢
  have e : p ∘ B = p := by
    funext i
    have a := congrFun steady i
    unfold mix at a
    linarith
  exact ⟨e,e⟩

-- A uniform preparation on K of the M possible states has spread M-K.
theorem flat (p : S → ℝ) (K : ℝ) (mass : ∑ i, p i = 1) (pos : 0 < K)
    (flatLaw : ∀ i, p i = 0 ∨ p i = 1 / K) : spread p = Fintype.card S - K := by
  have term (i j : S) :
      |p i - p j| = p i + p j - 2 * K * p i * p j := by
    rcases flatLaw i with a|a <;> rcases flatLaw j with b|b <;>
      rw [a,b] <;> simp [abs_of_pos pos]
    field_simp
    ring
  unfold spread
  simp only [term,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,mass,mul_one]
  ring

-- Paired observations have a different resource model. Each word acts
-- by a permutation, preserving the law of a uniform initial state.
def run (P : Bool → Equiv.Perm S) : List Bool → Equiv.Perm S
  | [] => Equiv.refl S
  | u :: w => (P u).trans (run P w)

theorem snapshot (P : Bool → Equiv.Perm S) (w : List Bool) (test : S → ℝ) :
    ∑ i, test (run P w i) = ∑ i, test i :=
  Equiv.sum_comp (run P w) test

omit [Fintype S] in
theorem pair_criterion (P : Bool → Equiv.Perm S) :
    (∃ d : S → S → Bool, ∀ i u, d i (P u i) = u) ↔ ∀ i, P false i ≠ P true i := by
  constructor
  · rintro ⟨d,ok⟩ i e
    have z := ok i false
    rw [e,ok i true] at z
    contradiction
  · intro h
    refine ⟨fun i j => decide (j = P true i),?_⟩
    intro i u
    cases u <;> simp [h i]

def bitPerm (b : Bool) : Equiv.Perm Bool where
  toFun x := xor x b
  invFun x := xor x b
  left_inv x := by cases x <;> cases b <;> rfl
  right_inv x := by cases x <;> cases b <;> rfl

theorem joint (x b : Bool) : xor x (bitPerm b x) = b := by cases x <;> cases b <;> rfl

-- A matched intervention can change the state forever while leaving
-- every single-time marginal unchanged under a uniform preparation.
omit [Fintype S] in
theorem intervention (P : Bool → Equiv.Perm S) (i : S) (w : List Bool) :
    run P (false :: w) i ≠ run P (true :: w) i ↔ P false i ≠ P true i := by
  change run P w (P false i) ≠ run P w (P true i) ↔ _
  exact not_congr (run P w).injective.eq_iff

def trace : Bool → List Bool → List Bool
  | x, [] => [x]
  | x, u :: w => x :: trace (bitPerm u x) w

theorem whole_record (x : Bool) (w : List Bool) :
    (trace x w).length = w.length + 1 ∧ (trace x w).head? = some x ∧
      (trace x w).getLast? = some (run bitPerm w x) ∧
      List.zipWith xor (trace x w) (trace x w).tail = w := by
  induction w generalizing x with
  | nil => simp [trace,run]
  | cons u w ih =>
    obtain ⟨sz,hd,last,out⟩ := ih (bitPerm u x)
    rw [trace]
    cases ht : trace (bitPerm u x) w with
    | nil => rw [ht] at hd; contradiction
    | cons y ys =>
      rw [ht] at sz hd last out
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst y
      refine ⟨?_,rfl,?_,?_⟩
      · simp only [List.length_cons] at *
        omega
      · simpa [run] using last
      · simpa [joint] using congrArg (List.cons u) out

-- Sharp family. The two matchings exchange alternating neighbouring pairs.
variable {m : ℕ}
abbrev Site (n : ℕ) := Fin (n+1)
def lo (i : Site m) : Site m := ⟨i.val - 1, by omega⟩
def hi (i : Site m) : Site m := ⟨min (i.val+1) m, by omega⟩
def hop (r : ℕ) (i : Site m) := if i.val % 2 = r then hi i else lo i

theorem bounce (r : ℕ) (hr : r ≤ 1) (i : Site m) : hop r (hop r i) = i := by
  apply Fin.ext
  unfold hop
  split_ifs <;> simp only [lo,hi] at * <;> omega

def pathPerm (n r : ℕ) (hr : r ≤ 1) : Equiv.Perm (Site n) where
  toFun := hop r
  invFun := hop r
  left_inv := bounce r hr
  right_inv := bounce r hr

abbrev evenSwap (n : ℕ) := pathPerm n 0 (by decide)
abbrev oddSwap (n : ℕ) := pathPerm n 1 (by decide)
def label (i : Site m) := decide (i.val % 2 = 0)
def step (p : Site m → ℝ) := mix (p ∘ evenSwap m) (p ∘ oddSwap m)
def gain (p : Site m → ℝ) := reward (p ∘ evenSwap m) (p ∘ oddSwap m) label

theorem neighbours (p : Site m → ℝ) (i : Site m) :
    step p i = (p (lo i) + p (hi i)) / 2 := by
  change (p (hop 0 i) + p (hop 1 i)) / 2 = _
  unfold hop
  split_ifs <;> first | omega | ring

theorem preserves_order (p : Site m → ℝ) (h : Antitone p) : Antitone (step p) := by
  intro i j le
  rw [neighbours,neighbours]
  have l := h (show lo i ≤ lo j from Nat.sub_le_sub_right le 1)
  have r := h (show hi i ≤ hi j from min_le_min_right m (Nat.add_le_add_right le 1))
  linarith

theorem gain_range (p : Site m → ℝ) : gain p = p 0 - p (Fin.last m) := by
  have term (i : Site m) :
      (if label i then p (oddSwap m i) - p (evenSwap m i)
       else p (evenSwap m i) - p (oddSwap m i)) = p (lo i) - p (hi i) := by
    change (if label i then p (hop 1 i) - p (hop 0 i)
       else p (hop 0 i) - p (hop 1 i)) = _
    simp only [label,decide_eq_true_eq,hop]
    split_ifs <;> first | rfl | omega
  have l (i : Fin m) : lo i.succ = i.castSucc := by ext; simp [lo]
  have r (i : Fin m) : hi i.castSucc = i.succ := by
    ext; simp only [hi,Fin.val_castSucc,Fin.val_succ]; omega
  have a : lo (0 : Site m) = 0 := by ext; simp [lo]
  have b : hi (Fin.last m) = Fin.last m := by ext; simp [hi]
  have sl : ∑ i : Site m, p (lo i) = p 0 + ∑ i : Fin m, p i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [l,a]
  have sr : ∑ i : Site m, p (hi i) = (∑ i : Fin m, p i.succ) + p (Fin.last m) := by
    rw [Fin.sum_univ_castSucc]
    simp only [r,b]
  unfold gain reward
  simp only [Function.comp_apply,term,sum_sub_distrib,sl,sr]
  linarith [Fin.sum_univ_succ p,Fin.sum_univ_castSucc p]

theorem crossing (i j : Site m) (lt : i < j) :
    evenSwap m i ≤ oddSwap m j ∧ oddSwap m i ≤ evenSwap m j := by
  change hop 0 i ≤ hop 1 j ∧ hop 1 i ≤ hop 0 j
  have hij : i.val < j.val := lt
  unfold hop
  split_ifs <;> simp only [Fin.le_def,lo,hi] <;> omega

theorem path_gap (p : Site m → ℝ) (h : Antitone p) (i j : Site m) :
    gap (p ∘ evenSwap m) (p ∘ oddSwap m) i j = 0 := by
  let a := p ∘ evenSwap m
  let b := p ∘ oddSwap m
  change gap a b i j = 0
  unfold gap
  have hm : Antitone (mix a b) := preserves_order p h
  rcases lt_trichotomy i j with lt|e|gt
  · obtain ⟨x,y⟩ := crossing i j lt
    rw [ite_eq_right lt.ne,abs_of_nonneg (sub_nonneg.mpr (show b j ≤ a i from h x)),
        abs_of_nonneg (sub_nonneg.mpr (show a j ≤ b i from h y)),
        abs_of_nonneg (sub_nonneg.mpr (hm lt.le))]
    unfold mix
    ring
  · subst j
    simp [abs_sub_comm]
    ring
  · obtain ⟨x,y⟩ := crossing j i gt
    rw [ite_eq_right gt.ne',abs_of_nonpos (sub_nonpos.mpr (show a i ≤ b j from h y)),
        abs_of_nonpos (sub_nonpos.mpr (show b i ≤ a j from h x)),
        abs_of_nonpos (sub_nonpos.mpr (hm gt.le))]
    unfold mix
    ring

theorem efficient (p : Site m → ℝ) (h : Antitone p) :
    spread (step p) + gain p = spread p := by
  have e : distance (p ∘ evenSwap m) (p ∘ oddSwap m) = gain p := by
    unfold distance gain reward
    congr 1
    apply sum_congr rfl
    intro i _
    have le : p (hi i) ≤ p (lo i) := h (by simp only [Fin.le_def,hi,lo]; omega)
    change |p (hop 0 i) - p (hop 1 i)| =
      if label i then p (hop 1 i) - p (hop 0 i) else p (hop 0 i) - p (hop 1 i)
    simp only [label,decide_eq_true_eq,hop]
    split_ifs <;> first | omega | exact abs_of_nonneg (sub_nonneg.mpr le) | rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
  have c := account p (evenSwap m) (oddSwap m)
  dsimp only at c
  rw [e] at c
  simpa only [step,path_gap p h,sum_const_zero,zero_div,add_zero] using c

def walk (p : Site m → ℝ) (t : ℕ) := (step^[t]) p
def total (p : Site m → ℝ) (n : ℕ) := ∑ t ∈ range n, gain (walk p t)

theorem walk_step (p : Site m → ℝ) (n : ℕ) : walk p (n+1) = step (walk p n) :=
  Function.iterate_succ_apply' step n p

theorem sorted (p : Site m → ℝ) (h : Antitone p) (n : ℕ) : Antitone (walk p n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [walk_step]; exact preserves_order _ ih

theorem spent (p : Site m → ℝ) (h : Antitone p) (n : ℕ) :
    total p n + spread (walk p n) = spread p := by
  induction n with
  | zero => simp [total,walk]
  | succ n ih =>
    unfold total at *
    rw [sum_range_succ,walk_step]
    linarith [efficient _ (sorted p h n)]

def rate (m : ℕ) : ℝ := 1 - 1 / ((m:ℝ)+1)^2

theorem rate_bounds (m : ℕ) : 0 ≤ rate m ∧ rate m < 1 := by
  unfold rate
  have hm : 1 ≤ ((m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hm))
  · exact sub_lt_self _ (by positivity)

theorem drops (p : Site m → ℝ) (h : Antitone p) :
    spread (step p) ≤ rate m * spread p := by
  have a : ∑ i, ∑ j, |p i - p j| ≤ ∑ _i : Site m, ∑ _j : Site m, gain p := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [gain_range,abs_sub_le_iff]
    have u := h (Fin.zero_le i)
    have v := h (Fin.zero_le j)
    have w := h (Fin.le_last i)
    have z := h (Fin.le_last j)
    constructor <;> linarith
  have l : spread p ≤ ((m:ℝ)+1)^2 * gain p := by
    have g := spread_nonneg p
    unfold spread at *
    simp only [sum_const,card_univ,nsmul_eq_mul,Site,Fintype.card_fin,Nat.cast_add,
      Nat.cast_one] at a
    linarith
  have k : spread p / ((m:ℝ)+1)^2 ≤ gain p :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [rate,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith [efficient p h]

theorem remaining (p : Site m → ℝ) (h : Antitone p) (n : ℕ) :
    spread (walk p n) ≤ rate m ^ n * spread p := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk_step,pow_succ',mul_assoc]
    exact (drops _ (sorted p h n)).trans (mul_le_mul_of_nonneg_left ih (rate_bounds m).1)

open Filter Topology

theorem sharp (p : Site m → ℝ) (h : Antitone p) :
    Tendsto (total p) atTop (𝓝 (spread p)) := by
  have w : Tendsto (fun n => spread (walk p n)) atTop (𝓝 0) := by
    have u := (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_bounds m).1
      (rate_bounds m).2).mul_const (spread p)
    rw [zero_mul] at u
    exact squeeze_zero (fun _ => spread_nonneg _) (remaining p h) u
  have e : total p = fun n => spread p - spread (walk p n) := by
    funext n
    linarith [spent p h n]
  rw [e]
  simpa using (tendsto_const_nhds (x := spread p)).sub w

def start (m : ℕ) (i : Site m) : ℝ := if i = 0 then 1 else 0

theorem full (m : ℕ) : spread (start m) = m := by
  have id (i j : Site m) :
      |start m i - start m j| = start m i + start m j -
        if i = j then 2 * start m i else 0 := by
    unfold start
    split_ifs <;> norm_num <;> grind
  have mass : ∑ i, start m i = 1 := by simp [start]
  unfold spread
  simp only [id,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,mass,Site,Fintype.card_fin,Nat.cast_add,
    Nat.cast_one]
  ring

theorem optimal (m : ℕ) : Tendsto (total (start m)) atTop (𝓝 (m:ℝ)) := by
  have h : Antitone (start m) := by
    intro i j e
    by_cases hz : j = 0
    · subst j
      exact le_of_eq (congrArg (start m) (le_antisymm e (Fin.zero_le i)).symm)
    · rw [start,ite_eq_right hz,start]
      split <;> norm_num
  simpa only [full] using sharp (start m) h

end
end DeepThought.FeedbackCredit
