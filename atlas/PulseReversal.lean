import Mathlib

namespace DeepThought.PulseReversal
open Finset
noncomputable section

-- A binary stationary word law is reversible as soon as it is
-- reversible between pulses. The other endpoint cases follow by
-- marginalisation. No Markov assumption enters this first step.
abbrev Film := List Bool

def consistent (P : Film → ℝ) :=
  (∀ w, P (false :: w) + P (true :: w) = P w) ∧
  (∀ w, P (w ++ [false]) + P (w ++ [true]) = P w)

def closedSymmetry (P : Film → ℝ) :=
  ∀ w : Film, P (true :: (w ++ [true])) = P (true :: (w.reverse ++ [true]))

theorem endpoints (P : Film → ℝ) (balance : consistent P) (closed : closedSymmetry P)
    (w : Film) (a b : Bool)
    (short : ∀ u : Film, u.length < w.length+2 → P u = P u.reverse) :
    P (a :: (w ++ [b])) = P (b :: (w.reverse ++ [a])) := by
  let diff := fun i j => P (i :: (w ++ [j])) - P (j :: (w.reverse ++ [i]))
  have row (i : Bool) : diff i false + diff i true = 0 := by
    have p := balance.2 (i :: w)
    have q := balance.1 (w.reverse ++ [i])
    have r := short (i :: w) (by simp)
    simp only [List.cons_append,List.reverse_cons] at p r
    unfold diff
    linarith only [p,q,r]
  have col (j : Bool) : diff false j + diff true j = 0 := by
    have p := balance.1 (w ++ [j])
    have q := balance.2 (j :: w.reverse)
    have r := short (w ++ [j]) (by simp)
    simp only [List.cons_append,List.reverse_append,List.reverse_singleton,List.nil_append] at q r
    unfold diff
    linarith only [p,q,r]
  have z : diff true true = 0 := sub_eq_zero.mpr (closed w)
  apply sub_eq_zero.mp
  change diff a b = 0
  cases a <;> cases b <;> linarith only [row true,row false,col true,z]

theorem whole_movie (P : Film → ℝ) (balance : consistent P) (closed : closedSymmetry P)
    (w : Film) : P w = P w.reverse := by
  suffices k : ∀ n : ℕ, ∀ u : Film, u.length = n → P u = P u.reverse from k _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_|⟨a,u⟩) rfl
    · rfl
    cases u using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b =>
      rw [List.reverse_cons,List.reverse_append,List.reverse_singleton,List.singleton_append,
          List.cons_append]
      apply endpoints P balance closed
      intro w lt
      apply ih w.length _ w rfl
      simp; omega

-- A finite Markov chain. The transition matrix need not satisfy
-- detailed balance. Only the distinguished state emits true.
variable {X : Type*} [Fintype X] [DecidableEq X]
variable (K : X → X → ℝ) (z : X)

def law : Film → X → ℝ
  | [], _ => 1
  | b::w, x => if b = decide (x = z) then ∑ y, K x y * law w y else 0

def weight (π : X → ℝ) (w : Film) : ℝ := ∑ x, π x * law K z w x

theorem right_conservation (rows : ∀ x, ∑ y, K x y = 1) (w : Film) (x : X) :
    law K z (w ++ [false]) x + law K z (w ++ [true]) x = law K z w x := by
  induction w generalizing x with
  | nil =>
    by_cases h : x = z <;> simp [law,h,rows]
  | cons b w ih =>
    simp only [List.cons_append,law]
    split
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [← mul_add,ih y]
    · exact zero_add _

theorem stationarity (π : X → ℝ) (rows : ∀ x, ∑ y, K x y = 1)
    (stat : ∀ y, ∑ x, π x * K x y = π y) : consistent (weight K z π) := by
  constructor
  · intro w
    have drop (x : X) : law K z (false::w) x + law K z (true::w) x =
        ∑ y, K x y * law K z w y := by
      by_cases h : x = z <;> simp [law,h]
    simp only [weight,← sum_add_distrib,← mul_add,drop,mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul,stat]
  · intro w
    unfold weight
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [← mul_add,right_conservation K z rows]

-- Every pulse resets the hidden state to the same known value.
theorem split_at_hit (rows : ∀ x, ∑ y, K x y = 1) (l r : Film) (x : X) :
    law K z (l ++ (true :: r)) x =
      law K z (l ++ [true]) x * law K z (true::r) z := by
  induction l generalizing x with
  | nil =>
    by_cases e : x = z
    · subst x
      simp [law,rows]
    · simp [law,e]
  | cons b l ih =>
    simp only [List.cons_append,law]
    split
    · rw [sum_mul]
      refine sum_congr rfl ?_
      intro y _
      rw [ih,mul_assoc]
      simp [law]
    · simp

theorem plain (u : Film) (h : true ∉ u) : u = List.replicate u.length false := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp at h
    rw [List.length_cons,List.replicate_succ,← ih h.2,h.1]

-- Factor at any interior pulse. Both shorter pieces are symmetric
-- by induction, and their scalar weights commute.
theorem marked_reverse (rows : ∀ x, ∑ y, K x y = 1) (w : Film) :
    law K z (true :: (w ++ [true])) z = law K z (true :: (w.reverse ++ [true])) z := by
  suffices aux : ∀ n : ℕ, ∀ u : Film, u.length = n →
      law K z (true :: (u ++ [true])) z = law K z (true :: (u.reverse ++ [true])) z from
    aux _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u len
    by_cases e : true ∈ u
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem e
      have a := ih l.length (by simp at len; omega) l rfl
      have b := ih r.length (by simp at len; omega) r rfl
      have split (s t : Film) :
          law K z (true :: ((s ++ true :: t) ++ [true])) z =
            law K z (true :: (s ++ [true])) z * law K z (true :: (t ++ [true])) z := by
        simpa only [List.cons_append,List.append_assoc] using
          split_at_hit K z rows (true::s) (t ++ [true]) z
      have rev : (l ++ true :: r).reverse = r.reverse ++ true :: l.reverse := by simp
      rw [rev,split,split,a,b,mul_comm]
    · have sym : u.reverse = u := by
        rw [plain u e,List.reverse_replicate]
      rw [sym]

theorem stationary_movie (π : X → ℝ) (rows : ∀ x, ∑ y, K x y = 1)
    (stat : ∀ y, ∑ x, π x * K x y = π y) (w : Film) :
    weight K z π w = weight K z π w.reverse := by
  apply whole_movie _ (stationarity K z π rows stat)
  intro u
  unfold weight
  refine sum_congr rfl ?_
  intro x _
  by_cases e : x = z
  · subst x; rw [marked_reverse K z rows u]
  · simp [law,e]

-- A movie is drawn from the chain started at z, then shown in one
-- of two equally likely orientations. The end labels are sufficient.
def firstHit (w : Film) : Bool := w.headD false

theorem impossible_start (w : Film) (ne : w ≠ []) (h : firstHit w = false) :
    law K z w z = 0 := by
  cases w with
  | nil => contradiction
  | cons b l => cases b <;> simp_all [firstHit,law]

theorem tie (rows : ∀ x, ∑ y, K x y = 1) (w : Film)
    (a : firstHit w = true) (b : firstHit w.reverse = true) :
    law K z w z = law K z w.reverse z := by
  cases w with
  | nil => rfl
  | cons i w =>
    have ti : i = true := a
    subst i
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton v j =>
      simp [firstHit] at b
      subst j
      simpa using marked_reverse K z rows v

theorem nonneg (h : ∀ x y, 0 ≤ K x y) (w : Film) (x : X) : 0 ≤ law K z w x := by
  induction w generalizing x with
  | nil => simp [law]
  | cons b w ih =>
    rw [law]
    split
    · exact sum_nonneg fun y _ => mul_nonneg (h _ _) (ih y)
    · exact le_rfl

def score (g : Film → Bool) (w : Film) :=
  if g w then law K z w z else law K z w.reverse z

theorem optimal (h : ∀ x y, 0 ≤ K x y) (rows : ∀ x, ∑ y, K x y = 1)
    (g : Film → Bool) (w : Film) (ne : w ≠ []) : score K z g w ≤ score K z firstHit w := by
  have nr : w.reverse ≠ [] := by simpa using ne
  unfold score
  cases a : firstHit w with
  | false =>
    rw [impossible_start K z w ne a]
    cases g w <;> simp [nonneg K z h]
  | true =>
    cases b : firstHit w.reverse with
    | false =>
      rw [impossible_start K z _ nr b]
      cases g w <;> simp [nonneg K z h]
    | true => simp [tie K z rows w a b]

theorem overlap (rows : ∀ x, ∑ y, K x y = 1) (w : Film) (ne : w ≠ []) :
    score K z firstHit w + (if firstHit w.reverse then law K z w z else 0) =
      law K z w z + law K z w.reverse z := by
  have nr : w.reverse ≠ [] := by simpa using ne
  unfold score
  cases a : firstHit w with
  | false => simp [impossible_start K z w ne a]
  | true =>
    cases b : firstHit w.reverse with
    | false => simp [impossible_start K z w.reverse nr b]
    | true => simp [tie K z rows w a b]

-- If W contains the supported words and their reverses, the right side
-- is twice the total mass. The second sum counts final hits, including
-- all non-palindromic ties between the two orientations.
theorem accuracy (rows : ∀ x, ∑ y, K x y = 1) (W : Finset Film)
    (ne : ∀ w ∈ W, w ≠ []) (rev : ∀ w ∈ W, w.reverse ∈ W) :
    (∑ w ∈ W, score K z firstHit w) +
      (∑ w ∈ W, if firstHit w.reverse then law K z w z else 0) =
      2 * ∑ w ∈ W, law K z w z := by
  rw [← sum_add_distrib,sum_congr rfl (fun w hw => overlap K z rows w (ne w hw)),
      sum_add_distrib,two_mul]
  congr 1
  exact sum_bij' (fun w _ => w.reverse) (fun w _ => w.reverse) rev rev
    (fun w _ => List.reverse_reverse w) (fun w _ => List.reverse_reverse w) (fun _ _ => rfl)

-- Fair independent choices of two permutations preserve the uniform
-- phase law. A constant factor of 1/card X normalises these weights.
def fair (f g : Equiv.Perm X) (x y : X) : ℝ :=
  (if f x = y then 1/2 else 0) + (if g x = y then 1/2 else 0)

theorem fair_rows (f g : Equiv.Perm X) (x : X) : ∑ y, fair f g x y = 1 := by
  simp [fair,sum_add_distrib]
  norm_num

theorem fair_cols (f g : Equiv.Perm X) (y : X) : ∑ x, fair f g x y = 1 := by
  have e (p : Equiv.Perm X) (x : X) : p x = y ↔ x = p.symm y := by
    constructor
    · intro h; rw [← h,Equiv.symm_apply_apply]
    · intro h; rw [h,Equiv.apply_symm_apply]
  simp only [fair,sum_add_distrib,e]
  simp
  norm_num

theorem two_permutations (f g : Equiv.Perm X) (w : Film) :
    weight (fair f g) z (fun _ => 1) w = weight (fair f g) z (fun _ => 1) w.reverse := by
  apply stationary_movie _ z _ (fair_rows f g) _ w
  intro y
  simp only [one_mul]
  exact fair_cols f g y

end

-- H = 4. The active phases are 0,1,2,3 and 4 denotes waiting.
def step4 (b : Bool) (i : Fin 5) : Fin 5 :=
  if b then ![1,2,3,4,0] i else ![1,2,3,0,4] i

def pair4 (i : Fin 5) : Bool := i == 0 || i == 1
def split4 (i : Fin 5) : Bool := i == 1 || i == 4

theorem injective4 : ∀ (b : Bool) (i j : Fin 5), step4 b i = step4 b j → i = j := by
  decide

theorem equal_rate4 : (univ.filter (fun i => pair4 i = true)).card = 2 ∧
    (univ.filter (fun i => split4 i = true)).card = 2 := by decide

theorem consecutive4 : ∀ (b : Bool) (i : Fin 5),
    pair4 (step4 b i) = ((i == 0) || (step4 b i == 0)) := by decide

abbrev Trial := Fin 5 × Bool × Bool × Bool

def frames4 (d : Fin 5 → Bool) (q : Trial) : Film :=
  let i := q.1
  let j := step4 q.2.1 i
  let k := step4 q.2.2.1 j
  [d i, d j, d k, d (step4 q.2.2.2 k)]

def tally4 (d : Fin 5 → Bool) (w : Film) : ℕ :=
  (univ.filter (fun q : Trial => frames4 d q = w)).card

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem four_frame_counts :
    tally4 split4 [false,false,true,false] = 6 ∧
    tally4 split4 [false,true,false,false] = 8 ∧
    tally4 split4 [true,false,true,false] = 4 ∧
    tally4 split4 [false,true,false,true] = 2 := by decide

end DeepThought.PulseReversal
