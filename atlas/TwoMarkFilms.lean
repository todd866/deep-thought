import atlas.TwoMarkArrow

namespace DeepThought.TwoMarkFilms
open DeepThought.TwoMarkArrow Module
noncomputable section

-- none leaves a frame unobserved. A natural number in a schedule
-- counts blank frames, so the actual corresponding gap is one larger.
abbrev Film := List (Option Bool)
def blank (k : ℕ) : Film := List.replicate k none
def code : List ℕ → Film
  | [] => [some true]
  | i::l => some true :: (blank i ++ code l)

theorem snoc (l : List ℕ) (i : ℕ) :
    code (l ++ [i]) = code l ++ blank i ++ [some true] := by
  induction l with
  | nil => simp [code]
  | cons j l ih => simp [code,ih]

theorem reverse_code (l : List ℕ) : (code l).reverse = code l.reverse := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [code,ih,snoc,blank]

theorem code_length (l : List ℕ) : (code l).length = (l.map Nat.succ).sum + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [code,blank,ih]; omega

theorem decompose (w : Film) (h : some false ∉ w) :
    (∃ n, w = blank n) ∨ ∃ i l j, w = blank i ++ code l ++ blank j := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b w ih =>
    simp only [List.mem_cons,not_or] at h
    specialize ih h.2
    rcases b with _|(_|_)
    · rcases ih with ⟨n,rfl⟩ | ⟨i,l,j,rfl⟩
      · exact .inl ⟨n+1,by simp [blank,List.replicate_succ]⟩
      · exact .inr ⟨i+1,l,j,by simp [blank,List.replicate_succ]⟩
    · exact (h.1 rfl).elim
    · rcases ih with ⟨n,rfl⟩ | ⟨i,l,j,rfl⟩
      · exact .inr ⟨0,[],n,rfl⟩
      · exact .inr ⟨0,i::l,j,by simp [code,blank]⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (R : Reader V)

def gate (x : V) := R.f x • R.u + R.g x • R.v

def read : Film → V
  | [] => R.unit
  | none::l => R.T (read l)
  | some true::l => gate R (R.T (read l))
  | some false::l => R.T (read l) - gate R (R.T (read l))

def prob (w : Film) : ℝ := R.mean (read R w)

theorem subtract (l r : Film) :
    prob R (l ++ some false :: r) =
    prob R (l ++ none :: r) - prob R (l ++ some true :: r) := by
  unfold prob
  rw [← map_sub]
  apply congrArg R.mean
  induction l with
  | nil => rfl
  | cons b l ih =>
    rcases b with _|(_|_) <;> simp only [List.cons_append,read,ih,gate,map_sub,sub_smul] <;> abel

theorem skip (n : ℕ) (w : Film) : read R (blank n ++ w) = (R.T ^ n) (read R w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,← ih]
    simp [blank,List.replicate_succ,read]

theorem drop_last (w : Film) (n : ℕ) : read R (w ++ blank n) = read R w := by
  induction w with
  | nil =>
    rw [List.nil_append,← List.append_nil (blank n),skip,read,stable]
  | cons b w ih => rcases b with _|(_|_) <;> simp [read,ih]

theorem padding (n : ℕ) (w : Film) (k : ℕ) :
    prob R (blank n ++ w ++ blank k) = prob R w := by
  unfold prob
  rw [drop_last]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    simp [blank,List.replicate_succ,read,R.stat]

theorem read_code (l : List ℕ) :
    read R (code l) =
    chain (block R) (l.map Nat.succ) 0 0 • R.u +
    chain (block R) (l.map Nat.succ) 1 0 • R.v := by
  induction l with
  | nil => simp [chain,code,read,gate,R.steady,R.f1,R.g1]
  | cons i l ih =>
    rw [code,read,skip,← mul_apply_eq_comp,← pow_succ',ih,List.map_cons,prepend]
    simp [gate,Matrix.mul_apply,Fin.sum_univ_two,block,smul_eq_mul,mul_comm]

theorem prob_code (l : List ℕ) :
    prob R (code l) = hits (block R) (l.map Nat.succ) * R.mean R.u := by
  simp [prob,read_code,hits,R.contrast]

-- Inclusion-exclusion in both directions, preserving the span of the film.
theorem no_dark (w : Film) (h : some false ∉ w)
    (tests : ∀ l : List ℕ, (l.map Nat.succ).sum < w.length →
      hits (block R) (l.map Nat.succ) = hits (block R) (l.map Nat.succ).reverse) :
    prob R w = prob R w.reverse := by
  rcases decompose w h with ⟨n,rfl⟩ | ⟨i,l,j,rfl⟩
  · simp [blank]
  have e := tests l (by simp only [List.length_append,code_length]; omega)
  have rev (k : ℕ) : (blank k).reverse = blank k := by simp [blank]
  rw [List.reverse_append,List.reverse_append,rev,rev,reverse_code,← List.append_assoc,
    padding,padding,prob_code,prob_code,List.map_reverse,e]

theorem all_films (w : Film)
    (tests : ∀ l : List ℕ, (l.map Nat.succ).sum < w.length →
      hits (block R) (l.map Nat.succ) = hits (block R) (l.map Nat.succ).reverse) :
    prob R w = prob R w.reverse := by
  by_cases h : some false ∈ w
  · obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp h
    rw [eq] at tests ⊢
    have e (x : Option Bool) (ne : x ≠ some false) :
        prob R (l ++ x::r) = prob R (r.reverse ++ x::l.reverse) := by
      have t := all_films (l ++ x::r) (fun gaps fit =>
        tests gaps (by simpa only [List.length_append,List.length_cons] using fit))
      simpa using t
    rw [show (l ++ some false :: r).reverse = r.reverse ++ some false :: l.reverse by simp,
      subtract,subtract,e none (by decide),e (some true) (by decide)]
  · exact no_dark R w h tests
termination_by w.count (some false)
decreasing_by
  simp [eq,List.count_append,ne]

theorem local_certificate (w : Film)
    (test : ∀ i j, i + j < w.length →
      hits (block R) [i,j] = hits (block R) [j,i]) :
    prob R w = prob R w.reverse := by
  apply all_films
  intro l fit
  exact (finite_window (block R) _).mpr (fun i j bound =>
    test i j (lt_of_le_of_lt bound fit)) (l.map Nat.succ) le_rfl

-- This compares three *specified* frames. Other frames may have any values.
def three (i j : ℕ) : ℝ := prob R (code [i-1,j-1])

theorem three_hits (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    three R i j = hits (block R) [i,j] * R.mean R.u := by
  unfold three
  rw [prob_code]
  simp [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

variable [FiniteDimensional ℝ V]

theorem three_suffice (dim : 1 < finrank ℝ V) :
    (∀ w : Film, prob R w = prob R w.reverse) ↔
    (∀ i j, 0 < i → i < j → j ≤ finrank ℝ V - 2 → three R i j = three R j i) := by
  constructor
  · intro h i j _ _ _
    simpa only [reverse_code,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,three] using h (code [i-1,j-1])
  · intro h w
    apply all_films
    intro l _
    apply bounded_gaps R dim _ (l.map Nat.succ)
    intro i j a b c
    have t := h i j a b c
    rw [three_hits R i j a (by omega),three_hits R j i (by omega) a] at t
    exact mul_right_cancel₀ R.lit t

theorem witness (dim : 1 < finrank ℝ V) (w : Film) (skew : prob R w ≠ prob R w.reverse) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ finrank ℝ V - 2 ∧
      i + j + 1 ≤ 2 * finrank ℝ V - 4 ∧ three R i j ≠ three R j i := by
  have h : ¬ ∀ w : Film, prob R w = prob R w.reverse := fun e => skew (e w)
  rw [three_suffice R dim] at h
  push Not at h
  obtain ⟨i,j,a,b,c,e⟩ := h
  exact ⟨i,j,a,b,c,by omega,e⟩

-- A concrete stationary chain, with no detailed balance hypothesis.
-- The lamp is on at exactly i,j. A lamp of mass zero is constant a.s.
variable {X : Type*} [Fintype X] [DecidableEq X]

structure Lamp (S : Type*) [Fintype S] where
  P : S → S → ℝ
  π : S → ℝ
  i : S
  j : S
  apart : i ≠ j
  positive : 0 < π i + π j
  nonneg : ∀ x y, 0 ≤ P x y
  distribution : ∀ x, 0 ≤ π x
  norm : ∑ x, π x = 1
  rows : ∀ x, ∑ y, P x y = 1
  stationary : ∀ y, ∑ x, π x * P x y = π y

open Finset
variable (L : Lamp X)

def Lamp.step : Module.End ℝ (X → ℝ) where
  toFun v x := ∑ y, L.P x y * v y
  map_add' a b := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a b := by ext; simp [mul_sum,mul_left_comm]

def Lamp.average : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ x, L.π x * v x
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' a b := by simp [mul_sum,mul_left_comm]

open Lamp

omit [DecidableEq X] in
theorem Lamp.invariant (u : X → ℝ) : L.average (L.step u) = L.average u := by
  change ∑ x, L.π x * (∑ y, L.P x y * u y) = ∑ y, L.π y * u y
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,L.stationary]

def Lamp.delta (i : X) (x : X) : ℝ := if i = x then 1 else 0

theorem Lamp.mean_delta (i : X) : L.average (delta i) = L.π i := by
  change ∑ x, L.π x * (if i = x then 1 else 0) = L.π i
  simp

def Lamp.w := L.π L.i / (L.π L.i + L.π L.j)
def Lamp.difference : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f L.i - f L.j
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [mul_sub]

def Lamp.lens : Reader (X → ℝ) where
  T := L.step
  unit := fun _ => 1
  mean := L.average
  u := delta L.i + delta L.j
  v := (1-L.w) • delta L.i - L.w • delta L.j
  f := L.w • LinearMap.proj L.i + (1-L.w) • LinearMap.proj L.j
  g := L.difference
  steady := by ext x; change ∑ y, L.P x y * 1 = 1; simp [L.rows]
  stat := L.invariant
  norm := by change ∑ x, L.π x * 1 = 1; simp [L.norm]
  lit := by rw [map_add,mean_delta,mean_delta]; exact L.positive.ne'
  contrast := by
    rw [map_sub,map_smul,map_smul,mean_delta,mean_delta,smul_eq_mul,smul_eq_mul]
    unfold w
    have h := L.positive.ne'
    field_simp
    ring
  fu := by simp [delta,L.apart,Ne.symm L.apart]
  fv := by simp [delta,L.apart,Ne.symm L.apart]; ring
  gu := by simp [difference,delta,L.apart,Ne.symm L.apart]
  gv := by simp [difference,delta,L.apart,Ne.symm L.apart]
  f1 := by simp
  g1 := by simp [difference]

theorem Lamp.indicator (u : X → ℝ) (x : X) : gate L.lens u x =
    if x = L.i ∨ x = L.j then u x else 0 := by
  by_cases a : x = L.i
  · subst x; simp [gate,lens,difference,delta,L.apart,Ne.symm L.apart]; ring
  by_cases b : x = L.j
  · subst x; simp [gate,lens,difference,delta,L.apart,Ne.symm L.apart]; ring
  simp [gate,lens,delta,a,b,Ne.symm a,Ne.symm b]

-- The same probability computed by the ordinary recursion on state paths.
def Lamp.paths : Film → X → ℝ
  | [], _ => 1
  | b::s, x =>
    if b = none ∨ b = some (decide (x = L.i ∨ x = L.j))
    then ∑ y, L.P x y * paths s y else 0

theorem Lamp.paths_read (w : Film) : L.paths w = read L.lens w := by
  induction w with
  | nil => rfl
  | cons b s ih =>
    ext x
    have e : ∑ y, L.P x y * read L.lens s y = L.lens.T (read L.lens s) x := rfl
    rw [paths,ih,e]
    rcases b with _|(_|_) <;> by_cases h : x = L.i ∨ x = L.j <;>
      simp [read,indicator,h]

def Lamp.chance (w : Film) : ℝ := ∑ x, L.π x * L.paths w x

theorem Lamp.chance_eq (w : Film) : L.chance w = prob L.lens w := by
  unfold chance
  rw [paths_read]
  rfl

theorem Lamp.three_frame_witness (w : Film) (skew : L.chance w ≠ L.chance w.reverse) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ Fintype.card X - 2 ∧
      i + j + 1 ≤ 2 * Fintype.card X - 4 ∧
      L.chance (code [i-1,j-1]) ≠ L.chance (code [j-1,i-1]) := by
  have sz : 1 < Fintype.card X := Fintype.one_lt_card_iff.mpr ⟨L.i,L.j,L.apart⟩
  rw [chance_eq,chance_eq] at skew
  simpa only [chance_eq,three,Module.finrank_pi] using
    witness L.lens (by simpa only [Module.finrank_pi] using sz) w skew


end
end DeepThought.TwoMarkFilms
