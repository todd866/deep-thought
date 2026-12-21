import ParityEnergy
namespace DeepThought.ParityThermal
open DeepThought.RankParity DeepThought.ParityEnergy Real
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {C : Finset (I → Bool)}

def factor (β : ℝ) := (1+exp (-β))^2
def gibbs (C : Finset (I → Bool)) (A : Finset I) (β : ℝ) (f : (I → Bool) → ℝ) :=
  (∑ x, weight C A x β * f x) / ∑ x, weight C A x β

theorem pairedSum (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (f : (I → Bool) → ℝ) (i : I)
    (miss : ∀ x, f (RankParity.flip i x) = f x) :
    2 * (∑ x, weight C A x β * f x) = factor β * ∑ x, f x := by
  have reindex := Equiv.sum_comp (twice i).toPerm (fun x => weight C A x β * f x)
  rw [two_mul]
  conv_lhs => rhs; rw [← reindex]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change weight C A x β * f x + weight C A (RankParity.flip i x) β * f (RankParity.flip i x) = _
  rw [miss,thermal h full,thermal h full]
  by_cases hx : x ∈ C <;> simp [forced h full,hx,factor] <;> ring

theorem partition (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (i : I) :
    ∑ x, weight C A x β = (C.card:ℝ) * factor β := by
  have z := pairedSum h full A β (fun _ => 1) i (fun _ => rfl)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← full,
    Nat.cast_mul,Nat.cast_ofNat] at z
  linarith

theorem invisible (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (f : (I → Bool) → ℝ) (i : I)
    (miss : ∀ x, f (RankParity.flip i x) = f x) :
    gibbs C A β f = (∑ x, f x) / Fintype.card (I → Bool) := by
  have e := pairedSum h full A β f i miss
  have p : 0 < factor β := by unfold factor; positivity
  have n : 0 < C.card := by have := Fintype.card_pos (α := I → Bool); omega
  rw [gibbs,partition h full A β i,← full,Nat.cast_mul,Nat.cast_ofNat]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination (C.card:ℝ) * e

-- The omitted coordinate can depend on the observed transcript.
theorem transcript {T : Type} [DecidableEq T] (h : Detects C)
    (full : 2*C.card = Fintype.card (I → Bool)) (A : Finset I)
    (read : (I → Bool) → T) (t : T) (i : I)
    (skip : ∀ x, read x = t → read (RankParity.flip i x) = t) (β γ : ℝ) :
    gibbs C A β (fun x => if read x = t then 1 else 0) =
    gibbs C A γ (fun x => if read x = t then 1 else 0) := by
  let f := fun x => if read x = t then (1:ℝ) else 0
  have m (x) : f (RankParity.flip i x) = f x := by
    have e : read (RankParity.flip i x) = t ↔ read x = t :=
      ⟨fun w => by simpa only [twice i x] using skip _ w,skip x⟩
    simp [f,e]
  exact (invisible h full A β f i m).trans (invisible h full A γ f i m).symm

def signOf (C : Finset (I → Bool)) (x : I → Bool) : ℝ := if x ∈ C then 1 else -1

theorem globalMean (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (i : I) :
    gibbs C A β (signOf C) = ((1-exp (-β))/(1+exp (-β)))^2 := by
  have n : 0 < C.card := by have := Fintype.card_pos (α := I → Bool); omega
  have eq : (∑ x, weight C A x β * signOf C x) = (C.card:ℝ)*(1-exp (-β))^2 := by
    rw [← Finset.sum_add_sum_compl C]
    rw [Finset.sum_congr (s₂ := C) (g := fun _ => 1+exp (-β)^2) rfl
      (fun x hx => by simp [signOf,thermal h full,hx])]
    rw [Finset.sum_congr (s₂ := Cᶜ) (g := fun _ => -(2*exp (-β))) rfl
      (fun x hx => by simp [signOf,thermal h full,Finset.mem_compl.mp hx])]
    have c : Cᶜ.card = C.card := by rw [Finset.card_compl]; omega
    rw [Finset.sum_const,Finset.sum_const,c,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [gibbs,eq,partition h full A β i,factor,div_pow]
  exact mul_div_mul_left _ _ (by positivity)

-- Each branch chooses its next coordinate from all previous answers.
inductive Probe (I : Type) where
  | stop
  | ask (i : I) (next : Bool → Probe I)

omit [Fintype I] [DecidableEq I] in
def trace (x : I → Bool) : Probe I → List Bool
  | .stop => []
  | .ask i next => x i :: trace x (next (x i))

def used (x : I → Bool) : Probe I → Finset I
  | .stop => ∅
  | .ask i next => insert i (used x (next (x i)))

omit [Fintype I] in
theorem countUsed (x : I → Bool) (p : Probe I) : (used x p).card ≤ (trace x p).length := by
  induction p with
  | stop => simp [used,trace]
  | ask i next ih =>
    simp only [used,trace,List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (x i)) 1)

omit [Fintype I] in
theorem samePath (x y : I → Bool) (p : Probe I) (e : trace x p = trace y p) :
    used x p = used y p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    simp only [trace,List.cons.injEq] at e
    simp only [used,e.1]
    rw [ih (y i) (by simpa only [e.1] using e.2)]

omit [Fintype I] in
theorem skipFlip (x : I → Bool) (p : Probe I) (k : I) (miss : k ∉ used x p) :
    trace (RankParity.flip k x) p = trace x p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    simp only [used,Finset.mem_insert,not_or] at miss
    have e : RankParity.flip k x i = x i := by simp [RankParity.flip,Ne.symm miss.1]
    simp only [trace,e,ih (x i) miss.2]

theorem adaptive (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (p : Probe I) (t : List Bool) (short : t.length < Fintype.card I)
    (β γ : ℝ) :
    gibbs C A β (fun x => if trace x p = t then 1 else 0) =
    gibbs C A γ (fun x => if trace x p = t then 1 else 0) := by
  by_cases reach : ∃ y, trace y p = t
  · obtain ⟨y,rfl⟩ := reach
    have u := (countUsed y p).trans_lt short
    have miss : ∃ i, i ∉ used y p := by
      by_contra! allIn
      rw [Finset.eq_univ_of_forall allIn,Finset.card_univ] at u
      exact lt_irrefl _ u
    obtain ⟨i,hi⟩ := miss
    apply transcript h full A (fun x => trace x p) _ i _ β γ
    intro x e
    exact (skipFlip x p i (by rw [samePath x y p e]; exact hi)).trans e
  · push Not at reach
    simp [gibbs,reach]

theorem validProbability (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (i : I) :
    gibbs C A β (fun x => if x ∈ C then 1 else 0) =
      (1 + ((1-exp (-β))/(1+exp (-β)))^2)/2 := by
  rw [← globalMean h full A β i]
  have eq : (∑ x, weight C A x β * (if x ∈ C then (1:ℝ) else 0)) * 2 =
      (∑ x, weight C A x β) + ∑ x, weight C A x β * signOf C x := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ C <;> simp [signOf,hx]; ring
  have n : 0 < C.card := by have := Fintype.card_pos (α := I → Bool); omega
  have z : 0 < ∑ x, weight C A x β := by rw [partition h full A β i,factor]; positivity
  unfold gibbs
  field_simp
  linarith

theorem exampleRates (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (i : I) :
    gibbs C A 0 (fun x => if x ∈ C then 1 else 0) = 1/2 ∧
    gibbs C A (log 19) (fun x => if x ∈ C then 1 else 0) = 181/200 := by
  rw [validProbability h full A 0 i,validProbability h full A (log 19) i,
    exp_neg (log 19),exp_log (by norm_num : (0:ℝ) < 19)]
  norm_num
end
end DeepThought.ParityThermal
