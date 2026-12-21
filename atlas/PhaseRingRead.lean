import PhaseContrast
namespace DeepThought.PhaseRingRead
open DeepThought.PhaseSigns DeepThought.PhaseContrast DeepThought.PhaseMargin Real
noncomputable section

abbrev Ports := I → ℝ × ℝ
def power (x : Ports) := ∑ i, ((x i).1^2+(x i).2^2)
def layer (t : ℝ) (x : Ports) : Ports := fun i => turn t (x i)
def route (x : Ports) : Ports := fun i => ((x i).1,(x (i+1)).2)
def unroute (x : Ports) : Ports := fun i => ((x i).1,(x (i-1)).2)
def net (x : Ports) := layer (π/4) (route (layer (-(π/4)) x))
def back (x : Ports) := layer (π/4) (unroute (layer (-(π/4)) x))
def input (x : I → ℝ) : Ports := fun i => (x i,0)
def measure (p : Ports) (i : I) := (p i).1^2-(p i).2^2

theorem cancel (x : Ports) (t : ℝ) : layer (-t) (layer t x) = x := by
  funext i
  exact (rotation.2.2 t (x i)).1

theorem conserved (x : Ports) (t : ℝ) : power (layer t x) = power x := by
  apply Finset.sum_congr rfl
  intro i _
  exact (rotation.2.2 t (x i)).2

theorem network (x : Ports) :
    back (net x) = x ∧ net (back x) = x ∧ power (net x) = power x := by
  have a (y : Ports) : unroute (route y) = y := by funext i; simp [unroute,route]
  have b (y : Ports) : route (unroute y) = y := by funext i; simp [unroute,route]
  have c (y : Ports) : layer (π/4) (layer (-(π/4)) y) = y := by
    simpa only [neg_neg] using cancel y (-(π/4))
  have r (y : Ports) : power (route y) = power y := by
    simp only [power,route,Finset.sum_add_distrib]
    exact congrArg (fun z => (∑ i, (y i).1^2) + z) (Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => (y i).2^2))
  unfold back net
  rw [cancel,cancel,a,b,c,conserved,r,conserved]
  exact ⟨rfl,rfl,rfl⟩

theorem intensity (x : I → ℝ) (i : I) :
    measure (net (input x)) i = x i*x (i+1) := by
  change delta (turn (-(π/4)) (x i,0)).1 (turn (-(π/4)) (x (i+1),0)).2 = _
  rw [contrast]
  simp only [turn,cos_neg,sin_neg,cos_pi_div_four,sin_pi_div_four]
  linear_combination x i*x (i+1)/2*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

def parity (s : Pattern) (i : I) : Prop := s i = s (i+1)
instance (s : Pattern) (i : I) : Decidable (parity s i) := inferInstanceAs (Decidable (s i = s (i+1)))

theorem path (r : Pattern) (j : I) (same : ∀ i, i ≠ j → r i = r (i+1)) :
    ∀ i, r i = r (j+1) := by
  have run (n : Fin 8) : r (j+1+n) = r (j+1) := by
    induction n using Fin.induction with
    | zero => simp
    | succ i ih =>
      have ne : j+1+i.castSucc ≠ j := by
        rw [add_assoc]
        exact fun e => (show (1:I)+i.castSucc ≠ 0 by fin_cases i <;> decide)
          (add_left_cancel (e.trans (add_zero j).symm))
      rw [show (i.succ:I) = i.castSucc+1 by fin_cases i <;> decide,
        ← add_assoc,← same _ ne,ih]
  intro i
  simpa using run (i-(j+1))

theorem recover (s t : Pattern) (j : I)
    (same : ∀ i, i ≠ j → (parity s i ↔ parity t i)) :
    s = t ∨ s = fun i => !(t i) := by
  let r : Pattern := fun i => decide (s i = t i)
  have k := path r j (by
    intro i ne
    have q := same i ne
    unfold parity at q
    unfold r
    revert q
    generalize s i = A, s (i+1) = B, t i = C, t (i+1) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide)
  cases h : r (j+1)
  · right; funext i
    have e := (k i).trans h
    cases a : s i <;> cases b : t i <;> simp [r,a,b] at e ⊢
  · left; funext i
    exact of_decide_eq_true ((k i).trans h)

def scan (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) :=
  measure (net (input (sample H p s)))

theorem read (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) (i : I) :
    scan H p s i = if parity s i then H i p*H (i+1) p else -(H i p*H (i+1) p) := by
  unfold scan
  rw [intensity,sample_eq,sample_eq]
  cases a : s i <;> cases b : s (i+1) <;> simp [signed,parity,a,b]

theorem oneLoss {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)} (valid : Valid V H) :
    ∃ p, ∀ (j : I) (s t : Pattern) (y : I → ℝ),
      (∀ i, i ≠ j → |y i-scan H p s i| < 1/64) →
      (∀ i, i ≠ j → |y i-scan H p t i| < 1/64) →
      s = t ∨ s = fun i => !(t i) := by
  obtain ⟨p,h⟩ := allActive valid
  refine ⟨p,?_⟩
  intro j s t y a b
  apply recover s t j
  intro i ne
  have l := a i ne
  have r := b i ne
  rw [read,abs_lt] at l r
  have q : 1/64 ≤ |H i p*H (i+1) p| := by
    rw [abs_mul]; nlinarith [h i,h (i+1)]
  rw [le_abs] at q
  by_cases u : parity s i <;> by_cases v : parity t i <;> simp [u,v] at l r ⊢
  all_goals rcases q with q|q <;> linarith

theorem globalSign (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) :
    scan H p (fun i => !(s i)) = scan H p s := by
  funext i; rw [read,read]; by_cases h : s i = s (i+1) <;> simp [parity,h]

theorem ceiling (x : Ports) : (∑ i, |measure x i|) ≤ power x := by
  apply Finset.sum_le_sum
  intro i _
  unfold measure
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i).1,sq_nonneg (x i).2]

theorem balanced (x : I → ℝ) (h : ∀ i, |x i| = 1/8) :
    (∀ i, |measure (net (input x)) i| = 1/64) ∧
    (∀ y : Ports, power y = power (input x) → ∃ i, |measure y i| ≤ 1/64) := by
  constructor
  · intro i; rw [intensity,abs_mul,h,h]; norm_num
  intro y e
  by_contra! bad
  have q := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun i _ => bad i)
  have f := (ceiling y).trans_eq e
  have g : power (input x) = 1/8 := by
    have sq (i : I) : (x i)^2 = (1/8:ℝ)^2 := by rw [← sq_abs,h]
    norm_num [power,input,sq,I]
  rw [g] at f
  have j := q.trans_le f
  norm_num [I] at j
end
end DeepThought.PhaseRingRead
