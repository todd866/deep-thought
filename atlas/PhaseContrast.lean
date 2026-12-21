import PhaseSigns
namespace DeepThought.PhaseContrast
open DeepThought.PhaseSigns DeepThought.PhaseMargin Real
noncomputable section

abbrev Word := Fin 7 → Bool
def turn (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos t*p.1 + sin t*p.2,cos t*p.2 - sin t*p.1)
def delta (x y : ℝ) :=
  let p := turn (π/4) (x,y)
  p.1^2-p.2^2

theorem rotation :
    Continuous (fun p : ℝ × ℝ × ℝ => turn p.1 p.2) ∧
    (∀ p, turn 0 p = p) ∧
    ∀ t p, turn (-t) (turn t p) = p ∧
      (turn t p).1^2 + (turn t p).2^2 = p.1^2+p.2^2 := by
  refine ⟨by unfold turn; fun_prop,by simp [turn],?_⟩
  intro t p
  constructor
  · apply Prod.ext <;> simp [turn]
    · linear_combination p.1 * sin_sq_add_cos_sq t
    · linear_combination p.2 * sin_sq_add_cos_sq t
  · simp only [turn]
    linear_combination (p.1^2+p.2^2)*sin_sq_add_cos_sq t

theorem contrast (x y : ℝ) : delta x y = 2*x*y := by
  simp only [delta,turn,sin_pi_div_four,cos_pi_div_four]
  linear_combination x*y*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

def signed (b : Bool) (x : ℝ) := if b then -x else x
def observe (x : I → ℝ) (i : Fin 7) := delta (x 0) (x i.succ)
def report (x : I → ℝ) : Word := fun i => decide (0 < observe x i)
def sample (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) : I → ℝ :=
  fun i => flip H s i p

theorem relative (x y : ℝ) (a b : Bool) :
    delta (signed a x) (signed b y) = if a = b then delta x y else -delta x y := by
  cases a <;> cases b <;> simp [signed,contrast]

variable {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)}

theorem sample_eq (p : Domain) (s : Pattern) (i : I) :
    sample H p s i = signed (s i) (H i p) := by
  cases e : s i <;> simp [sample,PhaseSigns.flip,signed,e]

theorem read_eq (p : Domain) (s : Pattern) (i : Fin 7) :
    observe (sample H p s) i =
      if s 0 = s i.succ then delta (H 0 p) (H i.succ p) else -delta (H 0 p) (H i.succ p) := by
  unfold observe
  rw [sample_eq,sample_eq,relative]

theorem blind (p : Domain) (s : Pattern) :
    observe (sample H p (fun j => !(s j))) = observe (sample H p s) := by
  funext i
  rw [read_eq,read_eq]; simp

theorem strong {x y : ℝ} (hx : 1/8 ≤ |x|) (hy : 1/8 ≤ |y|) :
    1/32 ≤ |delta x y| := by
  rw [contrast,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

theorem allWords (h : Valid V H) :
    ∃ p, ∀ w : Word, ∃ s : Pattern, Valid V (flip H s) ∧
      ∀ i, if w i then 1/32 ≤ observe (sample H p s) i
                   else observe (sample H p s) i ≤ -(1/32) := by
  obtain ⟨p,hp⟩ := allActive h
  refine ⟨p,?_⟩
  intro w
  let s : Pattern := Fin.cases false (fun i => decide (w i ≠ decide (0 < delta (H 0 p) (H i.succ p))))
  refine ⟨s,invariant h s,?_⟩
  intro i
  have a := strong (hp 0) (hp i.succ)
  rw [read_eq]
  rw [le_abs] at a
  rcases a with pos|neg
  · have t : 0 < delta (H 0 p) (H i.succ p) := by linarith
    cases b : w i <;> simp [s,b,t] <;> linarith
  · have t : ¬0 < delta (H 0 p) (H i.succ p) := by linarith
    cases b : w i <;> simp [s,b,t] <;> linarith

theorem robust (h : Valid V H) :
    ∃ p, ∀ w : Word, ∃ s : Pattern, Valid V (flip H s) ∧
      ∀ readout : Fin 7 → ℝ, (∀ i, |readout i - observe (sample H p s) i| < 1/32) →
        (fun i => decide (0 < readout i)) = w := by
  obtain ⟨p,g⟩ := allWords h
  refine ⟨p,?_⟩
  intro w
  obtain ⟨s,v,e⟩ := g w
  refine ⟨s,v,?_⟩
  intro readout err
  funext i
  have l := abs_lt.mp (err i)
  have t := e i
  cases b : w i <;> simp [b] at t ⊢ <;> linarith

theorem bits {R : Type} [Fintype R] (h : Valid V H)
    (record : Pattern → R) (predict : R → Domain → Word)
    (ok : ∀ s p, predict (record s) p = report (sample H p s)) :
    128 ≤ Fintype.card R := by
  obtain ⟨p,g⟩ := robust h
  have full : Function.Surjective (fun r => predict r p) := by
    intro w
    obtain ⟨s,_,b⟩ := g w
    refine ⟨record s,?_⟩
    change predict (record s) p = w
    rw [ok]
    exact b (observe (sample H p s)) (by intro i; rw [sub_self,abs_zero]; norm_num)
  simpa [Word,Fintype.card_fun] using Fintype.card_le_of_surjective _ full

theorem relation (A B C D : Bool) (q : (A = C) ↔ (B = D)) :
    (A = B → C = D) ∧ (A ≠ B → C = !D) := by
  cases A <;> cases B <;> cases C <;> cases D <;> simp_all

theorem quotient (h : Valid V H) :
    ∃ p, ∀ s t : Pattern, observe (sample H p s) = observe (sample H p t) ↔
      s = t ∨ s = fun j => !(t j) := by
  obtain ⟨p,a⟩ := allActive h
  refine ⟨p,?_⟩
  intro s t
  constructor
  · intro e
    have same (i : Fin 7) : (s 0 = s i.succ) ↔ (t 0 = t i.succ) := by
      have d := congrFun e i
      rw [read_eq,read_eq] at d
      have q := strong (a 0) (a i.succ)
      by_cases l : s 0 = s i.succ <;> by_cases r : t 0 = t i.succ <;> simp [l,r] at d ⊢
      all_goals rw [le_abs] at q; rcases q with q|q <;> linarith
    by_cases b : s 0 = t 0
    · left; funext i
      exact Fin.cases b (fun j => (relation _ _ _ _ (same j)).1 b) i
    · right; funext i
      exact Fin.cases ((relation _ _ _ _ (show (s 0 = s 0) ↔ (t 0 = t 0) by simp)).2 b)
        (fun j => (relation _ _ _ _ (same j)).2 b) i
  · rintro (rfl|rfl)
    · rfl
    · exact blind p t
end
end DeepThought.PhaseContrast
