import LagContrast
namespace DeepThought.LagWidth
open DeepThought.LagContrast
noncomputable section

def history (x y : ℝ) := [x,y,-x,-y,0]
def rim (x y : ℝ) := max |x| |y| = 1
def fast (x y : ℝ) := response (1/2) (history x y)
def slow (x y : ℝ) := response (3/4) (history x y)
def target (x y : ℝ) := (fast x y,slow x y)
def width : ℝ := 7/160

theorem bag (x y : ℝ) : (history x y).Perm (history (-x) (-y)) := by
  simp only [history,neg_neg]
  exact (List.perm_append_comm (l₁ := [x,y]) (l₂ := [-x,-y])).append_right [0]

theorem coefficients (x y : ℝ) :
    fast x y = -3/16*x - 3/8*y ∧ slow x y = -63/256*x - 21/64*y := by
  simp [fast,slow,response,history]
  constructor <;> ring

theorem crossing (f : ℝ → ℝ) (h : Continuous f) (a : f (-1) * f 1 ≤ 0) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1, f t = 0 := by
  rcases mul_nonpos_iff.mp a with p|p
  · exact intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) h.continuousOn ⟨p.2,p.1⟩
  · exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) h.continuousOn ⟨p.1,p.2⟩

theorem collision (E : ℝ × ℝ → ℝ) (h : Continuous E) :
    ∃ x y, rim x y ∧ E (x,y) = E (-x,-y) := by
  let f := fun t : ℝ => E (t,1) - E (-t,-1)
  let g := fun t : ℝ => E (1,t) - E (-1,-t)
  by_cases a : f (-1) * f 1 ≤ 0
  · obtain ⟨x,hx,e⟩ := crossing f (by unfold f; fun_prop) a
    exact ⟨x,1,by simp [rim,max_eq_right (abs_le.mpr hx)],sub_eq_zero.mp e⟩
  · have b : g (-1) * g 1 ≤ 0 := by
      have e : g (-1) * g 1 = -(f (-1) * f 1) := by simp [f,g]; ring
      linarith
    obtain ⟨y,hy,e⟩ := crossing g (by unfold g; fun_prop) b
    exact ⟨1,y,by simp [rim,max_eq_left (abs_le.mpr hy)],sub_eq_zero.mp e⟩

def miss (x y : ℝ) (p : ℝ × ℝ) := dist (target x y) p

theorem lowerPair (x y : ℝ) (h : rim x y) (p : ℝ × ℝ) :
    width ≤ max (miss x y p) (miss (-x) (-y) p) := by
  by_contra! bad
  simp only [max_lt_iff,miss,Prod.dist_eq,target,Real.dist_eq,abs_lt,width,
    (coefficients _ _).1,(coefficients _ _).2] at bad
  have a : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have b : |y| < 1 := by rw [abs_lt]; constructor <;> linarith
  exact (max_lt a b).ne h

theorem lower (E : ℝ × ℝ → ℝ) (h : Continuous E) (D : ℝ → ℝ × ℝ) :
    ∃ x y, rim x y ∧ (history x y).Perm (history (-x) (-y)) ∧
      E (x,y) = E (-x,-y) ∧
      width ≤ max (miss x y (D (E (x,y)))) (miss (-x) (-y) (D (E (-x,-y)))) := by
  obtain ⟨x,y,a,b⟩ := collision E h
  refine ⟨x,y,a,bag x y,b,?_⟩
  rw [b]
  exact lowerPair _ _ a _

def encode (v : ℝ × ℝ) := v.2 + 37/60*v.1
def decode (u : ℝ) : ℝ × ℝ := (-3/8*u,-21/64*u)

theorem upper : Continuous encode ∧ Continuous decode ∧
    ∀ x y : ℝ, max |x| |y| ≤ 1 → miss x y (decode (encode (x,y))) ≤ width := by
  refine ⟨by unfold encode; fun_prop,by unfold decode; fun_prop,?_⟩
  intro x y h
  have a := abs_le.mp (le_trans (le_max_left _ _) h)
  simp only [miss,Prod.dist_eq,max_le_iff,target,decode,encode,Real.dist_eq,abs_le,
    (coefficients _ _).1,(coefficients _ _).2,width]
  constructor <;> constructor <;> linarith

theorem inverse (x y : ℝ) :
    x = 32/3 * fast x y - 256/21 * slow x y ∧
    y = -8 * fast x y + 128/21 * slow x y := by
  rw [(coefficients x y).1,(coefficients x y).2]
  constructor <;> ring

theorem sensitivity (x y a b : ℝ) :
    dist (target x y) (target a b) ≤ 147/256 * dist (x,y) (a,b) := by
  let d := dist (x,y) (a,b)
  have hx : |x-a| ≤ d := by simp [d,Prod.dist_eq,Real.dist_eq]
  have hy : |y-b| ≤ d := by simp [d,Prod.dist_eq,Real.dist_eq]
  have hd : 0 ≤ d := dist_nonneg
  rw [abs_le] at hx hy
  change _ ≤ 147/256 * d
  simp only [target,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le,
    (coefficients _ _).1,(coefficients _ _).2]
  constructor <;> constructor <;> linarith

theorem sampled (E : ℝ × ℝ → ℝ) (h : Continuous E) (D : ℝ → ℝ × ℝ)
    (S : Finset (ℝ × ℝ)) (obs : ℝ × ℝ → ℝ × ℝ) (δ η L ε : ℝ) (pos : 0 ≤ L)
    (net : ∀ x y, rim x y → ∃ p ∈ S, dist (x,y) p ≤ δ)
    (noise : ∀ p ∈ S, dist (target p.1 p.2) (obs p) ≤ η)
    (smooth : ∀ p q, dist (D (E p)) (D (E q)) ≤ L * dist p q)
    (fit : ∀ p ∈ S, dist (obs p) (D (E p)) ≤ ε) :
    width ≤ ε + η + (L+147/256)*δ := by
  have t (x y : ℝ) (hr : rim x y) : miss x y (D (E (x,y))) ≤ ε + η + (L+147/256)*δ := by
    obtain ⟨p,hp,d⟩ := net x y hr
    have a := sensitivity x y p.1 p.2
    have b := smooth (x,y) p
    have c := dist_triangle (target x y) (target p.1 p.2) (D (E (x,y)))
    have e := dist_triangle (target p.1 p.2) (obs p) (D (E (x,y)))
    have g := dist_triangle (obs p) (D (E p)) (D (E (x,y)))
    rw [dist_comm (D (E p))] at g
    unfold miss
    linarith [noise p hp,fit p hp,mul_le_mul_of_nonneg_left d pos]
  obtain ⟨x,y,hr,_,_,a⟩ := lower E h D
  exact a.trans (max_le (t x y hr) (t (-x) (-y) (by simpa [rim] using hr)))

/-- The observations need not come from a specified lag model. -/
theorem observed {β : Type} [MetricSpace β]
    (E : ℝ × ℝ → ℝ) (h : Continuous E) (D : ℝ → β)
    (S : Finset (ℝ × ℝ)) (obs : ℝ × ℝ → β) (δ L ε : ℝ) (pos : 0 ≤ L)
    (net : ∀ x y, rim x y → ∃ p ∈ S, dist (x,y) p ≤ δ)
    (smooth : ∀ p q, dist (D (E p)) (D (E q)) ≤ L * dist p q)
    (fit : ∀ p ∈ S, dist (obs p) (D (E p)) ≤ ε ∧
      dist (obs (-p)) (D (E (-p))) ≤ ε) :
    ∃ p ∈ S, dist (obs p) (obs (-p)) ≤ 2*(ε + L*δ) := by
  obtain ⟨x,y,hr,e⟩ := collision E h
  obtain ⟨p,hp,d⟩ := net x y hr
  let q : ℝ × ℝ := (x,y)
  have eq : E q = E (-q) := e
  have bound (u v : ℝ × ℝ) (a : dist u v ≤ δ)
      (b : dist (obs v) (D (E v)) ≤ ε) : dist (obs v) (D (E u)) ≤ ε + L*δ := by
    refine (dist_triangle _ (D (E v)) _).trans (add_le_add b ?_)
    rw [dist_comm]
    exact (smooth u v).trans (mul_le_mul_of_nonneg_left a pos)
  have a := bound q p d (fit p hp).1
  have b := bound (-q) (-p) (by rw [dist_neg_neg]; exact d) (fit p hp).2
  rw [← eq,dist_comm] at b
  exact ⟨p,hp,(dist_triangle _ (D (E q)) _).trans (by linarith)⟩

end
end DeepThought.LagWidth
