import GlobalFisher
noncomputable section
namespace DeepThought.CurvatureChannel
open GlobalFisher Real

def P (a b : ℝ) := (cos a ^ 2 + cos b ^ 2)/8
def Q (a b : ℝ) := (sin a ^ 2 + sin b ^ 2)/8
def R (a b : ℝ) := (cos a*sin a + cos b*sin b)/8

theorem trace (a b : ℝ) : P a b + Q a b = 1/4 := by
  unfold P Q
  linarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

theorem area (a b : ℝ) : P a b * Q a b - R a b ^ 2 = sin (b-a)^2/64 := by
  unfold P Q R
  rw [sin_sub]
  ring

theorem good (a b : ℝ) : valid (P a b) (Q a b) (R a b) := by
  refine ⟨by unfold P; positivity,by unfold Q; positivity,?_⟩
  linarith [area a b,sq_nonneg (sin (b-a))]

def negative (a b D : ℝ) := ∃ x y : ℝ, x^2+y^2 ≤ D ∧
  curvature (family (P a b) (Q a b) (R a b)) x y < 0

theorem disk (a b D : ℝ) (hd : 0 ≤ D) :
    negative a b D ↔ 24 < D*sin (b-a)^2 := by
  constructor
  · rintro ⟨x,y,h,k⟩
    rw [globalSign (good a b),area] at k
    linarith [trace a b,mul_le_mul_of_nonneg_right h (sq_nonneg (sin (b-a)))]
  · intro k
    refine ⟨√D,0,?_,?_⟩
    · rw [Real.sq_sqrt hd]; simp
    · rw [globalSign (good a b),area,Real.sq_sqrt hd]
      linarith [trace a b]

abbrev Angle := Set.Icc (0:ℝ) (π/6)
def question (a b : Angle) := negative a.val (π/6+b.val) 96

theorem comparison (a b : Angle) : question a b ↔ a.val < b.val := by
  obtain ⟨al,ah⟩ := a.property
  obtain ⟨bl,bh⟩ := b.property
  let t := π/6+b.val-a.val
  have ht : t ∈ Set.Icc (-(π/2)) (π/2) := by
    unfold t
    constructor <;> linarith [pi_pos]
  have hz : π/6 ∈ Set.Icc (-(π/2)) (π/2) := by constructor <;> linarith [pi_pos]
  have pos : 0 ≤ sin t := Real.sin_nonneg_of_nonneg_of_le_pi
    (by unfold t; linarith) (by unfold t; linarith [pi_pos])
  rw [question,disk _ _ _ (by norm_num)]
  change 24 < 96*sin t ^ 2 ↔ _
  have e := Real.strictMonoOn_sin.lt_iff_lt hz ht
  rw [Real.sin_pi_div_six] at e
  have u : π/6 < t ↔ a.val < b.val := by unfold t; constructor <;> intro h <;> linarith
  rw [← u,← e]
  constructor
  · intro h; by_contra! bad; nlinarith
  · intro h; nlinarith

/-- A complete deterministic transcript together with the answer partitions
    inputs into rectangles. Equal diagonal records force a shared cross record. -/
def rectangles {I T : Type} (t : I → I → T) :=
  ∀ i j, t i i = t j j → t i j = t i i

theorem diagonal {I T : Type} [LinearOrder I] (t : I → I → T) (read : T → Prop)
    (rect : rectangles t) (ok : ∀ i j, read (t i j) ↔ i < j) :
    Function.Injective (fun i => t i i) := by
  have sep (i j : I) (lt : i < j) (h : t i i = t j j) : False := by
    have y := (ok i j).mpr lt
    rw [rect i j h] at y
    exact (lt_irrefl i) ((ok i i).mp y)
  intro i j h
  rcases lt_trichotomy i j with p|p|p
  · exact (sep i j p h).elim
  · exact p
  · exact (sep j i p h.symm).elim

theorem required {T : Type} (t : Angle → Angle → T) (read : T → Prop)
    (rect : rectangles t) (ok : ∀ i j, read (t i j) ↔ question i j) :
    Function.Injective (fun i => t i i) :=
  diagonal t read rect (fun i j => (ok i j).trans (comparison i j))

theorem impossible {T : Type} [Finite T] (t : Angle → Angle → T) (read : T → Prop)
    (rect : rectangles t) : ¬ ∀ i j, read (t i j) ↔ question i j := by
  intro ok
  have hi : (Set.Icc (0:ℝ) (π/6)).Infinite := Set.Icc_infinite (by positivity)
  have hf : Finite Angle := Finite.of_injective _ (required t read rect ok)
  exact hi (Set.finite_coe_iff.mp hf)

theorem oneWay {T : Type} (send : Angle → T) (decideAt : T → Angle → Prop)
    (ok : ∀ a b, decideAt (send a) b ↔ question a b) : Function.Injective send := by
  intro a b e
  have f : ∀ x y, decideAt (send x) y ↔ x < y :=
    fun x y => (ok x y).trans (comparison x y)
  apply le_antisymm
  · by_contra! h
    have z := (f b a).mpr h
    rw [← e] at z
    exact (lt_irrefl a) ((f a a).mp z)
  · by_contra! h
    have z := (f a b).mpr h
    rw [e] at z
    exact (lt_irrefl b) ((f b b).mp z)

/-- Correct except in the strip 0 < b-a < δ. -/
def solves {T : Type} (δ : ℝ) (send : Angle → T) (answer : T → Angle → Prop) :=
  ∀ a b, b.val ≤ a.val ∨ a.val+δ ≤ b.val →
    (answer (send a) b ↔ question a b)

def last (δ : ℝ) := ⌊(π/6)/δ⌋₊

def slot (δ : ℝ) (hd : 0 < δ) (a : Angle) : Fin (last δ + 1) :=
  ⟨⌊a.val/δ⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right a.property.2 hd.le))⟩

theorem sufficient (δ : ℝ) (hd : 0 < δ) :
    solves δ (slot δ hd) (fun i b => i < slot δ hd b) := by
  intro a b gap
  rw [comparison]
  change ⌊a.val/δ⌋₊ < ⌊b.val/δ⌋₊ ↔ _
  rcases gap with h|h
  · exact iff_of_false (not_lt_of_ge (Nat.floor_mono (div_le_div_of_nonneg_right h hd.le)))
      (not_lt_of_ge h)
  · have k : a.val/δ+1 ≤ b.val/δ := by
      rw [← div_self hd.ne',← add_div]
      exact div_le_div_of_nonneg_right h hd.le
    have l := Nat.floor_mono k
    rw [Nat.floor_add_one (div_nonneg a.property.1 hd.le)] at l
    exact iff_of_true l (by linarith)

def grid (δ : ℝ) (hd : 0 < δ) (i : Fin (last δ + 1)) : Angle :=
  ⟨i.val*δ,by
    constructor
    · positivity
    · apply (le_div_iff₀ hd).mp
      exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
        (Nat.floor_le (by positivity : 0 ≤ (π/6)/δ))⟩

theorem necessary {T : Type} [Fintype T] (δ : ℝ) (hd : 0 < δ)
    (send : Angle → T) (answer : T → Angle → Prop) (ok : solves δ send answer) :
    last δ + 1 ≤ Fintype.card T := by
  let point := grid δ hd
  have sep (i j : Fin (last δ + 1)) (lt : i < j) (e : send (point i) = send (point j)) :
      False := by
    have c : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    have k : (point i).val+δ ≤ (point j).val := by
      change (i.val : ℝ)*δ+δ ≤ (j.val : ℝ)*δ
      simpa [add_mul] using mul_le_mul_of_nonneg_right c hd.le
    have a := (ok (point i) (point j) (.inr k)).mpr
      ((comparison _ _).mpr (by linarith))
    rw [e] at a
    exact (lt_irrefl _) ((comparison _ _).mp
      ((ok (point j) (point j) (.inl le_rfl)).mp a))
  have inj : Function.Injective (fun i => send (point i)) := by
    intro i j e
    rcases lt_trichotomy i j with p|p|p
    · exact (sep i j p e).elim
    · exact p
    · exact (sep j i p e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

end DeepThought.CurvatureChannel
