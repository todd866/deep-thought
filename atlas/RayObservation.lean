import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation

/- RAY_OBSERVATION.md. This file takes a proposition as input. It does not
   import a comparator challenge or assert any new existence axiom. -/
open Set MeasureTheory
open scoped ContDiff
open OAI.MathematicalPhysics.NavierStokes.WholeSpace

namespace RayObservation

noncomputable abbrev Velocity := OAI.Analysis.Fourier.RealSobolev.Field 3 3

def Centre (a : H3) : Prop :=
  a.val ≠ 0 ∧ ∃ v : Space → Space,
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ DivergenceFree v ∧ a.val =ᵐ[volume] v

def Hit (v : Velocity) (e : Event) : Prop :=
  ∃ u : H3, u.val = v ∧ ∃ C > 0, StrongBreakdown 1 C u e

def Breaks (v : Velocity) : Prop := ∃ e, Hit v e
def Global (v : Velocity) : Prop :=
  ∃ u : H3, u.val = v ∧ GlobalStrongSolution 1 u

-- The checker compares this type by definitional equality with the pinned
-- alternate_on_ray header from both source files, with no proof body.
def RayLaw : Prop :=
  ∀ (B G : Set ℝ), B.Finite → G.Finite → B ⊆ Ioi 0 → G ⊆ Ioi 0 → Disjoint G B →
    ∀ z : B → Event, (∀ b, 0 < (z b).1) →
    ∃ (v : Space → Space) (a : H3), a.val ≠ 0 ∧ ContDiff ℝ ∞ v ∧
      HasCompactSupport v ∧ DivergenceFree v ∧ a.val =ᵐ[volume] v ∧
      ∃ r > 0, ∃ C > 0,
        (∀ b : B, ∃ u : H3, u.val = b.val • a.val ∧ StrongBreakdown 1 C u (z b)) ∧
        (∀ f ∈ h3Ball a r, ∀ t ∈ B,
          ∃ u : H3, u.val = t • f.val ∧ ∃ e, StrongBreakdown 1 C u e) ∧
        (∀ f ∈ h3Ball a r, ∀ t ∈ G, Global (t • f.val))

theorem exclusive {v : Velocity} (b : Breaks v) (g : Global v) : False := by
  obtain ⟨e,u,hu,C,_,f,hf,_,_,hfin,_⟩ := b
  obtain ⟨w,hw,k,hk,q,_,hinf,_⟩ := g
  have uw : u = w := Subtype.ext (hu.trans hw.symm)
  subst w
  have fk : f = k := Lp.ext (hf.symm.trans hk)
  subst k
  have pos : 0 ≤ e.1 := EReal.coe_nonneg.mp hfin.positive.le
  have ht := (hfin.maximal e.1 pos q (hinf.solves e.1 pos (EReal.coe_lt_top _))).1
  exact (lt_irrefl _ ht)

theorem centre_in {a : H3} (ha : Centre a) {r : ℝ} (hr : 0 < r) : a ∈ h3Ball a r := by
  obtain ⟨_,v,_,_,dv,ae⟩ := ha
  refine ⟨⟨dv.locallyIntegrable.congr ae.symm, ?_⟩, by simpa using hr⟩
  intro φ hφ hc
  refine Eq.trans (integral_congr_ae ?_) (dv.tests φ hφ hc)
  filter_upwards [ae] with x hx
  rw [hx]

-- Any finite list of distinct positive amplitudes, any requested labels.
-- The prescribed site and time are at the centre only.
theorem prescribe (law : RayLaw) {I : Type} [Fintype I]
    (t : I → ℝ) (pos : ∀ i, 0 < t i) (inj : Function.Injective t)
    (label : I → Bool) (event : Event) (he : 0 < event.1) :
    ∃ a : H3, Centre a ∧ (∀ i, label i = true → Hit (t i • a.val) event) ∧
      ∃ r > 0, ∀ f ∈ h3Ball a r, ∀ i,
        (label i = true → Breaks (t i • f.val)) ∧
        (label i = false → Global (t i • f.val)) := by
  let B := t '' {i | label i = true}
  let G := t '' {i | label i = false}
  have pb : B ⊆ Ioi 0 := by rintro _ ⟨i,_,rfl⟩; exact pos i
  have pg : G ⊆ Ioi 0 := by rintro _ ⟨i,_,rfl⟩; exact pos i
  have dis : Disjoint G B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,(hi : label i = false),rfl⟩ ⟨j,(hj : label j = true),eq⟩
    rw [inj eq, hi] at hj
    contradiction
  obtain ⟨v,a,nz,sm,cs,dv,ae,r,hr,C,hC,hit,b,g⟩ :=
    law B G ((Set.toFinite _).image t) ((Set.toFinite _).image t) pb pg dis
      (fun _ => event) (fun _ => he)
  refine ⟨a,⟨nz,v,sm,cs,dv,ae⟩,?_,r,hr,?_⟩
  · intro i hi
    obtain ⟨u,hu,h⟩ := hit ⟨t i, i,hi,rfl⟩
    exact ⟨u,hu,C,hC,h⟩
  · intro f hf i
    constructor
    · intro hi
      obtain ⟨u,hu,e,br⟩ := b f hf (t i) ⟨i,hi,rfl⟩
      exact ⟨e,u,hu,C,hC,br⟩
    · exact fun hi => g f hf _ ⟨i,hi,rfl⟩

theorem shatter (law : RayLaw) {I : Type} [Fintype I]
    (t : I → ℝ) (pos : ∀ i, 0 < t i) (inj : Function.Injective t)
    (label : I → Bool) (event : Event) (he : 0 < event.1) :
    ∃ a : H3, Centre a ∧ ∀ i, (label i = true → Hit (t i • a.val) event) ∧
      (label i = false → Global (t i • a.val)) := by
  obtain ⟨a,ha,hit,r,hr,h⟩ := prescribe law t pos inj label event he
  exact ⟨a,ha,fun i => ⟨hit i, (h a (centre_in ha hr) i).2⟩⟩

-- Advice is about the base field. The reader is also told the amplitude
-- index, so this bound does not rely on hiding the query.
theorem advice (law : RayLaw) {I S : Type} [Fintype I] [Fintype S]
    (t : I → ℝ) (pos : ∀ i, 0 < t i) (inj : Function.Injective t)
    (save : H3 → S) (read : S → I → Bool)
    (ok : ∀ a, Centre a → ∀ i,
      (Breaks (t i • a.val) → read (save a) i = true) ∧
      (Global (t i • a.val) → read (save a) i = false)) :
    2 ^ Fintype.card I ≤ Fintype.card S := by
  classical
  choose a ha h using fun b => shatter law t pos inj b (1,0) one_pos
  have right (b : I → Bool) (i : I) : read (save (a b)) i = b i := by
    rcases ok _ (ha b) i with ⟨yes,no⟩
    cases e : b i with
    | false => exact no ((h b i).2 e)
    | true => exact yes ⟨_,(h b i).1 e⟩
  have one : Function.Injective (fun b => save (a b)) := by
    intro b c eq
    change save (a b) = save (a c) at eq
    funext i
    rw [← right b i, ← right c i, eq]
  simpa only [Fintype.card_fun, Fintype.card_bool] using Fintype.card_le_of_injective _ one

-- A concrete alternating pattern with the same chosen positive event at
-- both marked amplitudes. No inference about other amplitudes is needed.
theorem four (law : RayLaw) (event : Event) (he : 0 < event.1) :
    ∃ a : H3, Centre a ∧ Global a.val ∧ Hit ((2:ℝ) • a.val) event ∧
      Global ((3:ℝ) • a.val) ∧ Hit ((4:ℝ) • a.val) event := by
  let t : Fin 4 → ℝ := fun i => (i.val : ℝ) + 1
  have pos (i : Fin 4) : 0 < t i := by
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have inj : Function.Injective t := by
    intro i j eq
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel eq))
  obtain ⟨a,ha,h⟩ := shatter law t pos inj (fun i => decide (i.val%2=1)) event he
  have h0 := (h 0).2 (by decide)
  have h1 := (h 1).1 (by decide)
  have h2 := (h 2).2 (by decide)
  have h3 := (h 3).1 (by decide)
  have t0 : t 0 = 1 := by norm_num [t]
  have t1 : t 1 = 2 := by norm_num [t]
  have t2 : t 2 = 3 := by norm_num [t]
  have t3 : t 3 = 4 := by norm_num [t]
  rw [t0, one_smul] at h0
  rw [t1] at h1
  rw [t2] at h2
  rw [t3] at h3
  exact ⟨a,ha,h0,h1,h2,h3⟩

theorem no_threshold (law : RayLaw) :
    ∃ a : H3, Centre a ∧
      ¬ MonotoneOn (fun t : ℝ => Breaks (t • a.val)) (Ioi 0) ∧
      ¬ AntitoneOn (fun t : ℝ => Breaks (t • a.val)) (Ioi 0) := by
  obtain ⟨a,ha,_,b,g,d⟩ := four law (1,0) one_pos
  have h2 : (2:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  have h3 : (3:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  have h4 : (4:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  refine ⟨a,ha,?_,?_⟩
  · intro m
    exact exclusive ((m h2 h3 (by norm_num)) (show Breaks _ from ⟨_,b⟩)) g
  · intro m
    exact exclusive ((m h3 h4 (by norm_num)) (show Breaks _ from ⟨_,d⟩)) g

-- Even two distinct positive amplitudes cannot be merged by a fixed
-- amplitude bin if the remaining observations only identify the ray.
theorem separate_bins (law : RayLaw) {S A : Type} (shape : Velocity → S)
    (inv : ∀ v (x : ℝ), 0 < x → shape (x • v) = shape v)
    (bin : ℝ → A) (read : S → A → Bool)
    (ok : ∀ a, Centre a → ∀ x : ℝ, 0 < x →
      (Breaks (x • a.val) → read (shape (x • a.val)) (bin x) = true) ∧
      (Global (x • a.val) → read (shape (x • a.val)) (bin x) = false)) :
    Set.InjOn bin (Ioi 0) := by
  intro x hx y hy eq
  by_contra ne
  let t : Bool → ℝ := fun b => if b then x else y
  have pos (b : Bool) : 0 < t b := by cases b; exact hy; exact hx
  have inj : Function.Injective t := by
    intro i j hij
    cases i <;> cases j <;> simp_all [t, Ne.symm ne]
  obtain ⟨a,ha,h⟩ := shatter law t pos inj id (1,0) one_pos
  have yes := (ok a ha x hx).1 ⟨_,(h true).1 rfl⟩
  have no := (ok a ha y hy).2 ((h false).2 rfl)
  rw [inv _ x hx, eq] at yes
  rw [inv _ y hy] at no
  exact Bool.noConfusion (yes.symm.trans no)

theorem no_shape (law : RayLaw) {S : Type} (shape : Velocity → S)
    (inv : ∀ v (x : ℝ), 0 < x → shape (x • v) = shape v) (read : S → Bool)
    (ok : ∀ v, (Breaks v → read (shape v) = true) ∧
               (Global v → read (shape v) = false)) : False := by
  obtain ⟨a,_,g,h,_⟩ := four law (1,0) one_pos
  have y := (ok _).1 (show Breaks ((2:ℝ) • a.val) from ⟨_,h⟩)
  rw [inv _ _ (by norm_num), (ok _).2 g] at y
  contradiction

-- The label patterns occupy disjoint, relatively open sets of solenoidal
-- data. This uses no uniform lower bound on their radii.
theorem disjoint_codes (law : RayLaw) {I : Type} [Fintype I]
    (t : I → ℝ) (pos : ∀ i, 0 < t i) (inj : Function.Injective t) :
    ∃ (a : (I → Bool) → H3) (r : (I → Bool) → ℝ),
      (∀ b, Centre (a b) ∧ 0 < r b ∧ a b ∈ h3Ball (a b) (r b)) ∧
      ∀ b c, b ≠ c → Disjoint (h3Ball (a b) (r b)) (h3Ball (a c) (r c)) := by
  have chooseBall (b : I → Bool) : ∃ u : H3, ∃ s > 0, Centre u ∧
      ∀ f ∈ h3Ball u s, ∀ i, (b i = true → Breaks (t i • f.val)) ∧
        (b i = false → Global (t i • f.val)) := by
    obtain ⟨u,hu,_,s,hs,h⟩ := prescribe law t pos inj b (1,0) one_pos
    exact ⟨u,s,hs,hu,h⟩
  choose a r hr ha h using chooseBall
  refine ⟨a,r,fun b => ⟨ha b,hr b,centre_in (ha b) (hr b)⟩,?_⟩
  intro b c ne
  rw [Set.disjoint_left]
  intro f hb hc
  apply ne
  funext i
  cases eb : b i <;> cases ec : c i
  · rfl
  · exact (exclusive ((h c f hc i).1 ec) ((h b f hb i).2 eb)).elim
  · exact (exclusive ((h b f hb i).1 eb) ((h c f hc i).2 ec)).elim
  · rfl

theorem ratio (P Q : Velocity → ℝ)
    (p : ∀ v (s : ℝ), 0 < s → P (s • v) = s^2 * P v)
    (q : ∀ v (s : ℝ), 0 < s → Q (s • v) = s^2 * Q v)
    (v : Velocity) (s : ℝ) (hs : 0 < s) :
    P (s • v) / Q (s • v) = P v / Q v := by
  rw [p v s hs, q v s hs, mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

-- Multiplicative control error. The two closed input bands must be
-- disjoint if every realised amplitude in each keeps its assigned outcome.
theorem margin {a : Velocity} {x y η : ℝ}
    (hx : 0 < x) (hxy : x < y) (hη : 0 ≤ η)
    (low : ∀ t ∈ Icc (x * (1 - η)) (x * (1 + η)), Global (t • a))
    (high : ∀ t ∈ Icc (y * (1 - η)) (y * (1 + η)), Breaks (t • a)) :
    η * (x + y) < y - x := by
  by_contra! h
  have left : x * (1 - η) ≤ x * (1 + η) := by nlinarith
  have right : x * (1 + η) ≤ y * (1 + η) := by nlinarith
  exact exclusive (high _ ⟨by nlinarith, right⟩) (low _ ⟨left, le_rfl⟩)

-- A guarantee on n+1 increasing positive settings with alternating labels
-- requires an exponentially wide amplitude range at fixed relative error.
theorem span {t : ℕ → ℝ} {η : ℝ} (hη : η < 1) (n : ℕ)
    (gap : ∀ i < n, η * (t i + t (i+1)) < t (i+1) - t i)
    (hn : 0 < n) (hpos : 0 ≤ η) :
    ((1 + η) / (1 - η)) ^ n * t 0 < t n := by
  have pos : 0 < (1 + η) / (1 - η) := by
    apply div_pos <;> linarith
  have step (i : ℕ) (hi : i < n) :
      (1 + η) / (1 - η) * t i < t (i+1) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1 - η)]
    nlinarith [gap i hi]
  have aux (k : ℕ) (hk : k ≤ n) :
      ((1 + η) / (1 - η)) ^ k * t 0 ≤ t k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le) (step k hk).le
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk, pow_succ', mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (aux k (by omega)) pos.le) (step k (by omega))

end RayObservation
