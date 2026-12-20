import LagSpectrum

namespace DeepThought.LagOrbit
open DeepThought.LagSpectrum
open MeasureTheory Set
noncomputable section

def area (L : ℝ) (u : List ℝ) := ∫ t in (0:ℝ)..L, score t (u.map abs)
def power (u : List ℝ) := (u.map (fun x => x^2)).sum

lemma hinge (x L : ℝ) (h : |x| ≤ L) :
    (∫ t in (0:ℝ)..L, max (|x|-t) 0) = x^2/2 := by
  have c : Continuous (fun t : ℝ => max (|x|-t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 |x|) (c.intervalIntegrable |x| L)]
  have e : (∫ t in (0:ℝ)..|x|, max (|x|-t) 0) = ∫ t in (0:ℝ)..|x|, |x|-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (abs_nonneg x)] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have f : (∫ t in |x|..L, max (|x|-t) 0) = ∫ _t in |x|..L, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  rw [e,f,intervalIntegral.integral_sub (intervalIntegrable_const)
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const]
  simp [integral_id, smul_eq_mul,sq_abs]
  nlinarith [sq_abs x]

lemma cont (u : List ℝ) : Continuous (fun t => score t u) := by
  induction u with
  | nil => simp [score]; exact continuous_const
  | cons x u ih =>
    have e : (fun t => score t (x::u)) = fun t => max (x-t) 0 + score t u := by
      funext t
      simp [score]
    rw [e]
    exact (show Continuous (fun t : ℝ => max (x-t) 0) by fun_prop).add ih

theorem secondMoment (L : ℝ) (u : List ℝ) (hu : ∀ x ∈ u, |x| ≤ L) :
    area L u = power u/2 := by
  induction u with
  | nil => simp [area,score,power]
  | cons x u ih =>
    have e : area L (x::u) = (∫ t in (0:ℝ)..L, max (|x|-t) 0) + area L u := by
      unfold area
      rw [← intervalIntegral.integral_add
        ((show Continuous (fun t : ℝ => max (|x|-t) 0) by fun_prop).intervalIntegrable _ _)
        ((cont (u.map abs)).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro t _
      simp [score]
    rw [e,hinge x L (hu x (by simp)),ih (fun y hy => hu y (by simp [hy]))]
    simp [power]
    ring

abbrev State := List (ℝ × ℝ)
def viewAt (z : State) (c s : ℝ) := z.map (fun p => c*p.1+s*p.2)
def q (z : State) := power (z.map Prod.fst)
def v (z : State) := power (z.map Prod.snd)
def cross (z : State) := (z.map (fun p => p.1*p.2)).sum
def gram (z : State) := q z * v z - (cross z)^2
def covered (L : ℝ) (z : State) (c s : ℝ) := ∀ x ∈ viewAt z c s, |x| ≤ L

theorem projection (L : ℝ) (z : State) (c s : ℝ) (h : covered L z c s) :
    2*area L (viewAt z c s) = c^2*q z + 2*c*s*cross z + s^2*v z := by
  rw [secondMoment L _ h, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  clear h
  induction z with
  | nil => simp [viewAt,power,q,v,cross]
  | cons p z ih =>
    simp only [viewAt,power,q,v,cross,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

def recoverV (c s a b d : ℝ) := (a+d-2*c^2*b)/s^2
def recoverCross (c s a d : ℝ) := (d-a)/(2*c*s)

theorem recover (L : ℝ) (z : State) (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0)
    (hm : covered L z c (-s)) (hz : covered L z 1 0) (hp : covered L z c s) :
    let a := area L (viewAt z c (-s))
    let b := area L (viewAt z 1 0)
    let d := area L (viewAt z c s)
    2*b = q z ∧ recoverV c s a b d = v z ∧ recoverCross c s a d = cross z ∧
      2*b*recoverV c s a b d - (recoverCross c s a d)^2 = gram z := by
  have l := projection L z c (-s) hm
  have m := projection L z 1 0 hz
  have r := projection L z c s hp
  simp at m
  have eq : recoverV c s (area L (viewAt z c (-s))) (area L (viewAt z 1 0))
      (area L (viewAt z c s)) = v z := by
    unfold recoverV
    apply (div_eq_iff (pow_ne_zero 2 hs)).mpr
    rw [show 2*c^2*area L (viewAt z 1 0) = c^2*q z by rw [← m]; ring]
    linarith
  have ec : recoverCross c s (area L (viewAt z c (-s))) (area L (viewAt z c s)) = cross z := by
    unfold recoverCross
    apply (div_eq_iff (by positivity : 2*c*s ≠ 0)).mpr
    linarith
  dsimp only
  exact ⟨m,eq,ec,by rw [eq,ec,m]; rfl⟩

def aligned (z : State) := z.Pairwise (fun a b => a.1*b.2 = a.2*b.1)

lemma appendGram (p : ℝ × ℝ) (z : State) :
    gram (p::z) = gram z + power (viewAt z p.2 (-p.1)) := by
  have aux : power (viewAt z p.2 (-p.1)) =
      p.2^2*q z - 2*p.1*p.2*cross z + p.1^2*v z := by
    induction z with
    | nil => simp [power,viewAt,q,v,cross]
    | cons a z ih =>
      simp only [viewAt,power,q,v,cross,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ring
  rw [aux]
  simp only [gram,q,v,power,cross,List.map_cons,List.sum_cons]
  ring

lemma powerPos (u : List ℝ) : 0 ≤ power u := by
  unfold power
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  positivity

theorem gramPos (z : State) : 0 ≤ gram z := by
  induction z with
  | nil => simp [gram,q,v,cross,power]
  | cons p z ih => rw [appendGram]; exact add_nonneg ih (powerPos _)

lemma zeroPower (u : List ℝ) : power u = 0 ↔ ∀ x ∈ u, x = 0 := by
  induction u with
  | nil => simp [power]
  | cons a u ih =>
    rw [show power (a::u) = a^2 + power u by simp [power],
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (powerPos u),ih]
    simp

theorem lineTest (z : State) : gram z = 0 ↔ aligned z := by
  induction z with
  | nil => simp [gram,q,v,cross,power,aligned]
  | cons p z ih =>
    rw [appendGram,add_eq_zero_iff_of_nonneg (gramPos _) (powerPos _),ih,zeroPower]
    unfold aligned viewAt
    rw [List.pairwise_cons,and_comm]
    apply and_congr_left
    intro _
    simp only [List.forall_mem_map]
    constructor
    · intro h a ha
      linarith [h a ha]
    · intro h a ha
      linarith [h a ha]

theorem blindQuarter :
    let line : State := [(1,1),(1,1)]
    let circle : State := [(1,1),(1,-1)]
    gram line = 0 ∧ gram circle = 4 ∧
      ∀ t : ℝ, ∀ c s : ℝ, c*s = 0 →
        score t ((viewAt line c s).map abs) = score t ((viewAt circle c s).map abs) := by
  dsimp only
  refine ⟨by norm_num [gram,q,v,power,cross],by norm_num [gram,q,v,power,cross],?_⟩
  intro t c s h
  rcases mul_eq_zero.mp h with rfl|rfl <;> simp [viewAt]

lemma sameView (z : State) (a b c d : ℝ) (h : viewAt z a b = viewAt z c d) :
    ∀ p ∈ z, (a-c)*p.1 + (b-d)*p.2 = 0 := by
  induction z with
  | nil => simp
  | cons p z ih =>
    simp only [viewAt,List.map_cons,List.cons.injEq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · linarith [h.1]
    · exact ih h.2 x hx

theorem uniquePhase (z : State) (hg : 0 < gram z) :
    Function.Injective (fun cs : ℝ × ℝ => viewAt z cs.1 cs.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have e := sameView z a b c d he
  by_contra h
  apply hg.ne'
  apply (lineTest z).mpr
  have H : ∀ p ∈ z, ∀ q ∈ z, p.1*q.2 = p.2*q.1 := by
    intro p hp q hq
    by_cases ha : a = c
    · have hb : b-d ≠ 0 := sub_ne_zero.mpr (by intro hd; exact h (Prod.ext ha hd))
      apply mul_left_cancel₀ hb
      subst c
      linear_combination p.1 * e q hq - q.1 * e p hp
    · apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
      linear_combination q.2 * e p hp - p.2 * e q hq
  clear hg he e
  unfold aligned
  induction z with
  | nil => simp
  | cons p z ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun q hq => H p (by simp) q (by simp [hq]),
      ih (fun x hx y hy => H x (by simp [hx]) y (by simp [hy]))⟩

end
end DeepThought.LagOrbit
