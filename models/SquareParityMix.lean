import SquareParityArray

noncomputable section
namespace DeepThought.SquareParityMix
open Finset DeepThought.SquareParityArray DeepThought.SquareParityKernel

def feasible (r : ℕ) (q : ℝ) : Prop :=
  ∃ p : Word → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧
    (∀ a b : Word, Disjoint a b → a.card + b.card ≤ r →
      (∑ e, if a ⊆ e ∧ Disjoint b e then p e else 0) =
      1 / (100:ℝ)^a.card * (99/100)^b.card) ∧
    (∑ e, if e.card % 2 = 1 then p e else 0) = q

theorem mix {r : ℕ} {x y t : ℝ} (hx : feasible r x) (hy : feasible r y)
    (ht : 0 ≤ t) (hu : t ≤ 1) : feasible r ((1-t)*x+t*y) := by
  obtain ⟨p,hp,pt,pm,px⟩ := hx
  obtain ⟨q,hq,qt,qm,qy⟩ := hy
  let w := fun e => (1-t)*p e + t*q e
  have event (P : Word → Prop) [DecidablePred P] :
      (∑ e, if P e then w e else 0) =
      (1-t)*(∑ e, if P e then p e else 0) + t*(∑ e, if P e then q e else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : P e <;> simp [w,h]
  refine ⟨w, fun e => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hp e))
    (mul_nonneg ht (hq e)), ?_, ?_, ?_⟩
  · simp only [w,sum_add_distrib,← mul_sum,pt,qt]
    ring
  · intro a b dis hr
    rw [event (fun e => a ⊆ e ∧ Disjoint b e), pm a b dis hr, qm a b dis hr]
    ring
  · rw [event (fun e => e.card % 2 = 1),px,qy]

theorem interval {r s d o S D O : ℕ} {l t L T : Pairs}
    (low : check r false s d o l t = true) (high : check r true S D O L T = true)
    (q : ℝ) : feasible r q ↔ (o:ℝ)/s ≤ q ∧ q ≤ (O:ℝ)/S := by
  constructor
  · rintro ⟨p,hp,_,hm,hq⟩
    have hg (a : Word) (ha : a.card ≤ r) :
        (∑ e, if a ⊆ e then p e else 0) = 1 / (100:ℝ)^a.card := by
      simpa using hm a ∅ (by simp) (by simpa)
    rw [← hq]
    exact ⟨universal low p hp hg, universal high p hp hg⟩
  · rintro ⟨h1,h2⟩
    obtain eq|lt := h1.eq_or_lt
    · rw [← eq]; exact realize low
    let a := (o:ℝ)/s
    let b := (O:ℝ)/S
    have pos : 0 < b-a := sub_pos.mpr (lt_of_lt_of_le lt h2)
    have res := mix (r := r) (x := a) (y := b) (t := (q-a)/(b-a))
      (realize low) (realize high) (div_nonneg (sub_nonneg.mpr h1) pos.le)
      ((div_le_one pos).mpr (by change q-a ≤ b-a; exact sub_le_sub h2 le_rfl))
    have he : (1-(q-a)/(b-a))*a+(q-a)/(b-a)*b = q := by
      field_simp
      ring
    rwa [he] at res

theorem accuracy {r s d o S D O : ℕ} {l t L T : Pairs}
    (low : check r false s d o l t = true) (high : check r true S D O L T = true)
    (z : ℝ) :
    (∃ q, feasible r q ∧ max q (1-q) = z) ↔
      max (1/2) (max ((o:ℝ)/s) (1-(O:ℝ)/S)) ≤ z ∧
      z ≤ max ((O:ℝ)/S) (1-(o:ℝ)/s) := by
  simp only [interval low high, max_le_iff, le_max_iff]
  constructor
  · rintro ⟨q,⟨lo,hi⟩,rfl⟩
    rcases le_total q (1-q) with h|h
    · rw [max_eq_right h]
      exact ⟨⟨by linarith, by constructor <;> linarith⟩, Or.inr (by linarith)⟩
    · rw [max_eq_left h]
      exact ⟨⟨by linarith, lo, by linarith⟩, Or.inl hi⟩
  · rintro ⟨⟨half,lo,hi⟩,h|h⟩
    · exact ⟨z,⟨lo,h⟩,max_eq_left (by linarith)⟩
    · exact ⟨1-z,⟨by linarith,by linarith⟩,by rw [max_eq_right (by linarith)]; ring⟩

open DeepThought.SquareParityXor

def achievable (r : ℕ) (z : ℝ) : Prop :=
  ∃ p : Word → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧
    (∀ a b : Word, Disjoint a b → a.card + b.card ≤ r →
      (∑ e, if a ⊆ e ∧ Disjoint b e then p e else 0) =
      1 / (100:ℝ)^a.card * (99/100)^b.card) ∧
    (∀ f : Word → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → score p f ≤ z) ∧
    ∃ f : Word → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ score p f = z

theorem sharp {r s d o S D O : ℕ} {l t L T : Pairs}
    (low : check r false s d o l t = true) (high : check r true S D O L T = true)
    (z : ℝ) : achievable r z ↔
      max (1/2) (max ((o:ℝ)/s) (1-(O:ℝ)/S)) ≤ z ∧
      z ≤ max ((O:ℝ)/S) (1-(o:ℝ)/s) := by
  rw [← accuracy low high]
  constructor
  · rintro ⟨p,hp,ht,hm,cap,f,hf,hs⟩
    obtain ⟨bound,b,hb⟩ := xor_optimal p ht
    refine ⟨_,⟨p,hp,ht,hm,rfl⟩,le_antisymm ?_ ?_⟩
    · rw [← hb]
      exact cap _ (fun _ => by cases b <;> simp)
    · rw [← hs]
      exact bound f hf
  · rintro ⟨q,⟨p,hp,ht,hm,rfl⟩,rfl⟩
    obtain ⟨bound,b,hb⟩ := xor_optimal p ht
    exact ⟨p,hp,ht,hm,bound,_,fun _ => by cases b <;> simp,hb⟩

end DeepThought.SquareParityMix
end
