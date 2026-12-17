import SquareParitySound
import SquareParityLift

noncomputable section
namespace DeepThought.SquareParityArray
open Finset DeepThought.SquareParityKernel DeepThought.SquareParitySound
open DeepThought.SquareParityLift

def atom (k i : ℕ) : ℝ := if k = i then 1 else 0

theorem represent (E : (ℕ → ℝ) → ℝ) (zero : E (fun _ => 0) = 0)
    (lin : ∀ (c : ℝ) f g, E (fun k => c * f k + g k) = c * E f + E g)
    (mono : ∀ f g, (∀ k ≤ 64, f k ≤ g k) → E f ≤ E g)
    (f : ℕ → ℝ) :
    ∑ k ∈ range 65, E (atom k) * f k = E f := by
  have aux (s : Finset ℕ) :
      ∑ k ∈ s, E (atom k) * f k = E (fun i => ∑ k ∈ s, f k * atom k i) := by
    induction s using Finset.induction_on with
    | empty => simp [zero]
    | @insert a s ha ih =>
      simp only [sum_insert ha, ih]
      rw [lin, mul_comm (f a)]
  rw [aux]
  have eq (i : ℕ) (hi : i ≤ 64) :
      ∑ k ∈ range 65, f k * atom k i = f i := by
    simp [atom, mul_ite, mem_range.mpr (Nat.lt_succ_of_le hi)]
  exact le_antisymm (mono _ _ fun i hi => (eq i hi).le)
    (mono _ _ fun i hi => (eq i hi).ge)

abbrev Word := Finset (Fin 64)

theorem realize {r s d o : ℕ} {law ts : Pairs} {u : Bool}
    (ok : check r u s d o law ts = true) :
    ∃ p : Word → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧
      (∀ a b : Word, Disjoint a b → a.card + b.card ≤ r →
        (∑ e, if a ⊆ e ∧ Disjoint b e then p e else 0) =
        1 / (100:ℝ)^a.card * (99/100)^b.card) ∧
      (∑ e, if e.card % 2 = 1 then p e else 0) = (o:ℝ)/s := by
  obtain ⟨E,hz,hl,hm,hc,ho⟩ := attainable ok
  let w := fun k => E (atom k)
  have repr := represent E hz hl hm
  have hw (k : ℕ) : 0 ≤ w k := by
    rw [← hz]
    exact hm _ _ (fun i _ => by simp [atom]; split <;> norm_num)
  refine ⟨liftLaw w, nonneg w (fun k _ => hw k), mass w ?_, ?_, ?_⟩
  · have tot := hc 0 (Nat.zero_le _)
    simp at tot
    simpa [w,tot] using repr (fun _ => 1)
  · apply mixed w r
    intro j hj
    simpa [w] using (repr (fun k => k.choose j)).trans (hc j hj)
  · have h := preserve (α := Fin 64) w parity
    rw [Fintype.card_fin] at h
    have he (e : Word) : (if e.card % 2 = 1 then liftLaw w e else 0) =
        liftLaw w e * parity e.card := by
      rcases Nat.mod_two_eq_zero_or_one e.card with a|a <;> simp [parity,a]
    simp_rw [he]
    exact h.trans ((repr parity).trans ho)

theorem universal {r s d o : ℕ} {law ts : Pairs} {u : Bool}
    (ok : check r u s d o law ts = true)
    (p : Word → ℝ) (pos : ∀ e, 0 ≤ p e)
    (groups : ∀ t : Word, t.card ≤ r →
      (∑ e, if t ⊆ e then p e else 0) = 1 / (100:ℝ)^t.card) :
    let q := ∑ e, if e.card % 2 = 1 then p e else 0
    if u then q ≤ (o:ℝ)/s else (o:ℝ)/s ≤ q := by
  let E := fun f : ℕ → ℝ => ∑ e, p e * f e.card
  have he : E parity = ∑ e, if e.card % 2 = 1 then p e else 0 := by
    apply sum_congr rfl
    intro e _
    rcases Nat.mod_two_eq_zero_or_one e.card with a|a <;> simp [parity,a]
  intro q
  unfold q
  rw [← he]
  apply sound ok E
  · simp [E]
  · intro c f g
    simp only [E, mul_add, sum_add_distrib, mul_sum]
    exact congrArg (· + ∑ e, p e * g e.card)
      (sum_congr rfl fun e _ => mul_left_comm (p e) c (f e.card))
  · intro f g h
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (h e.card (by simpa using card_le_univ e)) (pos e)
  · intro j hj
    have a := DeepThought.SquareParityXor.count_moment p j (by
      intro t ht
      rw [← ht]
      exact groups t (ht ▸ hj))
    simpa [E] using a

open DeepThought.SquareParityXor

theorem decoder {r s d o : ℕ} {law ts : Pairs} {u : Bool}
    (ok : check r u s d o law ts = true) :
    let a := max ((o:ℝ)/s) (1-(o:ℝ)/s)
    ∃ p : Word → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧
      (∀ x y : Word, Disjoint x y → x.card + y.card ≤ r →
        (∑ e, if x ⊆ e ∧ Disjoint y e then p e else 0) =
        1 / (100:ℝ)^x.card * (99/100)^y.card) ∧
      (∀ f : Word → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → score p f ≤ a) ∧
      (∃ b : Bool, score p (fun _ => if b then 1 else 0) = a) := by
  obtain ⟨p,hp,ht,hm,hq⟩ := realize ok
  refine ⟨p,hp,ht,hm,?_⟩
  have opt := xor_optimal p ht
  dsimp only at opt
  rw [hq] at opt
  exact opt

end DeepThought.SquareParityArray
end
