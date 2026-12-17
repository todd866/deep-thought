import SquareParityMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace DeepThought.SquareParitySound
open DeepThought.SquareParityKernel DeepThought.SquareParityMoments

def poly : Pairs → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (u,v)::rest, j, k => ((u:ℝ)-v) * k.choose j + poly rest (j+1) k

def direction (upper : Bool) : ℝ := if upper then 1 else -1

theorem compare_sound (ts : Pairs) (k j a b : ℕ) (u t : Bool)
    (h : compareAt.go k u t j a b ts = true) :
    let z := (a:ℝ) - b + poly ts j k
    if t then z = 0 else 0 ≤ direction u * z := by
  induction ts generalizing j a b with
  | nil =>
    cases t <;> cases u <;> simp [compareAt.go, direction, poly, sub_eq_zero] at h ⊢ <;>
      exact_mod_cast h
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [compareAt.go] at h
    have step := ih (j+1) _ _ h
    simp only [binom_eq, Nat.cast_add, Nat.cast_mul] at step
    rw [poly]
    convert step using 1 <;> ring_nf

def wt (law : Pairs) (g : ℕ → ℝ) : ℝ :=
  (law.map fun p => (p.2:ℝ) * g p.1).sum

theorem wt_add (law : Pairs) (c : ℝ) (f g : ℕ → ℝ) :
    wt law (fun k => c * f k + g k) = c * wt law f + wt law g := by
  induction law with
  | nil => simp [wt]
  | cons x xs ih =>
    simp only [wt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem wt_fold (law : Pairs) (f : ℕ → ℕ) (a : ℕ) :
    (law.foldl (fun z p => z + p.2 * f p.1) a : ℕ) =
      (a:ℝ) + wt law (fun k => f k) := by
  induction law generalizing a with
  | nil => simp [wt]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [wt, add_assoc]

def parity (k : ℕ) : ℝ := (↑(k%2) : ℝ)

theorem contact {law ts : Pairs} {d : ℕ} {u : Bool}
    (h : ∀ p ∈ law, p.2 = 0 ∨ compareAt ts d p.1 u true = true) :
    wt law (poly ts 0) = (d:ℝ) * wt law parity := by
  induction law with
  | nil => simp [wt]
  | cons x xs ih =>
    specialize ih (fun p hp => h p (List.mem_cons_of_mem x hp))
    simp only [wt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    rcases h x List.mem_cons_self with hz|hc
    · simp [hz]
    · have he := compare_sound ts x.1 0 0 (d*(x.1%2)) u true hc
      simp [Nat.cast_mul] at he
      have he' : poly ts 0 x.1 = (d:ℝ) * parity x.1 := by
        unfold parity
        linarith
      rw [he']
      ring

theorem transfer (E : (ℕ → ℝ) → ℝ) (zero : E (fun _ => 0) = 0)
    (lin : ∀ (c : ℝ) f g, E (fun k => c * f k + g k) = c * E f + E g)
    (law ts : Pairs) (s : ℕ) (j : ℕ)
    (mom : ∀ i < j + ts.length, (s:ℝ) * E (fun k => k.choose i) =
      wt law (fun k => k.choose i)) :
    (s:ℝ) * E (poly ts j) = wt law (poly ts j) := by
  induction ts generalizing j with
  | nil =>
    have h : poly [] j = fun _ => 0 := by funext k; rw [poly]
    rw [h, zero]
    clear mom
    induction law with
    | nil => simp [wt]
    | cons x xs ih => simpa [wt] using ih
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.length_cons] at mom
    specialize ih (j+1) (fun i hi => mom i (by omega))
    have hj := mom j (by omega)
    have he : poly ((x,y)::ps) j = fun k =>
        ((x:ℝ)-y) * (k.choose j : ℝ) + poly ps (j+1) k := by funext k; rw [poly]
    rw [he, lin, wt_add, ← ih, ← hj]
    ring

theorem sound {r s d o : ℕ} {law ts : Pairs} {u : Bool}
    (ok : check r u s d o law ts = true)
    (E : (ℕ → ℝ) → ℝ) (zero : E (fun _ => 0) = 0)
    (lin : ∀ (c : ℝ) f g, E (fun k => c * f k + g k) = c * E f + E g)
    (mono : ∀ f g, (∀ k ≤ 64, f k ≤ g k) → E f ≤ E g)
    (mom : ∀ i ≤ r, E (fun k => k.choose i) = ((64:ℕ).choose i : ℝ) / 100^i) :
    if u then E parity ≤ (o:ℝ)/s else (o:ℝ)/s ≤ E parity := by
  have norm := fun i hi => normalized (j := i) ok hi
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hs, hd⟩, len⟩, hl⟩, _⟩, odd⟩, hb⟩ := ok
  have sp : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have dp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have same := transfer E zero lin law ts s 0 (by
    intro i hi
    have le : i ≤ r := by omega
    rw [mom i le, ← norm i le, ← moment_eq, moment, wt_fold law (fun k => binom k i) 0]
    simp [binom_eq, mul_div_cancel₀ _ sp.ne'])
  rw [contact (fun p hp => (hl p hp).2)] at same
  have oq := wt_fold law (fun k => k%2) 0
  rw [odd] at oq
  have ov : wt law parity = (o:ℝ) := by unfold parity; simpa using oq.symm
  rw [ov] at same
  have scale : E (fun k => (d:ℝ)*parity k) = (d:ℝ)*E parity := by
    simpa [zero] using lin (d:ℝ) parity (fun _ => 0)
  have point (k : ℕ) (hk : k ≤ 64) :=
    compare_sound ts k 0 0 (d*(k%2)) u false (hb k (List.mem_range.mpr (by omega)))
  cases u
  · have h := mono (poly ts 0) (fun k => (d:ℝ)*parity k) (by
      intro k hk
      have z := point k hk
      simp [direction] at z
      unfold parity
      linarith)
    rw [scale] at h
    apply (div_le_iff₀ sp).mpr
    apply le_of_mul_le_mul_left _ dp
    nlinarith [mul_le_mul_of_nonneg_left h sp.le]
  · have h := mono (fun k => (d:ℝ)*parity k) (poly ts 0) (by
      intro k hk
      have z := point k hk
      simp [direction] at z
      unfold parity
      linarith)
    rw [scale] at h
    apply (le_div_iff₀ sp).mpr
    apply le_of_mul_le_mul_left _ dp
    nlinarith [mul_le_mul_of_nonneg_left h sp.le]

theorem attainable {r s d o : ℕ} {law ts : Pairs} {u : Bool}
    (ok : check r u s d o law ts = true) :
    ∃ E : (ℕ → ℝ) → ℝ, E (fun _ => 0) = 0 ∧
      (∀ (c : ℝ) f g, E (fun k => c * f k + g k) = c * E f + E g) ∧
      (∀ f g, (∀ k ≤ 64, f k ≤ g k) → E f ≤ E g) ∧
      (∀ i ≤ r, E (fun k => k.choose i) = ((64:ℕ).choose i : ℝ) / 100^i) ∧
      E parity = (o:ℝ)/s := by
  have norm := fun i hi => normalized (j := i) ok hi
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hl⟩, _⟩, odd⟩, _⟩ := ok
  refine ⟨fun f => wt law f / s, ?_, ?_, ?_, ?_, ?_⟩
  · have z := wt_add law 1 (fun _ => 0) (fun _ => 0)
    simp at z
    simp [z]
  · intro c f g
    dsimp only
    rw [wt_add, add_div, mul_div_assoc]
  · intro f g h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
    clear * - hl f g h law
    induction law with
    | nil => simp [wt]
    | cons p ps ih =>
      specialize ih (fun x hx => hl x (List.mem_cons_of_mem p hx))
      simp only [wt, List.map_cons, List.sum_cons] at ih ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left (h p.1 (hl p List.mem_cons_self).1)
        (Nat.cast_nonneg _)) ih
  · intro i hi
    have a := norm i hi
    rw [← moment_eq, moment, wt_fold law (fun k => binom k i) 0] at a
    simpa [binom_eq] using a
  · have a := wt_fold law (fun k => k%2) 0
    rw [odd] at a
    unfold parity
    dsimp only
    rw [show wt law (fun k => (↑(k%2) : ℝ)) = o by simpa using a.symm]

end DeepThought.SquareParitySound
end
