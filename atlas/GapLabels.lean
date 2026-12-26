import Mathlib
namespace DeepThought.GapLabels
open Function
variable {Y : Type} {B : ℕ}

def logbook (showAt : ℕ → Y) (t : ℕ) : List (Fin (B+1)) → List Y
  | [] => []
  | d::ds => let next := t + (2*d.val+1)
             showAt next :: logbook showAt next ds

theorem room [Fintype Y] (g : ℕ → Y) (t : ℕ)
    (h : Injective (logbook (B:=B) g t)) : B+1 ≤ Fintype.card Y := by
  let f := fun d : Fin (B+1) => g (t + (2*d.val+1))
  have inj : Injective f := by
    intro i j eq
    have q : [i] = [j] := h (by simp only [logbook,List.cons.injEq]; exact ⟨eq,trivial⟩)
    simpa using q
  simpa using Fintype.card_le_of_injective _ inj

def phase (m : ℕ) (t : ℕ) : ZMod m := ↑(t/2)

theorem cyclic (m t : ℕ) : phase m (t+2*m) = phase m t := by
  unfold phase
  rw [show (t+2*m)/2 = t/2+m by omega]
  simp

theorem read_gap {m : ℕ} (big : B < m) (t : ℕ) (i j : Fin (B+1))
    (eq : phase m (t+(2*i.val+1)) = phase m (t+(2*j.val+1))) : i = j := by
  unfold phase at eq
  rw [show (t+(2*i.val+1))/2 = (t+1)/2+i.val by omega,
    show (t+(2*j.val+1))/2 = (t+1)/2+j.val by omega,Nat.cast_add,Nat.cast_add] at eq
  have e := add_left_cancel eq
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Fin.ext (e.eq_of_lt_of_lt (by omega) (by omega))

theorem replay {m : ℕ} (big : B < m) (e : ZMod m ≃ Y) (t : ℕ) :
    Injective (logbook (B:=B) (e ∘ phase m) t) := by
  intro l
  induction l generalizing t with
  | nil => intro r eq; cases r <;> simp [logbook] at *
  | cons i l ih =>
    intro r eq
    cases r with
    | nil => simp [logbook] at eq
    | cons j r =>
      simp only [logbook,List.cons.injEq] at eq
      have same := read_gap big t i j (e.injective eq.1)
      subst j
      rw [ih _ eq.2]

theorem exact_labels [Fintype Y] :
    B+1 ≤ Fintype.card Y ↔ ∃ g : ℕ → Y, (∀ t, g (t+2*Fintype.card Y) = g t) ∧
      ∀ t, Injective (logbook (B:=B) g t) := by
  constructor
  · intro cap
    have : NeZero (Fintype.card Y) := ⟨by omega⟩
    let e : ZMod (Fintype.card Y) ≃ Y := Fintype.equivOfCardEq (by rw [ZMod.card])
    exact ⟨e ∘ phase _,fun t => by simp [cyclic],replay cap e⟩
  · rintro ⟨g,_,h⟩
    exact room g 0 (h 0)

theorem independent_labels {I : Type} [Fintype I] (r : I → ℕ) :
    B+1 ≤ ∏ i, r i ↔ ∃ g : ℕ → (∀ i, Fin (r i)),
      (∀ t, g (t+2*(∏ i, r i)) = g t) ∧ ∀ t, Injective (logbook (B:=B) g t) := by
  classical
  simpa [Fintype.card_pi] using (exact_labels (Y := ∀ i, Fin (r i)) (B:=B))

-- Three labels per component maximise product at costs divisible by three.
theorem cube (m : ℕ) : m^3 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    · rw [pow_succ 3 m]
      have k := Nat.pow_le_pow_left (show 3*(m+1) ≤ 4*m by omega) 3
      rw [mul_pow,mul_pow] at k
      norm_num at k
      omega

theorem label_cost (L : List ℕ) : L.prod^3 ≤ 3^L.sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,List.sum_cons,mul_pow,pow_add]
    exact Nat.mul_le_mul (cube a) ih

theorem ternary_minimum (k : ℕ) :
    IsLeast {c | ∃ L : List ℕ, L.sum = c ∧ 3^k ≤ L.prod} (3*k) := by
  constructor
  · refine ⟨List.replicate k 3,?_,?_⟩ <;> simp [List.sum_replicate,List.prod_replicate,mul_comm]
  · rintro _ ⟨L,rfl,cap⟩
    have t := (Nat.pow_le_pow_left cap 3).trans (label_cost L)
    rw [← pow_mul,mul_comm k] at t
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp t

-- An arc with endpoints a,b has no open-radius overlap exactly at pitch 2ε.
def clear (ε a b : ℝ) := ¬ ∃ x : ℝ, |x-a| < ε ∧ |x-b| < ε

theorem pitch {ε a b : ℝ} (ord : a ≤ b) : clear ε a b ↔ 2*ε ≤ b-a := by
  constructor
  · intro h
    by_contra! bad
    apply h
    exact ⟨(a+b)/2,abs_lt.mpr ⟨by linarith,by linarith⟩,
      abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · rintro h ⟨x,l,r⟩
    linarith [(abs_lt.mp l).2,(abs_lt.mp r).1]

-- Traverse a circular track once, including the wraparound gap.
def track (ε : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  ∀ i < n, x i ≤ x (i+1) ∧ clear ε (x i) (x (i+1))

theorem perimeter {ε : ℝ} {x : ℕ → ℝ} {n : ℕ} (h : track ε n x) :
    (n:ℝ)*(2*ε) ≤ x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    obtain ⟨b,c⟩ := h n (by omega)
    push_cast
    linarith [(pitch b).mp c]

theorem uniform_track (ε : ℝ) (pos : 0 < ε) (n : ℕ) :
    track ε n (fun i => (i:ℝ)*(2*ε)) := by
  intro i _
  dsimp
  push_cast
  have a : (i:ℝ)*(2*ε) ≤ (i+1:ℝ)*(2*ε) := by linarith
  exact ⟨a,(pitch a).mpr (by linarith)⟩

end DeepThought.GapLabels
