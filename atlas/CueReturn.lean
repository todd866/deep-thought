import Mathlib
namespace DeepThought.CueReturn
variable {X P Y S : Type} (cue : X → P) (report : X → Y)
    (write : P → S → S) (finish : Y → S → S) (read : S → P)

/-- The controller sees a cue, exposes it, then receives a completion report.
Any workload may follow any history. -/
def Works : ℕ → S → Prop
  | 0, _ => True
  | n+1, s => ∀ x, read (write (cue x) s) = cue x ∧
      Works n (finish (report x) (write (cue x) s))

/-- A single report compatible with k cues forces k^n distinguishable states. -/
theorem growth [Fintype S] (wi : ∀ p, Function.Injective (write p))
    (fi : ∀ y, Function.Injective (finish y)) {K : Type} [Fintype K] (pick : K → X)
    (distinct : Function.Injective (cue ∘ pick)) (y : Y) (same : ∀ k, report (pick k) = y)
    (n : ℕ) {H : Type} [Fintype H] (start : H → S) (inj : Function.Injective start)
    (ok : ∀ h, Works cue report write finish read n (start h)) :
    Fintype.card K ^ n * Fintype.card H ≤ Fintype.card S := by
  induction n generalizing H with
  | zero => simpa using Fintype.card_le_of_injective start inj
  | succ n ih =>
    let next (z : K × H) := finish y (write (cue (pick z.1)) (start z.2))
    have step (k : K) (h : H) :
        read (write (cue (pick k)) (start h)) = cue (pick k) ∧
        Works cue report write finish read n (next (k,h)) := by
      have t := ok h
      rw [Works] at t
      simpa [next, same k] using t (pick k)
    have e : Function.Injective next := by
      rintro ⟨k,h⟩ ⟨l,j⟩ eq
      have a : write (cue (pick k)) (start h) = write (cue (pick l)) (start j) := fi y eq
      have d := congrArg read a
      rw [(step k h).1, (step l j).1] at d
      have kl : k = l := distinct d
      subst l
      exact Prod.ext rfl (inj (wi _ a))
    have t := ih next e (fun z => (step z.1 z.2).2)
    rwa [Fintype.card_prod, ← mul_assoc, ← pow_succ] at t

def Reusable : Prop :=
  ∃ (M : Type) (_ : Fintype M) (w : P → M → M) (f : Y → M → M)
    (r : M → P) (s : M), (∀ p, Function.Injective (w p)) ∧
    (∀ y, Function.Injective (f y)) ∧ ∀ n, Works cue report w f r n s

theorem necessary (reuse : Reusable cue report) (x z : X) (same : report x = report z) :
    cue x = cue z := by
  obtain ⟨M, inst, w, f, r, s, wi, fi, ok⟩ := reuse
  let _ := inst
  by_contra h
  let pick : Bool → X := fun b => if b then x else z
  have d : Function.Injective (cue ∘ pick) := by
    intro i j
    cases i <;> cases j <;> simp [pick, h, Ne.symm h]
  have t := growth cue report w f r wi fi pick d (report z)
    (by intro k; cases k <;> simp [pick, same]) (Fintype.card M)
    (fun _ : Unit => s) (by intro a b _; exact Subsingleton.elim _ _) (fun _ => ok _)
  simp only [Fintype.card_bool, Fintype.card_unit, mul_one] at t
  exact (Nat.lt_two_pow_self).not_ge t

theorem sufficient [Fintype P] [Nonempty P]
    (same : ∀ x z, report x = report z → cue x = cue z) : Reusable cue report := by
  classical
  let blank := Classical.arbitrary P
  let g : Y → P := fun y => if h : ∃ x, report x = y then cue h.choose else blank
  have dec (x : X) : g (report x) = cue x := by
    have ex : ∃ z, report z = report x := ⟨x,rfl⟩
    simp only [g, dite_eq_left ex]
    exact same _ _ ex.choose_spec
  refine ⟨P, inferInstance, fun p => Equiv.swap blank p, fun y => Equiv.swap blank (g y),
    id, blank, fun _ => (Equiv.swap _ _).injective, fun _ => (Equiv.swap _ _).injective, ?_⟩
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Works]
    intro x
    simp [dec, ih]

theorem criterion [Fintype P] [Nonempty P] :
    Reusable cue report ↔ ∀ x z, report x = report z → cue x = cue z :=
  ⟨necessary cue report, sufficient cue report⟩


/-- Indices name 1,10,20,40,400 in order. -/
def extreme (i : Fin 5) : Bool := decide (i.val = 0 ∨ i.val = 4)
def cut (k : ℕ) (i : Fin 5) : Bool := decide (i.val < k)
def band (i : Fin 5) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 4 then 2 else 1

theorem direct_return : Reusable extreme extreme :=
  sufficient _ _ (fun _ _ h => h)

theorem band_return : Reusable extreme band := by
  apply sufficient
  decide

theorem band_order : Monotone band := by
  show ∀ ⦃i j : Fin 5⦄, i ≤ j → band i ≤ band j
  decide

theorem ordered_minimum {q : ℕ} (f : Fin 5 → Fin q) (mono : Monotone f)
    (ok : Reusable extreme f) : 3 ≤ q := by
  have a : f 0 < f 1 := lt_of_le_of_ne (mono (by decide : (0:Fin 5) ≤ 1))
    (fun e => (by decide : extreme 0 ≠ extreme 1) (necessary _ _ ok _ _ e))
  have b : f 1 < f 4 := lt_of_le_of_ne (mono (by decide : (1:Fin 5) ≤ 4))
    (fun e => (by decide : extreme 1 ≠ extreme 4) (necessary _ _ ok _ _ e))
  omega

theorem threshold_growth (k n : ℕ) [Fintype S]
    (w f : Bool → S → S) (r : S → Bool) (s : S)
    (wi : ∀ p, Function.Injective (w p)) (fi : ∀ y, Function.Injective (f y))
    (ok : Works extreme (cut k) w f r n s) : 2^n ≤ Fintype.card S := by
  let pick : Bool → Fin 5 := fun b => if b then (if k ≤ 1 then 4 else 0) else 1
  have h : ∀ b, extreme (pick b) = b := by
    intro b
    cases b <;> by_cases t : k ≤ 1 <;> simp [extreme, pick, t]
  have d : Function.Injective (extreme ∘ pick) := by
    intro i j e
    simpa [Function.comp, h] using e
  have a : ∀ b, cut k (pick b) = cut k 1 := by
    intro b
    cases b <;> by_cases t : k ≤ 1 <;> simp [cut, pick, t] <;> omega
  have u := growth extreme (cut k) w f r wi fi pick d _ a n
    (fun _ : Unit => s) (by intro i j _; exact Subsingleton.elim _ _) (fun _ => ok)
  simpa using u

end DeepThought.CueReturn
