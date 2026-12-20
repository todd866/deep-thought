import PulseProgram
namespace DeepThought.Overwrite
variable {S P H : Type}

/-- The same command acts at every depth. Each write must work after every prefix. -/
def Works (step : P → S → S) (read : S → P) : ℕ → S → Prop
  | 0, _ => True
  | n+1, s => ∀ p, read (step p s) = p ∧ Works step read n (step p s)

/-- Distinguishable starts multiply by the number of choices at each write. -/
theorem lower [Fintype P] [Fintype S] (step : P → S → S)
    (rev : ∀ p, Function.Injective (step p)) (read : S → P) (n : ℕ)
    {H : Type} [Fintype H] (start : H → S) (distinct : Function.Injective start)
    (ok : ∀ h, Works step read n (start h)) :
    Fintype.card P ^ n * Fintype.card H ≤ Fintype.card S := by
  induction n generalizing H with
  | zero => simpa using Fintype.card_le_of_injective start distinct
  | succ n ih =>
    let next (x : P × H) := step x.1 (start x.2)
    have w (p : P) (h : H) := (show ∀ a, read (step a (start h)) = a ∧
      Works step read n (step a (start h)) from ok h) p
    have inj : Function.Injective next := by
      rintro ⟨p,h⟩ ⟨q,k⟩ e
      change step p (start h) = step q (start k) at e
      have a := congrArg read e
      rw [(w p h).1,(w q k).1] at a
      subst q
      exact Prod.ext rfl (distinct (rev p e))
    have b := ih next inj (fun x => (w x.1 x.2).2)
    rwa [Fintype.card_prod,← mul_assoc,← pow_succ] at b

variable {n : ℕ} [DecidableEq P]

/-- Rotate the oldest slot to the front, swapping blank and requested labels. -/
def push (blank p : P) (s : Fin (n+1) → P) : Fin (n+1) → P :=
  Fin.cons (α := fun _ => P) (Equiv.swap blank p (s (Fin.last n))) (fun i => s i.castSucc)

theorem reversible (blank p : P) :
    Function.Injective (push (n:=n) blank p) := by
  intro s t e
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · apply (Equiv.swap blank p).injective
    simpa [push] using congrFun e 0
  · simpa [push] using congrFun e j.succ

theorem ready (blank : P) (k : ℕ) (s : Fin (n+1) → P) (bound : k ≤ n+1)
    (free : ∀ i : Fin (n+1), n+1 ≤ i.val + k → s i = blank) :
    Works (push blank) (fun v => v 0) k s := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    intro p
    constructor
    · have h := free (Fin.last n) (by simp)
      simp [push,h]
    · apply ih _ (by omega)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp; omega
      · intro h
        simp only [push,Fin.cons_succ]
        apply free
        simp only [Fin.val_castSucc,Fin.val_succ] at *
        omega

theorem attain (blank : P) (H : Type) [Fintype P] [Fintype H] (n : ℕ) :
    ∃ (step : P → ((Fin (n+1) → P) × H) → ((Fin (n+1) → P) × H))
      (read : ((Fin (n+1) → P) × H) → P),
      (∀ p, Function.Injective (step p)) ∧
      (∀ h, Works step read (n+1) ((fun _ => blank),h)) ∧
      Fintype.card ((Fin (n+1) → P) × H) = Fintype.card P ^ (n+1) * Fintype.card H := by
  let step (p : P) (x : (Fin (n+1) → P) × H) := (push blank p x.1,x.2)
  let read (x : (Fin (n+1) → P) × H) := x.1 0
  refine ⟨step,read,?_,?_,by simp⟩
  · intro p x y e
    have f := congrArg Prod.fst e
    have g := congrArg Prod.snd e
    exact Prod.ext (reversible blank p f) g
  · intro h
    have lift (k : ℕ) (s : Fin (n+1) → P) (w : Works (push blank) (fun v => v 0) k s) :
        Works step read k (s,h) := by
      induction k generalizing s with
      | zero => trivial
      | succ k ih =>
        intro p
        exact ⟨(w p).1,ih _ (w p).2⟩
    exact lift _ _ (ready blank _ _ le_rfl (fun _ _ => rfl))

/-- Two-sided tape. The negative half supplies prepared blanks. -/
def tape (blank p : P) : (ℤ → P) ≃ (ℤ → P) where
  toFun s i := if i = 0 then Equiv.swap blank p (s (-1)) else s (i-1)
  invFun s i := if i+1 = 0 then Equiv.swap blank p (s 0) else s (i+1)
  left_inv s := by
    funext i
    by_cases e : i+1 = 0
    · have : i = -1 := by omega
      subst i
      simp
    · simp [e]
  right_inv s := by
    funext i
    by_cases e : i = 0
    · subst i
      simp
    · simp [e]

theorem forever (blank : P) (k : ℕ) (s : ℤ → P) (free : ∀ i < 0, s i = blank) :
    Works (fun p => tape blank p) (fun v => v 0) k s := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    intro p
    constructor
    · simp [tape,free (-1) (by decide)]
    · apply ih
      intro i hi
      simp [tape,hi.ne,free (i-1) (by omega)]

/-- A finite projection that respects every command and the visible label
cannot keep all commands reversible, even with extra hidden states. -/
theorem noFiniteFactor [Fintype S] [Fintype P] [Nontrivial P] (blank : P)
    (project : (ℤ → P) → S) (step : P → S → S) (read : S → P)
    (commute : ∀ p s, project (tape blank p s) = step p (project s))
    (visible : ∀ s, read (project s) = s 0) :
    ¬ ∀ p, Function.Injective (step p) := by
  intro rev
  have lift (k : ℕ) (s : ℤ → P)
      (w : Works (fun p => tape blank p) (fun v => v 0) k s) :
      Works step read k (project s) := by
    induction k generalizing s with
    | zero => trivial
    | succ k ih =>
      intro p
      rw [← commute,visible]
      exact ⟨(w p).1,ih _ (w p).2⟩
  let n := Fintype.card S
  let init : ℤ → P := fun _ => blank
  have h := lower step rev read n (fun _ : Unit => project init)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => lift n init (forever blank n init (fun _ _ => rfl)))
  have b : Fintype.card P ^ n ≤ n := by simpa [n] using h
  exact (Nat.lt_two_pow_self (n:=n)).not_ge
    ((Nat.pow_le_pow_left (show 2 ≤ Fintype.card P from Fintype.one_lt_card) n).trans b)

end DeepThought.Overwrite
