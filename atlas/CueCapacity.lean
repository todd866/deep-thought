import SyncCounter
import CueReturn
namespace DeepThought.CueCapacity
open CueReturn
open scoped Classical
noncomputable section

variable {X P Y S : Type} (cue : X → P) (report : X → Y)
    (write : P → S → S) (finish : Y → S → S) (read : S → P)
    [Fintype P]

/-- Count *before* the last report, when all cues must be distinguishable. -/
theorem lower [Fintype S] (onto : Function.Surjective cue)
    (wi : ∀ p, Function.Injective (write p)) (fi : ∀ y, Function.Injective (finish y))
    {K : Type} [Fintype K] (pick : K → X) (distinct : Function.Injective (cue ∘ pick))
    (y : Y) (same : ∀ k, report (pick k) = y)
    (n : ℕ) {H : Type} [Fintype H] (start : H → S) (inj : Function.Injective start)
    (ok : ∀ h, Works cue report write finish read (n+1) (start h)) :
    Fintype.card P * Fintype.card K ^ n * Fintype.card H ≤ Fintype.card S := by
  induction n generalizing H with
  | zero =>
    have get (p : P) (h : H) : read (write p (start h)) = p := by
      obtain ⟨x,rfl⟩ := onto p
      have t := ok h
      rw [Works] at t
      exact (t x).1
    let disp (z : P × H) := write z.1 (start z.2)
    have d : Function.Injective disp := by
      rintro ⟨p,h⟩ ⟨q,j⟩ e
      change write p (start h) = write q (start j) at e
      have a := congrArg read e
      rw [get, get] at a
      subst q
      exact Prod.ext rfl (inj (wi p e))
    simpa using Fintype.card_le_of_injective disp d
  | succ n ih =>
    let next (z : K × H) := finish y (write (cue (pick z.1)) (start z.2))
    have step (k : K) (h : H) :
        read (write (cue (pick k)) (start h)) = cue (pick k) ∧
        Works cue report write finish read (n+1) (next (k,h)) := by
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
    simpa only [Fintype.card_prod, pow_succ, mul_assoc] using t

variable {k : ℕ} (code : X → Fin k)

def put {n : ℕ} (blank p : P) (s : P × Fin n) := (Equiv.swap blank p s.1, s.2)

theorem pack (n : ℕ) (blank : P)
    (h : ∀ a b, report a = report b → (cue a = cue b ↔ code a = code b)) (y : Y) :
    ∃ f : Equiv.Perm (P × Fin (k^n)), ∀ x, report x = y →
      ∀ j : Fin (k^n), ∀ e : j.val*k+(code x).val < k^n,
        f (cue x,j) = (blank, ⟨j.val*k+(code x).val,e⟩) := by
  let T := {z : X × Fin (k^n) // report z.1 = y ∧ z.2.val*k+(code z.1).val < k^n}
  let src (z : T) := (cue z.val.1, z.val.2)
  let dst (z : T) : P × Fin (k^n) :=
    (blank, ⟨z.val.2.val*k+(code z.val.1).val, z.property.2⟩)
  have eq (u v : T) : src u = src v ↔ dst u = dst v := by
    have d := h u.val.1 v.val.1 (u.property.1.trans v.property.1.symm)
    simp only [src, dst, Prod.mk.injEq, d, true_and, Fin.ext_iff]
    constructor
    · rintro ⟨a,b⟩
      rw [a,b]
    · intro e
      have a := congrArg (fun i => i % k) e
      simp only [Nat.add_mod, Nat.mul_mod_left,
        zero_add, Nat.mod_eq_of_lt (code u.val.1).isLt,
        Nat.mod_eq_of_lt (code v.val.1).isLt] at a
      have hk : 0 < k := (code u.val.1).pos
      exact ⟨a, mul_right_cancel₀ hk.ne' (by omega)⟩
  obtain ⟨f,hf⟩ := SyncCounter.extend src dst eq
  exact ⟨f, fun x hx j e => hf ⟨(x,j),hx,e⟩⟩

theorem attain (hk : 0 < k) (blank : P) (n : ℕ)
    (h : ∀ a b, report a = report b → (cue a = cue b ↔ code a = code b)) :
    ∃ (w : P → P × Fin (k^n) → P × Fin (k^n)) (f : Y → P × Fin (k^n) → P × Fin (k^n)),
      (∀ p, Function.Injective (w p)) ∧ (∀ y, Function.Injective (f y)) ∧
      Works cue report w f Prod.fst (n+1) (blank, ⟨0, pow_pos hk n⟩) := by
  choose f useF using pack cue report code n blank h
  refine ⟨put blank, fun y => f y, ?_, fun y => (f y).injective, ?_⟩
  · intro p a b e
    have u := congrArg Prod.fst e
    have v := congrArg Prod.snd e
    exact Prod.ext ((Equiv.swap blank p).injective u) v
  suffices aux : ∀ t d, d+t = n → ∀ j : Fin (k^n), j.val < k^d →
      Works cue report (put blank) (fun y => f y) Prod.fst (t+1) (blank,j) by
    exact aux n 0 (by omega) ⟨0, pow_pos hk n⟩ (by simp)
  intro t
  induction t with
  | zero =>
    intro d _ j _
    rw [Works]
    intro x
    simp [put, Works]
  | succ t ih =>
    intro d hd j hj
    rw [Works]
    intro x
    have e : j.val*k+(code x).val < k^(d+1) := by
      rw [pow_succ]
      have b := Nat.mul_le_mul_right k hj
      rw [Nat.succ_mul] at b
      omega
    have bound := lt_of_lt_of_le e (Nat.pow_le_pow_right hk (show d+1 ≤ n by omega))
    simp only [put, Equiv.swap_apply_left, true_and]
    rw [useF (report x) x rfl j bound]
    exact ih (d+1) (by omega) _ e

abbrev options (y : Y) := {p : P // ∃ x, report x = y ∧ cue x = p}

theorem codes (cap : ∀ y, Fintype.card (options cue report y) ≤ k) :
    ∃ c : X → Fin k, ∀ a b, report a = report b → (cue a = cue b ↔ c a = c b) := by
  have embed : ∀ y, Nonempty (options cue report y ↪ Fin k) := by
    intro y
    apply Function.Embedding.nonempty_of_card_le
    simpa using cap y
  let e := fun y => (embed y).some
  refine ⟨fun x => e (report x) ⟨cue x,x,rfl,rfl⟩, ?_⟩
  intro a b h
  have eq : ∀ y (ha : report a = y) (hb : report b = y),
      cue a = cue b ↔ e y ⟨cue a,a,ha,rfl⟩ = e y ⟨cue b,b,hb,rfl⟩ := by
    intro y ha hb
    rw [(e y).injective.eq_iff, Subtype.mk.injEq]
  exact (show ∀ y (ha : report a = y), cue a = cue b ↔
      e (report a) ⟨cue a,a,rfl,rfl⟩ = e y ⟨cue b,b,h.symm.trans ha,rfl⟩ from by
    intro y ha
    subst y
    exact eq _ rfl h.symm) _ h

def Fits (n budget : ℕ) : Prop :=
  ∃ (M : Type) (_inst : Fintype M) (w : P → M → M) (f : Y → M → M)
    (r : M → P) (s : M), Fintype.card M ≤ budget ∧
    (∀ p, Function.Injective (w p)) ∧ (∀ y, Function.Injective (f y)) ∧
    Works cue report w f r n s

theorem capacity (onto : Function.Surjective cue) (blank : P) (hk : 0 < k)
    (cap : ∀ y, Fintype.card (options cue report y) ≤ k)
    (y : Y) (sharp : Fintype.card (options cue report y) = k) (n budget : ℕ) :
    Fits cue report (n+1) budget ↔ Fintype.card P * k^n ≤ budget := by
  constructor
  · rintro ⟨M,inst,w,f,r,s,hb,wi,fi,ok⟩
    let _ := inst
    let pick := fun a : options cue report y => a.property.choose
    have d : Function.Injective (cue ∘ pick) := by
      intro a b h
      change cue (pick a) = cue (pick b) at h
      exact Subtype.ext (a.property.choose_spec.2.symm.trans (h.trans b.property.choose_spec.2))
    have u := lower cue report w f r onto wi fi pick d y
      (fun a => a.property.choose_spec.1) n (fun _ : Unit => s)
      (by intro a b _; exact Subsingleton.elim _ _) (fun _ => ok)
    rw [sharp, Fintype.card_unit, mul_one] at u
    exact u.trans hb
  · intro h
    obtain ⟨c,hc⟩ := codes cue report cap
    obtain ⟨w,f,wi,fi,ok⟩ := attain cue report c hk blank n hc
    exact ⟨P × Fin (k^n), inferInstance, w, f, Prod.fst, _, by simpa using h, wi, fi, ok⟩

end
end DeepThought.CueCapacity
