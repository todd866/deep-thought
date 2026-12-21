import AutoMirror
namespace DeepThought.MicroController
open DeepThought.PortPairs DeepThought.PairProgram DeepThought.PortTour
open DeepThought.SwitchWord DeepThought.AutoMirror
noncomputable section
variable {X Y C : Type*} {B V : X → X} {L : ℕ}

def crossing (B V : X → X) (z : Grid X L) : Grid X L :=
  if h : z.2.val < 2*L then
    (if z.2.val = L then V z.1 else z.1, ⟨z.2.val+1,by omega⟩)
  else (B z.1,0)

theorem wiring (p : Pairs B V) (hl : 0 < L) :
    (crossing B V : Grid X L → _) = changed B V ∘ site B id := by
  funext z
  obtain ⟨⟨a,i⟩,rfl⟩ := (twice (L := L) p).surjective z
  rw [Function.comp_apply,stable_site p,changed,twice p _]
  change _ = renameArm V ((link B V ∘ site B V) (a,i))
  rw [action p hl]
  by_cases h : i.val < 2*L
  · by_cases l : i.val < L
    · simp [crossing,advance,renameArm,h,l.ne,l.le,show i.val+1 ≤ L by omega]
    by_cases e : i.val = L
    · simp [crossing,advance,renameArm,e,show L < 2*L by omega]
    · simp [crossing,advance,renameArm,h,e,show ¬ i.val ≤ L by omega,
        show ¬ i.val+1 ≤ L by omega]
  · simp [crossing,advance,renameArm,h,show ¬ i.val ≤ L by omega,prog]

variable (d : Controller Y C) {U : C → X → X} (p : ∀ c, Pairs B (U c))
include p
theorem joint : Pairs (mirror d B) (gate d U) :=
  let q := closed d p
  ⟨q.link,q.site,q.across,q.distinct⟩

local notation "F" => crossing (L := L) (mirror d B) (gate d U)
theorem blocks (hl : 0 < L) (a : X × Y) (k : ℕ) :
    F^[k*(2*L+1)] (a,0) = ((step d B U)^[k] a,0) := by
  rw [wiring (joint d p) hl]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,Function.iterate_add_apply,ih,
      (hardware (joint d p) hl).2.2,Function.iterate_succ_apply']
    rfl

theorem trace_at (hl : 0 < L) (a : X × Y) (k i : ℕ) (hi : i ≤ 2*L) :
    let b := (step d B U)^[k] a
    F^[k*(2*L+1)+i] (a,0) = (if i ≤ L then b else gate d U b,⟨i,by omega⟩) := by
  dsimp only
  rw [Nat.add_comm,Function.iterate_add_apply,blocks d p hl,wiring (joint d p) hl,
    transfer (joint d p) hl,stage _ _ _ hi]
  rfl

theorem held (hl : 0 < L) (a : X × Y) (k i : ℕ) (hi : i ≤ 2*L) :
    d.emit (F^[k*(2*L+1)+i] (a,0)).1.2 = signal d a.2 k := by
  rw [trace_at d p hl a k i hi]
  split <;> simp [gate,d.same,controller_path,signal]

theorem midpoint (hl : 0 < L) (a : X × Y) (k : ℕ) :
    (F^[k*(2*L+1)+(L+1)] (a,0)).1.2 = d.K ((tick d)^[k] a.2) := by
  rw [trace_at d p hl a k (L+1) (by omega)]
  simp [gate,controller_path]

/-- Two consecutive silent midpoints force a two-step return of the controller. -/
theorem short_cycle (hl : 0 < L) (a : X × Y) (k : ℕ)
    (still : ∀ j ∈ [k,k+1], (F^[j*(2*L+1)+(L+1)] (a,0)).1.2 =
      (F^[j*(2*L+1)] (a,0)).1.2) :
    (tick d)^[k+2] a.2 = (tick d)^[k] a.2 := by
  have fixed (j : ℕ) (h : j ∈ [k,k+1]) : d.K ((tick d)^[j] a.2) = (tick d)^[j] a.2 := by
    have e := still j h
    rw [midpoint d p hl,blocks d p hl] at e
    exact e.trans (controller_path d B U a j)
  have go (j : ℕ) (h : j ∈ [k,k+1]) : (tick d)^[j+1] a.2 = d.J ((tick d)^[j] a.2) := by
    rw [Function.iterate_succ_apply']
    exact congrArg d.J (fixed j h)
  rw [go (k+1) (by simp),go k (by simp),d.j _]

theorem excluded (hl : 0 < L) (z : Grid (X × Y) L) (i : ℕ) :
    F^[i] z ≠ site (mirror d B) id z := by
  rw [wiring (joint d p) hl]
  exact separate (stable_links (joint d p) hl) z i

omit p in
theorem restored {w : ℕ → C} {n : ℕ} (h : ¬ Pal w n) (hl : 0 < L) :
    ∃ (W : C → Cell n → Cell n) (x : Cell n),
      (∀ c, Pairs base (W c)) ∧
      (crossing (L := L) (mirror (minimal w n) base) (gate (minimal w n) W))^[(n+1)*(2*L+1)]
        ((x,start w n),0) = ((base x,start w n),0) := by
  obtain ⟨W,x,q,r⟩ := reuse h
  exact ⟨W,x,q,by rw [blocks _ q hl,r]⟩
end
end DeepThought.MicroController
