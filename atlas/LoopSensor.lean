import FourthBlind
namespace DeepThought.LoopSensor
open DeepThought.PairSensor DeepThought.TripleSensor DeepThought.Selector
noncomputable section
abbrev F := ZMod 2
abbrev GroupId := F × F
abbrev Label := F × GroupId × F
abbrev Word := Bits 8

def groupId (i : Fin 8) : GroupId := (↑(i.val / 2), ↑(i.val / 4))
def side (i : Fin 8) : F := ↑i.val

theorem labels : ∀ i j, groupId i = groupId j → side i = side j → i = j := by decide

def total {A : Type} [AddCommMonoid A] [Module F A] (f : Fin 8 → A) (x : Word) :=
  ∑ i, x i • f i

theorem addSite {A : Type} [AddCommMonoid A] [Module F A] (f : Fin 8 → A)
    (x : Word) (i : Fin 8) : total f (tip x i) = total f x + f i := by
  simp [total,tip,unitAt,step,add_smul,Finset.sum_add_distrib,ite_smul]

def bucket (g : GroupId) := total (fun i => if groupId i = g then (1:F) else 0)
def twist (x : Word) := bucket (0,0) x * bucket (1,0) x * bucket (0,1) x
def raw (x : Word) : Label :=
  (total (fun _ => (1:F)) x, total groupId x, total side x + twist x)

theorem localInj (x : Word) : Function.Injective (fun i => raw (tip x i)) := by
  intro i j h
  have g := congrArg (fun z : Label => z.2.1) h
  simp only [raw,addSite,add_right_inj] at g
  have t : twist (tip x i) = twist (tip x j) := by
    simp only [twist,bucket,addSite,g]
  have s := congrArg (fun z : Label => z.2.2) h
  simp only [raw,addSite,t,add_left_inj,add_right_inj] at s
  exact labels i j g s

def pack : Label ≃ Bits 4 := Fintype.equivOfCardEq (by
  simp [Label,GroupId,F,Bits,ZMod.card])
def record (x : Word) := pack (raw x)
def alarm (v : Bits 4) (y : Fin 8 → Tag) := decide (v ≠ record (readBits y))

theorem optimal : TripleSensor.Works record alarm := by
  intro x i j k
  unfold alarm record
  rw [response,read_reset]
  cases k with
  | none =>
    rw [show step (n := 8) none = 0 from rfl,add_zero]
    have eq : raw (tip x i) = raw (tip x j) ↔ i = j := (localInj x).eq_iff
    simp [eq]
  | some k =>
    have diff : raw (tip x i) ≠ raw (tip x j + step (some k)) := by
      change raw (tip x i) ≠ raw (tip (tip x j) k)
      intro e
      have t := congrArg Prod.fst e
      simp only [raw,addSite] at t
      exact one_ne_zero (add_left_cancel (t.symm.trans (add_zero _).symm))
    simp [diff]

def start : Word := ![0,1,1,0,1,0,1,0]
def trace (x : Word) (i j k l : Fin 8) :=
  let y := tip x i
  let z := tip y j
  let w := tip z k
  [raw x, raw y, raw z, raw w, raw (tip w l)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sameTrace :
    trace 0 0 2 0 2 = trace start 1 2 0 3 := by decide

theorem returns : tip (tip (tip (tip (0 : Word) 0) 2) 0) 2 = 0 := by
  rw [FourthBlind.commute _ 2 0, FourthBlind.undo, FourthBlind.undo]

theorem moves : tip (tip (tip (tip start 1) 2) 0) 3 ≠ start := by
  intro h
  have e := congrFun h 0
  revert e
  decide

/-- Two cyclic lifts. Only the target record is supplied at each step. -/
def short : Fin 8 → Word := ![0, unitAt 0, tip (unitAt 0) 2, unitAt 2,
  0, unitAt 0, tip (unitAt 0) 2, unitAt 2]

def shifted := tip (tip (tip (tip start 1) 2) 0) 3
def long : Fin 8 → Word :=
  ![start, tip start 1, tip (tip start 1) 2, tip (tip (tip start 1) 2) 0,
    shifted, tip shifted 1, tip (tip shifted 1) 2, tip (tip (tip shifted 1) 2) 0]

def shortSite : Fin 8 → Fin 8 := ![0,2,0,2,0,2,0,2]
def longSite : Fin 8 → Fin 8 := ![1,2,0,3,1,2,0,3]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem edges : ∀ t : Fin 8, ∀ i : Fin 8,
    short (t+1) i = tip (short t) (shortSite t) i ∧
    long (t+1) i = tip (long t) (longSite t) i := by decide

theorem sameCycle : ∀ t : Fin 8, raw (short t) = raw (long t) := by decide

def phase : ℕ → Fin 8
  | 0 => 0
  | t+1 => phase t + 1

def run (p : Fin 8 → Word) (t : ℕ) := p (phase t)
def legal (p : ℕ → Word) := ∀ t, ∃ i, p (t+1) = tip (p t) i

theorem legalRuns : legal (run short) ∧ legal (run long) := by
  constructor
  · intro t
    refine ⟨shortSite (phase t), ?_⟩
    simp only [run,phase]
    exact funext (fun i => (edges _ i).1)
  · intro t
    refine ⟨longSite (phase t), ?_⟩
    simp only [run,phase]
    exact funext (fun i => (edges _ i).2)

theorem identicalForever : record ∘ run short = record ∘ run long := by
  funext t
  exact congrArg pack (sameCycle (phase t))

theorem noReturnTest :
    ¬ ∃ test : (ℕ → Bits 4) → Prop, ∀ p : ℕ → Word, legal p →
      (test (record ∘ p) ↔ p 4 = p 0) := by
  rintro ⟨test,h⟩
  have a := (h _ legalRuns.1).mpr (by rfl)
  rw [identicalForever] at a
  exact moves ((h _ legalRuns.2).mp a)

/-- Given the starting state and the next label there is at most one step. -/
theorem fixedStart (p q : ℕ → Word) (hp : legal p) (hq : legal q)
    (init : p 0 = q 0) (e : record ∘ p = record ∘ q) : p = q := by
  funext t
  induction t with
  | zero => exact init
  | succ t ih =>
    obtain ⟨i,hi⟩ := hp t
    obtain ⟨j,hj⟩ := hq t
    have v := congrFun e (t+1)
    simp only [Function.comp_apply,record,hi,hj,ih] at v
    rw [hi,hj,ih,localInj (q t) (pack.injective v)]
end
end DeepThought.LoopSensor
