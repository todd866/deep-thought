import RingSparse
namespace DeepThought.RingBath
open DeepThought.RingRelax DeepThought.RingSparse DeepThought.RingPack
noncomputable section

abbrev Line := ℤ → ℝ
abbrev Stream := ℕ → Line

def out (x y : Line) (i : ℤ) := ((x i + y i) + (x (i+1) - y (i+1)))/2
def detail (x y : Line) (i : ℤ) := ((x i + y i) - (x (i+1) - y (i+1)))/2
def recoverX (a b : Line) (i : ℤ) := ((a i + b i) + (a (i-1) - b (i-1)))/2
def recoverY (a b : Line) (i : ℤ) := ((a i + b i) - (a (i-1) - b (i-1)))/2

theorem unpack (x y : Line) :
    recoverX (out x y) (detail x y) = x ∧ recoverY (out x y) (detail x y) = y := by
  constructor <;> funext i <;> simp only [recoverX,recoverY,out,detail,sub_add_cancel] <;> ring

theorem repack (a b : Line) :
    out (recoverX a b) (recoverY a b) = a ∧ detail (recoverX a b) (recoverY a b) = b := by
  constructor <;> funext i <;> simp only [out,detail,recoverX,recoverY,add_sub_cancel_right] <;> ring

def flux (x y : Line) (i : ℤ) := (x i - y i)^2/2

theorem balance (x y : Line) (i : ℤ) :
    out x y i ^ 2 + detail x y i ^ 2 - (x i ^ 2 + y i ^ 2) =
    flux x y (i+1) - flux x y i := by
  unfold out detail flux
  ring

theorem interval (x y : Line) (a : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (out x y (a+j)^2 + detail x y (a+j)^2 -
        (x (a+j)^2 + y (a+j)^2))) = flux x y (a+n) - flux x y a := by
  simp_rw [balance]
  simpa [add_assoc] using Finset.sum_range_sub (fun j : ℕ => flux x y (a+j)) n

structure State where
  visible : Line
  incoming : Stream
  outgoing : Stream

def push (u : Line) (s : Stream) : Stream
  | 0 => u
  | n+1 => s n

def pop (s : Stream) : Stream := fun n => s (n+1)

theorem restore (s : Stream) : push (s 0) (pop s) = s := by
  funext n
  cases n <;> rfl

def tick (s : State) : State :=
  ⟨out s.visible (s.incoming 0), pop s.incoming,
    push (detail s.visible (s.incoming 0)) s.outgoing⟩

def undo (s : State) : State :=
  ⟨recoverX s.visible (s.outgoing 0),
    push (recoverY s.visible (s.outgoing 0)) s.incoming, pop s.outgoing⟩

theorem backward (s : State) : undo (tick s) = s := by
  rcases s with ⟨x,y,z⟩
  change State.mk (recoverX (out x (y 0)) (detail x (y 0)))
    (push (recoverY (out x (y 0)) (detail x (y 0))) (pop y)) z = _
  rw [(unpack x (y 0)).1,(unpack x (y 0)).2,restore]

theorem forward (s : State) : tick (undo s) = s := by
  rcases s with ⟨a,y,z⟩
  change State.mk (out (recoverX a (z 0)) (recoverY a (z 0))) y
    (push (detail (recoverX a (z 0)) (recoverY a (z 0))) (pop z)) = _
  rw [(repack a (z 0)).1,(repack a (z 0)).2,restore]

def dynamics : Equiv.Perm State := ⟨tick,undo,backward,forward⟩

def run (s : State) : ℕ → State
  | 0 => s
  | t+1 => tick (run s t)

theorem rewind (s : State) (t : ℕ) : undo^[t] (run s t) = s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,Function.iterate_succ_apply,backward,ih]

def start (x : Profile) : State :=
  ⟨fun i => if 0 ≤ i then x i.toNat else 0, fun _ _ => 0, fun _ _ => 0⟩

theorem fresh (x : Profile) (t : ℕ) : (run (start x) t).incoming = fun _ _ => 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,tick,ih]; rfl

theorem projection (x : Profile) (t i : ℕ) :
    (run (start x) t).visible i = phases x (fun _ => 0) t i := by
  induction t generalizing i with
  | zero => simp [run,start,phases]
  | succ t ih =>
    rw [run,phases]
    simp only [tick,out,fresh,adjust,RingRelax.residual]
    rw [← Nat.cast_succ,ih i,ih (i+1)]
    ring

def readLocal (s : State) (t : ℕ) (i : ℤ) :=
  s.visible i + ∑ j ∈ Finset.range t, s.outgoing j i

theorem telescope (s : State) (t : ℕ) (i : ℤ) :
    readLocal (tick s) (t+1) i = readLocal s t i + s.incoming 0 i := by
  unfold readLocal
  rw [Finset.sum_range_succ']
  simp only [tick,push,out,detail]
  ring

theorem localRecovery (x : Profile) (t i : ℕ) :
    readLocal (run (start x) t) t i = x i := by
  induction t with
  | zero => simp [readLocal,run,start]
  | succ t ih => rw [run,telescope,ih,fresh]; simp

theorem trace (x : Profile) (t j : ℕ) (i : ℤ) :
    (run (start x) (t+1+j)).outgoing j i =
      detail (run (start x) t).visible (fun _ => 0) i := by
  induction j with
  | zero =>
    rw [Nat.add_zero,run]
    simp only [tick,push,fresh]
  | succ j ih =>
    rw [← Nat.add_assoc,run]
    exact ih

def saved (x : Profile) (t i : ℕ) :=
  ∑ j ∈ Finset.range t, (run (start x) t).outgoing j i

theorem archiveBit (x : Profile) (N k : ℕ) (bits : ℕ → Bool) (t j : ℕ) (ht : k ≤ t) :
    let i := N+j*(k+1)
    |saved (addSignal x N k bits) t i - saved x t i - (if bits j then (1:ℝ) else 0)| ≤ (1/2:ℝ)^k := by
  intro i
  let y := addSignal x N k bits
  have a := localRecovery y t i
  have b := localRecovery x t i
  change (run (start y) t).visible (i:ℤ) + saved y t i = y i at a
  change (run (start x) t).visible (i:ℤ) + saved x t i = x i at b
  rw [projection] at a b
  have d : RingDelay.diff y x = signal N k bits := by funext s; simp [RingDelay.diff,y,addSignal]
  have bit : y i - x i = (if bits j then (1:ℝ) else 0) := by simpa [y,i,addSignal,signal] using readBit N k bits j
  have l := late N k bits ht i
  rw [← d, ← RingNoise.difference y x (fun _ => 0)] at l
  unfold RingDelay.diff at l
  change |saved y t i - saved x t i - _| ≤ _
  rw [abs_le] at l ⊢
  constructor <;> linarith

/-- The same initial bath is used for every bitstream. -/
theorem reversibleFamily (x : Profile) (sites : ℕ → Finset ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ k N : ℕ, ∀ bits : ℕ → Bool,
      let s := start (addSignal x N k bits)
      (∀ i : ℕ, |s.visible (i:ℤ) - x i| ≤ 1) ∧
      (∀ t i, i ∈ sites t ∨ k ≤ t →
        fits r ((run s t).visible i) ((run (start x) t).visible i)) ∧
      ∀ t j, readLocal (run s t) t (N+j*(k+1) : ℕ) - x (N+j*(k+1)) =
        if bits j then 1 else 0 := by
  obtain ⟨k,N,h⟩ := arbitraryPrecision x (fun _ => 0) sites hr
  refine ⟨k,N,fun bits => ?_⟩
  obtain ⟨amp,code,seen⟩ := h bits
  dsimp only
  refine ⟨fun i => ?_,fun t i hi => ?_,fun t j => ?_⟩
  · simpa [start] using amp i
  · rw [projection,projection]
    exact seen t i hi
  · rw [localRecovery]
    exact code j

end
end DeepThought.RingBath
