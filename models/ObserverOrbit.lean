import ObserverCube
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace DeepThought.ObserverOrbit
open Filter Topology TopologicalSpace

abbrev Level := Set.Icc (-1:ℝ) 1
abbrev State := ℤ → Level

def advance : State ≃ₜ State where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

theorem iterate (x : State) (n : ℕ) (i : ℤ) :
    (advance^[n] x) i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (advance^[n] x) (i+1) = _
    rw [ih]
    congr 1
    omega

def center (k : ℕ) := k*k+k
def tape (targets : ℕ → State) (i : ℤ) : Level :=
  let k := Nat.sqrt i.toNat
  targets (Nat.unpair k).1 (i-center k)

theorem block (targets : ℕ → State) (k : ℕ) (i : ℤ)
    (radius : i.natAbs ≤ k) :
    (advance^[center k] (tape targets)) i = targets (Nat.unpair k).1 i := by
  rw [iterate]
  have hs : k = Nat.sqrt (i+center k).toNat := by
    rw [Nat.eq_sqrt]
    unfold center
    rw [show (k+1)*(k+1) = k*k+2*k+1 by ring]
    omega
  unfold tape
  rw [← hs]
  simp

def splice (x : State) (past : ObserverCube.Code) : State :=
  fun i => if i < 0 then past (-i-1).toNat else x i

theorem approaches (past : ObserverCube.Code) (targets : ℕ → State) (j : ℕ) :
    Tendsto (fun n => advance^[center (Nat.pair j n)] (splice (tape targets) past))
      atTop (𝓝 (targets j)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  have h := hn.trans (Nat.right_le_pair j n)
  have pos : 0 ≤ i + center (Nat.pair j n) := by unfold center; omega
  rw [iterate, splice, ite_eq_right (not_lt.mpr pos), ← iterate (tape targets) (center (Nat.pair j n)) i, block targets _ i h, Nat.unpair_pair]

theorem dense : ∃ x : State, ∀ past : ObserverCube.Code, DenseRange (fun n : ℕ => advance^[n] (splice x past)) := by
  let _ : Nonempty State := ⟨fun _ => ⟨0, by constructor <;> norm_num⟩⟩
  let targets := denseSeq State
  refine ⟨tape targets, ?_⟩
  intro past
  have sub : Set.range targets ⊆ closure (Set.range (fun n : ℕ => advance^[n] (splice (tape targets) past))) := by
    rintro _ ⟨j,rfl⟩
    exact mem_closure_of_tendsto (approaches past targets j)
      (Eventually.of_forall fun n => ⟨center (Nat.pair j n), rfl⟩)
  intro y
  exact closure_minimal sub isClosed_closure (denseRange_denseSeq State y)

def readout (x : State) (n : ℕ) : ℝ :=
  (-1:ℝ)^n * (2 + ((advance^[n] x) 0).val)

theorem periodicSign (x : State) (n : ℕ) :
    0 < readout x n ↔ 0 < (-1:ℝ)^n := by
  have h := ((advance^[n] x) 0).property.1
  exact mul_pos_iff_of_pos_right (by linarith)

theorem amplitudes (x y : State) :
    readout x = readout y ↔ ∀ i : ℤ, 0 ≤ i → x i = y i := by
  constructor
  · intro h i hi
    have a := congrFun h i.toNat
    simp only [readout, iterate, zero_add, Int.toNat_of_nonneg hi] at a
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : (-1:ℝ)^i.toNat ≠ 0) a))
  · intro h
    funext n
    simp only [readout, iterate, zero_add, h n (by omega)]

theorem hiddenPast (x : State) (past : ObserverCube.Code) :
    readout (splice x past) = readout x :=
  (amplitudes _ _).mpr (fun i hi => by simp [splice, not_lt.mpr hi])

theorem pastEmbedding (x : State) : Topology.IsClosedEmbedding (splice x) := by
  have c : Continuous (splice x) := by
    apply continuous_pi
    intro i
    by_cases hi : i < 0
    · simpa only [splice, ite_eq_left hi] using
        (continuous_apply (-i-1).toNat : Continuous (fun a : ObserverCube.Code => a (-i-1).toNat))
    · simp only [splice, ite_eq_right hi]
      exact continuous_const
  apply c.isClosedEmbedding
  intro a b eq
  funext n
  have h := congrFun eq (-(n:ℤ)-1)
  simpa [splice, show -(n:ℤ)-1 < 0 by omega, show -(-(n:ℤ)-1)-1 = (n:ℤ) by omega] using h

end DeepThought.ObserverOrbit
