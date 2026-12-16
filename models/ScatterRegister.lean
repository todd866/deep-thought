import ScatterTorus
import CommitHistory

/-! Give a separate pointer direct access to the successive phases
of a fixed initial state. Carry its last position into the next block.
A finite record fixes precisely a prefix, leaving a whole infinite
torus. The exact infinite record identifies the original state. -/
namespace DeepThought.ScatterRegister
open ScatterCube ScatterPairs ScatterTorus CommitHistory
noncomputable section

/-- Each addressed operation on the whole input and one pointer is reversible. -/
def gate (n : ℕ) (t : ℝ) : (Torus × Circle) ≃ₜ (Torus × Circle) where
  toFun p := (p.1,rotate t (p.1 n) * p.2)
  invFun p := (p.1,(rotate t (p.1 n))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk
    ((moving.comp (continuous_const.prodMk ((continuous_apply n).comp continuous_fst))).mul
      continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((moving.comp (continuous_const.prodMk ((continuous_apply n).comp continuous_fst))).inv.mul
      continuous_snd)

def before (z : Torus) (m : Circle) : ℕ → Circle
  | 0 => m
  | n+1 => (gate n 2 (z,before z m n)).2

def sample (z : Torus) (m : Circle) (n : ℕ) (t : ℝ) :=
  (gate n t (z,before z m n)).2

theorem joined (z : Torus) (m : Circle) (n : ℕ) :
    sample z m n 2 = sample z m (n+1) 0 := by
  change before z m (n+1) = (schedule 0 (z (n+1),before z m (n+1))).2
  rw [zero]

theorem continuous_before (n : ℕ) : Continuous (fun p : Torus × Circle => before p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n h => exact ((gate n 2).continuous.comp (continuous_fst.prodMk h)).snd

theorem continuous_sample (n : ℕ) :
    Continuous (fun p : ℝ × Torus × Circle => sample p.2.1 p.2.2 n p.1) :=
  (moving.comp (continuous_fst.prodMk
    ((continuous_apply n).comp continuous_snd.fst))).mul ((continuous_before n).comp continuous_snd)

theorem recover (z : Torus) (m : Circle) (n : ℕ) :
    read (sample z m n 0) (sample z m n 1) (sample z m n 2) = (z n : ℂ) :=
  three (z n) (before z m n)

/-- Starting pointer reading followed by two new readings per block. -/
def Same (N : ℕ) (z w : Torus) (m b : Circle) : Prop :=
  m = b ∧ ∀ i < N, sample z m i 1 = sample w b i 1 ∧ sample z m i 2 = sample w b i 2

theorem prefix_iff (N : ℕ) (z w : Torus) (m b : Circle) :
    Same N z w m b ↔ m = b ∧ ∀ i < N, z i = w i := by
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl, fun i hi => ?_⟩
    have s : sample z m i 0 = sample w m i 0 := by
      cases i with
      | zero => simp [sample, gate, before, rotate]
      | succ i => rw [← joined, ← joined]; exact (h i (by omega)).2
    apply Circle.ext
    rw [← recover z m i, ← recover w m i, s, (h i hi).1, (h i hi).2]
  · rintro ⟨rfl,h⟩
    have prev (i : ℕ) (hi : i ≤ N) : before z m i = before w m i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change rotate 2 (z i) * before z m i = rotate 2 (w i) * before w m i
        rw [h i hi, ih (by omega)]
    refine ⟨rfl, fun i hi => ?_⟩
    have step (t : ℝ) : sample z m i t = sample w m i t := by
      change rotate t (z i) * before z m i = rotate t (w i) * before w m i
      rw [h i hi, prev i hi.le]
    exact ⟨step 1,step 2⟩

def remaining (N : ℕ) (z : Torus) (m : Circle) := {w : Torus | Same N z w m m}

def fill (N : ℕ) (z u : Torus) : Torus := fun i => if i < N then z i else u (i-N)

def tail (N : ℕ) (z : Torus) (m : Circle) : Torus ≃ₜ ↥(remaining N z m) where
  toFun u := ⟨fill N z u,(prefix_iff N z _ m m).mpr ⟨rfl,fun i hi => by simp [fill,hi]⟩⟩
  invFun w := fun i => w.val (N+i)
  left_inv u := by funext i; simp [fill]
  right_inv w := by
    apply Subtype.ext
    funext i
    change fill N z (fun j => w.val (N+j)) i = w.val i
    by_cases h : i < N
    · simpa [fill,h] using ((prefix_iff N z _ m m).mp w.property).2 i h
    · simp [fill,h,Nat.add_sub_of_le (le_of_not_gt h)]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
    by_cases h : i < N
    · simp only [fill,ite_eq_left h]; exact continuous_const
    · simp only [fill,ite_eq_right h]; exact continuous_apply _
  continuous_invFun := continuous_pi (fun i => (continuous_apply (N+i)).comp continuous_subtype_val)

theorem residual (N : ℕ) (z : Torus) (m : Circle) :
    Nonempty (Torus ≃ₜ ↥(remaining N z m)) := ⟨tail N z m⟩

theorem infinite (p : Cube) (s r : ↥(paired p)) (m b : Circle) :
    (∀ N, Same N ((classify p).symm s) ((classify p).symm r) m b) ↔ m = b ∧ s = r := by
  simp only [prefix_iff]
  constructor
  · intro h
    exact ⟨(h 0).1, (classify p).symm.injective (funext fun i => (h (i+1)).2 i (by omega))⟩
  · rintro ⟨rfl,rfl⟩
    exact fun _ => ⟨rfl,fun _ _ => rfl⟩

end
end DeepThought.ScatterRegister
