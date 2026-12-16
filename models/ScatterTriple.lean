import ScatterScans

/-! A local family that rotates the middle pair while two neighbours
balance its load. The index k is the left pair. The rotating pair is
k+2 and the right pair is k+4. -/
namespace DeepThought.ScatterTriple
open ScatterCube ScatterPairs ScatterScans
open ScatterTolerance (μ barrier)
open ScatterShell (Pair)
noncomputable section

def low (p : Cube) (k : ℕ) := (barrier p (k+2) - barrier p (k+4))/2
def high (p : Cube) (k : ℕ) := barrier p (k+2)
def turnLoad (p : Cube) (k : ℕ) := (barrier p (k+2) + barrier p (k+4))/2

theorem positive (p : Cube) (i : ℕ) : 0 < barrier p i :=
  mul_pos (by norm_num) (pow_pos (ScatterTorus.pos p i) 2)

theorem decay (p : Cube) (i : ℕ) : 8 * barrier p (i+2) ≤ barrier p i := by
  have a := ScatterTolerance.cap p (i+2)
  rw [pow_add] at a
  linarith [ScatterTolerance.floor p i]

theorem small (p : Cube) (k : ℕ) : barrier p (k+4) ≤ low p k := by
  unfold low
  linarith [decay p (k+2), positive p (k+4)]

theorem low_pos (p : Cube) (k : ℕ) : 0 < low p k :=
  (positive p (k+4)).trans_le (small p k)

theorem turn_pos (p : Cube) (k : ℕ) : 0 < turnLoad p k :=
  half_pos (add_pos (positive p (k+2)) (positive p (k+4)))

theorem diff (p : Cube) (k : ℕ) : high p k - turnLoad p k = low p k := by
  unfold high turnLoad low
  ring

def triple (p : Cube) (k : ℕ) (r : ℝ) (z : Circle) : Pair :=
  (fun i => if i = k then √((barrier p k - barrier p (k+4))/2)
    else if i = k+2 then √(r/2) * (z : ℂ).re
    else if i = k+4 then 0 else μ p i,
   fun i => if i = k then √((2 * turnLoad p k - r)/2)
    else if i = k+2 then √(r/2) * (z : ℂ).im
    else if i = k+4 then μ p (k+4) else 0)

theorem continuous_triple (p : Cube) (k : ℕ) :
    Continuous (fun x : ℝ × Circle => triple p k x.1 x.2) := by
  have c : Continuous (fun x : ℝ × Circle => (x.2 : ℂ)) :=
    (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp continuous_snd
  have a := Complex.continuous_re.comp c
  have b := Complex.continuous_im.comp c
  unfold triple
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    by_cases l : i = k <;> by_cases m : i = k+2 <;> by_cases u : i = k+4 <;>
      simp [l, m, u] <;> fun_prop

variable {p : Cube} {k : ℕ} {r : ℝ}

theorem left (hr : r ≤ turnLoad p k) (z : Circle) :
    changeIn p (triple p k r z) k = -barrier p (k+4) ∧
    out (triple p k r z) k = 2 * turnLoad p k - r := by
  have h : 0 ≤ (barrier p k - barrier p (k+4))/2 := by
    linarith [decay p k, decay p (k+2), positive p (k+4)]
  have b : 0 ≤ (2 * turnLoad p k - r)/2 := by linarith [turn_pos p k]
  simp only [changeIn, out, triple, ↓reduceIte, Real.sq_sqrt h, Real.sq_sqrt b]
  constructor <;> ring

theorem middle (p : Cube) (k : ℕ) (hr : 0 ≤ r) (z : Circle) :
    changeIn p (triple p k r z) (k+2) = r * (z : ℂ).re^2 - high p k ∧
    out (triple p k r z) (k+2) = r * (z : ℂ).im^2 := by
  simp only [changeIn, out, triple, high, show k+2 ≠ k by omega, ↓reduceIte,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ r/2)]
  constructor <;> ring

theorem right (p : Cube) (k : ℕ) (r : ℝ) (z : Circle) :
    changeIn p (triple p k r z) (k+4) = -barrier p (k+4) ∧
    out (triple p k r z) (k+4) = barrier p (k+4) := by
  simp [changeIn, out, triple, barrier]

theorem elsewhere (p : Cube) (r : ℝ) (z : Circle) {i : ℕ}
    (a : i ≠ k) (b : i ≠ k+2) (c : i ≠ k+4) :
    changeIn p (triple p k r z) i = 0 ∧ out (triple p k r z) i = 0 := by
  simp [changeIn, out, triple, barrier, a, b, c]

theorem middle_mode (p : Cube) (k : ℕ) (r : ℝ) (z : Circle) :
    mode (triple p k r z) (k+2) = (√(r/2) : ℂ) * (z : ℂ) := by
  apply Complex.ext <;> simp [mode_re, mode_im, triple]

theorem vanish (p : Cube) (k : ℕ) (z : Circle) :
    triple p k 0 z = triple p k 0 1 := by
  apply Prod.ext <;> funext i <;> simp [triple]

end
end DeepThought.ScatterTriple
