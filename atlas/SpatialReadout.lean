import EventReadout

namespace DeepThought.SpatialReadout
open MixedProbe ContinuousPulse PairedLoop ThreeSite EventReadout
noncomputable section

def index (b : Bool) : Fin 2 := if b then 0 else 1

def pair (b : Bool) (c d t : ℝ) (i : Fin 2) :=
  if b then intensity (mp c d) i t else intensity (mm c d) i t

def third (b : Bool) (c d t : ℝ) :=
  if b then (mp c d).q (1,0) t ^ 2 else (mm c d).q (1,0) t ^ 2

theorem copy (b : Bool) (c d t : ℝ) :
    third b c d t = pair b c d t (index b) := by
  cases b <;>
    norm_num [third,pair,index,intensity,mp,mm,mix,oppositeP,oppositeM,same,paired,
      orbit,drive,mode] <;> ring

structure Reading where
  y : Sample
  z : ℝ

def valid (b : Bool) (c d t e : ℝ) (r : Reading) :=
  (∀ i, |r.y i - pair b c d t i| ≤ e) ∧ |r.z - third b c d t| ≤ e

def matchesAt (b : Bool) (e : ℝ) (r : Reading) :=
  |r.z - r.y (index b)| ≤ 2*e

def classify (e : ℝ) (r : Reading) : Option Bool :=
  if |r.z - r.y 0| ≤ 2*e then
    if |r.z - r.y 1| ≤ 2*e then none else some true
  else if |r.z - r.y 1| ≤ 2*e then some false else none

variable {b : Bool} {c d t e : ℝ} {r : Reading}

theorem compatible (h : valid b c d t e r) : matchesAt b e r := by
  obtain ⟨a,z⟩ := h
  rw [copy] at z
  obtain ⟨p,q⟩ := abs_le.mp z
  obtain ⟨u,v⟩ := abs_le.mp (a (index b))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem safe (h : valid b c d t e r) : classify e r ≠ some (!b) := by
  have ok := compatible h
  cases b <;> simp [matchesAt,index] at ok <;> unfold classify <;>
    split_ifs <;> simp_all

theorem unique_match (h : valid b c d t e r)
    (gap : 4*e < |diff (pair b c d t)|) : classify e r = some b := by
  have ok := compatible h
  have no : ¬ matchesAt (!b) e r := by
    intro bad
    obtain ⟨a,z⟩ := h
    rw [copy] at z
    obtain ⟨p,q⟩ := abs_le.mp z
    obtain ⟨u,v⟩ := abs_le.mp (a (index (!b)))
    obtain ⟨l,m⟩ := abs_le.mp bad
    apply gap.not_ge
    unfold diff
    cases b <;> simp only [index,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false] at * <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  cases b <;> simp only [matchesAt,index,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false] at ok no <;> simp [classify,ok,no]

theorem early_hit (h : valid b (4/5) (3/5) t ε r) (lo : 1/25 ≤ t) (hi : t ≤ 1/20) :
    classify ε r = some b := by
  apply unique_match h
  obtain ⟨p,n⟩ := margins t lo hi
  cases b
  · change 4*ε < |diff (N t)|
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · change 4*ε < |diff (P t)|
    exact lt_of_lt_of_le p (le_abs_self _)

theorem symmetric_wait (b : Bool) (c t : ℝ) :
    classify 0 ⟨pair b c 0 t, third b c 0 t⟩ = none := by
  have eq : pair b c 0 t 0 = pair b c 0 t 1 := by
    cases b <;> norm_num [pair,intensity,mp,mm,mix,oppositeP,oppositeM,same,paired,
      orbit,drive,mode]
  rw [copy]
  cases b <;> norm_num [classify,index,eq]

-- A control for the comparison rule alone, outside the six-site ODE.
def harmonic (b : Bool) (t : ℝ) : Reading :=
  let x : Sample := fun i =>
    (Real.cos t + (if i = 0 then 1 else -1) * Real.cos (2*t))^2
  ⟨x, x (index b)⟩

theorem harmonic_hit (b : Bool) : classify ε (harmonic b Real.pi) = some b := by
  cases b <;> norm_num [harmonic,classify,index,Real.cos_two_mul,ε]

end
end DeepThought.SpatialReadout
