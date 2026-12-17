import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DeepThought.Orientation

variable {K : Type} [Field K]

def dot (a b : K × K) := a.1*b.1 + a.2*b.2
def area (a b : K × K) := a.1*b.2 - a.2*b.1
def mirror (a : K × K) := (a.1,-a.2)
def harmonic (a : K × K) := (a.1^2-a.2^2,2*a.1*a.2)

theorem reflection (a b : K × K) :
    dot (mirror a) (mirror b) = dot a b ∧
    area (mirror a) (mirror b) = -area a b := by
  simp only [dot, area, mirror]
  constructor <;> ring

theorem minor (a b i j : K × K) :
    area a b * area i j = dot a i * dot b j - dot a j * dot b i := by
  unfold area dot
  ring

theorem recover (a b i j : K × K) (h : area a b ≠ 0) :
    area i j = (dot a i * dot b j - dot a j * dot b i) / area a b := by
  rw [← minor, eq_div_iff h, mul_comm]

theorem signSuffices [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d : K × K) (h : area a b * area c d > 0)
    (ha : dot a a = dot c c) (hb : dot b b = dot d d)
    (hab : dot a b = dot c d) : area a b = area c d := by
  have symm (x y : K × K) : dot x y = dot y x := by unfold dot; ring
  have sq := minor a b a b
  rw [ha,hb,symm b a,hab,← symm d c] at sq
  have t := minor c d c d
  rw [symm c d] at t
  rcases mul_eq_zero.mp (show (area a b-area c d)*(area a b+area c d) = 0 by
    nlinarith) with e | e
  · exact sub_eq_zero.mp e
  · nlinarith [sq_nonneg (area a b)]

theorem pair (a b : K × K) :
    2*area a b^2 + dot (harmonic a) (harmonic b) = dot a a * dot b b := by
  simp only [area,dot,harmonic]
  ring

theorem total {I : Type} (s : Finset I) (v : I → K × K)
    (unit : ∀ i, dot (v i) (v i) = 1) :
    2*(∑ i ∈ s, ∑ j ∈ s, area (v i) (v j)^2) +
    (∑ i ∈ s, (harmonic (v i)).1)^2 + (∑ i ∈ s, (harmonic (v i)).2)^2 =
    (s.card : K)^2 := by
  have h (i j : I) := pair (v i) (v j)
  simp only [unit,one_mul] at h
  rw [add_assoc, sq, sq, sq]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  have eq (i j : I) : 2*area (v i) (v j)^2 +
      ((harmonic (v i)).1*(harmonic (v j)).1 +
       (harmonic (v i)).2*(harmonic (v j)).2) = 1 := h i j
  apply Eq.trans (b := ∑ _i ∈ s, ∑ _j ∈ s, (1 : K))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simpa only [mul_comm] using eq i j
  · simp [nsmul_eq_mul]

end DeepThought.Orientation
