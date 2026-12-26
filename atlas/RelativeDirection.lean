import ThermalDirection
import LoopRefresh
namespace DeepThought.RelativeDirection
open DeepThought.CircularOrder TimeDirection ThermalDirection LoopRefresh LoopPreference Interleaving

def arrow (x : List Bool) : ℚ := if false ∈ frame x then sign (parity x) else 0

theorem rotation (x y : List Bool) (h : ring (mask (plan x)) (mask (plan y))) :
    arrow x = arrow y := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,_,e⟩ := (classify x y t).mp ht
  have p : (frame y).count true = (frame x).count true := by
    rw [← e,(List.rotate_perm _ _).count_eq]
  have c : y.count true = x.count true := by simpa [frame] using p
  have b : parity y = parity x := by
    have a := parity_count x
    have g := parity_count y
    rw [c] at g
    cases xx : parity x <;> cases yy : parity y <;> simp [xx,yy] at a g ⊢ <;> grind
  simp only [arrow,b,← e,List.mem_rotate]

theorem reversal (x y : List Bool) (hx : x.length%2 = 0) (h : backwards x y) :
    arrow y = -arrow x := by
  by_cases m : false ∈ frame x
  · have e := exchange x y m h true
    have f := exchange x y m h false
    have my : false ∈ frame y := by
      by_contra bad
      rw [List.count_eq_zero_of_not_mem bad] at f
      simp [frame] at f
    have total (l : List Bool) : l.count true + l.count false = l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => cases a <;> simp <;> omega
    have a := total x
    simp [frame] at e
    have b := parity_count x
    have c := parity_count y
    rw [arrow,arrow,ite_eq_left my,ite_eq_left m]
    cases xx : parity x <;> cases yy : parity y <;> simp [xx,yy,sign] at b c ⊢ <;> omega
  · rw [← flat_unique x y m h,arrow,ite_eq_right m,neg_zero]

theorem coupled (r : ℚ) (seen : List Nat) (x y : List Bool)
    (mx : false ∈ frame x) (my : false ∈ frame y) :
    visible r seen (x++y) =
      1 + amp r seen 0 (x.length+y.length) * (arrow x * arrow y) := by
  rw [closed,List.length_append,join,arrow,arrow,ite_eq_left mx,ite_eq_left my]
  cases parity x <;> cases parity y <;> norm_num [sign]

-- For each length with N words of each parity, the all-ones word
-- removes one positive contribution. This is the unnormalised signed sum.
theorem pair_sum (N a : ℚ) :
    ((N-1)^2 + N^2)*(1+a) - 2*N*(N-1)*(1-a) = 1 + a*(2*N-1)^2 := by ring

end DeepThought.RelativeDirection
