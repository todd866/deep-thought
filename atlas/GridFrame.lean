import LineBases
import WalshEight
noncomputable section
namespace DeepThought.GridFrame
open LineBases
abbrev Row := Fin 8 × Point
abbrev Col := Fin 7 × Point
def slope (i : Fin 8) : F := (i.val : ZMod 11)

theorem distinct {i j : Fin 8} (h : i ≠ j) : slope i ≠ slope j := by
  intro e
  have a := congrArg ZMod.val e
  simp only [slope,ZMod.val_natCast] at a
  apply h
  ext
  omega

def W (i : Row) (k : Col) := WalshEight.q i.1 k.1 * basis (slope i.1) i.2 k.2

theorem factor (i j : Row) :
    (∑ k, W i k * W j k) = (if i.1 = j.1 then 7/8 else -(1/8)) *
      ∑ p, basis (slope i.1) i.2 p * basis (slope j.1) j.2 p := by
  rw [Fintype.sum_prod_type,← WalshEight.rows,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold W
  ring

theorem norm (i : Row) : (∑ k, W i k * W i k) = 7/8 := by
  rw [factor,rows]
  simp

theorem small (i j : Row) (ne : i ≠ j) : |∑ k, W i k * W j k| ≤ 1/50 := by
  rw [factor]
  by_cases e : i.1 = j.1
  · have a : i.2 ≠ j.2 := fun b => ne (Prod.ext e b)
    rw [e,rows]
    norm_num [a]
  · rw [ite_eq_right e,abs_mul]
    have a := cross _ _ (distinct e) i.2 j.2
    norm_num
    linarith

theorem columns (k l : Col) :
    (∑ i, W i k * W i l) = if k = l then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have e (s : Fin 8) : (∑ i, W (s,i) k * W (s,i) l) =
      WalshEight.q s k.1 * WalshEight.q s l.1 * (if k.2 = l.2 then 1 else 0) := by
    rw [← cols (slope s),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold W
    ring
  simp only [e,← Finset.sum_mul,WalshEight.cols]
  by_cases p : k.1 = l.1 <;> simp [Prod.ext_iff,p]

end DeepThought.GridFrame
