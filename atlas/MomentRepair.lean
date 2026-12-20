import MomentEnergy
noncomputable section
namespace DeepThought.MomentRepair
open MomentNetwork MomentEnergy Finset
variable {m : ℕ}

-- The unknown scalar adds x to one group and -x to the other.
def residual (G P Q : Links m) (a b : Values m) (x : ℝ) :=
  energy G P Q (fun i => a i-x) (fun j => b j+x)

def estimate (G : Links m) (a b : Values m) := flux G a b / (2*count G)

theorem expand (G P Q : Links m) (a b : Values m) (x : ℝ) :
    residual G P Q a b x = energy G P Q a b - 4*x*flux G a b + 4*x^2*count G := by
  have e : residual G P Q a b x = energy G P Q (fun i => a i + -(2*x)) b := by
    unfold residual energy loss
    simp only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    have h (i j : Fin m) : a i-x-(b j+x) = a i + -(2*x) - b j := by ring
    simp only [h]
  rw [e,translate]; ring

theorem square {G : Links m} (hc : 0 < count G) (P Q : Links m)
    (a b : Values m) (x : ℝ) :
    residual G P Q a b x = residual G P Q a b (estimate G a b) +
      4*count G*(x-estimate G a b)^2 := by
  rw [expand,expand,estimate]
  field_simp; ring

theorem best {G : Links m} (hc : 0 < count G) (P Q : Links m)
    (a b : Values m) (x : ℝ) :
    residual G P Q a b x ≤ residual G P Q a b (estimate G a b) ↔ x = estimate G a b := by
  rw [square hc P Q a b x]
  constructor
  · intro h
    by_contra ne
    have u := mul_pos (by positivity : 0 < 4*count G) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith
  · intro e; rw [e]; simp

theorem guarantee {G : Links m} (hc : 0 < count G) (P Q : Links m)
    (a b : Values m) (x : ℝ) :
    4*count G*(x-estimate G a b)^2 ≤ residual G P Q a b x := by
  rw [square hc P Q a b x]
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (MomentEnergy.nonneg _ _ _)
    (MomentEnergy.nonneg _ _ _)) (MomentEnergy.nonneg _ _ _))

abbrev Decoder (m : ℕ) := Values m → Values m → ℝ

def Efficient (G P Q : Links m) (D : Decoder m) :=
  ∀ a b x, 4*count G*(x-D a b)^2 ≤ residual G P Q a b x

theorem unique {G : Links m} (hc : 0 < count G) (P Q : Links m) (D : Decoder m) :
    Efficient G P Q D ↔ D = estimate G := by
  constructor
  · intro h
    funext a b
    have e : 2*count G*D a b - flux G a b = 0 := by
      apply MomentEnergy.linear _ (energy G P Q a b/2 - 2*count G*(D a b)^2)
      intro t
      have u := h a b (-t)
      rw [expand] at u
      linarith only [u]
    rw [estimate,eq_div_iff (by positivity)]; linarith
  · rintro rfl; exact guarantee hc P Q

theorem perLink {G P Q : Links m} (hc : 0 < count G) {a b : Values m} {d x : ℝ}
    (h : Allowed G P Q d (fun i => a i-x) (fun j => b j+x)) :
    |estimate G a b - x| ≤ d/2 := by
  have u : |flux G a b - count G*(2*x)| ≤ count G*d := by
    have e : flux G a b - count G*(2*x) =
        ∑ i, ∑ j ∈ G i, (a i-x-(b j+x)) := by
      have r (i j : Fin m) : a i-x-(b j+x) = a i-b j-2*x := by ring
      simp only [r,sum_sub_distrib,sum_const,nsmul_eq_mul,flux,count,Finset.sum_mul]
    rw [e,count,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s:=G i) (fun j hj => h.2.2 i j hj)
  rw [show estimate G a b - x = (flux G a b - count G*(2*x))/(2*count G) by
        unfold estimate; field_simp,
      abs_div,abs_of_pos (by positivity : 0 < 2*count G),div_le_iff₀ (by positivity)]
  linarith

def shares (G H : Links m) :=
  (∀ i, ((G i).card:ℝ)*count H = ((H i).card:ℝ)*count G) ∧
  (∀ j, ((incoming G j).card:ℝ)*count H = ((incoming H j).card:ℝ)*count G)

theorem reuse {G H : Links m} (g : 0 < count G) (h : 0 < count H) :
    estimate G = estimate H ↔ shares G H := by
  have pair (a b : Values m) : estimate G a b = estimate H a b ↔
      flux G a b * count H = flux H a b * count G := by
    rw [estimate,estimate,div_eq_div_iff (by positivity) (by positivity)]
    constructor <;> intro e <;> linarith
  constructor
  · intro e
    constructor
    · intro i
      have q := (pair (fun k => if k = i then 1 else 0) (fun _ => 0)).mp (by rw [e])
      simpa [collect,mul_ite] using q
    · intro j
      have q := (pair (fun _ => 0) (fun k => if k = j then 1 else 0)).mp (by rw [e])
      simpa [collect,mul_ite] using q
  · intro e
    funext a b
    apply (pair a b).mpr
    simp only [collect,sub_mul,Finset.sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [mul_right_comm,e.1 i,mul_right_comm]
    · apply sum_congr rfl
      intro j _
      rw [mul_right_comm,e.2 j,mul_right_comm]

theorem common {G H : Links m} (g : 0 < count G) (h : 0 < count H)
    (P Q R S : Links m) :
    (∃ D, Efficient G P Q D ∧ Efficient H R S D) ↔ shares G H := by
  simp only [unique g,unique h,exists_eq_left,reuse g h]

end DeepThought.MomentRepair
