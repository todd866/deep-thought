import HarmonicOrder
import HarmonicJitter
import HarmonicSlack
namespace DeepThought.JointNoise
open HarmonicGrid HarmonicJitter
noncomputable section
variable {a b N : ℕ} {ε δ : ℝ}

/-- Two candidate phases differ by x. After drift their difference is z.
Each readout can be shifted independently by at most ε on either hypothesis. -/
def Confused (a b : ℕ) (δ ε : ℝ) (x : C) :=
  ∃ z : C, HarmonicSlack.Ambiguous (x-z) δ ∧
    HarmonicSlack.Ambiguous (a • z) ε ∧ HarmonicSlack.Ambiguous (b • z) ε

theorem localize (cop : Nat.Coprime a b) (ab : a ≤ b) (bp : 2 ≤ b)
    (small : 2*ε*((a:ℝ)+b) < 1) (z : C) :
    (‖a • z‖ ≤ 2*ε ∧ ‖b • z‖ ≤ 2*ε) ↔ ‖z‖ ≤ 2*ε/b := by
  have pos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [le_div_iff₀ pos,mul_comm ‖z‖]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨y,eq,norm⟩ := lift_small (m:=b) (by omega) (b • z)
    have kill : b • (z-y) = 0 := by rw [smul_sub,eq,sub_self]
    have ka : a • (z-y) = 0 := by
      by_contra ne
      have low := HarmonicOrder.torsion bp _ (by rw [smul_comm,kill,smul_zero]) ne
      rw [smul_sub] at low
      have h := low.trans ((norm_sub_le _ _).trans (add_le_add ha norm_nsmul_le))
      rw [div_le_iff₀ pos] at h
      have p := mul_le_mul_of_nonneg_left (norm.trans_le hb) (Nat.cast_nonneg a : (0:ℝ) ≤ a)
      nlinarith
    have dv := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ka)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    rw [cop.gcd_eq_one] at dv
    have e := addOrderOf_dvd_iff_nsmul_eq_zero.mp dv
    rw [one_smul,sub_eq_zero] at e
    rw [e,norm]
    exact hb
  · intro h
    exact ⟨norm_nsmul_le.trans ((mul_le_mul_of_nonneg_right
      (show (a:ℝ) ≤ b by exact_mod_cast ab) (norm_nonneg z)).trans h), norm_nsmul_le.trans h⟩

private theorem split (x : C) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ z : C, ‖x-z‖ ≤ u ∧ ‖z‖ ≤ v) ↔ ‖x‖ ≤ u+v := by
  constructor
  · rintro ⟨z,h,k⟩
    simpa using (norm_add_le (x-z) z).trans (add_le_add h k)
  · intro h
    by_cases l : ‖x‖ ≤ v
    · exact ⟨x,by simpa using hu,l⟩
    induction x using QuotientAddGroup.induction_on with
    | _ t =>
      let r := t - (round t:ℝ)
      have eq : (↑r : C) = ↑t := by
        have zero : (↑((round t):ℝ) : C) = 0 :=
          (AddCircle.coe_eq_zero_iff _).mpr ⟨round t,by simp⟩
        unfold r
        rw [AddCircle.coe_sub,zero,sub_zero]
      have hr : ‖(↑t : C)‖ = |r| := by rw [AddCircle.norm_eq,inv_one,one_mul,mul_one]
      rw [hr] at h l
      have small : |r| ≤ 1/2 := abs_sub_round t
      let w := if 0 ≤ r then v else -v
      have ew : |w| = v := by unfold w; split <;> simp [abs_of_nonneg hv]
      have ed : |r-w| = |r|-v := by
        unfold w
        split
        · rename_i g
          rw [abs_of_nonneg g] at l ⊢
          rw [abs_of_nonneg (by linarith)]
        · rename_i g
          rw [abs_of_neg (by linarith : r < 0)] at l ⊢
          rw [abs_of_neg (by linarith)]
          ring
      refine ⟨↑w,?_,?_⟩
      · rw [← eq,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,ed]
        · linarith
        · rw [abs_one,ed]; linarith
      · rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,ew]
        · rw [abs_one,ew]; linarith

theorem combined (cop : Nat.Coprime a b) (ab : a ≤ b) (bp : 2 ≤ b)
    (small : 2*ε*((a:ℝ)+b) < 1) (e : 0 ≤ ε) (p : 0 ≤ δ) (x : C) :
    Confused a b δ ε x ↔ ‖x‖ ≤ 2*δ+2*ε/b := by
  unfold Confused
  simp only [HarmonicSlack.ambiguity,localize cop ab bp small]
  exact split x _ _ (by positivity) (by positivity)

def SafePairs (F : Finset (ℕ × ℕ)) (δ ε : ℝ) (x : Fin N → C) :=
  ∀ t ∈ F, ∀ i j, i ≠ j → ¬ Confused t.1 t.2 δ ε (x i - x j)

theorem capacity_pairs (F : Finset (ℕ × ℕ)) (hn : 2 ≤ N)
    (e : 0 ≤ ε) (p : 0 ≤ δ)
    (ok : ∀ t ∈ F, Nat.Coprime t.1 t.2 ∧ t.1 ≤ t.2 ∧ 2 ≤ t.2 ∧
      2*ε*((t.1:ℝ)+t.2) < 1)
    {w : ℕ × ℕ} (hw : w ∈ F) (low : ∀ t ∈ F, w.2 ≤ t.2) :
    (∃ x : Fin N → C, SafePairs F δ ε x) ↔ 2*δ+2*ε/w.2 < 1/(N:ℝ) := by
  let R := δ+ε/w.2
  have c := capacity (h:=fun _ => 1) (ε:=R) hn (le_refl 0)
    (fun _ _ _ => dvd_refl _) (by decide)
  have r : 2*(↑(1:ℕ):ℝ)*R = 2*δ+2*ε/w.2 := by unfold R; push_cast; ring
  rw [r] at c
  rw [← c]
  apply exists_congr
  intro x
  rw [reduction (le_refl 0) (fun _ _ _ => dvd_refl _) (by decide)]
  simp only [r,one_smul]
  obtain ⟨co,ab,bp,sm⟩ := ok w hw
  constructor
  · intro h i j ne
    exact lt_of_not_ge (fun bad => h w hw i j ne ((combined co ab bp sm e p _).mpr bad))
  · intro h t ht i j ne bad
    obtain ⟨ct,ord,bt,st⟩ := ok t ht
    have le : 2*ε/t.2 ≤ 2*ε/w.2 := div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < w.2 by omega)) (by exact_mod_cast low t ht)
    exact (h i j ne).not_ge (((combined ct ord bt st e p _).mp bad).trans
      (add_le_add le_rfl le))

def pairs : Finset (ℕ × ℕ) := {(3,5),(3,7),(3,11),(3,13),(3,32),
  (5,7),(5,11),(5,13),(5,32),(7,11),(7,13),(7,32),(11,13),(11,32),(13,32)}

theorem six (e : 0 ≤ ε) (p : 0 ≤ δ) (small : ε < 1/90) :
    (∃ x : Fin 2 → C, SafePairs pairs δ ε x) ↔ δ+ε/5 < 1/4 := by
  have facts : ∀ t ∈ pairs, Nat.Coprime t.1 t.2 ∧ t.1 ≤ t.2 ∧ 5 ≤ t.2 ∧
      t.1+t.2 ≤ 45 := by decide
  have ok (t) (ht : t ∈ pairs) : Nat.Coprime t.1 t.2 ∧ t.1 ≤ t.2 ∧ 2 ≤ t.2 ∧
      2*ε*((t.1:ℝ)+t.2) < 1 := by
    obtain ⟨a1,a2,a3,a4⟩ := facts t ht
    have h : (t.1:ℝ)+t.2 ≤ 45 := by exact_mod_cast a4
    exact ⟨a1,a2,by omega,by nlinarith⟩
  rw [capacity_pairs pairs (by decide) e p ok (w:=(3,5)) (by decide)
    (fun t ht => (facts t ht).2.2.1)]
  norm_num
  constructor <;> intro h <;> linarith

theorem cliff : Confused 13 32 0 (1/90) (↑((7:ℝ)/45)) := by
  refine ⟨↑((7:ℝ)/45),?_,?_,?_⟩
  · rw [HarmonicSlack.ambiguity]; simp
  · have h := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=13*7) (n:=45)
    rw [mul_one,one_mul,Nat.cast_mul] at h
    norm_num at h
    rw [HarmonicSlack.ambiguity,← AddCircle.coe_nsmul,nsmul_eq_mul]
    norm_num
    norm_num [h]
  · have h := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=32*7) (n:=45)
    rw [mul_one,one_mul,Nat.cast_mul] at h
    norm_num at h
    rw [HarmonicSlack.ambiguity,← AddCircle.coe_nsmul,nsmul_eq_mul]
    norm_num
    norm_num [h]

end
end DeepThought.JointNoise
