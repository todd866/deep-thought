import Mathlib
namespace DeepThought.HarmonicSlack
noncomputable section
abbrev C := AddCircle (1 : ℝ)
def H : C := ↑((1:ℝ)/2)
def limit (n : ℕ) : ℝ := (n:ℝ)/(2*(n+1))

private theorem evenH {n : ℕ} (e : Even n) : n • H = 0 := by
  obtain ⟨k,hk⟩ := e
  unfold H
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hk]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by rw [zsmul_eq_mul]; push_cast; ring⟩

theorem complement (x : C) : ‖H-x‖ = 1/2 - ‖x‖ := by
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have lo : 0 ≤ t := (AddCircle.equivIco (1:ℝ) 0 x).property.1
  have hi : t < 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property.2
  have e : (↑t : C) = x := AddCircle.coe_equivIco
  have g : ‖(↑(1/2-t:ℝ) : C)‖ = |1/2-t| :=
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by rw [abs_one,abs_le]; constructor <;> linarith)
  rw [AddCircle.coe_sub,e] at g
  unfold H
  rw [g]
  by_cases v : t ≤ 1/2
  · have h : ‖(↑t : C)‖ = |t| := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by rwa [abs_of_nonneg lo,abs_one])
    rw [e,abs_of_nonneg lo] at h
    rw [h,abs_of_nonneg (by linarith)]
  · have h : ‖(↑(t-1:ℝ) : C)‖ = |t-1| := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by rw [abs_one,abs_le]; constructor <;> linarith)
    have one : (↑(1:ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by norm_num⟩
    rw [AddCircle.coe_sub,e,one,sub_zero,abs_of_neg (by linarith)] at h
    rw [h,abs_of_neg (by linarith)]
    ring

theorem upper {n : ℕ} (e : Even n) (x : C) {r : ℝ}
    (u : r ≤ ‖x‖) (v : r ≤ ‖n • x‖) : r ≤ limit n := by
  have bound : ‖n • (H-x)‖ ≤ (n:ℝ)*‖H-x‖ := norm_nsmul_le
  rw [smul_sub,evenH e,zero_sub,norm_neg,complement] at bound
  unfold limit
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem attain {n : ℕ} (e : Even n) :
    ∃ x : C, ‖x‖ = limit n ∧ n • x = -x := by
  let t : C := ↑(limit n)
  have nt : ‖t‖ = limit n := by
    have lo : 0 ≤ limit n := by unfold limit; positivity
    unfold t
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,abs_of_nonneg lo]
    rw [abs_one,abs_of_nonneg lo]
    unfold limit
    rw [div_le_iff₀ (by positivity)]
    linarith
  have kill : (n+1) • t = 0 := by
    unfold t
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    apply (AddCircle.coe_eq_zero_iff _).mpr
    obtain ⟨k,hk⟩ := e
    refine ⟨k,?_⟩
    unfold limit
    rw [zsmul_eq_mul,hk]
    push_cast
    field_simp
    ring
  rw [add_smul,one_smul] at kill
  exact ⟨t,nt,eq_neg_of_add_eq_zero_left kill⟩

theorem ladder {i j d : ℕ} (lt : i < j) (le : j ≤ d) (x : C) {r : ℝ}
    (u : r ≤ ‖(2^i:ℕ) • x‖) (v : r ≤ ‖(2^j:ℕ) • x‖) : r ≤ limit (2^d) := by
  have ev : Even (2^(j-i):ℕ) := (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  have h := upper ev _ u (by rw [← mul_smul,← pow_add,Nat.sub_add_cancel lt.le]; exact v)
  apply h.trans
  unfold limit
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have b : ((2^(j-i):ℕ):ℝ) ≤ ((2^d:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show j-i ≤ d by omega)
  nlinarith

/-- s+1 ordered witnesses, so any s erased channels leave at least one. -/
def Protect (d s : ℕ) (r : ℝ) :=
  ∃ (x : C) (f : ℕ → ℕ), StrictMono f ∧ f s ≤ d ∧
    ∀ k ≤ s, r ≤ ‖(2^f k:ℕ) • x‖

theorem threshold {d s : ℕ} (sp : 0 < s) (sd : s ≤ d) (r : ℝ) :
    Protect d s r ↔ r ≤ limit (2^(d/s)) := by
  let g := d/s
  have gp : 0 < g := Nat.div_pos sd sp
  constructor
  · rintro ⟨x,f,inc,top,h⟩
    by_contra bad
    have grow (k : ℕ) (hk : k < s) : f k + (g+1) ≤ f (k+1) := by
      by_contra small
      have gap : f (k+1) - f k ≤ g := by omega
      apply bad
      apply ladder (i:=0) (j:=f (k+1)-f k) (d:=g)
        (Nat.sub_pos_of_lt (inc (Nat.lt_succ_self k))) gap ((2^f k:ℕ) • x)
      · simpa using h k hk.le
      · rw [← mul_smul,← pow_add,Nat.sub_add_cancel (inc.monotone (Nat.le_succ k))]
        exact h (k+1) hk
    have bound (k : ℕ) (hk : k ≤ s) : k*(g+1) ≤ f k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        exact (Nat.add_le_add_right (ih (by omega)) _).trans (grow k hk)
    have z := (Nat.le_div_iff_mul_le sp).mpr
      (show (g+1)*s ≤ d by rw [mul_comm]; exact (bound s le_rfl).trans top)
    exact (Nat.not_succ_le_self g) z
  · intro good
    obtain ⟨x,hx,flip⟩ := attain (n:=2^g) (even_iff_two_dvd.mpr (dvd_pow_self 2 gp.ne'))
    refine ⟨x,fun k => g*k,fun i j ij => Nat.mul_lt_mul_of_pos_left ij gp,
      Nat.div_mul_le_self d s,?_⟩
    have orbit (k : ℕ) : ‖(2^(g*k):ℕ) • x‖ = limit (2^g) := by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [Nat.mul_succ,pow_add,mul_smul,flip,smul_neg,norm_neg,ih]
    intro k _
    exact good.trans_eq (orbit k).symm

theorem six (r : ℝ) : Protect 5 1 r ↔ r ≤ 16/33 := by
  rw [threshold (by decide) (by decide)]
  norm_num [limit]

/-- Both phases can produce the same reading under bounded additive error. -/
def Ambiguous (x : C) (ε : ℝ) := ∃ y : C, ‖y‖ ≤ ε ∧ ‖x-y‖ ≤ ε

theorem ambiguity (x : C) (ε : ℝ) : Ambiguous x ε ↔ ‖x‖ ≤ 2*ε := by
  constructor
  · rintro ⟨y,a,b⟩
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    linarith
  · induction x using QuotientAddGroup.induction_on with
    | _ t =>
      intro h
      let u : ℝ := (t - round t)/2
      let y : C := ↑u
      have z : (↑((round t):ℝ) : C) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨round t, by simp⟩
      have eq : (↑t : C) - y = y := by
        apply sub_eq_iff_eq_add.mpr
        unfold y
        rw [← AddCircle.coe_add,show u+u = t-round t by unfold u; ring,
          AddCircle.coe_sub,z,sub_zero]
      rw [AddCircle.norm_eq,inv_one,one_mul,mul_one] at h
      have ny : ‖y‖ ≤ ε := by
        unfold y
        have small : |u| ≤ |(1:ℝ)|/2 := by
          unfold u
          rw [abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
          linarith [abs_sub_round t]
        rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr small]
        unfold u
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith
      exact ⟨y,ny,by rw [eq]; exact ny⟩

def Reliable (d s : ℕ) (ε : ℝ) :=
  ∃ (x : C) (f : ℕ → ℕ), StrictMono f ∧ f s ≤ d ∧
    ∀ k ≤ s, ¬ Ambiguous ((2^f k:ℕ) • x) ε

theorem noise {d s : ℕ} (sp : 0 < s) (sd : s ≤ d) (ε : ℝ) :
    Reliable d s ε ↔ ε < limit (2^(d/s))/2 := by
  constructor
  · rintro ⟨x,f,inc,le,h⟩
    obtain ⟨i,hi,low⟩ := Finset.exists_min_image (Finset.range (s+1))
      (fun k => ‖(2^f k:ℕ) • x‖) (Finset.nonempty_range_iff.mpr (by omega))
    have a := (threshold sp sd ‖(2^f i:ℕ) • x‖).mp
      ⟨x,f,inc,le,fun k hk => low k (Finset.mem_range.mpr (by omega))⟩
    have b := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [ambiguity,not_le] at b
    linarith
  · intro h
    obtain ⟨x,f,inc,le,g⟩ := (threshold sp sd _).mpr le_rfl
    refine ⟨x,f,inc,le,fun k hk => ?_⟩
    rw [ambiguity,not_le]
    linarith [g k hk]

end
end DeepThought.HarmonicSlack
