import JointNoise
namespace DeepThought.NoiseCliff
open HarmonicGrid JointNoise
noncomputable section
variable {a b u v : ℕ} {δ ε r : ℝ} {F : Finset (ℕ × ℕ)}

def Hidden (a b : ℕ) (ε : ℝ) (z : C) :=
  ‖a • z‖ ≤ 2*ε ∧ ‖b • z‖ ≤ 2*ε

theorem bezout (rel : u*a = v*b+1) {z : C} (h : Hidden a b ε z) :
    ‖z‖ ≤ ((u:ℝ)+v)*(2*ε) := by
  have id : u • (a • z) - v • (b • z) = z := by
    rw [← mul_smul,← mul_smul,rel,add_smul,one_smul,add_sub_cancel_left]
  have bound := (norm_sub_le (u • (a • z)) (v • (b • z))).trans
    (add_le_add norm_nsmul_le norm_nsmul_le)
  rw [id] at bound
  rw [add_mul]
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left h.1 (by positivity))
    (mul_le_mul_of_nonneg_left h.2 (by positivity)))

private theorem small (t : ℝ) (lo : -1/2 ≤ t) (hi : t ≤ 1/2) :
    ‖(↑t : C)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
    (by rw [abs_one,abs_le]; constructor <;> linarith)

private theorem offset (n k : ℕ) (t y : ℝ) (eq : (n:ℝ)*t = k+y)
    (lo : -1/2 ≤ y) (hi : y ≤ 1/2) : ‖n • (↑t : C)‖ = |y| := by
  have z : (↑((k:ℝ)) : C) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,eq,AddCircle.coe_add,z,zero_add,small y lo hi]

theorem first_alias (rel : u*a = v*b+1) (time : 2*ε*((a:ℝ)+b) = 1)
    (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    Hidden a b ε (↑(((u:ℝ)+v)*(2*ε)) : C) := by
  have e : (u:ℝ)*a = (v:ℝ)*b+1 := by exact_mod_cast rel
  have g : (a:ℝ)*(((u:ℝ)+v)*(2*ε)) = v+2*ε := by
    linear_combination 2*ε*e + (v:ℝ)*time
  have h : (b:ℝ)*(((u:ℝ)+v)*(2*ε)) = u+ -(2*ε) := by
    linear_combination -2*ε*e + (u:ℝ)*time
  constructor
  · rw [offset a v _ _ g (by linarith) (by linarith),abs_of_nonneg (by linarith)]
  · rw [offset b u _ _ h (by linarith) (by linarith),abs_neg,abs_of_nonneg (by linarith)]

private theorem near (x : C) (lo : 0 ≤ r) (hi : r ≤ 1/4) :
    ∃ z : C, (z = (↑r : C) ∨ z = -(↑r : C)) ∧ ‖x-z‖ ≤ 1/2-r := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    let w := t - (round t:ℝ)
    have eq : (↑w : C) = ↑t := by
      have zero : (↑((round t):ℝ) : C) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨round t,by simp⟩
      unfold w
      rw [AddCircle.coe_sub,zero,sub_zero]
    have g : |w| ≤ 1/2 := abs_sub_round t
    rw [abs_le] at g
    by_cases sign : 0 ≤ w
    · refine ⟨↑r, Or.inl rfl,?_⟩
      rw [← eq,← AddCircle.coe_sub,small _ (by linarith) (by linarith),abs_le]
      constructor <;> linarith
    · refine ⟨-(↑r : C), Or.inr rfl,?_⟩
      rw [← eq,sub_neg_eq_add,← AddCircle.coe_add,small _ (by linarith) (by linarith),abs_le]
      constructor <;> linarith

theorem optimal (lo : 0 ≤ r) (hi : r ≤ 1/4) (mem : (a,b) ∈ F)
    (hit : Hidden a b ε (↑r : C))
    (bound : ∀ t ∈ F, ∀ z, Hidden t.1 t.2 ε z → ‖z‖ ≤ r) :
    (∃ x : Fin 2 → C, SafePairs F δ ε x) ↔ 2*δ < 1/2-r := by
  constructor
  · rintro ⟨x,safe⟩
    by_contra! big
    obtain ⟨z,sg,close⟩ := near (x 0-x 1) lo hi
    have h : Hidden a b ε z := by
      rcases sg with e|e
      · rwa [e]
      · simpa [Hidden,e] using hit
    apply safe (a,b) mem 0 1 (by decide)
    exact ⟨z,(HarmonicSlack.ambiguity _ _).mpr (close.trans big),
      (HarmonicSlack.ambiguity _ _).mpr h.1,(HarmonicSlack.ambiguity _ _).mpr h.2⟩
  · intro good
    let x : Fin 2 → C := ![0,HarmonicSlack.H]
    refine ⟨x,?_⟩
    intro t ht i j ne bad
    have hh : ‖HarmonicSlack.H‖ = 1/2 := by simpa using HarmonicSlack.complement 0
    have dist : ‖x i-x j‖ = 1/2 := by
      fin_cases i <;> fin_cases j <;> simp_all [x]
    obtain ⟨z,g,l,h⟩ := bad
    have bz := bound t ht z ⟨(HarmonicSlack.ambiguity _ _).mp l,(HarmonicSlack.ambiguity _ _).mp h⟩
    have cap := (norm_add_le (x i-x j-z) z).trans
      (add_le_add ((HarmonicSlack.ambiguity _ _).mp g) bz)
    rw [sub_add_cancel,dist] at cap
    linarith

theorem exact_four_degrees (δ : ℝ) :
    (∃ x : Fin 2 → C, SafePairs pairs δ (1/90) x) ↔ δ < 31/180 := by
  have hit : Hidden 13 32 (1/90) (↑((7:ℝ)/45) : C) := by
    convert first_alias (a:=13) (b:=32) (u:=5) (v:=2) (ε:=1/90)
      (by decide) (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  have facts : ∀ t ∈ pairs, t ≠ (13,32) → Nat.Coprime t.1 t.2 ∧
      t.1 ≤ t.2 ∧ 5 ≤ t.2 ∧ t.1+t.2 ≤ 43 := by decide
  have bound (t) (ht : t ∈ pairs) (z : C) (h : Hidden t.1 t.2 (1/90) z) :
      ‖z‖ ≤ 7/45 := by
    by_cases eq : t = (13,32)
    · subst t
      have w := bezout (u:=5) (v:=2) (by decide : 5*13 = 2*32+1) h
      norm_num at w ⊢
      exact w
    · obtain ⟨cop,ord,bp,sm⟩ := facts t ht eq
      have sp : (t.1:ℝ)+t.2 ≤ 43 := by exact_mod_cast sm
      have pos : (5:ℝ) ≤ t.2 := by exact_mod_cast bp
      apply ((localize cop ord (by omega) (ε:=1/90) (by linarith) z).mp h).trans
      rw [div_le_iff₀ (by linarith)]
      linarith
  rw [optimal (by norm_num) (by norm_num) (by decide : (13,32) ∈ pairs) hit bound]
  constructor <;> intro h <;> linarith

def order (n : ℕ) := 4*n+5
def onset (n : ℕ) : ℝ := 1/(2*(4*(n:ℝ)+9))
def radius (n : ℕ) : ℝ := ((n:ℝ)+2)/(4*n+9)
def Works (n : ℕ) (δ ε : ℝ) :=
  ∃ x : Fin 2 → C, SafePairs {(4,order n)} δ ε x

theorem at_onset (n : ℕ) (δ : ℝ) :
    Works n δ (onset n) ↔ 2*δ < 1/2-radius n := by
  have lo : 0 ≤ onset n := by unfold onset; positivity
  have hi : onset n ≤ 1/4 := by
    unfold onset
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have eq : ((↑(n+1:ℕ):ℝ)+↑(1:ℕ))*(2*onset n) = radius n := by
    unfold onset radius
    push_cast
    field_simp
    ring
  have hit : Hidden 4 (order n) (onset n) (↑(radius n) : C) := by
    have h := first_alias (a:=order n) (b:=4) (u:=1) (v:=n+1) (ε:=onset n)
      (by unfold order; omega)
      (by unfold order onset; push_cast; field_simp; ring) lo hi
    rw [add_comm (↑(1:ℕ):ℝ) _,eq] at h
    exact ⟨h.2,h.1⟩
  have bound (t : ℕ × ℕ) (ht : t ∈ ({(4,order n)} : Finset (ℕ × ℕ))) (z : C)
      (h : Hidden t.1 t.2 (onset n) z) : ‖z‖ ≤ radius n := by
    rw [Finset.mem_singleton] at ht
    subst t
    have b := bezout (a:=order n) (b:=4) (u:=1) (v:=n+1)
      (by unfold order; omega) (ε:=onset n) (z:=z) ⟨h.2,h.1⟩
    rwa [add_comm (↑(1:ℕ):ℝ) _,eq] at b
  have upper : radius n ≤ 1/4 := by
    unfold radius
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact optimal (by unfold radius; positivity) upper (Finset.mem_singleton_self _) hit bound

theorem below (n : ℕ) (e : 0 ≤ ε) (p : 0 ≤ δ) (sm : ε < onset n) :
    Works n δ ε ↔ δ+ε/(order n:ℝ) < 1/4 := by
  let F : Finset (ℕ × ℕ) := {(4,order n)}
  have ok (t : ℕ × ℕ) (ht : t ∈ F) : Nat.Coprime t.1 t.2 ∧ t.1 ≤ t.2 ∧ 2 ≤ t.2 ∧
      2*ε*((t.1:ℝ)+t.2) < 1 := by
    rw [Finset.mem_singleton] at ht
    subst t
    have co : Nat.Coprime 4 (order n) := by
      change Nat.gcd 4 (order n) = 1
      rw [Nat.gcd_rec,show order n % 4 = 1 by unfold order; omega]
      decide
    refine ⟨co,by dsimp [order]; omega,by dsimp [order]; omega,?_⟩
    unfold onset at sm
    rw [lt_div_iff₀ (by positivity)] at sm
    dsimp [order]
    push_cast
    linarith
  unfold Works
  rw [capacity_pairs F (by decide) e p ok (w:=(4,order n))
    (Finset.mem_singleton_self _) (by intro t ht; rw [Finset.mem_singleton] at ht; subst t; exact le_rfl)]
  norm_num
  rw [mul_div_assoc]
  constructor <;> intro h <;> linarith

theorem sharp_switch (n : ℕ) {ε : ℝ} (e : 0 ≤ ε) :
    Works n (1/6) ε ↔ ε < onset n := by
  constructor
  · rintro ⟨x,safe⟩
    by_contra! ge
    have fail : ¬ Works n (1/6) (onset n) := by
      rw [at_onset]
      have low : 1/6 ≤ radius n := by
        unfold radius
        rw [le_div_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      linarith
    apply fail
    refine ⟨x,?_⟩
    intro t ht i j ne bad
    obtain ⟨z,close,u,v⟩ := bad
    apply safe t ht i j ne
    refine ⟨z,close,?_,?_⟩
    · rw [HarmonicSlack.ambiguity] at u ⊢
      linarith
    · rw [HarmonicSlack.ambiguity] at v ⊢
      linarith
  · intro sm
    rw [below n e (by norm_num) sm]
    have low : (1:ℝ) ≤ order n := by exact_mod_cast (show 1 ≤ order n by unfold order; omega)
    have b := div_le_self e low
    unfold onset at sm
    rw [lt_div_iff₀ (by positivity)] at sm
    nlinarith [mul_nonneg e (Nat.cast_nonneg (α:=ℝ) n)]

theorem arbitrarily_small {η : ℝ} (pos : 0 < η) :
    ∃ n, 0 < onset n ∧ onset n < η ∧ Works n (1/6) 0 ∧ ¬ Works n (1/6) (onset n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/η)
  have hp : 0 < onset n := by unfold onset; positivity
  refine ⟨n,hp,?_,(sharp_switch n le_rfl).mpr hp,?_⟩
  · unfold onset
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ pos] at hn
    nlinarith
  · rw [sharp_switch n hp.le]
    exact lt_irrefl _

end
end DeepThought.NoiseCliff
