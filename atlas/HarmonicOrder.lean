import PhaseLockGrid
namespace DeepThought.HarmonicOrder
open HarmonicGrid PhaseLockGrid Finset
noncomputable section
variable {q a b : ℕ} {I J : Type}

def Above (q a b : ℕ) := q ∣ b / Nat.gcd a b

def Compatible (q : ℕ) (h : J → ℕ) :=
  ∀ i j, i ≠ j → Above q (h i) (h j) ∨ Above q (h j) (h i)

private theorem reduce_eq (a b : ℕ) :
    (b / Nat.gcd a b) * a = (a / Nat.gcd a b) * b := by
  calc
    _ = (b / Nat.gcd a b) * (Nat.gcd a b * (a / Nat.gcd a b)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
    _ = (a / Nat.gcd a b) * (Nat.gcd a b * (b / Nat.gcd a b)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

private theorem killed (hq : 2 ≤ q) (t : C) (z : b • t = 0)
    (e : a • t = (↑(1/(q:ℝ)) : C)) : Above q a b := by
  let m := b / Nat.gcd a b
  have zero : m • (↑(1/(q:ℝ)) : C) = 0 := by
    rw [← e,← mul_smul,show m * a = _ from reduce_eq a b,mul_smul,z,smul_zero]
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div] at zero
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp zero
  simp only [zsmul_eq_mul,mul_one] at hk
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  change q ∣ m
  rw [← Int.natCast_dvd_natCast]
  exact ⟨k,by exact_mod_cast ((eq_div_iff qp.ne').mp hk).symm.trans (mul_comm _ _)⟩

private theorem either_const {A : Type} (u v : A → C)
    (p : ∀ i j, u i = u j ∨ v i = v j) :
    (∀ i j, u i = u j) ∨ (∀ i j, v i = v j) := by
  by_cases h : ∀ i j, u i = u j
  · exact Or.inl h
  push Not at h
  obtain ⟨i,j,ne⟩ := h
  have e := (p i j).resolve_left ne
  have same (k) : v k = v i := by
    rcases p k i with s|s
    · exact ((p k j).resolve_left (s ▸ ne)).trans e.symm
    · exact s
  exact Or.inr fun x y => (same x).trans (same y).symm

variable [Fintype I] [Fintype J]

private theorem slice_pair (hq : 2 ≤ q) (size : Fintype.card I = q^Fintype.card J)
    (x : I → C) (h : J → ℕ) (c : Clear q h x) (r s : J) (ne : r ≠ s) :
    ∃ y : (Fin q × Fin q) → C,
      Clear q (fun b : Bool => if b then h r else h s) y := by
  classical
  obtain ⟨bin,small,_⟩ := bins hq 0 0
  let code := fun (i : I) (k : J) => bin (h k • x i)
  have inj : Function.Injective code := by
    intro i j e
    by_contra n
    obtain ⟨k,hk⟩ := c i j n
    rw [smul_sub] at hk
    exact hk.not_gt (small _ _ (congrFun e k))
  let f := Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨inj,by simp [size]⟩)
  let row := fun (u : Fin q × Fin q) (k : J) =>
    if k = r then u.1 else if k = s then u.2 else ⟨0,by omega⟩
  let g := fun u => f.symm (row u)
  have label (u) : code (g u) = row u := f.apply_symm_apply _
  refine ⟨fun u => x (g u),?_⟩
  intro u v diff
  have d : g u ≠ g v := by
    intro e
    have a := congrArg code e
    rw [label,label] at a
    exact diff (Prod.ext (by simpa [row] using congrFun a r)
      (by simpa [row,ne.symm] using congrFun a s))
  obtain ⟨k,w⟩ := c _ _ d
  by_cases er : k = r
  · subst k; exact ⟨true,w⟩
  by_cases es : k = s
  · subst k; exact ⟨false,w⟩
  have eq : code (g u) k = code (g v) k := by rw [label,label]; simp [row,er,es]
  rw [smul_sub] at w
  exact (w.not_gt (small _ _ eq)).elim

theorem torsion (hq : 2 ≤ q) (x : C) (z : q • x = 0) (nz : x ≠ 0) :
    1/(q:ℝ) ≤ ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul] at z
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp z
    simp only [zsmul_eq_mul,mul_one] at hm
    rw [AddCircle.norm_eq,inv_one,one_mul,mul_one]
    have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_iff₀ qp,← abs_of_pos qp,← abs_mul]
    have ne : m - round t * (q:ℤ) ≠ 0 := by
      intro e
      have eq : (m:ℝ) = round t * (q:ℝ) := by exact_mod_cast sub_eq_zero.mp e
      apply nz
      apply (AddCircle.coe_eq_zero_iff _).mpr
      refine ⟨round t,?_⟩
      simp only [zsmul_eq_mul,mul_one]
      exact mul_right_cancel₀ qp.ne' (by rw [← eq,hm,mul_comm])
    have l : (1:ℤ) ≤ |m - round t * (q:ℤ)| := by have := abs_pos.mpr ne; omega
    rw [sub_mul,mul_comm t,← hm]
    exact_mod_cast l

private theorem direction (hq : 2 ≤ q) (y : Fin q × Fin q → C)
    (sep : ∀ i j, i ≠ j → 1/(q:ℝ) ≤ ‖a • (y i - y j)‖ ∨
      1/(q:ℝ) ≤ ‖b • (y i - y j)‖)
    (same : ∀ i j, q • (b • y i) = q • (b • y j)) : Above q a b := by
  obtain ⟨bin,small,_⟩ := bins hq 0 0
  let code := fun i => (bin (a • y i),bin (b • y i))
  have inj : Function.Injective code := by
    intro i j e
    by_contra n
    rcases sep i j n with l|l
    · rw [smul_sub] at l; exact l.not_gt (small _ _ (congrArg Prod.fst e))
    · rw [smul_sub] at l; exact l.not_gt (small _ _ (congrArg Prod.snd e))
  let u : Fin q := ⟨0,by omega⟩
  choose pick hp using fun j => (Finite.injective_iff_surjective.mp inj) (j,u)
  have hb (i j) : b • (y (pick i) - y (pick j)) = 0 := by
    rw [smul_sub]
    by_contra n
    have t := torsion hq _ (by rw [smul_sub,same,sub_self] : q • (b • y (pick i) - b • y (pick j)) = 0) n
    exact t.not_gt (small _ _ (show (code (pick i)).2 = (code (pick j)).2 by rw [hp,hp]))
  have sp : Spaced q (fun i => a • y (pick i)) := by
    intro i j n
    have diff : pick i ≠ pick j := fun e => n (congrArg Prod.fst
      ((hp i).symm.trans ((congrArg code e).trans (hp j))))
    rcases sep _ _ diff with l|l
    · rwa [smul_sub] at l
    · rw [hb,norm_zero] at l
      have : 0 < q := by omega
      exact ((show (0:ℝ) < 1/q by positivity).not_ge l).elim
  obtain ⟨j,e⟩ := predecessor hq sp (Fintype.card_fin q) u
  exact killed hq _ (hb u j) (by rw [smul_sub]; exact e)

theorem necessary (hq : 2 ≤ q) (size : Fintype.card I = q^Fintype.card J)
    (x : I → C) (h : J → ℕ) (c : Clear q h x) : Compatible q h := by
  intro r s ne
  obtain ⟨y,hy⟩ := slice_pair hq size x h c r s ne
  have sep (i j) (e : i ≠ j) :
      1/(q:ℝ) ≤ ‖h r • (y i - y j)‖ ∨ 1/(q:ℝ) ≤ ‖h s • (y i - y j)‖ := by
    obtain ⟨b,hb⟩ := hy i j e
    cases b
    · exact .inr hb
    · exact .inl hb
  have p : Packed q (fun i (b : Bool) => (if b then h r else h s) • y i) := by
    intro i j e
    obtain ⟨b,hb⟩ := hy i j e
    exact ⟨b,by rwa [smul_sub] at hb⟩
  have either (i j) : q • (h r • y i) = q • (h r • y j) ∨
      q • (h s • y i) = q • (h s • y j) := by
    by_cases e : i = j
    · simp [e]
    obtain ⟨b,_,eq⟩ := exact_pair hq (by simp [pow_two]) p i j e
    cases b
    · exact .inr eq
    · exact .inl eq
  rcases either_const _ _ either with hr|hs
  · exact .inr (direction hq y (fun i j e => (sep i j e).symm) hr)
  · exact .inl (direction hq y sep hs)

private theorem cross (ha : 0 < a) (r : Above q a b) :
    q.Coprime (a / Nat.gcd a b) ∧ q*a ∣ (a / Nat.gcd a b)*b := by
  have cop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  exact ⟨(cop.of_dvd_right r).symm,by rw [← reduce_eq]; exact Nat.mul_dvd_mul_right r a⟩

omit [Fintype J] in
private theorem ranks (hq : 2 ≤ q) (h : J → ℕ) (pos : ∀ j, 0 < h j) :
    ∃ r : J → ℕ, ∀ i j, Above q (h i) (h j) → r i < r j := by
  have ex (i : J) : ∃ n : ℕ, ¬ q^n ∣ h i :=
    ⟨h i,fun e => (Nat.lt_two_pow_self (n:=h i)).not_ge
      ((Nat.pow_le_pow_left hq _).trans (Nat.le_of_dvd (pos i) e))⟩
  let r (i : J) := Nat.find (ex i)
  refine ⟨r,?_⟩
  intro i j a
  obtain ⟨co,dv⟩ := cross (pos i) a
  by_contra! le
  have nz : r j ≠ 0 := by
    intro e
    have t : ¬ q^(r j) ∣ h j := Nat.find_spec (ex j)
    simp [e] at t
  have d : q^(r j - 1) ∣ h i := by
    by_contra e
    exact Nat.find_min (ex i) (show r j - 1 < r i by omega) e
  have u : q^(r j) ∣ q*h i := by
    have eq : q^(r j) = q * q^(r j-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [eq]
    exact Nat.mul_dvd_mul_left _ d
  exact Nat.find_spec (ex j) ((co.pow_left (r j)).dvd_of_dvd_mul_left (u.trans dv))

private theorem multiples (h : J → ℕ) (pos : ∀ j, 0 < h j) (i : J) :
    ∃ m : ℕ, q.Coprime m ∧ ∀ j, Above q (h i) (h j) → q*h i ∣ m*h j := by
  classical
  let s := univ.filter (fun j => Above q (h i) (h j))
  let f := fun j => h i / Nat.gcd (h i) (h j)
  refine ⟨∏ j ∈ s, f j, Nat.Coprime.prod_right (fun j t =>
    (cross (pos i) (mem_filter.mp t).2).1),?_⟩
  intro j e
  have d := dvd_prod_of_mem f (show j ∈ s from mem_filter.mpr ⟨mem_univ _,e⟩)
  exact (cross (pos i) e).2.trans (Nat.mul_dvd_mul_right d _)

private theorem turn (n t : ℕ) (p : 0 < n) :
    t • (↑(1/(n:ℝ)) : C) = 0 ↔ n ∣ t := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div,AddCircle.coe_eq_zero_iff]
  have np : (0:ℝ) < n := by positivity
  constructor
  · rintro ⟨k,e⟩
    simp only [zsmul_eq_mul,mul_one] at e
    rw [← Int.natCast_dvd_natCast]
    exact ⟨k,by exact_mod_cast ((eq_div_iff np.ne').mp e).symm.trans (mul_comm _ _)⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    simp only [zsmul_eq_mul,mul_one,Int.cast_natCast,Nat.cast_mul]
    field_simp

private theorem increments (hq : 2 ≤ q) (h : J → ℕ) (pos : ∀ j, 0 < h j) :
    ∃ u : J → C, (∀ i (t : ℕ), t • (h i • u i) = 0 ↔ q ∣ t) ∧
      (∀ i j, Above q (h i) (h j) → h j • u i = 0) := by
  choose m co kill using multiples (q:=q) h pos
  let u (i : J) : C := m i • (↑(1/((q*h i:ℕ):ℝ)) : C)
  have pq (i : J) : 0 < q*h i := Nat.mul_pos (by omega) (pos i)
  refine ⟨u,?_,?_⟩
  · intro i t
    unfold u
    rw [← mul_smul,← mul_smul,turn _ _ (pq i),
      show t * h i * m i = t * m i * h i by ring,
      Nat.mul_dvd_mul_iff_right (pos i),(co i).dvd_mul_right]
  · intro i j e
    unfold u
    rw [← mul_smul,turn _ _ (pq i),mul_comm (h j) (m i)]
    exact kill i j e

private theorem unique (z : C) (per : ∀ t : ℕ, t • z = 0 ↔ q ∣ t)
    (i j : Fin q) (ne : i ≠ j) : i.val • z - j.val • z ≠ 0 := by
  have helper (a b : Fin q) (l : b < a) (eq : a.val • z = b.val • z) : False := by
    have d := (per (a.val-b.val)).mp (by rw [sub_nsmul z l.le,eq,add_neg_cancel])
    have := Nat.le_of_dvd (by omega : 0 < a.val-b.val) d
    omega
  intro e
  rcases lt_or_gt_of_ne ne with l|l
  · exact helper j i l (sub_eq_zero.mp e).symm
  · exact helper i j l (sub_eq_zero.mp e)

theorem sufficient (hq : 2 ≤ q) (h : J → ℕ) (pos : ∀ j, 0 < h j)
    (ok : Compatible q h) : ∃ x : (J → Fin q) → C, Clear q h x := by
  classical
  obtain ⟨r,rank⟩ := ranks hq h pos
  obtain ⟨u,period,kill⟩ := increments hq h pos
  let x := fun a : J → Fin q => ∑ i, (a i).val • u i
  refine ⟨x,?_⟩
  intro a b ne
  let s := univ.filter (fun j => a j ≠ b j)
  obtain ⟨k,nk⟩ := Function.ne_iff.mp ne
  obtain ⟨i,hi,maxi⟩ := exists_max_image s r ⟨k,mem_filter.mpr ⟨mem_univ _,nk⟩⟩
  have eq : h i • (x a - x b) =
      (a i).val • (h i • u i) - (b i).val • (h i • u i) := by
    unfold x
    rw [← sum_sub_distrib,smul_sum,sum_eq_single i]
    · rw [smul_sub,smul_comm (h i) (a i).val,smul_comm (h i) (b i).val]
    · intro j _ diff
      by_cases e : a j = b j
      · simp [e]
      have w := maxi j (mem_filter.mpr ⟨mem_univ _,e⟩)
      have t := (ok j i diff).resolve_right (fun d => (rank i j d).not_ge w)
      rw [smul_sub,smul_comm (h i) (a j).val,smul_comm (h i) (b j).val,kill j i t]
      simp
    · simp
  refine ⟨i,?_⟩
  rw [eq]
  apply torsion hq _ _ (unique _ (period i) _ _ (mem_filter.mp hi).2)
  rw [smul_sub,smul_comm q (a i).val,smul_comm q (b i).val,(period i q).mpr dvd_rfl]
  simp

theorem classification (hq : 2 ≤ q) (h : J → ℕ) (pos : ∀ j, 0 < h j) :
    (∃ x : (J → Fin q) → C, Clear q h x) ↔ Compatible q h := by
  classical
  exact ⟨fun ⟨x,c⟩ => necessary hq (by simp) x h c,sufficient hq h pos⟩

def demo (b : Bool) : ℕ := if b then 2 else 3

def possible (q : ℕ) := ∃ x : (Bool → Fin q) → C, Clear q demo x

theorem conflict : possible 2 ∧ possible 3 ∧ ¬ possible 6 := by
  have e (q : ℕ) (hq : 2 ≤ q) : possible q ↔ Compatible q demo :=
    classification hq demo (by decide)
  rw [e 2 (by decide),e 3 (by decide),e 6 (by decide)]
  unfold Compatible Above
  decide

def wide (b : Bool) : ℕ := if b then 8 else 9

def widePossible (q : ℕ) := ∃ x : (Bool → Fin q) → C, Clear q wide x

theorem wide_conflict : widePossible 2 ∧ widePossible 3 ∧ ¬ widePossible 6 := by
  have e (q : ℕ) (hq : 2 ≤ q) : widePossible q ↔ Compatible q wide :=
    classification hq wide (by decide)
  rw [e 2 (by decide),e 3 (by decide),e 6 (by decide)]
  unfold Compatible Above
  decide

end
end DeepThought.HarmonicOrder
