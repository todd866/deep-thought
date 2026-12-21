import HarmonicGrid
namespace DeepThought.PhaseLockGrid
open HarmonicGrid
noncomputable section
variable {I J : Type} {q : ℕ}

def Packed (q : ℕ) (x : I → J → C) :=
  ∀ i j, i ≠ j → ∃ k, 1/(q:ℝ) ≤ ‖x i k - x j k‖

def Small (q : ℕ) (b : C → Fin q) :=
  ∀ x y, b x = b y → ‖x-y‖ < 1/(q:ℝ)

theorem bins (hq : 2 ≤ q) (x y : C) :
    ∃ b : C → Fin q, Small q b ∧ (‖x-y‖ < 1/(q:ℝ) → b x = b y) := by
  let r (z : C) := (AddCircle.equivIco (1:ℝ) 0 z).val
  have lo (z) : 0 ≤ r z := (AddCircle.equivIco (1:ℝ) 0 z).property.1
  have hi (z) : r z < 1 := by simpa [r] using (AddCircle.equivIco (1:ℝ) 0 z).property.2
  have eq (z) : (↑(r z) : C) = z := AddCircle.coe_equivIco
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have pos (z) := mul_nonneg qp.le (lo z)
  let b (z : C) : Fin q := ⟨⌊(q:ℝ)*r z⌋₊,(Nat.floor_lt (pos z)).mpr
    (by simpa using mul_lt_mul_of_pos_left (hi z) qp)⟩
  have sm (t : C) : Small q (fun z => b (z-t)) := by
    intro u v e
    have f : ⌊(q:ℝ)*r (u-t)⌋₊ = ⌊(q:ℝ)*r (v-t)⌋₊ := congrArg Fin.val e
    have l := Nat.floor_le (pos (u-t))
    have a := Nat.lt_floor_add_one ((q:ℝ)*r (u-t))
    rw [f] at l a
    have s : |r (u-t)-r (v-t)| < 1/(q:ℝ) := by
      rw [lt_div_iff₀ qp,← abs_of_pos qp,← abs_mul,abs_lt]
      constructor <;> nlinarith [Nat.floor_le (pos (v-t)),Nat.lt_floor_add_one ((q:ℝ)*r (v-t))]
    have half : |r (u-t)-r (v-t)| ≤ |(1:ℝ)|/2 := by
      rw [abs_one]
      exact s.le.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq))
    have g := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr half
    rw [AddCircle.coe_sub,eq,eq,sub_sub_sub_cancel_right] at g
    rwa [g]
  have zero (z : C) (l : r z < 1/(q:ℝ)) : (b z).val = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_lt_succ
    exact (Nat.floor_lt (pos z)).mpr (by push_cast; nlinarith [(lt_div_iff₀ qp).mp l])
  have rz : r 0 = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ))
    (AddCircle.equivIco (1:ℝ) 0 (0:C)).property (show (0:ℝ) ∈ Set.Ico 0 (0+1) by simp)).mp
    (by simp)
  have bz := zero 0 (by rw [rz]; positivity)
  have l : r (x-y) + r (y-x) = 1 ∨ x = y := by
    have a : (↑(r (x-y) + r (y-x)) : C) = 0 := by rw [AddCircle.coe_add,eq,eq]; abel
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp a
    simp at hm
    have m0 : (0:ℝ) ≤ m := by linarith [lo (x-y),lo (y-x)]
    have m2 : (m:ℝ) < 2 := by linarith [hi (x-y),hi (y-x)]
    have u : 0 ≤ m := by exact_mod_cast m0
    have v : m < 2 := by exact_mod_cast m2
    rcases show m = 0 ∨ m = 1 by omega with h|h
    · right
      subst m
      norm_num at hm
      have e : r (x-y) = 0 := by linarith [lo (x-y),lo (y-x)]
      exact sub_eq_zero.mp (by rw [← eq (x-y),e]; simp)
    · left; subst m; simpa using hm.symm
  have orient (u v : C) (half : r (u-v) ≤ 1/2) (a : ‖u-v‖ < 1/(q:ℝ)) :
      b (u-v) = b (v-v) := by
    have g := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num) (x:=r (u-v))).mpr
      (by rw [abs_of_nonneg (lo _),abs_one]; exact half)
    rw [eq,abs_of_nonneg (lo _)] at g
    rw [sub_self]
    exact Fin.ext ((zero _ (by rwa [← g])).trans bz.symm)
  rcases l with l|l
  · by_cases h : r (x-y) ≤ 1/2
    · exact ⟨_,sm y,orient x y h⟩
    · exact ⟨_,sm x,fun a => (orient y x (by linarith) (by rwa [norm_sub_rev])).symm⟩
  · subst y; exact ⟨_,sm x,fun _ => rfl⟩

private theorem aligned (hq : 2 ≤ q) (v : Fin q → C) (s : Spaced q v) (a b : Fin q) :
    q • v a = q • v b := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ex (k : Fin q) := grid hq s (Fintype.card_fin q) a k.val
  choose g hg using ex
  have inj : Function.Injective g := by
    intro i j e
    have valid (k : Fin q) : (k.val:ℝ)/q ∈ Set.Ico 0 (0+1) := by
      refine ⟨by positivity,?_⟩
      rw [zero_add,div_lt_iff₀ qp,one_mul]
      exact_mod_cast k.isLt
    have h := hg i
    rw [e,hg] at h
    have r := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (valid j) (valid i)).mp h
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ qp.ne').mp r.symm)
  obtain ⟨k,rfl⟩ := (Finite.injective_iff_surjective.mp inj) b
  apply sub_eq_zero.mp
  rw [← smul_sub,hg,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ qp.ne']
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k.val,by simp⟩

variable [Fintype I] [Fintype J] {x : I → J → C}

theorem fibre (hq : 2 ≤ q) (full : Fintype.card I = q^Fintype.card J)
    (p : Packed q x) (i j : I) (k : J)
    (near : ∀ l, l ≠ k → ‖x i l - x j l‖ < 1/(q:ℝ)) :
    q • x i k = q • x j k := by
  classical
  choose b small together using fun l => bins hq (x i l) (x j l)
  let code (a : I) (l : J) := b l (x a l)
  have inj : Function.Injective code := by
    intro a c e
    by_contra ne
    obtain ⟨l,sep⟩ := p a c ne
    exact sep.not_gt (small l _ _ (congrFun e l))
  let E := Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨inj,by simp [full]⟩)
  let pick (a : Fin q) := E.symm (Function.update (code i) k a)
  have key (a : Fin q) : code (pick a) = Function.update (code i) k a :=
    E.apply_symm_apply _
  have rest (a : Fin q) (l : J) (h : l ≠ k) : code (pick a) l = code i l := by
    rw [key,Function.update_of_ne h]
  have same (a : I) (r : ∀ l, l ≠ k → code i l = code a l) :
      pick (code a k) = a := by
    apply inj
    funext l
    by_cases e : l = k
    · subst l; rw [key,Function.update_self]
    · exact (rest _ _ e).trans (r l e)
  let v (a : Fin q) := x (pick a) k
  have sp : Spaced q v := by
    intro a c ne
    have diff : pick a ≠ pick c := by
      intro e
      have eq := congrArg code e
      rw [key,key] at eq
      exact ne (by simpa using congrFun eq k)
    obtain ⟨l,h⟩ := p _ _ diff
    by_cases e : l = k
    · subst l; exact h
    · exact (h.not_gt (small l _ _ ((rest a l e).trans (rest c l e).symm))).elim
  have w := aligned hq v sp (code i k) (code j k)
  unfold v at w
  rwa [same i (by intros; rfl),same j (fun l h => together l (near l h))] at w

theorem move (hq : 2 ≤ q) (full : Fintype.card I = q^Fintype.card J)
    (p : Packed q x) (k : J) (f : C → C) [DecidableEq J] :
    Packed q (fun i => Function.update (x i) k (x i k + f (q • x i k))) := by
  intro i j ne
  by_cases near : ∀ l, l ≠ k → ‖x i l - x j l‖ < 1/(q:ℝ)
  · have e := fibre hq full p i j k near
    obtain ⟨l,h⟩ := p i j ne
    have eq : l = k := by_contra fun a => h.not_gt (near l a)
    subst l
    exact ⟨k,by simpa only [Function.update_self,e,add_sub_add_right_eq_sub] using h⟩
  · push Not at near
    obtain ⟨l,a,h⟩ := near
    exact ⟨l,by simpa only [Function.update_of_ne a] using h⟩

theorem exact_pair (hq : 2 ≤ q) (full : Fintype.card I = q^Fintype.card J)
    (p : Packed q x) (i j : I) (ne : i ≠ j) :
    ∃ k, x i k ≠ x j k ∧ q • x i k = q • x j k := by
  classical
  by_contra! no
  have collapse (S : Finset J) : ∃ y : I → J → C, Packed q y ∧
      (∀ l ∈ S, y i l = y j l) ∧ (∀ l ∉ S, ∀ a, y a l = x a l) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,p,by simp,by simp⟩
    | @insert k S h ih =>
      obtain ⟨y,py,eq,rest⟩ := ih
      let f := fun t : C => if t = q • x i k then x j k - x i k else 0
      refine ⟨_,move hq full py k f,?_,?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl|a
        · simp only [Function.update_self,rest _ h]
          by_cases e : x i l = x j l
          · rw [e]
          · simp [f,(no l e).symm]
        · have nl : l ≠ k := by rintro rfl; contradiction
          rw [Function.update_of_ne nl,Function.update_of_ne nl,eq l a]
      · intro l hl a
        simp only [Finset.mem_insert,not_or] at hl
        rw [Function.update_of_ne hl.1,rest _ hl.2]
  obtain ⟨y,py,all,_⟩ := collapse Finset.univ
  obtain ⟨k,h⟩ := py i j ne
  rw [all k (Finset.mem_univ _),sub_self,norm_zero] at h
  have : 0 < q := by omega
  exact (show (0:ℝ) < 1/q by positivity).not_ge h

theorem harmonic_pair (hq : 2 ≤ q) (full : Fintype.card I = q^Fintype.card J)
    (h : J → ℕ) (a : I → C) (p : Clear q h a) (i j : I) (ne : i ≠ j) :
    ∃ k, h k • (a i - a j) ≠ 0 ∧ (q * h k) • (a i - a j) = 0 := by
  have b : Packed q (fun u k => h k • a u) := by
    intro u v diff
    obtain ⟨l,e⟩ := p u v diff
    exact ⟨l,by rwa [smul_sub] at e⟩
  obtain ⟨k,d,e⟩ := exact_pair hq full b i j ne
  exact ⟨k,by rwa [smul_sub,sub_ne_zero],by rw [mul_smul,smul_sub,smul_sub,e,sub_self]⟩

theorem common_grid (hq : 2 ≤ q) (full : Fintype.card I = q^Fintype.card J)
    (h : J → ℕ) (a : I → C) (p : Clear q h a)
    (M : ℕ) (dv : ∀ k, h k ≠ 0 → h k ∣ M) (i j : I) :
    (q*M) • (a i - a j) = 0 := by
  by_cases e : i = j
  · simp [e]
  obtain ⟨k,d,z⟩ := harmonic_pair hq full h a p i j e
  have nz : h k ≠ 0 := by intro b; simp [b] at d
  obtain ⟨r,t⟩ := Nat.mul_dvd_mul_left q (dv k nz)
  rw [t,mul_comm,mul_smul,z,smul_zero]


def half : C := ↑((1:ℝ)/2)
def bit (z : C) (a : Bool) : C := if a then z else 0
def encode (e : C) (a : Bool × Bool) := bit half a.1 + bit e a.2
def pair (m : ℕ) (a : Bool) : ℕ := if a then m else 1

private theorem half_norm : ‖half‖ = 1/2 := by
  unfold half
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem apart (a b : Bool) (h : a ≠ b) :
    ‖bit half a - bit half b‖ = 1/2 := by
  cases a <;> cases b <;> simp_all [bit,half_norm]

theorem binary (m : ℕ) (even : 2 ∣ m) (e : C) (he : m • e = half) :
    Clear 2 (pair m) (encode e) := by
  have zero : m • half = 0 := by
    obtain ⟨t,rfl⟩ := even
    rw [mul_comm,mul_smul]
    have two : (2:ℕ) • half = 0 := by
      unfold half
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by norm_num⟩
    rw [two,smul_zero]
  have e2 (a : Bool × Bool) : m • encode e a = bit half a.2 := by
    simp only [encode,smul_add,bit]
    split_ifs <;> simp [zero,he]
  intro a b ne
  by_cases s : a.2 = b.2
  · have t : a.1 ≠ b.1 := fun u => ne (Prod.ext u s)
    exact ⟨false,by simp [pair,encode,s,apart _ _ t]⟩
  · exact ⟨true,by simp [pair,smul_sub,e2,apart _ _ s]⟩

theorem uneven : Clear 2 (pair 4) (encode (↑((1:ℝ)/8))) := by
  apply binary 4 (by decide)
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  unfold half
  norm_num

theorem regular_fails : ¬ Clear 2 (pair 4) (regular 4) := by
  intro good
  obtain ⟨k,h⟩ := good 1 0 (by decide)
  have e : regular 4 1 - regular 4 0 = (↑((1:ℝ)/4) : C) := by
    norm_num [regular]
  rw [e] at h
  cases k with
  | false =>
    change 1 / ((2:ℕ):ℝ) ≤ ‖(1:ℕ) • (↑((1:ℝ)/4) : C)‖ at h
    rw [one_smul,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)] at h
    norm_num at h
  | true =>
    have z : (4:ℕ) • (↑((1:ℝ)/4) : C) = 0 := by
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by norm_num⟩
    rw [show pair 4 true = 4 by rfl,z,norm_zero] at h
    norm_num at h

end
end DeepThought.PhaseLockGrid
