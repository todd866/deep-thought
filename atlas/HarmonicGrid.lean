import Mathlib
namespace DeepThought.HarmonicGrid
noncomputable section
abbrev C := AddCircle (1 : ℝ)
variable {I J : Type} {q H N : ℕ}

def Clear (q : ℕ) (h : J → ℕ) (x : I → C) :=
  ∀ i j, i ≠ j → ∃ a, 1/(q:ℝ) ≤ ‖h a • (x i - x j)‖

def Spaced (N : ℕ) (x : I → C) :=
  ∀ i j, i ≠ j → 1/(N:ℝ) ≤ ‖x i - x j‖

theorem spacing {h : J → ℕ} {x : I → C} (b : ∀ a, h a ≤ H)
    (hp : 0 < H) (c : Clear q h x) : Spaced (q*H) x := by
  intro i j ne
  obtain ⟨a,ha⟩ := c i j ne
  have e : (1:ℝ)/q ≤ (H:ℝ) * ‖x i - x j‖ :=
    ha.trans (norm_nsmul_le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast b a) (norm_nonneg _)))
  rw [Nat.cast_mul,← div_div]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < H)).mpr (by rwa [mul_comm])

private theorem dividers (x : I → C) (z : C) (hn : 2 ≤ N) (s : Spaced N x) :
    ∃ (r : I → ℝ) (bin : I → Fin N), Function.Injective bin ∧
      ∀ i, (↑(r i) : C) = x i - z ∧ r i < 1 ∧ ((bin i).val : ℝ) ≤ N * r i := by
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have rep (y : C) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (↑t : C) = y := by
    induction y using QuotientAddGroup.induction_on with
    | _ y => exact ⟨Int.fract y,Int.fract_nonneg _,Int.fract_lt_one _,AddCircle.coe_fract _⟩
  choose r lo hi eq using fun i => rep (x i - z)
  have pos (i) := mul_nonneg np.le (lo i)
  let bin (i : I) : Fin N := ⟨⌊(N:ℝ)*r i⌋₊, (Nat.floor_lt (pos i)).mpr
    (by simpa using mul_lt_mul_of_pos_left (hi i) np)⟩
  refine ⟨r,bin,?_,fun i => ⟨eq i,hi i,Nat.floor_le (pos i)⟩⟩
  intro i j e
  by_contra ne
  have f : ⌊(N:ℝ)*r i⌋₊ = ⌊(N:ℝ)*r j⌋₊ := congrArg Fin.val e
  have l := Nat.floor_le (pos i)
  have u := Nat.lt_floor_add_one ((N:ℝ)*r i)
  rw [f] at l u
  have sm : |r i - r j| < 1/(N:ℝ) := by
    rw [lt_div_iff₀ np,← abs_of_pos np,← abs_mul,abs_lt]
    constructor <;> nlinarith [Nat.floor_le (pos j),Nat.lt_floor_add_one ((N:ℝ)*r j)]
  have half : |r i - r j| ≤ |(1:ℝ)|/2 := by
    rw [abs_one]
    exact sm.le.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))
  have a := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr half
  rw [AddCircle.coe_sub,eq,eq,sub_sub_sub_cancel_right] at a
  exact sm.not_ge (a ▸ s i j ne)

theorem budget [Fintype I] {h : J → ℕ} {x : I → C} (b : ∀ a, h a ≤ H)
    (hp : 0 < H) (hn : 2 ≤ q*H) (c : Clear q h x) : Fintype.card I ≤ q*H := by
  obtain ⟨_,bin,inj,_⟩ := dividers x 0 hn (spacing b hp c)
  simpa using Fintype.card_le_of_injective bin inj

theorem predecessor [Fintype I] {x : I → C} (hn : 2 ≤ N) (s : Spaced N x)
    (size : Fintype.card I = N) (i : I) :
    ∃ j, x i - x j = (↑(1/(N:ℝ)) : C) := by
  obtain ⟨r,bin,inj,h⟩ := dividers x (x i) hn s
  have sur := ((Fintype.bijective_iff_injective_and_card bin).mpr
    ⟨inj,by simpa using size⟩).2
  obtain ⟨j,hj⟩ := sur ⟨N-1,by omega⟩
  have ⟨e,u,l⟩ := h j
  rw [hj] at l
  change ((N-1:ℕ):ℝ) ≤ (N:ℝ)*r j at l
  rw [Nat.cast_sub (by omega),Nat.cast_one] at l
  have np : (2:ℝ) ≤ N := by exact_mod_cast hn
  have pos : (0:ℝ) < N := by linarith
  have t : 0 < 1-r j := by linarith
  have small : 1-r j ≤ 1/(N:ℝ) := (le_div_iff₀ pos).mpr (by nlinarith)
  have half : |1-r j| ≤ |(1:ℝ)|/2 := by
    rw [abs_of_pos t,abs_one]
    exact small.trans (one_div_le_one_div_of_le (by norm_num) np)
  have norm := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr half
  have one : (↑(1:ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by simp⟩
  have a : (↑(1-r j) : C) = x i - x j := by
    rw [AddCircle.coe_sub,one,e,zero_sub,neg_sub]
  rw [a,abs_of_pos t] at norm
  have ne : i ≠ j := by
    intro eq
    rw [eq,sub_self,norm_zero] at norm
    linarith
  have eq := le_antisymm small (norm ▸ s i j ne)
  exact ⟨j,by rw [← a,eq]⟩

theorem grid [Fintype I] {x : I → C} (hn : 2 ≤ N) (s : Spaced N x)
    (size : Fintype.card I = N) (i : I) (k : ℕ) :
    ∃ j, x i - x j = (↑((k:ℝ)/N) : C) := by
  induction k with
  | zero => exact ⟨i,by simp⟩
  | succ k ih =>
    obtain ⟨u,e⟩ := ih
    obtain ⟨j,a⟩ := predecessor hn s size u
    exact ⟨j,by rw [Nat.cast_succ,add_div,AddCircle.coe_add,← e,← a,sub_add_sub_cancel]⟩

private theorem residue (a k : ℕ) :
    1/(3:ℝ) ≤ ‖a • (↑((k:ℝ)/24) : C)‖ ↔
      8 ≤ min (a*k%24) (24-a*k%24) := by
  have t := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=a*k) (n:=24)
  rw [mul_one,one_mul,Nat.cast_mul,Nat.cast_ofNat] at t
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,← mul_div_assoc,t]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<24), show 1/(3:ℝ)*24 = 8 by norm_num]
  norm_cast

private theorem force {x : Fin 24 → C} {h : Fin 3 → ℕ} (b : ∀ j, h j ≤ 8)
    (c : Clear 3 h x) (k : ℕ) (l : 0 < k) (u : k < 24) :
    ∃ j, 8 ≤ min (h j*k%24) (24-h j*k%24) := by
  have s : Spaced 24 x := spacing (q:=3) (H:=8) b (by decide) c
  obtain ⟨j,e⟩ := grid (by decide) s (by simp) 0 k
  rw [Nat.cast_ofNat] at e
  have ne : (0 : Fin 24) ≠ j := by
    intro eq
    rw [eq,sub_self] at e
    have z := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=k) (n:=24)
    rw [mul_one,one_mul,Nat.cast_ofNat,← e,norm_zero,Nat.mod_eq_of_lt u] at z
    have p : 0 < min k (24-k) := by omega
    exact (show (0:ℝ) < ↑(min k (24-k)) / 24 by positivity).ne z
  obtain ⟨a,ha⟩ := c 0 j ne
  rw [e,Nat.cast_ofNat] at ha
  exact ⟨a,(residue _ _).mp ha⟩

private def hits (a b c : Fin 9) (k : ℕ) : Prop :=
  8 ≤ min (a.val*k%24) (24-a.val*k%24) ∨
  8 ≤ min (b.val*k%24) (24-b.val*k%24) ∨
  8 ≤ min (c.val*k%24) (24-c.val*k%24)

private theorem missing : ∀ a b c : Fin 9, ¬(hits a b c 1 ∧ hits a b c 3 ∧
    hits a b c 6 ∧ hits a b c 9 ∧ hits a b c 12) := by
  unfold hits
  decide +kernel

theorem three_fail (x : Fin 24 → C) (h : Fin 3 → ℕ) (b : ∀ j, h j ≤ 8) :
    ¬ Clear 3 h x := by
  intro c
  let a (j : Fin 3) : Fin 9 := ⟨h j, Nat.lt_succ_of_le (b j)⟩
  have all (k : ℕ) (l : 0 < k) (u : k < 24) : hits (a 0) (a 1) (a 2) k := by
    obtain ⟨j,e⟩ := force b c k l u
    fin_cases j
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  exact missing (a 0) (a 1) (a 2) ⟨all 1 (by decide) (by decide),
    all 3 (by decide) (by decide),all 6 (by decide) (by decide),
    all 9 (by decide) (by decide),all 12 (by decide) (by decide)⟩


def taps : Fin 4 → ℕ := ![1,2,4,8]

def regular (N : ℕ) (i : Fin N) : C := ↑((i.val:ℝ)/N)

theorem grid_test (hn : 0 < N) (h : J → ℕ)
    (check : ∀ k : Fin N, 0 < k.val →
      ∃ a, N ≤ 3 * min (h a*k.val%N) (N-h a*k.val%N)) :
    Clear 3 h (regular N) := by
  have forward (i j : Fin N) (l : j < i) :
      ∃ a, 1/(3:ℝ) ≤ ‖h a • (regular N i - regular N j)‖ := by
    let k : Fin N := ⟨i.val-j.val,by omega⟩
    obtain ⟨a,ha⟩ := check k (by dsimp [k]; omega)
    have e : regular N i - regular N j = (↑((k.val:ℝ)/N) : C) := by
      unfold regular
      rw [← AddCircle.coe_sub,← sub_div]
      dsimp [k]
      rw [Nat.cast_sub (by omega)]
    refine ⟨a,?_⟩
    have t := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=h a*k.val) (n:=N)
    rw [mul_one,one_mul,Nat.cast_mul] at t
    rw [e,← AddCircle.coe_nsmul,nsmul_eq_mul,← mul_div_assoc,t]
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast ha
  intro i j ne
  rw [Nat.cast_ofNat]
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨a,ha⟩ := forward j i l
    exact ⟨a,by rw [← neg_sub (regular N j) (regular N i),smul_neg,norm_neg]; exact ha⟩
  · exact forward i j l

theorem four_work : Clear 3 taps (regular 24) :=
  grid_test (N:=24) (by decide) taps (by decide +kernel)

def ternary : Fin 3 → ℕ := ![1,3,9]

theorem ninth : (∀ a, ternary a ≤ 9) ∧ Clear 3 ternary (regular 27) :=
  ⟨by decide, grid_test (by decide) ternary (by decide +kernel)⟩

theorem optimal : (∀ a, taps a ≤ 8) ∧ Clear 3 taps (regular 24) ∧
    ∀ x : Fin 24 → C, ∀ h : Fin 3 → ℕ, (∀ j, h j ≤ 8) → ¬ Clear 3 h x :=
  ⟨by decide,four_work,three_fail⟩

end
end DeepThought.HarmonicGrid
