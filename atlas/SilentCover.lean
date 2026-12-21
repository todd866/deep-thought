import SilentPrecision
namespace DeepThought.SilentCover
open DeepThought.SilentShift DeepThought.SilentPrecision
noncomputable section

def scale (n : ℕ) : ℝ := (1/16:ℝ)^n
def past (h : Tape) : Tape := fun k => h (-1-k)
def rev (v : Tape) : Tape := fun k => v (-k)

theorem mirror (v h : Tape) :
    (frame v h 0).2 = 4 * (X (rev v) (past h) 0 - digit (v 0)) := by
  have eq (k : ℤ) : weave (rev v) (past h) k = weave v h (-k) := by
    unfold weave rev past
    split_ifs <;> first | omega | congr 1; omega
  simp only [X,frame,state,mul_zero,zero_add,eq]
  rw [head (fun j : ℕ => weave v h (-(j:ℤ)))]
  have a : weave v h 0 = v 0 := by simp [weave]
  simp only [Nat.cast_zero,neg_zero,a,Nat.cast_succ,neg_add_rev,sub_eq_add_neg]
  ring

theorem narrow (v h g : Tape) (k : ℤ) (n : ℕ)
    (same : ∀ i : ℕ, i < n → h (k+i) = g (k+i)) :
    |X v h k - X v g k| ≤ scale n/5 := by
  induction n generalizing k with
  | zero =>
    rw [abs_le,scale,pow_zero]
    constructor <;> linarith [spread v h g k,spread v g h k]
  | succ n ih =>
    have a := ih (k+1) (by
      intro i hi
      rw [show k+1+i = k+↑(i+1) by omega]
      exact same _ (by omega))
    have e : h k = g k := by simpa using same 0 (by omega)
    rw [recursion v h k,recursion v g k,e,add_sub_add_left_eq_sub,← sub_div,abs_div]
    unfold scale at *
    rw [pow_succ,abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith

abbrev Word (n : ℕ) := Fin n → Bool
def block (n : ℕ) (h : Tape) : Word n := fun i => h i.val
def label (n : ℕ) (h : Tape) := (block n h, block n (past h))

theorem resolve (v h g : Tape) (n : ℕ) (small : |X v h 0-X v g 0| ≤ scale n) :
    block n h = block n g := by
  funext i
  by_contra bad
  have a := separate v h g 0 i.val (by simpa [block] using bad)
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num : (1:ℝ)/16 ≤ 1) (show i.val+1 ≤ n from i.isLt)
  rw [pow_succ] at b
  unfold gap at a
  unfold scale at small
  linarith [show 0 < (1/16:ℝ)^i.val by positivity]

theorem cells (v h g : Tape) (n : ℕ) :
    dist (frame v h 0) (frame v g 0) ≤ scale n ↔ label n h = label n g := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,mirror v h,mirror v g,
    ← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  change |X v h 0-X v g 0| ≤ scale n ∧ _ ↔ _
  constructor
  · rintro ⟨a,b⟩
    exact Prod.ext (resolve v h g n a) (resolve (rev v) (past h) (past g) n
      (by linarith [abs_nonneg (X (rev v) (past h) 0-X (rev v) (past g) 0)]))
  · intro e
    have f (u x y : Tape) (a : block n x = block n y) :
        |X u x 0-X u y 0| ≤ scale n/5 := by
      apply narrow
      intro i hi
      simpa [block] using congrFun a ⟨i,hi⟩
    have p : 0 < scale n := by unfold scale; positivity
    constructor
    · linarith [f v h g (congrArg Prod.fst e)]
    · linarith [f (rev v) (past h) (past g) (congrArg Prod.snd e)]

def fill {n : ℕ} (a : Word n × Word n) : Tape := fun k =>
  if h : 0 ≤ k ∧ k < n then a.1 ⟨k.toNat,by omega⟩
  else if u : -n ≤ k ∧ k < 0 then a.2 ⟨(-1-k).toNat,by omega⟩ else false

theorem realise (n : ℕ) (a : Word n × Word n) : label n (fill a) = a := by
  apply Prod.ext <;> funext i
  · change fill a i.val = a.1 i
    rw [fill,dite_eq_left (by omega)]
    congr 1
  · change fill a (-1-i.val) = a.2 i
    rw [fill,dite_eq_right (by omega),dite_eq_left (by omega)]
    apply congrArg a.2
    apply Fin.ext
    simp only
    omega

def fibre (v : Tape) := Set.range (fun h => frame v h 0)

def Covers (v : Tape) (r : ℝ) {J : Type} (U : J → Set Plane) :=
  (∀ p ∈ fibre v, ∃ j, p ∈ U j) ∧
  ∀ j, ∀ p ∈ U j, ∀ q ∈ U j, dist p q ≤ r

def cylinder (v : Tape) (n : ℕ) (a : Word n × Word n) : Set Plane :=
  {p | ∃ h, label n h = a ∧ frame v h 0 = p}

theorem upper (v : Tape) (n : ℕ) : Covers v (scale n) (cylinder v n) := by
  constructor
  · rintro p ⟨h,rfl⟩
    exact ⟨label n h,h,rfl,rfl⟩
  · rintro j _ ⟨h,a,rfl⟩ _ ⟨g,b,rfl⟩
    exact (cells v h g n).mpr (a.trans b.symm)

theorem lower (v : Tape) (n : ℕ) {J : Type} [Fintype J] (U : J → Set Plane)
    (h : Covers v (scale n) U) : 4^n ≤ Fintype.card J := by
  choose f hf using fun a : Word n × Word n => h.1 (frame v (fill a) 0) ⟨fill a,rfl⟩
  have inj : Function.Injective f := by
    intro a b e
    have m := h.2 (f a) _ (hf a) _ (show frame v (fill b) 0 ∈ U (f a) by rw [e]; exact hf b)
    simpa only [realise] using (cells _ _ _ _).mp m
  simpa [Word,← mul_pow] using Fintype.card_le_of_injective f inj

theorem exactScale (n : ℕ) :
    (Fintype.card (Word n × Word n) : ℝ)^2 * scale n = 1 := by
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale]
  rw [← mul_pow,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
  norm_num

theorem monotone (v : Tape) {r s : ℝ} {J : Type} {U : J → Set Plane}
    (h : Covers v r U) (le : r ≤ s) : Covers v s U :=
  ⟨h.1,fun j p hp q hq => (h.2 j p hp q hq).trans le⟩

theorem bracket (v : Tape) (r : ℝ) (pos : 0 < r) (small : r ≤ 1) :
    (∃ (J : Type) (_ : Fintype J) (U : J → Set Plane), Covers v r U ∧
      (Fintype.card J : ℝ)^2 * r ≤ 16) ∧
    (∀ (J : Type) [Fintype J] (U : J → Set Plane), Covers v r U →
      1/16 ≤ (Fintype.card J : ℝ)^2 * r) := by
  have ex : ∃ n, scale n < r := exists_pow_lt_of_lt_one pos (by norm_num : (1:ℝ)/16 < 1)
  obtain ⟨n,lo,hi⟩ : ∃ n, scale (n+1) < r ∧ r ≤ scale n := by
    have a := Nat.find_spec ex
    cases e : Nat.find ex with
    | zero => rw [e,scale,pow_zero] at a; linarith
    | succ k =>
      rw [e] at a
      exact ⟨k,a,le_of_not_gt (Nat.find_min ex (by omega : k < Nat.find ex))⟩
  have rat : scale n = 16*scale (n+1) := by unfold scale; rw [pow_succ]; ring
  constructor
  · refine ⟨Word (n+1) × Word (n+1),inferInstance,cylinder v (n+1),
      monotone v (upper v (n+1)) lo.le,?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    rw [rat,mul_left_comm,exactScale]
    norm_num
  · intro J inst U cover
    have a := lower v n U (monotone v cover hi)
    have c : Fintype.card (Word n × Word n) ≤ Fintype.card J := by
      simpa [Word,← mul_pow] using a
    have b : (Fintype.card (Word n × Word n) : ℝ) ≤ Fintype.card J := by exact_mod_cast c
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2) pos.le
    have u := mul_le_mul_of_nonneg_left lo.le (sq_nonneg (Fintype.card (Word n × Word n) : ℝ))
    have m := exactScale n
    rw [rat] at m
    linarith
end
end DeepThought.SilentCover
