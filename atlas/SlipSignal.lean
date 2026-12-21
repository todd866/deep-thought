import SlipHelpers
namespace DeepThought.SlipSignal
open Finset SlipSwitch SlipGate SlipThreshold SlipHelpers
open SlipLift (X region base)
noncomputable section

section Local
variable {I : Type} [DecidableEq I] {A : Type}
def cone (σ : Equiv.Perm I) (seed : I) (d : ℕ) :=
  (Icc (-(d:ℤ)) (d:ℤ)).image (fun k => (σ^k) seed)

theorem capacity (σ : Equiv.Perm I) (seed : I) (d : ℕ) :
    (cone σ seed d).card ≤ 2*d+1 := by
  unfold cone
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

omit [DecidableEq I] in
def Local (σ : Equiv.Perm I) (u v : ℕ → I → A) :=
  ∀ t j, u t (σ.symm j) = v t (σ.symm j) → u t j = v t j →
    u t (σ j) = v t (σ j) → u (t+1) j = v (t+1) j

theorem influence {σ : Equiv.Perm I} {seed : I} {u v : ℕ → I → A}
    (h : Local σ u v) (init : ∀ j, j ≠ seed → u 0 j = v 0 j)
    (d : ℕ) (j : I) (outside : j ∉ cone σ seed d) : u d j = v d j := by
  induction d generalizing j with
  | zero =>
    apply init
    intro e
    apply outside
    subst j
    exact mem_image.mpr ⟨0,by simp,by simp⟩
  | succ d ih =>
    apply h
    · apply ih
      intro m
      obtain ⟨k,hk,e⟩ := mem_image.mp m
      rw [mem_Icc] at hk
      apply outside
      refine mem_image.mpr ⟨1+k,mem_Icc.mpr (by constructor <;> omega),?_⟩
      rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,e,Equiv.apply_symm_apply]
    · apply ih
      intro m
      obtain ⟨k,hk,e⟩ := mem_image.mp m
      rw [mem_Icc] at hk
      exact outside (mem_image.mpr ⟨k,mem_Icc.mpr (by constructor <;> omega),e⟩)
    · apply ih
      intro m
      obtain ⟨k,hk,e⟩ := mem_image.mp m
      rw [mem_Icc] at hk
      apply outside
      refine mem_image.mpr ⟨-1+k,mem_Icc.mpr (by constructor <;> omega),?_⟩
      rw [zpow_add,zpow_neg_one,Equiv.Perm.mul_apply,e]
      exact σ.symm_apply_apply j
end Local

abbrev Sites (n : ℕ) := Fin n ⊕ Fin n
variable {n : ℕ} [NeZero n] {a b L ε : ℝ}
def around : Equiv.Perm (Sites n) where
  toFun := Sum.elim Sum.inr (fun i => Sum.inl (s i))
  invFun := Sum.elim (fun i => Sum.inr (s.symm i)) Sum.inl
  left_inv := by intro j; cases j <;> simp
  right_inv := by intro j; cases j <;> simp

def signal (x : X n) : Sites n → ℝ :=
  Sum.elim (fun j => err (x.1 j)) (fun j => err (x.2 j))

omit [NeZero n] in
theorem readout {x : X n} {i : Fin n} (hi : |oddW x i| = 1/2)
    (mx : ∀ j, |oddW x j| ≤ 1/2) (j : Sites n) :
    offsets x i j = (if j=Sum.inr i then 0 else signal x j) ∧
    (j=Sum.inr i → signal x j = 1/2) := by
  cases j with
  | inl k => simp [offsets,signal]
  | inr k =>
    have e : err (x.2 k) = |oddW x k| := by
      change |oddW x k - round (oddW x k)| = _
      have l := abs_le.mp (mx k)
      rcases l.2.eq_or_lt with g|g
      · rw [g]; norm_num [round_eq]
      · rw [round_eq_zero_iff.mpr ⟨l.1,g⟩]; simp
    simp [offsets,signal,E,e]
    intro eq; subst k; simpa using hi

def Triggered (x : X n) (seed : Sites n) (d : ℕ) (L : ℝ) :=
  ∃ (A : Type) (u v : ℕ → Sites n → A) (read : Sites n → A → ℝ),
    Local around u v ∧ (∀ j, j ≠ seed → u 0 j = v 0 j) ∧
    (∀ j, read j (u d j) = signal x j) ∧
    (∀ j, 0 ≤ read j (v d j)) ∧ (∑ j, read j (v d j)) ≤ L

theorem leakage {x : X n} {seed : Sites n} {d : ℕ} (h : Triggered x seed d L) :
    (∑ j ∈ (cone around seed d)ᶜ, signal x j) ≤ L := by
  obtain ⟨A,u,v,read,loc,init,r,pos,cap⟩ := h
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ ((cone around seed d)ᶜ))
    (fun j _ _ => pos j)).trans cap)
  apply sum_le_sum
  intro j hj
  rw [← r j,influence loc init d j (mem_compl.mp hj)]

def required (a b : ℝ) := (b-3*a)/(48*b)

omit [NeZero n] in
private theorem pos (x : X n) (j : Sites n) : 0 ≤ signal x j := by
  cases j <;> exact abs_nonneg _

omit [NeZero n] in
theorem radius_bound {x : X n} {i : Fin n} (hi : |oddW x i| = 1/2)
    (mx : ∀ j, |oddW x j| ≤ 1/2)
    (floor : required a b ≤ ∑ j, mass x i j)
    (small : ∑ j, (offsets x i j)^2 ≤ ε)
    (S : Finset (Sites n)) (outside : ∑ j ∈ Sᶜ, signal x j ≤ L)
    (low : L < required a b) (half : L < 1/2) :
    Sum.inr i ∈ S ∧ (required a b-L)^2 ≤ ((S.erase (Sum.inr i)).card:ℝ)*ε := by
  have mem : Sum.inr i ∈ S := by
    by_contra ne
    have h := single_le_sum (f:=signal x) (fun j _ => pos x j) (mem_compl.mpr ne)
    rw [(readout hi mx _).2 rfl] at h
    linarith
  refine ⟨mem,?_⟩
  have total : ∑ j, offsets x i j = ∑ j, mass x i j := by
    rw [Fintype.sum_sum_type]; simp [offsets,mass,sum_add_distrib]
  have off : ∑ j ∈ Sᶜ, offsets x i j ≤ L := by
    refine (sum_le_sum ?_).trans outside
    intro j _
    rw [(readout hi mx j).1]
    split
    · exact pos _ _
    · exact le_rfl
  have z : offsets x i (Sum.inr i) = 0 := by simp [offsets,E]
  have r := sum_erase_add S (offsets x i) mem
  rw [z,add_zero] at r
  have big : required a b-L ≤ ∑ j ∈ S.erase (Sum.inr i), offsets x i j := by
    rw [r]; linarith [sum_add_sum_compl S (offsets x i)]
  have cs := sum_mul_sq_le_sq_mul_sq (S.erase (Sum.inr i)) (fun _ => (1:ℝ)) (offsets x i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have lim := (sum_le_sum_of_subset_of_nonneg (subset_univ (S.erase (Sum.inr i)))
    (f:=fun j => (offsets x i j)^2) (fun _ _ _ => sq_nonneg _)).trans small
  exact (pow_le_pow_left₀ (sub_nonneg.mpr low.le) big 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left lim (by positivity)))

theorem depth (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t i, |oddW (γ t) i| = 1/2 ∧
      ∀ (seed : Sites n) (d : ℕ) (l : ℝ), l < required a b →
        Triggered (γ t) seed d l →
        Sum.inr i ∈ cone around seed d ∧ (required a b-l)^2 ≤ 2*d*ε := by
  obtain ⟨t,i,hi,mx,floor,small,_⟩ := helpers hn ha hb γ budget
  refine ⟨t,i,hi,?_⟩
  intro seed d l low trig
  have bp : 0 < b := by linarith
  have half : l < 1/2 := by
    refine low.trans ?_
    unfold required
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨mem,g⟩ := radius_bound hi mx floor small _ (leakage trig) low half
  have card : ((cone around seed d).erase (Sum.inr i)).card ≤ 2*d := by
    rw [card_erase_of_mem mem]
    have h := capacity around seed d
    omega
  have ep : 0 ≤ ε := (sum_nonneg fun _ _ => sq_nonneg _).trans small
  exact ⟨mem,g.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) ep)⟩


section Pulse
variable {I : Type}
abbrev Cell := ℤ × ℤ
def pulse (σ : Equiv.Perm I) : Equiv.Perm (I → Cell) where
  toFun x j := ((x (σ.symm j)).1 + (x j).1 + (x (σ j)).1 + (x j).2, (x j).1)
  invFun y j := ((y j).2, (y j).1 - (y (σ.symm j)).2 - (y j).2 - (y (σ j)).2)
  left_inv x := by funext j; apply Prod.ext <;> simp; ring
  right_inv y := by funext j; apply Prod.ext <;> simp

def run (σ : Equiv.Perm I) (w : I → Cell) : ℕ → I → Cell
  | 0 => w
  | t+1 => pulse σ (run σ w t)

theorem nearby (σ : Equiv.Perm I) (u v : I → Cell) : Local σ (run σ u) (run σ v) := by
  intro t j l m r
  simp [run,pulse,l,m,r]

theorem reverse_round (σ : Equiv.Perm I) (x : I → Cell) :
    (pulse σ).symm (pulse σ x) = x := (pulse σ).symm_apply_apply _

variable [DecidableEq I]
def kick (seed : I) (j : I) : Cell := if j=seed then (1,0) else (0,0)

private theorem nonneg (σ : Equiv.Perm I) (seed : I) (d : ℕ) (j : I) :
    0 ≤ (run σ (kick seed) d j).1 ∧ 0 ≤ (run σ (kick seed) d j).2 := by
  induction d generalizing j with
  | zero => simp [run,kick]; split <;> simp
  | succ d ih =>
    exact ⟨add_nonneg (add_nonneg (add_nonneg (ih _).1 (ih _).1) (ih _).1) (ih _).2,(ih _).1⟩

private theorem spread (σ : Equiv.Perm I) (seed : I) (d : ℕ) (k : ℤ)
    (hk : -(d:ℤ) ≤ k ∧ k ≤ (d:ℤ)) :
    0 < (run σ (kick seed) d ((σ^k) seed)).1 := by
  induction d generalizing k with
  | zero => rw [show k=0 by omega]; simp [run,kick]
  | succ d ih =>
    let x := run σ (kick seed) d
    let j := (σ^k) seed
    change 0 < (x (σ.symm j)).1 + (x j).1 + (x (σ j)).1 + (x j).2
    have l := nonneg σ seed d (σ.symm j)
    have m := nonneg σ seed d j
    have r := nonneg σ seed d (σ j)
    rcases lt_trichotomy k 0 with h|h|h
    · have e : (σ^(1+k)) seed = σ j := by rw [zpow_add,zpow_one,Equiv.Perm.mul_apply]
      have t := ih (1+k) (by constructor <;> omega)
      rw [e] at t
      unfold x; linarith [l.1,m.1,m.2]
    · have t := ih k (by constructor <;> omega)
      change 0 < (run σ (kick seed) d j).1 at t
      unfold x; linarith [l.1,r.1,m.2]
    · have e : (σ^((-1:ℤ)+k)) seed = σ.symm j := by
        rw [zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]; rfl
      have t := ih ((-1:ℤ)+k) (by constructor <;> omega)
      rw [e] at t
      unfold x; linarith [r.1,m.1,m.2]

omit [DecidableEq I] in
private theorem quiet (σ : Equiv.Perm I) (d : ℕ) :
    run σ (fun _ => (0,0)) d = fun _ => (0,0) := by
  induction d with
  | zero => rfl
  | succ d ih => funext j; simp [run,ih,pulse]

theorem full_cone (σ : Equiv.Perm I) (seed : I) (d : ℕ) (j : I) :
    0 < (run σ (kick seed) d j).1 ↔ j ∈ cone σ seed d := by
  constructor
  · intro h
    by_contra outside
    have e := influence (nearby σ (kick seed) (fun _ => (0,0))) (seed:=seed)
      (fun k ne => by simp [run,kick,ne]) d j outside
    rw [e,quiet] at h
    exact (lt_irrefl _) h
  · intro m
    obtain ⟨k,hk,rfl⟩ := mem_image.mp m
    exact spread σ seed d k (mem_Icc.mp hk)
end Pulse

theorem criterion (x : X n) (seed : Sites n) (d : ℕ) (L : ℝ) :
    Triggered x seed d L ↔ (∑ j ∈ (cone around seed d)ᶜ, signal x j) ≤ L := by
  refine ⟨leakage,fun h => ?_⟩
  let read := fun (j : Sites n) (c : Cell) =>
    if j ∈ cone around seed d ∧ c.1 ≤ 0 then 0 else signal x j
  refine ⟨Cell,_,_,read,nearby around (kick seed) (fun _ => (0,0)),?_,?_,?_,?_⟩
  · intro j ne; simp [run,kick,ne]
  · intro j
    unfold read
    split
    · rename_i e; exact False.elim ((not_lt.mpr e.2) ((full_cone _ _ _ _).mpr e.1))
    · rfl
  · intro j; unfold read; split <;> first | exact le_rfl | exact pos _ _
  · rw [quiet]
    rw [← sum_add_sum_compl (cone around seed d)]
    have z : ∑ j ∈ cone around seed d, read j (0,0) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [read,hj]
    rw [z,zero_add]
    refine (sum_le_sum ?_).trans h
    intro j hj
    simp [read,mem_compl.mp hj]
end
end DeepThought.SlipSignal
