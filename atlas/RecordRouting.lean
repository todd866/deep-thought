import Mathlib
namespace DeepThought.RecordRouting

-- The parameter is fractional distance through the slab, not time.
def Planar {n : ℕ} (dest : Fin n → Fin n) (slot : Fin n → ℕ) :=
  ∃ y : Fin n → ℝ → ℝ,
    (∀ i, ContinuousOn (y i) (Set.Icc 0 1) ∧ y i 0 = i.val ∧ y i 1 = (dest i).val) ∧
    ∀ i j, i < j → slot i = slot j → ∀ t ∈ Set.Icc (0:ℝ) 1, y i t ≠ y j t

theorem order {n : ℕ} (dest : Fin n → Fin n) (slot : Fin n → ℕ) :
    Planar dest slot ↔ ∀ i j, i < j → slot i = slot j → dest i < dest j := by
  constructor
  · rintro ⟨y,ends,clear⟩ i j ij same
    by_contra! bad
    have c := (ends i).1.sub (ends j).1
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one c (show (0:ℝ) ∈
        Set.Icc (y i 0-y j 0) (y i 1-y j 1) from by
      rw [(ends i).2.1,(ends j).2.1,(ends i).2.2,(ends j).2.2]
      exact ⟨sub_nonpos.mpr (by exact_mod_cast (show i.val ≤ j.val from ij.le)),
        sub_nonneg.mpr (by exact_mod_cast (show (dest j).val ≤ (dest i).val from bad))⟩)
    exact clear i j ij same t ht (sub_eq_zero.mp e)
  intro inc
  refine ⟨fun i t => (1-t)*i.val + t*(dest i).val,fun i => ⟨by fun_prop,by simp,by simp⟩,?_⟩
  intro i j ij same t ht
  have a : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from ij)
  have b : ((dest i).val : ℝ) < (dest j).val := by
    exact_mod_cast (show (dest i).val < (dest j).val from inc i j ij same)
  apply ne_of_lt
  rcases ht.1.eq_or_lt with h|h
  · subst t; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr ht.2))
    (mul_lt_mul_of_pos_left b h)

theorem reversal {n : ℕ} (slot : Fin n → ℕ) :
    Planar Fin.rev slot ↔ Function.Injective slot := by
  rw [order]
  have no (i j : Fin n) (a : i < j) : ¬ i.rev < j.rev := by
    change i.val < j.val at a
    change ¬ n - (i.val+1) < n - (j.val+1)
    omega
  constructor
  · intro h i j e
    rcases lt_trichotomy i j with a|a|a
    · exact (no i j a (h i j a e)).elim
    · exact a
    · exact (no j i a (h j i a e.symm)).elim
  exact fun inj i j a e => (a.ne (inj e)).elim

-- Ports on perpendicular rails. Compare arbitrary points of two wires.
def distSq (L a b c d t u : ℝ) :=
  (L*(t-u))^2 + ((1-t)*a-(1-u)*c)^2 + (t*b-u*d)^2

private theorem support (r s a c L : ℝ) (hr : 0 ≤ r)
    (sep : 1 ≤ |a-c|) (bound : |c| ≤ L) :
    r ≤ |r*a-s*c| + L*|r-s| := by
  calc
    r ≤ r*|a-c| := by nlinarith
    _ = |(r*a-s*c) + c*(s-r)| := by rw [show r*a-s*c+c*(s-r) = r*(a-c) by ring,abs_mul,abs_of_nonneg hr]
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_sub_comm s r]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (abs_nonneg _))

theorem clearance (L a b c d t u : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ac : 1 ≤ |a-c|) (bd : 1 ≤ |b-d|) (hc : |c| ≤ L) (hd : |d| ≤ L) :
    1/6 ≤ distSq L a b c d t u := by
  have h := support (1-t) (1-u) a c L (sub_nonneg.mpr ht.2) ac hc
  rw [show 1-t-(1-u) = u-t by ring,abs_sub_comm u t] at h
  have k := support t u b d L ht.1 bd hd
  have sq (x y z : ℝ) (v : 1 ≤ 2*x+y+z) : 1/6 ≤ x^2+y^2+z^2 := by
    nlinarith [sq_nonneg (x-2*y),sq_nonneg (x-2*z),sq_nonneg (y-z),
      mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ 2*x+y+z+1 by linarith)]
  have q := sq (L*|t-u|) |(1-t)*a-(1-u)*c| |t*b-u*d| (by linarith)
  simpa only [distSq,mul_pow,sq_abs] using q

private theorem spaced {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    1 ≤ |(i.val:ℝ)-j.val| := by
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne ne with a|a
  · have v : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]
  have v : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from a)
  linarith [le_abs_self ((i.val:ℝ)-j.val)]

theorem simultaneous {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ne : i ≠ j)
    (t u : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1/6 ≤ distSq n i.val (p i).val j.val (p j).val t u := by
  apply clearance _ _ _ _ _ _ _ ht (spaced ne) (spaced (p.injective.ne ne))
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast j.isLt.le
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (p j).isLt.le

theorem near (n : ℝ) (hn : 2 ≤ n) :
    distSq n (n-1) (n-2) (n-2) (n-1) ((1+1/(3*n))/2) ((1-1/(3*n))/2) =
      1/6 + 1/(3*n) + 1/(2*n^2) := by
  have h : n ≠ 0 := by linarith
  unfold distSq
  field_simp
  ring

theorem sharp (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ t u : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧
      distSq N (N-1) (N-2) (N-2) (N-1) t u < 1/6 + e := by
  obtain ⟨N,b⟩ := exists_nat_gt (max 2 (1/e))
  have hn : 2 ≤ (N:ℝ) := (le_max_left _ _).trans b.le
  have h : 0 < (N:ℝ) := by linarith
  have small : 1/(N:ℝ) < e := (div_lt_iff₀ h).mpr (by
    have v := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt b)
    linarith)
  have a : 0 ≤ 1/(3*(N:ℝ)) := by positivity
  have c : 1/(3*(N:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨N,by exact_mod_cast hn,(1+1/(3*N))/2,(1-1/(3*N))/2,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  rw [near _ hn]
  have v : 1/(2*(N:ℝ)^2) ≤ 1/(2*N) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have x : 1/(3*(N:ℝ))+1/(2*N) ≤ 1/N := by
    field_simp
    norm_num
  linarith

theorem slots (n k : ℕ) :
    (∃ slot : Fin n → ℕ, (∀ i, slot i < k) ∧ Planar Fin.rev slot) ↔ n ≤ k := by
  constructor
  · rintro ⟨slot,bound,ok⟩
    have inj : Function.Injective (fun i => (⟨slot i,bound i⟩ : Fin k)) :=
      fun _ _ e => (reversal slot).mp ok (congrArg Fin.val e)
    simpa using Fintype.card_le_of_injective _ inj
  intro le
  exact ⟨Fin.val,fun i => i.isLt.trans_le le,(reversal _).mpr (fun _ _ h => Fin.ext h)⟩

-- Squared end-to-end lengths, not a physical energy law.
theorem lengthBudget {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ((n:ℝ)^2 + (i.val:ℝ)^2 + ((p i).val:ℝ)^2)) =
      (n:ℝ)^3 + 2 * ∑ i : Fin n, (i.val:ℝ)^2 := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp p (fun i : Fin n => (i.val:ℝ)^2)]
  simp
  ring

-- A second straight section returns the output rail to the original plane.
abbrev Point := ℝ × ℝ × ℝ

def first (L a b t : ℝ) : Point := (L*t,(1-t)*a,t*b)
def last (L b t : ℝ) : Point := (L+L*t,t*b,(1-t)*b)

def wire (L a b : ℝ) (p : Point) :=
  (∃ t ∈ Set.Icc (0:ℝ) 1, p = first L a b t) ∨
  (∃ t ∈ Set.Icc (0:ℝ) 1, p = last L b t)

def gap (x y : Point) := (x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2

theorem endpoints (L a b : ℝ) :
    first L a b 0 = (0,a,0) ∧ first L a b 1 = last L b 0 ∧ last L b 1 = (2*L,b,0) := by
  simp [first,last,two_mul]

private theorem joint (L a b d t u : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : |b| ≤ L) (hd : |d| ≤ L) (sep : 1 ≤ |b-d|) :
    1/6 ≤ gap (first L a b t) (last L d u) := by
  have h : 1 ≤ |t*b-(1-u)*d| + (L+L*u-L*t) := by
    calc
      1 ≤ |b-d| := sep
      _ = |t*b-(1-u)*d + ((1-t)*b-u*d)| := by ring_nf
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        apply add_le_add le_rfl
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg hu.1]
        nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left hd hu.1]
  have sq (x y : ℝ) (v : 1 ≤ |x| + y) : 1/2 ≤ y^2+x^2 := by
    nlinarith [sq_nonneg (|x|-y),sq_abs x,mul_nonneg (sub_nonneg.mpr v)
      (show 0 ≤ |x|+y+1 by linarith)]
  simp only [gap,first,last]
  nlinarith [sq _ _ h,sq_nonneg ((1-t)*a-u*d)]

theorem aligned {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ne : i ≠ j)
    (x y : Point) (hx : wire n i.val (p i).val x) (hy : wire n j.val (p j).val y) :
    1/6 ≤ gap x y := by
  have bound (v : Fin n) : |(v.val:ℝ)| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast v.isLt.le
  have sep := spaced (p.injective.ne ne)
  rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩ <;> rcases hy with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · simpa only [gap,first,distSq,mul_sub] using simultaneous p i j ne t u ht
  · exact joint _ _ _ _ _ _ ht hu (bound _) (bound _) sep
  · have sym (a b : Point) : gap a b = gap b a := by unfold gap; ring
    rw [sym]
    exact joint _ _ _ _ _ _ hu ht (bound _) (bound _) (spaced (p.injective.ne ne.symm))
  · have h (a b c : ℝ) (s : 1 ≤ |b+c|) : 1/6 ≤ a^2+b^2+c^2 := by
      nlinarith [sq_nonneg (b-c),sq_abs (b+c),sq_nonneg a,
        mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ |b+c|+1 by linarith)]
    apply h
    simp only [last]
    convert sep using 2
    ring

end DeepThought.RecordRouting
