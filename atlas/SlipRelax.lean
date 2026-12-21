import Mathlib
namespace DeepThought.SlipRelax
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def defect (x y : ℤ) := x^2 + x*y + y^2 - x - y

theorem drag (x y : ℤ) :
    3*(1/3-(x:ℝ))^2 + (1-x-2*(y:ℝ))^2 = 4/3 + 4*(defect x y:ℝ) := by
  unfold defect
  push_cast
  ring

private theorem gap (x : ℤ) : 0 ≤ x*(x-1) := by
  rcases le_or_gt x 0 with l|l
  · exact mul_nonneg_of_nonpos_of_nonpos l (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem nonnegative (x y : ℤ) : 0 ≤ defect x y := by
  unfold defect
  linarith [gap x,gap y,gap (x+y)]

def cost (s : Equiv.Perm I) (z : I → ℤ) : ℤ := ∑ i, defect (z i) (z (s i))
def Legal (s : Equiv.Perm I) (z : I → ℤ) :=
  ∀ i, (z i = 0 ∨ z i = 1) ∧ (z i = 1 → z (s i) = 0)
def field (s : Equiv.Perm I) (z : I → ℤ) (i : I) := 4*z i + z (s.symm i) + z (s i)
def Stable (s : Equiv.Perm I) (z : I → ℤ) :=
  ∀ i, 0 ≤ field s z i ∧ field s z i ≤ 4

def change (z : I → ℤ) (i : I) (d : ℤ) := Function.update z i (z i + d)
def Step (s : Equiv.Perm I) (z y : I → ℤ) :=
  ∃ i, (field s z i < 0 ∧ y = change z i 1) ∨
    (4 < field s z i ∧ y = change z i (-1))

variable {s : Equiv.Perm I} {z y : I → ℤ}

theorem delta (free : ∀ i, s i ≠ i) (z : I → ℤ) (i : I) (d : ℤ) :
    cost s (change z i d) - cost s z = d*(field s z i - 2 + 2*d) := by
  let a := d*(2*z i + z (s i) - 1 + d)
  let b := d*(2*z i + z (s.symm i) - 1 + d)
  have diff (j) : defect (change z i d j) (change z i d (s j)) - defect (z j) (z (s j)) =
      (if j = i then a else 0) + (if j = s.symm i then b else 0) := by
    by_cases h : j = i
    · subst j
      have ne : i ≠ s.symm i := by
        intro e
        exact free i ((congrArg s e).trans (s.apply_symm_apply i))
      simp [change,defect,free i,ne,a]
      ring
    · by_cases k : j = s.symm i
      · subst j
        simp [change,defect,h,b]
        ring
      · have ne : s j ≠ i := fun e => k (s.eq_symm_apply.mpr e)
        simp [change,h,k,ne]
  unfold cost
  rw [← sum_sub_distrib]
  simp only [diff,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  unfold field a b
  ring

theorem decreases (free : ∀ i, s i ≠ i) (h : Step s z y) : cost s y < cost s z := by
  obtain ⟨i,⟨l,rfl⟩|⟨l,rfl⟩⟩ := h
  · linarith [delta free z i 1]
  · linarith [delta free z i (-1)]

omit [DecidableEq I] in
theorem local_global (s : Equiv.Perm I) (z : I → ℤ) : Stable s z ↔ Legal s z := by
  constructor
  · intro h i
    let : Nonempty I := ⟨i⟩
    obtain ⟨l,_,lo⟩ := exists_min_image univ z univ_nonempty
    obtain ⟨r,_,hi⟩ := exists_max_image univ z univ_nonempty
    have L (j) := lo j (mem_univ j)
    have H (j) := hi j (mem_univ j)
    have a := (h l).1
    have b := (h r).2
    unfold field at a b
    have low : 0 ≤ z l := by
      have g := H (s l)
      have k := H (s.symm l)
      have m := L (s r)
      have n := L (s.symm r)
      omega
    have high : z r ≤ 1 := by
      have m := L (s r)
      have n := L (s.symm r)
      omega
    have u := L i
    have v := H i
    have w := L (s.symm i)
    have t := L (s i)
    have c := (h i).2
    unfold field at c
    constructor <;> omega
  · intro h i
    have a := (h i).1
    have b := (h (s i)).1
    have c := (h (s.symm i)).1
    have d := (h i).2
    have e := (h (s.symm i)).2
    rw [s.apply_symm_apply] at e
    unfold field
    omega

omit [DecidableEq I] in
theorem zero (h : Legal s z) : cost s z = 0 := by
  apply sum_eq_zero
  intro i _
  have a := (h i).2
  rcases (h i).1 with u|u
  · rcases (h (s i)).1 with v|v <;> norm_num [defect,u,v]
  · norm_num [defect,u,a u]

omit [DecidableEq I] in
theorem positive (s : Equiv.Perm I) (z : I → ℤ) : 0 ≤ cost s z :=
  sum_nonneg fun _ _ => nonnegative _ _

theorem stuck (s : Equiv.Perm I) (z : I → ℤ) :
    (¬ ∃ y, Step s z y) ↔ Legal s z := by
  rw [← local_global]
  constructor
  · intro h i
    constructor
    · by_contra! l
      exact h ⟨_,i,Or.inl ⟨l,rfl⟩⟩
    · by_contra! l
      exact h ⟨_,i,Or.inr ⟨l,rfl⟩⟩
  · rintro h ⟨y,i,⟨l,_⟩|⟨l,_⟩⟩
    · exact (h i).1.not_gt l
    · exact (h i).2.not_gt l

theorem converges (free : ∀ i, s i ≠ i) (z : I → ℤ) :
    ∃ y, Relation.ReflTransGen (Step s) z y ∧ Legal s y ∧ cost s y = 0 := by
  by_cases h : ∃ y, Step s z y
  · obtain ⟨y,hy⟩ := h
    have d := decreases free hy
    have n := positive s y
    obtain ⟨w,r,l,c⟩ := converges free y
    exact ⟨w,r.head hy,l,c⟩
  · have l := (stuck s z).mp h
    exact ⟨z,.refl,l,zero l⟩
termination_by (cost s z).toNat
decreasing_by omega

theorem bound (free : ∀ i, s i ≠ i) (f : ℕ → I → ℤ) (n : ℕ)
    (steps : ∀ i < n, Step s (f i) (f (i+1))) :
    (n:ℤ) ≤ cost s (f 0) := by
  have drop (k : ℕ) (hk : k ≤ n) : cost s (f k) + k ≤ cost s (f 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d := decreases free (steps k hk)
      have g := ih (by omega)
      omega
  have h := drop n le_rfl
  have g := positive s (f n)
  omega


def Binary (z : I → ℤ) := ∀ i, z i = 0 ∨ z i = 1
def Active (z : I → ℤ) := ∃ i, z i = 1
def Ring (s : Equiv.Perm I) := ∀ i j, ∃ k : ℕ, (s^[k]) i = j

omit [Fintype I] in
theorem survives (bin : Binary z) (step : Step s z y) (free : ∀ i, s i ≠ i) :
    Binary y ∧ Active y := by
  obtain ⟨i,rule⟩ := step
  have a := bin i
  have c := bin (s i)
  have b := bin (s.symm i)
  unfold field at rule
  rcases rule with ⟨l,_⟩|⟨l,rfl⟩
  · omega
  have one : z i = 1 := by omega
  constructor
  · intro j
    by_cases e : j = i
    · simp [change,e,one]
    · simpa [change,e] using bin j
  · have ne : s.symm i ≠ i := fun e => free i ((congrArg s e).symm.trans (s.apply_symm_apply i))
    rcases (show z (s i) = 1 ∨ z (s.symm i) = 1 by omega) with h|h
    · exact ⟨s i,by simp [change,free i,h]⟩
    · exact ⟨s.symm i,by simp [change,ne,h]⟩

omit [Fintype I] [DecidableEq I] in
theorem frontier (ring : Ring s) (bin : Binary z) (live : Active z)
    (diff : z ≠ fun _ => 1) : ∃ i, z i = 0 ∧ z (s.symm i) = 1 := by
  by_contra! no
  obtain ⟨i,h⟩ := live
  apply diff
  funext j
  obtain ⟨k,rfl⟩ := ring i j
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases bin (s ((s^[k]) i)) with e|e
    · exact False.elim (no _ e (by rw [s.symm_apply_apply]; exact ih))
    · exact e

theorem selectable (ring : Ring s) (free : ∀ i, s i ≠ i)
    (z : I → ℤ) (bin : Binary z) (live : Active z) :
    Relation.ReflTransGen (Step s) (fun _ => 1) z := by
  by_cases eq : z = fun _ => 1
  · rw [eq]
  obtain ⟨i,zero,one⟩ := frontier ring bin live eq
  let w := change z i 1
  have new : w i = 1 := by simp [w,change,zero]
  have b : Binary w := by
    intro j
    by_cases e : j = i
    · exact Or.inr (e ▸ new)
    · simpa [w,change,e] using bin j
  have ne : s.symm i ≠ i := fun e => free i ((congrArg s e).symm.trans (s.apply_symm_apply i))
  have prev : w (s.symm i) = 1 := by simp [w,change,ne,one]
  have step : Step s w z := by
    refine ⟨i,Or.inr ⟨?_,?_⟩⟩
    · unfold field
      have := b (s i)
      omega
    · funext j
      by_cases e : j = i
      · simp [e,change,new,zero]
      · simp [w,change,e]
  have sub : (univ.filter fun j => w j = 0) ⊂ (univ.filter fun j => z j = 0) := by
    constructor
    · intro j hj
      have a := (mem_filter.mp hj).2
      have e : j ≠ i := by intro e; rw [e,new] at a; contradiction
      exact mem_filter.mpr ⟨mem_univ _,by simpa [w,change,e] using a⟩
    · intro bad
      have a := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,zero⟩))).2
      omega
  exact (selectable ring free w b ⟨i,new⟩).tail step
termination_by (univ.filter fun j => z j = 0).card
decreasing_by exact card_lt_card sub

theorem outcomes [Nonempty I] (ring : Ring s) (free : ∀ i, s i ≠ i) (z : I → ℤ) :
    (Relation.ReflTransGen (Step s) (fun _ => 1) z ∧ ¬ ∃ y, Step s z y) ↔
    (Legal s z ∧ Active z) := by
  rw [stuck]
  constructor
  · rintro ⟨path,h⟩
    refine ⟨h,?_⟩
    suffices Binary z ∧ Active z from this.2
    clear h
    induction path with
    | refl => exact ⟨fun _ => Or.inr rfl,⟨Classical.arbitrary I,rfl⟩⟩
    | tail _ e ih => exact survives ih.1 e free
  · exact fun h => ⟨selectable ring free _ (fun i => (h.1 i).1) h.2,h.1⟩


def Peak (s : Equiv.Perm I) (r : I → ℕ) (i : I) :=
  r (s.symm i) < r i ∧ r (s i) < r i

open scoped Classical in
noncomputable def sweep (s : Equiv.Perm I) (r : I → ℕ) (t : ℕ) (i : I) : ℤ :=
  if t ≤ r i ∨ Peak s r i then 1 else 0

def visit (s : Equiv.Perm I) (z : I → ℤ) (i : I) : I → ℤ :=
  if 4 < field s z i then change z i (-1) else z

omit [Fintype I] in
theorem sweep_step (r : I → ℕ) (inj : Function.Injective r)
    (i : I) : sweep s r (r i+1) = visit s (sweep s r (r i)) i := by
  have a : sweep s r (r i) (s.symm i) = if r (s.symm i) < r i then 0 else 1 := by
    unfold sweep Peak
    rw [s.apply_symm_apply]
    split_ifs <;> omega
  have b : sweep s r (r i) (s i) = if r (s i) < r i then 0 else 1 := by
    unfold sweep Peak
    rw [s.symm_apply_apply]
    split_ifs <;> omega
  have c : sweep s r (r i) i = 1 := by simp [sweep]
  have high : 4 < field s (sweep s r (r i)) i ↔ ¬ Peak s r i := by
    unfold field Peak
    rw [a,b,c]
    split_ifs <;> omega
  funext j
  by_cases e : j = i
  · subst j
    by_cases h : Peak s r i
    · have no := mt high.mp (not_not.mpr h)
      simp [visit,no,sweep,h]
    · rw [visit,ite_eq_left (high.mpr h),change,Function.update_self,c]
      simp [sweep,h]
  · have ne := inj.ne e
    have g : sweep s r (r i + 1) j = sweep s r (r i) j := by
      have crit : r i + 1 ≤ r j ↔ r i ≤ r j := by omega
      by_cases h : r i ≤ r j
      · simp [sweep,h,crit.mpr h]
      · by_cases pk : Peak s r j
        · simp [sweep,pk]
        · unfold sweep
          rw [ite_eq_right (not_or.mpr ⟨mt crit.mp h,pk⟩),ite_eq_right (not_or.mpr ⟨h,pk⟩)]
    unfold visit
    split <;> simp [change,e,g]

omit [Fintype I] [DecidableEq I] in
theorem sweep_end (r : I → ℕ) (t : ℕ) (hi : ∀ i, r i < t) :
    Legal s (sweep s r t) ∧ ∀ i, sweep s r t i = 1 ↔ Peak s r i := by
  have g (i) : sweep s r t i = 1 ↔ Peak s r i := by simp [sweep,not_le.mpr (hi i)]
  refine ⟨fun i => ⟨by unfold sweep; split <;> simp,?_⟩,g⟩
  intro one
  have l := ((g i).mp one).2
  have ne : ¬ Peak s r (s i) := by
    intro h
    have k := h.1
    rw [s.symm_apply_apply] at k
    omega
  simp [sweep,not_le.mpr (hi _),ne]

end DeepThought.SlipRelax
