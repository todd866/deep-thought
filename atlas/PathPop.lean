import Mathlib
namespace DeepThought.PathPop
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {α A B : Type} [Fintype A] [Fintype B]

def Anonymous (X : A → Fin n → α) (Y : B → Fin n → α) :=
  ∀ i, ∃ e : A ≃ B, ∀ a j, j ≠ i → X a j = Y (e a) j

def hits (X : A → Fin n → α) (r : Fin n → α) : ℕ :=
  ∑ a, if X a = r then 1 else 0

def mask (r x : Fin n → α) := univ.filter (fun j => x j ≠ r j)

def countAt (X : A → Fin n → α) (r : Fin n → α) (s : Finset (Fin n)) : ℕ :=
  ∑ a, if mask r (X a) = s then 1 else 0

theorem splitMask (m s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    (if m.erase i = s then 1 else 0 : ℕ) =
    (if m = s then 1 else 0) + (if m = insert i s then 1 else 0) := by
  by_cases k : i ∈ m
  · have eq : m.erase i = s ↔ m = insert i s :=
      ⟨fun h => by rw [← h,insert_erase k],fun h => by rw [h,erase_insert hi]⟩
    simp [eq,show m ≠ s from fun e => hi (e ▸ k)]
  · simp [erase_eq_of_notMem k,show m ≠ insert i s from fun e => k (by rw [e]; simp)]

theorem propagate {X : A → Fin n → α} {Y : B → Fin n → α}
    (same : Anonymous X Y) (r : Fin n → α) (gap : hits X r ≠ hits Y r)
    (s : Finset (Fin n)) : countAt X r s ≠ countAt Y r s := by
  induction s using Finset.induction_on with
  | empty =>
    have emp (x : Fin n → α) : mask r x = ∅ ↔ x = r := by
      simp [mask,Finset.ext_iff,funext_iff]
    simpa only [countAt,emp,hits] using gap
  | @insert i s hi ih =>
    obtain ⟨e,h⟩ := same i
    have eq : countAt X r s + countAt X r (insert i s) =
        countAt Y r s + countAt Y r (insert i s) := by
      unfold countAt
      rw [← sum_add_distrib,← sum_add_distrib]
      apply Fintype.sum_equiv e
      intro a
      rw [← splitMask _ _ _ hi,← splitMask _ _ _ hi]
      have k : (mask r (X a)).erase i = (mask r (Y (e a))).erase i := by
        ext j
        by_cases t : j = i
        · simp [t]
        · simp [mask,t,h a j t]
      rw [k]
    omega

theorem covers {X : A → Fin n → α} {Y : B → Fin n → α}
    (same : Anonymous X Y) (r : Fin n → α) (gap : hits X r ≠ hits Y r) :
    Function.Surjective (Sum.elim (mask r ∘ X) (mask r ∘ Y)) := by
  let m : A ⊕ B → Finset (Fin n) := Sum.elim (mask r ∘ X) (mask r ∘ Y)
  have sur : Function.Surjective m := by
    intro s
    by_contra! h
    apply propagate same r gap s
    have a (i : A) : mask r (X i) ≠ s := h (.inl i)
    have b (i : B) : mask r (Y i) ≠ s := h (.inr i)
    simp [countAt,a,b]
  exact sur

theorem minimum {X : A → Fin (n+1) → α} {Y : B → Fin (n+1) → α}
    (same : Anonymous X Y) (r : Fin (n+1) → α) (gap : hits X r ≠ hits Y r) :
    2^n ≤ Fintype.card A := by
  have h : 2^(n+1) ≤ Fintype.card A + Fintype.card B := by
    simpa using Fintype.card_le_of_surjective _ (covers same r gap)
  obtain ⟨e,_⟩ := same 0
  rw [pow_succ,← Fintype.card_congr e] at h
  omega

theorem saturation {X : A → Fin (n+1) → α} {Y : B → Fin (n+1) → α}
    (same : Anonymous X Y) (r : Fin (n+1) → α) (gap : hits X r ≠ hits Y r)
    (tight : Fintype.card A = 2^n) :
    Function.Bijective (Sum.elim (mask r ∘ X) (mask r ∘ Y)) := by
  obtain ⟨e,_⟩ := same 0
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨covers same r gap,?_⟩
  simp [← Fintype.card_congr e,tight,pow_succ,mul_two]

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Circle := AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def close (b : ZMod 2) (x : Bits n) : Bits (n+1) :=
  Fin.cons (b + ∑ i, x i) x

def phase (b : ZMod 2) (t : ℝ) : Circle := ↑(if b = 0 then t else -t)
def paths (b : ZMod 2) (x : Bits n) (i : Fin (n+1)) := phase (close b x i)

theorem matched : Anonymous (paths (n := n) 0) (paths 1) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨Equiv.refl _,fun x j => ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [paths,close]
  | succ i =>
    let u : Bits n := Pi.single i 1
    have su : ∑ j, u j = 1 := by simp [u,Pi.single_apply]
    refine ⟨Equiv.addRight u,fun x j => ?_⟩
    cases j using Fin.cases with
    | zero =>
      intro _
      simp only [paths,close,Fin.cons_zero,Equiv.coe_addRight,Pi.add_apply,sum_add_distrib,su]
      rw [add_comm (∑ j, x j) 1,← add_assoc,show (1:ZMod 2)+1=0 by decide]
    | succ j =>
      intro h
      have ne : j ≠ i := fun e => h (by rw [e])
      simp [paths,close,u,Pi.single_apply,ne]

theorem different (x y : Bits n) : ∃ i, close 0 x i ≠ close 1 y i := by
  by_contra! h
  have e : x = y := funext fun i => by simpa [close] using h i.succ
  subst y
  have k := h 0
  simp [close] at k

theorem opposite {b c : ZMod 2} (ne : b ≠ c) (s t : ℝ) (e : s+t = 1/2) :
    dist (phase b s) (phase c t) = 1/2 := by
  have z : b = 0 ∨ c = 0 := (show ∀ a d : ZMod 2, a ≠ d → a = 0 ∨ d = 0 by decide) b c ne
  unfold phase
  rw [dist_eq_norm,← AddCircle.coe_sub]
  have eq : |(if b = 0 then s else -s) - (if c = 0 then t else -t)| = 1/2 := by
    rcases z with rfl|rfl
    · simp [Ne.symm ne,e]
    · rw [show (if b = 0 then s else -s) = -s by simp [ne],show (if (0:ZMod 2) = 0 then t else -t) = t by simp,show -s-t = -(1/2:ℝ) by linarith]; norm_num
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [eq]; norm_num),eq]

theorem separated (x y : Bits n) :
    ∃ i, dist (paths 0 x i (1/4)) (paths 1 y i (1/4)) = 1/2 := by
  obtain ⟨i,ne⟩ := different x y
  exact ⟨i,opposite ne _ _ (by norm_num)⟩

theorem size : Fintype.card (Bits n) = 2^n := by simp [Bits,ZMod.card]

theorem robust (x y : Bits n) (z : Fin (n+1) → Circle)
    (h : ∀ i, dist (paths 0 x i (1/4)) (z i) < 1/4) :
    ¬ ∀ i, dist (paths 1 y i (1/4)) (z i) < 1/4 := by
  intro k
  obtain ⟨i,e⟩ := separated x y
  have t := dist_triangle_right (paths 0 x i (1/4)) (paths 1 y i (1/4)) (z i)
  linarith [h i,k i]

theorem gap (x : Bits n) : hits (paths 0) (paths 0 x) ≠
    hits (paths (n := n) 1) (paths 0 x) := by
  have e (y : Bits n) : paths 1 y ≠ paths 0 x := by
    intro h
    obtain ⟨i,t⟩ := separated x y
    rw [h,dist_self] at t
    norm_num at t
  have a : 0 < hits (paths 0) (paths 0 x) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨x,mem_univ _,by simp⟩
  have b : hits (paths (n := n) 1) (paths 0 x) = 0 := by simp [hits,e]
  omega

theorem retime (x y : Bits n) (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (a1 : a 1 = 1) (b1 : b 1 = 1) :
    ∃ i, ∃ t ∈ Set.Icc (0:ℝ) 1, dist (paths 0 x i (a t)) (paths 1 y i (b t)) = 1/2 := by
  obtain ⟨i,h⟩ := different x y
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one (ca.add cb).continuousOn
    (show (1/2:ℝ) ∈ Set.Icc (a 0+b 0) (a 1+b 1) by rw [a0,b0,a1,b1]; constructor <;> norm_num)
  exact ⟨i,t,ht,opposite h _ _ eq⟩


def tag : A ⊕ B → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem cube {X : A → Fin (n+1) → α} {Y : B → Fin (n+1) → α}
    (same : Anonymous X Y) (r : Fin (n+1) → α) (gap : hits X r ≠ hits Y r)
    (tight : Fintype.card A = 2^n) :
    ∃ (u : Finset (Fin (n+1)) ≃ (A ⊕ B)) (alt : Fin (n+1) → α),
      (∀ i, alt i ≠ r i) ∧
      (∀ s i, Sum.elim X Y (u s) i = if i ∈ s then alt i else r i) ∧
      (∀ s, tag (u s) = if Even s.card then tag (u ∅) else !(tag (u ∅))) := by
  let Z := Sum.elim X Y
  have bij : Function.Bijective (fun a => mask r (Z a)) := by
    convert saturation same r gap tight using 1
    funext a; cases a <;> rfl
  let u := (Equiv.ofBijective _ bij).symm
  have key (s : Finset (Fin (n+1))) : mask r (Z (u s)) = s :=
    u.symm_apply_apply s
  have peer (a : A ⊕ B) (i : Fin (n+1)) :
      ∃ b, tag b = !(tag a) ∧ ∀ j, j ≠ i → Z a j = Z b j := by
    obtain ⟨e,h⟩ := same i
    cases a with
    | inl x => exact ⟨.inr (e x),rfl,h x⟩
    | inr y =>
      refine ⟨.inl (e.symm y),rfl,fun j ne => ?_⟩
      simpa [Z] using (h (e.symm y) j ne).symm
  have edge (s : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i ∉ s) :
      tag (u (insert i s)) = !(tag (u s)) ∧
      ∀ j, j ≠ i → Z (u s) j = Z (u (insert i s)) j := by
    obtain ⟨b,hb,t⟩ := peer (u s) i
    have off (j : Fin (n+1)) (ne : j ≠ i) : j ∈ mask r (Z b) ↔ j ∈ s := by
      have q := key s
      exact (show j ∈ mask r (Z b) ↔ j ∈ mask r (Z (u s)) by simp [mask,t j ne]).trans (by rw [q])
    have on : i ∈ mask r (Z b) := by
      by_contra bad
      have eq : b = u s := by
        apply bij.1
        change mask r (Z b) = mask r (Z (u s))
        rw [key]; ext j
        by_cases e : j = i
        · subst j; simp [bad,hi]
        exact off j e
      rw [eq] at hb
      cases h : tag (u s) <;> simp [h] at hb
    have eq : b = u (insert i s) := by
      apply bij.1
      change mask r (Z b) = mask r (Z (u (insert i s)))
      rw [key]; ext j
      by_cases e : j = i
      · subst j; simp [on]
      simpa [e] using off j e
    rw [← eq]
    exact ⟨hb,t⟩
  refine ⟨u,fun i => Z (u {i}) i,?_,?_,?_⟩
  · intro i
    have k : i ∈ mask r (Z (u {i})) := by rw [key]; simp
    simpa [mask] using k
  · intro s j
    change Z (u s) j = _
    by_cases h : j ∈ s
    · simp only [h,ite_true]
      have q (t : Finset (Fin (n+1))) (ht : j ∉ t) :
          Z (u (insert j t)) j = Z (u {j}) j := by
        induction t using Finset.induction_on with
        | empty => rfl
        | @insert i t hi ih =>
          simp only [mem_insert,not_or] at ht
          rw [insert_comm,← (edge (insert j t) i (by simp [Ne.symm ht.1,hi])).2 j ht.1]
          exact ih ht.2
      simpa [insert_erase h] using q (s.erase j) (notMem_erase j s)
    · have k : j ∉ mask r (Z (u s)) := by rw [key]; exact h
      simpa [mask,h] using k
  · intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [(edge s i hi).1,ih,card_insert_of_notMem hi]
      by_cases e : Even s.card <;> simp [Nat.even_add_one,e]

end
end DeepThought.PathPop
