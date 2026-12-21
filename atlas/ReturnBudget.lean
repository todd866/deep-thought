import Mathlib
namespace DeepThought.ReturnBudget
open Fintype Finset
variable {S E C : Type} {a : E ↪ S}

structure Clock (a : E ↪ S) where
  step : Equiv.Perm S
  delay : E → ℕ
  positive : ∀ x, 0 < delay x
  hit : ∀ x, ∃ y, step^[delay x] (a x) = a y
  first : ∀ x i, 0 < i → i < delay x → ∀ y, step^[i] (a x) ≠ a y

private theorem align (f : Clock a) {x y : E} {i j : ℕ} (h : i ≤ j)
    (lt : j - i < f.delay y)
    (eq : f.step^[i] (a x) = f.step^[j] (a y)) : i = j ∧ x = y := by
  rw [← Nat.add_sub_of_le h, Function.iterate_add_apply] at eq
  have e := (f.step.injective.iterate i) eq
  have hij : i = j := by
    by_contra ne
    exact f.first y (j-i) (by omega) lt x e.symm
  subst j
  simp at e
  exact ⟨rfl, e⟩

theorem capacity [Fintype S] [Fintype E] (f : Clock a) :
    ∑ x, f.delay x ≤ Fintype.card S := by
  let g : (Σ x, Fin (f.delay x)) → S := fun p => f.step^[p.2.val] (a p.1)
  have inj : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have h : i.val = j.val ∧ x = y := by
      rcases le_total i.val j.val with l|l
      · exact align f l (lt_of_le_of_lt (Nat.sub_le ..) j.isLt) eq
      · obtain ⟨u,v⟩ := align f l (lt_of_le_of_lt (Nat.sub_le ..) i.isLt) (x:=y) (y:=x) eq.symm
        exact ⟨u.symm,v.symm⟩
    obtain ⟨ij,rfl⟩ := h
    rw [Fin.ext ij]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective g inj

theorem return_bijective [Fintype E] (f : Clock a) (r : E → E)
    (hr : ∀ x, f.step^[f.delay x] (a x) = a (r x)) : Function.Bijective r := by
  apply Finite.injective_iff_bijective.mp
  intro x y e
  have eq := (hr x).trans ((congrArg a e).trans (hr y).symm)
  rcases le_total (f.delay x) (f.delay y) with h|h
  · exact (align f h (Nat.sub_lt (f.positive y) (f.positive x)) eq).2
  · exact (align f h (Nat.sub_lt (f.positive x) (f.positive y)) eq.symm).2.symm

private theorem cost (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) :
    s.card * (s.card + 1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let m := s.max' h
    have mem : m ∈ s := s.max'_mem h
    have le : s.card ≤ m := by
      have sub : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨pos i hi, le_max' s i hi⟩
      simpa [Nat.card_Icc] using card_le_card sub
    have prev := ih (s.erase m) (erase_ssubset mem) (fun i hi => pos i (mem_of_mem_erase hi))
    have add := card_erase_add_one mem
    rw [← sum_erase_add _ _ mem]
    nlinarith

variable [Fintype E] [Fintype S] [Fintype C]

omit [Fintype C] in
private theorem image_le (g : C → ℕ) (t : Finset C) :
    ∑ i ∈ t.image g, (i-1) ≤ ∑ c ∈ t, (g c - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    rw [image_insert, sum_insert hc]
    by_cases e : g c ∈ t.image g
    · rw [insert_eq_of_mem e]
      omega
    · rw [sum_insert e]
      exact Nat.add_le_add_left ih _

def choices (f : C → Clock a) (x : E) : ℕ :=
  (univ.image (fun c => (f c).delay x)).card

theorem partial_budget (f : C → Clock a) :
    (∑ x, choices f x * (choices f x - 1)) + 2 * Fintype.card E * Fintype.card C
      ≤ 2 * Fintype.card S * Fintype.card C := by
  have localCost (x : E) : choices f x * (choices f x - 1) + 2 * Fintype.card C ≤
      2 * ∑ c, (f c).delay x := by
    let g := fun c => (f c).delay x
    let s := univ.image g
    have p : ∀ i ∈ s, 0 < i := by
      intro i hi
      obtain ⟨c,_,rfl⟩ := mem_image.mp hi
      exact (f c).positive x
    have le : ∑ i ∈ s, (i-1) ≤ ∑ c, (g c - 1) :=
      image_le g univ
    have h1 : (∑ i ∈ s, (i-1)) + s.card = ∑ i ∈ s, i := by
      have he : s.card = ∑ _i ∈ s, (1 : ℕ) := by simp
      rw [he, ← sum_add_distrib]
      exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (p i hi))
    have h2 : (∑ c, (g c - 1)) + Fintype.card C = ∑ c, g c := by
      have h : Fintype.card C = ∑ _ : C, (1 : ℕ) := by simp
      rw [h, ← sum_add_distrib]
      exact sum_congr rfl (fun c _ => Nat.sub_add_cancel ((f c).positive x))
    change s.card * (s.card - 1) + 2 * Fintype.card C ≤ 2 * ∑ c, g c
    have h := cost s p
    rw [Nat.mul_sub, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have h := sum_le_sum (s:=univ) (fun x _ => localCost x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, sum_comm (s:=univ (α:=E)) (t:=univ (α:=C))] at h
  have b := sum_le_sum (s:=univ) (fun c _ => capacity (f c))
  rw [sum_const, card_univ, smul_eq_mul] at b
  nlinarith

theorem density [Nonempty C] (f : C → Clock a)
    (dist : ∀ x, Function.Injective (fun c => (f c).delay x)) :
    Fintype.card E * (Fintype.card C + 1) ≤ 2 * Fintype.card S := by
  have h := partial_budget f
  have eq (x : E) : choices f x = Fintype.card C := by
    unfold choices
    rw [card_image_of_injective _ (dist x), card_univ]
  simp only [eq, sum_const, card_univ, smul_eq_mul] at h
  have p : 0 < Fintype.card C := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ p
  have e : Fintype.card C + 1 = Fintype.card C - 1 + 2 := by omega
  rw [e]
  nlinarith

theorem duration_only (f : C → Clock a) (read : ℕ → C)
    (correct : ∀ c x, read ((f c).delay x) = c) :
    Fintype.card E * Fintype.card C ≤ Fintype.card S := by
  classical
  by_contra! h
  have short (c : C) : ∃ x, (f c).delay x < Fintype.card C := by
    by_contra! hl
    have H := (sum_le_sum (s:=univ) (fun x _ => hl x)).trans (capacity (f c))
    rw [sum_const, card_univ, smul_eq_mul] at H
    exact (not_le.mpr h) H
  choose x hx using short
  let t := Ico 1 (Fintype.card C)
  have sub : (univ : Finset C) ⊆ t.image read := by
    intro c _
    exact mem_image.mpr ⟨(f c).delay (x c), mem_Ico.mpr ⟨(f c).positive _, hx c⟩, correct c _⟩
  have le := (card_le_card sub).trans card_image_le
  have pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨read 0⟩
  simp only [card_univ, t, Nat.card_Ico] at le
  omega

def anchor : Bool ↪ Option Bool := ⟨some, fun _ _ h => Option.some.inj h⟩

def binary (b : Bool) : Clock anchor where
  step := Equiv.swap (some b) none
  delay x := if x = b then 2 else 1
  positive x := by split <;> decide
  hit x := by
    refine ⟨x, ?_⟩
    cases b <;> cases x <;> decide
  first x i hi h y := by
    have e : x = b := by split at h <;> first | assumption | omega
    subst x
    simp at h
    have : i = 1 := by omega
    subst i
    cases b <;> cases y <;> decide

theorem fixed_record (b x : Bool) :
    (binary b).step^[(binary b).delay x] (anchor x) = anchor x := by
  cases b <;> cases x <;> decide

theorem recover (b x : Bool) :
    (if (binary b).delay x = 2 then x else !x) = b := by
  cases b <;> cases x <;> decide

theorem tight : Fintype.card Bool * (Fintype.card Bool + 1) =
    2 * Fintype.card (Option Bool) := by decide

end DeepThought.ReturnBudget
