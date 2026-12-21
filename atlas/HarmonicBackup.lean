import HarmonicOrder
namespace DeepThought.HarmonicBackup
open HarmonicGrid PhaseLockGrid HarmonicOrder Finset
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype J]

def Hit (x : C) := 1 / (2:ℝ) ≤ ‖x‖

theorem half_turn (x : C) (hx : Hit x) : x ≠ 0 ∧ (2:ℕ) • x = 0 := by
  let f (i : Bool) (_ : Unit) : C := if i then x else 0
  have p : Packed 2 f := by
    intro i j ne
    refine ⟨(), ?_⟩
    unfold Hit at hx
    cases i <;> cases j <;> simp_all [f]
  obtain ⟨_,h,g⟩ := exact_pair (by decide) (by simp) p true false (by decide)
  simpa [f] using And.intro h g

theorem odd_copy {m : ℕ} (hm : Odd m) {x : C} (hx : Hit x) : Hit (m • x) := by
  obtain ⟨k,rfl⟩ := hm
  rw [add_smul,one_smul,mul_comm,mul_smul,(half_turn x hx).2,smul_zero,zero_add]
  exact hx

private theorem exclusive {a b : ℕ} {x : C}
    (h : Hit ((2^a:ℕ) • x)) (g : Hit ((2^b:ℕ) • x)) : ¬ a < b := by
  intro lt
  apply (half_turn _ g).1
  obtain ⟨k,hk⟩ := pow_dvd_pow (2:ℕ) (show a+1 ≤ b from lt)
  rw [hk,pow_succ,mul_comm _ k,mul_smul,mul_comm,mul_smul,(half_turn _ h).2,smul_zero]

def surviving (s : ℕ) (l : J → ℕ) :=
  (univ.image l).filter fun a => s < (univ.filter fun j => l j = a).card

def Robust (s : ℕ) (h : J → ℕ) (x : I → C) :=
  ∀ i k, i ≠ k → s < (univ.filter fun j => Hit (h j • (x i - x k))).card

theorem upper [Fintype I] (s : ℕ) (l m : J → ℕ) (o : ∀ j, Odd (m j))
    (x : I → C) (p : Robust s (fun j => 2^l j * m j) x) :
    Fintype.card I ≤ 2^(surviving s l).card := by
  let M := ∏ j, m j
  obtain ⟨b,small,_⟩ := bins (q:=2) (by decide) 0 0
  let code (i : I) (a : ↥(surviving s l)) := b ((2^a.val:ℕ) • (M • x i))
  have inj : Function.Injective code := by
    intro i k eq
    by_contra ne
    let S := univ.filter fun j => Hit ((2^l j * m j) • (x i - x k))
    have n : s < S.card := p i k ne
    have liftHit (j) (hj : j ∈ S) : Hit ((2^l j:ℕ) • (M • (x i - x k))) := by
      have odd : Odd (∏ t ∈ univ.erase j, m t) :=
        prod_induction m Odd (fun _ _ => Odd.mul) (by decide) (fun t _ => o t)
      have e : 2^l j * M = (∏ t ∈ univ.erase j, m t) * (2^l j * m j) := by
        unfold M
        rw [← prod_erase_mul univ m (mem_univ j)]
        ring
      rw [← mul_smul,e,mul_smul]
      exact odd_copy odd (mem_filter.mp hj).2
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt n)
    have sub : S ⊆ univ.filter fun t => l t = l j := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _, le_antisymm
        (le_of_not_gt (exclusive (liftHit j hj) (liftHit t ht)))
        (le_of_not_gt (exclusive (liftHit t ht) (liftHit j hj)))⟩
    have mem : l j ∈ surviving s l := mem_filter.mpr
      ⟨mem_image_of_mem l (mem_univ j),n.trans_le (card_le_card sub)⟩
    have close := small _ _ (show b ((2^l j:ℕ) • (M • x i)) =
      b ((2^l j:ℕ) • (M • x k)) from congrFun eq ⟨l j,mem⟩)
    rw [← smul_sub,← smul_sub] at close
    exact (not_lt_of_ge (liftHit j hj)) (by simpa using close)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

private theorem above {a b : ℕ} (lt : a < b) : Above 2 (2^a) (2^b) := by
  unfold Above
  rw [Nat.gcd_eq_left (pow_dvd_pow 2 lt.le)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from lt)
  rw [hk,add_assoc,pow_add,Nat.mul_div_cancel_left _ (by positivity),pow_add,pow_one]
  exact dvd_mul_right _ _

theorem attain (s : ℕ) (l m : J → ℕ) (o : ∀ j, Odd (m j)) :
    ∃ x : (↥(surviving s l) → Fin 2) → C, Robust s (fun j => 2^l j * m j) x := by
  obtain ⟨x,hx⟩ := sufficient (q:=2) (by decide)
    (fun a : ↥(surviving s l) => 2^a.val) (by intro; positivity) (by
      intro i j ne
      exact (lt_or_gt_of_ne (Subtype.val_injective.ne ne)).imp above above)
  refine ⟨x, ?_⟩
  intro i k ne
  obtain ⟨a,ha⟩ := hx i k ne
  have hit : Hit ((2^a.val:ℕ) • (x i - x k)) := by simpa [Hit] using ha
  apply lt_of_lt_of_le (mem_filter.mp a.property).2
  apply card_le_card
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  dsimp only
  rw [(mem_filter.mp hj).2,mul_comm,mul_smul]
  exact odd_copy (o j) hit

theorem budget (s : ℕ) (l : J → ℕ) :
    (surviving s l).card * (s+1) ≤ Fintype.card J := by
  let f (a : ℕ) := univ.filter fun j => l j = a
  have dis : (↑(surviving s l) : Set ℕ).PairwiseDisjoint f := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro j u v
    exact ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  calc
    _ = ∑ _a ∈ surviving s l, (s+1) := by simp
    _ ≤ ∑ a ∈ surviving s l, (f a).card :=
      sum_le_sum fun _ ha => (mem_filter.mp ha).2
    _ = ((surviving s l).biUnion f).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_univ _

theorem universal [Fintype I] (s : ℕ) (h : J → ℕ) (pos : ∀ j, 0 < h j)
    (x : I → C) (p : Robust s h x) :
    Fintype.card I ≤ 2^(Fintype.card J / (s+1)) := by
  choose l m o eq using fun j => Nat.exists_eq_two_pow_mul_odd (pos j).ne'
  have e : h = fun j => 2^l j * m j := funext eq
  rw [e] at p
  exact (upper s l m o x p).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_div_iff_mul_le (by omega)).mpr (budget s l)))

end
end DeepThought.HarmonicBackup
