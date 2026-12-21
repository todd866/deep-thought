import Mathlib
namespace DeepThought.BlankOrbit
open scoped Classical Fin.CommRing
noncomputable section
variable {A M : Type*}

structure Reader (A M : Type*) where
  blank : M
  guess : M → A
  lap : A → Equiv.Perm M

variable [Fintype M] (r : Reader A M)

def visits (a : A) : Finset M :=
  Finset.univ.filter fun x => ∃ n : ℕ, (r.lap a)^[n] r.blank = x

def good (a : A) := (visits r a).filter fun x => r.guess x = a
def bad (a : A) := (visits r a).filter fun x => r.guess x ≠ a

/-- At most one mistake in k+1 predictions on average for each branch. -/
def Reliable (k : ℕ) := ∀ a, k * (bad r a).card ≤ (good r a).card

theorem returns (a : A) (n : ℕ) : ∃ j ≥ n, (r.lap a)^[j] r.blank = r.blank := by
  refine ⟨orderOf (r.lap a) * n, Nat.le_mul_of_pos_left n (orderOf_pos _), ?_⟩
  rw [Equiv.Perm.iterate_eq_pow, pow_mul, pow_orderOf_eq_one, one_pow]
  rfl

/-- No finite training period fixes the initial ambiguity permanently. -/
theorem relapse (a : A) (wrong : r.guess r.blank ≠ a) (n : ℕ) :
    ∃ j ≥ n, j < n + Fintype.card M ∧ r.guess ((r.lap a)^[j] r.blank) ≠ a := by
  obtain ⟨i,l,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card M + 1) => (r.lap a)^[i.val] r.blank) (by simp)
  have hit (u v : Fin (Fintype.card M + 1)) (lt : u < v)
      (eq : (r.lap a)^[u.val] r.blank = (r.lap a)^[v.val] r.blank) :
      ∃ p, 0 < p ∧ p ≤ Fintype.card M ∧ (r.lap a)^[p] r.blank = r.blank := by
    refine ⟨v.val-u.val, by omega, by omega, ?_⟩
    apply (r.lap a).injective.iterate u.val
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
    exact eq.symm
  obtain ⟨p,hp,lim,period⟩ := (lt_or_gt_of_ne ne).elim
    (fun h => hit i l h e) (fun h => hit l i h e.symm)
  have loop (j : ℕ) : (r.lap a)^[p*j] r.blank = r.blank := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, period, ih]
  have div := Nat.mod_add_div n p
  have small := Nat.mod_lt n hp
  by_cases z : n % p = 0
  · refine ⟨p*(n/p), by omega, by omega, ?_⟩
    rwa [loop]
  · refine ⟨p*(n/p+1), ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · rwa [loop]

theorem price [Fintype A] {k : ℕ} (h : Reliable r k) :
    1 + (Fintype.card A - 1) * k ≤ Fintype.card M := by
  let s := Finset.univ.erase (r.guess r.blank)
  have cost (a : A) (ha : a ∈ s) : k ≤ (good r a).card := by
    have e := (Finset.mem_erase.mp ha).1
    have b : r.blank ∈ bad r a := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩, Ne.symm e⟩
    exact (Nat.le_mul_of_pos_right k (Finset.card_pos.mpr ⟨_,b⟩)).trans (h a)
  have dis : (s : Set A).PairwiseDisjoint (good r) := by
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr fun _ u v =>
      ne ((Finset.mem_filter.mp u).2.symm.trans (Finset.mem_filter.mp v).2)
  have sub : s.biUnion (good r) ⊆ Finset.univ.erase r.blank := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact (Finset.mem_erase.mp ha).1 (Finset.mem_filter.mp hx).2.symm
  have q := Finset.sum_le_sum cost
  rw [Finset.sum_const, smul_eq_mul, ← Finset.card_biUnion dis] at q
  have u := q.trans (Finset.card_le_card sub)
  simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at u
  have := Fintype.card_pos_iff.mpr (show Nonempty M from ⟨r.blank⟩)
  omega

abbrev Cell (a : A) (k : ℕ) := Option ({b : A // b ≠ a} × Fin k)

variable (a : A) (k : ℕ)
def slot (b : {b : A // b ≠ a}) : Fin (k+1) ↪ Cell a k where
  toFun := Fin.cases none (fun i => some (b,i))
  inj' := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def device : Reader A (Cell a k) where
  blank := none
  guess := fun x => match x with
    | none => a
    | some (b,_) => b.val
  lap := fun b => if h : b = a then 1 else
    (finRotate (k+1)).viaEmbedding (slot a k ⟨b,h⟩)

theorem trajectory (b : {b : A // b ≠ a}) (n : ℕ) :
    ((device a k).lap b.val)^[n] none = slot a k b (n : Fin (k+1)) := by
  induction n with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [device, dite_eq_right b.property, Equiv.Perm.viaEmbedding_apply, finRotate_apply,
      Nat.cast_succ]

theorem achieves [Fintype A] : Reliable (device a k) k := by
  intro b
  by_cases e : b = a
  · subst b
    have h : bad (device a k) a = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨v,d⟩ := Finset.mem_filter.mp hx
      obtain ⟨n,rfl⟩ := (Finset.mem_filter.mp v).2
      simp [device] at d
    simp [h]
  let z : {b : A // b ≠ a} := ⟨b,e⟩
  have sub : bad (device a k) b ⊆ {none} := by
    intro x hx
    obtain ⟨v,d⟩ := Finset.mem_filter.mp hx
    obtain ⟨n,rfl⟩ := (Finset.mem_filter.mp v).2
    have path : ((device a k).lap b)^[n] (device a k).blank = slot a k z (n : Fin (k+1)) :=
      trajectory a k z n
    rw [path] at d ⊢
    generalize (n : Fin (k+1)) = i at d ⊢
    cases i using Fin.cases
    · exact Finset.mem_singleton.mpr rfl
    · exact (d rfl).elim
  have many : k ≤ (good (device a k) b).card := by
    have inj : Function.Injective (fun i : Fin k => slot a k z i.succ) :=
      (slot a k z).injective.comp (Fin.succ_injective k)
    have q := Finset.card_le_card_of_injOn (s := Finset.univ) (t := good (device a k) b)
      _ (by
        intro i _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.succ.val, ?_⟩, ?_⟩
        · have t := trajectory a k z i.succ.val
          rw [Fin.cast_val_eq_self] at t
          exact t
        · rfl) inj.injOn
    simpa using q
  exact (Nat.mul_le_mul_left k (Finset.card_le_card sub)).trans (by simpa using many)

theorem size [Fintype A] : Fintype.card (Cell a k) = 1 + (Fintype.card A - 1) * k := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl (fun x => x = a), Fintype.card_subtype_eq, Nat.add_comm]

end
end DeepThought.BlankOrbit
