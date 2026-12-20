import PhaseHidden

namespace DeepThought.PhaseDrift
open DeepThought.PhaseHidden (possible middle zero saveLabels labelled)
open DeepThought.PhaseThree (Word)
open DeepThought.PhaseOrder (comparator)
noncomputable section

variable {n : ℕ} {r s : ℝ} {α : Type}

abbrev Reports (n : ℕ) := Fin n → ℝ
abbrev Inputs (n : ℕ) := Fin n → Word
def branch (x : ℝ) := decide (0 ≤ x)

def valid (r s : ℝ) (u : Inputs n) (e : ℝ) (y z : Reports n) :=
  |e| ≤ s ∧ ∀ i, possible branch r s (u i) (y i+e) (y i) (z i)

abbrev Extra (n : ℕ) (α : Type) := Inputs n → ℝ → Reports n → Reports n → α

def recovers (r s : ℝ) (E : Extra n α) :=
  ∀ u v e f y z, valid r s u e y z → valid r s v f y z →
    E u e y z = E v f y z → u = v

def active (y : Reports n) (e : ℝ) :=
  Finset.univ.filter (fun i => 0 ≤ y i+e)

def count (n : ℕ) : Extra n (Fin (n+1)) := fun _ e y _ =>
  ⟨(active y e).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (active y e))⟩

theorem nested (y : Reports n) {e f : ℝ} (h : e ≤ f) : active y e ⊆ active y f := by
  intro i hi
  simp [active] at hi ⊢
  linarith

theorem sameBranches (y : Reports n) (e f : ℝ)
    (h : (active y e).card = (active y f).card) :
    ∀ i, branch (y i+e) = branch (y i+f) := by
  have a : active y e = active y f := by
    rcases le_total e f with l|l
    · exact Finset.eq_of_subset_of_card_le (nested y l) h.ge
    · exact (Finset.eq_of_subset_of_card_le (nested y l) h.le).symm
  intro i
  have t : i ∈ active y e ↔ i ∈ active y f := by rw [a]
  simpa [active,branch] using t

theorem sufficient (n : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s) (p : r < 1/2) (q : r+s < 1) :
    recovers r s (count n) := by
  have lab : labelled branch r s := by
    intro e he
    exact (comparator r s hr hs).mpr ⟨p,q⟩ (fun _ => e) (fun _ => he)
  rintro u v e f y z ⟨_,a⟩ ⟨_,b⟩ eq
  exact saveLabels lab n u v (fun i => y i+e) (fun i => y i+f) y z a b
    (funext (sameBranches y e f (congrArg Fin.val eq)))

def cut (k : Fin (n+1)) : Inputs n := fun i => middle (decide (i.val < k.val))

theorem distinct (n : ℕ) : Function.Injective (cut (n:=n)) := by
  intro k l e
  have order (a b : Fin (n+1)) (h : cut a = cut b) : b.val ≤ a.val := by
    by_contra! lt
    let i : Fin n := ⟨a.val,by omega⟩
    have t := congrArg Prod.fst (congrFun h i)
    simp [cut,middle,i,lt] at t
  exact Fin.ext (le_antisymm (order l k e.symm) (order k l e))

theorem common (n : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∃ y : Reports n, ∃ e : Fin (n+1) → ℝ, ∀ k, valid r s (cut k) (e k) y 0 := by
  let d := min r s / (n+1:ℝ)
  have p : 0 < d := div_pos (lt_min hr hs) (by positivity)
  have b (j : ℕ) (hj : j ≤ n) : (j:ℝ)*d ≤ min r s := by
    have l : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show j ≤ n+1 by omega)
    apply (mul_le_mul_of_nonneg_right l p.le).trans
    unfold d
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  refine ⟨fun i => -(((i.val:ℝ)+1)*d),fun k => (k.val:ℝ)*d,?_⟩
  intro k
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact (b k.val (by omega)).trans (min_le_right _ _)
  intro i
  let y := -(((i.val:ℝ)+1)*d)
  have m : branch (y+k.val*d) = decide (i.val < k.val) := by
    unfold branch y
    rw [decide_eq_decide]
    constructor
    · intro h
      by_contra! l
      have w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l : (k.val:ℝ) ≤ i.val) p.le
      linarith
    · intro h
      have w : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right w p.le]
  unfold possible cut
  change |DeepThought.PhaseOrder.gate _ - y| ≤ r ∧ |y+k.val*d-y| ≤ s ∧
    |DeepThought.PhaseOrder.probe (branch (y+k.val*d)) _ - 0| ≤ r
  rw [m,(zero _).1,(zero _).2]
  have w := (b (i.val+1) i.isLt).trans (min_le_left _ _)
  push_cast at w
  have t := (b k.val (by omega)).trans (min_le_right _ _)
  unfold y
  rw [zero_sub,neg_neg,abs_of_nonneg (by positivity),add_sub_cancel_left,
    abs_of_nonneg (by positivity),sub_zero,abs_zero]
  exact ⟨w,t,hr.le⟩

theorem necessary [Fintype α] (hr : 0 < r) (hs : 0 < s) (E : Extra n α)
    (h : recovers r s E) : n+1 ≤ Fintype.card α := by
  obtain ⟨y,e,v⟩ := common n hr hs
  have inj : Function.Injective (fun k => E (cut k) (e k) y 0) := by
    intro k l eq
    exact distinct n (h _ _ _ _ _ _ (v k) (v l) eq)
  simpa using Fintype.card_le_of_injective _ inj

variable {m : ℕ}

abbrev Log (size : Fin m → ℕ) (α : Type) :=
  ((j : Fin m) → Inputs (size j)) → (Fin m → ℝ) →
  ((j : Fin m) → Reports (size j)) → ((j : Fin m) → Reports (size j)) → α

def joint (size : Fin m → ℕ) (r s : ℝ) (E : Log size α) :=
  ∀ u v e f y z,
    (∀ j, valid r s (u j) (e j) (y j) (z j)) →
    (∀ j, valid r s (v j) (f j) (y j) (z j)) →
    E u e y z = E v f y z → u = v

def counts (size : Fin m → ℕ) : Log size ((j : Fin m) → Fin (size j+1)) :=
  fun u e y z j => count (size j) (u j) (e j) (y j) (z j)

theorem together (size : Fin m → ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p : r < 1/2) (q : r+s < 1) : joint size r s (counts size) := by
  intro u v e f y z a b h
  funext j
  exact sufficient _ hr hs p q _ _ _ _ _ _ (a j) (b j) (congrFun h j)

theorem productBound [Fintype α] (size : Fin m → ℕ) (hr : 0 < r) (hs : 0 < s)
    (E : Log size α) (ok : joint size r s E) : (∏ j, (size j+1)) ≤ Fintype.card α := by
  choose y e h using fun j => common (size j) hr hs
  let Key := (j : Fin m) → Fin (size j+1)
  let bank := fun (k : Key) (j : Fin m) => cut (k j)
  let drift := fun (k : Key) (j : Fin m) => e j (k j)
  have inj : Function.Injective (fun k => E (bank k) (drift k) y 0) := by
    intro k l eq
    have a := ok (bank k) (bank l) (drift k) (drift l) y 0
      (fun j => h j (k j)) (fun j => h j (l j)) eq
    funext j
    exact distinct _ (congrFun a j)
  simpa [Key,Fintype.card_pi] using Fintype.card_le_of_injective _ inj

theorem bits (size : Fin m → ℕ) (hr : 0 < r) (hs : 0 < s)
    (p : r < 1/2) (q : r+s < 1) (k : ℕ) :
    (∃ E : Log size (Fin k → Bool), joint size r s E) ↔ (∏ j, (size j+1)) ≤ 2^k := by
  constructor
  · rintro ⟨E,h⟩
    simpa [Fintype.card_fun] using productBound size hr hs E h
  · intro h
    have b : Fintype.card ((j : Fin m) → Fin (size j+1)) ≤ Fintype.card (Fin k → Bool) := by
      simpa [Fintype.card_pi,Fintype.card_fun] using h
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le b
    refine ⟨fun u e y z => enc (counts size u e y z),?_⟩
    intro u v e f y z a c eq
    exact together size hr.le hs.le p q u v e f y z a c (enc.injective eq)

/-- Even with shared offset fixed at zero, independent comparator errors of
any positive size restore a full binary ambiguity at the zero threshold. -/
theorem jitter (hr : 0 ≤ r) (hs : 0 < s) (k : ℕ)
    (E : DeepThought.PhaseHidden.Extra n k)
    (ok : DeepThought.PhaseHidden.recovers branch r s E) : n ≤ k := by
  let bank := fun (u : Fin n → Bool) i => middle (u i)
  let input := fun (u : Fin n → Bool) i => if u i then s else -s
  have fit (u : Fin n → Bool) (i : Fin n) :
      possible branch r s (bank u i) (input u i) 0 0 := by
    have b : branch (input u i) = u i := by
      unfold input branch
      cases u i <;> simp [hs,hs.le]
    have p : |input u i| ≤ s := by
      unfold input
      split <;> simp [abs_of_pos hs]
    unfold possible bank
    rw [b,(zero _).1,(zero _).2]
    simpa using And.intro hr (And.intro p hr)
  have inj : Function.Injective (fun u => E (bank u) (input u) 0 0) := by
    intro u v eq
    have a := ok (bank u) (bank v) (input u) (input v) 0 0 (fit u) (fit v) eq
    funext i
    exact congrArg Prod.fst (congrFun a i)
  have c := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

end
end DeepThought.PhaseDrift
