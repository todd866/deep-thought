import HiddenSteps
namespace DeepThought.WindingFlip
open PackedPhase Twist PhaseCommand Rigid HiddenSteps Finset
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def flip (x : Label) : Label :=
  let t := x * -18
  if 1 ≤ t.val ∧ t.val ≤ 17 then (18-t)*8 else x

theorem involution : ∀ x, flip (flip x) = x := by decide +kernel

theorem reversible : Function.Bijective flip :=
  (show Function.Involutive flip from involution).bijective

def signed (x : Label) : ℤ :=
  let j := (x * -18).val
  if j = 0 ∨ j = 17 then -9 else if j < 17 then -8 else 8

theorem increments : ∀ x : Label, |signed x| ≤ 72 ∧
    (signed x : Label) = flip (x+8) - flip x := by decide +kernel

theorem winding : winds flip 6 := by
  refine ⟨signed,increments,?_⟩
  have e : ∑ j ∈ range 145, signed (j:Label) = 145*6 := by decide +kernel
  rw [← Fin.sum_univ_eq_sum_range] at e
  simpa only [Fin.cast_val_eq_self] using e

theorem edges : ∀ x, same flip x 8 := by
  have h : ∀ x, width (flip (x+8) - flip x) = width 8 := by decide +kernel
  intro x
  unfold same
  rw [metric,metric,add_sub_cancel_left,h]

def misses (f : Label → Label) := univ.filter fun x => width (f (x+16) - f x) ≠ width 16

theorem mismatch (f : Label → Label) (x : Label) : x ∈ misses f ↔ ¬ same f x 16 := by
  simp only [misses,mem_filter,mem_univ,true_and,same,metric,add_sub_cancel_left]
  rw [mul_left_inj' (by norm_num : (10:ℝ)/29 ≠ 0),Int.cast_inj]

theorem exceptions : misses flip = {0,128,136,137} := by
  ext x
  simp only [misses,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  revert x
  decide +kernel

theorem four : (misses flip).card = 4 := by rw [exceptions]; decide

def d (f : Label → Label) (x : Label) := f (x+8) - f x

theorem exits (p : Label → Prop) (x y : Label) (u : p x) (v : ¬ p y) :
    ∃ i, p i ∧ ¬ p (i+8) := by
  by_contra! h
  have a := Rigid.walk (fun t => p (x+t)) (by simpa) (fun t ht => by
    rw [← add_assoc]; exact h _ ht) (y-x)
  exact v (by simpa using a)

theorem turns (f : Label → Label) (h : ∀ x, same f x 8) (i : Label)
    (ne : d f i ≠ d f (i+8)) : i ∈ misses f := by
  have w (x : Label) : width (d f x) = 53 :=
    (Seven.recoverEdge (f := f) (x := x) (k := 8) (by
      have hx := h x; unfold same at hx; unfold Seven.test; rw [hx,sub_self,abs_zero]; norm_num)).trans (by decide)
  apply (mismatch f i).mpr
  intro e
  apply ne
  symm
  apply straight _ _ (w _) (w _)
  unfold d
  rw [sub_add_sub_cancel,add_assoc,show (8:Label)+8=16 by decide]
  exact (Seven.recoverEdge (f := f) (x := i) (k := 16) (by
    unfold Seven.test; unfold same at e; rw [e,sub_self,abs_zero]; norm_num)).trans (by decide)

theorem noOpposite (f : Label → Label) (h : ∀ x, same f x 8)
    (inj : Function.Injective f) (small : (misses f).card < 4)
    (x y : Label) : d f x ≠ -d f y := by
  intro eq
  have diff : d f x ≠ d f y := by
    intro he
    have t : d f x = 0 := (show ∀ a : Label, a = -a → a = 0 by decide) _ (eq.trans (congrArg Neg.neg he.symm))
    have q := inj (sub_eq_zero.mp t)
    exact (by decide : (8:Label) ≠ 0) (add_left_cancel (q.trans (add_zero x).symm))
  obtain ⟨a,ha,ua⟩ := exits (fun i => d f i = d f x) x y rfl (Ne.symm diff)
  obtain ⟨b,hb,ub⟩ := exits (fun i => d f i ≠ d f x) y x (Ne.symm diff) (by simp)
  obtain ⟨c,hc,uc⟩ := exits (fun i => d f i = d f y) y x rfl diff
  obtain ⟨e,he,ue⟩ := exits (fun i => d f i ≠ d f y) x y diff (by simp)
  simp only [ne_eq,not_not] at hb ub he ue
  have adj (i : Label) : d f (i+8) + d f i ≠ 0 := by
    unfold d
    rw [sub_add_sub_cancel,sub_ne_zero,add_assoc]
    exact fun v => (by decide : (8:Label)+8 ≠ 0)
      (add_left_cancel ((inj v).trans (add_zero i).symm))
  have ae : a ≠ e := by
    intro r; subst e; apply adj a; rw [ue,ha,eq,add_neg_cancel]
  have bc : b ≠ c := by
    intro r; subst c; apply adj b; rw [ub,hc,eq,neg_add_cancel]
  have sub : ({a,b,c,e} : Finset Label) ⊆ misses f := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply turns f h <;> grind
  have card : ({a,b,c,e} : Finset Label).card = 4 := by
    rw [card_insert_of_notMem (by simp; grind),card_insert_of_notMem (by simp; grind),
      card_insert_of_notMem (by simp; grind),card_singleton]
  exact small.not_ge (card ▸ card_le_card sub)

theorem lower (f : Label → Label) (h : ∀ x, same f x 8)
    (inj : Function.Injective f) (out : f ∉ Set.range op) : 4 ≤ (misses f).card := by
  by_contra! small
  have no := noOpposite f h inj small
  have w (x : Label) := shell (d f x) (by
    have hx := h x
    unfold same at hx
    exact (Seven.recoverEdge (f := f) (x := x) (k := 8) (by
      unfold Seven.test; rw [hx,sub_self,abs_zero]; norm_num)).trans (by decide))
  have constant (x : Label) : d f x = d f 0 := by
    by_contra ne
    have pair (i : Label) : d f i = d f 0 ∨ d f i = d f x := by
      have a := no i x
      have b := no i 0
      have c := no x 0
      have u := w i
      have v := w x
      have t := w 0
      grind
    let A := univ.filter fun i => d f i ≠ d f 0
    have pos : 0 < A.card := card_pos.mpr ⟨x,by simp [A,ne]⟩
    have lt : A.card < 145 := by
      have z : A ⊂ univ := ⟨subset_univ _,fun u => by
        have := u (mem_univ 0); simp [A] at this⟩
      simpa [Label] using card_lt_card z
    have zero : ∑ i, d f i = 0 := by
      unfold d
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (8:Label)) f)
    have r : (A.card:Label) * (d f x - d f 0) = 0 := by
      calc
        _ = ∑ i ∈ A, (d f x - d f 0) := by simp [mul_sub]
        _ = ∑ i, (d f i - d f 0) := by
          unfold A; rw [sum_filter]; apply sum_congr rfl
          intro i _
          rcases pair i with l|l <;> simp [l,ne]
        _ = 0 := by rw [sum_sub_distrib,zero]; simp [Label]
    have nz : (A.card:Label) ≠ 0 := by
      intro eq
      have t := congrArg Fin.val eq
      change A.card % 145 = 0 at t
      rw [Nat.mod_eq_of_lt lt] at t
      omega
    have k : d f x - d f 0 = 1 ∨ d f x - d f 0 = -1 ∨
        d f x - d f 0 = 17 ∨ d f x - d f 0 = -17 := by
      have c := no x 0
      rcases w x with a|a|a|a <;> rcases w 0 with b|b|b|b <;>
        rw [a,b] at ne c ⊢ <;> revert ne c <;> decide
    apply nz
    rcases k with l|l|l|l <;> rw [l] at r
    · simpa using r
    · simpa using r
    · calc
        _ = (A.card:Label) * 17 * -17 := by rw [mul_assoc,show (17:Label)* -17 = 1 by decide,mul_one]
        _ = 0 := by rw [r,zero_mul]
    · calc
        _ = (A.card:Label) * -17 * 17 := by rw [mul_assoc,show (-17:Label)*17 = 1 by decide,mul_one]
        _ = 0 := by rw [r,zero_mul]
  apply out
  obtain ⟨a,ha⟩ : ∃ a : Fin 4, d f 0 = (17:Label)^a.val * 8 := by
    rcases w 0 with q|q|q|q
    · exact ⟨0,q.trans (by decide)⟩
    · exact ⟨3,q.trans (by decide)⟩
    · exact ⟨2,q.trans (by decide)⟩
    · exact ⟨1,q.trans (by decide)⟩
  refine ⟨(a,f 0),Eq.symm (funext (Rigid.walk (fun t => f t = op (a,f 0) t) (by simp [op]) ?_))⟩
  intro t ht
  have e := (constant t).trans ha
  unfold d at e
  rw [sub_eq_iff_eq_add.mp e,ht]
  simp only [op]; ring

theorem outside : flip ∉ Set.range op := by
  intro h
  have e := (Rigid.exactClass flip).mpr h 0 16 (.inr rfl)
  have z := Seven.recoverEdge (f := flip) (x := 0) (k := 16) e
  exact (by decide : width (flip (0+16) - flip 0) ≠ width 16) z

end
end DeepThought.WindingFlip
