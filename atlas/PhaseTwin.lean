import PhaseAnchor

namespace DeepThought.PhaseTwin
open DeepThought.PhaseCube DeepThought.PhaseLimit
noncomputable section
open Classical
variable {q l : ℕ} {d δ : ℝ}

abbrev Label (q l : ℕ) := Corner q ⊕ Fin l

def twin (b : Fin l ↪ Corner q) (d a : ℝ) : Field (Label q l) q :=
  Sum.elim (fun u j => if u j then a else -a)
    (fun v j => 5*d + (if b v j then a else -a))

theorem sides (b : Fin l ↪ Corner q) (hq : 0 < q) (hd : 0 < d)
    {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ d)
    (p : Mask (twin b d a) d) (u : Corner q) (v : Fin l) :
    ¬ (p.val (.inl u) = true ∧ p.val (.inr v) = true) := by
  obtain ⟨c,w⟩ := p.property
  rintro ⟨lft,rgt⟩
  let j : Fin q := ⟨0,hq⟩
  have x := (w _ lft j).1
  have y := (w _ rgt j).2
  simp only [twin,Sum.elim_inl,Sum.elim_inr] at x y
  split_ifs at x y <;> linarith

theorem unique (b : Fin l ↪ Corner q) (hq : 0 < q) (hd : 0 < d)
    (p : Mask (twin b d d) d) (i j : Label q l)
    (hi : p.val i = true) (hj : p.val j = true) : i = j := by
  obtain ⟨c,w⟩ := p.property
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      congr 1
      funext t
      have x := w _ hi t
      have y := w _ hj t
      cases e : u t <;> cases f : v t <;> simp [twin,e,f] at x y ⊢ <;> linarith
    | inr v => exact (sides b hq hd hd.le le_rfl p u v ⟨hi,hj⟩).elim
  | inr u =>
    cases j with
    | inl v => exact (sides b hq hd hd.le le_rfl p v u ⟨hj,hi⟩).elim
    | inr v =>
      congr 1
      apply b.injective
      funext t
      have x := w _ hi t
      have y := w _ hj t
      cases e : b u t <;> cases f : b v t <;> simp [twin,e,f] at x y ⊢ <;> linarith

theorem initial (b : Fin l ↪ Corner q) (hq : 0 < q) (hd : 0 < d) :
    Nat.card (Mask (twin b d d) d) = 2^q + l + 1 := by
  have s : Function.Surjective (one (twin b d d) hd) := by
    intro p
    by_cases e : ∃ i, p.val i = true
    · obtain ⟨i,hi⟩ := e
      refine ⟨some i,Subtype.ext ?_⟩
      funext j
      rw [Bool.eq_iff_iff]
      simp only [one,decide_eq_true_eq]
      exact ⟨fun eq => eq.symm ▸ hi,fun hj => unique b hq hd p j i hj hi⟩
    · push Not at e
      refine ⟨none,Subtype.ext ?_⟩
      funext i
      simp [one,e i]
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨singleton _ hd,s⟩)]
  simp [Label,Corner]

def read (x : (Corner q → Bool) ⊕ (Fin l → Bool)) : Label q l → Bool :=
  match x with
  | .inl u => Sum.elim u (fun _ => false)
  | .inr v => Sum.elim (fun _ => false) v

theorem cover (b : Fin l ↪ Corner q) (hq : 0 < q) (lo : 0 < δ) (hi : δ ≤ d)
    (p : Mask (twin b d (d-δ)) d) : ∃ x, read x = p.val := by
  by_cases h : ∃ u, p.val (.inl u) = true
  · obtain ⟨u,hu⟩ := h
    refine ⟨.inl (fun v => p.val (.inl v)),?_⟩
    funext j
    cases j with
    | inl => rfl
    | inr v =>
      have e : p.val (.inr v) ≠ true := fun hv =>
        sides b hq (lo.trans_le hi) (sub_nonneg.mpr hi) (by linarith) p u v ⟨hu,hv⟩
      simp [read,e]
  · push Not at h
    refine ⟨.inr (fun v => p.val (.inr v)),?_⟩
    funext j
    cases j <;> simp [read,h]

theorem upper (b : Fin l ↪ Corner q) (hq : 0 < q) (lo : 0 < δ) (hi : δ ≤ d) :
    Nat.card (Mask (twin b d (d-δ)) d) ≤ 2^(2^q) + 2^l := by
  choose enc h using cover b hq lo hi
  have inj : Function.Injective enc := by
    intro p u e
    apply Subtype.ext
    rw [← h p,← h u,e]
  rw [Nat.card_eq_fintype_card]
  simpa [Corner] using Fintype.card_le_of_injective _ inj

theorem lower (b : Fin l ↪ Corner q) (hl : 0 < l) (lo : 0 < δ) (hi : δ ≤ d) :
    2^(2^q) < Nat.card (Mask (twin b d (d-δ)) d) := by
  let v : Fin l := ⟨0,hl⟩
  have h (u : Corner q → Bool) : fits (twin b d (d-δ)) d (read (l:=l) (.inl u)) := by
    refine ⟨fun _ => 0,?_⟩
    rintro (i|j) ht t
    · simp only [twin,Sum.elim_inl]
      split <;> constructor <;> linarith
    · simp [read] at ht
  let enc : Option (Corner q → Bool) → Mask (twin b d (d-δ)) d
    | none => one _ (lo.trans_le hi) (some (.inr v))
    | some u => ⟨_,h u⟩
  have inj : Function.Injective enc := by
    rintro (_|u) (_|w) e
    · rfl
    · have := congrFun (congrArg Subtype.val e) (.inr v)
      simp [enc,one,read] at this
    · have := congrFun (congrArg Subtype.val e) (.inr v)
      simp [enc,one,read] at this
    · have eq : u = w := by
        funext i
        exact congrFun (congrArg Subtype.val e) (.inl i)
      rw [eq]
  rw [Nat.card_eq_fintype_card]
  apply Nat.lt_of_succ_le
  simpa [Corner] using Fintype.card_le_of_injective _ inj

theorem shift (b : Fin l ↪ Corner q) (lo : 0 < δ) (i : Label q l) (j : Fin q) :
    |twin b d (d-δ) i j - twin b d d i j| = δ := by
  cases i <;> simp only [twin,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> ring_nf <;> simp [abs_of_pos lo]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem nine (lo : 0 < δ) (hi : δ ≤ d) :
    ∃ y z : Field (Label 9 511) 9, (∀ i j, |z i j-y i j| = δ) ∧
      (∀ k, stores y d k ↔ 10 ≤ k) ∧ (∀ k, stores z d k ↔ 513 ≤ k) := by
  have c : Fintype.card (Fin 511) ≤ Fintype.card (Corner 9) := by simp [Corner]
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le c
  refine ⟨twin b d d,twin b d (d-δ),shift b lo,?_,?_⟩
  · intro k
    rw [capacity,initial b (by decide) (lo.trans_le hi),show (2:ℕ)^9+511+1 = 2^10 by decide]
    exact pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)
  · intro k
    rw [capacity]
    constructor
    · intro a
      have u := (lower b (by decide) lo hi).trans_le a
      have v := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp u
      exact v
    · intro a
      apply le_trans (upper b (by decide) lo hi)
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) a)
      norm_num

end
end DeepThought.PhaseTwin
