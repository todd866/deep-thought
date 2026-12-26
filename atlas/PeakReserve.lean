import PeakStarts
import RecordDivergence
namespace DeepThought.PeakReserve
open DeepThought.PeakMemory DeepThought.PeakStarts DeepThought.RecordDivergence
open Real Finset
noncomputable section
variable {S : Type} {N : ℕ}
section
variable [DecidableEq S] [Fintype S]

-- Every supported start must answer every admissible input.
theorem reserve (U D : Equiv.Perm S) (p : S → Bool) (P : S → ℝ)
    (hp : ∀ x, 0 ≤ P x) (norm : ∑ x, P x = 1)
    (ready : ∀ x, P x ≠ 0 → Exact U D x p N) :
    log (Nat.fib (N+2)) ≤ KL P (fun _ => 1 / (Fintype.card S : ℝ)) := by
  classical
  let B := univ.filter fun x => P x ≠ 0
  have r : ∀ x ∈ (↑B : Set S), Exact U D x p N := by
    intro x hx
    exact ready x (mem_filter.mp hx).2
  have size := packing r U.injective D.injective
  rw [Set.ncard_coe_finset] at size
  have total : ∑ x ∈ B, P x = 1 := by
    rw [← norm]
    exact sum_subset (subset_univ _) (by intro x hx h; by_contra a; exact h (mem_filter.mpr ⟨hx,a⟩))
  have ne : B.Nonempty := by
    by_contra! h
    simp [h] at total
  have npos : 0 < Fintype.card S := lt_of_lt_of_le (card_pos.mpr ne) (card_le_univ _)
  let Q := fun _ : S => 1 / (Fintype.card S : ℝ)
  have q : ∀ x, 0 < Q x := by intro; unfold Q; positivity
  have fpos : 0 < Nat.fib (N+2) := Nat.fib_pos.mpr (by omega)
  have small : (∑ x ∈ B, Q x) * (Nat.fib (N+2) : ℝ) ≤ 1 := by
    simp only [Q,sum_const,nsmul_eq_mul,mul_one_div]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast size
  have eq : (∑ x ∈ B, term (P x) (Q x)) = KL P Q := by
    apply sum_subset (subset_univ _)
    intro x hx h
    have z : P x = 0 := by by_contra a; exact h (mem_filter.mpr ⟨hx,a⟩)
    simp [z,term]
  have z := aggregate B P Q hp q
  rw [total,eq,term,one_mul] at z
  have qpos := sum_pos (s:=B) (fun i _ => q i) ne
  exact (log_le_log (by positivity) ((le_div_iff₀ qpos).mpr (by rwa [mul_comm]))).trans z

theorem free_reserve (U D : Equiv.Perm S) (p : S → Bool) (P : S → ℝ)
    (hp : ∀ x, 0 ≤ P x) (norm : ∑ x, P x = 1)
    (ready : ∀ x, P x ≠ 0 → Exact U D x p N)
    (τ : ℝ) (ht : 0 < τ) [Nonempty S] :
    τ * log (Nat.fib (N+2)) ≤ free P (fun _ => 0) τ -
      free (fun _ : S => 1 / (Fintype.card S : ℝ)) (fun _ => 0) τ := by
  let Q := fun _ : S => 1 / (Fintype.card S : ℝ)
  have pos : ∀ x, 0 < Q x := by intro; unfold Q; positivity
  have q1 : ∑ x, Q x = 1 := by
    simp only [Q,sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    exact div_self (by positivity)
  rw [gibbs P Q (fun _ => 0) τ (0+τ*log (1 / (Fintype.card S : ℝ))) hp pos norm q1 (fun _ => rfl)]
  exact mul_le_mul_of_nonneg_left (reserve U D p P hp norm ready) ht.le

end
variable {G : Type} [AddCommGroup G]

def encode (e : S ≃ G) : G × S ≃ G × G where
  toFun t := (t.1,t.1 + e t.2)
  invFun t := (t.1,e.symm (t.2 - t.1))
  left_inv := by intro t; simp
  right_inv := by intro t; simp

def lift (e : S ≃ G) (U : Equiv.Perm S) : Equiv.Perm (G × G) :=
  (encode e).symm.trans (((Equiv.refl G).prodCongr U).trans (encode e))

theorem masked_step (e : S ≃ G) (U : Equiv.Perm S) (r : G) (s : S) :
    lift e U (encode e (r,s)) = encode e (r,U s) := by simp [lift]

theorem masked_run (e : S ≃ G) (U D : Equiv.Perm S) (r : G) (s : S) (cs : List Bool) :
    run (lift e U) (lift e D) (encode e (r,s)) cs =
      encode e (r,run U D s cs) := by
  induction cs with
  | nil => rfl
  | cons b cs ih => cases b <;> simp [run,ih,masked_step]

variable [Fintype G] [DecidableEq G]

def share (e : S ≃ G) (s : S) (x : G × G) : ℝ :=
  if x.2 = x.1 + e s then 1 / (Fintype.card G : ℝ) else 0

theorem rows (e : S ≃ G) (s : S) (x : G) :
    ∑ y : G, share e s (x,y) = 1 / (Fintype.card G : ℝ) := by simp [share]

theorem cols (e : S ≃ G) (s : S) (y : G) :
    ∑ x : G, share e s (x,y) = 1 / (Fintype.card G : ℝ) := by
  simp [share,← sub_eq_iff_eq_add]

theorem normal (e : S ≃ G) (s : S) : ∑ x, share e s x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rows,sum_const,card_univ,nsmul_eq_mul,mul_one_div]
  exact div_self (by positivity)

theorem price (e : S ≃ G) (s : S) :
    KL (share e s) (fun _ => 1 / (Fintype.card (G × G) : ℝ)) = log (Fintype.card G) := by
  have m : 0 < (Fintype.card G : ℝ) := by positivity
  have rule (x : G × G) : term (share e s x) (1 / (Fintype.card (G × G) : ℝ)) =
      share e s x * log (Fintype.card G) := by
    unfold term share
    split
    · rw [Fintype.card_prod,Nat.cast_mul]
      congr 2
      field_simp
    · simp
  unfold KL
  simp_rw [rule]
  rw [← sum_mul,normal,one_mul]

def decode (e : S ≃ G) (x : G × G) := ((encode e).symm x).2

theorem masked_ready [DecidableEq S] (e : S ≃ G) (U D : Equiv.Perm S) (s : S) (p : S → Bool)
    (h : Exact U D s p N) (x : G × G) (hx : share e s x ≠ 0) :
    Exact (lift e U) (lift e D) x (p ∘ decode e) N := by
  have init : decode e x = s := by
    have t : x.2 = x.1 + e s := by by_contra a; simp [share,a] at hx
    simp [decode,encode,t]
  have step (f : Equiv.Perm S) (v : G × G) :
      decode e (lift e f v) = f (decode e v) := by simp [decode,lift]
  have proj (n : ℕ) :
      (∀ y ∈ (reach (lift e U) (lift e D) x n).1, decode e y ∈ (reach U D s n).1) ∧
      (∀ y ∈ (reach (lift e U) (lift e D) x n).2, decode e y ∈ (reach U D s n).2) := by
    induction n with
    | zero => simp [reach,init]
    | succ n ih =>
      constructor
      · intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        rw [step]
        exact mem_image_of_mem U (mem_union.mpr ((mem_union.mp hv).imp (ih.1 v) (ih.2 v)))
      · intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        rw [step]
        exact mem_image_of_mem D (ih.1 v hv)
  intro n hn
  exact ⟨fun y hy => (h n hn).1 _ ((proj n).1 y hy),
    fun y hy => (h n hn).2 _ ((proj n).2 y hy)⟩

-- With a uniform choice of the underlying state the joint distribution is uniform.
theorem uniform_mix [Fintype S] (e : S ≃ G) (x : G × G) :
    (∑ s, share e s x) / (Fintype.card S : ℝ) =
      1 / (Fintype.card (G × G) : ℝ) := by
  classical
  have alone (s : S) : x.2 = x.1 + e s ↔ e.symm (x.2 - x.1) = s := by
    rw [Equiv.symm_apply_eq,sub_eq_iff_eq_add,add_comm (e s)]
  simp only [share,alone,Finset.sum_ite_eq,mem_univ,ite_true,Fintype.card_prod,
    Nat.cast_mul,Fintype.card_congr e]
  field_simp

omit [DecidableEq G] in
theorem mixture_cost [Fintype S] (e : S ≃ G) (P : S → ℝ) :
    KL (fun x => P (decode e x) / (Fintype.card G : ℝ))
      (fun _ => 1 / (Fintype.card (G × G) : ℝ)) =
      KL P (fun _ => 1 / (Fintype.card S : ℝ)) := by
  have pos : 0 < (Fintype.card G : ℝ) := by positivity
  unfold KL
  rw [← Equiv.sum_comp (encode e),Fintype.sum_prod_type]
  simp only [decode,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_congr e,Nat.cast_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold term
  rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']
  congr 2
  field_simp

end
end DeepThought.PeakReserve
