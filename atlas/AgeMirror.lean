import MirrorProgram
namespace DeepThought.AgeMirror
open DeepThought.PortTour DeepThought.MirrorProgram
noncomputable section

variable {A X : Type*} {F R : X → X} {out : X → Option A}
  {init : A → X} {N e : ℕ} {D : X → ℕ}

/-- Accuracy applies only to the promised interval after a designated write.
The dial is unchanged by the same reversal that preserves the display. -/
structure Dial (F R : X → X) (init : A → X) (D : X → ℕ) (N e : ℕ) : Prop where
  same : ∀ x, D (R x) = D x
  accuracy : ∀ a i, 0 < i → i ≤ N →
    D (F^[i] (init a)) ≤ i + e ∧ i ≤ D (F^[i] (init a)) + e

theorem overlap (s : Store F init out N) (m : Mirror F R out)
    (d : Dial F R init D N e) (a b : A) (i j : ℕ) (hi : 0 < i) (hj : j ≤ N)
    (eq : R (F^[i] (init a)) = F^[j] (init b)) : 2*N ≤ i+j+2*e := by
  have mov (k : ℕ) (u : k ≤ i) :
      R (F^[i-k] (init a)) = F^[k+j] (init b) := by
    have v := congrArg (F^[k]) eq
    rw [show F^[i] (init a) = F^[k] (F^[i-k] (init a)) by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le u],
      rewind m, ← Function.iterate_add_apply] at v
    exact v
  have big : N < i+j := by
    by_contra! small
    have v := congrArg out (mov i le_rfl)
    rw [m.same, Nat.sub_self, Function.iterate_zero_apply, s.blank,
      s.holds b _ (by omega) small] at v
    contradiction
  by_cases huge : 2*N ≤ i+j
  · omega
  have w := congrArg D (mov (N-j) (by omega))
  rw [d.same, Nat.sub_add_cancel hj] at w
  have l := (d.accuracy a (i-(N-j)) (by omega) (by omega)).1
  have r := (d.accuracy b N (by omega) le_rfl).2
  omega

def extra (N e : ℕ) := N - (2*e+1)
def span (N e : ℕ) := N + extra N e

theorem formula (N e : ℕ) : span N e + 1 = max (N+1) (2*N-2*e) := by
  unfold span extra
  omega

def early (N e : ℕ) (p : A × Fin (extra N e)) : A × Fin (N+1) :=
  (p.1,⟨p.2.val+1,by have h := p.2.isLt; unfold extra at h; omega⟩)

def pack (N e : ℕ) (F R : X → X) (init : A → X) :=
  Sum.elim (slot (N := N) F init) (fun p => R (slot F init (early N e p)))

theorem packing (s : Store F init out N) (m : Mirror F R out)
    (d : Dial F R init D N e) : Function.Injective (pack N e F R init) := by
  let emb := early (A := A) N e
  let back := fun p => R (slot F init (emb p))
  have apart (a b : A) (i : Fin (extra N e)) (j : Fin (N+1))
      (u : back (a,i) = slot F init (b,j)) : False := by
    have h := overlap s m d a b (i.val+1) j.val (by omega) (by omega) u
    have v := i.isLt
    unfold extra at v
    omega
  have inj : Function.Injective (Sum.elim (slot (N := N) F init) back) := by
    rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,j⟩|⟨b,j⟩) h
    · exact congrArg Sum.inl (disjoint s h)
    · exact (apart b a j i h.symm).elim
    · exact (apart a b i j h).elim
    · have u : emb (a,i) = emb (b,j) := disjoint s (m.inv.injective h)
      simp only [emb, early, Prod.mk.injEq, Fin.ext_iff, Nat.add_right_cancel_iff] at u
      exact congrArg Sum.inr (Prod.ext u.1 (Fin.ext u.2))
  exact inj

theorem price [Fintype A] [Fintype X] (s : Store F init out N) (m : Mirror F R out)
    (d : Dial F R init D N e) :
    Fintype.card A * max (N+1) (2*N-2*e) ≤ Fintype.card X := by
  rw [← formula]
  have v := Fintype.card_le_of_injective _ (packing s m d)
  simpa only [pack, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_add,
    span, Nat.add_right_comm N 1] using v

section Tight
variable [Fintype A] [Fintype X] (s : Store F init out N) (m : Mirror F R out)
    (d : Dial F R init D N e) (hn : 0 < N)
    (tight : Fintype.card X = Fintype.card A * (span N e + 1))
include s m d hn tight

omit hn in
theorem full : Function.Surjective (pack N e F R init) := by
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨packing s m d, by
      rw [tight,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin,← Nat.mul_add]
      unfold span
      ring⟩).2

/-- No return deadline was imposed. Optimal size forces the reflected blank. -/
theorem boundary (a : A) : F^[span N e + 1] (init a) = R (init a) := by
  have onto := full s m d tight
  let i := extra N e + 1
  have hi : 0 < i := by unfold i; omega
  have ui : i ≤ N := by unfold i extra; omega
  obtain ⟨(⟨b,j⟩|⟨b,j⟩),h⟩ := onto (R (F^[i] (init a)))
  · change F^[j.val] (init b) = R (F^[i] (init a)) at h
    have l := overlap s m d a b i j.val hi (by omega) h.symm
    have v := congrArg (F^[i]) h
    rw [rewind m, ← Function.iterate_add_apply] at v
    have big : N < i+j.val := by
      by_contra! small
      have w := congrArg out v
      rw [m.same, s.blank, s.holds _ _ (by omega) small] at w
      contradiction
    have eq : j.val = N := by unfold i extra at l big; omega
    have w := congrArg out h
    rw [eq, m.same, s.holds a _ hi ui, s.holds b _ hn le_rfl, Option.some.injEq] at w
    subst b
    rwa [show i+j.val = span N e + 1 by unfold i span; omega] at v
  · have v : early N e (b,j) = (a,⟨i,by omega⟩) := disjoint s (m.inv.injective h)
    have u := congrArg (fun z => z.2.val) v
    change j.val+1 = extra N e+1 at u
    omega

theorem echo (a : A) (i : ℕ) (hi : i ≤ span N e + 1) :
    R (F^[i] (init a)) = F^[span N e + 1-i] (init a) := by
  apply s.rev.iterate i
  rw [rewind m, ← Function.iterate_add_apply, Nat.add_sub_of_le hi,
    boundary s m d hn tight]

theorem palindrome (a : A) (i : ℕ) (hi : i ≤ span N e + 1) :
    D (F^[span N e + 1-i] (init a)) = D (F^[i] (init a)) ∧
    out (F^[span N e + 1-i] (init a)) = out (F^[i] (init a)) := by
  rw [← echo s m d hn tight a i hi, d.same, m.same]
  exact ⟨rfl,rfl⟩

theorem two_blocks (a : A) : F^[2*(span N e + 1)] (init a) = init a := by
  have onto := full s m d tight
  have b : ∃ x, R (init a) = init x := by
    obtain ⟨(⟨b,j⟩|⟨b,j⟩),h⟩ := onto (R (init a))
    · change F^[j.val] (init b) = R (init a) at h
      by_cases z : j.val = 0
      · exact ⟨b,by simpa [z] using h.symm⟩
      have w := congrArg out h
      rw [s.holds b _ (by omega) (by omega), m.same, s.blank] at w
      contradiction
    · have v : F^[j.val+1] (init b) = init a := m.inv.injective h
      have w := congrArg out v
      have hj := j.isLt
      unfold extra at hj
      rw [s.holds b _ (by omega) (by omega), s.blank] at w
      contradiction
  obtain ⟨x,h⟩ := b
  rw [two_mul, Function.iterate_add_apply, boundary s m d hn tight a, h,
    boundary s m d hn tight x, ← h, m.inv]

end Tight

variable {K : ℕ}

def mirror (x : A × Fin (K+1)) : A × Fin (K+1) :=
  if h : x.2.val = 0 then (x.1,0) else (x.1,⟨K+1-x.2.val,by omega⟩)

def dial (e : ℕ) (x : A × Fin (K+1)) :=
  if x.2.val = 0 then 0 else min x.2.val (K+1-x.2.val) + e

theorem symmetry (A : Type*) (K : ℕ) :
    Mirror (advance (N := K) (Equiv.refl A)) mirror pointer := by
  constructor
  · rintro ⟨a,i⟩
    by_cases h : i.val = 0
    · have z : i = 0 := Fin.ext h
      subst i
      simp [mirror]
    · have t : K+1-i.val ≠ 0 := by omega
      simp [mirror,h,t,Fin.ext_iff]
      omega
  · rintro ⟨a,i⟩
    by_cases u : i.val < K
    · have g : advance (Equiv.refl A) (a,i) = (a,⟨i.val+1,by omega⟩) := by simp [advance,u]
      rw [g]
      have r : mirror (a,(⟨i.val+1,by omega⟩ : Fin (K+1))) =
          (a,⟨K+1-(i.val+1),by omega⟩) := by simp [mirror]
      rw [r]
      by_cases h : i.val = 0
      · simp [advance, mirror,h]
      · have t : K+1-(i.val+1) < K := by omega
        simp only [advance, dite_eq_left t, mirror, dite_eq_right h, Prod.mk.injEq, Fin.ext_iff, true_and]
        omega
    · have v : i.val = K := by omega
      by_cases h : K = 0
      · subst K
        simp [advance,mirror]
      · simp [advance,mirror,v,h,show 0 < K by omega]
  · rintro ⟨a,i⟩
    simp only [pointer, mirror]
    split_ifs <;> simp_all; omega

theorem accurate (A : Type*) (N e : ℕ) :
    Dial (advance (N := span N e) (Equiv.refl A)) mirror (fun a => (a,0)) (dial e) N e := by
  constructor
  · rintro ⟨a,i⟩
    simp only [dial, mirror]
    split_ifs <;> simp_all <;> omega
  · intro a i hi h
    have l := formula N e
    rw [stage _ _ _ (show i ≤ span N e by omega)]
    simp only [dial, ite_eq_right hi.ne']
    omega

theorem sharp (A : Type*) [Fintype A] (N e : ℕ) :
    ∃ (F R : A × Fin (span N e+1) → A × Fin (span N e+1)),
      Store F (fun a => (a,0)) pointer N ∧ Mirror F R pointer ∧
      Dial F R (fun a => (a,0)) (dial e) N e ∧
      Fintype.card (A × Fin (span N e+1)) = Fintype.card A * max (N+1) (2*N-2*e) := by
  have s := realize (Equiv.refl A) (span N e)
  refine ⟨_, _, ⟨s.rev,s.distinct,s.blank,?_⟩,symmetry A _,accurate A N e,?_⟩
  · intro a i hi h
    exact s.holds a i hi (by unfold span; omega)
  · rw [Fintype.card_prod, Fintype.card_fin, formula]

end
end DeepThought.AgeMirror
