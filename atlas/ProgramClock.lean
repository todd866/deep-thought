import Mathlib
namespace DeepThought.ProgramClock
open scoped Classical
noncomputable section
variable {I X R : Type} (watch : I ↪ X)

def table (p : Equiv.Perm X) : I ↪ X := watch.trans p.symm.toEmbedding

def Predicts (code : Equiv.Perm X → R) :=
  ∀ p q, code p = code q → ∀ i x, (p x = watch i ↔ q x = watch i)

theorem separates (code : Equiv.Perm X → R) :
    Predicts watch code ↔ ∀ p q, code p = code q → table watch p = table watch q := by
  constructor
  · intro h p q e
    ext i
    change p.symm (watch i) = q.symm (watch i)
    apply q.injective
    rw [Equiv.apply_symm_apply]
    exact (h p q e i _).mp (p.apply_symm_apply _)
  · intro h p q e i x
    have t : p.symm (watch i) = q.symm (watch i) :=
      DFunLike.congr_fun (h p q e) i
    rw [← p.eq_symm_apply,← q.eq_symm_apply,t]

theorem attainable [Fintype I] (v : I ↪ X) :
    ∃ p, table watch p = v := by
  let a := Equiv.ofInjective watch watch.injective
  let b := Equiv.ofInjective v v.injective
  let f := a.symm.trans b
  have : Finite (Set.range watch) := Finite.of_equiv I a
  refine ⟨f.extendSubtype.symm,?_⟩
  ext i
  change f.extendSubtype (watch i) = v i
  rw [Equiv.extendSubtype_apply_of_mem f _ (show watch i ∈ Set.range watch from ⟨i,rfl⟩)]
  change (f (a i)).val = v i
  simp [f,b]

theorem lower [Fintype X] [Fintype I] [Fintype R]
    (code : Equiv.Perm X → R) (h : Predicts watch code) :
    (Fintype.card X).descFactorial (Fintype.card I) ≤ Fintype.card R := by
  choose rep hre using attainable watch
  rw [← Fintype.card_embedding_eq (α := I) (β := X)]
  apply Fintype.card_le_of_injective (fun v => code (rep v))
  intro v w eq
  have z := (separates watch code).mp h _ _ eq
  rwa [hre,hre] at z

theorem upper [Fintype X] [Fintype I] :
    Predicts watch (table watch) ∧
    Fintype.card (I ↪ X) = (Fintype.card X).descFactorial (Fintype.card I) :=
  ⟨(separates watch _).mpr (fun _ _ h => h),Fintype.card_embedding_eq⟩

variable {n : ℕ} [NeZero n]
def step (p : Equiv.Perm (ZMod n)) := p.trans (Equiv.addRight (1 : ZMod n))

omit [NeZero n] in
theorem advance (p : Equiv.Perm (ZMod n)) (t : ℕ) (x : ZMod n) :
    (step^[t] p) x = p x + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply']; simp [step,ih,add_assoc]

theorem online (code : Equiv.Perm (ZMod n) → R) (update : R → R)
    (next : ∀ p, code (step p) = update (code p))
    (now : ∀ p q, code p = code q → ∀ x, (p x = 0 ↔ q x = 0)) :
    Function.Injective code := by
  intro p q eq
  have same (t : ℕ) : code (step^[t] p) = code (step^[t] q) := by
    induction t with
    | zero => exact eq
    | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',next,next,ih]
  ext x
  have z := now _ _ (same (-p x).val) x
  rw [advance,advance,ZMod.natCast_zmod_val] at z
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using z.mp (add_neg_cancel _))).symm

def scan {k : ℕ} (h : k ≤ n) : Fin k ↪ ZMod n where
  toFun i := -(i.val : ZMod n)
  inj' := by
    intro i j eq
    have a := congrArg ZMod.val (neg_injective eq)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le h),
      Nat.mod_eq_of_lt (j.isLt.trans_le h)] at a
    exact Fin.ext a

omit [NeZero n] in
theorem scanCorrect {k : ℕ} (h : k ≤ n) (code : Equiv.Perm (ZMod n) → R) :
    Predicts (scan h) code ↔ ∀ p q, code p = code q → ∀ i : Fin k, ∀ x,
      ((step^[i.val] p) x = 0 ↔ (step^[i.val] q) x = 0) := by
  have a (i : Fin k) : scan h i = -(i.val : ZMod n) := rfl
  simp only [Predicts,a,advance,eq_neg_iff_add_eq_zero]

theorem onlineSize [Fintype R] (code : Equiv.Perm (ZMod n) → R) (update : R → R)
    (next : ∀ p, code (step p) = update (code p))
    (now : ∀ p q, code p = code q → ∀ x, (p x = 0 ↔ q x = 0)) :
    n.factorial ≤ Fintype.card R := by
  simpa [Fintype.card_perm,ZMod.card] using
    Fintype.card_le_of_injective code (online code update next now)

def reversibleStep : Equiv.Perm (Equiv.Perm (ZMod n)) where
  toFun := step
  invFun p := p.trans (Equiv.addRight (1 : ZMod n)).symm
  left_inv p := by ext; simp [step]
  right_inv p := by ext; simp [step]

theorem trace (p q : Equiv.Perm (ZMod n)) (x : ZMod n) :
    (∀ t : ℕ, (step^[t] p) x = 0 ↔ (step^[t] q) x = 0) ↔ p x = q x := by
  constructor
  · intro h
    specialize h (-p x).val
    rw [advance,advance,ZMod.natCast_zmod_val] at h
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h.mp (add_neg_cancel _))).symm
  · intro h t
    rw [advance,advance,h]

abbrev Layout (x : ZMod n) := {p : Equiv.Perm (ZMod n) // p x = 0}

def split (x : ZMod n) : Equiv.Perm (ZMod n) ≃ ZMod n × Layout x where
  toFun p := (p x,⟨p.trans (Equiv.addRight (p x)).symm,by simp⟩)
  invFun a := a.2.val.trans (Equiv.addRight a.1)
  left_inv p := by ext; simp
  right_inv := by
    rintro ⟨y,p,h⟩
    apply Prod.ext
    · simp [h]
    · apply Subtype.ext
      ext z
      simp [h]

omit [NeZero n] in
theorem static (x : ZMod n) (p : Equiv.Perm (ZMod n)) :
    split x (step p) = ((split x p).1 + 1,(split x p).2) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    ext z
    simp [split,step]

theorem layouts (x : ZMod n) :
    Fintype.card (Layout x) = (n-1).factorial := by
  have h := Fintype.card_congr (split x)
  rw [Fintype.card_perm,Fintype.card_prod,ZMod.card] at h
  have a := NeZero.pos n
  apply Nat.eq_of_mul_eq_mul_left a
  rw [← h]
  cases n with
  | zero => omega
  | succ m => simp [Nat.factorial_succ]

def program (x : ZMod n) (g : Equiv.Perm (Layout x)) :=
  (split x).trans ((Equiv.prodCongr (Equiv.addRight (1 : ZMod n)) g).trans (split x).symm)

omit [NeZero n] in
theorem run (x : ZMod n) (g : Equiv.Perm (Layout x)) (p : Equiv.Perm (ZMod n)) (t : ℕ) :
    split x ((program x g)^[t] p) = (p x + t,g^[t] (split x p).2) := by
  induction t with
  | zero => simp; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g]
    change split x ((split x).symm _) = _
    rw [Equiv.apply_symm_apply,ih]
    simp [add_assoc]

omit [NeZero n] in
theorem silent (x : ZMod n) (g : Equiv.Perm (Layout x)) (p : Equiv.Perm (ZMod n)) (t : ℕ) :
    ((program x g)^[t] p) x = (step^[t] p) x := by
  rw [advance]
  exact congrArg Prod.fst (run x g p t)
end
end DeepThought.ProgramClock
