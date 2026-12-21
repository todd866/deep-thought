import TransitionErrors
namespace DeepThought.ThermalTape
open DeepThought.TransitionErrors
noncomputable section

theorem partialRun (k n : ℕ) (h : n ≤ k+1) (b : Bool) (x : Tape n) (m : Tape (k+1)) :
    let z := run (buffer k) n b (x,m)
    (∀ i : Fin n, z.1 i = m ⟨k+1-n+i.val,by omega⟩ ∧
      z.2 ⟨i.val,by omega⟩ = (x i ^^ z.1 i)) ∧
    ∀ j : Fin (k+1), n ≤ j.val → z.2 j = m ⟨j.val-n,by omega⟩ := by
  induction n generalizing b with
  | zero => exact ⟨fun i => Fin.elim0 i,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,u⟩ := ih (by omega) (x 0) (Fin.tail x)
    have last := u (Fin.last k) (by simp; omega)
    simp only [run,buffer,shift,Equiv.coe_fn_mk,Fin.cons_zero] at e u last ⊢
    constructor
    · intro i
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.val_zero,Nat.add_zero,last]
        have idx : (⟨k+1-(n+1),by omega⟩ : Fin (k+1)) =
            ⟨(Fin.last k).val-n,by simp⟩ := Fin.ext (by simp)
        rw [idx]
        simp only [show (⟨0,by omega⟩ : Fin (k+1)) = 0 from rfl,Fin.cons_zero]
        generalize m _ = a
        cases a <;> cases b <;> cases x 0 <;> decide
      | succ i =>
        rw [Fin.cons_succ]
        obtain ⟨a,c⟩ := e i
        constructor
        · exact a.trans (congrArg m (Fin.ext (by simp; omega)))
        · have eq : (⟨i.succ.val,by omega⟩ : Fin (k+1)) = (⟨i.val,by omega⟩ : Fin k).succ := rfl
          rw [eq,Fin.cons_succ]
          exact c
    · intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hj
        rw [Fin.cons_succ]
        exact (u j.castSucc (by simp at *; omega)).trans (congrArg m (Fin.ext (by simp)))

theorem fullRun (k : ℕ) (b : Bool) (x m : Tape (k+1)) :
    run (buffer k) (k+1) b (x,m) = (m,fun i => x i ^^ m i) := by
  have p := (partialRun k (k+1) le_rfl b x m).1
  apply Prod.ext
  · funext i
    simpa using (p i).1
  · funext i
    simpa [(p i).1] using (p i).2

def code (k : ℕ) (f : Tape k → Bool) : (Tape k × Bool) ≃ Tape (k+1) where
  toFun z := Fin.snoc z.1 (z.2 ^^ f z.1)
  invFun y := (Fin.init y,y (Fin.last k) ^^ f (Fin.init y))
  left_inv z := by simp
  right_inv y := by simp

def device (k : ℕ) (f : Tape k → Bool) : Reader (Tape k × Bool) where
  step a := ((code k f).trans (shift k a)).trans (code k f).symm
  guess z b := code k f z 0 ^^ b

theorem transport (k n : ℕ) (f : Tape k → Bool) (b : Bool) (x : Tape n) (s : Tape k × Bool) :
    run (device k f) n b (x,s) =
      Prod.map id (code k f).symm (run (buffer k) n b (x,code k f s)) := by
  induction n generalizing b with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih,run]
    simp [device,buffer]

theorem collective (k : ℕ) (f : Tape k → Bool) (b : Bool) (x : Tape (k+1)) (s : Tape k × Bool) :
    let z := run (device k f) (k+1) b (x,s)
    z.1 = code k f s ∧ (code k f).symm z.1 = s ∧
      code k f z.2 = (fun i => x i ^^ code k f s i) := by
  simp [transport,fullRun]

theorem factor (k : ℕ) (f : Tape k → Bool) (b : Bool) (p : Tape k × Bool → ℝ)
    (e : Tape (k+1)) (y : Tape k × Bool) :
    law (device k f) (k+1) b p (e,y) = p ((code k f).symm e) / 2^(k+1) := by
  let T := encode (device k f) (k+1) b
  let u := T.symm (e,y)
  have h : run (device k f) (k+1) b (u.1,u.2) = (e,y) := T.apply_symm_apply _
  have a := (collective k f b u.1 u.2).2.1
  rw [h] at a
  change p u.2 / (Fintype.card (Tape (k+1)) : ℝ) = _
  rw [← a]
  simp [Tape]

def parity {n : ℕ} (x : Tape n) := decide ((∑ i, (x i).toNat) % 2 = 1)

theorem decodeParity (k : ℕ) (x : Tape (k+1)) :
    ((code k parity).symm x).2 = parity x := by
  change (x (Fin.last k) ^^ parity (Fin.init x)) = parity x
  unfold parity
  rw [Fin.sum_univ_castSucc (fun i => (x i).toNat)]
  change (x (Fin.last k) ^^ decide ((∑ i : Fin k, (x i.castSucc).toNat) % 2 = 1)) = _
  generalize (∑ i : Fin k, (x i.castSucc).toNat) = a
  cases x (Fin.last k) <;> apply Bool.eq_iff_iff.mpr <;> simp; omega

theorem flip {n : ℕ} (x : Tape n) (i : Fin n) :
    parity (Function.update x i (!(x i))) = !(parity x) := by
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (x j).toNat) (Finset.mem_univ i)]
  rw [Function.update_self]
  have eq : ∑ j ∈ Finset.univ.erase i, ((Function.update x i (!(x i))) j).toNat =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [eq]
  cases x i <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def initial (k : ℕ) (g : Bool → ℝ) (s : Tape k × Bool) := g s.2 / 2^k

theorem hidden (k : ℕ) (g : Bool → ℝ) (one : g false + g true = 1) (b : Bool)
    (e : Tape (k+1)) (i : Fin (k+1)) (y : Tape k × Bool) :
    law (device k parity) (k+1) b (initial k g) (e,y) +
      law (device k parity) (k+1) b (initial k g) (Function.update e i (!(e i)),y) =
      (1 / 2^k) / 2^(k+1) := by
  rw [factor,factor]
  unfold initial
  rw [decodeParity,decodeParity,flip,← add_div,← add_div]
  cases parity e <;> simp [one,show g true + g false = 1 by linarith]
end
end DeepThought.ThermalTape
