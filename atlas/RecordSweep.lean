import Mathlib
namespace DeepThought.RecordSweep
abbrev Line (G : Type) := ℕ → G
variable {G : Type}

def Agree (k : ℕ) (x y : Line G) := ∀ j ≤ k, x j = y j

def Local (F : Line G → Line G) :=
  ∀ k x y, Agree (k+1) x y → Agree k (F x) (F y)

inductive Circuit : ℕ → Equiv.Perm (Line G) → Prop
  | idle : Circuit 0 (Equiv.refl _)
  | step {d F} (E : Equiv.Perm (Line G)) : Circuit d F →
      Local E → Local E.symm → Circuit (d+1) (F.trans E)

theorem cone {d : ℕ} {F : Equiv.Perm (Line G)} (c : Circuit d F) (x y : Line G)
    (a : Agree d x y) : F.symm x 0 = F.symm y 0 := by
  induction c generalizing x y with
  | idle => exact a 0 le_rfl
  | step E _ _ back ih => exact ih _ _ (back _ x y a)

def applyPair (i : ℕ) (g : Equiv.Perm (G × G)) (x : Line G) : Line G := fun j =>
  if j = i then (g (x i,x (i+1))).1 else
  if j = i+1 then (g (x i,x (i+1))).2 else x j

theorem undo (i : ℕ) (g : Equiv.Perm (G × G)) (x : Line G) :
    applyPair i g.symm (applyPair i g x) = x := by
  funext j
  by_cases a : j = i <;> by_cases b : j = i+1 <;> simp [applyPair,a,b]

def gate (i : ℕ) (g : Equiv.Perm (G × G)) : Equiv.Perm (Line G) where
  toFun := applyPair i g
  invFun := applyPair i g.symm
  left_inv := undo i g
  right_inv := undo i g.symm

theorem nearby (i : ℕ) (g : Equiv.Perm (G × G)) : Local (applyPair i g) := by
  intro k x y a j hj
  by_cases b : i ≤ k
  · simp only [applyPair,a i (by omega),a (i+1) (by omega),a j (by omega)]
  simp [applyPair,show j ≠ i by omega,show j ≠ i+1 by omega,a j (by omega)]

variable [CommRing G]
def pass : Equiv.Perm (G × G) where
  toFun p := (p.2,p.2-p.1)
  invFun p := (p.1-p.2,p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def sweep : ℕ → Equiv.Perm (Line G)
  | 0 => Equiv.refl _
  | d+1 => (sweep d).trans (gate d (if d = 0 then Equiv.prodComm _ _ else pass))

theorem depth (d : ℕ) : Circuit d (sweep d : Equiv.Perm (Line G)) := by
  induction d with
  | zero => exact .idle
  | succ d ih => exact .step _ ih (nearby _ _) (nearby _ _)

def code (d : ℕ) (x : Line G) := ∑ j ∈ Finset.range d, (-1:G)^j * x (j+1)

theorem extend (d : ℕ) (x : Line G) :
    code (d+2) (gate (d+1) pass x) = code (d+1) x := by
  unfold code
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have e : ∑ j ∈ Finset.range d, (-1:G)^j * gate (d+1) pass x (j+1) =
      ∑ j ∈ Finset.range d, (-1:G)^j * x (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    change _ * applyPair _ _ _ _ = _
    simp [applyPair,show j ≠ d by omega,show j ≠ d+1 by omega]
  rw [e,pow_succ]
  simp [gate,applyPair,pass]
  ring

theorem writes (d : ℕ) (x : Line G) : code (d+1) (sweep (d+1) x) = x 0 := by
  induction d with
  | zero => simp [code,sweep,gate,applyPair]
  | succ d ih =>
    rw [sweep,Equiv.trans_apply,ite_eq_right (Nat.succ_ne_zero d),extend,ih]

theorem far (d : ℕ) (x : Line G) (a : G) :
    code (d+1) (Function.update x (d+1) a) = code d x + (-1:G)^d * a := by
  unfold code
  rw [Finset.sum_range_succ,Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [Function.update_of_ne (show j+1 ≠ d+1 by omega)]

theorem unrestricted {d t : ℕ} {F : Equiv.Perm (Line G)} (c : Circuit t F)
    (short : t < d+1) (x : Line G) (r : G) :
    ∃ y, y 0 = x 0 ∧ code (d+1) (F y) = r := by
  let z := Function.update (F x) (d+1) ((-1:G)^d * (r - code d (F x)))
  refine ⟨F.symm z,?_,?_⟩
  · have a : Agree t z (F x) := by
      intro j hj
      exact Function.update_of_ne (by omega) _ _
    rw [cone c z (F x) a,Equiv.symm_apply_apply]
  rw [Equiv.apply_symm_apply]
  unfold z
  rw [far,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,add_sub_cancel]

theorem minimum [Nontrivial G] {d t : ℕ} {F : Equiv.Perm (Line G)} (c : Circuit t F)
    (r : G) (ok : ∀ x, x 0 = r → code (d+1) (F x) = r) : d+1 ≤ t := by
  by_contra! short
  obtain ⟨y,h,e⟩ := unrestricted c short (fun _ => r) (r+1)
  have bad : r + 1 = r + 0 := e.symm.trans ((ok y h).trans (add_zero r).symm)
  exact one_ne_zero (add_left_cancel bad)

def lastCode (d : ℕ) (z : Line G) : Equiv.Perm G where
  toFun a := code (d+1) (Function.update z (d+1) a)
  invFun r := (-1:G)^d * (r - code d z)
  left_inv := by
    intro a
    dsimp only
    rw [far,add_sub_cancel_left,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  right_inv := by
    intro r
    dsimp only
    rw [far,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,add_sub_cancel]

theorem noBias [Fintype G] [DecidableEq G] {d t : ℕ} {F : Equiv.Perm (Line G)}
    (c : Circuit t F) (short : t < d+1) (z : Line G) (q : G → ℝ) (r : G) :
    (∑ a : G, if code (d+1) (Function.update z (d+1) a) = r then
      q (F.symm (Function.update z (d+1) a) 0) else 0) = q (F.symm z 0) := by
  have e (a : G) : F.symm (Function.update z (d+1) a) 0 = F.symm z 0 := by
    apply cone c
    intro j hj
    exact Function.update_of_ne (by omega) _ _
  simp_rw [e]
  change (∑ a : G, if lastCode d z a = r then q (F.symm z 0) else 0) = _
  rw [Equiv.sum_comp (lastCode d z) (fun b => if b = r then q (F.symm z 0) else 0)]
  simp

end DeepThought.RecordSweep
