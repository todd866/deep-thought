import SlipRotor
namespace DeepThought.SlipDelay
open SlipRotor SlipDrive
noncomputable section
variable {n : ℕ} [NeZero n]

def reading (p : Phase n) := contrast (view p)
def spacing (n : ℕ) : ℝ := 1-2*δ n
def blind (d : Phase n) := d.val=0 ∨ d.val=2*n+1

omit [NeZero n] in
theorem shift_val (p d : Phase n) :
    (p+d).val = if p.val+d.val < 4*n+2 then p.val+d.val else p.val+d.val-(4*n+2) := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : 4*n+2 ≤ p.val+d.val),Nat.mod_eq_of_lt (by omega)]

omit [NeZero n] in
theorem ticks (p d : Phase n) : (advance n)^[d.val] p = p+d := by
  have h (t : ℕ) : (advance n)^[t] p = p+(advance n)^[t] 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact add_assoc _ _ _
  rw [h,visits _ d.isLt]

omit [NeZero n] in
theorem fold_eq (p q : Phase n) :
    height p = height q ↔ p.val = q.val ∨ p.val+q.val=4*n+2 := by
  simp only [height,min_def]; split_ifs <;> omega

omit [NeZero n] in
theorem collision {p q d : Phase n} (diff : p ≠ q) (eq : height p = height q) :
    height (p+d) = height (q+d) ↔ blind d := by
  have ne : p.val ≠ q.val := fun e => diff (Fin.ext e)
  rw [fold_eq] at eq ⊢
  rw [shift_val,shift_val]
  unfold blind
  split_ifs <;> omega

omit [NeZero n] in
theorem invisible {p q d : Phase n} (b : blind d) (eq : height p = height q)
    (t : ℕ) : view ((fun x => x+d)^[t] p) = view ((fun x => x+d)^[t] q) := by
  have h (k : ℕ) : height ((fun x => x+d)^[k] p) = height ((fun x => x+d)^[k] q) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (eq_or_ne ((fun x => x+d)^[k] p) ((fun x => x+d)^[k] q)).elim
        (fun e => by rw [e]) (fun ne => (collision ne ih).mpr b)
  exact congrArg (vertex n) (h t)

theorem positive (n : ℕ) [NeZero n] : 0 < spacing n := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  unfold spacing δ; field_simp; linarith

theorem gap {i j : ℕ} (lt : i < j) (hi : j ≤ 2*n+1) :
    spacing n ≤ contrast (vertex n j)-contrast (vertex n i) := by
  let line := fun t : ℕ => spacing n*((t:ℝ)-n-1/2)
  have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have a : contrast (vertex n i) ≤ line i := by
    by_cases x : i=0
    · subst i
      simp [contrast,vertex,SlipGate.center,SlipLift.lift,SlipLift.shift,SlipSwitch.start,line,spacing,δ]
      field_simp; linarith
    exact (interior i (by omega) (by omega)).le
  have b : line j ≤ contrast (vertex n j) := by
    by_cases y : j=2*n+1
    · subst j
      simp [contrast,vertex,SlipGate.center,SlipLift.lift,SlipLift.shift,SlipSwitch.finish,line,spacing,δ]
      field_simp; linarith
    exact (interior j (by omega) (by omega)).ge
  have z : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
  unfold line at a b
  linarith [mul_le_mul_of_nonneg_left z (positive n).le]

def resolves (d : Phase n) (ε : ℝ) :=
  ∀ (p q : Phase n) (x y : ℝ), |reading p-x| ≤ ε → |reading q-x| ≤ ε →
    |reading (p+d)-y| ≤ ε → |reading (q+d)-y| ≤ ε → p=q

theorem below {d : Phase n} {ε : ℝ} (good : ¬blind d)
    (small : 2*ε < spacing n) : resolves d ε := by
  have unique {p q : Phase n} {x : ℝ} (a : |reading p-x| ≤ ε)
      (b : |reading q-x| ≤ ε) : height p = height q := by
    rw [abs_le] at a b
    unfold reading view at a b
    rcases lt_trichotomy (height p) (height q) with l|l|l
    · linarith [gap (n:=n) l (by unfold height; omega)]
    · exact l
    · linarith [gap (n:=n) l (by unfold height; omega)]
  intro p q x y a b c e
  by_contra ne
  exact good ((collision ne (unique a b)).mp (unique c e))

def innerEdge (p : Phase n) :=
  (1 ≤ p.val ∧ p.val ≤ 2*n-1) ∨ (2*n+2 ≤ p.val ∧ p.val ≤ 4*n)

omit [NeZero n] in
theorem pair_exists (hn : 2 ≤ n) (d : Phase n) :
    ∃ p : Phase n, innerEdge p ∧ innerEdge (p+d) := by
  let u : Phase n := ⟨1,by omega⟩
  let v : Phase n := ⟨3,by omega⟩
  by_cases hu : innerEdge (u+d)
  · exact ⟨u,by simp only [innerEdge,u]; omega,hu⟩
  refine ⟨v,by simp only [innerEdge,v]; omega,?_⟩
  simp only [innerEdge,shift_val,u,v] at hu ⊢
  split_ifs at * <;> omega

theorem inner_gap {p : Phase n} (e : innerEdge p) :
    |reading p - reading (advance n p)| = spacing n := by
  have h : 1 ≤ height p ∧ height p ≤ 2*n ∧
      1 ≤ height (advance n p) ∧ height (advance n p) ≤ 2*n := by
    unfold innerEdge at e
    simp only [height,advance_val,min_def]; split_ifs <;> omega
  unfold reading view
  rw [interior _ h.1 h.2.1,interior _ h.2.2.1 h.2.2.2]
  have pos := positive n
  unfold spacing at *
  rcases neighbours p with ⟨a,_⟩|⟨a,_⟩
  · rw [a,Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith)]; ring
  · rw [a,Nat.cast_add,Nat.cast_one,abs_of_nonneg (by linarith)]; ring

theorem threshold (hn : 2 ≤ n) (d : Phase n) {ε : ℝ} (nonneg : 0 ≤ ε) :
    resolves d ε ↔ ¬blind d ∧ 2*ε < spacing n := by
  refine ⟨fun ok => ⟨?_,?_⟩,fun h => below h.1 h.2⟩
  · intro b
    let p : Phase n := ⟨1,by omega⟩
    let q : Phase n := ⟨4*n+1,by omega⟩
    have ne : p ≠ q := by intro eq; have t := congrArg Fin.val eq; simp only [p,q] at t; omega
    have eq : height p = height q := (fold_eq _ _).mpr (Or.inr (by simp only [p,q]; omega))
    have z := (collision ne eq).mpr b
    apply ne
    apply ok p q (reading p) (reading (p+d)) <;>
      simp [reading,view,eq,z,nonneg]
  · by_contra! large
    obtain ⟨p,h,k⟩ := pair_exists hn d
    have mid {u v : ℝ} (e : |u-v| = spacing n) :
        |u-(u+v)/2| ≤ ε ∧ |v-(u+v)/2| ≤ ε := by
      have b := abs_le.mp (e.le.trans large)
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨a,b⟩ := mid (inner_gap h)
    have z : advance n (p+d) = advance n p+d := by
      change p+d+1 = p+1+d
      ac_rfl
    have l := inner_gap k
    rw [z] at l
    obtain ⟨c,e⟩ := mid l
    have ne := congrArg Fin.val (ok p (advance n p) _ _ a b c e)
    rw [advance_val] at ne
    split_ifs at ne <;> omega

theorem forever (hn : 2 ≤ n) {d : Phase n} (b : blind d) :
    ∃ p q : Phase n, (∀ t : ℕ, view ((fun x => x+d)^[t] p) =
      view ((fun x => x+d)^[t] q)) ∧
      SlipSignal.signal (view (advance n p)) ≠ SlipSignal.signal (view (advance n q)) := by
  obtain ⟨p,q,v,h⟩ := hidden_direction hn
  have e : height p = height q := by
    have z := congrArg contrast v
    rcases lt_trichotomy (height p) (height q) with l|l|l
    · exact False.elim ((increasing l (by unfold height; omega)).ne z)
    · exact l
    · exact False.elim ((increasing l (by unfold height; omega)).ne z.symm)
  exact ⟨p,q,invisible b e,h⟩
end
end DeepThought.SlipDelay
