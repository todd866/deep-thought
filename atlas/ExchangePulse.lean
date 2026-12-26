import Mathlib

namespace DeepThought.ExchangePulse
open Function
open scoped Classical
noncomputable section

abbrev Trit := Option Bool
abbrev Layer (S : Type) := S → Trit
variable {V S : Type} (inc : V → S → Prop)

def hole (x : Layer S) (v : V) := ∃ i, inc v i ∧ x i = none
def legal (x y : Layer S) := ∀ v, hole inc x v → ¬hole inc y v
def block (y : Layer S) (i : S) := ∃ v, inc v i ∧ hole inc y v

theorem symmetric (x y : Layer S) (h : legal inc x y) : legal inc y x :=
  fun v b a => h v a b

def digit (off : Prop) (mid old : Trit) : Trit :=
  if off then old.map Bool.not else Equiv.swap none mid old

theorem digit_inv (off : Prop) (mid : Trit) : Involutive (digit off mid) := by
  intro old
  by_cases h : off
  · cases old <;> simp [digit,h]
  · simp [digit,h]

def turn (y x : Layer S) : Layer S := fun i => digit (block inc y i) (y i) (x i)

theorem turn_inv (y : Layer S) : Involutive (turn inc y) := by
  intro x
  funext i
  exact digit_inv _ _ _

theorem advance (x y : Layer S) (h : legal inc x y) : legal inc y (turn inc y x) := by
  intro v b c
  obtain ⟨i,e,z⟩ := c
  have q : block inc y i := ⟨v,e,b⟩
  have n : x i ≠ none := fun d => h v ⟨i,e,d⟩ b
  cases hx : x i with
  | none => exact n hx
  | some t => simp [turn,digit,q,hx] at z

abbrev Pair := {z : Layer S × Layer S // legal inc z.1 z.2}

def flipPair (p : Pair inc) : Pair inc :=
  ⟨(p.val.2,p.val.1), symmetric inc _ _ p.property⟩

def step (p : Pair inc) : Pair inc :=
  ⟨(p.val.2,turn inc p.val.2 p.val.1), advance inc _ _ p.property⟩

theorem reverse_step (p : Pair inc) :
    step inc (flipPair inc (step inc p)) = flipPair inc p := by
  apply Subtype.ext
  exact Prod.ext rfl (turn_inv inc _ _)

def dynamics : Equiv.Perm (Pair inc) where
  toFun := step inc
  invFun p := flipPair inc (step inc (flipPair inc p))
  left_inv p := by exact congrArg (flipPair inc) (reverse_step inc p)
  right_inv p := by rw [reverse_step]; rfl

-- No clock and no extra tape are consulted by this permutation.
theorem uniform [Fintype (Pair inc)] (f : Pair inc → ℝ) :
    ∑ p, f (step inc p) = ∑ p, f p := Equiv.sum_comp (dynamics inc) f

theorem slot_gate (x y : Layer S) (i : S) (h : legal inc x y) :
    turn inc y x i = none ↔ ¬block inc y i ∧ x i = y i := by
  by_cases b : block inc y i
  · obtain ⟨v,e,w⟩ := b
    have n : x i ≠ none := fun d => h v ⟨i,e,d⟩ w
    have q : block inc y i := ⟨v,e,w⟩
    cases hx : x i with
    | none => exact (n hx).elim
    | some a => simp [turn,digit,q,hx]
  · simp only [turn,digit,not_false_eq_true,b,true_and]
    exact (Equiv.swap none (y i)).eq_symm_apply.symm.trans
      (by simp)

-- At equal old and middle data the central slot is blank next
-- exactly when neither endpoint has a blank in its neighbourhood.
theorem nor_gate (x y : Layer S) (i : S) (u v : V) (h : legal inc x y)
    (ends : ∀ w, inc w i ↔ w = u ∨ w = v) (same : x i = y i) :
    turn inc y x i = none ↔ ¬(hole inc y u ∨ hole inc y v) := by
  rw [slot_gate inc x y i h]
  simp [block,ends,same,or_and_right,exists_or]

-- No restriction on the number of vertices, states or updates is
-- needed for the bounded cumulative signal.
def defect (v : V) (x : Layer S) : ℝ := if hole inc x v then 1 else 0
def pulse (v : V) (x y : Layer S) := defect inc v x - defect inc v y

theorem total (v : V) (x : ℕ → Layer S) (n : ℕ) :
    ∑ k ∈ Finset.range n, pulse inc v (x k) (x (k+1)) =
      defect inc v (x 0) - defect inc v (x n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; unfold pulse; ring

theorem bounded (v : V) (x : ℕ → Layer S) (n : ℕ) :
    |∑ k ∈ Finset.range n, pulse inc v (x k) (x (k+1))| ≤ 1 := by
  rw [total]
  unfold defect
  split_ifs <;> norm_num

theorem adjacent (v : V) (x y z : Layer S) (xy : legal inc x y) (yz : legal inc y z) :
    pulse inc v x y * pulse inc v y z =
      -defect inc v y - defect inc v x * defect inc v z := by
  by_cases h : hole inc y v
  · have a : ¬hole inc x v := fun b => xy v b h
    simp [pulse,defect,a,h,yz v h]
  · simp [pulse,defect,h]

theorem power (v : V) (x y : Layer S) (xy : legal inc x y) :
    pulse inc v x y ^ 2 = defect inc v x + defect inc v y := by
  by_cases h : hole inc x v
  · norm_num [pulse,defect,h,xy v h]
  · by_cases k : hole inc y v <;> norm_num [pulse,defect,h,k]

-- Works for every finite reversible evolution preserving legal pairs,
-- including the restriction of any such permutation to one orbit.
variable {Ω : Type} [Fintype Ω] (T : Equiv.Perm Ω) (X : Ω → Layer S) (v : V)
def signal (i : Ω) := pulse inc v (X i) (X (T i))

theorem no_drift : ∑ i, signal inc T X v i = 0 := by
  unfold signal pulse
  rw [Finset.sum_sub_distrib, Equiv.sum_comp T (fun i => defect inc v (X i)),sub_self]

theorem lag_identity (h : ∀ i, legal inc (X i) (X (T i))) :
    2 * (∑ i, signal inc T X v i * signal inc T X v (T i)) +
      (∑ i, signal inc T X v i ^ 2) =
    -2 * ∑ i, defect inc v (X i) * defect inc v (X (T (T i))) := by
  unfold signal
  simp_rw [fun i => adjacent inc v _ _ _ (h i) (h (T i)),fun i => power inc v _ _ (h i)]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_add_distrib,
      Equiv.sum_comp T (fun i => defect inc v (X i))]
  ring

theorem anticorrelation (h : ∀ i, legal inc (X i) (X (T i))) :
    2 * (∑ i, signal inc T X v i * signal inc T X v (T i)) ≤
      -(∑ i, signal inc T X v i ^ 2) := by
  have nz : 0 ≤ ∑ i, defect inc v (X i) * defect inc v (X (T (T i))) := by
    apply Finset.sum_nonneg
    intro i _
    unfold defect
    split_ifs <;> norm_num
  linarith [lag_identity inc T X v h]

-- Unnormalised cross moments under a uniform choice of initial state.
variable (A B : Ω → ℝ)
def moment (i j : ℕ) : ℝ :=
  ∑ w, A (T^[i] w) * B (T^[j] w)

theorem shift (i j : ℕ) : moment T A B (i+1) (j+1) = moment T A B i j := by
  simp only [moment,Function.iterate_succ_apply]
  exact Equiv.sum_comp T (fun w => A (T^[i] w) * B (T^[j] w))

def five (w : Ω) : ℝ := ∑ k ∈ Finset.range 5, A (T^[k] w)

omit [Fintype Ω] in
theorem five_bounded (w : Ω) : |five T (signal inc T X v) w| ≤ 1 := by
  have h := bounded inc v (fun n => X (T^[n] w)) 5
  simpa only [five,signal,Function.iterate_succ_apply'] using h

theorem five_product :
    (∑ w, five T A w * five T B w) =
      5 * moment T A B 0 0 +
      4 * (moment T A B 0 1 + moment T A B 1 0) +
      3 * (moment T A B 0 2 + moment T A B 2 0) +
      2 * (moment T A B 0 3 + moment T A B 3 0) +
      (moment T A B 0 4 + moment T A B 4 0) := by
  have grid : (∑ w, five T A w * five T B w) =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, moment T A B i j := by
    simp only [five,Finset.sum_mul,moment]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [grid]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  rw [shift T A B 3 3,shift T A B 3 2,shift T A B 3 1,shift T A B 3 0,
      shift T A B 2 3,shift T A B 1 3,shift T A B 0 3,
      shift T A B 2 2,shift T A B 2 1,shift T A B 2 0,
      shift T A B 1 2,shift T A B 0 2,shift T A B 1 1,
      shift T A B 1 0,shift T A B 0 1,shift T A B 0 0]
  ring

theorem delayed (ha : ∀ w, |five T A w| ≤ 1) (hb : ∀ w, |five T B w| ≤ 1)
    (aligned : 0.376 * Fintype.card Ω < moment T A B 0 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧
      (moment T A B 0 k + moment T A B k 0) / 2 < -0.044 * Fintype.card Ω := by
  have lim : (∑ w, five T A w * five T B w) ≤ (Fintype.card Ω : ℝ) := by
    calc
      _ ≤ ∑ _w : Ω, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        simpa using mul_le_mul (ha w) (hb w) (abs_nonneg _) zero_le_one
      _ = _ := by simp
  rw [five_product] at lim
  by_contra! h
  linarith [h 1 (by decide) (by decide),h 2 (by decide) (by decide),
            h 3 (by decide) (by decide),h 4 (by decide) (by decide)]

-- Agreement propagates with alternating sign whenever undecided
-- readings are rare. Here u can be any other signal in [-1,1].
theorem local_error (x y z : Layer S) (xy : legal inc x y) (yz : legal inc y z)
    (u : ℝ) (small : |u| ≤ 1) :
    u * pulse inc v x y + u * pulse inc v y z ≤
    (1 - pulse inc v x y ^ 2) + (1 - pulse inc v y z ^ 2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp small
  rw [power inc v x y xy,power inc v y z yz]
  by_cases b : hole inc y v
  · have a : ¬hole inc x v := fun d => xy v d b
    simp [pulse,defect,a,b,yz v b]
  · by_cases a : hole inc x v <;> by_cases c : hole inc z v <;>
      simp [pulse,defect,a,b,c] <;> linarith

theorem next_update (ok : ∀ w, legal inc (X w) (X (T w))) (small : ∀ w, |A w| ≤ 1)
    (rare : ∑ w, (1 - signal inc T X v w ^ 2) ≤ ((8:ℝ)/13)^6 * Fintype.card Ω)
    (aligned : 0.376 * Fintype.card Ω < ∑ w, A w * signal inc T X v w) :
    (∑ w, A w * signal inc T X v (T w)) < -0.267 * Fintype.card Ω := by
  have h : (∑ w, (A w * signal inc T X v w + A w * signal inc T X v (T w))) ≤
      ∑ w, ((1 - signal inc T X v w ^ 2) + (1 - signal inc T X v (T w) ^ 2)) := by
    exact Finset.sum_le_sum fun w _ => local_error inc v _ _ _ (ok w) (ok (T w)) _ (small w)
  have e := Equiv.sum_comp T (fun w => 1 - signal inc T X v w ^ 2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,e] at h
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]

-- Each complete side has two choices per slot. Counting a blank
-- somewhere on the other side gives the active weight for one sign.
def full {m : ℕ} (x : Layer (Fin m)) := ∀ i, x i ≠ none
abbrev Full (m : ℕ) := {x : Layer (Fin m) // full x}
abbrev Gap (m : ℕ) := {x : Layer (Fin m) // ¬full x}

def values (m : ℕ) : Full m ≃ (Fin m → Bool) where
  toFun x i := (x.val i).getD false
  invFun y := ⟨fun i => some (y i), fun _ => by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change some ((x.val i).getD false) = x.val i
    cases h : x.val i with
    | none => exact (x.property i h).elim
    | some _ => rfl
  right_inv _ := rfl

theorem complete_count (m : ℕ) : Fintype.card (Full m) = 2^m := by
  rw [Fintype.card_congr (values m)]
  simp

theorem quiet_count (m : ℕ) : Fintype.card (Full m × Full m) = 4^m := by
  rw [Fintype.card_prod, complete_count,← mul_pow]; norm_num

theorem active_count (m : ℕ) : Fintype.card (Full m × Gap m) = 6^m - 4^m := by
  have h : Fintype.card (Gap m) = 3^m - 2^m := by
    unfold Gap
    rw [Fintype.card_subtype_compl,complete_count]
    simp [Layer,Trit]
  rw [Fintype.card_prod,complete_count,h,Nat.mul_sub,← mul_pow,← mul_pow]; norm_num

-- Finite graph comparison. The association hypothesis is used only
-- for the original FK measure. It can fail after reweighting.
variable {E : Type} [Fintype E] (ends : E → Finset V)

def tilt (D : Finset E) : ℝ := 2 ^ (D.biUnion (fun e => ends e)).card

omit [Fintype E] in
theorem increasing : Monotone (tilt ends) := by
  intro D F sub
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  apply Finset.card_le_card
  intro w hw
  obtain ⟨e,d,h⟩ := Finset.mem_biUnion.mp hw
  exact Finset.mem_biUnion.mpr ⟨e,sub d,h⟩

def avg (μ f : Finset E → ℝ) := ∑ d, μ d * f d

theorem comparison (μ f : Finset E → ℝ) (hf : Monotone f)
    (association : ∀ g h : Finset E → ℝ, Monotone g → Monotone h →
      avg μ g * avg μ h ≤ avg μ (fun d => g d * h d))
    (positive : 0 < avg μ (tilt ends)) :
    avg μ f ≤ avg μ (fun d => f d * tilt ends d) / avg μ (tilt ends) :=
  (le_div_iff₀ positive).mpr (association f _ hf (increasing ends))

end
end DeepThought.ExchangePulse
