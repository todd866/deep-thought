import RecordDivergence
namespace DeepThought.RelayReserve
open Real Finset DeepThought.RecordDivergence
noncomputable section
variable {S : Type} [Fintype S]

private theorem logsum (P Q : S → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (zero : ∀ x, Q x = 0 → P x = 0) :
    term (∑ x, P x) (∑ x, Q x) ≤ KL P Q := by
  classical
  let U := univ.filter (fun x => 0 < Q x)
  let R := fun x => if 0 < Q x then Q x else 1
  have good (x) : 0 < R x := by unfold R; split <;> linarith
  have sumEq (f g : S → ℝ) (same : ∀ x, 0 < Q x → f x = g x)
      (vanish : ∀ x, Q x = 0 → g x = 0) : ∑ x ∈ U, f x = ∑ x, g x := by
    unfold U; rw [sum_filter]
    apply sum_congr rfl; intro x _
    split
    · exact same x (by assumption)
    · exact (vanish x (by linarith [hq x])).symm
  have h := aggregate U P R hp good
  rw [sumEq P P (fun _ _ => rfl) zero,sumEq R Q (fun x hx => ite_eq_left hx) (fun _ a => a),
    sumEq _ (fun x => term (P x) (Q x)) (fun x hx => by simp [R,hx])
      (fun x hx => by simp [term,hx])] at h
  exact h

private theorem chain (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    let m := (a+b)/2
    term a q + term b q = 2 * term m q + term a m + term b m := by
  dsimp only
  by_cases h : a+b = 0
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [a0,b0,term]
  have m : 0 < (a+b)/2 := half_pos ((add_nonneg ha hb).lt_of_ne (Ne.symm h))
  have dec (x : ℝ) : term x q = term x ((a+b)/2) + x * log (((a+b)/2)/q) := by
    by_cases z : x = 0
    · simp [z,term]
    unfold term
    rw [log_div z hq.ne',log_div z m.ne',log_div m.ne' hq.ne']; ring
  rw [dec a,dec b]; unfold term; ring

def after (P : S → ℝ) (T : Bool → Equiv.Perm S) (x : S) :=
  (P ((T false).symm x) + P ((T true).symm x))/2
def right (P : S → ℝ) (T : Bool → Equiv.Perm S) (D : S → Bool) (x : S) :=
  P ((T (D x)).symm x)
def wrong (P : S → ℝ) (T : Bool → Equiv.Perm S) (D : S → Bool) (x : S) :=
  P ((T (!D x)).symm x)
def success (P : S → ℝ) (T : Bool → Equiv.Perm S) (D : S → Bool) :=
  (∑ x, right P T D x)/2

theorem normalized (P : S → ℝ) (T : Bool → Equiv.Perm S) (p : ∑ x, P x = 1) :
    ∑ x, after P T x = 1 := by
  unfold after
  rw [← sum_div,sum_add_distrib,Equiv.sum_comp,Equiv.sum_comp,p]; norm_num

theorem balance (P Q : S → ℝ) (T : Bool → Equiv.Perm S) (D : S → Bool)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (inv : ∀ b x, Q (T b x) = Q x) :
    KL P Q - KL (after P T) Q =
      (KL (right P T D) (after P T) + KL (wrong P T D) (after P T))/2 := by
  have perm (b : Bool) : ∑ x, term (P ((T b).symm x)) (Q x) = KL P Q := by
    have k := Equiv.sum_comp (T b) (fun x => term (P ((T b).symm x)) (Q x))
    simpa [inv,KL] using k.symm
  have row (x : S) :
      term (P ((T false).symm x)) (Q x) + term (P ((T true).symm x)) (Q x) =
      2 * term (after P T x) (Q x) + term (right P T D x) (after P T x) +
        term (wrong P T D x) (after P T x) := by
    have e := chain _ _ _ (hp ((T false).symm x)) (hp ((T true).symm x)) (hq x)
    unfold right wrong after
    cases h : D x <;> simp only [Bool.not_false,Bool.not_true] <;> linarith
  have u := sum_congr (s₁:=univ) rfl (fun x _ => row x)
  simp only [sum_add_distrib,← mul_sum,perm] at u
  unfold KL at *
  linarith

theorem spend (P Q : S → ℝ) (T : Bool → Equiv.Perm S) (D : S → Bool)
    (hp : ∀ x, 0 ≤ P x) (p : ∑ x, P x = 1)
    (hq : ∀ x, 0 < Q x) (inv : ∀ b x, Q (T b x) = Q x) :
    binary (success P T D) 2 ≤ KL P Q - KL (after P T) Q := by
  have hm (x : S) : 0 ≤ after P T x := div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)
  have a (x : S) : 0 ≤ right P T D x := hp _
  have b (x : S) : 0 ≤ wrong P T D x := hp _
  have pair (x : S) : right P T D x + wrong P T D x = 2 * after P T x := by
    unfold right wrong after
    cases D x <;> simp <;> ring
  have y := logsum _ _ a hm (fun x z => by linarith [pair x,a x,b x])
  have z := logsum _ _ b hm (fun x k => by linarith [pair x,a x,b x])
  have tot := sum_congr (s₁:=univ) rfl (fun x _ => pair x)
  rw [sum_add_distrib,← mul_sum,normalized _ _ p] at tot
  have u : ∑ x, right P T D x = 2 * success P T D := by unfold success; ring
  have v : ∑ x, wrong P T D x = 2 * (1-success P T D) := by linarith
  rw [normalized _ _ p,u] at y
  rw [normalized _ _ p,v] at z
  rw [balance P Q T D hp hq inv]
  have two (s : ℝ) : term (2*s) 1 = 2 * term s (1/2) := by
    unfold term; rw [div_one,show s/(1/2) = 2*s by ring]; ring
  rw [two] at y z
  unfold binary
  rw [show ((2:ℝ)-1)/2 = 1/2 by norm_num]
  linarith

theorem ledger (P : ℕ → S → ℝ) (Q : S → ℝ) (T : ℕ → Bool → Equiv.Perm S)
    (D : ℕ → S → Bool) (hp : ∀ i x, 0 ≤ P i x) (p : ∀ i, ∑ x, P i x = 1)
    (hq : ∀ x, 0 < Q x) (inv : ∀ i b x, Q (T i b x) = Q x)
    (update : ∀ i, P (i+1) = after (P i) (T i)) (n : ℕ) :
    (∑ i ∈ range n, binary (success (P i) (T i) (D i)) 2) + KL (P n) Q ≤ KL (P 0) Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,update n]
    linarith [spend (P n) Q (T n) (D n) (hp n) (p n) hq (inv n)]

theorem cycle (P : ℕ → S → ℝ) (Q : S → ℝ) (T : ℕ → Bool → Equiv.Perm S)
    (D : ℕ → S → Bool) (hp : ∀ i x, 0 ≤ P i x) (p : ∀ i, ∑ x, P i x = 1)
    (hq : ∀ x, 0 < Q x) (inv : ∀ i b x, Q (T i b x) = Q x)
    (update : ∀ i, P (i+1) = after (P i) (T i)) (n : ℕ) (back : P n = P 0)
    (j : ℕ) (hj : j < n) : success (P j) (T j) (D j) = 1/2 := by
  have positive (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (ne : x ≠ 1/2) : 0 < binary x 2 := by
    have lower (a : ℝ) (h : 0 ≤ a) (e : a ≠ 1/2) : a - 1/2 < term a (1/2) := by
      rcases h.eq_or_lt with z|z
      · subst a; norm_num [term]
      have l := log_lt_sub_one_of_pos (show 0 < (1/2)/a by positivity)
        (by intro k; apply e; exact ((div_eq_one_iff_eq z.ne').mp k).symm)
      rw [show (1/2)/a = (a/(1/2))⁻¹ by rw [inv_div],log_inv] at l
      have v := mul_lt_mul_of_pos_left l z
      rw [mul_sub,show a*(a/(1/2))⁻¹ = 1/2 by field_simp] at v
      unfold term; linarith
    unfold binary; norm_num
    linarith [lower x lo ne,lower (1-x) (by linarith) (by intro h; apply ne; linarith)]
  have bounds (i : ℕ) : 0 ≤ success (P i) (T i) (D i) ∧ success (P i) (T i) (D i) ≤ 1 := by
    unfold success
    have h (x : S) : right (P i) (T i) (D i) x ≤ 2 * after (P i) (T i) x := by
      unfold right after
      cases D i x <;> linarith [hp i (((T i) true).symm x),hp i (((T i) false).symm x)]
    have e := sum_le_sum (s:=univ) (fun x _ => h x)
    rw [← mul_sum,normalized _ _ (p i)] at e
    exact ⟨div_nonneg (sum_nonneg fun x _ => hp i _) (by norm_num),by linarith⟩
  have h := ledger P Q T D hp p hq inv update n
  rw [back] at h
  by_contra ne
  have u (i : ℕ) : 0 ≤ binary (success (P i) (T i) (D i)) 2 := by
    by_cases a : success (P i) (T i) (D i) = 1/2
    · rw [a]; norm_num [binary,term]
    exact (positive _ (bounds i).1 (bounds i).2 a).le
  have r := single_le_sum (f:=fun i => binary (success (P i) (T i) (D i)) 2)
    (fun i _ => u i) (mem_range.mpr hj)
  linarith [positive _ (bounds j).1 (bounds j).2 ne]

/-- Strict convexity rules out even a hidden distributional difference
between the two command branches of a closed ensemble cycle. -/
def squareMass (P : S → ℝ) := ∑ x, (P x)^2

theorem contraction (P : S → ℝ) (T : Bool → Equiv.Perm S) :
    squareMass P - squareMass (after P T) =
    ∑ x, ((P ((T true).symm x) - P ((T false).symm x))/2)^2 := by
  have e (b : Bool) : ∑ x, (P ((T b).symm x))^2 = squareMass P :=
    Equiv.sum_comp (T b).symm (fun x => (P x)^2)
  have s := sum_congr (s₁:=univ) rfl (fun x _ =>
    show (P ((T true).symm x))^2 + (P ((T false).symm x))^2 =
      2 * (after P T x)^2 + 2*((P ((T true).symm x)-P ((T false).symm x))/2)^2 by
      unfold after; ring)
  simp only [sum_add_distrib,← mul_sum,e] at s
  unfold squareMass at *
  linarith

theorem identical (P : ℕ → S → ℝ) (T : ℕ → Bool → Equiv.Perm S)
    (update : ∀ i, P (i+1) = after (P i) (T i)) (n : ℕ) (back : P n = P 0)
    (i : ℕ) (hi : i < n) (b : Bool) (x : S) :
    P i ((T i b).symm x) = P (i+1) x := by
  have dec : Antitone (fun k => squareMass (P k)) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [update k,← sub_nonneg,contraction]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have start : squareMass (P i) ≤ squareMass (P 0) := dec (Nat.zero_le i)
  have stop : squareMass (P n) ≤ squareMass (P (i+1)) := dec hi
  rw [back] at stop
  have a : squareMass (P (i+1)) ≤ squareMass (P i) := dec (Nat.le_succ i)
  have eq : squareMass (P i) - squareMass (P (i+1)) = 0 := by linarith
  rw [update i,contraction] at eq
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq x (mem_univ x)
  have v := sq_eq_zero_iff.mp z
  rw [update i]; unfold after; cases b <;> linarith

/-- A single initially uniform bit keeps every snapshot uniform while
consecutive snapshots determine every input. -/
theorem relation (old command : Bool) : xor old (xor old command) = command := by
  cases old <;> cases command <;> rfl

theorem freeLoss (P : ℕ → S → ℝ) (Q E : S → ℝ) (T : ℕ → Bool → Equiv.Perm S)
    (D : ℕ → S → Bool) (hp : ∀ i x, 0 ≤ P i x) (p : ∀ i, ∑ x, P i x = 1)
    (hq : ∀ x, 0 < Q x) (q : ∑ x, Q x = 1) (inv : ∀ i b x, Q (T i b x) = Q x)
    (update : ∀ i, P (i+1) = after (P i) (T i)) (n : ℕ)
    (τ c : ℝ) (ht : 0 < τ) (eq : ∀ x, E x + τ * log (Q x) = c) :
    τ * (∑ i ∈ range n, binary (success (P i) (T i) (D i)) 2) ≤
      free (P 0) E τ - free (P n) E τ := by
  have l := mul_le_mul_of_nonneg_left (ledger P Q T D hp p hq inv update n) ht.le
  have z (i : ℕ) := gibbs (P i) Q E τ c (hp i) hq (p i) q eq
  linarith [z 0,z n]
end
end DeepThought.RelayReserve
