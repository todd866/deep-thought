import ClockBudget

namespace DeepThought.ClockWords
open Complex Filter Topology DeepThought.SparseEar
open DeepThought.ClockPrecision (Phases)
open DeepThought.FiniteBits DeepThought.EnergyTail DeepThought.ClockOrbit DeepThought.ClockBudget
noncomputable section

def digit (w : ℕ → Bool) (j : ℕ) : Bool := if j % 16 = 3 then w (j/16) else false

def origin (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | j+1 => origin w j + if digit w j then 4^j else 0

def bank (w : ℕ → Bool) : Phases ℕ :=
  fun j => ⟨tone (origin w (j+1)) j,by rw [tone,norm_exp_ofReal_mul_I]⟩

theorem budget (w : ℕ → Bool) (N : ℕ) : |origin w N| ≤ 4^N := by
  induction N with
  | zero => norm_num [origin]
  | succ n ih =>
    rw [origin,pow_succ]
    have h := abs_le.mp ih
    split <;> apply abs_le.mpr <;> constructor <;> linarith [show 0 < (4:ℝ)^n by positivity]

theorem addTone (s t : ℝ) (j : ℕ) : tone (s+t) j = tone s j * tone t j := by
  rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]; rfl

theorem prefixAt (w : ℕ → Bool) (n j : ℕ) (h : j < n) :
    tone (origin w n) j = (bank w j).val := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [origin]
    split
    · rw [addTone,silent k j hk,mul_one,ih]
    · rw [add_zero,ih]

theorem compatible (w : ℕ → Bool) : coherent (bank w) :=
  (finiteCriterion _).mp (fun n => ⟨origin w (n+1),fun j hj => prefixAt w _ j (by omega)⟩)

theorem quiet (w : ℕ → Bool) (N M : ℕ) (le : N ≤ M)
    (h : ∀ j, N ≤ j → j < M → digit w j = false) : origin w M = origin w N := by
  induction M, le using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [origin,h k hk (by omega),ih (fun j a b => h j a (by omega))]
    simp

theorem clearWindow (w : ℕ → Bool) (N : ℕ)
    (h : ∀ j, N ≤ j → j < N+14 → digit w j = false) : passes (bank w) N := by
  refine ⟨origin w N,budget w N,fun t _ => ?_⟩
  have e (j : ℕ) (hj : j ≤ N+13) : tone (origin w N) j = (bank w j).val := by
    rw [← quiet w N (N+14) (by omega) h]
    exact prefixAt w _ j (by omega)
  apply (prefixTrace _ _ _ e t).trans
  unfold amp
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

theorem label (w : ℕ → Bool) (k : ℕ) :
    (bank w (16*k+3)).val =
      tone (origin w (16*k)) (16*k+3) * (if w k then -1 else 1) := by
  have a : origin w (16*k+3) = origin w (16*k) := by
    apply quiet _ _ _ (by omega)
    intro j l r
    simp [digit,show j%16 ≠ 3 by omega]
  have b : digit w (16*k+3) = w k := by
    rw [digit,ite_eq_left (by omega),show (16*k+3)/16 = k by omega]
  change tone (origin w (16*k+3+1)) _ = _
  rw [origin,a,b]
  split
  · rw [addTone,SparseEar.flip]
  · rw [add_zero,mul_one]

theorem nearOne (w : ℕ → Bool) (k : ℕ) :
    ‖tone (origin w (16*k)) (16*k+3) - 1‖ ≤ 1/16 := by
  apply (chord _).trans
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < (4:ℝ)^(16*k+3))]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [pow_add]
  linarith [budget w (16*k),mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (abs_nonneg (origin w (16*k)))]

theorem read (w : ℕ → Bool) (k : ℕ) : passes (bank w) (16*k) ↔ w k = false := by
  constructor
  · intro h
    have a := slowMode _ _ h
    rw [label] at a
    cases e : w k with
    | false => rfl
    | true =>
      rw [e,ite_eq_left rfl,mul_neg_one] at a
      have u := (abs_re_le_norm _).trans a
      have v := (abs_re_le_norm _).trans (nearOne w k)
      simp only [sub_re,neg_re,one_re] at u v
      linarith [(abs_le.mp u).1,(abs_le.mp v).1]
  · intro h
    apply clearWindow
    intro j l r
    unfold digit
    split
    · rw [show j/16 = k by omega,h]
    · rfl

def sameOrbit (x y : Phases ℕ) :=
  ∃ s, ∀ j, (x j).val = tone s j * (y j).val

theorem decode (u v : ℕ → Bool) (k : ℕ)
    (h : ‖(bank u (16*k+3)).val - (bank v (16*k+3)).val‖ < 1) : u k = v k := by
  have a := (abs_re_le_norm _).trans (nearOne u k)
  have b := (abs_re_le_norm _).trans (nearOne v k)
  have c := (abs_re_le_norm _).trans_lt h
  rw [label,label] at c
  simp only [sub_re,one_re] at a b
  cases hu : u k <;> cases hv : v k <;> try rfl
  all_goals
    simp [hu,hv] at c
    linarith [(abs_le.mp a).1,(abs_le.mp b).1,(abs_lt.mp c).1,(abs_lt.mp c).2]

theorem orbitCriterion (u v : ℕ → Bool) :
    sameOrbit (bank u) (bank v) ↔ ∀ᶠ k in atTop, u k = v k := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (slow s)) 1 zero_lt_one)
    filter_upwards [eventually_ge_atTop N] with k hk
    apply decode
    let j := 16*k+3
    have a := hN j (by unfold j; omega)
    rw [dist_eq_norm] at a
    change ‖(bank u j).val - (bank v j).val‖ < 1
    rw [h,show tone s j * (bank v j).val - (bank v j).val =
      (tone s j - 1) * (bank v j).val by ring,norm_mul,(bank v j).property,mul_one]
    exact a
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.1 h
    let s := origin u (16*K) - origin v (16*K)
    have a (n : ℕ) (hn : 16*K ≤ n) : origin u n = s + origin v n := by
      induction n, hn using Nat.le_induction with
      | base => unfold s; ring
      | succ n hn ih =>
        have eq : digit u n = digit v n := by unfold digit; rw [hK (n/16) (by omega)]
        simp only [origin,eq,ih,add_assoc]
    refine ⟨s,fun j => ?_⟩
    let n := 16*K+j+1
    have l : j < n := by unfold n; omega
    rw [← prefixAt u n j l,← prefixAt v n j l,a n (by unfold n; omega),addTone]

def squares (k : ℕ) : Bool := by
  classical
  exact decide (∃ m : ℕ, k = m*m)

theorem recurrent :
    ∃ q : Phases ℕ, coherent q ∧ ¬globalClock q ∧
      ∀ L B : ℕ, ∃ N ≥ B, (∀ n, N ≤ n → n ≤ N+L → passes q n) ∧
        ∃ M > N+L, ¬passes q M := by
  have fail (m : ℕ) : ¬passes (bank squares) (16*(m*m)) := by
    rw [read]
    have yes : ∃ k : ℕ, m*m = k*k := ⟨m,rfl⟩
    simp [squares,yes]
  refine ⟨bank squares,compatible _,?_,?_⟩
  · intro g
    obtain ⟨K,h⟩ := eventually_atTop.1 ((criterion _).mp g)
    exact fail K (h _ (by nlinarith [Nat.le_mul_self K]))
  intro L B
  let m := L+B+2
  let N := 16*(m*m)+4
  have hm : L+B+2 = m := rfl
  have start : B ≤ N := by unfold N; nlinarith [Nat.le_mul_self m]
  have stop : N+L+14 < 16*((m+1)*(m+1)) := by unfold N; nlinarith
  refine ⟨N,start,?_,16*((m+1)*(m+1)),by omega,fail (m+1)⟩
  intro n hn hn'
  apply clearWindow
  intro j hj hj'
  unfold digit
  split
  · rename_i hj3
    have lo : m*m < j/16 := by unfold N at hn; omega
    have hi : j/16 < (m+1)*(m+1) := by omega
    have no : ¬∃ k : ℕ, j/16 = k*k := by
      rintro ⟨k,hk⟩
      by_cases l : k ≤ m
      · have := Nat.mul_le_mul l l; omega
      · have := Nat.mul_le_mul (show m+1 ≤ k by omega) (show m+1 ≤ k by omega); omega
    simp [squares,no]
  · rfl

/-- Repeating each symbol arbitrarily far out prevents any finite shift
from identifying two distinct messages. -/
def repeatWord (u : ℕ → Bool) (n : ℕ) := u n.unpair.1

theorem distinctOrbits (u v : ℕ → Bool) :
    sameOrbit (bank (repeatWord u)) (bank (repeatWord v)) ↔ u = v := by
  rw [orbitCriterion]
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    funext i
    simpa [repeatWord] using hN (Nat.pair i N) (Nat.right_le_pair i N)
  · rintro rfl
    exact Eventually.of_forall fun _ => rfl

end
end DeepThought.ClockWords
