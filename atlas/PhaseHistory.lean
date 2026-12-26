import NetworkClosure
namespace DeepThought.PhaseHistory
open NetworkClosure Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V]
  (inc : E → Finset V) (p : V → ℚ) (r : E → ℚ)

-- Independent signs include fair initial phases and biased increments.
def prob (a : ℚ) (b : Bool) := (1 + a * spin b) / 2
def law (s : V → Bool) := ∏ v, prob (p v) (s v)
def memory (T : Finset E) :=
  ∏ v, if Even (degree inc T v) then (1:ℚ) else p v

def history (A : Finset E) (x : E → Bool) :=
  ∑ s : V → Bool, law p s * ∏ e ∈ A, (1 + r e * spin (x e) * phase inc s e)

theorem average (a : ℚ) (n : Nat) :
    (∑ b : Bool, prob a b * spin b ^ n) = if Even n then 1 else a := by
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd n with h|h
  · norm_num [prob,spin,h,h.neg_one_pow]; ring
  · have ne : ¬Even n := by simp [h]
    rw [ite_eq_right ne]
    norm_num [prob,spin,h,h.neg_one_pow]; ring

theorem moment (T : Finset E) :
    (∑ s : V → Bool, law p s * ∏ e ∈ T, phase inc s e) = memory inc p T := by
  simp_rw [transpose,law,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v : V => fun b : Bool => prob (p v) b * spin b ^ degree inc T v)]
  simp_rw [average]
  rfl

theorem expansion (A : Finset E) (x : E → Bool) :
    history inc p r A x =
    ∑ T ∈ A.powerset, (∏ e ∈ T, r e * spin (x e)) * memory inc p T := by
  unfold history
  simp_rw [prod_one_add,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← moment,mul_sum]
  apply sum_congr rfl
  intro s _
  ring

theorem reset (T : Finset E) (v : V) (hp : p v = 0) (odd : Odd (degree inc T v)) :
    memory inc p T = 0 := by
  unfold memory
  exact prod_eq_zero (mem_univ v) (by simp [odd,hp])

theorem survives (T : Finset E) :
    memory inc p T ≠ 0 ↔ ∀ v, Odd (degree inc T v) → p v ≠ 0 := by
  constructor
  · exact fun h v odd hp => h (reset inc p T v hp odd)
  · intro h
    apply prod_ne_zero_iff.mpr
    intro v _
    rcases Nat.even_or_odd (degree inc T v) with a|a
    · simp [a]
    · split
      · exact one_ne_zero
      · exact h v a

-- The reference phases are A at the first read, B at the first read
-- and C at the second read. Factors 3,4,5 carry A, B and C across their gaps.
def triangle : Fin 3 → Finset (Fin 6) := ![{0,1},{1,2,4},{0,2,3,5}]
def rates (a b c : ℚ) : Fin 6 → ℚ := ![0,0,0,a,b,c]

theorem proper (a b c : ℚ) (T : Finset (Fin 3)) (ne : T ≠ ∅) (small : T ≠ univ) :
    memory triangle (rates a b c) T = 0 := by
  have check : ∀ U : Finset (Fin 3), U ≠ ∅ → U ≠ univ →
      ∃ i : Fin 6, i.val < 3 ∧ degree triangle U i = 1 := by decide
  obtain ⟨i,hi,e⟩ := check T ne small
  apply reset _ _ _ i
  · fin_cases i <;> first | rfl | simp at hi
  · rw [e]; exact odd_one

theorem all_three (a b c : ℚ) :
    memory triangle (rates a b c) univ = a*b*c := by
  have d : ∀ i, degree triangle univ i = (![2,2,2,1,1,1] : Fin 6 → Nat) i := by decide
  unfold memory
  simp_rw [d]
  simp [Fin.prod_univ_succ,rates]
  ring

theorem triangle_law (a b c u : ℚ) (x : Fin 3 → Bool) :
    history triangle (rates a b c) (fun _ => u) univ x =
      1 + (u^3*a*b*c) * (spin (x 0)*spin (x 1)*spin (x 2)) := by
  rw [expansion,← sum_erase_add _ _ (show (∅ : Finset (Fin 3)) ∈ univ.powerset by simp)]
  rw [sum_eq_single (univ : Finset (Fin 3))]
  · have base : memory triangle (rates a b c) ∅ = 1 := by simp [memory,degree]
    rw [base,all_three]
    simp [Fin.prod_univ_succ]
    ring
  · intro T ht ne
    rw [proper a b c T (mem_erase.mp ht).1 ne,mul_zero]
  · intro h
    exact (h (by decide)).elim

def signal (p q : ℚ) (i j : Nat) := p^i*q^j

theorem homogeneous (p : ℚ) (hp : 0 < p) (lt : p < 1) (i j m n : Nat) :
    signal p p i j = signal p p m n ↔ i+j = m+n := by
  simp only [signal,← pow_add]
  exact (pow_right_injective₀ hp lt.ne).eq_iff

theorem paired (p q : ℚ) (hp : 0 < p) (hq : 0 < q) (lt : p*q < 1) (ne : p ≠ q)
    (i j m n : Nat) (a : signal p q i j = signal p q m n)
    (b : signal q p i j = signal q p m n) : i = m ∧ j = n := by
  have total : i+j = m+n := by
    apply pow_right_injective₀ (mul_pos hp hq) lt.ne
    have e := congrArg₂ (· * ·) a b
    unfold signal at e
    simp only [pow_add,mul_pow]
    linear_combination e
  have z : (p/q)^i = (p/q)^m := by
    rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity)]
    apply mul_right_cancel₀ (show q^(j+n) ≠ 0 by positivity)
    calc
      _ = signal p q i j * q^(m+n) := by unfold signal; simp only [pow_add]; ring
      _ = signal p q m n * q^(i+j) := by rw [a,total]
      _ = _ := by unfold signal; simp only [pow_add]; ring
  have eq := pow_right_injective₀ (div_pos hp hq) (fun e => ne ((div_eq_one_iff_eq hq.ne').mp e)) z
  exact ⟨eq,by omega⟩

def readout (a b c u : ℚ) (i j : Nat) (x : Fin 3 → Bool) :=
  history triangle (rates (a^(i+j)) (b^i) (c^j)) (fun _ => u) univ x

theorem gaps (a b c u : ℚ) (i j : Nat) (x : Fin 3 → Bool) :
    readout a b c u i j x =
      1 + u^3 * signal (a*b) (a*c) i j * (spin (x 0)*spin (x 1)*spin (x 2)) := by
  rw [readout,triangle_law,signal,pow_add,mul_pow,mul_pow]
  ring

theorem pair_blind (a b c u : ℚ) (i j : Nat) (x : Fin 3 → Bool) (v : Fin 3) :
    readout a b c u i j (Function.update x v false) +
    readout a b c u i j (Function.update x v true) = 2 := by
  rw [gaps,gaps]
  fin_cases v <;> norm_num [Function.update,show spin true = -1 by rfl,show spin false = 1 by rfl] <;> ring

theorem two_experiments (a b c u : ℚ) (p : 0 < a*b) (q : 0 < a*c)
    (lt : (a*b)*(a*c) < 1) (ne : a*b ≠ a*c) (noise : u ≠ 0)
    (i j m n : Nat)
    (first : readout a b c u i j = readout a b c u m n)
    (second : readout a c b u i j = readout a c b u m n) :
    i = m ∧ j = n := by
  apply paired _ _ p q lt ne
  · have e := congrFun first (fun _ => false)
    simp only [gaps,spin,Bool.false_eq_true,ite_false,mul_one,add_right_inj] at e
    exact mul_left_cancel₀ (pow_ne_zero 3 noise) e
  · have e := congrFun second (fun _ => false)
    simp only [gaps,spin,Bool.false_eq_true,ite_false,mul_one,add_right_inj] at e
    exact mul_left_cancel₀ (pow_ne_zero 3 noise) e

theorem span_only (a b u : ℚ) (p : 0 < a*b) (lt : a*b < 1) (noise : u ≠ 0)
    (i j m n : Nat) :
    readout a b b u i j = readout a b b u m n ↔ i+j = m+n := by
  rw [← homogeneous (a*b) p lt]
  constructor
  · intro h
    have e := congrFun h (fun _ => false)
    simp only [gaps,spin,Bool.false_eq_true,ite_false,mul_one,add_right_inj] at e
    exact mul_left_cancel₀ (pow_ne_zero 3 noise) e
  · intro e
    funext x
    rw [gaps,gaps,e]

end
end DeepThought.PhaseHistory
