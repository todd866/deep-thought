import PhaseForecast
noncomputable section
namespace DeepThought.Dissent
open PhaseRank PhaseForecast Real
variable {n m : ℕ}

def turns (d : ℝ) (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then -d else d
def forecast (m : ℕ) (d : ℝ) (u : Torus n) (i : Fin n) :=
  (u i : ℂ).re * cos d - (1 - 2 * (m:ℝ) / n) * (u i : ℂ).im * sin d
def risk (n m : ℕ) (d : ℝ) := 4 * (m:ℝ) * (n - (m:ℝ)) / n * sin d ^ 2
def possibleWith (n m : ℕ) (d r : ℝ) :=
  ∃ P : Torus n → Fin n → ℝ, ∀ s : Finset (Fin n), s.card ≤ m →
    ∀ u, loss (turns d s) P u ≤ r

theorem tally (s : Finset (Fin n)) (a b : ℝ) :
    (∑ i, if i ∈ s then a else b) = s.card * a + (n - (s.card:ℝ)) * b := by
  rw [← Finset.sum_add_sum_compl s]
  have x : ∑ i ∈ s, (if i ∈ s then a else b) = ∑ _ ∈ s, a :=
    Finset.sum_congr rfl (fun i h => by simp [h])
  have y : ∑ i ∈ sᶜ, (if i ∈ s then a else b) = ∑ _ ∈ sᶜ, b :=
    Finset.sum_congr rfl (fun i h => by simp [Finset.mem_compl.mp h])
  have c := Finset.card_le_univ s
  rw [Fintype.card_fin] at c
  rw [x,y,Finset.sum_const,Finset.sum_const,Finset.card_compl,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub c]

theorem upper (hn : 0 < n) (hm : 2*m ≤ n) (d : ℝ)
    (s : Finset (Fin n)) (hs : s.card ≤ m) (u : Torus n) :
    loss (turns d s) (forecast m d) u ≤ risk n m d := by
  let c := 1 - 2 * (m:ℝ) / n
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by
    rw [one_mul]; exact_mod_cast hm))
  let a := ((1+c) * sin d)^2
  let b := ((1-c) * sin d)^2
  have q : loss (turns d s) (forecast m d) u ≤ ∑ i, if i ∈ s then a else b := by
    apply Finset.sum_le_sum
    intro i _
    have y : (u i : ℂ).im^2 ≤ 1 := by
      linarith [PhaseForecast.unit (u i),sq_nonneg (u i : ℂ).re]
    change (future (turns d s) u i - ((u i : ℂ).re * cos d - c * (u i : ℂ).im * sin d))^2 ≤ _
    by_cases e : i ∈ s
    · simp [future,turns,e,a]
      nlinarith [mul_le_mul_of_nonneg_right y (sq_nonneg ((1+c) * sin d))]
    · simp [future,turns,e,b]
      nlinarith [mul_le_mul_of_nonneg_right y (sq_nonneg ((1-c) * sin d))]
  rw [tally] at q
  have ab : b ≤ a := by
    unfold a b
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have w : (s.card:ℝ) ≤ m := by exact_mod_cast hs
  apply q.trans
  calc
    _ ≤ (m:ℝ)*a + (n-(m:ℝ))*b := by nlinarith [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr ab)]
    _ = risk n m d := by unfold a b c risk; field_simp; ring

theorem scalar (hn : 0 < n) (m : ℕ) (d x : ℝ) :
    risk n m d ≤ (m:ℝ) * (sin d - x)^2 + (n-(m:ℝ)) * (-sin d - x)^2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold risk
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  nlinarith [sq_nonneg ((n:ℝ)*x + (n-2*(m:ℝ))*sin d)]

theorem lower (hn : 0 < n) (hm : m ≤ n) (d r : ℝ) (ok : possibleWith n m d r) :
    risk n m d ≤ r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P,b⟩ := ok
  obtain ⟨s,_,size⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := m) (by simpa using hm)
  let S (t : Fin n) := s.map (Equiv.addRight t).symm.toEmbedding
  have mem (i t : Fin n) : i ∈ S t ↔ i + t ∈ s := by
    simp [S]
  let u : Torus n := fun _ => Circle.exp (π/2)
  let E (t i : Fin n) := (future (turns d (S t)) u i - P u i)^2
  have one (i : Fin n) : risk n m d ≤ ∑ t, E t i := by
    let f (j : Fin n) := if j ∈ s then (sin d - P u i)^2 else (-sin d - P u i)^2
    have eq : ∑ t, E t i = ∑ j, f j := by
      rw [← Equiv.sum_comp (Equiv.addLeft i) f]
      apply Finset.sum_congr rfl
      intro t _
      by_cases a : i+t ∈ s <;>
        simp [E,f,future,turns,mem,a,u,Circle.coe_exp,Complex.exp_mul_I]
    rw [eq]
    unfold f
    rw [tally,size]
    exact scalar hn m d (P u i)
  have total : (∑ _ : Fin n, risk n m d) ≤ ∑ _ : Fin n, r := by
    apply (Finset.sum_le_sum (fun i _ => one i)).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro t _
    exact b (S t) (by simp [S,size]) u
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  exact le_of_mul_le_mul_left total (by exact_mod_cast hn : 0 < (n:ℝ))

theorem exactLoss (hn : 0 < n) (hm : 2*m ≤ n) (d r : ℝ) :
    possibleWith n m d r ↔ risk n m d ≤ r := by
  constructor
  · exact lower hn (by omega) d r
  exact fun l => ⟨forecast m d,fun s hs u => (upper hn hm d s hs u).trans l⟩

def reported (n m : ℕ) (d r : ℝ) :=
  ∃ P : Bool → Torus n → Fin n → ℝ, ∀ sign : Bool, ∀ s : Finset (Fin n), s.card ≤ m →
    ∀ u, loss (turns (if sign then d else -d) s) (P sign) u ≤ r

theorem value (hn : 0 < n) (hm : 2*m ≤ n) (d r : ℝ) :
    reported n m d r ↔ (n:ℝ) * sin d ^ 2 -
      ((n:ℝ) - 2*m)^2 / n * sin d ^ 2 ≤ r := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : (n:ℝ) * sin d ^ 2 - ((n:ℝ) - 2*m)^2 / n * sin d ^ 2 = risk n m d := by
    unfold risk
    field_simp
    ring
  rw [eq]
  constructor
  · rintro ⟨P,b⟩
    exact (exactLoss hn hm d r).mp ⟨P true,b true⟩
  intro l
  refine ⟨fun sign => forecast m (if sign then d else -d),?_⟩
  intro sign s hs u
  apply (upper hn hm _ s hs u).trans
  cases sign <;> simpa [risk] using l

end DeepThought.Dissent
