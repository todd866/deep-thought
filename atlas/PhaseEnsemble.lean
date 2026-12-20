import RelativeReturn

namespace DeepThought.PhaseEnsemble
open MeasureTheory DeepThought.RelativeReturn
noncomputable section
variable {n : ℕ}

def phases (z : Circle) (g : Fin n → Circle) : Option (Fin n) → Circle
  | none => z / ∏ i, g i
  | some i => g i

def total (x : Option (Fin n) → Circle) := x none * ∏ i, x (some i)

theorem recoverAll (z : Circle) (g : Fin n → Circle) :
    total (phases z g) = z := by simp [total,phases]

def sample (u : Circle) := read 1 u

theorem calibrated (u : Circle) : decode (sample u) = (u : ℂ) := by
  unfold sample
  rw [recover _ _ norm_one (Circle.norm_coe u)]
  simp

theorem jointRead (z : Circle) (g : Fin n → Circle) :
    decode (sample (phases z g none)) *
      (∏ i, decode (sample (phases z g (some i)))) = (z : ℂ) := by
  simp only [calibrated]
  have h : ∀ s : Finset (Fin n), (∏ i ∈ s, (g i : ℂ)) = ((∏ i ∈ s, g i : Circle) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi,ih]
  change ((z / ∏ i, g i : Circle) : ℂ) * (∏ i, (g i : ℂ)) = _
  rw [h,← Circle.coe_mul,div_mul_cancel]

theorem matchMissing (z w : Circle) (k : Option (Fin n)) :
    ∃ t : Fin n → Circle, ∀ g : Fin n → Circle, ∀ j, j ≠ k →
      phases w (t*g) j = phases z g j := by
  cases k with
  | none =>
    refine ⟨1,fun g j hj => ?_⟩
    cases j <;> simp_all [phases]
  | some i =>
    let t : Fin n → Circle := fun l => if i = l then w/z else 1
    have ht : (∏ l, t l) = w/z := by simp [t,Finset.prod_ite_eq]
    refine ⟨t,fun g j hj => ?_⟩
    cases j with
    | none =>
      simp only [phases,Pi.mul_apply,Finset.prod_mul_distrib,ht]
      rw [← div_div,div_div_cancel]
    | some l =>
      have h : i ≠ l := fun e => hj (congrArg some e.symm)
      simp [phases,t,h]

theorem missingLaw (μ : Measure (Fin n → Circle)) [μ.IsMulLeftInvariant]
    (z w : Circle) (k : Option (Fin n)) (event : Set (Option (Fin n) → Circle))
    (ignores : ∀ x y, (∀ j, j ≠ k → x j = y j) → (x ∈ event ↔ y ∈ event)) :
    μ (phases z ⁻¹' event) = μ (phases w ⁻¹' event) := by
  obtain ⟨t,ht⟩ := matchMissing z w k
  rw [← measure_preimage_mul μ t (phases w ⁻¹' event)]
  congr 1
  ext g
  exact (ignores _ _ (ht g)).symm

theorem noDecoder (k : Option (Fin n)) (D : (Option (Fin n) → Circle) → Circle)
    (ignores : ∀ x y, (∀ j, j ≠ k → x j = y j) → D x = D y) :
    ¬ ∀ z g, D (phases z g) = z := by
  intro h
  obtain ⟨t,ht⟩ := matchMissing 1 (-1) k
  have e := ignores _ _ (ht 1)
  rw [h,h] at e
  have bad := congrArg (fun u : Circle => (u : ℂ)) e
  norm_num at bad

theorem noise (x η : Option (Fin n) → Circle) :
    total (η*x) = total η * total x := by
  simp only [total,Pi.mul_apply,Finset.prod_mul_distrib]
  ac_rfl

theorem pairedDrift (x η : Option (Fin n) → Circle) (h : total η = 1) :
    total (η*x) = total x := by rw [noise,h,one_mul]

def exchange (g : Fin n → Circle) (x : Option (Fin n) → Circle) :=
  phases 1 g * x

theorem compose (g h : Fin n → Circle) (x : Option (Fin n) → Circle) :
    exchange g (exchange h x) = exchange (g*h) x := by
  funext j
  cases j <;> simp [exchange,phases,Finset.prod_mul_distrib,mul_assoc,mul_comm]

theorem reverseExchange (g : Fin n → Circle) (x : Option (Fin n) → Circle) :
    exchange g⁻¹ (exchange g x) = x := by
  rw [compose,inv_mul_cancel]
  funext j
  cases j <;> simp [exchange,phases]

theorem twoChannels (i : Fin n) (u : Circle) (x : Option (Fin n) → Circle) :
    let y := exchange (fun j => if i = j then u else 1) x
    y none = u⁻¹*x none ∧ y (some i) = u*x (some i) ∧
    ∀ j, i ≠ j → y (some j) = x (some j) := by
  simp [exchange,phases,Finset.prod_ite_eq]
  intro j hj
  simp [hj]

theorem orbit (x y : Option (Fin n) → Circle) :
    total x = total y ↔ ∃ g, exchange g x = y := by
  constructor
  · intro h
    let g := fun i : Fin n => y (some i) / x (some i)
    have hs (i : Fin n) : exchange g x (some i) = y (some i) := by
      simp [exchange,g,phases]
    have he : total (exchange g x) = total y :=
      (pairedDrift x (phases 1 g) (recoverAll 1 g)).trans h
    refine ⟨g,?_⟩
    funext j
    cases j with
    | some i => exact hs i
    | none =>
      simp only [total,hs] at he
      exact mul_right_cancel he
  · rintro ⟨g,rfl⟩
    exact (pairedDrift x (phases 1 g) (recoverAll 1 g)).symm

def sweep (g : Fin n → Circle) (L : List (Fin n)) (x : Option (Fin n) → Circle) :=
  L.foldr (fun i => exchange (fun j => if i = j then g i else 1)) x

theorem sweepEq (g : Fin n → Circle) (L : List (Fin n)) (h : L.Nodup)
    (x : Option (Fin n) → Circle) :
    sweep g L x = exchange (fun j => if j ∈ L then g j else 1) x := by
  induction L with
  | nil =>
    funext j
    cases j <;> simp [sweep,exchange,phases]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    change exchange _ (sweep g L x) = _
    rw [ih hl,compose]
    congr 1
    funext j
    by_cases e : i = j
    · subst j
      simp [hi]
    · simp [e,Ne.symm e]

theorem distribute (z : Circle) (g : Fin n → Circle) :
    sweep g (List.finRange n) (phases z 1) = phases z g := by
  rw [sweepEq _ _ (List.nodup_finRange n)]
  funext j
  cases j <;> simp [exchange,phases,div_eq_mul_inv,mul_comm]

end
end DeepThought.PhaseEnsemble
