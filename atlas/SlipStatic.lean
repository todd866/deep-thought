import SlipHistory
namespace DeepThought.SlipStatic
open Finset SlipSwitch SlipGate SlipThreshold SlipHelpers SlipSignal SlipHistory
open SlipLift (X region base)
noncomputable section

variable {I : Type} {σ : Equiv.Perm I} {seed : I} {h : I → ℝ} {μ : ℝ}

/-- Equilibrium of a ring with equal bidirectional springs, positive
pinning, and one site at which an external force is allowed. -/
structure Balance (σ : Equiv.Perm I) (seed : I) (h : I → ℝ) (μ : ℝ) : Prop where
  pin : 0 < μ
  pos : ∀ i, 0 ≤ h i
  law : ∀ i, i ≠ seed → (2+μ)*h i = h (σ.symm i) + h (σ i)

def Down (σ : Equiv.Perm I) (h : I → ℝ) (i j : I) :=
  (j = σ.symm i ∨ j = σ i) ∧ h j < h i

theorem uphill (b : Balance σ seed h μ) {j : I} (ne : j ≠ seed) (p : 0 < h j) :
    ∃ i, Down σ h i j := by
  have s := mul_pos b.pin p
  by_cases l : h j < h (σ.symm j)
  · exact ⟨σ.symm j,Or.inr (σ.apply_symm_apply j).symm,l⟩
  exact ⟨σ j,Or.inl (σ.symm_apply_apply j).symm,by linarith [b.law j ne]⟩

variable [Fintype I]
theorem oriented (σ : Equiv.Perm I) (h : I → ℝ) : WellFounded (Down σ h) := by
  classical
  let r := fun i j : I => h j < h i
  let _ : IsTrans I r := ⟨fun _ _ _ a b => lt_trans b a⟩
  let _ : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact (Finite.wellFounded_of_trans_of_irrefl r).mono (fun _ _ a => a.2)

def orderNet (b : Balance σ seed h μ) : Network I σ where
  Event := I
  Value := ℝ
  parent := Down σ h
  wf := oriented σ h
  loc := id
  near := fun g => g.1.imp_right Or.inr
  root := seed
  run := h
  ref := fun _ => 0
  agree := by
    intro j ne all
    by_contra nz
    have p := lt_of_le_of_ne (b.pos j) (Ne.symm nz)
    obtain ⟨i,q⟩ := uphill b ne p
    exact (ne_of_gt (p.trans q.2)) (all i q)
  out := id
  here := fun _ => rfl
  read := fun _ t => t
  nonneg := fun _ => le_rfl

theorem source_path (b : Balance σ seed h μ) {j : I} (p : 0 < h j) :
    ∃ d, Chain (Down σ h) seed j d := by
  induction j using (oriented σ h).induction with
  | h j ih =>
    by_cases ne : j = seed
    · subst j; exact ⟨0,.zero⟩
    obtain ⟨i,q⟩ := uphill b ne p
    obtain ⟨d,c⟩ := ih i q (p.trans q.2)
    exact ⟨d+1,.next c q⟩

omit [Fintype I] in
theorem peak (b : Balance σ seed h μ) {j : I} (p : 0 < h j)
    (mx : ∀ i, h i ≤ h j) : j = seed := by
  by_contra ne
  obtain ⟨i,q⟩ := uphill b ne p
  exact not_lt.mpr (mx i) q.2

variable [DecidableEq I]
theorem flux (b : Balance σ seed h μ) :
    μ * (∑ j ∈ univ.erase seed, h j) = 2*h seed - h (σ.symm seed) - h (σ seed) := by
  have eq := sum_congr (s₁:=univ.erase seed) rfl
    (fun j hj => b.law j (mem_erase.mp hj).1)
  rw [← mul_sum,sum_add_distrib] at eq
  have l := sum_erase_add univ (fun j => h (σ.symm j)) (mem_univ seed)
  have r := sum_erase_add univ (fun j => h (σ j)) (mem_univ seed)
  rw [Equiv.sum_comp σ.symm h] at l
  rw [Equiv.sum_comp σ h] at r
  linarith [sum_erase_add univ h (mem_univ seed)]

theorem neighbour (b : Balance σ seed h μ) (peakVal : h seed = 1/2)
    {c : ℝ} (cp : 0 < c) (mass : c ≤ ∑ j ∈ univ.erase seed, h j)
    (ne : σ seed ≠ seed) : c/(2*(1+2*c)) ≤ h (σ seed) := by
  have z : μ*c ≤ 1 := by
    have f := flux b
    linarith [b.pos (σ.symm seed),b.pos (σ seed), mul_le_mul_of_nonneg_left mass b.pin.le]
  have q := b.law (σ seed) ne
  rw [Equiv.symm_apply_apply] at q
  have r : 1/2 ≤ (2+μ)*h (σ seed) := by linarith [b.pos (σ (σ seed))]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left r cp.le,
    mul_le_mul_of_nonneg_right z (b.pos (σ seed))]

theorem pair_bound (b : Balance σ seed h μ) (peakVal : h seed = 1/2)
    {c : ℝ} (cp : 0 < c) (mass : c ≤ ∑ j ∈ univ.erase seed, h j)
    (ne : σ seed ≠ seed) (dist : σ seed ≠ σ.symm seed) :
    2*(c/(2*(1+2*c)))^2 ≤ ∑ j ∈ univ.erase seed, (h j)^2 := by
  have nl : σ.symm seed ≠ seed := by
    intro e
    exact ne (by rw [← e, Equiv.apply_symm_apply]; exact e.symm)
  have rev : Balance σ.symm seed h μ := by
    refine ⟨b.pin,b.pos,?_⟩
    intro j e; rw [b.law j e, Equiv.symm_symm,add_comm]
  have l := neighbour rev peakVal cp mass nl
  have r := neighbour b peakVal cp mass ne
  have sub : ({σ seed, σ.symm seed} : Finset I) ⊆ univ.erase seed := by
    intro j hj
    simp at hj
    rcases hj with e|e <;> subst j <;> simp [ne,nl]
  have z := sum_le_sum_of_subset_of_nonneg sub (f:=fun j => (h j)^2)
    (fun j _ _ => sq_nonneg _)
  rw [sum_pair dist] at z
  have u : 0 ≤ c/(2*(1+2*c)) := by positivity
  linarith only [z,pow_le_pow_left₀ u l 2,pow_le_pow_left₀ u r 2]

variable {n : ℕ} [NeZero n] {a b ε : ℝ}

private theorem distinct (hn : 2 ≤ n) (i : Fin n) :
    around (Sum.inr i) ≠ (around (n:=n)).symm (Sum.inr i) := by
  change Sum.inl (s i) ≠ (Sum.inl i : Sites n)
  intro e
  have eq := Sum.inl.inj e
  have t : (s i).val = (i.val+1)%n := by
    change (i + 1 : Fin n).val = _
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [eq] at t
  by_cases w : i.val+1 < n
  · rw [Nat.mod_eq_of_lt w] at t; omega
  · rw [show i.val+1=n by omega,Nat.mod_self] at t; omega

def limit (a b : ℝ) := 2*(required a b/(2*(1+2*required a b)))^2

theorem obstruction (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t i, |oddW (γ t) i| = 1/2 ∧
      ∀ j μ, Balance around j (signal (γ t)) μ → j = Sum.inr i ∧ limit a b ≤ ε := by
  obtain ⟨t,i,hi,mx,floor,small,_⟩ := helpers hn ha hb γ budget
  refine ⟨t,i,hi,?_⟩
  intro j μ bal
  let x := γ t
  let o : Sites n := Sum.inr i
  have top : signal x o = 1/2 := (readout hi mx o).2 rfl
  have all (k : Sites n) : signal x k ≤ signal x o := by
    rw [top]
    cases k <;> exact abs_sub_round _
  have eq := peak bal (show 0 < signal x o by rw [top]; norm_num) all
  change Sum.inr i = j at eq
  subst j
  refine ⟨rfl,?_⟩
  have bp : 0 < b := by linarith
  have cp : 0 < required a b := div_pos (by linarith) (by positivity)
  have z : offsets x i o = 0 := by simp [o,offsets,E]
  have e (k : Sites n) (hk : k ∈ univ.erase o) : signal x k = offsets x i k := by
    rw [(readout (x:=x) hi mx k).1,ite_eq_right (mem_erase.mp hk).1]
  have total : required a b ≤ ∑ k ∈ univ.erase o, signal x k := by
    rw [sum_congr rfl e,← add_zero (∑ k ∈ univ.erase o, offsets x i k),
        ← z,sum_erase_add _ _ (mem_univ o),Fintype.sum_sum_type]
    simpa [mass,offsets,sum_add_distrib,required,x] using floor
  have g := pair_bound bal top cp total (by simp [around]) (distinct hn i)
  refine g.trans ?_
  change (∑ k ∈ univ.erase o, (signal x k)^2) ≤ ε
  rw [sum_congr rfl (fun k hk => congrArg (fun t : ℝ => t^2) (e k hk))]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans small

theorem long_descent (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t, ∀ j μ, Balance around j (signal (γ t)) μ →
      ∃ k d, Chain (Down around (signal (γ t))) j k d ∧ (required a b)^2 ≤ 2*d*ε := by
  obtain ⟨t,_,_,h⟩ := causal hn ha hb γ budget
  refine ⟨t,?_⟩
  intro j μ bal
  have bp : 0 < b := by linarith
  have zero : background (orderNet bal) = 0 := by simp [background,orderNet]
  have low : background (orderNet bal) < required a b := by
    rw [zero]; exact div_pos (by linarith) (by positivity)
  obtain ⟨k,d,c,g⟩ := h (orderNet bal) rfl low
  rw [zero,sub_zero] at g
  refine ⟨k,d,?_,g⟩
  have weaken {A : Type} {r s : A → A → Prop} (f : ∀ u v, r u v → s u v)
      {x y : A} {l : ℕ} (p : Chain r x y l) : Chain s x y l := by
    induction p with
    | zero => exact .zero
    | next _ e ih => exact .next ih (f _ _ e)
  exact weaken (r:=Edge (orderNet bal)) (s:=Down around (signal (γ t))) (fun _ _ e => e.1) c

theorem separation (ha : 0 < a) (hb : 3*a < b) (he : 0 < ε) (small : ε < limit a b) :
    ∃ N : ℕ, ∀ m : ℕ, ∀ [NeZero m], N ≤ m →
      JoinedIn (region m a b (base m a b) (1/4+ε)) (center (start m)) (center (finish m)) ∧
      ∀ γ : Path (center (start m)) (center (finish m)),
        (∀ t, γ t ∈ region m a b (base m a b) (1/4+ε)) →
        ∃ t, ∀ j μ, ¬ Balance around j (signal (γ t)) μ := by
  obtain ⟨N,w⟩ := SlipLift.asymptotic ha (by linarith : a < 3*b) he
  refine ⟨max 2 N,?_⟩
  intro m inst hm
  refine ⟨w m (by omega),?_⟩
  intro γ budget
  obtain ⟨t,_,_,h⟩ := obstruction (n:=m) (by omega) ha.le hb γ budget
  exact ⟨t,fun j μ bal => (not_le.mpr small) (h j μ bal).2⟩
end
end DeepThought.SlipStatic
