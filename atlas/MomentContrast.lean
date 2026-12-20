import MomentPopulation
noncomputable section
namespace DeepThought.MomentContrast
open MomentDrift MomentPopulation Finset
variable {N : ℕ}

structure Code (N : ℕ) where
  key : Row N
  unit : ∀ i, |key i| = 1

def flip (p : Code N) (v : Row N) : Row N := fun i => p.key i * v i
def signal (p : Code N) (v : Row N) := avg (flip p v)
def encode (p : Code N) (x : ℝ) := flip p (flat N x)
def update (p : Code N) (C : Coupling N) (v : Row N) := flip p (C.update (flip p v))

theorem twice (p : Code N) (v : Row N) : flip p (flip p v) = v := by
  funext i
  have h := p.unit i
  unfold flip
  rw [← mul_assoc,← sq,← sq_abs,h]; ring

theorem sub (p : Code N) (v w : Row N) :
    signal p (fun i => v i-w i) = signal p v - signal p w := by
  unfold signal
  rw [← avgSub]
  unfold flip; simp only [mul_sub]

theorem carry (p : Code N) (C : Coupling N) (v : Row N) :
    signal p (update p C v) = F (signal p v) := by
  simp [signal,update,twice,C.meanLaw]

theorem shared (p : Code N) (balanced : ∑ i, p.key i = 0) (x : ℝ) :
    signal p (flat N x) = 0 := by
  simp [signal,avg,flip,flat,← Finset.sum_mul,balanced]

def Disturb (p : Code N) (B : ℝ) (e : Row N) :=
  ∃ z : Row N, signal p z = 0 ∧ ∑ i, (e i - z i)^2 ≤ B

def Observe (p : Code N) (η : ℝ) (e : Row N) :=
  ∃ z : Row N, signal p z = 0 ∧ ∀ i, |e i - z i| ≤ η

theorem process (hn : 0 < N) (p : Code N) {e : Row N} {r : ℝ} (hr : 0 ≤ r)
    (h : Disturb p (N*r^2) e) : |signal p e| ≤ r := by
  obtain ⟨z,hz,h⟩ := h
  have u : Noise 0 (N*r^2) (flip p (fun i => e i-z i)) := by
    refine ⟨0,by simp,?_⟩
    have sq (i) : p.key i ^ 2 = 1 := by rw [← sq_abs,p.unit]; norm_num
    simpa [flip,mul_pow,sq] using h
  have b := project hn hr u
  change |signal p (fun i => e i-z i)| ≤ 0+r at b
  simpa [sub,hz] using b

theorem sensor (hn : 0 < N) (p : Code N) {e : Row N} {η : ℝ}
    (h : Observe p η e) : |signal p e| ≤ η := by
  obtain ⟨z,hz,h⟩ := h
  rw [← sub_zero (signal p e),← hz,← sub,signal,avg,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<N),div_le_iff₀ (by positivity : (0:ℝ)<N)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [flip,abs_mul,p.unit,mul_comm] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))

def Run (p : Code N) (C : Coupling N) (σ B η : ℝ) (v y : History N) :=
  Allowed σ (signal p ∘ v) ∧
  (∀ n, Disturb p B (fun i => v (n+1) i-update p C (v n) i)) ∧
  (∀ n, Observe p η (fun i => y n i-v n i))

def AllData (p : Code N) (C : Coupling N) (σ B η : ℝ) :=
  ∃ D : History N → Prop, ∀ v y, Run p C σ B η v y → (D y ↔ 0 < signal p (v 0))

def Single (p : Code N) (C : Coupling N) (σ B η : ℝ) :=
  ∃ n : ℕ, ∀ v y, Run p C σ B η v y → (0 < signal p (y n) ↔ 0 < signal p (v 0))

theorem sufficient (hn : 0 < N) (p : Code N) (C : Coupling N)
    {σ r η : ℝ} (hr : 0 ≤ r) (d : Deadline σ r η) : Single p C σ (N*r^2) η := by
  obtain ⟨n,h⟩ := d
  refine ⟨n,?_⟩
  rintro v y ⟨a,b,c⟩
  apply h (signal p ∘ v) (signal p ∘ y) a
  · intro j; simpa only [sub,carry,Function.comp_apply] using process hn p hr (b j)
  · intro j; simpa only [sub,Function.comp_apply] using sensor hn p (c j)

theorem decode (hn : 0 < N) (p : Code N) (x : ℝ) : signal p (encode p x) = x := by
  rw [signal,encode,twice,avgFlat hn]

theorem necessary (hn : 0 < N) (p : Code N) (C : Coupling N)
    {σ r η : ℝ} (full : AllData p C σ (N*r^2) η) : Reliable σ r η := by
  obtain ⟨D,h⟩ := full
  refine ⟨fun y => D (encode p ∘ y),?_⟩
  intro u y start path obs
  have e : Run p C σ (N*r^2) η (encode p ∘ u) (encode p ∘ y) := by
    refine ⟨?_,?_,?_⟩
    · simpa [Allowed,decode hn] using start
    · intro n
      refine ⟨encode p 0,decode hn p _,?_⟩
      have sq (i) : p.key i ^ 2 = 1 := by rw [← sq_abs,p.unit]; norm_num
      simp only [Function.comp_apply,update,encode,twice,C.diagonal]
      unfold flip flat
      simp only [mul_zero,sub_zero,← mul_sub,mul_pow,sq,one_mul,Finset.sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith [path n,abs_nonneg (u (n+1)-F (u n)),sq_abs (u (n+1)-F (u n))]
    · intro n
      refine ⟨encode p 0,decode hn p _,?_⟩
      intro i
      simpa [encode,flip,flat,← mul_sub,abs_mul,p.unit] using obs n
  simpa only [Function.comp_apply,decode hn] using h _ _ e

theorem size (hn : 0 < N) (p : Code N) (C : Coupling N) {σ B η : ℝ}
    (hs : 0 < σ) (hB : 0 ≤ B) (he : η ≤ 1) (hidden : σ ≤ η) :
    (AllData p C σ B η ↔ B < N * (min (gain σ) (gain η))^2) ∧
    (AllData p C σ B η ↔ Single p C σ B η) := by
  let r := Real.sqrt (B/N)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have eq : N*r^2 = B := by
    unfold r; rw [Real.sq_sqrt (by positivity)]; field_simp
  have a := criterion (ρ:=r) hs he
  have g (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) : 0 ≤ gain x :=
    (gainTest lo).mpr (by nlinarith)
  have m := le_min (g σ hs.le (hidden.trans he)) (g η (hs.le.trans hidden) he)
  have bound : Reliable σ r η ↔ B < N * (min (gain σ) (gain η))^2 := by
    rw [a.1,or_iff_right (not_lt.mpr hidden),← eq,mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<N)]
    constructor
    · intro h; exact pow_lt_pow_left₀ h hr (by decide)
    intro h; by_contra! u; exact (not_le.mpr h) (pow_le_pow_left₀ m u 2)
  have f : AllData p C σ B η → Reliable σ r η := fun h => necessary hn p C (by rwa [eq])
  have s : Reliable σ r η → Single p C σ B η := by
    intro h; rw [← eq]; exact sufficient hn p C hr (a.2.mp h)
  have d : Single p C σ B η → AllData p C σ B η := by
    rintro ⟨n,h⟩; exact ⟨fun y => 0 < signal p (y n),h⟩
  exact ⟨⟨bound.mp ∘ f,d ∘ s ∘ bound.mpr⟩,⟨s ∘ f,d⟩⟩

def six : Code 6 where
  key i := if i.val < 3 then 1 else -1
  unit i := by split <;> norm_num

theorem balancedSix (x : ℝ) : signal six (flat 6 x) = 0 := by
  apply shared
  norm_num [six,Fin.sum_univ_succ]

theorem contrast (C : Coupling 6) :
    Single six C (1/10) (1/25) (1/2) ∧ ¬ Full C (1/10) (1/50) (1/25) (1/2) := by
  have s := size (by decide : 0 < 6) six C (σ:=1/10) (B:=1/25) (η:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← s.2,s.1,eleven (by decide) C]
  norm_num [gain,F,min_def]

end DeepThought.MomentContrast
