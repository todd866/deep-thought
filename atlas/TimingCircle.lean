import StaggeredAction

namespace DeepThought.TimingCircle
open Complex DeepThought.PhaseAction
open DeepThought.StaggeredAction (tent interval)
noncomputable section

abbrev Bank := ℕ → unitInterval → ℂ
abbrev Phases := ℕ → Circle

/-- Real and imaginary parts are two normalised phase ramps. -/
def paths (a : ℕ → ℝ) (z : Phases) : Bank := fun j t =>
  (1+I)*(t:ℝ) + (a j:ℂ)*(z j:ℂ)*(tent t:ℂ)

theorem ends (a : ℕ → ℝ) (z : Phases) (j : ℕ) :
    paths a z j 0 = 0 ∧ paths a z j 1 = 1+I := by simp [paths,tent]

theorem continuousPaths (a : ℕ → ℝ) : Continuous (paths a) := by
  unfold paths
  apply continuous_pi
  intro j
  apply continuous_pi
  intro t
  fun_prop

theorem decode (a : ℕ → ℝ) (z : Phases) (j : ℕ) (h : a j ≠ 0) :
    (2*paths a z j mid - (1+I))/(a j:ℂ) = (z j:ℂ) := by
  unfold paths
  rw [show tent mid = 1/2 by norm_num [tent,mid],show (mid:ℝ) = 1/2 by rfl]
  push_cast
  apply (div_eq_iff (ofReal_ne_zero.mpr h)).mpr
  ring

theorem embedding (a : ℕ → ℝ) (h : ∀ j, a j ≠ 0) :
    Topology.IsClosedEmbedding (paths a) := by
  apply (continuousPaths a).isClosedEmbedding
  intro u v e
  funext j
  apply Circle.ext
  rw [← decode a u j (h j),← decode a v j (h j),e]

def billOn (x : unitInterval → ℝ) (t : ℕ → unitInterval) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (x (t (i+1))-x (t i))^2 / ((t (i+1):ℝ)-t i)

def cost (x : unitInterval → ℂ) (t : ℕ → unitInterval) (n : ℕ) :=
  billOn (fun s => (x s).re) t n + billOn (fun s => (x s).im) t n

def ramp (b : ℝ) (t : unitInterval) : ℝ := t + b*tent t

theorem upper (b : ℝ) (t : ℕ → unitInterval) (n : ℕ) (ht : Monotone t)
    (h0 : t 0 = 0) (hn : t n = 1) : billOn (ramp b) t n ≤ 1+b^2 := by
  unfold billOn ramp
  have e := fun i => interval b 1 _ _ (ht (Nat.le_succ i))
  simp only [mul_one,one_pow] at e
  apply (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => e i)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (t i:ℝ)),Finset.sum_range_sub (fun i => tent (t i)),h0,hn]
  simp [tent]

theorem attained (b : ℝ) : billOn (ramp b) grid 2 = 1+b^2 := by
  norm_num [billOn,ramp,Finset.sum_range_succ,grid,mid,tent]
  ring

theorem components (a : ℕ → ℝ) (z : Phases) (j : ℕ) (t : ℕ → unitInterval) (n : ℕ) :
    cost (paths a z j) t n =
      billOn (ramp (a j*(z j:ℂ).re)) t n + billOn (ramp (a j*(z j:ℂ).im)) t n := by
  unfold cost ramp
  simp [paths,mul_assoc]

theorem unitCost (a : ℝ) (z : Circle) :
    1+(a*(z:ℂ).re)^2 + (1+(a*(z:ℂ).im)^2) = 2+a^2 := by
  have h : normSq (z:ℂ) = 1 := by simp [normSq_eq_norm_sq]
  rw [normSq_apply] at h
  linear_combination a^2*h

theorem action (a : ℕ → ℝ) (z : Phases) (j : ℕ) :
    cost (paths a z j) grid 2 = 2+(a j)^2 ∧
    ∀ (t : ℕ → unitInterval) (n : ℕ), Monotone t → t 0 = 0 → t n = 1 →
      cost (paths a z j) t n ≤ 2+(a j)^2 := by
  constructor
  · rw [components,attained,attained,unitCost]
  · intro t n ht h0 hn
    rw [components,← unitCost (a j) (z j)]
    exact add_le_add (upper _ t n ht h0 hn) (upper _ t n ht h0 hn)

theorem antipodes (f : Circle → ℝ) (hf : Continuous f) : ∃ x, f x = f (-x) := by
  let g := fun x : Circle => f x - f (-x)
  have c : Continuous g := by unfold g; fun_prop
  have e : g (-1) = -g 1 := by simp [g]
  rcases le_total (g 1) 0 with h|h
  · obtain ⟨x,hx⟩ := intermediate_value_univ 1 (-1) c
      (show 0 ∈ Set.Icc (g 1) (g (-1)) from ⟨h,by linarith⟩)
    exact ⟨x,sub_eq_zero.mp hx⟩
  · obtain ⟨x,hx⟩ := intermediate_value_univ (-1) 1 c
      (show 0 ∈ Set.Icc (g (-1)) (g 1) from ⟨by linarith,h⟩)
    exact ⟨x,sub_eq_zero.mp hx⟩

theorem collision (a : ℕ → ℝ) (z : Phases) (j : ℕ)
    (F : Bank → ℝ) (hc : Continuous (fun u => F (paths a u))) :
    ∃ x : Circle, F (paths a (Function.update z j x)) =
        F (paths a (Function.update z j (-x))) ∧
      ‖paths a (Function.update z j x) j mid -
        paths a (Function.update z j (-x)) j mid‖ = |a j| := by
  have c : Continuous (fun x : Circle => Function.update z j x) := by
    apply continuous_pi
    intro k
    by_cases e : k = j
    · simp [e]; exact continuous_id
    · simp [Function.update_of_ne e,continuous_const]
  obtain ⟨x,hx⟩ := antipodes _ (hc.comp c)
  refine ⟨x,hx,?_⟩
  have e : paths a (Function.update z j x) j mid -
      paths a (Function.update z j (-x)) j mid = (a j:ℂ)*(x:ℂ) := by
    simp only [paths,Function.update_self,Circle.coe_neg,
      show tent mid = 1/2 by norm_num [tent,mid]]
    push_cast
    ring
  rw [e,norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_eq_abs]

theorem worstError (a : ℕ → ℝ) (z : Phases) (j : ℕ)
    (F : Bank → ℝ) (hc : Continuous (fun u => F (paths a u))) (D : ℝ → ℂ) :
    ∃ x : Circle, let p := paths a (Function.update z j x)
                  |a j|/2 ≤ ‖p j mid - D (F p)‖ := by
  obtain ⟨x,h,e⟩ := collision a z j F hc
  let p := paths a (Function.update z j x)
  let q := paths a (Function.update z j (-x))
  have t := norm_sub_le_norm_sub_add_norm_sub (p j mid) (D (F p)) (q j mid)
  change F p = F q at h
  change ‖p j mid - q j mid‖ = |a j| at e
  by_cases b : |a j|/2 ≤ ‖p j mid - D (F p)‖
  · exact ⟨x,b⟩
  · refine ⟨-x,?_⟩
    change |a j|/2 ≤ ‖q j mid - D (F q)‖
    rw [← h,norm_sub_rev (q j mid)]
    linarith

theorem centreError (a : ℕ → ℝ) (z : Phases) (j : ℕ) :
    ‖paths a z j mid - (1+I)/2‖ = |a j|/2 := by
  have e : paths a z j mid - (1+I)/2 = (a j:ℂ)*(z j:ℂ)/2 := by
    unfold paths
    rw [show tent mid = 1/2 by norm_num [tent,mid],show (mid:ℝ) = 1/2 by rfl]
    push_cast
    ring
  rw [e,norm_div,norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_eq_abs]
  norm_num

def scan (p : Bank) (j : ℕ) (t : unitInterval) :=
  ((p j t).re - (t:ℝ)) + (t:ℝ)*((p j t).im - (t:ℝ))

def early : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
def late : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

theorem twoSamples (a : ℕ → ℝ) (u v : Phases) (j : ℕ) (ha : a j ≠ 0)
    (he : scan (paths a u) j early = scan (paths a v) j early)
    (hl : scan (paths a u) j late = scan (paths a v) j late) : u j = v j := by
  have e : tent early = 1/3 := by norm_num [tent,early]
  have l : tent late = 1/3 := by norm_num [tent,late]
  simp [scan,paths,e,l,show (early:ℝ) = 1/3 by rfl,show (late:ℝ) = 2/3 by rfl] at he hl
  apply Circle.ext
  apply Complex.ext <;> apply mul_left_cancel₀ ha <;> linarith

end
end DeepThought.TimingCircle
