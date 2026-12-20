import Erasure
namespace DeepThought.OneSpare
open DeepThought.Erasure DeepThought.SparseEar DeepThought.RealRead Complex Filter Topology
noncomputable section

def value (x : ℕ → ℂ) (a s : ℝ) := (hear x s).re + a
def pulse (m : ℕ) := (impulse (n:=m+1) m (by omega)).choose
def checkAt (m : ℕ) := value (pad (pulse m).1) (pulse m).2

theorem delta (m k : ℕ) : checkAt m (2^k/2) = if k = m then 1 else 0 :=
  (impulse (n:=m+1) m (by omega)).choose_spec k

theorem regular (m : ℕ) : AnalyticOnNhd ℝ (checkAt m) Set.univ := by
  intro t _
  unfold checkAt value
  simp_rw [formula]
  apply AnalyticAt.add _ analyticAt_const
  apply (Complex.reCLM.analyticAt _).comp
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.mul analyticAt_const
  unfold tone
  apply analyticAt_cexp.restrictScalars.comp
  apply AnalyticAt.mul _ analyticAt_const
  apply (Complex.ofRealCLM.analyticAt _).comp
  change AnalyticAt ℝ (fun a : ℝ => Real.pi * a / 4^i.val) t
  simp only [div_eq_mul_inv]
  exact (analyticAt_const.mul analyticAt_id).mul analyticAt_const

def Good := ⋂ m : ℕ, {s | checkAt m s ≠ 0}

theorem dense : Dense Good := by
  apply dense_iInter_of_isOpen
  · intro m
    exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun t =>
      ((regular m) t (Set.mem_univ _)).continuousAt) continuous_const
  intro m
  rw [dense_iff_inter_open]
  rintro U hU ⟨t,ht⟩
  by_contra bad
  have eq : checkAt m =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    by_contra ne
    exact bad ⟨s,hs,ne⟩
  have zero := (regular m).eq_of_eventuallyEq (fun _ _ => analyticAt_const) eq
  have k := delta m m
  rw [zero] at k
  simp at k

theorem scalar (m : ℕ) (c t : ℝ) :
    value (fun j => (c:ℂ)*pad (pulse m).1 j) (c*(pulse m).2) t = c*checkAt m t := by
  simp only [value,checkAt,hear,mul_assoc,tsum_mul_left,re_ofReal_mul,mul_add]

theorem repair (s : ℝ) (hs : s ∈ Good) (m : ℕ)
    (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y) (a b : ℝ)
    (kept : ∀ k, k ≠ m → reading x a k = reading y b k)
    (spare : value x a s = value y b s) : x = y ∧ a = b := by
  let c := reading x a m - reading y b m
  have diff (t : ℝ) : value (x-y) (a-b) t = value x a t - value y b t := by
    simp only [value,subtract _ _ hx hy,sub_re]
    ring
  have e : reading (x-y) (a-b) =
      reading (fun j => (c:ℂ)*pad (pulse m).1 j) (c*(pulse m).2) := by
    funext k
    change value _ _ (2^k/2) = value _ _ (2^k/2)
    rw [diff,scalar,delta]
    change reading x a k - reading y b k = _
    by_cases h : k = m
    · simp [h,c]
    · simp [h,kept k h]
  obtain ⟨v,r⟩ := doubling _ _ (hx.sub hy)
    ((finite (pulse m).1).mul_left (c:ℂ)) _ _ e
  change x-y = (fun j => (c:ℂ)*pad (pulse m).1 j) at v
  have h := diff s
  rw [v,r,scalar,spare,sub_self] at h
  have nz : checkAt m s ≠ 0 := Set.mem_iInter.mp hs m
  have z := (mul_eq_zero.mp h).resolve_right nz
  rw [z] at v r
  simp at v r
  exact ⟨sub_eq_zero.mp v,sub_eq_zero.mp r⟩

end
end DeepThought.OneSpare
