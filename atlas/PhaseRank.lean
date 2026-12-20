import TimingCircle

namespace DeepThought.PhaseRank
open Complex
noncomputable section

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev Torus (n : ℕ) := Fin n → Circle
variable {n m : ℕ}

def coords (z : Torus n) : Space n := fun i => (z i:ℂ)

theorem chord (z : ℂ) (h : ‖z‖ ≤ 1) :
    ∃ u v : Circle, (u:ℂ) - (v:ℂ) = 2*z ∧ (‖z‖ = 1 → u = -v) := by
  by_cases e : z = 0
  · subst z; exact ⟨1,1,by simp⟩
  let r := ‖z‖
  let s := Real.sqrt (1-r^2)
  have p : 0 < r := norm_pos_iff.mpr e
  have q : s^2 = 1-r^2 := Real.sq_sqrt (by change r ≤ 1 at h; nlinarith)
  let w := z/(r:ℂ)
  have f : w*(r:ℂ) = z := div_mul_cancel₀ _ (ofReal_ne_zero.mpr p.ne')
  have hw : ‖w‖ = 1 := by
    rw [show w = z/(r:ℂ) from rfl,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact div_self p.ne'
  have len (x : ℝ) (hx : x^2 = r^2) : ‖w*((x:ℂ)+I*s)‖ = 1 := by
    rw [norm_mul,hw,one_mul]
    have b : normSq ((x:ℂ)+I*s) = 1 := by
      simp [normSq_apply]; nlinarith
    rw [normSq_eq_norm_sq] at b
    nlinarith [norm_nonneg ((x:ℂ)+I*s)]
  have unit (x : ℂ) (hx : ‖x‖ = 1) : x ∈ Submonoid.unitSphere ℂ := by
    change dist x 0 = 1
    rwa [dist_zero_right]
  refine ⟨⟨_,unit _ (len r rfl)⟩,⟨_,unit _ (len (-r) (neg_sq _))⟩,?_,?_⟩
  · change w*((r:ℂ)+I*s) - w*((↑(-r):ℂ)+I*s) = 2*z
    push_cast
    linear_combination 2*f
  · intro hr
    have hs : s = 0 := by change r = 1 at hr; simp [s,hr]
    apply Circle.ext
    change w*((r:ℂ)+I*s) = -(w*((↑(-r):ℂ)+I*s))
    simp [hs]

theorem collision (L : Space n →ₗ[ℝ] (Fin m → ℝ)) (h : ¬Function.Injective L) :
    ∃ u v : Torus n, L (coords u) = L (coords v) ∧ ∃ i, u i = -v i := by
  obtain ⟨a,b,e,d⟩ := Function.not_injective_iff.mp h
  let x := a-b
  have hx : x ≠ 0 := sub_ne_zero.mpr d
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have p : 0 < ‖x i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (Finset.mem_univ _))
  let y := (‖x i‖)⁻¹ • x
  have bound (j : Fin n) : ‖y j‖ ≤ 1 := by
    simp only [y,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    exact (inv_mul_le_iff₀ p).mpr (by simpa using hi j (Finset.mem_univ _))
  choose u v huv opp using fun j => chord (y j) (bound j)
  refine ⟨u,v,?_,i,opp i ?_⟩
  · have r : coords u - coords v = (2:ℝ) • y := by
      funext j
      simpa [coords,real_smul] using huv j
    rw [← sub_eq_zero,← map_sub,r]
    simp [y,x,map_sub,e]
  · simp only [y,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    exact inv_mul_cancel₀ p.ne'

theorem dimension (n : ℕ) : Module.finrank ℝ (Space n) = 2*n := by
  simp [Space,Module.finrank_pi_fintype,finrank_real_complex,mul_comm]

theorem lower (L : Space n →ₗ[ℝ] (Fin m → ℝ)) (h : m < 2*n) :
    ∃ u v : Torus n, L (coords u) = L (coords v) ∧ ∃ i, u i = -v i := by
  apply collision L
  intro inj
  have b := LinearMap.finrank_le_finrank_of_injective inj
  rw [dimension,Module.finrank_pi,Fintype.card_fin] at b
  omega

theorem upper (n : ℕ) : ∃ L : Space n →ₗ[ℝ] (Fin (2*n) → ℝ),
    Function.Injective (fun u : Torus n => L (coords u)) := by
  let E : Space n ≃ₗ[ℝ] (Fin (2*n) → ℝ) := LinearEquiv.ofFinrankEq _ _
    (by rw [dimension,Module.finrank_pi,Fintype.card_fin])
  refine ⟨E.toLinearMap,?_⟩
  intro u v e
  funext i
  exact Circle.ext (congrFun (E.injective e) i)

open DeepThought.TimingCircle
open DeepThought.StaggeredAction (tent)

def splice (z : Phases) (u : Torus n) : Phases :=
  fun j => if h : j < n then u ⟨j,h⟩ else z j

def modes (n : ℕ) (a : ℕ → ℝ) : Space n →ₗ[ℝ] Bank where
  toFun x j t := if h : j < n then (a j:ℂ)*x ⟨j,h⟩*(tent t:ℂ) else 0
  map_add' := by
    intro x y
    funext j t
    by_cases h : j < n <;> simp [h,mul_add,add_mul]
  map_smul' := by
    intro c x
    funext j t
    by_cases h : j < n <;> simp [h,real_smul]
    ring

theorem difference (a : ℕ → ℝ) (z : Phases) (u v : Torus n) :
    paths a (splice z u) - paths a (splice z v) =
      modes n a (coords u) - modes n a (coords v) := by
  funext j t
  by_cases h : j < n <;> simp [paths,splice,modes,h,coords]

theorem history (L : Bank →ₗ[ℝ] (Fin m → ℝ)) (a : ℕ → ℝ) (z : Phases) (h : m < 2*n) :
    ∃ u v : Torus n, L (paths a (splice z u)) = L (paths a (splice z v)) ∧
      ∃ i, u i = -v i := by
  obtain ⟨u,v,e,b⟩ := lower (L.comp (modes n a)) h
  refine ⟨u,v,?_,b⟩
  rw [← sub_eq_zero,← map_sub,difference,map_sub,sub_eq_zero]
  exact e

open DeepThought.PhaseAction (mid)

def sample (n : ℕ) : Bank →ₗ[ℝ] Space n where
  toFun p i := p i.val mid
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem sufficient (a : ℕ → ℝ) (z : Phases) (ha : ∀ i < n, a i ≠ 0) :
    ∃ L : Bank →ₗ[ℝ] (Fin (2*n) → ℝ),
      Function.Injective (fun u : Torus n => L (paths a (splice z u))) := by
  let E : Space n ≃ₗ[ℝ] (Fin (2*n) → ℝ) := LinearEquiv.ofFinrankEq _ _
    (by rw [dimension,Module.finrank_pi,Fintype.card_fin])
  refine ⟨E.toLinearMap.comp (sample n),?_⟩
  intro u v e
  have eq : sample n (paths a (splice z u)) = sample n (paths a (splice z v)) :=
    E.injective e
  funext i
  have m : paths a (splice z u) i.val mid = paths a (splice z v) i.val mid := congrFun eq i
  have d := decode a (splice z u) i.val (ha _ i.isLt)
  rw [m,decode a (splice z v) i.val (ha _ i.isLt)] at d
  apply Circle.ext
  simpa [splice,i.isLt] using d.symm

end
end DeepThought.PhaseRank
