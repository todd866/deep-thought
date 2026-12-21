import RankNoise
namespace DeepThought.RankCeiling
open DeepThought.PulseRank DeepThought.RankNoise Real
noncomputable section
variable {I : Type} {θ : I → ℝ} {G d η : ℝ}

def edge (i : Fin 11) := (i.val+1:ℝ)*(π/12)

def Works (θ : I → ℝ) (G d η : ℝ) :=
  ∃ D : (I → ℝ) → ℕ, ∀ (j : Fin 12) (t g b : ℝ) (s : I → ℝ),
    G ≤ g → |t-centre j.val| ≤ π/24-d →
    (∀ k, |s k - (g*sin (t-θ k)+b)| < η) → D s = j.val

theorem obstruction (h : Works θ G d η) (hu : d ≤ π/24) (i : Fin 11) (b : ℝ) :
    ∃ k, η ≤ |G*sin d*cos (edge i-θ k) - b| := by
  by_contra! bad
  obtain ⟨D,hD⟩ := h
  let s := fun k => G*sin (edge i-θ k)*cos d
  have a := hD ⟨i.val,by omega⟩ (edge i-d) G b s le_rfl (by
    simp only [edge,centre,abs_le]; constructor <;> linarith) (by
    intro k
    rw [show edge i-d-θ k = (edge i-θ k)-d by ring,sin_sub _ d]
    convert bad k using 2
    unfold s
    ring)
  have c := hD ⟨i.val+1,by omega⟩ (edge i+d) G (-b) s le_rfl (by
    simp only [edge,centre,abs_le,Nat.cast_add,Nat.cast_one]; constructor <;> linarith) (by
    intro k
    rw [show edge i+d-θ k = (edge i-θ k)+d by ring,sin_add _ d]
    rw [← abs_neg]
    convert bad k using 2
    unfold s
    ring)
  simp only at a c
  omega

theorem ceiling (h : Works θ G d η) (hu : d ≤ π/24) (hp : 0 < G*sin d) :
    η ≤ G*sin d := by
  obtain ⟨k,hk⟩ := obstruction h hu 0 0
  rw [sub_zero,abs_mul,abs_of_pos hp] at hk
  exact hk.trans (mul_le_of_le_one_right hp.le (abs_cos_le_one _))

theorem poles [Fintype I] (h : Works θ G d (G*sin d)) (hu : d ≤ π/24)
    (hp : 0 < G*sin d) (i : Fin 11) :
    ∃ p q, cos (edge i-θ p) = 1 ∧ cos (edge i-θ q) = -1 := by
  obtain ⟨k,_⟩ := obstruction h hu i 0
  let f := fun k => G*sin d*cos (edge i-θ k)
  obtain ⟨p,_,a⟩ := Finset.exists_max_image Finset.univ f ⟨k,Finset.mem_univ _⟩
  obtain ⟨q,_,c⟩ := Finset.exists_min_image Finset.univ f ⟨k,Finset.mem_univ _⟩
  obtain ⟨r,hr⟩ := obstruction h hu i ((f p+f q)/2)
  have x := a r (Finset.mem_univ _)
  have y := c r (Finset.mem_univ _)
  have u := mul_le_mul_of_nonneg_left (cos_le_one (edge i-θ p)) hp.le
  have v := mul_le_mul_of_nonneg_left (neg_one_le_cos (edge i-θ q)) hp.le
  unfold f at x y hr
  refine ⟨p,q,?_,?_⟩
  · apply mul_left_cancel₀ hp.ne'
    rcases le_abs.mp hr with z|z <;> linarith
  · apply mul_left_cancel₀ hp.ne'
    rcases le_abs.mp hr with z|z <;> linarith

theorem uniqueEdge (i j : Fin 11) (x : ℝ) (a : sin (edge i-x) = 0)
    (b : sin (edge j-x) = 0) : i = j := by
  have less (u v : Fin 11) (hu : sin (edge u-x) = 0) (hv : sin (edge v-x) = 0)
      (lt : u.val < v.val) : False := by
    have z : sin (edge v-edge u) = 0 := by
      rw [show edge v-edge u = (edge v-x)-(edge u-x) by ring,sin_sub,hu,hv]; ring
    have g := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr lt : (u.val:ℝ) < v.val) pi_pos
    have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) u.val) pi_pos.le
    have q := mul_lt_mul_of_pos_right (show (v.val:ℝ) < 11 by exact_mod_cast v.isLt) pi_pos
    exact (sin_pos_of_pos_of_lt_pi (by unfold edge; linarith)
      (by unfold edge; linarith [pi_pos])).ne' z
  exact Fin.ext (le_antisymm (le_of_not_gt (less j i b a)) (le_of_not_gt (less i j a b)))

theorem minimum [Fintype I] (h : Works θ G d (G*sin d)) (hu : d ≤ π/24)
    (hp : 0 < G*sin d) : 22 ≤ Fintype.card I := by
  choose p q a b using poles h hu hp
  let f : Fin 11 × Bool → I := fun z => if z.2 then p z.1 else q z.1
  have zero (z : Fin 11 × Bool) : sin (edge z.1-θ (f z)) = 0 := by
    have w := sin_sq_add_cos_sq (edge z.1-θ (f z))
    unfold f at *
    by_cases hz : z.2 = true <;> simp [hz,a,b] at w ⊢ <;> nlinarith
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have t := zero (i,u)
    rw [e] at t
    have eq : i = j := uniqueEdge _ _ _ t (zero (j,v))
    subst j
    have ne : p i ≠ q i := by
      intro r
      have y := a i
      rw [r,b] at y
      norm_num at y
    cases u <;> cases v <;> simp_all [f,Ne.symm ne]
  simpa using Fintype.card_le_of_injective f inj

def paired (z : Fin 11 × Bool) := if z.2 then edge z.1 else edge z.1 + π

def diff (s : Fin 11 × Bool → ℝ) (i : ℕ) :=
  if h : i < 11 then (s (⟨i,h⟩,true)-s (⟨i,h⟩,false))/2 else 0

theorem attain (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24) :
    Works paired G d (G*sin d) := by
  refine ⟨fun s => rank (diff s),?_⟩
  intro j t g b s hg ht hs
  have gp := hG.trans_le hg
  have pos := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  have test (i : ℕ) (hi : i < 11) : 0 < diff s i ↔ i < j.val := by
    have a := hs (⟨i,hi⟩,true)
    have c := hs (⟨i,hi⟩,false)
    simp only [paired,ite_true,Bool.false_eq_true,ite_false,← sub_sub,sin_sub_pi,abs_lt] at a c
    rw [← div_pos_iff_of_pos_right gp]
    apply signGuard hd _ _ j.isLt hi ht
    rw [div_sub' gp.ne',abs_div,abs_of_pos gp,div_lt_iff₀ gp,abs_lt,diff,dite_eq_left hi]
    unfold edge at a c
    unfold signal
    constructor <;> linarith [mul_le_mul_of_nonneg_right hg pos]
  have e : (Finset.range 11).filter (fun i => 0 < diff s i) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => (test i h.1).mp h.2,fun h => ⟨by omega,(test i (by omega)).mpr h⟩⟩
  change rank (diff s) = j.val
  rw [rank,e,Finset.card_range]
end
end DeepThought.RankCeiling
