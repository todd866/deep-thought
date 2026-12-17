import ObserverContact
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace DeepThought.ObserverCover
open Set

variable {X T I R : Type}

def conflicts (f : X → I) (g : X → R) : Set (X × X) :=
  {p | f p.1 = f p.2 ∧ g p.1 ≠ g p.2}

def fits (s : X → T → ℝ) (δ : ℝ) (x : X) (y : T → ℝ) :=
  ∀ t, |y t - s x t| ≤ δ

def bit (q : T × ℝ) (y : T → ℝ) : Prop := q.2 ≤ y q.1

theorem finiteTests [TopologicalSpace X] (f : X → I) (g : X → R)
    (s : X → T → ℝ) (δ : ℝ) (hc : IsCompact (conflicts f g))
    (hs : ∀ t, Continuous fun x => s x t)
    (d : I → (T → ℝ) → R) (ok : ∀ x y, fits s δ x y → d (f x) y = g x) :
    ∃ Q : Finset (T × ℝ), ∀ x z, f x = f z → ∀ y w,
      fits s δ x y → fits s δ z w →
      (∀ q ∈ Q, bit q y ↔ bit q w) → g x = g z := by
  let U := fun q : T × ℝ => {p : X × X |
    s p.1 q.1 + δ < q.2 ∧ q.2 < s p.2 q.1 - δ}
  have op (q : T × ℝ) : IsOpen (U q) :=
    (isOpen_lt (((hs q.1).comp continuous_fst).add continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (((hs q.1).comp continuous_snd).sub continuous_const))
  have cover : conflicts f g ⊆ ⋃ q, U q ∪ Prod.swap ⁻¹' U q := by
    rintro ⟨x,z⟩ ⟨e,ne⟩
    change f x = f z at e
    by_contra miss
    have near (t : T) : |s x t - s z t| ≤ 2*δ := by
      have m := fun h : ℝ => fun a : (x,z) ∈ U (t,h) ∪ Prod.swap ⁻¹' U (t,h) =>
        miss (mem_iUnion.mpr ⟨(t,h),a⟩)
      rw [abs_le]
      constructor
      · by_contra! b
        apply m ((s x t+s z t)/2)
        left
        change s x t + δ < _ ∧ _ < s z t - δ
        constructor <;> linarith
      · by_contra! b
        apply m ((s x t+s z t)/2)
        right
        change s z t + δ < _ ∧ _ < s x t - δ
        constructor <;> linarith
    let y := fun t => (s x t+s z t)/2
    have a : fits s δ x y := by
      intro t
      unfold y
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (near t)]
    have b : fits s δ z y := by
      intro t
      unfold y
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (near t)]
    apply ne
    exact (ok x y a).symm.trans (by rw [e]; exact ok z y b)
  obtain ⟨Q,H⟩ := hc.elim_finite_subcover _ (fun q =>
    (op q).union ((op q).preimage continuous_swap)) cover
  refine ⟨Q, ?_⟩
  intro x z e y w a b same
  by_contra ne
  obtain ⟨q,hq⟩ := mem_iUnion.mp (H (show (x,z) ∈ conflicts f g from ⟨e,ne⟩))
  obtain ⟨mem,sep⟩ := mem_iUnion.mp hq
  have ay := abs_le.mp (a q.1)
  have bw := abs_le.mp (b q.1)
  have eq : q.2 ≤ y q.1 ↔ q.2 ≤ w q.1 := same q mem
  rcases sep with l|r
  · change s x q.1 + δ < q.2 ∧ q.2 < s z q.1 - δ at l
    linarith [eq.mpr (by linarith)]
  · change s z q.1 + δ < q.2 ∧ q.2 < s x q.1 - δ at r
    linarith [eq.mp (by linarith)]

-- A pulse can always be outside a proposed finite set of observation times.
theorem missedPulse (Q : Finset (ℤ × ℝ)) :
    ∃ n : ℤ, ∀ q ∈ Q, bit q (fun t => if t = n then 1 else 0) ↔
      bit q (fun _ => 0) := by
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (Q.image Prod.fst)
  refine ⟨n, fun q hq => ?_⟩
  have h : q.1 ≠ n := fun e => hn (Finset.mem_image.mpr ⟨q,hq,e⟩)
  simp [bit,h]

def wave (a t : ℝ) := Real.sin (a*t)

theorem wholeTrace (a : ℝ) (ha : 0 ≤ a) (y : ℝ → ℝ) (hy : fits wave (1/4) a y) :
    (∃ t ≥ (0:ℝ), 1/2 ≤ y t) ↔ 0 < a := by
  constructor
  · rintro ⟨t,_,h⟩
    by_contra! e
    have z := abs_le.mp (hy t)
    rw [le_antisymm e ha, wave, zero_mul, Real.sin_zero] at z
    linarith
  · intro h
    refine ⟨Real.pi/2/a, by positivity, ?_⟩
    have z := abs_le.mp (hy (Real.pi/2/a))
    rw [wave, mul_div_cancel₀ _ h.ne', Real.sin_pi_div_two] at z
    linarith

theorem slowHidden (H : ℝ) (hH : 0 ≤ H) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ y : ℝ → ℝ, fits wave (1/4) a y ∧
      ∀ t, |t| ≤ H → y t = 0 := by
  let a := 1/(4*(H+1))
  have ha : 0 < a := by unfold a; positivity
  have u : a*(4*(H+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have v := mul_nonneg ha.le hH
  refine ⟨a, ⟨ha, by nlinarith⟩, fun t => if |t| ≤ H then 0 else wave a t,
    ?_, fun t ht => ite_eq_left ht⟩
  intro t
  dsimp only
  by_cases ht : |t| ≤ H
  · rw [ite_eq_left ht, zero_sub, abs_neg, wave]
    apply Real.abs_sin_le_abs.trans
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left ht ha.le).trans (by nlinarith)
  · rw [ite_eq_right ht, sub_self, abs_zero]
    norm_num

end DeepThought.ObserverCover
