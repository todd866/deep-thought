import SelectorHorizon
namespace DeepThought.SelectorEndpoints
open Finset DeepThought.SelectorHistory DeepThought.SelectorHorizon
noncomputable section
variable {X : Type} [Fintype X] {k : ℕ}

theorem tight (F : X → X) (r : X → Bool) (P Q : X → ℝ) {t m : ℕ}
    (le : t ≤ k) (h : same F r P Q (k+1)) (diff : ¬ same F r P Q m)
    (right : ∀ x, 0 ≤ Q x) (full : ∀ x, 0 < P x + Q x)
    (rich : Function.Surjective (traceAt F r t))
    (small : (support P).card ≤ 2^t + (k+1-t)) :
    (words F r (k+1)).card = (words F r k).card + 1 := by
  have u : words F r t = univ := by
    ext w
    obtain ⟨x,hx⟩ := rich w
    exact iff_of_true (mem_image.mpr ⟨x,mem_univ x,hx⟩) (mem_univ w)
  have earlier : (words F r t).card + (k-t) ≤ (words F r k).card := by
    suffices ∀ j, t ≤ j → j ≤ k → (words F r t).card + (j-t) ≤ (words F r j).card from
      this k le le_rfl
    intro j a
    induction j, a using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro e
      have := growth F r j fun s => diff (forever F r P Q h (by omega) s m)
      specialize ih (by omega)
      omega
  rw [u,card_univ] at earlier
  simp only [Track,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at earlier
  have v := supported F r P Q h right full
  have w := growth F r k fun s => diff (forever F r P Q h (by omega) s m)
  omega

def forked (S : Finset (Track (k+1))) (u : Track k) :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dropLast a = u ∧ dropLast b = u

theorem uniqueFork (S : Finset (Track (k+1)))
    (small : S.card ≤ (S.image dropLast).card + 1) {u v : Track k}
    (hu : forked S u) (hv : forked S v) : u = v := by
  obtain ⟨a,ha,b,hb,ab,au,bu⟩ := hu
  obtain ⟨c,hc,d,hd,cd,cv,dv⟩ := hv
  by_contra ne
  have e : (S.erase a).image dropLast = S.image dropLast := by
    apply Subset.antisymm (image_mono dropLast (erase_subset _ _))
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    by_cases eq : z = a
    · subst z; exact mem_image.mpr ⟨b,mem_erase.mpr ⟨ab.symm,hb⟩,bu.trans au.symm⟩
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨eq,hz⟩,rfl⟩
  have inj : Set.InjOn dropLast (↑(S.erase a) : Set (Track (k+1))) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [e,card_erase_of_mem ha]; omega
  have ca : c ≠ a := fun eq => ne (au.symm.trans (eq ▸ cv))
  have da : d ≠ a := fun eq => ne (au.symm.trans (eq ▸ dv))
  exact cd (inj (mem_erase.mpr ⟨ca,hc⟩) (mem_erase.mpr ⟨da,hd⟩) (cv.trans dv.symm))

def sign (b : Bool) : ℝ := if b then 1 else -1
def channel (a b : Bool) : ℝ := (weight a b : ℝ)/2

theorem shape (D : Bool → Bool → ℝ)
    (row : ∀ a, D a false + D a true = 0) (col : ∀ b, D false b + D true b = 0)
    (a b : Bool) : D a b = D true true * sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign] <;> linarith [row false,row true,col true]

theorem attenuate (a b : Bool) (d : ℝ) :
    (∑ i, ∑ j, d * sign i * sign j * channel i a * channel j b) =
      d/4 * sign a * sign b := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool,sign,channel,weight] <;> ring

def appendBit (u : Track k) (b : Bool) : Track (k+1) := Fin.snoc u b

theorem localized (S : Finset (Track (k+1)))
    (small : S.card ≤ (S.image dropLast).card + 1)
    (D : Track k → Bool → Bool → ℝ)
    (row : ∀ u a, D u a false + D u a true = 0)
    (col : ∀ u b, D u false b + D u true b = 0)
    (allowed : ∀ u a b, D u a b ≠ 0 → appendBit u b ∈ S)
    (diff : ∃ u a b, D u a b ≠ 0) :
    ∃ u, D u true true ≠ 0 ∧ ∀ v a b,
      D v a b = if v = u then D u true true * sign a * sign b else 0 := by
  have fork (u : Track k) (ne : D u true true ≠ 0) : forked S u := by
    have n : D u true false ≠ 0 := by rw [shape _ (row u) (col u)]; simp [sign,ne]
    refine ⟨_,allowed u true false n,_,allowed u true true ne,?_,?_,?_⟩
    · intro e
      simpa [appendBit] using congrFun e (Fin.last k)
    · funext i; simp [dropLast,appendBit]
    funext i; simp [dropLast,appendBit]
  obtain ⟨u,a,b,h⟩ := diff
  have nz : D u true true ≠ 0 := by
    intro e
    apply h
    rw [shape _ (row u) (col u),e]; ring
  refine ⟨u,nz,fun v i j => ?_⟩
  rw [shape _ (row v) (col v)]
  split
  next e => rw [e]
  next e =>
    have z : D v true true = 0 := by
      by_contra n
      exact e (uniqueFork S small (fork v n) (fork u nz))
    rw [z]; ring

variable {Y : Type} [Fintype Y]
def seen (D : Track k → Bool → Bool → ℝ) (K : Track k → Y → ℝ)
    (y : Y) (a b : Bool) : ℝ :=
  ∑ u, (∑ i, ∑ j, D u i j * channel i a * channel j b) * K u y

omit [Fintype Y] in
theorem observed (D : Track k → Bool → Bool → ℝ) (K : Track k → Y → ℝ)
    (u : Track k) (loc : ∀ v a b,
      D v a b = if v = u then D u true true * sign a * sign b else 0)
    (y : Y) (a b : Bool) :
    seen D K y a b = D u true true/4 * sign a * sign b * K u y := by
  unfold seen
  rw [sum_eq_single u]
  · have e (i j : Bool) : D u i j = D u true true * sign i * sign j := by
      simpa only [↓reduceIte] using loc u i j
    have eq : ∑ i, ∑ j, D u i j * channel i a * channel j b =
        D u true true/4 * sign a * sign b := by
      refine Eq.trans ?_ (attenuate a b (D u true true))
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [e i j]
    rw [eq]
  · intro v _ ne
    have z (i j : Bool) : D v i j = 0 := by simpa [ne] using loc v i j
    simp [z]
  simp

theorem lossless (d : ℝ) (w : Y → ℝ) (pos : ∀ y, 0 ≤ w y) (total : ∑ y, w y = 1) :
    ∑ y, |d * w y| = |∑ y, d * w y| := by
  simp_rw [abs_mul,abs_of_nonneg (pos _)]
  rw [← mul_sum,← mul_sum,total,mul_one,mul_one]

def tv (A : Y → Bool → Bool → ℝ) :=
  (∑ a, ∑ b, ∑ y, |A y a b|) / 2
def agreement (A : Y → Bool → Bool → ℝ) :=
  (∑ y, A y true true) + ∑ y, A y false false

theorem oneBit (S : Finset (Track (k+1)))
    (small : S.card ≤ (S.image dropLast).card + 1)
    (D : Track k → Bool → Bool → ℝ)
    (row : ∀ u a, D u a false + D u a true = 0)
    (col : ∀ u b, D u false b + D u true b = 0)
    (allowed : ∀ u a b, D u a b ≠ 0 → appendBit u b ∈ S)
    (diff : ∃ u a b, D u a b ≠ 0)
    (K : Track k → Y → ℝ) (pos : ∀ u y, 0 ≤ K u y) (total : ∀ u, ∑ y, K u y = 1) :
    tv (seen D K) = |agreement (seen D K)| ∧ 0 < tv (seen D K) := by
  obtain ⟨u,ne,loc⟩ := localized S small D row col allowed diff
  have pair (a b : Bool) : ∑ y, seen D K y a b = D u true true/4 * sign a * sign b := by
    simp_rw [observed D K u loc]
    rw [← mul_sum,total,mul_one]
  have mag (a b : Bool) : ∑ y, |seen D K y a b| = |D u true true|/4 := by
    simp_rw [observed D K u loc]
    rw [lossless _ _ (pos u) (total u),← mul_sum,total,mul_one]
    cases a <;> cases b <;> norm_num [sign,abs_div]
  unfold tv agreement
  simp_rw [mag,pair]
  rw [Fintype.sum_bool,Fintype.sum_bool]
  have eq : D u true true/4 * sign true * sign true +
      D u true true/4 * sign false * sign false = D u true true / 2 := by
    norm_num [sign]; ring
  rw [eq,abs_div]
  norm_num [ne]
  ring
end
end DeepThought.SelectorEndpoints
