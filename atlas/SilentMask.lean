import SilentCover
namespace DeepThought.SilentMask
open DeepThought.SilentShift DeepThought.SilentCover
noncomputable section
open scoped Classical

def free (P : ℤ → Prop) (n : ℕ) := (Finset.Ico (-(n:ℤ)) n).filter P
def fits (P : ℤ → Prop) (a h : Tape) := ∀ k, ¬ P k → h k = a k
def compatible (v a : Tape) (P : ℤ → Prop) :=
  {p | ∃ h, fits P a h ∧ frame v h 0 = p}

theorem localise (v h g : Tape) (n : ℕ) :
    dist (frame v h 0) (frame v g 0) ≤ scale n ↔
      ∀ k : ℤ, -(n:ℤ) ≤ k → k < n → h k = g k := by
  rw [cells]
  constructor
  · intro e k l u
    by_cases pos : 0 ≤ k
    · have t := congrFun (congrArg Prod.fst e) (⟨k.toNat,by omega⟩ : Fin n)
      simpa [label,block,Int.toNat_of_nonneg pos] using t
    · have t := congrFun (congrArg Prod.snd e) (⟨(-1-k).toNat,by omega⟩ : Fin n)
      simpa only [label,block,past,show -1-↑(-1-k).toNat=k by omega] using t
  · intro e
    apply Prod.ext <;> funext i
    · exact e i.val (by omega) (by omega)
    · exact e (-1-i.val) (by omega) (by omega)

abbrev Bits (P : ℤ → Prop) (n : ℕ) := ↥(free P n) → Bool

def code (P : ℤ → Prop) (n : ℕ) (h : Tape) : Bits P n := fun k => h k.val

def extend (P : ℤ → Prop) (n : ℕ) (a : Tape) (b : Bits P n) : Tape :=
  fun k => if e : k ∈ free P n then b ⟨k,e⟩ else a k

theorem realiseCode (P : ℤ → Prop) (n : ℕ) (a : Tape) (b : Bits P n) :
    fits P a (extend P n a b) ∧ code P n (extend P n a b) = b := by
  constructor
  · intro k hk
    simp [extend,free,hk]
  · funext k
    simp [code,extend,k.property]

theorem criterion (v a h g : Tape) (P : ℤ → Prop) (n : ℕ)
    (x : fits P a h) (y : fits P a g) :
    dist (frame v h 0) (frame v g 0) ≤ scale n ↔ code P n h = code P n g := by
  rw [localise]
  constructor
  · intro e
    funext k
    have u := (Finset.mem_filter.mp k.property).1
    exact e k.val (Finset.mem_Ico.mp u).1 (Finset.mem_Ico.mp u).2
  · intro e k l u
    by_cases m : P k
    · exact congrFun e ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,u⟩,m⟩⟩
    · exact (x k m).trans (y k m).symm

def Cover (S : Set Plane) (r : ℝ) {J : Type} (U : J → Set Plane) :=
  (∀ p ∈ S, ∃ j, p ∈ U j) ∧ ∀ j, ∀ p ∈ U j, ∀ q ∈ U j, dist p q ≤ r

theorem exactCount (v a : Tape) (P : ℤ → Prop) (n : ℕ) :
    (∃ U : Bits P n → Set Plane, Cover (compatible v a P) (scale n) U) ∧
    Fintype.card (Bits P n) = 2^(free P n).card ∧
    ∀ (J : Type) [Fintype J] (U : J → Set Plane),
      Cover (compatible v a P) (scale n) U → 2^(free P n).card ≤ Fintype.card J := by
  refine ⟨⟨fun b => {p | ∃ h, fits P a h ∧ code P n h = b ∧ frame v h 0 = p},?_,?_⟩,
    by simp [Bits],?_⟩
  · rintro _ ⟨h,x,rfl⟩
    exact ⟨code P n h,h,x,rfl,rfl⟩
  · rintro j _ ⟨h,x,m,rfl⟩ _ ⟨g,y,l,rfl⟩
    exact (criterion v a h g P n x y).mpr (m.trans l.symm)
  · intro J inst U H
    choose f hf using fun b => H.1 (frame v (extend P n a b) 0) ⟨_,(realiseCode P n a b).1,rfl⟩
    have inj : Function.Injective f := by
      intro b c e
      have u := H.2 (f b) _ (hf b) _ (show frame v (extend P n a c) 0 ∈ U (f b) by rw [e]; exact hf c)
      exact (realiseCode P n a b).2.symm.trans (((criterion v a _ _ P n
        (realiseCode P n a b).1 (realiseCode P n a c).1).mp u).trans (realiseCode P n a c).2)
    simpa [Bits] using Fintype.card_le_of_injective f inj

def sq (m : ℕ) : ℤ := (m:ℤ)^2
def sparse (k : ℤ) := ∃ m, sq m = k

theorem increasing : StrictMono sq := by
  intro x y h
  unfold sq
  have a : (x:ℤ) < y := by exact_mod_cast h
  nlinarith [Int.natCast_nonneg x]

theorem squareCount (m : ℕ) : (free sparse (m^2)).card = m := by
  have eq : free sparse (m^2) = (Finset.range m).image sq := by
    ext k
    simp only [free,Finset.mem_filter,Finset.mem_Ico,sparse,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,u⟩,j,rfl⟩
      exact ⟨j,increasing.lt_iff_lt.mp (by simpa [sq] using u),rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨by unfold sq; push_cast; nlinarith [sq_nonneg (j:ℤ),sq_nonneg (m:ℤ)],
        by simpa [sq] using increasing h⟩,j,rfl⟩
  rw [eq,Finset.card_image_of_injective _ increasing.injective,Finset.card_range]

def insertBits (a : Tape) (bits : ℕ → Bool) : Tape := fun k =>
  if h : sparse k then bits h.choose else a k

theorem arbitrary (v a : Tape) :
    ∃ f : (ℕ → Bool) → Plane, Function.Injective f ∧
      ∀ b, f b ∈ compatible v a sparse := by
  refine ⟨fun b => frame v (insertBits a b) 0,?_,?_⟩
  · intro b c e
    have t : (v,insertBits a b) = (v,insertBits a c) := faithful e
    funext j
    have z := congrFun (congrArg Prod.snd t) (sq j)
    have hj : sparse (sq j) := ⟨j,rfl⟩
    have r : hj.choose = j := increasing.injective hj.choose_spec
    simpa [insertBits,hj,r] using z
  · intro b
    exact ⟨insertBits a b,fun k hk => by simp [insertBits,hk],rfl⟩


theorem sparseRate :
    Filter.Tendsto (fun n : ℕ => ((free sparse n).card : ℝ) / (4*n))
      Filter.atTop (nhds 0) := by
  have h (n : ℕ) : (free sparse n).card ≤ Nat.sqrt n + 1 := by
    rw [← squareCount (Nat.sqrt n + 1)]
    apply Finset.card_le_card
    intro j hj
    have e : n < (Nat.sqrt n + 1)^2 := by
      rw [pow_two]
      exact Nat.lt_succ_sqrt n
    simp only [free,Finset.mem_filter,Finset.mem_Ico] at hj ⊢
    exact ⟨⟨by omega,by omega⟩,hj.2⟩
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ pos] at hk
  apply Filter.eventually_atTop.2
  refine ⟨(k+1)^2,?_⟩
  intro n hn
  have a : k+1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rwa [← pow_two])
  have b : (Nat.sqrt n)^2 ≤ n := by rw [pow_two]; exact Nat.sqrt_le n
  have c : (k:ℝ)+1 ≤ Nat.sqrt n := by exact_mod_cast a
  have d : (Nat.sqrt n:ℝ)^2 ≤ n := by exact_mod_cast b
  have e : ((free sparse n).card:ℝ) ≤ Nat.sqrt n + 1 := by exact_mod_cast h n
  have u : (1:ℝ) ≤ Nat.sqrt n := by exact_mod_cast (show 1 ≤ Nat.sqrt n by omega)
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have g : 1 < (Nat.sqrt n:ℝ)*ε := by nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left d pos.le,
    mul_lt_mul_of_pos_right g (by linarith : (0:ℝ) < Nat.sqrt n)]
end
end DeepThought.SilentMask
