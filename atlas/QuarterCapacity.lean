import QuarterNoise
namespace DeepThought.QuarterCapacity
open DeepThought.QuarterCircle DeepThought.QuarterNoise Real
noncomputable section

def cost (k : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, k i

def compatible (c δ start : ℝ) (k : ℕ → ℕ) (Y : ℕ → M) (N : ℕ) (w : ℤ) :=
  ∃ a : ℕ → ℝ, a 0 = start ∧ a N = start + w*(2*π) ∧
    (∀ i ≤ N, fits c δ (Y i) (a i)) ∧
    ∀ i < N, |a (i+1)-a i| < ((k i:ℝ)+1)*π-2*δ

theorem advance {δ a b : ℝ} {m n : ℕ} (hd : 0 ≤ δ) (cap : 2*δ < π)
    (prev : a ≤ (m:ℝ)*(2*π)+2*δ)
    (diff : b-a < 2*(((n:ℝ)+1)*π-2*δ))
    (near : cos (2*δ) ≤ cos b) :
    b ≤ ((m+n:ℕ):ℝ)*(2*π)+2*δ := by
  let t := b-((m+n:ℕ):ℝ)*(2*π)
  suffices t ≤ 2*δ by unfold t at this; linarith
  by_cases neg : t ≤ 0
  · linarith
  have h : |t| < 2*π-2*δ := by
    rw [abs_of_pos (not_le.mp neg)]
    unfold t
    push_cast
    linarith
  have e : cos (2*δ) ≤ cos t := by rwa [show cos t = cos b from cos_sub_nat_mul_two_pi b (m+n)]
  exact (le_abs_self _).trans (noSkip (by positivity) cap h e)

variable {c δ start : ℝ} {k : ℕ → ℕ} {Y : ℕ → M} {N : ℕ} {w v : ℤ}

theorem span (hc : 0 < c) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (p : compatible c δ start k Y N w) (q : compatible c δ start k Y N v) :
    w-v ≤ (cost k N : ℤ) := by
  obtain ⟨a,a0,ae,fa,ma⟩ := p
  obtain ⟨b,b0,be,fb,mb⟩ := q
  have bound (i : ℕ) (hi : i ≤ N) :
      a i-b i ≤ (cost k i:ℝ)*(2*π)+2*δ := by
    induction i with
    | zero => simp [a0,b0,cost,hd]
    | succ i ih =>
      have e : cost k (i+1) = cost k i + k i := Finset.sum_range_succ k i
      rw [e]
      apply advance hd cap (ih (Nat.le_of_succ_le hi)) _ (close hc (fa _ hi) (fb _ hi))
      linarith [(abs_lt.mp (ma i hi)).2,(abs_lt.mp (mb i hi)).1]
  have e := bound N le_rfl
  rw [ae,be] at e
  by_contra! h
  have f : (cost k N:ℝ)+1 ≤ (w:ℝ)-v := by
    exact_mod_cast (show (cost k N:ℤ)+1 ≤ w-v by omega)
  linarith [mul_le_mul_of_nonneg_right f pi_pos.le,pi_pos]

theorem count (hc : 0 < c) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (S : Finset ℤ) (ok : ∀ w ∈ S, compatible c δ start k Y N w) :
    S.card ≤ cost k N + 1 := by
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  have h := span hc hd cap (ok _ (S.max'_mem ne)) (ok _ (S.min'_mem ne))
  have sub : S ⊆ Finset.Icc (S.min' ne) (S.max' ne) :=
    fun x hx => Finset.mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
  apply (Finset.card_le_card sub).trans
  rw [Int.card_Icc]
  omega

theorem decode (hc : 0 < c) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (p : compatible c δ start k Y N w) (q : compatible c δ start k Y N v)
    (residue : w % ((cost k N:ℤ)+1) = v % ((cost k N:ℤ)+1)) : w = v := by
  let L := (cost k N:ℤ)+1
  have pos : 0 < L := by unfold L; omega
  have a : w-v < L := by unfold L; linarith [span hc hd cap p q]
  have b : v-w < L := by unfold L; linarith [span hc hd cap q p]
  have r : w % L = v % L := residue
  have f := Int.emod_add_mul_ediv w L
  have g := Int.emod_add_mul_ediv v L
  rcases lt_trichotomy (w/L) (v/L) with h|h|h
  · have i : w/L+1 ≤ v/L := by omega
    linarith [mul_le_mul_of_nonneg_left i pos.le]
  · rw [h] at f
    linarith
  · have i : v/L+1 ≤ w/L := by omega
    linarith [mul_le_mul_of_nonneg_left i pos.le]

open DeepThought.QuarterSpeed

theorem exactSample (r δ t : ℝ) (hr : 0 ≤ r) (w : ℤ) :
    fits (r^2) δ (wheel r t) (t + w*(2*π)) := by
  obtain ⟨rows,p,q,d,_⟩ := wheelData r t
  refine ⟨wheel r t,rows,d.ge,⟨r,hr,?_,?_⟩,?_⟩
  · rwa [cos_add_int_mul_two_pi]
  · rwa [sin_add_int_mul_two_pi]
  · simp [QuarterSpeed.sq]
    positivity

def schedule (K : ℕ) (i : ℕ) := if i = 0 then K else 0

def returnAngle (K L : ℕ) (i : ℕ) : ℝ :=
  (i:ℝ)*((K:ℝ)*π/L) - (K:ℝ)*π

def observation (r : ℝ) (K L : ℕ) : ℕ → M
  | 0 => wheel r 0
  | i+1 => wheel r (returnAngle K L i)

theorem realize (r : ℝ) (hr : 0 ≤ r) (cap : 2*δ < π) (K L : ℕ)
    (pos : 0 < L) (slow : (K:ℝ)*π/L < π-2*δ) (w : ℤ) (lo : 0 ≤ w) (hi : w ≤ K) :
    compatible (r^2) δ 0 (schedule K) (observation r K L) (L+1) w := by
  let a : ℕ → ℝ
    | 0 => 0
    | i+1 => returnAngle K L i + w*(2*π)
  refine ⟨a,rfl,?_,?_,?_⟩
  · have pl : (0:ℝ) < L := by exact_mod_cast pos
    simp only [a,returnAngle,zero_add]
    rw [mul_div_cancel₀ _ pl.ne']
    ring
  · intro i _
    cases i with
    | zero => simpa [observation,a] using exactSample r δ 0 hr 0
    | succ i => exact exactSample r δ _ hr w
  · intro i _
    cases i with
    | zero =>
      have h : (w:ℝ) ≤ K := by exact_mod_cast hi
      have l : 0 ≤ (w:ℝ) := by exact_mod_cast lo
      simp only [a,returnAngle,Nat.cast_zero,zero_mul,sub_zero,schedule,ite_true]
      rw [abs_lt]
      constructor <;> linarith [mul_le_mul_of_nonneg_right h pi_pos.le,
        mul_nonneg l pi_pos.le]
    | succ i =>
      have d : a (i+1+1)-a (i+1) = (K:ℝ)*π/L := by
        simp only [a,returnAngle,Nat.cast_add,Nat.cast_one]
        ring
      rw [d,abs_of_nonneg (by positivity)]
      simpa [schedule] using slow

theorem sharp (r : ℝ) (hr : 0 < r) (hd : 0 ≤ δ) (cap : 2*δ < π) (K : ℕ) :
    ∃ (L : ℕ) (Y : ℕ → M), cost (schedule K) (L+1) = K ∧
      ∀ w : ℤ, compatible (r^2) δ 0 (schedule K) Y (L+1) w ↔ 0 ≤ w ∧ w ≤ K := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((K:ℝ)*π/(π-2*δ))
  have d : 0 < π-2*δ := by linarith
  have pl : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have pos : 0 < L := by exact_mod_cast pl
  have slow : (K:ℝ)*π/L < π-2*δ := by
    rw [div_lt_iff₀ pl,mul_comm (π-2*δ)]
    exact (div_lt_iff₀ d).mp hL
  have total : cost (schedule K) (L+1) = K := by simp [cost,schedule]
  refine ⟨L,observation r K L,total,fun w => ⟨?_,fun h =>
    realize r hr.le cap K L pos slow w h.1 h.2⟩⟩
  intro p
  have hc : 0 < r^2 := by positivity
  have a := span hc hd cap p (realize r hr.le cap K L pos slow 0 le_rfl (by simp))
  have b := span hc hd cap (realize r hr.le cap K L pos slow K (by simp) le_rfl) p
  rw [total] at a b
  omega

theorem necessary (r : ℝ) (hr : 0 < r) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (K : ℕ) {R : Type} [Fintype R]
    (encode : (ℕ → M) → ℕ → ℤ → R)
    (lossless : ∀ Y N i j, compatible (r^2) δ 0 (schedule K) Y N i →
      compatible (r^2) δ 0 (schedule K) Y N j →
      encode Y N i = encode Y N j → i = j) :
    K+1 ≤ Fintype.card R := by
  obtain ⟨L,Y,_,ok⟩ := sharp r hr hd cap K
  let f : Fin (K+1) → R := fun i => encode Y (L+1) i.val
  have good (i : Fin (K+1)) := (ok i.val).mpr (by omega)
  have inj : Function.Injective f := by
    intro i j h
    have e := lossless _ _ _ _ (good i) (good j) h
    omega
  simpa using Fintype.card_le_of_injective f inj

end
end DeepThought.QuarterCapacity
