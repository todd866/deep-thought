import LagGrid

namespace DeepThought.LagStairs
open DeepThought.LagGrid DeepThought.LagSpectrum
noncomputable section

def scanRank (obs : ℝ → ℝ) (k : ℕ) (d w : ℝ) : ℕ → ℝ → ℝ
  | 0, a => a+(w-d)/2
  | n+1, a => if (k+1/2 : ℝ)*w ≤ obs a - obs (a+w) then
      scanRank obs k d w n (a+d) else a+(w-d)/2

theorem recover (p s : List ℝ) (x d w ε : ℝ) (obs : ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (he : 4*ε < w) (n : ℕ) (a : ℝ) (lo : a-d ≤ x) (hi : x ≤ a+n*d+w)
    (noise : ∀ i : ℕ, i < n →
      |obs (a+i*d) - score (a+i*d) (p ++ x::s)| ≤ ε ∧
      |obs (a+i*d+w) - score (a+i*d+w) (p ++ x::s)| ≤ ε) :
    |scanRank obs p.length d w n a - x| ≤ (w+d)/2 := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hi
    rw [scanRank,abs_le]
    constructor <;> linarith
  | succ n ih =>
    have h := noise 0 (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at h
    have q := bracket p s x a (a+w) ε obs hp hs h.1 h.2 (by linarith)
    unfold high at q
    rw [show a+w-a = w by ring] at q
    rw [scanRank]
    split
    · rename_i hh
      apply ih (a+d) (by linarith [q.1 hh]) (by rw [Nat.cast_succ] at hi; linarith)
      intro i hi'
      rw [show a+d+i*d = a+↑(i+1 : ℕ)*d by push_cast; ring]
      exact noise (i+1) (by omega)
    · rename_i hh
      rw [abs_le]
      constructor <;> linarith [q.2 hh]

def left (n : ℕ) (L b : ℝ) :=
  List.replicate (n+1) (L-b) ++ List.replicate n (0:ℝ)
def right (n : ℕ) (L b : ℝ) :=
  List.replicate n L ++ List.replicate (n+1) b

lemma difference (n : ℕ) (L b t : ℝ) (h : (n+1 : ℝ)*b = L/2)
    (hb : 0 ≤ b) (hl : b ≤ L-b) (ht : 0 ≤ t) (hg : t = 0 ∨ b ≤ t)
    (hr : L ≤ t ∨ t ≤ L-b) :
    score t (left n L b) - score t (right n L b) =
      if t = 0 ∨ L ≤ t then 0 else L/2-t := by
  simp only [score,left,right,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_succ]
  by_cases hz : t = 0
  · rw [ite_eq_left (Or.inl hz)]
    subst t
    simp only [sub_zero, max_eq_left hb, max_eq_left (by linarith : 0 ≤ L-b),
      max_eq_left (by linarith : 0 ≤ L),max_self]
    linarith
  by_cases hx : L ≤ t
  · rw [ite_eq_left (Or.inr hx)]
    simp only [max_eq_right (by linarith : L-b-t ≤ 0),max_eq_right (by linarith : 0-t ≤ 0),
      max_eq_right (by linarith : L-t ≤ 0),max_eq_right (by linarith : b-t ≤ 0),mul_zero]
    ring
  have h1 := hg.resolve_left hz
  have h2 := hr.resolve_left hx
  rw [ite_eq_right (not_or.mpr ⟨hz,hx⟩)]
  simp only [max_eq_left (by linarith : 0 ≤ L-b-t),max_eq_right (by linarith : 0-t ≤ 0),
    max_eq_left (by linarith : 0 ≤ L-t),max_eq_right (by linarith : b-t ≤ 0)]
  linarith

theorem ambiguity (n j : ℕ) (d b ε : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (hu : b ≤ d) (h : (n+1 : ℝ)*b = j*d/2) (he : 0 ≤ ε) (hw : j*d ≤ 4*ε+2*d)
    (i : ℕ) :
    |score (i*d) (left n (j*d) b) - score (i*d) (right n (j*d) b)| ≤ 2*ε := by
  have hg : i*d = 0 ∨ d ≤ i*d := by
    by_cases hi : i = 0
    · left; simp [hi]
    right
    exact le_mul_of_one_le_left hd.le (by exact_mod_cast (by omega : 1 ≤ i))
  have hr : j*d ≤ i*d ∨ i*d ≤ j*d-d := by
    rcases le_or_gt j i with hji|hji
    · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hji) hd.le
    right
    have hle : (↑i+1 : ℝ) ≤ j := by exact_mod_cast (by omega : i+1 ≤ j)
    linarith [mul_le_mul_of_nonneg_right hle hd.le]
  have hl : b ≤ j*d-b := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb]
  rw [difference n (j*d) b (i*d) h hb hl (by positivity)
    (hg.imp_right (fun e => hu.trans e)) (hr.imp_right (by intro e; linarith))]
  split
  · rw [abs_zero]; linarith
  · rename_i hn
    obtain ⟨hz,hx⟩ := not_or.mp hn
    rw [abs_le]
    constructor <;> linarith [hg.resolve_left hz,hr.resolve_left hx]

def fits (obs : ℕ → ℝ) (u : List ℝ) (d ε : ℝ) :=
  ∀ i : ℕ, |obs i - score (i*d) u| ≤ ε

theorem lower (j : ℕ) (d ε R : ℝ) (hd : 0 < d) (he : 0 ≤ ε)
    (hw : j*d ≤ 4*ε+2*d) (hR : R < j*d/2) (hj : 0 < j)
    (decoder : ℕ → (ℕ → ℝ) → ℝ) :
    ∃ (n : ℕ) (b : ℝ) (obs : ℕ → ℝ), 0 < b ∧ b ≤ j*d-b ∧
      fits obs (left n (j*d) b) d ε ∧ fits obs (right n (j*d) b) d ε ∧
      (R < |decoder n obs - (j*d-b)| ∨ R < |decoder n obs - b|) := by
  let L : ℝ := j*d
  have hL : 0 < L := by unfold L; positivity
  have hδ : 0 < min d (L/2-R) := lt_min hd (sub_pos.mpr hR)
  obtain ⟨n,hn⟩ := exists_nat_gt ((L/2) / min d (L/2-R))
  let b := (L/2) / (n+1 : ℝ)
  have hb : 0 < b := by unfold b; positivity
  have H : b < min d (L/2-R) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    linarith [(div_lt_iff₀ hδ).mp hn]
  obtain ⟨hu,ht⟩ := lt_min_iff.mp H
  have eq : (n+1 : ℝ)*b = L/2 := by unfold b; field_simp
  have hl : b ≤ L-b := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb.le]
  let obs := fun i : ℕ => (score (i*d) (left n L b) + score (i*d) (right n L b))/2
  refine ⟨n,b,obs,hb,hl,?_,?_,?_⟩
  · intro i
    obtain ⟨a,c⟩ := abs_le.mp (ambiguity n j d b ε hd hb.le hu.le eq he hw i)
    unfold obs L
    rw [abs_le]
    constructor <;> linarith
  · intro i
    obtain ⟨a,c⟩ := abs_le.mp (ambiguity n j d b ε hd hb.le hu.le eq he hw i)
    unfold obs L
    rw [abs_le]
    constructor <;> linarith
  · change R < |decoder n obs - (L-b)| ∨ R < |decoder n obs - b|
    rcases le_total (decoder n obs) (L/2) with a|a
    · exact Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    · exact Or.inr (lt_of_lt_of_le (by linarith) (le_abs_self _))

def estimate (N m k : ℕ) (d : ℝ) (obs : ℝ → ℝ) :=
  if N ≤ m+2 then N*d/2 else scanRank obs k d ((m+1 : ℝ)*d) (N-m) 0

theorem upperGrid (N m : ℕ) (p s : List ℝ) (x d ε : ℝ) (obs : ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (hd : 0 < d) (lo : 0 ≤ x) (hi : x ≤ N*d) (hw : 4*ε < (m+1 : ℝ)*d)
    (noise : ∀ i : ℕ, i ≤ N → |obs (i*d) - score (i*d) (p ++ x::s)| ≤ ε) :
    |estimate N m p.length d obs - x| ≤ (↑(min N (m+2)) : ℝ)*d/2 := by
  unfold estimate
  split
  · rename_i h
    rw [min_eq_left h,abs_le]
    constructor <;> linarith
  · rename_i h
    rw [min_eq_right (by omega : m+2 ≤ N)]
    have e : (↑(m+2 : ℕ) : ℝ)*d/2 = ((m+1 : ℝ)*d+d)/2 := by push_cast; ring
    rw [e]
    apply recover p s x d _ ε obs hp hs hw _ 0 (by linarith)
    · rw [Nat.cast_sub (by omega : m ≤ N)]
      linarith
    intro i hI
    rw [zero_add,show i*d+(m+1 : ℝ)*d = ↑(i+m+1 : ℕ)*d by push_cast; ring]
    exact ⟨noise i (by omega), noise (i+m+1) (by omega)⟩

theorem lowerGrid (N m : ℕ) (d ε R : ℝ) (hN : 0 < N) (hd : 0 < d)
    (hw : m*d ≤ 4*ε) (hR : R < (↑(min N (m+2)) : ℝ)*d/2)
    (decoder : ℕ → (ℕ → ℝ) → ℝ) :
    let L := (↑(min N (m+2)) : ℝ)*d
    ∃ (n : ℕ) (b : ℝ) (obs : ℕ → ℝ), 0 < b ∧ b ≤ L-b ∧
      fits obs (left n L b) d ε ∧ fits obs (right n L b) d ε ∧
      (R < |decoder n obs - (L-b)| ∨ R < |decoder n obs - b|) := by
  have hle : (↑(min N (m+2)) : ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast min_le_right N (m+2)
  apply lower _ d ε R hd _ _ hR (by omega) decoder
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd.le]
  · linarith [mul_le_mul_of_nonneg_right hle hd.le]

end
end DeepThought.LagStairs
