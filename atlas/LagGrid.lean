import LagSpectrum

namespace DeepThought.LagGrid
open DeepThought.LagSpectrum
noncomputable section

lemma rise (p : List ℝ) (a b : ℝ) (h : a ≤ b) :
    score a p - score b p ≤ p.length * (b-a) := by
  induction p with
  | nil => simp [score]
  | cons x p ih =>
    have hw : max (x-a) 0 ≤ max (x-b) 0 + (b-a) := by
      exact max_le (by linarith [le_max_left (x-b) (0:ℝ)])
        (by linarith [le_max_right (x-b) (0:ℝ)])
    unfold score at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith

lemma plateau (p : List ℝ) (a b : ℝ) (h : ∀ y ∈ p, b ≤ y) (hab : a ≤ b) :
    score a p - score b p = p.length * (b-a) := by
  induction p with
  | nil => simp [score]
  | cons x p ih =>
    have e := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    unfold score at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,
      max_eq_left (by linarith : 0 ≤ x-a),max_eq_left (by linarith : 0 ≤ x-b)]
    linarith

lemma mono (s : List ℝ) (a b : ℝ) (hab : a ≤ b) : score b s ≤ score a s := by
  induction s with
  | nil => simp [score]
  | cons x s ih =>
    unfold score at *
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (max_le_max (by linarith) le_rfl) ih

def high (obs : ℝ → ℝ) (k : ℕ) (a b : ℝ) :=
  (k + 1/2 : ℝ)*(b-a) ≤ obs a - obs b

theorem bracket (p s : List ℝ) (x a b ε : ℝ) (obs : ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (ha : |obs a - score a (p ++ x::s)| ≤ ε)
    (hb : |obs b - score b (p ++ x::s)| ≤ ε)
    (he : 4*ε < b-a) :
    (high obs p.length a b → a < x) ∧ (¬high obs p.length a b → x < b) := by
  have hab : a ≤ b := by linarith [(abs_nonneg _).trans ha]
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  have eq (t : ℝ) : score t (p ++ x::s) =
      score t p + (max (x-t) 0 + score t s) := by simp [score]
  rw [eq] at al au bl bu
  unfold high
  constructor
  · intro h
    by_contra! hx
    have z := quiet s a (fun y hy => (hs y hy).trans hx)
    have w := quiet s b (fun y hy => (hs y hy).trans (hx.trans hab))
    rw [max_eq_right (sub_nonpos.mpr hx),z] at au
    rw [max_eq_right (sub_nonpos.mpr (hx.trans hab)),w] at bl
    linarith [rise p a b hab]
  · intro h
    by_contra! hx
    rw [max_eq_left (sub_nonneg.mpr (hab.trans hx))] at al
    rw [max_eq_left (sub_nonneg.mpr hx)] at bu
    linarith [plateau p a b (fun y hy => hx.trans (hp y hy)) hab,mono s a b hab]

def locate (obs : ℝ → ℝ) (k : ℕ) (d : ℝ) : ℕ → ℝ → ℝ
  | 0, a => a
  | n+1, a => if (k+1/2 : ℝ)*d ≤ obs a - obs (a+d) then
      locate obs k d n (a+d) else a

theorem recover (p s : List ℝ) (x d ε : ℝ) (obs : ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (he : 4*ε < d) (n : ℕ) (a : ℝ) (lo : a ≤ x+d) (hi : x ≤ a+n*d)
    (noise : ∀ i : ℕ, i ≤ n →
      |obs (a+i*d) - score (a+i*d) (p ++ x::s)| ≤ ε) :
    |locate obs p.length d n a - x| ≤ d := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hi
    rw [locate,abs_le]
    constructor <;> linarith
  | succ n ih =>
    have q := bracket p s x a (a+d) ε obs hp hs
      (by simpa using noise 0 (by omega)) (by simpa using noise 1 (by omega)) (by linarith)
    unfold high at q
    rw [show a+d-a = d by ring] at q
    rw [locate]
    split
    · rename_i h
      apply ih (a+d) (by linarith [q.1 h]) (by rw [Nat.cast_succ] at hi; linarith)
      intro i hi'
      rw [show a+d+i*d = a+↑(i+1 : ℕ)*d by push_cast; ring]
      exact noise (i+1) (by omega)
    · rename_i h
      rw [abs_le]
      constructor <;> linarith [q.2 h]

def upperList (n : ℕ) (d b : ℝ) :=
  List.replicate (n+1) (2*d-b) ++ List.replicate n (0:ℝ)
def lowerList (n : ℕ) (d b : ℝ) :=
  List.replicate n (2*d) ++ List.replicate (n+1) b

theorem identical (n : ℕ) (d b : ℝ) (hb : 0 ≤ b) (hd : b ≤ d)
    (h : (n+1 : ℝ)*b = d) (i : ℕ) :
    score (i*d) (upperList n d b) = score (i*d) (lowerList n d b) := by
  simp only [score,upperList,lowerList,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_succ]
  have h0 : 0 ≤ d := hb.trans hd
  by_cases hi : i = 0
  · subst i
    simp only [Nat.cast_zero,zero_mul,sub_zero,max_eq_left hb,
      max_eq_left (by linarith : 0 ≤ 2*d-b),max_eq_left (by linarith : 0 ≤ 2*d),max_self]
    linarith
  by_cases hj : i = 1
  · subst i
    simp only [Nat.cast_one,one_mul,max_eq_left (by linarith : 0 ≤ 2*d-b-d),
      max_eq_right (by linarith : 0-d ≤ 0),max_eq_left (by linarith : 0 ≤ 2*d-d),
      max_eq_right (by linarith : b-d ≤ 0)]
    linarith
  · have hz : 2*d ≤ (i : ℝ)*d := by
      apply mul_le_mul_of_nonneg_right _ h0
      exact_mod_cast (by omega : 2 ≤ i)
    simp only [max_eq_right (by linarith : 2*d-b-↑i*d ≤ 0),
      max_eq_right (by linarith : 0-↑i*d ≤ 0),
      max_eq_right (by linarith : 2*d-↑i*d ≤ 0),
      max_eq_right (by linarith : b-↑i*d ≤ 0),mul_zero]

theorem lowerBound (n : ℕ) (d b : ℝ) (hb : 0 ≤ b) (hd : b ≤ d)
    (h : (n+1 : ℝ)*b = d) (estimate : (ℕ → ℝ) → ℝ) :
    d-b ≤ |estimate (fun i => score (i*d) (upperList n d b)) - (2*d-b)| ∨
    d-b ≤ |estimate (fun i => score (i*d) (lowerList n d b)) - b| := by
  rw [funext (identical n d b hb hd h)]
  generalize estimate _ = z
  rcases le_total z d with hl|hl
  · exact Or.inl (le_trans (by linarith) (neg_le_abs _))
  · exact Or.inr (le_trans (by linarith) (le_abs_self _))

def reported : ℕ → ℝ
  | 0 => 84
  | 1 => 50
  | 2 => 22
  | _ => 0

theorem boundary (i : ℕ) :
    |reported i - score (i*8) [21,21,21,21,0,0,0]| ≤ 2 ∧
    |reported i - score (i*8) [24,24,24,3,3,3,3]| ≤ 2 := by
  by_cases hi : i ≤ 2
  · interval_cases i <;> norm_num [reported,score,max_def]
  have h : (3 : ℝ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
  have e : reported i = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
    rw [hj,Nat.add_comm]
    rfl
  have a : score (i*8) [21,21,21,21,0,0,0] = 0 := by
    apply quiet
    intro y hy
    simp at hy
    rcases hy with rfl|rfl <;> linarith
  have b : score (i*8) [24,24,24,3,3,3,3] = 0 := by
    apply quiet
    intro y hy
    simp at hy
    rcases hy with rfl|rfl <;> linarith
  norm_num [a,b,e]

theorem cutoff (estimate : (ℕ → ℝ) → ℝ) :
    9 ≤ |estimate reported - 21| ∨ 9 ≤ |estimate reported - 3| := by
  rcases le_total (estimate reported) 12 with h|h
  · exact Or.inl (le_trans (by linarith) (neg_le_abs _))
  · exact Or.inr (le_trans (by linarith) (le_abs_self _))

end
end DeepThought.LagGrid
