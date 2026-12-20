import LagBand

namespace DeepThought.LagSpectrum
open DeepThought.LagBand
noncomputable section

def step (t s x : ℝ) := s + max (x-t) 0
def score (t : ℝ) (u : List ℝ) := (u.map (fun x => max (x-t) 0)).sum
def readout (t : ℝ) (w : List ℝ) := w.foldl (step t) 0

theorem undo (t s x : ℝ) : step t s x - max (x-t) 0 = s := by simp [step]

lemma scan (t s : ℝ) (w : List ℝ) : w.foldl (step t) s = s + score t w := by
  induction w generalizing s with
  | nil => simp [score]
  | cons a w ih => simp [ih, step, score, add_assoc]

lemma rest (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    score t (List.replicate m 0) = 0 := by
  simp [score, max_eq_right (neg_nonpos.mpr ht)]

lemma triple (x t : ℝ) (ht : 0 ≤ t) :
    max (-x-t) 0 + (max (0-t) 0 + max (x-t) 0) = max (|x|-t) 0 := by
  rw [zero_sub,max_eq_right (neg_nonpos.mpr ht),zero_add]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -x-t ≤ 0),zero_add]
  · rw [abs_of_nonpos h, max_eq_right (by linarith : x-t ≤ 0),add_zero]

lemma pulses (u : List ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score t (train u) = score t (u.map abs) := by
  induction u with
  | nil => simp [train,score]
  | cons a u ih =>
    rw [show train (a::u) = [-a,0,a] ++ train u by simp [train]]
    unfold score at *
    rw [List.map_append,List.sum_append,ih]
    simpa using triple a t ht

theorem spectrum (m : ℕ) (u : List ℝ) {t : ℝ} (ht : 0 ≤ t) :
    readout t (record m u) = score t (u.map abs) := by
  rw [readout,scan,zero_add,record,show ∀ a b, score t (a ++ b) = score t a + score t b
    from fun a b => by simp [score],rest _ ht,add_zero,pulses _ ht]

lemma nonneg (t : ℝ) (u : List ℝ) : 0 ≤ score t u := by
  unfold score
  exact List.sum_nonneg (by intro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _)

lemma upper (u : List ℝ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (u.take k).sum ≤ k*t + score t u := by
  induction k generalizing u with
  | zero => simpa using nonneg t u
  | succ k ih =>
    cases u with
    | nil => simp [score]; positivity
    | cons a u =>
      have h := ih u
      simp only [List.take_succ_cons,List.sum_cons,Nat.cast_succ]
      rw [show score t (a::u) = max (a-t) 0 + score t u by simp [score]]
      linarith [le_max_left (a-t) (0:ℝ)]

lemma quiet (u : List ℝ) (t : ℝ) (h : ∀ x ∈ u, x ≤ t) : score t u = 0 := by
  induction u with
  | nil => simp [score]
  | cons a u ih =>
    have e := ih (fun x hx => h x (by simp [hx]))
    unfold score at *
    simp [e,max_eq_right (sub_nonpos.mpr (h a (by simp)))]

lemma tight (u : List ℝ) (k : ℕ) (hs : u.Pairwise (· ≥ ·)) (hn : ∀ x ∈ u, 0 ≤ x) :
    ∃ t : ℝ, 0 ≤ t ∧ (t ∈ u ∨ t = 0) ∧ (u.take k).sum = k*t + score t u := by
  induction k generalizing u with
  | zero =>
    cases u with
    | nil => exact ⟨0,le_rfl,.inr rfl,by simp [score]⟩
    | cons a u =>
      refine ⟨a,hn a (by simp),.inl (by simp),?_⟩
      have h := (List.pairwise_cons.mp hs).1
      have e : score a (a::u) = 0 := quiet _ _ (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact le_rfl
        · exact h x hx)
      simp [e]
  | succ k ih =>
    cases u with
    | nil => exact ⟨0,le_rfl,.inr rfl,by simp [score]⟩
    | cons a u =>
      obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hs
      obtain ⟨t,ht,hm,he⟩ := ih u hu (fun x hx => hn x (by simp [hx]))
      have hta : t ≤ a := hm.elim (fun h => ha t h) (fun h => h ▸ hn a (by simp))
      refine ⟨t,ht,hm.imp_left (List.mem_cons_of_mem a),?_⟩
      rw [List.take_succ_cons,List.sum_cons,he,Nat.cast_succ,
        show score t (a::u) = a-t + score t u by simp [score,max_eq_left (sub_nonneg.mpr hta)]]
      ring

theorem topSum (u v : List ℝ) (k : ℕ) (ε : ℝ) (hs : v.Pairwise (· ≥ ·))
    (hn : ∀ x ∈ v, 0 ≤ x) (h : ∀ t : ℝ, 0 ≤ t → score t u ≤ score t v + ε) :
    (u.take k).sum ≤ (v.take k).sum + ε := by
  obtain ⟨t,ht,_,he⟩ := tight v k hs hn
  linarith [upper u k t ht,h t ht]

theorem stable (u v : List ℝ) (k : ℕ) (ε : ℝ)
    (su : u.Pairwise (· ≥ ·)) (sv : v.Pairwise (· ≥ ·))
    (nu : ∀ x ∈ u, 0 ≤ x) (nv : ∀ x ∈ v, 0 ≤ x)
    (h : ∀ t : ℝ, 0 ≤ t → |score t u - score t v| ≤ ε) :
    |((u.take (k+1)).sum - (u.take k).sum) -
     ((v.take (k+1)).sum - (v.take k).sum)| ≤ 2*ε := by
  have a (i : ℕ) := topSum u v i ε sv nv (by
    intro t ht
    linarith [(abs_le.mp (h t ht)).2])
  have b (i : ℕ) := topSum v u i ε su nu (by
    intro t ht
    linarith [(abs_le.mp (h t ht)).1])
  exact abs_le.mpr ⟨by linarith [a k,b (k+1)], by linarith [b k,a (k+1)]⟩

def minimumAt (grid : Set ℝ) (obs : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  t ∈ grid ∧ ∀ s ∈ grid, k*t + obs t ≤ k*s + obs s

theorem decode (u : List ℝ) (hs : u.Pairwise (· ≥ ·)) (grid : Set ℝ)
    (hg : ∀ t ∈ grid, 0 ≤ t) (hz : 0 ∈ grid) (hu : ∀ x ∈ u, x ∈ grid)
    (obs : ℝ → ℝ) (ε : ℝ) (noise : ∀ t ∈ grid, |obs t - score t u| ≤ ε)
    (k : ℕ) (t : ℝ) (ht : minimumAt grid obs k t) :
    |k*t + obs t - (u.take k).sum| ≤ ε := by
  obtain ⟨s,_,hm,he⟩ := tight u k hs (fun x hx => hg x (hu x hx))
  have mem : s ∈ grid := hm.elim (hu s) (fun h => h.symm ▸ hz)
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (noise t ht.1)).1, upper u k t (hg t ht.1)]
  · linarith [(abs_le.mp (noise s mem)).2,ht.2 s mem]

theorem noisyRank (u : List ℝ) (hs : u.Pairwise (· ≥ ·)) (grid : Set ℝ)
    (hg : ∀ t ∈ grid, 0 ≤ t) (hz : 0 ∈ grid) (hu : ∀ x ∈ u, x ∈ grid)
    (obs : ℝ → ℝ) (ε : ℝ) (noise : ∀ t ∈ grid, |obs t - score t u| ≤ ε)
    (k : ℕ) (t s : ℝ) (ht : minimumAt grid obs k t) (hs' : minimumAt grid obs (k+1) s) :
    |(((k+1 : ℕ) : ℝ)*s + obs s - (k*t + obs t)) -
      ((u.take (k+1)).sum - (u.take k).sum)| ≤ 2*ε := by
  obtain ⟨a,b⟩ := abs_le.mp (decode u hs grid hg hz hu obs ε noise k t ht)
  obtain ⟨c,d⟩ := abs_le.mp (decode u hs grid hg hz hu obs ε noise (k+1) s hs')
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sharp (ε : ℝ) (he : 0 < ε) (decoder : (ℝ → ℝ) → ℝ) :
    ∃ obs : ℝ → ℝ, ∃ a b : ℝ, 0 ≤ b ∧ b ≤ a ∧ a ≤ 8*ε ∧
      (∀ t : ℝ, 0 ≤ t → |obs t - score t [a,b]| ≤ ε) ∧ 2*ε ≤ |decoder obs - b| := by
  let u := [8*ε,2*ε]
  let v := [6*ε,6*ε]
  let obs := fun t => (score t u + score t v)/2
  have h (t : ℝ) : |score t u - score t v| ≤ 2*ε := by
    simp [score,u,v]
    rcases le_total t (2*ε) with h|h
    · rw [max_eq_left (by linarith : 0 ≤ 8*ε-t), max_eq_left (by linarith : 0 ≤ 2*ε-t),
          max_eq_left (by linarith : 0 ≤ 6*ε-t),abs_le]
      constructor <;> linarith
    rw [max_eq_right (by linarith : 2*ε-t ≤ 0)]
    rcases le_total t (6*ε) with g|g
    · rw [max_eq_left (by linarith : 0 ≤ 8*ε-t), max_eq_left (by linarith : 0 ≤ 6*ε-t),abs_le]
      constructor <;> linarith
    rw [max_eq_right (by linarith : 6*ε-t ≤ 0),add_zero,add_zero,sub_zero,
        abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith)
  refine ⟨obs,?_⟩
  by_cases hd : 4*ε ≤ decoder obs
  · refine ⟨8*ε,2*ε,by linarith,by linarith,le_rfl,?_,le_trans (by linarith) (le_abs_self _)⟩
    intro t _
    change |(score t u + score t v)/2 - score t u| ≤ ε
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h t)).1,(abs_le.mp (h t)).2]
  · refine ⟨6*ε,6*ε,by linarith,le_rfl,by linarith,?_,le_trans (by linarith) (neg_le_abs _)⟩
    intro t _
    change |(score t u + score t v)/2 - score t v| ≤ ε
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h t)).1,(abs_le.mp (h t)).2]

end
end DeepThought.LagSpectrum
