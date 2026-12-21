import Mathlib
namespace DeepThought.BeatBarrier
open Finset
abbrev Grid (n : ℕ) := Fin n → Fin n → Bool
variable {n : ℕ}

def tr (x : Grid n) : Grid n := fun i j => x j i
def prev (i : Fin n) : Fin n := ⟨i.val-1,by omega⟩
def cuts (x : Fin n → Bool) := univ.filter fun i => x (prev i) ≠ x i
def across (x : Grid n) := ∑ i, (cuts (x i)).card
def energy (x : Grid n) := across x + across (tr x)
def full (x : Fin n → Bool) := ∀ j, x j = true
def crowded (x : Grid n) := ∀ i, ∃ j, x i j = true
def safe (x : Grid n) := ∀ i, full (x i) → ∀ r, r ≠ i → ∀ j, x r j = false
def Step (x y : Grid n) := ∃ i j, ∀ r c, r ≠ i ∨ c ≠ j → x r c = y r c

theorem flat {x : Fin n → Bool} (z : (cuts x).card = 0) (i j : Fin n) :
    x i = x j := by
  have e (a : Fin n) : x (prev a) = x a := by
    by_contra ne
    have : a ∈ cuts x := by simp [cuts,ne]
    rw [card_eq_zero.mp z] at this
    simp at this
  have p : 0 < n := Nat.zero_lt_of_lt i.isLt
  have r (a : Fin n) : x a = x ⟨0,p⟩ := by
    induction a using (measure fun a : Fin n => a.val).wf.induction with
    | h a ih =>
      by_cases h : a.val = 0
      · rw [show a = ⟨0,p⟩ by ext; exact h]
      rw [← e a]; apply ih; change a.val-1 < a.val; omega
  exact (r i).trans (r j).symm

theorem many {x : Grid n} (c : crowded x) (no : ∀ i, ¬full (x i)) :
    n ≤ across x := by
  have h (i : Fin n) : 1 ≤ (cuts (x i)).card := by
    by_contra! small
    obtain ⟨j,e⟩ := c i
    exact no i (fun k => (flat (by omega) k j).trans e)
  simpa [across] using sum_le_sum (s:=univ) (fun i _ => h i)

theorem other (hn : 2 ≤ n) (i : Fin n) : ∃ j, j ≠ i := by
  by_cases e : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp at this; omega⟩
  exact ⟨⟨0,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp at this; omega⟩


theorem third (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! bad
  have g (k : Fin n) : k.val = i.val ∨ k.val = j.val := by
    by_cases e : k = i
    · exact .inl (by rw [e])
    · exact .inr (by rw [bad k e])
  have a := g ⟨0,by omega⟩
  have b := g ⟨1,by omega⟩
  have c := g ⟨2,by omega⟩
  simp only at a b c
  omega

theorem turn {x y : Grid n} (step : Step x y) : Step (tr x) (tr y) := by
  obtain ⟨i,j,e⟩ := step
  exact ⟨j,i,fun r c h => e c r h.symm⟩

private theorem before (hn : 3 ≤ n) {x y : Grid n} (step : Step x y) (s : safe x)
    {i j} (row : full (y i)) (col : full (tr y j)) : n ≤ across x := by
  obtain ⟨r,c,e⟩ := step
  have no (a : Fin n) : ¬ full (x a) := by
    intro h
    obtain ⟨k,ka,kr⟩ := third hn a r
    have u := (e k j (.inl kr)).trans (col k)
    rw [s a h k ka] at u
    contradiction
  have ir : i = r := by
    by_contra ne
    exact no i (fun b => (e i b (.inl ne)).trans (row b))
  apply many _ no
  intro a
  by_cases ar : a = r
  · obtain ⟨d,ne⟩ := other (by omega) c
    exact ⟨d,(e a d (.inr ne)).trans (by rw [ar,← ir]; exact row d)⟩
  exact ⟨j,(e a j (.inl ar)).trans (col a)⟩

theorem stays (hn : 3 ≤ n) {x y : Grid n} (step : Step x y)
    (sx : safe x) (tx : safe (tr x)) (lo : energy x ≤ n) (hi : energy y ≤ n) :
    safe y := by
  intro i row r ri j
  have no (k : Fin n) : ¬full (tr y k) := by
    intro col
    have a := before hn step sx row col
    have b := before hn (turn step) tx col (i:=k) (j:=i) row
    unfold energy at lo; omega
  have bound := many (x:=tr y) (fun k => ⟨i,row k⟩) no
  have z : across y = 0 := by unfold energy at hi; omega
  have f : (cuts (y r)).card = 0 := by
    have a : (cuts (y r)).card ≤ across y :=
      single_le_sum (f:=fun k => (cuts (y k)).card) (fun _ _ => Nat.zero_le _) (mem_univ r)
    omega
  obtain ⟨u,v,e⟩ := step
  obtain ⟨w,wv⟩ := other (by omega) v
  have xr : x r w = y r j := (e r w (.inr wv)).trans (flat f w j)
  have xi := (e i w (.inr wv)).trans (row w)
  by_contra ne
  have yr : full (y r) := fun k => (flat f k j).trans (by cases h : y r j <;> simp_all)
  by_cases a : i = u
  · have h : full (x r) := fun k => (e r k (.inl (by omega))).trans (yr k)
    rw [sx r h i ri.symm] at xi; contradiction
  · have h : full (x i) := fun k => (e i k (.inl a)).trans (row k)
    rw [sx i h r ri] at xr; exact ne xr.symm

theorem barrier (hn : 3 ≤ n) (path : ℕ → Grid n) (T : ℕ)
    (start : path 0 = fun _ _ => false) (finish : path T = fun _ _ => true)
    (moves : ∀ t < T, Step (path t) (path (t+1))) :
    ∃ t ≤ T, n+1 ≤ energy (path t) := by
  by_contra! low
  have inv (t : ℕ) (ht : t ≤ T) : safe (path t) ∧ safe (tr (path t)) := by
    induction t with
    | zero =>
      have i : Fin n := ⟨0,by omega⟩
      rw [start]
      constructor <;> intro j h <;> have := h i <;> contradiction
    | succ t ih =>
      obtain ⟨s,u⟩ := ih (by omega)
      have a := moves t ht
      have b : energy (path t) ≤ n := by have := low t (by omega); omega
      have c : energy (path (t+1)) ≤ n := by have := low _ ht; omega
      refine ⟨stays hn a s u b c,stays hn (turn a) u s ?_ ?_⟩
      · unfold energy at b ⊢; rw [Nat.add_comm]; exact b
      · unfold energy at c ⊢; rw [Nat.add_comm]; exact c
  have h := (inv T le_rfl).1
  rw [finish] at h
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,ne⟩ := other (by omega) i
  exact Bool.noConfusion (h i (fun _ => rfl) j ne i)

def sweep (n t : ℕ) : Grid n := fun i j => decide (n*i.val+j.val < t)

private theorem ordered {x : Fin n → Bool}
    (h : ∀ i j, i ≤ j → x j = true → x i = true) : (cuts x).card ≤ 1 := by
  have pair (i : Fin n) (hi : i ∈ cuts x) : x (prev i) = true ∧ x i = false := by
    have e := (mem_filter.mp hi).2
    have u := h (prev i) i (by change i.val-1 ≤ i.val; omega)
    cases a : x (prev i) <;> cases b : x i <;> simp_all
  have le (i j : Fin n) (hi : i ∈ cuts x) (hj : j ∈ cuts x) : j ≤ i := by
    by_contra! lt
    have v := h i (prev j) (by change i.val ≤ j.val-1; omega) (pair j hj).1
    simp [(pair i hi).2] at v
  exact card_le_one.mpr fun i hi j hj => le_antisymm (le j i hj hi) (le i j hi hj)

private theorem index {i j : Fin n} (lt : i < j) (a b : Fin n) :
    n*i.val+a.val < n*j.val+b.val := by
  have h := Nat.mul_le_mul_left n (show i.val+1 ≤ j.val from lt)
  rw [Nat.mul_succ] at h
  omega

theorem upper (n t : ℕ) : energy (sweep n t) ≤ n+1 := by
  have vert : across (tr (sweep n t)) ≤ n := by
    have h (i : Fin n) : (cuts (tr (sweep n t) i)).card ≤ 1 := by
      apply ordered
      intro a b le
      have := Nat.mul_le_mul_left n (show a.val ≤ b.val from le)
      simp only [tr,sweep,decide_eq_true_eq]; omega
    simpa [across] using sum_le_sum (s:=univ) (fun i _ => h i)
  have hor : across (sweep n t) ≤ 1 := by
    have hit (i : Fin n) (h : (cuts (sweep n t i)).card ≠ 0) :
        ∃ j : Fin n, n*i.val+j.val = t := by
      obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have e := (mem_filter.mp hj).2
      refine ⟨j,?_⟩
      by_contra ne
      apply e
      by_cases l : n*i.val+j.val < t
      · simp [prev,sweep,l,show n*i.val+(j.val-1) < t by omega]
      · simp [prev,sweep,l,show ¬n*i.val+(j.val-1) < t by omega]
    by_cases some : ∃ i, (cuts (sweep n t i)).card ≠ 0
    · obtain ⟨i,hi⟩ := some
      obtain ⟨j,e⟩ := hit i hi
      unfold across
      rw [sum_eq_single i]
      · apply ordered; intro a b le; simp only [sweep,decide_eq_true_eq]; omega
      · intro r _ ne
        by_contra h
        obtain ⟨s,v⟩ := hit r h
        rcases lt_or_gt_of_ne ne with l|l
        · have := index l s j; omega
        · have := index l j s; omega
      · simp
    · push Not at some
      simp [across,some]
  unfold energy; omega

theorem realised (n : ℕ) :
    sweep n 0 = (fun _ _ => false) ∧ sweep n (n*n) = (fun _ _ => true) ∧
    ∀ t < n*n, Step (sweep n t) (sweep n (t+1)) := by
  refine ⟨by funext i j; simp [sweep],?_,?_⟩
  · funext i j
    have a := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ] at a
    simp [sweep,show n*i.val+j.val < n*n by omega]
  · intro t lt
    have pos : 0 < n := by
      by_contra! e
      have : n = 0 := by omega
      simp [this] at lt
    let i : Fin n := ⟨t/n,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩
    let j : Fin n := ⟨t%n,Nat.mod_lt _ pos⟩
    have e : n*i.val+j.val = t := by
      rw [Nat.add_comm]; exact Nat.mod_add_div _ _
    refine ⟨i,j,fun r c ne => ?_⟩
    have diff : n*r.val+c.val ≠ t := by
      rcases lt_trichotomy r i with l|l|l
      · have := index l c j; omega
      · subst r; simp at ne; omega
      · have := index l j c; omega
    by_cases h : n*r.val+c.val < t
    · simp [sweep,h,show n*r.val+c.val < t+1 by omega]
    · simp [sweep,h,show ¬ n*r.val+c.val < t+1 by omega]

theorem lineSweep (n t : ℕ) :
    (cuts (fun i : Fin n => decide (i.val < t))).card ≤ 1 := by
  apply ordered
  intro a b le; simp only [decide_eq_true_eq]; omega

theorem lineBarrier (hn : 2 ≤ n) (path : ℕ → Fin n → Bool) (T : ℕ)
    (start : path 0 = fun _ => false) (finish : path T = fun _ => true)
    (moves : ∀ t < T, ∃ i, ∀ j, j ≠ i → path t j = path (t+1) j) :
    ∃ t ≤ T, 1 ≤ (cuts (path t)).card := by
  by_contra! low
  have inv (t : ℕ) (ht : t ≤ T) : ∀ j, path t j = false := by
    induction t with
    | zero => simp [start]
    | succ t ih =>
      obtain ⟨i,e⟩ := moves t ht
      obtain ⟨k,ne⟩ := other hn i
      intro j
      have z : (cuts (path (t+1))).card = 0 := by have := low _ ht; omega
      rw [flat z j k,← e k ne,ih (by omega)]
  have h := inv T le_rfl ⟨0,by omega⟩
  simp [finish] at h
end DeepThought.BeatBarrier
