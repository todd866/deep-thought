import PhaseRetention

namespace DeepThought.PhaseSyndrome
open DeepThought.PhaseFractal DeepThought.PhaseProbe DeepThought.PhaseWordFlow
open DeepThought.PhaseDriver DeepThought.PhaseSilent DeepThought.PhaseRetention
noncomputable section

variable {ι : Type} [Fintype ι]
abbrev Bit := ZMod 2
def digit (b : Bool) : Bit := if b then 1 else 0
def parity (x : ι → Word) (n : ℤ) := ∑ i, digit (x i n)
def sector (x : ι → Word) (b : Bit) := ∀ n, parity x n = b
def move (x : ι → Word) (n : ℤ) := fun i => offset (x i) n
def state (x : ι → Word) := fun i => seed (x i)
def read (p : ι → State) := ∑ i, digit (decide (7/20 ≤ (p i).2))

theorem conserved {x : ι → Word} {b : Bit} (h : sector x b) (n : ℤ) :
    sector (move x n) b := fun j => h (j+n)

theorem complete (x : ι → Word) (j : ι) (b : Bit) :
    ∃ y : ι → Word, sector y b ∧ ∀ i, i ≠ j → y i = x i := by
  classical
  let rest (n : ℤ) := ∑ i ∈ Finset.univ.erase j, digit (x i n)
  let z : Word := fun n => decide (b - rest n = 1)
  let y : ι → Word := fun i => if i = j then z else x i
  have same (i : ι) (hi : i ≠ j) : y i = x i := ite_eq_right hi
  refine ⟨y,?_,same⟩
  intro n
  have eq : ∀ a : Bit, digit (decide (a = 1)) = a := by decide
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have r : ∑ i ∈ Finset.univ.erase j, digit (y i n) = rest n := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [same i (Finset.mem_erase.mp hi).1]
  rw [r,show y j = z by simp [y]]
  exact (eq (b - rest n)) ▸ by simp

theorem noisy (x : ι → Word) (n : ℤ) (p : ι → State)
    (h : ∀ i, |(p i).2 - (sample (seed (x i)) n).2| < 1/25) :
    read p = parity x n := by
  apply Finset.sum_congr rfl
  intro i _
  have a := h i
  rw [sample,seed,blocks (good (x i)),frame] at a
  change |(p i).2 - line (x i) n| < 1/25 at a
  rw [abs_lt] at a
  have c := fast (good (x i)) n
  congr 1
  cases e : x i n
  · exact decide_eq_false (by linarith [c.2 e])
  · exact decide_eq_true (by linarith [c.1 e])

theorem retained {x : ι → Word} {b : Bit} (h : sector x b) (n : ℤ) :
    read (fun i => sample (seed (x i)) n) = b := by
  exact (noisy x n _ (fun i => by norm_num)).trans (h n)

def joinAt (x y : ι → Word) (k : ℕ) : ι → Word :=
  fun i n => if n < k then x i n else y i (n - 2*k)

theorem splice {x y : ι → Word} {b : Bit} (hx : sector x b) (hy : sector y b) (k : ℕ) :
    sector (joinAt x y k) b ∧
    dist (state (joinAt x y k)) (state x) ≤ 1/8*(1/63:ℝ)^k ∧
    dist (state (move (joinAt x y k) (2*k))) (state y) ≤ 1/8*(1/63:ℝ)^k := by
  refine ⟨?_,?_,?_⟩
  · intro n
    by_cases e : n < k
    · simpa only [parity,joinAt,e,ite_true] using hx n
    · simpa only [parity,joinAt,e,ite_false] using hy (n-2*k)
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    apply diameter
    funext j
    exact ite_eq_left (by omega : (j.val:ℤ)-k < k)
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    apply diameter
    funext j
    simp only [window,move,offset,joinAt,ite_eq_right (by omega : ¬ ((j.val:ℤ)-k+2*k < k)),
      add_sub_cancel_right]

def locked (ι : Type) [Fintype ι] := {p : ι → State | ∃ x b, sector x b ∧ state x = p}

theorem classification {α : Type} [MetricSpace α] (f : (ι → State) → α)
    (hc : ContinuousOn f (locked ι))
    (hf : ∀ x b, sector x b → f (state (move x 1)) = f (state x))
    {x y : ι → Word} {b : Bit} (hx : sector x b) (hy : sector y b) :
    f (state x) = f (state y) := by
  have steps (z : ι → Word) (hz : sector z b) (n : ℕ) :
      f (state (move z n)) = f (state z) := by
    induction n with
    | zero =>
      have a : move z (↑(0:ℕ)) = z := by funext i j; simp [move,offset]
      rw [a]
    | succ n ih =>
      have a : move z (↑(n+1:ℕ)) = move (move z n) 1 := by
        funext i j
        simp only [move,offset,Nat.cast_succ]
        congr 1
        omega
      rw [a,hf _ _ (conserved hz n),ih]
  by_contra ne
  have pos := half_pos (dist_pos.mpr ne)
  obtain ⟨r,hr,ar⟩ := Metric.continuousWithinAt_iff.mp (hc (state x) ⟨x,b,hx,rfl⟩) _ pos
  obtain ⟨s,hs,as'⟩ := Metric.continuousWithinAt_iff.mp (hc (state y) ⟨y,b,hy,rfl⟩) _ pos
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min hr hs) (by norm_num : (1/63:ℝ) < 1)
  obtain ⟨hz,a,c⟩ := splice hx hy k
  obtain ⟨p,q⟩ := lt_min_iff.mp hk
  have e := ar (show state (joinAt x y k) ∈ locked ι from ⟨_,b,hz,rfl⟩) (by linarith)
  have g := as' (show state (move (joinAt x y k) (2*k)) ∈ locked ι from
    ⟨_,b,conserved hz _,rfl⟩) (by linarith)
  rw [show (2:ℤ)*k = ↑(2*k : ℕ) by push_cast; rfl,steps _ hz] at g
  rw [dist_comm] at e
  linarith [dist_triangle (f (state x)) (f (state (joinAt x y k))) (f (state y))]

theorem fragile (x : ι → Word) (j : ι) (k : ℕ) (future : ℤ → Bit) :
    ∃ y : ι → Word, dist (state y) (state x) ≤ 1/8*(1/63:ℝ)^k ∧
      (∀ i, i ≠ j → y i = x i) ∧ (∀ i n, n < (k:ℤ) → y i n = x i n) ∧
      ∀ n : ℤ, (k:ℤ) ≤ n → read (fun i => sample (seed (y i)) n) = future n := by
  choose z hz same using fun n => complete x j (future n)
  let y : ι → Word := fun i n => if n < k then x i n else z n i n
  have past (i : ι) (n : ℤ) (hn : n < k) : y i n = x i n := ite_eq_left hn
  refine ⟨y,?_,?_,past,?_⟩
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    apply diameter
    funext a
    exact past i _ (by omega)
  · intro i hi
    funext n
    simp [y,same n i hi]
  · intro n hn
    rw [noisy y n _ (fun i => by norm_num)]
    simpa only [parity,y,ite_eq_right (not_lt.mpr hn)] using hz n n

theorem continuousRead : ContinuousOn (fun p : ι → State => (read p).val) (locked ι) := by
  rintro _ ⟨x,b,hx,rfl⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  refine ⟨1/25,by norm_num,?_⟩
  intro p _ hp
  have e (q : ι → State) (hq : dist q (state x) < 1/25) : read q = b := by
    refine (noisy x 0 q (fun i => ?_)).trans (hx 0)
    have t := lt_of_le_of_lt (dist_le_pi_dist q (state x) i) hq
    rw [Prod.dist_eq] at t
    simpa [sample,state,Real.dist_eq] using (max_lt_iff.mp t).2
  rw [e p hp,e _ (by simp),dist_self]
  exact he

end
end DeepThought.PhaseSyndrome
