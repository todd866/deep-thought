import PhaseCantor

namespace DeepThought.PhaseBurst
open DeepThought.PhaseBranch DeepThought.PhaseSilent DeepThought.PhaseDriver
open DeepThought.PhaseProbe DeepThought.PhaseWordFlow DeepThought.PhaseCantor
noncomputable section

def gap (w v : Word) (n : ℤ) := dist (sample (seed w) n) (sample (seed v) n)

theorem spread (w v : Word) (n : ℤ) : |line w n - line v n| ≤ 3/25 := by
  have a := (good w n).1
  have b := (good v n).1
  unfold safe at *
  rw [abs_le]
  constructor <;> linarith

theorem quiet {w v : Word} (n : ℤ) (h : w n = v n) : gap w v n ≤ 1/100 := by
  have a := abs_le.mp (spread w v (n-1))
  have b := abs_le.mp (spread w v (n+1))
  have c : |line w n - line v n| ≤ 1/250 := by
    rw [abs_le,(good w n).2,(good v n).2,h]
    unfold rule
    split <;> constructor <;> linarith
  rw [gap,sample,sample,seed,seed,blocks (good w),blocks (good v),Prod.dist_eq,max_le_iff]
  simp only [frame,left,side,Real.dist_eq,abs_le]
  rw [abs_le] at c
  constructor <;> constructor <;> linarith

def masked (w : Word) (s : Set ℤ) : Word := fun n => by
  classical
  exact if n ∈ s then !(w n) else w n

theorem schedule (w : Word) (s : Set ℤ) (n : ℤ) :
    (n ∈ s → 2/25 ≤ gap w (masked w s) n) ∧
    (n ∉ s → gap w (masked w s) n ≤ 1/100) := by
  constructor
  · intro h
    apply separation
    simp [masked,h]
  · intro h
    apply quiet
    simp [masked,h]

theorem distinguish (w : Word) (s : Set ℤ) (n : ℤ) (e : ℝ) (he : |e| ≤ 3/100) :
    9/200 < gap w (masked w s) n + e ↔ n ∈ s := by
  have a := schedule w s n
  rw [abs_le] at he
  constructor
  · intro h
    by_contra hn
    linarith [a.2 hn]
  · intro h
    linarith [a.1 h]

theorem neverMeet (w : Word) (s : Set ℤ) (hs : s.Nonempty) (n : ℤ) :
    0 < gap w (masked w s) n := by
  apply dist_pos.mpr
  intro h
  have e := PhaseProbe.injective ((update ^ (3*n)).injective h)
  obtain ⟨i,hi⟩ := hs
  have a := (schedule w s i).1 hi
  rw [gap,← e,dist_self] at a
  norm_num at a

theorem decay (w : Word) (s : Set ℤ) (n : ℤ) (k : ℕ)
    (h : ∀ i ∈ s, (k:ℤ) < |i-n|) : gap w (masked w s) n ≤ (1/16:ℝ)^k := by
  have same (i : ℤ) (hi : |i-n| ≤ (k:ℤ)) : w i = masked w s i := by
    have t : i ∉ s := fun j => (not_lt.mpr hi) (h i j)
    simp [masked,t]
  have a := agreement w (masked w s) k n (fun i hi => same i hi.le)
  have b := agreement w (masked w s) k (n-1) (fun i hi =>
    same i (by rw [abs_lt] at hi; rw [abs_le]; omega))
  rw [gap,sample,sample,seed,seed,blocks (good w),blocks (good (masked w s)),Prod.dist_eq,max_le_iff]
  refine ⟨?_,by simpa [frame,Real.dist_eq] using a⟩
  simp only [frame,left,side,Real.dist_eq]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [show 0 < (1/16:ℝ)^k by positivity]

theorem burst (w : Word) (i : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ n : ℤ, (k:ℤ) < |i-n| → 0 < gap w (masked w {i}) n ∧
      gap w (masked w {i}) n < ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/16:ℝ) < 1)
  refine ⟨k,fun n hn => ⟨neverMeet w _ (Set.singleton_nonempty i) n,?_⟩⟩
  exact lt_of_le_of_lt (decay w {i} n k (by simpa using hn)) hk

theorem arbitrarySchedule (w : Word) (s : Set ℤ) :
    ∃ v : Word, (∀ q, PhaseFuture.run q (seed w) = PhaseFuture.run q (seed v)) ∧
      ∀ e : ℤ → ℝ, (∀ n, |e n| ≤ 3/100) →
        {n | 9/200 < gap w v n + e n} = s := by
  refine ⟨masked w s,fun q => by rw [passive,passive],?_⟩
  intro e he
  exact Set.ext (fun n => distinguish w s n (e n) (he n))

end
end DeepThought.PhaseBurst
