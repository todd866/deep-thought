import MarkReach

/-! For a chain recurrent update, even a small change to a starting
point cannot change whether two records can collide at a common time.
The return times of the two memories need not be equal. -/
namespace DeepThought.MarkRecurrence
open MarkReach MarkExpansion Set
noncomputable section

variable {X : Type*} [MetricSpace X]

def visit (f : X → X) (r : ℝ) (x : X) := reach (fun _ => f) (fun _ => r) x

def Recurrent (f : X → X) : Prop :=
  ∀ x : X, ∀ e : ℝ, 0 < e → ∃ n : ℕ, 0 < n ∧ x ∈ visit f e x n

def Apart (f : X → X) (r : ℝ) (x y : X) :=
  ∀ n, Disjoint (visit f r x n) (visit f r y n)

variable {f : X → X} {e r : ℝ} {x y z : X} {n k : ℕ}

theorem append (ha : y ∈ visit f r x n) (hb : z ∈ visit f r y k) :
    z ∈ visit f r x (n+k) := by
  induction k generalizing z with
  | zero => exact (show z = y from hb).symm ▸ ha
  | succ k ih =>
    obtain ⟨w,hw,h⟩ := hb
    exact ⟨w,ih hw,h⟩

theorem repeat_loop (h : x ∈ visit f r x n) (k : ℕ) : x ∈ visit f r x (n*k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact rfl
  | succ k ih => rw [Nat.mul_succ]; exact append ih h

theorem relax (he : e ≤ r) (h : y ∈ visit f e x n) : y ∈ visit f r x n := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w,hw,h⟩ := h
    exact ⟨w,ih hw,lt_of_lt_of_le h he⟩

/-- Change just the final step of a tighter return loop. -/
theorem redirect (hn : 0 < n) (h : x ∈ visit f e x n) (hy : dist y x + e ≤ r) :
    y ∈ visit f r x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨w,hw,h⟩ := h
  change dist x (f w) < e at h
  exact ⟨w,relax (by linarith [dist_nonneg (x := y) (y := x)]) hw,
    lt_of_le_of_lt (dist_triangle y x (f w)) (by linarith)⟩

theorem advance (h : Apart f r x y) (ha : z ∈ visit f r x n)
    {w : X} (hb : w ∈ visit f r y n) : Apart f r z w := by
  intro k
  exact disjoint_left.mpr fun _ hp hq =>
    disjoint_left.mp (h (n+k)) (append ha hp) (append hb hq)

theorem swap (h : Apart f r x y) : Apart f r y x := fun n => (h n).symm

theorem nearby (recurs : Recurrent f) (h : Apart f r x y) (hz : dist z x < r) :
    Apart f r z y := by
  obtain ⟨n,hn,ha⟩ := recurs x (r-dist z x) (sub_pos.mpr hz)
  obtain ⟨k,hk,hb⟩ := recurs y r ((dist_nonneg).trans_lt hz)
  have a := redirect (Nat.mul_pos hn hk) (repeat_loop ha k)
    (y := z) (r := r) (by linarith)
  exact advance h a (by rw [Nat.mul_comm]; exact repeat_loop hb n)

theorem first (h : z ∈ visit f r x (n+1)) :
    ∃ u, dist u (f x) < r ∧ z ∈ visit f r u n := by
  induction n generalizing z with
  | zero =>
    obtain ⟨u,hu,hz⟩ := h
    change u = x at hu
    subst u
    exact ⟨z,hz,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,hz⟩ := h
    obtain ⟨u,d,hu⟩ := ih hw
    exact ⟨u,d,w,hu,hz⟩

theorem invariant (recurs : Recurrent f) (hr : 0 < r) :
    Apart f r (f x) (f y) ↔ Apart f r x y := by
  constructor
  · intro h n
    refine disjoint_left.mpr (fun z ha hb => ?_)
    cases n with
    | zero =>
      have e : x = y := (show z = x from ha).symm.trans (show z = y from hb)
      rw [← e] at h
      exact disjoint_left.mp (h 0) (show f x ∈ visit f r (f x) 0 from rfl) rfl
    | succ n =>
      obtain ⟨u,du,hu⟩ := first ha
      obtain ⟨v,dv,hv⟩ := first hb
      exact disjoint_left.mp (nearby recurs (swap (nearby recurs h du)) dv n) hv hu
  · intro h
    exact advance (n := 1) h ⟨x,rfl,by simpa⟩ ⟨y,rfl,by simpa⟩

end
end DeepThought.MarkRecurrence
