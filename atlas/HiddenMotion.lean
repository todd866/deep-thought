import MicroController
namespace DeepThought.HiddenMotion
open DeepThought.AutoMirror
open scoped Classical
noncomputable section
variable {Y C : Type*} (d : Controller Y C) (y : Y) {n : ℕ}

def Still (i : ℕ) := d.K ((tick d)^[i] y) = (tick d)^[i] y
def SymmetricAt (s : ℕ → C) (i r : ℕ) := ∀ j ≤ r, s (i+j) = s (i-j)

theorem reflect (j : ℕ) :
    (tick d)^[j] (d.K ((tick d)^[j] y)) = d.K y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (tick d) j (d.K _),Function.iterate_succ_apply']
    simp only [tick,Function.comp_apply,d.k _,d.j _] at ih ⊢
    exact ih

theorem echo (i j : ℕ) (hj : j ≤ i) :
    signal d (d.K ((tick d)^[i] y)) j = signal d y (i-j) := by
  unfold signal
  conv_lhs => rw [show i = j+(i-j) by omega, Function.iterate_add_apply]
  rw [reflect,d.same]

theorem necessary (i r : ℕ) (hr : r ≤ i) (h : Still d y i) :
    SymmetricAt (signal d y) i r := by
  intro j hj
  rw [← echo d y i j (by omega),show d.K _ = _ from h]
  unfold signal
  rw [Nat.add_comm,Function.iterate_add_apply]

variable (w : ℕ → C)
local notation "M" => minimal w n
local notation "a₀" => start w n

theorem window_read (z : Windows w n) (j : Fin (n+1)) :
    signal M z j.val = z.val j := by
  change ((tick M)^[j.val] z).val 0 = _
  rw [read_at,zero_add,Fin.cast_val_eq_self]

theorem sharp (i : ℕ) (hi : n/2 ≤ i) :
    Still M a₀ i ↔ SymmetricAt (signal M a₀) i (n/2) := by
  refine ⟨necessary _ _ _ _ hi, fun h => ?_⟩
  let z := (tick M)^[i] a₀
  have small (j : Fin (n+1)) (hj : j.val ≤ n/2) : z.val (neg j) = z.val j := by
    change ((M).K z).val j = z.val j
    rw [← window_read w ((M).K z),← window_read w z]
    dsimp only [z]
    rw [echo _ _ _ _ (by omega),← h _ hj]
    unfold signal
    rw [Nat.add_comm i j.val,Function.iterate_add_apply]
  apply Subtype.ext
  funext j
  change z.val (neg j) = z.val j
  by_cases b : j.val ≤ n/2
  · exact small j b
  by_cases e : 2*j.val = n+1
  · have fix : neg j = j := by
      apply Fin.ext
      simp [neg,show j.val ≠ 0 by omega]
      omega
    rw [fix]
  have l : (neg j).val ≤ n/2 := by
    simp [neg,show j.val ≠ 0 by omega]
    omega
  simpa only [twice_neg] using (small (neg j) l).symm

def moves (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun t => ¬ Still d y (n/2+t)

def forced (s : ℕ → C) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun t => ¬ SymmetricAt s (n/2+t) (n/2)

theorem detection {s : ℕ → C} (sample : ∀ j ≤ n+2*(n/2), signal d y j = s j) :
    forced s n ⊆ moves d y n := by
  intro t ht
  obtain ⟨lt,asym⟩ := Finset.mem_filter.mp ht
  have le := Finset.mem_range.mp lt
  refine Finset.mem_filter.mpr ⟨lt,fun h => asym ?_⟩
  intro j hj
  rw [← sample _ (by omega),← sample _ (by omega)]
  exact necessary d y _ _ (by omega : n/2 ≤ n/2+t) h j hj

theorem tight : moves M a₀ n = forced (signal M a₀) n := by
  ext t
  simp only [moves,forced,Finset.mem_filter,sharp w (n := n) (n/2+t) (by omega)]

theorem minimum (sample : ∀ j ≤ n+2*(n/2), signal d y j = signal M a₀ j) :
    (moves M a₀ n).card ≤ (moves d y n).card := by
  rw [tight]
  exact Finset.card_le_card (detection d y sample)

theorem periodic_sample (j : ℕ) :
    signal M a₀ j = w (j%(n+1)) := by
  change ((tick M)^[j] a₀).val 0 = _
  rw [read_at,zero_add]
  simp [start,variants,Fin.val_natCast]

theorem finite_minimum (sample : ∀ j ≤ n+2*(n/2), signal d y j = w (j%(n+1))) :
    (moves M a₀ n).card ≤ (moves d y n).card :=
  minimum d y w fun j h => (sample j h).trans (periodic_sample w (n := n) j).symm


/-- A redundant reversible bit can move at every midpoint. -/
def doubled : Controller (Y × Bool) C where
  J z := (d.J z.1,!z.2)
  K z := (d.K z.1,!z.2)
  emit z := d.emit z.1
  j := by rintro ⟨x,b⟩; simp [d.j x]
  k := by rintro ⟨x,b⟩; simp [d.k x]
  same z := d.same z.1

theorem doubled_path (b : Bool) (i : ℕ) :
    (tick (doubled d))^[i] (y,b) = ((tick d)^[i] y,b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (tick d)]
    simp [tick,doubled]

theorem indistinguishable (b : Bool) (i : ℕ) :
    signal (doubled d) (y,b) i = signal d y i ∧ ¬ Still (doubled d) (y,b) i := by
  unfold signal Still
  rw [doubled_path]
  cases b <;> simp [doubled]

theorem maximum (b : Bool) (m : ℕ) :
    moves (doubled d) (y,b) m = Finset.range (m+1) := by
  ext t
  simp only [moves,Finset.mem_filter,(indistinguishable d y b (m/2+t)).2,not_false_eq_true,and_true]

end
end DeepThought.HiddenMotion
