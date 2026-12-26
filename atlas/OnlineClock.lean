import TolerantReplay
namespace DeepThought.OnlineClock
open ContinuousHistory AutonomousTrace DyadicReplay TolerantReplay Finset
noncomputable section

def forecast (r : Output) : Output :=
  (r.1, r.1 ^^ r.2.2, r.2.2 ^^ (!bit r))

theorem phase (n : ℕ) : bit (trace (n+1)) = !(bit (trace n)) := by
  rw [alternating_bit,alternating_bit]
  by_cases h : n % 2 = 1
  · have g : (n+1) % 2 ≠ 1 := by omega
    simp [h,g]
  · have g : (n+1) % 2 = 1 := by omega
    simp [h,g]

theorem next_shape (n : ℕ) :
    trace (n+1) = ((trace (n+1)).1, (trace (n+1)).1 ^^ (trace n).2.2,
      (trace n).2.2 ^^ (!bit (trace n))) := by
  rw [← phase]
  unfold trace
  rw [clock,advance]
  simp [raw,ContinuousHistory.read,middle,move,step]

theorem exact (n : ℕ) : forecast (trace n) = trace (n+1) ↔ pulseAt n = false := by
  rw [← extract,diff]
  constructor
  · intro e
    have h : (trace n).1 = (trace (n+1)).1 :=
      by simpa only [forecast] using congrArg (fun r : Output => r.1) e
    simp [h]
  · intro h
    have e : (trace n).1 = (trace (n+1)).1 := by simpa using h
    exact (show forecast (trace n) = _ from by
      unfold forecast
      rw [e]
      exact (next_shape n).symm)

theorem single_miss (k t : ℕ) (lo : 2^k < t) (hi : t ≤ 2^k*2) :
    forecast (trace t) ≠ trace (t+1) ↔ t = 2^k*2 := by
  rw [Ne,exact]
  by_cases e : t = 2^k*2
  · rw [e,← pow_succ,at_power]; simp
  · rw [gap k t lo (by omega)]; simp [e]

variable {Y : Type} (update : Y → Output → Y) (guess : Y → Output → Bool)
  (seed : Y)

def memAt : ℕ → Y
  | 0 => seed
  | n+1 => update (memAt n) (trace n)

def correct (n : ℕ) :=
  guess (memAt update seed n) (trace n) = (trace (n+1)).1

def view (n : ℕ) := (memAt update seed n, (trace n).2)

theorem forward (i j : ℕ) (eq : view update seed i = view update seed j)
    (same : (trace i).1 = (trace j).1) (a : correct update guess seed i)
    (b : correct update guess seed j) :
    (trace (i+1)).1 = (trace (j+1)).1 ∧
    view update seed (i+1) = view update seed (j+1) := by
  have m : memAt update seed i = memAt update seed j := congrArg Prod.fst eq
  have r : trace i = trace j := Prod.ext same (congrArg (fun z : Y × Bool × Bool => z.2) eq)
  unfold correct at a b
  rw [m,r] at a
  have x := a.symm.trans b
  refine ⟨x,Prod.ext ?_ ?_⟩
  · simp only [view,memAt,m,r]
  · change (trace (i+1)).2 = (trace (j+1)).2
    rw [next_shape i,next_shape j]
    simp only [x,r]

theorem separate (k i j : ℕ) (lo : 2^k < i) (lt : i < j) (hi : j ≤ 2^k*2)
    (good : ∀ t, 2^k < t → t ≤ 2^k*2 → correct update guess seed t) :
    view update seed i ≠ view update seed j := by
  intro coll
  have extend (s : ℕ) (hs : j+s ≤ 2^k*2) :
      view update seed (i+s) = view update seed (j+s) := by
    induction s with
    | zero => exact coll
    | succ s ih =>
      exact (forward update guess seed _ _ (ih (by omega))
        ((constant_run k (i+s) (by omega) (by omega)).trans
         (constant_run k (j+s) (by omega) (by omega)).symm)
        (good _ (by omega) (by omega)) (good _ (by omega) (by omega))).2
  have h := extend (2^k*2-j) (by omega)
  rw [Nat.add_sub_of_le hi] at h
  let t := i+(2^k*2-j)
  have x := (forward update guess seed t (2^k*2) h
    (constant_run k t (by unfold t; omega) (by unfold t; omega))
    (good _ (by unfold t; omega) (by unfold t; omega))
    (good _ (by omega) le_rfl)).1
  exact opposite k _ _ (by unfold t; omega) (by unfold t; omega) (by omega) (by omega) x

theorem count (k : ℕ) :
    ((range (2^k+1)).filter (fun t => forecast (trace t) ≠ trace (t+1))).card = k+1 := by
  have e : (range (2^k+1)).filter (fun t => forecast (trace t) ≠ trace (t+1)) =
      (range (k+1)).image (fun j => 2^j) := by
    ext t
    rw [mem_filter,mem_range,mem_image]
    simp only [Ne,exact,pulseAt,decide_eq_false_iff_not,not_not,mem_range]
    constructor
    · rintro ⟨b,j,rfl⟩
      exact ⟨j,by
        by_contra! a
        have h := Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < j by omega)
        omega,rfl⟩
    · rintro ⟨j,b,rfl⟩
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
      exact ⟨by omega, j,rfl⟩
  rw [e,card_image_of_injective,card_range]
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective

variable [Fintype Y]

theorem necessary (k : ℕ)
    (good : ∀ t, 2^k < t → t ≤ 2^k*2 → correct update guess seed t) :
    2^k ≤ 4 * Fintype.card Y := by
  let f (i : Fin (2^k)) := view update seed (2^k+1+i.val)
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (separate update guess seed k (2^k+1+i.val) (2^k+1+j.val)
        (by omega) (by omega) (by omega) good e).elim
    · exact Fin.ext m
    · exact (separate update guess seed k (2^k+1+j.val) (2^k+1+i.val)
        (by omega) (by omega) (by omega) good e.symm).elim
  have h := Fintype.card_le_of_injective f inj
  simp [Fintype.card_prod] at h
  omega

theorem unavoidable (k : ℕ) (large : 4 * Fintype.card Y < 2^k) :
    ∃ t, 2^k < t ∧ t ≤ 2^k*2 ∧ ¬correct update guess seed t := by
  by_contra! h
  exact (not_le.mpr large) (necessary update guess seed k h)

theorem cumulative (b n : ℕ) (large : 4 * Fintype.card Y < 2^b) :
    n ≤ ((range (2^(b+n)+1)).filter (fun t =>
      guess (memAt update seed t) (trace t) ≠ (trace (t+1)).1)).card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+n by omega)
    obtain ⟨t,lo,hi,bad⟩ := unavoidable update guess seed (b+n) (lt_of_lt_of_le large big)
    let wrong := fun i => guess (memAt update seed i) (trace i) ≠ (trace (i+1)).1
    have strict : (range (2^(b+n)+1)).filter wrong ⊂
        (range (2^(b+n.succ)+1)).filter wrong := by
      rw [show b+n.succ = (b+n)+1 by omega,pow_succ]
      constructor
      · intro i e
        obtain ⟨u,v⟩ := mem_filter.mp e
        have := mem_range.mp u
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),v⟩
      · intro sub
        have h := sub (show t ∈ (range (2^(b+n)*2+1)).filter wrong from
          mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
        have := mem_range.mp (mem_filter.mp h).1
        omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card strict))

end
end DeepThought.OnlineClock
