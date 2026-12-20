import PhaseSequence

namespace DeepThought.PhaseOrder
open DeepThought.PhaseThree (Word row rowRange grid nonlinear nonlinearRange)
open DeepThought.PhaseSequence (safe follow)
open DeepThought.PhasePacking (quantise centre sign)
noncomputable section

def gate (u : Word) := (nonlinear u).1
def probe (b : Bool) := row 0 (1/2) (if b then 1/2 else -1/2)
def policy (f : ℝ → Bool) (y : ℝ) := probe (f y)

theorem ranges : (∀ u, |gate u| ≤ 1) ∧ ∀ b u, |probe b u| ≤ 1 := by
  refine ⟨fun u => (nonlinearRange u).1,?_⟩
  intro b
  apply rowRange.mpr
  cases b <;> norm_num

theorem scaled (b : Bool) (u : Word) : (follow b u : ℝ) = 2*probe b u := by
  rcases u with ⟨a,x,y⟩
  cases x <;> cases y <;> cases b <;>
    norm_num [probe,row,sign,follow,DeepThought.PhaseSequence.s]

theorem ceiling (F : Word → ℝ) (G : ℝ → Word → ℝ)
    (h : ∀ u, |F u| ≤ 1) (g : ∀ y u, |G y u| ≤ 1)
    (r : ℝ) (hr : 1/2 ≤ r) : ¬safe F G r := by
  intro ok
  choose k hk using fun u => quantise 2 (by decide) (F u) (h u)
  let y := fun u => centre 2 (k u)
  choose l hl using fun u => quantise 2 (by decide) (G (y u) u) (g (y u) u)
  have p (u : Word) : |F u-y u| ≤ r := (hk u).trans (by norm_num; exact hr)
  have q (u : Word) : |G (y u) u-centre 2 (l u)| ≤ r := (hl u).trans (by norm_num; exact hr)
  have inj : Function.Injective (fun u => (k u,l u)) := by
    intro u v e
    simp only [Prod.mk.injEq] at e
    have eq : y u = y v := congrArg (centre 2) e.1
    exact ok u v _ _ (p u) (by rw [eq]; exact p v) (q u) (by rw [eq,e.2]; exact q v)
  have m := Fintype.card_le_of_injective _ inj
  norm_num [Word] at m

/-- The middle level is deliberately unconstrained. -/
def correct (f : ℝ → Bool) (r : ℝ) :=
  ∀ y, (|-1-y| ≤ r → f y = false) ∧ (|1-y| ≤ r → f y = true)

theorem necessary (f : ℝ → Bool) (r : ℝ) (h : safe gate (policy f) r) :
    correct f r := by
  intro y
  constructor
  · intro e
    by_contra! b
    have t := h (false,true,false) (false,false,true) y 0
    norm_num [gate,nonlinear,grid,policy,b,probe,row,sign] at t
    have hr := le_trans (abs_nonneg _) e
    exact (not_lt.mpr hr) (t e hr)
  · intro e
    by_contra! b
    have t := h (true,false,false) (true,true,true) y 0
    norm_num [gate,nonlinear,grid,policy,b,probe,row,sign] at t
    have hr := le_trans (abs_nonneg _) e
    exact (not_lt.mpr hr) (t e hr)

set_option maxHeartbeats 900000 in
theorem unique (u v : Word) (b : Bool)
    (x : (grid u).1 = (grid v).1)
    (l : (grid u).1 = -1 → b = false) (p : (grid u).1 = 1 → b = true)
    (e : |follow b u - follow b v| < 2) : u = v := by
  have t : ∀ (u v : Word) (b : Bool),
      (grid u).1 = (grid v).1 →
      (grid u).1 ≠ (if b then -1 else 1) →
      |follow b u - follow b v| < 2 → u = v := by decide
  apply t u v b x _ e
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> intro h
  · exact Bool.false_ne_true (p h)
  · exact Bool.false_ne_true (l h).symm

theorem criterion (f : ℝ → Bool) (r : ℝ) :
    safe gate (policy f) r ↔ r < 1/2 ∧ correct f r := by
  constructor
  · intro ok
    exact ⟨lt_of_not_ge (fun h => ceiling gate (policy f) ranges.1
      (fun y => ranges.2 (f y)) r h ok),necessary f r ok⟩
  · rintro ⟨hr,h⟩ u v y z e g a b
    have m : |((grid u).1:ℝ)-(grid v).1| < 1 := by
      change |gate u-gate v| < 1
      rw [abs_le] at e g
      rw [abs_lt]; constructor <;> linarith
    have n : |(grid u).1-(grid v).1| < 1 := by exact_mod_cast m
    apply unique u v (f y)
    · rw [abs_lt] at n; omega
    · intro eq
      apply (h y).1
      simpa [gate,nonlinear,eq] using e
    · intro eq
      apply (h y).2
      simpa [gate,nonlinear,eq] using e
    · have t : |(follow (f y) u:ℝ)-follow (f y) v| < 2 := by
        unfold policy at a b
        rw [abs_le] at a b
        rw [scaled,scaled,abs_lt]; constructor <;> linarith
      exact_mod_cast t

theorem achieve (r : ℝ) (hr : r < 1/2) : safe gate (policy (fun y => decide (0 ≤ y))) r := by
  apply (criterion _ _).mpr
  refine ⟨hr,?_⟩
  intro y
  constructor <;> intro e <;> rw [abs_le] at e <;> simp <;> linarith

/-- The decoder keeps the first report. Only the feedback comparator sees the extra offset. -/
theorem comparator (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ err : ℝ → ℝ, (∀ y, |err y| ≤ s) →
      safe gate (policy (fun y => decide (0 ≤ y + err y))) r) ↔
    r < 1/2 ∧ r+s < 1 := by
  constructor
  · intro ok
    have e := (criterion _ _).mp (ok (fun _ => s) (by simp [abs_of_nonneg hs]))
    have b := (e.2 (-1+r)).1 (by rw [abs_le]; constructor <;> linarith)
    simp at b
    exact ⟨e.1,by linarith⟩
  · rintro ⟨p,q⟩ err h
    apply (criterion _ _).mpr
    refine ⟨p,?_⟩
    intro y
    have e := abs_le.mp (h y)
    constructor <;> intro a <;> rw [abs_le] at a <;> simp <;> linarith

def channel (k : Option Bool) : Word → ℝ :=
  match k with
  | none => gate
  | some b => probe b

def tick (k : Option Bool) (u : Word) : ℤ :=
  match k with
  | none => 2*(grid u).1
  | some b => follow b u

theorem units (k : Option Bool) (u : Word) :
    (tick k u:ℝ) = 2*channel k u := by
  cases k with
  | none => simp [tick,channel,gate,nonlinear]
  | some b => exact scaled b u

theorem reversed (b : Bool) (choose : ℝ → Option Bool) :
    ¬safe (probe b) (fun y => channel (choose y)) 0 := by
  have t : ∀ (b : Bool) (k : Option Bool), ∃ u v : Word, u ≠ v ∧
      follow b u = 0 ∧ follow b v = 0 ∧ tick k u = tick k v := by decide
  obtain ⟨u,v,ne,a,c,e⟩ := t b (choose 0)
  have z (w : Word) (h : follow b w = 0) : |probe b w-0| ≤ 0 := by
    have m := scaled b w
    rw [h,Int.cast_zero] at m
    rw [abs_le]; constructor <;> linarith
  have eq : channel (choose 0) u = channel (choose 0) v := by
    have h := units (choose 0) u
    rw [e,units] at h
    linarith
  intro ok
  exact ne (ok u v 0 (channel (choose 0) v) (z _ a) (z _ c) (by simp [eq]) (by simp))

theorem fixed (i j : Option Bool) : ¬safe (channel i) (fun _ => channel j) 0 := by
  cases i with
  | some b => exact reversed b (fun _ => j)
  | none =>
    cases j with
    | some b =>
      intro ok
      exact reversed b (fun _ => none) (fun u v y z e f g h => ok u v z y g h e f)
    | none =>
      intro ok
      have e := ok (true,true,false) (true,false,false) 1 1
      norm_num [channel,gate,nonlinear,grid] at e

end
end DeepThought.PhaseOrder
