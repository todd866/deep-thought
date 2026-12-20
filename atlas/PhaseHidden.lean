import PhaseOrder

namespace DeepThought.PhaseHidden
open DeepThought.PhaseThree (Word row nonlinear grid)
open DeepThought.PhaseSequence (safe)
open DeepThought.PhaseOrder (gate policy probe criterion necessary)
noncomputable section

/-- The decoder sees only y,z. The switch inputs t,w may differ across explanations. -/
def blind (f : ℝ → Bool) (r s : ℝ) :=
  ∀ u v y z t w, |gate u-y| ≤ r → |gate v-y| ≤ r →
    |t-y| ≤ s → |w-y| ≤ s →
    |probe (f t) u-z| ≤ r → |probe (f w) v-z| ≤ r → u = v

def middle (b : Bool) : Word := (b,!b,true)

theorem zero (b : Bool) : gate (middle b) = 0 ∧ probe b (middle b) = 0 := by
  cases b <;> norm_num [gate,middle,nonlinear,grid,probe,row,DeepThought.PhasePacking.sign]

variable {f : ℝ → Bool} {r s : ℝ}

theorem stable (h : blind f r s) (y t w : ℝ) (hy : |y| ≤ r)
    (ht : |t-y| ≤ s) (hw : |w-y| ≤ s) : f t = f w := by
  have hr := (abs_nonneg y).trans hy
  have e := h (middle (f t)) (middle (f w)) y 0 t w
    (by simpa [(zero _).1] using hy) (by simpa [(zero _).1] using hy) ht hw
    (by simpa [(zero _).2] using hr) (by simpa [(zero _).2] using hr)
  exact congrArg Prod.fst e

theorem constantMiddle (h : blind f r s) (hr : 0 ≤ r) (hs : 0 < s) :
    f (-r) = f r := by
  have step (n : ℕ) (y : ℝ) (lo : -r ≤ y) (hi : y ≤ r) (reach : y ≤ -r+n*s) :
      f (-r) = f y := by
    induction n generalizing y with
    | zero =>
      have e : -r = y := by push_cast at reach; linarith
      rw [e]
    | succ n ih =>
      push_cast at reach
      let x := max (-r) (y-s)
      have a : -r ≤ x := le_max_left _ _
      have b : x ≤ y := max_le lo (by linarith)
      have c : y-s ≤ x := le_max_right _ _
      have d : x ≤ -r+n*s := max_le
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs.le)) (by linarith)
      exact (ih x a (b.trans hi) d).trans (stable h y x y (abs_le.mpr ⟨lo,hi⟩)
        (by rw [abs_le]; constructor <;> linarith) (by simpa using hs.le))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r/s)
  rw [div_lt_iff₀ hs] at hn
  exact step n r (by linarith) le_rfl (by linarith)

theorem shared (h : blind f r s) (e : ℝ) (he : |e| ≤ s) :
    safe gate (policy (fun y => f (y+e))) r := by
  intro u v y z a b c d
  exact h u v y z (y+e) (y+e) a b (by simpa using he) (by simpa using he) c d

theorem limit (h : blind f r s) (hr : 0 ≤ r) (hs : 0 ≤ s) : r+s < 1/2 := by
  have t := ((criterion _ _).mp (shared h 0 (by simpa using hs))).1
  by_contra! e
  have p : 0 < s := by linarith
  have l := (necessary _ _ (shared h (1/2-r)
    (by rw [abs_le]; constructor <;> linarith)) (-1+r)).1
    (by rw [abs_le]; constructor <;> linarith)
  have u := (necessary _ _ (shared h (r-1/2)
    (by rw [abs_le]; constructor <;> linarith)) (1-r)).2
    (by rw [abs_le]; constructor <;> linarith)
  rw [show -1+r+(1/2-r) = (-1/2:ℝ) by ring] at l
  rw [show 1-r+(r-1/2) = (1/2:ℝ) by ring] at u
  have a := stable h (-r) (-1/2) (-r) (by simp [abs_of_nonneg hr])
    (by rw [abs_le]; constructor <;> linarith) (by simpa using hs)
  have b := stable h r r (1/2) (by simp [abs_of_nonneg hr])
    (by simpa using hs) (by rw [abs_le]; constructor <;> linarith)
  have eq := a.trans ((constantMiddle h hr p).trans b)
  rw [l,u] at eq
  contradiction

def shifted (y : ℝ) := decide (1/2 ≤ y)

theorem away (u : Word) (y t : ℝ) (a : |gate u-y| ≤ r) (b : |t-y| ≤ s)
    (h : r+s < 1/2) : shifted t = shifted y := by
  have q : gate u ≤ 0 ∨ gate u = 1 := by
    rcases u with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> norm_num [gate,nonlinear,grid]
  rw [abs_le] at a b
  unfold shifted
  simp only [decide_eq_decide]
  rcases q with q|q <;> constructor <;> intro e <;> linarith

theorem optimal (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ f, blind f r s) ↔ r+s < 1/2 := by
  constructor
  · rintro ⟨f,h⟩
    exact limit h hr hs
  · intro h
    have q : safe gate (policy shifted) r := by
      apply (criterion _ _).mpr
      refine ⟨by linarith,?_⟩
      intro y
      constructor <;> intro e <;> rw [abs_le] at e <;> simp [shifted] <;> linarith
    refine ⟨shifted,?_⟩
    intro u v y z t w a b c d e g
    rw [away u y t a c h] at e
    rw [away v y w b d h] at g
    exact q u v y z a b e g

/-- Each fixed offset gives the same branch to both explanations of y.
Conversely, if their branch agrees we can use the first offset for both. -/
def labelled (f : ℝ → Bool) (r s : ℝ) :=
  ∀ e : ℝ, |e| ≤ s → safe gate (policy (fun y => f (y+e))) r

theorem labelledOptimal (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ f, labelled f r s) ↔ r < 1/2 ∧ r+s < 1 := by
  constructor
  · rintro ⟨f,h⟩
    have t := ((criterion _ _).mp (h 0 (by simpa using hs))).1
    refine ⟨t,?_⟩
    by_contra! p
    have a := (necessary _ _ (h (1-r) (by rw [abs_le]; constructor <;> linarith)) (-1+r)).1
      (by rw [abs_le]; constructor <;> linarith)
    have b := (necessary _ _ (h (r-1) (by rw [abs_le]; constructor <;> linarith)) (1-r)).2
      (by rw [abs_le]; constructor <;> linarith)
    rw [show -1+r+(1-r) = (0:ℝ) by ring] at a
    rw [show 1-r+(r-1) = (0:ℝ) by ring,a] at b
    contradiction
  · intro p
    refine ⟨fun y => decide (0 ≤ y),?_⟩
    intro e he
    exact (DeepThought.PhaseOrder.comparator r s hr hs).mpr p (fun _ => e) (fun _ => he)

def possible (f : ℝ → Bool) (r s : ℝ) (u : Word) (t y z : ℝ) :=
  |gate u-y| ≤ r ∧ |t-y| ≤ s ∧ |probe (f t) u-z| ≤ r

abbrev Extra (n k : ℕ) :=
  (Fin n → Word) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin k → Bool

def recovers (f : ℝ → Bool) (r s : ℝ) {n k : ℕ} (extra : Extra n k) :=
  ∀ u v t w y z,
    (∀ i, possible f r s (u i) (t i) (y i) (z i)) →
    (∀ i, possible f r s (v i) (w i) (y i) (z i)) →
    extra u t y z = extra v w y z → u = v

theorem saveLabels (h : labelled f r s) (n : ℕ) :
    recovers f r s (n:=n) (k:=n) (fun _ t _ _ i => f (t i)) := by
  intro u v t w y z a b eq
  funext i
  obtain ⟨p,q,c⟩ := a i
  obtain ⟨l,_,d⟩ := b i
  apply h _ q _ _ (y i) (z i) p l
  · simpa [policy] using c
  · have e : f (t i) = f (w i) := congrFun eq i
    simpa [policy,e] using d

theorem sideBits (hr : 0 ≤ r) (hs : 0 ≤ s) (bad : 1/2 ≤ r+s)
    (n k : ℕ) (extra : Extra n k) (ok : recovers f r s extra) : n ≤ k := by
  have fail : ¬blind f r s := fun h => (not_lt.mpr bad) (limit h hr hs)
  unfold blind at fail
  push Not at fail
  obtain ⟨a,b,y,z,t,w,ea,eb,ha,hb,ca,cb,ne⟩ := fail
  let bank := fun (u : Fin n → Bool) i => if u i then a else b
  let inputs := fun (u : Fin n → Bool) i => if u i then t else w
  let Y := fun _ : Fin n => y
  let Z := fun _ : Fin n => z
  have fit (u : Fin n → Bool) (i : Fin n) :
      possible f r s (bank u i) (inputs u i) (Y i) (Z i) := by
    unfold bank inputs
    split
    · exact ⟨ea,ha,ca⟩
    · exact ⟨eb,hb,cb⟩
  have inj : Function.Injective (fun u => extra (bank u) (inputs u) Y Z) := by
    intro u v e
    have h := ok _ _ _ _ Y Z (fit u) (fit v) e
    funext i
    have m := congrFun h i
    cases x : u i <;> cases q : v i <;> first | rfl | simp [bank,x,q,ne,Ne.symm ne] at m
  have c := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

theorem exactPrice (hr : 0 ≤ r) (hs : 0 ≤ s) (bad : 1/2 ≤ r+s)
    (p : r < 1/2) (q : r+s < 1) (n : ℕ) :
    IsLeast {k : ℕ | ∃ g : ℝ → Bool, ∃ E : Extra n k, recovers g r s E} n := by
  obtain ⟨g,h⟩ := (labelledOptimal hr hs).mpr ⟨p,q⟩
  refine ⟨⟨g,_,saveLabels h n⟩,?_⟩
  rintro k ⟨_,E,ok⟩
  exact sideBits hr hs bad n k E ok

end
end DeepThought.PhaseHidden
