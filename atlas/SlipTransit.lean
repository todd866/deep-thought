import SlipCascade
namespace DeepThought.SlipTransit
open SlipRotor SlipCascade
open scoped Classical
noncomputable section
abbrev R := Phase 3
abbrev PathR := ℕ → R

-- Direction 0 reads the old left input, direction 1 the restored input.
def force (d : ℕ) (p : R) : R :=
  let a : R := if neutral (height p) then 7 else 1
  if d=0 then a else -a

def jump (d slot : ℕ) (u : PathR) (t : ℕ) : R :=
  if t%2 = slot%2 then force d (u (t+d)) else 0

def driven (d slot : ℕ) (u : PathR) (a : R) : PathR
  | 0 => a
  | t+1 => driven d slot u a t + jump d slot u t

def quiet (u v : PathR) (n : ℕ) := ∀ t, t < n → u t = v t
def visible (u v : PathR) (n : ℕ) := quiet u v n ∧
  neutral (height (u n)) ∧ ¬neutral (height (v n))

theorem offset (d slot : ℕ) (u : PathR) (a : R) (t : ℕ) :
    driven d slot u a t = a + driven d slot u 0 t := by
  induction t with
  | zero => simp [driven]
  | succ t h => simp only [driven,h,add_assoc]

theorem masked (d slot : ℕ) (u v : PathR) (n r : ℕ)
    (q : quiet u v n) (gap : ∀ t, t < r → t%2 = slot%2 → t+d < n) (a : R) :
    quiet (driven d slot u a) (driven d slot v a) (r+1) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [driven]
    rw [ih (by omega)]
    unfold jump
    split
    · rename_i h
      rw [q _ (gap t (by omega) h)]
    · rfl

theorem tune (d slot : ℕ) (u v : PathR) (r : ℕ)
    (q : neutral (height (u (r+d))) ∧ ¬neutral (height (v (r+d))))
    (gap : ∀ t, t < r → t%2 = slot%2 → u (t+d) = v (t+d)) (hit : r%2 = slot%2) :
    ∃ a, visible (driven d slot u a) (driven d slot v a) (r+1) := by
  let a : R := 2 - force d (u (r+d)) - driven d slot u 0 r
  have same : quiet (driven d slot u a) (driven d slot v a) (r+1) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [driven,ih (by omega)]
      unfold jump
      split
      · rename_i h
        rw [gap t (by omega) h]
      · rfl
  refine ⟨a,same,?_⟩
  have e : driven d slot u a r = 2 - force d (u (r+d)) := by
    rw [offset]; exact sub_add_cancel _ _
  simp only [driven]
  rw [← same r (by omega),e]
  simp only [jump,hit,ite_true,force,ite_eq_left q.1,ite_eq_right q.2]
  by_cases h : d=0 <;> simp only [h,ite_true,ite_false] <;> unfold neutral <;> decide +kernel

variable (f : ℕ → ℕ)
def arrival (d i : ℕ) := if d=0 then i+f i+1 else i-f i+1

-- Site 1+i has moving slot i+f(i) modulo two.
def reachable (d : ℕ) (u v : PathR) : ℕ → PathR → PathR → Prop
  | 0, x, y => ∃ a, x = driven d (0+f 0) u a ∧ y = driven d (0+f 0) v a
  | i+1, x, y => ∃ l r a, reachable d u v i l r ∧
      x = driven d (i+1+f (i+1)) l a ∧ y = driven d (i+1+f (i+1)) r a

def valid := f 0 = 0 ∧ ∀ i, f (i+1) = f i ∨ f (i+1) = f i + 1

theorem bound (h : valid f) (i : ℕ) : f i ≤ i := by
  induction i with
  | zero => exact h.1.le
  | succ i ih => have := h.2 i; omega

theorem schedule (h : valid f) (d : ℕ) (hd : d ≤ 1) (i : ℕ) :
    let r := arrival f d (i+1) - 1
    r%2 = (i+1+f (i+1))%2 ∧ arrival f d i ≤ r+d ∧ r+d ≤ arrival f d i + 1 ∧
      ∀ t, t < r → t%2 = (i+1+f (i+1))%2 → t+d < arrival f d i := by
  have := bound f h i
  have := h.2 i
  unfold arrival
  split_ifs <;> dsimp only <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intros <;> omega
theorem earliest (h : valid f) (d : ℕ) (hd : d ≤ 1) (u v : PathR)
    (i : ℕ) (x y : PathR) (hist : reachable f d u v i x y) :
    quiet x y (arrival f d i) := by
  induction i generalizing x y with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := hist
    have e : arrival f d 0 = 1 := by simp [arrival,h.1]
    rw [e]
    intro t ht
    rw [show t=0 by omega]
    rfl
  | succ i ih =>
    obtain ⟨l,r,a,p,rfl,rfl⟩ := hist
    have s := schedule f h d hd i
    have pos : 0 < arrival f d (i+1) := by unfold arrival; split <;> omega
    have g := masked d _ l r _ _ (ih l r p) s.2.2.2 a
    rw [Nat.sub_add_cancel pos] at g
    exact g

theorem held (h : valid f) (d : ℕ) (_hd : d ≤ 1) (u v : PathR)
    (i : ℕ) (x y : PathR) (hist : reachable f d u v i x y) :
    x (arrival f d i+1) = x (arrival f d i) ∧ y (arrival f d i+1) = y (arrival f d i) := by
  have b := bound f h i
  have ne : arrival f d i % 2 ≠ (i+f i)%2 := by unfold arrival; split <;> omega
  cases i with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := hist
    simp only [driven,jump,ne,ite_false,add_zero,and_self]
  | succ i =>
    obtain ⟨l,r,a,p,rfl,rfl⟩ := hist
    simp only [driven,jump,ne,ite_false,add_zero,and_self]

theorem attained (h : valid f) (d : ℕ) (hd : d ≤ 1) (u v : PathR)
    (src : neutral (height (u d)) ∧ ¬neutral (height (v d))) (i : ℕ) :
    ∃ x y, reachable f d u v i x y ∧ visible x y (arrival f d i) := by
  induction i with
  | zero =>
    obtain ⟨a,w⟩ := tune d (0+f 0) u v 0 (by simpa using src) (by intros; omega) (by simp [h.1])
    exact ⟨_,_,⟨a,rfl,rfl⟩,by simpa [arrival,h.1] using w⟩
  | succ i ih =>
    obtain ⟨l,r,p,q⟩ := ih
    obtain ⟨hit,lo,hi,gap⟩ := schedule f h d hd i
    obtain ⟨hl,hr⟩ := held f h d hd u v i l r p
    let t := arrival f d (i+1)-1
    have e : t+d = arrival f d i ∨ t+d = arrival f d i+1 := by dsimp [t]; omega
    have test : neutral (height (l (t+d))) ∧ ¬neutral (height (r (t+d))) := by
      rcases e with e|e
      · rw [e]; exact q.2
      · rw [e,hl,hr]; exact q.2
    obtain ⟨a,w⟩ := tune d _ l r t test (fun j hj g => q.1 _ (gap j hj g)) hit
    have te : t+1 = arrival f d (i+1) := by unfold t arrival; split <;> omega
    rw [te] at w
    exact ⟨_,_,⟨l,r,a,p,rfl,rfl⟩,w⟩
def firstPossible (d : ℕ) (u v : PathR) (i n : ℕ) :=
  (∀ x y, reachable f d u v i x y → quiet x y n) ∧
  ∃ x y, reachable f d u v i x y ∧ visible x y n

theorem sharp (h : valid f) (d : ℕ) (hd : d ≤ 1) (u v : PathR)
    (src : neutral (height (u d)) ∧ ¬neutral (height (v d))) (i : ℕ) :
    firstPossible f d u v i (arrival f d i) :=
  ⟨earliest f h d hd u v i,attained f h d hd u v src i⟩

def stripes (i : ℕ) := (i+2)/3

theorem alternating (m : ℕ) (u v : PathR)
    (src : ∀ d : ℕ, d ≤ 1 → neutral (height (u d)) ∧ ¬neutral (height (v d))) :
    firstPossible stripes 0 u v (3*m) (4*m+1) ∧
    firstPossible stripes 1 u v (3*m) (2*m+1) := by
  have h : valid stripes := by
    refine ⟨rfl,?_⟩
    intro i
    unfold stripes
    omega
  have fwd := sharp stripes h 0 (by decide) u v (src 0 (by decide)) (3*m)
  have rev := sharp stripes h 1 (by decide) u v (src 1 (by decide)) (3*m)
  rw [show arrival stripes 0 (3*m) = 4*m+1 by simp [arrival,stripes]; omega] at fwd
  rw [show arrival stripes 1 (3*m) = 2*m+1 by simp [arrival,stripes]; omega] at rev
  exact ⟨fwd,rev⟩
end
end DeepThought.SlipTransit
