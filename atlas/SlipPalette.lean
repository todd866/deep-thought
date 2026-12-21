import SlipStrobe
namespace DeepThought.SlipPalette
open SlipTransit SlipStrobe
noncomputable section

def moving {α : Type} (c : R → α) := ∀ x, c (x+1) ≠ c (x+7)
def instant {α : Type} (c : R → α) :=
  moving c ∧ ∀ x, c x ≠ c (x+1) ∧ c x ≠ c (x+7)

def three (x : R) : Fin 3 := if x.val%7=6 then 2 else if x.val%7%2=0 then 0 else 1
def five (x : R) : Fin 5 := ![0,1,0,1,0,1,2,3,2,3,2,4,3,4] x

theorem upper : moving three ∧ instant five := by
  unfold instant moving
  decide +kernel

theorem collision (c : R → Fin 2) : ∃ x, c (x+1) = c (x+7) := by
  by_contra! h
  have e (a b : Fin 2) : a ≠ b → (a = 0 ↔ b ≠ 0) := by omega
  have p (x : R) := e _ _ (h x)
  have q := p 13
  have r := p 5
  have s := p 11
  have t := p 3
  have u := p 9
  have v := p 1
  have w := p 7
  change c 0 = 0 ↔ c 6 ≠ 0 at q
  change c 6 = 0 ↔ c 12 ≠ 0 at r
  change c 12 = 0 ↔ c 4 ≠ 0 at s
  change c 4 = 0 ↔ c 10 ≠ 0 at t
  change c 10 = 0 ↔ c 2 ≠ 0 at u
  change c 2 = 0 ↔ c 8 ≠ 0 at v
  change c 8 = 0 ↔ c 0 ≠ 0 at w
  tauto

-- Two neighbouring antipodal pairs together exhaust four labels.
theorem four_fail (c : R → Fin 4) : ¬instant c := by
  rintro ⟨m,h⟩
  let P (x : R) := c x = c 0 ∨ c (x+7) = c 0
  have flip (x : R) : P x ↔ ¬ P (x+1) := by
    have a := (h x).1
    have b := (h x).2
    have d := m x
    have e := (h (x+1)).2
    have f := (h (x+7)).1
    have g := m (x+7)
    rw [add_right_comm x 7 1] at f g
    rw [add_assoc x 7 7,show (7:R)+7=0 by decide,add_zero] at g
    unfold P
    omega
  have zero : P 0 := Or.inl rfl
  have seven : P 7 := Or.inr rfl
  have p (x : R) (a : P x) : P (x+1+1) := by
    by_contra b
    exact (flip x).mp a ((flip (x+1)).mpr b)
  exact (flip 6).mp (p 4 (p 2 (p 0 zero))) seven

-- Even the infinite binary record can fail to distinguish a swapped pair.
theorem erased (c : R → Fin 2) :
    ∃ a : R, let x := driven 0 0 (swap 0) a
             let y := driven 0 0 (swap 2) a
             x 1 ≠ y 1 ∧ (∀ t, c (x t) = c (y t)) ∧ ∀ t, 3 ≤ t → x t = y t := by
  obtain ⟨a,ha⟩ := collision c
  let x := driven 0 0 (swap 0) a
  let y := driven 0 0 (swap 2) a
  have aa : x 1 = a+1 := by
    change a + jump 0 0 (swap 0) 0 = a+1
    congr 1
    simp [jump,force,swap,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
  have bb : y 1 = a+7 := by
    change a + jump 0 0 (swap 2) 0 = a+7
    congr 1
    simp [jump,force,swap,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
  have ax : x 2 = x 1 := (held 0 _ _ 1).2 (by decide)
  have byy : y 2 = y 1 := (held 0 _ _ 1).2 (by decide)
  have tail (t : ℕ) (ht : 3 ≤ t) : x t = y t := by
    induction t, ht using Nat.le_induction with
    | base =>
      change x 2 + jump 0 0 (swap 0) 2 = y 2 + jump 0 0 (swap 2) 2
      rw [ax,byy,aa,bb,show jump 0 0 (swap 0) 2=7 by
            simp [jump,force,swap,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase],
          show jump 0 0 (swap 2) 2=1 by
            simp [jump,force,swap,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase],add_right_comm]
    | succ t ht ih =>
      change x t + jump 0 0 (swap 0) t = y t + jump 0 0 (swap 2) t
      rw [ih]
      simp [jump,swap,show t ≠ 0 by omega,show t ≠ 2 by omega]
  refine ⟨a,?_,?_,tail⟩
  · change x 1 ≠ y 1
    rw [aa,bb]
    exact fun e => (by decide : (1:R) ≠ 7) (add_left_cancel e)
  intro t
  change c (x t) = c (y t)
  by_cases h : 3 ≤ t
  · rw [tail t h]
  interval_cases t
  · rfl
  · rw [aa,bb,ha]
  · rw [ax,byy,aa,bb,ha]
-- Only two prewired yes/no questions are needed.
def ask (b : Bool) (y : R) : Bool :=
  if b then decide (y.val%7=0) else decide (y.val%7%2=1)
def select (x : R) : Bool := decide (x.val%7=6)
def answer (x : R) (b : Bool) : R :=
  if b = ask (select x) (x+1) then x+1 else x+7

theorem separates : ∀ x : R, ask (select x) (x+1) ≠ ask (select x) (x+7) := by
  decide +kernel

def scan (w : PathR) (t : ℕ) :=
  ask (select (w t)) (w (t+1))

def readback (s : ℕ) (a : R) (bits : ℕ → Bool) : PathR
  | 0 => a
  | t+1 =>
    let x := readback s a bits t
    if t%2=s%2 then answer x (bits t) else x

theorem reconstruct (s : ℕ) (a : R) (u : PathR) :
    readback s a (scan (driven 0 s u a)) = driven 0 s u a := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [readback,ih]
    let x := driven 0 s u a t
    by_cases e : t%2=s%2
    · have p : driven 0 s u a (t+1) = x+1 ∨ driven 0 s u a (t+1) = x+7 := by
        simp only [driven,jump,e,ite_true,force]
        split <;> simp [x]
      change (if t%2=s%2 then answer x (ask (select x) (driven 0 s u a (t+1))) else x) = _
      rw [ite_eq_left e]
      rcases p with h|h
      · rw [h]; simp [answer]
      · rw [h]; simp [answer,Ne.symm (separates x)]
    · simp only [ite_eq_right e,(held s u a t).2 e]

theorem pair (s : ℕ) (a : R) (u : PathR) (t : ℕ) :
    let w := driven 0 s u a
    w (t+2) = w t + 1 ∨ w (t+2) = w t + 7 := by
  let w := driven 0 s u a
  have step (k : ℕ) (hk : k%2=s%2) : w (k+1) = w k + 1 ∨ w (k+1) = w k + 7 := by
    change w k + jump 0 s u k = _ ∨ w k + jump 0 s u k = _
    simp only [jump,hk,ite_true,force]
    split <;> simp
  by_cases h : t%2=s%2
  · have e : w (t+2) = w (t+1) := (held s u a (t+1)).2 (by omega)
    change w (t+2) = w t + 1 ∨ w (t+2) = w t + 7
    rw [e]; exact step t h
  · have e : w (t+1) = w t := (held s u a t).2 h
    have p := step (t+1) (by omega)
    rw [e] at p
    exact p

def report (w : PathR) (k : ℕ) := ask (select (w (2*k))) (w (2*k+2))
def unpack (a : R) (bits : ℕ → Bool) : PathR
  | 0 => a
  | k+1 => answer (unpack a bits k) (bits k)

theorem evens (s : ℕ) (a : R) (u : PathR) (k : ℕ) :
    let w := driven 0 s u a
    unpack a (report w) k = w (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [unpack,ih,show 2*(k+1)=2*k+2 by omega]
    unfold report
    rcases pair s a u (2*k) with h|h
    · rw [h]; simp [answer]
    · rw [h]; simp [answer,Ne.symm (separates _)]

def flag (w : PathR) := decide (w 1 ≠ w 0)

theorem blind (s : ℕ) (a : R) (u : PathR) (t : ℕ) :
    let w := driven 0 s u a
    unpack a (report w) (if flag w then (t+1)/2 else t/2) = w t := by
  let w := driven 0 s u a
  have active : flag w = true ↔ 0%2=s%2 := by
    simp [flag,w,SlipStrobe.held]
  dsimp only
  rw [evens]
  by_cases e : t%2=0
  · split <;> congr 1 <;> omega
  split
  · rename_i h
    have := active.mp h
    rw [show 2*((t+1)/2)=t+1 by omega]
    exact (held s u a t).2 (by omega)
  · rename_i h
    have : 0%2≠s%2 := fun b => h (active.mpr b)
    have p := (held s u a (2*(t/2))).2 (by omega)
    rw [show 2*(t/2)+1=t by omega] at p
    exact p.symm

def encode {n : ℕ} (v : Fin n → Bool) (t : ℕ) : R :=
  if h : t/2 < n then if v ⟨t/2,h⟩ then 0 else 2 else 2

theorem lower (n : ℕ) (hn : 0 < n) (a : R) {B : Type} [Fintype B]
    (store : PathR → B) (lossless : ∀ s r u v,
      store (driven 0 s u a) = store (driven 0 r v a) →
      ∀ t, t ≤ 2*n → driven 0 s u a t = driven 0 r v a t) :
    2^(n+1) ≤ Fintype.card B := by
  let code (p : Fin 2 × (Fin n → Bool)) := store (driven 0 p.1.val (encode p.2) a)
  have inj : Function.Injective code := by
    rintro ⟨s,x⟩ ⟨r,y⟩ e
    have same := lossless s.val r.val (encode x) (encode y) e
    have b := SlipStrobe.held s.val (encode x) a 0
    rw [same 1 (by omega),same 0 (by omega),SlipStrobe.held] at b
    have eq : s=r := by omega
    subst r
    congr 1
    funext i
    let t := 2*i.val+s.val
    have h : t/2=i.val := by unfold t; omega
    have p := same (t+1) (by unfold t; omega)
    rw [driven,driven,same t (by unfold t; omega),add_right_inj] at p
    simp only [jump,show t%2=s.val%2 by unfold t; omega,ite_true,Nat.add_zero,
      encode,h,dif_pos i.isLt,Fin.eta] at p
    cases h1 : x i <;> cases h2 : y i <;> try rfl
    all_goals simp [h1,h2,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase] at p
  simpa [pow_succ,mul_comm] using Fintype.card_le_of_injective code inj
end
end DeepThought.SlipPalette
