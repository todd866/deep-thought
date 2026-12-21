import SlipDouble
namespace DeepThought.SlipStrobe
open SlipTransit SlipJunction
noncomputable section

def sees (S : ℕ → Prop) (x y : PathR) := ∀ t, S t → x t = y t
def faithful (S : ℕ → Prop) := ∀ (s r : ℕ) (u v : PathR) (a : R),
  sees S (driven 0 s u a) (driven 0 r v a) → driven 0 s u a = driven 0 r v a
def covers (S : ℕ → Prop) := ∀ t, S t ∨ S (t+1)
def anchor (S : ℕ → Prop) := ∃ t, S t ∧ S (t+1)

theorem held (s : ℕ) (u : PathR) (a : R) (t : ℕ) :
    driven 0 s u a (t+1) = driven 0 s u a t ↔ t%2 ≠ s%2 := by
  rw [driven,add_eq_left]
  unfold jump force
  split_ifs <;> first | omega | simp_all

theorem enough (S : ℕ → Prop) (c : covers S) (h : anchor S) : faithful S := by
  intro s r u v a e
  obtain ⟨i,hi,hj⟩ := h
  have b := held s u a i
  rw [e _ hi,e _ hj,held] at b
  have same : s%2=r%2 := by omega
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    by_cases k : S (t+1)
    · exact e _ k
    by_cases p : t%2=s%2
    · have w := e _ ((c (t+1)).resolve_left k)
      rwa [(held s _ _ (t+1)).2 (by omega),(held r _ _ (t+1)).2 (by omega)] at w
    rw [(held s _ _ t).2 p,(held r _ _ t).2 (by omega)]
    exact e _ ((c t).resolve_right k)

def swap (n : ℕ) : PathR := fun t => if t=n then 0 else 2

theorem hole (S : ℕ → Prop) (h : faithful S) (init : S 0) : covers S := by
  intro i
  cases i
  · exact Or.inl init
  rename_i n
  by_contra! miss
  let x := driven 0 n (swap n) 0
  let y := driven 0 n (swap (n+2)) 0
  have pre : quiet x y (n+1) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      change x t + jump _ _ _ _ = y t + jump _ _ _ _
      rw [ih (by omega)]
      simp [jump,swap,show t ≠ n by omega,show t ≠ n+2 by omega]
  have atn := pre n (by omega)
  have a : x (n+1) = x n + 1 := by
    simp [x,driven,jump,swap,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
  have b : y (n+1) = y n + 7 := by
    simp [y,driven,jump,swap,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
  have d : x (n+3) = y (n+3) := by
    have j : jump 0 n (swap n) (n+2) = 7 := by
      simp [jump,swap,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
    have k : jump 0 n (swap (n+2)) (n+2) = 1 := by
      simp [jump,swap,force,SlipCascade.neutral,SlipRotor.height,R,SlipRotor.Phase]
    change x (n+2) + jump 0 n (swap n) (n+2) = y (n+2) + jump 0 n (swap (n+2)) (n+2)
    rw [j,k,show x (n+2) = x (n+1) from (held n _ _ (n+1)).2 (by omega),
      show y (n+2) = y (n+1) from (held n _ _ (n+1)).2 (by omega),a,b,atn,add_right_comm]
  have eq : x = y := by
    apply h
    intro t ht
    by_cases z : t ≤ n
    · rcases z.eq_or_lt with l|l
      · subst t; exact atn
      exact pre _ (by omega)
    have big : n+3 ≤ t := by
      by_contra p
      rcases (show t=n+1 ∨ t=n+2 by omega) with l|l
      · exact miss.1 (l ▸ ht)
      · exact miss.2 (l ▸ ht)
    clear ht z
    induction t, big using Nat.le_induction with
    | base => exact d
    | succ t ht ih =>
      rw [driven,driven,ih]
      simp [jump,swap,show t ≠ n by omega,show t ≠ n+2 by omega]
  have w := congrFun eq (n+1)
  rw [a,b,atn] at w
  exact (by decide : (1:R) ≠ 7) (add_left_cancel w)

theorem anchored (S : ℕ → Prop) (h : faithful S) (init : S 0) : anchor S := by
  by_contra no
  have c := hole S h init
  have parity (t : ℕ) : S t ↔ t%2=0 := by
    induction t with
    | zero => simp [init]
    | succ t ih =>
      have e : S (t+1) ↔ ¬S t := ⟨fun a b => no ⟨t,b,a⟩,fun b => (c t).resolve_left b⟩
      rw [e,ih]; omega
  let u : PathR := fun _ => 0
  have same (k : ℕ) : driven 0 0 u 0 (2*k) = driven 0 1 u 0 (2*k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega]
      simp only [driven,ih]
      simp [jump,u,Nat.add_mod]
  have eq := h 0 1 u u 0 (by
    intro t ht
    have := (parity t).mp ht
    simpa only [show 2*(t/2)=t by omega] using same (t/2))
  have b := held 0 u 0 0
  rw [eq,held] at b
  omega

theorem criterion (S : ℕ → Prop) (init : S 0) :
    faithful S ↔ covers S ∧ anchor S :=
  ⟨fun h => ⟨hole S h init, anchored S h init⟩, fun h => enough S h.1 h.2⟩

theorem odd : faithful (fun t => t=0 ∨ t%2=1) :=
  enough _ (by intro t; dsimp; omega) ⟨0,by decide,by decide⟩

theorem even : ¬faithful (fun t => t%2=0) := by
  intro h
  obtain ⟨t,a,b⟩ := anchored _ h (by decide)
  omega

theorem chain (f g : ℕ → ℕ) (u v z : PathR) (i : ℕ)
    (e : ∀ k, run f u z (i+1) (2*k+1) = run g v z (i+1) (2*k+1)) :
    run f u z (i+1) = run g v z (i+1) := by
  rw [run,run]
  apply odd
  intro t ht
  rcases ht with a|a
  · subst t; rfl
  simpa only [run,show 2*(t/2)+1=t by omega] using e (t/2)
end
end DeepThought.SlipStrobe
