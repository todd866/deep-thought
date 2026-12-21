import SelectorRetention
namespace DeepThought.SelectorAge
open Finset DeepThought.SelectorReuse DeepThought.SelectorStream DeepThought.SelectorRetention
noncomputable section

/-- Replace j occurrences of 011 by the two readings 001,010. -/
def sample (n j : ℕ) : List W :=
  List.replicate (n-j) 3 ++ List.replicate j 1 ++ List.replicate j 2

theorem age (n j : ℕ) (h : j ≤ n) : (sample n j).length = n+j := by
  simp [sample]; omega

theorem factor (f : W → ℕ) (e : f 3 = f 1 * f 2)
    (n j : ℕ) (h : j ≤ n) : score f (sample n j) = f 3 ^ n := by
  simp only [sample,score,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
  rw [mul_assoc,← mul_pow,← e,← pow_add,Nat.sub_add_cancel h]

theorem identical (n j : ℕ) (h : j ≤ n) (z : List W) :
    SelectorReuse.choose (sample n j ++ z) = SelectorReuse.choose (sample n 0 ++ z) := by
  have cat (f : W → ℕ) (x : List W) : score f (x ++ z) = score f x * score f z := by
    simp [score]
  unfold SelectorReuse.choose
  rw [cat,cat,cat,cat,factor A (by decide) n j h,factor B (by decide) n j h,
    factor A (by decide) n 0 (Nat.zero_le _),factor B (by decide) n 0 (Nat.zero_le _)]

abbrev Register := ℕ × ℕ × ℕ
def liftB (x : W) := max 1 (B x)
def reg (x : List W) : Register := (score A x,score liftB x,x.count 0)
def write (a : W) (s : Register) : Register :=
  (s.1*A a,s.2.1*liftB a,s.2.2 + if a = 0 then 1 else 0)

theorem injective (a : W) : Function.Injective (write a) := by
  have pa : ∀ x, 0 < A x := by decide
  have pb : 0 < liftB a := by unfold liftB; omega
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e
  simp only [write,Prod.mk.injEq] at e ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_right (pa a) e.1,
    Nat.eq_of_mul_eq_mul_right pb e.2.1,Nat.add_right_cancel e.2.2⟩

theorem update (x : List W) (a : W) : reg (x ++ [a]) = write a (reg x) := by
  by_cases e : a = 0 <;> simp [reg,write,score,e]

def decideReg (s : Register) := decide (s.1 > if s.2.2 = 0 then s.2.1 else 0)

theorem exactDecision (x : List W) : decideReg (reg x) = SelectorReuse.choose x := by
  have v : score B x = if x.count 0 = 0 then score liftB x else 0 := by
    induction x with
    | nil => rfl
    | cons a xs ih =>
      have f : ∀ i : W, i ≠ 0 → liftB i = B i := by decide
      change B a * score B xs = if _ then liftB a * score liftB xs else 0
      by_cases e : a = 0
      · subst a; simp [show B 0 = 0 by rfl]
      simp [e,f a e,ih]
  unfold decideReg reg SelectorReuse.choose
  rw [v]

theorem silent (n j : ℕ) (h : j ≤ n) : reg (sample n j) = (3^n,4^n,0) := by
  unfold reg
  rw [factor A (by decide) n j h,factor liftB (by decide) n j h]
  have z : (sample n j).count 0 = 0 := by
    apply List.count_eq_zero.mpr
    simp [sample,List.mem_replicate]
  rw [z]; rfl

theorem clockError (n e : ℕ) (clock : Register → ℕ)
    (good : ∀ j ≤ n, Nat.dist (clock (reg (sample n j))) (sample n j).length ≤ e) :
    n ≤ 2*e := by
  have a := good 0 (by omega)
  have b := good n le_rfl
  rw [silent _ _ (by omega),age _ _ (by omega),Nat.dist] at a
  rw [silent _ _ le_rfl,age _ _ le_rfl,Nat.dist] at b
  omega

variable {C : Type} [Fintype C]
theorem clockCost (N : ℕ) (mem : List W → C) (carry : C → C)
    (inj : Function.Injective carry) (update0 : ∀ x, mem (x ++ [0]) = carry (mem x))
    (ok : ∀ n ≤ N, Enough n mem)
    (clock : C → ℕ) (time : ∀ x : List W, x.length ≤ N → clock (mem x) = x.length) :
    (N+3).choose 3 ≤ Fintype.card C := by
  classical
  have d (k : ℕ) : ∀ c ∈ reach mem k, k ≤ N → clock c = k := by
    intro c hc hk
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hc).2
    exact (time x (hx ▸ hk)).trans hx
  have aux (k : ℕ) (hk : k ≤ N) :
      (k+3).choose 3 ≤ ((range (k+1)).biUnion (reach mem)).card := by
    induction k with
    | zero =>
      simp only [zero_add,Nat.choose_self]
      exact card_pos.mpr ⟨mem [],mem_biUnion.mpr ⟨0,by simp,member mem [] 0 rfl⟩⟩
    | succ k ih =>
      have sep : Disjoint (reach mem (k+1)) ((range (k+1)).biUnion (reach mem)) := by
        apply disjoint_left.mpr
        intro c a b
        obtain ⟨i,hi,ci⟩ := mem_biUnion.mp b
        have e := d (k+1) c a hk
        have l := mem_range.mp hi
        have g := d i c ci (by omega)
        omega
      have u := bounded mem (k+1) carry inj update0 (fun i l => ok i (by omega))
      rw [range_add_one,biUnion_insert,card_union_of_disjoint sep]
      rw [show k+1+3 = (k+3)+1 by omega,Nat.choose_succ_succ]
      exact Nat.add_le_add u (ih (by omega))
  exact (aux N le_rfl).trans (card_le_univ _)

def ticks (s : Register) := s.2.1.factorization 2 + s.2.2

theorem tickSize (a : W) :
    let d := (liftB a).factorization 2 + if a = 0 then 1 else 0
    1 ≤ d ∧ d ≤ 2 := by
  have two : (2:ℕ).factorization 2 = 1 := by simp [Nat.Prime.factorization (by decide : Nat.Prime 2)]
  have three : (3:ℕ).factorization 2 = 0 := by
    simp [Nat.Prime.factorization (by decide : Nat.Prime 3)]
  have four : (4:ℕ).factorization 2 = 2 := by
    rw [show (4:ℕ) = 2*2 by rfl,Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,two]
  have sixv : (6:ℕ).factorization 2 = 1 := by
    rw [show (6:ℕ) = 2*3 by rfl,Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,two,three]
  have casesB : ∀ i : W, i ≠ 0 → liftB i = 2 ∨ liftB i = 4 ∨ liftB i = 6 := by decide
  by_cases e : a = 0
  · subst a; simp [show liftB 0 = 1 by rfl]
  rcases casesB a e with h|h|h <;> simp [e,h,two,four,sixv]

theorem envelope (x : List W) :
    x.length ≤ ticks (reg x) ∧ ticks (reg x) ≤ 2*x.length := by
  have pos (y : List W) : 0 < score liftB y := by
    induction y with
    | nil => decide
    | cons a y ih => exact Nat.mul_pos (show 0 < liftB a by unfold liftB; omega) ih
  induction x using List.reverseRecOn with
  | nil => simp [reg,ticks,score]
  | append_singleton x a ih =>
    have hx : (reg x).2.1 ≠ 0 := (pos x).ne'
    have ha : liftB a ≠ 0 := by unfold liftB; omega
    rw [update,List.length_append,List.length_singleton]
    unfold ticks at *
    simp only [write,Nat.factorization_mul hx ha,Finsupp.add_apply]
    have u := tickSize a
    dsimp only at u
    omega

theorem factorTwo (x y : List W) (h : reg x = reg y) : x.length ≤ 2*y.length := by
  have a := (envelope x).1
  rw [h] at a
  exact a.trans (envelope y).2

def estimate (N : ℕ) (s : Register) :=
  ((ticks s + 1)/2 + min (ticks s) N)/2

theorem upper (N : ℕ) (x : List W) (h : x.length ≤ N) :
    Nat.dist (estimate N (reg x)) x.length ≤ (N/2 + 1)/2 := by
  obtain ⟨a,b⟩ := envelope x
  unfold estimate Nat.dist
  omega

theorem minimax (N e : ℕ) (clock : Register → ℕ)
    (h : ∀ x : List W, x.length ≤ N → Nat.dist (clock (reg x)) x.length ≤ e) :
    (N/2 + 1)/2 ≤ e := by
  have a := clockError (N/2) e clock (fun j hj => h _ (by rw [age _ _ hj]; omega))
  omega
end
end DeepThought.SelectorAge
