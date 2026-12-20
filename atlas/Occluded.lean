import SideBit
namespace DeepThought.Occluded
open DeepThought.Selector DeepThought.Temporal DeepThought.HighOrder DeepThought.Trials DeepThought.SideBit
noncomputable section
variable {n : ℕ}

def swap (n : ℕ) : Equiv.Perm (Stim n) :=
  Equiv.prodCongr (Equiv.refl _) (shuffle (start n))

theorem align (p : Stim n) : response retain p = response erase (swap n p) := by
  refine Prod.ext rfl ?_
  funext i
  change emit (start n i) (p.2 i) = emit 0 (move (start n i) (p.2 i))
  rfl

theorem unchangedElsewhere (p : Stim n) (i : Fin (n+1)) (hi : i ≠ 0) :
    (swap n p).2 i = p.2 i := by
  change move (start n i) (p.2 i) = p.2 i
  simp [start,hi,move]

theorem firstCell (p : Stim n) :
    (swap n p).2 0 = Equiv.swap probe east (p.2 0) := rfl

theorem weightSum (n c : ℕ) : ∑ p : Stim n, wt c p = amount (n+1) c := by
  have h := projection n c (fun _ => 1)
  simp [Cell] at h
  rw [h]
  unfold copies amount
  rw [show (625:ℤ) = 25*25 by decide,mul_pow]
  ring

theorem absMark (m : ℕ) : ∑ x : Input m, |mark x| = 48^m := by
  simp only [mark,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Cell) => |g x|)]
  have h : (∑ x : Cell, |g x|) = 48 := by rw [Fintype.sum_prod_type]; decide
  simp [h]

def diffG (i : Fin (n+1)) (x : Cell) :=
  if i = 0 then g x - g (move 1 x) else g x

theorem absDiff (n : ℕ) :
    ∑ z : Input (n+1), |mark z - mark (shuffle (start n) z)| = 4 * 48^n := by
  have eq (z : Input (n+1)) :
      mark z - mark (shuffle (start n) z) = ∏ i, diffG i (z i) := by
    simp [mark,shuffle,Fin.prod_univ_succ,diffG,start,move,sub_mul]
  simp only [eq,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (i : Fin (n+1)) x => |diffG i x|)]
  have h (i : Fin (n+1)) : ∑ x : Cell, |diffG i x| = if i = 0 then 4 else 48 := by
    rw [Fintype.sum_prod_type]
    by_cases hi : i = 0
    · simp only [diffG,hi,ite_true]; decide
    · simp only [diffG,hi,ite_false]; decide
  simp [h,Fin.prod_univ_succ]

theorem cost (n c : ℕ) : 12 * Trials.dist (wt (n := n) c) (wt c ∘ swap n) = 2304^(n+1) := by
  unfold Trials.dist
  rw [Fintype.sum_prod_type]
  change 12 * (∑ x : Input (n+1), ∑ z : Input (n+1),
    |W c x z - W c x (shuffle (start n) z)|) = _
  simp only [W,add_sub_add_left_eq_sub,← mul_sub,abs_mul,← Finset.mul_sum,absDiff,
    ← Finset.sum_mul,absMark]
  rw [show (2304:ℤ) = 48*48 by decide,mul_pow]
  ring

variable {X Y : Type}
def lift (e : Equiv.Perm X) : (t : ℕ) → Equiv.Perm (Tape X t)
  | 0 => Equiv.refl _
  | t+1 => Equiv.prodCongr e (lift e t)

def readTape (f : X → Y) : (t : ℕ) → Tape X t → Tape Y t
  | 0, _ => ()
  | t+1, (x,xs) => (f x,readTape f t xs)

theorem transport (e : Equiv.Perm X) (p : X → ℤ) (f : X → Y) (t : ℕ) (xs : Tape X t) :
    iid p t (lift e t xs) = iid (p ∘ e) t xs ∧
    readTape f t (lift e t xs) = readTape (f ∘ e) t xs := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    change X × Tape X t at xs
    obtain ⟨x,xs⟩ := xs
    exact ⟨congrArg (fun v => p (e x) * v) (ih xs).1,
      congrArg (fun v => (f (e x),v)) (ih xs).2⟩


variable {t : ℕ}
def view (side : Stim n → Y) (F : Law (n+1)) (p : Stim n) :=
  (side p,response F p)

def wins (c : ℕ) (side : Stim n → Y) (guess : Tape (Y × Record (n+1)) t → Bool) :=
  (∑ xs, if guess (readTape (view side retain) t xs) then iid (wt c) t xs else 0) +
  (∑ xs, if guess (readTape (view side erase) t xs) then 0 else iid (wt c) t xs)

theorem reduction (c : ℕ) (side : Stim n → Y)
    (blind : ∀ p, side (swap n p) = side p)
    (guess : Tape (Y × Record (n+1)) t → Bool) :
    wins c side guess ≤ best (wt c) (wt c ∘ swap n) t := by
  have same : view side erase ∘ swap n = view side retain := by
    funext p
    exact Prod.ext (blind p) (align p).symm
  let resetScore (xs : Tape (Stim n) t) :=
    if guess (readTape (view side erase) t xs) then (0:ℤ) else iid (wt c) t xs
  have changeVar := Equiv.sum_comp (lift (swap n) t) resetScore
  unfold resetScore at changeVar
  unfold wins best
  rw [← changeVar,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro xs _
  obtain ⟨a,b⟩ := transport (swap n) (wt c) (view side erase) t xs
  rw [a,b,same]
  split <;> simp

theorem lower (c : ℕ) (side : Stim n → Y)
    (blind : ∀ p, side (swap n p) = side p)
    (guess : Tape (Y × Record (n+1)) t → Bool)
    (good : 3 * amount (n+1) c ^ t ≤ 2 * wins c side guess) :
    12 * amount (n+1) c ≤ t * (2304:ℤ)^(n+1) := by
  have hp (p : Stim n) : 0 ≤ wt c p := (HighOrder.positive _ _ _).le
  have hq : ∑ p, (wt c ∘ swap n) p = amount (n+1) c :=
    (Equiv.sum_comp (swap n) (wt c)).trans (weightSum n c)
  have h := necessary _ _ hp (fun p => hp (swap n p)) _ (by unfold amount floorWeight; positivity)
    (weightSum n c) hq t (good.trans (mul_le_mul_of_nonneg_left (reduction c side blind guess) (by decide)))
  rw [← cost n c,← mul_assoc,mul_comm (t:ℤ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by decide)

theorem ten (side : Stim 9 → Y) (blind : ∀ p, side (swap 9 p) = side p)
    (guess : Tape (Y × Record 10) t → Bool)
    (good : 3 * amount 10 0 ^ t ≤ 2 * wins 0 side guess) :
    28467970 ≤ t := by
  have h := lower 0 side blind guess good
  norm_num [amount,floorWeight] at h
  omega


def merge (x : Cell) := if x = east then probe else x
def masked (p : Stim n) : Stim n :=
  (p.1,Function.update p.2 0 (merge (cell p)))

theorem maskedBlind (p : Stim n) : masked (swap n p) = masked p := by
  refine Prod.ext rfl ?_
  funext i
  by_cases hi : i = 0
  · subst i
    have h : ∀ x : Cell, merge (Equiv.swap probe east x) = merge x := by
      intro x
      rcases x with ⟨u,v⟩
      revert u v
      decide
    simp only [masked,cell,Function.update_self,firstCell,h]
  · simp only [masked,Function.update_of_ne hi,unchangedElsewhere p i hi]

theorem maskedInjective (n : ℕ) : Function.Injective (view (@masked n) retain) := by
  intro p q eq
  have a : masked p = masked q := congrArg Prod.fst eq
  have b : response retain p = response retain q := congrArg Prod.snd eq
  have first := congrArg Prod.fst a
  refine Prod.ext first ?_
  funext i
  have e := congrFun (congrArg Prod.snd a) i
  by_cases hi : i = 0
  · subst i
    have m : merge (cell p) = merge (cell q) := by simpa only [masked,Function.update_self] using e
    have h : ∀ x y : Cell, merge x = merge y → emit 1 x = emit 1 y → x = y := by
      intro x y h k
      have ne : emit 1 east ≠ emit 1 probe := by decide
      by_cases u : x = east <;> by_cases v : y = east <;>
        simp only [merge,u,v,ite_true,ite_false] at h <;> grind
    have out := congrFun (congrArg Prod.snd b) 0
    exact h (cell p) (cell q) m out
  · simpa only [masked,Function.update_of_ne hi] using e

theorem maskedTen (guess : Tape (Stim 9 × Record 10) t → Bool)
    (good : 3 * amount 10 0 ^ t ≤ 2 * wins 0 masked guess) :
    28467970 ≤ t := ten masked maskedBlind guess good

end
end DeepThought.Occluded
