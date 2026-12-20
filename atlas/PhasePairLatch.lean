import PhaseLatch

namespace DeepThought.PhasePairLatch
open DeepThought.PhaseLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseRetention
noncomputable section
variable {ι : Type} [DecidableEq ι]

def delta (w : Word) : Bit := digit (w 1) - digit (w 0)
def pulse (w : Word) (d : Bit) : Word := fun n =>
  if n = 0 ∨ n = 1 then toggle (w n) d else w n

theorem unchanged (w : Word) (d : Bit) : delta (pulse w d) = delta w := by
  simp [delta,pulse,value]

theorem compose (w : Word) (a b : Bit) :
    pulse (pulse w a) b = pulse w (a+b) := by
  have t : ∀ x : Bool, ∀ c d : Bit, toggle (toggle x c) d = toggle x (c+d) := by decide
  funext n
  unfold pulse
  split <;> simp [t]

theorem neutral (w : Word) : pulse w 0 = w := by
  have t : ∀ x : Bool, toggle x 0 = x := by decide
  funext n
  simp [pulse,t]

def fire (σ : Equiv.Perm ι) (s : Finset ι) (x : ι → Word) : ι → Word :=
  fun i => if i ∈ s then pulse (x i) (delta (x (σ i))) else x i

theorem signal (σ : Equiv.Perm ι) (s : Finset ι) (x : ι → Word) (i : ι) :
    delta (fire σ s x i) = delta (x i) := by
  unfold fire
  split <;> simp [unchanged]

theorem cancel (σ : Equiv.Perm ι) (s : Finset ι) (x : ι → Word) :
    fire σ s (fire σ s x) = x := by
  have z : ∀ d : Bit, d + d = 0 := by decide
  funext i
  by_cases h : i ∈ s
  · rw [fire,ite_eq_left h,signal,fire,ite_eq_left h,compose,z,neutral]
  · simp [fire,h]

theorem insertGate (σ : Equiv.Perm ι) (s : Finset ι) (i : ι) (hi : i ∉ s)
    (x : ι → Word) : fire σ {i} (fire σ s x) = fire σ (insert i s) x := by
  funext j
  by_cases e : j = i
  · subst j
    rw [fire,ite_eq_left (Finset.mem_singleton_self i),signal]
    simp [fire,hi]
  · simp [fire,e]

def sweep (σ : Equiv.Perm ι) (x : ι → Word) (l : List ι) :=
  l.foldl (fun y i => fire σ {i} y) x

theorem order (σ : Equiv.Perm ι) (x : ι → Word) (l : List ι) (hl : l.Nodup) :
    sweep σ x l = fire σ l.toFinset x := by
  induction l using List.reverseRecOn with
  | nil => funext i; simp [sweep,fire]
  | append_singleton l i ih =>
    simp only [List.nodup_append,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_self] at hl
    have e : sweep σ x (l ++ [i]) = fire σ {i} (sweep σ x l) := by
      simp [sweep]
    rw [e,ih hl.1,insertGate _ _ _ (by simp only [List.mem_toFinset]; exact fun h => hl.2.2 i h i (by simp) rfl)]
    simp

variable [Fintype ι]

def network (σ : Equiv.Perm ι) : Equiv.Perm (ι → Word) where
  toFun x := move (fire σ Finset.univ x) 1
  invFun y := fire σ Finset.univ (move y (-1))
  left_inv x := by
    have e (a : ι → Word) : move (move a 1) (-1) = a := by funext i n; simp [move,offset]
    dsimp only
    rw [e,cancel]
  right_inv y := by
    dsimp only
    rw [cancel]
    funext i n
    simp [move,offset]

theorem localStep (σ : Equiv.Perm ι) (x : ι → Word) (i : ι) :
    digit (network σ x i 0) = digit (x i 1) + delta (x (σ i)) := by
  change digit (fire σ Finset.univ x i (0+1)) = _
  simp [fire,pulse,value]

def subtotal (s : Finset ι) (x : ι → Word) := ∑ i ∈ s, digit (x i 0)

theorem balance (σ : Equiv.Perm ι) (x : ι → Word) (s : Finset ι) :
    subtotal s (network σ x) = subtotal s x +
      (∑ i ∈ s, delta (x i)) + ∑ i ∈ s, delta (x (σ i)) := by
  unfold subtotal
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [localStep]
  unfold delta
  abel

theorem held (σ : Equiv.Perm ι) (x : ι → Word) (k : ℕ) :
    parity ((network σ ^ k) x) 0 = parity x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,← ih]
    generalize (network σ ^ k) x = y
    change subtotal Finset.univ (network σ y) = subtotal Finset.univ y
    have e := Equiv.sum_comp σ (fun i => delta (y i))
    have z : ∀ d : Bit, d+d = 0 := by decide
    rw [balance,e,add_assoc,z,add_zero]

theorem components (σ : Equiv.Perm ι) (s : Finset ι) :
    (∀ x, subtotal s (network σ x) = subtotal s x) ↔ s.map σ.toEmbedding = s := by
  have eq (x : ι → Word) : ∑ i ∈ s, delta (x (σ i)) =
      ∑ i ∈ s.map σ.toEmbedding, delta (x i) := by simp [Finset.sum_map]
  constructor
  · intro h
    ext i
    let x : ι → Word := fun j n => decide (j = i ∧ n = 1)
    have signalAt (j : ι) : delta (x j) = if j = i then 1 else 0 := by
      by_cases u : j = i <;> simp [delta,x,digit,u]
    have a := h x
    rw [balance,eq] at a
    simp only [signalAt,Finset.sum_ite_eq',add_assoc,add_eq_left] at a
    by_cases u : i ∈ s <;> by_cases v : i ∈ s.map σ.toEmbedding <;> simp_all only
      [ite_true,ite_false,zero_add,add_zero,one_ne_zero,iff_self]
  · intro h x
    have z : ∀ d : Bit, d+d = 0 := by decide
    rw [balance,eq,h,add_assoc,z,add_zero]

theorem symmetry (σ : Equiv.Perm ι) (i : ι) (x : ι → Word) :
    network σ (flipRow i x) = flipRow i (network σ x) := by
  have t : ∀ a : Bool, ∀ d : Bit, toggle (!a) d = !(toggle a d) := by decide
  have u : ∀ a b : Bool, digit (!a) - digit (!b) = digit a - digit b := by decide
  have e (r : ι) : delta (flipRow i x r) = delta (x r) := by
    by_cases h : r = i <;> simp [delta,flipRow,h,u]
  funext r n
  change fire σ Finset.univ (flipRow i x) r (n+1) =
    (if r = i then !(fire σ Finset.univ x r (n+1)) else fire σ Finset.univ x r (n+1))
  simp only [fire,Finset.mem_univ,ite_true,e,pulse,flipRow]
  split_ifs <;> simp [t]

theorem hidden (σ : Equiv.Perm ι) (i : ι) (x : ι → Word) :
    ∃ y, parity y 0 ≠ parity x 0 ∧
      ∀ k : ℕ, ∀ r, r ≠ i → (network σ ^ k) y r = (network σ ^ k) x r := by
  have e (k : ℕ) : (network σ ^ k) (flipRow i x) = flipRow i ((network σ ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,symmetry,Equiv.Perm.mul_apply]
  refine ⟨flipRow i x,by rw [opposite]; simp,fun k r hr => ?_⟩
  rw [e]
  funext n
  simp [flipRow,hr]

end
end DeepThought.PhasePairLatch
