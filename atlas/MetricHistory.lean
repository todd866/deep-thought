import Mathlib
namespace DeepThought.MetricHistory
noncomputable section
open Finset

structure Space (X : Type) where
  d : X → X → ℕ
  zero : ∀ i, d i i = 0
  pos : ∀ i j, i ≠ j → 0 < d i j
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k

variable {X V : Type} (M : Space X)
def legal (h : X → ℕ) := ∀ i j, h i ≤ h j + M.d i j

def inc (h : X → ℕ) (i : X) : X → ℕ := by
  classical
  exact Function.update h i (h i+1)

inductive Path : (X → ℕ) → (X → ℕ) → Prop
  | done {h} : legal M h → Path h h
  | next {h e} (i : X) : legal M h → Path (inc h i) e → Path h e

theorem ends {h e : X → ℕ} (p : Path M h e) : legal M h ∧ legal M e ∧ h ≤ e := by
  induction p with
  | done u => exact ⟨u,u,le_rfl⟩
  | @next h e i u _ ih =>
    refine ⟨u,ih.2.1,le_trans ?_ ih.2.2⟩
    intro j
    classical
    by_cases q : j = i
    · subst j; simp [inc]
    · simp [inc,q]

theorem advance (h e : X → ℕ) (a : legal M h) (b : legal M e) (u : h ≤ e) (ne : h ≠ e) :
    ∃ i, h i < e i ∧ legal M (inc h i) ∧ inc h i ≤ e := by
  classical
  have ex : ∃ n, ∃ i, h i = n ∧ h i < e i := by
    by_contra! bad
    exact ne (funext fun i => le_antisymm (u i) (bad _ i rfl))
  obtain ⟨i,eq,lt⟩ := Nat.find_spec ex
  refine ⟨i,lt,?_,?_⟩
  · intro j k
    by_cases r : j = i
    · subst j
      by_cases s : k = i
      · subst k; exact Nat.le_add_right _ _
      simp only [inc,Function.update_self,Function.update_of_ne s]
      have v := M.pos i k (Ne.symm s)
      have w := b i k
      by_contra! z
      have l := Nat.find_min' ex (m := h k) ⟨k,rfl,by omega⟩
      omega
    · have l := a j k
      by_cases s : k = i
      · subst k; simp only [inc,Function.update_of_ne r,Function.update_self]; omega
      · simpa [inc,r,s] using l
  · intro j
    by_cases r : j = i
    · subst j; simpa [inc] using lt
    · simpa [inc,r] using u j

theorem reach [Fintype X] (h e : X → ℕ) :
    Path M h e ↔ legal M h ∧ legal M e ∧ h ≤ e := by
  classical
  refine ⟨ends M,?_⟩
  rintro ⟨a,b,u⟩
  let gap (v : X → ℕ) := ∑ i, (e i - v i)
  suffices ∀ n, ∀ v, legal M v → v ≤ e → gap v = n → Path M v e from this _ h a u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v l q z
    by_cases r : v = e
    · subst v; exact .done b
    obtain ⟨i,lt,ok,le⟩ := advance M v e l b q r
    refine .next i l (ih (gap (inc v i)) ?_ _ ok le rfl)
    rw [← z]
    unfold gap
    apply Finset.sum_lt_sum
    · intro j _
      by_cases eq : j = i
      · subst j; simp only [inc,Function.update_self]; omega
      · simp [inc,eq]
    · refine ⟨i,mem_univ _,?_⟩
      simp only [inc,Function.update_self]
      omega

variable (f : V → X)
def allowed (v : V → ℕ) := ∀ i j, v i ≤ v j + M.d (f i) (f j)

variable [Fintype V]
def least (v : V → ℕ) (z : X) := univ.sup fun i => v i - M.d (f i) z

theorem below (v : V → ℕ) (z : X) (i : V) :
    v i - M.d (f i) z ≤ least M f v z :=
  Finset.le_sup (f := fun j => v j - M.d (f j) z) (mem_univ i)

theorem extendsValues (v : V → ℕ) (a : allowed M f v) (i : V) :
    least M f v (f i) = v i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    exact Nat.sub_le_iff_le_add.mpr (a j i)
  · simpa [M.zero] using below M f v (f i) i

theorem feasible (v : V → ℕ) : legal M (least M f v) := by
  intro j k
  apply Finset.sup_le
  intro i _
  have p := below M f v k i
  have q := M.tri (f i) j k
  omega

theorem minimal (v : V → ℕ) (h : X → ℕ) (a : legal M h) (u : ∀ i, v i ≤ h (f i)) :
    least M f v ≤ h := by
  intro j
  apply Finset.sup_le
  intro i _
  exact Nat.sub_le_iff_le_add.mpr ((u i).trans (a _ _))

theorem liftStep [Fintype X] (v w : V → ℕ) (a : allowed M f w) (u : v ≤ w) :
    Path M (least M f v) (least M f w) :=
  (reach M _ _).mpr ⟨feasible M f v,feasible M f w,
    minimal M f v _ (feasible M f w) (fun i => by rw [extendsValues M f w a]; exact u i)⟩

def observed (r : ℕ → V → ℕ) :=
  ∃ H : ℕ → X → ℕ, H 0 = 0 ∧ (∀ n, Path M (H n) (H (n+1))) ∧
    ∀ n i, H n (f i) = r n i

theorem histories [Fintype X] (r : ℕ → V → ℕ) (start : r 0 = 0) (mono : ∀ n, r n ≤ r (n+1)) :
    observed M f r ↔ ∀ n, allowed M f (r n) := by
  constructor
  · rintro ⟨H,_,p,q⟩ n i j
    rw [← q n i,← q n j]
    exact (ends M (p n)).1 _ _
  · intro h
    refine ⟨fun n => least M f (r n),?_,fun n => liftStep M f _ _ (h (n+1)) (mono n),
      fun n => extendsValues M f _ (h n)⟩
    funext j
    simp [start,least]

variable {Y : Type} (N : Space Y) (g : V → Y)

theorem transfer [Fintype Y] (same : ∀ i j, M.d (f i) (f j) ≤ N.d (g i) (g j))
    (r : ℕ → V → ℕ) (h : observed M f r) : observed N g r := by
  obtain ⟨H,z,p,q⟩ := h
  apply (histories N g r _ _).mpr
  · intro n i j
    rw [← q n i,← q n j]
    exact ((ends M (p n)).1 _ _).trans (Nat.add_le_add_left (same i j) _)
  · funext i
    rw [← q 0 i,z]
    rfl
  · intro n i
    rw [← q n i,← q (n+1) i]
    exact (ends M (p n)).2.2 _

omit [Fintype V] in
theorem detect [Fintype X] (h : ∀ r, observed M f r → observed N g r) (i j : V) :
    M.d (f i) (f j) ≤ N.d (g i) (g j) := by
  let w := fun a => M.d a (f j)
  have l : legal M w := by
    intro a b
    unfold w
    rw [Nat.add_comm]
    exact M.tri a b (f j)
  let H : ℕ → X → ℕ := fun n => if n = 0 then 0 else w
  have p : ∀ n, Path M (H n) (H (n+1)) := by
    intro n
    cases n with
    | zero => exact (reach M 0 w).mpr ⟨fun _ _ => Nat.zero_le _,l,fun _ => Nat.zero_le _⟩
    | succ n => exact Path.done l
  obtain ⟨K,_,u,v⟩ := h (fun n a => H n (f a)) ⟨H,rfl,p,fun _ _ => rfl⟩
  have b := (ends N (u 1)).1 (g i) (g j)
  rw [v 1 i,v 1 j] at b
  simpa [H,w,M.zero] using b

theorem classification [Fintype X] [Fintype Y] :
    (∀ r, observed M f r ↔ observed N g r) ↔
    (∀ i j, M.d (f i) (f j) = N.d (g i) (g j)) := by
  constructor
  · intro h i j
    exact le_antisymm (detect M f N g (fun r => (h r).mp) i j)
      (detect N g M f (fun r => (h r).mpr) i j)
  · intro h r
    exact ⟨transfer M f N g (fun i j => (h i j).le) r,
      transfer N g M f (fun i j => (h i j).ge) r⟩

def cube (n : ℕ) : Space (Fin n → Bool) where
  d x y := ∑ i, if x i = y i then 0 else 1
  zero := by intro x; simp
  pos := by
    intro x y h
    obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by by_contra! e; exact h (funext e)
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [ne]⟩
  symm := by intro x y; simp [eq_comm]
  tri := by
    intro x y z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> first | omega | grind

def line (n : ℕ) : Space (Fin (n+1)) where
  d x y := (x.val-y.val)+(y.val-x.val)
  zero := by intro x; omega
  pos := by intro x y h; omega
  symm := by intro x y; omega
  tri := by intro x y z; omega

theorem opposite (n : ℕ) (r : ℕ → Bool → ℕ) :
    observed (line n) (fun b => if b then Fin.last n else 0) r ↔
    observed (cube n) (fun b _ => b) r := by
  apply (classification _ _ _ _).mpr
  intro i j
  cases i <;> cases j <;> simp [cube,line]

theorem rigid (a b : X) (n : ℕ) (geod : ∀ z, M.d z a + M.d z b = n)
    (h : X → ℕ) (l : legal M h) (u : h a = 0) (v : h b = n) (z : X) :
    h z = M.d z a := by
  have p := l z a
  have q := l b z
  rw [M.symm b z] at q
  have r := geod z
  omega

theorem twiceMass [Fintype X] (a b : X) (n : ℕ)
    (geod : ∀ z, M.d z a + M.d z b = n) (swap : X ≃ X)
    (op : ∀ z, M.d (swap z) a = M.d z b)
    (h : X → ℕ) (l : legal M h) (u : h a = 0) (v : h b = n) :
    2 * ∑ z, h z = Fintype.card X * n := by
  rw [two_mul]
  have aux : (∑ z, h z) + ∑ z, h (swap z) = Fintype.card X * n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _z : X, n := by
        apply Finset.sum_congr rfl
        intro z _
        rw [rigid M a b n geod h l u v z,rigid M a b n geod h l u v (swap z),op,geod]
      _ = _ := by simp
  rwa [Equiv.sum_comp swap h] at aux

theorem lineMass (n : ℕ) (h : Fin (n+1) → ℕ) (l : legal (line n) h)
    (u : h 0 = 0) (v : h (Fin.last n) = n) :
    2 * ∑ z, h z = (n+1)*n := by
  have g : ∀ z, (line n).d z 0 + (line n).d z (Fin.last n) = n := by
    intro z
    simp [line]
    omega
  let s : Fin (n+1) ≃ Fin (n+1) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have q : ∀ z, (line n).d (s z) 0 = (line n).d z (Fin.last n) := by
    intro z
    simp [line,s,Fin.rev]
    omega
  simpa using twiceMass (line n) _ _ n g s q h l u v

theorem cubeMass (n : ℕ) (h : (Fin n → Bool) → ℕ) (l : legal (cube n) h)
    (u : h (fun _ => false) = 0) (v : h (fun _ => true) = n) :
    2 * ∑ z, h z = 2^n*n := by
  let a : Fin n → Bool := fun _ => false
  let b : Fin n → Bool := fun _ => true
  have g : ∀ z, (cube n).d z a + (cube n).d z b = n := by
    intro z
    simp only [cube,a,b,← Finset.sum_add_distrib]
    conv_rhs => rw [show n = ∑ _i : Fin n, (1:ℕ) by simp]
    apply Finset.sum_congr rfl
    intro i _
    cases z i <;> simp
  let flip := fun z : Fin n → Bool => fun i => !(z i)
  have inv : Function.Involutive flip := by intro z; funext i; simp [flip]
  let s := inv.toPerm
  have q : ∀ z, (cube n).d (s z) a = (cube n).d z b := by
    intro z
    change (cube n).d (flip z) a = _
    simp [cube,flip,a,b]
  simpa [Fintype.card_fun] using twiceMass (cube n) a b n g s q h l u v

omit [Fintype V] in
theorem attainable [Fintype X] (a b : X) :
    ∃ h, Path M 0 h ∧ h a = 0 ∧ h b = M.d b a := by
  refine ⟨fun z => M.d z a,?_,M.zero a,rfl⟩
  refine (reach M _ _).mpr ⟨fun _ _ => Nat.zero_le _,?_,fun _ => Nat.zero_le _⟩
  intro i j
  rw [Nat.add_comm]
  exact M.tri i j a

end
end DeepThought.MetricHistory
