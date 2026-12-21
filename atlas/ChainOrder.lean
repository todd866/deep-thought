import Std
import ChainRelations
namespace DeepThought.ChainOrder
open DeepThought.ParityChain DeepThought.ChainMemory DeepThought.ChainRelations

def indicator (c : Nat → Nat) (r : Nat) : Row := fun i => decide (c i = r)
def refineAt (c : Nat → Nat) (p i : Nat) := 2 * c i + (i / p) % 2

private theorem split (c : Nat → Nat) (k r : Nat) (h : ∀ i, c (i+2^k) = c i) :
    run (2^k) (indicator (refineAt c (2^k)) r) = indicator c (r/2) := by
  funext i
  rw [leap]
  unfold indicator refineAt
  rw [h,Nat.add_div_right i (Nat.two_pow_pos k)]
  by_cases a : 2*c i + i/2^k%2 = r
  · rw [decide_eq_true a,decide_eq_false (by omega : 2*c i + (i/2^k+1)%2 ≠ r),
        decide_eq_true (by omega : c i = r/2)]
    rfl
  · by_cases b : 2*c i + (i/2^k+1)%2 = r
    · rw [decide_eq_false a,decide_eq_true b,decide_eq_true (by omega : c i = r/2)]
      rfl
    · rw [decide_eq_false a,decide_eq_false b,decide_eq_false (by omega : c i ≠ r/2)]
      rfl

private theorem add (u v : Nat) (x : Row) : run (u+v) x = run v (run u x) := by
  induction v with
  | zero => rfl
  | succ v ih => rw [← Nat.add_assoc,run,ih,run]

variable {m w : Nat} {L : List Nat}

-- Label positions by the bits of their index at the set-bit places of m.
theorem partition (a : Mask m L w) : ∃ c : Nat → Nat,
    (∀ i, c i < 2^w) ∧ (∀ k, m < 2^k → ∀ i, c (i+2^k) = c i) ∧
    ∀ r < 2^w, run m (indicator c r) = fun _ => true := by
  induction a with
  | base =>
    refine ⟨fun _ => 0,by simp,by simp,?_⟩
    intro r hr
    simp at hr
    subst r; rfl
  | @grow n k v M _ lt ih =>
    obtain ⟨c,bound,period,hit⟩ := ih
    refine ⟨refineAt c (2^k),?_,?_,?_⟩
    · intro i; unfold refineAt; rw [Nat.pow_succ]; have := bound i; omega
    · intro j hj i
      have big : k+1 ≤ j := by
        apply Classical.byContradiction; intro h
        have := Nat.pow_le_pow_right (by decide : 2>0) (by omega : j ≤ k)
        omega
      obtain ⟨q,hq⟩ := Nat.pow_dvd_pow 2 big
      unfold refineAt
      rw [period j (by omega)]
      have e : 2^j = 2^k * (2*q) := by rw [hq,Nat.pow_succ,Nat.mul_assoc]
      rw [e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),Nat.add_mul_mod_self_left]
    · intro r hr
      rw [Nat.pow_succ] at hr
      rw [Nat.add_comm n,add,split c k r (period k lt),hit _ (by omega)]

def supported {A : Type} (g : Row → A) (J : List Nat) :=
  ∀ x y : Row, (∀ i ∈ J, x i = y i) → g x = g y

theorem lower {A : Type} (a : Mask m L w) (J : List Nat) (lt : J.length < 2^w)
    (g : Row → A) (localG : supported g J) (before : survives m g) :
    survives (m+1) g := by
  obtain ⟨c,_,_,hit⟩ := partition a
  obtain ⟨r,hr,miss⟩ := missing (2^w) (J.map c) (by simpa)
  intro x y eq
  rcases alternatives (run m x) (run m y) eq with same|other
  · exact before x y same
  · have h : run m x = run m (mix y (indicator c r)) := by rw [linear,hit r hr,other]
    apply (before _ _ h).trans
    apply localG
    intro i hi
    have ne : c i ≠ r := fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩)
    simp [mix,indicator,ne]

private theorem localFold (J : List Nat) : supported (fold J) J := by
  intro x y h
  induction J with
  | nil => rfl
  | cons j J ih =>
    rw [fold,fold,h j (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem sharp (a : Mask m L w) :
    L.Nodup ∧ L.length = 2^w ∧ supported (fold L) L ∧
    survives m (fold L) ∧ ¬ survives (m+1) (fold L) := by
  have endpoint (x : Row) : fold L x = run m x 0 := by simpa using (expand a x 0).symm
  refine ⟨(size a).1,(size a).2,localFold L,?_,?_⟩
  · intro x y eq; rw [endpoint,endpoint,eq]
  · intro after
    obtain ⟨c,_,_,hit⟩ := partition a
    have h := hit 0 (Nat.two_pow_pos w)
    let z : Row := fun _ => false
    have hz : sized 0 z := fun _ _ => rfl
    have e : run m z = z := funext fun i => stays hz _ i (by omega)
    have bad := after (indicator c 0) z (by
      rw [run,run,h,e]; funext i; rfl)
    rw [endpoint,endpoint,h,e] at bad
    contradiction

-- Even an input-dependent certificate at a distinguished row must
-- meet every colour class. Its list need not work on other inputs.
theorem certificate {A : Type} (a : Mask m L w) (g : Row → A) (before : survives m g)
    (x y : Row) (collapse : run (m+1) x = run (m+1) y) (diff : g x ≠ g y)
    (J : List Nat) (cert : ∀ z : Row, (∀ i ∈ J, z i = x i) → g z = g x) :
    2^w ≤ J.length := by
  obtain ⟨c,_,_,hit⟩ := partition a
  rcases alternatives (run m y) (run m x) collapse.symm with same|other
  · exact False.elim (diff (before _ _ same.symm))
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨r,hr,miss⟩ := missing (2^w) (J.map c) (by simpa)
  have h : run m y = run m (mix x (indicator c r)) := by rw [linear,hit r hr,other]
  have v := cert (mix x (indicator c r)) (by
    intro i hi
    have ne : c i ≠ r := fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩)
    simp [mix,indicator,ne])
  exact diff (v.symm.trans (before _ _ h).symm)

-- The temporal sample mask for m finite cells is the spatial loss
-- mask for tick m+1, with its zero entry removed and indices shifted.
theorem dual (a : Mask m L w) (J : List Nat) :
    (sufficesFor m (fun t => t ∈ J) ↔ ∀ t, t+1 ∈ L → t ∈ J) ∧
    (∀ x, parity m x = fold L (pad (trace x))) ∧
    (∀ x, run m x 0 = fold L x) ∧ ¬ survives (m+1) (fold L) := by
  exact ⟨exactMask a _,decode a,fun x => by simpa using expand a x 0,(sharp a).2.2.2.2⟩
end DeepThought.ChainOrder
