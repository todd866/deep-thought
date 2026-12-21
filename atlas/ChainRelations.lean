import Std
import ChainBoundary
namespace DeepThought.ChainRelations
open DeepThought.ParityChain DeepThought.ChainMemory DeepThought.ChainBoundary

def survives {A : Type} (m : Nat) (g : Row → A) :=
  ∀ x y, run m x = run m y → g x = g y
def pair (i d : Nat) (x : Row) := x i ^^ x (i+d)

private theorem add (u v : Nat) (x : Row) : run (u+v) x = run v (run u x) := by
  induction v with
  | zero => rfl
  | succ v ih => rw [← Nat.add_assoc,run,ih,run]

private theorem killed {m : Nat} {u : Row} (h : sized m u) :
    run m (trace u) = fun _ => false := by
  have z : trace (run m (trace u)) = fun _ => false := by
    funext t
    rw [ChainBoundary.shift,involution,h _ (by omega)]
  have a := congrArg trace z
  rw [involution] at a
  have b : sized 0 (fun _ => false) := fun _ _ => rfl
  exact a.trans (funext fun i => stays b i 0 (by omega))

theorem testReturn (m i d : Nat) (h : survives m (pair i d)) : returns m d := by
  intro x hx
  let p := 2^(m+i)
  have a : m+i < p := Nat.lt_two_pow_self
  let u := run (p-i) x
  have e : run i u = x := by
    unfold u
    rw [← add,Nat.sub_add_cancel (by omega : i ≤ p)]
    exact cycle (k:=m+i) (by omega) hx
  have z : sized 0 (fun _ => false) := fun _ _ => rfl
  have b := h (trace u) (fun _ => false)
    ((killed (stays hx _)).trans (funext fun j => (stays z m j (by omega)).symm))
  change (run i u 0 ^^ run (i+d) u 0) = false at b
  rw [add i d,e] at b
  symm; simpa using b

theorem pairLaw (m i d k : Nat) (lo : 2^k < m) (hi : m ≤ 2^(k+1)) :
    survives m (pair i d) ↔ 2^(k+1) ∣ d := by
  constructor
  · exact fun h => required _ _ _ lo (testReturn _ _ _ h)
  · rintro ⟨q,rfl⟩ x y eq
    have e : run (2^(k+1)) x = run (2^(k+1)) y := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj,add,add,eq]
    induction q with
    | zero => simp [pair]
    | succ q ih =>
      let j := i+2^(k+1)*q
      have b := congrFun e j
      rw [leap,leap] at b
      unfold pair at ih ⊢
      rw [Nat.mul_succ,← Nat.add_assoc]
      rw [show (x i ^^ x (j+2^(k+1))) = ((x i ^^ x j) ^^ (x j ^^ x (j+2^(k+1)))) by
        simp]
      rw [b,show (x i ^^ x j) = (y i ^^ y j) from ih]
      simp [j]

-- At the last step of a dyadic block, losing one more bit
-- changes no observable that ignores a whole residue class.
def stripe (p r : Nat) : Row := fun i => decide (i % p = r)

private theorem readBlock (k : Nat) (x : Row) :
    run (2^k-1) x 0 = parity (2^k) x := by
  have a (n : Nat) : parity n (clip n x) = parity n x := by
    have h (m : Nat) (le : m ≤ n) : parity m (clip n x) = parity m x := by
      induction m with
      | zero => rfl
      | succ m ih => rw [parity,parity,ih (by omega)]; simp [clip,show m < n by omega]
    exact h n (by omega)
  have pos := Nat.two_pow_pos k
  rw [← a,← cone (2^k) x 0 (2^k-1) (by omega)]
  cases k with
  | zero => simp [parity,run]
  | succ k =>
    apply (snapshot _ _ k (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)
      (Nat.le_refl _)).mpr _ _ (finite _ _)
    rw [Nat.sub_add_cancel pos]; exact Nat.dvd_refl _

private theorem constantRow (x : Row) (h : step x = fun _ => false) (i : Nat) :
    x i = x 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have b := congrFun h i
    change (x i ^^ x (i+1)) = false at b
    have a : x i = x (i+1) := by simpa using b
    exact a.symm.trans ih

private theorem stripeValue (p r : Nat) (hr : r < p) : parity p (stripe p r) = true := by
  have a (j : Nat) (hj : j ≤ p) : parity j (stripe p r) = decide (r < j) := by
    induction j with
    | zero => simp [parity]
    | succ j ih =>
      rw [parity,ih (by omega)]
      unfold stripe
      rw [Nat.mod_eq_of_lt (by omega : j < p)]
      by_cases e : j = r
      · subst j; simp
      · simp [e,show (r < j+1) = (r < j) by apply propext; omega]
  simpa [hr] using a p (by omega)

theorem stripeLoss (k r : Nat) (hr : r < 2^k) :
    run (2^k-1) (stripe (2^k) r) = (fun _ => true) ∧
    run (2^k) (stripe (2^k) r) = (fun _ => false) := by
  have z : run (2^k) (stripe (2^k) r) = (fun _ => false) := by
    funext i
    rw [leap]
    simp [stripe,Nat.add_mod_right]
  have a : step (run (2^k-1) (stripe (2^k) r)) = (fun _ => false) := by
    change run (2^k-1+1) _ = _
    rw [Nat.sub_add_cancel (Nat.two_pow_pos k),z]
  refine ⟨?_,z⟩
  funext i
  rw [constantRow _ a,readBlock,stripeValue _ _ hr]

theorem blockLoss (k : Nat) :
    survives (2^k-1) (parity (2^k)) ∧ ¬ survives (2^k) (parity (2^k)) := by
  constructor
  · intro x y h; rw [← readBlock,← readBlock,h]
  · intro h
    let z : Row := fun _ => false
    have hz : sized 0 z := fun _ _ => rfl
    have e : run (2^k) z = z := funext fun i => stays hz _ i (by omega)
    have a := h (stripe (2^k) 0) z ((stripeLoss k 0 (Nat.two_pow_pos k)).2.trans e.symm)
    rw [stripeValue _ _ (Nat.two_pow_pos k),← readBlock,stays hz _ 0 (by omega)] at a
    contradiction

theorem alternatives (x y : Row) (eq : step x = step y) :
    x = y ∨ x = mix y (fun _ => true) := by
  have z : step (mix x y) = fun _ => false := by
    change run 1 (mix x y) = _
    rw [linear]
    change mix (step x) (step y) = _
    rw [eq]; funext i; simp [mix]
  cases e : mix x y 0 with
  | false =>
    left; funext i
    have b := (constantRow _ z i).trans e
    simpa [mix] using b
  | true =>
    right; funext i
    have b := (constantRow _ z i).trans e
    unfold mix at *
    revert b; dsimp only; cases x i <;> cases y i <;> decide

theorem criterion {A : Type} (g : Row → A) (k r : Nat) (hr : r < 2^k) :
    survives (2^k) g ↔ survives (2^k-1) g ∧ ∀ y, g (mix y (stripe (2^k) r)) = g y := by
  have e := Nat.sub_add_cancel (Nat.two_pow_pos k)
  constructor
  · intro h
    constructor
    · intro x y eq
      apply h
      have b := congrArg step eq
      change run (2^k-1+1) x = run (2^k-1+1) y at b
      rwa [e] at b
    · intro y
      apply h
      rw [linear,(stripeLoss k r hr).2]; funext i; simp [mix]
  · rintro ⟨h,a⟩ x y eq
    have b : step (run (2^k-1) x) = step (run (2^k-1) y) := by
      change run (2^k-1+1) x = run (2^k-1+1) y
      rwa [e]
    rcases alternatives _ _ b with same|other
    · exact h x y same
    · exact (h x (mix y (stripe (2^k) r)) (by rw [linear,(stripeLoss k r hr).1,other])).trans (a y)

theorem missing (p : Nat) (L : List Nat) (lt : L.length < p) :
    ∃ r, r < p ∧ r ∉ L := by
  induction p generalizing L with
  | zero => omega
  | succ p ih =>
    by_cases a : p ∈ L
    · have pos : 0 < L.length := List.length_pos_of_mem a
      obtain ⟨r,hr,no⟩ := ih (L.erase p) (by rw [List.length_erase_of_mem a]; omega)
      exact ⟨r,by omega,fun h => no ((List.mem_erase_of_ne (by omega : r ≠ p)).mpr h)⟩
    · exact ⟨p,by omega,a⟩

theorem threshold {A : Type} (k : Nat) (L : List Nat) (lt : L.length < 2^k)
    (g : Row → A) (localG : ∀ x y : Row, (∀ i ∈ L, x i = y i) → g x = g y) :
    survives (2^k) g ↔ survives (2^k-1) g := by
  obtain ⟨r,hr,no⟩ := missing (2^k) (L.map (fun i => i % 2^k)) (by simpa)
  rw [criterion g k r hr]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro y
  apply localG
  intro i hi
  have ne : i % 2^k ≠ r := fun a => no (List.mem_map.mpr ⟨i,hi,a⟩)
  simp [mix,stripe,ne]

end DeepThought.ChainRelations
