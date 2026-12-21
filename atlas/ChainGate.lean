import Std
import ChainOrder
namespace DeepThought.ChainGate
open DeepThought.ParityChain DeepThought.ChainMemory DeepThought.ChainRelations DeepThought.ChainOrder

def zero : Row := fun _ => false
def affine (g : Row → Bool) :=
  ∀ x y, g (mix x y) = ((g x ^^ g y) ^^ g zero)

private theorem nilRun (m : Nat) : run m zero = zero :=
  funext fun i => stays (n:=0) (x:=zero) (fun _ _ => rfl) m i (by omega)

-- At the minimum support size, each coordinate can be switched
-- independently on the support while complementing the whole output.
variable {m w : Nat} {L : List Nat}

private theorem switchOne (a : Mask m L w) (J : List Nat) (le : J.length ≤ 2^w)
    (g : Row → Bool) (localG : supported g J) (before : survives m g)
    (lost : ¬ survives (m+1) g) (i : Nat) (hi : i ∈ J) :
    ∃ u, run m u = (fun _ => true) ∧ u i = true ∧ ∀ j ∈ J, j ≠ i → u j = false := by
  obtain ⟨c,_,_,hit⟩ := partition a
  obtain ⟨r,hr,miss⟩ := missing (2^w) ((J.erase i).map c) (by
    rw [List.length_map,List.length_erase_of_mem hi]; have := Nat.two_pow_pos w; omega)
  let u := indicator c r
  have h : run m u = fun _ => true := hit r hr
  have clean : ∀ j ∈ J, j ≠ i → u j = false := by
    intro j hj ne
    have b : c j ≠ r := fun e => miss (List.mem_map.mpr ⟨j,(List.mem_erase_of_ne ne).mpr hj,e⟩)
    simp [u,indicator,b]
  refine ⟨u,h,?_,clean⟩
  cases e : u i with
  | true => rfl
  | false =>
    exfalso
    apply lost
    intro x y eq
    rcases alternatives (run m x) (run m y) eq with same | other
    · exact before x y same
    · have b : run m x = run m (mix y u) := by rw [linear,h,other]
      apply (before _ _ b).trans
      apply localG
      intro j hj
      by_cases ne : j = i
      · subst j; simp [mix,e]
      · simp [mix,clean j hj ne]

theorem constantImage (a : Mask m L w) (J : List Nat) (le : J.length ≤ 2^w)
    (g : Row → Bool) (localG : supported g J) (before : survives m g)
    (lost : ¬ survives (m+1) g) (x : Row) :
    ∃ u b, (∀ j ∈ J, u j = x j) ∧ run m u = fun _ => b := by
  have aux (K : List Nat) (sub : ∀ j ∈ K, j ∈ J) :
      ∃ u b, (∀ j ∈ K, u j = x j) ∧ run m u = fun _ => b := by
    induction K with
    | nil => exact ⟨zero,false,by simp,nilRun m⟩
    | cons i K ih =>
      obtain ⟨u,b,matchK,eq⟩ := ih (fun j hj => sub j (by simp [hj]))
      by_cases e : u i = x i
      · exact ⟨u,b,by simpa [e] using matchK,eq⟩
      obtain ⟨z,h,one,clear⟩ := switchOne a J le g localG before lost i (sub i (by simp))
      refine ⟨mix u z,b ^^ true,?_,?_⟩
      · intro j hj
        by_cases ne : j = i
        · subst j; unfold mix; rw [one]; revert e; cases u i <;> cases x i <;> decide
        · have q := matchK j (by simpa [ne] using hj)
          simp [mix,q,clear j (sub j hj) ne]
      · rw [linear,h,eq]; rfl
  exact aux J (fun _ h => h)

theorem minimumAffine (a : Mask m L w) (J : List Nat) (le : J.length ≤ 2^w)
    (g : Row → Bool) (localG : supported g J) (before : survives m g)
    (lost : ¬ survives (m+1) g) : affine g := by
  intro x y
  obtain ⟨u,b,hu,eu⟩ := constantImage a J le g localG before lost x
  obtain ⟨v,c,hv,ev⟩ := constantImage a J le g localG before lost y
  have both : g (mix u v) = g (mix x y) :=
    localG _ _ (fun j hj => by simp [mix,hu j hj,hv j hj])
  rw [← both,← localG u x hu,← localG v y hv]
  have e := linear m u v
  rw [eu,ev] at e
  cases b <;> cases c
  · rw [before u zero (eu.trans (nilRun m).symm),before (mix u v) v (e.trans ev.symm)]
    cases g zero <;> cases g v <;> rfl
  · rw [before u zero (eu.trans (nilRun m).symm),before (mix u v) v (e.trans ev.symm)]
    cases g zero <;> cases g v <;> rfl
  · rw [before v zero (ev.trans (nilRun m).symm),before (mix u v) u (e.trans eu.symm)]
    simp
  · rw [before u v (eu.trans ev.symm),before (mix u v) zero (e.trans (nilRun m).symm)]
    simp

-- Gate the disappearing endpoint by a comparison that survives a longer time.
def gate (m k : Nat) (x : Row) := run m x 0 && run (2^k) x 0

private theorem later (k : Nat) (lt : m < 2^k) (x y : Row) (eq : run m x = run m y) :
    run (2^k) x = run (2^k) y := by
  have aux (j : Nat) : run (m+j) x = run (m+j) y := by
    induction j with
    | zero => exact eq
    | succ j ih => rw [← Nat.add_assoc,run,run,ih]
  simpa [Nat.add_sub_cancel' (Nat.le_of_lt lt)] using aux (2^k-m)

private theorem signal (m : Nat) : run m (spike 0) = spike 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run,ih]; funext i; simp [step,spike]

theorem nonlinear (m k : Nat) (lt : m < 2^k) : ¬ affine (gate m k) := by
  intro h
  have a := h (spike 0) (spike (2^k))
  have b : run m (spike (2^k)) 0 = false := by
    have e : run m (spike (2^k)) 0 = run m zero 0 := locality m 0 (by
      intro j _ hj; simp [zero,spike,show j ≠ 2^k by omega])
    rw [e,nilRun]; rfl
  unfold gate at a
  rw [linear,linear,signal,signal,nilRun,nilRun,leap k (spike (2^k))] at a
  simp [mix,b,spike,zero,show 0 ≠ 2^k by omega] at a
  rw [leap] at a
  simp [spike,show 0 ≠ 2^k by omega] at a

theorem disappears (a : Mask m L w) (k : Nat) (lt : m < 2^k) :
    survives m (gate m k) ∧ ¬ survives (m+1) (gate m k) := by
  constructor
  · intro x y eq
    unfold gate
    rw [later k lt x y eq,eq]
  · intro h
    obtain ⟨c,_,_,hit⟩ := partition a
    let u := indicator c 0
    have v : run m u = fun _ => true := hit 0 (Nat.two_pow_pos w)
    have eq : run (m+1) (mix (spike 0) u) = run (m+1) (spike 0) := by
      rw [run,run,linear,v]
      funext i
      simp [step,mix]
    have bad := h _ _ eq
    have e : run (2^k) (mix (spike 0) u) = run (2^k) (spike 0) := by
      by_cases b : 2^k = m+1
      · rw [b]; exact eq
      · exact later k (by omega : m+1 < 2^k) _ _ eq
    unfold gate at bad
    rw [e,linear,signal,signal,v] at bad
    contradiction

theorem tight (a : Mask m L w) (k : Nat) (lt : m < 2^k) :
    (2^k :: L).length = 2^w+1 ∧ supported (gate m k) (2^k :: L) ∧
    ¬ affine (gate m k) ∧ survives m (gate m k) ∧ ¬ survives (m+1) (gate m k) := by
  refine ⟨by simp [(size a).2],?_,nonlinear m k lt,disappears a k lt⟩
  intro x y h
  have z : 0 ∈ L := by
    clear lt
    induction a with
    | base => simp
    | grow => simp_all
  have q := (sharp a).2.2.1 x y (fun i hi => h i (by simp [hi]))
  have b := (dual a []).2.2.1
  unfold gate
  rw [b x,b y,q,leap,leap,h 0 (by simp [z]),Nat.zero_add,h (2^k) (by simp)]

theorem nonlinearMinimum (a : Mask m L w) (g : Row → Bool) (J : List Nat)
    (localG : supported g J) (non : ¬ affine g)
    (before : survives m g) (lost : ¬ survives (m+1) g) :
    2^w + 1 ≤ J.length :=
  Nat.lt_of_not_ge fun le => non (minimumAffine a J le g localG before lost)

end DeepThought.ChainGate
