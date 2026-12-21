import Std
import ChainOrder
namespace DeepThought.ChainDegree
open DeepThought.ParityChain DeepThought.ChainMemory DeepThought.ChainRelations DeepThought.ChainOrder

-- Nonzero d-fold coordinate difference, the Boolean degree >= d test.
def diff (i : Nat) (g : Row → Bool) (x : Row) := g x ^^ g (mix x (spike i))
def degree : Nat → (Row → Bool) → Prop
  | 0, g => ∃ x, g x = true
  | d+1, g => ∃ i, degree d (diff i g)

theorem nonzero {g : Row → Bool} {d : Nat} (h : degree d g) : ∃ x, g x = true := by
  induction d generalizing g with
  | zero => exact h
  | succ d ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx⟩ := ih hi
    unfold diff at hx
    cases e : g x with
    | true => exact ⟨x,e⟩
    | false => exact ⟨_,by simpa [e] using hx⟩

theorem delete {J : List Nat} {g : Row → Bool} (h : supported g J) (i : Nat) :
    supported (diff i g) (J.erase i) := by
  intro x y same
  have other (j : Nat) (hj : j ∈ J) (ne : j ≠ i) : x j = y j :=
    same j ((List.mem_erase_of_ne ne).mpr hj)
  unfold diff
  by_cases e : x i = y i
  · have eq (j : Nat) (hj : j ∈ J) : x j = y j := by
      by_cases a : j = i
      · rwa [a]
      · exact other j hj a
    rw [h x y eq,h (mix x (spike i)) (mix y (spike i)) (fun j hj => by simp [mix,eq j hj])]
  · have a : g x = g (mix y (spike i)) := by
      apply h
      intro j hj
      by_cases b : j = i
      · subst j; simp [mix,spike]; revert e; cases x i <;> cases y i <;> decide
      · simp [mix,spike,b,other j hj b]
    have b : g (mix x (spike i)) = g y := by
      apply h
      intro j hj
      by_cases q : j = i
      · subst j; simp [mix,spike]; revert e; cases x i <;> cases y i <;> decide
      · simp [mix,spike,q,other j hj q]
    rw [a,b,Bool.xor_comm]

def covers (c : Nat → Nat) (p : Nat) (J : List Nat) :=
  ∀ r < p, ∀ s < p, r ≠ s → ∃ i ∈ J, c i = r ∨ c i = s

private theorem count {c : Nat → Nat} {p : Nat} {J : List Nat} (h : covers c p J) :
    p ≤ J.length + 1 := by
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨r,hr,miss⟩ := missing p (J.map c) (by rw [List.length_map]; omega)
  obtain ⟨s,hs,gone⟩ := missing p (r :: J.map c) (by simpa)
  obtain ⟨i,hi,a|a⟩ := h r hr s hs (by intro e; subst s; simp at gone)
  · exact miss (List.mem_map.mpr ⟨i,hi,a⟩)
  · exact gone (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,a⟩))

variable {m w : Nat} {L : List Nat}

private theorem dropOne {c : Nat → Nat} {p : Nat}
    (hit : ∀ r < p, run m (indicator c r) = fun _ => true)
    {J : List Nat} {g : Row → Bool} (h : supported g J) (keep : survives m g)
    (all : covers c p J) (i : Nat) (nz : ∃ x, diff i g x = true) :
    i ∈ J ∧ covers c p (J.erase i) := by
  obtain ⟨x,hx⟩ := nz
  have ne : g x ≠ g (mix x (spike i)) := by
    intro e; simp [diff,e] at hx
  constructor
  · apply Classical.byContradiction
    intro miss
    exact ne (h _ _ fun j hj => by simp [mix,spike,show j ≠ i by intro e; subst j; contradiction])
  · intro r hr s hs rs
    apply Classical.byContradiction
    intro absent
    have avoid (j) (hj : j ∈ J) (a : j ≠ i) : ¬ (c j = r ∨ c j = s) :=
      fun b => absent ⟨j,(List.mem_erase_of_ne a).mpr hj,b⟩
    obtain ⟨j,hj,b⟩ := all r hr s hs rs
    have ji : j = i := Classical.byContradiction (fun a => avoid j hj a b)
    subst j
    let u := mix (indicator c r) (indicator c s)
    have eq : run m x = run m (mix x u) := by
      unfold u
      rw [linear,linear,hit r hr,hit s hs]
      funext t; simp [mix]
    apply ne
    apply (keep _ _ eq).trans
    apply h
    intro j hj'
    by_cases a : j = i
    · subst j; rcases b with e|e <;> simp [u,mix,indicator,spike,e,rs,Ne.symm rs]
    · have q := avoid j hj' a
      simp [u,mix,indicator,spike,a,show c j ≠ r by omega,show c j ≠ s by omega]

theorem lowerBound (a : Mask m L w) {d : Nat} (g : Row → Bool) (J : List Nat)
    (h : supported g J) (keep : survives m g) (lost : ¬ survives (m+1) g)
    (deg : degree d g) : 2^w + d ≤ J.length + 1 := by
  obtain ⟨c,_,_,hit⟩ := partition a
  have all : covers c (2^w) J := by
    intro r hr s _ _
    apply Classical.byContradiction
    intro absent
    apply lost
    intro x y eq
    rcases alternatives (run m x) (run m y) eq with same|other
    · exact keep x y same
    · have b : run m x = run m (mix y (indicator c r)) := by rw [linear,hit r hr,other]
      apply (keep _ _ b).trans
      apply h
      intro j hj
      have e : c j ≠ r := fun q => absent ⟨j,hj,Or.inl q⟩
      simp [mix,indicator,e]
  clear lost
  induction d generalizing g J with
  | zero => exact count all
  | succ d ih =>
    obtain ⟨i,di⟩ := deg
    have b := dropOne hit h keep all i (nonzero di)
    have stable : survives m (diff i g) := by
      intro x y eq
      unfold diff
      rw [keep x y eq,keep (mix x (spike i)) (mix y (spike i)) (by rw [linear,linear,eq])]
    have q := ih _ _ (delete h i) stable di b.2
    rw [List.length_erase_of_mem b.1] at q
    have := List.length_pos_of_mem b.1
    omega

private theorem signal (m : Nat) : run m (spike 0) = spike 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run,ih]; funext i; simp [step,spike]

private theorem later (k : Nat) (lt : m ≤ 2^k) (x y : Row) (eq : run m x = run m y) :
    run (2^k) x = run (2^k) y := by
  have aux (j : Nat) : run (m+j) x = run (m+j) y := by
    induction j with
    | zero => exact eq
    | succ j ih => rw [← Nat.add_assoc,run,run,ih]
  simpa [Nat.add_sub_cancel' lt] using aux (2^k-m)

-- Strong witness keeps the same pair of starting rows distinguished.
theorem construction (a : Mask m L w) (d : Nat) :
    ∃ (J : List Nat) (g : Row → Bool) (y : Row),
      J.length = 2^w + d ∧ 0 ∈ J ∧ supported g J ∧ survives m g ∧
      run (m+1) (spike 0) = run (m+1) y ∧ g (spike 0) = true ∧ g y = false ∧
      degree (d+1) g := by
  induction d with
  | zero =>
    have z : 0 ∈ L := by
      induction a with
      | base => simp
      | grow _ _ ih => exact List.mem_append_left _ ih
    obtain ⟨c,_,_,hit⟩ := partition a
    let u := indicator c 0
    have v : run m u = fun _ => true := hit 0 (Nat.two_pow_pos w)
    have e (x : Row) : fold L x = run m x 0 := by simpa using (expand a x 0).symm
    refine ⟨L,fold L,mix (spike 0) u,(size a).2,z,(sharp a).2.2.1,(sharp a).2.2.2.1,?_,?_,?_,?_⟩
    · rw [run,run,linear,v]; funext i; simp [step,mix]
    · rw [e,signal]; rfl
    · rw [e,linear,signal,v]; rfl
    · refine ⟨0,spike 0,?_⟩
      unfold diff
      rw [e,e,linear,signal]
      rfl
  | succ d ih =>
    obtain ⟨J,g,y,len,z,localG,keep,eq,hx,hy,deg⟩ := ih
    let k := m + J.sum
    have big : k < 2^k := Nat.lt_two_pow_self
    have lt : m < 2^k := by unfold k at *; omega
    have miss : 2^k ∉ J := by
      intro mem
      have b : ∀ (K : List Nat) (i : Nat), i ∈ K → i ≤ K.sum := by
        intro K i
        induction K with
        | nil => simp
        | cons j K ih =>
          intro e
          rw [List.sum_cons]
          rcases List.mem_cons.mp e with rfl|r
          · omega
          · have := ih r; omega
      have := b J _ mem
      unfold k at *; omega
    let f := fun x => g x && run (2^k) x 0
    refine ⟨2^k :: J,f,y,by simp [len,Nat.add_assoc],by simp [z],?_,?_,eq,?_,?_,?_⟩
    · intro x v same
      unfold f
      rw [localG x v (fun j hj => same j (by simp [hj])),leap,leap,
          same 0 (by simp [z]),Nat.zero_add,same (2^k) (by simp)]
    · intro x v b
      unfold f
      rw [keep x v b,later k (Nat.le_of_lt lt) x v b]
    · unfold f; rw [hx,signal]; rfl
    · simp [f,hy]
    · refine ⟨2^k,?_⟩
      have back : diff (2^k) f = g := by
        funext x
        have same : g (mix x (spike (2^k))) = g x := by
          apply localG
          intro j hj
          have ne : j ≠ 2^k := by intro e; subst j; contradiction
          simp [mix,spike,ne]
        unfold diff f
        rw [same,leap,leap,Nat.zero_add]
        simp [mix,spike,show 0 ≠ 2^k by omega]
        cases g x <;> cases x 0 <;> cases x (2^k) <;> rfl
      rwa [back]
theorem exactDegree (a : Mask m L w) (d : Nat) :
    ∃ (J : List Nat) (g : Row → Bool),
      J.length = 2^w + d ∧ supported g J ∧ survives m g ∧ ¬ survives (m+1) g ∧
      degree (d+1) g ∧ ¬ degree (d+2) g := by
  obtain ⟨J,g,y,len,_,localG,keep,eq,hx,hy,deg⟩ := construction a d
  have lost : ¬ survives (m+1) g := by
    intro h
    have e := h _ _ eq
    rw [hx,hy] at e
    contradiction
  refine ⟨J,g,len,localG,keep,lost,deg,?_⟩
  intro more
  have := lowerBound a g J localG keep lost more
  omega

end DeepThought.ChainDegree
