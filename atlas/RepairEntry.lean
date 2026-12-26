import RepairClock

/-! What does it cost to arrive at the exact ready state with a mismatched bit?
A history is indexed by its length and the ages of its flips, newest first. -/
namespace DeepThought.RepairEntry
open Finset Function DeepThought.RepairArchive DeepThought.RepairClock
open scoped Classical
noncomputable section

variable {H : Type} {N L r s t K : ℕ} {w v : Finset ℕ}
variable {U : Gate H} {b h : H} {c : H → ℕ}

abbrev Word := ℕ × Finset ℕ
def layer (t : ℕ) (A : Finset (Finset ℕ)) := A.image (fun w => (t,w))
def window (N K r : ℕ) := (range K).biUnion (fun j => layer (N-j) (scripts (N-j) r))
def extra (N L r : ℕ) := (range (N-L+1)).biUnion (fun t => layer t ((range t).powersetCard r))
def bill (N L r : ℕ) := window N L r ∪ extra N L r

theorem in_layer {A : Finset (Finset ℕ)} :
    (s,w) ∈ layer t A ↔ s = t ∧ w ∈ A := by
  simp [layer,eq_comm,and_comm]

theorem layer_count (t : ℕ) (A : Finset (Finset ℕ)) : (layer t A).card = A.card :=
  card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)

theorem in_window (bound : K ≤ N+1) :
    (s,w) ∈ window N K r ↔ s ≤ N ∧ N < s+K ∧ w ∈ scripts s r := by
  rw [window,mem_biUnion]
  constructor
  · rintro ⟨j,hj,f⟩
    rw [mem_range] at hj
    obtain ⟨a,hv⟩ := in_layer.mp f
    rw [a]
    exact ⟨by omega,by omega,hv⟩
  · rintro ⟨a,d,f⟩
    refine ⟨N-s,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_sub_self a]
    exact in_layer.mpr ⟨rfl,f⟩

theorem window_count (bound : K ≤ N+1) (r : ℕ) : (window N K r).card = cost N K r := by
  have dis : Set.PairwiseDisjoint (↑(range K) : Set ℕ)
      (fun j => layer (N-j) (scripts (N-j) r)) := by
    intro i hi j hj ne
    rw [mem_coe,mem_range] at hi hj
    apply disjoint_left.mpr
    rintro ⟨d,a⟩ x y
    have h₁ := (in_layer.mp x).1
    have h₂ := (in_layer.mp y).1
    omega
  rw [window,card_biUnion dis,cost]
  simp only [layer_count,count]
  exact (Fin.sum_univ_eq_sum_range (fun i => price (N-i) r) K).symm

theorem in_extra :
    (s,w) ∈ extra N L r ↔ s ≤ N-L ∧ w ∈ scripts s r ∧ w.card = r := by
  rw [extra,mem_biUnion]
  constructor
  · rintro ⟨i,hi,f⟩
    rw [mem_range] at hi
    obtain ⟨a,hv⟩ := in_layer.mp f
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hv
    subst s
    exact ⟨by omega,legal.mpr ⟨fun _ e => mem_range.mp (sub e),eq.le⟩,eq⟩
  · rintro ⟨a,d,f⟩
    exact ⟨s,mem_range.mpr (by omega),in_layer.mpr ⟨rfl,mem_powersetCard.mpr
      ⟨fun i e => mem_range.mpr ((legal.mp d).1 i e),f⟩⟩⟩

theorem triangle (n r : ℕ) : (∑ i ∈ range n, i.choose r) = n.choose (r+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem bill_count (le : L ≤ N) (r : ℕ) :
    (bill N L r).card = cost N L r + (N-L+1).choose (r+1) := by
  have dis : Disjoint (window N L r) (extra N L r) := by
    apply disjoint_left.mpr
    rintro ⟨s,w⟩ a d
    have := ((in_window (by omega : L ≤ N+1)).mp a).2.1
    have := (in_extra.mp d).1
    omega
  have diff : Set.PairwiseDisjoint (↑(range (N-L+1)) : Set ℕ)
      (fun i => layer i ((range i).powersetCard r)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨s,w⟩ x y
    exact ne ((in_layer.mp x).1.symm.trans (in_layer.mp y).1)
  rw [bill,card_union_of_disjoint dis,window_count (by omega),extra,card_biUnion diff]
  simp only [layer_count,card_powersetCard,card_range,triangle]

theorem in_bill (le : L ≤ N) :
    (s,w) ∈ bill N L r ↔ s ≤ N ∧ w ∈ scripts s r ∧ (N < s+L ∨ w.card = r) := by
  rw [bill,mem_union,in_window (by omega),in_extra]
  by_cases e : N < s+L
  · have : ¬s ≤ N-L := by omega
    simp [e,this]
  · have a : s ≤ N-L := by omega
    have d : s ≤ N := by omega
    simp [e,a,d]

-- Two words ending together must occupy the same phase and have the
-- same final suffix. The excess initial part returns to the blank.
theorem gap (ok : Ready U c b N L r)
    (p : Run U s w b h) (q : Run U t v b h)
    (hs : s ≤ N) (ht : t ≤ N) (a : w ∈ scripts s r) (d : v ∈ scripts t r)
    (lt : s < t) :
    L ∣ t-s ∧ (past U)^[t-s] b = b ∧ w ⊆ v := by
  have e := (prev_phase ok p hs a).symm.trans (prev_phase ok q ht d)
  have mod : Nat.ModEq L (N-s) (N-t) := e
  have dvd : L ∣ (N-s)-(N-t) := (Nat.modEq_iff_dvd' (by omega)).mp mod.symm
  rw [show (N-s)-(N-t)=t-s by omega] at dvd
  refine ⟨dvd,?_,?_⟩
  · rw [← (inverse_path p).1,← iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact (inverse_path q).1.trans (inverse_path p).1.symm
  · intro i hi
    have lo := (legal.mp a).1 i hi
    exact ((inverse_path q).2 i (by omega)).mp (((inverse_path p).2 i lo).mpr hi)

def Legal (N r : ℕ) (S : Finset Word) :=
  ∀ i a, (i,a) ∈ S → i ≤ N ∧ a ∈ scripts i r

theorem pack [Fintype H] (ok : Ready U c b N L r) {S : Finset Word}
    (inside : Legal N r S)
    (apart : ∀ i j a d z, (i,a) ∈ S → (j,d) ∈ S → i < j →
      Run U i a b z → Run U j d b z → False) : S.card ≤ Fintype.card H := by
  have can (x : ↥S) : ∃ z, Run U x.val.1 x.val.2 b z := by
    obtain ⟨a,d⟩ := inside _ _ x.property
    obtain ⟨z,p,_⟩ := ok _ a _ d
    exact ⟨z,p⟩
  choose f hf using can
  have inj : Injective f := by
    rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,d⟩,hj⟩ e
    have p := hf ⟨(i,a),hi⟩
    have q := hf ⟨(j,d),hj⟩
    rw [e] at p
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (apart i j a d _ hi hj lt p q).elim
    · subst j
      have eq := (recover p (inside _ _ hi).2).symm.trans (recover q (inside _ _ hj).2)
      exact Subtype.ext (Prod.ext rfl eq)
    · exact (apart j i d a _ hj hi gt q p).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem mark_bound [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (mark : archive U L b ≠ ∅) :
    cost N L r + (N-L+1).choose (r+1) ≤ Fintype.card H := by
  rw [← bill_count le]
  apply pack ok
  · intro i a f
    obtain ⟨lo,hv,_⟩ := (in_bill le).mp f
    exact ⟨lo,hv⟩
  intro i j a d z hi hj lt p q
  obtain ⟨si,ai,high⟩ := (in_bill le).mp hi
  obtain ⟨sj,aj,_⟩ := (in_bill le).mp hj
  obtain ⟨div,_,sub⟩ := gap ok p q si sj ai aj lt
  have sep := Nat.le_of_dvd (by omega : 0 < j-i) div
  have eq : a.card = r := high.resolve_left (by omega)
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr mark
  obtain ⟨lk,on'⟩ := mem_filter.mp hk
  rw [mem_range] at lk
  have m : k+i ∈ d := by
    apply ((inverse_path q).2 _ (by omega)).mp
    rwa [iterate_add_apply,(inverse_path p).1]
  have same := eq_of_subset_of_card_le sub ((legal.mp aj).2.trans eq.ge)
  rw [← same] at m
  have := (legal.mp ai).1 _ m
  omega

theorem entry_bound [Fintype H] (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (entry : ∃ x, U (true,x) = (false,b)) :
    cost N L r + (N-L+1).choose (r+1) ≤ Fintype.card H := by
  obtain ⟨x,hx⟩ := entry
  have e := U.symm_apply_eq.mpr hx.symm
  apply mark_bound ok le
  apply nonempty_iff_ne_empty.mp
  exact ⟨0,mem_filter.mpr ⟨mem_range.mpr pos,congrArg Prod.fst e⟩⟩

theorem double_bound [Fintype H] (ok : Ready U c b N L r)
    (diverged : (past U)^[L] b ≠ b) :
    cost N (min (2*L) (N+1)) r ≤ Fintype.card H := by
  have bd := min_le_right (2*L) (N+1)
  rw [← window_count bd]
  apply pack ok
  · intro i a f
    obtain ⟨lo,_,hv⟩ := (in_window bd).mp f
    exact ⟨lo,hv⟩
  intro i j a d z hi hj lt p q
  obtain ⟨si,lo,ai⟩ := (in_window bd).mp hi
  obtain ⟨sj,_,aj⟩ := (in_window bd).mp hj
  obtain ⟨dvd,back,_⟩ := gap ok p q si sj ai aj lt
  have sep := Nat.le_of_dvd (by omega : 0 < j-i) dvd
  have eq : j-i = L := by
    by_contra ne
    have dvd' := Nat.dvd_sub dvd (dvd_refl L)
    have := Nat.le_of_dvd (by omega : 0 < j-i-L) dvd'
    omega
  rw [eq] at back
  exact diverged back

theorem delay_bound [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (delay : U^[L] (false,b) ≠ (false,b)) :
    min (cost N L r + (N-L+1).choose (r+1)) (cost N (min (2*L) (N+1)) r) ≤
      Fintype.card H := by
  by_cases e : archive U L b = ∅
  · apply le_trans (min_le_right _ _)
    apply double_bound ok
    intro fixed
    have loop (i : ℕ) (hi : i ≤ L) : U^[i] (false,(past U)^[i] b) = (false,b) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have off : label U ((past U)^[i] b) = false := by
          have none : i ∉ archive U L b := by rw [e]; simp
          simpa [archive,show i < L by omega] using none
        have eq : U.symm (false,(past U)^[i] b) = (false,past U ((past U)^[i] b)) :=
          Prod.ext off rfl
        rw [iterate_succ_apply' (past U),iterate_succ_apply U,← U.symm_apply_eq.mp eq]
        exact ih (by omega)
    have x := loop L le_rfl
    rw [fixed] at x
    exact delay x
  exact (min_le_left _ _).trans (mark_bound ok le e)

-- Delete histories starting with the return word 00...01. In age
-- coordinates this word puts a single flip at the length of the suffix.
def starts (L t : ℕ) (w : Finset ℕ) :=
  L ≤ t ∧ t-L ∈ w ∧ ∀ i ∈ w, i ≤ t-L

def tree (N L r : ℕ) :=
  (window N (N+1) r).filter (fun z => ¬starts L z.1 z.2)

theorem in_tree : (t,w) ∈ tree N L r ↔
    t ≤ N ∧ w ∈ scripts t r ∧ ¬starts L t w := by
  rw [tree,mem_filter,in_window le_rfl]
  simp only [and_assoc]
  have : N < t + (N+1) := by omega
  simp [this]

theorem tree_upper (pos : 0 < L) (le : L ≤ N) (r : ℕ) :
    (tree N L r).card ≤ (bill N L r).card := by
  let A := window N (N+1) r
  let push := fun z : Word => (z.1+L,insert z.1 z.2)
  have incl : bill N L r ⊆ A := by
    rintro ⟨s,w⟩ m
    obtain ⟨a,hv,_⟩ := (in_bill le).mp m
    exact (in_window le_rfl).mpr ⟨a,by omega,hv⟩
  have kept : tree N L r ⊆ A := filter_subset _ _
  have small {s : ℕ} {w : Finset ℕ} (z : (s,w) ∈ A \ bill N L r) :
      s+L ≤ N ∧ w ∈ scripts s r ∧ w.card < r := by
    obtain ⟨m,e⟩ := mem_sdiff.mp z
    obtain ⟨a,_,hv⟩ := (in_window le_rfl).mp m
    rw [in_bill le] at e
    have bound := (legal.mp hv).2
    exact ⟨by by_contra bad; exact e ⟨a,hv,Or.inl (by omega)⟩,hv,
      by by_contra bad; exact e ⟨a,hv,Or.inr (by omega)⟩⟩
  have front : (A \ bill N L r).image push ⊆ A \ tree N L r := by
    intro x hx
    obtain ⟨⟨s,w⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨bound,hv,lt⟩ := small m
    have low := (legal.mp hv).1
    have prefix' : starts L (s+L) (insert s w) := by
      rw [starts,Nat.add_sub_cancel]
      refine ⟨by omega,mem_insert_self _ _,?_⟩
      intro i hi
      rcases mem_insert.mp hi with e|e
      · exact e.le
      exact (low i e).le
    refine mem_sdiff.mpr ⟨(in_window le_rfl).mpr ⟨bound,by omega,?_⟩,
      fun e => (in_tree.mp e).2.2 prefix'⟩
    apply legal.mpr
    refine ⟨?_,(card_insert_le _ _).trans lt⟩
    intro i hi
    exact lt_of_le_of_lt (prefix'.2.2 i hi) (by omega)
  have inj : Set.InjOn push ↑(A \ bill N L r) := by
    rintro ⟨s,w⟩ m ⟨t,v⟩ n e
    have a : s+L = t+L := congrArg Prod.fst e
    have eq : s = t := by omega
    subst t
    have f : insert s w = insert s v := congrArg Prod.snd e
    have nw : s ∉ w := fun i => (lt_irrefl s) ((legal.mp (small m).2.1).1 _ i)
    have nv : s ∉ v := fun i => (lt_irrefl s) ((legal.mp (small n).2.1).1 _ i)
    have same := congrArg (fun a => Finset.erase a s) f
    simpa [nw,nv] using same
  have m := card_le_card front
  rw [card_image_of_injOn inj,card_sdiff_of_subset incl,card_sdiff_of_subset kept] at m
  have := card_le_card kept
  have := card_le_card incl
  omega

abbrev Node (N L r : ℕ) := ↥(tree N L r)

theorem trimmed (ht : 0 < t) (hx : (t,w) ∈ tree N L r) :
    (t-1,olderSet w) ∈ tree N L r := by
  obtain ⟨bound,mem,normal⟩ := in_tree.mp hx
  apply in_tree.mpr
  refine ⟨by omega,legal.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi
    have := (legal.mp mem).1 _ (mem_olderSet.mp hi)
    omega
  · exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans (legal.mp mem).2)
  · rintro ⟨le,hit,low⟩
    apply normal
    refine ⟨by omega,?_,?_⟩
    · have e := mem_olderSet.mp hit
      rwa [show t-1-L+1=t-L by omega] at e
    · intro j hj
      cases j with
      | zero => omega
      | succ i =>
        have := low i (mem_olderSet.mpr hj)
        omega

def base (N L r : ℕ) : Node N L r :=
  ⟨(0,∅),in_tree.mpr ⟨by omega,legal.mpr (by simp),by simp [starts]⟩⟩

def lead (r : ℕ) (le : L ≤ N) : Node N L r :=
  ⟨(L-1,∅),in_tree.mpr ⟨by omega,legal.mpr (by simp),by simp [starts]⟩⟩

def edgeIn (le : L ≤ N) (x : Node N L r) : Bool × Node N L r :=
  if a : 0 < x.val.1 then
    (decide (0 ∈ x.val.2),⟨(x.val.1-1,olderSet x.val.2),trimmed a x.property⟩)
  else (true,lead r le)

theorem nonroot (pos : 0 < L) (le : L ≤ N) {x : Node N L r} (lt : 0 < x.val.1) :
    edgeIn le x ≠ (true,lead r le) := by
  intro e
  rw [edgeIn,dite_eq_left lt] at e
  have a : x.val.1-1 = L-1 := congrArg (fun p => p.2.val.1) e
  have z : 0 ∈ x.val.2 := of_decide_eq_true (congrArg Prod.fst e)
  have d : olderSet x.val.2 = ∅ := congrArg (fun p => p.2.val.2) e
  have mem := (in_tree.mp x.property).2.2
  have eq : x.val.1 = L := by omega
  apply mem
  rw [starts,eq,Nat.sub_self]
  refine ⟨le_rfl,z,?_⟩
  intro i hi
  cases i with
  | zero => exact le_rfl
  | succ j =>
    have m : j ∈ olderSet x.val.2 := mem_olderSet.mpr hi
    simp [d] at m

theorem zero_node (x : Node N L r) (e : ¬0 < x.val.1) : x = base N L r := by
  have a := (legal.mp (in_tree.mp x.property).2.1).1
  apply Subtype.ext
  apply Prod.ext (show x.val.1 = 0 by omega)
  change x.val.2 = ∅
  exact eq_empty_iff_forall_notMem.mpr fun i hi => e (lt_of_le_of_lt (Nat.zero_le i) (a i hi))

theorem edges_distinct (pos : 0 < L) (le : L ≤ N) :
    Injective (edgeIn (r := r) le) := by
  intro x y e
  by_cases a : 0 < x.val.1
  · by_cases d : 0 < y.val.1
    · rw [edgeIn,dite_eq_left a,edgeIn,dite_eq_left d] at e
      have eq : x.val.1-1 = y.val.1-1 := congrArg (fun p => p.2.val.1) e
      have low : decide (0 ∈ x.val.2) = decide (0 ∈ y.val.2) := congrArg Prod.fst e
      have rest : olderSet x.val.2 = olderSet y.val.2 := congrArg (fun p => p.2.val.2) e
      apply Subtype.ext
      apply Prod.ext (by omega)
      ext i
      cases i with
      | zero => simpa using low
      | succ i => rw [← mem_olderSet,← mem_olderSet,rest]
    · rw [show edgeIn le y = (true,lead r le) by rw [edgeIn,dite_eq_right d]] at e
      exact (nonroot pos le a e).elim
  · by_cases d : 0 < y.val.1
    · rw [show edgeIn le x = (true,lead r le) by rw [edgeIn,dite_eq_right a]] at e
      exact (nonroot pos le d e.symm).elim
    exact (zero_node x a).trans (zero_node y d).symm

theorem make_gate (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ V : Gate (Node N L r), ∀ x, V.symm (false,x) = edgeIn le x := by
  let i : Node N L r → Bool × Node N L r := fun w => (false,w)
  let j := edgeIn (r := r) le
  have hi : Injective i := fun _ _ eq => congrArg Prod.snd eq
  have hj : Injective j := edges_distinct pos le
  let e := (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective j hj)
  refine ⟨e.extendSubtype.symm,fun w => ?_⟩
  have t : i w ∈ Set.range i := ⟨w,rfl⟩
  change e.extendSubtype (i w) = j w
  rw [Equiv.extendSubtype_apply_of_mem e (i w) t]
  change ((Equiv.ofInjective j hj) ((Equiv.ofInjective i hi).symm
    ((Equiv.ofInjective i hi) w))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {V : Gate (Node N L r)}

theorem decoded (le : L ≤ N) (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (x : Node N L r) (i : ℕ) (lo : i ≤ x.val.1) :
    ((past V)^[i] x).val.1 = x.val.1-i ∧
    ∀ j, j ∈ ((past V)^[i] x).val.2 ↔ j+i ∈ x.val.2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    have lt : 0 < ((past V)^[i] x).val.1 := by omega
    rw [iterate_succ_apply',past,rule,edgeIn,dite_eq_left lt]
    dsimp only
    constructor
    · omega
    · intro j
      rw [mem_olderSet,d,show j+1+i=j+i.succ by omega]

theorem stored (le : L ≤ N) (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (x : Node N L r) : Run V x.val.1 x.val.2 (base N L r) x := by
  apply build_path
  · apply zero_node
    rw [(decoded le rule x _ le_rfl).1]
    omega
  · intro i lt
    obtain ⟨a,d⟩ := decoded le rule x i lt.le
    have lo : 0 < ((past V)^[i] x).val.1 := by omega
    rw [label,rule,edgeIn,dite_eq_left lo]
    dsimp only
    rw [decide_eq_true_eq,d,zero_add]

theorem return_word (pos : 0 < L) (le : L ≤ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) :
    Run V L {0} (base N L r) (base N L r) := by
  have incoming : V.symm (false,base N L r) = (true,lead r le) := by
    rw [rule]
    rfl
  have prev : past V (base N L r) = lead r le := congrArg Prod.snd incoming
  have path : Run V (L-1) ∅ (base N L r) (lead r le) := stored le rule (lead r le)
  apply build_path
  · have e := iterate_succ_apply (past V) (L-1) (base N L r)
    rw [show (L-1).succ=L by omega,prev] at e
    exact e.trans (inverse_path path).1
  · intro i lt
    cases i with
    | zero => simp [label,incoming]
    | succ j =>
      rw [iterate_succ_apply,prev,(inverse_path path).2 j (by omega)]
      simp

theorem ready_tree (pos : 0 < L) (le : L ≤ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) :
    Ready V (fun x => (N-x.val.1)%L) (base N L r) N L r := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro lo w hw
    by_cases pre : starts L t w
    · obtain ⟨bound,hit,lim⟩ := pre
      have legal' : w.erase (t-L) ∈ scripts (t-L) r := by
        refine legal.mpr ⟨?_,(card_le_card (erase_subset _ _)).trans (legal.mp hw).2⟩
        intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        exact lt_of_le_of_ne (lim i mem) ne
      obtain ⟨x,p,phase⟩ := ih (t-L) (by omega) (by omega) _ legal'
      have ret := inverse_path (return_word pos le rule)
      obtain ⟨back,decode⟩ := inverse_path p
      refine ⟨x,build_path ?_ ?_,?_⟩
      · have e := iterate_add_apply (past V) L (t-L) x
        rwa [Nat.add_sub_of_le bound,back,ret.1] at e
      · intro i hi
        by_cases recent : i < t-L
        · rw [decode i recent,mem_erase]
          simp [recent.ne]
        obtain ⟨j,hj⟩ : ∃ j, i = j+(t-L) := ⟨i-(t-L),by omega⟩
        rw [hj,iterate_add_apply,back,ret.2 j (by omega),mem_singleton]
        constructor
        · rintro rfl
          simpa using hit
        intro mem
        have := lim _ mem
        omega
      · rw [show N-(t-L) = N-t+L by omega,Nat.add_mod_right] at phase
        exact phase
    · let x : Node N L r := ⟨(t,w),in_tree.mpr ⟨lo,hw,pre⟩⟩
      exact ⟨x,stored le rule x,rfl⟩

theorem attain_entry (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ (V : Gate (Node N L r)) (c : Node N L r → ℕ) (b : Node N L r),
      Ready V c b N L r ∧ (∃ x, V (true,x) = (false,b)) ∧
      Fintype.card (Node N L r) = cost N L r + (N-L+1).choose (r+1) := by
  obtain ⟨V,rule⟩ := make_gate r pos le
  have ok := ready_tree pos le rule
  have incoming : V.symm (false,base N L r) = (true,lead r le) := by
    rw [rule]
    rfl
  have entry : ∃ x, V (true,x) = (false,base N L r) :=
    ⟨lead r le,(V.symm_apply_eq.mp incoming).symm⟩
  refine ⟨V,_,_,ok,entry,le_antisymm ?_ (entry_bound ok pos le entry)⟩
  rw [← bill_count le]
  simpa only [Node,Fintype.card_coe] using tree_upper pos le r

theorem no_flips (p : Run U t ∅ b h) : U^[t] (false,b) = (false,h) := by
  obtain ⟨x,start,stop,step⟩ := p
  have through (i : ℕ) (hi : i ≤ t) : U^[i] (false,x i) = (false,x 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : U (false,x (i+1)) = (false,x i) := by simpa using step i hi
      rw [iterate_succ_apply,e]
      exact ih (by omega)
  rw [← start,← stop]
  exact through t le_rfl

theorem entry_delays (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (entry : ∃ x, U (true,x) = (false,b)) :
    U^[L] (false,b) ≠ (false,b) := by
  obtain ⟨x,e⟩ := entry
  obtain ⟨v,p,_⟩ := ok L le ∅ (legal.mpr (by simp))
  intro f
  have eq : v = b := congrArg Prod.snd ((no_flips p).symm.trans f)
  subst v
  have last := (inverse_path p).2 0 pos
  have bit : label U b = true := congrArg Prod.fst (U.symm_apply_eq.mpr e.symm)
  simp [bit] at last

-- A longer hidden clock can display the original phase by forgetting
-- which lap it is on, or by counting exactly through the horizon.
theorem other_lap (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ (H : Type) (f : Fintype H) (V : Gate H) (d : H → ℕ) (a : H),
      Ready V d a N L r ∧ V^[L] (false,a) ≠ (false,a) ∧
      @Fintype.card H f = cost N (min (2*L) (N+1)) r := by
  let K := min (2*L) (N+1)
  have big : L < K := by dsimp only [K]; omega
  obtain ⟨V,a,ok,size⟩ := attain_clock N r (show 0 < K by omega)
  refine ⟨_,inferInstance,V,fun x => x.1.val % L,a,?_,?_,size⟩
  · intro t ht w hw
    obtain ⟨h,p,phase⟩ := ok t ht w hw
    refine ⟨h,p,?_⟩
    change h.1.val % L = _
    change h.1.val = (N-t)%K at phase
    rw [phase]
    by_cases n : 2*L ≤ N+1
    · have eq : K = 2*L := min_eq_left n
      rw [eq]
      exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    · have eq : K = N+1 := min_eq_right (by omega)
      rw [eq,Nat.mod_eq_of_lt (by omega : N-t < N+1)]
  · obtain ⟨z,p,phase⟩ := ok L le ∅ (legal.mpr (by simp))
    obtain ⟨y,q,initial⟩ := ok 0 (by omega) ∅ (legal.mpr (by simp))
    have z0 : y = a := congrArg Prod.snd (no_flips q).symm
    intro e
    have zL : z = a := congrArg Prod.snd ((no_flips p).symm.trans e)
    subst y
    subst z
    have mod : Nat.ModEq K N (N-L) := initial.symm.trans phase
    have dvd : K ∣ N-(N-L) := (Nat.modEq_iff_dvd' (by omega)).mp mod.symm
    rw [Nat.sub_sub_self le] at dvd
    exact (not_le.mpr big) (Nat.le_of_dvd pos dvd)

theorem attain_delay (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ (H : Type) (f : Fintype H) (V : Gate H) (d : H → ℕ) (a : H),
      Ready V d a N L r ∧ V^[L] (false,a) ≠ (false,a) ∧
      @Fintype.card H f =
        min (cost N L r + (N-L+1).choose (r+1)) (cost N (min (2*L) (N+1)) r) := by
  rcases le_total (cost N L r + (N-L+1).choose (r+1))
      (cost N (min (2*L) (N+1)) r) with left|right
  · rw [min_eq_left left]
    obtain ⟨V,d,a,ok,entry,size⟩ := attain_entry r pos le
    exact ⟨_,inferInstance,V,d,a,ok,entry_delays ok pos le entry,size⟩
  rw [min_eq_right right]
  exact other_lap r pos le

-- A start immediately following a mismatch. No choice of a particular
-- blank is required. This event can include many prepared states.
def startsHere (U : Gate H) (c : H → ℕ) (N L r : ℕ) : Set (Bool × H) :=
  {x | x.1 = false ∧ Ready U c x.2 N L r ∧ label U x.2 = true}

theorem spacing {x : Bool × H} (hx : x ∈ startsHere U c N L r)
    (pos : 0 < t) (short : t < N+2) : U^[t] x ∉ startsHere U c N L r := by
  rcases x with ⟨bit,a⟩
  obtain ⟨off,ok,_⟩ := hx
  change bit = false at off
  subst bit
  obtain ⟨v,p,_⟩ := ok (t-1) (by omega) ∅ (legal.mpr (by simp))
  rw [show t = (t-1).succ by omega,iterate_succ_apply',no_flips p]
  rintro ⟨clear,_,on'⟩
  have eq : U (false,v) = (false,(U (false,v)).2) := Prod.ext clear rfl
  have back : label U (U (false,v)).2 = false :=
    congrArg Prod.fst (U.symm_apply_eq.mpr eq.symm)
  exact Bool.false_ne_true (back.symm.trans on')

open MeasureTheory

theorem stationary [MeasurableSpace (Bool × H)] {μ : Measure (Bool × H)}
    [IsProbabilityMeasure μ] (pres : MeasurePreserving U μ μ)
    (meas : MeasurableSet (startsHere U c N L r)) :
    ((N+2 : ℕ) : ℝ) * μ.real (startsHere U c N L r) ≤ 1 := by
  let A := startsHere U c N L r
  let f := fun i => (U^[i] ⁻¹' A).indicator (fun _ => (1:ℝ))
  have m (i : ℕ) : MeasurableSet (U^[i] ⁻¹' A) := (pres.iterate i).measurable meas
  have fine (i : ℕ) : Integrable (f i) μ := (integrable_const (1:ℝ)).indicator (m i)
  have val (i : ℕ) : (∫ x, f i x ∂μ) = μ.real A := by
    dsimp only [f]
    rw [integral_indicator (m i),setIntegral_const]
    simp [measureReal_def,(pres.iterate i).measure_preimage meas.nullMeasurableSet,A]
  let F := fun x => ∑ i ∈ range (N+2), f i x
  have cap (x : Bool × H) : F x ≤ 1 := by
    have uniq (i j : ℕ) (hi : i < j) (hj : j < N+2)
        (a : U^[i] x ∈ A) (d : U^[j] x ∈ A) : False := by
      apply spacing a (show 0 < j-i by omega) (by omega)
      rwa [← iterate_add_apply,Nat.sub_add_cancel hi.le]
    by_cases any : ∃ i < N+2, U^[i] x ∈ A
    · obtain ⟨i,lo,a⟩ := any
      dsimp only [F]
      rw [sum_eq_single_of_mem i (mem_range.mpr lo)]
      · exact le_of_eq (Set.indicator_of_mem (show x ∈ U^[i] ⁻¹' A from a) (fun _ => (1:ℝ)))
      · intro j hj ne
        apply Set.indicator_of_notMem
        intro d
        have lt := mem_range.mp hj
        rcases lt_or_gt_of_ne ne with e|e
        · exact uniq _ _ e lo d a
        · exact uniq _ _ e lt a d
    push Not at any
    have zero : F x = 0 :=
      sum_eq_zero fun i hi => Set.indicator_of_notMem
        (show x ∉ U^[i] ⁻¹' A from any i (mem_range.mp hi)) (fun _ => (1:ℝ))
    simp [zero]
  have int : Integrable F μ := integrable_finsetSum _ (fun i _ => fine i)
  have bd := integral_mono int (integrable_const (1:ℝ)) cap
  dsimp only [F] at bd
  rw [integral_finsetSum _ (fun i _ => fine i)] at bd
  simpa [val,A] using bd

-- Complete the free mismatch outputs so the first unprotected step
-- supplies the incoming mismatch. The next step is the exact blank.
theorem fastest (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ (W : Gate (Node N L r)) (d : Node N L r → ℕ) (a : Node N L r),
      (false,a) ∈ startsHere W d N L r ∧
      (W^[N+1] (false,a)).1 = true ∧ W^[N+2] (false,a) = (false,a) ∧
      Fintype.card (Node N L r) = cost N L r + (N-L+1).choose (r+1) := by
  obtain ⟨D,rule⟩ := make_gate r pos le
  let z : Node N L r := ⟨(N,∅),in_tree.mpr ⟨le_rfl,legal.mpr (by simp),by simp [starts]⟩⟩
  have free (x : Node N L r) : (false,x) ≠ D (false,z) := by
    intro e
    have prev := D.symm_apply_eq.mpr e
    rw [rule,edgeIn] at prev
    split at prev
    · have eq : x.val.1-1 = N := congrArg (fun p => p.2.val.1) prev
      have bound : x.val.1 ≤ N := (in_tree.mp x.property).1
      omega
    · exact Bool.false_ne_true (congrArg Prod.fst prev.symm)
  let W := D.trans (Equiv.swap (D (false,z)) (true,lead r le))
  have spec (x) : W.symm (false,x) = edgeIn le x := by
    change D.symm ((Equiv.swap _ _).symm (false,x)) = _
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne (free x) (by simp),rule]
  have fire : W (false,z) = (true,lead r le) := by
    unfold W
    rw [Equiv.trans_apply,Equiv.swap_apply_left]
  have input : W.symm (false,base N L r) = (true,lead r le) := by
    rw [spec]
    rfl
  have ok := ready_tree pos le spec
  have p : Run W N ∅ (base N L r) z := stored le spec z
  have showBit : W^[N+1] (false,base N L r) = (true,lead r le) := by
    rw [iterate_succ_apply',no_flips p,fire]
  refine ⟨W,_,base N L r,⟨rfl,ok,congrArg Prod.fst input⟩,congrArg Prod.fst showBit,?_,?_⟩
  · rw [iterate_succ_apply',showBit,← W.symm_apply_eq.mp input]
  obtain ⟨_,_,_,_,_,size⟩ := attain_entry r pos le
  exact size

end
end DeepThought.RepairEntry
