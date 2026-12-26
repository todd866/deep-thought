import FirstVerdict

/-! A finite interruption budget certifies unbounded retention. -/
namespace DeepThought.VerdictDepth
open DeepThought.FirstVerdict Function Finset
open scoped Classical
noncomputable section

section General
variable {A Q : Type} {r : A → ℕ} {u : Driver A Q} {b q : Q} {a : A}
  {out : Q → Option A} {i j k l s : ℕ}

-- i counts the target symbol, j counts everything else, including
-- initial silences. Before the first target, only silence is permitted.
inductive Run (u : Driver A Q) (b : Q) (a : A) : ℕ → ℕ → Q → Prop
| start : Run u b a 0 0 b
| hit {i j : ℕ} {q : Q} : Run u b a i j q → Run u b a (i+1) j (u (some a) q)
| gap {i j : ℕ} {q : Q} (c : Option A) : c ≠ some a → (i = 0 → c = none) →
    Run u b a i j q → Run u b a i (j+1) (u c q)

def expected (a : A) (i : ℕ) := if i = 0 then none else some a

def Tested (r : A → ℕ) (u : Driver A Q) (b : Q) (out : Q → Option A) (d : ℕ) :=
  ∀ a i j q, Run u b a i j q → i ≤ r a → j ≤ d → out q = expected a i

theorem hits (h : Run u b a i j q) (n : ℕ) :
    Run u b a (i+n) j ((u (some a))^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact ih.hit

theorem alone (u : Driver A Q) (b : Q) (a : A) (i : ℕ) :
    Run u b a (i+1) 0 (stage u b a i) := by
  simpa [stage] using hits (Run.start (u:=u) (b:=b) (a:=a)) (i+1)

theorem necessary (good : Keeps r u b out) (d : ℕ) : Tested r u b out d := by
  intro a i j q h hi hj
  have aux : (i = 0 ∧ q = (u none)^[j] b) ∨ ∃ n, i = n+1 ∧ Seen u b a n q := by
    clear hi hj
    induction h with
    | start => exact Or.inl ⟨rfl,rfl⟩
    | hit _ ih =>
      rcases ih with ⟨rfl,rfl⟩ | ⟨n,rfl,t⟩
      · exact Or.inr ⟨0,rfl,Seen.write _⟩
      · exact Or.inr ⟨_,rfl,t.repeatAt⟩
    | gap c ne pre _ ih =>
      rcases ih with ⟨rfl,rfl⟩ | ⟨n,rfl,t⟩
      · exact Or.inl ⟨rfl,by rw [pre rfl,iterate_succ_apply']⟩
      · exact Or.inr ⟨_,rfl,t.other c ne⟩
  rcases aux with ⟨rfl,rfl⟩ | ⟨n,rfl,t⟩
  · exact good.silent _
  · simpa [expected] using good.safe a n _ t hi

-- A shortest path to the same endpoint within a rectangle of budgets.
def Minimal (u : Driver A Q) (b : Q) (a : A) (i j : ℕ) (q : Q) :=
  ∀ k l, k ≤ i → l ≤ j → Run u b a k l q → i ≤ k ∧ j ≤ l

theorem shorten (h : Run u b a i j q) :
    ∃ k l, k ≤ i ∧ l ≤ j ∧ Run u b a k l q ∧ Minimal u b a k l q := by
  have ex : ∃ n, ∃ k l, k ≤ i ∧ l ≤ j ∧ Run u b a k l q ∧ k+l = n :=
    ⟨_,i,j,le_rfl,le_rfl,h,rfl⟩
  obtain ⟨k,l,hk,hl,p,eq⟩ := Nat.find_spec ex
  refine ⟨k,l,hk,hl,p,?_⟩
  intro v w hv hw t
  have le := Nat.find_min' ex (m:=v+w) ⟨v,w,hv.trans hk,hw.trans hl,t,rfl⟩
  omega

variable (ok : Tested r u b out (s+1))
include ok

theorem empty_read (a : A) : out b = none :=
  ok a _ _ _ Run.start (Nat.zero_le _) (Nat.zero_le _)

theorem checks (a : A) : Checks r u b out := by
  refine ⟨empty_read ok a,?_,?_,?_⟩
  · exact ok a 0 1 _ (Run.start.gap none (by simp) (by simp)) (by omega) (by omega)
  · intro x i hi
    simpa [expected] using ok x _ _ _ (alone u b x i) hi (by omega)
  · intro x i c ne n hi
    have h := hits ((alone u b x i).gap c ne (by simp)) n
    simpa [expected,show i+1+n ≠ 0 by omega] using ok x _ _ _ h (by omega) (by omega)

theorem same_blank (h : Run u b a i j q) (hi : i ≤ r a) (hj : j ≤ s+1)
    (p : Run u b a k l q) (hk : k ≤ r a) (hl : l ≤ s+1) : i = 0 ↔ k = 0 := by
  have eq := (ok _ _ _ _ h hi hj).symm.trans (ok _ _ _ _ p hk hl)
  by_cases x : i = 0 <;> by_cases y : k = 0 <;> simp [expected,x,y] at eq ⊢

omit ok
variable [Fintype Q]

def rect (u : Driver A Q) (b : Q) (a : A) (i j : ℕ) : Finset Q :=
  univ.filter fun q => ∃ k l, k ≤ i ∧ l ≤ j ∧ Run u b a k l q

theorem mem_rect : q ∈ rect u b a i j ↔ ∃ k l, k ≤ i ∧ l ≤ j ∧ Run u b a k l q := by
  simp [rect]

theorem nested (ik : i ≤ k) (jl : j ≤ l) : rect u b a i j ⊆ rect u b a k l := by
  intro q h
  obtain ⟨v,w,hv,hw,t⟩ := mem_rect.mp h
  exact mem_rect.mpr ⟨v,w,hv.trans ik,hw.trans jl,t⟩

theorem bigger (h : Run u b a i j q) (m : Minimal u b a i j q)
    (ki : k ≤ i) (lj : l ≤ j) (lt : k+l < i+j) :
    (rect u b a k l).card < (rect u b a i j).card := by
  refine card_lt_card ⟨nested ki lj,fun sub => ?_⟩
  obtain ⟨v,w,hv,hw,t⟩ := mem_rect.mp (sub (mem_rect.mpr ⟨_,_,le_rfl,le_rfl,h⟩))
  obtain ⟨a1,a2⟩ := m v w (hv.trans ki) (hw.trans lj) t
  omega

include ok

theorem path_size (h : Run u b a i j q) (hi : i ≤ r a) (hj : j ≤ s+1)
    (m : Minimal u b a i j q) : i+j+1 ≤ (rect u b a i j).card := by
  induction h with
  | start => exact card_pos.mpr ⟨b,mem_rect.mpr ⟨0,0,le_rfl,le_rfl,Run.start⟩⟩
  | @hit i j q t ih =>
    have pre : Minimal u b a i j q := by
      intro k l hk hl p
      have v := m _ _ (by omega) hl p.hit
      omega
    have less := bigger t.hit m (k:=i) (l:=j) (by omega) le_rfl (by omega)
    have := ih (by omega) hj pre
    omega
  | @gap i j q c ne legal t ih =>
    have pre : Minimal u b a i j q := by
      intro k l hk hl p
      have eq := same_blank ok t hi (by omega) p (by omega) (by omega)
      have v := m _ _ hk (by omega) (p.gap c ne (fun e => legal (eq.mpr e)))
      omega
    have less := bigger (t.gap c ne legal) m (k:=i) (l:=j) le_rfl (by omega) (by omega)
    have := ih hi (by omega) pre
    omega

-- Each unused target occurrence reserves one further state. The image
-- under the target permutation excludes the blank, which is also reachable.
theorem grows (hi : i < r a) (hj : j ≤ s+1) :
    (rect u b a i j).card < (rect u b a (i+1) j).card := by
  let D := rect u b a i j
  have sub : D.image (u (some a)) ⊆ rect u b a (i+1) j := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨v,w,hv,hw,t⟩ := mem_rect.mp hx
    exact mem_rect.mpr ⟨_,_,by omega,hw,t.hit⟩
  have miss : b ∉ D.image (u (some a)) := by
    intro hb
    obtain ⟨x,hx,eq⟩ := mem_image.mp hb
    obtain ⟨v,w,hv,hw,t⟩ := mem_rect.mp hx
    have h := ok _ _ _ _ t.hit (by omega) (by omega)
    rw [eq,empty_read ok a] at h
    simp [expected] at h
  have h := card_lt_card (show D.image (u (some a)) ⊂ rect u b a (i+1) j from
    ⟨sub,fun rev => miss (rev (mem_rect.mpr ⟨0,0,by omega,by omega,Run.start⟩))⟩)
  rw [card_image_of_injective _ (u (some a)).injective] at h
  exact h

variable [Fintype A] (room : Fintype.card Q ≤ (∑ x, r x) + 1 + s)
include room

-- The other verdicts occupy disjoint sectors even on the uninterrupted trials.
theorem ceiling_full (a : A) (hj : j ≤ s+1) :
    (rect u b a (r a) j).card ≤ r a + 1 + s := by
  let D := (univ : Finset A).erase a
  let row := fun x => (range (r x)).image (stage u b x)
  have basic := checks ok a
  have colour : ∀ x y, y ∈ row x → out y = some x := by
    intro x y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact label basic (mem_range.mp hn)
  have dis : (D : Set A).PairwiseDisjoint row := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun z hx hy =>
      ne (Option.some.inj ((colour x z hx).symm.trans (colour y z hy)))
  have cards : ∀ x, (row x).card = r x := by
    intro x
    have inj : Set.InjOn (stage u b x) ↑(range (r x)) := by
      intro v hv w hw h
      rcases lt_trichotomy v w with t|t|t
      · exact (apart basic t (mem_range.mp hw) h).elim
      · exact t
      · exact (apart basic t (mem_range.mp hv) h.symm).elim
    exact (card_image_of_injOn inj).trans (card_range _)
  have outside : Disjoint (rect u b a (r a) j) (D.biUnion row) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x,hx,mem⟩ := mem_biUnion.mp hy'
    obtain ⟨v,w,hv,hw,t⟩ := mem_rect.mp hy
    have h := (ok _ _ _ _ t hv (hw.trans hj)).symm.trans (colour x y mem)
    have ne := (mem_erase.mp hx).1
    by_cases e : v = 0 <;> simp [expected,e,Ne.symm ne] at h
  have h := card_le_univ ((rect u b a (r a) j) ∪ (D.biUnion row))
  rw [card_union_of_disjoint outside,card_biUnion dis] at h
  simp only [cards] at h
  have total : (∑ x ∈ D, r x) + r a = ∑ x, r x := sum_erase_add _ _ (mem_univ a)
  omega

theorem capacity (hi : i ≤ r a) (hj : j ≤ s+1) :
    (rect u b a i j).card ≤ i + 1 + s := by
  have le : ∀ n, n ≤ r a → i ≤ n →
      (rect u b a i j).card + n ≤ (rect u b a n j).card + i := by
    intro n hn h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      have := grows ok (a:=a) (i:=m) (by omega) hj
      have := ih (by omega)
      change (rect u b a i j).card + (m+1) ≤ (rect u b a (m+1) j).card + i
      omega
  have := le (r a) le_rfl hi
  have := ceiling_full ok room a hj
  omega

-- For each tested prefix there is a shorter representative with at most
-- s interruptions. It preserves both the exact state and whether a write began.
theorem trim (t : Run u b a i j q) (hi : i ≤ r a) (hj : j ≤ s+1) :
    ∃ k l, k ≤ i ∧ l ≤ s ∧ Run u b a k l q ∧ (i = 0 ↔ k = 0) := by
  obtain ⟨v,w,hv,hw,p,m⟩ := shorten t
  have low := path_size ok p (hv.trans hi) (hw.trans hj) m
  have high := capacity ok room (hv.trans hi) (hw.trans hj)
  exact ⟨v,w,hv,by omega,p,same_blank ok t hi hj p (hv.trans hi) (hw.trans hj)⟩

theorem simulate (t : Run u b a i j q) (hi : i ≤ r a) :
    ∃ k l, k ≤ i ∧ l ≤ s ∧ Run u b a k l q ∧ (i = 0 ↔ k = 0) := by
  induction t with
  | start => exact ⟨0,0,le_rfl,Nat.zero_le _,Run.start,Iff.rfl⟩
  | hit _ ih =>
    obtain ⟨v,w,hv,hw,p,_⟩ := ih (by omega)
    obtain ⟨x,y,hx,hy,g,e⟩ := trim ok room p.hit (by omega) (by omega)
    exact ⟨x,y,by omega,hy,g,by omega⟩
  | gap c ne legal _ ih =>
    obtain ⟨v,w,hv,hw,p,z⟩ := ih hi
    have t := p.gap c ne (fun e => legal (z.mpr e))
    obtain ⟨x,y,hx,hy,g,e⟩ := trim ok room t (by omega) (by omega)
    exact ⟨x,y,hx.trans hv,hy,g,z.trans e⟩

theorem any_length (t : Run u b a i j q) (hi : i ≤ r a) :
    out q = expected a i := by
  obtain ⟨v,w,hv,hw,p,z⟩ := simulate ok room t hi
  rw [ok _ _ _ _ p (hv.trans hi) (by omega)]
  simp only [expected,z]

omit ok room
omit [Fintype A] [Fintype Q] in
theorem silent_run (u : Driver A Q) (b : Q) (a : A) (j : ℕ) :
    Run u b a 0 j ((u none)^[j] b) := by
  induction j with
  | zero => exact Run.start
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.gap none (by simp) (by simp)

omit [Fintype A] [Fintype Q] in
theorem replay (h : Seen u b a i q) : ∃ j, Run u b a (i+1) j q := by
  induction h with
  | write k => exact ⟨k,(silent_run u b a k).hit⟩
  | repeatAt _ ih =>
    obtain ⟨j,g⟩ := ih
    exact ⟨j,g.hit⟩
  | other c ne _ ih =>
    obtain ⟨j,g⟩ := ih
    exact ⟨_,g.gap c ne (by simp)⟩

include room in
theorem certification [Nonempty A] :
    Tested r u b out (s+1) ↔ Keeps r u b out := by
  refine ⟨fun good => ⟨?_,?_⟩,fun good => necessary good _⟩
  · intro j
    exact any_length good room (silent_run u b (Classical.arbitrary A) j) (Nat.zero_le _)
  · intro a i q h hi
    obtain ⟨j,t⟩ := replay h
    simpa [expected] using any_length good room t hi

include room in
theorem witness [Nonempty A] (bad : ¬ Keeps r u b out) :
    ∃ a i j q, Run u b a i j q ∧ i ≤ r a ∧ j ≤ s+1 ∧ i+j ≤ r a+s+1 ∧
      out q ≠ expected a i := by
  have h := mt (certification room).mp bad
  unfold Tested at h
  push Not at h
  obtain ⟨a,i,j,q,t,hi,hj,wrong⟩ := h
  exact ⟨a,i,j,q,t,hi,hj,by omega,wrong⟩

end General

variable {i j k s : ℕ}

-- Sharp examples for two verdicts with any equal positive budget k.
-- The false cycle is 0,1,...,k-1,2k. The true cycle is 0,k,...,2k+s.
-- Silence fixes everything. States 2k through 2k+s display false.
abbrev Cell (k s : ℕ) := Fin (2*k+s+1)

def nextF (k : ℕ) (x : ℕ) : ℕ :=
  if x+1 < k then x+1 else if x+1 = k then 2*k else if x = 2*k then 0 else x

def nextT (k s x : ℕ) : ℕ :=
  if x = 0 then k else if x < k then x else if x < 2*k+s then x+1 else 0

def pushF (_pos : 0 < k) (s : ℕ) (x : Cell k s) : Cell k s :=
  ⟨nextF k x.val,by unfold nextF; split_ifs <;> omega⟩

def pushT (_pos : 0 < k) (s : ℕ) (x : Cell k s) : Cell k s :=
  ⟨nextT k s x.val,by unfold nextT; split_ifs <;> omega⟩

theorem f_inj (pos : 0 < k) (s : ℕ) : Injective (pushF pos s) := by
  intro x y eq
  have h : nextF k x.val = nextF k y.val := congrArg Fin.val eq
  apply Fin.ext
  unfold nextF at h
  split_ifs at h <;> omega

theorem t_inj (pos : 0 < k) (s : ℕ) : Injective (pushT pos s) := by
  intro x y eq
  have h : nextT k s x.val = nextT k s y.val := congrArg Fin.val eq
  apply Fin.ext
  unfold nextT at h
  split_ifs at h <;> omega

def sample (pos : 0 < k) (s : ℕ) : Driver Bool (Cell k s)
  | none => Equiv.refl _
  | some false => Equiv.ofBijective _ ⟨f_inj pos s,Finite.surjective_of_injective (f_inj pos s)⟩
  | some true => Equiv.ofBijective _ ⟨t_inj pos s,Finite.surjective_of_injective (t_inj pos s)⟩

def readCell (k s : ℕ) (x : Cell k s) : Option Bool :=
  if x.val = 0 then none else some (decide (k ≤ x.val ∧ x.val < 2*k))

theorem true_pos (pos : 0 < k) {x : Cell k s}
    (t : Run (sample pos s) 0 true i j x) (hi : i ≤ k) :
    (i = 0 ∧ x.val = 0) ∨ (0 < i ∧ x.val = k+i-1) := by
  induction t with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @hit v w y _ ih =>
    have := ih (by omega)
    right
    change 0 < v+1 ∧ nextT k s y.val = k+(v+1)-1
    unfold nextT
    split_ifs <;> omega
  | @gap v w y c ne legal _ ih =>
    rcases c with _|(_|_)
    · exact ih hi
    · have nz : v ≠ 0 := fun e => by simpa using legal e
      have := ih hi
      right
      change 0 < v ∧ nextF k y.val = k+v-1
      unfold nextF
      split_ifs <;> omega
    · contradiction

theorem false_pos (pos : 0 < k) {x : Cell k s}
    (t : Run (sample pos s) 0 false i j x) (hi : i ≤ k) (safe : i < k ∨ j ≤ s) :
    (i < k ∧ x.val = i) ∨ (i = k ∧ 2*k ≤ x.val ∧ x.val ≤ 2*k+j) := by
  induction t with
  | start => exact Or.inl ⟨pos,rfl⟩
  | @hit v w y _ ih =>
    have := ih (by omega) (by omega)
    change (_ ∧ nextF k y.val = _) ∨ (_ ∧ 2*k ≤ nextF k y.val ∧ nextF k y.val ≤ _)
    unfold nextF
    split_ifs <;> omega
  | @gap v w y c ne legal _ ih =>
    have := ih hi (by omega)
    rcases c with _|(_|_)
    · change (v < k ∧ y.val = v) ∨ (v = k ∧ 2*k ≤ y.val ∧ y.val ≤ 2*k+(w+1))
      omega
    · contradiction
    · have nz : v ≠ 0 := fun e => by simpa using legal e
      change (_ ∧ nextT k s y.val = _) ∨ (_ ∧ 2*k ≤ nextT k s y.val ∧ nextT k s y.val ≤ _)
      unfold nextT
      split_ifs <;> omega

theorem passes_before (pos : 0 < k) {x : Cell k s} {d : Bool}
    (t : Run (sample pos s) 0 d i j x) (hi : i ≤ k) (safe : i < k ∨ j ≤ s) :
    readCell k s x = expected d i := by
  unfold readCell expected
  cases d with
  | false =>
    have := false_pos pos t hi safe
    split_ifs <;> (try simp) <;> omega
  | true =>
    have := true_pos pos t hi
    split_ifs <;> (try simp) <;> omega

theorem too_shallow (pos : 0 < k) (s : ℕ) :
    Tested (fun _ => k) (sample pos s) 0 (readCell k s) s :=
  fun _ _ _ _ t hi hj => passes_before pos t hi (Or.inr hj)

theorem delayed (pos : 0 < k) (n : ℕ) (le : n ≤ s) :
    ∃ x : Cell k s, Run (sample pos s) 0 false k n x ∧ x.val = 2*k+n := by
  induction n with
  | zero =>
    have h : Run (sample pos s) 0 false k 0 ((sample pos s (some false))^[k] 0) := by
      simpa using hits (Run.start (a:=false) (u:=sample pos s) (b:=0)) k
    refine ⟨_,h,?_⟩
    have := false_pos pos h le_rfl (Or.inr le)
    omega
  | succ n ih =>
    obtain ⟨y,t,eq⟩ := ih (by omega)
    refine ⟨_,t.gap (some true) (by decide) (by omega),?_⟩
    change nextT k s y.val = 2*k+n.succ
    unfold nextT
    split_ifs <;> omega

theorem at_limit (pos : 0 < k) (s : ℕ) :
    Run (sample pos s) 0 false k (s+1) 0 := by
  obtain ⟨y,t,eq⟩ := delayed pos s le_rfl
  have e : sample pos s (some true) y = 0 := by
    apply Fin.ext
    change nextT k s y.val = 0
    unfold nextT
    split_ifs <;> omega
  have h := t.gap (some true) (by decide) (by omega)
  rwa [e] at h

theorem sharp (pos : 0 < k) (s : ℕ) :
    Fintype.card (Cell k s) = 2*k+1+s ∧
    Tested (fun _ => k) (sample pos s) 0 (readCell k s) s ∧
    ¬ Keeps (fun _ => k) (sample pos s) 0 (readCell k s) := by
  refine ⟨by rw [Fintype.card_fin]; omega,too_shallow pos s,?_⟩
  intro h
  have bad := necessary h (s+1) false k (s+1) 0 (at_limit pos s) le_rfl le_rfl
  simp [readCell,expected,pos.ne'] at bad

theorem earliest (pos : 0 < k) {d : Bool} {x : Cell k s}
    (t : Run (sample pos s) 0 d i j x) (hi : i ≤ k)
    (wrong : readCell k s x ≠ expected d i) : i = k ∧ s+1 ≤ j ∧ k+s+1 ≤ i+j := by
  have h : ¬ (i < k ∨ j ≤ s) := fun e => wrong (passes_before pos t hi e)
  omega
end
end DeepThought.VerdictDepth
