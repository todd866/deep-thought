import BeatThermal
namespace DeepThought.BeatReadout
open DeepThought.BeatBarrier DeepThought.BeatThermal Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def votes (x : Grid n) := univ.filter fun i => x i i = true
def occupied (x : Grid n) := univ.filter fun i => ∃ j, x i j = true

private theorem countRows {x : Grid n} (s : safe x) (two : 2 ≤ (votes x).card) :
    votes x ⊆ occupied x ∧ (occupied x).card ≤ across x := by
  have no (i : Fin n) : ¬ full (x i) := by
    intro f
    have only (j) (h : j ∈ votes x) : j = i := by
      by_contra ne
      have e := (mem_filter.mp h).2
      simp [s i f j ne j] at e
    have small : (votes x).card ≤ 1 :=
      card_le_one.mpr fun j hj k hk => (only j hj).trans (only k hk).symm
    omega
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp hi).2⟩,?_⟩
  calc
    _ = ∑ _i ∈ occupied x, 1 := by simp
    _ ≤ ∑ i ∈ occupied x, (cuts (x i)).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      by_contra! small
      exact no i (fun k => (flat (by omega) k j).trans hj)
    _ ≤ across x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem diagonal (hn : 3 ≤ n) {x : Grid n} (h : region x) :
    2 * (votes x).card ≤ n ∧
    (2 * (votes x).card = n → ∀ j, x j j = false → ∀ i, x j i = false) := by
  by_cases big : 2 ≤ (votes x).card
  · obtain ⟨r,a⟩ := countRows h.2.1 big
    obtain ⟨c,b⟩ := countRows h.2.2 big
    have u := card_le_card r
    have v : (votes x).card ≤ (occupied (tr x)).card := card_le_card c
    have low := h.1
    unfold energy at low
    refine ⟨by omega,?_⟩
    intro tie j hj i
    have eq := eq_of_subset_of_card_le r (by omega)
    by_contra! bad
    have m : j ∈ occupied x := mem_filter.mpr ⟨mem_univ _,i,by simpa using bad⟩
    rw [← eq] at m
    simp [votes,hj] at m
  exact ⟨by omega,fun tie => by omega⟩

theorem tieChoices (hn : 3 ≤ n) {x : Grid n} (tie : 2 * (votes x).card = n) :
    (∃ j, x j j = false) ∧ (∃ i, x i i = true) := by
  constructor
  · by_contra! bad
    have e : votes x = univ := by ext; simp [votes,bad]
    rw [e,card_univ,Fintype.card_fin] at tie
    omega
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (votes x).card by omega)
  exact ⟨i,(mem_filter.mp m).2⟩

def read (x : Grid n) (j i : Fin n) : Bool :=
  if 2 * (votes x).card = n then x j i else decide (n < 2 * (votes x).card)

theorem decode (hn : 3 ≤ n) {x : Grid n} (j i : Fin n)
    (pick : 2 * (votes x).card = n → x j j = false ∧ x i i = true) :
    (region x → read x j i = false) ∧ (region (invert x) → read x j i = true) := by
  constructor
  · intro h
    obtain ⟨le,t⟩ := diagonal hn h
    unfold read
    split
    · next e => exact t e j (pick e).1 i
    · simp [Nat.not_lt.mpr le]
  intro h
  have flip : region (tr (invert x)) :=
    ⟨by unfold energy; rw [Nat.add_comm]; exact h.1,h.2.2,h.2.1⟩
  obtain ⟨le,t⟩ := diagonal hn flip
  have comp : votes (tr (invert x)) = univ \ votes x := by
    ext k; simp [votes,tr,invert]
  have sum : (votes (tr (invert x))).card + (votes x).card = n := by
    rw [comp,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  unfold read
  split
  · next e =>
      have a := t (by omega) i (by simp [tr,invert,(pick e).2]) j
      simpa [tr,invert] using a
  · exact decide_eq_true (by omega)

def marked (r : Fin n → Bool) := univ.filter fun i => r i = true
def weight (x : Grid n) := ∑ i, (marked (x i)).card

private theorem rowCost (r : Fin n → Bool) : (cuts r).card ≤ 2 * (marked r).card := by
  let nextIdx : Fin n → Fin n := fun i =>
    if h : i.val + 1 < n then ⟨i.val+1,h⟩ else i
  have sub : cuts r ⊆ marked r ∪ (marked r).image nextIdx := by
    intro i hi
    have ne := (mem_filter.mp hi).2
    by_cases h : r i = true
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have p : r (prev i) = true := by cases e : r (prev i) <;> simp_all
    have nz : i.val ≠ 0 := by
      intro z
      exact ne (congrArg r (show prev i = i by ext; simp [prev,z]))
    apply mem_union_right
    refine mem_image.mpr ⟨prev i,mem_filter.mpr ⟨mem_univ _,p⟩,?_⟩
    have lt : (prev i).val + 1 < n := by simp only [prev]; omega
    dsimp [nextIdx]; rw [dite_eq_left lt]; ext; simp only [prev]; omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

private theorem cost (x : Grid n) : across x ≤ 2 * weight x := by
  unfold weight across
  rw [mul_sum]
  exact sum_le_sum fun i _ => rowCost (x i)

private theorem sparseSafe {x : Grid n} (h : weight x < n) : safe x := by
  intro i f
  have b : (marked (x i)).card ≤ weight x :=
    single_le_sum (f := fun j => (marked (x j)).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have e : marked (x i) = univ := by ext; simp [marked,f _]
  rw [e,card_univ,Fintype.card_fin] at b
  omega

theorem sparse (hn : 3 ≤ n) {x : Grid n} (h : 4 * weight x ≤ n) : region x := by
  have eq : weight (tr x) = weight x := by
    simp only [weight,marked,card_filter]
    rw [sum_comm]
    rfl
  have a := cost x
  have b := cost (tr x)
  refine ⟨?_,sparseSafe (by omega),sparseSafe (by omega)⟩
  unfold energy
  omega

def paint (s : Finset (Fin n × Fin n)) : Grid n := fun i j => decide ((i,j) ∈ s)

private theorem painted (s : Finset (Fin n × Fin n)) : weight (paint s) = s.card := by
  have e : ∑ p : Fin n × Fin n, (if p ∈ s then 1 else 0 : ℕ) = s.card := by
    rw [← sum_filter]; simp
  rw [Fintype.sum_prod_type] at e
  rw [← e]; unfold weight; apply sum_congr rfl; intro i _
  unfold marked; rw [card_filter]; simp only [paint,decide_eq_true_eq]

theorem insufficient (hn : 3 ≤ n) (s : Finset (Fin n × Fin n))
    (few : s.card ≤ 2 * (n / 4)) :
    ∃ x y : Grid n, region x ∧ region (invert y) ∧ ∀ p ∈ s, x p.1 p.2 = y p.1 p.2 := by
  obtain ⟨a,ha⟩ := powersetCard_nonempty.mpr (show min s.card (n / 4) ≤ s.card from Nat.min_le_left _ _)
  obtain ⟨sub,size⟩ := mem_powersetCard.mp ha
  refine ⟨paint a,invert (paint (s \ a)),sparse hn ?_,?_,?_⟩
  · rw [painted]; omega
  · rw [show invert (invert (paint (s \ a))) = paint (s \ a) by funext i j; simp [invert]]
    apply sparse hn
    rw [painted,card_sdiff_of_subset sub]; omega
  · rintro ⟨i,j⟩ m
    simp [paint,invert,m]

/-- A deterministic reader may stop early or choose its next site by the last answer. -/
inductive Reader (n : ℕ) where
  | stop (v : Bool)
  | ask (p : Fin n × Fin n) (no yes : Reader n)

def depth : Reader n → ℕ
  | .stop _ => 0
  | .ask _ l r => 1 + max (depth l) (depth r)

def run (x : Grid n) : Reader n → Bool
  | .stop v => v
  | .ask p l r => if x p.1 p.2 then run x r else run x l

private theorem path (hn : 3 ≤ n) (t : Reader n) (a b : Finset (Fin n × Fin n))
    (sep : Disjoint a b) (u : a.card ≤ n/4) (v : b.card ≤ n/4)
    (budget : depth t + a.card + b.card ≤ 2 * (n/4)) :
    ∃ x y : Grid n, region x ∧ region (invert y) ∧ run x t = run y t ∧
      (∀ p ∈ a, x p.1 p.2 = true ∧ y p.1 p.2 = true) ∧
      (∀ p ∈ b, x p.1 p.2 = false ∧ y p.1 p.2 = false) := by
  induction t generalizing a b with
  | stop w =>
    refine ⟨paint a,invert (paint b),?_,?_,rfl,?_,?_⟩
    · apply sparse hn; rw [painted]; omega
    · rw [show invert (invert (paint b)) = paint b by funext i j; simp [invert]]
      apply sparse hn; rw [painted]; omega
    · intro p m; simp [paint,invert,m,disjoint_left.mp sep m]
    · intro p m; simp [paint,invert,m,disjoint_left.mp sep.symm m]
  | ask p l r il ir =>
    simp only [depth] at budget
    by_cases h : p ∈ a ∨ (p ∉ b ∧ a.card < n/4)
    · have nb : p ∉ b := h.elim (fun m => disjoint_left.mp sep m) And.left
      have sz : (insert p a).card ≤ n/4 := by
        rcases h with m|m
        · simpa [insert_eq_of_mem m] using u
        · have := card_insert_le p a; omega
      have := card_insert_le p a
      obtain ⟨x,y,z,o,e,f,g⟩ := ir (insert p a) b (by simp [nb,sep]) sz v (by omega)
      obtain ⟨i,j⟩ := f p (mem_insert_self _ _)
      exact ⟨x,y,z,o,by simp [run,i,j,e],fun q m => f q (mem_insert_of_mem m),g⟩
    · have na : p ∉ a := fun m => h (.inl m)
      have sz : (insert p b).card ≤ n/4 := by
        by_cases m : p ∈ b
        · simpa [insert_eq_of_mem m] using v
        have sat : ¬ a.card < n/4 := fun lt => h (.inr ⟨m,lt⟩)
        have := card_insert_le p b; omega
      have := card_insert_le p b
      obtain ⟨x,y,z,o,e,f,g⟩ := il a (insert p b) (by simp [na,sep]) u sz (by omega)
      obtain ⟨i,j⟩ := g p (mem_insert_self _ _)
      exact ⟨x,y,z,o,by simp [run,i,j,e],f,fun q m => g q (mem_insert_of_mem m)⟩

theorem adaptiveLower (hn : 3 ≤ n) (t : Reader n) (small : depth t ≤ 2 * (n/4)) :
    ∃ x y : Grid n, region x ∧ region (invert y) ∧ run x t = run y t := by
  obtain ⟨x,y,z,o,e,_⟩ := path hn t ∅ ∅ (by simp) (by simp) (by simp) (by simpa)
  exact ⟨x,y,z,o,e⟩

def correct (x : Grid n) (t : Reader n) :=
  (region x → run x t = false) ∧ (region (invert x) → run x t = true)

private theorem finish (hn : 3 ≤ n) (d : Grid n) :
    ∃ t : Reader n, depth t ≤ (if Even n then 1 else 0) ∧
      ∀ x : Grid n, (∀ i, x i i = d i i) → correct x t := by
  have eq (x : Grid n) (e : ∀ i, x i i = d i i) : votes x = votes d := by
    ext i; simp [votes,e]
  by_cases tie : 2 * (votes d).card = n
  · obtain ⟨⟨j,hj⟩,⟨i,hi⟩⟩ := tieChoices hn tie
    have even : Even n := ⟨(votes d).card,by omega⟩
    refine ⟨.ask (j,i) (.stop false) (.stop true),by simp [depth,even],?_⟩
    intro x e
    have h := decode (x:=x) hn j i (fun _ => ⟨(e j).trans hj,(e i).trans hi⟩)
    simpa [correct,read,run,eq x e,tie] using h
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨.stop (decide (n < 2 * (votes d).card)),Nat.zero_le _,?_⟩
  intro x e
  have h := decode (x:=x) hn i i (fun a => False.elim (tie (by rwa [← eq x e])))
  simpa [correct,read,run,eq x e,tie] using h

private theorem scan (hn : 3 ≤ n) (s : Finset (Fin n)) (d : Grid n) :
    ∃ t : Reader n, depth t ≤ s.card + (if Even n then 1 else 0) ∧
      ∀ x : Grid n, (∀ i ∉ s, x i i = d i i) → correct x t := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using finish hn d
  | @insert i s fresh ih =>
    let setBit (b : Bool) : Grid n := fun j k => if j = i then b else d j k
    obtain ⟨l,hl,cl⟩ := ih (setBit false)
    obtain ⟨r,hr,cr⟩ := ih (setBit true)
    refine ⟨.ask (i,i) l r,?_,?_⟩
    · rw [depth,card_insert_of_notMem fresh]; omega
    intro x e
    have update : ∀ j ∉ s, x j j = setBit (x i i) j j := by
      intro j hj
      by_cases z : j = i
      · simp [setBit,z]
      · simpa [setBit,z] using e j (by simp [z,hj])
    cases b : x i i with
    | false =>
      rw [b] at update
      simpa [correct,run,b] using cl x update
    | true =>
      rw [b] at update
      simpa [correct,run,b] using cr x update

theorem adaptiveUpper (hn : 3 ≤ n) :
    ∃ t : Reader n, depth t ≤ n + (if Even n then 1 else 0) ∧ ∀ x, correct x t := by
  simpa using scan hn univ (fun _ _ => false)
/-- Start and finish each probe at the blank sheet. Allow a single update
before and after each read. The intended bit stays zero throughout. -/
inductive MobileZero : Reader n → Bool → Prop where
  | stop (b : Bool) : MobileZero (.stop b) b
  | ask (p : Fin n × Fin n) (l r : Reader n) (x : Grid n) (v : Bool)
      (inside : region x) (enter : Step (fun _ _ => false) x)
      (leave : Step x (fun _ _ => false))
      (rest : MobileZero (if x p.1 p.2 then r else l) v) :
      MobileZero (.ask p l r) v

theorem movingError (hn : 4 ≤ n) (t : Reader n) :
    MobileZero t (run (fun _ _ => true) t) := by
  induction t with
  | stop b => exact .stop b
  | ask p l r _ ih =>
    let x : Grid n := paint {p}
    have h : region x := by
      apply sparse (by omega)
      simp [x,painted,hn]
    have off (i j : Fin n) (ne : i ≠ p.1 ∨ j ≠ p.2) : x i j = false := by
      have a : (i,j) ≠ p := by
        intro e
        exact ne.elim (fun u => u (congrArg Prod.fst e)) (fun u => u (congrArg Prod.snd e))
      simp [x,paint,a]
    refine .ask p l r x _ h ⟨p.1,p.2,fun i j m => (off i j m).symm⟩ ⟨p.1,p.2,off⟩ ?_
    simpa [run,x,paint] using ih

end
end DeepThought.BeatReadout
