import PeerProbe
namespace DeepThought.PeerErrors
open DeepThought.PeerClock DeepThought.PeerFibres DeepThought.PeerProbe Finset
noncomputable section

def visits (R r t : ℕ) := (range t).image (fun j => j*R+r)

theorem visitCount {R : ℕ} (h : 0 < R) (r t : ℕ) : (visits R r t).card = t := by
  unfold visits
  rw [card_image_of_injective,card_range]
  exact fun i j eq => Nat.eq_of_mul_eq_mul_right h (Nat.add_right_cancel eq)

theorem remainder {R n r t : ℕ} (l : r < R) (h : n ∈ visits R r t) : n % R = r := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]

theorem many {R x y e : ℕ} (lt : x < y) (hy : y < R)
    (bad : Finset ℕ) (cap : bad.card ≤ e+e)
    (hide : ∀ n < (e+1)*R-1, n % R = x ∨ n % R = y → n ∈ bad) : False := by
  have hx := lt_trans lt hy
  have p : 0 < R := by omega
  have dis : Disjoint (visits R x (e+1)) (visits R y e) := by
    apply disjoint_left.mpr
    intro n a b
    exact lt.ne ((remainder hx a).symm.trans (remainder hy b))
  have sub : visits R x (e+1) ∪ visits R y e ⊆ bad := by
    intro n h
    rcases mem_union.mp h with a|b
    · apply hide n _ (Or.inl (remainder hx a))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      have w := Nat.mul_le_mul_right R (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [Nat.succ_mul]
      omega
    · apply hide n _ (Or.inr (remainder hy b))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp b
      have w := Nat.mul_le_mul_right R (show j+1 ≤ e from mem_range.mp hj)
      rw [Nat.succ_mul] at w ⊢
      omega
  have c := card_le_card sub
  rw [card_union_of_disjoint dis,visitCount p,visitCount p] at c
  omega

theorem lastFew {R e L r : ℕ} (short : L < (e+1)*R-1)
    (last : R-2 ≤ r) {n : ℕ} (l : n < L) (hit : n % R = r) :
    n ∈ visits R r e := by
  have id := Nat.div_add_mod n R
  rw [hit,mul_comm] at id
  apply mem_image.mpr
  refine ⟨n/R,mem_range.mpr ?_,id⟩
  by_contra! h
  have m := Nat.mul_le_mul_right R h
  rw [Nat.succ_mul] at short
  omega

variable {s u : Finset ℕ} [Nonempty ↥s] {v w : ↥s → ℝ}

def compatible (v w : ↥s → ℝ) (u : Finset ℕ) (q : ℕ → ↥s → ℕ)
    (L e slot : ℕ) (read : ℕ → Prop) :=
  ∃ bad : Finset ℕ, bad.card ≤ e ∧ ∀ n < L, n ∉ bad →
    (read n ↔ probe v w u (q n) slot n)

theorem correct (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w) (k e : ℕ)
    {x y : candidates v w u k} {read : ℕ → Prop}
    (cx : compatible v w u (labels s) ((e+1)*size (s \ u)-1) e x.val.val read)
    (cy : compatible v w u (labels s) ((e+1)*size (s \ u)-1) e y.val.val read) :
    x = y := by
  obtain ⟨A,hA,f⟩ := cx
  obtain ⟨B,hB,g⟩ := cy
  let R := size (s \ u)
  have rp : 0 < R := positive (fun p hp => hs p (mem_sdiff.mp hp).1)
  have cap := (card_union_le A B).trans (Nat.add_le_add hA hB)
  apply hiddenUnique hs hu a d k
  by_contra h
  change x.val.val % R ≠ y.val.val % R at h
  have hide (n : ℕ) (l : n < (e+1)*R-1)
      (t : n % R = x.val.val % R ∨ n % R = y.val.val % R) : n ∈ A ∪ B := by
    by_contra miss
    have z := (f n l (fun m => miss (mem_union_left _ m))).symm.trans
      (g n l (fun m => miss (mem_union_right _ m)))
    rw [aligned hs a d pos,aligned hs a d pos] at z
    change n % R = x.val.val % R ↔ n % R = y.val.val % R at z
    exact h (t.elim (fun e => e.symm.trans (z.mp e)) (fun e => (z.mpr e).symm.trans e))
  rcases lt_or_gt_of_ne h with lt|lt
  · exact many lt (Nat.mod_lt _ rp) _ cap hide
  · exact many lt (Nat.mod_lt _ rp) _ cap (fun n l t => hide n l t.symm)

/-- The same pair defeats every mask sequence on an all-negative
transcript. In particular the sequence may be the all-negative branch
of a history-dependent controller. -/
theorem ambiguous (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w) (k L e : ℕ)
    (two : 2 ≤ size (s \ u)) (short : L < (e+1)*size (s \ u)-1) :
    ∃ x y : candidates v w u k, x ≠ y ∧ ∀ q : ℕ → ↥s → ℕ,
      compatible v w u q L e x.val.val (fun _ => False) ∧
      compatible v w u q L e y.val.val (fun _ => False) := by
  let R := size (s \ u)
  change 2 ≤ R at two
  have p : 0 < R := by omega
  obtain ⟨x,hx⟩ := allResidues hs hu a d k (R-2) (by change R-2 < R; omega)
  obtain ⟨y,hy⟩ := allResidues hs hu a d k (R-1) (by change R-1 < R; omega)
  change x.val.val % R = R-2 at hx
  change y.val.val % R = R-1 at hy
  have blind (slot : ℕ) (last : R-2 ≤ slot % R) (q : ℕ → ↥s → ℕ) :
      compatible v w u q L e slot (fun _ => False) := by
    refine ⟨visits R (slot % R) e,(visitCount p _ _).le,?_⟩
    intro n l good
    rw [factors hs a d pos]
    exact ⟨False.elim,fun h => good (lastFew short last l h.2)⟩
  refine ⟨x,y,?_,fun q => ⟨blind _ hx.ge q,blind _ (by omega) q⟩⟩
  intro eq
  rw [eq] at hx
  omega

/-- At this allowed count of adversarial corruptions there is no useful
finite observation length. -/
theorem rateBarrier (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w) (k L : ℕ)
    (two : 2 ≤ size (s \ u)) :
    let R := size (s \ u)
    let e := (L+1)/R
    ∃ x y : candidates v w u k, x ≠ y ∧ ∀ q : ℕ → ↥s → ℕ,
      compatible v w u q L e x.val.val (fun _ => False) ∧
      compatible v w u q L e y.val.val (fun _ => False) := by
  intro R e
  apply ambiguous hs hu a d pos k L e two
  have h := Nat.mod_lt (L+1) (show 0 < R by omega)
  have z := Nat.div_add_mod (L+1) R
  rw [mul_comm] at z
  change L < ((L+1)/R+1)*R-1
  rw [Nat.succ_mul]
  omega
end
end DeepThought.PeerErrors
