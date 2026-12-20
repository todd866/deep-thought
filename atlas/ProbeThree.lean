import ProbeBits
noncomputable section
namespace DeepThought.ProbeThree
open Finset ProbeScale
variable {ε : ℝ} {d : ℕ} {S : Finset ℕ}

-- The same quantizer at every node. None is an immediate detection.
def symbol (ε t : ℝ) : Option Bool :=
  if |t| ≤ ε then some (decide (0 ≤ t)) else none

inductive Tree : ℕ → Type where
  | stop : Tree 0
  | ask {d : ℕ} : (ℕ → ℝ) → (Bool → Tree d) → Tree (d+1)

-- At the deadline without an alarm, announce silence.
def Works (ε : ℝ) : {d : ℕ} → Tree d → Finset ℕ → Prop
  | _, .stop, S => S = ∅
  | _, .ask w next, S =>
    (∀ R : Finset ℕ, (∑ i ∈ R, w i ^ 2) ≤ 1) ∧ ∃ T : Bool → Finset ℕ,
      (∀ b, Works ε (next b) (T b)) ∧
      ∀ t b, symbol ε t = some b → left S w ε t ⊆ T b

theorem sound (tree : Tree d) (h : Works ε tree S) : Can ε d S := by
  induction tree generalizing S with
  | stop => exact h
  | @ask d w next ih =>
    rw [Works] at h
    obtain ⟨budget,T,sub,cover⟩ := h
    rw [Can]
    refine ⟨w,budget S,fun t ht => ?_⟩
    have inc := cover t (decide (0 ≤ t)) (by simp [symbol,ht])
    exact ih _ (by exact smaller _ inc (sub _))
where
  smaller {n : ℕ} (p : Tree n) {A B : Finset ℕ} (ab : A ⊆ B)
      (u : Works ε p B) : Works ε p A := by
    cases p with
    | stop =>
      rw [Works] at u ⊢
      exact Subset.antisymm (u ▸ ab) (empty_subset _)
    | ask v q =>
      rw [Works] at u ⊢
      obtain ⟨budget,T,hT,c⟩ := u
      exact ⟨budget,
        T,hT,fun t b hb => (filter_subset_filter _ ab).trans (c t b hb)⟩

theorem compress (he : 0 ≤ ε) (h : Can ε d S) (A : Finset ℕ) (a : A.card ≤ S.card) :
    ∃ p : Tree d, Works ε p A := by
  classical
  induction d generalizing S A with
  | zero =>
    rw [Can] at h
    exact ⟨.stop,by rw [Works]; simpa [h] using a⟩
  | succ d ih =>
    rw [Can] at h
    obtain ⟨w,b,tail⟩ := h
    let sets := S.powerset.filter fun B => ∃ t : ℝ, |t| ≤ ε ∧ left S w ε t = B
    have ne : sets.Nonempty :=
      ⟨left S w ε 0,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        0,by simpa using he,rfl⟩⟩
    obtain ⟨B,hB,maxB⟩ := exists_max_image sets card ne
    obtain ⟨t,ht,et⟩ := (mem_filter.mp hB).2
    have lim : Limits S w ε B.card := fun u hu => maxB _ (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),u,hu,rfl⟩)
    have price : (cost A.card B.card : ℝ)*ε^2 < 1 := by
      by_cases k : B.card < S.card
      · have e : cost A.card B.card ≤ cost S.card B.card := by unfold cost; omega
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (sq_nonneg _))
          ((lower he lim k).trans_le b)
      · simp [cost,Nat.sub_eq_zero_of_le (show A.card ≤ B.card by omega),
          Nat.sub_eq_zero_of_le (show A.card ≤ 2*B.card by omega)]
    obtain ⟨v,T,budget,size,cover⟩ := branches he price
    have sub (bit : Bool) := ih (tail t ht) (T bit) (by rw [et]; exact size bit)
    choose next ok using sub
    let masked (i : ℕ) := if i ∈ A then v i else 0
    have globalBound (R : Finset ℕ) : (∑ i ∈ R, masked i ^ 2) ≤ 1 := by
      simp only [masked,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
        (by intros; positivity)).trans budget
    have same (u : ℝ) : left A masked ε u = left A v ε u := by
      apply filter_congr
      intro i hi; simp [masked,hi]
    refine ⟨.ask masked next,?_⟩
    rw [Works]
    refine ⟨globalBound,T,ok,?_⟩
    intro u bit e
    rw [same]
    unfold symbol at e
    split at e
    · cases e; exact cover u (by assumption)
    · contradiction

theorem equivalent (he : 0 ≤ ε) : (∃ p : Tree d, Works ε p S) ↔ Can ε d S :=
  ⟨fun ⟨p,h⟩ => sound p h,fun h => compress he h S le_rfl⟩

theorem strict (S : Finset ℕ) (h : S.card = 60) :
    (∃ p : Tree 2, Works (1/10) p S) ∧ ¬ ProbeBits.CanBit 2 S := by
  have z : ProbeBits.Cap 0 0 := by intro A; simp [ProbeBits.CanBit]
  rw [equivalent (by norm_num),tenth 0 S,ProbeBits.advanceBit (ProbeBits.advanceBit z) S,h]
  decide


-- Supply either no pulse or its site, plus the errors in order of use.
def alarm (ε : ℝ) : {d : ℕ} → Tree d → Option ℕ → (ℕ → ℝ) → Bool
  | _, .stop, _, _ => false
  | _, .ask w next, site, η =>
    let t := (site.elim 0 w) + η 0
    match symbol ε t with
    | none => true
    | some b => alarm ε (next b) site (fun n => η (n+1))

theorem noFalseAlarm (p : Tree d) (η : ℕ → ℝ) (err : ∀ n, |η n| ≤ ε) :
    alarm ε p none η = false := by
  induction p generalizing η with
  | stop => rfl
  | ask w next ih =>
    simp only [alarm,Option.elim_none,zero_add,symbol,ite_eq_left (err 0)]
    exact ih _ _ (fun n => err (n+1))

theorem noMiss (p : Tree d) (h : Works ε p S) (i : ℕ) (hi : i ∈ S)
    (η : ℕ → ℝ) (err : ∀ n, |η n| ≤ ε) : alarm ε p (some i) η = true := by
  induction p generalizing S η with
  | stop => rw [Works] at h; simp [h] at hi
  | ask w next ih =>
    rw [Works] at h
    obtain ⟨_,T,ok,cover⟩ := h
    simp only [alarm,Option.elim_some]
    cases e : symbol ε (w i + η 0) with
    | none => rfl
    | some b =>
      have inc := cover _ _ e
      have mem : i ∈ T b := inc (mem_filter.mpr ⟨hi,by simpa using err 0⟩)
      exact ih b (ok b) mem _ (fun n => err (n+1))

end DeepThought.ProbeThree
