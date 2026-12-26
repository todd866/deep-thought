import HiddenQueue
namespace DeepThought.QueueLaw
open scoped Classical
open Finset Filter Topology HistoryTag HiddenQueue
noncomputable section
variable {S : Type} [Fintype S]

def move (f : S → S) (p : S → ℝ) (y : S) := ∑ x with f x = y, p x
def spread (A : Finset S) (p : S → ℝ) (b : ℝ) :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ b) ∧ ∀ x, x ∉ A → p x = 0

theorem mass (f : S → S) (p : S → ℝ) : ∑ y, move f p y = ∑ x, p x :=
  sum_fiberwise univ f p

theorem send {A B : Finset S} {p : S → ℝ} {b : ℝ} (bp : 0 ≤ b)
    (h : spread A p b) (f : S → S) (maps : ∀ x ∈ A, f x ∈ B)
    (k : ℕ) (size : ∀ y, (univ.filter (fun x => f x = y)).card ≤ k) :
    spread B (move f p) (k*b) := by
  refine ⟨fun y => sum_nonneg (fun x _ => h.1 x), ?_, ?_⟩
  · intro y
    unfold move
    refine (sum_le_sum (fun x _ => h.2.1 x)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size y) bp
  · intro y hy
    apply sum_eq_zero
    intro x hx
    apply h.2.2
    intro ha
    exact hy ((mem_filter.mp hx).2 ▸ maps x ha)

theorem branches {T : Type} [Fintype T] (tag : S → T) (f : T → Equiv.Perm S) (y : S) :
    (univ.filter (fun x => f (tag x) x = y)).card ≤ Fintype.card T := by
  rw [← card_univ (α := T)]
  apply card_le_card_of_injOn tag (fun _ _ => mem_univ _)
  intro x hx z hz e
  apply (f (tag x)).injective
  have u := (mem_filter.mp hx).2
  have v := (mem_filter.mp hz).2
  rw [← e] at v
  exact u.trans v.symm

/-- Truncate the geometric series after n terms, leaving tail mass unassigned. -/
def partialLaw (p : S → ℝ) (f : S → S) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n+1 => fun y => (p y + move f (partialLaw p f n) y)/2

def law (p : S → ℝ) (f : S → S) (y : S) := ⨆ n, partialLaw p f n y

theorem partialMass (p : S → ℝ) (f : S → S) (h : ∑ x, p x = 1) (n : ℕ) :
    ∑ y, partialLaw p f n y = 1 - (1/2:ℝ)^n := by
  induction n with
  | zero => simp [partialLaw]
  | succ n ih =>
    simp only [partialLaw, ← sum_div, sum_add_distrib, mass, h, ih, pow_succ]
    ring

theorem mix {A B : Finset S} {p : S → ℝ} {b : ℝ}
    (bp : 0 ≤ b) (h : spread A p b) (norm : ∑ x, p x = 1)
    (dis : Disjoint A B) (f : S → S) (maps : ∀ x ∈ A ∪ B, f x ∈ B)
    (size : ∀ y, (univ.filter (fun x => f x = y)).card ≤ 2) :
    spread (A ∪ B) (law p f) (b/2) ∧ ∑ x, law p f x = 1 := by
  have cap (n : ℕ) : spread (A ∪ B) (partialLaw p f n) (b/2) := by
    induction n with
    | zero => simp [spread, partialLaw]; intros; positivity
    | succ n ih =>
      have g := send (by positivity) ih f maps 2 size
      refine ⟨fun x => div_nonneg (add_nonneg (h.1 x) (g.1 x)) (by norm_num), ?_, ?_⟩
      · intro x
        simp only [partialLaw]
        by_cases e : x ∈ A
        · rw [g.2.2 x (disjoint_left.mp dis e), add_zero]
          exact div_le_div_of_nonneg_right (h.2.1 x) (by norm_num)
        · rw [h.2.2 x e, zero_add]
          have u := g.2.1 x
          norm_num at u
          linarith
      · intro x hx
        simp only [mem_union, not_or] at hx
        simp only [partialLaw, h.2.2 x hx.1, g.2.2 x hx.2]
        norm_num
  have mono (x : S) : Monotone (fun n => partialLaw p f n x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing x with
    | zero => exact (cap 1).1 x
    | succ n ih =>
      simp only [partialLaw]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl
        (sum_le_sum (fun y _ => ih y))) (by norm_num)
  have lim (x : S) : Tendsto (fun n => partialLaw p f n x) atTop (𝓝 (law p f x)) :=
    tendsto_atTop_ciSup (mono x) ⟨b/2, by rintro _ ⟨n,rfl⟩; exact (cap n).2.1 x⟩
  constructor
  · refine ⟨fun x => ge_of_tendsto (lim x) (Eventually.of_forall fun n => (cap n).1 x),
      fun x => le_of_tendsto (lim x) (Eventually.of_forall fun n => (cap n).2.1 x), ?_⟩
    intro x hx
    exact tendsto_nhds_unique (lim x) (by simp only [fun n => (cap n).2.2 x hx]; exact tendsto_const_nhds)
  · have t : Tendsto (fun n => ∑ x, partialLaw p f n x) atTop (𝓝 (∑ x, law p f x)) :=
      tendsto_finsetSum _ (fun x _ => lim x)
    simp only [partialMass p f norm] at t
    have g := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    exact tendsto_nhds_unique t (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub g)

variable {d : ℕ} (M : Device S Bool d) (tag : ℕ → S → Bool)
def dropOne (n : ℕ) (s : S) := M.D true (tag n s) s
def Legal := ∀ n < d, ∀ s ∈ marked M n, dropOne M tag n s ∈ fibers M n

omit [Fintype S] in
theorem exists_legal : ∃ t, Legal M t := by
  have h (n : ℕ) (s : S) : ∃ b, n < d → s ∈ marked M n → M.D true b s ∈ fibers M n := by
    by_cases t : n < d ∧ s ∈ marked M n
    · obtain ⟨l,r,e,u⟩ := witness M n t.1 s t.2
      have len := congrArg List.length e
      simp [zeros] at len
      obtain ⟨b,hb⟩ := M.pop l r (len.trans_lt t.1) true s u
      rw [e] at hb
      exact ⟨b,fun _ _ => hb⟩
    · exact ⟨false,fun a b => (t ⟨a,b⟩).elim⟩
  choose t ht using h
  exact ⟨t,fun n hn s hs => ht n s hn hs⟩

def stage (s : S) : ℕ → S → ℝ
  | 0 => fun x => if x = M.W true s then 1 else 0
  | n+1 => law (move (M.W false) (stage s n))
      (fun x => M.W true (dropOne M tag (n+1) x))

theorem peak (legal : Legal M tag) (s : S) (hs : s ∈ M.R []) (n : ℕ) (h : n < d) :
    spread (marked M n) (stage M tag s n) ((1/2:ℝ)^n) ∧ ∑ x, stage M tag s n x = 1 := by
  induction n with
  | zero =>
    have t : M.W true s ∈ marked M 0 := mem_image.mpr ⟨s,hs,rfl⟩
    refine ⟨⟨fun x => ?_,fun x => ?_,fun x hx => ?_⟩, ?_⟩
    · simp [stage]; split <;> norm_num
    · simp [stage]; split <;> norm_num
    · simp [stage, show x ≠ M.W true s by rintro rfl; contradiction]
    · simp [stage]
  | succ n ih =>
    obtain ⟨p,m⟩ := ih (by omega)
    let A := (marked M n).image (M.W false)
    let B := (fibers M (n+1)).image (M.W true)
    have eq : marked M (n+1) = A ∪ B := by rw [marked,union_comm]
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨u,hu,e⟩ := mem_image.mp hy
      obtain ⟨l,r,z,w⟩ := witness M n (by omega) v hv
      have len := congrArg List.length z
      simp [zeros] at len
      have a := (M.push (zeros (n+1)) (by simpa [zeros] using h) true u hu).2
      have b := (M.push (l ++ true::r) (by simp; omega) false v w).2
      rw [e,b] at a
      contradiction
    have one (y : S) : (univ.filter (fun x => M.W false x = y)).card ≤ 1 := by
      simpa using branches (fun _ : S => ()) (fun _ => M.W false) y
    have a := send (by positivity) p (M.W false) (B := A)
      (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩) 1 one
    simp only [Nat.cast_one,one_mul] at a
    rw [stage, eq, pow_succ, show (1/2:ℝ)^n*(1/2) = (1/2:ℝ)^n/2 by ring]
    refine mix (by positivity) a ((mass _ _).trans m) dis _ ?_ ?_
    · intro x hx
      exact mem_image.mpr ⟨_,legal _ h x (eq.symm ▸ hx),rfl⟩
    · intro y
      exact branches (tag (n+1)) (fun b => (M.D true b).trans (M.W true)) y

def finalLaw (s : S) (n : ℕ) := move (dropOne M tag n) (stage M tag s n)

theorem final_peak (legal : Legal M tag) (s : S) (hs : s ∈ M.R []) (n : ℕ) (h : n+1 < d) :
    spread (fibers M (n+1)) (finalLaw M tag s (n+1)) ((1/2:ℝ)^n) ∧
      ∑ x, finalLaw M tag s (n+1) x = 1 := by
  obtain ⟨p,m⟩ := peak M tag legal s hs _ h
  have u := send (by positivity) p _ (legal _ h) 2
    (fun y => branches (tag (n+1)) (M.D true) y)
  rw [pow_succ, Nat.cast_ofNat, show (2:ℝ)*((1/2:ℝ)^n*(1/2)) = (1/2:ℝ)^n by ring] at u
  exact ⟨u,(mass _ _).trans m⟩

theorem uniform (legal : Legal M tag) (s : S) (hs : s ∈ M.R []) (n : ℕ) (h : n+1 < d)
    (tight : (fibers M (n+1)).card = 2^n) :
    ∀ x ∈ fibers M (n+1), finalLaw M tag s (n+1) x = (1/2:ℝ)^n := by
  obtain ⟨p,m⟩ := final_peak M tag legal s hs n h
  have t : ∑ x ∈ fibers M (n+1), finalLaw M tag s (n+1) x = 1 := by
    rw [← m]
    exact sum_subset (subset_univ _) (fun x _ hx => p.2.2 x hx)
  have z : ∑ x ∈ fibers M (n+1), ((1/2:ℝ)^n - finalLaw M tag s (n+1) x) = 0 := by
    rw [sum_sub_distrib, t, sum_const, tight, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_pow]
    norm_num
  intro x hx
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun y _ => sub_nonneg.mpr (p.2.1 y))).mp z x hx)).symm

end
end DeepThought.QueueLaw
