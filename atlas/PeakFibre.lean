import PeakMemory
namespace DeepThought.PeakFibre
open DeepThought.PeakMemory Finset

-- Histories are stored newest first. A final retreat must follow an advance
-- unless it is the very first move.
def paths : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | 1, 0 => {[true]}
  | 1, 1 => {[false]}
  | 1, _+2 => ∅
  | n+2, 0 => (paths (n+1) 0).image (List.cons true)
  | n+2, k+1 => (paths (n+1) (k+1)).image (List.cons true) ∪
    (paths n k).image (fun w => false :: true :: w)

theorem count (n k : ℕ) : (paths n k).card = (n+1-k).choose k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => cases k <;> simp [paths]
  | one =>
    match k with
    | 0 | 1 => decide
    | k+2 => simp [paths,show 1+1-(k+2) = 0 by omega]
  | more n x y =>
    cases k with
    | zero =>
      rw [paths,card_image_of_injective _ (by intro a b h; simpa using h),y]
      simp
    | succ k =>
      rw [paths,card_union_of_disjoint,card_image_of_injective _ (by intro a b h; simpa using h),
        card_image_of_injective _ (by intro a b h; simpa using h),y,x]
      · by_cases h : k ≤ n+1
        · rw [show n+2+1-(k+1) = n+1-k+1 by omega,
            show n+1+1-(k+1) = n+1-k by omega,Nat.choose_succ_succ,add_comm]
        · rw [Nat.choose_eq_zero_of_lt (show n+1+1-(k+1) < k+1 by omega),
            Nat.choose_eq_zero_of_lt (show n+1-k < k by omega),
            Nat.choose_eq_zero_of_lt (show n+2+1-(k+1) < k+1 by omega)]
      · simp [disjoint_left]

def net : List Bool → ℤ
  | [] => 0
  | true::cs => net cs + 1
  | false::cs => net cs - 1

theorem valid (n k : ℕ) (cs : List Bool) (h : cs ∈ paths n k) :
    legal cs ∧ cs.length = n ∧ net cs = (n:ℤ) - 2*k := by
  induction n using Nat.twoStepInduction generalizing k cs with
  | zero => cases k <;> simp [paths] at h; subst cs; simp [legal,net]
  | one =>
    match k with
    | 0 | 1 => simp [paths] at h; subst cs; simp [legal,net]
    | k+2 => simp [paths] at h
  | more n x y =>
    cases k with
    | zero =>
      rw [paths] at h
      obtain ⟨w,m,rfl⟩ := mem_image.mp h
      obtain ⟨a,b,c⟩ := y _ _ m
      simp [legal,net,a,b,c]; omega
    | succ k =>
      rw [paths] at h
      rcases mem_union.mp h with l|r
      · obtain ⟨w,m,rfl⟩ := mem_image.mp l
        obtain ⟨a,b,c⟩ := y _ _ m
        simp [legal,net,a,b,c]; omega
      · obtain ⟨w,m,rfl⟩ := mem_image.mp r
        obtain ⟨a,b,c⟩ := x _ _ m
        simp [legal,net,a,b,c]; omega

variable {S : Type} [DecidableEq S] (U D : Equiv.Perm S) (s : S)
    {p : S → Bool} {N : ℕ}

theorem order_matters (h : Exact U D s p (N+2)) : U (D s) ≠ D (U s) := by
  have a := (h 2 (by omega)).1 (U (D s)) (by simp [reach])
  have b := (h 2 (by omega)).2 (D (U s)) (by simp [reach])
  intro e
  rw [e,b] at a
  contradiction

theorem no_undo : ¬ Exact U U.symm s p (N+2) := by
  intro h
  simpa using order_matters U U.symm s h

theorem fibre (h : Exact U D s p N) (pos : S → ℤ)
    (up : ∀ x, pos (U x) = pos x + 1) (down : ∀ x, pos (D x) = pos x - 1)
    (n k : ℕ) (hn : n ≤ N) :
    ((paths n k).image (run U D s)).card = (n+1-k).choose k ∧
      ∀ x ∈ (paths n k).image (run U D s), pos x = pos s + n - 2*k := by
  have shift (w : List Bool) : pos (run U D s w) = pos s + net w := by
    induction w with
    | nil => simp [run,net]
    | cons b w ih => cases b <;> simp [run,net,up,down,ih] <;> omega
  have dec (w : List Bool) (hw : w ∈ paths n k) :
      rewind U D p n (run U D s w) = w := by
    obtain ⟨a,b,_⟩ := valid n k w hw
    exact b ▸ retained U D h w a (by omega)
  constructor
  · rw [card_image_of_injOn, count]
    intro v hv w hw eq
    exact (dec v hv).symm.trans ((congrArg (rewind U D p n) eq).trans (dec w hw))
  · intro x hx
    obtain ⟨w,m,rfl⟩ := mem_image.mp hx
    rw [shift,(valid n k w m).2.2]
    omega

-- A common last advance puts every path at a peak, hence the entire
-- collection agrees also on the high-water mark and current flag.
theorem peak_fibre (h : Exact U D s p N) (pos : S → ℤ)
    (up : ∀ x, pos (U x) = pos x + 1) (down : ∀ x, pos (D x) = pos x - 1)
    (n k : ℕ) (hn : n+1 ≤ N) :
    ∃ t : Finset S, t.card = (n+1-k).choose k ∧
      ∀ x ∈ t, pos x = pos s + (n+1:ℕ) - 2*k ∧ p x = true := by
  let t := (paths n k).image (run U D s)
  obtain ⟨sz,at_pos⟩ := fibre U D s h pos up down n k (by omega)
  refine ⟨t.image U,?_,?_⟩
  · rw [card_image_of_injective _ U.injective]; exact sz
  · intro x hx
    obtain ⟨y,my,rfl⟩ := mem_image.mp hx
    have loc := at_pos y my
    obtain ⟨w,m,rfl⟩ := mem_image.mp my
    obtain ⟨a,b,_⟩ := valid n k w m
    constructor
    · rw [up]; omega
    · exact (flag U D h (true::w) (by simp [legal,a]) (by simpa [b] using hn)).2

end DeepThought.PeakFibre
