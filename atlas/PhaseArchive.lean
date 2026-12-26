import PeakCapacity
namespace DeepThought.PhaseArchive
open Finset
variable {q p : ℕ}

-- Words are stored newest first. Phase zero is also a possible empty archive.
def bump (p n : ℕ) := if n%p = 0 then 1 else 0

def cap (q p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => q * cap q p n + bump p (n+1)

def rank (p : ℕ) : List (Fin q) → ℕ
  | [] => 0
  | x :: w => q * rank p w + x.val + bump p (w.length+1)

theorem mono (hq : 0 < q) (p : ℕ) : Monotone (cap q p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cap]
  exact le_trans (Nat.le_mul_of_pos_left _ hq) (Nat.le_add_right _ _)

theorem fits (p : ℕ) (w : List (Fin q)) : rank p w < cap q p w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons x w ih =>
    have h := Nat.mul_le_mul_left q ih
    rw [Nat.mul_succ] at h
    rw [List.length_cons,rank,cap]
    omega

theorem split_digit (a b : ℕ) (x y : Fin q)
    (e : q*a+x.val = q*b+y.val) : a = b ∧ x = y := by
  have u : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have i := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at i
      omega
    · exact h
    · have i := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at i
      omega
  subst b
  exact ⟨rfl, Fin.ext (by omega)⟩

theorem unique (p : ℕ) (x y : List (Fin q)) (ph : x.length % p = y.length % p)
    (e : rank p x = rank p y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [List.length_cons, List.length_nil, Nat.zero_mod] at ph
      simp [rank,bump,← ph] at e
  | cons a x ih =>
    cases y with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_mod] at ph
      simp [rank,bump,ph] at e
    | cons b y =>
      simp only [List.length_cons] at ph
      simp only [rank,bump,ph,Nat.add_right_cancel_iff] at e
      obtain ⟨d,rfl⟩ := split_digit _ _ a b e
      exact congrArg (List.cons a) (ih y (Nat.ModEq.add_right_cancel' 1 ph) d)

def pool (q p : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | n+1 =>
    let A := (univ ×ˢ pool q p n).image (fun a : Fin q × List (Fin q) => a.1 :: a.2)
    if (n+1)%p = 0 then insert [] A else A

theorem size (q p n : ℕ) : (pool q p n).card = cap q p n := by
  induction n with
  | zero => simp [pool,cap]
  | succ n ih =>
    have f : Function.Injective (fun a : Fin q × List (Fin q) => a.1 :: a.2) := by
      intro a b e
      exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    rw [pool,cap]
    split <;> simp_all [bump, card_image_of_injective _ f]

theorem membership (p n : ℕ) (w : List (Fin q)) :
    w ∈ pool q p n ↔ w.length ≤ n ∧ w.length % p = n % p := by
  induction n generalizing w with
  | zero => cases w <;> simp [pool]
  | succ n ih =>
    cases w with
    | nil =>
      rw [pool]
      split <;> simp_all [eq_comm]; exact Nat.mod_le _ _
    | cons a w =>
      have shift : (w.length+1)%p = (n+1)%p ↔ w.length%p = n%p :=
        ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩
      rw [pool]
      split <;> simp [ih,shift]

theorem lower {S : Type} [Fintype S] (n p : ℕ) (s : List (Fin q) → S)
    (decode : ∀ x y, List.length x ≤ n → List.length y ≤ n →
      x.length%p = y.length%p → s x = s y → x = y) :
    cap q p n ≤ Fintype.card S := by
  have inj : Function.Injective (fun w : ↥(pool q p n) => s w.val) := by
    intro x y h
    obtain ⟨a,b⟩ := (membership p n _).mp x.property
    obtain ⟨c,d⟩ := (membership p n _).mp y.property
    exact Subtype.ext (decode _ _ a c (b.trans d.symm) h)
  simpa [size] using Fintype.card_le_of_injective _ inj

def run {S : Type} (p : ℕ) (start : S) (step : ℕ → Fin q → Equiv.Perm S) :
    List (Fin q) → S
  | [] => start
  | x :: w => step (w.length%p) x (run p start step w)

theorem attain (hq : 0 < q) (n p : ℕ) :
    ∃ (start : ↥(range (cap q p n)))
      (step : ℕ → Fin q → Equiv.Perm ↥(range (cap q p n))),
      ∀ x y, List.length x ≤ n → List.length y ≤ n →
        x.length%p = y.length%p → run p start step x = run p start step y → x = y := by
  let T := range (cap q p n)
  let f (r : ℕ) (a : Fin q) (v : ℕ) := q*v + a.val + bump p (r+1)
  have inj (r : ℕ) (a : Fin q) : Function.Injective (f r a) := by
    intro x y h
    unfold f at h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel (Nat.add_right_cancel h))
  choose step apply_step using fun r a => PeakCapacity.completion T (f r a) (inj r a)
  have valid (w : List (Fin q)) (hw : w.length ≤ n) : rank p w ∈ T :=
    mem_range.mpr (lt_of_lt_of_le (fits p w) (mono hq p hw))
  let start : ↥T := ⟨0,valid [] (by simp)⟩
  have sim (w : List (Fin q)) (hw : w.length ≤ n) :
      (run p start step w).val = rank p w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have e : f (w.length%p) a (run p start step w).val = rank p (a::w) := by
        rw [ih (by simp at hw; omega)]
        simp only [f, rank, bump, Nat.mod_add_mod]
      rw [run, apply_step _ _ _ (e.symm ▸ valid _ hw), e]
  refine ⟨start,step,?_⟩
  intro x y hx hy ph e
  apply unique p x y ph
  rw [← sim x hx, ← sim y hy, e]

theorem before_wrap (q : ℕ) {n p : ℕ} (h : n < p) : cap q p n = q^n := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap, ih (by omega), pow_succ']
    simp [bump, Nat.mod_eq_of_lt h]

theorem after_wrap (hq : 0 < q) (hp : 0 < p) (n : ℕ) (hn : p ≤ n) :
    q^n < cap q p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cap, pow_succ']
    by_cases e : n+1 = p
    · rw [before_wrap q (by omega : n < p)]
      simp [bump,e]
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ih (by omega)) hq)
        (Nat.le_add_right _ _)

theorem ceiling (n p : ℕ) : cap 2 p n < 2^(n+1) := by
  induction n with
  | zero => norm_num [cap]
  | succ n ih =>
    rw [cap,pow_succ 2 (n+1)]
    unfold bump
    split <;> omega

theorem binary (hp : 0 < p) (n : ℕ) :
    (cap 2 p n ≤ 2^n ↔ n < p) ∧ cap 2 p n < 2^(n+1) := by
  refine ⟨⟨?_,fun h => (before_wrap 2 h).le⟩,ceiling n p⟩
  intro h
  by_contra! he
  exact (after_wrap (by decide : 0 < 2) hp n he).not_ge h

theorem repeated (p : ℕ) (n : ℕ) : cap 1 p n = n/p + 1 := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap, ih, one_mul, Nat.succ_div]
    simp [bump, Nat.dvd_iff_mod_eq_zero, Nat.add_right_comm]

end DeepThought.PhaseArchive
