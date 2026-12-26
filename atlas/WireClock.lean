import Mathlib

/-! A one-bit periodic record with no opposite pair of vacancies.
Read phase without assuming that the observation began at a launch. -/
namespace DeepThought.WireClock
open scoped Classical
noncomputable section

abbrev Word := ℕ → Bool
def move (w : Word) (n : ℕ) : Word := fun t => w (t+n)
def Period (w : Word) (n : ℕ) := ∀ t, w (t+n) = w t

structure Legal (N : ℕ) (w : Word) : Prop where
  cycle : Period w (N+N)
  pair : ∀ t, w t = false → w (t+N) = true

structure Live (N : ℕ) (w : Word) : Prop extends Legal N w where
  vacancy : ∃ t, w t = false

variable {N M H : ℕ} {w : Word}

theorem multiple {n : ℕ} (p : Period w n) (k : ℕ) : Period w (n*k) := by
  intro t
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,p,ih]

theorem reduce {n : ℕ} (p : Period w n) (t : ℕ) : w t = w (t%n) := by
  exact (congrArg w (Nat.mod_add_div t n).symm).trans (multiple p (t/n) (t%n))

theorem first_lap (hn : 0 < N) (p : Period w (N+N))
    (h : ∀ t < N, w t = false → w (t+N) = true) : Legal N w := by
  refine ⟨p,?_⟩
  intro t e
  let r := t % (N+N)
  have lt : r < N+N := Nat.mod_lt _ (by omega)
  have b : w r = false := (reduce p t).symm.trans e
  have a : w (t+N) = w (r+N) := by
    rw [reduce p (t+N),reduce p (r+N)]
    unfold r
    rw [Nat.mod_add_mod]
  rw [a]
  by_cases l : r < N
  · exact h r l b
  rw [show r+N = r-N+(N+N) by omega,p]
  cases y : w (r-N) with
  | true => rfl
  | false =>
    have f := h (r-N) (by omega) y
    rw [show r-N+N = r by omega,b] at f
    contradiction

theorem moved (h : Live N w) (n : ℕ) : Live N (move w n) := by
  have hn : 0 < N := by
    obtain ⟨t,e⟩ := h.vacancy
    have a := h.pair t e
    by_contra! ne
    simp [show N = 0 by omega,e] at a
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t
    unfold move
    rw [show t+(N+N)+n = t+n+(N+N) by omega,h.cycle]
  · intro t e
    unfold move at *
    rw [show t+N+n = t+n+N by omega]
    exact h.pair _ e
  · obtain ⟨t,e⟩ := h.vacancy
    have size : n ≤ (N+N)*n := Nat.le_mul_of_pos_left n (by omega)
    refine ⟨t+(N+N)*n-n,?_⟩
    unfold move
    rw [Nat.sub_add_cancel (by omega),multiple h.cycle n,e]

-- If a period is not a multiple of eight then a multiple is 4 mod 8.
-- Multiplying that period by the odd part of N shifts by exactly N
-- modulo the full cycle. This would place two vacancies opposite.
theorem forced (shape : N % 8 = 4) (h : Live N w) {p : ℕ} (hp : Period w p) :
    p % 8 = 0 := by
  by_contra ne
  have exists4 : ∃ q, Period w q ∧ q%8 = 4 := by
    by_cases a : p%2 = 1
    · exact ⟨p*4,multiple hp 4,by omega⟩
    by_cases b : p%4 = 2
    · exact ⟨p*2,multiple hp 2,by omega⟩
    exact ⟨p,hp,by omega⟩
  obtain ⟨q,per,r⟩ := exists4
  obtain ⟨t,empty⟩ := h.vacancy
  have eq : q*(2*(N/8)+1) = N+(N+N)*(q/8) := by
    have a : q = 8*(q/8)+4 := by omega
    have b : N = 8*(N/8)+4 := by omega
    calc
      _ = (8*(q/8)+4)*(2*(N/8)+1) := by conv_lhs => lhs; rw [a]
      _ = (8*(N/8)+4)+((8*(N/8)+4)+(8*(N/8)+4))*(q/8) := by ring
      _ = _ := by rw [← b]
  have f := multiple per (2*(N/8)+1) t
  rw [eq,← Nat.add_assoc,multiple h.cycle (q/8),h.pair _ empty,empty] at f
  contradiction

def orbit (w : Word) := Set.range (move w)
def select (s : Set Word) : Word := if h : s.Nonempty then h.some else fun _ => true
theorem selected (w : Word) : ∃ n, move w n = select (orbit w) := by
  have e : (orbit w).Nonempty := ⟨move w 0,0,rfl⟩
  unfold select
  rw [dite_eq_left e]
  exact e.some_mem

def lag (w : Word) := Classical.choose (selected w)
def phase (w : Word) := (8 - lag w % 8) % 8

theorem advance_orbit (hn : 0 < N) (h : Live N w) :
    orbit (move w 1) = orbit w := by
  ext v
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨n+1,?_⟩
    funext t
    simp [move,Nat.add_assoc]
  · rintro ⟨n,rfl⟩
    refine ⟨n+(N+N)-1,?_⟩
    funext t
    unfold move
    rw [show t+(n+(N+N)-1)+1 = t+n+(N+N) by omega,h.cycle]

theorem equal_moves (shape : N%8 = 4) (h : Live N w) (a b : ℕ)
    (e : move w a = move w b) : a%8 = b%8 := by
  have one (x y : ℕ) (le : x ≤ y) (same : move w x = move w y) : x%8 = y%8 := by
    have p : Period (move w x) (y-x) := by
      intro t
      change w (t+(y-x)+x) = w (t+x)
      rw [show t+(y-x)+x = t+y by omega]
      exact (congrFun same t).symm
    have := forced shape (moved h x) p
    omega
  rcases le_total a b with l|l
  · exact one a b l e
  · exact (one b a l e.symm).symm

theorem tick (shape : N%8 = 4) (h : Live N w) :
    phase (move w 1) = (phase w + 1) % 8 := by
  have e : move w (lag (move w 1)+1) = move w (lag w) := by
    rw [show move w (lag (move w 1)+1) = move (move w 1) (lag (move w 1)) by
          funext t; simp [move,Nat.add_assoc]]
    unfold lag
    rw [Classical.choose_spec (selected (move w 1)),Classical.choose_spec (selected w),
      advance_orbit (by omega : 0 < N) h]
  have := equal_moves shape h _ _ e
  unfold phase
  omega

-- A phase is a function of H consecutive samples. Its value is assigned
-- to the first sample. Delaying that report gives an online clock.
structure Reads (N M H : ℕ) (f : Word → ℕ) : Prop where
  range : ∀ w, Live N w → f w < M
  step : ∀ w, Live N w → f (move w 1) = (f w + 1)%M
  window : ∀ x y, Live N x → Live N y → (∀ t < H, x t = y t) → f x = f y

variable {f : Word → ℕ}

theorem reads_eight (shape : N%8 = 4) (enough : N+N ≤ H) : Reads N 8 H phase := by
  refine ⟨fun _ _ => Nat.mod_lt _ (by decide),fun _ h => tick shape h,?_⟩
  intro x y a b e
  have same : x = y := by
    funext t
    rw [reduce a.cycle t,reduce b.cycle t]
    exact e _ (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) enough)
  rw [same]

theorem divide (h : Reads N 8 H phase) (d : M ∣ 8) :
    Reads N M H (fun x => phase x % M) := by
  have pos : 0 < M := Nat.pos_of_dvd_of_pos d (by decide)
  refine ⟨fun _ _ => Nat.mod_lt _ pos,?_,?_⟩
  · intro x a
    rw [h.step x a,Nat.mod_mod_of_dvd _ d,Nat.mod_add_mod]
  · intro x y a b e
    rw [h.window x y a b e]

theorem elapsed (r : Reads N M H f) (h : Live N w) (k : ℕ) :
    f (move w k) = (f w+k)%M := by
  induction k with
  | zero =>
    rw [show move w 0 = w by rfl,Nat.add_zero,Nat.mod_eq_of_lt (r.range w h)]
  | succ n ih =>
    rw [show move w (n+1) = move (move w n) 1 by
          funext t; unfold move; congr 1; omega,
        r.step _ (moved h n),ih,Nat.mod_add_mod,Nat.add_assoc]

def beacon (B : ℕ) : Word := fun t => decide (t%B ≠ 0)

theorem beacon_live (B : ℕ) (whole : (N+N)%B = 0) (half : N%B ≠ 0) :
    Live N (beacon B) := by
  refine ⟨⟨?_,?_⟩,⟨0,by simp [beacon]⟩⟩
  · intro t
    unfold beacon
    rw [Nat.add_mod t (N+N),whole,Nat.add_zero,Nat.mod_mod]
  · intro t e
    simp [beacon] at e
    simp [beacon,Nat.add_mod t N,e,half]

theorem maximal (shape : N%8 = 4) (r : Reads N M H f) : M ∣ 8 := by
  have h : Live N (beacon 8) := beacon_live 8 (by omega) (by omega)
  have e := elapsed r h 8
  have eq : move (beacon 8) 8 = beacon 8 := by
    funext t
    simp [move,beacon]
  rw [eq] at e
  have small := r.range _ h
  have d := Nat.mod_add_div (f (beacon 8)+8) M
  rw [← e] at d
  exact ⟨_,(Nat.add_left_cancel d).symm⟩

-- One vacancy at the beginning, one at the end, or both. Missing
-- either of the two distinguishes too few histories to advance a clock.
def double (N : ℕ) : Word := fun t => beacon (N+N) t && beacon (N+N) (t+1)

theorem double_live (hn : 2 ≤ N) : Live N (double N) := by
  have b : Live N (beacon (N+N)) :=
    beacon_live _ (Nat.mod_self _) (by rw [Nat.mod_eq_of_lt (by omega : N < N+N)]; omega)
  refine ⟨⟨?_,?_⟩,⟨0,by simp [double,beacon]⟩⟩
  · intro t
    unfold double
    rw [b.cycle,show t+(N+N)+1 = t+1+(N+N) by omega,b.cycle]
  · intro t e
    have m := Nat.mod_lt t (by omega : 0 < N+N)
    have a := Nat.mod_eq_of_lt (by omega : N < N+N)
    have c := Nat.mod_eq_of_lt (by omega : 1 < N+N)
    simp only [double,beacon,Bool.and_eq_true,decide_eq_true_eq] at *
    have zero : t%(N+N) = 0 ∨ (t+1)%(N+N) = 0 := by
      by_contra! ne
      simp [ne.1,ne.2] at e
    have mid : (t+N)%(N+N) = (t%(N+N)+N)%(N+N) := (Nat.mod_add_mod _ _ _).symm
    have last : (t+N+1)%(N+N) = ((t+1)%(N+N)+N)%(N+N) := by
      rw [Nat.mod_add_mod,show t+1+N = t+N+1 by omega]
    rcases zero with z|z
    · rw [mid,z,zero_add,a,show t+N+1 = t+(N+1) by omega,← Nat.mod_add_mod t (N+N) (N+1),
          z,zero_add,Nat.mod_eq_of_lt (by omega : N+1 < N+N)]
      omega
    · have v : t%(N+N)+1 = N+N := by
        by_contra ne
        rw [← Nat.mod_add_mod t (N+N) 1,Nat.mod_eq_of_lt (by omega : t%(N+N)+1 < N+N)] at z
        omega
      rw [mid,last,z,zero_add,a,show t%(N+N)+N = N-1+(N+N) by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : N-1 < N+N)]
      omega

theorem deadline (hn : 2 ≤ N) (hm : 2 ≤ M) (r : Reads N M H f) : N+N ≤ H := by
  by_contra! short
  let x := beacon (N+N)
  let z := double N
  have a : Live N x := beacon_live _ (Nat.mod_self _)
    (by rw [Nat.mod_eq_of_lt (by omega : N < N+N)]; omega)
  have b : Live N z := double_live hn
  have bright (t : ℕ) (ht : t < H) : x (t+1) = true := by
    simp [x,beacon,Nat.mod_eq_of_lt (by omega : t+1 < N+N)]
  have e : f x = f z := by
    apply r.window x z a b
    intro t ht
    change x t = (x t && x (t+1))
    simp [bright t ht]
  have g : f (move (move x 1) 1) = f (move z 1) := by
    apply r.window _ _ (moved (moved a 1) 1) (moved b 1)
    intro t ht
    change x (t+1+1) = (x (t+1) && x (t+1+1))
    simp [bright t ht]
  rw [r.step _ (moved a 1),r.step _ b,← e,← r.step _ a] at g
  have range := r.range _ (moved a 1)
  by_cases last : f (move x 1)+1 = M
  · rw [last,Nat.mod_self] at g
    omega
  · rw [Nat.mod_eq_of_lt (by omega : f (move x 1)+1 < M)] at g
    omega

theorem exact_clock (shape : N%8 = 4) (hm : 2 ≤ M) :
    (∃ reader, Reads N M H reader) ↔ M ∣ 8 ∧ N+N ≤ H := by
  constructor
  · rintro ⟨r,ok⟩
    exact ⟨maximal shape ok,deadline (by omega) hm ok⟩
  · rintro ⟨d,h⟩
    exact ⟨_,divide (reads_eight shape h) d⟩

-- The excluded record has no transition to distinguish: it cannot tick.
theorem frozen (hm : 2 ≤ M) (f : Word → ℕ) (small : f (fun _ => true) < M) :
    f (move (fun _ => true) 1) ≠ (f (fun _ => true)+1)%M := by
  change f (fun _ => true) ≠ _
  by_cases last : f (fun _ => true)+1 = M
  · rw [last,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : f (fun _ => true)+1 < M)]
    omega

end
end DeepThought.WireClock
