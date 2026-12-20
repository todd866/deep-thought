import Horizon

namespace DeepThought.FixedGap
open Complex DeepThought.EnergyTail
open DeepThought.ClockPrecision (Phases)
open DeepThought.CollectiveRead DeepThought.FiniteBits DeepThought.Horizon
noncomputable section

def mark : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^i

def tick (i r : ℕ) := 22*2^r + mark i

theorem grow (i j : ℕ) (h : i < j) : 2*mark i ≤ mark j ∧ mark i < mark j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => simp [mark]
    | succ i =>
      have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at a
      simp only [mark]
      have : 0 < 2^i := by positivity
      omega

theorem skip (i j t : ℕ) :
    mark i ≤ mark j + 2*2^t ∨ mark j + 3*2^t ≤ mark i := by
  by_cases h : i ≤ t+2
  · have p := (grow i (t+3) (by omega)).1
    rw [mark,pow_succ,pow_succ] at p
    omega
  have p := (grow (t+2) i (by omega)).1
  rw [mark,pow_succ] at p
  by_cases l : j ≤ t+1
  · have q := (grow j (t+2) (by omega)).1
    rw [mark,pow_succ] at q
    omega
  by_cases e : i ≤ j
  · rcases e.eq_or_lt with rfl|lt
    · omega
    · have := (grow i j lt).2; omega
  by_cases c : i = t+3
  · subst i
    have q : j = t+2 := by omega
    subst j
    simp only [mark,pow_succ]
    omega
  have q := (grow (t+3) i (by omega)).1
  rw [mark,pow_succ,pow_succ] at q
  have := (grow j i (by omega)).1
  omega

theorem apart (i j r s : ℕ) (lt : r < s) : tick i r ≠ tick j s := by
  unfold tick
  have a : 0 < 2^r := by positivity
  by_cases l : s = r+1
  · subst s
    have h := skip i j (r+3)
    simp only [pow_succ] at h ⊢
    omega
  have h := skip i j (s+3)
  simp only [pow_succ] at h
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+2 ≤ s by omega)
  rw [pow_succ,pow_succ] at b
  omega

theorem unique (i j r s : ℕ) (h : tick i r = tick j s) : i = j ∧ r = s := by
  rcases lt_trichotomy r s with l|rfl|l
  · exact False.elim (apart i j r s l h)
  · unfold tick at h
    rcases lt_trichotomy i j with u|u|u
    · have := (grow i j u).2; omega
    · exact ⟨u,rfl⟩
    · have := (grow j i u).2; omega
  · exact False.elim (apart j i s r l h.symm)

def stamp (i r : ℕ) : ℝ := (tick i r : ℝ)/2

theorem clock (i r : ℕ) : stamp i r = 11*2^r + base i := by
  cases i <;> simp [stamp,tick,mark,base] <;> ring

theorem causal (i : ℕ) : StrictMono (stamp i) := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [clock,clock,pow_succ]
  linarith [show 0 < (2:ℝ)^r by positivity]

theorem deadline (i r N : ℕ) (hi : i < 2*N+1) (hr : r < 2*N) :
    stamp i r ≤ 6*4^N := by
  have t := (grow i (2*N+1) hi).1
  rw [mark] at t
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ 2*N by omega)
  rw [pow_succ] at u
  have h : tick i r ≤ 12*2^(2*N) := by unfold tick; omega
  rw [stamp,show (4:ℝ)^N = 2^(2*N) by rw [pow_mul]; norm_num]
  have : (tick i r : ℝ) ≤ 12*2^(2*N) := by exact_mod_cast h
  linarith

def update (c step y : ℝ) := if c < y then c + step else c - step

theorem contract (v c y step R E S : ℝ) (old : |c-v| ≤ R) (noise : |y-v| ≤ E)
    (left : R-step ≤ S) (right : E+step ≤ S) :
    |update c step y-v| ≤ S := by
  have h := abs_le.mp old
  have e := abs_le.mp noise
  unfold update
  split <;> apply abs_le.mpr <;> constructor <;> linarith

def first (u : ℕ → ℝ) (n : ℕ) (c : ℝ) := update c (8*amp n) (u (2*n))

def estimate (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => update (first u n (estimate u n)) (4*amp n) (u (2*n+1))

def report (u : ℕ → ℝ) (n : ℕ) : Bool × Bool :=
  (decide (estimate u n < u (2*n)),decide (first u n (estimate u n) < u (2*n+1)))

theorem replay (u v : ℕ → ℝ) (N : ℕ) (h : ∀ n < N, report u n = report v n) :
    estimate u N = estimate v N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun k hk => h k (by omega))
    have q := h n (by omega)
    simp only [report,Prod.mk.injEq,decide_eq_decide] at q
    have e : first u n (estimate u n) = first v n (estimate v n) := by
      unfold first update
      exact if_congr q.1 (by rw [prev]) (by rw [prev])
    rw [estimate,estimate]
    unfold update
    exact if_congr q.2 (by rw [e]) (by rw [e])

def sample (z : Phases ℕ) (a : ℝ) (e : ℝ → ℝ) (i r : ℕ) :=
  value z a (stamp i r) + e (stamp i r)

theorem accuracy (z : Phases ℕ) (a D : ℝ) (e : ℝ → ℝ) (i N : ℕ)
    (ha : |a| ≤ 1) (he : ∀ t, |e t| ≤ D) :
    |estimate (sample z a e i) N - value z a (base i)| ≤ D + 16*amp N := by
  have dp := (abs_nonneg _).trans (he 0)
  induction N with
  | zero =>
    rw [estimate,zero_sub,abs_neg]
    apply (bounded z a _ ha).trans
    norm_num [amp]; linarith
  | succ n ih =>
    have err (r m : ℕ) (h : stamp i r = m*4^n + base i) :
        |sample z a e i r - value z a (base i)| ≤ D + 4*amp n := by
      have u := multipleDrift z a (base i) n m
      rw [← h] at u
      have l := abs_le.mp u
      have f := abs_le.mp (he (stamp i r))
      unfold sample
      apply abs_le.mpr; constructor <;> linarith
    have x := err (2*n) 11 (by rw [clock,pow_mul]; norm_num)
    have y := err (2*n+1) 22 (by rw [clock,pow_succ,pow_mul]; norm_num; ring)
    have p := DeepThought.EnergyTail.pos n
    have t := contract _ _ _ (8*amp n) _ _ (D+12*amp n) ih x (by linarith) (by linarith)
    rw [estimate,show amp (n+1) = amp n/2 by unfold amp; rw [pow_succ]; ring]
    exact contract _ _ _ _ _ _ _ t y (by linarith) (by linarith)

def bits (z : Phases ℕ) (a : ℝ) (e : ℝ → ℝ) (N : ℕ)
    (i : Fin (2*N+1)) (n : Fin N) := report (sample z a e i) n

theorem anytime (z w : Phases ℕ) (a b : ℝ) (e f : ℝ → ℝ) (N : ℕ) (η : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ t, |e t| ≤ η) (hf : ∀ t, |f t| ≤ η)
    (same : bits z a e N = bits w b f N) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ 30*(η + 16*amp N) := by
  let D := η + 16*amp N
  have p := DeepThought.EnergyTail.pos N
  have q := (abs_nonneg _).trans (he 0)
  apply radius z w a b D N (by unfold D; linarith) _ j
  · intro s hs
    obtain ⟨i,rfl⟩ := covers hs
    have eq := replay (sample z a e i) (sample w b f i) N
      (fun n hn => congrFun (congrFun same i) ⟨n,hn⟩)
    have l := accuracy z a _ e i N ha he
    rw [eq] at l
    have x := abs_le.mp l
    have y := abs_le.mp (accuracy w b _ f i N hb hf)
    unfold D
    apply abs_le.mpr; constructor <;> linarith

theorem resolve (z w : Phases ℕ) (a b : ℝ) (e f : ℝ → ℝ) (d : ℕ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ t, |e t| ≤ amp (d+8)) (hf : ∀ t, |f t| ≤ amp (d+8))
    (same : bits z a e (d+10) = bits w b f (d+10)) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ amp d := by
  apply (anytime z w a b e f (d+10) _ ha hb he hf same j).trans
  have u : amp (d+10) = amp d / 1024 := by unfold amp; rw [pow_add]; ring
  have v : amp (d+8) = amp d / 256 := by unfold amp; rw [pow_add]; ring
  linarith [DeepThought.EnergyTail.pos d]

end
end DeepThought.FixedGap
