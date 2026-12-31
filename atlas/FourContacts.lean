import Mathlib

namespace DeepThought.FourContacts

abbrev Word := Bool × Bool × Bool × Bool
abbrev Coins := Bool × Bool × Bool

def parity (x : Word) := ((x.1 ^^ x.2.1) ^^ x.2.2.1) ^^ x.2.2.2

def flip (i : Fin 4) (x : Word) : Word :=
  (x.1 ^^ decide (i = 0), x.2.1 ^^ decide (i = 1),
   x.2.2.1 ^^ decide (i = 2), x.2.2.2 ^^ decide (i = 3))

theorem changes_one (i : Fin 4) (x : Word) :
    flip i (flip i x) = x ∧ parity (flip i x) = !(parity x) := by
  revert i x
  decide +kernel

-- Each edge of the chain 0--1--2--3 contributes a single independent
-- coin at both ends. The coins are retained in the physical inverse.
def mix (x : Word) (s : Coins) : Word :=
  (x.1 ^^ s.1, x.2.1 ^^ s.1 ^^ s.2.1, x.2.2.1 ^^ s.2.1 ^^ s.2.2, x.2.2.2 ^^ s.2.2)

def solve (x y : Word) : Coins :=
  let a := x.1 ^^ y.1
  let b := x.2.1 ^^ y.2.1 ^^ a
  (a, b, x.2.2.1 ^^ y.2.2.1 ^^ b)

theorem preserved (x : Word) (s : Coins) : parity (mix x s) = parity x := by
  revert x s
  decide +kernel

theorem decode (x : Word) (s : Coins) : solve x (mix x s) = s := by
  revert x s
  decide +kernel

theorem produce (x y : Word) (h : parity y = parity x) : mix x (solve x y) = y := by
  revert x y
  decide +kernel

def closedLaw (x : Word) : Coins ≃ {y : Word // parity y = parity x} where
  toFun s := ⟨mix x s, preserved x s⟩
  invFun y := solve x y.val
  left_inv := decode x
  right_inv y := Subtype.ext (produce x y.val y.property)

theorem fibre_size (x : Word) :
    Fintype.card {y : Word // parity y = parity x} = 8 := by
  rw [← Fintype.card_congr (closedLaw x)]
  decide

-- A single independent input digit suffices. Freeze all remaining
-- randomness and choose its value by flipping a fixed digit on a fair coin.
def puncture (i : Fin 4) (x : Word) (b : Bool) := if b then flip i x else x

theorem digit_recovered (i : Fin 4) (x : Word) (b : Bool) :
    (parity (puncture i x b) ^^ parity x) = b := by
  cases b <;> simp [puncture,(changes_one i x).2]

theorem right_parity (i : Fin 4) (x y : Word) :
    parity y = parity (puncture i x (parity y ^^ parity x)) := by
  unfold puncture
  rw [apply_ite parity, (changes_one i x).2]
  cases parity x <;> cases parity y <;> rfl

def openLaw (i : Fin 4) (x : Word) : (Bool × Coins) ≃ Word where
  toFun z := mix (puncture i x z.1) z.2
  invFun y := (parity y ^^ parity x, solve (puncture i x (parity y ^^ parity x)) y)
  left_inv z := by
    change (parity (mix (puncture i x z.1) z.2) ^^ parity x,
      solve (puncture i x (parity (mix (puncture i x z.1) z.2) ^^ parity x))
        (mix (puncture i x z.1) z.2)) = z
    rw [preserved, digit_recovered, decode]
  right_inv y := produce _ y (right_parity i x y)

-- Thus both words are independent uniform when at least one contact
-- is absent, conditional even on the queue and all other missing digits.
def openPair (i : Fin 4) (x y : Word) :
    ((Bool × Coins) × (Bool × Coins)) ≃ (Word × Word) :=
  Equiv.prodCongr (openLaw i x) (openLaw i y)

theorem every_pair (i : Fin 4) (x y a b : Word) :
    ∃! z, openPair i x y z = (a,b) :=
  by
    let e := openPair i x y
    refine ⟨e.symm (a,b),e.apply_symm_apply _,?_⟩
    intro z hz
    exact e.injective (hz.trans (e.apply_symm_apply _).symm)

theorem common_answer (x : Word) (s t : Coins) :
    (!(parity (mix x t))) = !(parity (mix x s)) := by rw [preserved,preserved]

theorem no_all_zero (x : Word) (s t : Coins) (h : mix x s = (false,false,false,false)) :
    (!(parity (mix x t))) = true := by rw [common_answer x s t,h]; rfl

-- The comparison can be run backwards before reconstructing the
-- preparation controls. It preserves its own decision flag on spent data.
section Routing
variable {S : Type} (cmp : S → S) (changed : S → Bool) (i : Fin 4)

def switch (z : Word × S) :=
  (puncture i z.1 (changed z.2), cmp z.2)

theorem switch_twice (undo : Function.Involutive cmp)
    (flag : ∀ s, changed (cmp s) = changed s) :
    Function.Involutive (switch cmp changed i) := by
  rintro ⟨x,s⟩
  simp only [switch,flag,undo s]
  cases changed s <;> simp [puncture,(changes_one i x).1]

def move (prep : Word → Equiv.Perm S) (z : Word × S) :=
  switch cmp changed i (z.1, prep z.1 z.2)

def reverseMove (prep : Word → Equiv.Perm S) (z : Word × S) :=
  let w := switch cmp changed i z
  (w.1, (prep w.1).symm w.2)

theorem round_trip (prep : Word → Equiv.Perm S) (undo : Function.Involutive cmp)
    (flag : ∀ s, changed (cmp s) = changed s) (z : Word × S) :
    reverseMove cmp changed i prep (move cmp changed i prep z) = z ∧
    move cmp changed i prep (reverseMove cmp changed i prep z) = z := by
  have h := switch_twice cmp changed i undo flag
  constructor <;> simp [reverseMove,move,h _]
end Routing

-- Bounds in units of four toggle choices, 64 preparation outcomes.
-- If the toggle is drawn *after* the comparison, the appropriate
-- continuation on change is the average over all four choices.
def changeSum (k below above : ℕ) := k * below + (4-k) * above

theorem change_average (k : ℕ) (hk : k ≤ 4) (below above : ℕ) :
    (changeSum k below above : ℚ)/4 =
      (k:ℚ)/4*below + (1-(k:ℚ)/4)*above := by
  unfold changeSum
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk]
  push_cast
  ring

def mixture (go stay a : ℚ) := a*go + (64-a)*stay

theorem worst_vote (go stay lo hi a : ℚ) (l : lo ≤ a) (h : a ≤ hi) :
    mixture go stay (if go < stay then hi else lo) ≤ mixture go stay a := by
  unfold mixture
  split
  · next e => nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e.le)]
  · next e => nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (le_of_not_gt e))]

theorem counter_safe : (120:ℕ)*4*64*10^12 < 2^64 := by decide

def err : ℚ := 1/2^90 + 32000000/2^128
def H : ℚ := 10^11
def burn : ℚ := 280000000
def miss : ℚ := (3/8)^40 + H*err

theorem block_probability : (152132571:ℚ)/10^12 > 1/7000 := by norm_num

theorem no_hit : (6999/7000:ℚ)^70 < 9901/10000 ∧
    (9901/10000:ℚ)^100 < 3/8 := by decide +kernel

theorem after_burn : miss < 1/10^16 := by decide +kernel

theorem equal_baths : (1:ℚ) - (64/120)/2 = 11/15 ∧
    (11/15:ℚ)^200 < 1/10^26 := by decide +kernel

-- A hot and a cold two-state wire exchange their contents. Only the
-- occupations 10 and 01 contribute, with opposite signs.
theorem net (a b : ℚ) : a*(1-b) - (1-a)*b = a-b := by ring

theorem current : (2/5:ℚ) - 1/15 = 1/3 := by norm_num

theorem partial_cost (k : ℕ) (hk : 0 < k) (r : ℚ) (hr : 0 < r) :
    0 < k*r/3 := by positivity

-- On paths with acquisition and retention these bound the sum of
-- conditional means. They are not expectations conditioned on success.
theorem active_centre :
    (burn*(64/120) + H*err + H*4/2048)/3 < 115000000 := by decide +kernel

theorem off_centre : H*(1/160 - err)/3 > 208000000 := by decide +kernel

theorem tails : 2*15000000^2/(10^2*H) = 45 ∧
    2*8000000^2/(2^2*H) = 320 ∧ (3/8:ℚ)^45 < 1/10^19 ∧
    miss + 2*(3/8)^45 < 1/10^15 := by decide +kernel

-- The extra heat is affine in r when the meter does not feed back.
def saving (off changes contacts r : ℚ) := (off - changes - contacts*r)/3

theorem break_even (off changes contacts r : ℚ) (hk : 0 < contacts) :
    0 < saving off changes contacts r ↔ r < (off-changes)/contacts := by
  rw [lt_div_iff₀ hk]
  unfold saving
  constructor <;> intro h <;> nlinarith

theorem open_rate :
    (198:ℚ)/10000 < 39671746953/(2000*10^9) - 2000*err ∧
    (201725579889:ℚ)/(2000*10^9) + 2000*err < 101/1000 := by decide +kernel

theorem active_rates :
    (burn/H)*(64/120) + err + miss < 15/10000 ∧
    (398:ℚ)/100 < 4*(1-burn/H)*(1-miss) := by decide +kernel

theorem price_bracket (off changes contacts : ℚ)
    (h1 : 198/10000 < off) (h2 : off < 101/1000)
    (h3 : 0 ≤ changes) (h4 : changes < 15/10000)
    (h5 : 398/100 < contacts) (h6 : contacts ≤ 4) :
    1/220 < (off-changes)/contacts ∧ (off-changes)/contacts < 1/39 := by
  have hp : 0 < contacts := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem safe_revenue (off changes contacts : ℚ)
    (h1 : 198/10000 < off) (h4 : changes < 15/10000) (h6 : contacts ≤ 4) :
    500000000 < H*saving off changes contacts (1/2048) := by
  unfold H saving
  linarith

-- The learned fifth output is one bit. Its next four values under a
-- common continuation of zero writes determine the whole recent word.
def putZero (x : Word) : Word := (false,x.1,x.2.1,x.2.2.1)

def trace4 (x : Word) : Word :=
  (!(parity x), !(parity (putZero x)), !(parity (putZero (putZero x))),
   !(parity (putZero (putZero (putZero x)))))

def reconstruct (p : Word) : Word :=
  (!p.2.2.2, p.2.2.1 ^^ p.2.2.2, p.2.1 ^^ p.2.2.1, p.1 ^^ p.2.1)

theorem trace_recovers (x : Word) : reconstruct (trace4 x) = x := by
  revert x
  decide +kernel

theorem trace_unique : Function.Injective trace4 :=
  Function.LeftInverse.injective trace_recovers

theorem memory_cost {S : Type} [Fintype S] (encode : Word → S)
    (out : S → Bool) (stepZero : S → S)
    (works : ∀ x,
      let s := encode x
      (out s, out (stepZero s), out (stepZero (stepZero s)),
       out (stepZero (stepZero (stepZero s)))) = trace4 x) :
    16 ≤ Fintype.card S := by
  have inj : Function.Injective encode := by
    intro x y h
    apply trace_unique
    rw [← works x, ← works y, h]
  have wc : Fintype.card Word = 16 := by decide
  rw [← wc]
  exact Fintype.card_le_of_injective encode inj

-- A common fresh word can keep the parity constraint while agreeing
-- with the desired fifth output on only half the inputs.
theorem fresh_control (x : Word) :
    (Finset.univ.filter (fun u : Word => (!(parity u)) = !(parity x))).card = 8 := by
  revert x
  decide +kernel

end DeepThought.FourContacts
