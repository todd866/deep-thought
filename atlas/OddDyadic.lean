import OddRoots
namespace DeepThought.OddDyadic
open ClockEcho.HistoryOdd DeepThought.OddRoots
noncomputable section

def root (b : ℕ) := Classical.choose ((classify (2^b)).mpr ⟨b,rfl⟩)
def visit (x : X) (b m : ℕ) := (root b)^[m] x
def time (b m : ℕ) : ℝ := m / (2:ℝ)^b

theorem spec (b : ℕ) : Local (root b) ∧ (root b)^[2^b] = tick :=
  Classical.choose_spec ((classify (2^b)).mpr ⟨b,rfl⟩)

theorem formula (x : X) (b m i : ℕ) :
    (visit x b m).atLevel i =
      x.atLevel i + (m : C i) * (root b (orbit 0)).atLevel i := by
  obtain ⟨l,h⟩ := spec b
  have a := translation (root b) l (fun y => by
    rw [← h, ← Function.iterate_succ_apply' (root b) (2^b) y, Function.iterate_succ_apply])
  unfold visit
  conv_lhs => rw [a,iter]

theorem scaled (x : X) (b m i : ℕ) :
    (2:C i)^b * ((visit x b m).atLevel i - x.atLevel i) = (m:C i) := by
  have h := necessary _ _ (spec b).1 (spec b).2 i
  push_cast at h
  rw [formula,add_sub_cancel_left,mul_left_comm,h,mul_one]

theorem refineGrid (x : X) (b m : ℕ) : visit x (b+1) (2*m) = visit x b m := by
  ext i
  have a := scaled x (b+1) (2*m) i
  rw [Nat.cast_mul,Nat.cast_ofNat,← scaled x b m i, pow_succ',mul_assoc] at a
  have u : IsUnit (2:C i) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (period i)).mpr (DeepThought.OddSpectrum.oddPeriod i).coprime_two_left
  exact sub_left_inj.mp ((u.pow b).mul_left_cancel (u.mul_left_cancel a))

theorem exactBlock (x : X) (b s i : ℕ) (z : C i) :
    ∃! r : Fin (period i), (visit x b (s+r.val)).atLevel i = z := by
  let v : C i := (2:C i)^b * (z - x.atLevel i) - s
  have key (r : Fin (period i)) :
      (visit x b (s+r.val)).atLevel i = z ↔ (r.val : C i) = v := by
    have a := scaled x b (s+r.val) i
    rw [Nat.cast_add] at a
    have u : IsUnit (2:C i) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (period i)).mpr (DeepThought.OddSpectrum.oddPeriod i).coprime_two_left
    constructor
    · intro e
      unfold v
      rw [← e,a,add_sub_cancel_left]
    · intro e
      suffices w : (visit x b (s+r.val)).atLevel i - x.atLevel i = z - x.atLevel i from sub_left_inj.mp w
      apply (u.pow b).mul_left_cancel
      rw [a,e]
      unfold v
      abel
  refine ⟨⟨v.val,v.val_lt⟩,(key _).mpr (ZMod.natCast_zmod_val v),?_⟩
  intro r hr
  apply Fin.ext
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] using congrArg ZMod.val ((key r).mp hr)

theorem interval (x : X) (i : ℕ) (a c : ℝ) (ha : 0 ≤ a) (h : a < c) :
    ∃ b s : ℕ, (∀ r : Fin (period i), a < time b (s+r.val) ∧ time b (s+r.val) < c) ∧
      ∀ z : C i, ∃! r : Fin (period i), (visit x b (s+r.val)).atLevel i = z := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((period i : ℝ) / (c-a)) (by norm_num : (1:ℝ) < 2)
  have big := (div_lt_iff₀ (sub_pos.mpr h)).mp hb
  let s := ⌊a * 2^b⌋₊ + 1
  refine ⟨b,s,?_,exactBlock x b s i⟩
  intro r
  have q : (0:ℝ) < 2^b := by positivity
  unfold time s
  rw [lt_div_iff₀ q,div_lt_iff₀ q]
  push_cast
  have bound : (r.val:ℝ) + 1 ≤ period i := by exact_mod_cast r.isLt
  constructor
  · linarith [Nat.lt_floor_add_one (a * 2^b),Nat.cast_nonneg (α := ℝ) r.val]
  · nlinarith [Nat.floor_le (show 0 ≤ a * 2^b by positivity)]

-- Continuity of a real observation in the prefix topology.
def spatial (g : X → ℝ) := ∀ y ε, 0 < ε → ∃ i, ∀ z : X,
  z.atLevel i = y.atLevel i → |g z - g y| < ε

-- Right continuity at a single origin of dyadic time.
def temporal (g : X → ℝ) (x : X) := ∀ ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ b m, 0 < time b m → time b m < δ → |g (visit x b m) - g x| < ε

theorem rigidity (g : X → ℝ) (x : X) (hs : spatial g) (ht : temporal g x) (y : X) :
    g y = g x := by
  by_contra e
  have pos := half_pos (abs_pos.mpr (sub_ne_zero.mpr e))
  obtain ⟨i,hi⟩ := hs y _ pos
  obtain ⟨δ,d,hd⟩ := ht _ pos
  obtain ⟨b,s,window,all⟩ := interval x i 0 δ le_rfl d
  obtain ⟨r,hr,_⟩ := all (y.atLevel i)
  have a := hi _ hr
  have f := hd b _ (window r).1 (window r).2
  rw [abs_sub_comm] at a
  linarith [abs_sub_le (g y) (g (visit x b (s+r.val))) (g x)]
end
end DeepThought.OddDyadic
