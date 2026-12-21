import OddPaths
namespace DeepThought.OddFibres
open ClockEcho.HistoryOdd DeepThought.OddRoots DeepThought.OddSuspension DeepThought.OddPaths
noncomputable section

abbrev Bits := ℕ → Bool
def depth (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => depth k n + 2 * period (depth k n) + 1
def weight (k n : ℕ) := period (depth k n)
def digit (u : Bits) (n : ℕ) := u (Nat.unpair n).1
def acc (k : ℕ) (u : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc k u n + if digit u n then weight k n else 0

theorem depthBound (k n : ℕ) : n ≤ depth k n := by
  induction n with
  | zero => simp
  | succ n ih => rw [depth]; omega

theorem gap (k n : ℕ) : 4 * weight k n + 1 ≤ weight k (n+1) := by
  unfold weight
  rw [depth]
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (period
    (depth k n + 2 * period (depth k n) + 1))))
    (Nat.dvd_lcm_right (period (depth k n + 2 * period (depth k n)))
      (2*(depth k n + 2 * period (depth k n))+1))
  omega

theorem bounds (k n : ℕ) (u : Bits) :
    n < weight k n ∧ 2 * acc k u n < weight k n := by
  induction n with
  | zero =>
    have a : 0 < weight k 0 := Nat.pos_of_ne_zero (NeZero.ne (period _))
    simp [acc,a]
  | succ n ih =>
    have a := gap k n
    rw [acc]
    split <;> omega

theorem stable (k : ℕ) (u : Bits) {i n m : ℕ} (hi : i ≤ depth k n) (h : n ≤ m) :
    (acc k u m : C i) = ↑(acc k u n) := by
  suffices a : i ≤ depth k m ∧ (acc k u m : C i) = ↑(acc k u n) from a.2
  induction h with
  | refl => exact ⟨hi,rfl⟩
  | @step m _ ih =>
    constructor
    · rw [depth]; omega
    · have z : (weight k m : C i) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (grows ih.1)
      rw [acc,Nat.cast_add,ih.2]
      split <;> simp [z]

def hidden (k : ℕ) (u : Bits) : X :=
  ⟨fun i => ↑(acc k u i),by
    intro i j h
    rw [map_natCast]
    exact stable k u (depthBound k i) h⟩

def encode (x : X) (k : ℕ) (u : Bits) := shift (hidden k u) x

theorem readDepth (x : X) (k n : ℕ) (u : Bits) :
    (encode x k u).atLevel (depth k n) =
    x.atLevel (depth k n) + ↑(acc k u n) :=
  congrArg (x.atLevel (depth k n) + ·) (stable k u le_rfl (depthBound k n))

theorem unchanged (x : X) (k : ℕ) (u : Bits) : (encode x k u).atLevel k = x.atLevel k := by
  have h := readDepth x k 0 u
  rw [acc,Nat.cast_zero,add_zero] at h
  exact h

theorem recover (x : X) (k n : ℕ) (u v : Bits)
    (e : (encode x k u).atLevel (depth k n) = (encode x k v).atLevel (depth k n)) :
    acc k u n = acc k v n := by
  rw [readDepth,readDepth,add_right_inj,ZMod.natCast_eq_natCast_iff'] at e
  have a : acc k u n < period (depth k n) := by change _ < weight k n; have := bounds k n u; omega
  have b : acc k v n < period (depth k n) := by change _ < weight k n; have := bounds k n v; omega
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at e

theorem eventual (x : X) (k : ℕ) (u v : Bits) (m : ℤ)
    (h : shift (offset m) (encode x k u) = encode x k v)
    (n : ℕ) (large : 2*m.natAbs ≤ n) :
    (acc k u n : ℤ) + m = acc k v n := by
  have a := congrArg (fun z : X => z.atLevel (depth k n)) h
  change (encode x k u).atLevel (depth k n) + (m : C (depth k n)) =
    (encode x k v).atLevel (depth k n) at a
  rw [readDepth,readDepth,add_assoc,add_right_inj] at a
  have d : (weight k n : ℤ) ∣ (acc k u n : ℤ) + m - acc k v n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr a
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
  rw [Int.natAbs_natCast]
  have b := bounds k n u
  have c := bounds k n v
  omega

theorem separate (x : X) (k : ℕ) (u v : Bits) :
    Joined (mark (encode x k u)) (mark (encode x k v)) ↔ u = v := by
  constructor
  · rw [between]
    rintro ⟨m,h⟩
    funext i
    let n := Nat.pair i (2*m.natAbs)
    have a : 2*m.natAbs ≤ n := Nat.right_le_pair _ _
    have e := eventual x k u v m h n a
    have f := eventual x k u v m h (n+1) (by omega)
    have p : (Nat.unpair n).1 = i := by simp [n]
    simp only [acc,digit,p] at f
    have b := bounds k n u
    cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at f ⊢ <;> omega
  · rintro rfl; exact Joined.refl _
theorem finiteInput (x : X) (k i : ℕ) (u v : Bits) (h : ∀ j < i, u j = v j) :
    (encode x k u).atLevel i = (encode x k v).atLevel i := by
  have a : acc k u i = acc k v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [acc, digit, ih (fun j hj => h j (by omega)),
        h _ (Nat.lt_succ_of_le (Nat.unpair_left_le i))]
      rfl
  change x.atLevel i + ↑(acc k u i) = x.atLevel i + ↑(acc k v i)
  rw [a]

theorem finiteRead (x : X) (k i : ℕ) :
    ∃ j, ∀ u v : Bits, (encode x k u).atLevel j = (encode x k v).atLevel j → u i = v i := by
  let n := Nat.pair i 0
  refine ⟨depth k (n+1),fun u v h => ?_⟩
  have a := recover x k (n+1) u v h
  have d : depth k n ≤ depth k (n+1) := by rw [depth]; omega
  have e := recover x k n u v (by
    rw [← (encode x k u).coherent d,← (encode x k v).coherent d,h])
  have p : (Nat.unpair n).1 = i := by simp [n]
  simp only [acc,digit,p,e,add_right_inj] at a
  have b := bounds k n u
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at a ⊢ <;> omega

theorem sameMovie (x : X) (k : ℕ) (u : Bits) (t : ℝ) (i : ℕ) (h : i ≤ k) :
    (flow t (mark (encode x k u))).val i = (flow t (mark x)).val i := by
  have e : (encode x k u).atLevel i = x.atLevel i := by
    rw [← (encode x k u).coherent h,unchanged,x.coherent]
  change ZMod.toAddCircle ((encode x k u).atLevel i) + drift t i =
    ZMod.toAddCircle (x.atLevel i) + drift t i
  rw [e]
theorem diagonal (x : X) (k : ℕ) (seeds : ℕ → Y) :
    ∃ y : X, (∀ t : ℝ, ∀ i ≤ k, (flow t (mark y)).val i = (flow t (mark x)).val i) ∧
      ∀ n, ¬ Joined (seeds n) (mark y) := by
  classical
  let bit : Bits := fun n => if ∃ u : Bits, Joined (seeds n) (mark (encode x k u)) ∧
    u n = false then true else false
  refine ⟨encode x k bit,sameMovie x k bit,?_⟩
  intro n h
  by_cases a : ∃ u : Bits, Joined (seeds n) (mark (encode x k u)) ∧ u n = false
  · have e : bit n = true := if_pos a
    obtain ⟨u,hu,b⟩ := a
    have w := (separate x k u bit).mp (hu.symm.trans h)
    rw [w,e] at b
    contradiction
  · exact a ⟨bit,h,if_neg a⟩
end
end DeepThought.OddFibres
