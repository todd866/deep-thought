import TritRelay
import DriftingRecord
namespace DeepThought.TritInduction
open DeepThought.TritRelay

-- Shiraishi and Takesue (2025), Type 1, with control 2.
inductive Tiles : List T → Prop where
  | nil : Tiles []
  | a {w} : Tiles w → Tiles (1 :: 1 :: w)
  | b {w} : Tiles w → Tiles (2 :: 0 :: w)

def play : List T → T → List T
  | [], _ => []
  | i :: w, x => let y := next (wire i) x; y :: play w y

def stop : List T → T → T
  | [], x => x
  | i :: w, x => stop w (next (wire i) x)

def grow (w : List T) :=
  play w 1 ++ (2 :: (play w 2 ++ [0])) ++ play w 0

theorem join {u v} (h : Tiles u) (g : Tiles v) : Tiles (u ++ v) := by
  induction h with
  | nil => exact g
  | a _ ih => exact .a ih
  | b _ ih => exact .b ih

theorem lengths (w : List T) (x : T) : (play w x).length = w.length := by
  induction w generalizing x <;> simp [play, *]

theorem append_play (u v : List T) (x : T) :
    play (u ++ v) x = play u x ++ play v (stop u x) := by
  induction u generalizing x <;> simp [play, stop, *]

theorem append_stop (u v : List T) (x : T) :
    stop (u ++ v) x = stop v (stop u x) := by
  induction u generalizing x <;> simp [stop, *]

@[simp] private lemma s00 : next (wire 0) 0 = 2 := rfl
@[simp] private lemma s01 : next (wire 0) 1 = 1 := rfl
@[simp] private lemma s02 : next (wire 0) 2 = 0 := rfl
@[simp] private lemma s10 : next (wire 1) 0 = 2 := rfl
@[simp] private lemma s11 : next (wire 1) 1 = 1 := rfl
@[simp] private lemma s12 : next (wire 1) 2 = 0 := rfl
@[simp] private lemma s20 : next (wire 2) 0 = 1 := rfl
@[simp] private lemma s21 : next (wire 2) 1 = 2 := rfl
@[simp] private lemma s22 : next (wire 2) 2 = 0 := rfl

theorem shape {w} (h : Tiles w) :
    Tiles (play w 0) ∧ Tiles (play w 1) ∧ Tiles (2 :: (play w 2 ++ [0])) ∧
    (play w 0).count 2 + (play w 1).count 2 + (play w 2).count 2 = w.length ∧
    w.length % 2 = 0 := by
  induction h with
  | nil => exact ⟨.nil, .nil, .b .nil, rfl, rfl⟩
  | a _ ih =>
    simp only [play, s10, s12, s11, List.cons_append]
    refine ⟨.b ih.1, .a ih.2.1, .b ih.2.2.1, ?_, ?_⟩ <;>
      simp <;> omega
  | b _ ih =>
    simp only [play, s20, s21, s22, s00, s01, s02, List.cons_append]
    refine ⟨.a ih.2.1, .b ih.1, .b ih.2.2.1, ?_, ?_⟩ <;>
      simp <;> omega

theorem action {w} (h : Tiles w) :
    stop w 2 = 2 ∧
    (stop w 0, stop w 1) = if w.count 2 % 2 = 1 then (1,0) else (0,1) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | a _ ih => simpa [stop, List.count_cons] using ih
  | b _ ih =>
    simp [stop, ih.1]
    have e := ih.2
    split at e <;> split <;> simp_all <;> omega

theorem growing {w} (h : Tiles w) :
    Tiles (grow w) ∧ (grow w).count 2 % 2 = 1 ∧
    (grow w).length + 1 = 3 * (w.length + 1) := by
  obtain ⟨a,b,c,d,e⟩ := shape h
  refine ⟨join (join b c) a, ?_, ?_⟩ <;>
    simp [grow, lengths] <;> omega

def stage : ℕ → List T
  | 0 => [2,0]
  | n+1 => grow (stage n)

def signal (n : ℕ) := stage n ++ [1]

theorem invariant (n : ℕ) :
    Tiles (stage n) ∧ (stage n).count 2 % 2 = 1 ∧ (signal n).length = 3^(n+1) := by
  induction n with
  | zero => exact ⟨.b .nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := growing ih.1
    refine ⟨a,b,?_⟩
    have eq := ih.2.2
    simp only [signal, List.length_append, List.length_singleton] at eq ⊢
    rw [stage, c, eq, pow_succ 3 (n+1), Nat.mul_comm]

theorem endpoints (n : ℕ) :
    stop (stage n) 2 = 2 ∧ stop (stage n) 0 = 1 ∧ stop (stage n) 1 = 0 := by
  have h := action (invariant n).1
  simpa [(invariant n).2.1] using h

theorem rotation (n : ℕ) :
    stop (signal n) 1 = 2 ∧ stop (signal n) 2 = 0 ∧ stop (signal n) 0 = 1 := by
  obtain ⟨a,b,c⟩ := endpoints n
  simp [signal, append_stop, stop, a,b,c]

theorem relay (n : ℕ) :
    play (signal n ++ signal n ++ signal n) 1 = signal (n+1) := by
  obtain ⟨a,b,c⟩ := rotation n
  obtain ⟨d,e,f⟩ := endpoints n
  simp only [append_play, append_stop, a,b]
  simp [signal, stage, grow, append_play, play, d,e,f]

open Real DeepThought.DriftingRecord

-- A display sampled only once per cycle. The hidden pair turns by π / 3^q per tick.
noncomputable def angle (n q : ℕ) : ℝ :=
  (signal n).length * π / (3:ℝ)^q

theorem below (n q : ℕ) (h : n+1 < q) :
    Function.Injective (fun s => (record 0 s, record (angle n q) s)) := by
  rw [two_views, sub_zero]
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angle
    rw [(invariant n).2.2]
    positivity
  · unfold angle
    rw [(invariant n).2.2, div_lt_iff₀ (by positivity), mul_comm π]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    push_cast
    exact pow_lt_pow_right₀ (by norm_num) h

theorem blind (n q : ℕ) (h : q ≤ n+1) (k : ℕ) (s : Carrier) :
    sample (k * angle n q) s = s.z * cos (k * angle n q) := by
  have e : (k:ℝ) * angle n q = ↑(k * 3^(n+1-q) : ℕ) * π := by
    unfold angle
    rw [(invariant n).2.2]
    push_cast
    conv_lhs => rw [show (3:ℝ)^(n+1) = 3^(n+1-q) * 3^q by
      rw [← pow_add, Nat.sub_add_cancel h]]
    field_simp
  rw [e, alias_forever]

theorem history (n q : ℕ) :
    Function.Injective (fun s : Carrier => fun k : ℕ => record (k * angle n q) s)
      ↔ n+1 < q := by
  constructor
  · intro inj
    by_contra! h
    have e : (⟨0,0,0,0⟩ : Carrier) = ⟨0,0,0,1⟩ := by
      apply inj
      funext k
      simp [record, blind n q h]
    have w := congrArg Carrier.w e
    norm_num at w
  · intro h s t e
    apply below n q h
    exact Prod.ext (by simpa using congrFun e 0) (by simpa using congrFun e 1)

end DeepThought.TritInduction
