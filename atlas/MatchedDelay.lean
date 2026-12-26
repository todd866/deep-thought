import DiagonalRead
import TwoMarks
namespace DeepThought.MatchedDelay
open DeepThought.TritRelay DeepThought.RelayStream DeepThought.DiagonalRead
open DeepThought.TwoMarks DeepThought.MidpointClock Real

def ref (i : ℕ) : T := if i%2 = 0 then 0 else 2

theorem background : Path (fun _ t => ref t) := by
  intro i t
  change ref (t+1) = next (wire (ref t)) (ref t)
  by_cases h : t%2 = 0
  · rw [ref, ite_eq_right (by omega), ref, ite_eq_left h]; rfl
  · rw [ref, ite_eq_left (by omega), ref, ite_eq_right h]; rfl

def code (i : ℕ) (x : T) : Digit := if x = ref i then 0 else if x = 1 then 2 else 1

theorem labels (i : ℕ) (x : T) :
    (code i x = 0 ↔ x = ref i) ∧ (code i x = 2 ↔ x = 1) := by
  unfold code ref
  split_ifs <;> simp_all

def scan (x : ℕ → ℕ → T) (n t : ℕ) : List Digit :=
  List.ofFn (fun i : Fin (n+1) => code i (x i (t+i)))

theorem read_marks (x : ℕ → ℕ → T) (hx : Path x) (n t : ℕ) :
    let v := (dial (n+1) (scan x n t)).val
    (v = 0 ↔ ∀ i, i ≤ n → x i t = 0) ∧
    (v = 2*(n+1) ↔ ∀ i, i ≤ n → x i t = 1) := by
  have p : Path (fun i j => x i (t+j)) := by
    intro i j
    simp only [← Nat.add_assoc]
    exact hx i (t+j)
  have len : (scan x n t).length = n+1 := List.length_ofFn
  have a := endpoints (scan x n t)
  rw [len] at a
  dsimp only
  rw [decode _ len, a.1, a.2]
  have z := triangle p background n
  have u := agreement p n
  simp only [Nat.add_zero, show ref 0 = 0 from rfl] at z u
  rw [← z, ← u]
  simp [scan, List.mem_ofFn, (labels _ _).1, (labels _ _).2, Fin.forall_iff]
  constructor <;> constructor
  · rintro ⟨b,c⟩ i hi
    cases i with
    | zero => simpa using b
    | succ i => exact c i (by omega)
  · intro e; exact ⟨by simpa using e 0 (by omega), fun i hi => e (i+1) (by omega)⟩
  · rintro ⟨b,c⟩ i hi
    cases i with
    | zero => simpa using b
    | succ i => exact c i (by omega)
  · intro e; exact ⟨by simpa using e 0 (by omega), fun i hi => e (i+1) (by omega)⟩

theorem pair (n : ℕ) :
    (dial (n+1) (scan fromZero n 0)).val = 0 ∧
    (dial (n+1) (scan fromZero n (L n/2))).val = 2*(n+1) :=
  ⟨(read_marks _ (fun i j => (local_rule i j).2) n 0).1.mpr (fun i _ => launch i),
   (read_marks _ (fun i j => (local_rule i j).2) n _).2.mpr (finite_hit n)⟩

theorem arrivals (n d : ℕ) (hd : 1 < d) (h : d ∣ L n) (a : ℝ) :
    Function.Injective (fun s =>
      (DriftingRecord.record (a + n*π/d) s,
       DriftingRecord.record (a + ↑(L n/2+n:ℕ)*π/d) s)) := by
  rw [show a + ↑(L n/2+n:ℕ)*π/d = a + n*π/d + ↑(L n/2:ℕ)*π/d by push_cast; ring]
  exact recover (Odd.pow (by decide : Odd 3) : Odd (L n)) hd h _

end DeepThought.MatchedDelay
