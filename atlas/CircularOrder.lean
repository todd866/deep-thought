import Interleaving
namespace DeepThought.CircularOrder
open FixedQueue FixedQueue.Op Interleaving

def mask (ops : List Op) := ops.map (fun op => decide (op = reply))
def frame (bs : List Bool) := true :: bs.reverse
def encode : List Bool → List Bool
  | [] => []
  | b::bs => b :: false :: (!b) :: encode bs

theorem size (bs : List Bool) : (encode bs).length = 3*bs.length := by
  induction bs <;> simp_all [encode]; omega

theorem append (a b : List Bool) : encode (a++b) = encode a ++ encode b := by
  induction a <;> simp_all [encode]

theorem faithful : Function.Injective encode := by
  intro x y
  induction x generalizing y with
  | nil => cases y <;> simp [encode]
  | cons a x ih =>
    cases y with
    | nil => simp [encode]
    | cons b y =>
      intro e
      rw [encode,encode] at e
      obtain ⟨rfl,t⟩ := List.cons.inj e
      rw [ih (List.cons.inj (List.cons.inj t).2).2]

theorem physical (bs : List Bool) : mask (plan bs) = (encode (frame bs)).rotate 1 := by
  have aux : mask (Interleaving.start bs) = [false,false] ++ encode bs.reverse := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      unfold mask at *
      rw [Interleaving.start,List.map_append,ih,List.reverse_cons,append,List.append_assoc]
      cases b <;> rfl
  unfold mask at *
  rw [plan,List.map_append,aux,frame,encode,List.rotate_cons_succ,List.rotate_zero]
  rfl

theorem align (bs : List Bool) (k : Nat) :
    (encode bs).rotate (3*k) = encode (bs.rotate k) := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp [encode]
    | cons b bs =>
      rw [List.rotate_cons_succ,show 3*(k+1) = 3+3*k by omega,← List.rotate_rotate]
      rw [show (encode (b::bs)).rotate 3 = encode (bs ++ [b]) by
        rw [append]; exact List.rotate_append_length_eq (encode [b]) (encode bs)]
      exact ih _

theorem impossible (bs ys : List Bool) (k : Nat) :
    (encode bs).rotate (3*k+1) ≠ encode (frame ys) := by
  rw [← List.rotate_rotate,align]
  cases bs.rotate k with
  | nil => simp [encode,frame]
  | cons a as =>
    rw [encode,List.rotate_cons_succ,List.rotate_zero,frame,encode]
    simp

theorem phase (x y : List Bool) (t : Nat)
    (e : (encode (frame x)).rotate t = encode (frame y)) : 3 ∣ t := by
  let n := (encode (frame x)).length
  have len : n = 3*(x.length+1) := by simp [n,size,frame]
  have f : (encode (frame y)).rotate (n*(t+1)-t) = encode (frame x) := by
    rw [← e,List.rotate_rotate,Nat.add_sub_of_le (by
      have := Nat.mul_le_mul_right (t+1) (show 1 ≤ n by omega)
      omega)]
    rw [← List.rotate_mod,show (n*(t+1)) % (encode (frame x)).length = 0 from
      Nat.mul_mod_right _ _, List.rotate_zero]
  by_cases h : t % 3 = 1
  · exact (impossible (frame x) y (t/3) (by rwa [show 3*(t/3)+1=t by omega])).elim
  have hn : n*(t+1) = 3*((x.length+1)*(t+1)) := by rw [len,Nat.mul_assoc]
  have lo := Nat.mul_le_mul_right (t+1) (show 1 ≤ n by omega)
  by_contra h
  exact impossible (frame y) x ((n*(t+1)-t)/3) (by
    rw [show 3*((n*(t+1)-t)/3)+1 = n*(t+1)-t by omega]; exact f)

theorem cancel_one (x y : List Bool) : x.rotate 1 = y.rotate 1 ↔ x = y := by
  constructor
  · intro e
    have len := congrArg List.length e
    simp at len
    cases x with
    | nil => simpa using e
    | cons b bs =>
      have r := congrArg (fun l : List Bool => l.rotate bs.length) e
      simp only [List.rotate_rotate] at r
      rw [show 1+bs.length = (b::bs).length by simp [Nat.add_comm],List.rotate_length,
        len,List.rotate_length] at r
      exact r
  · exact fun e => congrArg (fun l => List.rotate l 1) e

theorem classify (x y : List Bool) (t : Nat) :
    (mask (plan x)).rotate t = mask (plan y) ↔
      ∃ k, t = 3*k ∧ (frame x).rotate k = frame y := by
  rw [physical,physical,List.rotate_rotate,Nat.add_comm 1,← List.rotate_rotate,cancel_one]
  constructor
  · intro e
    obtain ⟨k,rfl⟩ := phase x y t e
    rw [align] at e
    exact ⟨k,rfl,faithful e⟩
  · rintro ⟨k,rfl,eq⟩
    rw [align,eq]

theorem all_frames (word : List Bool) (h : true ∈ word) :
    ∃ bs k, word.rotate k = frame bs ∧ bs.length+1 = word.length := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨(r++l).reverse,l.length,by rw [List.rotate_append_length_eq]; simp [frame],
    by simp; omega⟩

theorem ambiguity :
    (mask (plan [false,true])).rotate 3 = mask (plan [true,false]) := by decide

end DeepThought.CircularOrder
