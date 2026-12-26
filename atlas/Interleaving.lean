import QueueBridge
namespace DeepThought.Interleaving
open HiddenQueue FixedQueue FixedQueue.Op QueueBridge HistoryTag ReplyAddress

def part : Bool → List Op
  | false => [one,zero,reply]
  | true => [reply,one,zero]

def start : List Bool → List Op
  | [] => [one,zero]
  | b::bs => start bs ++ part b

def plan (bs : List Bool) := start bs ++ [reply]

def writes (ops : List Op) := ops.filter (fun a => decide (a ≠ reply))

theorem observations (bs : List Bool) :
    writes (plan bs) = (List.replicate (bs.length+1) [one,zero]).flatten ∧
    (plan bs).count reply = bs.length+1 ∧ (plan bs).length = 3*(bs.length+1) := by
  have aux : writes (start bs) = (List.replicate (bs.length+1) [one,zero]).flatten ∧
      (start bs).count reply = bs.length ∧ (start bs).length = 3*bs.length+2 := by
    induction bs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons b bs ih =>
      obtain ⟨a,c,l⟩ := ih
      refine ⟨?_,?_,?_⟩
      · unfold writes at *
        rw [start, List.filter_append,a,List.length_cons]
        conv_rhs => rw [List.replicate_succ',List.flatten_append]
        cases b <;> rfl
      · rw [start,List.count_append,c]; cases b <;> rfl
      · cases b <;> simp [start,part,l] <;> omega
  obtain ⟨a,c,l⟩ := aux
  unfold writes at *
  rw [plan, List.filter_append, a, List.count_append, c, List.length_append, l]
  simp
  omega

theorem stage (d z : Nat) (s : List Bool) (b : Bool) (hn : s ≠ []) (h : z+4 ≤ d) :
    run d (some (z+1,1,false::s)) (part b) =
      some (z+2,1,false::b::tweak b s) := by
  cases s with
  | nil => contradiction
  | cons a s =>
    cases b <;> simp [run, part, step, tweak, show z+2 < d by omega,
      show z+1+2 < d by omega, show z+1 < d by omega]

theorem finish (d : Nat) (bs : List Bool) (h : bs.length+3 ≤ d) :
    run d (some (0,0,[])) (plan bs) = some (bs.length+1,0,payload bs) := by
  have aux : run d (some (0,0,[])) (start bs) =
      some (bs.length+1,1,false::encode bs) := by
    induction bs with
    | nil => simp [start, run, step, encode, show 0 < d by omega, show 1 < d by omega]
    | cons b bs ih =>
      rw [List.length_cons] at h
      rw [start,append_run, ih (by omega),stage _ _ _ _ (occupied bs) (by omega)]
      rfl
  rw [plan,append_run,aux,payload]
  have hn := occupied bs
  cases he : encode bs with
  | nil => contradiction
  | cons a s => simp [run,step,tweak]

def decode : List Bool → List Bool
  | _::_::b::rest => b :: decode rest
  | _ => []

theorem recover (bs : List Bool) : decode ((timing (plan bs)).drop 1) = bs := by
  have aux : decode (timing (start bs)) = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      unfold timing at *
      cases b <;> simpa [start,part,decode] using ih
  unfold timing at *
  simpa [plan] using aux

theorem same_register {d : Nat} (m : Device (List.Vector Bool d) Bool d)
    (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d) :
    exec m (pad d false []) (plan bs) = exec m (pad d false []) (schedule bs) := by
  have init : agrees (pad d false []) (some (0,0,[])) := by
    intro z o s e
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp
  rw [result m ha bs (by omega)]
  exact (simulate m ha _ _ _ init _ _ _ (finish d bs h)).2.2

end DeepThought.Interleaving
