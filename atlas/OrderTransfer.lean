import Interleaving
namespace DeepThought.OrderTransfer
open HiddenQueue FixedQueue FixedQueue.Op QueueBridge HistoryTag ReplyAddress Interleaving
noncomputable section

def turn {α : Type} : List α → List α
  | [] => []
  | x::xs => xs ++ [x]

def back {α : Type} (s : List α) := (turn s.reverse).reverse

theorem undo {α : Type} (s : List α) : back (turn s) = s := by
  cases s <;> simp [turn,back]

theorem redo {α : Type} (s : List α) : turn (back s) = s := by
  have e := congrArg List.reverse (undo s.reverse)
  simpa [back] using e

inductive Inst | fixed (op : Op) | first | middle | last
open Inst

def choose : Inst → Bool → Op
  | fixed op, _ => op
  | first, b => if b then reply else one
  | middle, b => if b then one else zero
  | last, b => if b then zero else reply

variable {d : Nat} (m : Device (List.Vector Bool d) Bool d)
abbrev Reg (d : Nat) := List.Vector Bool d
abbrev World (d : Nat) := List Inst × List Bool × Reg d

def move : Inst → Reg d → List Bool → List Bool
  | last, v, s => turn (tweak (v.toList[1]?.getD false) s)
  | _, _, s => s

def restore : Inst → Reg d → List Bool → List Bool
  | last, v, s => tweak (v.toList[1]?.getD false) (back s)
  | _, _, s => s

theorem cancel (i : Inst) (v : Reg d) (s : List Bool) :
    restore i v (move i v s) = s ∧ move i v (restore i v s) = s := by
  cases i <;> simp [restore,move,undo,redo,invol]

def current (c : List Inst) := c.headD (fixed zero)
def output (w : World d) := choose (current w.1) (w.2.1.headD false)

def tick (w : World d) : World d :=
  let v := command m (output w) w.2.2
  (turn w.1, move (current w.1) v w.2.1, v)

def untick (w : World d) : World d :=
  let c := back w.1
  let s := restore (current c) w.2.2 w.2.1
  (c, s, (command m (choose (current c) (s.headD false))).symm w.2.2)

theorem reversible (w : World d) :
    untick m (tick m w) = w ∧ tick m (untick m w) = w := by
  rcases w with ⟨c,s,v⟩
  simp [tick,untick,output,undo,redo,(cancel _ _ _).1,(cancel _ _ _).2]

def follows (w : World d) : List Op → World d → Prop
  | [], u => w = u
  | a::ops, u => output w = a ∧ follows (tick m w) ops u

theorem chain (w x y : World d) (p q : List Op)
    (a : follows m w p x) (b : follows m x q y) : follows m w (p++q) y := by
  induction p generalizing w with
  | nil => change w = x at a; subst w; exact b
  | cons o p ih => exact ⟨a.1,ih _ a.2⟩

theorem elapsed (w u : World d) (ops : List Op) (h : follows m w ops u) :
    (tick m)^[ops.length] w = u := by
  induction ops generalizing w with
  | nil => exact h
  | cons o ops ih => rw [List.length_cons,Function.iterate_succ_apply]; exact ih _ h.2

def trio := [first,middle,last]
def code : Nat → List Inst
  | 0 => [fixed one,fixed zero]
  | k+1 => code k ++ trio

def program (k : Nat) := code k ++ [fixed reply]

theorem transfer_bit (ha : Active m) (bs : List Bool) (b : Bool) (h : bs.length+4 ≤ d)
    (c : List Inst) (s : List Bool) :
    follows m (trio ++ c,b::s,pad d false (false::encode bs)) (part b)
      (c ++ trio,s ++ [false],pad d false (false::encode (b::bs))) := by
  have ok : agrees (pad d false (false::encode bs)) (some (bs.length+1,1,false::encode bs)) := by
    intro z o q e
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp [width]; omega
  have eq : exec m (pad d false (false::encode bs)) (part b) =
      pad d false (false::encode (b::bs)) :=
    (simulate m ha _ _ _ ok _ _ _ (stage d bs.length _ b (occupied bs) h)).2.2
  have get : ((pad d false (false::encode (b::bs))).toList[1]?).getD false = b := by
    rw [padded _ _ (by simp [width]; omega)]
    simp [encode]
  cases b <;> refine ⟨rfl,rfl,rfl,?_⟩
  all_goals
    simp only [follows,tick,output,trio,turn,List.cons_append,List.nil_append,
      current,List.headD_cons,choose,move,Bool.false_eq_true,ite_false,ite_true]
    simp [exec,part,command] at eq
    simp [command,eq,get,tweak]

theorem prefix_trace (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d)
    (c : List Inst) (s : List Bool) :
    follows m (code bs.length ++ c,bs.reverse ++ s,pad d false []) (Interleaving.start bs)
      (c ++ code bs.length,s ++ List.replicate bs.length false,pad d false (false::encode bs)) := by
  induction bs generalizing c s with
  | nil =>
    refine ⟨rfl,rfl,?_⟩
    change ((c ++ [fixed one]) ++ [fixed zero],s,m.W false (m.W true (pad d false []))) = _
    rw [ha.write _ _ (by simp; omega),ha.write _ _ (by simp; omega)]
    simp [code,encode]
  | cons b bs ih =>
    rw [Interleaving.start,List.length_cons,code,List.append_assoc,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    rw [List.length_cons] at h
    refine chain m _ _ _ _ _ (ih (by omega) (trio ++ c) (b::s)) ?_
    have t := transfer_bit m ha bs b h (c ++ code bs.length) (s ++ List.replicate bs.length false)
    rw [List.append_assoc, List.cons_append]
    rw [List.append_assoc c, List.append_assoc s, ← List.replicate_succ'] at t
    exact t

def initial (d : Nat) (bs : List Bool) : World d :=
  (program bs.length,bs.reverse,pad d false [])

def stored (d : Nat) (bs : List Bool) : World d :=
  (program bs.length,List.replicate bs.length false,pad d false (payload bs))

theorem trace (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d) :
    follows m (initial d bs) (plan bs) (stored d bs) := by
  have pre := prefix_trace m ha bs h [fixed reply] []
  simp only [List.append_nil,List.nil_append,List.singleton_append] at pre
  rw [plan]
  refine chain m _ _ _ _ _ pre ?_
  refine ⟨rfl,?_⟩
  change (program bs.length,List.replicate bs.length false,
    m.D true false (pad d false (false::encode bs))) = _
  rw [ha.reply _ _ _ (by rw [width]; omega) (occupied bs)]
  rfl

theorem transfer (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d) :
    (tick m)^[3*(bs.length+1)] (initial d bs) = stored d bs := by
  rw [← (observations bs).2.2]
  exact elapsed m _ _ _ (trace m ha bs h)

theorem rewind (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d) :
    (untick m)^[3*(bs.length+1)] (stored d bs) = initial d bs := by
  have inv : Function.LeftInverse (untick m) (tick m) := fun w => (reversible m w).1
  rw [← transfer m ha bs h]
  exact inv.iterate _ _

-- Any other deterministic source that reproduces all the traces needs this many starts.
theorem source_bound {S : Type} [Fintype S] (k : Nat) (seed : (Fin k → Bool) → S)
    (emit : S → List Op) (h : ∀ b, emit (seed b) = plan (List.ofFn b)) :
    2^k ≤ Fintype.card S := by
  have inj : Function.Injective seed := by
    intro b c e
    have eq := (h b).symm.trans ((congrArg emit e).trans (h c))
    apply List.ofFn_injective
    rw [← Interleaving.recover (List.ofFn b), eq, Interleaving.recover]
  simpa using Fintype.card_le_of_injective seed inj

theorem ones (k : Nat) : encode (List.replicate k true) = true :: List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,encode,ih,List.replicate_succ]; rfl

theorem blank_iff (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d) :
    (stored d bs).2.2 = pad d false [] ↔ bs = List.replicate bs.length true := by
  have blank : pad d false (payload (List.replicate bs.length true)) = pad d false [] := by
    apply List.Vector.toList_injective
    rw [padded _ _ (by rw [payload,size,width,List.length_replicate]; omega),
      padded _ _ (by simp),payload,ones]
    rw [show tweak true (true :: List.replicate bs.length false) = List.replicate (bs.length+1) false by rw [List.replicate_succ]; rfl, List.length_replicate]
    rw [← List.replicate_add,Nat.add_sub_of_le (by omega)]
    simp
  change pad d false (payload bs) = pad d false [] ↔ _
  constructor
  · intro e
    apply separation m ha bs _ (by simp) (by omega)
    rw [result m ha bs (by omega),result m ha _ (by simp; omega),e,blank]
  · intro e
    exact (congrArg (fun l => pad d false (payload l)) e).trans blank

theorem no_third_pass (ha : Active m) (bs : List Bool) (h : bs.length+3 ≤ d)
    (pos : 0 < bs.length) (blank : (stored d bs).2.2 = pad d false []) :
    ((tick m)^[3*(bs.length+1)] (stored d bs)).2.2 ≠ pad d false [] := by
  have next : stored d bs = initial d (List.replicate bs.length false) := by
    change pad d false (payload bs) = _ at blank
    simp [stored,initial,blank]
  rw [next]
  have t := transfer m ha (List.replicate bs.length false) (by simp; omega)
  rw [List.length_replicate] at t
  rw [t,ne_eq,blank_iff m ha _ (by simp; omega),List.length_replicate]
  cases e : bs.length with
  | zero => omega
  | succ k => simp [List.replicate_succ]

end
end DeepThought.OrderTransfer
