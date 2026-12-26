import LapProgram
namespace DeepThought.LapSource
open Function DeepThought.LapProgram DeepThought.JitterWidth
variable {S : Type} {L w M : ℕ}

abbrev Stream := ℕ → Bool
def push (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n+1 => s n

def pop (s : Stream) : Stream := fun n => s (n+1)

theorem rebuild (s : Stream) : push (s 0) (pop s) = s := by
  funext n
  cases n <;> rfl

abbrev Whole (S : Type) := Stream × Stream × S

-- The head under the reader moves to the past. Only that head selects the gate.
def tick (g : Bool → Equiv.Perm S) : Equiv.Perm (Whole S) where
  toFun x := (push (x.2.1 0) x.1,pop x.2.1,g (x.2.1 0) x.2.2)
  invFun x := (pop x.1,push (x.1 0) x.2.1,(g (x.1 0)).symm x.2.2)
  left_inv := by
    rintro ⟨a,b,x⟩
    change (a,push (b 0) (pop b),(g (b 0)).symm (g (b 0) x)) = _
    rw [rebuild,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨a,b,x⟩
    change (push (a 0) (pop a),b,g (a 0) ((g (a 0)).symm x)) = _
    rw [rebuild,Equiv.apply_symm_apply]

theorem segment (g : Bool → Equiv.Perm S) (b : Bool) (t : ℕ) (past future : Stream) (x : S) :
    (tick g)^[t] (past,(push b)^[t] future,x) =
    ((push b)^[t] past,future,(g b)^[t] x) := by
  induction t generalizing past x with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply (tick g),iterate_succ_apply' (push b) t future]
    change (tick g)^[t] (push b past,(push b)^[t] future,g b x) = _
    rw [ih,iterate_succ_apply,iterate_succ_apply]

def tape (a : Fin w) (s : Stream) :=
  (push false)^[a.val] ((push true)^[w] ((push false)^[w-a.val] s))

def save (a : Fin w) (s : Stream) :=
  (push false)^[w-a.val] ((push true)^[w] ((push false)^[a.val] s))

theorem lap (g : Bool → Equiv.Perm S) (a : Fin w) (past future : Stream) (x : S) :
    (tick g)^[w+w] (past,tape a future,x) =
    (save a past,future,advance (g false) (g true) w a.val (w+w) x) := by
  have eq : w-a.val+w+a.val = w+w := by omega
  calc
    _ = (tick g)^[w-a.val+w+a.val] (past,tape a future,x) := by rw [eq]
    _ = _ := by
      rw [iterate_add_apply,tape,segment,iterate_add_apply,segment,segment,save,advance,
        min_eq_left (by omega : w ≤ w+w-a.val),min_eq_left (by omega : a.val ≤ w+w),
        show w+w-(a.val+w) = w-a.val by omega]

noncomputable def controls (L w : ℕ) (g : ℕ → Equiv.Perm (Fin M)) :
    Bool → Equiv.Perm (State L w M)
  | false => U L w M
  | true => V L w g

theorem execute_tape (g : ℕ → Equiv.Perm (Fin M)) (code : List (Fin w))
    (past future : Stream) (x : State L w M) :
    (tick (controls L w g))^[(w+w)*code.length] (past,code.foldr tape future,x) =
      (code.foldl (fun s a => save a s) past,future,execute g code x) := by
  induction code generalizing past x with
  | nil => simp [execute]
  | cons a rest ih =>
    rw [List.length_cons,Nat.mul_succ,iterate_add_apply,List.foldr_cons,lap,
      List.foldl_cons,execute]
    exact ih _ _

theorem closed (hl : 2 ≤ L) (hm : 0 < M) (hw : 0 < w) (g : ℕ → Equiv.Perm (Fin M))
    (inv : ∀ a < w, Involutive (g a)) (odd : Odd w) (code : List (Fin w))
    (past future : Stream) {n : ℕ} {x : State L w M} (hx : Start n x) :
    let y := (tick (controls L w g))^[(w+w)*code.length] (past,code.foldr tape future,x)
    Start (n+code.length) y.2.2 ∧ y.2.2.2 = code.foldl (fun b a => g a.val b) x.2 := by
  rw [execute_tape]
  exact program hl hm hw g inv odd code hx

theorem source_floor [Fintype S] {n : ℕ} (emit : S → Fin n → Fin w)
    (cover : Surjective emit) : w^n ≤ Fintype.card S := by
  simpa using Fintype.card_le_of_surjective emit cover

end DeepThought.LapSource
