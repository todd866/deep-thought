import ControlBudget
import ControlReplay
namespace DeepThought.ControlBranches
open DeepThought.ControlBudget DeepThought.ControlReplay
variable {k : Nat}

theorem exhaustive (w : Word k) : w ∈ words k := by
  induction k with
  | zero =>
    have e : w = fun _ => false := funext fun i => Fin.elim0 i
    simp [words,e]
  | succ n ih =>
    let t : Word n := fun j => w j.succ
    have e : prepend (w 0) t = w := by
      funext i
      cases i using Fin.cases <;> simp [prepend,t]
    rw [words,List.mem_append]
    cases h : w 0
    · left; exact List.mem_map.mpr ⟨t,ih t,by rwa [h] at e⟩
    · right; exact List.mem_map.mpr ⟨t,ih t,by rwa [h] at e⟩

def cost (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * cost k n + k

theorem closed (k n : Nat) : cost k n + k = 2^n * k := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,← ih]
    omega

def Fits (x : Tape) (P : Nat) (w : Word k) :=
  ∃ b, 2*b+k ≤ P ∧ (∀ j, j < b → x (P-b+j) = x j) ∧
    ∀ j : Fin k, x (b+j.val) = w j

-- Copy the old word at both ends and insert the new continuation.
theorem nest (ws : List (Word k)) (P : Nat) (big : cost k ws.length ≤ P) :
    ∃ x : Tape, ∀ w ∈ ws, Fits x P w := by
  induction ws generalizing P with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons w ws ih =>
    let n := cost k ws.length
    have h : 2*n+k ≤ P := by simpa [n,cost] using big
    obtain ⟨x,old⟩ := ih n (Nat.le_refl _)
    let y : Tape := fun i => if _lt : i < n then x i else
      if e : i < n+k then w ⟨i-n,by omega⟩ else x (i-(P-n))
    have left (i : Nat) (hi : i < n) : y i = x i := by simp [y,hi]
    have right (i : Nat) (hi : i < n) : y (P-n+i) = x i := by
      simp [y,show ¬ P-n+i < n by omega,show ¬ P-n+i < n+k by omega]
    refine ⟨y,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨n,h,fun j hj => (right j hj).trans (left j hj).symm,?_⟩
      intro j
      simp [y,show ¬ n+j.val < n by omega,show n+j.val < n+k by omega]
    · obtain ⟨b,u,r,s⟩ := old v hv
      refine ⟨b,by omega,?_,?_⟩
      · intro j hj
        rw [show P-b+j = P-n+(n-b+j) by omega,right _ (by omega),left j (by omega),r j hj]
      · intro j
        rw [left _ (by omega),s j]

theorem allFutures (P k : Nat) (pos : 0 < k) (big : cost k (2^k) ≤ P) :
    ∃ x : Tape, ∀ w : Word k, ∃ h, Bounded h P ∧ First h P = First x P ∧ Next h P k = w := by
  obtain ⟨x,all⟩ := nest (words k) P (by rw [(countWords k).1]; exact big)
  refine ⟨x,fun w => ?_⟩
  obtain ⟨b,u,r,s⟩ := all w (exhaustive w)
  let p := P-b
  have ep : P = b+p := by unfold p; omega
  refine ⟨fun j => x (j%p),⟨p,by omega,by omega,fun j => by simp⟩,?_,?_⟩
  · funext j
    change x (j.val%p) = x j.val
    by_cases low : j.val < p
    · rw [Nat.mod_eq_of_lt low]
    · have z := r (j.val-p) (by omega)
      rw [show P-b+(j.val-p) = j.val by unfold p at *; omega] at z
      rw [show j.val%p = j.val-p by
        calc
          _ = (j.val-p+p)%p := by rw [Nat.sub_add_cancel (by omega)]
          _ = _ := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]]
      exact z.symm
  · funext j
    change x ((P+j.val)%p) = w j
    rw [show P+j.val = b+j.val+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),s j]

-- Choose a period-P background to produce the ambiguous prefix under control.
private theorem matchPrefix (p : Policy) (x : Tape) (P : Nat) (hp : 0 < P) :
    ∃ t, Bounded t P ∧ First (run (fun _ => true) p t) P = First x P := by
  let f := recover (fun _ => true) p x
  let t := fun j => f (j%P)
  refine ⟨t,⟨P,hp,by omega,fun j => by simp [t]⟩,?_⟩
  have e (j : Nat) (hj : j < P) : run (fun _ => true) p t j = x j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have eq : (fun i : Fin j => run (fun _ => true) p t i.val) = (fun i => x i.val) :=
        funext fun i => ih i.val i.isLt (Nat.lt_trans i.isLt hj)
      have v : t j = f j := by unfold t; rw [Nat.mod_eq_of_lt hj]
      rw [run,v,eq]
      change ((x j ^^ (true && act p x j)) ^^ (true && act p x j)) = x j
      cases x j <;> cases act p x j <;> rfl
  exact funext fun i => e i.val i.isLt

theorem adaptiveCollision (P k : Nat) (hp : 0 < P) (pos : 0 < k)
    (big : cost k (2^k) ≤ P) (p : Policy) :
    ∃ h t, Bounded h P ∧ Bounded t P ∧
      ∀ j, j < P+k → run (fun _ => false) p h j = run (fun _ => true) p t j := by
  obtain ⟨x,univ⟩ := allFutures P k pos big
  obtain ⟨t,bt,pre⟩ := matchPrefix p x P hp
  obtain ⟨h,bh,e,u⟩ := univ (Next (run (fun _ => true) p t) P k)
  refine ⟨h,t,bh,bt,fun j hj => ?_⟩
  have z : run (fun _ => false) p h j = h j := by rw [run]; simp
  rw [z]
  by_cases first : j < P
  · exact congrFun (e.trans pre.symm) ⟨j,first⟩
  · have v := congrFun u ⟨j-P,by omega⟩
    simpa only [Next,Nat.add_sub_of_le (show P ≤ j by omega)] using v
end DeepThought.ControlBranches
