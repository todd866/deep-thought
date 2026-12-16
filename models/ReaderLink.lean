import ReaderClock

/-! Transfer both the adaptive lower bound and its attaining decision
tree to actual measurements with one allowed false report. The read
location may depend on all earlier reports, including any false one. -/
namespace DeepThought.ReaderLink
open ReaderTree ReaderRetry ReaderBlocks ReaderClock ArrayClock
variable {n t : ℕ}

/-- For a physical reader, a branch selects only the site. The clock
fixes which of the three local questions is actually answered. -/
def Works (d : Equiv.Perm (Fin n)) (m : ℕ) :
    {t : ℕ} → ℕ → Tree n t → (State n → ℕ) → Prop
  | _, _, .leaf answer, cost => ∀ x, cost x ≤ 1 → x = (chart d m).symm answer
  | _, k, .branch q next, cost => ∀ bit, Works d m (k+1) (next bit)
      (fun x => cost x + miss bit (observed d m k q.site x))

def timed : {t : ℕ} → ℕ → Tree n t → Tree n t
  | _, _, .leaf answer => .leaf answer
  | _, k, .branch q next => .branch (probe q.site k) (fun b => timed (k+1) (next b))

theorem interpret (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (k : ℕ) (tree : Tree n t) (cost : Config n → ℕ) :
    Works d m k tree (fun x => cost (chart d m x)) ↔ Solves (timed k tree) cost := by
  induction tree generalizing cost k with
  | leaf z =>
    simp only [Works,timed,Solves]
    constructor
    · intro h a
      obtain ⟨x,rfl⟩ := (chart d m).surjective a
      intro ha
      rw [h x ha,Equiv.apply_symm_apply]
    · intro h x hx
      rw [← h _ hx,Equiv.symm_apply_apply]
  | branch q next ih =>
    simp only [Works,timed,Solves]
    apply forall_congr'
    intro b
    simp_rw [physical d m close]
    exact ih b (k+1) (fun a => cost a + miss b (ask (probe q.site k) a))

theorem aligned_finish (base : Fin n) (r : Log n) (k : ℕ) (h : k % 3 = 0) :
    timed k (finish base r) = finish base r := by
  have h1 : (k+1)%3 = 1 := by omega
  unfold finish
  dsimp only
  split <;> simp [timed,probe,first,second,h,h1]

theorem aligned (base : Fin n) (r : Log n) (todo : List (Fin n)) (k : ℕ)
    (h : k % 3 = 0) : timed k (survey base r todo) = survey base r todo := by
  induction todo generalizing r k with
  | nil => exact aligned_finish base r k h
  | cons i tail ih =>
    have h1 : (k+1)%3 = 1 := by omega
    have h2 : (k+1+1)%3 = 2 := by omega
    have h3 : (k+1+1+1)%3 = 0 := by omega
    simp only [survey,timed,probe,h,h1,h2,first,second,parity]
    simp [ih _ _ h3]

theorem lower (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (i : Fin n) (tree : Tree n t) (safe : Works d m 0 tree (fun _ => 0)) :
    3*n+2 ≤ t :=
  budget i _ ((interpret d m close 0 tree (fun _ => 0)).mp safe)

theorem attain (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (i : Fin n) : ∃ tree : Tree n (3*n+2), Works d m 0 tree (fun _ => 0) := by
  let blank : Log n := fun _ => (false,false,false)
  let tree := survey i blank (List.finRange n)
  have success := run i blank (List.finRange n) (List.nodup_finRange n)
  have z : prior blank (List.finRange n) = fun _ => 0 := by
    funext y
    simp [prior]
  rw [z] at success
  have ok : Works d m 0 tree (fun _ => 0) := by
    apply (interpret d m close 0 tree (fun _ => 0)).mpr
    rw [show timed 0 tree = tree from aligned _ _ _ _ rfl]
    exact success
  have e : ∃ a : Tree n (3*(List.finRange n).length+2), Works d m 0 a (fun _ => 0) :=
    ⟨tree,ok⟩
  rw [List.length_finRange] at e
  exact e

end DeepThought.ReaderLink
