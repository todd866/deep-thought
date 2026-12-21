import TravellingClock
namespace DeepThought.ClockArray
open DeepThought.TravellingClock

def promised (p : Nat) (x : Stream) := periodic x p ∨ periodic x (p+1)
def certificate (p : Nat) (x : Stream) (sites : List Nat) :=
  ∀ y, promised p y → (∀ i ∈ sites, x i = y i) → (half x ↔ half y)

def arraySites (p : Nat) := (List.range (p+1)).map (fun j => j*p)

private theorem jump {x : Stream} {p : Nat} (h : periodic x p) (i j : Nat) :
    x (i+j*p) = x i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

private theorem oddHalf {x : Stream} {p : Nat} (h : periodic x p) (odd : p%2=1) :
    half x := by
  refine (criterion _).mpr ⟨p/2+1,?_⟩
  funext i
  unfold shift
  rw [show i+(p/2+1+(p/2+1))=i+1+p by omega,h]

-- Replace period-p inputs by their constant trace, leaving period-(p+1)
-- inputs untouched. This retains the answer and all sampled bits.
private theorem representative {x : Stream} {p : Nat} (odd : p%2=1)
    (h : promised p x) : ∃ y, periodic y (p+1) ∧ (half x ↔ half y) ∧
      ∀ j, x (j*p) = y (j*p) := by
  rcases h with a|b
  · refine ⟨fun _ => x 0, fun _ => rfl, ⟨fun _ => (criterion _).mpr ⟨0,rfl⟩,
      fun _ => oddHalf a odd⟩,fun j => ?_⟩
    simpa using jump a 0 j
  · exact ⟨x,b,Iff.rfl,fun _ => rfl⟩

theorem reconstruct {p : Nat} {x y : Stream} (a : periodic x (p+1))
    (b : periodic y (p+1)) (e : ∀ j ≤ p, x (j*p) = y (j*p)) : x = y := by
  funext i
  let r := i % (p+1)
  have hr : r ≤ p := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have reduce : r + (i / (p+1))*(p+1) = i := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  suffices x r = y r by
    exact (reduce ▸ jump a r (i/(p+1)) : x i = x r).trans
      (this.trans (by rw [← jump b r (i/(p+1)),reduce]))
  by_cases z : r = 0
  · simpa [z] using e 0 (by omega)
  have eq : (p+1-r)*p = r+(p-r)*(p+1) := by
    rw [show p+1-r=p-r+1 by omega,Nat.succ_mul,Nat.mul_succ]; omega
  have hit := e (p+1-r) (by omega)
  rw [eq,jump a,jump b] at hit
  exact hit

theorem optimalArray {p : Nat} (odd : p%2=1) :
    (arraySites p).length = p+1 ∧ ∀ x, promised p x → certificate p x (arraySites p) := by
  refine ⟨by simp [arraySites],?_⟩
  intro x hx y hy same
  obtain ⟨u,a,hu,eu⟩ := representative odd hx
  obtain ⟨v,b,hv,ev⟩ := representative odd hy
  have eq := reconstruct a b (fun j hj => (eu j).symm.trans
    ((same _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)).trans (ev j)))
  rw [hu,hv,eq]

def mark (q r : Nat) : Stream := fun i => i%q = r

theorem missed {q r : Nat} (hr : r < q) (even : 2 ∣ q) : ¬ half (mark q r) := by
  intro h
  obtain ⟨m,e⟩ := (criterion _).mp h
  have one : shift 1 (mark q r) (r+q-1) := by
    unfold shift mark
    rw [show r+q-1+1=r+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
  rw [← e] at one
  unfold shift mark at one
  have parity := Nat.mod_mod_of_dvd (r+q-1+(m+m)) even
  rw [one] at parity
  omega

-- Also applies to the list of probes on the all-zero branch of any
-- correct deterministic adaptive point-query decision tree.
theorem lower {p : Nat} (odd : p%2=1) (sites : List Nat)
    (cert : certificate p (fun _ => False) sites) : p+1 ≤ sites.length := by
  have sub : List.range (p+1) ⊆ sites.map (fun i => i%(p+1)) := by
    intro r hr
    have lt := List.mem_range.mp hr
    apply Classical.byContradiction
    intro absent
    have ok : periodic (mark (p+1) r) (p+1) := by
      intro i; unfold mark; rw [Nat.add_mod_right]
    apply missed lt (by omega)
    apply (cert _ (.inr ok) ?_).mp
    · exact (criterion _).mpr ⟨0,rfl⟩
    · intro i hi
      exact propext ⟨False.elim,fun h => absent (List.mem_map.mpr ⟨i,hi,h⟩)⟩
  simpa using List.nodup_range.length_le_of_subset sub

inductive Tree where
  | answer (result : Bool)
  | ask (site : Nat) (yes no : Tree)

def blankPath : Tree → List Nat
  | .answer _ => []
  | .ask i _ no => i :: blankPath no

noncomputable def evaluate (x : Stream) : Tree → Bool := by
  classical
  exact Tree.rec (fun result => result) (fun i _ _ yes no => if x i then yes else no)

private theorem follows (x : Stream) (t : Tree)
    (h : ∀ i ∈ blankPath t, False = x i) :
    evaluate (fun _ => False) t = evaluate x t := by
  classical
  induction t with
  | answer result => rfl
  | ask i yes no _ ih =>
    have atI := h i (by simp [blankPath])
    have rest := ih (fun j hj => h j (by simp [blankPath,hj]))
    unfold evaluate at *
    simp only [← atI, ite_false] at rest ⊢
    exact rest

theorem adaptive {p : Nat} (odd : p%2=1) (t : Tree)
    (correct : ∀ x, promised p x → (evaluate x t = true ↔ half x)) :
    p+1 ≤ (blankPath t).length := by
  apply lower odd
  intro y hy h
  rw [← correct _ (.inl (fun _ => rfl)),← correct y hy,follows y t h]
end DeepThought.ClockArray
