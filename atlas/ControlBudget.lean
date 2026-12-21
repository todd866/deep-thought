import Std
namespace DeepThought.ControlBudget
abbrev Word (k : Nat) := Fin k → Bool
variable {k : Nat}

def add (x y : Word k) : Word k := fun i => x i ^^ y i
def prepend (b : Bool) (x : Word k) : Word (k+1) := Fin.cases b x

def words : (n : Nat) → List (Word n)
  | 0 => [fun _ => false]
  | n+1 => (words n).map (prepend false) ++ (words n).map (prepend true)

theorem countWords (n : Nat) : (words n).length = 2^n ∧ (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj (b : Bool) (x y : Word n) (ne : x ≠ y) : prepend b x ≠ prepend b y := by
      intro e
      exact ne (funext fun i => by simpa [prepend] using congrFun e i.succ)
    constructor
    · simp [words,ih.1,Nat.pow_succ,Nat.mul_two]
    · rw [words,List.nodup_append]
      refine ⟨List.Pairwise.map _ (inj false) ih.2,List.Pairwise.map _ (inj true) ih.2,?_⟩
      intro x hx y hy e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      simpa [prepend] using congrFun e 0

def pairs : List (Word k) → List (Word k)
  | [] => []
  | x::xs => xs.map (add x) ++ pairs xs

theorem countPairs (xs : List (Word k)) :
    2*(pairs xs).length + xs.length = xs.length * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_cons,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

def bad (xs : List (Word k)) := (fun _ => false) :: pairs xs

private theorem forbidden (xs : List (Word k)) (x y : Word k)
    (hx : x ∈ xs) (hy : y ∈ xs) : add x y ∈ bad xs := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.mem_cons] at hx hy
    rw [bad,pairs,List.mem_cons,List.mem_append]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · left; funext i; simp [add]
    · exact .inr (.inl (List.mem_map.mpr ⟨_,hy,rfl⟩))
    · exact .inr (.inl (List.mem_map.mpr ⟨_,hx,by funext i; simp [add,Bool.xor_comm]⟩))
    · have h := ih hx hy
      rw [bad,List.mem_cons] at h
      exact h.imp_right Or.inr

theorem separate (xs : List (Word k))
    (bound : xs.length * xs.length + 2 < 2*2^k + xs.length) :
    ∃ a : Word k, ∀ x ∈ xs, ∀ y ∈ xs, x ≠ add y a := by
  have h : ¬ words k ⊆ bad xs := by
    intro sub
    have u := (countWords k).2.length_le_of_subset sub
    rw [(countWords k).1,bad,List.length_cons] at u
    have := countPairs xs
    omega
  obtain ⟨a,ha⟩ := Classical.byContradiction (p := ∃ a : Word k, a ∉ bad xs)
    (fun neg => h (fun {a} _ => Classical.byContradiction fun e => neg ⟨a,e⟩))
  refine ⟨a,fun x hx y hy e => ha ?_⟩
  have eq : a = add x y := by
    rw [e]; funext i; unfold add; cases y i <;> cases a i <;> rfl
  rw [eq]
  exact forbidden xs x y hx hy

abbrev Tape := Nat → Bool
def HasPeriod (x : Tape) (p : Nat) := ∀ j, x j = x (j%p)
def Bounded (x : Tape) (P : Nat) := ∃ p, 0 < p ∧ p ≤ P ∧ HasPeriod x p
def First (x : Tape) (P : Nat) : Word P := fun j => x j.val
def Next (x : Tape) (P k : Nat) : Word k := fun j => x (P+j.val)

def forecasts {P : Nat} (u : Word P) (k : Nat) : List (Word k) :=
  (List.range (P-P/2)).map fun s j =>
    let r := P/2+s
    if lt : (P+j.val)%(r+1) < P then u ⟨_,lt⟩ else false

theorem upperHalf (x : Tape) (P : Nat) (b : Bounded x P) :
    ∃ q, P/2 < q ∧ q ≤ P ∧ HasPeriod x q := by
  obtain ⟨p,hp,le,rep⟩ := b
  let q := p*(P/p)
  have e : q + P%p = P := by unfold q; rw [Nat.add_comm,Nat.mod_add_div]
  have small := Nat.mod_lt P hp
  have big : p ≤ q := by
    have t : 1 ≤ P/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using le)
    simpa [q] using Nat.mul_le_mul_left p t
  refine ⟨q,by omega,by omega,fun j => ?_⟩
  have d : p ∣ q := Nat.dvd_mul_right p _
  exact (rep j).trans (by rw [← Nat.mod_mod_of_dvd j d]; exact (rep _).symm)

theorem budget (P k : Nat)
    (bound : (P-P/2)*(P-P/2) + 2 < 2*2^k + (P-P/2)) (u : Word P) :
    ∃ a : Word k, ∀ x y : Tape, Bounded x P → Bounded y P →
      First x P = u → First y P = u → Next x P k ≠ add (Next y P k) a := by
  have mem (x : Tape) (hb : Bounded x P) (e : First x P = u) :
      Next x P k ∈ forecasts u k := by
    obtain ⟨p,hp,le,rep⟩ := upperHalf x P hb
    refine List.mem_map.mpr ⟨p-P/2-1,List.mem_range.mpr (by omega),?_⟩
    funext j
    have h := Nat.mod_lt (P+j.val) (show 0 < p by omega)
    simp only [show P/2+(p-P/2-1)+1 = p by omega,dif_pos (show (P+j.val)%p < P by omega),← e,First,Next]
    exact (rep _).symm
  obtain ⟨a,h⟩ := separate (forecasts u k) (by simpa [forecasts] using bound)
  exact ⟨a,fun x y bx by' ex ey => h _ (mem x bx ex) _ (mem y by' ey)⟩

-- A fixed experiment of length 2P-2 always admits two explanations.
def walk (a : Tape) (P : Nat) : Tape
  | 0 => false
  | j+1 => (walk a P j ^^ a j) ^^ a (j+P)

theorem fixedCollision (P : Nat) (hp : 2 ≤ P) (a : Tape) :
    ∃ x y : Tape, Bounded x P ∧ Bounded y P ∧
      ∀ j, j < 2*P-2 → x j = (y j ^^ a j) := by
  let x := fun j => walk a P (j%(P-1))
  let y := fun j => x (j%P) ^^ a (j%P)
  refine ⟨x,y,⟨P-1,by omega,by omega,fun j => by simp [x]⟩,
    ⟨P,by omega,by omega,fun j => by simp [y]⟩,?_⟩
  intro j hj
  by_cases low : j < P
  · unfold y
    rw [Nat.mod_eq_of_lt low]
    cases x j <;> cases a j <;> rfl
  · let i := j-P
    have e : j = i+P := by unfold i; omega
    have f : j%P = i := by
      rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (show i < P by omega)]
    have g : j%(P-1) = i+1 := by
      rw [show j = i+1+(P-1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i+1 < P-1 by omega)]
    unfold y x
    rw [f,g,Nat.mod_eq_of_lt (show i < P-1 by omega),walk,e]

private theorem ordered {P p q : Nat} {x y : Tape} (hp : 2 ≤ P)
    (pq : q ≤ p) (pos : 0 < q) (le : p ≤ P) (u : HasPeriod x p) (v : HasPeriod y q)
    (agree : ∀ j, 0 < j → j ≤ 2*P-2 → x j = y j) : x 0 = y 0 := by
  have dx (j : Nat) : x j = x (j+p) := by
    calc
      _ = x (j%p) := u j
      _ = x (j+p) := by simpa [Nat.add_mod_right] using (u (j+p)).symm
  have dy (j : Nat) : y j = y (j+q) := by
    calc
      _ = y (j%q) := v j
      _ = y (j+q) := by simpa [Nat.add_mod_right] using (v (j+q)).symm
  by_cases e : p = q
  · rw [dx 0,dy 0,e]; exact agree _ (by omega) (by omega)
  by_cases s : p+q ≤ 2*P-2
  · rw [dx 0,dy 0,Nat.zero_add,Nat.zero_add,agree p (by omega) (by omega),
      dy p,← agree (p+q) (by omega) s,Nat.add_comm p q,← dx q]
    exact agree q pos (by omega)
  have chain (j : Nat) (hj : j ≤ q) : x 0 = x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ih (by omega),dx j,agree (j+p) (by omega) (by omega),
        show j+p = j+1+q by omega,← dy (j+1),← agree (j+1) (by omega) (by omega)]
  rw [chain q (by omega),dy 0,Nat.zero_add]
  exact agree q pos (by omega)

theorem fixedResolution (P : Nat) (hp : 2 ≤ P) (x y : Tape)
    (bx : Bounded x P) (by' : Bounded y P)
    (agree : ∀ j, 0 < j → j ≤ 2*P-2 → x j = y j) : x 0 = y 0 := by
  obtain ⟨p,pp,lp,u⟩ := bx
  obtain ⟨q,pq,lq,v⟩ := by'
  by_cases e : q ≤ p
  · exact ordered hp e pq lp u v agree
  · exact (ordered hp (by omega) pp lq v u (fun j a b => (agree j a b).symm)).symm
end DeepThought.ControlBudget
