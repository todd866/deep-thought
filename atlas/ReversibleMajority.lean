import Mathlib
namespace DeepThought.ReversibleMajority
variable {S : Type} {m : ℕ} {state : List Bool → S} {read : S → Bool}

def yes (l : List Bool) := l.count true
def word (n k : ℕ) := List.replicate k true ++ List.replicate (n-k) false

theorem lengthWord {n k : ℕ} (h : k ≤ n) : (word n k).length = n := by
  simp [word]; omega

theorem zeros (n : ℕ) : (List.replicate n false).count true = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

theorem yesWord (n k : ℕ) : yes (word n k) = k := by simp [word,yes,zeros]

theorem plus (x y : List Bool) : yes (x ++ y) = yes x + yes y := List.count_append

/-- Common continuations preserve equality and inequality at each fixed stage. -/
def reversible (s : List Bool → S) :=
  ∀ x y : List Bool, x.length = y.length → ∀ t : List Bool,
    s (x ++ t) = s (y ++ t) ↔ s x = s y

def correct (m : ℕ) (s : List Bool → S) (f : S → Bool) :=
  ∀ l, List.length l = 2*m+1 → f (s l) = decide (m < yes l)

def symmetric (m : ℕ) (s : List Bool → S) :=
  ∀ x y : List Bool, x.length = 2*m+1 → y.length = 2*m+1 → yes x = yes y → s x = s y

def retains (m : ℕ) (s : List Bool → S) :=
  ∀ x y : List Bool, x.length = 2*m+1 → y.length = 2*m+1 → s x = s y → yes x = yes y

theorem cut (r : reversible state) (h : correct m state read)
    (i j : Fin (m+1)) (eq : state (word m i) = state (word m j)) : i = j := by
  have away (a b : Fin (m+1)) (lt : a.val < b.val)
      (e : state (word m a) = state (word m b)) : False := by
    let t := word (m+1) (m-a.val)
    have len : t.length = m+1 := lengthWord (by omega)
    have l (k : Fin (m+1)) := lengthWord (n := m) (k := k.val) (by omega)
    have complete (k : Fin (m+1)) : (word m k ++ t).length = 2*m+1 := by
      rw [List.length_append,l,len]; omega
    have u := congrArg read ((r _ _ ((l a).trans (l b).symm) t).mpr e)
    rw [h _ (complete a),h _ (complete b),plus,plus,yesWord m a,yesWord m b] at u
    have s : yes t = m-a.val := yesWord _ _
    rw [s,decide_eq_false (by omega : ¬m < a.val+(m-a.val)),
      decide_eq_true (by omega : m < b.val+(m-a.val))] at u
    contradiction
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact (away i j a eq).elim
  · exact Fin.ext a
  · exact (away j i a eq.symm).elim

def witness (p : Bool × Fin (m+1)) := word m p.2.val ++ List.replicate (m+1) p.1

theorem lengthWitness (p : Bool × Fin (m+1)) : (witness p).length = 2*m+1 := by
  unfold witness
  rw [List.length_append,lengthWord (by omega),List.length_replicate]; omega

theorem decision (h : correct m state read) (p : Bool × Fin (m+1)) :
    read (state (witness p)) = p.1 := by
  rw [h _ (lengthWitness p)]
  rcases p with ⟨b,i⟩
  unfold witness
  rw [plus,yesWord]
  cases b <;> simp [yes,zeros] <;> omega

theorem separate (r : reversible state) (h : correct m state read) :
    Function.Injective (fun p : Bool × Fin (m+1) => state (witness p)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have u := congrArg read eq
  change read (state (witness (a,i))) = read (state (witness (b,j))) at u
  rw [decision h,decision h] at u
  change a = b at u
  subst b
  have l : (word m i).length = (word m j).length := by
    rw [lengthWord (by omega), lengthWord (by omega)]
  exact Prod.ext rfl (cut r h i j ((r _ _ l (List.replicate (m+1) a)).mp eq))

theorem capacity [Fintype S] (r : reversible state) (h : correct m state read) :
    2*m+2 ≤ Fintype.card S := by
  have t := Fintype.card_le_of_injective _ (separate r h)
  simp at t
  omega

theorem orderFree (r : reversible state) (h : correct m state read)
    (s : symmetric m state) : retains m state := by
  have away (x y : List Bool) (lx : x.length = 2*m+1) (ly : y.length = 2*m+1)
      (eq : state x = state y) (lt : yes x < yes y) : False := by
    let d := yes y - yes x
    let n := 2*m+1-d
    have cap : yes y ≤ 2*m+1 := ly ▸ List.count_le_length
    have sum : d+n = 2*m+1 := by unfold n d; omega
    let a := word d 0
    let b := word d d
    have la : a.length = d := lengthWord (Nat.zero_le _)
    have lb : b.length = d := lengthWord le_rfl
    have ya : yes a = 0 := yesWord _ _
    have yb : yes b = d := yesWord _ _
    have l (k : ℕ) (hk : k ≤ n) (u : List Bool) (hu : u.length = d) :
        (u ++ word n k).length = 2*m+1 := by rw [List.length_append,hu,lengthWord hk,sum]
    have small : yes x ≤ n := by unfold n d; omega
    have e := (r a b (la.trans lb.symm) (word n (yes x))).mp
      ((s _ _ (l _ small a la) lx (by rw [plus,ya,yesWord,zero_add])).trans
        (eq.trans (s _ _ ly (l _ small b lb) (by rw [plus,yb,yesWord]; unfold d; omega))))
    let k := min m n
    have bound : k ≤ n := min_le_right _ _
    have u := congrArg read ((r _ _ (la.trans lb.symm) (word n k)).mpr e)
    rw [h _ (l _ bound a la),h _ (l _ bound b lb),plus,plus,ya,yb,yesWord] at u
    have pos : 0 < d := Nat.sub_pos_of_lt lt
    unfold k at u
    rw [decide_eq_true (by omega : m < d + min m n),
        decide_eq_false (by omega : ¬m < 0 + min m n)] at u
    contradiction
  intro x y lx ly e
  rcases lt_trichotomy (yes x) (yes y) with t|t|t
  · exact (away x y lx ly e t).elim
  · exact t
  · exact (away y x ly lx e.symm t).elim

theorem exact [Fintype S] (r : reversible state) (h : correct m state read)
    (sat : Fintype.card S = 2*m+2) : symmetric m state ↔ retains m state := by
  refine ⟨orderFree r h,?_⟩
  intro full x y lx ly same
  let f := fun i : Fin (2*m+2) => state (word (2*m+1) i.val)
  have l (i : Fin (2*m+2)) : (word (2*m+1) i.val).length = 2*m+1 :=
    lengthWord (by omega)
  have inj : Function.Injective f := by
    intro i j eq
    have a := full _ _ (l i) (l j) eq
    rw [yesWord,yesWord] at a
    exact Fin.ext a
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [sat]⟩
  obtain ⟨i,hi⟩ := bij.2 (state x)
  obtain ⟨j,hj⟩ := bij.2 (state y)
  have a := full _ _ (l i) lx hi
  have b := full _ _ (l j) ly hj
  rw [yesWord] at a b
  rw [← hi,← hj,Fin.ext (a.trans (same.trans b.symm))]

/-- A fixed yes rotates one step. A fixed no exchanges two winning states. -/
def update (v : Bool) : Equiv.Perm (ZMod 4) :=
  if v then Equiv.addRight 1 else Equiv.swap 2 3

def run (z : ZMod 4) (l : List Bool) : ZMod 4 :=
  l.foldl (fun a v => update v a) z

theorem cancelRun (t : List Bool) : Function.Injective (fun z => run z t) := by
  induction t with
  | nil => exact fun _ _ e => e
  | cons v vs ih => exact fun _ _ e => (update v).injective (ih e)

theorem exampleReversible : reversible (run 0) := by
  intro x y _ t
  simp only [run,List.foldl_append]
  exact (cancelRun t).eq_iff

theorem orderMatters : run 0 [true,true,false] ≠ run 0 [false,true,true] := by decide

def answer (z : ZMod 4) := decide (2 ≤ z.val)

theorem exampleCorrect : correct 1 (run 0) answer := by
  have all : ∀ a b c, answer (run 0 [a,b,c]) = decide (1 < yes [a,b,c]) := by decide
  intro l len
  match l with
  | [a,b,c] => exact all a b c
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem losesCount : ¬ retains 1 (run 0) := by
  intro h
  have a := h [true,true,false] [true,true,true] rfl rfl (by decide)
  exact (by decide : yes [true,true,false] ≠ yes [true,true,true]) a
end DeepThought.ReversibleMajority
