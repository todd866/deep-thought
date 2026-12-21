import Mathlib
namespace DeepThought.MetricTwist
variable {I : Type}
abbrev Site (I : Type) := Bool ⊕ (Bool × I)
abbrev Event (I : Type) := ℕ × Site I
abbrev Past (I : Type) := Event I → Prop

/-- Closed neighbourhood. True is complete bipartite, false is matched cliques. -/
def near (g : Bool) : Site I → Site I → Prop
  | .inl a, .inl b => a = b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (a,i), .inr (b,j) => i = j ∨ (a != b) = g

def parity : ℕ → Bool
  | 0 => false
  | n+1 => !(parity n)

def flip (b : Bool) : Site I → Site I
  | .inl a => .inl a
  | .inr (a,i) => .inr (a != b,i)

def twist (e : Event I) : Event I := (e.1,flip (parity e.1) e.2)
def label : Site I → Option Bool
  | .inl a => some a
  | .inr _ => none

theorem undo (b : Bool) (x : Site I) : flip b (flip b x) = x := by
  rcases x with a|⟨a,i⟩
  · rfl
  · cases a <;> cases b <;> rfl

theorem involution (e : Event I) : twist (twist e) = e := by
  simp [twist,undo]

theorem anonymous (e : Event I) : label (twist e).2 = label e.2 := by
  rcases e with ⟨n,a|⟨a,i⟩⟩ <;> rfl

theorem incidence (g b : Bool) (x y : Site I) :
    near (!g) (flip (!b) x) (flip b y) ↔ near g x y := by
  rcases x with a|⟨a,i⟩ <;> rcases y with c|⟨c,j⟩ <;> try rfl
  cases g <;> cases b <;> cases a <;> cases c <;> simp [near,flip]

def needed (g : Bool) (e p : Event I) :=
  e.1 = p.1+1 ∧ near g e.2 p.2

def ready (g : Bool) (P : Past I) (e : Event I) :=
  ¬P e ∧ ∀ p, needed g e p → P p

def view (P : Past I) : Past I := fun e => P (twist e)
def add (P : Past I) (e : Event I) : Past I := fun p => p = e ∨ P p

theorem dependency (g : Bool) (e p : Event I) :
    needed (!g) (twist e) (twist p) ↔ needed g e p := by
  rcases e with ⟨n,x⟩
  rcases p with ⟨m,y⟩
  simp only [needed,twist]
  by_cases h : n = m+1
  · subst n; simp only [parity,incidence]
  · simp [h]

theorem enabled (g : Bool) (P : Past I) (e : Event I) :
    ready (!g) (view P) (twist e) ↔ ready g P e := by
  simp only [ready,view,involution]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h p hp
    simpa only [involution] using h (twist p) ((dependency g e p).mpr hp)
  · intro h p hp
    exact h (twist p) ((dependency g e (twist p)).mp (by rwa [involution]))

def choices (g : Bool) (P : Past I) :
    {e // ready g P e} ≃ {e // ready (!g) (view P) e} where
  toFun e := ⟨twist e.val,(enabled g P e.val).mpr e.property⟩
  invFun e := ⟨twist e.val,(enabled g P (twist e.val)).mp (by rw [involution]; exact e.property)⟩
  left_inv e := Subtype.ext (involution e.val)
  right_inv e := Subtype.ext (involution e.val)

theorem next (P : Past I) (e : Event I) : view (add P e) = add (view P) (twist e) := by
  funext p
  apply propext
  simp only [view,add]
  have a : twist p = e ↔ p = twist e := by
    constructor
    · intro h; rw [← h,involution]
    · intro h; rw [h,involution]
  rw [a]

def run (g : Bool) (P : Past I) : List (Event I) → Prop
  | [] => True
  | e::w => ready g P e ∧ run g (add P e) w

theorem histories (g : Bool) (P : Past I) (w : List (Event I)) :
    run (!g) (view P) (w.map twist) ↔ run g P w := by
  induction w generalizing P with
  | nil => rfl
  | cons e w ih => rw [List.map_cons,run,run,enabled,← next,ih]

def cut (h : Site I → ℕ) : Past I := fun e => e.1 < h e.2

theorem localRule (g : Bool) (h : Site I → ℕ) (n : ℕ) (x : Site I) :
    ready g (cut h) (n,x) ↔ n = h x ∧ ∀ y, near g x y → h x ≤ h y := by
  have self : near g x x := by rcases x with a|⟨a,i⟩ <;> simp [near]
  cases n with
  | zero =>
    simp only [ready,cut,needed]
    constructor
    · rintro ⟨a,_⟩
      exact ⟨by omega,fun _ _ => by omega⟩
    · rintro ⟨a,_⟩
      exact ⟨by omega,fun p hp => by omega⟩
  | succ n =>
    constructor
    · rintro ⟨a,b⟩
      have c : n < h x := b (n,x) ⟨rfl,self⟩
      change ¬ n+1 < h x at a
      refine ⟨by omega,fun y hy => ?_⟩
      have d : n < h y := b (n,y) ⟨rfl,hy⟩
      omega
    · rintro ⟨a,b⟩
      refine ⟨by change ¬ n+1 < h x; omega,?_⟩
      rintro ⟨m,y⟩ ⟨eq,l⟩
      change n+1 = m+1 at eq
      change m < h y
      have u := b y l
      omega

theorem update (h : Site I → ℕ) (x : Site I) [DecidableEq (Site I)] :
    add (cut h) (h x,x) = cut (Function.update h x (h x+1)) := by
  funext e
  rcases e with ⟨n,y⟩
  apply propext
  simp only [cut,add,Prod.mk.injEq,Function.update_apply]
  by_cases r : y = x
  · subst y; simp; omega
  · simp [r]

open Classical in
noncomputable def weight (g : Bool) (P : Past I) : List (Event I) → ℚ
  | [] => 1
  | e::w => if ready g P e then
      weight g (add P e) w / (Nat.card {a // ready g P a} : ℚ) else 0

theorem equalWeight (g : Bool) (P : Past I) (w : List (Event I)) :
    weight (!g) (view P) (w.map twist) = weight g P w := by
  induction w generalizing P with
  | nil => rfl
  | cons e w ih =>
    have c := Nat.card_congr (choices g P)
    rw [List.map_cons,weight,weight,← next,ih,← c]
    split <;> split <;> first | rfl | simp_all only [enabled, not_true_eq_false]

theorem opportunity (m : ℕ) (hm : 3 ≤ m) (p : ℚ) :
    (2*m*(m-1):ℚ)*p / ((m-1)*m) - (2*m*(m-1):ℚ)*p / (m*m) = 2*p/m := by
  have u : (3:ℚ) ≤ m := by exact_mod_cast hm
  have a : (m:ℚ) ≠ 0 := by linarith
  have b : (m:ℚ)-1 ≠ 0 := by linarith
  field_simp
  ring

end DeepThought.MetricTwist
