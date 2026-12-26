import PhaseHistory
namespace DeepThought.ContinuousHistory
open NetworkClosure PhaseHistory Finset
noncomputable section

-- Coordinates are signs of AB and CA. BC is their product.
abbrev State := Bool × Bool
def move (s f : State) : State := (s.1 ^^ f.1, s.2 ^^ f.2)
def middle (s : State) := s.1 ^^ s.2

theorem reversible (s f : State) : move (move s f) f = s := by
  simp [move]

def read (s f g : State) : Bool × Bool × Bool :=
  (s.1, middle (move s f), (move (move s f) g).2)
def bit (x : Bool × Bool × Bool) := x.1 ^^ x.2.1 ^^ x.2.2

theorem cancel (s f g : State) : bit (read s f g) = (f.1 ^^ g.2) := by
  revert s f g
  decide

theorem sign_product (x y : Bool) : spin (x ^^ y) = spin x * spin y := by
  cases x <;> cases y <;> norm_num [spin]

variable {Ω : Type} (F G : Ω → State)
def carry (t : ℕ → Ω) (s : State) : ℕ → State
  | 0 => s
  | k+1 => move (move (carry t s k) (F (t k))) (G (t k))

def record (t : ℕ → Ω) (s : State) (k : ℕ) :=
  read (carry F G t s k) (F (t k)) (G (t k))

theorem shared_endpoint (t : ℕ → Ω) (s : State) (k : ℕ) :
    ((record F G t s (k+1)).1, (record F G t s k).2.2) = carry F G t s (k+1) := by
  rfl

theorem local_bit (t : ℕ → Ω) (s : State) (k : ℕ) :
    bit (record F G t s k) = ((F (t k)).1 ^^ (G (t k)).2) :=
  cancel _ _ _

variable [Fintype Ω] (w : Ω → ℚ)
def mark (z b : Bool) : ℚ := if z = b then 1 else 0

theorem one (hw : ∑ a, w a = 1) (h : Ω → Bool) (b : Bool) :
    ∑ a, w a * mark (h a) b = prob (∑ a, w a * spin (h a)) b := by
  have e (a : Ω) : w a * mark (h a) b =
      (w a + w a * spin (h a) * spin b) / 2 := by
    cases ha : h a <;> cases b <;> norm_num [mark,spin]
  simp_rw [e]
  rw [← sum_div, sum_add_distrib, ← sum_mul, hw]
  rfl

-- The state at each observation may depend on the whole tape.
theorem factor {n : ℕ} (hw : ∑ a, w a = 1)
    (s : (Fin n → Ω) → Fin n → State) (b : Fin n → Bool) :
    (∑ t : Fin n → Ω, (∏ i, w (t i)) *
      ∏ i, mark (bit (read (s t i) (F (t i)) (G (t i)))) (b i)) =
    ∏ i, prob (∑ a, w a * spin ((F a).1 ^^ (G a).2)) (b i) := by
  simp_rw [cancel, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin n => fun a : Ω =>
    w a * mark ((F a).1 ^^ (G a).2) (b i))]
  exact prod_congr rfl fun i _ => one w hw (fun a => (F a).1 ^^ (G a).2) (b i)

theorem repeat_coord (s f g : State) :
    ((read s f g).1 ^^ (move (move s f) g).1) = (f.1 ^^ g.1) := by
  revert s f g
  decide

omit [Fintype Ω] in
theorem across (t : ℕ → Ω) (s : State) (k : ℕ) :
    ((record F G t s k).1 ^^ (record F G t s (k+1)).1) =
      ((F (t k)).1 ^^ (G (t k)).1) :=
  repeat_coord (carry F G t s k) (F (t k)) (G (t k))

-- An input bit shared across blocks and a separate tape of signs.
def idle (_ : Bool) : State := (false,false)
def write (flag b : Bool) : State := (flag,b)

theorem tape_only (flag : Bool) (t : ℕ → Bool) (s : State) (k : ℕ) :
    bit (record idle (write flag) t s k) = t k := by
  rw [local_bit]
  simp [idle,write]

theorem hidden (u v : ℕ → Bool) (s r : State) (h : u = v) :
    (fun k => bit (record idle (write false) u s k)) =
    (fun k => bit (record idle (write true) v r k)) := by
  funext k
  rw [tape_only,tape_only,h]

theorem recover (flag : Bool) (t : ℕ → Bool) (s : State) (k : ℕ) :
    ((record idle (write flag) t s k).1 ^^
     (record idle (write flag) t s (k+1)).1) = flag := by
  rw [across]
  simp [idle,write]

theorem same_block (s : State) (b : Bool) :
    read s (idle b) (write false b) = read s (idle b) (write true b) := rfl

-- Changing flags can carry an arbitrary sequence in the omitted coordinate.
def stream (msg tape : ℕ → Bool) (s : State) (k : ℕ) :=
  record (fun _ : State => (false,false)) id (fun i => (msg i,tape i)) s k

theorem split_stream (msg tape : ℕ → Bool) (s : State) (k : ℕ) :
    bit (stream msg tape s k) = tape k ∧
    ((stream msg tape s k).1 ^^ (stream msg tape s (k+1)).1) = msg k := by
  unfold stream
  rw [local_bit,across]
  simp

end
end DeepThought.ContinuousHistory
