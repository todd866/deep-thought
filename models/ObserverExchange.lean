import ObserverResonance

noncomputable section
namespace DeepThought.ObserverExchange
open ObserverResonance Complex

def energy (s : State) := ‖s.1‖^2 + ‖s.2‖^2

theorem triangular (a b c : ℂ) (unit : ‖a‖ = 1)
    (preserve : ∀ s, energy (step a b c s) = energy s) : c = 0 := by
  have h := preserve (1,0)
  simp [energy, step, unit] at h
  exact h

def exchange (s : State) : State := (s.2,s.1)

theorem physical (s : State) : exchange (exchange s) = s ∧ energy (exchange s) = energy s := by
  simp [exchange, energy, add_comm]

theorem blind {M : Type} (act : M → ℂ → ℂ) (upd : M → ℂ → M)
    (n : ℕ) (s : State) (mem : M) :
    ObserverCoupling.interact (readout 1) (fun z p => pulse 1 p z)
      act upd n s mem =
    ObserverCoupling.interact (readout 1) (fun z p => exchange (pulse 1 p z))
      act upd n s mem := by
  apply ObserverCoupling.indistinguishable _ _ _ _ _ _
    (fun x y => readout 1 x = readout 1 y)
  · exact fun _ _ h => h
  · intro x y p h
    simp only [readout, pulse, exchange, one_mul] at h ⊢
    linear_combination h
  · rfl

-- Phase z on the receiver after the matrix, inverse phase w before it.
def transfer (A B C D z w : ℂ) (s : State) : State :=
  (A*s.1+B*(w*s.2),z*(C*s.1+D*(w*s.2)))

def response (A B C D l m z w : ℂ) := m*A + l*D + z*C + w*(B*m*l)

theorem contrast (A B C D l m z w : ℂ) (inv : z*w = 1) (s : State) :
    readout m (transfer A B C D z w (pulse l 1 s)) -
    readout m (transfer A B C D z w s) = response A B C D l m z w := by
  unfold readout transfer pulse response
  dsimp only
  linear_combination D*l*inv

def recover (p q r s : ℂ) := (p-q-I*(r-s))/4

theorem quadrature (A B C D l m : ℂ) :
    let f := response A B C D l m
    recover (f 1 1) (f (-1) (-1)) (f I (-I)) (f (-I) I) = C := by
  dsimp [recover,response]
  linear_combination (B*m*l-C)/2 * I_sq

theorem exchangeBias (l m : ℂ) : response 0 1 1 0 l m 1 1 = 1+m*l := by
  unfold response
  ring

end DeepThought.ObserverExchange
