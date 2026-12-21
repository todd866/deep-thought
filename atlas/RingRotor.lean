import RingBath
namespace DeepThought.RingRotor
open DeepThought.RingRelax DeepThought.RingSparse DeepThought.RingBath
noncomputable section

structure World where
  chain : State
  speed : Line
  angle : Line

def advance (s : World) : World :=
  let c := tick s.chain
  let m := s.speed + c.outgoing 0
  ⟨c,m,s.angle + m⟩

def retreat (s : World) : World :=
  ⟨undo s.chain,s.speed - s.chain.outgoing 0,s.angle - s.speed⟩

theorem left (s : World) : retreat (advance s) = s := by
  cases s
  simp [advance,retreat,backward]

theorem right (s : World) : advance (retreat s) = s := by
  cases s
  simp [advance,retreat,forward]

def dynamics : Equiv.Perm World := ⟨advance,retreat,left,right⟩

def orbit (x : Profile) : ℕ → World
  | 0 => ⟨start x,0,0⟩
  | t+1 => advance (orbit x t)

theorem chainRun (x : Profile) (t : ℕ) : (orbit x t).chain = run (start x) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [orbit,advance,ih,run]

theorem visible (x : Profile) (t i : ℕ) :
    (orbit x t).chain.visible i = flow x t i := by
  rw [chainRun]
  induction t generalizing i with
  | zero => simp [run,start,flow]
  | succ t ih =>
    simp only [run,tick,out,fresh,flow,step,add_zero,sub_zero]
    rw [← Nat.cast_succ,ih,ih]

theorem stored (x : Profile) (t i : ℕ) :
    (orbit x t).speed i + flow x t i = x i := by
  induction t with
  | zero => simp [orbit,flow]
  | succ t ih =>
    have f : (orbit x t).chain.incoming = fun _ _ => 0 := by rw [chainRun,fresh]
    simp only [orbit,advance,Pi.add_apply,tick,push,detail,f,flow,step]
    rw [← Nat.cast_succ,visible,visible]
    linarith

theorem increment (x : Profile) (t i : ℕ) :
    (orbit x (t+1)).angle i = (orbit x t).angle i + (x i - flow x (t+1) i) := by
  rw [sub_eq_iff_eq_add.mpr (stored x (t+1) i).symm]
  rfl

/-- A discrete difference has a bounded primitive, even on an infinite chain. -/
theorem primitive (f : Profile) (t i : ℕ) :
    (orbit (high f) t).angle i =
      (t:ℝ) * high f i + flow f (t+1) i - flow f 1 i := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [increment,ih,commute,show flow f (t+1+1) = step (flow f (t+1)) from rfl]
    push_cast
    unfold high step
    ring

theorem tailBound (f : Profile) (b : ∀ i, |f i| ≤ 1) (k t i : ℕ) (ht : k ≤ t) :
    |flow (encode f k) t i| ≤ (1/2:ℝ)^k := by
  induction t,ht using Nat.le_induction generalizing i with
  | base => exact decay f b k i
  | succ t _ ih =>
    rw [flow,step,abs_le]
    constructor <;> linarith [abs_le.mp (ih i),abs_le.mp (ih (i+1))]

theorem drift (f : Profile) (b : ∀ i, |f i| ≤ 1) (k t n i : ℕ) (ht : k ≤ t+1) :
    let x := encode f (k+1)
    |(orbit x (t+n)).angle i - (orbit x t).angle i - (n:ℝ)*x i| ≤ 2*(1/2:ℝ)^k := by
  dsimp only [encode]
  rw [primitive,primitive,Nat.cast_add,abs_le]
  constructor <;> linarith [abs_le.mp (tailBound f b k (t+1) i ht),
    abs_le.mp (tailBound f b k (t+n+1) i (by omega))]

theorem hiddenRotors (sites : ℕ → Finset ℕ) (k : ℕ) :
    ∃ N : ℕ, ∀ bits : ℕ → Bool,
      let x := signal N (k+1) bits
      (∀ t, t < k+1 → ∀ i ∈ sites t, (orbit x t).chain.visible i = 0) ∧
      (∀ t ≥ k+1, ∀ i : ℕ, |(orbit x t).chain.visible i| ≤ (1/2:ℝ)^(k+1)) ∧
      ∀ t ≥ k+1, ∀ n j : ℕ,
        let i := N+j*(k+1+1)
        |(orbit x (t+n)).angle i - (orbit x t).angle i -
          (n:ℝ)*(if bits j then 1 else 0)| ≤ 2*(1/2:ℝ)^k := by
  obtain ⟨N,h⟩ := early sites (k+1)
  refine ⟨N,fun bits => ⟨?_,?_,?_⟩⟩
  · intro t ht i hi
    rw [visible]
    exact h bits t ht i hi
  · intro t ht i
    rw [visible]
    exact late N (k+1) bits ht i
  · intro t ht n j
    dsimp only
    rw [← readBit N (k+1) bits j]
    exact drift _ (seedBound N (k+1) bits) k t n _ (by omega)

/-- Contrast with errors in the integrator itself. -/
def offset (s : World) (v p : Line) : World := ⟨s.chain,s.speed+v,s.angle+p⟩

theorem bias (s : World) (v : Line) (t : ℕ) :
    advance^[t] (offset s v 0) = offset (advance^[t] s) v (t • v) := by
  induction t with
  | zero => simp [offset]
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [advance,offset,World.mk.injEq,true_and,succ_nsmul]
    constructor <;> abel

end
end DeepThought.RingRotor
