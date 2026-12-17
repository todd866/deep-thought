import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace DeepThought.ObserverHopf

@[ext] structure Pair where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def power (p : Pair) := p.a^2+p.b^2+p.c^2+p.d^2

def H (p : Pair) : ℝ × ℝ × ℝ :=
  (2*(p.a*p.c+p.b*p.d), 2*(p.b*p.c-p.a*p.d), p.a^2+p.b^2-p.c^2-p.d^2)

def turn (u v : ℝ) (p : Pair) : Pair :=
  ⟨u*p.a-v*p.b,v*p.a+u*p.b,u*p.c-v*p.d,v*p.c+u*p.d⟩

theorem sphere (p : Pair) :
    (H p).1^2 + (H p).2.1^2 + (H p).2.2^2 = power p ^ 2 := by
  simp only [H,power]
  ring

theorem scaling (u v : ℝ) (p : Pair) :
    power (turn u v p) = (u^2+v^2)*power p := by
  simp only [power,turn]
  ring

theorem hidden (u v : ℝ) (p : Pair) (h : u^2+v^2 = 1) :
    H (turn u v p) = H p := by
  simp only [H,turn,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination 2*(p.a*p.c+p.b*p.d)*h
  · linear_combination 2*(p.b*p.c-p.a*p.d)*h
  · linear_combination (p.a^2+p.b^2-p.c^2-p.d^2)*h

theorem reversible (u v : ℝ) (p : Pair) (h : u^2+v^2 = 1) :
    turn u (-v) (turn u v p) = p := by
  ext <;> simp only [turn]
  · linear_combination p.a*h
  · linear_combination p.b*h
  · linear_combination p.c*h
  · linear_combination p.d*h

theorem fiber (p q : Pair) (hp : power p = 1) (hq : power q = 1) :
    H p = H q ↔ ∃ u v : ℝ, u^2+v^2 = 1 ∧ turn u v p = q := by
  constructor
  · intro e
    simp only [H,Prod.mk.injEq] at e
    obtain ⟨ex,ey,ez⟩ := e
    let u := p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d
    let v := p.a*q.b-p.b*q.a+p.c*q.d-p.d*q.c
    have eq : turn u v p = q := by
      unfold power at hp hq
      have z : p.a^2+p.b^2 = q.a^2+q.b^2 := by linarith
      have w : p.c^2+p.d^2 = q.c^2+q.d^2 := by linarith
      ext <;> simp only [turn,u,v]
      · linear_combination q.a*z + q.c/2*ex - q.d/2*ey + q.a*hq
      · linear_combination q.b*z + q.d/2*ex + q.c/2*ey + q.b*hq
      · linear_combination q.c*w + q.a/2*ex + q.b/2*ey + q.c*hq
      · linear_combination q.d*w + q.b/2*ex - q.a/2*ey + q.d*hq
    have b := scaling u v p
    rw [eq,hq,hp,mul_one] at b
    exact ⟨u,v,b.symm,eq⟩
  · rintro ⟨u,v,h,rfl⟩
    exact (hidden u v p h).symm

def readPower (p : Pair) (h : ℝ) :=
  if 0 ≤ h then p.a^2+p.b^2 else p.c^2+p.d^2

theorem margin (p : Pair) (hp : power p = 1) (h ε : ℝ)
    (e : |h-(H p).2.2| ≤ ε) : (1-ε)/2 ≤ readPower p h := by
  simp only [H,abs_le] at e
  unfold power at hp
  unfold readPower
  split <;> linarith

def gap (p q : Pair) : Pair := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩

theorem distortion (p q : Pair) (hp : power p = 1) (hq : power q = 1)
    (same : H p = H q) (h : ℝ) :
    readPower (gap p q) h = readPower p h * power (gap p q) := by
  obtain ⟨u,v,_,rfl⟩ := (fiber p q hp hq).mp same
  have diff : gap p (turn u v p) = turn (1-u) (-v) p := by
    ext <;> simp only [gap,turn] <;> ring
  rw [diff,scaling,hp]
  unfold readPower
  split <;> simp only [turn] <;> ring

end DeepThought.ObserverHopf
