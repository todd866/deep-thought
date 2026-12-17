import PeriodicStretch

namespace DeepThought.BrokenPair
open Real ShearStretch PeriodicStretch
noncomputable section

-- Affine time extension of the initial velocity and its prescribed first derivative.
def X (e ν : ℝ) : Scalar := fun t _ y z =>
  (1-ν*t)*((1+e)*sin z+cos y) - t*e*sin y*cos z
def Y (e ν : ℝ) : Scalar := fun t x _ z =>
  (1-ν*t)*(sin x+cos z) - t*e*sin z*cos x
def Z (ν : ℝ) : Scalar := fun t x y _ => (1-ν*t)*(sin y+cos x)
def P (e : ℝ) : Scalar := fun _ x y z =>
  -(sin z*cos y + (1+e)*sin x*cos z + sin y*cos x)

def residual (e ν : ℝ) (f p : Scalar) : Scalar := fun t x y z =>
  dt f t x y z + X e ν t x y z*dx f t x y z + Y e ν t x y z*dy f t x y z +
  Z ν t x y z*dz f t x y z + p t x y z -
  ν*(dx (dx f) t x y z + dy (dy f) t x y z + dz (dz f) t x y z)

theorem divergence_free (e ν t x y z : ℝ) :
    dx (X e ν) t x y z + dy (Y e ν) t x y z + dz (Z ν) t x y z = 0 := by
  simp [dx,dy,dz,X,Y,Z]

theorem initial_equation (e ν x y z : ℝ) :
    residual e ν (X e ν) (dx (P e)) 0 x y z = 0 ∧
    residual e ν (Y e ν) (dy (P e)) 0 x y z = 0 ∧
    residual e ν (Z ν) (dz (P e)) 0 x y z = 0 := by
  simp (disch := fun_prop) [residual,dx,dy,dz,dt,X,Y,Z,P]
  exact ⟨by ring,by ring,by ring⟩

def stretchAt (xy xz yx yz zx zy : ℝ) :=
  let α := zy-yz
  let β := xz-zx
  let γ := yx-xy
  α*(β*xy+γ*xz) + β*(α*yx+γ*yz) + γ*(α*zx+β*zy)

def stretch (e ν : ℝ) : Scalar := fun t x y z =>
  stretchAt (dy (X e ν) t x y z) (dz (X e ν) t x y z)
    (dx (Y e ν) t x y z) (dz (Y e ν) t x y z)
    (dx (Z ν) t x y z) (dy (Z ν) t x y z)

theorem initial_pair (e ν x y z : ℝ) :
    stretch e ν 0 (x+π) (y+π) (z+π) = -stretch e ν 0 x y z := by
  simp [stretch,dy,dx,dz,X,Y,Z,stretchAt]
  ring

theorem paired (e ν t : ℝ) :
    stretch e ν t 0 0 0 + stretch e ν t π π π = 4*e*(1+e)*t*(1-ν*t)^2 := by
  simp (disch := fun_prop) [stretch,dy,dx,dz,X,Y,Z,stretchAt]
  ring

theorem drift (e ν : ℝ) :
    HasDerivAt (fun t => stretch e ν t 0 0 0 + stretch e ν t π π π) (4*e*(1+e)) 0 := by
  simp_rw [paired]
  have h := hasDerivAt_id' (0:ℝ)
  convert (h.const_mul (4*e*(1+e))).mul (((h.const_mul ν).const_sub 1).pow 2) using 1; simp

theorem velocity_pair (e ν t : ℝ) :
    X e ν t 0 (π/2) 0 + X e ν t π (π/2+π) π = -2*t*e := by
  simp [X]
  ring

theorem antisymmetry_fails (e : ℝ) (he : e ≠ 0) (f g : ℝ → ℝ)
    (hf : HasDerivAt f (-e) 0) (hg : HasDerivAt g (-e) 0) :
    ¬ ∀ t, f t = -g t := by
  intro h
  have eq : f = -g := funext h
  rw [eq] at hf
  have q := hf.unique hg.neg
  exact he (by linarith)

end
end DeepThought.BrokenPair
