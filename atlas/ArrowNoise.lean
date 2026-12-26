import Mathlib

namespace DeepThought.ArrowNoise

abbrev Law := Bool → Bool → Bool → Bool → ℝ

def stationary (P : Law) := ∀ a b c, P false a b c + P true a b c =
  P a b c false + P a b c true

def delta (P : Law) := P true true false true - P true false true true

def sign (a : Bool) : ℝ := if a then 1 else -1

noncomputable def shape (a b c d : Bool) := sign a * (sign b - sign c) * sign d / 2

theorem profile (P : Law) (h : stationary P) (a b c d : Bool) :
    P a b c d - P d c b a = shape a b c d * delta P := by
  have p := h false false false
  have q := h false false true
  have r := h false true false
  have s := h false true true
  have t := h true false false
  have u := h true false true
  have v := h true true false
  have w := h true true true
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [shape,sign,delta] <;> linarith

-- Each flag independently emits true with probability lo or hi.
def emit (lo hi : ℝ) (x y : Bool) : ℝ :=
  if y then (if x then hi else lo) else 1 - (if x then hi else lo)

def channel (lo hi : ℝ) (P : Law) (a b c d : Bool) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
    P i j k l * emit lo hi i a * emit lo hi j b * emit lo hi k c * emit lo hi l d

theorem noise (lo hi : ℝ) (P : Law) (h : stationary P) :
    delta (channel lo hi P) = (hi-lo)^3 * delta P := by
  have p := profile P h false true false false
  have q := profile P h false true false true
  have r := profile P h true true false false
  norm_num [shape,sign,delta] at p q r
  simp only [delta,channel,Fintype.sum_bool,emit,ite_true,Bool.false_eq_true,ite_false]
  linear_combination (lo^2*(hi-lo))*p + (lo*hi*(hi-lo))*q + (hi*lo*(hi-lo))*r

theorem balanced (lo hi : ℝ) (P : Law) (h : stationary P) :
    stationary (channel lo hi P) := by
  intro a b c
  have out (x : Bool) : emit lo hi x false = 1 - emit lo hi x true := by rfl
  simp only [channel,Fintype.sum_bool,out]
  linear_combination
    (emit lo hi false a * emit lo hi false b * emit lo hi false c) * h false false false +
    (emit lo hi false a * emit lo hi false b * emit lo hi true c) * h false false true +
    (emit lo hi false a * emit lo hi true b * emit lo hi false c) * h false true false +
    (emit lo hi false a * emit lo hi true b * emit lo hi true c) * h false true true +
    (emit lo hi true a * emit lo hi false b * emit lo hi false c) * h true false false +
    (emit lo hi true a * emit lo hi false b * emit lo hi true c) * h true false true +
    (emit lo hi true a * emit lo hi true b * emit lo hi false c) * h true true false +
    (emit lo hi true a * emit lo hi true b * emit lo hi true c) * h true true true

noncomputable def variation (P : Law) : ℝ :=
  (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, |P a b c d - P d c b a|)/2

theorem distance (P : Law) (h : stationary P) : variation P = 4 * |delta P| := by
  simp only [variation,Fintype.sum_bool,profile P h,abs_mul]
  norm_num [shape,sign]
  ring

theorem attenuation (lo hi : ℝ) (P : Law) (h : stationary P) :
    variation (channel lo hi P) = |hi-lo|^3 * variation P := by
  rw [distance _ (balanced lo hi P h),noise lo hi P h,distance P h,abs_mul,abs_pow]
  ring

end DeepThought.ArrowNoise
