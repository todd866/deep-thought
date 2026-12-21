import Mathlib
namespace DeepThought.MetricReturn
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Sites 0..5 are hidden. 6,7 are the two visible sites. -/
def edge (prism : Bool) (i j : ℕ) : Bool :=
  if i = j then false else
  if i ≥ 6 ∨ j ≥ 6 then decide (i < 6 ∨ j < 6) else
  if prism then decide (i/3 = j/3 ∨ i%3 = j%3) else decide (i/3 ≠ j/3)

def far (g : Bool) (i j : ℕ) := (i != j) && !(edge g i j)
def sites := List.range 8
def pairs := sites.flatMap fun i => (sites.filter fun j => decide (i < j)).map fun j => (i,j)
def q (g : Bool) (i : ℕ) := (sites.filter (far g i)).length
def common (g : Bool) (i j : ℕ) :=
  (sites.filter fun k => far g i k && far g j k).length

theorem pairCount : pairs.length = 28 := by decide +kernel

theorem noEarlyRepeat :
    [false,true].all (fun g => sites.all (fun i => decide (q g i ≤ 2))) = true := by
  decide +kernel

theorem fewCommon :
    [false,true].all (fun g => pairs.all (fun p => decide (common g p.1 p.2 ≤ 1))) = true := by
  decide +kernel

/-- Conditional on the missing pair. A repeat at step seven cannot give
    another repeat at eight when the common set has size at most one. -/
def conditional (g : Bool) (p : ℕ × ℕ) : ℚ :=
  let i := p.1
  let j := p.2
  let b : ℚ := if far g i j then 1 else 0
  (((q g i:ℚ)-b)/(1+q g i) + ((q g j:ℚ)-b)/(1+q g j)) /
    (6*(2+(common g i j:ℚ)))

def rate (g : Bool) : ℚ := (pairs.map (conditional g)).sum / 28

theorem bipartite : rate false = 43/504 := by decide +kernel
theorem prism : rate true = 41/504 := by decide +kernel
theorem separation : rate false - rate true = 1/252 := by
  rw [bipartite,prism]
  norm_num

end DeepThought.MetricReturn
