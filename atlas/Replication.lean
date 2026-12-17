import FixedWindow

namespace DeepThought.Replication
open Real Finset PopulationGain
noncomputable section
variable {n k : ℕ}

abbrev Layout (n k : ℕ) := Fin (n*k) ≃ Fin n × Fin k

def mirror (b : Bool) (x : ℝ) := if b then -x else x

def lift (L : Layout n k) (b : Fin (n*k) → Bool) (x : Fin n → ℝ) (j : Fin (n*k)) :=
  mirror (b j) (x (L j).1)

theorem copies (L : Layout n k) (f : Fin n → ℝ) :
    (∑ j, f (L j).1) = (k:ℝ)*∑ i, f i := by
  rw [Equiv.sum_comp L (fun p => f p.1)]
  simp [Fintype.sum_prod_type,Finset.mul_sum]

theorem gain (L : Layout n k) (b : Fin (n*k) → Bool) (hk : 0 < k) (x : Fin n → ℝ) :
    C (lift L b x) = C x := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have e (j) : cos (lift L b x j) = cos (x (L j).1) := by
    unfold lift mirror
    split <;> simp
  unfold C
  simp_rw [e]
  rw [copies L (fun i => cos (x i)),Nat.cast_mul,mul_comm (n:ℝ),mul_div_mul_left _ _ p.ne']

def replicateFlow (L : Layout n k) (b : Fin (n*k) → Bool) (hk : 0 < k)
    (s : Flow n) : Flow (n*k) where
  a t := lift L b (s.a t)
  v t := lift L b (s.v t)
  da t j := by
    cases e : b j
    · simpa [lift,mirror,e] using s.da t (L j).1
    · simpa [lift,mirror,e] using (s.da t (L j).1).const_mul (-1)
  dv t j := by
    rw [gain L b hk]
    cases e : b j
    · simpa [lift,mirror,e] using s.dv t (L j).1
    · simpa [lift,mirror,e] using (s.dv t (L j).1).const_mul (-1)

def meanPath (s : Flow n) (F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :=
  (∑ i, F (fun t => s.a t i) (fun t => s.v t i))/n

/-- The observable may inspect an entire individual history. -/
theorem history (L : Layout n k) (b : Fin (n*k) → Bool) (hk : 0 < k)
    (s : Flow n) (F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (even : ∀ a v, F (fun t => -a t) (fun t => -v t) = F a v) :
    meanPath (replicateFlow L b hk s) F = meanPath s F := by
  let f := fun i => F (fun t => s.a t i) (fun t => s.v t i)
  have e (j) : F (fun t => lift L b (s.a t) j) (fun t => lift L b (s.v t) j) =
      f (L j).1 := by
    cases h : b j
    · simp [f,lift,mirror,h]
    · simpa only [f,lift,mirror,h,ite_true] using
        even (fun t => s.a t (L j).1) (fun t => s.v t (L j).1)
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold meanPath replicateFlow
  simp_rw [e]
  rw [copies L f,Nat.cast_mul,mul_comm (n:ℝ),mul_div_mul_left _ _ p.ne']

theorem critical_copy (L : Layout n k) (b : Fin (n*k) → Bool) (hk : 0 < k)
    (s : Flow n) (init : P (s.v 0) = n*C (s.a 0)^2) :
    P ((replicateFlow L b hk s).v 0) = ((n*k:ℕ):ℝ)*C ((replicateFlow L b hk s).a 0)^2 := by
  have e (j) : lift L b (s.v 0) j ^ 2 = s.v 0 (L j).1 ^ 2 := by
    unfold lift mirror
    split <;> simp
  change P (lift L b (s.v 0)) = _ * C (lift L b (s.a 0))^2
  rw [gain L b hk]
  unfold P
  simp_rw [e]
  rw [copies L (fun i => s.v 0 i ^ 2),Nat.cast_mul]
  unfold P at init
  rw [init]
  ring

/-- No decoder of the normalized cosine history is right at every size. -/
theorem nonidentifiable_size (hn : 0 < n) (s : Flow n) (read : (ℝ → ℝ) → ℕ) :
    ∃ m : ℕ, ∃ r : Flow m, 0 < m ∧ (∀ t, C (r.a t) = C (s.a t)) ∧
      read (fun t => C (r.a t)) ≠ m := by
  by_cases h : read (fun t => C (s.a t)) = n
  · let L : Layout n 2 := finProdFinEquiv.symm
    let r := replicateFlow L (fun _ => false) (by decide) s
    have e (t : ℝ) : C (r.a t) = C (s.a t) := gain L (fun _ => false) (by decide) (s.a t)
    refine ⟨n*2,r,by omega,e,?_⟩
    simp_rw [e,h]
    omega
  · exact ⟨n,s,hn,fun _ => rfl,h⟩

/-- Ordered pairs sampled without replacement. The diagonal contributes zero. -/
def distinctPair (x : Fin n → ℝ) :=
  (∑ i, ∑ j, (cos (x i)-cos (x j))^2)/((n:ℝ)*(n-1:ℝ))

theorem recover_size (hn : 1 < n) (x : Fin n → ℝ) (hv : 0 < variance x) :
    distinctPair x / (distinctPair x - 2*(variance x/n)) = (n:ℝ) := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have m : 0 < (n:ℝ)-1 := by linarith
  unfold distinctPair
  rw [FixedWindow.pairs (by omega)]
  have e : 2*(n:ℝ)*variance x/(n*(n-1:ℝ))-2*(variance x/n) =
      2*variance x/(n*(n-1:ℝ)) := by field_simp; ring
  rw [e]
  field_simp

/-- Without reflections, even access to every single-path statistic loses multiplicity. -/
theorem all_paths (L : Layout n k) (hk : 0 < k) (s : Flow n) :
    meanPath (replicateFlow L (fun _ => false) hk s) = meanPath s := by
  funext F
  let f := fun i => F (fun t => s.a t i) (fun t => s.v t i)
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  change (∑ j, f (L j).1)/((n*k:ℕ):ℝ) = (∑ i, f i)/n
  rw [copies L f,Nat.cast_mul,mul_comm (n:ℝ),mul_div_mul_left _ _ p.ne']

/-- Separating n and n+1 is harder than detecting the exclusion of self-pairs. -/
theorem adjacent (m V : ℝ) (hm : 1 < m) :
    2*m*V/(m-1) - 2*(m+1)*V/m = 2*V/(m*(m-1)) := by
  have p : 0 < m := by linarith
  have q : 0 < m-1 := by linarith
  field_simp
  ring

end
end DeepThought.Replication
