import TimingNoise

namespace DeepThought.TimingSum
open DeepThought.TimingNoise DeepThought.PhaseAction
open DeepThought.StaggeredAction (tent)
noncomputable section

def digit (K : ℕ) (u : Word) (k : ℕ) := signal K u k mid
def readout (K : ℕ) (u : Word) := ∑' k, digit K u k
def base (K : ℕ) (u : Word) (n : ℕ) := ∑ k ∈ Finset.range n, digit K u k
def margin (K n : ℕ) := 2 * peak K n / 3

theorem tail (K n : ℕ) :
    HasSum (fun j => peak K (j+n)) (4 * peak K n / 3) := by
  have g := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left (peak K n)
  have e (j : ℕ) : peak K (j+n) = peak K n * (1/4:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add,quarter,ih,pow_succ]; ring
  simp_rw [e]
  convert g using 1
  ring

theorem finite (K : ℕ) (u : Word) : Summable (digit K u) := by
  have h : Summable (peak K) := by simpa using (tail K 0).summable
  exact h.of_norm_bounded (fun k => by simpa [Real.norm_eq_abs,digit] using envelope K u k mid)

theorem trace (K : ℕ) (u : Word) (t : unitInterval) :
    HasSum (fun k => signal K u k t) (readout K u * (2*tent t)) := by
  have e : (fun k => signal K u k t) = fun k => digit K u k * (2*tent t) := by
    funext k
    rw [digit,atMid,signal]
    split <;> ring
  rw [e]
  exact (finite K u).hasSum.mul_right _

theorem splitSum (K : ℕ) (u : Word) (n : ℕ) :
    readout K u = base K u n + digit K u n + ∑' j, digit K u (j+(n+1)) := by
  rw [readout,← (finite K u).sum_add_tsum_nat_add (n+1),Finset.sum_range_succ]
  rfl

theorem recover (K : ℕ) (u : Word) (n : ℕ) (y : ℝ)
    (h : |y - readout K u| < margin K n) : base K u n < y ↔ u n = true := by
  have a := (summable_nat_add_iff (f:=digit K u) (n+1)).mpr (finite K u)
  have g := tail K (n+1)
  have b : |∑' j, digit K u (j+(n+1))| ≤ 4 * peak K (n+1) / 3 := by
    rw [abs_le,← g.tsum_eq,← tsum_neg]
    exact ⟨Summable.tsum_le_tsum (fun j => (abs_le.mp (envelope K u (j+(n+1)) mid)).1)
      g.summable.neg a, Summable.tsum_le_tsum
      (fun j => (abs_le.mp (envelope K u (j+(n+1)) mid)).2) a g.summable⟩
  rw [quarter,abs_le] at b
  rw [splitSum K u n,digit,atMid,abs_lt,margin] at h
  cases e : u n <;> simp [e] at h ⊢ <;> linarith

def edge (u : Word) (n : ℕ) (b : Bool) : Word :=
  fun k => if k < n then u k else if k = n then b else !b

theorem boundary (K : ℕ) (u : Word) (n : ℕ) (b : Bool) :
    readout K (edge u n b) = base K u n + (if b then margin K n else -margin K n) := by
  have e : base K (edge u n b) n = base K u n := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [digit,atMid,edge,Finset.mem_range.mp hj]
  have g := (tail K (n+1)).tsum_eq
  rw [quarter] at g
  rw [splitSum K _ n,e]
  cases b <;> simp [digit,atMid,edge,show ∀ j : ℕ, ¬j+(n+1) < n from fun j => by omega,
    show ∀ j : ℕ, j+(n+1) ≠ n from fun j => by omega,tsum_neg,margin] <;> linarith

def guaranteed (K n : ℕ) (r : ℝ) :=
  ∀ (u v : Word) (y : ℝ), |y-readout K u| ≤ r → |y-readout K v| ≤ r →
    ∀ k ≤ n, u k = v k

theorem sharp (K n : ℕ) (r : ℝ) : guaranteed K n r ↔ r < margin K n := by
  constructor
  · intro h
    by_contra! hr
    let u : Word := fun _ => false
    have m : 0 ≤ margin K n := by
      unfold margin peak DeepThought.EnergyTail.amp; positivity
    have e := h (edge u n true) (edge u n false) (base K u n)
      (by rw [boundary,abs_le]; simp only [ite_true]; constructor <;> linarith)
      (by rw [boundary,abs_le]; simp; constructor <;> linarith) n le_rfl
    simp [edge] at e
  · intro hr u v y hu hv k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have m : peak K n ≤ peak K k := by
        unfold peak DeepThought.EnergyTail.amp
        exact div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
      have a : r < margin K k := by unfold margin at *; linarith
      have e : base K u k = base K v k := by
        apply Finset.sum_congr rfl
        intro j hj
        have l := Finset.mem_range.mp hj
        simp only [digit,atMid,ih j l (l.le.trans hk)]
      have p := recover K u k y (hu.trans_lt a)
      rw [e] at p
      have b := p.symm.trans (recover K v k y (hv.trans_lt a))
      cases x : u k <;> cases z : v k <;> simp [x,z] at b ⊢

theorem faithful (K : ℕ) : Function.Injective (readout K) := by
  intro u v h
  funext k
  have m : 0 < margin K k := by unfold margin peak DeepThought.EnergyTail.amp; positivity
  exact (sharp K k 0).mpr m u v (readout K u) (by simp) (by simp [h]) k le_rfl

theorem embedding (K : ℕ) : Topology.IsClosedEmbedding (readout K) := by
  have c : Continuous (readout K) := by
    unfold readout
    apply continuous_tsum
      (u:=peak K)
    · intro i
      have f : Continuous (fun b : Bool => if b then peak K i else -peak K i) :=
        continuous_of_discreteTopology
      simp only [digit,atMid]
      exact f.comp (continuous_apply i)
    · simpa using (tail K 0).summable
    · intro i u
      rw [Real.norm_eq_abs]
      exact envelope K u i mid
  exact c.isClosedEmbedding (faithful K)

def matchesTrace (K : ℕ) (r : ℝ) (u : Word) (z : unitInterval → ℝ) :=
  ∀ t, |z t - ∑' k, signal K u k t| ≤ r

theorem history (K n : ℕ) (r : ℝ) :
    (∀ (u v : Word) (z : unitInterval → ℝ), matchesTrace K r u z →
      matchesTrace K r v z → ∀ k ≤ n, u k = v k) ↔ r < margin K n := by
  rw [← sharp]
  constructor
  · intro h u v y hu hv
    have lift (w : Word) (hw : |y - readout K w| ≤ r) :
        matchesTrace K r w (fun t => y * (2 * tent t)) := by
      intro t
      have lo : 0 ≤ (t:ℝ) := t.property.1
      have hi : (t:ℝ) ≤ 1 := t.property.2
      have ht : 0 ≤ tent t := le_min lo (by linarith)
      have ht' : 2*tent t ≤ 1 := by unfold tent; rw [min_def]; split <;> linarith
      rw [(trace K w t).tsum_eq,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*tent t)]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht').trans hw
    exact h u v _ (lift u hu) (lift v hv)
  · intro h u v z hu hv
    have m (w : Word) (hw : matchesTrace K r w z) : |z mid - readout K w| ≤ r := by
      have a := hw mid
      simpa only [digit,readout] using a
    exact h u v _ (m u hu) (m v hv)

end
end DeepThought.TimingSum
