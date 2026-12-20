import RealRings

namespace DeepThought.BinaryRead
open Complex Filter Topology DeepThought.SparseEar DeepThought.RealRead
open DeepThought.ClockPrecision DeepThought.CollectiveRead DeepThought.MovingBlindSpot
noncomputable section

def idx (n : ℕ) := n.unpair.1
def cut (n : ℕ) := (Encodable.decode n.unpair.2.unpair.1 : Option ℚ).getD 0
def stamp (n : ℕ) : ℝ := 4^n + 2^(idx n)/2

theorem ordered : StrictMono stamp := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : idx n ≤ n := by simpa [idx] using Nat.left_le_pair n.unpair.1 n.unpair.2
  have u : (2:ℝ)^(idx n) ≤ 4^n :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  unfold stamp
  rw [pow_succ]
  linarith [show 0 < (4:ℝ)^n by positivity, show 0 < (2:ℝ)^idx (n+1) by positivity]

def covers (keep : ℕ → Prop) :=
  ∀ (k : ℕ) (q : ℚ) (N : ℕ), ∃ n ≥ N, keep n ∧ idx n = k ∧ cut n = q

theorem full : covers (fun _ => True) := by
  intro k q N
  refine ⟨Nat.pair k (Nat.pair (Encodable.encode q) N),
    (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _), ?_⟩
  simp [idx,cut,Encodable.encodek]

/-- Partition observations by a fourth coordinate of the public schedule. -/
def channel (n : ℕ) := n.unpair.2.unpair.2.unpair.1

theorem channelCovers (i : ℕ) : covers (fun n => channel n = i) := by
  intro k q N
  refine ⟨Nat.pair k (Nat.pair (Encodable.encode q) (Nat.pair i N)),
    ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)).trans (Nat.right_le_pair _ _), ?_⟩
  simp [channel,idx,cut,Encodable.encodek]

theorem returns (x : ℕ → ℂ) (hx : Summable x) (s : ℝ) :
    Tendsto (fun n : ℕ => hear x (4^n+s)) atTop (𝓝 (hear x s)) := by
  apply tendsto_tsum_of_dominated_convergence
    (f:=fun n : ℕ => fun j => x j * tone (4^n+s) j)
    (g:=fun j => x j * tone s j) hx.norm
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    have loop : tone (4^n+s) j = tone s j := by
      rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]
      change tone (4^n) j * tone s j = _
      rw [silent _ _ hn,one_mul]
    simp only [loop]
  · exact Eventually.of_forall (fun n j => by
      simp only [norm_mul,tone,norm_exp_ofReal_mul_I,mul_one,le_refl])

def bit (x : ℕ → ℂ) (a : ℝ) (e : ℕ → ℝ) (n : ℕ) : Bool :=
  decide ((cut n : ℝ) < (hear x (stamp n)).re + a + e n)

theorem limit (x : ℕ → ℂ) (hx : Summable x) (a : ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => (hear x (4^n+2^k/2)).re + a + e n)
      atTop (𝓝 (reading x a k)) := by
  simpa [reading,Function.comp_def] using
    (((continuous_re.continuousAt.tendsto.comp (returns x hx (2^k/2))).add_const a).add he)

variable {x y : ℕ → ℂ} {a b : ℝ} {e f : ℕ → ℝ} {keep : ℕ → Prop}

theorem comparison (hx : Summable x) (hy : Summable y)
    (he : Tendsto e atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0)) (hc : covers keep)
    (same : ∀ᶠ n in atTop, keep n → bit x a e n = bit y b f n) (k : ℕ) :
    reading y b k ≤ reading x a k := by
  by_contra! gap
  obtain ⟨q,l,r⟩ := exists_rat_btwn gap
  obtain ⟨N,hN⟩ := eventually_atTop.1 (same.and
    (((limit x hx a e he k).eventually (gt_mem_nhds l)).and
     ((limit y hy b f hf k).eventually (lt_mem_nhds r))))
  obtain ⟨n,hn,kept,i,c⟩ := hc k q N
  obtain ⟨eq,u,v⟩ := hN n hn
  specialize eq kept
  simp [bit,stamp,i,c,not_lt.mpr (le_of_lt u),v] at eq

theorem determine (hx : Summable x) (hy : Summable y)
    (he : Tendsto e atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0)) (hc : covers keep)
    (same : ∀ᶠ n in atTop, keep n → bit x a e n = bit y b f n) :
    x = y ∧ a = b := by
  apply doubling _ _ hx hy
  funext k
  exact le_antisymm (comparison hy hx hf he hc
    (same.mono fun _ h hk => (h hk).symm) k) (comparison hx hy he hf hc same k)

theorem rings {z w : Phases ℕ} (i : ℕ) (he : Tendsto e atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0))
    (same : ∀ᶠ n in atTop, channel n = i → bit (coeff z) a e n = bit (coeff w) b f n) :
    z = w ∧ a = b := by
  obtain ⟨h,eq⟩ := determine (finiteSignal z) (finiteSignal w) he hf (channelCovers i) same
  refine ⟨?_,eq⟩
  funext j
  exact Subtype.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr (DeepThought.EnergyTail.pos j).ne')
    (congrFun h j))

end
end DeepThought.BinaryRead
