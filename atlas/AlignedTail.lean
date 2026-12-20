import Mathlib
noncomputable section
namespace DeepThought.AlignedTail
open Real Finset Filter

def w (j : ℕ) : ℝ := (1/5:ℝ)^j
def wave (N : ℕ) (c : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  w (N+j) * c j * sin (w (N+j)*t)
def record (N : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑' j, wave N c t j
def bounded (c : ℕ → ℝ) := ∀ j, |c j| ≤ 1
def fits (N : ℕ) (ε : ℝ) :=
  ∃ y : ℝ → ℝ, ∀ c, bounded c → ∀ t : ℝ, |record N c t - y t| ≤ ε

theorem pos (j : ℕ) : 0 < w j := by unfold w; positivity

theorem geo (N : ℕ) : HasSum (fun j => w (N+j)) (5*w N/4) := by
  have h := (hasSum_geometric_of_lt_one (r:=(1/5:ℝ)) (by norm_num) (by norm_num)).mul_left (w N)
  convert h using 1
  · funext j; simp [w,pow_add]
  · ring

theorem envelope (N : ℕ) {c : ℕ → ℝ} (t B : ℝ) (hb : 0 ≤ B) (h : ∀ j, |c j| ≤ B) :
    Summable (wave N c t) ∧ |record N c t| ≤ 5*w N/4 * B := by
  have g := (geo N).mul_right B
  have m : ∀ j, ‖wave N c t j‖ ≤ w (N+j)*B := by
    intro j
    rw [Real.norm_eq_abs,wave,abs_mul,abs_mul,abs_of_pos (pos _)]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (h j) (pos (N+j)).le)
      (abs_sin_le_one (w (N+j)*t)) (abs_nonneg _) (mul_nonneg (pos _).le hb)
  have hs := Summable.of_norm (g.summable.of_nonneg_of_le (fun _ => norm_nonneg _) m)
  exact ⟨hs, by rw [← Real.norm_eq_abs]; exact hs.hasSum.norm_le_of_bounded g m⟩

def peak (k : ℕ) := π/2 * 5^k

theorem sync (j k : ℕ) (h : j ≤ k) : sin (w j * peak k) = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  have p : ∃ n : ℕ, (5:ℝ)^m = 1 + n*4 := by
    induction m with
    | zero => exact ⟨0,by norm_num⟩
    | succ i ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨5*n+1,by rw [pow_succ,hn]; push_cast; ring⟩
  obtain ⟨n,hn⟩ := p
  rw [show w j * peak (j+m) = π/2 + n*(2*π) by
    unfold w peak; rw [pow_add,hn,div_pow,one_pow]; field_simp; ring,
    sin_add_nat_mul_two_pi,sin_pi_div_two]

theorem sharp (N : ℕ) (ε : ℝ) : fits N ε ↔ 5*w N/4 ≤ ε := by
  constructor
  · rintro ⟨y,hy⟩
    apply le_of_tendsto_of_tendsto' (geo N).tendsto_sum_nat tendsto_const_nhds
    intro k
    let c (s : ℝ) (j : ℕ) := if j < k then s else 0
    have e (s : ℝ) : record N (c s) (peak (N+k)) = (∑ j ∈ range k, w (N+j))*s := by
      unfold record
      rw [tsum_eq_sum (s := range k),sum_mul]
      · apply sum_congr rfl
        intro j hj
        have b := mem_range.mp hj
        simp [wave,c,b,sync (N+j) (N+k) (by omega)]
      · intro j hj
        simp [wave,c,mt mem_range.mpr hj]
    have b (s : ℝ) (hs : |s| ≤ 1) : bounded (c s) := by
      intro j; unfold c; split <;> simp [hs]
    have a := (abs_le.mp (hy _ (b 1 (by norm_num)) (peak (N+k)))).2
    have z := (abs_le.mp (hy _ (b (-1) (by norm_num)) (peak (N+k)))).1
    rw [e] at a z
    linarith
  · intro h
    exact ⟨fun _ => 0,fun c hc t => by
      rw [sub_zero]; simpa using (envelope N t 1 (by norm_num) hc).2.trans (by simpa using h : 5*w N/4*1 ≤ ε)⟩

theorem infinite {ε : ℝ} (he : 0 < ε) : ∃ N, fits N ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (y:=(1/5:ℝ)) (by positivity : 0 < ε*4/5) (by norm_num)
  exact ⟨n,(sharp n ε).mpr (by unfold w; linarith)⟩

def probe (k : ℕ) := (2*π/5) * 5^k

theorem quiet (j k : ℕ) (h : j < k) : sin (w j * probe k) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from h)
  rw [show w j * probe (j+1+m) = 0 + ((5^m:ℕ):ℝ)*(2*π) by
    unfold w probe; rw [pow_add,pow_succ,div_pow,one_pow]; push_cast; field_simp; ring,
    sin_add_nat_mul_two_pi,sin_zero]

theorem contract (N : ℕ) (c : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ j, |c j| ≤ B) (zero : ∀ k, record N c (probe (N+k)) = 0)
    (k : ℕ) : |c k| ≤ B/2 := by
  let t := probe (N+k)
  have p : ∑ j ∈ range (k+1), wave N c t j = w (N+k)*c k*sin (2*π/5) := by
    rw [sum_range_succ,sum_eq_zero]
    · have e : w (N+k)*t = 2*π/5 := by
        unfold t w probe; rw [div_pow,one_pow]; field_simp
      simp [wave,e]
    · intro j hj
      have a := mem_range.mp hj
      simp [wave,t,quiet (N+j) (N+k) (by omega)]
  have q := (envelope N t B hb h).1.sum_add_tsum_nat_add (k+1)
  rw [p,show (∑' j, wave N c t j) = 0 from zero k] at q
  let u (j : ℕ) := c (j+(k+1))
  have tail := (envelope (N+k+1) t B hb (c:=u) (fun j => h (j+(k+1)))).2
  have e : record (N+k+1) u t = - (w (N+k)*c k*sin (2*π/5)) := by
    rw [← eq_neg_of_add_eq_zero_right q]
    unfold record
    apply tsum_congr
    intro j
    simp only [wave,u,show N+k+1+j=N+(j+(k+1)) by omega]
  have s : 1/2 ≤ sin (2*π/5) := by
    have z := mul_le_sin (by positivity : (0:ℝ) ≤ 2*π/5) (by linarith [Real.pi_pos] : 2*π/5 ≤ π/2)
    rw [show 2/π*(2*π/5) = 4/5 by field_simp; ring] at z
    linarith
  rw [e,abs_neg,abs_mul,abs_mul,abs_of_pos (pos _),abs_of_pos (by linarith : 0 < sin (2*π/5)),
      show w (N+k+1) = w (N+k)/5 by unfold w; rw [pow_succ]; ring] at tail
  apply le_of_mul_le_mul_left _ (pos (N+k))
  linarith [mul_le_mul_of_nonneg_left s (mul_nonneg (pos (N+k)).le (abs_nonneg (c k)))]

theorem exactRead (N : ℕ) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (eq : ∀ k, record N c (probe (N+k)) = record N b (probe (N+k))) : c = b := by
  have z (k : ℕ) : record N (c-b) (probe (N+k)) = 0 := by
    let t := probe (N+k)
    have e := ((envelope N t 1 (by norm_num) hc).1.hasSum.sub
      (envelope N t 1 (by norm_num) hb).1.hasSum).tsum_eq
    rw [← sub_eq_zero.mpr (eq k)]
    unfold record
    rw [← e]
    apply tsum_congr
    intro j
    simp [wave,t,mul_sub,sub_mul]
  have step (m : ℕ) : ∀ j, |(c-b) j| ≤ 2*(1/2:ℝ)^m := by
    induction m with
    | zero =>
      intro j
      simp only [Pi.sub_apply,pow_zero,mul_one]
      linarith [abs_sub (c j) (b j),hc j,hb j]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact contract N (c-b) _ (by positivity) ih z
  funext j
  by_contra ne
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (y:=(1/2:ℝ))
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))) (by norm_num)
  have e := step m j
  rw [Pi.sub_apply] at e
  linarith

def splice (N : ℕ) (p c : ℕ → ℝ) (j : ℕ) := if j < N then p j else c (j-N)

set_option maxHeartbeats 1200000 in
theorem splitTrace (N : ℕ) {p c : ℕ → ℝ} (hp : bounded p) (hc : bounded c) (t : ℝ) :
    record 0 (splice N p c) t = (∑ j ∈ range N, wave 0 p t j) + record N c t := by
  have h : bounded (splice N p c) := by
    intro j; unfold splice; split
    · exact hp j
    · exact hc _
  rw [record, ← (envelope 0 t 1 (by norm_num) h).1.sum_add_tsum_nat_add N]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    simp [wave,splice,mem_range.mp hj]
  · apply tsum_congr
    intro j
    have e : splice N p c (j+N) = c j := by simp [splice]
    simp only [wave,e,Nat.zero_add]
    rw [Nat.add_comm j N]

theorem fixedSystem (N : ℕ) {p : ℕ → ℝ} (hp : bounded p) (ε : ℝ) :
    (∃ y : ℝ → ℝ, ∀ c, bounded c → ∀ t : ℝ, |record 0 (splice N p c) t - y t| ≤ ε)
    ↔ 5*w N/4 ≤ ε := by
  rw [← sharp]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨fun t => y t - ∑ j ∈ range N, wave 0 p t j,?_⟩
    intro c hc t
    have e := h c hc t
    rw [splitTrace N hp hc] at e
    convert e using 2
    ring
  · rintro ⟨y,h⟩
    refine ⟨fun t => (∑ j ∈ range N, wave 0 p t j) + y t,?_⟩
    intro c hc t
    rw [splitTrace N hp hc,add_sub_add_left_eq_sub]
    exact h c hc t

theorem continuousRecord (N : ℕ) {c : ℕ → ℝ} (hc : bounded c) : Continuous (record N c) := by
  unfold record
  apply continuous_tsum (u := fun j => w (N+j)) _ (geo N).summable
  · intro j t
    rw [Real.norm_eq_abs,wave,abs_mul,abs_mul,abs_of_pos (pos _)]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (hc j) (pos (N+j)).le)
      (abs_sin_le_one (w (N+j)*t)) (abs_nonneg _) (by simpa using (pos (N+j)).le : 0 ≤ w (N+j)*1)
  · intro j; unfold wave; fun_prop

end DeepThought.AlignedTail
