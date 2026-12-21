import GapWords
import PhaseDeadline
namespace DeepThought.GapOrbit
open GapWords PhaseDeadline
noncomputable section

abbrev Tor (d : ℕ) := Fin d → Circle1
def step (q d : ℕ) (x : Tor d) := x + rates q d
def point (q d i : ℕ) : Tor d := (step q d)^[i] 0

theorem separated {q d i j : ℕ} (hq : 2 ≤ q) (hi : i < q^d) (hj : j < q^d)
    (h : dist (point q d i) (point q d j) < 1/(q:ℝ)) : i = j := by
  have forward (a b : ℕ) (l : a < b) (u : b < q^d)
      (e : dist (point q d a) (point q d b) < 1/(q:ℝ)) : False := by
    have eq : point q d b = (step q d)^[b-a] (point q d a) := by
      unfold point
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le]
    rw [eq] at e
    have t := lower (q:=q) (n:=b-a) (by omega) (by omega) (point q d a) e
    omega
  rcases lt_trichotomy i j with l|e|l
  · exact (forward i j l hj h).elim
  · exact e
  · exact (forward j i l hi (by rwa [dist_comm])).elim

def paint (q d : ℕ) (label : ℕ → Bool) (r : ℝ) (x : Tor d) : Bool := by
  classical
  exact decide (∃ i < q^d, label i = true ∧ dist (point q d i) x < r)

theorem paints {q d i : ℕ} (hq : 2 ≤ q) (label : ℕ → Bool)
    (hi : i < q^d) {r : ℝ} (hr : 0 < r) (le : r ≤ 1/(q:ℝ)) :
    paint q d label r (point q d i) = label i := by
  classical
  unfold paint
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,b,l⟩
    rwa [← separated hq hj hi (l.trans_le le)]
  · exact fun b => ⟨i,hi,b,by simpa⟩

theorem two_sided {q d i : ℕ} (hq : 2 ≤ q) (label : ℕ → Bool)
    (hi : i < q^d) (x : Tor d)
    (close : dist (point q d i) x < (1/(q:ℝ))/2) :
    paint q d label ((1/(q:ℝ))/2) x = label i := by
  classical
  unfold paint
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,b,l⟩
    have e : j = i := separated hq hj hi
      (by linarith [dist_triangle_right (point q d j) (point q d i) x])
    rwa [← e]
  · exact fun b => ⟨i,hi,b,close⟩

def Contains (m N : ℕ) (label : ℕ → Bool) :=
  ∀ w ∈ words m, ∃ i, i + m < N ∧ scan Nat.succ label (m+1) i = w ++ [true]

theorem transfer {q d m : ℕ} (hq : 2 ≤ q) (label : ℕ → Bool)
    (h : Contains m (q^d) label) :
    Robust (step q d) (paint q d label (1/(q:ℝ))) (1/(q:ℝ)) m := by
  have qp : 0 < q := by omega
  have s (i k : ℕ) (l : i + k ≤ q^d) :
      scan (step q d) (paint q d label (1/(q:ℝ))) k (point q d i) =
      scan Nat.succ label k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have e : step q d (point q d i) = point q d (i+1) :=
        (Function.iterate_succ_apply' _ _ _).symm
      rw [scan,scan,paints hq label (by omega) (by positivity) le_rfl,e,ih (i+1) (by omega)]
  intro w hw
  obtain ⟨i,l,b⟩ := h w hw
  refine ⟨point q d i,(s i (m+1) (by omega)).trans b,?_⟩
  intro j lj
  have e : (step q d)^[j] (point q d i) = point q d (j+i) :=
    (Function.iterate_add_apply _ _ _ _).symm
  rw [e,paints hq label (by omega) (by positivity) le_rfl]
  intro a y hy
  classical
  exact decide_eq_true ⟨j+i,by omega,a,hy⟩

private theorem scan_copy {A : Type} (f : A → A) (r : A → Bool) (label : ℕ → Bool)
    (s : A) (i k : ℕ) (matchAt : ∀ j < k, label (i+j) = r (f^[j] s)) :
    scan Nat.succ label k i = scan f r k s := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    have a : label i = r s := matchAt 0 (by omega)
    rw [scan,scan,a]
    congr 1
    apply ih
    intro j l
    rw [show i.succ + j = i + (j+1) by omega]
    exact matchAt (j+1) (by omega)

theorem blocks {n N : ℕ} (room : Nat.fib (n+3) * (n+3) ≤ N) :
    ∃ label, Contains (n+2) N label := by
  classical
  let A := ↥(words (n+2))
  let idx := Fintype.equivFin A
  let base : A → ℕ := fun w => (idx w).val * (n+3)
  let addr : A × Fin (n+3) → ℕ := fun p => base p.1 + p.2.val
  have inj : Function.Injective addr := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    change (idx x).val * (n+3) + i.val = (idx y).val * (n+3) + j.val at e
    have eq : (idx x).val = (idx y).val := by
      rcases lt_trichotomy (idx x).val (idx y).val with l|l|l
      · have a := Nat.mul_le_mul_right (n+3) l
        rw [Nat.succ_mul] at a
        omega
      · exact l
      · have a := Nat.mul_le_mul_right (n+3) l
        rw [Nat.succ_mul] at a
        omega
    obtain rfl := idx.injective (Fin.ext eq)
    have : i = j := Fin.ext (by omega)
    rw [this]
  have ex : ∀ w : A, ∃ x, scan (cycle n) (lamp n) (n+3) x = w.val ++ [true] :=
    fun w => attained n w.val w.property
  choose pick hp using ex
  let bit := fun p : A × Fin (n+3) => lamp n ((cycle n)^[p.2.val] (pick p.1))
  let label := Function.extend addr bit (fun _ => false)
  refine ⟨label,?_⟩
  intro w hw
  let a : A := ⟨w,hw⟩
  refine ⟨base a,?_,(scan_copy (cycle n) (lamp n) label (pick a) (base a) (n+3) ?_).trans (hp a)⟩
  · have l := Nat.mul_le_mul_right (n+3) (idx a).isLt
    have size : Fintype.card A = Nat.fib (n+3) := by simp [A,count]
    rw [Nat.succ_mul] at l
    rw [← size] at room
    unfold base
    omega
  · intro j hj
    exact inj.extend_apply bit (fun _ => false) (a,⟨j,hj⟩)

theorem sufficient {n q d : ℕ} (hq : 2 ≤ q)
    (room : Nat.fib (n+3) * (n+3) ≤ q^d) :
    ∃ read, Robust (step q d) read (1/(q:ℝ)) (n+2) := by
  obtain ⟨label,h⟩ := blocks room
  exact ⟨_,transfer hq label h⟩

def harmonics (q d : ℕ) (z : Circle1) : Tor d :=
  fun i => (q^(d-(i.val+1))) • z

theorem single_rate {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    rates q d = harmonics q d (↑(1/(q:ℝ)^d)) := by
  funext i
  simp only [harmonics, rates, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have eq : (q:ℝ)^d = (q:ℝ)^(d-(i.val+1)) * (q:ℝ)^(i.val+1) := by
    rw [← pow_add,Nat.sub_add_cancel i.isLt]
  rw [eq]
  have qp : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  congr 1
  field_simp

theorem one_phase {q : ℕ} (hq : 2 ≤ q) (d j : ℕ) :
    point q d j = harmonics q d (j • (↑(1/(q:ℝ)^d) : Circle1)) := by
  induction j with
  | zero => ext i; simp [point,harmonics]
  | succ j ih =>
    have e : point q d (j+1) = point q d j + rates q d :=
      Function.iterate_succ_apply' _ _ _
    rw [e, ih, single_rate hq d, succ_nsmul]
    funext i
    simp [harmonics, smul_add]

-- A neighbouring tick can flip the label after an extremely small
-- change of the generating phase, even when the output phases are robust.
theorem master_limit {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (sensor : Tor d → Bool) (j : ℕ)
    (yes : sensor (point q d j) = true)
    (no : sensor (point q d (j+1)) = false)
    {δ : ℝ} (stable : ∀ z : Circle1, dist (j • (↑(1/(q:ℝ)^d) : Circle1)) z < δ →
       sensor (harmonics q d z) = sensor (point q d j)) : δ ≤ 1/(q:ℝ)^d := by
  by_contra! l
  let u : Circle1 := ↑(1/(q:ℝ)^d)
  have hpow : (2 : ℝ) ≤ (q:ℝ)^d := by
    exact_mod_cast (hq.trans (Nat.le_self_pow (by omega) q))
  have hu : ‖u‖ = 1/(q:ℝ)^d := by
    have hp : 0 < (q:ℝ)^d := by linarith
    unfold u
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,abs_of_pos (by positivity)]
    rw [abs_of_pos (by positivity),abs_one]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have a : dist (j • u) ((j+1) • u) < δ := by
    rw [succ_nsmul,dist_eq_norm,← sub_sub,sub_self,zero_sub,norm_neg,hu]
    exact l
  rw [one_phase hq] at no
  have bad := stable _ a
  exact Bool.noConfusion (no.symm.trans (bad.trans yes))

end
end DeepThought.GapOrbit
