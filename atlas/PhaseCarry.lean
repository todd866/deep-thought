import SweepClock
namespace DeepThought.PhaseCarry
open Function DeepThought.LapProgram DeepThought.SweepClock
abbrev Phase := Set.Ico (0:ℝ) 1
structure Rate where
  val : ℝ
  pos : 0 < val
  small : val < 1
variable (r : Rate) {L : ℕ}

noncomputable def rotate : Equiv.Perm Phase where
  toFun x := ⟨if x.val+r.val < 1 then x.val+r.val else x.val+r.val-1,by
    obtain ⟨a,b⟩ := x.property
    constructor <;> split <;> linarith [r.pos,r.small]⟩
  invFun x := ⟨if x.val < r.val then x.val-r.val+1 else x.val-r.val,by
    obtain ⟨a,b⟩ := x.property
    constructor <;> split <;> linarith [r.pos,r.small]⟩
  left_inv := by
    intro x
    obtain ⟨a,b⟩ := x.property
    apply Subtype.ext
    dsimp
    split_ifs <;> linarith [r.pos,r.small]
  right_inv := by
    intro x
    obtain ⟨a,b⟩ := x.property
    apply Subtype.ext
    dsimp
    split_ifs <;> linarith [r.pos,r.small]

noncomputable def choice (x : Phase) : ℕ := if x.val+r.val < 1 then 1 else 0
abbrev Machine (L : ℕ) := Phase × State L 3 2

noncomputable def lap (L : ℕ) : Equiv.Perm (Machine L) where
  toFun z := (rotate r z.1,block L (choice r z.1) z.2)
  invFun z := ((rotate r).symm z.1,(block L (choice r ((rotate r).symm z.1))).symm z.2)
  left_inv := by rintro ⟨s,x⟩; simp
  right_inv := by rintro ⟨s,x⟩; simp

noncomputable def traceAt (z : Machine L) (t : ℕ) := (lap r L)^[t] z

theorem bound (x : Phase) : choice r x < 3 := by unfold choice; split <;> decide

theorem update (z : Machine L) (t : ℕ) :
    (traceAt r z (t+1)).2 = DeepThought.JitterWidth.advance (U L 3 2) (V L 3 gates) 3
      (choice r (traceAt r z t).1) 6 (traceAt r z t).2 := by
  rw [traceAt,iterate_succ_apply']
  let a := choice r (traceAt r z t).1
  change block L a (traceAt r z t).2 = _
  have h : a < 3 := bound r _
  change _ = DeepThought.JitterWidth.advance _ _ _ a _ _
  simp only [block,Equiv.trans_apply,Equiv.Perm.coe_pow,DeepThought.JitterWidth.advance,
    min_eq_left (by omega : 3 ≤ 6-a),min_eq_left (by omega : a ≤ 6),
    show 6-(a+3) = 3-a by omega]

theorem display (hl : 2 ≤ L) {z : Machine L} (hz : Start 0 z.2) (t : ℕ) :
    Start t (traceAt r z t).2 := by
  induction t with
  | zero => exact hz
  | succ t ih =>
    rw [update]
    exact (clock hl (by decide : 0 < 3) (by decide) gates).step _ _ ih _ (bound r _)

def height (z : Machine L) : ℝ := z.1.val + z.2.2.val

theorem increment (hl : 2 ≤ L) {z : Machine L} (hz : Start 0 z.2) (t : ℕ) :
    ∃ m : ℤ, height (traceAt r z (t+1)) = height (traceAt r z t) + r.val - 2*m := by
  have inv : ∀ a < 3, Involutive (gates a) := by
    intro a _ b
    unfold gates
    split <;> simp
  have e : (traceAt r z (t+1)).1 = rotate r (traceAt r z t).1 := by
    rw [traceAt,iterate_succ_apply']; rfl
  unfold height
  rw [e,update,gate hl gates inv (by exact ⟨1,rfl⟩) (display r hl hz t) (bound r _)]
  generalize traceAt r z t = y
  change ∃ m : ℤ, (if y.1.val+r.val < 1 then y.1.val+r.val else y.1.val+r.val-1) +
    ((gates (choice r y.1) y.2.2).val : ℝ) = _
  by_cases h : y.1.val+r.val < 1
  · exact ⟨0,by simp [choice,h,gates]; ring⟩
  · generalize y.2.2 = b
    fin_cases b
    · exact ⟨0,by simp [choice,h,gates]⟩
    · exact ⟨1,by simp [choice,h,gates]; ring⟩

theorem displacement (hl : 2 ≤ L) {z : Machine L} (hz : Start 0 z.2) (t d : ℕ) :
    ∃ m : ℤ, height (traceAt r z (t+d)) - height (traceAt r z t) = d*r.val - 2*m := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨m,e⟩ := ih
    obtain ⟨j,f⟩ := increment r hl hz (t+d)
    refine ⟨m+j,?_⟩
    rw [← Nat.add_assoc,f]
    push_cast
    linarith

theorem close {a b : Machine L} (h : a.2.2 = b.2.2) : |height a-height b| < 1 := by
  unfold height
  rw [h,abs_lt]
  constructor <;> linarith [a.1.property.1,a.1.property.2,b.1.property.1,b.1.property.2]


theorem unique {a : ℝ} {m j : ℤ} (h : |a-2*m| < 1) (g : |a-2*j| < 1) : m = j := by
  rw [abs_lt] at h g
  have l : (m : ℝ) < ↑(j+1 : ℤ) := by push_cast; linarith
  have u : (j : ℝ) < ↑(m+1 : ℤ) := by push_cast; linarith
  have le : m < j+1 := by exact_mod_cast l
  have ge : j < m+1 := by exact_mod_cast u
  omega

theorem run_bound (hl : 2 ≤ L) {z : Machine L} (hz : Start 0 z.2) (t d k : ℕ)
    (same : ∀ i ≤ k, (traceAt r z (t+i*d)).2.2 = (traceAt r z t).2.2)
    (hk : 0 < k) :
    ∃ m : ℤ, |(d:ℝ)*r.val-2*m| < 1 ∧ (k:ℝ)*|(d:ℝ)*r.val-2*m| < 1 := by
  obtain ⟨m,e⟩ := displacement r hl hz t d
  have one := close (same 1 hk)
  rw [one_mul,e] at one
  have accum (i : ℕ) (hi : i ≤ k) :
      height (traceAt r z (t+i*d)) - height (traceAt r z t) = i*((d:ℝ)*r.val-2*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨j,f⟩ := displacement r hl hz (t+i*d) d
      have diff := close ((same (i+1) hi).trans (same i (by omega)).symm)
      rw [Nat.succ_mul,← Nat.add_assoc,f] at diff
      have eq := unique one diff
      subst j
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
      linarith [ih (by omega)]
  refine ⟨m,one,?_⟩
  have total := close (same k le_rfl)
  rwa [accum k le_rfl,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)] at total

theorem nonperiodic (hl : 2 ≤ L) {z : Machine L} (hz : Start 0 z.2)
    (irr : Irrational r.val) (N d : ℕ) (hd : 0 < d) :
    ¬ ∀ t ≥ N, (traceAt r z (t+d)).2.2 = (traceAt r z t).2.2 := by
  intro rep
  have same (i : ℕ) : (traceAt r z (N+i*d)).2.2 = (traceAt r z N).2.2 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul,← Nat.add_assoc,rep _ (by omega),ih]
  obtain ⟨m,h,_⟩ := run_bound r hl hz N d 1 (fun i _ => same i) (by decide)
  have ne : (d:ℝ)*r.val-2*m ≠ 0 := by
    intro e
    apply irr
    refine ⟨(2*m:ℚ)/d,?_⟩
    push_cast
    apply (div_eq_iff (by positivity : (d:ℝ) ≠ 0)).mpr
    linarith
  have pos := abs_pos.mpr ne
  obtain ⟨k,hk⟩ := exists_nat_gt (1/|(d:ℝ)*r.val-2*m|)
  have kp : 0 < k := by
    have : 0 < (k:ℝ) := lt_trans (by positivity) hk
    exact_mod_cast this
  obtain ⟨j,g,b⟩ := run_bound r hl hz N d k (fun i _ => same i) kp
  rw [← unique h g] at b
  exact (not_lt.mpr ((div_lt_iff₀ pos).mp hk).le) b

end DeepThought.PhaseCarry
