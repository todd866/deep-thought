import GapBoundary
namespace DeepThought.GrazingClock
open Real Set
noncomputable section

abbrev Cylinder := Icc (0 : ℝ) π × Angle

theorem compact : IsCompact (univ : Set Cylinder) := by
  have h : (univ : Set Angle) = (fun x : ℝ => (x : Angle)) '' Icc (-π) π := by
    ext x
    exact iff_of_true (mem_univ _) ⟨x.toReal,
      ⟨x.neg_pi_lt_toReal.le,x.toReal_le_pi⟩, x.coe_toReal⟩
  have : CompactSpace Angle := isCompact_univ_iff.mp (by rw [h]; exact isCompact_Icc.image Angle.continuous_coe)
  exact isCompact_univ

theorem connected : IsConnected (univ : Set Cylinder) := by
  have : ConnectedSpace (Icc (0:ℝ) π) := isConnected_iff_connectedSpace.mp (isConnected_Icc pi_pos.le)
  let f : Icc (0:ℝ) π × ℝ → Cylinder := fun p => (p.1, (p.2 : Angle))
  have sur : Function.Surjective f := fun x => ⟨(x.1,x.2.toReal),by simp [f]⟩
  rw [← Set.range_eq_univ.mpr sur]
  exact isConnected_range (continuous_fst.prodMk (Angle.continuous_coe.comp continuous_snd))

def spin : Cylinder ≃ₜ Cylinder where
  toFun p := (p.1,p.2 + (p.1.val : Angle))
  invFun p := (p.1,p.2 - (p.1.val : Angle))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add
    (Angle.continuous_coe.comp continuous_fst.subtype_val))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub
    (Angle.continuous_coe.comp continuous_fst.subtype_val))

def signal (p : Cylinder) : ℝ := -p.2.sin
theorem continuous_signal : Continuous signal := (Angle.continuous_sin.comp continuous_snd).neg

theorem reading (p : Cylinder) (n : ℕ) :
    signal (spin^[n] p) = -sin (p.2.toReal + n * p.1.val) := by
  have e : spin^[n] p = (p.1, ((p.2.toReal + n * p.1.val : ℝ) : Angle)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [spin, add_mul, Angle.coe_add, add_assoc]
  rw [e]
  exact congrArg Neg.neg (Angle.sin_coe _)

private theorem positive_arc {y : ℝ} (l : -π ≤ y) (u : y ≤ 2*π) (h : 0 < sin y) :
    0 < y ∧ y < π := by
  constructor
  · exact lt_of_not_ge fun hy => h.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le hy l)
  · by_contra! hpi
    have a := sin_nonneg_of_nonneg_of_le_pi (x:=y-π) (by linarith) (by linarith)
    have e := sin_add_pi (y-π)
    rw [sub_add_cancel] at e
    linarith

private theorem arc (p : Cylinder) (n : ℕ) (hn : 0 < n)
    (silent : ∀ j : ℕ, 0 < j → j ≤ n → signal (spin^[j] p) < 0) :
    0 < p.2.toReal + n * p.1.val ∧ p.2.toReal + n * p.1.val < π := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := silent (n+1) hn le_rfl
    rw [reading] at a
    have v := p.1.property
    apply positive_arc _ _ (neg_neg_iff_pos.mp a)
    · exact le_trans p.2.neg_pi_lt_toReal.le (le_add_of_nonneg_right
        (mul_nonneg (by positivity) v.1))
    · by_cases h : n = 0
      · subst n
        simp only [Nat.cast_one,one_mul,zero_add]
        linarith [p.2.toReal_le_pi,v.2]
      · have b := (ih (by omega) (fun j l u => silent j l (by omega))).2
        push_cast
        nlinarith [v.2]

theorem recurs (p : Cylinder) (h : 0 ≤ signal p) :
    ∃ n : ℕ, 0 < n ∧ 0 ≤ signal (spin^[n] p) := by
  by_cases v : p.1.val = 0
  · exact ⟨1,by decide,by rw [reading,v]; simpa [signal] using h⟩
  have vp : 0 < p.1.val := lt_of_le_of_ne p.1.property.1 (Ne.symm v)
  by_contra! no
  obtain ⟨n,hn⟩ := exists_nat_gt ((π - p.2.toReal) / p.1.val)
  have b := (arc p (n+1) (by omega) (fun j l _ => no j l)).2
  have a := (div_lt_iff₀ vp).mp hn
  push_cast at b
  nlinarith

def Gap (p : Cylinder) (d : ℕ) : Prop :=
  0 ≤ signal p ∧ 0 ≤ signal (spin^[d] p) ∧
    ∀ j : ℕ, 0 < j → j < d → signal (spin^[j] p) < 0

theorem margins (p : Cylinder) (d : ℕ) (hd : 2 ≤ d) (g : Gap p d) :
    max (signal p) (signal (spin^[d] p)) ≤ p.1.val ∧
      ((d : ℝ) - 2) * p.1.val < π := by
  have b := (arc p (d-1) (by omega) (fun j l u => g.2.2 j l (by omega))).2
  rw [Nat.cast_sub (by omega), Nat.cast_one] at b
  have a := (arc p 1 (by decide) (fun j l u => g.2.2 j l (by omega))).1
  rw [Nat.cast_one, one_mul] at a
  have vp := p.1.property.1
  have dl : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have x : p.2.toReal ≤ 0 := by
    by_contra! x
    have h := sin_pos_of_pos_of_lt_pi x (by nlinarith)
    rw [Angle.sin_toReal] at h
    exact (not_le.mpr (neg_neg_of_pos h)) g.1
  have y : π ≤ p.2.toReal + d * p.1.val := by
    by_contra! l
    have h := g.2.1
    rw [reading] at h
    exact (not_le.mpr (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by nlinarith) l))) h
  refine ⟨max_le ?_ ?_, by nlinarith⟩
  · have h := abs_sin_le_abs (x:=p.2.toReal)
    rw [abs_of_nonpos x, Angle.sin_toReal] at h
    exact (neg_le_abs _).trans (h.trans (by linarith))
  · rw [reading]
    let t := p.2.toReal + d * p.1.val - π
    have h := abs_sin_le_abs (x:=t)
    rw [abs_of_nonneg (show 0 ≤ t by dsimp [t]; linarith)] at h
    have e := sin_add_pi t
    rw [show t + π = p.2.toReal + d * p.1.val by dsimp [t]; ring] at e
    rw [e, neg_neg]
    exact (le_abs_self _).trans (h.trans (by dsimp [t]; nlinarith))

theorem detectable (p : Cylinder) (d : ℕ) (hd : 2 ≤ d) (g : Gap p d)
    (ε : ℝ) (he : 0 < ε)
    (seen : ε ≤ signal p ∨ ε ≤ signal (spin^[d] p)) :
    (d : ℝ) < 2 + π / ε := by
  obtain ⟨a,b⟩ := margins p d hd g
  have e : ε ≤ p.1.val := (le_max_iff.mpr seen).trans a
  have dl : (2:ℝ) ≤ d := by exact_mod_cast hd
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr dl)) b
  linarith [(lt_div_iff₀ he).mpr l]

theorem example_gap (n : ℕ) (hn : 0 < n) :
    ∃ p, Gap p (n+1) ∧ signal p = sin (π / n / 2) ∧
      signal (spin^[n+1] p) = signal p ∧ 0 < signal p := by
  let v : ℝ := π / n
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have vp : 0 < v := by unfold v; positivity
  have m : (n : ℝ) * v = π := mul_div_cancel₀ _ np.ne'
  have vl : v ≤ π := by
    have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  let p : Cylinder := (⟨v,vp.le,vl⟩, ((-(v/2) : ℝ) : Angle))
  have t : p.2.toReal = -(v/2) :=
    Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩
  have st : signal p = sin (v/2) := by simp [signal,p,Angle.sin_coe]
  have en : signal (spin^[n+1] p) = signal p := by
    rw [reading, t, st]
    change -sin (-(v/2) + ((n+1 : ℕ) : ℝ) * v) = _
    rw [Nat.cast_add, Nat.cast_one, show -(v/2) + (n+1 : ℝ) * v = v/2 + π by nlinarith,
      sin_add_pi, neg_neg]
  have pos : 0 < signal p := st.symm ▸ sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨p,⟨pos.le,by rw [en]; exact pos.le,?_⟩,st,en,pos⟩
  intro j l u
  rw [reading,t]
  change -sin (-(v/2) + (j : ℝ) * v) < 0
  have jl : (1:ℝ) ≤ j := by exact_mod_cast l
  have ju : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  exact neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))


def E : Set Cylinder := {p | 0 ≤ signal p}

private theorem act (p : Cylinder) (n : ℕ) :
    (spin ^ (n : ℤ)) p = spin^[n] p := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

theorem long : GapBoundary.Long spin E := by
  intro n
  obtain ⟨p,g,_⟩ := example_gap (n+1) (by omega)
  refine ⟨p,((n+1+1 : ℕ) : ℤ),⟨by omega,g.1,?_,?_⟩,by omega⟩
  · rw [act]
    exact g.2.1
  · intro j l u
    lift j to ℕ using l.le
    rw [act]
    exact not_le.mpr (g.2.2 j (by omega) (by omega))

theorem all_return : GapBoundary.returns spin E = E := by
  ext p
  refine ⟨fun ⟨d,g⟩ => g.2.1,fun h => ?_⟩
  have e := recurs p h
  obtain ⟨pos,hit⟩ := Nat.find_spec e
  refine ⟨(Nat.find e : ℤ),by omega,h,?_,?_⟩
  · rw [act]
    exact hit
  · intro j l u
    lift j to ℕ using l.le
    rw [act]
    exact fun a => Nat.find_min e (show j < Nat.find e by omega) ⟨by omega,a⟩

theorem threshold : IsClosed E ∧ ¬ IsOpen E := by
  have c : IsClosed E := isClosed_le continuous_const continuous_signal
  have : CompactSpace Cylinder := isCompact_univ_iff.mp compact
  refine ⟨c,fun o => ?_⟩
  have h := (GapBoundary.long_iff spin E ⟨c,o⟩).mp long
  rw [all_return] at h
  exact h c

end
end DeepThought.GrazingClock
