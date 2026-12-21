import OddSuspension
import OddDyadic
namespace DeepThought.OddPaths
open ClockEcho.HistoryOdd DeepThought.OddRoots DeepThought.OddSuspension
noncomputable section

theorem reset (z : Y) (r : ℝ) (h : z.val 0 = ↑r) :
    ∃ x, flow (-r) z = mark x := by
  obtain ⟨x,s,e⟩ := z.property
  have a : flow s (mark x) = z := Subtype.ext e
  rw [← a,phase] at h
  rw [← a,← compose,exactly]
  have b : (↑(-r+s) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_add,AddCircle.coe_neg,h,neg_add_cancel]
  simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp b

theorem fixed (q : ℝ → Y) (c : Continuous q) (h : ∀ t, ∃ x, q t = mark x)
    (s t : ℝ) : q s = q t := by
  apply Subtype.ext
  funext i
  let f : ℝ → UnitAddCircle := fun u => (q u).val i
  have a : Continuous f := (continuous_apply i).comp (continuous_subtype_val.comp c)
  have fin : (Set.range f).Finite := by
    apply (Set.finite_range (ZMod.toAddCircle (N := period i))).subset
    rintro _ ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := h u
    unfold f
    rw [hx]
    exact ⟨x.atLevel i,rfl⟩
  have pc : IsPreconnected (Set.range f) := isPreconnected_range a
  exact (pc.isDiscrete_iff_subsingleton.mp fin.isDiscrete)
    (Set.mem_range_self s) (Set.mem_range_self t)

theorem follows (p : ℝ → Y) (c : Continuous p) :
    ∃ g : C(ℝ,ℝ), ∀ s t, p t = flow (g t - g s) (p s) := by
  let F : C(ℝ,UnitAddCircle) :=
    ⟨fun t => (p t).val 0,(continuous_apply 0).comp (continuous_subtype_val.comp c)⟩
  have cover : IsCoveringMap (fun t : ℝ => (↑t : UnitAddCircle)) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (F 0)
  obtain ⟨g,⟨_,e⟩,_⟩ := cover.existsUnique_continuousMap_lifts F 0 v hv
  let q := fun t => flow (-(g t)) (p t)
  have cont : Continuous q := joint.comp (g.continuous.neg.prodMk c)
  have h (t : ℝ) : ∃ x, q t = mark x := reset _ _ (congrFun e t).symm
  refine ⟨g,fun s t => ?_⟩
  have a := congrArg (flow (g t)) (fixed q cont h t s)
  unfold q at a
  rwa [← compose,add_neg_cancel,start,← compose,← sub_eq_add_neg] at a

theorem component (z w : Y) : Joined z w ↔ ∃ t, flow t z = w := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨g,h⟩ := follows p.extend p.continuous_extend
    exact ⟨g 1 - g 0,by simpa using (h 0 1).symm⟩
  · rintro ⟨t,rfl⟩
    have c : Continuous (fun u => flow u z) := joint.comp (continuous_id.prodMk continuous_const)
    simpa [start] using (Joined.map (show Joined (0:ℝ) t from pathConnectedSpace_iff_univ.mp
      inferInstance |>.joinedIn _ (Set.mem_univ _) _ (Set.mem_univ _) |>.joined) c)

theorem between (x y : X) :
    Joined (mark x) (mark y) ↔ ∃ m : ℤ, shift (offset m) x = y := by
  rw [component]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨m,rfl⟩ := (exactly x t).mp ⟨y,h⟩
    rw [integral] at h
    exact ⟨m,faithful (congrArg Subtype.val h)⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,integral _ _⟩

theorem detected (m : ℤ) (h : ∀ i, (m : C i) = 0) : m = 0 := by
  let i := m.natAbs+1
  have big : 2*m.natAbs+1 ≤ period i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_lcm_right _ _)
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd m (period i)).mp (h i)
  have a : (period i : ℤ) ∣ (m.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases abs_choice m with h|h
    · rwa [h]
    · rw [h]; exact dvd_neg.mpr d
  have b : period i ∣ m.natAbs := by exact_mod_cast a
  by_contra e
  have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr e) b
  omega

theorem unreachable (d : ℕ) (hd : 2 ≤ d) (f : X → X) (l : Local f) (h : f^[d] = tick) :
    ¬ Joined (mark (orbit 0)) (mark (f (orbit 0))) := by
  rw [between]
  rintro ⟨m,e⟩
  have a : (d : ℤ)*m - 1 = 0 := by
    apply detected
    intro i
    have b := necessary d f l h i
    rw [← e] at b
    change (d : C i) * ((↑(0:ℕ) : C i) + (m : C i)) = 1 at b
    simp only [Nat.cast_zero,zero_add] at b
    push_cast
    exact sub_eq_zero.mpr b
  have b := congrArg Int.natAbs (sub_eq_zero.mp a)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at b
  have u : d ∣ 1 := ⟨_,b.symm⟩
  have := Nat.eq_one_of_dvd_one u
  omega
open DeepThought.OddDyadic

theorem distinct (x : X) (b : ℕ) (r s : Fin (2^b)) :
    Joined (mark (visit x b r.val)) (mark (visit x b s.val)) ↔ r = s := by
  constructor
  · rw [between]
    rintro ⟨m,e⟩
    have z : (s.val : ℤ) - r.val - 2^b*m = 0 := by
      apply detected
      intro i
      have a := scaled x b s.val i
      rw [← e] at a
      change (2:C i)^b * ((visit x b r.val).atLevel i + (m : C i) - x.atLevel i) = _ at a
      rw [add_sub_right_comm, mul_add, scaled] at a
      push_cast
      rw [← a]
      ring
    have d : (2:ℤ)^b ∣ (s.val : ℤ) - r.val := ⟨m,sub_eq_zero.mp z⟩
    have w := (Int.modEq_iff_dvd).mpr d
    have q : (r.val : ℤ) % (2:ℤ)^b = s.val % (2:ℤ)^b := w
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.isLt)] at q
    exact Fin.ext (by exact_mod_cast q)
  · rintro rfl; exact Joined.refl _
theorem connected : ConnectedSpace Y := by
  let f : ℝ → Y := fun t => flow t (mark (orbit 0))
  have c : Continuous f := joint.comp (continuous_id.prodMk continuous_const)
  have d : DenseRange f := by
    intro z
    obtain ⟨t,ht⟩ := denseTimes z
    exact mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun j => Set.mem_range_self (t j))
  have pc := (isPreconnected_range c).closure
  rw [d.closure_range] at pc
  exact connectedSpace_iff_univ.mpr ⟨⟨mark (orbit 0),Set.mem_univ _⟩,pc⟩

theorem separated : ¬ PathConnectedSpace Y := by
  intro h
  exact unreachable 2 (by decide) (root 1) (spec 1).1 (spec 1).2 (h.joined _ _)
end
end DeepThought.OddPaths
