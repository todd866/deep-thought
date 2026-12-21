import OddRoots
namespace DeepThought.OddSuspension
open ClockEcho.HistoryOdd DeepThought.OddRoots Filter Topology
noncomputable section
abbrev T := ℕ → UnitAddCircle
def code (x : X) : T := fun i => ZMod.toAddCircle (x.atLevel i)
def drift (t : ℝ) : T := fun i => ↑(t / (period i : ℝ))
def path (x : X) (t : ℝ) := code x + drift t
def space : Set T := {z | ∃ x t, path x t = z}
abbrev Y := ↥space

theorem faithful : Function.Injective code := by
  intro x y h
  ext i
  exact ZMod.toAddCircle_injective _ (congrFun h i)

theorem plus (s t : ℝ) : drift (s+t) = drift s + drift t := by
  funext i
  simp [drift,add_div]

theorem zero : drift 0 = 0 := by funext i; simp [drift]

theorem continuousDrift : Continuous drift := by
  apply continuous_pi
  intro i
  exact (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap.continuous.comp
    (continuous_id.div_const (period i : ℝ))

def flow (t : ℝ) (z : Y) : Y := ⟨z.val + drift t,by
  obtain ⟨x,s,e⟩ := z.property
  exact ⟨x,s+t,by rw [← e]; unfold path; rw [plus,add_assoc]⟩⟩
def mark (x : X) : Y := ⟨code x,x,0,by simp [path,zero]⟩

theorem joint : Continuous (fun p : ℝ × Y => flow p.1 p.2) := by
  exact ((continuous_subtype_val.comp continuous_snd).add
    (continuousDrift.comp continuous_fst)).subtype_mk _

theorem compose (s t : ℝ) (z : Y) : flow (s+t) z = flow s (flow t z) := by
  apply Subtype.ext
  change z.val + drift (s+t) = z.val + drift t + drift s
  rw [plus,add_comm (drift s),add_assoc]

theorem start (z : Y) : flow 0 z = z := by
  apply Subtype.ext
  exact (congrArg (z.val + ·) zero).trans (add_zero _)

theorem registered (x : X) : flow 1 (mark x) = mark (tick x) := by
  apply Subtype.ext
  funext i
  change ZMod.toAddCircle (x.atLevel i) + ↑((1:ℝ) / period i) =
    ZMod.toAddCircle (x.atLevel i + ((1:ℕ) : C i))
  rw [map_add,ZMod.toAddCircle_natCast,Nat.cast_one]

def offset (m : ℤ) : X := ⟨fun _ => m,by intros; simp⟩

theorem integral (x : X) (m : ℤ) : flow m (mark x) = mark (shift (offset m) x) := by
  apply Subtype.ext
  funext i
  change ZMod.toAddCircle (x.atLevel i) + ↑((m:ℝ) / period i) =
    ZMod.toAddCircle (x.atLevel i + (m : C i))
  rw [map_add,ZMod.toAddCircle_intCast]

theorem phase (x : X) (t : ℝ) : (flow t (mark x)).val 0 = ↑t := by
  change ZMod.toAddCircle (x.atLevel 0) + ↑(t / (period 0 : ℝ)) = ↑t
  have a : x.atLevel 0 = 0 := by
    change (x.atLevel 0 : ZMod 1) = 0
    exact @Subsingleton.elim (ZMod 1) inferInstance _ _
  rw [a,map_zero,zero_add,period,Nat.cast_one,div_one]

theorem exactly (x : X) (t : ℝ) :
    (∃ y, flow t (mark x) = mark y) ↔ ∃ m : ℤ, (m : ℝ) = t := by
  constructor
  · rintro ⟨y,e⟩
    have h := phase x t
    rw [e,← start (mark y), phase] at h
    have a : (↑t : UnitAddCircle) = 0 := by rw [← h]; simp
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp a
  · rintro ⟨m,rfl⟩
    exact ⟨_,integral x m⟩

theorem normalForm (z : Y) : ∃! p : X × Set.Ico (0:ℝ) 1,
    flow p.2.val (mark p.1) = z := by
  obtain ⟨x,t,e⟩ := z.property
  have h : flow t (mark x) = z := Subtype.ext e
  let s : Set.Ico (0:ℝ) 1 := ⟨Int.fract t,Int.fract_nonneg t,Int.fract_lt_one t⟩
  have a : flow s.val (mark (shift (offset ⌊t⌋) x)) = z := by
    rw [← integral,← compose,show s.val + (⌊t⌋ : ℝ) = t by
      change Int.fract t + _ = t; rw [add_comm,Int.floor_add_fract],h]
  refine ⟨(shift (offset ⌊t⌋) x,s),a,?_⟩
  rintro ⟨y,u⟩ b
  change flow u.val (mark y) = z at b
  have eq : u = s := by
    apply Subtype.ext
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (by simpa using u.property : u.val ∈ Set.Ico 0 (0+1))
      (by simpa using s.property : s.val ∈ Set.Ico 0 (0+1))).mp
    rw [← phase y, ← phase (shift (offset ⌊t⌋) x),a,b]
  subst u
  have w := congrArg Subtype.val (b.trans a.symm)
  change code y + drift s.val = code _ + drift s.val at w
  exact Prod.ext (faithful (add_right_cancel w)) rfl

theorem denseTimes (z : Y) : ∃ t : ℕ → ℝ,
    Tendsto (fun j => flow (t j) (mark (orbit 0))) atTop (𝓝 z) := by
  obtain ⟨x,s,e⟩ := z.property
  choose u hu using approx x
  refine ⟨fun j => (u j : ℝ) + s,?_⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with j hj
  change z.val i = (code (orbit 0) + drift (↑(u j) + s)) i
  rw [← e,plus,← add_assoc]
  have h := congrArg (ZMod.toAddCircle (N := period i)) (hu j i hj)
  change ZMod.toAddCircle (u j : C i) = _ at h
  rw [ZMod.toAddCircle_natCast] at h
  simp [path,code,orbit,drift,h]

theorem discrete {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (g : Y → D) (h : Continuous g) (z : Y) : g z = g (mark (orbit 0)) := by
  obtain ⟨t,ht⟩ := denseTimes z
  have a : Continuous (fun s : ℝ => g (flow s (mark (orbit 0)))) :=
    h.comp (joint.comp (continuous_id.prodMk continuous_const))
  have eq (s : ℝ) : g (flow s (mark (orbit 0))) = g (mark (orbit 0)) := by
    simpa only [start] using a.isConst_of_preconnectedSpace s 0
  apply tendsto_nhds_unique ((h.tendsto z).comp ht)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (eq (t j)).symm)
end
end DeepThought.OddSuspension
