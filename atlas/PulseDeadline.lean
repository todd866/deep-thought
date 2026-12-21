import PulseProgram
namespace DeepThought.PulseDeadline
open DeepThought.PulseProgram
variable {S B A : Type} [MetricSpace S] {f : S → S} {ε : ℝ}

/-- A finite signature that resolves iterates uniformly gives a deadline. -/
theorem deadline [Fintype B] (iso : Isometry f) (code : ℕ → B)
    (detect : ∀ i j, code i = code j → ∀ x, dist (f^[i] x) (f^[j] x) < ε) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card B ∧ ∀ x, dist x (f^[n] x) < ε := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card B + 1) => code k.val) (by simp)
  have pair : ∃ p q : ℕ, p < q ∧ q ≤ Fintype.card B ∧ code p = code q := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,by omega,eq⟩
    · exact ⟨j,i,l,by omega,eq.symm⟩
  obtain ⟨p,q,lt,le,h⟩ := pair
  refine ⟨q-p,by omega,by omega,fun x => ?_⟩
  have it (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ m ih => exact ih.comp iso
  rw [← (it p).dist_eq, ← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
  exact detect p q h x

theorem netBound [Fintype B] (iso : Isometry f) (center : B → S) (bin : S → B)
    (cover : ∀ x, dist x (center (bin x)) < ε/4) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card B ^ Fintype.card B ∧
      ∀ x, dist x (f^[n] x) < ε := by
  classical
  rw [← Fintype.card_fun]
  apply deadline iso (fun i b => bin (f^[i] (center b)))
  intro i j eq x
  have it (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ m ih => exact ih.comp iso
  let c := center (bin x)
  have h : bin (f^[i] c) = bin (f^[j] c) := congrFun eq (bin x)
  have a := cover (f^[i] c)
  rw [h] at a
  have t := dist_triangle_right (f^[i] c) (f^[j] c) (center (bin (f^[j] c)))
  have d := dist_triangle (f^[i] x) (f^[i] c) (f^[j] x)
  have e := dist_triangle_right (f^[i] c) (f^[j] x) (f^[j] c)
  rw [(it i).dist_eq] at d
  rw [(it j).dist_eq] at e
  have u : dist x c < ε/4 := cover x
  linarith [cover (f^[j] c)]

/-- One deadline for all isometries at a given precision. -/
theorem uniform [CompactSpace S] (he : 0 < ε) :
    ∃ D : ℕ, ∀ g : S → S, Isometry g → ∃ n, 0 < n ∧ n ≤ D ∧
      ∀ x, dist x (g^[n] x) < ε := by
  obtain ⟨t,_,fin,cov⟩ := (isCompact_univ (X := S)).finite_cover_balls
    (show 0 < ε/4 by positivity)
  let _ := fin.fintype
  have h (x : S) : ∃ y : t, dist x y.val < ε/4 := by
    obtain ⟨y,hy,mem⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,mem⟩
  choose bin hb using h
  exact ⟨Fintype.card t ^ Fintype.card t,fun _ iso => netBound iso Subtype.val bin hb⟩

/-- One reference state suffices for translations. -/
theorem translation {G : Type} [NormedAddCommGroup G] [Fintype B]
    (a : G) (bin : G → B)
    (small : ∀ x y, bin x = bin y → dist x y < ε) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card B ∧
      ∀ x, dist x ((fun z => z + a)^[n] x) < ε := by
  let g := fun z : G => z + a
  have iso : Isometry g := Isometry.of_dist_eq (fun x y => dist_add_right x y a)
  have move (n : ℕ) (x : G) : g^[n] x = x + g^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [g,add_assoc]
  apply deadline iso (fun n => bin (g^[n] 0))
  intro i j h x
  rw [move i x,move j x,dist_add_left]
  exact small _ _ h

/-- One common replay count protects every subsequent pulse experiment. -/
theorem allTests [CompactSpace S] (he : 0 < ε)
    (step : A → S → S) (iso : ∀ a, Isometry (step a)) :
    ∃ D : ℕ, ∀ u : List A, ∃ n, 0 < n ∧ n ≤ D ∧
      ∀ (x : S) (w : List A),
        dist (act step w x) (act step w ((act step u)^[n] x)) < ε := by
  have isom (w : List A) : Isometry (act step w) := by
    induction w with
    | nil => exact isometry_id
    | cons a w ih => exact ih.comp (iso a)
  obtain ⟨D,h⟩ := uniform (S := S) he
  refine ⟨D, fun u => ?_⟩
  obtain ⟨n,pos,le,close⟩ := h _ (isom u)
  refine ⟨n,pos,le,fun x w => ?_⟩
  rw [(isom w).dist_eq]
  exact close x

/-- A common approximate return for all initial phases in d circles. -/
theorem phases {d q : ℕ} (he : 0 < ε) (a : Fin d → AddCircle (1 : ℝ))
    (bin : AddCircle (1 : ℝ) → Fin q)
    (small : ∀ x y, bin x = bin y → dist x y < ε) :
    ∃ n, 0 < n ∧ n ≤ q ^ d ∧ ∀ x, dist x ((fun z => z + a)^[n] x) < ε := by
  have h := translation (ε := ε) a (fun x i => bin (x i)) (by
    intro x y h
    exact (dist_pi_lt_iff he).mpr (fun i => small _ _ (congrFun h i)))
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

theorem circleBound {d q : ℕ} (hq : 2 ≤ q) (a : Fin d → AddCircle (1 : ℝ)) :
    ∃ n, 0 < n ∧ n ≤ q ^ d ∧ ∀ x, dist x ((fun z => z + a)^[n] x) < 1 / (q : ℝ) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have rep (x : AddCircle (1 : ℝ)) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ↑r = x := by
    induction x using QuotientAddGroup.induction_on with
    | _ x => exact ⟨Int.fract x,Int.fract_nonneg _,Int.fract_lt_one _,AddCircle.coe_fract _⟩
  choose r hr lt eq using rep
  have pos (x) := mul_nonneg qp.le (hr x)
  let b (x) : Fin q := ⟨⌊(q : ℝ) * r x⌋₊,(Nat.floor_lt (pos x)).mpr
    (by simpa using mul_lt_mul_of_pos_left (lt x) qp)⟩
  apply phases (by positivity) a b
  intro x y same
  have f : ⌊(q : ℝ) * r x⌋₊ = ⌊(q : ℝ) * r y⌋₊ := congrArg Fin.val same
  have l := Nat.floor_le (pos x)
  have u := Nat.lt_floor_add_one ((q : ℝ) * r x)
  rw [f] at l u
  have small : |r x - r y| < 1 / (q : ℝ) := by
    rw [lt_div_iff₀ qp,← abs_of_pos qp,← abs_mul,abs_lt]
    constructor <;> nlinarith [Nat.floor_le (pos y),Nat.lt_floor_add_one ((q : ℝ) * r y)]
  rw [← eq x, ← eq y, dist_eq_norm, ← AddCircle.coe_sub]
  have half : |r x - r y| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact small.le.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq))
  rwa [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr half]
end DeepThought.PulseDeadline
