import Relay
namespace DeepThought.Pentagon
open DeepThought.Relay DeepThought.SlipSchedule DeepThought.Trio
noncomputable section
variable {A B C : Type} (P : RelayCode A B C)

/-- An edge means that two rows of the relay share no public label. -/
def edge (x y : ℝ) := ∀ v w, P.join (P.l x) (P.r v) ≠ P.join (P.l y) (P.r w)

theorem rev {x y} (h : edge P x y) : edge P y x := fun v w => (h w v).symm

theorem apart {x y} (h : edge P x y) : P.l x ≠ P.l y := by
  intro e
  exact h 0 0 (by rw [e])

theorem step (x y : ℝ) (lo : 4/5 < y-x) (hi : y-x < 6/5) : edge P x y := by
  let z := (x+1+y)/2
  intro v w eq
  have p := P.first x v z true (by simp [obs,z,abs_lt]; constructor <;> linarith)
  have q := P.first y w z false (by simp [obs,z,abs_lt]; constructor <;> linarith)
  rw [eq,q] at p
  contradiction

variable [Fintype C]

theorem noTriangle (size : Fintype.card C ≤ 8) {x y z}
    (a : edge P x y) (b : edge P y z) (c : edge P z x) : False := by
  classical
  let t : Fin 3 → ℝ := ![x,y,z]
  have diff (i j : Fin 3) (ne : i ≠ j) : edge P (t i) (t j) := by
    fin_cases i <;> fin_cases j <;> simp [t] at ne ⊢ <;>
      first | assumption | exact rev P a | exact rev P b | exact rev P c
  let F (i : Fin 3) (v : ℝ) := P.join (P.l (t i)) (P.r v)
  let S (i : Fin 3) := Set.range (F i)
  have count (i : Fin 3) : 3 ≤ Fintype.card ↥(S i) := by
    let E (v : Fin 1 → ℝ) : ↥(S i) := ⟨F i (v 0),v 0,rfl⟩
    have h : localRead (1/10) E (fun _ z u => P.e z u.val) := by
      intro v j w q p
      fin_cases j
      exact P.second (t i) (v 0) w q p
    simpa [lower] using fixedTenth 1 _ _ h
  let f : (Σ i : Fin 3, ↥(S i)) → C := fun a => a.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change u.val = v.val at h
    have e : i = j := by
      by_contra ne
      obtain ⟨l,hl⟩ := u.property
      obtain ⟨r,hr⟩ := v.property
      exact diff i j ne l r (hl.trans (h.trans hr.symm))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h)
  have H := (Fintype.card_le_of_injective f inj).trans size
  rw [Fintype.card_sigma] at H
  have u := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => count i)).trans H
  simp at u

/-- A two-step separation cannot collapse if the alternate path has length three. -/
theorem longWay (size : Fintype.card C ≤ 8) {x y z w}
    (a : edge P x y) (b : edge P y z) (c : edge P z w) : P.l x ≠ P.l w := by
  intro h
  exact noTriangle P size a b (fun v u => by rw [h]; exact c v u)

theorem forbidden (size : Fintype.card C ≤ 8) (x y : ℝ)
    (lo : 2/5 < y-x) (hi : y-x < 8/5) : P.l x ≠ P.l y := by
  let d := (y-x-2/5)/3
  let u := x+4/5+d
  let v := u+4/5+d
  exact longWay P size (step P x u (by unfold u d; linarith) (by unfold u d; linarith))
    (step P u v (by unfold v d; linarith) (by unfold v d; linarith))
    (rev P (step P y v (by unfold v u d; linarith) (by unfold v u d; linarith)))

/-- Five distinct private symbols. Adjacent rows are disjoint. Every
nonadjacent pair has at least one common public label. -/
def Ring (a b c d e : ℝ) :=
  Function.Injective (fun i : Fin 5 => P.l (![a,b,c,d,e] i)) ∧
  edge P a b ∧ edge P b c ∧ edge P c d ∧ edge P d e ∧ edge P e a ∧
  ¬ edge P a c ∧ ¬ edge P b d ∧ ¬ edge P c e ∧ ¬ edge P d a ∧ ¬ edge P e b

theorem rigidity (size : Fintype.card C ≤ 8) {a b c d e}
    (ab : edge P a b) (bc : edge P b c) (cd : edge P c d) (de : edge P d e)
    (ea : edge P e a) : Ring P a b c d e := by
  have chord {u v w} (p : edge P u v) (q : edge P v w) : ¬ edge P u w :=
    fun h => noTriangle P size p q (rev P h)
  refine ⟨?_,ab,bc,cd,de,ea,chord ab bc,chord bc cd,chord cd de,chord de ea,chord ea ab⟩
  have h01 := apart P ab
  have h12 := apart P bc
  have h23 := apart P cd
  have h34 := apart P de
  have h40 := apart P ea
  have h03 := longWay P size ab bc cd
  have h14 := longWay P size bc cd de
  have h20 := longWay P size cd de ea
  have h31 := longWay P size de ea ab
  have h42 := longWay P size ea ab bc
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem walk (size : Fintype.card C ≤ 8) (x t : ℝ) (lo : 0 < t) (hi : t < 2/5)
    (eq : P.l (x+5*t) = P.l x) :
    Ring P x (x+4/5+t) (x-2/5+2*t) (x+2/5+3*t) (x-4/5+4*t) := by
  apply rigidity P size
  · apply step <;> linarith
  · apply rev; apply step <;> linarith
  · apply step <;> linarith
  · apply rev; apply step <;> linarith
  · have last := step P (x-4/5+4*t) (x+5*t) (by linarith) (by linarith)
    unfold edge at last ⊢
    rw [eq] at last
    exact last

omit [Fintype C] in
theorem repeatNear [Fintype A] (u v : ℝ) (lt : u < v) :
    ∃ x y : ℝ, u < x ∧ x < y ∧ y < v ∧ P.l y = P.l x := by
  have inf := Set.Ioo_infinite lt
  have : Infinite ↥(Set.Ioo u v) := inf.to_subtype
  have h : ¬ Function.Injective (fun x : ↥(Set.Ioo u v) => P.l x.val) :=
    fun f => by
      have : Finite ↥(Set.Ioo u v) := Finite.of_injective _ f
      exact not_finite ↥(Set.Ioo u v)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,e,n⟩ := h
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun q => n (Subtype.ext q)) with p|p
  · exact ⟨x,y,x.property.1,p,y.property.2,e.symm⟩
  · exact ⟨y,x,y.property.1,p,x.property.2,e⟩

theorem everyWindow [Fintype A] (size : Fintype.card C ≤ 8) (u v : ℝ) (h : 8/5 < v-u) :
    ∃ a b c d e, Ring P a b c d e ∧
      ∀ i : Fin 5, ![a,b,c,d,e] i ∈ Set.Ioo u v := by
  have l : u+4/5 < min (v-4/5) (u+1) := lt_min (by linarith) (by linarith)
  obtain ⟨x,y,hx,lt,hy,eq⟩ := repeatNear P _ _ l
  obtain ⟨p,q⟩ := lt_min_iff.mp hy
  let t := (y-x)/5
  have T := walk P size x t (by unfold t; linarith) (by unfold t; linarith)
    (by rw [show x+5*t = y by unfold t; ring]; exact eq)
  refine ⟨_,_,_,_,_,T,?_⟩
  intro i
  fin_cases i <;> simp [Set.mem_Ioo,t] <;> constructor <;> linarith

theorem allFive [Fintype A] (five : Fintype.card A = 5)
    (size : Fintype.card C ≤ 8) (u v : ℝ) (h : 8/5 < v-u) (s : A) :
    ∃ x ∈ Set.Ioo u v, P.l x = s := by
  obtain ⟨a,b,c,d,e,H,W⟩ := everyWindow P size u v h
  have onto := (Fintype.bijective_iff_injective_and_card
    (fun i : Fin 5 => P.l (![a,b,c,d,e] i))).mpr ⟨H.1,by simp [five]⟩
  obtain ⟨i,hi⟩ := onto.2 s
  exact ⟨_,W i,hi⟩

def exampleCode : RelayCode (Fin 5) (Fin 5) PairLabel :=
  ⟨bin,bin,combine,leftRead,rightRead,fiveAttainsEight.2.1,fiveAttainsEight.2.2⟩

theorem sharp :
    Fintype.card PairLabel = 8 ∧ (2:ℝ) - 2/5 = 8/5 ∧
    ∀ x ∈ Set.Ioo (2/5 : ℝ) 2, exampleCode.l x ≠ 0 := by
  refine ⟨by decide,by norm_num,?_⟩
  rintro x ⟨hx,hy⟩ h
  have lo : 1 ≤ ⌊5*x/2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hi : ⌊5*x/2⌋ < 5 := Int.floor_lt.mpr (by push_cast; linarith)
  have eq := congrArg Fin.val h
  change (bin x).val = 0 at eq
  unfold bin residue at eq
  norm_num at eq
  omega

end
end DeepThought.Pentagon
