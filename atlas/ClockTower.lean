import ClockStarts
namespace DeepThought.ClockTower
open DeepThought.ClockStarts
open scoped Classical
noncomputable section

variable {X : Type} (F : Equiv.Perm X) (C : X → ℕ) (N : ℕ)
abbrev Start := ↥(good F C N 0)
abbrev Tower := Start F C N × Fin (N+1)
def place (p : Tower F C N) : X := F^[p.2.val] p.1.val

theorem reading (p : Tower F C N) : C (place F C N p) = p.2.val := by
  have a := p.1.property p.2.val (Nat.le_of_lt_succ p.2.isLt)
  unfold place
  simp only [Nat.add_zero] at a
  exact le_antisymm a.1 a.2

theorem disjoint : Function.Injective (place F C N) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have eq := congrArg C h
  rw [reading F C N,reading F C N] at eq
  have e : i = j := Fin.ext eq
  subst j
  have a : x = y := Subtype.ext (F.injective.iterate i.val h)
  rw [a]

def after (x : Start F C N) := F^[N+1] x.val
def misses := {x : Start F C N | after F C N x ∉ good F C N 0}

theorem outside (x : Start F C N) (h : x ∈ misses F C N) :
    after F C N x ∉ Set.range (place F C N) := by
  rintro ⟨⟨y,⟨i,hi⟩⟩,eq⟩
  change F^[i] y.val = F^[N+1] x.val at eq
  cases i with
  | zero =>
    apply h
    unfold after
    rw [← eq]
    exact y.property
  | succ i =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at eq
    have e := congrArg C (F.injective eq)
    have a := y.property i (by omega)
    have b := x.property N (by omega)
    omega

variable [Fintype X]
def full := Fintype.card (Start F C N) * (N+1) = Fintype.card X

theorem deficit :
    Fintype.card (Start F C N) * (N+1) + Fintype.card ↥(misses F C N) ≤ Fintype.card X := by
  let f : Tower F C N ⊕ ↥(misses F C N) → X :=
    Sum.elim (place F C N) (fun x => after F C N x.val)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (disjoint F C N eq)
    · exact (outside F C N b.val b.property ⟨a,eq⟩).elim
    · exact (outside F C N a.val a.property ⟨b,eq.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (F.injective.iterate (N+1) eq)))
  simpa [Tower,Fintype.card_prod] using Fintype.card_le_of_injective f inj

variable (h : full F C N)
include h

theorem covers : Function.Bijective (place F C N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨disjoint F C N,by simpa [Tower] using (show Fintype.card (Start F C N) * (N+1) = _ from h)⟩

theorem returns (x : Start F C N) : after F C N x ∈ good F C N 0 := by
  by_contra bad
  exact outside F C N x bad ((covers F C N h).2 _)

def back (h : full F C N) : Equiv.Perm (Start F C N) :=
  Equiv.ofBijective (fun x => ⟨after F C N x,returns F C N h x⟩)
    (Finite.injective_iff_bijective.mp (fun _ _ eq =>
      Subtype.ext (F.injective.iterate (N+1) (congrArg Subtype.val eq))))

def coords (h : full F C N) := (Equiv.ofBijective _ (covers F C N h)).symm

variable (G : Equiv.Perm (Start F C N))
def jump (h : full F C N) (g : Equiv.Perm (Start F C N)) (x : X) :=
  if C x = N then (g (coords F C N h x).1).val else F x

theorem cycle (x : Start F C N) (i : ℕ) (hi : i ≤ N) :
    (jump F C N h G)^[i] x.val = F^[i] x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply' F]
    have a := x.property i (by omega)
    exact ite_eq_right (by omega)

theorem execute (x : Start F C N) :
    (jump F C N h G)^[N+1] x.val = (G x).val := by
  rw [Function.iterate_succ_apply',cycle F C N h G x N le_rfl]
  have a := x.property N le_rfl
  have b : coords F C N h (F^[N] x.val) = (x,⟨N,by omega⟩) :=
    (Equiv.ofBijective _ (covers F C N h)).symm_apply_apply (x,⟨N,by omega⟩)
  simp [jump,show C (F^[N] x.val) = N by omega,b]

theorem reversible : Function.Bijective (jump F C N h G) := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  obtain ⟨⟨x,⟨i,hi⟩⟩,rfl⟩ := (covers F C N h).2 y
  change ∃ z, jump F C N h G z = F^[i] x.val
  cases i with
  | zero =>
    refine ⟨(jump F C N h G)^[N] (G.symm x).val,?_⟩
    rw [← Function.iterate_succ_apply' (jump F C N h G),execute F C N h G,Equiv.apply_symm_apply]
    rfl
  | succ i =>
    refine ⟨(jump F C N h G)^[i] x.val,?_⟩
    rw [← Function.iterate_succ_apply' (jump F C N h G),cycle F C N h G x (i+1) (by omega)]

theorem tick (y : X) :
    C (jump F C N h G y) = if C y = N then 0 else C y + 1 := by
  obtain ⟨⟨x,⟨i,hi⟩⟩,rfl⟩ := (covers F C N h).2 y
  change C (jump F C N h G (F^[i] x.val)) = if C (F^[i] x.val) = N then 0 else C (F^[i] x.val)+1
  have a := x.property i (by omega)
  unfold jump
  split
  · have z (w : Start F C N) : C w.val = 0 := by simpa using (w.property 0 (by omega)).1
    exact z _
  · rw [← Function.iterate_succ_apply' F]
    have b := x.property i.succ (by omega)
    omega

theorem original : jump F C N h (back F C N h) = F := by
  funext y
  obtain ⟨⟨x,⟨i,hi⟩⟩,rfl⟩ := (covers F C N h).2 y
  change jump F C N h _ (F^[i] x.val) = F (F^[i] x.val)
  by_cases e : i = N
  · subst i
    rw [← cycle F C N h (back F C N h) x N le_rfl,← Function.iterate_succ_apply' (jump F C N h (back F C N h)),
      execute F C N h,cycle F C N h _ x N le_rfl,← Function.iterate_succ_apply' F]
    rfl
  · have a := x.property i (by omega)
    exact ite_eq_right (by omega)

theorem history (x : X) (t : ℕ) : C ((jump F C N h G)^[t] x) = C (F^[t] x) := by
  have a := tick F C N h (back F C N h)
  rw [original F C N h] at a
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' F,tick F C N h G,a,ih]

theorem distinct : Function.Injective (jump F C N h) := by
  intro g k eq
  ext x
  have a := execute F C N h g x
  rw [eq,execute F C N h k] at a
  exact a.symm

theorem programs : Fintype.card (Set.range (jump F C N h)) =
    (Fintype.card (Start F C N)).factorial := by
  rw [← Fintype.card_congr (Equiv.ofInjective _ (distinct F C N h)),Fintype.card_perm]

theorem complete (H : Equiv.Perm X) (fixed : ∀ y, C y ≠ N → H y = F y) :
    ∃! g, jump F C N h g = H := by
  let last (x : Start F C N) := F^[N] x.val
  have face (x : Start F C N) : C (last x) = N :=
    reading F C N (x,⟨N,by omega⟩)
  have next (x : Start F C N) : H (last x) ∈ good F C N 0 := by
    obtain ⟨y,hy⟩ := F.surjective (H (last x))
    have cy : C y = N := by
      by_contra ne
      have eq := H.injective ((fixed y ne).trans hy)
      exact ne (eq ▸ face x)
    obtain ⟨⟨z,⟨i,hi⟩⟩,e⟩ := (covers F C N h).2 y
    have a := reading F C N (z,⟨i,hi⟩)
    rw [e,cy] at a
    change N = i at a
    subst i
    rw [← hy,← e]
    change F (F^[N] z.val) ∈ good F C N 0
    rw [← Function.iterate_succ_apply' F]
    exact returns F C N h z
  let g : Equiv.Perm (Start F C N) :=
    Equiv.ofBijective (fun x => ⟨H (last x),next x⟩)
      (Finite.injective_iff_bijective.mp (fun _ _ eq =>
        Subtype.ext (F.injective.iterate N (H.injective (congrArg Subtype.val eq)))))
  have result : jump F C N h g = H := by
    funext y
    unfold jump
    split
    · rename_i cy
      change H (last (coords F C N h y).1) = H y
      have e : place F C N (coords F C N h y) = y :=
        (Equiv.ofBijective _ (covers F C N h)).apply_symm_apply _
      have a := reading F C N (coords F C N h y)
      rw [e,cy] at a
      unfold place at e
      rw [← a] at e
      exact congrArg H e
    · exact (fixed y (by assumption)).symm
  exact ⟨g,result,fun _ eq => distinct F C N h (eq.trans result.symm)⟩
end
end DeepThought.ClockTower
