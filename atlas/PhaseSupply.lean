import BlockMemory
namespace DeepThought.PhaseSupply
open DeepThought.BlockMemory
variable {A Y B : Type*}

-- The decoder may take a different finite time at every start.
def Adaptive (r : ℕ → B) (m d : ℕ) :=
  ∀ i ≥ d, ∃ n, ∀ j ≥ d, (∀ h ≤ n, r (i+h) = r (j+h)) → i ≡ j [MOD m]

theorem adaptive [Fintype Y] (u : ℕ → A) (s : ℕ → Y) (f : A → Y → Y)
    (read : A → Y → B) (step : ∀ i, s (i+1) = f (u i) (s i))
    (m d r : ℕ) (pos : 0 < m)
    (many : ∀ i ≥ d, ∀ n, ∃ t : Fin r → ℕ, (∀ a, d ≤ t a) ∧
      (∀ a h, h ≤ n → u (t a+h) = u (i+h)) ∧
      (∀ a c, t a ≡ t c [MOD m] → a = c))
    (dec : Adaptive (fun i => read (u i) (s i)) m d) :
    r ≤ Fintype.card Y := by
  classical
  let phase (i : ℕ) : Fin m := ⟨i % m,Nat.mod_lt _ (by positivity)⟩
  let pool (i n : ℕ) : Finset (Y × Fin m) := Finset.univ.filter fun y =>
    ∃ j ≥ d, (s j,phase j) = y ∧ ∀ h ≤ n, u (j+h) = u (i+h)
  have ex : ∃ m, ∃ i ≥ d, ∃ n, (pool i n).card = m := ⟨_,d,le_rfl,0,rfl⟩
  obtain ⟨i,di,n,small⟩ := Nat.find_spec ex
  obtain ⟨t,dt,copy,sep⟩ := many i di n
  have inj : Function.Injective (fun a => s (t a)) := by
    intro a c e
    obtain ⟨w,win⟩ := dec (t a) (dt a)
    have sub : pool (t a) (max w n) ⊆ pool i n := by
      intro y hy
      obtain ⟨j,dj,hj,v⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,dj,hj,
        fun h le => (v h (by omega)).trans (copy a h le)⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [small]
      exact Nat.find_min' ex ⟨t a,dt a,max w n,rfl⟩)
    have mem : (s (t c),phase (t c)) ∈ pool (t a) (max w n) := by
      rw [eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t c,dt c,rfl,copy c⟩
    obtain ⟨j,dj,hj,v⟩ := (Finset.mem_filter.mp mem).2
    have same (h : ℕ) (le : h ≤ w) : s (t a+h) = s (j+h) := by
      induction h with
      | zero => exact e.trans (congrArg Prod.fst hj).symm
      | succ h ih =>
        rw [← Nat.add_assoc,← Nat.add_assoc j,step,step,v h (by omega),ih (by omega)]
    have r := win j dj (fun h le => by dsimp only; rw [v h (by omega),same h le])
    have z : j ≡ t c [MOD m] := congrArg (fun y : Y × Fin m => y.2.val) hj
    exact sep a c (r.trans z)
  simpa using Fintype.card_le_of_injective _ inj

-- Every finite prefix has some return grid in the allowed family.
def Supplied (S : Set ℕ) (u : ℕ → A) :=
  ∀ n, ∃ D ∈ S, 0 < D ∧ ∀ a h : ℕ, h ≤ n → u (a*D+h) = u h

theorem apart {m D i : ℕ} (hd : 0 < D) (a c : Fin (cycles m D))
    (e : a.val*D+i ≡ c.val*D+i [MOD m]) : a = c := by
  suffices h : ∀ x y : Fin (cycles m D), x.val < y.val →
      x.val*D+i ≡ y.val*D+i [MOD m] → False by
    rcases lt_trichotomy a.val c.val with l|l|l
    · exact (h a c l e).elim
    · exact Fin.ext l
    · exact (h c a l e.symm).elim
  intro x y lt eq
  have v := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right D lt.le)).mp
    (Nat.ModEq.add_right_cancel' i eq)
  rw [← Nat.sub_mul] at v
  have le : cycles m D ≤ y.val-x.val := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [multiple hd]
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) hd) (Nat.lcm_dvd v (dvd_mul_left _ _))
  omega

theorem necessaryGrid [Fintype Y] (u : ℕ → A) (s : ℕ → Y) (f : A → Y → Y)
    (read : A → Y → B) (step : ∀ i, s (i+1) = f (u i) (s i))
    (S : Set ℕ) (sup : Supplied S u) (m d : ℕ) (pos : 0 < m)
    (dec : Adaptive (fun i => read (u i) (s i)) m d) :
    ∃ D ∈ S, 0 < D ∧ cycles m D ≤ Fintype.card Y := by
  by_contra! bad
  suffices Fintype.card Y + 1 ≤ Fintype.card Y by omega
  apply adaptive u s f read step m d _ pos _ dec
  intro i di n
  obtain ⟨D,hD,hd,h⟩ := sup (i+n)
  have size := bad D hD hd
  refine ⟨fun a => a.val*D+i,fun _ => di.trans (Nat.le_add_left _ _),?_,?_⟩
  · intro a j le
    rw [Nat.add_assoc]
    exact h _ _ (by omega)
  · intro a c eq
    have e := apart (i := i) (m := m) hd ⟨a.val,by omega⟩ ⟨c.val,by omega⟩ eq
    exact Fin.ext (congrArg (fun z : Fin (cycles m D) => z.val) e)

def CanRead (S : Set ℕ) (m q d : ℕ) :=
  ∃ (u : ℕ → ℕ) (s : ℕ → Fin q) (R : ℕ → Fin q → Fin q × ℕ),
    Supplied S u ∧ (∀ i, s (i+1) = (R (u i) (s i)).1) ∧
    Adaptive (fun i => (R (u i) (s i)).2) m d

theorem exactGrid (S : Set ℕ) (m q d : ℕ) (pos : 0 < m) :
    CanRead S m q d ↔ ∃ D ∈ S, 0 < D ∧ cycles m D ≤ q := by
  constructor
  · rintro ⟨u,s,R,sup,step,dec⟩
    simpa using necessaryGrid u s (fun a y => (R a y).1) (fun a y => (R a y).2)
      step S sup m d pos dec
  rintro ⟨D,hD,hd,le⟩
  have shape : ∀ t r, 0 < r → (loop (fun i => i%m) t r ↔ 0 ≤ t ∧ m ∣ r) := by
    intro t r _
    constructor
    · intro h
      have a : t+r ≡ t+0 [MOD m] := by simpa only [Nat.ModEq,Nat.add_zero] using h 0
      exact ⟨Nat.zero_le _,Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' t a)⟩
    · rintro ⟨_,v⟩ i
      exact (Nat.ModEq.refl (t+i)).add (Nat.modEq_zero_iff_dvd.mpr v)
  have b : blocks 0 D = 0 := Nat.eq_zero_of_le_zero ((ceiling hd 0 0).mpr (Nat.zero_le _))
  obtain ⟨R,s,h⟩ := (exactCost (q := q) hd _ 0 m pos shape).mpr (by simpa [b] using le)
  refine ⟨fun i => i%D,s,fun a y => R y a,?_,fun i => (congrArg Prod.fst (h i)).symm,?_⟩
  · exact fun _ => ⟨D,hD,hd,fun a i _ => by simp [Nat.add_comm (a*D)]⟩
  · intro i _
    refine ⟨0,fun j _ e => ?_⟩
    have v := e 0 le_rfl
    simpa [h,Nat.ModEq] using v

-- All finite words occur arbitrarily late. No underlying clock is assumed.
def Rich (u : ℕ → A) :=
  ∀ (w : ℕ → A) (n d : ℕ), ∃ j ≥ d, ∀ h ≤ n, u (j+h) = w h

theorem richLower [Fintype Y] (u : ℕ → A) (s : ℕ → Y) (f : A → Y → Y)
    (read : A → Y → B) (step : ∀ i, s (i+1) = f (u i) (s i))
    (rich : Rich u) (m d : ℕ) (pos : 0 < m)
    (dec : Adaptive (fun i => read (u i) (s i)) m d) :
    m ≤ Fintype.card Y := by
  apply adaptive u s f read step m d _ pos _ dec
  intro i _ n
  let L := (n+1)*m+1
  have big : n < L := by
    have := Nat.le_mul_of_pos_right (n+1) pos
    unfold L
    omega
  obtain ⟨j,dj,h⟩ := rich (fun z => u (i + z%L)) (m*L+n) d
  refine ⟨fun a => j+a.val*L,fun a => dj.trans (Nat.le_add_right _ _),?_,?_⟩
  · intro a z le
    rw [Nat.add_assoc,h _ (Nat.add_le_add (Nat.mul_le_mul_right L a.isLt.le) le)]
    rw [Nat.add_comm (a.val*L),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : z < L)]
  · intro a c e
    have eq := Nat.ModEq.add_left_cancel' j e
    have r (v : ℕ) : v * L ≡ v [MOD m] := by
      unfold L
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.add_comm]
      exact Nat.add_mul_mod_self_right _ _ _
    have y := (r a.val).symm.trans (eq.trans (r c.val))
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt c.isLt] using y)

theorem counter (u : ℕ → A) (m d : ℕ) [NeZero m] :
    ∃ s : ℕ → ZMod m, Fintype.card (ZMod m) = m ∧
      (∀ i, s (i+1) = s i + 1) ∧
      Adaptive (fun i => (u i,s i)) m d := by
  refine ⟨fun i => i,ZMod.card _,fun i => by simp,?_⟩
  intro i _
  refine ⟨0,fun j _ e => ?_⟩
  exact (ZMod.natCast_eq_natCast_iff i j m).mp (congrArg Prod.snd (e 0 le_rfl))

end DeepThought.PhaseSupply
