import DyadicClock
namespace DeepThought.ClockScale
open DeepThought.ClockCompletion DeepThought.DyadicClock
variable {I A : Type}

private theorem collision (P : Nat) (hp : 0 < P) :
    ∃ a b : Nat, a < b ∧ b ≤ P ∧ 2^a%P=2^b%P := by
  let f := fun k : Nat => 2^k%P
  apply Classical.byContradiction; intro bad
  have nd : ((List.range (P+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro a b ha hb ne e
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact bad ⟨a,b,lt,Nat.le_of_lt_succ (List.mem_range.mp hb),e⟩
    · exact bad ⟨b,a,lt,Nat.le_of_lt_succ (List.mem_range.mp ha),e.symm⟩
  have sub : ((List.range (P+1)).map f) ⊆ List.range P := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (Nat.mod_lt _ hp)
  have := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at this; omega

theorem returnScale (P : Nat) (odd : P%2=1) :
    ∃ r, 0 < r ∧ r ≤ P ∧ 2^r%P=1%P := by
  obtain ⟨a,b,lt,le,eq⟩ := collision P (by omega)
  refine ⟨b-a,by omega,by omega,?_⟩
  rw [← reduce P a (2^(b-a)) odd,← reduce P a 1 odd]
  unfold offset
  rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lt),Nat.one_mul,Nat.mul_mod,← eq,← Nat.mul_mod]

def sameFilm (p : I → Nat) (x : Bank I A) (L : List I) (k j : Nat) :=
  ∀ n, ∀ i ∈ L, sync (move p k n x) (move p j n x) i

-- One scale period works for all sample indices, all starting grids,
-- and every bank with the specified channel periods.
theorem replay {p : I → Nat} (odd : ∀ i, p i%2=1) (L : List I) :
    ∃ r, 0 < r ∧ ∀ (x : Bank I A), cycles p x → ∀ k m, sameFilm p x L k (k+r*m) := by
  obtain ⟨P,o,dvd⟩ := common p odd L
  obtain ⟨r,pos,_,ret⟩ := returnScale P o
  refine ⟨r,pos,?_⟩
  intro x hx k m n i hi t
  have e : 2^(r*m)%p i=1%p i := by
    have big : 2^(r*m)%P=1%P := by
      rw [Nat.pow_mul,Nat.pow_mod,ret,← Nat.pow_mod,Nat.one_pow]
    rw [← Nat.mod_mod_of_dvd _ (dvd i hi),big,Nat.mod_mod_of_dvd _ (dvd i hi)]
  have u : (p i/2+1)^(r*m)%p i=1%p i := by
    have v := reduce (p i) (r*m) 1 (odd i)
    unfold offset at v
    rw [Nat.one_mul,Nat.mul_mod,e,← Nat.mul_mod,Nat.one_mul] at v
    exact v
  apply same hx i
  unfold offset
  rw [Nat.pow_add,← Nat.mul_assoc]
  symm
  rw [Nat.mul_mod,u,← Nat.mul_mod,Nat.mul_one]

-- Positive decisions may depend on the sample number and on arbitrary
-- channel histories, but each yes must have a finite witness.
def witnessed (p : I → Nat) (x : Bank I A) (accept : Nat → Nat → Prop) :=
  ∀ k n, accept k n → ∃ L : List I, ∀ j, sameFilm p x L k j → accept j n

theorem arbitrarilyEarly {p : I → Nat} (odd : ∀ i, p i%2=1) {x : Bank I A}
    (hx : cycles p x) {accept : Nat → Nat → Prop} (cert : witnessed p x accept)
    {k n : Nat} (yes : accept k n) (B : Nat) :
    ∃ j, k < j ∧ B*n < 2^j ∧ accept j n := by
  obtain ⟨L,h⟩ := cert k n yes
  obtain ⟨r,pos,all⟩ := replay (A:=A) odd L
  have le : B*n+1 ≤ r*(B*n+1) := by simpa using Nat.mul_le_mul_right (B*n+1) pos
  refine ⟨k+r*(B*n+1),by omega,?_,h _ (all x hx k _)⟩
  exact Nat.lt_trans (by omega) Nat.lt_two_pow_self

theorem noDelay {p : I → Nat} (odd : ∀ i, p i%2=1) {x : Bank I A}
    (hx : cycles p x) {accept : Nat → Nat → Prop} (cert : witnessed p x accept)
    {B : Nat} (guarded : ∀ k n, B*n < 2^k → ¬ accept k n) :
    ∀ k n, ¬ accept k n := by
  intro k n yes
  obtain ⟨j,_,lt,a⟩ := arbitrarilyEarly odd hx cert yes B
  exact guarded j n lt a

-- The reference is fixed: the all-odd bank one ordinary tick after zero.
-- This predicate itself is independent of which grid is being used.
def aligned (y : Bank Nat Nat) := ∀ i, y 0 i = 1 % dial i
def event (k n : Nat) := aligned (move dial k n bank)
def recorded (k n : Nat) := ∃ m, m ≤ n ∧ event k m

theorem exactEvent (k n : Nat) : event k n ↔ n=2^k := by
  constructor
  · intro hit
    let i := n+2^k+1
    have big : n < dial i ∧ 2^k < dial i ∧ 1 < dial i := by
      unfold dial i; have : 0 < 2^k := Nat.pow_pos (by omega); omega
    have e := hit i
    change (0+offset (dial i) k n)%dial i = 1%dial i at e
    rw [Nat.zero_add,Nat.mod_eq_of_lt big.2.2] at e
    have a : offset (dial i) k n * 2^k % dial i = n%dial i := by
      unfold offset; rw [Nat.mul_right_comm]; exact reduce _ k n (by unfold dial; omega)
    rw [Nat.mul_mod,e,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt big.2.1,
      Nat.mod_eq_of_lt big.1] at a
    exact a.symm
  · rintro rfl
    intro i
    change (0+offset (dial i) k (2^k))%dial i = 1%dial i
    simpa using reduce (dial i) k 1 (by unfold dial; omega)

theorem permanent (k n : Nat) : recorded k n ↔ 2^k ≤ n := by
  constructor
  · rintro ⟨m,le,h⟩; rw [← (exactEvent k m).mp h]; exact le
  · exact fun le => ⟨2^k,le,(exactEvent _ _).mpr rfl⟩

-- Every particular positive decision has a false lookalike for any
-- proposed finite set, even if that set was chosen after seeing the data.
theorem noCertificate {k n : Nat} (yes : recorded k n) (L : List Nat) (B : Nat) :
    ∃ j, k < j ∧ B*n < 2^j ∧ sameFilm dial bank L k j ∧ ¬ recorded j n := by
  let seen := fun j m => sameFilm dial bank L k j ∧ m=n
  have w : witnessed dial bank seen := by
    rintro j m ⟨a,h⟩
    exact ⟨L,fun r b => ⟨fun t i hi u => (a t i hi u).trans (b t i hi u),h⟩⟩
  have start : seen k n := ⟨fun _ _ _ _ => rfl,rfl⟩
  obtain ⟨j,lt,small,s⟩ := arbitrarilyEarly (p:=dial) (by intro i; unfold dial; omega)
    (x:=bank) (fun i t => Nat.add_mod_right t (dial i)) w start (B+1)
  rw [Nat.succ_mul] at small
  have hn := (permanent k n).mp yes
  refine ⟨j,lt,by omega,s.1,?_⟩
  rw [permanent]; omega
end DeepThought.ClockScale
