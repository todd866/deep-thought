import ControlReplay
namespace DeepThought.ControlRecurrence
open DeepThought.ControlReplay

def Local (s : Stream) := ∀ i, ∃ p : Nat, 0 < p ∧
  ∀ j, j % p = i % p → s j = s i

def Covers (a : Stream) := ∀ (p i : Nat), 0 < p → ∀ b : Bool,
  ∃ j, j % p = i % p ∧ a j = b

def Identifies (a : Stream) := ∀ m h k t : Stream,
  Local m → Local h → Local k → Local t →
  mix m a h = mix k a t → m = k ∧ h = t

private theorem refineMod {i j p q : Nat} (d : p ∣ q) (e : j % q = i % q) :
    j % p = i % p := by
  rw [← Nat.mod_mod_of_dvd j d,← Nat.mod_mod_of_dvd i d,e]

theorem common {P Q : Nat → Prop} {i : Nat}
    (hp : ∃ p : Nat, 0 < p ∧ ∀ j, j % p = i % p → P j)
    (hq : ∃ q : Nat, 0 < q ∧ ∀ j, j % q = i % q → Q j) :
    ∃ r : Nat, 0 < r ∧ ∀ j, j % r = i % r → P j ∧ Q j := by
  obtain ⟨p,pp,u⟩ := hp
  obtain ⟨q,pq,v⟩ := hq
  exact ⟨p*q,Nat.mul_pos pp pq,fun j e =>
    ⟨u j (refineMod (Nat.dvd_mul_right p q) e),v j (refineMod (Nat.dvd_mul_left q p) e)⟩⟩

theorem sufficesCover (a : Stream) (c : Covers a) : Identifies a := by
  intro m h k t hm hh hk ht eq
  have point (i : Nat) : m i = k i ∧ h i = t i := by
    obtain ⟨r,pr,u⟩ := common (common (hm i) (hh i)) (common (hk i) (ht i))
    have both (b : Bool) : (h i ^^ (m i && b)) = (t i ^^ (k i && b)) := by
      obtain ⟨j,e,hj⟩ := c r i pr b
      obtain ⟨⟨em,eh⟩,ek,et⟩ := u j e
      have out := congrFun eq j
      unfold mix at out
      rwa [em,eh,ek,et,hj] at out
    have x := both false
    have y := both true
    revert x y; cases m i <;> cases k i <;> cases h i <;> cases t i <;> decide
  exact ⟨funext fun i => (point i).1,funext fun i => (point i).2⟩

private theorem periodic (p : Nat) (hp : 0 < p) (f : Nat → Bool) :
    Local (fun j => f (j % p)) :=
  fun _ => ⟨p,hp,fun _ e => congrArg f e⟩

theorem criterion (a : Stream) : Identifies a ↔ Covers a := by
  refine ⟨?_,sufficesCover a⟩
  intro idn p i hp b
  apply Classical.byContradiction
  intro miss
  let f := fun r => decide (r = i % p)
  let z : Stream := fun _ => false
  have hz : Local z := fun _ => ⟨1,by decide,fun _ _ => rfl⟩
  have e : mix (fun j => f (j % p)) a (fun j => f (j % p) && !b) = mix z a z := by
    funext j
    by_cases hj : j % p = i % p
    · have ne : a j ≠ b := fun h => miss ⟨j,hj,h⟩
      simp [mix,f,z,hj]
      revert ne; cases a j <;> cases b <;> decide
    · simp [mix,f,z,hj]
  have bad := congrFun (idn _ _ _ _ (periodic p hp f)
    (periodic p hp (fun r => f r && !b)) hz hz e).1 i
  simp [f,z] at bad

def squares (n : Nat) : Bool := decide (n.sqrt % 2 = 1)

theorem root {n k : Nat} (lo : k*k ≤ n) (hi : n < (k+1)*(k+1)) :
    n.sqrt = k := by
  have u := Nat.sqrt_le n
  have v := Nat.lt_succ_sqrt n
  by_cases e : n.sqrt = k
  · exact e
  by_cases l : n.sqrt < k
  · have h := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt l)
    omega
  · have g : k+1 ≤ n.sqrt := by omega
    have h := Nat.mul_le_mul g g
    omega

theorem singleHistory : Identifies squares := by
  apply sufficesCover
  intro p i hp b
  have hr := Nat.mod_lt i hp
  cases b
  · refine ⟨i%p + p*(p+p+p+p),by rw [Nat.add_mul_mod_self_left,Nat.mod_mod],?_⟩
    unfold squares
    rw [root (k:=p+p)]
    · apply decide_eq_false; omega
    all_goals (try simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]) <;> omega
  · refine ⟨i%p + p*(p+p+p+p+6),by rw [Nat.add_mul_mod_self_left,Nat.mod_mod],?_⟩
    unfold squares
    rw [root (k:=p+p+1)]
    · apply decide_eq_true; omega
    all_goals (try simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]) <;> omega

-- Any finite record can be explained by any prescribed finite control pattern.
theorem finiteAmbiguity (N : Nat) (a y wanted : Stream) :
    ∃ m h : Stream, Local m ∧ Local h ∧
      ∀ i, i < N → mix m a h i = y i ∧ m i = wanted i := by
  let f := mix wanted a y
  refine ⟨_,_,periodic (N+1) (by omega) wanted,periodic (N+1) (by omega) f,?_⟩
  intro i hi
  simp only [f,mix]
  rw [Nat.mod_eq_of_lt (show i < N+1 by omega)]
  cases y i <;> cases wanted i <;> cases a i <;> decide

-- Any exact decoder on admissible histories is discontinuous at every
-- admissible history, even when asked only for one coordinate.
theorem nowhereStable (a : Stream) (decode : Stream → Stream)
    (correct : ∀ m h, Local m → Local h → decode (mix m a h) = m)
    (m h : Stream) (hm : Local m) (hh : Local h) (i N : Nat) :
    ∃ k t, Local k ∧ Local t ∧
      (∀ j, j < N → mix k a t j = mix m a h j) ∧
      decode (mix k a t) i ≠ decode (mix m a h) i := by
  obtain ⟨k,t,hk,ht,e⟩ := finiteAmbiguity (N+i+1) a (mix m a h) (fun j => !(m j))
  refine ⟨k,t,hk,ht,fun j hj => (e j (by omega)).1,?_⟩
  rw [correct k t hk ht,correct m h hm hh,(e i (by omega)).2]
  cases m i <;> decide

theorem exactDecoder : ∃ decode : Stream → Stream,
    ∀ m h, Local m → Local h → decode (mix m squares h) = m := by
  classical
  let admits := fun (y k : Stream) => ∃ t, Local k ∧ Local t ∧ mix k squares t = y
  refine ⟨fun y => if ex : ∃ k, admits y k then Classical.choose ex else fun _ => false,?_⟩
  intro m h hm hh
  have ex : ∃ k, admits (mix m squares h) k := ⟨m,h,hm,hh,rfl⟩
  simp only [dif_pos ex]
  obtain ⟨t,hk,ht,e⟩ := Classical.choose_spec ex
  exact (singleHistory _ _ _ _ hk ht hm hh e).1
end DeepThought.ControlRecurrence
