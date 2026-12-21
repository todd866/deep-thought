import ClockArray
namespace DeepThought.ClockGeometry
open DeepThought.TravellingClock DeepThought.ClockArray

private theorem times {x : Stream} {p : Nat} (h : periodic x p) (i j : Nat) :
    x (i+j*p) = x i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

private theorem residue {x : Stream} {p : Nat} (h : periodic x p) (i : Nat) :
    x (i%p) = x i := by
  have e := times h (i%p) (i/p)
  rw [Nat.mul_comm,Nat.mod_add_div] at e
  exact e.symm

private theorem oddRoot {x : Stream} {p : Nat} (h : periodic x p) (odd : p%2=1) :
    half x := by
  refine (criterion _).mpr ⟨p/2+1,?_⟩
  funext i
  unfold shift
  rw [show i+(p/2+1+(p/2+1))=i+1+p by omega,h]

private theorem halve {x : Stream} {d : Nat} (h : periodic x (d*2)) (root : half x) :
    periodic x d := by
  obtain ⟨m,e⟩ := (criterion _).mp root
  have repeatStep (n i : Nat) : x (i+n*(m+m)) = x (i+n) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have b := congrFun e (i+n*(m+m))
      unfold shift at b
      rw [b,show i+n*(m+m)+1=i+1+n*(m+m) by omega,ih]
      congr 1; omega
  intro i
  rw [← repeatStep d i,show d*(m+m)=m*(d*2) by
    rw [← Nat.mul_two,← Nat.mul_assoc,Nat.mul_comm d m,Nat.mul_assoc],times h]

theorem oddPart {x : Stream} {d : Nat} (k : Nat) (odd : d%2=1)
    (h : periodic x (d*2^k)) : half x ↔ periodic x d := by
  refine ⟨fun root => ?_,fun a => oddRoot a odd⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    exact ih (halve h root)

-- Each residue of q gets exactly one site. This indexing is forced at
-- the minimum budget by the blank-input lower bound.
def layout (p : Nat) (f : Nat → Nat) := ∀ r < p+1, f r % (p+1) = r
def solves (p : Nat) (f : Nat → Nat) := ∀ x y, promised p x → promised p y →
    (∀ r < p+1, x (f r) = y (f r)) → (half x ↔ half y)

def trace (p : Nat) (f : Nat → Nat) (x : Stream) : Stream :=
  fun i => x (f (i%(p+1)))

private theorem tracePeriod (p : Nat) (f : Nat → Nat) (x : Stream) :
    periodic (trace p f x) (p+1) := by
  intro i; unfold trace; rw [Nat.add_mod_right]

private theorem recover {p : Nat} {f : Nat → Nat} (l : layout p f)
    {x : Stream} (a : periodic x (p+1)) : trace p f x = x := by
  funext i
  unfold trace
  rw [← residue a (f _),l _ (Nat.mod_lt _ (by omega)),residue a]

theorem classification {p d k : Nat} {f : Nat → Nat} (l : layout p f)
    (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) :
    solves p f ↔ ∀ r < p+1, ∀ s < p+1, r%d = s%d → f r%p = f s%p := by
  constructor
  · intro decide r hr s hs same
    let x := mark p (f s%p)
    have a : periodic x p := by intro i; unfold x mark; rw [Nat.add_mod_right]
    have b := tracePeriod p f x
    have root := (decide x _ (.inl a) (.inr b) (by
      intro j hj; unfold trace; rw [l j hj])).mp (oddRoot a op)
    rw [size] at b
    have small := (oddPart k od b).mp root
    have e := (residue small r).symm.trans ((congrArg (trace p f x) same).trans (residue small s))
    unfold trace x mark at e
    rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at e
    exact Eq.mpr e rfl
  · intro geometry x y hx hy same
    have faithful (z : Stream) (hz : promised p z) : half z ↔ half (trace p f z) := by
      rcases hz with a|b
      · refine ⟨fun _ => oddRoot ?_ od, fun _ => oddRoot a op⟩
        intro i
        unfold trace
        have dvd : d ∣ p+1 := ⟨2^k,size⟩
        have g := geometry ((i+d)%(p+1)) (Nat.mod_lt _ (by omega))
          (i%(p+1)) (Nat.mod_lt _ (by omega)) (by
            rw [Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd,Nat.add_mod_right])
        exact (residue a _).symm.trans ((congrArg z g).trans (residue a _))
      · rw [recover l b]
    have eq : trace p f x = trace p f y := by
      funext i; exact same _ (Nat.mod_lt _ (by omega))
    rw [faithful x hx,faithful y hy,eq]

private theorem gap {x y m : Nat} (lt : x < y) (same : x%m=y%m) : m ∣ y-x := by
  have a := Nat.mod_add_div x m
  have b := Nat.mod_add_div y m
  have c := Nat.dvd_sub (Nat.dvd_mul_right m (y/m)) (Nat.dvd_mul_right m (x/m))
  rw [show m*(y/m)-m*(x/m)=y-x by omega] at c
  exact c

private theorem packing (n : Nat) (g : Nat → Nat) (bound : ∀ i < n, g i < n-1)
    (inj : ∀ i < n, ∀ j < n, g i = g j → i = j) : n ≤ n-1 := by
  have nd : ((List.range n).map g).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun a b ne eq =>
      ne (inj _ (List.mem_range.mp a) _ (List.mem_range.mp b) eq))
      (List.nodup_iff_pairwise_ne.mp List.nodup_range)
  have sub : ((List.range n).map g) ⊆ List.range (n-1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (bound i (List.mem_range.mp hi))
  simpa using nd.length_le_of_subset sub

-- Width counts both endpoints and allows arbitrary translations of the array.
theorem reach {p d k start width : Nat} {f : Nat → Nat} (l : layout p f)
    (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) (good : solves p f)
    (inside : ∀ r < p+1, start ≤ f r ∧ f r < start+width) :
    (2^k-1)*(p*d)+d ≤ width := by
  have dp : 0 < d := by omega
  have pos : 0 < p*d := Nat.mul_pos (by omega) dp
  have cop : Nat.Coprime p d := by
    apply Nat.eq_one_of_dvd_one
    have div : d ∣ p+1 := ⟨_,size⟩
    have h := Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_right p d) div) (Nat.gcd_dvd_left p d)
    simpa using h
  let base := start+d-1
  let r := fun i => base%d+i*d
  let s := fun i => f (r i)
  let g := fun i => (s i-base)/(p*d)
  have valid (i) (hi : i < 2^k) : r i < p+1 := by
    have a := Nat.mul_le_mul_right d hi
    rw [Nat.succ_mul,Nat.mul_comm (2^k)] at a
    have := Nat.mod_lt base dp
    unfold r; omega
  have residueD (i) (hi : i < 2^k) : s i%d=base%d := by
    unfold s
    rw [← Nat.mod_mod_of_dvd (f _) (show d ∣ p+1 from ⟨_,size⟩),l _ (valid i hi)]
    unfold r; rw [Nat.add_mul_mod_self_right,Nat.mod_mod]
  have lo (i) (hi : i < 2^k) : base ≤ s i := by
    have a : start ≤ s i := (inside _ (valid i hi)).1
    apply Nat.le_of_not_gt
    intro h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (gap h (residueD i hi))
    unfold base at *; omega
  have order (i) (hi : i < 2^k) (j) (hj : j < 2^k) (lt : s i < s j) :
      g i ≠ g j := by
    have same : s i%p=s j%p := (classification l op od size).mp good _ (valid i hi)
      _ (valid j hj) (by unfold r; rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right])
    have dist := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
      (cop.mul_dvd_of_dvd_of_dvd (gap lt same) (gap lt ((residueD i hi).trans (residueD j hj).symm)))
    intro eq
    have a := Nat.mod_add_div (s i-base) (p*d)
    have b := Nat.mod_add_div (s j-base) (p*d)
    have c := Nat.mod_lt (s j-base) pos
    unfold g at eq
    rw [eq] at a
    have := lo i hi
    omega
  apply Nat.le_of_not_gt
  intro small
  have bad := packing (2^k) g (by
    intro i hi
    have a : s i < start+width := (inside _ (valid i hi)).2
    have b := lo i hi
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold base at *; omega) (by
    intro i hi j hj h
    have e : s i = s j := by
      exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => order j hj i hi lt h.symm))
        (Nat.le_of_not_gt (fun lt => order i hi j hj lt h))
    have a := congrArg (fun x => x%(p+1)) e
    change f (r i)%(p+1)=f (r j)%(p+1) at a
    rw [l _ (valid i hi),l _ (valid j hj)] at a
    exact Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel a))
  have : 0 < 2^k := Nat.pow_pos (by omega)
  omega

def reverseIndex (n i : Nat) := if i = 0 then 0 else n-i
def compactSites (p d k r : Nat) := r%d + reverseIndex (2^k) (r/d)*(p*d)

theorem attain {p d k : Nat} (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) :
    layout p (compactSites p d k) ∧ solves p (compactSites p d k) ∧
    ∀ r < p+1, compactSites p d k r < (2^k-1)*(p*d)+d := by
  have dp : 0 < d := by omega
  have index (r) (hr : r < p+1) : r/d < 2^k := by
    rw [Nat.div_lt_iff_lt_mul dp,Nat.mul_comm,size.symm]; exact hr
  have l : layout p (compactSites p d k) := by
    intro r hr
    have a := Nat.mod_add_div r d
    unfold compactSites reverseIndex
    split
    · rename_i z
      rw [z,Nat.mul_zero,Nat.add_zero] at a
      rw [Nat.zero_mul,Nat.add_zero,a,Nat.mod_eq_of_lt hr]
    · rename_i nz
      let j := 2^k-r/d
      have pos : 0 < j*d := Nat.mul_pos (Nat.sub_pos_of_lt (index r hr)) dp
      have sum : r+j*d = r%d+(p+1) := by
        have v := Nat.mul_add d (r/d) j
        rw [show r/d+j=2^k from Nat.add_sub_of_le (Nat.le_of_lt (index r hr)),← size,
            Nat.mul_comm d j] at v
        omega
      have eq : r%d+j*(p*d) = r+(j*d-1)*(p+1) := by
        have h := Nat.succ_mul (j*d-1) (p+1)
        rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos,Nat.mul_succ (j*d) p] at h
        rw [Nat.mul_comm p d,← Nat.mul_assoc]
        omega
      change (r%d+j*(p*d))%(p+1)=r
      rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  refine ⟨l,(classification l op od size).mpr ?_,?_⟩
  · intro r hr s hs eq
    unfold compactSites
    rw [Nat.mul_comm p d,← Nat.mul_assoc,← Nat.mul_assoc,Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right,eq]
  · intro r hr
    have h : reverseIndex (2^k) (r/d) ≤ 2^k-1 := by
      unfold reverseIndex; split
      · exact Nat.zero_le _
      · rename_i nz; exact Nat.sub_le_sub_left (Nat.pos_of_ne_zero nz) _
    have := Nat.mul_le_mul_right (p*d) h
    have := Nat.mod_lt r dp
    unfold compactSites; omega
end DeepThought.ClockGeometry
