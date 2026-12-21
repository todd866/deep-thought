import RingAsync
namespace DeepThought.RingCut
open DeepThought.RingAsync
noncomputable section

def finiteCut (d : Depth) := smooth d ∧ ∃ n, ∀ i ≥ n, d i = 0

/-- Successful updates only. Waiting attempts can be omitted. -/
inductive Path : Depth → Depth → Prop
  | done (d) : Path d d
  | next {d e : Depth} (i : ℕ) (enabled : low d i) (rest : Path (bump d i) e) : Path d e

theorem up (d : Depth) (i : ℕ) (h : low d i) :
    bump d i = Function.update d i (d i+1) := by
  classical
  simp [bump,h]

theorem preserves {d e : Depth} (p : Path d e) (h : finiteCut d) : finiteCut e ∧ d ≤ e := by
  induction p with
  | done => exact ⟨h,le_rfl⟩
  | @next d e i hi _ ih =>
    obtain ⟨hs,n,hn⟩ := h
    have f : finiteCut (bump d i) := by
      refine ⟨safe d hs i,n+i+1,fun j hj => ?_⟩
      rw [up d i hi,Function.update_of_ne (by omega : j ≠ i)]
      exact hn j (by omega)
    obtain ⟨g,l⟩ := ih f
    refine ⟨g,le_trans ?_ l⟩
    intro j
    rw [up d i hi,Function.update_apply]
    split
    · subst j; exact Nat.le_succ _
    · exact le_rfl

theorem available (d e : Depth) (h : smooth e) (u : d ≤ e) (ne : d ≠ e) :
    ∃ i, d i < e i ∧ low d i := by
  classical
  have ex : ∃ k, ∃ i, d i = k ∧ d i < e i := by
    by_contra! bad
    apply ne
    funext i
    exact le_antisymm (u i) (bad (d i) i rfl)
  obtain ⟨i,eq,lt⟩ := Nat.find_spec ex
  have lower (j : ℕ) (b : e i ≤ e j+1) : d i ≤ d j := by
    by_contra! a
    have q := Nat.find_min' ex (m := d j) ⟨j,rfl,by omega⟩
    omega
  refine ⟨i,lt,lower (i-1) ?_,lower (i+1) (h i).1⟩
  cases i with
  | zero => simp
  | succ i => simpa using (h i).2

theorem fill (e : Depth) (he : finiteCut e) (d : Depth) (u : d ≤ e) : Path d e := by
  classical
  obtain ⟨h,n,hn⟩ := he
  let gap (v : Depth) := ∑ i ∈ Finset.range n, (e i - v i)
  suffices ∀ k, ∀ v : Depth, v ≤ e → gap v = k → Path v e from this _ d u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hk
    by_cases eq : v = e
    · subst v; exact .done e
    obtain ⟨i,lt,r⟩ := available v e h hv eq
    refine .next i r (ih (gap (bump v i)) ?_ _ ?_ rfl)
    · rw [← hk,up v i r]
      unfold gap
      apply Finset.sum_lt_sum
      · intro j _
        rw [Function.update_apply]
        split <;> subst_vars <;> omega
      · have small : i < n := by
          by_contra! a
          have q := hn i a
          omega
        refine ⟨i,Finset.mem_range.mpr small,?_⟩
        rw [Function.update_self]
        omega
    · intro j
      rw [up v i r,Function.update_apply]
      split
      · subst j; exact lt
      · exact hv j

theorem reachable (d e : Depth) (h : finiteCut d) :
    Path d e ↔ finiteCut e ∧ d ≤ e :=
  ⟨fun p => preserves p h,fun q => fill e q.1 d q.2⟩

theorem merge (d e : Depth) (hd : finiteCut d) (he : finiteCut e) :
    Path d (d ⊔ e) ∧ Path e (d ⊔ e) := by
  obtain ⟨a,n,u⟩ := hd
  obtain ⟨b,m,v⟩ := he
  have f : finiteCut (d ⊔ e) := by
    constructor
    · intro i
      change max (d i) (e i) ≤ max (d (i+1)) (e (i+1))+1 ∧
        max (d (i+1)) (e (i+1)) ≤ max (d i) (e i)+1
      have q := a i
      have r := b i
      omega
    · refine ⟨n+m,fun j hj => ?_⟩
      change max (d j) (e j) = 0
      rw [u j (by omega),v j (by omega)]
      rfl
  exact ⟨fill _ f _ le_sup_left,fill _ f _ le_sup_right⟩

theorem sameSlope (d e : Depth) (a : smooth d) (b : smooth e)
    (tags : ∀ i, d i % 3 = e i % 3) (i : ℕ) :
    d i + e (i+1) = e i + d (i+1) := by
  have q := a i
  have r := b i
  have s := tags i
  have t := tags (i+1)
  omega

theorem offsetOnly (d e : Depth) (a : smooth d) (b : smooth e)
    (tags : ∀ i, d i % 3 = e i % 3) (i : ℕ) :
    d i + e 0 = e i + d 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have q := sameSlope d e a b tags i
    omega

theorem recoverCut (d e : Depth) (hd : finiteCut d) (he : finiteCut e)
    (tags : ∀ i, d i % 3 = e i % 3) : d = e := by
  obtain ⟨a,n,u⟩ := hd
  obtain ⟨b,m,v⟩ := he
  have q := offsetOnly d e a b tags (n+m)
  rw [u (n+m) (by omega),v (n+m) (by omega)] at q
  funext i
  have r := offsetOnly d e a b tags i
  omega

open DeepThought.RingRelax DeepThought.RingPulse

theorem realised (x : Profile) (d e : Depth) (h : smooth d) (p : Path d e) :
    ∃ order : List ℕ, order.foldl attempt (render x d) = render x e ∧
      order.foldl bump d = e := by
  induction p with
  | done => exact ⟨[],rfl,rfl⟩
  | @next d e i _ _ ih =>
    obtain ⟨l,u,v⟩ := ih (safe d h i)
    refine ⟨i::l,?_,v⟩
    rw [List.foldl_cons,simulation x d h i,u]

def plateau (w k : ℕ) : Depth := fun i => k - (i-w)

theorem finitePlateau (w k : ℕ) : finiteCut (plateau w k) := by
  constructor
  · intro i
    unfold plateau
    omega
  · exact ⟨w+k,fun i h => by unfold plateau; omega⟩

def wave : Profile := fun i => (-1:ℝ)^i

theorem vanish (t i : ℕ) : flow wave (t+1) i = 0 := by
  induction t generalizing i with
  | zero => simp [flow,step,wave,pow_succ]
  | succ t ih => rw [flow,step,ih,ih]; norm_num

theorem noPulse (t i : ℕ) : meter wave i t = ⟨0,0⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [meter,vanish,ih]
    norm_num [feed]

theorem hiddenDepth (w k : ℕ) :
    let d := plateau w 2
    let e := plateau w (3*k+2)
    Path (fun _ => 0) d ∧ Path d e ∧
    ∀ i ≤ w, e i = d i + 3*k ∧ render wave e i = render wave d i := by
  dsimp only
  refine ⟨fill _ (finitePlateau w 2) _ (fun _ => Nat.zero_le _),
    fill _ (finitePlateau w (3*k+2)) (plateau w 2) (fun i => Nat.sub_le_sub_right (by omega : 2 ≤ 3*k+2) (i-w)),?_⟩
  intro i hi
  have a : plateau w 2 i = 2 := by unfold plateau; omega
  have b : plateau w (3*k+2) i = 3*k+2 := by unfold plateau; omega
  rw [a,b]
  constructor
  · omega
  · simp only [render,a,b,noPulse,show (3*k+2)%3 = 2%3 by omega,
      show 3*k+2-1 = 3*k+1 by omega,show 2-1 = 1 by rfl]
    rw [vanish (3*k+1),vanish (3*k),vanish 1,vanish 0]

end
end DeepThought.RingCut
