import ClockFeedback
namespace DeepThought.ClockRotation
open DeepThought.TravellingClock DeepThought.ClockArray DeepThought.ClockGeometry
open DeepThought.ClockFeedback

def matchOn (x y : Stream) (s n : Nat) := ∀ i, s ≤ i → i < s+n → x i = y i

def can (w n : Nat) (C : Stream → Prop) := ∃ t, fits w t n ∧
  ∀ x, C x → (evaluate x t = true ↔ half x)

-- A continuation is chosen from the answers so far, with arbitrary
-- completions of unread bits. Both possible branches must work.
private theorem block {w n s len : Nat} {C : Stream → Prop} (room : s+len ≤ w)
    (next : ∀ z, can w n (fun x => C x ∧ matchOn x z s len)) :
    can w (len+n) C := by
  induction len generalizing C with
  | zero =>
    obtain ⟨t,b,h⟩ := next (fun _ => False)
    rw [Nat.zero_add]
    exact ⟨t,b,fun x hx => h x ⟨hx,fun _ _ _ => by omega⟩⟩
  | succ l ih =>
    have branch (b : Prop) : can w (l+n) (fun x => C x ∧ x (s+l) = b) := by
      apply ih (by omega)
      intro z
      obtain ⟨t,f,h⟩ := next (fun i => if i=s+l then b else z i)
      refine ⟨t,f,?_⟩
      rintro x ⟨⟨hx,hb⟩,e⟩
      apply h; refine ⟨hx,?_⟩
      intro i lo hi
      dsimp only; split
      · rename_i eq; rw [eq,hb]
      · exact e i lo (by omega)
    obtain ⟨a,fa,ha⟩ := branch True
    obtain ⟨b,fb,hb⟩ := branch False
    rw [Nat.succ_add]
    refine ⟨.ask (s+l) a b,⟨by omega,fa,fb⟩,?_⟩
    intro x hx
    classical
    change (if x (s+l) then evaluate x a else evaluate x b) = true ↔ _
    split
    · rename_i e; exact ha x ⟨hx,propext (iff_true_intro e)⟩
    · rename_i e; exact hb x ⟨hx,propext (iff_false_intro e)⟩

private theorem last {w i : Nat} {C : Stream → Prop} (hi : i < w) (b : Prop)
    (good : ∀ x, C x → (x i = b ↔ half x)) : can w 1 C := by
  classical
  let a := Tree.answer (decide (True=b))
  let c := Tree.answer (decide (False=b))
  refine ⟨.ask i a c,⟨hi,True.intro,True.intro⟩,?_⟩
  intro x hx
  rw [← good x hx]
  change (if x i then decide (True=b) else decide (False=b)) = true ↔ _
  by_cases h : x i <;> simp [h]

private theorem extend {x y : Stream} {s n : Nat} (a : periodic x n) (b : periodic y n)
    (start : s ≤ n) (pos : 0 < n) (e : matchOn x y s n) : x = y := by
  have after (i : Nat) (h : s ≤ i) : x i = y i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < s+n
      · exact e i h hi
      have u := a (i-n)
      have v := b (i-n)
      rw [Nat.sub_add_cancel (by omega : n ≤ i)] at u v
      exact u.trans ((ih _ (by omega) (by omega)).trans v.symm)
  funext i
  exact (a i).symm.trans ((after (i+n) (by omega)).trans (b i))

private theorem liftPeriod {x : Stream} {d p : Nat} (a : periodic x d) (dvd : d ∣ p+1) :
    periodic x (p+1) := by
  obtain ⟨j,h⟩ := dvd
  intro i; rw [h]
  clear h
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,a,ih]

private theorem seam {x : Stream} {d p : Nat} (a : periodic x d)
    (od : d%2=1) (dvd : d ∣ p+1) : ∃ s < d, x (s+p) = x s := by
  apply Classical.byContradiction
  intro no
  have nq (i) (hi : i < d) : x i ≠ x (i+1) := by
    intro e
    by_cases small : i+1 < d
    · apply no; refine ⟨i+1,small,?_⟩
      rw [show i+1+p=i+(p+1) by omega,liftPeriod a dvd,e]
    · have h : x (0+p) = x i := by
        have u := a (0+p)
        rw [show 0+p+d=i+(p+1) by omega,liftPeriod a dvd] at u
        exact u.symm
      apply no; refine ⟨0,by omega,?_⟩
      rw [h,e,show i+1=0+d by omega,a]
  have alt (i) (hi : i ≤ d) : x i ↔ if i%2=0 then x 0 else ¬x 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ne := nq i hi
      have prev := ih (by omega)
      by_cases ev : i%2=0
      · rw [ite_eq_left ev] at prev
        rw [ite_eq_right (by omega)]
        exact ⟨fun h z => ne (propext (iff_of_true (prev.mpr z) h)),
          fun h => Classical.byContradiction (fun z => ne (propext (iff_of_false (fun t => h (prev.mp t)) z)))⟩
      · rw [ite_eq_right ev] at prev
        rw [ite_eq_left (by omega)]
        exact ⟨fun h => Classical.byContradiction (fun z => ne (propext (iff_of_true (prev.mpr z) h))),
          fun h => Classical.byContradiction (fun z => ne (propext (iff_of_false (fun t => prev.mp t h) z)))⟩
  have bad := alt d (by omega)
  rw [od,ite_eq_right (by decide),show x d=x 0 by simpa using a 0] at bad
  exact (fun h => bad.mp h h) (bad.mpr (fun h => bad.mp h h))

private theorem chooseStart (z : Stream) {p d : Nat} (od : d%2=1)
    (dvd : d ∣ p+1) :
    ∃ s < d, (s=0 ∨ ¬ matchOn (fun _ => z (d-1)) z (d-1) d) ∧
      ∀ y, periodic y d → matchOn y z (d-1) d → y (s+p) = y s := by
  by_cases flat : matchOn (fun _ => z (d-1)) z (d-1) d
  · refine ⟨0,by omega,.inl rfl,?_⟩
    intro y a h
    have eq := extend a (show periodic (fun _ => z (d-1)) d from fun _ => rfl)
      (by omega : d-1 ≤ d) (by omega) (fun i lo hi => (h i lo hi).trans (flat i lo hi).symm)
    rw [eq]
  by_cases ex : ∃ y, periodic y d ∧ matchOn y z (d-1) d
  · obtain ⟨y,a,h⟩ := ex
    obtain ⟨s,hs,eq⟩ := seam a od dvd
    refine ⟨s,hs,.inr flat,?_⟩
    intro v b g
    have same := extend b a (by omega : d-1 ≤ d) (by omega)
      (fun i lo hi => (g i lo hi).trans (h i lo hi).symm)
    rw [same]; exact eq
  · exact ⟨0,by omega,.inl rfl,fun y a h => False.elim (ex ⟨y,a,h⟩)⟩

private theorem emptyCase {w n : Nat} {C : Stream → Prop} (bad : ¬ ∃ x, C x) :
    can w n C := ⟨.answer false,True.intro,fun x h => False.elim (bad ⟨x,h⟩)⟩

private theorem finish {p d k s : Nat} (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k)
    (room : d+d ≤ p+1) (hs : s < d) {z : Stream}
    (choice : s=0 ∨ ¬ matchOn (fun _ => z (d-1)) z (d-1) d)
    (seamOK : ∀ y, periodic y d → matchOn y z (d-1) d → y (s+p)=y s)
    {C : Stream → Prop} (prior : ∀ x, C x → promised p x ∧ matchOn x z (d-1) d)
    (common : ∀ x y, C x → C y → matchOn x y s p) : can (2*p) 1 C := by
  have dvd : d ∣ p+1 := ⟨_,size⟩
  have oddGood (x : Stream) (a : periodic x p) : half x :=
    (oddPart 0 op (by simpa using a : periodic x (p*2^0))).mpr a
  by_cases ex : ∃ x, C x
  case neg => exact emptyCase ex
  obtain ⟨u,hu⟩ := ex
  by_cases compatible : ∃ y, periodic y d ∧ matchOn y u s p
  · obtain ⟨y,b,m⟩ := compatible
    have e := seamOK y b (fun i lo hi => (m i (by omega) (by omega)).trans
      ((prior u hu).2 i lo hi))
    apply last (i:=s+p) (by omega) (y s)
    intro x hx
    have joined : matchOn x y s p := fun i lo hi =>
      (common x u hx hu i lo hi).trans (m i lo hi).symm
    rcases (prior x hx).1 with a|a
    · exact iff_of_true ((a s).trans (joined s (by omega) (by omega))) (oddGood x a)
    · have h := (oddPart k od (by rw [← size]; exact a : periodic x (d*2^k)))
      rw [h]
      constructor
      · intro bit
        have eq := extend a (liftPeriod b dvd) (by omega : s ≤ p+1) (by omega) (by
          intro i lo hi
          by_cases lt : i < s+p
          · exact joined i lo lt
          rw [show i=s+p by omega,bit,e])
        rw [eq]; exact b
      · intro small
        exact (seamOK x small (prior x hx).2).trans (joined s (by omega) (by omega))
  · have changeAt : ∃ i, s ≤ i ∧ i+1 < p ∧ u i ≠ u (i+1) := by
      apply Classical.byContradiction; intro bad
      have flat (i) (lo : s ≤ i) (hi : i < p) : u i = u s := by
        induction i with
        | zero => rw [show s=0 by omega]
        | succ i ih =>
          by_cases eq : s=i+1
          · rw [eq]
          have v : u i = u (i+1) := Classical.byContradiction
            (fun ne => bad ⟨i,by omega,hi,ne⟩)
          exact v.symm.trans (ih (by omega) (by omega))
      rcases choice with rfl|nc
      · exact compatible ⟨fun _ => u 0,fun _ => rfl,fun i lo hi => (flat i lo (by omega)).symm⟩
      · apply nc; intro i lo hi
        have c := (prior u hu).2
        exact (c _ (by omega : d-1 ≤ d-1) (by omega)).symm.trans
          ((flat (d-1) (by omega) (by omega)).trans
            ((flat i (by omega) (by omega)).symm.trans (c i lo hi)))
    obtain ⟨i,lo,hi,ne⟩ := changeAt
    apply last (i:=i+1+p) (by omega) (u (i+1))
    intro x hx
    have h := common x u hx hu
    rcases (prior x hx).1 with a|a
    · exact iff_of_true ((a (i+1)).trans (h _ (by omega) (by omega))) (oddGood x a)
    · rw [show i+1+p=i+(p+1) by omega,a,h i lo (by omega)]
      exact iff_of_false ne (fun root => compatible ⟨x,
        (oddPart k od (by rw [← size]; exact a : periodic x (d*2^k))).mp root,h⟩)

theorem rotated {p d k : Nat} (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) :
    can (2*p) (p+1) (promised p) := by
  have room : d+d ≤ p+1 := by
    cases k with
    | zero => simp at size; omega
    | succ k =>
      have h : 0 < 2^k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two] at size
      have a : d ≤ d*2^k := by simpa using Nat.mul_le_mul_left d h
      omega
  have total : p+1=d+(p+1-d) := by omega
  conv => arg 2; rw [total]
  apply block (s:=d-1) (by omega)
  intro z
  obtain ⟨s,hs,choice,seamOK⟩ := chooseStart z od (show d ∣ p+1 from ⟨_,size⟩)
  have rest : p+1-d=(d-1-s)+((s+p-(d-1+d))+1) := by omega
  rw [rest]
  apply block (s:=s) (by omega)
  intro left
  apply block (s:=d-1+d) (by omega)
  intro right
  apply finish op od size room hs choice seamOK (fun _ hx => hx.1.1)
  intro x y hx hy i lo hi
  by_cases early : i < d-1
  · exact (hx.1.2 i lo (by omega)).trans (hy.1.2 i lo (by omega)).symm
  by_cases mid : i < d-1+d
  · exact (hx.1.1.2 i (by omega) mid).trans (hy.1.1.2 i (by omega) mid).symm
  exact (hx.2 i (by omega) (by omega)).trans (hy.2 i (by omega) (by omega)).symm

theorem optimal {p d k : Nat} (hp : 1 < p) (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) :
    can (2*p) (p+1) (promised p) ∧
    ∀ w n, can w n (promised p) → p+1 ≤ n ∧ 2*p ≤ w := by
  refine ⟨rotated op od size,?_⟩
  rintro w n ⟨t,f,h⟩
  exact necessary hp op t f h
end DeepThought.ClockRotation
