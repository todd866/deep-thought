import SlipDrive
namespace DeepThought.SlipRotor
open SlipSwitch SlipGate SlipDrive SlipSignal
open SlipLift (X drag base)
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}

def k (n t : ℕ) := if t=0 then 0 else min n (t/2+1)
def m (n t : ℕ) := t-k n t
def cell (n t : ℕ) := front n (k n t) (m n t)

def bridge (u v : State n) : X n :=
  (1-2*δ n) • mid (center u) (center v) + (2*δ n) • grey n

def vertex (n t : ℕ) : X n :=
  if t=0 then center (start n)
  else if 2*n<t then center (finish n)
  else bridge (cell n (t-1)) (cell n t)

def Good (a b : ℝ) (u v : State n) :=
  ∃ o : Sites n, bridge u v = mark u (profile o) ∧
    bridge u v = mark v (profile o) ∧ drag a b (bridge u v) ≤ base n a b

private theorem good_of_touch (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : State n} {o : Sites n}
    (touch : Touch u v o) (z : u.1 = v.1 ∨ u.2 = v.2)
    (one : norm2 (center u - center v) = 1)
    (budget : 2*(drag a b (center u) + drag a b (center v) -
      2*(base n a b + (b-3*a)/4)) ≤ a+5*b) : Good a b u v := by
  obtain ⟨bound,eq⟩ := contact ha hb touch z one budget
  have h : bridge u v = mark u (profile o) := (blend_mark touch).symm
  exact ⟨o,h,h.trans eq.symm,h.symm ▸ bound⟩

private theorem stepX (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (k m : ℕ) (hk : k < n) (hm : m ≤ k) (ok : m < k ∨ m = 0)
    (gap : k ≤ m+1) : Good a b (front n k m) (front n (k+1) m) := by
  refine good_of_touch ha (by linarith) (tx k m hk) (Or.inr rfl) (unitX k m hk) ?_
  rw [frontDrag hn hb k m (by omega) hm (by omega),
    frontDrag hn hb (k+1) m hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

private theorem stepY (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (k m : ℕ) (hk : k ≤ n) (hm : m < k) (ok : m+1 < k ∨ k=n)
    (gap : k ≤ m+2) : Good a b (front n k m) (front n k (m+1)) := by
  refine good_of_touch ha (by linarith) (ty k m (by omega)) (Or.inl rfl) (unitY k m (by omega)) ?_
  rw [frontDrag hn hb k m hk hm.le (by omega),
    frontDrag hn hb k (m+1) hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

theorem next_cell (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (t : ℕ) (ht : t < 2*n) : Good a b (cell n t) (cell n (t+1)) := by
  have fork : (k n (t+1) = k n t + 1 ∧ m n (t+1) = m n t) ∨
      (k n (t+1) = k n t ∧ m n (t+1) = m n t + 1) := by
    have q : t/2 ≤ (t+1)/2 ∧ (t+1)/2 ≤ t/2+1 := by omega
    have z : k n t ≤ t := by simp only [k,min_def]; split_ifs <;> omega
    have r : k n (t+1) = k n t ∨ k n (t+1) = k n t+1 := by
      by_cases e : t=0
      · subst t; simp [k,show 1 ≤ n by omega]
      rw [k,k,ite_eq_right e,ite_eq_right (Nat.succ_ne_zero t)]
      have l := min_le_min_left n (Nat.add_le_add_right q.1 1)
      have h := min_le_min (Nat.le_succ n) (Nat.add_le_add_right q.2 1)
      rw [Nat.succ_eq_add_one n,min_add_add_right] at h
      omega
    unfold m
    rcases r with e|e
    · right; exact ⟨e,by omega⟩
    · left; exact ⟨e,by omega⟩
  unfold cell
  rcases fork with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]
    apply stepX hn ha hb <;> simp only [m,k,min_def] at * <;> split_ifs at * <;> omega
  · rw [x,y]
    apply stepY hn ha hb <;> simp only [m,k,min_def] at * <;> split_ifs at * <;> omega

theorem safe_edge (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (t : ℕ) (ht : t ≤ 2*n) :
    ∀ w, Path.segment (vertex n t) (vertex n (t+1)) w ∈ safe n a b := by
  have prev : ∃ f, One f ∧ vertex n t = mark (cell n t) f ∧
      drag a b (vertex n t) ≤ base n a b := by
    cases t with
    | zero =>
      have s : cell n 0 = start n := by simp [cell,k,m,front,start]
      refine ⟨0,zero_profile n,?_,?_⟩
      · rw [mark_zero,s]; simp [vertex]
      · simpa [vertex,center] using (SlipLift.endpoints a b n).1.le
    | succ t =>
      obtain ⟨o,_,eq,d⟩ := next_cell hn ha hb t ht
      have e : vertex n (t+1) = bridge (cell n t) (cell n (t+1)) := by
        simp [vertex,not_lt.mpr ht]
      rw [e]
      exact ⟨_,one_profile o,eq,d⟩
  have next : ∃ f, One f ∧ vertex n (t+1) = mark (cell n t) f ∧
      drag a b (vertex n (t+1)) ≤ base n a b := by
    rcases ht.eq_or_lt with e|l
    · subst t
      have s : cell n (2*n) = finish n := by
        have x : k n (2*n) = n := by simp only [k,min_def]; split_ifs <;> omega
        have y : m n (2*n) = n := by unfold m; rw [x]; omega
        unfold cell; rw [x,y]; ext i <;> simp [front,finish]
      refine ⟨0,zero_profile n,?_,?_⟩
      · rw [mark_zero,s]; simp [vertex]
      · simpa [vertex,center] using (SlipLift.endpoints a b n).2.le
    · obtain ⟨o,eq,_,d⟩ := next_cell hn ha hb t l
      have e : vertex n (t+1) = bridge (cell n t) (cell n (t+1)) := by
        simp [vertex,show ¬ 2*n<t+1 by omega]
      rw [e]
      exact ⟨_,one_profile o,eq,d⟩
  obtain ⟨f,hf,ef,df⟩ := prev
  obtain ⟨g,hg,eg,dg⟩ := next
  rw [ef] at df ⊢
  rw [eg] at dg ⊢
  exact line_safe ha (by linarith) (binFront _ _ _) hf hg df dg

abbrev Phase (n : ℕ) := Fin (4*n+2)
def advance (n : ℕ) : Equiv.Perm (Phase n) := Equiv.addRight 1
def height (p : Phase n) := min p.val (4*n+2-p.val)
def view (p : Phase n) := vertex n (height p)

omit [NeZero n] in
theorem advance_val (p : Phase n) :
    (advance n p).val = if p.val+1 < 4*n+2 then p.val+1 else 0 := by
  change (p+1).val = _
  rw [Fin.val_add,Fin.val_one]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show p.val+1=4*n+2 by omega,Nat.mod_self]

omit [NeZero n] in
theorem neighbours (p : Phase n) :
    (height (advance n p) = height p + 1 ∧ height p ≤ 2*n) ∨
    (height p = height (advance n p) + 1 ∧ height (advance n p) ≤ 2*n) := by
  unfold height
  rw [advance_val]
  simp only [min_def]
  split_ifs <;> omega

theorem orbit_safe (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b) (p : Phase n) :
    ∀ w, Path.segment (view p) (view (advance n p)) w ∈ safe n a b := by
  unfold view
  rcases neighbours p with ⟨e,l⟩|⟨e,l⟩
  · rw [e]; exact safe_edge hn ha hb _ l
  · rw [e]
    intro w
    let z : Set.Icc (0:ℝ) 1 := ⟨1-w.val,sub_nonneg.mpr w.property.2,sub_le_self _ w.property.1⟩
    have bnd := safe_edge hn ha hb _ l z
    rw [Path.segment_apply,AffineMap.lineMap_apply_module] at bnd ⊢
    simpa only [z,sub_sub_cancel,add_comm] using bnd

omit [NeZero n] in
theorem visits (t : ℕ) (lt : t < 4*n+2) :
    (advance n)^[t] 0 = (⟨t,lt⟩ : Phase n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    apply Fin.ext
    rw [advance_val]
    exact ite_eq_left lt

omit [NeZero n] in
theorem traversal (n : ℕ) :
    view (0 : Phase n) = center (start n) ∧
    view ((advance n)^[2*n+1] 0) = center (finish n) ∧
    (advance n)^[4*n+2] 0 = 0 := by
  refine ⟨by simp [view,height,vertex],?_,?_⟩
  · rw [visits _ (by omega)]
    have h : height (⟨2*n+1,by omega⟩ : Phase n) = 2*n+1 := by
      simp only [height,min_def]; split <;> omega
    rw [view,h]; simp [vertex]
  · rw [Function.iterate_succ_apply',visits _ (by omega)]
    apply Fin.ext
    rw [advance_val]
    exact ite_eq_right (by simp)

theorem hidden_direction (hn : 2 ≤ n) :
    ∃ p q : Phase n, view p = view q ∧
      signal (view (advance n p)) ≠ signal (view (advance n q)) := by
  let p : Phase n := ⟨1,by omega⟩
  let q : Phase n := ⟨4*n+1,by omega⟩
  have h : height p = height q := by
    simp only [height,p,q,min_def]; split_ifs <;> omega
  have l : height (advance n p) = 2 := by
    simp only [height,advance_val,p,min_def]; split_ifs <;> omega
  have r : height (advance n q) = 0 := by
    simp only [height,advance_val,q,min_def]; split_ifs <;> omega
  refine ⟨p,q,by rw [view,view,h],?_⟩
  obtain ⟨o,eq,_,_⟩ := next_cell hn (a:=0) (b:=1) le_rfl (by norm_num) 1 (by omega)
  have h2 : vertex n 2 = mark (cell n 1) (profile o) := by
    simpa [vertex,show ¬ 2*n < 2 by omega] using eq
  have h0 : vertex n 0 = mark (start n) 0 := by rw [mark_zero]; simp [vertex]
  have bs : binary (start n) := by intro i; simp [start]
  rw [view,view,l,r,h2,h0,cell,read_mark (binFront _ _ _) _ (one_profile o).1,
    read_mark bs _ (zero_profile n).1]
  intro same
  have := congrFun same o
  norm_num [profile] at this

def outbound (p : Phase n) := decide (p.val ≤ 2*n+1)

omit [NeZero n] in
theorem phase_from_bit {p q : Phase n} (same : height p = height q)
    (bit : outbound p = outbound q) : p = q := by
  apply Fin.ext
  simp only [outbound,decide_eq_decide] at bit
  simp only [height,min_def] at same
  split_ifs at same <;> omega

theorem no_predictor (hn : 2 ≤ n) :
    ¬ ∃ predict : X n → Sites n → ℝ, ∀ p : Phase n,
      predict (view p) = signal (view (advance n p)) := by
  obtain ⟨p,q,same,diff⟩ := hidden_direction hn
  rintro ⟨predict,law⟩
  exact diff (by rw [← law,← law,same])

open Finset
def contrast (x : X n) := ∑ i, (x.1 i - x.2 i)

omit [NeZero n] in
theorem cell_sum (t : ℕ) (ht : t ≤ 2*n) :
    contrast (center (cell n t)) = (t:ℝ)-n := by
  have hk : k n t ≤ n := by unfold k; split <;> simp
  have hm : m n t ≤ n := by simp only [m,k,min_def]; split_ifs <;> omega
  have tot : k n t + m n t = t := by simp only [m,k,min_def]; split_ifs <;> omega
  have e (i : Fin n) : (center (cell n t)).1 i - (center (cell n t)).2 i =
      (if i.val < k n t then (1:ℝ) else 0) + (if i.val < m n t then 1 else 0) - 1 := by
    simp only [cell,center,SlipLift.lift,SlipLift.shift,front]
    split_ifs <;> norm_num
  unfold contrast
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,front_count _ hk,front_count _ hm,← Nat.cast_add,tot]
  simp

omit [NeZero n] in
theorem interior (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2*n) :
    contrast (vertex n t) = (1-2*δ n)*((t:ℝ)-n-1/2) := by
  rw [vertex,ite_eq_right (by omega : t≠0),ite_eq_right (not_lt.mpr hi)]
  have e (u v : State n) : contrast (bridge u v) =
      ((1-2*δ n)/2)*(contrast (center u)+contrast (center v)) := by
    unfold contrast
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [bridge,mid,grey]; ring
  rw [e,cell_sum _ (by omega),cell_sum t hi,Nat.cast_sub lo,Nat.cast_one]
  ring

theorem increasing {i j : ℕ} (lt : i < j) (hi : j ≤ 2*n+1) :
    contrast (vertex n i) < contrast (vertex n j) := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have dp : 0 < 1-2*δ n := by
    unfold δ; field_simp; linarith
  have ds : 1-2*δ n ≤ 1 := by unfold δ; exact sub_le_self _ (by positivity)
  have low : contrast (vertex n 0) = -(n:ℝ) := by
    simp [contrast,vertex,center,SlipLift.lift,SlipLift.shift,start]
  have high : contrast (vertex n (2*n+1)) = (n:ℝ) := by
    simp [contrast,vertex,center,SlipLift.lift,SlipLift.shift,finish]
  have le := mul_le_mul_of_nonneg_right ds (by linarith : (0:ℝ) ≤ n)
  by_cases x : i=0
  · subst i; rw [low]
    by_cases y : j=2*n+1
    · rw [y,high]; linarith
    rw [interior j lt (by omega)]
    have z : (1:ℝ) ≤ j := by exact_mod_cast lt
    linarith [mul_pos dp (by linarith : 0 < (j:ℝ)-1/2)]
  rw [interior i (by omega) (by omega)]
  by_cases y : j=2*n+1
  · rw [y,high]
    have z : (i:ℝ) ≤ 2*n := by exact_mod_cast (show i ≤ 2*n by omega)
    linarith [mul_pos dp (by linarith : 0 < 2*(n:ℝ)-(i:ℝ)+1/2)]
  rw [interior j (by omega) (by omega)]
  exact mul_lt_mul_of_pos_left (by linarith [show (i:ℝ) < j by exact_mod_cast lt]) dp

theorem sufficient : Function.Injective (fun p : Phase n => (contrast (view p),outbound p)) := by
  intro p q e
  obtain ⟨v,b⟩ := Prod.mk.inj e
  apply phase_from_bit _ b
  rcases lt_trichotomy (height p) (height q) with l|l|l
  · exact False.elim ((increasing l (by unfold height; omega)).ne v)
  · exact l
  · exact False.elim ((increasing l (by unfold height; omega)).ne v.symm)
end
end DeepThought.SlipRotor
