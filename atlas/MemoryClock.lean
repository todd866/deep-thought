import FiniteObserver
namespace DeepThought.MemoryClock
open FiniteObserver
variable {S Y : Type} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [TopologicalSpace Y] [DiscreteTopology Y]

/-- State chooses both the update and the observation of the whole clock. -/
def produces (S : Type) [TopologicalSpace S] (y : ℕ → Y) :=
  ∃ (R : S → Clock → S × Y) (s : ℕ → S),
    (∀ a, Continuous (R a)) ∧ ∀ t, R (s t) (tick t) = (s (t+1), y t)

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem repeatBlock (s : ℕ → S) (d : ℕ) :
    ∃ a b : ℕ, 0 < b ∧ a + b ≤ Fintype.card S ∧ s (a*d) = s ((a+b)*d) := by
  let q := Fintype.card S
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (q+1) => s (i.val*d)) (by simp [q])
  change s (i.val*d) = s (j.val*d) at e
  change ∃ a b : ℕ, 0 < b ∧ a+b ≤ q ∧ s (a*d) = s ((a+b)*d)
  rcases lt_or_gt_of_ne ne with l|l
  · refine ⟨i.val,j.val-i.val,by omega,by omega,?_⟩
    rwa [Nat.add_sub_of_le l.le]
  refine ⟨j.val,i.val-j.val,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le l.le]
  exact e.symm

theorem eventual (y : ℕ → Y) (run : produces S y) :
    ∃ i a b : ℕ, 0 < b ∧ a+b ≤ Fintype.card S ∧
      ∀ t, y (a*2^i+t+b*2^i) = y (a*2^i+t) := by
  obtain ⟨R,s,c,e⟩ := run
  let _ : Nonempty (S → S × Y) := ⟨fun _ => (s 0,y 0)⟩
  let all (x : Clock) (a : S) := R a x
  obtain ⟨i,p⟩ := periodic all (continuous_pi c)
  obtain ⟨a,b,l,h,r⟩ := repeatBlock s (2^i)
  rw [add_mul] at r
  have block := p.nat_mul b
  rw [Nat.cast_id] at block
  have step (t : ℕ) (eq : s (t+b*2^i) = s t) :
      (s (t+b*2^i+1),y (t+b*2^i)) = (s (t+1),y t) := by
    rw [← e,← e t,eq]
    exact congrFun (block t) (s t)
  have same (t : ℕ) : s (a*2^i+t+b*2^i) = s (a*2^i+t) := by
    induction t with
    | zero => simpa using r.symm
    | succ t ih =>
      rw [← Nat.add_assoc, Nat.add_right_comm (a*2^i+t) 1]
      exact congrArg Prod.fst (step _ ih)
  exact ⟨i,a,b,l,h,fun t => congrArg Prod.snd (step _ (same t))⟩

theorem oddBound (y : ℕ → Y) (run : produces S y) (m : ℕ) (odd : Odd m)
    (dist : ∀ x z, y x = y z → x % m = z % m) : m ≤ Fintype.card S := by
  obtain ⟨i,a,b,p,q,w⟩ := eventual y run
  have r := dist _ _ (w 0)
  have h : b*2^i ≡ 0 [MOD m] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (a*2^i+0))
    rw [Nat.add_zero (a*2^i+0)]
    exact r
  have cop := (Nat.coprime_two_right.mpr odd).pow_right i
  have l := Nat.le_of_dvd p (cop.dvd_of_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp h))
  omega

theorem periodicBound (y : ℕ → Y) (run : produces S y) (m d : ℕ) (odd : Odd m)
    (p : Function.Periodic y (m*2^d)) (minimal : ∀ k, Function.Periodic y k → m ∣ k) :
    m ≤ Fintype.card S := by
  obtain ⟨i,a,b,l,q,w⟩ := eventual y run
  have pos : 0 < m*2^d := Nat.mul_pos (Odd.pos odd) (by positivity)
  let z := a*2^i
  have later : z ≤ z*(m*2^d) := Nat.le_mul_of_pos_right z pos
  have loop := p.nat_mul z
  rw [Nat.cast_id] at loop
  have period : Function.Periodic y (b*2^i) := by
    intro t
    have e := w (t+z*(m*2^d)-z)
    change y (z+_+_) = y (z+_) at e
    rw [Nat.add_sub_of_le (by omega : z ≤ t+z*(m*2^d)), Nat.add_right_comm t,
      loop,loop] at e
    exact e
  have cop := (Nat.coprime_two_right.mpr odd).pow_right i
  have a1 := Nat.le_of_dvd l (cop.dvd_of_dvd_mul_right (minimal _ period))
  omega

omit [DiscreteTopology Y] in
theorem construct (y : ℕ → Y) (m d : ℕ) (odd : Odd m)
    (p : Function.Periodic y (m*2^d)) : produces (Fin m) y := by
  have pos := Odd.pos odd
  let _ : Nonempty Y := ⟨y 0⟩
  let s (t : ℕ) : Fin m := ⟨t % m,Nat.mod_lt _ pos⟩
  let read (t : ℕ) := (s t,PeriodLimit.clock d t)
  have mod (t : ℕ) : y (t % (m*2^d)) = y t := by
    have q := p.nat_mul (t / (m*2^d)) (t % (m*2^d))
    rw [Nat.cast_id,mul_comm (t / (m*2^d)) (m*2^d),Nat.mod_add_div] at q
    exact q.symm
  have f : Function.FactorsThrough y read := by
    intro x z h
    have a : x ≡ z [MOD m] := congrArg (fun v : Fin m × Fin (2^d) => v.1.val) h
    have b : x ≡ z [MOD 2^d] := congrArg (fun v : Fin m × Fin (2^d) => v.2.val) h
    have e := (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_two_right.mpr odd).pow_right d)).mp ⟨a,b⟩
    exact (mod x).symm.trans ((congrArg y e).trans (mod z))
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff y).mp f
  refine ⟨fun a x => (s (a.val+1),g (a,x.val d)),s,?_,?_⟩
  · intro a
    exact (show Continuous (fun j : Fin (2^d) => (s (a.val+1),g (a,j))) from
      continuous_of_discreteTopology).comp ((continuous_apply d).comp continuous_subtype_val)
  intro t
  apply Prod.ext
  · exact Fin.ext (Nat.mod_add_mod t m 1)
  exact (congrFun hg t).symm

theorem exactMemory (y : ℕ → Y) (m d : ℕ) (odd : Odd m)
    (p : Function.Periodic y (m*2^d))
    (least : ∀ k, 0 < k → Function.Periodic y k → m*2^d ≤ k) :
    produces (Fin m) y ∧ (produces S y → m ≤ Fintype.card S) := by
  refine ⟨construct y m d odd p,fun run => periodicBound y run m d odd p ?_⟩
  intro k loop
  let N := m*2^d
  have pos : 0 < N := Nat.mul_pos (Odd.pos odd) (by positivity)
  have rem : Function.Periodic y (k % N) := by
    intro t
    have q := p.nat_mul (k / N) (t + k % N)
    change y (t + k % N + ↑(k / N) * N) = y (t + k % N) at q
    rw [mul_comm (k / N) N, Nat.add_assoc,Nat.mod_add_div] at q
    exact q.symm.trans (loop t)
  have zero : k % N = 0 := by
    by_contra ne
    exact (Nat.mod_lt k pos).not_ge (least _ (Nat.pos_of_ne_zero ne) rem)
  exact dvd_trans (dvd_mul_right m (2^d)) (Nat.dvd_of_mod_eq_zero zero)

end DeepThought.MemoryClock
