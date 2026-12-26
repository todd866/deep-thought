import AffineDepth
namespace DeepThought.SilentCounter
open HiddenOrder AffineDepth
noncomputable section
variable {N : ℕ} (r : ZMod N)

theorem shifts (m : ℕ) (x : ZMod N) :
    act r (List.replicate m false) x = x + m := by
  induction m with
  | zero => simp [act]
  | succ m ih => simp [List.replicate_succ,act,ih,add_assoc]

structure Clock (d : ℕ) (z : ZMod N) where
  code : Bool → List Bool
  equal : ∀ i j, same d (code i) (code j)
  move : ∀ i x, act r (code i) x = x + if i then z else 0

theorem exists_clock [NeZero N] (q : ℕ) (per : r^(q+1) = 1) (d : ℕ) :
    Nonempty (Clock r d ((r-1)^d)) := by
  obtain ⟨u,v,a,b,h,hu,hv,e⟩ := witness r q per d
  let t := List.replicate (-b).val false
  have undo (x : ZMod N) : act r t x = x + -b := by
    unfold t
    rw [shifts,ZMod.natCast_zmod_val]
  have f := HiddenOrder.append h (show same d t t from fun _ _ => rfl)
  refine ⟨⟨fun i => if i then u ++ t else v ++ t,?_,?_⟩⟩
  · intro i j
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact fun p hp => (f p hp).symm
    · exact f
    · exact fun _ _ => rfl
  · intro i x
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,join,hu,hv,undo,← e] <;> ring

theorem maximal {d : ℕ} {u v : List Bool} (h : same (d+1) u v)
    (pause : ∀ x, act r v x = x) :
    ∃ z : ZMod N, (∀ x, act r u x = x+z) ∧ addOrderOf z ∣ addOrderOf ((r-1)^(d+1)) := by
  refine ⟨act r u 0,?_,?_⟩
  · intro x
    have e := linear r v x
    rw [pause,pause,zero_add] at e
    rw [linear r u,h [true] (by simp),← e,add_comm]
  · have a := controls r h 0
    rw [pause,sub_zero] at a
    obtain ⟨c,hc⟩ := a
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,hc,nsmul_eq_mul,← mul_assoc,
        ← nsmul_eq_mul,addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl (addOrderOf ((r-1)^(d+1)))),zero_mul]

theorem period [NeZero N] (a d : ℕ) :
    addOrderOf ((((a : ZMod N)+1)-1)^d) = N / N.gcd (a^d) := by
  rw [add_sub_cancel_right,← Nat.cast_pow,ZMod.addOrderOf_coe _ (NeZero.ne N)]

variable {r} {d : ℕ} {z : ZMod N} (C : Clock r d z)

theorem silent (u v : List Bool) (len : u.length = v.length) :
    same d (u.flatMap C.code) (v.flatMap C.code) :=
  frames C.code C.equal u v len

theorem display (u : List Bool) (x : ZMod N) :
    act r (u.flatMap C.code) x = x + u.count true • z := by
  induction u with
  | nil => simp [act]
  | cons a u ih =>
    rw [List.flatMap_cons,join,C.move,ih]
    cases a <;> simp [add_smul,add_assoc]

theorem coincide (u v : List Bool) (x : ZMod N) :
    act r (u.flatMap C.code) x = act r (v.flatMap C.code) x ↔
      u.count true ≡ v.count true [MOD addOrderOf z] := by
  rw [display,display,add_right_inj,nsmul_eq_nsmul_iff_modEq]

def indist (u v : List Bool) : Prop :=
  ∀ j : ℕ, same d ((u.take j).flatMap C.code) ((v.take j).flatMap C.code)

theorem trace (u v : List Bool) (h : u.length = v.length) : indist C u v := by
  intro j
  apply silent
  simp [h]

theorem cost {M R : Type} (m : ℕ) (start : ZMod N)
    (record : List Bool → R)
    (blind : ∀ u v, u.length = v.length → indist C u v → record u = record v)
    (store : List Bool → M) (read : R → M → ZMod N)
    (correct : ∀ w : List Bool, w.length = m →
      read (record w) (store w) = act r (w.flatMap C.code) start) :
    Nonempty (Fin (min (m+1) (addOrderOf z)) ↪ M) := by
  let word (i : Fin (min (m+1) (addOrderOf z))) :=
    List.replicate i.val true ++ List.replicate (m-i.val) false
  have len (i) : (word i).length = m := by
    have h := i.isLt
    simp only [word,List.length_append,List.length_replicate]
    omega
  have hits (i) : (word i).count true = i.val := by
    have none (n : ℕ) : (List.replicate n false).count true = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,ih]
    simp [word,none]
  refine ⟨⟨fun i => store (word i),?_⟩⟩
  intro i j eq
  have h := (len i).trans (len j).symm
  have e := correct (word i) (len i)
  change store (word i) = store (word j) at eq
  rw [blind _ _ h (trace C _ _ h),eq,correct _ (len j)] at e
  have z' := (coincide C _ _ start).mp e.symm
  rw [hits,hits] at z'
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold Nat.ModEq at z'
  rwa [Nat.mod_eq_of_lt (show i.val < addOrderOf z by omega),
    Nat.mod_eq_of_lt (show j.val < addOrderOf z by omega)] at z'

theorem enough [NeZero N] (m : ℕ) (start : ZMod N) :
    ∃ store : {w : List Bool // w.length = m} → Fin (min (m+1) (addOrderOf z)),
      ∀ w, act r (w.val.flatMap C.code) start = start + (store w).val • z := by
  let p := addOrderOf z
  have hp : 0 < p := addOrderOf_pos z
  have fits (w : {w : List Bool // w.length = m}) :
      w.val.count true % p < min (m+1) (addOrderOf z) := by
    apply lt_min
    · have h : w.val.count true ≤ m := le_trans List.count_le_length w.property.le
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_succ_of_le h)
    · exact Nat.mod_lt _ hp
  refine ⟨fun w => ⟨_,fits w⟩,?_⟩
  intro w
  rw [display,add_right_inj,nsmul_eq_nsmul_iff_modEq]
  change w.val.count true % p = (w.val.count true % p) % p
  simp

end
end DeepThought.SilentCounter
