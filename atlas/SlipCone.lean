import SlipRelays
namespace DeepThought.SlipCone
open SlipRotor SlipCoupled SlipCascade SlipRelays
open SlipParity (Chain)
open scoped Classical
noncomputable section
variable {N m : ℕ}

def active (p : Fin N → ℕ) (i : Fin N) := i.val%2 = p i%2

theorem trace_back (p q : Fin N → ℕ) (x y : Chain N) (i : Fin N)
    (eq : p i = q i) (out : patch p x i = patch q y i) (diff : x i ≠ y i) :
    active p i ∧ ∃ j : Fin N, j.val+1 = i.val ∧ x j ≠ y j := by
  change x i + kick (wave N (p i) true) x i = y i + kick (wave N (q i) true) y i at out
  constructor
  · by_contra h
    unfold active at h
    simp only [← eq,kick,wave,h,decide_false,Bool.false_eq_true,ite_false,add_zero] at out
    exact diff out
  · by_contra! h
    rw [dependency p q x y i eq h,add_left_inj] at out
    exact diff out

theorem pair (a b d : Fin (3*m+2))
    (ab : a.val+1 = b.val) (bd : b.val+1 = d.val) :
    (∀ c : Timers m, phase c a = phase c b) ∨ (∀ c : Timers m, phase c b = phase c d) := by
  by_cases h : b.val < 2
  · left; intro c; simp [phase,h,show a.val < 2 by omega]
  by_cases g : a.val < 2 ∨ (a.val-2)/3 ≠ (b.val-2)/3
  · right; intro c
    simp only [phase,dite_eq_right h,dite_eq_right (show ¬d.val < 2 by omega)]
    have e : (⟨(b.val-2)/3,by omega⟩ : Fin m) = ⟨(d.val-2)/3,by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
  · left; intro c
    simp only [phase,dite_eq_right h,dite_eq_right (show ¬a.val < 2 by omega)]
    have e : (⟨(a.val-2)/3,by omega⟩ : Fin m) = ⟨(b.val-2)/3,by omega⟩ := Fin.ext (by simp; omega)
    rw [e]

def close (r i j : ℕ) := i ≤ j+r ∧ j ≤ i+r

theorem inverse_two (i : Fin (3*m+2)) (x y : Chain (3*m+2)) (c d : Timers m)
    (out : ∀ j : Fin (3*m+2), close 2 i.val j.val →
      patch (phase c) x j = patch (phase d) y j)
    (boundary : close 2 i.val 0 → (tick m c).1 = (tick m d).1)
    (bits : ∀ j : Fin m, close 2 i.val (3*j.val+3) → (tick m c).2 j = (tick m d).2 j) :
    x i = y i := by
  have eq (j : Fin (3*m+2)) (h : near i.val j.val) : phase c j = phase d j := by
    unfold near at h
    unfold phase
    split
    · have e := boundary (by unfold close; omega)
      change c.1 + 1 = d.1 + 1 at e
      rw [add_left_inj] at e
      rw [e]
    · rename_i h2
      let l : Fin m := ⟨(j.val-2)/3,by omega⟩
      have e := bits l (by unfold close; dsimp [l]; omega)
      change c.2 l + 1 = d.2 l + 1 at e
      rw [add_left_inj] at e
      exact congrArg Fin.val e
  by_contra h
  obtain ⟨hi,j,ji,hj⟩ := trace_back _ _ _ _ i (eq i (by unfold near; omega))
    (out i (by unfold close; omega)) h
  obtain ⟨aj,k,kj,hk⟩ := trace_back _ _ _ _ j (eq j (by unfold near; omega))
    (out j (by unfold close; omega)) hj
  rcases pair k j i kj ji with q|q
  · have same : phase c k = phase d k := by
      rw [q c,q d,eq j (by unfold near; omega)]
    have ak := (trace_back _ _ _ _ k same (out k (by unfold close; omega)) hk).1
    have := q c
    unfold active at ak aj
    omega
  · have := q c
    unfold active at aj hi
    omega
def X : Chain 5 := fun _ => 2
def Y : Chain 5 := ![0,8,8,2,2]
def mismatch : Timers 1 := (1,fun _ => 0)

theorem collision (F : Chain 5 → Timers 1 → Chain 5)
    (radius : ∀ (i : Fin 5) x (c d : Timers 1), (near i.val 0 → c.1 = d.1) →
      (near i.val 3 → c.2 = d.2) → F x c i = F x d i)
    (sync : ∀ x t, t < 2 → F x (synced 1 t) = step (wave 5 t true) x) :
    X 2 ≠ Y 2 ∧ ∀ i : Fin 5, near 2 i.val → F X mismatch i = F Y mismatch i := by
  refine ⟨by decide,?_⟩
  intro i hi
  have cases : i = 1 ∨ i = 2 ∨ i = 3 := by unfold near at hi; omega
  rcases cases with rfl|rfl|rfl
  · have e (x) := radius 1 x mismatch (synced 1 1) (fun _ => rfl) (by simp [near])
    rw [e,e,sync _ _ (by decide),sync _ _ (by decide)]
    norm_num [step,kick,wave,drivers,obs,X,Y,neutral,height,SlipRotor.Phase] <;> decide +kernel
  · have e (x) := radius 2 x mismatch (synced 1 0) (by simp [near]) (fun _ => rfl)
    rw [e,e,sync _ _ (by decide),sync _ _ (by decide)]
    norm_num [step,kick,wave,drivers,obs,X,Y,neutral,height,SlipRotor.Phase] <;> decide +kernel
  · have e (x) := radius 3 x mismatch (synced 1 0) (by simp [near]) (fun _ => rfl)
    rw [e,e,sync _ _ (by decide),sync _ _ (by decide)]
    decide +kernel

theorem sharp : X 2 ≠ Y 2 ∧ ∀ i : Fin 5, near 2 i.val →
    (machine 1 (X,mismatch)).1 i = (machine 1 (Y,mismatch)).1 i := by
  apply collision (fun x c => (machine 1 (x,c)).1)
  · intro i x c d h g
    apply radius_one i x x c d (fun _ _ => rfl) h
    intro j hj
    have e : j.val = 0 := by omega
    rw [e] at hj
    rw [g hj]
  · intro x t ht
    rw [match_step t (by omega)]
theorem aligned (m t : ℕ) (ht : t < 6*m+4) (i : Fin (3*m+2)) :
    phase (synced m t) i % 2 = t%2 := by
  unfold phase
  split
  · simp [synced,Fin.ofNat,Nat.mod_eq_of_lt ht]
  · simp [synced,Fin.ofNat]

theorem synced_one (i : Fin (3*m+2)) (x y : Chain (3*m+2))
    (s t : ℕ) (hs : s < 6*m+4) (ht : t < 6*m+4)
    (out : ∀ j : Fin (3*m+2), near i.val j.val →
      patch (phase (synced m s)) x j = patch (phase (synced m t)) y j)
    (boundary : near i.val 0 → (tick m (synced m s)).1 = (tick m (synced m t)).1)
    (bits : ∀ j : Fin m, near i.val (3*j.val+3) →
      (tick m (synced m s)).2 j = (tick m (synced m t)).2 j) :
    x i = y i := by
  have eq : phase (synced m s) i = phase (synced m t) i := by
    unfold phase
    split
    · have e := boundary (by unfold near; omega)
      change (synced m s).1 + 1 = (synced m t).1 + 1 at e
      rw [add_left_inj] at e
      rw [e]
    · rename_i h
      let l : Fin m := ⟨(i.val-2)/3,by omega⟩
      have e := bits l (by unfold near; dsimp [l]; omega)
      change (synced m s).2 l + 1 = (synced m t).2 l + 1 at e
      rw [add_left_inj] at e
      exact congrArg Fin.val e
  by_contra h
  obtain ⟨hi,j,ji,hj⟩ := trace_back _ _ _ _ i eq (out i (by unfold near; omega)) h
  unfold active at hi
  have a := aligned m s hs i
  have b := aligned m t ht i
  have u : j.val%2 ≠ phase (synced m s) j % 2 := by rw [aligned m s hs]; omega
  have v : j.val%2 ≠ phase (synced m t) j % 2 := by rw [aligned m t ht]; omega
  have e := out j (by unfold near; omega)
  change x j + kick (wave _ (phase (synced m s) j) true) x j =
    y j + kick (wave _ (phase (synced m t) j) true) y j at e
  simp only [kick,wave,u,v,decide_false,Bool.false_eq_true,ite_false,add_zero] at e
  exact hj e
end
end DeepThought.SlipCone
