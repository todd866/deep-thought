import PulseRelay

/-! A mark is a prepared near-lane packet that changes a signed operation.
The source trajectory and the local update are held fixed. -/
namespace DeepThought.PulseMarks
open ExchangePulse PulseWake PulseEcho PulseEnds PulseRelay
open PulseRelay (count)
open PulseDirection (invert)
open scoped Classical
noncomputable section

variable {V E W : Type} {inc : V → E → Prop} {d : E → ℕ} {D L : ℕ}

def score : Packet → ℤ
  | (some u,some v) => compareEnds u v
  | _ => 0

-- Preparing the complement of the arriving symbol reverses its comparison.
-- There is no assertion that every packet carries a nonzero score.
def mark (on : Bool) (u : Symbol) : Packet :=
  if on then (some (invert u.1,invert u.2),none) else empty

theorem changed (on : Bool) (a : Symbol × Symbol) :
    score (load a (mark on a.1)) =
      if on then -compareEnds a.1 a.2 else compareEnds a.1 a.2 := by
  revert on a
  decide

theorem quiet (on : Bool) (u : Symbol) : score (mark on u) = 0 := by
  cases on <;> rfl

variable (i j : E) (p : Pair inc) (k : Fin (L+1)) (m : ℕ → Bool)

def prepare (i : E) (p : Pair inc) (L : ℕ) (m : ℕ → Bool) : Bank L := fun a =>
  mark (m (L-a.val)) (probe i ((dynamics inc)^[L-a.val] p))

theorem blank : prepare i p L (fun _ => false) = clean L := rfl

theorem one_slot (a : Fin (L+1)) :
    prepare i p L (fun t => decide (t = 0)) a =
      if a.val = L then mark true (probe i p) else empty := by
  by_cases e : a.val = L
  · simp [prepare,e]
  · have ne : L-a.val ≠ 0 := by omega
    simp [prepare,e,ne,mark]

def effect (t : ℕ) :=
  let s := sample i j ((dynamics inc)^[t] p)
  if m t then -s else s

theorem delivered (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[t+(k.val+1)] (p,prepare i p L m)) = effect i j p m t := by
  change score (((relay i j inc L)^[t+(k.val+1)] (p,prepare i p L m)).2 k) = _
  rw [first_pass i j _ t k.val ht (by omega)]
  dsimp only [prepare]
  rw [show L-(L-t) = t by omega]
  exact changed (m t) (ends i j ((dynamics inc)^[t] p))

theorem silent_return (periodic : (dynamics inc)^[L+1] p = p) (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[(t+(k.val+1))+(L+1)] (p,prepare i p L m)) = 0 := by
  rw [Function.iterate_add_apply]
  change score _ = _
  rw [first_pass i j _ t k.val ht (by omega),source,lap]
  dsimp only
  rw [periodic,show L-(L-t) = t by omega,load_twice]
  exact quiet _ _

theorem marked_count (periodic : (dynamics inc)^[L+1] p = p) :
    count (relay i j inc L) (readAt k) (p,prepare i p L m) ((L+1)+(L+1)) =
      ∑ t ∈ Finset.range (L+1), effect i j p m t := by
  have e := PulseRelay.reset i j (p,prepare i p L m) periodic
  rw [← count_shift _ _ _ _ e (k.val+1),count_add]
  have zero : count (relay i j inc L) (readAt k)
      ((relay i j inc L)^[L+1] ((relay i j inc L)^[k.val+1] (p,prepare i p L m))) (L+1) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show t+(L+1)+(k.val+1) = t+(k.val+1)+(L+1) by omega]
    exact silent_return i j p k m periodic t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  rw [zero,add_zero]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Function.iterate_add_apply]
  exact delivered i j p k m t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

theorem replay (P : Equiv.Perm W) (periodic : (dynamics inc)^[L+1] p = p) (n : ℕ) (w : W) :
    (motor P (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n] ((p,prepare i p L m),w) =
      ((p,prepare i p L m),(P ^ ((∑ t ∈ Finset.range (L+1), effect i j p m t) * (n : ℤ))) w) := by
  rw [run_laps P _ _ _ w _ n (PulseRelay.reset i j (p,prepare i p L m) periodic),
    marked_count i j p k m periodic]

theorem first_mark (N : ℕ) (pos : 0 < N) :
    (∑ t ∈ Finset.range N, effect i j p (fun t => decide (t = 0)) t) =
       count (dynamics inc) (sample i j) p N - 2 * sample i j p := by
  have eq (t : ℕ) : effect i j p (fun r => decide (r = 0)) t =
      sample i j ((dynamics inc)^[t] p) - (if t = 0 then 2 * sample i j p else 0) := by
    by_cases e : t = 0
    · simp [effect,e]; ring
    · simp [effect,e]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib]
  simp [PulseRelay.count,pos]

theorem all_marks (N : ℕ) :
    (∑ t ∈ Finset.range N, effect i j p (fun _ => true) t) =
      -count (dynamics inc) (sample i j) p N := by
  simp [effect,PulseRelay.count,Finset.sum_neg_distrib]

variable (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0)
  (hj : d j = D) (sized : L+1 = 4*travel D)

include h hd hi hj sized in
theorem one_mark_program (P : Equiv.Perm W) (n : ℕ) (w : W) :
    let x := scene inc d b 0
    let wire := prepare i x L (fun t => decide (t = 0))
    (motor P (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n] ((x,wire),w) =
      ((x,wire),(P ^ ((2*gain D-2) * polarity (b i) (b j) * (n : ℤ))) w) := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  have a := sample_count i j b h hd hi hj
  rw [← sized] at a
  dsimp only
  rw [replay i j _ k _ P e,first_mark _ _ _ _ (by omega),a,
      at_start b i j hd hi hj inc,← sub_mul]

include h hd hi hj sized in
theorem reverse_program (P : Equiv.Perm W) (n : ℕ) (w : W) :
    let x := scene inc d b 0
    let wire := prepare i x L (fun _ => true)
    (motor P (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n] ((x,wire),w) =
      ((x,wire),(P ^ (-(2*gain D * polarity (b i) (b j)) * (n : ℤ))) w) := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  have a := sample_count i j b h hd hi hj
  rw [← sized] at a
  dsimp only
  rw [replay i j _ k _ P e,all_marks,a]

end
end DeepThought.PulseMarks
