import DyadicReplay
namespace DeepThought.TolerantReplay
open DyadicReplay Finset
noncomputable section

theorem constant_run (k n : ℕ) (a : 2^k < n) (b : n ≤ 2^k*2) :
    (trace n).1 = (trace (2^k*2)).1 := by
  induction b using Nat.decreasingInduction with
  | self => rfl
  | of_succ n hn ih =>
    have d := extract n
    rw [gap k n a hn] at d
    have eq : (trace n).1 = (trace (n+1)).1 := by
      unfold diff at d
      simpa using d
    exact eq.trans (ih (by omega))

theorem opposite (k i j : ℕ) (a : 2^k < i) (b : i ≤ 2^k*2)
    (c : 2^k*2 < j) (d : j ≤ 2^k*4) : (trace i).1 ≠ (trace j).1 := by
  have e := constant_run (k+1) j (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  have f := changes (k+1)
  rw [pow_succ] at f e
  rw [constant_run k i a b,e]
  exact f

variable {Y : Type} (G : Y → Y) (y : Y)

theorem propagate {i d : ℕ} (h : G^[i] y = G^[i+d] y) (t : ℕ) (ht : i ≤ t) :
    G^[t] y = G^[t+d] y := by
  have e := congrArg (G^[t-i]) h
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
    ← add_assoc,Nat.sub_add_cancel ht] at e
  exact e

theorem stretch {i d : ℕ} (h : G^[i] y = G^[i+d] y) (hd : 0 < d)
    (a : ℕ) : ∃ D, a ≤ D ∧ D < a+d ∧ G^[i] y = G^[i+D] y := by
  induction a with
  | zero => exact ⟨0,by omega,by omega,rfl⟩
  | succ a ih =>
    obtain ⟨D,l,r,e⟩ := ih
    by_cases b : a+1 ≤ D
    · exact ⟨D,b,by omega,e⟩
    · refine ⟨D+d,by omega,by omega,?_⟩
      rw [← add_assoc]
      exact e.trans (propagate G y h (i+D) (by omega))

variable [Fintype Y]

theorem align (a : ℕ) (small : Fintype.card Y ≤ 2*a) :
    ∃ D, a ≤ D ∧ D ≤ 2*a ∧
      ∀ t ≥ Fintype.card Y, G^[t] y = G^[t+D] y := by
  have hit : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card Y ∧ G^[i] y = G^[j] y := by
    by_contra! h
    have b := distinct_cost G y (Fintype.card Y + 1) (fun i j l r => h i j l (by omega))
    omega
  obtain ⟨i,j,l,b,e⟩ := hit
  have eq : G^[i] y = G^[i+(j-i)] y := by rwa [Nat.add_sub_of_le l.le]
  by_cases big : a ≤ j-i
  · exact ⟨j-i,big,by omega,fun t ht => propagate G y eq t (by omega)⟩
  · obtain ⟨D,x,r,h⟩ := stretch G y eq (by omega) a
    exact ⟨D,x,by omega,fun t ht => propagate G y h t (by omega)⟩

def errors (u v : ℕ → Output) (N : ℕ) :=
  (range N).filter fun t => u t ≠ v t

variable (out : Y → Output)

theorem increment (k : ℕ) :
    (errors trace (fun t => out (G^[t] y)) (2^k+1)).card +
    min (2^k) (2^k*2+1-Fintype.card Y) ≤
      (errors trace (fun t => out (G^[t] y)) (2^k*4+1)).card := by
  let a := 2^k
  let M := Fintype.card Y
  let w := min a (a*2+1-M)
  let past := errors trace (fun t => out (G^[t] y)) (a+1)
  let full := errors trace (fun t => out (G^[t] y)) (a*4+1)
  let E := full \ past
  have sub : past ⊆ full := by
    intro t ht
    obtain ⟨u,v⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp u) (by omega)),v⟩
  suffices w ≤ E.card by
    change past.card + w ≤ full.card
    unfold E at this
    rw [card_sdiff_of_subset sub] at this
    have := card_le_card sub
    omega
  have wa : w ≤ a := min_le_left _ _
  have wm : w ≤ a*2+1-M := min_le_right _ _
  by_cases small : M ≤ 2*a
  · obtain ⟨D,l,b,h⟩ := align G y a small
    let s (i : Fin w) := a*2+1-w+i.val
    have bounds (i : Fin w) : a < s i ∧ s i ≤ a*2 ∧ M ≤ s i := by
      unfold s; omega
    let pick (i : Fin w) := if s i ∈ E then s i else s i + D
    have bad (i : Fin w) : pick i ∈ E := by
      obtain ⟨u,v,p⟩ := bounds i
      unfold pick
      split
      · assumption
      · rename_i miss
        have same : trace (s i) = out (G^[s i] y) := by
          by_contra ne
          apply miss
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩,
            fun a => by have := mem_range.mp (mem_filter.mp a).1; omega⟩
        apply mem_sdiff.mpr
        refine ⟨?_,fun a => by have := mem_range.mp (mem_filter.mp a).1; omega⟩
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),?_⟩
        intro eq
        have diff := opposite k (s i) (s i+D) u v
          (show a*2 < s i+D by omega) (show s i+D ≤ a*4 by omega)
        rw [same,h _ p,eq] at diff
        exact diff rfl
    let enc (i : Fin w) : ↥E := ⟨pick i,bad i⟩
    have inj : Function.Injective enc := by
      intro i j e
      have z : pick i = pick j := congrArg Subtype.val e
      apply Fin.ext
      unfold pick s at z
      split at z <;> split at z <;> omega
    simpa using Fintype.card_le_of_injective enc inj
  · omega

theorem lower (k : ℕ) :
    min (2^k) (2^k*2+1-Fintype.card Y) ≤
      (errors trace (fun t => out (G^[t] y)) (2^k*4+1)).card :=
  (Nat.le_add_left _ _).trans (increment G y out k)

theorem accumulated (k : ℕ) :
    2^k*4 ≤ 3*(errors trace (fun t => out (G^[t] y)) (2^k*4+1)).card +
      2*Fintype.card Y := by
  have pos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have r := increment G y out k
    match k with
    | 0 => norm_num at r ⊢; omega
    | 1 => norm_num at r ⊢; omega
    | k+2 =>
      have q := ih k (by omega)
      rw [show 2^k*4 = 2^(k+2) by rw [pow_add]; norm_num] at q
      omega

theorem noisy (k : ℕ) (obs : ℕ → Output) (r s : ℕ)
    (sensor : (errors trace obs (2^k*4+1)).card ≤ r)
    (fit : (errors obs (fun t => out (G^[t] y)) (2^k*4+1)).card ≤ s)
    (few : r+s < 2^k) :
    2^k*2+1 ≤ Fintype.card Y + r + s := by
  let N := 2^k*4+1
  let pred := fun t => out (G^[t] y)
  have sub : errors trace pred N ⊆ errors trace obs N ∪ errors obs pred N := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    by_cases e : trace t = obs t
    · exact mem_union_right _ (mem_filter.mpr ⟨a,e ▸ b⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨a,e⟩)
  have bound := (lower G y out k).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add sensor fit)))
  omega

theorem recurring (k : ℕ) (large : Fintype.card Y ≤ 2^k) :
    2^k ≤ (errors trace (fun t => out (G^[t] y)) (2^k*4+1)).card := by
  have h := lower G y out k
  omega

theorem example_bound (obs : ℕ → Output)
    (sensor : (errors trace obs 513).card ≤ 25)
    (fit : (errors obs (fun t => out (G^[t] y)) 513).card ≤ 25) :
    207 ≤ Fintype.card Y := by
  have h := noisy G y out 7 obs 25 25 sensor fit (by decide)
  norm_num at h
  omega

end
end DeepThought.TolerantReplay
