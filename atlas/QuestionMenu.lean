import AdaptiveRead
noncomputable section
namespace DeepThought.QuestionMenu
open PhaseODE GainTrace PhaseMemory AgeLabels

/-- The question depends only on the register pair. Its answer
may be any function of the chosen question and the measured gain. -/
def Works {Q R : Type} (choose : ℝ → ℝ → Q) (answer : Q → ℝ → R) :=
  ∀ u v : List Bool, ∀ x y, 11 ≤ u.length → 11 ≤ v.length →
    Run r u x y → Run r v x y →
    answer (choose x y) (r u.length) = answer (choose x y) (r v.length) →
    u.take 3 = v.take 3

def point (i : Fin 5) : ℝ :=
  if i.val = 0 then 663/1000 else if i.val = 1 then 896/1000 else
  if i.val = 2 then 919/1000 else if i.val = 3 then 9314/10000 else 93961/100000

def word (i : Fin 5) (j : Fin 6) :=
  let one := decide (i.val < j.val ∧ (i.val ≥ 2 ∨ (i.val = 0 ∧ j.val = 1) ∨
    (i.val = 1 ∧ j.val ≤ 3)))
  true :: decide (i.val ≠ 0) :: decide (i.val = j.val) :: List.replicate (ages j - 3) one

theorem length (i : Fin 5) (j : Fin 6) : (word i j).length = ages j := by
  simp [word,ages]
  split <;> omega

set_option maxHeartbeats 5500000 in
theorem feasible (i : Fin 5) (j : Fin 6) (h : i.val ≤ j.val) :
    |point i - path 0 (word i j)| ≤ 299/20000 := by
  fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
  all_goals norm_num [point,word,ages,path,List.replicate_succ,r,abs_le]

theorem reach (i : Fin 5) (j : Fin 6) (h : i.val ≤ j.val) :
    Run r (word i j) (point i) (-(point i)) := by
  have w := wide (word i j).length (by rw [length]; unfold ages; split <;> omega)
  have p : 0 < scale (word i j).length := by linarith
  let e := (point i - path 0 (word i j)) / scale (word i j).length
  have b : |e| ≤ 1/100 := by
    unfold e
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [feasible i j h]
  have z := realise e b (word i j)
  rw [linear,show scale (word i j).length * e = point i - path 0 (word i j)
    from mul_div_cancel₀ _ p.ne'] at z
  simpa using z

variable {Q R : Type} {choose : ℝ → ℝ → Q} {answer : Q → ℝ → R}

theorem separates (ok : Works choose answer) (i : Fin 5) (j : Fin 6) (h : i.val < j.val) :
    let q := choose (point i) (-(point i))
    answer q (r (ages i.castSucc)) ≠ answer q (r (ages j)) := by
  intro q e
  have a (k : Fin 6) : 11 ≤ (word i k).length := by rw [length]; unfold ages; split <;> omega
  have d := ok _ _ _ _ (a i.castSucc) (a j) (reach i _ le_rfl) (reach i _ h.le)
    (by rw [length,length]; exact e)
  simp [word,h.ne] at d

/-- Each question reserves one reply for the last age. The five earlier
witnesses must all occupy distinct, unreserved request/reply pairs. -/
theorem capacity [Fintype Q] [Fintype R] (ok : Works choose answer) :
    5 + Fintype.card Q ≤ Fintype.card Q * Fintype.card R := by
  let q (i : Fin 5) := choose (point i) (-(point i))
  let tag (i : Fin 5) := (q i,answer (q i) (r (ages i.castSucc)))
  let last (k : Q) := (k,answer k (r (ages 5)))
  have diff (i j : Fin 5) (lt : i < j) : tag i ≠ tag j := by
    intro h
    have a : q i = q j := congrArg Prod.fst h
    have b : answer (q i) (r (ages i.castSucc)) = answer (q j) (r (ages j.castSucc)) :=
      congrArg Prod.snd h
    rw [← a] at b
    exact separates ok i j.castSucc lt b
  have avoid (i : Fin 5) (k : Q) : tag i ≠ last k := by
    intro h
    have a : q i = k := congrArg Prod.fst h
    subst k
    exact separates ok i 5 (by omega) (congrArg Prod.snd h)
  have inj : Function.Injective (Sum.elim tag last) := by
    rintro (i|k) (j|l) h
    · rcases lt_trichotomy i j with e|e|e
      · exact (diff _ _ e h).elim
      · rw [e]
      · exact (diff _ _ e h.symm).elim
    · exact (avoid i l h).elim
    · exact (avoid j k h.symm).elim
    · exact congrArg Sum.inr (show k = l from congrArg Prod.fst h)
  simpa using Fintype.card_le_of_injective _ inj

open AdaptiveRead

def compareGain (i : Fin 5) (g : ℝ) := decide (g < edge (i.val+1))

theorem askIndex (z : ℝ) :
    ∃ i : Fin 5, ∀ g t, compareGain i g = compareGain i t → ask z g = ask z t := by
  rcases oneComparison z with ⟨b,h⟩ | ⟨i,l,u,h⟩
  · exact ⟨0,fun g t _ => (h g).trans (h t).symm⟩
  · refine ⟨⟨i-1,by omega⟩,fun g t e => ?_⟩
    simp only [compareGain,Nat.sub_add_cancel l] at e
    rw [h,h]
    exact e

theorem identifyTriple (a b c d e f : Bool) (u v : List Bool)
    (eq : rank a b c = rank d e f) :
    (a::b::c::u).take 3 = (d::e::f::v).take 3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [rank] at eq ⊢

theorem enough : ∃ choose : ℝ → ℝ → Fin 5, Works choose compareGain := by
  choose pick hp using askIndex
  refine ⟨fun x y => pick (27*((x-y)/2)),?_⟩
  intro u v x y hu hv p q eq
  have same := hp _ _ _ eq
  have pos : 0 < GainSensor.limit := by norm_num [GainSensor.limit,r]
  rcases u with _|⟨a,_|⟨b,_|⟨c,u⟩⟩⟩ <;> simp at hu
  rcases v with _|⟨d,_|⟨e,_|⟨f,v⟩⟩⟩ <;> simp at hv
  have l := readPair a b c u x y (r (u.length+3)) p (by omega) (by simpa using pos)
  have m := readPair d e f v x y (r (v.length+3)) q (by omega) (by simpa using pos)
  apply identifyTriple
  exact l.symm.trans ((congrArg (decode _) same).trans m)


/-- Group consecutive thresholds. Query number j receives the number of
thresholds passed in block j, clipped to the block width. -/
def block (q d : ℕ) (j : Fin q) (g : ℝ) : Fin (d+1) :=
  ⟨min d ((GainSensor.bin g).val - j.val*d),by omega⟩

theorem tradeoff (q d : ℕ) :
    (∃ (sel : ℝ → ℝ → Fin q) (ans : Fin q → ℝ → Fin (d+1)), Works sel ans) ↔ 5 ≤ q*d := by
  constructor
  · rintro ⟨_,_,ok⟩
    have h := capacity ok
    rw [Fintype.card_fin,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at h
    omega
  intro size
  have p : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < q*d)
  let idx (i : Fin 5) : Fin q := ⟨i.val / d,(Nat.div_lt_iff_lt_mul p).mpr (by omega)⟩
  obtain ⟨pick,h⟩ := enough
  refine ⟨fun x y => idx (pick x y),block q d,?_⟩
  intro u v x y a b l m e
  apply h _ _ _ _ a b l m
  let i := pick x y
  have c := congrArg Fin.val e
  change min d ((GainSensor.bin (r u.length)).val - i.val/d*d) =
    min d ((GainSensor.bin (r v.length)).val - i.val/d*d) at c
  have f := Nat.div_add_mod' i.val d
  have g := Nat.mod_lt i.val p
  change compareGain i _ = compareGain i _
  unfold compareGain
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← cut _ (by omega) (by omega),← cut _ (by omega) (by omega)]
  omega

end DeepThought.QuestionMenu
