import SlipCascade
namespace DeepThought.SlipParity
open scoped Classical
open SlipRotor SlipCoupled SlipCascade Finset
noncomputable section
variable {N : ℕ}

abbrev P := Phase 3
abbrev Chain (N : ℕ) := Bank (Fin N) 3
def light (p : P) : Fin 2 := if height p=1 ∨ height p=6 then 1 else 0
def lamp (x : Chain N) : Fin 2 := ∑ i, light (x i)
def same (p q : P) := q = p ∨ q = p+7
def agree (t : ℕ) (x y : Chain N) := ∀ i, i.val<t → same (x i) (y i)
def next (t : ℕ) (x : Chain N) := step (wave N t true) x

theorem invariant {p q : P} (e : same p q) :
    (neutral (height p) ↔ neutral (height q)) ∧ light p = light q := by
  rcases e with e|e
  · subst q; simp
  · subst q; unfold neutral light; fin_cases p <;> decide

theorem common (p q r : P) : same (p+r) (q+r) ↔ same p q := by
  unfold same
  rw [add_right_comm p r 7,add_left_inj,add_left_inj]

theorem flash (p q : P) (hp : neutral (height p)) (hq : neutral (height q)) :
    light (p+1) = light (q+1) ↔ same p q := by
  have all : ∀ a b : Fin 14, (height (n:=3) a=2 ∨ height (n:=3) a=5) →
      (height (n:=3) b=2 ∨ height (n:=3) b=5) →
      (light (a+1) = light (b+1) ↔ b=a ∨ b=a+7) := by
    decide +kernel
  exact all p q hp hq

theorem shared {t : ℕ} {x y : Chain N} (hx : ready t x) (hy : ready t y)
    (pre : agree t x y) : kick (wave N t true) x = kick (wave N t true) y := by
  have sameTest (j : Fin N) : neutral (drivers (wave N t true) x j) ↔
      neutral (drivers (wave N t true) y j) := by
    unfold drivers obs
    split
    · rfl
    by_cases l : j.val<t
    · exact (invariant (pre j l)).1
    exact iff_of_true (hx.1 j (by omega)) (hy.1 j (by omega))
  funext i
  unfold kick
  split
  · let z := drivers (wave N t true) x
    let w := drivers (wave N t true) y
    change (wave N t true).field z i = (wave N t true).field w i
    simp only [wave]
    split
    · rfl
    · rename_i h
      have e : neutral (z ⟨i.val-1,by omega⟩) ↔ neutral (w ⟨i.val-1,by omega⟩) := sameTest _
      exact if_congr e rfl rfl
  · rfl

theorem preserve {t : ℕ} {x y : Chain N} (hx : ready t x) (hy : ready t y)
    (pre : agree t x y) (i : Fin N) :
    same (next t x i) (next t y i) ↔ same (x i) (y i) := by
  change same (x i + kick (wave N t true) x i) (y i + kick (wave N t true) y i) ↔ _
  rw [shared hx hy pre,common]

theorem unlit (p : P) (hp : neutral (height p)) : light p = 0 := by
  unfold light neutral at *
  split <;> omega

theorem reveal {t : ℕ} {x y : Chain N} (hx : ready t x) (hy : ready t y)
    (pre : agree t x y) : lamp (next t x) = lamp (next t y) ↔ agree (t+1) x y := by
  have off (i : Fin N) (ne : i.val ≠ t) : light (next t x i) = light (next t y i) := by
    by_cases l : i.val<t
    · exact (invariant ((preserve hx hy pre i).mpr (pre i l))).2
    unfold next; rw [unlit _ ((propagate t x hx).1 i (by omega)),unlit _ ((propagate t y hy).1 i (by omega))]
  by_cases lt : t<N
  · let j : Fin N := ⟨t,lt⟩
    have rest : ∑ i ∈ univ.erase j, light (next t x i) =
        ∑ i ∈ univ.erase j, light (next t y i) := by
      apply sum_congr rfl
      intro i hi
      exact off i (fun h => (mem_erase.mp hi).1 (Fin.ext h))
    have hit (z : Chain N) (hz : ready t z) : next t z j = z j + 1 := by
      change z j + kick (wave N t true) z j = _
      rw [front_kick _ _ hz j le_rfl,ite_eq_left (show t=j.val from rfl)]
    unfold lamp
    rw [← sum_erase_add univ (fun i => light (next t x i)) (mem_univ j),
      ← sum_erase_add univ (fun i => light (next t y i)) (mem_univ j),rest,add_right_inj,
      hit x hx, hit y hy,flash _ _ (hx.1 j le_rfl) (hy.1 j le_rfl)]
    constructor
    · intro h i hi
      by_cases e : i.val=t
      · rw [show i=j from Fin.ext e]; exact h
      exact pre i (by omega)
    · exact fun a => a j (by simp [j])
  exact iff_of_true (sum_congr rfl (fun i _ => off i (by omega))) (fun i _ => pre i (by omega))

def stream (t : ℕ) (x : Chain N) : ℕ → List (Fin 2)
  | 0 => []
  | k+1 => lamp (next t x) :: stream (t+1) (next t x) k

theorem decode (k t : ℕ) {x y : Chain N} (hx : ready t x) (hy : ready t y)
    (pre : agree t x y) : stream t x k = stream t y k ↔ agree (t+k) x y := by
  induction k generalizing t x y with
  | zero => simpa [stream] using pre
  | succ k ih =>
    rw [stream,stream,List.cons.injEq,reveal hx hy pre]
    have transport (j : ℕ) : agree j (next t x) (next t y) ↔ agree j x y :=
      forall_congr' (fun i => imp_congr_right (fun _ => preserve hx hy pre i))
    have inductionStep (a : agree (t+1) x y) :
        stream (t+1) (next t x) k = stream (t+1) (next t y) k ↔ agree (t+(k+1)) x y := by
      rw [ih (t+1) (x:=next t x) (y:=next t y) (propagate t x hx) (propagate t y hy) ((transport _).mpr a),transport,
        show t+1+k=t+(k+1) by omega]
    constructor
    · exact fun h => (inductionStep h.1).mp h.2
    · intro h
      have a : agree (t+1) x y := fun i hi => h i (by omega)
      exact ⟨a,(inductionStep a).mpr h⟩

def phase (level bit : Bool) : P :=
  if level then (if bit then 5 else 9) else (if bit then 12 else 2)

def load (levels bits : Fin N → Bool) : Chain N := fun i => phase (levels i) (bits i)

theorem classify (p : P) (hp : neutral (height p)) :
    ∃ level bit, phase level bit = p := by
  revert hp
  unfold neutral
  fin_cases p <;> decide

theorem calibrated (levels bits : Fin N → Bool) :
    ready 0 (load levels bits) ∧
    ∀ i, height (load levels bits i) = if levels i then 5 else 2 := by
  have h (i : Fin N) : height (load levels bits i) = if levels i then 5 else 2 := by
    unfold load
    cases levels i <;> cases bits i <;> decide
  refine ⟨⟨?_,fun j e => by omega⟩,h⟩
  intro i _
  rw [h]; split <;> unfold neutral <;> simp

theorem parity_prefix (k : ℕ) (u v b c : Fin N → Bool) :
    stream 0 (load u b) k = stream 0 (load v c) k ↔ ∀ i : Fin N, i.val<k → b i=c i := by
  rw [decode k 0 (calibrated u b).1 (calibrated v c).1 (by intro i hi; omega),zero_add]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  unfold load same
  cases u i <;> cases v i <;> cases b i <;> cases c i <;> decide

theorem length_stream (k t : ℕ) (x : Chain N) : (stream t x k).length = k := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih => simp [stream,ih]

def record (u b : Fin N → Bool) (i : Fin N) : Fin 2 :=
  (stream 0 (load u b) N).get ⟨i.val,by rw [length_stream]; exact i.isLt⟩

theorem complete_code (u : Fin N → Bool) : Function.Bijective (record u) := by
  have inj : Function.Injective (record u) := by
    intro b c e
    have eq : stream 0 (load u b) N = stream 0 (load u c) N := by
      apply List.ext_get
      · rw [length_stream,length_stream]
      · intro i hi _
        rw [length_stream] at hi
        exact congrFun e ⟨i,hi⟩
    exact funext fun i => (parity_prefix N u u b c).mp eq i i.isLt
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp⟩

theorem budget {k : ℕ} (encode : (Fin N → Bool) → Fin k → Fin 2)
    (exactCode : Function.Injective encode) : N ≤ k := by
  have h := Fintype.card_le_of_injective encode exactCode
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

theorem indistinguishable (u v b : Fin N → Bool) (k : ℕ) :
    stream 0 (load u b) k = stream 0 (load v b) k :=
  (parity_prefix k u v b b).mpr (fun _ _ => rfl)

theorem one_word_per_level (u : Fin N → Bool) (word : Fin N → Fin 2) :
    ∃! b, record u b = word := by
  obtain ⟨b,h⟩ := (complete_code u).2 word
  exact ⟨b,h,fun c hc => (complete_code u).1 (hc.trans h.symm)⟩
end
end DeepThought.SlipParity
