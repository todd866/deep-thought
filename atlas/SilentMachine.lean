import SilentStack
namespace DeepThought.SilentMachine
open DeepThought.SilentShift DeepThought.SilentGate DeepThought.SilentStack
noncomputable section

def enc (w : List Bool) := loadWord w (cell (1/5))

theorem blank : writeBit false (enc []) = enc [] := by
  change writeBit false (cell (1/5)) = cell (1/5)
  rw [action _ (by constructor <;> norm_num)]
  norm_num [store,digit]

theorem view (w : List Bool) :
    readBit (enc w) = w.headD false ∧ removeBit (enc w) = enc w.tail := by
  cases w with
  | nil =>
    have e := popLaw (1/5) (by constructor <;> norm_num) false
    change readBit (writeBit false (enc [])) = false ∧
      removeBit (writeBit false (enc [])) = enc [] at e
    rw [blank] at e
    exact e
  | cons b bs =>
    obtain ⟨y,h,t⟩ := closed bs (1/5) (by constructor <;> norm_num)
    change readBit (writeBit b (loadWord bs (cell (1/5)))) = b ∧
      removeBit (writeBit b (loadWord bs (cell (1/5)))) = loadWord bs (cell (1/5))
    rw [t]
    exact popLaw y h b

variable {Q : Type}
inductive Move where
  | left | right | stay

abbrev Program (S : Type) := S → Bool → Option (S × Bool × Move)
abbrev Config (S : Type) := S × List Bool × List Bool
abbrev Device (S : Type) := S × Plane × Plane

def encode (c : Config Q) : Device Q := (c.1,enc c.2.1,enc c.2.2)

-- Left list starts at the left neighbour. Right list starts at the head.
def step (P : Program Q) (c : Config Q) : Config Q :=
  let (q,l,r) := c
  match P q (r.headD false) with
  | none => c
  | some (s,b,.right) => (s,b::l,r.tail)
  | some (s,b,.left) => (s,l.tail,l.headD false::b::r.tail)
  | some (s,b,.stay) => (s,l,b::r.tail)

def cycleStep (P : Program Q) (d : Device Q) : Device Q :=
  let (q,l,r) := d
  match P q (readBit r) with
  | none => d
  | some (s,b,.right) => (s,writeBit b l,removeBit r)
  | some (s,b,.left) => (s,removeBit l,writeBit (readBit l) (writeBit b (removeBit r)))
  | some (s,b,.stay) => (s,l,writeBit b (removeBit r))

theorem oneStep (P : Program Q) (c : Config Q) :
    cycleStep P (encode c) = encode (step P c) := by
  rcases c with ⟨q,l,r⟩
  simp only [cycleStep,encode,step,(view r).1,(view r).2,(view l).1,(view l).2]
  cases P q (r.headD false) with
  | none => rfl
  | some t =>
    rcases t with ⟨s,b,m⟩
    cases m <;> rfl

theorem run (P : Program Q) (c : Config Q) (n : ℕ) :
    (cycleStep P)^[n] (encode c) = encode ((step P)^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,oneStep]

def observe (d : Device Q) := (sensor d.2.1,sensor d.2.2)

theorem silentRun (P : Program Q) (c : Config Q) (n : ℕ) :
    observe ((cycleStep P)^[n] (encode c)) = (2,2) := by
  rw [run]
  simp only [observe,encode,enc,silentWord _ (1/5) (by constructor <;> norm_num)]

theorem haltTest (P : Program Q) (c : Config Q) (n : ℕ) :
    let d := (cycleStep P)^[n] (encode c)
    let t := (step P)^[n] c
    P d.1 (readBit d.2.2) = none ↔ P t.1 (t.2.2.headD false) = none := by
  rw [run]
  simp only [encode,(view _).1]

def atBit (w : List Bool) : ℕ → Bool
  | 0 => w.headD false
  | n+1 => atBit w.tail n

def tape (c : Config Q) : ℤ → Bool
  | .ofNat n => atBit c.2.2 n
  | .negSucc n => atBit c.2.1 n

def offset : Move → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

def written (c : Config Q) (b : Bool) (j : ℤ) := if j = 0 then b else tape c j

theorem tapeLaw (P : Program Q) (c : Config Q) (s : Q) (b : Bool) (m : Move)
    (h : P c.1 (tape c 0) = some (s,b,m)) (i : ℤ) :
    (step P c).1 = s ∧ tape (step P c) i =
      written c b (i + offset m) := by
  rcases c with ⟨q,l,r⟩
  change P q (r.headD false) = some (s,b,m) at h
  cases m <;> simp only [step,h,offset,true_and]
  · cases i with
    | ofNat n =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n+2 =>
        rw [show Int.ofNat (n+2) + -1 = Int.ofNat (n+1) by simp only [Int.ofNat_eq_natCast]; omega]
        rfl
    | negSucc n =>
      rw [show Int.negSucc n + -1 = Int.negSucc (n+1) by rfl]
      rfl
  · cases i with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
      rfl
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by rfl]
        rfl
  · rw [add_zero]
    cases i with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

def scan : Program Unit := fun _ b => if b then none else some ((),false,.right)
def start (w : List Bool) : Config Unit := ((),[],w)

theorem noHaltDecoder :
    ¬ ∃ predict : (ℕ → ℝ × ℝ) → Prop, ∀ w : List Bool,
      predict (fun n => observe ((cycleStep scan)^[n] (encode (start w)))) ↔
        ∃ n : ℕ, let d := (cycleStep scan)^[n] (encode (start w))
                 scan d.1 (readBit d.2.2) = none := by
  rintro ⟨predict,h⟩
  simp only [silentRun] at h
  have yes : predict (fun _ => (2,2)) := by
    apply (h [true]).2
    exact ⟨0,(haltTest scan (start [true]) 0).2 rfl⟩
  obtain ⟨n,hn⟩ := (h []).1 yes
  have blankRight (k : ℕ) : ((step scan)^[k] (start [])).2.2 = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp [step,scan,ih]
  have bad := (haltTest scan (start []) n).1 hn
  simp [scan,blankRight] at bad

end
end DeepThought.SilentMachine
