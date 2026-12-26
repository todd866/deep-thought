import FixedQueue
namespace DeepThought.QueueBridge
open HiddenQueue FixedQueue FixedQueue.Op HistoryTag ReplyAddress
noncomputable section
variable {d : Nat} (m : Device (List.Vector Bool d) Bool d)

def command : Op → Equiv.Perm (List.Vector Bool d)
  | one => m.W true
  | zero => m.W false
  | reply => m.D true false

def exec (v : List.Vector Bool d) (ops : List Op) :=
  ops.foldl (fun u op => command m op u) v

def agrees (v : List.Vector Bool d) (u : Option State) : Prop :=
  ∀ z o s, u = some (z,o,s) →
    s.length = z+o ∧ s.length ≤ d ∧ v = pad d false s

theorem advance (ha : Active m) (v : List.Vector Bool d) (u : Option State)
    (ok : agrees v u) (op : Op) :
    agrees (command m op v) (u.bind (fun y => step d y op)) := by
  intro z o s e
  rcases u with _ | ⟨i,j,q⟩
  · contradiction
  obtain ⟨len, cap, rfl⟩ := ok i j q rfl
  change step d (i,j,q) op = some (z,o,s) at e
  cases op with
  | one | zero =>
    rw [step] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨by simp; omega, by simp; omega, ha.write _ _ (by omega)⟩
    · contradiction
  | reply =>
    cases j with
    | zero => simp [step] at e
    | succ j =>
      rcases q with _ | ⟨t, _ | ⟨a,r⟩⟩
      · simp [step] at e
      · cases t <;> simp [step] at e
      cases t with
      | true => simp [step] at e
      | false =>
        simp [step] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        simp only [List.length_cons] at len cap
        refine ⟨by simp; omega, by simp; omega, ?_⟩
        simpa [command,tweak] using ha.reply true false (a::r) (by simp; omega) (by simp)

theorem simulate (ha : Active m) (ops : List Op) (v : List.Vector Bool d)
    (u : Option State) (ok : agrees v u) : agrees (exec m v ops) (run d u ops) := by
  induction ops generalizing v u with
  | nil => exact ok
  | cons op ops ih => exact ih _ _ (advance m ha v u ok op)

theorem result (ha : Active m) (bs : List Bool) (h : bs.length+2 ≤ d) :
    exec m (pad d false []) (schedule bs) = pad d false (payload bs) := by
  have init : agrees (pad d false []) (some (0,0,[])) := by
    intro z o s e
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp
  exact (simulate m ha _ _ _ init _ _ _ (complete d bs h)).2.2

theorem separation (ha : Active m) (u v : List Bool) (len : u.length = v.length)
    (h : u.length + 2 ≤ d)
    (e : exec m (pad d false []) (schedule u) = exec m (pad d false []) (schedule v)) :
    u = v := by
  rw [result m ha u h, result m ha v (by omega)] at e
  have a : (payload u).length = u.length+1 := by rw [payload, size, width]
  have b : (payload v).length = u.length+1 := by rw [payload, size, width, len]
  have eq := congrArg List.Vector.toList e
  rw [padded _ _ (by omega), padded _ _ (by omega), a, b] at eq
  exact FixedQueue.unique (List.append_cancel_right eq)

theorem blank (n : Nat) : par (zeros n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => change par (false :: zeros n) = false; simp [par,ih]

-- A single device works simultaneously for every non-full length.
theorem exact_coverage (hd : 0 < d) :
    ∃ dev : Device (List.Vector Bool d) Bool d, Active dev ∧
      pad d false [] ∈ dev.R [] ∧
      ∀ k, k+2 ≤ d → ∀ v, v ∈ dev.R (zeros (k+1)) ↔
        ∃! bs : List Bool, bs.length = k ∧ exec dev (pad d false []) (schedule bs) = v := by
  obtain ⟨dev, hr, ha⟩ := active_device hd
  refine ⟨dev, ha, ?_, ?_⟩
  · rw [hr, inPool]
    exact ⟨[], rfl, rfl, fun _ => rfl, rfl⟩
  intro k hk v
  rw [hr, inPool]
  have len : (zeros (k+1)).length = k+1 := by simp [zeros]
  constructor
  · rintro ⟨s,hs,hp,_,rfl⟩
    rw [blank] at hp
    obtain ⟨bs,hb,he⟩ := onto k s (hs.trans len) hp
    have e : exec dev (pad d false []) (schedule bs) = pad d false s := by
      rw [result dev ha bs (by omega),he]
    refine ⟨bs, ⟨hb,e⟩, ?_⟩
    rintro w ⟨hw,ew⟩
    exact separation dev ha w bs (hw.trans hb.symm) (by omega) (ew.trans e.symm)
  · rintro ⟨bs,⟨hb,rfl⟩,_⟩
    refine ⟨payload bs, ?_, ?_, fun e => by omega, result dev ha bs (by omega)⟩
    · rw [payload,size,width,hb,len]
    · rw [FixedQueue.even,blank]

end
end DeepThought.QueueBridge
