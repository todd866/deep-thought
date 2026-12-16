import DeepThought
import Bench
open Lean Meta DeepThought

-- Adversarial input confined to this test module, never imported by the library.
namespace RejectionTests
axiom fake : False
theorem indirect : False := fake

def expectDenied (p : Expr) : MetaM Unit := do
  let accepted ← try
    let _ ← checkProof [] (mkConst ``False) p
    pure true
  catch _ => pure false
  if accepted then throwError "bad certificate was accepted"

theorem farAway (n : Nat) (h : 100 ≤ n) : 100 ≤ n := h
theorem noBinders : True := trivial
theorem deliberate (_ : False) : False := by assumption
theorem impossibleAtom (p : Prop) (h : p) (_ : ¬ p) : p := h
theorem alwaysTrue (n : Nat) : n = n := rfl

def checkStatus (decl : Name) (status : String) : MetaM Unit := do
  let r ← inspectType (← getConstInfo decl) true
  unless (r.getObjValAs? String "status").toOption == some status do
    throwError "unexpected verdict for {decl}: {r.compress}"

run_meta do
  expectDenied (mkConst ``True.intro)
  expectDenied (mkConst ``indirect)
  checkStatus ``farAway "unknown"
  checkStatus ``noBinders "closed"
  checkStatus ``deliberate "explicit_false"
  checkStatus ``impossibleAtom "empty"
  checkStatus ``alwaysTrue "inhabited"

end RejectionTests
