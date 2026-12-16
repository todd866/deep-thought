import Lean

/- Audit the joint domain of the outer binders, independent of the theorem's proof.
   Computation proposes terms. Only accepted declarations count as evidence. -/
open Lean Meta

namespace DeepThought

structure Flat where
  vars : Array Expr := #[]
  path : Array String := #[]
  original : Array Expr := #[]
  law : Array Bool := #[]
  args : Array Expr := #[]

def checkProof (us : List Name) (ty proof : Expr) : MetaM (Array Name) := do
  let proof ← instantiateMVars proof
  if proof.hasSorry || proof.hasMVar || proof.hasFVar || ty.hasFVar then
    throwError "open certificate"
  let name ← mkFreshUserName `deepThoughtCertificate
  let decl := Declaration.thmDecl { name, levelParams := us, type := ty, value := proof }
  let .ok env := (← getEnv).addDeclCore 30000000 1200 decl none true
    | throwError "certificate rejected"
  let axs ← withoutModifyingEnv do
    setEnv env
    collectAxioms name
  unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "nonstandard axioms {axs}"
  return axs

def refute (ty : Expr) (finite : Bool) : MetaM Expr := withLCtx {} #[] do
  if finite then
    unless ← isDefEq (← mkDecide ty) (mkConst ``Bool.true) do throwError "not refuted"
    return ← mkDecideProof ty
  let m ← mkFreshExprMVar ty
  let (_, g) ← m.mvarId!.intros
  try g.contradiction
  catch _ =>
    let (goals, _) ← Elab.runTactic g (← `(tactic| omega))
    unless goals.isEmpty do throwError "incomplete omega"
  instantiateMVars m

def Flat.pick (f : Flat) (ids : Array Nat) := ids.map (f.vars[·]!)

def Flat.goal (f : Flat) (ids : Array Nat) : MetaM Expr :=
  mkForallFVars (f.pick ids) (mkConst ``False)

-- The search bound limits witnesses only. It never licenses a negative result.
def witness (f : Flat) (ids : Array Nat) (rebuild : Bool) (us : List Name)
    (domain : Expr) : MetaM Json := do
  let mut choices := #[]
  let mut size := 1
  for i in ids do
    if !f.law[i]! then
      let ty ← inferType f.vars[i]!
      let opts := if ty.isConstOf ``Bool then #[mkConst ``Bool.false, mkConst ``Bool.true]
                  else (Array.range 9).map mkNatLit
      choices := choices.push opts
      size := size * opts.size
  for n in [:min 512 size] do
    let mut k := n
    let mut vals := #[]
    let mut keys := #[]
    let mut model := #[]
    let mut j := 0
    let mut ok := true
    for i in ids do
      let v := f.vars[i]!
      if f.law[i]! then
        let p := (← inferType v).replaceFVars keys vals
        unless ← isDefEq (← mkDecide p) (mkConst ``Bool.true) do
          ok := false
          break
        vals := vals.push (← mkDecideProof p)
      else
        let opts := choices[j]!
        let x := opts[k % opts.size]!
        model := model.push (f.path[i]!, if x.isConstOf ``Bool.true then toJson true else if x.isConstOf ``Bool.false then toJson false else toJson (k % opts.size))
        vals := vals.push x
        k := k / opts.size
        j := j + 1
      keys := keys.push v
    if ok then
      let args := if rebuild then f.args.map (·.replaceFVars keys vals) else vals
      let proof ← withLocalDeclD `deny domain fun h => mkLambdaFVars #[h] (mkAppN h args)
      let _ ← checkProof us (mkNot domain) proof
      return Json.mkObj model.toList
  throwError "no witness in budget"

def analyse (f : Flat) (xs : Array Expr) (domain : Expr) (us : List Name)
    (explain : Bool) : MetaM Json := do
  let ids := Array.range f.vars.size
  let mut finite := true
  let mut bits := 0
  for i in ids do
    if !f.law[i]! then
      let t ← inferType f.vars[i]!
      if t.isConstOf ``Nat then finite := false
      else bits := bits + 1
  if bits > 9 then throwError "bit budget"
  let mut cert := none
  if f.law.contains true then
    try
      let p ← refute (← f.goal ids) finite
      let pr ← mkLambdaFVars xs (mkAppN p f.original)
      cert := some (← checkProof us domain pr)
    catch _ => pure ()
  let some axs := cert | do
    let model ← witness f ids true us domain
    return Json.mkObj [("status", "inhabited"), ("model", model)]
  let mut core := ids
  let mut repairs := #[]
  let mut minimal := explain
  if explain then
    for i in ids do
      if f.law[i]! then
        let sub := core.erase i
        try
          let ty ← f.goal sub
          let _ ← checkProof us ty (← refute ty finite)
          core := sub
        catch _ => pure ()
    for i in core do
      if f.law[i]! then
        let sub := core.erase i
        try
          let model ← witness f sub false us (← f.goal sub)
          repairs := repairs.push (f.path[i]!, model)
        catch _ => minimal := false
  return Json.mkObj [("status", "empty"), ("axioms", toJson axs),
    ("laws", toJson ((core.filter (f.law[·]!)).map (f.path[·]!))),
    ("minimal", toJson minimal), ("deletions", Json.mkObj repairs.toList)]

-- Recursively reconstruct each binder from fresh variables while retaining
-- the projections needed to transport a refutation to the original telescope.
partial def expand (f : Flat) (t orig : Expr) (path : String) (depth : Nat)
    (k : Flat → Expr → MetaM Json) : MetaM Json := do
  if depth > 5 || f.vars.size > 24 then throwError "expansion budget"
  let prop ← isProp t
  if prop || t.isConstOf ``Bool || t.isConstOf ``Nat then
    return ← withLocalDeclD path.toName t fun v =>
      k {f with vars := f.vars.push v, original := f.original.push orig, path := f.path.push path, law := f.law.push prop} v
  let .const name lvls := t.getAppFn | throwError "unsupported data"
  let env ← getEnv
  unless isStructure env name do throwError "unsupported data"
  let c := getStructureCtor env name
  let init := mkAppN (mkConst c.name lvls) t.getAppArgs
  let rec fields (todo : List Name) (s : Flat) (a : Expr) : MetaM Json := do
    match todo with
    | [] => k s a
    | field :: rest =>
      let .forallE _ ty _ _ ← inferType a | throwError "field mismatch"
      let projection ← mkProjection orig field
      expand s ty projection (path ++ "." ++ toString field) (depth+1)
        fun s' x => fields rest s' (mkApp a x)
  fields (getStructureFields env name).toList f init

def inspectType (info : ConstantInfo) (explain : Bool) : MetaM Json := do
  forallTelescope info.type fun xs body => do
    if xs.isEmpty then return Json.mkObj [("status", "closed")]
    if body.isConstOf ``False then return Json.mkObj [("status", "explicit_false")]
    let domain ← mkForallFVars xs (mkConst ``False)
    let rec loop (todo : List Expr) (s : Flat) : MetaM Json := do
      match todo with
      | [] => analyse s xs domain info.levelParams explain
      | v :: rest =>
        let ty := (← inferType v).replaceFVars (xs.extract 0 s.args.size) s.args
        let name := (← v.fvarId!.getDecl).userName.eraseMacroScopes
        let label := s!"{s.args.size+1}:{name}"
        expand s ty v label 0 fun s' arg => loop rest {s' with args := s'.args.push arg}
    try loop xs.toList {}
    catch e =>
      let why := (← e.toMessageData.toString).take 80
      let g ← mkFreshExprMVar (mkConst ``False)
      try
        g.mvarId!.contradiction
        let p ← mkLambdaFVars xs (← instantiateMVars g)
        let axs ← checkProof info.levelParams domain p
        return Json.mkObj [("status","empty"), ("method","contradiction"), ("axioms", toJson axs)]
      catch _ => return Json.mkObj [("status","unknown"), ("reason",toJson why.toString)]

def audit (n : Name) (explain := true) : MetaM Unit := do
  let info ← getConstInfo n
  let result ← tryCatchRuntimeEx (do
    withNewMCtxDepth <| Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun c => {c with maxHeartbeats := 8000000}) <|
        inspectType info explain) fun e => do
      if e.isInterrupt then throw e
      return Json.mkObj [("status","unknown"), ("reason","resource limit or error")]
  IO.println ("DT " ++ (result.setObjVal! "decl" (toJson n)).compress)

end DeepThought

namespace DeepThought

-- Select declarations by imported module identity. This excludes transitive
-- library imports and synthetically generated internal/private names.
def scan (modules : Array Name) : MetaM Unit := do
  let env ← getEnv
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "missing {m}"
    IO.println ("MODULE " ++ m.toString)
    for info in env.header.moduleData[idx]!.constants do
      if let .thmInfo th := info then
        unless th.name.isInternal || isPrivateName th.name do
          audit th.name false

end DeepThought
