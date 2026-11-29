import OAI.Computability.BorderVNP.DiagonalCalendarGuardedRegisteredPacketSource
import OAI.Computability.BorderVNP.DiagonalCalendarGuardedRegisteredPacketGuard

open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private def stage (message : String) : MetaM Unit := do
  IO.println message

private def prove (name : Name) (locals : Array Expr) (type value : Expr) : MetaM Expr := do
  let (type, value) := ShareCommon.shareCommon' (← mkForallFVars locals type, ← mkLambdaFVars locals value)
  stage s!"Checking {name}"
  let started ← IO.monoMsNow
  Lean.addDecl (.thmDecl { name, levelParams := [], type, value })
  stage s!"Checked {name} in {(← IO.monoMsNow)-started} ms"
  return mkAppN (mkConst name) locals

namespace Erdos535.OpenAIPacket

inductive Part where
  | guard | rule | receipt | kept | assemble

private def checked (name : String) (locals : Array Expr) : MetaM Expr := do
  let name := name.toName
  unless (← getEnv).contains name do throwError "Missing checked proof {name}"
  pure (mkAppN (mkConst name) locals)

def build (part : Part) : MetaM Unit := do
  OAI.Computability.BorderVNP.Diagonal.withRegisteredPacket fun locals ruleAtInputs original kept oldResult => do
    let args := ruleAtInputs.getAppArgs
    unless args.size == 78 do throwError "Unexpected guarded application"
    let genericProof := mkAppN ruleAtInputs.getAppFn (args.extract 0 68)
    let env ← getEnv
    let guardName := "OAI.Computability.BorderVNP.Diagonal.ChosenReader.GuardedPreparedColumn".toName
    unless env.contains guardName do throwError "Cannot locate the prepared-column declaration"
    let some targetGuard ← whnfUntil (← inferType genericProof) guardName
      | throwError "Cannot expose the prepared-column condition"
    let targetPrep := targetGuard.getAppArgs.back!
    let some sourceReceipt ← whnfUntil (← inferType original) ``Exists | throwError "Missing the original receipt"
    let sourceCandidate := sourceReceipt.getAppArgs[0]!.getAppArgs[15]!
    let candidateName := "OAI.Computability.BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate".toName
    let some sourceCandidate ← withTransparency .all <| whnfUntil sourceCandidate candidateName
      | throwError "Cannot expose the original prepared rows"
    let sourcePrep := sourceCandidate.getAppArgs[20]!
    stage s!"Found the prepared-column condition with {targetGuard.getAppNumArgs} parameters"
    let guardBody ← unfoldDefinition targetGuard
    let .letE _ _ targetTeams _ _ := guardBody.consumeMData
      | throwError "The guarded-column condition has no local team definition"
    let sourceTeams := sourceCandidate.getAppArgs[18]!
    let targetArgs := targetGuard.getAppArgs
    let generalized := "OAI.Computability.BorderVNP.Diagonal.ChosenReader.GuardedPreparedColumnWithTeams".toName
    let family := mkAppN (mkConst generalized targetGuard.getAppFn.constLevels!) (targetArgs.extract 0 (targetArgs.size-1))
    let sourceGuard := mkAppN family #[sourceTeams, sourcePrep]
    match part with
    | .guard =>
      let teamsEq ← prove "Erdos535.OpenAIPacket._teamsEq".toName locals (← mkEq sourceTeams targetTeams) (← mkEqRefl sourceTeams)
      let prepEq ← prove "Erdos535.OpenAIPacket._preparationHEq".toName locals (← mkHEq sourcePrep targetPrep) (← mkHEqRefl sourcePrep)
      let congr ← mkHCongrWithArity family 2
      unless congr.argKinds == #[.eq, .heq] do throwError "Unexpected dependency in the prepared-column condition"
      let targetCondition := mkAppN family #[targetTeams, targetPrep]
      let equality ← prove "Erdos535.OpenAIPacket._guardWithSourceTermsEq".toName locals (← mkEq sourceGuard targetCondition)
        (← mkEqOfHEq (mkAppN congr.proof #[sourceTeams, targetTeams, teamsEq, sourcePrep, targetPrep, prepEq]))
      let bridgeName := "OAI.Computability.BorderVNP.Diagonal.ChosenReader.guardedPreparedColumnWithTeams_atDefault".toName
      let bridge := mkAppN (mkConst bridgeName targetGuard.getAppFn.constLevels!) targetArgs
      let equality := mkAppN (mkConst ``Eq.trans [.succ .zero])
        #[mkSort .zero, sourceGuard, targetCondition, targetGuard, equality, bridge]
      let guardBody := mkAppN (mkConst ``Eq.mpr [.zero]) #[sourceGuard, targetGuard, equality, genericProof]
      discard <| prove "Erdos535.OpenAIPacket._guardAtOriginalPreparation".toName locals sourceGuard guardBody
    | .rule =>
      let rec binderNames (e : Expr) (acc : Array Name) : Array Name :=
        match e with
        | .forallE n _ next _ => binderNames next (acc.push n)
        | _ => acc
      let names := binderNames (← getConstInfo guardName).type #[]
      let some widthIndex := names.findIdx? (· == `w) | throwError "Missing the ambient width"
      let sourceFields := sourceCandidate.getAppArgs
      unless targetArgs.size == 48 && sourceFields.size == 26 && widthIndex < 43 do
        throwError "Unexpected prepared-column arguments"
      let sourceWidth := sourceFields[9]!
      let digitWidth := sourceFields[2]!
      let history := sourceFields[14]!
      let route := sourceFields[15]!
      let report := sourceFields[17]!
      let sourceGuardArgs := targetArgs.set! widthIndex sourceWidth
      let bank := args[70]!.consumeMData
      let bankName := "OAI.Computability.BorderVNP.RoutingISA.Evaluator.PreparedOwned.bank".toName
      let bankArgs := bank.getAppArgs
      unless bank.getAppFn.isConstOf bankName && bankArgs.size >= 8 do
        throwError "Missing the original owned bank"
      let ownedName := "OAI.Computability.BorderVNP.Diagonal.ChosenReader.guardedPreparedColumnWithOwnedBank".toName
      let guard ← checked "Erdos535.OpenAIPacket._guardAtOriginalPreparation" locals
      -- Forward the original team, preparation, and six inputs of PreparedOwned.bank.
      let bankInputs := bankArgs.extract (bankArgs.size - 8) bankArgs.size
      let owned := mkAppN (mkConst ownedName targetGuard.getAppFn.constLevels!)
        (sourceGuardArgs.extract 0 43 ++ #[digitWidth, history, route, report] ++ bankInputs ++ #[guard])
      let first ← prove "Erdos535.OpenAIPacket._ownedBankRule".toName locals (← inferType owned) owned
      let rows := mkAppN first (args.extract 71 75)
      let second ← prove "Erdos535.OpenAIPacket._ownedBankRows".toName locals (← inferType rows) rows
      let counts := mkAppN second (args.extract 75 78)
      discard <| prove "Erdos535.OpenAIPacket._ruleAtOriginalInputs".toName locals (← inferType counts) counts
    | .receipt | .kept =>
      let originalGuard ← checked "Erdos535.OpenAIPacket._guardAtOriginalPreparation" locals
      let app := mkAppN originalGuard (args.extract 68 78)
      let .forallE _ expected rest _ ← whnf (← inferType app) | throwError "Missing expected receipt"
      match part with
      | .receipt =>
        discard <| prove "Erdos535.OpenAIPacket._sourceReceiptPrepared".toName locals expected original
      | _ =>
        let .forallE _ keptType _ _ := rest.consumeMData | throwError "Missing kept hypothesis"
        unless !keptType.hasLooseBVar 0 do throwError "The kept hypothesis depends on the receipt"
        discard <| prove "Erdos535.OpenAIPacket._sourceKeptPrepared".toName locals (keptType.lowerLooseBVars 1 1) kept
    | .assemble =>
      let transported ← checked "Erdos535.OpenAIPacket._ruleAtOriginalInputs" locals
      let original ← checked "Erdos535.OpenAIPacket._sourceReceiptPrepared" locals
      let kept ← checked "Erdos535.OpenAIPacket._sourceKeptPrepared" locals
      let full := mkAppN transported #[original, kept]
      let result ← inferType full
      discard <| prove "Erdos535.OpenAIPacket._guarded".toName locals result full
      stage "Checking the result type against the pinned theorem"
      unless ← isDefEq result oldResult do throwError "The assembled proof has the wrong type"
      stage "The assembled proof has exactly the pinned type."

end Erdos535.OpenAIPacket
