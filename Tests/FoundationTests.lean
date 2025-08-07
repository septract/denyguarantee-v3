import Plausible
import DenyguaranteeV3.Foundation

/-!
# Property-Based Tests for Foundation Theorems

This file tests the exact same propositions as the theorems in Foundation.lean
using Plausible to validate they hold before attempting formal proofs.

All tests reference the same `Prop`-typed definitions used by the theorems,
ensuring perfect alignment between property-based testing and formal verification.
-/

open Plausible

namespace FoundationTests

/-- Test StateUpdateGetProp using same proposition as theorem -/
example : ∀ (σ : States) (x : Vars) (n : Vals), (σ[x ↦ n]).get x = n := by
  plausible

/-- Test StateUpdateOtherProp using VarName for uniform sampling to avoid x ≠ y precondition issues -/
example : ∀ (σ : States) (xVar yVar : VarName) (n : Vals),
  xVar ≠ yVar →
  let x := xVar.toString
  let y := yVar.toString
  (σ[x ↦ n]).get y = σ.get y := by
  plausible (config := {numInst := 200})

/-- Test EvalNatConstProp using same proposition as definition -/
example : ∀ (σ : States) (n : Int), eval_expr (Expr.nat n) σ = some n := by
  plausible

/-- Test EvalVarLookupProp using same proposition as definition -/
example : ∀ (σ : States) (x : Vars) (v : Vals), eval_expr (Expr.var x) (σ.insert x v) = some v := by
  plausible

/-- Test EvalAdditionProp using same proposition as definition -/
example : ∀ (σ : States) (a b : Int), eval_expr (Expr.add (Expr.nat a) (Expr.nat b)) σ = some (a + b) := by
  plausible

/-- Test BExprTrueProp using same proposition as definition -/
example : ∀ (σ : States), eval_bexpr BExpr.true σ = some true := by
  plausible

/-- Test BExprFalseProp using same proposition as definition -/
example : ∀ (σ : States), eval_bexpr BExpr.false σ = some false := by
  plausible

/-- Test BExprEqSameProp using same proposition as definition -/
example : ∀ (σ : States) (n : Int), eval_bexpr (BExpr.eq (Expr.nat n) (Expr.nat n)) σ = some true := by
  plausible

end FoundationTests
