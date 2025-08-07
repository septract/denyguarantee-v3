import Plausible
import DenyguaranteeV3.Foundation

/-!
# Property-Based Tests for Foundation Theorems

This file tests the theorems defined in Foundation.lean using Plausible
to validate they hold before attempting formal proofs.
-/

open Plausible

namespace FoundationTests

/-- Test the state_update_get theorem with Plausible -/
example : ∀ (σ : States) (x : Vars) (n : Vals),
  (σ[x ↦ n]).get x = n := by
  plausible

/-- Test the state_update_other theorem with Plausible using VarName for uniform sampling -/
example : ∀ (σ : States) (xVar yVar : VarName) (n : Vals),
  xVar ≠ yVar → 
  let x := xVar.toString
  let y := yVar.toString
  (σ[x ↦ n]).get y = σ.get y := by
  plausible (config := {numInst := 200})

/-- Test that expressions with known results evaluate correctly -/
example : ∀ (σ : States),
  eval_expr (Expr.nat 42) σ = some 42 := by
  plausible

/-- Test that variable lookup works correctly -/  
example : ∀ (σ : States) (x : Vars) (v : Vals),
  eval_expr (Expr.var x) (σ.insert x v) = some v := by
  plausible

/-- Test that addition works correctly -/
example : ∀ (σ : States),
  eval_expr (Expr.add (Expr.nat 2) (Expr.nat 3)) σ = some 5 := by
  plausible

end FoundationTests