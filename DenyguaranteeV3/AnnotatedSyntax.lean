import DenyguaranteeV3.Foundation
import DenyguaranteeV3.Assertions

/-
# Annotated Command Syntax for Deny-Guarantee Reasoning

This module defines annotated command syntax that includes assertions for proof-carrying code,
following the development in:

- Dodds, M., Feng, X., Parkinson, M., Vafeiadis, V. (2009).
  "Deny-Guarantee Reasoning". ESOP 2009.
- Technical Report UCAM-CL-TR-736.

## Paper References

This corresponds to the annotated syntax presented in:
- Section 5.1 "Local Semantics" (technical report, page 14-15)
- The fork command syntax: "x := fork[P,Q] C" where P is precondition and Q is postcondition
-/

-- Annotated Command Syntax
-- Paper: "x := fork[P,Q] C" with assertions P and Q (tech report, page 14)

/-- Annotated command syntax that includes assertions for proof-carrying code.
    This corresponds to the annotated syntax used in the operational semantics
    where fork commands carry precondition P and postcondition Q. -/
inductive AStmt where
  | askip : AStmt                                           -- skip
  | aassign : String → Expr → AStmt                         -- x := E  
  | aseq : AStmt → AStmt → AStmt                           -- C₁; C₂
  | aite : BExpr → AStmt → AStmt → AStmt                   -- if B then C₁ else C₂
  | awhile : BExpr → Assertion → AStmt → AStmt             -- while B do C with invariant
  | afork : String → Assertion → Assertion → AStmt → AStmt  -- x := fork[P,Q] C
  | ajoin : Expr → AStmt                                    -- join E
  | aerror : AStmt                                          -- error (for examples)
  deriving Repr

-- Erasure Function
-- Paper: Annotations can be erased to obtain machine-executable code (appendix B)

/-- Erasure function from annotated to plain syntax.
    This removes all proof annotations while preserving computational behavior. -/
def AStmt.erase : AStmt → Stmt
  | askip => Stmt.skip
  | aassign x E => Stmt.assign x E
  | aseq C₁ C₂ => Stmt.seq (erase C₁) (erase C₂)
  | aite B C₁ C₂ => Stmt.ite B (erase C₁) (erase C₂)
  | awhile B _ C => Stmt.while B (erase C)  -- Loop invariant is erased
  | afork x _ _ C => Stmt.fork x (erase C)  -- Pre/postconditions are erased
  | ajoin E => Stmt.join E
  | aerror => Stmt.error

-- Well-formed Annotated Commands
-- Paper: Well-formedness conditions for annotated commands

/-- Well-formedness predicate for annotated commands.
    This ensures that all variables are properly scoped and annotations are meaningful. -/
def AStmt.wf : AStmt → Prop
  | askip => True
  | aassign _ _ => True  -- TODO: Check that variables are in scope
  | aseq C₁ C₂ => wf C₁ ∧ wf C₂
  | aite _ C₁ C₂ => wf C₁ ∧ wf C₂
  | awhile _ _ C => wf C  -- TODO: Check invariant is stable
  | afork _ _ _ C => wf C  -- TODO: Check P is satisfiable, Q is stable
  | ajoin _ => True  -- TODO: Check expression evaluates to thread ID
  | aerror => True

-- Properties of Erasure
-- Paper: Erasure preserves computational behavior

/-- Erasure is total - every annotated command can be erased -/
theorem AStmt.erase_total (C : AStmt) : ∃ C', AStmt.erase C = C' := by
  cases C with
  | askip => exact ⟨Stmt.skip, rfl⟩
  | aassign x E => exact ⟨Stmt.assign x E, rfl⟩
  | aseq C₁ C₂ => exact ⟨Stmt.seq (erase C₁) (erase C₂), rfl⟩
  | aite B C₁ C₂ => exact ⟨Stmt.ite B (erase C₁) (erase C₂), rfl⟩
  | awhile B _ C => exact ⟨Stmt.while B (erase C), rfl⟩
  | afork x _ _ C => exact ⟨Stmt.fork x (erase C), rfl⟩
  | ajoin E => exact ⟨Stmt.join E, rfl⟩
  | aerror => exact ⟨Stmt.error, rfl⟩

-- Well-formed annotated commands erase to well-formed plain commands
-- TODO: This requires defining well-formedness for plain Stmt
-- theorem AStmt.erase_preserves_wf (C : AStmt) : 
--   AStmt.wf C → Stmt.wf (AStmt.erase C) := by sorry

-- Annotation Extraction
-- Paper: Extract assertions from annotated commands for verification

/-- Extract the precondition from a fork command -/
def AStmt.fork_precondition : AStmt → Option Assertion
  | afork _ P _ _ => some P
  | _ => none

/-- Extract the postcondition from a fork command -/
def AStmt.fork_postcondition : AStmt → Option Assertion
  | afork _ _ Q _ => some Q
  | _ => none

/-- Extract the loop invariant from a while command -/
def AStmt.while_invariant : AStmt → Option Assertion
  | awhile _ I _ => some I
  | _ => none

-- Substitution for Annotated Commands
-- Paper: Substitution needed for proof rules

/-- Substitute expression for variable in annotated command -/
def AStmt.subst_expr (x : String) (E : Expr) : AStmt → AStmt
  | askip => askip
  | aassign y F => aassign y (if y = x then E else F)  -- TODO: Proper expression substitution
  | aseq C₁ C₂ => aseq (subst_expr x E C₁) (subst_expr x E C₂)
  | aite B C₁ C₂ => aite B (subst_expr x E C₁) (subst_expr x E C₂)  -- TODO: Substitute in B
  | awhile B I C => awhile B I (subst_expr x E C)  -- TODO: Substitute in B and I
  | afork y P Q C => afork y P Q (subst_expr x E C)  -- TODO: Substitute in P and Q
  | ajoin F => ajoin (if true then F else E)  -- TODO: Proper expression substitution
  | aerror => aerror

-- Free Variables
-- Paper: Track free variables for scoping rules

/-- Compute free variables in an annotated command -/
def AStmt.free_vars : AStmt → List String
  | askip => []
  | aassign x _ => [x]  -- TODO: Add free variables from E
  | aseq C₁ C₂ => (free_vars C₁).append (free_vars C₂)
  | aite _ C₁ C₂ => (free_vars C₁).append (free_vars C₂)  -- TODO: Add free vars from B
  | awhile _ _ C => free_vars C  -- TODO: Add free vars from B and invariant
  | afork x _ _ C => x :: (free_vars C)  -- TODO: Add free vars from P and Q
  | ajoin _ => []  -- TODO: Add free variables from E
  | aerror => []

-- Size measure for termination proofs
/-- Size measure for annotated commands (for structural recursion) -/
def AStmt.size : AStmt → Nat
  | askip => 1
  | aassign _ _ => 1
  | aseq C₁ C₂ => 1 + size C₁ + size C₂
  | aite _ C₁ C₂ => 1 + size C₁ + size C₂
  | awhile _ _ C => 1 + size C
  | afork _ _ _ C => 1 + size C
  | ajoin _ => 1
  | aerror => 1

-- Helper functions for semantics

/-- Check if an annotated command is a skip -/
def AStmt.is_skip : AStmt → Bool
  | askip => true
  | _ => false

/-- Check if an annotated command is an error -/
def AStmt.is_error : AStmt → Bool
  | aerror => true
  | _ => false

-- Instances for decidability and representation

instance : Inhabited AStmt where
  default := AStmt.askip

-- TODO: Define decidable equality if needed for operational semantics
-- instance : DecidableEq AStmt := sorry