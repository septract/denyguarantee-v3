import Lean.Data.RBMap

/-
# Mathematical Foundations for Deny-Guarantee Reasoning

This module defines the basic mathematical structures and types for the deny-guarantee
formalization, following the development in:

- Dodds, M., Feng, X., Parkinson, M., Vafeiadis, V. (2009). 
  "Deny-Guarantee Reasoning". ESOP 2009.
- Technical Report UCAM-CL-TR-736.

## Paper References

This corresponds to the mathematical foundations presented in:
- Section 3.1 "Language" (main paper, page 6)
- Section 3.2 "Deny-Guarantee Permissions" (technical report, page 7)
-/

-- Basic variable and value types
-- Paper: "Vars = {x, y, z, ...}" and "Vals = Z" (tech report, page 7)

/-- Variable names - corresponds to "Vars = {x, y, z, ...}" in the paper -/
abbrev Vars : Type := String

/-- Values are integers for simplicity - corresponds to "Vals = Z" in the paper -/  
abbrev Vals : Type := Int

/-- Program states map variables to values - corresponds to "States = Vars → Vals" 
    Note: We use RBMap for simplicity and to ensure unique keys. Undefined variables 
    implicitly have value 0. This finite representation makes operations like 
    single_var_diff decidable and easy to implement. -/
abbrev States : Type := Lean.RBMap String Int compare

/-- Thread identifiers - corresponds to "ThreadIDs = ℕ" in the paper -/
abbrev ThreadIDs : Type := Nat

-- State update notation
-- Paper notation: σ[x ↦ n] for state update

/-- Get the value of a variable in a state (returns 0 if undefined) -/
def States.get (σ : States) (x : Vars) : Vals :=
  σ.find? x |>.getD 0

/-- Update a state at a given variable -/
def States.update (σ : States) (x : Vars) (n : Vals) : States :=
  σ.insert x n

-- Notation for state update
notation:100 σ "[" x " ↦ " n "]" => States.update σ x n

-- Actions represent single-variable state transitions
-- Paper: "Actions = {(σ[x ↦ n], σ[x ↦ n']) | σ ∈ States ∧ n ≠ n'}" (tech report, page 7)

/-- An action represents a single-variable state transition -/
structure Action where
  /-- The variable being modified -/
  var : Vars
  /-- The old value -/
  old_val : Vals  
  /-- The new value -/
  new_val : Vals
  /-- The values must be different -/
  different : old_val ≠ new_val
  deriving DecidableEq

/-- The set of all possible actions -/
abbrev Actions : Type := Action

-- Helper function to create an action from state transition
/-- Check if two states differ by exactly one variable -/
def States.single_var_diff (σ σ' : States) : Option (Vars × Vals × Vals) :=
  -- Get all variables from both states
  let vars1 := σ.toList.map (·.1)
  let vars2 := σ'.toList.map (·.1)  
  let all_vars := (vars1 ++ vars2).eraseDups
  -- Find variables that differ between the two states
  let diffs := all_vars.filterMap fun x =>
    let val1 := σ.get x
    let val2 := σ'.get x  
    if val1 ≠ val2 then some (x, val1, val2) else none
  -- Return result only if exactly one variable differs
  match diffs with
  | [single_diff] => some single_diff
  | _ => none

-- Basic instances for decidability and representation
instance : Inhabited Action where
  default := {
    var := ""
    old_val := 0
    new_val := 1
    different := by simp
  }

-- Conversion between actions and state pairs
-- Paper represents actions as pairs (σ, σ') where σ' = σ[x ↦ n']

/-- Convert an action to a state transition pair given a base state -/
def Action.to_state_pair (a : Action) (σ : States) : States × States :=
  (σ[a.var ↦ a.old_val], σ[a.var ↦ a.new_val])

/-- Check if an action applies to a state transition -/
def Action.matches (a : Action) (σ σ' : States) : Prop :=
  σ.get a.var = a.old_val ∧ σ' = σ[a.var ↦ a.new_val]

-- Expression and Command Syntax
-- Paper: Figure 4 "The Language" (tech report, page 6)

/-- Expressions - corresponds to "(Expr) E ::= x | n | E + E | E - E | ..." -/
inductive Expr where
  | var : String → Expr
  | nat : Int → Expr  
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Boolean expressions - corresponds to "(BExp) B ::= true | false | E = E | E ≠ E | ..." -/
inductive BExpr where
  | true : BExpr
  | false : BExpr
  | eq : Expr → Expr → BExpr
  | neq : Expr → Expr → BExpr
  | lt : Expr → Expr → BExpr
  | and : BExpr → BExpr → BExpr
  | or : BExpr → BExpr → BExpr
  | not : BExpr → BExpr
  deriving DecidableEq, Repr

/-- Commands - corresponds to "(Stmts) C ::= x := E | skip | C;C | if B then C else C | while B do C | x := fork C | join E" -/
inductive Stmt where  
  | skip : Stmt
  | assign : String → Expr → Stmt
  | seq : Stmt → Stmt → Stmt
  | ite : BExpr → Stmt → Stmt → Stmt
  | while : BExpr → Stmt → Stmt
  | fork : String → Stmt → Stmt  -- x := fork C (annotations handled in later stage)
  | join : Expr → Stmt
  | error : Stmt  -- Error statement from motivating example
  deriving DecidableEq, Repr

-- Evaluation functions
-- Paper: Standard operational semantics for expressions and boolean expressions

/-- Expression evaluation -/  
def eval_expr (e : Expr) (σ : States) : Option Int :=
  match e with
  | .var x => some (σ.get x)
  | .nat n => some n
  | .add e₁ e₂ => do
    let v₁ ← eval_expr e₁ σ
    let v₂ ← eval_expr e₂ σ  
    return v₁ + v₂
  | .sub e₁ e₂ => do
    let v₁ ← eval_expr e₁ σ
    let v₂ ← eval_expr e₂ σ
    return v₁ - v₂

/-- Boolean expression evaluation -/
def eval_bexpr (b : BExpr) (σ : States) : Option Bool :=
  match b with
  | .true => some true
  | .false => some false  
  | .eq e₁ e₂ => do
    let v₁ ← eval_expr e₁ σ
    let v₂ ← eval_expr e₂ σ
    return v₁ = v₂
  | .neq e₁ e₂ => do
    let v₁ ← eval_expr e₁ σ
    let v₂ ← eval_expr e₂ σ
    return v₁ ≠ v₂
  | .lt e₁ e₂ => do
    let v₁ ← eval_expr e₁ σ
    let v₂ ← eval_expr e₂ σ
    return v₁ < v₂
  | .and b₁ b₂ => do
    let v₁ ← eval_bexpr b₁ σ
    let v₂ ← eval_bexpr b₂ σ
    return v₁ ∧ v₂
  | .or b₁ b₂ => do
    let v₁ ← eval_bexpr b₁ σ
    let v₂ ← eval_bexpr b₂ σ
    return v₁ ∨ v₂
  | .not b => do
    let v ← eval_bexpr b σ
    return ¬v