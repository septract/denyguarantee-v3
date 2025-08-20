import Lean.Data.RBMap
import Std.Data.TreeMap
import Plausible
import Mathlib.Tactic.Linarith
import Mathlib.Order.Compare

-- Note: String should have TransCmp instance for its compare function
-- Let's check if it works by stating we have the instance
variable [Std.TransCmp (compare : String → String → Ordering)]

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
    Note: We use TreeMap for simplicity and to ensure unique keys. Undefined variables
    implicitly have value 0. This finite representation makes operations like
    single_var_diff decidable and easy to implement. -/
abbrev States : Type := Std.TreeMap String Int compare

/-- Thread identifiers - corresponds to "ThreadIDs = ℕ" in the paper -/
abbrev ThreadIDs : Type := Nat

-- State update notation
-- Paper notation: σ[x ↦ n] for state update

/-- Get the value of a variable in a state (returns 0 if undefined) -/
def States.get (σ : States) (x : Vars) : Vals :=
  σ.get? x |>.getD 0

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

instance : Repr Action where
  reprPrec a _ := s!"⟨{a.var}: {a.old_val} → {a.new_val}⟩"

instance : Ord Action where
  compare a b := 
    match compare a.var b.var with
    | Ordering.eq => 
      match compare a.old_val b.old_val with
      | Ordering.eq => compare a.new_val b.new_val
      | other => other
    | other => other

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

-- Basic properties that should hold about our foundational definitions

-- Custom TreeMap lemmas (missing from Lean standard library)
-- These are fundamental correctness properties for TreeMap insert/get? operations
--
-- Note: The main proof strategy uses Std.TreeMap.get?_eq_getElem? and Std.TreeMap.getElem?_insert
-- to reduce TreeMap operations to their getElem? equivalents, which have complete lemmas.
-- The remaining work is factored into two helper lemmas:
-- 1. transcmp_refl: Reflexivity for TransCmp comparison functions  
-- 2. string_compare_eq_iff_eq: String comparison respects equality

-- Helper lemma: reflexivity for TransCmp comparison functions
lemma transcmp_refl {α : Type*} {cmp : α → α → Ordering} [Std.TransCmp cmp] (k : α) :
  cmp k k = Ordering.eq := by
  -- For any comparison function that respects equality, cmp k k should be Ordering.eq
  -- This should follow from the TransCmp instance properties
  sorry

-- Direct statement of the fundamental TreeMap property
theorem treemap_insert_get?_same {α β : Type*} {cmp : α → α → Ordering} [Std.TransCmp cmp]
  (m : Std.TreeMap α β cmp) (k : α) (v : β) :
  (m.insert k v).get? k = some v := by
  -- Use the composition of get?_eq_getElem? and getElem?_insert
  rw [Std.TreeMap.get?_eq_getElem?]
  rw [Std.TreeMap.getElem?_insert]
  -- This gives us: if cmp k k = Ordering.eq then some v else m[k]?
  -- Use our reflexivity lemma
  rw [if_pos (transcmp_refl k)]

-- Note: This theorem name references "rbmap" but we're actually using TreeMap now
-- This is a legacy name from the migration from RBMap to TreeMap
theorem rbmap_find_insert (σ : States) (x : Vars) (n : Vals) :
  (σ.insert x n).get? x = some n := by
  -- This is just a specific instance of treemap_insert_get?_same
  exact treemap_insert_get?_same σ x n

-- Helper lemma: String comparison respects equality
lemma string_compare_eq_iff_eq (x y : String) :
  compare x y = Ordering.eq ↔ x = y := by
  -- For String's compare function, compare x y = Ordering.eq iff x = y
  -- This should be provable from String's comparison properties
  sorry

-- Note: This theorem name references "rbmap" but we're actually using TreeMap now  
-- This is a legacy name from the migration from RBMap to TreeMap
theorem rbmap_find_insert_ne (σ : States) (x y : Vars) (n : Vals) (h : x ≠ y) :
  (σ.insert x n).get? y = σ.get? y := by
  -- When inserting at key x, finding a different key y should return the original value
  rw [Std.TreeMap.get?_eq_getElem?]
  rw [Std.TreeMap.getElem?_insert]
  -- This gives us: if cmp x y = Ordering.eq then some n else σ[y]?
  -- We need to prove that cmp x y ≠ Ordering.eq because x ≠ y
  have h_neq : compare x y ≠ Ordering.eq := by
    -- Use our helper lemma and contrapositive
    intro h_eq
    have : x = y := (string_compare_eq_iff_eq x y).mp h_eq
    exact h this
  rw [if_neg h_neq]
  rw [← Std.TreeMap.get?_eq_getElem?]

/-- State update and retrieval are consistent -/
theorem state_update_get (σ : States) (x : Vars) (n : Vals) :
  (σ[x ↦ n]).get x = n := by
  -- Unfold our custom definitions
  unfold States.get States.update
  -- This reduces to: (σ.insert x n).get? x |>.getD 0 = n
  -- We need to show that after inserting (x, n), finding x returns some n
  -- which means (some n).getD 0 = n, which simplifies to n = n
  have h : (σ.insert x n).get? x = some n := by
    -- Use our custom lemma that captures the fundamental TreeMap property
    exact rbmap_find_insert σ x n
  rw [h]
  simp

/-- Updating a state preserves other variables -/
theorem state_update_other (σ : States) (x y : Vars) (n : Vals) (h : x ≠ y) :
  (σ[x ↦ n]).get y = σ.get y := by
  -- Should follow from the property that updating x doesn't affect y when x ≠ y
  unfold States.get States.update
  -- Need to show: (σ.insert x n).get? y |>.getD 0 = σ.get? y |>.getD 0
  have h_eq : (σ.insert x n).get? y = σ.get? y := rbmap_find_insert_ne σ x y n h
  rw [h_eq]


-- Quick verification that our theorems work
#check state_update_get
#check state_update_other

-- Plausible instances for property-based testing

open Plausible

/-!
## Custom Generators for Uniform Sampling

We use custom finite types with `Gen.elements` for uniform sampling
instead of the biased String/Char generators or problematic Fin sampling.
This ensures property-based tests work reliably with preconditions like `x ≠ y`.
-/

/-- Custom variable name generator for uniform sampling -/
inductive VarName where
  | x | y | z | a | b | c
  deriving DecidableEq, Repr

instance : Inhabited VarName where
  default := VarName.x

instance : Shrinkable VarName where
  shrink v := match v with
    | VarName.x => []
    | _ => [VarName.x]

/-- Convert VarName to String for use as Vars -/
def VarName.toString : VarName → String
  | .x => "x" | .y => "y" | .z => "z"
  | .a => "a" | .b => "b" | .c => "c"

/-- Uniform sampling for VarName using Gen.elements -/
instance : SampleableExt VarName :=
  SampleableExt.mkSelfContained (Gen.elements [
    VarName.x, VarName.y, VarName.z,
    VarName.a, VarName.b, VarName.c
  ] (by decide))

/-- Shrinkable instance for States -/
instance : Shrinkable States where
  shrink _ := [Std.TreeMap.empty]  -- Simplest shrink: empty map

/-- Generate a States (TreeMap) for testing -/
instance : SampleableExt States := SampleableExt.mkSelfContained do
  -- Generate a small map with a few key-value pairs using uniform VarName sampling
  let numPairs ← Gen.elements [0, 1, 2, 3] (by decide)
  let mut result : States := Std.TreeMap.empty
  for _ in List.range numPairs do
    let varName ← SampleableExt.interpSample VarName
    let value ← SampleableExt.interpSample Int
    result := result.insert varName.toString value
  return result

/-- Shrinkable instance for Expr -/
instance : Shrinkable Expr where
  shrink e := match e with
    | Expr.var _ => [Expr.nat 0]
    | Expr.nat n => if n > 0 then [Expr.nat 0] else []
    | Expr.add e1 e2 => [e1, e2, Expr.nat 0]
    | Expr.sub e1 e2 => [e1, e2, Expr.nat 0]

/-- Generate atomic expressions (variables and numbers) -/
def genAtomicExpr : Gen Expr := do
  let choice ← Gen.elements [0, 1] (by decide)
  match choice with
  | 0 => do  -- Variable
    let varName ← SampleableExt.interpSample VarName
    return Expr.var varName.toString
  | _ => do  -- Natural number
    let n ← Gen.choose Int (-10) 10 (by omega)
    return Expr.nat n.val

/-- Generate Expr with gas-based recursion control -/
def genExprWithGas : Nat → Gen Expr
  | 0 => genAtomicExpr  -- No gas left - only atomic expressions
  | remainingGas + 1 => do
    -- Have gas - uniform choice between atomic and compound
    let choice ← Gen.elements [0, 1] (by decide)
    match choice with
    | 0 => genAtomicExpr  -- Atomic expression
    | _ => do  -- Compound expression (inlined)
      let op ← Gen.elements [0, 1] (by decide)
      let e1 ← genExprWithGas remainingGas
      let e2 ← genExprWithGas remainingGas
      match op with
      | 0 => return Expr.add e1 e2
      | _ => return Expr.sub e1 e2
termination_by gas => gas

/-- Generate Expr for testing with proper gas-based recursion -/
instance : SampleableExt Expr := SampleableExt.mkSelfContained do
  let gas ← Gen.choose Nat 0 (← Gen.getSize) (by omega)
  genExprWithGas gas.val

/-- Shrinkable instance for BExpr -/
instance : Shrinkable BExpr where
  shrink b := match b with
    | BExpr.true => []
    | BExpr.false => []
    | BExpr.eq _ _ => [BExpr.true, BExpr.false]
    | BExpr.neq _ _ => [BExpr.true, BExpr.false]
    | BExpr.lt _ _ => [BExpr.true, BExpr.false]
    | BExpr.and b1 b2 => [b1, b2, BExpr.true]
    | BExpr.or b1 b2 => [b1, b2, BExpr.false]
    | BExpr.not b => [b, BExpr.true]

/-- Generate atomic boolean expressions -/
def genAtomicBExpr : Gen BExpr := do
  let choice ← Gen.elements [0, 1] (by decide)
  match choice with
  | 0 => return BExpr.true
  | _ => return BExpr.false

/-- Generate BExpr with gas-based recursion control -/
def genBExprWithGas : Nat → Gen BExpr
  | 0 => genAtomicBExpr  -- No gas left - only atomic boolean expressions
  | remainingGas + 1 => do
    -- Have gas - uniform choice between atomic, comparison, and logical
    let choice ← Gen.elements [0, 1, 2] (by decide)
    match choice with
    | 0 => genAtomicBExpr  -- Atomic boolean
    | 1 => do  -- Comparison expression (inlined)
      let op ← Gen.elements [0, 1, 2] (by decide)
      let e1 ← genExprWithGas remainingGas
      let e2 ← genExprWithGas remainingGas
      match op with
      | 0 => return BExpr.eq e1 e2
      | 1 => return BExpr.neq e1 e2
      | _ => return BExpr.lt e1 e2
    | _ => do  -- Logical compound expression (inlined)
      let op ← Gen.elements [0, 1, 2] (by decide)
      match op with
      | 0 => do  -- And
        let b1 ← genBExprWithGas remainingGas
        let b2 ← genBExprWithGas remainingGas
        return BExpr.and b1 b2
      | 1 => do  -- Or
        let b1 ← genBExprWithGas remainingGas
        let b2 ← genBExprWithGas remainingGas
        return BExpr.or b1 b2
      | _ => do  -- Not
        let b ← genBExprWithGas remainingGas
        return BExpr.not b
termination_by gas => gas

/-- Generate BExpr for testing with proper gas-based recursion -/
instance : SampleableExt BExpr := SampleableExt.mkSelfContained do
  let gas ← Gen.choose Nat 0 (← Gen.getSize) (by omega)
  genBExprWithGas gas.val

/-- Shrinkable instance for Action -/
instance : Shrinkable Action where
  shrink _ := []  -- Actions are atomic, no meaningful shrinking

/-- Generate Action for testing -/
instance : SampleableExt Action := SampleableExt.mkSelfContained do
  let var ← SampleableExt.interpSample VarName
  let old_val ← Gen.choose Int (-10) 10 (by omega)
  let choice ← Gen.elements [0, 1, 2] (by decide)
  match choice with
  | 0 => -- Increment by 1
    return { var := var.toString, old_val := old_val.val, new_val := old_val.val + 1, different := by linarith }
  | 1 => -- Decrement by 1
    return { var := var.toString, old_val := old_val.val, new_val := old_val.val - 1, different := by linarith }
  | _ => -- Larger change (add 5)
    return { var := var.toString, old_val := old_val.val, new_val := old_val.val + 5, different := by linarith }
