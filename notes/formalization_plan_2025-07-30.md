# Deny-Guarantee Theory Formalization Plan for Lean 4

**Date**: 2025-07-30  
**Goal**: Complete formalization of deny-guarantee reasoning theory from Dodds et al. (2009)

## Overview

This plan formalizes the deny-guarantee reasoning system, which extends rely-guarantee reasoning to handle dynamically scoped concurrency (fork/join operations). The theory provides a compositional proof method for concurrent programs where thread lifetimes are dynamically scoped, unlike traditional parallel composition.

## Key Technical Components

### Core Innovation: Permission System
- **Fractional permissions**: deny and guarantee permissions with weights in (0,1)
- **Permission algebra**: commutative, associative, cancellative operation ⊕
- **Dynamic splitting**: permissions can be split and recombined during fork/join

### Main Contributions to Formalize
1. **Deny-guarantee logic** with separating conjunction over interference
2. **Encoding of rely-guarantee** into deny-guarantee (completeness theorem)
3. **Soundness proofs** for the proof system
4. **Operational semantics** for fork/join with permission management

## Stage 1: Mathematical Foundations
**File**: `DenyguaranteeV3/Foundation.lean`  
**Goal**: Establish basic mathematical structures and types

### Tasks
- Define `Vars = {x, y, z, ...}` as a type for variable names
- Define `Vals = ℤ` (values are integers for simplicity)
- Define `States = Vars → Vals` (program states)
- Define `Actions = {(σ[x ↦ n], σ[x ↦ n']) | σ ∈ States ∧ n ≠ n'}` (single-variable state transitions) 
- Define `ThreadIDs = ℕ` (thread identifiers)
- Define expression syntax and evaluation:
  ```lean
  inductive Expr
  | var : String → Expr
  | nat : ℕ → Expr  
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  ```
- Define boolean expressions and command syntax:
  ```lean
  inductive BExpr
  | true : BExpr
  | false : BExpr
  | eq : Expr → Expr → BExpr
  | neq : Expr → Expr → BExpr

  inductive Stmt
  | skip : Stmt
  | assign : String → Expr → Stmt
  | seq : Stmt → Stmt → Stmt
  | ite : BExpr → Stmt → Stmt → Stmt
  | while : BExpr → Stmt → Stmt
  | fork : String → Stmt → Stmt  -- x := fork C (need to handle annotations later)
  | join : Expr → Stmt
  ```
- Implement evaluation functions with proper error handling
- Prove basic properties: determinism of evaluation, compositionality

### Success Criteria
- All basic types defined with decidable equality
- Evaluation functions proven terminating and deterministic  
- Basic lemmas about state operations established

## Stage 2: Permission System
**File**: `DenyguaranteeV3/Permissions.lean`  
**Goal**: Implement the fractional deny-guarantee permission algebra

### Tasks
- Define fractional permission type:
  ```lean
  inductive FractionDG
  | empty : FractionDG                    -- 0
  | full : FractionDG                     -- 1  
  | deny : {π : ℚ // 0 < π ∧ π < 1} → FractionDG
  | guar : {π : ℚ // 0 < π ∧ π < 1} → FractionDG
  ```
- Implement permission addition `⊕ : FractionDG → FractionDG → Option FractionDG`:
  - `empty ⊕ x = some x`
  - `(deny π) ⊕ (deny π') = if π + π' < 1 then some (deny (π + π')) else if π + π' = 1 then some full else none`
  - Similar rules for guarantee permissions
  - `full ⊕ x = if x = empty then some full else none`
- Define permission maps: `PermDG = Actions → FractionDG`
- Implement permission inverse operation: `inv(1) = 0`, `inv(0) = 1`, `inv(deny π) = deny (1-π)`, `inv(guar π) = guar (1-π)`
- Prove algebraic properties:
  - Commutativity: `x ⊕ y = y ⊕ x`  
  - Associativity: `(x ⊕ y) ⊕ z = x ⊕ (y ⊕ z)`
  - Unit element: `empty ⊕ x = x`
  - Cancellativity: `x ⊕ z = y ⊕ z → x = y`
- Define rely-guarantee extraction:
  ```lean  
  def extract_rg (pr : PermDG) : Set Actions × Set Actions :=
    let R := {a | ∃ π, pr a = guar π ∨ pr a = empty}  -- environment can do
    let G := {a | ∃ π, pr a = guar π ∨ pr a = full}   -- thread can do
    (R, G)
  ```
- Prove extraction properties and relationship to traditional RG

### Success Criteria
- Complete permission algebra with all operations defined
- All algebraic laws proven (commutativity, associativity, cancellativity)
- Rely-guarantee extraction function proven correct

## Stage 3: Assertion Language and Semantics
**File**: `DenyguaranteeV3/Assertions.lean`  
**Goal**: Define the assertion language and its interpretation

### Tasks
- Define assertion syntax:
  ```lean
  inductive Assertion
  | bool : BExpr → Assertion
  | perm : PermDG → Assertion  
  | full : Assertion
  | false : Assertion
  | thread : Expr → Assertion → Assertion
  | imp : Assertion → Assertion → Assertion
  | star : Assertion → Assertion → Assertion
  | wand : Assertion → Assertion → Assertion  
  | exists : String → Assertion → Assertion
  ```
- Define thread queues: `ThreadQueues = ThreadIDs →ᶠⁱⁿ Assertion` (finite partial maps)
- Implement assertion semantics as predicates over `(σ, pr, γ)` triples:
  - `σ : States` (program state)
  - `pr : PermDG` (permission token)
  - `γ : ThreadQueues` (thread queue)
- Key semantic clauses:
  ```lean
  def satisfies (σ : States) (pr : PermDG) (γ : ThreadQueues) : Assertion → Prop
    | bool B => eval_bexpr B σ = true ∧ (∀ a, pr a = empty) ∧ γ = ∅
    | perm pr' => pr = pr' ∧ γ = ∅
    | full => (∀ a, pr a = full) ∧ γ = ∅
    | false => False
    | thread E P => γ = singleton (eval_expr E σ) P
    | imp P Q => satisfies σ pr γ P → satisfies σ pr γ Q
    | star P₁ P₂ => ∃ pr₁ pr₂ γ₁ γ₂, pr = pr₁ ⊕ pr₂ ∧ γ = γ₁ ⊎ γ₂ ∧ 
                     satisfies σ pr₁ γ₁ P₁ ∧ satisfies σ pr₂ γ₂ P₂
    | wand P Q => ∀ pr' γ', pr ⊕ pr' is defined → γ ⊎ γ' is defined → 
                   satisfies σ pr' γ' P → satisfies σ (pr ⊕ pr') (γ ⊎ γ') Q
    | exists x P => ∃ v, satisfies (σ[x ↦ v]) pr γ P
  ```
- Define precise predicates: `P` is precise if `P * Q₁` and `P * Q₂` imply `Q₁ = Q₂`
- Implement magic wand and prove adjunction: `P * Q ⊨ R ↔ P ⊨ Q -* R`
- Define stability: `stable(P) ↔ ∀σ σ' pr γ. satisfies σ pr γ P ∧ (σ,σ') ∈ pr.R → satisfies σ' pr γ P`

### Success Criteria
- Complete assertion language with compositional semantics
- Separating conjunction proven associative and commutative
- Magic wand adjunction property established
- Precise predicates characterized with key examples

## Stage 4: Operational Semantics  
**File**: `DenyguaranteeV3/Semantics.lean`  
**Goal**: Formalize the operational semantics for commands

### Tasks
- Define local configurations: `LocalConfig = Stmt × States × PermDG × ThreadQueues`
- Define transition labels for observable effects:
  ```lean
  inductive Label
  | tau : Label  -- internal transition
  | fork : ThreadIDs → Stmt → PermDG → ThreadQueues → Label
  | join : ThreadIDs → PermDG → ThreadQueues → Label
  ```
- Define local transition relation `step : LocalConfig → Label → LocalConfig → Prop`:
  ```lean
  inductive step : LocalConfig → Label → LocalConfig → Prop
  | assign (x : String) (E : Expr) (σ : States) (pr : PermDG) (γ : ThreadQueues) :
      let n := eval_expr E σ
      let action := (σ, σ[x ↦ n])  
      action ∈ (extract_rg pr).2 →  -- action allowed by guarantee
      step (assign x E, σ, pr, γ) tau (skip, σ[x ↦ n], pr, γ)
  | fork (x : String) (C : Stmt) (σ : States) (pr pr' pr'' : PermDG) 
         (γ γ' γ'' : ThreadQueues) (P Q : Assertion) (t : ThreadIDs) :
      pr = pr' ⊕ pr'' →
      γ = γ' ⊎ γ'' → 
      satisfies σ pr' γ' P →
      let action := (σ, σ[x ↦ t])
      action ∈ (extract_rg pr).2 →
      step (fork x C, σ, pr, γ) (fork t C pr' γ') (skip, σ[x ↦ t], pr'', γ''[t ↦ Q])
  | join (E : Expr) (σ : States) (pr pr' : PermDG) (γ γ' : ThreadQueues) (Q : Assertion) :
      let t := eval_expr E σ
      t ∈ domain γ →
      γ t = some Q →
      satisfies σ pr' γ' Q →
      step (join E, σ, pr, γ) (join t pr' γ') (skip, σ, pr ⊕ pr', (γ \ t) ⊎ γ')
  | seq_step (C₁ C₂ : Stmt) (σ σ' : States) (pr pr' : PermDG) (γ γ' : ThreadQueues) (l : Label) :
      step (C₁, σ, pr, γ) l (C₁', σ', pr', γ') →
      step (seq C₁ C₂, σ, pr, γ) l (seq C₁' C₂, σ', pr', γ')
  | seq_skip (C : Stmt) (σ : States) (pr : PermDG) (γ : ThreadQueues) :
      step (seq skip C, σ, pr, γ) tau (C, σ, pr, γ)
  ```
- Define global thread pools: `GThreadPool = ThreadIDs →ᶠⁱⁿ (Stmt × PermDG × ThreadQueues)`
- Define global configurations: `GConfig = States × GThreadPool`
- Define global transition system:
  ```lean
  inductive gstep : GConfig → GConfig → Prop
  | local_step (σ σ' : States) (δ : GThreadPool) (t : ThreadIDs) 
               (C C' : Stmt) (pr pr' : PermDG) (γ γ' : ThreadQueues) :
      δ t = some (C, pr, γ) →
      step (C, σ, pr, γ) tau (C', σ', pr', γ') →
      gstep (σ, δ) (σ', δ[t ↦ (C', pr', γ')])
  | fork_step (σ σ' : States) (δ : GThreadPool) (t t' : ThreadIDs)
              (C C' Cnew : Stmt) (pr pr' prnew : PermDG) (γ γ' γnew : ThreadQueues) :
      δ t = some (C, pr, γ) →
      t' ∉ domain δ →
      step (C, σ, pr, γ) (fork t' Cnew prnew γnew) (C', σ', pr', γ') →
      gstep (σ, δ) (σ', δ[t ↦ (C', pr', γ')][t' ↦ (Cnew, prnew, γnew)])
  | join_step (σ : States) (δ : GThreadPool) (t t' : ThreadIDs)
              (C C' : Stmt) (pr pr' prjoin : PermDG) (γ γ' γjoin : ThreadQueues) :
      δ t = some (C, pr, γ) →
      δ t' = some (skip, prjoin, γjoin) →
      step (C, σ, pr, γ) (join t' prjoin γjoin) (C', σ, pr', γ') →
      gstep (σ, δ) (σ, (δ \ t')[t ↦ (C', pr', γ')])
  ```
- Prove basic properties: progress for well-formed programs, preservation of invariants
- Define error states and prove error-freedom conditions

### Success Criteria
- Complete operational semantics for all constructs
- Local and global transition systems defined
- Basic progress and preservation lemmas established
- Error conditions characterized

## Stage 4.5: Annotated Commands
**File**: `DenyguaranteeV3/AnnotatedSyntax.lean`  
**Goal**: Define annotated command syntax for proof-carrying code

### Tasks
- Define annotated command syntax that includes assertions:
  ```lean
  inductive AStmt
  | askip : AStmt
  | aassign : String → Expr → AStmt
  | aseq : AStmt → AStmt → AStmt
  | aite : BExpr → AStmt → AStmt → AStmt
  | awhile : BExpr → Assertion → AStmt → AStmt  -- loop invariant
  | afork : String → Assertion → Assertion → AStmt → AStmt  -- x := fork[P,Q] C
  | ajoin : Expr → AStmt
  ```
- Define erasure function from annotated to plain syntax:
  ```lean
  def erase : AStmt → Stmt
  | askip => skip
  | aassign x E => assign x E
  | aseq C₁ C₂ => seq (erase C₁) (erase C₂)
  | aite B C₁ C₂ => ite B (erase C₁) (erase C₂)
  | awhile B I C => while B (erase C)
  | afork x P Q C => fork x (erase C)
  | ajoin E => join E
  ```
- Prove that erasure preserves operational semantics
- Update proof rules to work with annotated syntax

### Success Criteria
- Annotated syntax captures all proof annotations needed
- Clean separation between proof annotations and runtime behavior
- Erasure function is straightforward and total

## Stage 5: Proof Rules and Inference System
**File**: `DenyguaranteeV3/ProofRules.lean`  
**Goal**: Implement the deny-guarantee proof rules

### Tasks  
- Define well-formed commands predicate: `wf : Stmt → Prop` (all variables assigned before use)
- Define Hoare triple judgment: `derives : Assertion → Stmt → Assertion → Prop`
- Implement core proof rules:
  ```lean
  -- Assignment rule
  axiom assign_rule (P P' : Assertion) (x : String) (E : Expr) :
    (P ⊨ subst x E P') →
    allowed (assign_action x E) P →
    derives P (assign x E) P'

  -- Fork rule (with annotated syntax)
  axiom fork_rule (P₁ P₂ P₃ P₄ : Assertion) (x : String) (C : AStmt) :
    derives P₁ C P₂ →
    (thread (var x) P₂ * P₃ ⊨ P₄) →
    x ∉ free_vars (P₁ * P₃) →
    allowed {(σ, σ[x ↦ n]) | σ : States, n : ℕ} P₃ →
    precise P₁ →
    derives (P₁ * P₃) (afork x P₁ P₂ C) P₄

  -- Join rule
  axiom join_rule (P P' : Assertion) (E : Expr) :
    derives (P * thread E P') (join E) (P * P')

  -- Frame rule
  axiom frame_rule (P P' P₀ : Assertion) (C : Stmt) :
    derives P C P' →
    stable P₀ →
    derives (P * P₀) C (P' * P₀)
  ```
- Define auxiliary predicates:
  ```lean
  def allowed (K : Set Actions) (P : Assertion) : Prop :=
    ∀ σ pr γ, satisfies σ pr γ P → K ⊆ (extract_rg pr).2
    
  def stable (P : Assertion) : Prop := 
    ∀ σ σ' pr γ, satisfies σ pr γ P → (σ, σ') ∈ (extract_rg pr).1 → satisfies σ' pr γ P
  ```
- Implement derived rules: sequence, conditionals, loops
- Develop decision procedures for `allowed` and `stable` where possible

### Success Criteria
- Complete set of proof rules for all language constructs
- All rules proven derivable from basic axioms
- Decision procedures for key predicates implemented
- Derived rules for common patterns established

## Stage 6: Soundness Theorems
**File**: `DenyguaranteeV3/Soundness.lean`  
**Goal**: Prove soundness of the proof system

### Tasks
- Define semantic validity:
  ```lean
  def sem_valid (P : Assertion) (C : Stmt) (Q : Assertion) : Prop :=
    ∀ σ σ' pr pr' γ γ',
      satisfies σ pr γ P →
      (C, σ, pr, γ) ⟹* (skip, σ', pr', γ') →
      satisfies σ' pr' γ' Q
  ```
- Prove local soundness theorem:
  ```lean
  theorem local_soundness (P : Assertion) (C : Stmt) (Q : Assertion) :
    derives P C Q → sem_valid P C Q
  ```
- Prove global soundness for complete programs:
  ```lean  
  theorem global_soundness (P Q : Assertion) (C : Stmt) (σ : States) :
    derives P C Q →
    satisfies σ full_perm empty_queue P →
    (¬ ∃ σ' config, (σ, {main ↦ (C, full_perm, empty_queue)}) ⟹* abort) ∧
    (∀ σ' pr γ, (σ, {main ↦ (C, full_perm, empty_queue)}) ⟹* 
                (σ', {main ↦ (skip, pr, γ)}) → satisfies σ' pr γ Q)
  ```
- Handle all edge cases: resource leaks, deadlocks, permission violations
- Prove adequacy: programs satisfying specifications have desired behavior

### Success Criteria  
- Local soundness theorem completely proven
- Global soundness established for well-formed programs
- All error conditions characterized and handled
- Adequacy results connecting specifications to program behavior

## Stage 7: Rely-Guarantee Embedding
**File**: `DenyguaranteeV3/RelyGuarantee.lean`  
**Goal**: Show deny-guarantee subsumes traditional rely-guarantee

### Tasks
- Define traditional rely-guarantee judgments:
  ```lean
  def rg_derives (R G : Actions) (P : Assertion) (C : Stmt) (Q : Assertion) : Prop := ...
  ```
- Implement embedding function:
  ```lean  
  def embed_rg (R G : Actions) : PermDG := 
    fun a => if a ∈ R ∩ G then guar 1 
             else if a ∈ G then full
             else if a ∈ R then empty  
             else deny 1
  ```
- Prove completeness theorem:
  ```lean
  theorem rg_embedding_complete (R G : Actions) (P Q : Assertion) (C : Stmt) :
    rg_derives R G P C Q → derives (embed_rg R G * P) C (embed_rg R G * Q)
  ```
- Show embedding preserves semantic meaning:
  ```lean
  theorem embedding_preserves_semantics (R G : Actions) (P Q : Assertion) (C : Stmt) :
    rg_sem_valid R G P C Q ↔ sem_valid (embed_rg R G * P) C (embed_rg R G * Q)
  ```
- Demonstrate with classic rely-guarantee examples

### Success Criteria
- Traditional rely-guarantee system formalized
- Embedding function proven correct and complete  
- Semantic preservation established
- Classic examples successfully translated

## Stage 8: Examples and Case Studies
**File**: `DenyguaranteeV3/Examples.lean`  
**Goal**: Validate the system with concrete examples

### Tasks
- Formalize the motivating example from paper (Figure 1):
  ```lean
  def motivating_example : AStmt :=
    aseq (aassign "x" (nat 0))
    (aseq (afork "t1" T1 (perm T1_final) 
            (aite (eq (var "x") (nat 1)) error (aassign "x" (nat 1))))
    (aseq (afork "t2" (perm G2 * perm D3) (perm (G2 * D3))
            (aseq (aassign "x" (nat 2)) 
                  (aite (eq (var "x") (nat 3)) error askip)))
    (aseq (ajoin (var "t1"))
    (aseq (aassign "x" (nat 2)) (ajoin (var "t2"))))))
  ```
- Prove correctness using deny-guarantee rules:
  ```lean
  theorem motivating_example_correct :
    derives (eq (var "x") (nat 0)) motivating_example (eq (var "x") (nat 2))
  ```
- Implement additional concurrent algorithms:
  - Producer-consumer with dynamic threads
  - Parallel merge sort with fork/join
  - Dynamic thread pool examples
- Show examples that traditional rely-guarantee cannot handle
- Demonstrate compositional reasoning about nested fork/join

### Success Criteria
- Motivating example completely verified
- At least 3 additional non-trivial examples proven correct
- Examples demonstrate advantages over traditional rely-guarantee
- Compositional reasoning patterns established

## Stage 9: Integration and Extensions  
**File**: `DenyguaranteeV3/Extensions.lean` + Documentation  
**Goal**: Complete the formalization and document extensions

### Tasks
- Update root module `DenyguaranteeV3.lean` to import all components:
  ```lean
  import DenyguaranteeV3.Foundation
  import DenyguaranteeV3.Permissions  
  import DenyguaranteeV3.Assertions
  import DenyguaranteeV3.Semantics
  import DenyguaranteeV3.ProofRules
  import DenyguaranteeV3.Soundness
  import DenyguaranteeV3.RelyGuarantee
  import DenyguaranteeV3.Examples
  import DenyguaranteeV3.Extensions
  ```
- Verify complete build: `lake build` succeeds without errors
- Implement suggested extensions from paper:
  - Memory allocation/deallocation
  - More complex data structures
  - Nested parallelism patterns
- Develop automation tactics:
  ```lean
  -- Tactic for automatic permission splitting
  syntax "split_permissions" : tactic
  
  -- Tactic for stability checking
  syntax "check_stable" : tactic
  
  -- Tactic for applying frame rule automatically  
  syntax "frame" term : tactic
  ```
- Create comprehensive documentation:
  - API documentation for all major definitions
  - Tutorial examples with detailed proofs
  - Comparison with related approaches

### Success Criteria
- Complete project builds successfully
- All modules properly integrated
- Extension examples working
- Automation tactics functional
- Complete documentation provided

## Dependencies and Critical Path

### Parallel Development Opportunities
- **Stages 1-2**: Foundation and Permissions can be developed concurrently after basic types
- **Stages 6-7**: Soundness and RG embedding can proceed in parallel after Stage 5
- **Documentation**: Can be written concurrently with implementation

### Critical Dependencies  
- Stage 3 requires Stages 1-2 (assertions need states and permissions)
- Stage 4 requires Stages 1-3 (semantics needs all previous components)
- Stage 4.5 requires Stage 1 (annotated syntax needs basic syntax)
- Stage 5 requires Stages 4 and 4.5 (proof rules need both semantics and annotations)
- Stages 6-8 all require Stage 5 (soundness, embedding, examples need proof rules)

### Risk Mitigation
- **Early validation**: Test each stage with simple examples before proceeding
- **Incremental proof**: Use `sorry` strategically to maintain build while developing
- **Modular design**: Each stage should be testable independently
- **Documentation**: Maintain clear interfaces between modules

## Lean 4 Specific Considerations

### Type Class Instances
- Implement `DecidableEq` for all main types (States, Actions, Assertions)
- Define `Repr` instances for debugging and examples
- Implement `Inhabited` instances where sensible (e.g., empty permission)

### Proof Automation
- Use Lean 4's macro system for custom proof tactics
- Leverage `simp` lemmas for permission algebra simplification
- Define custom elaborators for assertion syntax if needed

### Performance Considerations
- Use `@[simp]` and `@[reducible]` attributes appropriately
- Consider using `partial` for complex recursive functions during development
- Profile type checking performance for large proofs

### Module Organization
- Each stage corresponds to a separate Lean file
- Use namespaces to avoid name collisions (e.g., `DenyGuarantee.Permissions`)
- Export key definitions and theorems at module boundaries

## Success Metrics

### Technical Milestones
- [ ] All 9 stages implement and build successfully
- [ ] Key theorems proven: local soundness, global soundness, RG completeness  
- [ ] Zero `sorry` statements in final version
- [ ] At least 5 non-trivial examples completely verified
- [ ] Performance: all proofs check within reasonable time bounds

### Theoretical Contributions  
- [ ] First complete Lean 4 formalization of deny-guarantee reasoning
- [ ] Machine-verified soundness proof for dynamic concurrency
- [ ] Formal embedding of rely-guarantee into deny-guarantee
- [ ] Library of verified concurrent algorithms using fork/join

### Practical Impact
- [ ] Reusable library for concurrent program verification
- [ ] Educational resource for separation logic and concurrency
- [ ] Foundation for future extensions (distributed systems, weak memory models)
- [ ] Automation tools for common verification patterns

This plan provides a systematic roadmap for formalizing the complete deny-guarantee theory while maintaining incremental progress, testability, and clear success criteria at each stage.