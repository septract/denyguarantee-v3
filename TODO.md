# Deny-Guarantee Formalization TODO

**Based on**: `notes/formalization_plan_2025-07-30.md`  
**Project**: Lean 4 formalization of deny-guarantee reasoning theory

## High-Level Progress Overview

### ✅ Stage 1: Mathematical Foundations
**Status**: COMPLETED  
**File**: `DenyguaranteeV3/Foundation.lean`  
- [x] Define basic types (Vars, Vals, States, ThreadIDs)
- [x] Define Actions as single-variable state transitions  
- [x] Define expression and command syntax (Expr, BExpr, Stmt)
- [x] Implement evaluation functions with error handling
- [x] Add action-state conversion functions
- [x] Include error statement for motivating example
- [x] Add proper paper references and documentation

### ✅ Stage 2: Permission System  
**Status**: COMPLETED  
**File**: `DenyguaranteeV3/Permissions.lean`  
- [x] Define fractional permission type (FractionDG)
- [x] Implement permission addition operation ⊞ 
- [x] Define permission maps (PermDG = Actions → FractionDG)
- [x] Implement permission inverse operation
- [x] Define algebraic properties (commutativity, associativity, cancellativity) [theorem statements with sorry]
- [x] Define rely-guarantee extraction function
- [x] Define extraction properties [theorem statements with sorry]

### ✅ Stage 3: Assertion Language and Semantics
**Status**: COMPLETED  
**File**: `DenyguaranteeV3/Assertions.lean`  
- [x] Define assertion syntax (bool, perm, thread, star, wand, exists)
- [x] Define thread queues as finite partial maps
- [x] Implement assertion semantics over (σ, pr, γ) triples
- [x] Define precise predicates
- [x] Define magic wand adjunction property [theorem statement with sorry]
- [x] Define stability predicate
- [x] Define separating conjunction properties [theorem statements with sorry]

### ✅ Stage 4: Operational Semantics
**Status**: COMPLETED  
**File**: `DenyguaranteeV3/Semantics.lean`  
- [x] Define local configurations and transition labels
- [x] Define local transition relation with fork/join effects
- [x] Define global thread pools and configurations
- [x] Define global transition system with synchronization
- [x] Prove basic properties (progress, preservation) [theorem statements with sorry]
- [x] Define error states and error-freedom conditions

### 🔄 Stage 4.5: Annotated Commands
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/AnnotatedSyntax.lean` (to be created)  
- [ ] Define annotated command syntax (AStmt) with assertions
- [ ] Define erasure function from annotated to plain syntax
- [ ] Prove erasure preserves operational semantics
- [ ] Update proof rules to work with annotated syntax

### 🔄 Stage 5: Proof Rules and Inference System
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/ProofRules.lean` (to be created)  
- [ ] Define well-formed commands predicate
- [ ] Define Hoare triple judgment
- [ ] Implement core proof rules (assign, fork, join, frame)
- [ ] Define auxiliary predicates (allowed, stable)
- [ ] Implement derived rules for sequence, conditionals, loops
- [ ] Develop decision procedures where possible

### 🔄 Stage 6: Soundness Theorems
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/Soundness.lean` (to be created)  
- [ ] Define semantic validity
- [ ] Prove local soundness theorem
- [ ] Prove global soundness for complete programs
- [ ] Handle edge cases (resource leaks, deadlocks, permission violations)
- [ ] Prove adequacy results

### 🔄 Stage 7: Rely-Guarantee Embedding
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/RelyGuarantee.lean` (to be created)  
- [ ] Define traditional rely-guarantee judgments
- [ ] Implement embedding function from RG to DG
- [ ] Prove completeness theorem (every RG proof translates to DG)
- [ ] Show embedding preserves semantic meaning
- [ ] Demonstrate with classic rely-guarantee examples

### 🔄 Stage 8: Examples and Case Studies
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/Examples.lean` (to be created)  
- [ ] Formalize motivating example from paper (Figure 1)
- [ ] Prove correctness using deny-guarantee rules
- [ ] Implement producer-consumer with dynamic threads
- [ ] Implement parallel merge sort with fork/join
- [ ] Show examples that traditional rely-guarantee cannot handle
- [ ] Demonstrate compositional reasoning about nested fork/join

### 🔄 Stage 9: Integration and Extensions
**Status**: NOT STARTED  
**File**: `DenyguaranteeV3/Extensions.lean` (to be created)  
- [ ] Update root module imports
- [ ] Verify complete build succeeds
- [ ] Implement memory allocation/deallocation extensions
- [ ] Develop automation tactics (split_permissions, check_stable, frame)
- [ ] Create comprehensive API documentation
- [ ] Write tutorial examples with detailed proofs

## Dependencies and Critical Path

**Current Stage**: Ready to begin Stage 4.5 (Annotated Commands)  

**Critical Dependencies**:
- Stage 3 requires Stages 1-2 ✅→✅
- Stage 4 requires Stages 1-3 ✅→✅→✅→✅
- Stage 4.5 requires Stage 1 ✅
- Stage 5 requires Stages 4 and 4.5
- Stages 6-8 all require Stage 5
- Stage 9 integrates everything

**Parallel Opportunities**:
- Stages 6-7 can be developed in parallel after Stage 5
- Stage 4.5 can be developed in parallel with Stages 2-3
- Documentation can be written concurrently

## Success Metrics

### Technical Milestones
- [x] Stage 1 complete and building successfully
- [x] Stage 2 complete and building successfully  
- [x] Stage 3 complete and building successfully
- [ ] Key theorems proven: local soundness, global soundness, RG completeness  
- [x] Zero `sorry` statements in Stage 1 (complete implementation)
- [ ] At least 5 non-trivial examples completely verified
- [ ] Performance: all proofs check within reasonable time bounds

### Current Status: 4/9 stages complete (44%)

**Next Priority**: Begin Stage 4.5 - Annotated Commands