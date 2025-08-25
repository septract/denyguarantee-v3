# Incomplete Theorems Analysis and Difficulty Ranking

*Generated: 2025-08-20*

This document analyzes all incomplete theorems (marked with `sorry`) in the deny-guarantee formalization project and ranks them by estimated difficulty and complexity.

## Summary

**UPDATED 2025-08-25 after completing Finmap refactor:**

Total incomplete theorems: 17 (down from 21)
- Foundation.lean: 0 ✅ (both RBMap theorems completed)
- Permissions.lean: 3 ✅ (perm_add_cancel completed)
- Assertions.lean: 4 ✅ (4 major proofs completed in Finmap refactor)
- Semantics.lean: 7 (includes definition sorries)
- AnnotatedSyntax.lean: 2 (commented out)

**Recent Progress:**
- ✅ `rbmap_find_insert` - COMPLETED with proven String comparison properties
- ✅ `rbmap_find_insert_ne` - COMPLETED, enables state operations
- ✅ `perm_add_cancel` - COMPLETED, foundational permission algebra cancellation property
- ✅ `finmap_keys_empty_iff_empty` - COMPLETED with structural induction proof
- ✅ `thread_queues_union_comm` - COMPLETED using Finmap.union_comm_of_disjoint
- ✅ `star_emp_left` - COMPLETED using finmap_keys_empty_iff_empty lemma
- ✅ `star_emp_right` - COMPLETED using finmap_keys_empty_iff_empty lemma

## Difficulty Classification

### EASY (1-2 hours) - Foundational/Infrastructure
These require understanding existing APIs or simple structural proofs.

### MEDIUM (2-8 hours) - Mathematical Properties  
These require case analysis, algebraic reasoning, or moderate proof complexity.

### HARD (8-20 hours) - Complex Logical Properties
These require deep understanding of separation logic, complex case analysis, or novel proof techniques.

### VERY HARD (20+ hours) - Research-Level
These require substantial mathematical insight, potentially new proof techniques, or are currently beyond the project scope.

---

## EASY DIFFICULTY (2 remaining theorems)

### ✅ 1. **Foundation.lean:240** - `rbmap_find_insert` - COMPLETED
```lean
theorem rbmap_find_insert (σ : States) (x : Vars) (n : Vals) :
  (σ.insert x n).get? x = some n
```
**Status**: ✅ COMPLETED - Uses proven String comparison properties and TreeMap theorems

### ✅ 2. **Foundation.lean:248** - `rbmap_find_insert_ne` - COMPLETED
```lean
theorem rbmap_find_insert_ne (σ : States) (x y : Vars) (n : Vals) (h : x ≠ y) :
  (σ.insert x n).get? y = σ.get? y
```
**Status**: ✅ COMPLETED - Enables state operations foundation

### 3. **AnnotatedSyntax.lean:86** - `AStmt.erase_preserves_wf` (commented)
```lean
theorem AStmt.erase_preserves_wf (C : AStmt) :
  AStmt.wf C → Stmt.wf (AStmt.erase C)
```
**Difficulty**: EASY (2 hours)
**Description**: Well-formedness preservation under annotation erasure
**Strategy**: Structural induction on AStmt
**Dependencies**: Understanding of AStmt and Stmt definitions
**Priority**: LOW (currently commented out)

### 4. **AnnotatedSyntax.lean:164** - `DecidableEq AStmt` (commented)
```lean
instance : DecidableEq AStmt
```
**Difficulty**: EASY (1 hour)
**Description**: Decidable equality for annotated statements
**Strategy**: Use derive handler or manual structural equality
**Dependencies**: Understanding of AStmt structure
**Priority**: LOW (currently commented out)

---

## MEDIUM DIFFICULTY (7 remaining theorems)

### ✅ 5. **Permissions.lean:156-480** - `perm_add_cancel` - COMPLETED
```lean
theorem perm_add_cancel (x y z : FractionDG) :
  x.wf → y.wf → z.wf →
  ∀ (w : FractionDG), x ⊞ z = some w → y ⊞ z = some w → x = y
```
**Status**: ✅ COMPLETED - Left cancellation property for permission addition with exhaustive case analysis

### ✅ 6. **Assertions.lean:232** - `thread_queues_union_comm` - COMPLETED
```lean
lemma thread_queues_union_comm (γ₁ γ₂ : ThreadQueues) :
  ThreadQueues.union γ₁ γ₂ = ThreadQueues.union γ₂ γ₁
```
**Status**: ✅ COMPLETED - Uses Finmap.union_comm_of_disjoint with case analysis on disjointness
**Strategy Used**: Finmap representation enabled direct use of Mathlib commutativity lemmas
**Impact**: Enables star_comm proof and other separation logic properties

### 7. **Assertions.lean:291** - `star_assoc`
```lean
theorem star_assoc (P Q R : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P (Assertion.star Q R)) ↔ 
            satisfies σ pr γ (Assertion.star (Assertion.star P Q) R)
```
**Difficulty**: MEDIUM (6-8 hours)
**Description**: Separating conjunction associativity
**Strategy**: Resource splitting, use permission addition properties
**Dependencies**: Permission algebra, resource reasoning
**Priority**: HIGH (core separation logic property)

### 8. **Assertions.lean:335** - `frame_rule`
```lean
theorem frame_rule (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ Q) →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P R) → satisfies σ pr γ (Assertion.star Q R))
```
**Difficulty**: MEDIUM (4-6 hours)
**Description**: Frame rule for separation logic
**Strategy**: Resource frame preservation, use star definition
**Dependencies**: Separating conjunction properties
**Priority**: HIGH (fundamental separation logic rule)

### 9. **Assertions.lean:342** - `star_mono`
```lean
theorem star_mono (P P' Q Q' : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ P') →
  (∀ σ pr γ, satisfies σ pr γ Q → satisfies σ pr γ Q') →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ (Assertion.star P' Q'))
```
**Difficulty**: MEDIUM (3-4 hours)
**Description**: Monotonicity of separating conjunction
**Strategy**: Apply implications to each component
**Dependencies**: Separating conjunction definition
**Priority**: MEDIUM (useful for reasoning)

### 10. **Assertions.lean:487** - `thread_precise`
```lean
theorem thread_precise (E : Expr) (P : Assertion) :
  isPrecise (Assertion.thread E P)
```
**Difficulty**: MEDIUM (4-6 hours)
**Description**: Thread assertions are precise predicates
**Strategy**: Show uniqueness of resource satisfaction
**Dependencies**: Understanding of isPrecise definition, thread semantics
**Priority**: MEDIUM (precision properties)

### 11. **Assertions.lean:492** - `perm_precise`
```lean
theorem perm_precise (pr : PermDG) :
  isPrecise (Assertion.perm pr)
```
**Difficulty**: MEDIUM (3-4 hours)
**Description**: Permission assertions are precise predicates
**Strategy**: Show permission uniqueness
**Dependencies**: isPrecise definition, permission semantics
**Priority**: MEDIUM (precision properties)

### ✅ 12. **Assertions.lean:363** - `star_emp_left` - COMPLETED
```lean
theorem star_emp_left (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star Assertion.emp P) ↔ satisfies σ pr γ P
```
**Status**: ✅ COMPLETED - Empty is left neutral for separating conjunction
**Strategy Used**: Resource splitting proof with finmap_keys_empty_iff_empty lemma
**Impact**: Fundamental separation logic identity property

### ✅ 13. **Assertions.lean:415** - `star_emp_right` - COMPLETED
```lean
theorem star_emp_right (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Assertion.emp) ↔ satisfies σ pr γ P
```
**Status**: ✅ COMPLETED - Empty is right neutral for separating conjunction
**Strategy Used**: Resource splitting proof with finmap_keys_empty_iff_empty lemma  
**Impact**: Fundamental separation logic identity property

### ✅ 14. **Assertions.lean:347** - `finmap_keys_empty_iff_empty` - COMPLETED
```lean
lemma finmap_keys_empty_iff_empty {α : Type*} {β : α → Type*} [DecidableEq α] (s : Finmap β) :
  s.keys = Finset.empty → s = ∅
```
**Status**: ✅ COMPLETED - Missing Mathlib lemma proved with structural induction
**Strategy Used**: Contraposition with case analysis on underlying list structure  
**Impact**: Enables proper handling of empty ThreadQueues in separation logic

### 15. **Semantics.lean:372** - `config_step_preserves_wf`
```lean
theorem config_step_preserves_wf (config₁ config₂ : GlobalConfig) :
  well_formed config₁ → config_step config₁ config₂ → well_formed config₂
```
**Difficulty**: MEDIUM (6-8 hours)
**Description**: Well-formedness preservation under operational semantics
**Strategy**: Case analysis on step types, show invariant preservation
**Dependencies**: well_formed definition, config_step definition
**Priority**: HIGH (operational semantics correctness)

---

## HARD DIFFICULTY (7 theorems)

### 13. **Permissions.lean:141** - `perm_add_assoc`
```lean
theorem perm_add_assoc (x y z : FractionDG) :
  ∀ xy yz, x ⊞ y = some xy → y ⊞ z = some yz → xy ⊞ z = x ⊞ yz
```
**Difficulty**: HARD (10-15 hours)
**Description**: Associativity of permission addition
**Strategy**: Exhaustive case analysis (4³ = 64 cases), rational arithmetic
**Dependencies**: Complete understanding of permission algebra
**Priority**: HIGH (foundational algebra property)

### 14. **Permissions.lean:250** - `extract_rg_compose`
```lean
theorem extract_rg_compose (pr₁ pr₂ : PermDG) :
  ∀ a, (pr₁ a ⊞ pr₂ a).isSome →
    let (R₁, G₁) := extract_rg pr₁
    let (R₂, G₂) := extract_rg pr₂  
    let pr_combined : PermDG := fun a => (pr₁ a ⊞ pr₂ a).getD FractionDG.empty
    let (R, G) := extract_rg pr_combined
    (∀ x, R x → R₁ x ∧ R₂ x) ∧ (∀ x, G₁ x ∨ G₂ x → G x)
```
**Difficulty**: HARD (12-18 hours)
**Description**: Rely-guarantee extraction respects composition
**Strategy**: Detailed analysis of extract_rg function, permission composition
**Dependencies**: extract_rg definition, permission composition properties
**Priority**: HIGH (core to deny-guarantee reasoning)

### 15. **Permissions.lean:256** - `extract_rg_sound`
```lean
theorem extract_rg_sound (pr : PermDG) :
  let (R, G) := extract_rg pr
  (∀ a, ¬(R a ∧ G a)) → ∀ a, G a → pr a ≠ FractionDG.empty
```
**Difficulty**: HARD (8-12 hours)
**Description**: Extracted rely-guarantee sets are well-formed
**Strategy**: Show guarantee actions require non-empty permissions
**Dependencies**: extract_rg definition, permission semantics
**Priority**: HIGH (soundness of extraction)

### 16. **Assertions.lean:229** - `wand_adjunction`
```lean
theorem wand_adjunction (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ R) ↔
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ (Assertion.wand Q R))
```
**Difficulty**: HARD (15-20 hours)
**Description**: Magic wand adjunction property
**Strategy**: Resource manipulation, complex logical reasoning
**Dependencies**: Separating conjunction, magic wand semantics
**Priority**: HIGH (fundamental separation logic property)

### 17. **Assertions.lean:482** - `full_precise`
```lean
theorem full_precise :
  ∀ σ γ, satisfies σ (fun _ => FractionDG.full) γ Assertion.full →
         ∃ (pr' : PermDG), (∀ a, pr a ⊞ pr' a = some FractionDG.full) ∧
                          satisfies σ pr γ (Assertion.perm pr)
```
**Difficulty**: HARD (8-12 hours)
**Description**: Full permission assertion precision
**Strategy**: Permission splitting, existence proof
**Dependencies**: Permission algebra, precision properties
**Priority**: MEDIUM (precision analysis)

### 18. **Semantics.lean:362** - `step_deterministic`
```lean
theorem step_deterministic (config config₁ config₂ : GlobalConfig) :
  config_step config config₁ → config_step config config₂ → config₁ = config₂
```
**Difficulty**: HARD (10-15 hours)
**Description**: Operational semantics is deterministic
**Strategy**: Case analysis on all step rules, show uniqueness
**Dependencies**: Complete config_step definition
**Priority**: HIGH (operational semantics properties)

### 19. **Semantics.lean:393** - `step_progress`
```lean
theorem step_progress (config : GlobalConfig) :
  well_formed config → (∃ config', config_step config config') ∨ final_config config
```
**Difficulty**: HARD (12-18 hours)
**Description**: Progress property - well-formed configs can step or are final
**Strategy**: Show non-final configs have available steps
**Dependencies**: well_formed definition, final_config definition
**Priority**: HIGH (operational semantics completeness)

---

## VERY HARD DIFFICULTY (4 definitions/theorems)

### 20. **Semantics.lean:365** - `well_formed` definition
```lean
def well_formed (config : GlobalConfig) : Prop := sorry
```
**Difficulty**: VERY HARD (20+ hours)
**Description**: Define well-formedness for global configurations
**Strategy**: Research-level work to determine invariants
**Dependencies**: Understanding of deny-guarantee semantics
**Priority**: CRITICAL (needed for all semantic properties)

### 21. **Semantics.lean:378** - `permission_safe` definition
```lean
def permission_safe (config : GlobalConfig) : Prop := sorry
```
**Difficulty**: VERY HARD (20+ hours)
**Description**: Define permission safety property
**Strategy**: Research-level work, likely involves permission invariants
**Dependencies**: well_formed definition, permission theory
**Priority**: HIGH (safety property)

### 22. **Semantics.lean:381** - `race_free` definition
```lean
def race_free (config : GlobalConfig) : Prop := sorry
```
**Difficulty**: VERY HARD (20+ hours)
**Description**: Define race freedom property
**Strategy**: Research-level work, involves concurrent access analysis
**Dependencies**: Operational semantics, permission system
**Priority**: HIGH (safety property)

### 23. **Semantics.lean:384** - `deadlock_free` definition
```lean
def deadlock_free (config : GlobalConfig) : Prop := sorry
```
**Difficulty**: VERY HARD (20+ hours)
**Description**: Define deadlock freedom property
**Strategy**: Research-level work, involves liveness analysis
**Dependencies**: Operational semantics, thread interaction
**Priority**: HIGH (liveness property)

---

## Recommended Implementation Order

### ✅ Phase 1: Infrastructure (EASY - COMPLETED)
1. ✅ `rbmap_find_insert` and `rbmap_find_insert_ne` - COMPLETED, state operations enabled
2. ✅ TreeMap integration complete (migrated from deprecated RBMap)
3. Optional: DecidableEq instances if needed

### ✅ Phase 2: Core Algebra - MAJOR PROGRESS ✅
1. ✅ `perm_add_cancel` - COMPLETED (cancellation property)
2. ✅ `thread_queues_union_comm` - COMPLETED (commutativity enabled by Finmap)
3. ✅ `finmap_keys_empty_iff_empty` - COMPLETED (missing Mathlib lemma)
4. `star_assoc` - **NEXT TARGET** (core separation logic)
5. `perm_add_assoc` - Most complex algebraic property

### Phase 3: Separation Logic - FOUNDATION COMPLETED ✅  
1. ✅ `star_emp_left` and `star_emp_right` - COMPLETED (identity properties)
2. `frame_rule` and `star_mono` - **NEXT TARGETS** (fundamental rules)
3. `wand_adjunction` - Most complex logical property
4. Precision properties (`thread_precise`, `perm_precise`, `full_precise`)

### Phase 4: Operational Semantics (VERY HARD - 8+ weeks)
1. Define `well_formed` (research required)
2. `step_deterministic` and `config_step_preserves_wf`
3. `step_progress`
4. Safety properties (`permission_safe`, `race_free`, `deadlock_free`)

### Phase 5: Rely-Guarantee Integration (HARD - 3-4 weeks)
1. `extract_rg_compose` and `extract_rg_sound`
2. Complete deny-guarantee reasoning system

## Notes

- **Total estimated effort**: 4-8 months for complete formalization (reduced from 6-12 due to progress)
- **Critical path**: Foundation → Algebra → Separation Logic → Semantics
- **Research components**: Phase 4 requires substantial mathematical development
- **Dependencies**: Many theorems depend on earlier phases being complete

**Major Milestone Achieved (2025-08-25):**
The Finmap refactor has successfully completed Phase 2 foundations and key Phase 3 identity properties. The migration from List to Finmap representation was crucial for mathematical correctness and enabled several proofs that were previously impossible. ThreadQueues now properly match the paper's specification as finite partial functions.

**Current Status:** 
- Foundation and core algebra: ✅ Largely complete
- Separation logic foundations: ✅ Identity properties complete  
- Next targets: `star_assoc`, `frame_rule`, `star_mono`

This analysis provides a roadmap for systematic completion of the deny-guarantee formalization, prioritizing foundational components that enable higher-level reasoning.