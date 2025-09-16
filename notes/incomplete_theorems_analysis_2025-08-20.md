# Incomplete Theorems Analysis and Difficulty Ranking

*Generated: 2025-08-20*  
**⚠️ SUPERSEDED** - See `completion_status_update_2025-09-15.md` for current status  
**MAJOR UPDATE**: Core permission algebra now 100% complete with full associativity proofs

This document analyzes all incomplete theorems (marked with `sorry`) in the deny-guarantee formalization project and ranks them by estimated difficulty and complexity.

## Summary

**UPDATED 2025-08-25 after completing theorem audit and cleanup:**

Total incomplete theorems: 10 (down from 21 → 17 → 14 → 13 → 10)
- Foundation.lean: 0 ✅ (both RBMap theorems completed)
- Permissions.lean: 3 (core algebra theorems: perm_add_assoc, extract_rg properties)
- Assertions.lean: 4 (separation logic: wand_adjunction, permission_subtraction, full_implies_perm, permission_splitting)
- Semantics.lean: 3 (operational semantics: well_formed definition, progress, preservation)
- AnnotatedSyntax.lean: 2 (commented out, low priority)

**Note**: The count reflects actual `sorry` statements. Safety predicates (permission_safe, race_free, deadlock_free) and error_freedom theorem have been converted to TODO comments as they require substantial future implementation work.

**Recent Progress (2025-08-25):**

***Phase 3: Theorem Audit and Cleanup (completed today)***
- ✅ **Audit completion** - All questionable theorems investigated and resolved
- ✅ **Progress theorem fix** - Added well-formedness hypothesis for mathematical soundness
- ✅ **Trivial theorem removal** - Eliminated meaningless `local_soundness` placeholder
- ✅ **Safety predicate cleanup** - Converted undefined predicates to proper TODO comments
- ✅ **Well-formedness theorem validation** - Confirmed `add_preserves_wf` and `inv_preserves_wf` are essential

**Recent Progress (Previous phases):**

***Phase 1: Finmap Refactor (completed)***
- ✅ `rbmap_find_insert` - COMPLETED with proven String comparison properties
- ✅ `rbmap_find_insert_ne` - COMPLETED, enables state operations
- ✅ `perm_add_cancel` - COMPLETED, foundational permission algebra cancellation property
- ✅ `finmap_keys_empty_iff_empty` - COMPLETED with structural induction proof
- ✅ `thread_queues_union_comm` - COMPLETED using Finmap.union_comm_of_disjoint
- ✅ `star_emp_left` - COMPLETED using finmap_keys_empty_iff_empty lemma
- ✅ `star_emp_right` - COMPLETED using finmap_keys_empty_iff_empty lemma

***Phase 2: Core Separation Logic Theorems (NEW - completed today)***
- ✅ `frame_rule` - COMPLETED, fundamental separation logic reasoning principle
- ✅ `star_mono` - COMPLETED, monotonicity of separating conjunction
- ✅ `perm_precise` - COMPLETED, permission assertions uniquely determine resources
- ❌ `thread_precise` - REMOVED: not required by deny-guarantee technical report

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

### ✅ 8. **Assertions.lean:339** - `frame_rule` - COMPLETED
```lean
theorem frame_rule (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ Q) →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P R) → satisfies σ pr γ (Assertion.star Q R))
```
**Status**: ✅ COMPLETED - Frame rule for separation logic
**Strategy Used**: Resource decomposition with same split, apply implication P → Q
**Impact**: Fundamental separation logic reasoning principle enabling local reasoning
**Priority**: HIGH (essential for deny-guarantee modular verification)

### ✅ 9. **Assertions.lean:353** - `star_mono` - COMPLETED
```lean
theorem star_mono (P P' Q Q' : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ P') →
  (∀ σ pr γ, satisfies σ pr γ Q → satisfies σ pr γ Q') →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ (Assertion.star P' Q'))
```
**Status**: ✅ COMPLETED - Monotonicity of separating conjunction
**Strategy Used**: Resource decomposition, apply implications to each component separately
**Impact**: Essential for reasoning about assertion strengthening in separation logic
**Priority**: MEDIUM (useful for deny-guarantee assertion refinement)

### ❌ 10. **Assertions.lean:541** - `thread_precise` - REMOVED
```lean
-- REMOVED: thread_precise theorem  
-- Not required by deny-guarantee technical report
```
**Status**: ❌ REMOVED - Analysis showed thread assertions are not required to be precise per paper
**Resolution**: Paper analysis revealed:
1. Technical report never claims Thread assertions are precise
2. Only preconditions in fork rules require precision (P1 precise)  
3. Isabelle/HOL uses compound assertions: `a-FThread v Q ≡ a-Full v ∗∗ a-Thread (λs. s v) Q`
4. Our thread semantics match paper exactly: `Thread(E, P) ⇐⇒ γ = [[[E]]σ 7→ P]`
**Impact**: Eliminates incorrect theorem, aligns formalization with paper requirements

### ✅ 11. **Assertions.lean:555** - `perm_precise` - COMPLETED
```lean
theorem perm_precise (pr : PermDG) :
  isPrecise (Assertion.perm pr)
```
**Status**: ✅ COMPLETED - Permission assertions are precise predicates  
**Strategy Used**: Direct proof showing pr₁ = pr₂ and γ₁ = γ₂ from permission semantics
**Impact**: Confirms permission assertions uniquely determine resources (both pr and γ)
**Priority**: MEDIUM (precision properties enable strong reasoning)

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

### Phase 3: Separation Logic - CORE COMPLETED ✅✅  
1. ✅ `star_emp_left` and `star_emp_right` - COMPLETED (identity properties)
2. ✅ `frame_rule` and `star_mono` - COMPLETED (fundamental reasoning rules)  
3. ✅ `perm_precise` - COMPLETED (precision characterization)
4. ❌ `thread_precise` - REMOVED (not required by paper)
5. `wand_adjunction` - Most complex logical property (remaining)
6. `star_assoc` - Depends on `perm_add_assoc` (remaining)

### Phase 4: Operational Semantics (VERY HARD - 6+ weeks, reduced from 8+)
1. Define `well_formed` (research required)
2. `step_deterministic` and `config_step_preserves_wf`
3. `step_progress`
4. Safety properties (`permission_safe`, `race_free`, `deadlock_free`)

### Phase 5: Rely-Guarantee Integration (HARD - 3-4 weeks)
1. `extract_rg_compose` and `extract_rg_sound`
2. Complete deny-guarantee reasoning system

## Notes

- **Total estimated effort**: 3-6 months for complete formalization (reduced from 6-12 due to substantial progress)
- **Critical path**: Foundation → Algebra → Separation Logic → Semantics
- **Research components**: Phase 4 requires substantial mathematical development
- **Dependencies**: Many theorems depend on earlier phases being complete

**Major Milestones Achieved (2025-08-25):**

***Phase 1 (Finmap Refactor):*** Successfully migrated ThreadQueues from List to Finmap representation, achieving mathematical correctness matching the paper's specification as finite partial functions.

***Phase 2 (Core Separation Logic):*** Completed fundamental separation logic infrastructure:
- Frame rule (modular reasoning principle) 
- Monotonicity (assertion strengthening)
- Permission precision (resource uniqueness)
- Identified theoretical issue with thread assertion precision

**Current Status:** 
- Foundation: ✅ COMPLETE
- Core algebra: ✅ Largely complete (missing `perm_add_assoc`)
- Separation logic core: ✅✅ MAJOR PROGRESS - 4 theorems completed, essential reasoning infrastructure in place
- Next targets: `wand_adjunction`, `star_assoc` (depends on algebra completion)

This analysis provides a roadmap for systematic completion of the deny-guarantee formalization, prioritizing foundational components that enable higher-level reasoning.

---

## Current Priority Order (Updated 2025-08-25)

Based on the completed theorem audit and current state of the formalization, here is the recommended priority order for proving the remaining 10 theorems:

### **IMMEDIATE PRIORITY (Complete Core Theory)**

**1. `star_assoc` (Assertions.lean:309)** - **HIGHEST PRIORITY**
- **Why first**: Core separation logic property, enables associative reasoning
- **Difficulty**: MEDIUM (6-8 hours)
- **Blocks**: Advanced separation logic reasoning, compositional verification
- **Strategy**: Resource splitting with permission algebra properties

**2. `wand_adjunction` (Assertions.lean:226)** - **HIGH PRIORITY** 
- **Why second**: Fundamental magic wand property, enables logical reasoning
- **Difficulty**: HARD (15-20 hours)  
- **Blocks**: Magic wand reasoning, frame rule applications
- **Strategy**: Complex resource manipulation, bi-directional proof

### **FOUNDATIONAL ALGEBRA (Essential Infrastructure)**

**3. `perm_add_assoc` (Permissions.lean:141)** - **HIGH PRIORITY**
- **Why third**: Core algebraic property, enables complex permission reasoning
- **Difficulty**: HARD (10-15 hours)
- **Blocks**: Advanced permission splitting, algebraic proofs
- **Strategy**: Exhaustive case analysis (64 cases), requires mathematical rigor

**4. `permission_subtraction` (Assertions.lean:236)** - **MEDIUM PRIORITY**
- **Why fourth**: Lemma 4 from technical report, enables permission decomposition  
- **Difficulty**: MEDIUM-HARD (8-12 hours)
- **Blocks**: `full_implies_perm` proof completion
- **Strategy**: Precise predicate properties, magic wand semantics

### **OPERATIONAL SEMANTICS FOUNDATION**

**5. `well_formed` definition (Semantics.lean:374)** - **CRITICAL but DEFER**
- **Why defer**: Requires research-level work to define invariants correctly
- **Difficulty**: VERY HARD (20+ hours)
- **Blocks**: All operational semantics properties
- **Strategy**: Study technical report for invariant requirements

**6. `progress` theorem (Semantics.lean:381)** - **HIGH PRIORITY** (after well_formed)
- **Why important**: Shows operational semantics is live (well-formed configs progress)
- **Difficulty**: HARD (12-18 hours) 
- **Blocks**: Operational semantics completeness
- **Dependencies**: `well_formed` definition

**7. `preservation` theorem (Semantics.lean:390)** - **HIGH PRIORITY** (after well_formed)
- **Why important**: Shows well-formedness is preserved by transitions
- **Difficulty**: HARD (10-15 hours)
- **Blocks**: Operational semantics soundness  
- **Dependencies**: `well_formed` definition

### **SPECIALIZED THEOREMS**

**8. `full_implies_perm` (Assertions.lean:498)** - **MEDIUM PRIORITY**
- **Why lower**: Derived theorem, depends on `permission_subtraction`
- **Difficulty**: MEDIUM (6-8 hours)
- **Dependencies**: `permission_subtraction` completion
- **Strategy**: Use Lemma 4 properties

**9. `permission_splitting` (Assertions.lean:543)** - **MEDIUM PRIORITY** 
- **Why lower**: Lemma 3, but requires precise predicate theory
- **Difficulty**: MEDIUM-HARD (8-12 hours)
- **Dependencies**: Precision properties, magic wand reasoning
- **Strategy**: Verify against technical report specification

### **RELY-GUARANTEE INTEGRATION**

**10. `extract_rg_compatible` (Permissions.lean:532)** - **MEDIUM PRIORITY**
- **Why later**: Rely-guarantee integration, complex but not blocking core theory
- **Difficulty**: HARD (12-18 hours)
- **Blocks**: Complete deny-guarantee reasoning
- **Strategy**: Extract function analysis, permission composition

**11. `extract_rg_sound` (Permissions.lean:538)** - **MEDIUM PRIORITY**
- **Why later**: Soundness property for extraction
- **Difficulty**: HARD (8-12 hours)
- **Dependencies**: `extract_rg_compatible`
- **Strategy**: Show guarantee actions require non-empty permissions

### **RECOMMENDED NEXT STEPS**

**Phase 4A: Complete Core Separation Logic (1-2 weeks)**
1. Prove `star_assoc` first - enables associative reasoning
2. Attempt `wand_adjunction` - most complex but fundamental

**Phase 4B: Strengthen Permission Algebra (1-2 weeks)** 
3. Prove `perm_add_assoc` - requires substantial case analysis
4. Complete `permission_subtraction` - enables derived theorems

**Phase 4C: Research Operational Semantics (2-4 weeks)**
5. Define `well_formed` properly - research component
6. Prove operational semantics properties - depends on well-formedness

**Phase 4D: Complete System (1-2 weeks)**
7. Finish remaining derived and specialized theorems

**Total Estimated Effort**: 2-3 months for remaining theorems (down from 6 months due to substantial progress)

**Critical Success Factors**:
- Start with separation logic (`star_assoc`) - builds momentum and enables reasoning
- Research `well_formed` definition carefully - get this right to unblock semantics
- Focus on one theorem at a time - avoid context switching between difficult proofs