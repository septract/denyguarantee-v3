# Incomplete Proofs Analysis - Deny-Guarantee Formalization

**Date**: 2025-07-31  
**Status**: ⚠️ **OUTDATED** - See `incomplete_theorems_analysis_2025-08-20.md` for current status  
**Update**: Major progress made through 2025-08-25 with Finmap refactor completion

**Original Status**: 17 incomplete proofs across Stages 2-3  
**Current Status**: Many key proofs completed, see updated analysis for current roadmap

## TODO List

- [ ] **Batch 1**: Permission System Algebra (5 proofs) - PRIORITY HIGH
- [ ] **Batch 2**: Permission Extraction Properties (2 proofs) - PRIORITY HIGH  
- [ ] **Batch 3**: Permission Well-formedness (2 proofs) - PRIORITY MEDIUM
- [ ] **Batch 4**: Separating Conjunction Properties (3 proofs) - PRIORITY HIGH
- [ ] **Batch 5**: Frame Rule and Monotonicity (2 proofs) - PRIORITY MEDIUM
- [ ] **Batch 6**: Unit Element Properties (2 proofs) - PRIORITY MEDIUM
- [ ] **Batch 7**: Precision and Advanced Properties (3 proofs) - PRIORITY MEDIUM

## Overview

After completing Stage 3 (Assertion Language and Semantics), we have 17 incomplete proofs marked with `sorry` across the permission system and assertion semantics. These must be completed before advancing to Stage 4 (Operational Semantics) per CLAUDE.md guidelines.

**Distribution**:
- **Permissions.lean**: 9 proofs (Batches 1-3)
- **Assertions.lean**: 8 proofs (Batches 4-7)

## Detailed Breakdown

### **Batch 1: Permission System Algebra (5 proofs)**
**File**: `DenyguaranteeV3/Permissions.lean`  
**Focus**: Core algebraic properties of fractional permissions  
**Difficulty**: Medium  
**Dependencies**: None (foundational)

1. **`perm_add_comm`** (line 102)
   ```lean
   theorem perm_add_comm (x y : FractionDG) : x ⊞ y = y ⊞ x := sorry
   ```
   - **Goal**: Prove commutativity of permission addition
   - **Strategy**: Case analysis on `FractionDG` constructors

2. **`perm_add_assoc`** (lines 105-107)
   ```lean
   theorem perm_add_assoc (x y z : FractionDG) : 
     ∀ xy yz, x ⊞ y = some xy → y ⊞ z = some yz → 
       xy ⊞ z = x ⊞ yz := sorry
   ```
   - **Goal**: Prove associativity of permission addition
   - **Strategy**: Case analysis with careful handling of `Option` types

3. **`perm_add_empty`** (line 110)
   ```lean
   theorem perm_add_empty (x : FractionDG) : x ⊞ FractionDG.empty = some x := sorry
   ```
   - **Goal**: Prove empty is right unit element
   - **Strategy**: Unfold definition of `⊞` for empty case

4. **`perm_add_cancel`** (lines 113-114)
   ```lean
   theorem perm_add_cancel (x y z : FractionDG) : 
     x ⊞ z = y ⊞ z → x = y := sorry
   ```
   - **Goal**: Prove cancellativity property
   - **Strategy**: Case analysis, use rational arithmetic for deny/guar cases

5. **`perm_inv_involutive`** (line 117)
   ```lean
   theorem perm_inv_involutive (x : FractionDG) : x.inv.inv = x := sorry
   ```
   - **Goal**: Prove inverse is involutive
   - **Strategy**: Case analysis on constructors, arithmetic for fractional cases

### **Batch 2: Permission Extraction Properties (2 proofs)**
**File**: `DenyguaranteeV3/Permissions.lean`  
**Focus**: Rely-guarantee extraction and composition  
**Difficulty**: Medium-Hard  
**Dependencies**: Batch 1 (uses permission addition properties)

6. **`extract_composition`** (lines 137-143)
   ```lean
   theorem extract_composition (pr₁ pr₂ : PermDG) (R₁ G₁ R₂ G₂ : Action → Prop) :
     extract_rg pr₁ = (R₁, G₁) → extract_rg pr₂ = (R₂, G₂) →
     let pr_combined : PermDG := fun a => (pr₁ a ⊞ pr₂ a).getD FractionDG.empty
     let (R, G) := extract_rg pr_combined
     (∀ x, R x → R₁ x ∧ R₂ x) ∧ (∀ x, G₁ x ∨ G₂ x → G x) := sorry
   ```
   - **Goal**: Show how extraction behaves under permission composition
   - **Strategy**: Unfold definitions, use Batch 1 properties

7. **`extract_soundness`** (lines 146-149)
   ```lean
   theorem extract_soundness (pr : PermDG) :
     let (R, G) := extract_rg pr
     (∀ a, ¬(R a ∧ G a)) → -- Well-formed condition (disjoint)
     ∀ a, G a → pr a ≠ FractionDG.empty := sorry
   ```
   - **Goal**: Extraction preserves traditional rely-guarantee semantics
   - **Strategy**: Analyze extraction definition, use disjointness

### **Batch 3: Permission Well-formedness (2 proofs)**
**File**: `DenyguaranteeV3/Permissions.lean`  
**Focus**: Well-formedness preservation  
**Difficulty**: Easy-Medium  
**Dependencies**: Batch 1 (uses addition and inverse operations)

8. **`add_preserves_wf`** (lines 194-195)
   ```lean
   theorem add_preserves_wf (x y : FractionDG) : 
     x.wf → y.wf → ∀ z, x ⊞ y = some z → z.wf := sorry
   ```
   - **Goal**: Addition preserves well-formedness
   - **Strategy**: Case analysis, check rational bounds are preserved

9. **`inv_preserves_wf`** (line 198)
   ```lean
   theorem inv_preserves_wf (x : FractionDG) : x.wf → x.inv.wf := sorry
   ```
   - **Goal**: Inverse preserves well-formedness
   - **Strategy**: Case analysis, arithmetic to show bounds preserved

### **Batch 4: Separating Conjunction Properties (3 proofs)**
**File**: `DenyguaranteeV3/Assertions.lean`  
**Focus**: Core separation logic properties  
**Difficulty**: Medium-Hard  
**Dependencies**: ThreadQueues operations, permission addition from Batch 1

10. **`star_comm`** (lines 218-220)
    ```lean
    theorem star_comm (P Q : Assertion) :
      ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) ↔ satisfies σ pr γ (Assertion.star Q P) := by
      sorry
    ```
    - **Goal**: Separating conjunction is commutative
    - **Strategy**: Unfold `satisfies` for star, use commutativity of ⊞ and ThreadQueues.union

11. **`star_assoc`** (lines 223-226)
    ```lean
    theorem star_assoc (P Q R : Assertion) :
      ∀ σ pr γ, satisfies σ pr γ (Assertion.star (Assertion.star P Q) R) ↔ 
                satisfies σ pr γ (Assertion.star P (Assertion.star Q R)) := by
      sorry
    ```
    - **Goal**: Separating conjunction is associative
    - **Strategy**: Unfold definitions, use associativity from Batch 1

12. **`wand_adjunction`** (lines 212-215)
    ```lean
    theorem wand_adjunction (P Q R : Assertion) :
      (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ R) ↔
      (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ (Assertion.wand Q R)) := by
      sorry
    ```
    - **Goal**: Magic wand adjunction property
    - **Strategy**: Key separation logic theorem, requires careful resource reasoning

### **Batch 5: Frame Rule and Monotonicity (2 proofs)**
**File**: `DenyguaranteeV3/Assertions.lean`  
**Focus**: Reasoning principles for modular verification  
**Difficulty**: Medium  
**Dependencies**: Batch 4 (separating conjunction properties)

13. **`frame_rule`** (lines 255-258)
    ```lean
    theorem frame_rule (P Q R : Assertion) :
      (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ Q) →
      (∀ σ pr γ, satisfies σ pr γ (Assertion.star P R) → satisfies σ pr γ (Assertion.star Q R)) := by
      sorry
    ```
    - **Goal**: Frame rule for modular reasoning
    - **Strategy**: Use star properties from Batch 4

14. **`star_mono`** (lines 261-265)
    ```lean
    theorem star_mono (P P' Q Q' : Assertion) :
      (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ P') →
      (∀ σ pr γ, satisfies σ pr γ Q → satisfies σ pr γ Q') →
      (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ (Assertion.star P' Q')) := by
      sorry
    ```
    - **Goal**: Monotonicity of separating conjunction
    - **Strategy**: Combine frame rule with star properties

### **Batch 6: Unit Element Properties (2 proofs)**
**File**: `DenyguaranteeV3/Assertions.lean`  
**Focus**: Empty assertion as unit for separating conjunction  
**Difficulty**: Medium  
**Dependencies**: Batch 4 (star properties), permission empty properties from Batch 1

15. **`star_emp_left`** (lines 270-272)
    ```lean
    theorem star_emp_left (P : Assertion) :
      ∀ σ pr γ, satisfies σ pr γ (Assertion.star Assertion.emp P) ↔ satisfies σ pr γ P := by
      sorry
    ```
    - **Goal**: Empty is left unit for star
    - **Strategy**: Unfold emp definition, use empty permission properties

16. **`star_emp_right`** (lines 275-277)
    ```lean
    theorem star_emp_right (P : Assertion) :
      ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Assertion.emp) ↔ satisfies σ pr γ P := by
      sorry
    ```
    - **Goal**: Empty is right unit for star
    - **Strategy**: Use commutativity from Batch 4 and left unit property

### **Batch 7: Precision and Advanced Properties (3 proofs)**
**File**: `DenyguaranteeV3/Assertions.lean`  
**Focus**: Precision properties and advanced semantic properties  
**Difficulty**: Medium-Hard  
**Dependencies**: All previous batches

17. **`full_implies_perm`** (lines 280-284)
    ```lean
    theorem full_implies_perm (pr : PermDG) :
      ∀ σ γ, satisfies σ (fun _ => FractionDG.full) γ Assertion.full → 
             ∃ (pr' : PermDG), (∀ a, pr a ⊞ pr' a = some FractionDG.full) ∧ 
                              satisfies σ pr γ (Assertion.perm pr) := by
      sorry
    ```
    - **Goal**: Full permission can be decomposed
    - **Strategy**: Construct complement permission, use permission arithmetic

18. **`thread_precise`** (lines 287-289)
    ```lean
    theorem thread_precise (E : Expr) (P : Assertion) :
      isPrecise (Assertion.thread E P) := by
      sorry
    ```
    - **Goal**: Thread assertions are precise
    - **Strategy**: Unfold isPrecise definition, show unique resource determination

19. **`perm_precise`** (lines 292-294)
    ```lean
    theorem perm_precise (pr : PermDG) :
      isPrecise (Assertion.perm pr) := by
      sorry
    ```
    - **Goal**: Permission assertions are precise
    - **Strategy**: Direct from definition - permission maps are determined uniquely

## Recommended Completion Order

1. **Batch 1** - Foundational algebra (no dependencies)
2. **Batch 3** - Simple well-formedness (builds confidence)
3. **Batch 2** - Permission extraction (uses Batch 1)
4. **Batch 4** - Core separation logic (hardest but most important)
5. **Batch 5** - Frame rule properties (uses Batch 4)
6. **Batch 6** - Unit properties (uses Batches 1 and 4)
7. **Batch 7** - Advanced properties (uses all previous)

## Success Criteria

- [ ] All 17 proofs completed with no `sorry` statements
- [ ] Full project builds successfully (`lake build`)
- [ ] All proofs are properly documented with proof strategy comments
- [ ] Cross-reference with paper to ensure mathematical accuracy

## Notes

- **Critical Path**: Batch 4 (separating conjunction) is the key bottleneck - most other proofs depend on it
- **Paper References**: Cross-reference definitions with technical report pages 11-13
- **Proof Strategy**: Start with case analysis on constructors, use unfold tactics liberally
- **Testing**: After each batch, run `lake build` to ensure no regressions

This analysis provides a clear roadmap for completing all outstanding proofs before advancing to Stage 4.