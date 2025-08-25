import DenyguaranteeV3.Foundation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Plausible

/-
# Permission System for Deny-Guarantee Reasoning

This module implements the fractional deny-guarantee permission algebra, following the development in:

- Dodds, M., Feng, X., Parkinson, M., Vafeiadis, V. (2009).
  "Deny-Guarantee Reasoning". ESOP 2009.
- Technical Report UCAM-CL-TR-736.

## Paper References

This corresponds to the permission system presented in:
- Section 3.2 "Deny-Guarantee Permissions" (main paper, page 7-8)
- Section 4.1 "Permission Algebra" (technical report, page 8-10)
-/

-- Fractional Permission Type
-- Paper: "π ∈ (0,1)" for fractional permissions (tech report, page 8)

/-- Fractional deny-guarantee permissions - corresponds to Figure 2 in the paper
    We use a simplified representation to avoid complex proof obligations during construction -/
inductive FractionDG where
  | empty : FractionDG                    -- 0 permission
  | full : FractionDG                     -- 1 (full) permission
  | deny : Rat → FractionDG               -- Deny π permission (0 < π < 1)
  | guar : Rat → FractionDG               -- Guarantee π permission (0 < π < 1)
  deriving Repr

/-- Well-formedness predicate for FractionDG -/
def FractionDG.wf : FractionDG → Prop
  | empty => True
  | full => True
  | deny π => 0 < π ∧ π < 1
  | guar π => 0 < π ∧ π < 1

/-- Check if permission is empty (0) -/
def FractionDG.isEmpty : FractionDG → Bool
  | empty => true
  | _ => false

/-- Check if permission is full (1) -/
def FractionDG.isFull : FractionDG → Bool
  | full => true
  | _ => false

/-- Check if permission is deny -/
def FractionDG.isDeny : FractionDG → Bool
  | deny _ => true
  | _ => false

-- Permission Addition Operation
-- Paper: "⊕" operation for combining permissions (tech report, page 8)

/-- Permission addition operation ⊕ - corresponds to Definition 3.1 in the paper -/
-- Helper function to handle fraction addition
def FractionDG.add : FractionDG → FractionDG → Option FractionDG
  | empty, x => some x
  | x, empty => some x
  | deny π₁, deny π₂ =>
    let sum := π₁ + π₂
    if sum < 1 then some (deny sum)
    else if sum = 1 then some full
    else none
  | guar π₁, guar π₂ =>
    let sum := π₁ + π₂
    if sum < 1 then some (guar sum)
    else if sum = 1 then some full
    else none
  | full, _ => none  -- Cannot combine full with anything else
  | _, full => none  -- Cannot combine anything with full
  | deny _, guar _ => none  -- Cannot combine deny with guarantee
  | guar _, deny _ => none  -- Cannot combine guarantee with deny

-- Notation for permission addition
-- Using ⊞ instead of ⊕ to avoid conflict with Sum type
infixl:70 " ⊞ " => FractionDG.add

-- Permission Maps
-- Paper: "PermDG = Actions → FractionDG" (tech report, page 9)

/-- Permission maps assign fractional permissions to actions -/
def PermDG : Type := Action → FractionDG

-- EmptyCollection instance for function-based PermDG
instance : EmptyCollection PermDG := ⟨fun _ => FractionDG.empty⟩

-- Permission Inverse Operation
-- Paper: "inv(π) = 1-π" for fractional permissions (tech report, page 9)

/-- Permission inverse operation - corresponds to Definition 3.2 in the paper -/
def FractionDG.inv : FractionDG → FractionDG
  | empty => full
  | full => empty
  | deny π => guar (1 - π)
  | guar π => deny (1 - π)

-- Algebraic Properties (Theorem Statements Only)
-- Paper: Lemma 3.3 "Permission algebra properties" (tech report, page 9)

/-- Commutativity of permission addition -/
theorem perm_add_comm (x y : FractionDG) : x ⊞ y = y ⊞ x := by
  cases x with
  | empty =>
    cases y with
    | empty => rfl
    | full => rfl
    | deny _ => rfl
    | guar _ => rfl
  | full =>
    cases y with
    | empty => rfl
    | full => rfl
    | deny _ => rfl
    | guar _ => rfl
  | deny π₁ =>
    cases y with
    | empty => rfl
    | full => rfl
    | deny π₂ =>
      simp [FractionDG.add, add_comm π₁ π₂]
    | guar _ => rfl
  | guar π₁ =>
    cases y with
    | empty => rfl
    | full => rfl
    | deny _ => rfl
    | guar π₂ =>
      simp [FractionDG.add, add_comm π₁ π₂]


/-- Associativity of permission addition -/
theorem perm_add_assoc (x y z : FractionDG) :
  ∀ xy yz, x ⊞ y = some xy → y ⊞ z = some yz →
    xy ⊞ z = x ⊞ yz := by
  sorry
  -- This proof requires careful case analysis on all combinations
  -- of permission types and handling the conditional logic for sums.
  -- The key insight is that the result depends only on the total sum
  -- when all three permissions have the same type (all deny or all guar).

/-- Empty is right unit element for permission addition -/
theorem perm_add_empty (x : FractionDG) : x ⊞ FractionDG.empty = some x := by
  cases x with
  | empty => rfl
  | full => rfl
  | deny _ => rfl
  | guar _ => rfl

/-- Empty is left unit element for permission addition -/
theorem perm_add_empty_left (x : FractionDG) : FractionDG.empty ⊞ x = some x := by
  -- This follows directly from commutativity and right identity
  rw [perm_add_comm]
  exact perm_add_empty x

/-- Cancellativity property - only holds when additions are defined and permissions are well-formed -/
theorem perm_add_cancel (x y z : FractionDG) :
  x.wf → y.wf → z.wf →
  ∀ (w : FractionDG), x ⊞ z = some w → y ⊞ z = some w → x = y := by
  intro hx_wf hy_wf hz_wf w Hx Hy
  cases z with
  | empty =>
    -- When z = empty, x ⊞ empty = some x and y ⊞ empty = some y
    rw [perm_add_empty x] at Hx
    rw [perm_add_empty y] at Hy
    injection Hx with hx
    injection Hy with hy
    rw [hx, hy]
  | full =>
    -- When z = full, only empty ⊞ full = some full
    cases x with
    | empty =>
      -- empty ⊞ full = some full
      simp [FractionDG.add] at Hx
      cases y with
      | empty => rfl  -- both are empty
      | full =>
        -- full ⊞ full = none, contradicts Hy : y ⊞ full = some w
        simp [FractionDG.add] at Hy
      | deny _ =>
        -- deny _ ⊞ full = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | guar _ =>
        -- guar _ ⊞ full = none, contradicts Hy
        simp [FractionDG.add] at Hy
    | full =>
      -- full ⊞ full = none, contradicts Hx : x ⊞ full = some w
      simp [FractionDG.add] at Hx
    | deny π₁ =>
      -- deny π₁ ⊞ full = none, contradicts Hx
      simp [FractionDG.add] at Hx
    | guar π₁ =>
      -- guar π₁ ⊞ full = none, contradicts Hx
      simp [FractionDG.add] at Hx
  | deny π =>
    -- When z = deny π, we know 0 < π < 1 from hz_wf
    -- Need to show x = y given x ⊞ deny π = some w and y ⊞ deny π = some w
    have π_wf : 0 < π ∧ π < 1 := hz_wf
    
    -- Case analysis on x
    cases x with
    | empty =>
      -- x = empty, so empty ⊞ deny π = some (deny π) = some w
      simp [FractionDG.add] at Hx
      -- Now case analysis on y
      cases y with
      | empty => rfl  -- both empty
      | full =>
        -- full ⊞ deny π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | deny π₂ =>
        -- deny π₂ ⊞ deny π could give some result, but not the same as empty ⊞ deny π
        simp [FractionDG.add] at Hy
        -- From Hx: w = deny π, from Hy: w comes from deny π₂ ⊞ deny π
        rw [← Hx] at Hy
        -- We need deny π₂ ⊞ deny π = some (deny π), which means π₂ + π < 1 and π₂ + π = π
        -- This implies π₂ = 0, but π₂ > 0 from hy_wf, contradiction
        have π₂_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
        split at Hy
        case isTrue h_sum_lt =>
          -- Case: π₂ + π < 1, so result is deny (π₂ + π)
          injection Hy with hy_eq
          -- We have deny π = deny (π₂ + π), so π = π₂ + π, so π₂ = 0
          -- But π₂ > 0 from well-formedness, contradiction
          have : π₂ + π = π := by injection hy_eq
          have : π₂ = 0 := by linarith
          linarith [π₂_wf.1]
        case isFalse h_not_lt =>
          split at Hy
          case isTrue h_eq_one =>
            -- Case: π₂ + π = 1, so result is full
            injection Hy with hy_eq
            -- We have deny π = full, which is impossible
            simp at hy_eq
          case isFalse =>
            -- Case: π₂ + π > 1, addition returns none
            simp at Hy
      | guar π₂ =>
        -- guar π₂ ⊞ deny π = none, contradicts Hy
        simp [FractionDG.add] at Hy
    | full =>
      -- full ⊞ deny π = none, contradicts Hx
      simp [FractionDG.add] at Hx
    | deny π₁ =>
      -- deny π₁ ⊞ deny π case - this is the interesting algebraic case
      simp [FractionDG.add] at Hx
      have π₁_wf : 0 < π₁ ∧ π₁ < 1 := hx_wf
      
      -- Case analysis on y
      cases y with
      | empty =>
        -- empty ⊞ deny π = some (deny π), but x ⊞ deny π gave a different result
        simp [FractionDG.add] at Hy
        rw [← Hy] at Hx
        -- From Hx, we have w from deny π₁ ⊞ deny π computation
        -- From Hy, we have w = deny π
        -- Need to show these are equal and derive contradiction unless π₁ = 0
        split at Hx
        case isTrue h_sum_lt =>
          injection Hx with hx_eq
          have : π₁ + π = π := by injection hx_eq
          have : π₁ = 0 := by linarith
          linarith [π₁_wf.1]
        case isFalse h_not_lt =>
          split at Hx
          case isTrue h_eq_one =>
            injection Hx with hx_eq
            simp at hx_eq
          case isFalse =>
            simp at Hx
      | full =>
        -- full ⊞ deny π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | deny π₂ =>
        -- deny π₂ ⊞ deny π case - both x and y have deny structure
        simp [FractionDG.add] at Hy
        have π₂_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
        
        -- Both additions must succeed and give the same result
        split at Hx <;> split at Hy
        case isTrue.isTrue h1_lt h2_lt =>
          -- Both π₁ + π < 1 and π₂ + π < 1, results are deny (π₁ + π) and deny (π₂ + π)
          injection Hx with hx_eq
          injection Hy with hy_eq
          -- deny (π₁ + π) = deny (π₂ + π), so π₁ + π = π₂ + π, so π₁ = π₂
          have h_eq_sums : π₁ + π = π₂ + π := by
            have : FractionDG.deny (π₁ + π) = FractionDG.deny (π₂ + π) := by
              rw [hx_eq, hy_eq]
            injection this
          have : π₁ = π₂ := by linarith [h_eq_sums]
          rw [this]
        case isTrue.isFalse h1_lt h2_not_lt =>
          split at Hy
          case isTrue h2_eq_one =>
            -- π₁ + π < 1 but π₂ + π = 1: results are deny (π₁ + π) and full
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- We have deny (π₁ + π) = full, which is impossible
            have : FractionDG.deny (π₁ + π) = FractionDG.full := by
              rw [hx_eq, hy_eq]
            simp at this
          case isFalse =>
            simp at Hy
        case isFalse.isTrue h1_not_lt h2_lt =>
          split at Hx
          case isTrue h1_eq_one =>
            -- π₁ + π = 1 but π₂ + π < 1: results are full and deny (π₂ + π)
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- We have full = deny (π₂ + π), which is impossible
            have : FractionDG.full = FractionDG.deny (π₂ + π) := by
              rw [hx_eq, hy_eq]
            simp at this
          case isFalse =>
            simp at Hx
        case isFalse.isFalse h1_not_lt h2_not_lt =>
          split at Hx <;> split at Hy
          case isTrue.isTrue h1_eq_one h2_eq_one =>
            -- Both π₁ + π = 1 and π₂ + π = 1, both results are full
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- full = full, so we need π₁ = π₂, which follows from π₁ + π = π₂ + π = 1
            have : π₁ + π = 1 := h1_eq_one
            have : π₂ + π = 1 := h2_eq_one
            have : π₁ = π₂ := by linarith
            rw [this]
          case isTrue.isFalse h1_eq_one h2_gt_one =>
            simp at Hy
          case isFalse.isTrue h1_gt_one h2_eq_one =>
            simp at Hx
          case isFalse.isFalse h1_gt_one h2_gt_one =>
            simp at Hx
      | guar π₂ =>
        -- guar π₂ ⊞ deny π = none, contradicts Hy
        simp [FractionDG.add] at Hy
    | guar π₁ =>
      -- guar π₁ ⊞ deny π = none, contradicts Hx
      simp [FractionDG.add] at Hx
  | guar π =>
    -- When z = guar π, symmetric to deny case - same structure with guar/deny swapped
    have π_wf : 0 < π ∧ π < 1 := hz_wf
    
    -- Case analysis on x
    cases x with
    | empty =>
      -- x = empty, so empty ⊞ guar π = some (guar π) = some w
      simp [FractionDG.add] at Hx
      -- Now case analysis on y
      cases y with
      | empty => rfl  -- both empty
      | full =>
        -- full ⊞ guar π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | deny π₂ =>
        -- deny π₂ ⊞ guar π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | guar π₂ =>
        -- guar π₂ ⊞ guar π could give some result, but not the same as empty ⊞ guar π
        simp [FractionDG.add] at Hy
        -- From Hx: w = guar π, from Hy: w comes from guar π₂ ⊞ guar π
        rw [← Hx] at Hy
        -- We need guar π₂ ⊞ guar π = some (guar π), which means π₂ + π < 1 and π₂ + π = π
        -- This implies π₂ = 0, but π₂ > 0 from hy_wf, contradiction
        have π₂_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
        split at Hy
        case isTrue h_sum_lt =>
          -- Case: π₂ + π < 1, so result is guar (π₂ + π)
          injection Hy with hy_eq
          -- We have guar π = guar (π₂ + π), so π = π₂ + π, so π₂ = 0
          -- But π₂ > 0 from well-formedness, contradiction
          have : π₂ + π = π := by injection hy_eq
          have : π₂ = 0 := by linarith
          linarith [π₂_wf.1]
        case isFalse h_not_lt =>
          split at Hy
          case isTrue h_eq_one =>
            -- Case: π₂ + π = 1, so result is full
            injection Hy with hy_eq
            -- We have guar π = full, which is impossible
            simp at hy_eq
          case isFalse =>
            -- Case: π₂ + π > 1, addition returns none
            simp at Hy
    | full =>
      -- full ⊞ guar π = none, contradicts Hx
      simp [FractionDG.add] at Hx
    | deny π₁ =>
      -- deny π₁ ⊞ guar π = none, contradicts Hx
      simp [FractionDG.add] at Hx
    | guar π₁ =>
      -- guar π₁ ⊞ guar π case - this is the interesting algebraic case
      simp [FractionDG.add] at Hx
      have π₁_wf : 0 < π₁ ∧ π₁ < 1 := hx_wf
      
      -- Case analysis on y
      cases y with
      | empty =>
        -- empty ⊞ guar π = some (guar π), but x ⊞ guar π gave a different result
        simp [FractionDG.add] at Hy
        rw [← Hy] at Hx
        -- From Hx, we have w from guar π₁ ⊞ guar π computation
        -- From Hy, we have w = guar π
        -- Need to show these are equal and derive contradiction unless π₁ = 0
        split at Hx
        case isTrue h_sum_lt =>
          injection Hx with hx_eq
          have : π₁ + π = π := by injection hx_eq
          have : π₁ = 0 := by linarith
          linarith [π₁_wf.1]
        case isFalse h_not_lt =>
          split at Hx
          case isTrue h_eq_one =>
            injection Hx with hx_eq
            simp at hx_eq
          case isFalse =>
            simp at Hx
      | full =>
        -- full ⊞ guar π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | deny π₂ =>
        -- deny π₂ ⊞ guar π = none, contradicts Hy
        simp [FractionDG.add] at Hy
      | guar π₂ =>
        -- guar π₂ ⊞ guar π case - both x and y have guar structure
        simp [FractionDG.add] at Hy
        have π₂_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
        
        -- Both additions must succeed and give the same result
        split at Hx <;> split at Hy
        case isTrue.isTrue h1_lt h2_lt =>
          -- Both π₁ + π < 1 and π₂ + π < 1, results are guar (π₁ + π) and guar (π₂ + π)
          injection Hx with hx_eq
          injection Hy with hy_eq
          -- guar (π₁ + π) = guar (π₂ + π), so π₁ + π = π₂ + π, so π₁ = π₂
          have h_eq_sums : π₁ + π = π₂ + π := by
            have : FractionDG.guar (π₁ + π) = FractionDG.guar (π₂ + π) := by
              rw [hx_eq, hy_eq]
            injection this
          have : π₁ = π₂ := by linarith [h_eq_sums]
          rw [this]
        case isTrue.isFalse h1_lt h2_not_lt =>
          split at Hy
          case isTrue h2_eq_one =>
            -- π₁ + π < 1 but π₂ + π = 1: results are guar (π₁ + π) and full
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- We have guar (π₁ + π) = full, which is impossible
            have : FractionDG.guar (π₁ + π) = FractionDG.full := by
              rw [hx_eq, hy_eq]
            simp at this
          case isFalse =>
            simp at Hy
        case isFalse.isTrue h1_not_lt h2_lt =>
          split at Hx
          case isTrue h1_eq_one =>
            -- π₁ + π = 1 but π₂ + π < 1: results are full and guar (π₂ + π)
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- We have full = guar (π₂ + π), which is impossible
            have : FractionDG.full = FractionDG.guar (π₂ + π) := by
              rw [hx_eq, hy_eq]
            simp at this
          case isFalse =>
            simp at Hx
        case isFalse.isFalse h1_not_lt h2_not_lt =>
          split at Hx <;> split at Hy
          case isTrue.isTrue h1_eq_one h2_eq_one =>
            -- Both π₁ + π = 1 and π₂ + π = 1, both results are full
            injection Hx with hx_eq
            injection Hy with hy_eq
            -- full = full, so we need π₁ = π₂, which follows from π₁ + π = π₂ + π = 1
            have : π₁ + π = 1 := h1_eq_one
            have : π₂ + π = 1 := h2_eq_one
            have : π₁ = π₂ := by linarith
            rw [this]
          case isTrue.isFalse h1_eq_one h2_gt_one =>
            simp at Hy
          case isFalse.isTrue h1_gt_one h2_eq_one =>
            simp at Hx
          case isFalse.isFalse h1_gt_one h2_gt_one =>
            simp at Hx

/-- Inverse property -/
theorem perm_inv_involutive (x : FractionDG) : x.inv.inv = x := by
  cases x with
  | empty => rfl
  | full => rfl
  | deny π =>
    simp only [FractionDG.inv]
    -- Need to show: deny (1 - (1 - π)) = deny π
    congr 1
    linarith
  | guar π =>
    simp only [FractionDG.inv]
    -- Need to show: guar (1 - (1 - π)) = guar π
    congr 1
    linarith

-- Rely-Guarantee Extraction (Using predicates for simplicity)
-- Paper: "Extract rely-guarantee sets from permissions" (tech report, page 10)

/-- Check if a permission allows guarantee actions -/
def FractionDG.isGuar : FractionDG → Bool
  | guar _ => true
  | _ => false

/-- Extract rely-guarantee sets from permission map - corresponds to Definition 3.4 -/
def extract_rg (pr : PermDG) : (Action → Prop) × (Action → Prop) :=
  let R : Action → Prop := fun a => pr a = FractionDG.empty ∨ (pr a).isGuar  -- Actions environment can do
  let G : Action → Prop := fun a => pr a = FractionDG.full ∨ (pr a).isGuar   -- Actions thread can do
  (R, G)

-- Properties of Rely-Guarantee Extraction (Theorem Statements Only)
-- Paper: Lemma 3.5 "Extraction properties" (tech report, page 10)

/-- Extraction respects permission combination -/
theorem extract_rg_compatible (pr₁ pr₂ : PermDG) :
  ∀ a, (pr₁ a ⊞ pr₂ a).isSome →
    let (R₁, G₁) := extract_rg pr₁
    let (R₂, G₂) := extract_rg pr₂
    let pr_combined : PermDG := fun a => (pr₁ a ⊞ pr₂ a).getD FractionDG.empty
    let (R, G) := extract_rg pr_combined
    (∀ x, R x → R₁ x ∧ R₂ x) ∧ (∀ x, G₁ x ∨ G₂ x → G x) := sorry

/-- Extraction preserves traditional rely-guarantee semantics -/
theorem extract_rg_sound (pr : PermDG) :
  let (R, G) := extract_rg pr
  (∀ a, ¬(R a ∧ G a)) → -- Well-formed condition (disjoint)
  ∀ a, G a → pr a ≠ FractionDG.empty := sorry

-- Additional Core Theorems from Technical Report

-- Lemma 3 (Permission splitting) - Technical Report page 8, line 545
-- Paper: "If P is precise, then P * Q ⊢ P * (Q -* (P * Q))"
-- NOTE: This theorem requires Assertion types, so it belongs in Assertions.lean

-- Helper Functions and Instances

/-- Decidable equality for FractionDG -/
instance : DecidableEq FractionDG := fun x y =>
  match x, y with
  | .empty, .empty => isTrue rfl
  | .full, .full => isTrue rfl
  | .deny π₁, .deny π₂ =>
    if h : π₁ = π₂ then
      isTrue (by rw [h])
    else
      isFalse (by intro eq; cases eq; exact h rfl)
  | .guar π₁, .guar π₂ =>
    if h : π₁ = π₂ then
      isTrue (by rw [h])
    else
      isFalse (by intro eq; cases eq; exact h rfl)
  | .empty, .deny _ | .deny _, .empty
  | .empty, .guar _ | .guar _, .empty
  | .empty, .full | .full, .empty
  | .full, .deny _ | .deny _, .full
  | .full, .guar _ | .guar _, .full
  | .deny _, .guar _ | .guar _, .deny _ => isFalse (by intro h; cases h)

instance : Inhabited FractionDG := ⟨FractionDG.empty⟩

/-- Decidable instance for well-formedness predicate -/
instance : DecidablePred FractionDG.wf := fun f =>
  match f with
  | .empty => isTrue True.intro
  | .full => isTrue True.intro
  | .deny π =>
    if h : 0 < π ∧ π < 1 then
      isTrue h
    else
      isFalse h
  | .guar π =>
    if h : 0 < π ∧ π < 1 then
      isTrue h
    else
      isFalse h

/-- Convert FractionDG to readable string -/
def FractionDG.toString : FractionDG → String
  | empty => "0"
  | full => "1"
  | deny π => s!"D({π})"
  | guar π => s!"G({π})"

instance : ToString FractionDG := ⟨FractionDG.toString⟩

-- Well-formedness preservation theorems
/-- Addition preserves well-formedness -/
-- This theorem is ESSENTIAL for the permission algebra. While addition is designed to preserve
-- well-formedness, this theorem provides the formal guarantee needed for soundness proofs.
-- The detailed case analysis is necessary because addition involves conditional logic for
-- fraction bounds, and the theorem must handle all cases (empty, full, deny, guar combinations).
theorem add_preserves_wf (x y : FractionDG) :
  x.wf → y.wf → ∀ z, x ⊞ y = some z → z.wf := by
  intro hx_wf hy_wf z h_add
  -- Case analysis on x and y to understand how addition worked
  cases x with
  | empty =>
    -- empty ⊞ y = some y, so z = y and y.wf holds
    simp [FractionDG.add] at h_add
    rw [←h_add]
    exact hy_wf
  | full =>
    -- full ⊞ y = none (impossible case)
    cases y with
    | empty =>
      simp [FractionDG.add] at h_add
      rw [←h_add]
      exact hx_wf
    | full => simp [FractionDG.add] at h_add
    | deny _ => simp [FractionDG.add] at h_add
    | guar _ => simp [FractionDG.add] at h_add
  | deny π₁ =>
    cases y with
    | empty =>
      simp [FractionDG.add] at h_add
      rw [←h_add]
      exact hx_wf
    | full => simp [FractionDG.add] at h_add
    | deny π₂ =>
      -- deny π₁ ⊞ deny π₂ case - need to show result is well-formed
      simp [FractionDG.add] at h_add
      -- h_add shows the conditional result, need to analyze cases
      have h1_wf : 0 < π₁ ∧ π₁ < 1 := hx_wf
      have h2_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
      -- Split on the conditions in the addition definition
      split at h_add
      case isTrue h_lt =>
        -- Case: π₁ + π₂ < 1, so z = deny (π₁ + π₂)
        injection h_add with h_eq
        rw [←h_eq]
        simp [FractionDG.wf]
        constructor
        · linarith [h1_wf.1, h2_wf.1]  -- 0 < π₁ + π₂
        · exact h_lt  -- π₁ + π₂ < 1
      case isFalse h_not_lt =>
        -- Case: π₁ + π₂ ≥ 1, need to handle second conditional
        split at h_add
        case isTrue h_eq_one =>
          -- Case: π₁ + π₂ = 1, so z = full
          injection h_add with h_eq
          rw [←h_eq]
          trivial  -- FractionDG.full.wf is always true
        case isFalse =>
          -- Case: π₁ + π₂ > 1, addition returns none (impossible)
          simp at h_add
    | guar _ => simp [FractionDG.add] at h_add
  | guar π₁ =>
    cases y with
    | empty =>
      simp [FractionDG.add] at h_add
      rw [←h_add]
      exact hx_wf
    | full => simp [FractionDG.add] at h_add
    | deny _ => simp [FractionDG.add] at h_add
    | guar π₂ =>
      -- guar π₁ ⊞ guar π₂ case - symmetric to deny case
      simp [FractionDG.add] at h_add
      -- h_add shows the conditional result, need to analyze cases
      have h1_wf : 0 < π₁ ∧ π₁ < 1 := hx_wf
      have h2_wf : 0 < π₂ ∧ π₂ < 1 := hy_wf
      -- Split on the conditions in the addition definition
      split at h_add
      case isTrue h_lt =>
        -- Case: π₁ + π₂ < 1, so z = guar (π₁ + π₂)
        injection h_add with h_eq
        rw [←h_eq]
        simp [FractionDG.wf]
        constructor
        · linarith [h1_wf.1, h2_wf.1]  -- 0 < π₁ + π₂
        · exact h_lt  -- π₁ + π₂ < 1
      case isFalse h_not_lt =>
        -- Case: π₁ + π₂ ≥ 1, need to handle second conditional
        split at h_add
        case isTrue h_eq_one =>
          -- Case: π₁ + π₂ = 1, so z = full
          injection h_add with h_eq
          rw [←h_eq]
          trivial  -- FractionDG.full.wf is always true
        case isFalse =>
          -- Case: π₁ + π₂ > 1, addition returns none (impossible)
          simp at h_add

/-- Inverse preserves well-formedness -/
-- This theorem is COMPLEMENTARY to perm_inv_involutive and serves a different purpose.
-- While perm_inv_involutive shows x.inv.inv = x, this theorem shows x.wf → x.inv.wf.
-- Both are needed: involutive for algebraic properties, well-formedness preservation for safety.
-- The detailed arithmetic proofs are necessary to handle fractional bound constraints.
theorem inv_preserves_wf (x : FractionDG) : x.wf → x.inv.wf := by
  intro h
  cases x with
  | empty => trivial
  | full => trivial
  | deny π =>
    -- h : (deny π).wf means 0 < π ∧ π < 1
    -- Need to prove: (deny π).inv.wf = (guar (1 - π)).wf = 0 < (1 - π) ∧ (1 - π) < 1
    simp only [FractionDG.inv, FractionDG.wf]
    cases h with
    | intro h_pos h_lt =>
      constructor
      · linarith  -- 0 < 1 - π follows from π < 1
      · linarith  -- 1 - π < 1 follows from 0 < π
  | guar π =>
    -- h : (guar π).wf means 0 < π ∧ π < 1
    -- Need to prove: (guar π).inv.wf = (deny (1 - π)).wf = 0 < (1 - π) ∧ (1 - π) < 1
    simp only [FractionDG.inv, FractionDG.wf]
    cases h with
    | intro h_pos h_lt =>
      constructor
      · linarith  -- 0 < 1 - π follows from π < 1
      · linarith  -- 1 - π < 1 follows from 0 < π

/-- Convert a rational to deny permission if in valid range -/
def FractionDG.mkDeny (q : Rat) : Option FractionDG :=
  if 0 < q ∧ q < 1 then
    some (deny q)
  else
    none

/-- Convert a rational to guarantee permission if in valid range -/
def FractionDG.mkGuar (q : Rat) : Option FractionDG :=
  if 0 < q ∧ q < 1 then
    some (guar q)
  else
    none

-- Plausible instances for property-based testing

open Plausible

/-!
## Property-Based Testing Support

This section provides Plausible instances for generating random permissions
to support property-based testing of the permission algebra theorems.
-/

/-- Generate a rational number in the range (0, 1) for fractional permissions -/
-- TODO: Hard-coded range [2,10] for denominators limits fraction diversity. Consider expanding
-- range or using more sophisticated distribution to better test edge cases
def genFractionalRat : Gen Rat := do
  -- Generate numerator and denominator to create fractions in (0,1)
  let denom ← Gen.choose Nat 2 10 (by omega)  -- denominator between 2 and 10
  let numer ← Gen.choose Nat 1 (denom.val - 1) (by omega)  -- numerator < denominator
  return (numer.val : Rat) / (denom.val : Rat)

/-- Shrinkable instance for FractionDG -/
instance : Shrinkable FractionDG where
  shrink f := match f with
    | FractionDG.empty => []
    | FractionDG.full => [FractionDG.empty]
    | FractionDG.deny π => [FractionDG.empty, FractionDG.deny (π / 2)]
    | FractionDG.guar π => [FractionDG.empty, FractionDG.guar (π / 2)]

/-- Generate well-formed FractionDG permissions -/
instance : SampleableExt FractionDG := SampleableExt.mkSelfContained do
  let choice ← Gen.elements [0, 1, 2, 3] (by decide)
  match choice with
  | 0 => return FractionDG.empty  -- Empty permission
  | 1 => return FractionDG.full   -- Full permission
  | 2 => do  -- Deny permission with valid fraction
    let π ← genFractionalRat
    return FractionDG.deny π
  | _ => do  -- Guarantee permission with valid fraction
    let π ← genFractionalRat
    return FractionDG.guar π

-- Finite representation for sampling
-- This approach uses explicit finite mappings with a default value to enable
-- property-based testing while maintaining mathematical correctness of infinite domains
structure FinitePermDG where
  explicit : List (Action × FractionDG)  -- Finite explicit mappings
  default : FractionDG                   -- Default value for unmapped actions

-- Convert finite representation to mathematical function
def FinitePermDG.toPermDG (fpr : FinitePermDG) : PermDG :=
  fun a => (fpr.explicit.lookup a).getD fpr.default

/-- Simple Repr instance for PermDG -/
-- TODO: Hard-coded sample actions limit representativeness. Consider using a deterministic
-- set that better matches Action generation patterns (variables x,y,z,a,b,c with diverse value ranges)
instance : Repr PermDG where
  reprPrec pr _ := 
    -- Test a few sample actions to infer structure
    let sample_actions : List Action := [
      ⟨"x", 0, 1, by simp⟩,
      ⟨"y", 0, 1, by simp⟩
    ]
    let sample_values := sample_actions.map pr
    let all_empty := sample_values.all (· == FractionDG.empty)
    let all_full := sample_values.all (· == FractionDG.full)
    
    if all_empty then "⟨PermDG: empty⟩"
    else if all_full then "⟨PermDG: full⟩"
    else s!"⟨PermDG: mixed⟩"

/-- Custom Shrinkable instance for PermDG -/
instance : Shrinkable PermDG where
  shrink _ := [fun _ => FractionDG.empty]  -- Simple shrinking: empty function

/-- Custom SampleableExt instance for PermDG using finite representation -/
instance : SampleableExt PermDG := SampleableExt.mkSelfContained do
  -- Generate finite explicit mappings
  -- TODO: Hard-coded limit [0,1,2,3] for number of explicit mappings. Consider making this
  -- configurable based on test complexity needs or deriving from Action space size
  let numPairs ← Gen.elements [0, 1, 2, 3] (by decide)
  let mut pairs : List (Action × FractionDG) := []
  for _ in List.range numPairs do
    let action ← SampleableExt.interpSample Action
    let perm ← SampleableExt.interpSample FractionDG
    -- Only add non-empty permissions to keep the map finite and meaningful
    if !perm.isEmpty then
      pairs := (action, perm) :: pairs
  
  -- Generate default value (usually empty, sometimes full for Assertion.full testing)
  -- TODO: Hard-coded probability distribution (3/4 empty, 1/4 full). Consider making this
  -- configurable or deriving from mathematical properties of permission algebra
  let default ← Gen.elements [
    FractionDG.empty, FractionDG.empty, FractionDG.empty, -- 3/4 chance empty
    FractionDG.full                                        -- 1/4 chance full
  ] (by decide)
  
  let finitePermDG : FinitePermDG := ⟨pairs, default⟩
  return finitePermDG.toPermDG
