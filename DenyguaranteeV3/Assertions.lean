import DenyguaranteeV3.Foundation
import DenyguaranteeV3.Permissions

/-
# Assertion Language and Semantics for Deny-Guarantee Reasoning

This module implements the assertion language and its interpretation, following the development in:

- Dodds, M., Feng, X., Parkinson, M., Vafeiadis, V. (2009). 
  "Deny-Guarantee Reasoning". ESOP 2009.
- Technical Report UCAM-CL-TR-736.

## Paper References

This corresponds to the assertion language presented in:
- Section 3.3 "Assertion Language" (main paper, page 8-9)
- Section 4.2 "Assertion Semantics" (technical report, page 11-13)
-/

-- Assertion Syntax (defined first to resolve circular dependency)
-- Paper: "Assertion ::= bool | perm | full | false | thread | imp | star | wand | exists" (tech report, page 11)

/-- Assertion language for deny-guarantee reasoning - corresponds to Figure 3 in the paper -/
inductive Assertion where
  | bool : BExpr → Assertion                              -- Boolean expressions: B
  | perm : PermDG → Assertion                            -- Permission assertions: perm(pr)
  | full : Assertion                                     -- Full permission: full
  | false : Assertion                                    -- False assertion: false
  | thread : Expr → Assertion → Assertion               -- Thread assertion: thread(E, P)
  | imp : Assertion → Assertion → Assertion             -- Implication: P → Q
  | star : Assertion → Assertion → Assertion            -- Separating conjunction: P * Q
  | wand : Assertion → Assertion → Assertion            -- Magic wand: P -* Q
  | exists : String → Assertion → Assertion             -- Existential: ∃x. P

-- Thread Queues (now that Assertion is defined)
-- Paper: "γ ∈ ThreadQueues = ThreadIDs →ᶠⁱⁿ Assertion" (tech report, page 11)

/-- Thread queues map thread IDs to assertions they must satisfy when joined.
    We represent this as an association list for simplicity. -/
def ThreadQueues : Type := List (ThreadIDs × Assertion)

namespace ThreadQueues

/-- Empty thread queue -/
def empty : ThreadQueues := []

/-- Look up assertion for a thread ID -/
def get (γ : ThreadQueues) (t : ThreadIDs) : Option Assertion :=
  List.lookup t γ

/-- Update thread queue with new thread assertion -/
def update (γ : ThreadQueues) (t : ThreadIDs) (P : Assertion) : ThreadQueues :=
  (t, P) :: List.filter (fun (t', _) => t' ≠ t) γ

/-- Remove thread from queue -/
def remove (γ : ThreadQueues) (t : ThreadIDs) : ThreadQueues :=
  List.filter (fun (t', _) => t' ≠ t) γ

/-- Combine two thread queues (disjoint union) -/
def union (γ₁ γ₂ : ThreadQueues) : Option ThreadQueues :=
  -- Check disjointness by ensuring no common thread IDs
  let threads₁ := γ₁.map Prod.fst
  let threads₂ := γ₂.map Prod.fst
  if threads₁.any (fun t => threads₂.contains t) then
    none
  else
    some (γ₁.append γ₂)

/-- Check if thread queue is empty -/
def isEmpty (γ : ThreadQueues) : Bool :=
  List.isEmpty γ

/-- Create singleton thread queue -/
def singleton (t : ThreadIDs) (P : Assertion) : ThreadQueues :=
  [(t, P)]

/-- Check if thread is in queue -/
def contains (γ : ThreadQueues) (t : ThreadIDs) : Bool :=
  γ.any (fun (t', _) => t' == t)

/-- Get all thread IDs in queue -/
def threads (γ : ThreadQueues) : List ThreadIDs :=
  γ.map Prod.fst

end ThreadQueues

-- Helper Functions (defined before use in semantics)

/-- Safely convert expression value to thread ID -/
def expr_to_thread_id (E : Expr) (σ : States) : Option ThreadIDs :=
  match eval_expr E σ with
  | some t => if t ≥ 0 then some (Int.natAbs t) else none
  | none => none

-- Assertion Semantics
-- Paper: "σ, pr, γ ⊨ P" (tech report, page 11)

/-- Assertion satisfaction relation - corresponds to Definition 4.1 in the paper -/
def satisfies (σ : States) (pr : PermDG) (γ : ThreadQueues) : Assertion → Prop
  | Assertion.bool B => 
    -- Boolean assertion: B holds, no permissions, empty thread queue
    -- Paper: "σ, pr, γ |= B ⇐⇒ ([[B]]σ = tt) ∧ (∀a. pr(a) = 0) ∧ (γ = ∅)"
    eval_bexpr B σ = some true ∧ (∀ a, pr a = FractionDG.empty) ∧ γ.isEmpty
  | Assertion.perm pr' => 
    -- Permission assertion: exactly permission pr', empty thread queue
    pr = pr' ∧ γ.isEmpty
  | Assertion.full => 
    -- Full permission: all actions have full permission, empty thread queue
    (∀ a, pr a = FractionDG.full) ∧ γ.isEmpty
  | Assertion.false => 
    -- False assertion: never satisfied
    False
  | Assertion.thread E P => 
    -- Thread assertion: queue contains exactly thread E with assertion P
    -- Paper: "σ, pr, γ |= Thread(E, P) ⇐⇒ γ = [[[E]]σ 7→ P]"
    match expr_to_thread_id E σ with
    | some t => γ = ThreadQueues.singleton t P
    | none => False
  | Assertion.imp P Q => 
    -- Implication: if P holds then Q holds (classical implication)
    satisfies σ pr γ P → satisfies σ pr γ Q
  | Assertion.star P Q => 
    -- Separating conjunction: P and Q hold on disjoint resources
    ∃ pr₁ pr₂ γ₁ γ₂, 
      (∀ a, pr₁ a ⊞ pr₂ a = some (pr a)) ∧ 
      γ₁.union γ₂ = some γ ∧
      satisfies σ pr₁ γ₁ P ∧ 
      satisfies σ pr₂ γ₂ Q
  | Assertion.wand P Q => 
    -- Magic wand: for any disjoint resource satisfying P, combined resource satisfies Q
    -- Paper: "σ, pr, γ |= P1 −∗ P2 ⇐⇒ ∀pr1, pr2, γ1, γ2. pr2 = pr ⊕ pr1 ∧ γ2 = γ ] γ1 ∧ (σ, pr1, γ1 |= P1) implies (σ, pr2, γ2 |= P2)"
    ∀ pr₁ γ₁, 
      satisfies σ pr₁ γ₁ P → 
      (∀ a, (pr a ⊞ pr₁ a).isSome) →
      γ.union γ₁ ≠ none →
      ∃ γ₂, γ.union γ₁ = some γ₂ ∧
      satisfies σ (fun a => (pr a ⊞ pr₁ a).getD FractionDG.empty) γ₂ Q
  | Assertion.exists x P => 
    -- Existential quantification: there exists a value for x such that P holds
    ∃ v : Vals, satisfies (σ.update x v) pr γ P

-- Notation for assertion satisfaction
notation:50 σ ", " pr ", " γ " ⊨ " P => satisfies σ pr γ P

-- Helper Functions for Semantics

/-- Try to combine two permission maps -/
def combine_perms (pr₁ pr₂ : PermDG) : Option PermDG :=
  -- For simplicity, we just return the combined function
  -- In a real implementation, we'd check all actions can be combined
  some (fun a => (pr₁ a ⊞ pr₂ a).getD FractionDG.empty)

-- Derived Assertions and Properties
-- Paper: Additional constructs and properties (tech report, page 12)

/-- True assertion (dual of false) -/
def Assertion.true : Assertion := Assertion.bool BExpr.true

/-- Conjunction (derived from separating conjunction when resources can be combined) -/
def Assertion.and (P Q : Assertion) : Assertion := 
  Assertion.star P Q

/-- Disjunction -/
def Assertion.or (P Q : Assertion) : Assertion := 
  Assertion.imp (Assertion.imp P Assertion.false) Q

/-- Universal quantification (dual of existential) -/
def Assertion.forall (x : String) (P : Assertion) : Assertion := 
  Assertion.imp (Assertion.exists x (Assertion.imp P Assertion.false)) Assertion.false

/-- Empty assertion (no resources) -/
def Assertion.emp : Assertion := 
  Assertion.perm (fun _ => FractionDG.empty)

/-- Points-to assertion for a variable -/
def Assertion.pointsTo (x : Vars) (v : Vals) : Assertion :=
  Assertion.bool (BExpr.eq (Expr.var x) (Expr.nat v))

-- Precise Predicates
-- Paper: "Precise predicates" (tech report, page 12)

/-- A predicate is precise if it determines the exact resource needed -/
def isPrecise (P : Assertion) : Prop :=
  ∀ σ pr₁ pr₂ γ₁ γ₂, 
    satisfies σ pr₁ γ₁ P → 
    satisfies σ pr₂ γ₂ P → 
    pr₁ = pr₂ ∧ γ₁ = γ₂

-- Stability Predicate  
-- Paper: "Stability under interference" (tech report, page 13)

/-- An assertion is stable if it remains true under allowed interference -/
def isStable (P : Assertion) (R : Action → Prop) : Prop :=
  ∀ σ σ' pr γ a, 
    satisfies σ pr γ P → 
    R a → 
    (σ.get a.var = a.old_val ∧ σ'.get a.var = a.new_val) → 
    satisfies σ' pr γ P

/-- An assertion is stable if it remains true under allowed state transitions -/
def isStable' (P : Assertion) (trans : States → States → Prop) : Prop :=
  ∀ σ σ' pr γ, 
    satisfies σ pr γ P → 
    trans σ σ' → 
    satisfies σ' pr γ P

/-- An assertion is valid if it holds for all states and resources -/
def isValid (P : Assertion) : Prop :=
  ∀ σ pr γ, satisfies σ pr γ P

-- Magic Wand Properties
-- Paper: "Magic wand adjunction" (tech report, page 12)

/-- Magic wand adjunction property: P * Q ⊢ R iff P ⊢ Q -* R -/
theorem wand_adjunction (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ R) ↔
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ (Assertion.wand Q R)) := by
  sorry

/-- Separating conjunction is commutative -/
theorem star_comm (P Q : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) ↔ satisfies σ pr γ (Assertion.star Q P) := by
  sorry

/-- Separating conjunction is associative -/
theorem star_assoc (P Q R : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star (Assertion.star P Q) R) ↔ 
            satisfies σ pr γ (Assertion.star P (Assertion.star Q R)) := by
  sorry

-- Helper Functions and Instances

instance : Inhabited Assertion := ⟨Assertion.true⟩

/-- Convert assertion to readable string (simplified) -/
def Assertion.toString : Assertion → String
  | Assertion.bool _ => "B"
  | Assertion.perm _ => "perm(pr)"
  | Assertion.full => "full"
  | Assertion.false => "false"
  | Assertion.thread _ _ => "thread(E, P)"
  | Assertion.imp _ _ => "P → Q"
  | Assertion.star _ _ => "P * Q"
  | Assertion.wand _ _ => "P -* Q"
  | Assertion.exists x _ => s!"∃{x}. P"

instance : ToString Assertion := ⟨Assertion.toString⟩

-- Well-formedness for Thread Queues
/-- Thread queues should not contain duplicate thread IDs -/
def ThreadQueues.wf (γ : ThreadQueues) : Prop :=
  List.eraseDups (γ.map Prod.fst) = γ.map Prod.fst

-- Frame Rule Support
-- Paper: "Frame rule" (tech report, page 13)

/-- Frame rule: if P implies Q, then P * R implies Q * R -/
theorem frame_rule (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ Q) →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P R) → satisfies σ pr γ (Assertion.star Q R)) := by
  sorry

/-- Monotonicity of separating conjunction -/
theorem star_mono (P P' Q Q' : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ P') →
  (∀ σ pr γ, satisfies σ pr γ Q → satisfies σ pr γ Q') →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ (Assertion.star P' Q')) := by
  sorry

-- Additional Useful Lemmas

/-- Empty is neutral for star -/
theorem star_emp_left (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star Assertion.emp P) ↔ satisfies σ pr γ P := by
  sorry

/-- Empty is neutral for star (right) -/
theorem star_emp_right (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Assertion.emp) ↔ satisfies σ pr γ P := by
  sorry

/-- Full permission implies any permission assertion -/
theorem full_implies_perm (pr : PermDG) :
  ∀ σ γ, satisfies σ (fun _ => FractionDG.full) γ Assertion.full → 
         ∃ (pr' : PermDG), (∀ a, pr a ⊞ pr' a = some FractionDG.full) ∧ 
                          satisfies σ pr γ (Assertion.perm pr) := by
  sorry

/-- Thread assertions are precise -/
theorem thread_precise (E : Expr) (P : Assertion) :
  isPrecise (Assertion.thread E P) := by
  sorry

/-- Permission assertions are precise -/
theorem perm_precise (pr : PermDG) :
  isPrecise (Assertion.perm pr) := by
  sorry