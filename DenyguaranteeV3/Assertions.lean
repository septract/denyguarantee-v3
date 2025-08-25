import DenyguaranteeV3.Foundation
import DenyguaranteeV3.Permissions
import Plausible
import Mathlib.Data.Finmap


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
    We represent this as a finite map, matching the paper's mathematical formalization. -/
abbrev ThreadQueues := Finmap (fun _ : ThreadIDs => Assertion)

namespace ThreadQueues

/-- Empty thread queue -/
def empty : ThreadQueues := (∅ : Finmap (fun _ : ThreadIDs => Assertion))

/-- Look up assertion for a thread ID -/
def get (γ : ThreadQueues) (t : ThreadIDs) : Option Assertion :=
  Finmap.lookup t γ

/-- Update thread queue with new thread assertion -/
def update (γ : ThreadQueues) (t : ThreadIDs) (P : Assertion) : ThreadQueues :=
  Finmap.insert t P γ

/-- Remove thread from queue -/
def remove (γ : ThreadQueues) (t : ThreadIDs) : ThreadQueues :=
  Finmap.erase t γ

/-- Combine two thread queues (disjoint union) -/
def union (γ₁ γ₂ : ThreadQueues) : Option ThreadQueues :=
  if Finmap.Disjoint γ₁ γ₂ then
    some (Finmap.union γ₁ γ₂)
  else
    none

/-- Check if thread queue is empty -/
def isEmpty (γ : ThreadQueues) : Bool :=
  decide (γ.keys = Finset.empty)

/-- Create singleton thread queue -/
def singleton (t : ThreadIDs) (P : Assertion) : ThreadQueues :=
  Finmap.singleton t P

/-- Check if thread is in queue -/
def contains (γ : ThreadQueues) (t : ThreadIDs) : Bool :=
  (Finmap.lookup t γ).isSome

/-- Get all thread IDs in queue -/
def threads (γ : ThreadQueues) : Finset ThreadIDs :=
  γ.keys

end ThreadQueues

-- TODO: ThreadQueues Repr moved after Assertion Repr to resolve circular dependency

-- Helper Functions (defined before use in semantics)

/-- Try to combine two permission maps -/
-- Note: This is a simplified implementation. The paper defines pr₁ ⊕ pr₂ as pointwise
-- combination where pr(a) = pr₁(a) ⊕ pr₂(a) for all actions a, and the result is
-- undefined if any individual permission addition fails.
-- TODO: Complete implementation should check compatibility of ALL actions, not just
-- the finitely many that might be explicitly represented in our sampling approach
def combine_perms (pr₁ pr₂ : PermDG) : Option PermDG :=
  -- For simplicity, we assume compatibility and return the pointwise combination
  -- In a complete implementation, we'd need to verify ∀ a, (pr₁ a ⊞ pr₂ a).isSome
  some (fun a => (pr₁ a ⊞ pr₂ a).getD FractionDG.empty)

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
    eval_bexpr B σ = some true ∧ (∀ a, pr a = FractionDG.empty) ∧ ThreadQueues.isEmpty γ
  | Assertion.perm pr' =>
    -- Permission assertion: exactly permission pr', empty thread queue
    pr = pr' ∧ ThreadQueues.isEmpty γ
  | Assertion.full =>
    -- Full permission: all actions have full permission, empty thread queue
    (∀ a, pr a = FractionDG.full) ∧ ThreadQueues.isEmpty γ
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
      ThreadQueues.union γ₁ γ₂ = some γ ∧
      satisfies σ pr₁ γ₁ P ∧
      satisfies σ pr₂ γ₂ Q
  | Assertion.wand P Q =>
    -- Magic wand: for any disjoint resource satisfying P, combined resource satisfies Q
    -- Paper: "σ, pr, γ |= P1 −∗ P2 ⇐⇒ ∀pr1, pr2, γ1, γ2. pr2 = pr ⊕ pr1 ∧ γ2 = γ ] γ1 ∧ (σ, pr1, γ1 |= P1) implies (σ, pr2, γ2 |= P2)"
    ∀ pr₁ γ₁,
      satisfies σ pr₁ γ₁ P →
      (∀ a, (pr a ⊞ pr₁ a).isSome) →
      ThreadQueues.union γ γ₁ ≠ none →
      ∃ γ₂, ThreadQueues.union γ γ₁ = some γ₂ ∧
      satisfies σ ((combine_perms pr pr₁).getD (fun _ => FractionDG.empty)) γ₂ Q
  | Assertion.exists x P =>
    -- Existential quantification: there exists a value for x such that P holds
    ∃ v : Vals, satisfies (σ.update x v) pr γ P

-- Notation for assertion satisfaction (bracketed to avoid comma conflicts)
notation:50 "(" σ ", " pr ", " γ ")" " ⊨ " P => satisfies σ pr γ P

-- Helper Functions for Semantics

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

/-- ThreadQueues.union is commutative for disjoint queues -/
lemma thread_queues_union_comm (γ₁ γ₂ : ThreadQueues) :
  ThreadQueues.union γ₁ γ₂ = ThreadQueues.union γ₂ γ₁ := by
  -- With Finmap representation, union is commutative!
  unfold ThreadQueues.union
  by_cases h : Finmap.Disjoint γ₁ γ₂
  · -- Case: γ₁ and γ₂ are disjoint
    -- Both unions are defined and equal due to Finmap.union commutativity
    rw [if_pos h, if_pos h.symm]
    congr 1
    -- Use Finmap.union commutativity for disjoint maps
    exact Finmap.union_comm_of_disjoint h
  · -- Case: γ₁ and γ₂ are not disjoint
    -- Both unions are undefined (none)
    rw [if_neg h, if_neg]
    -- Show ¬Disjoint γ₂ γ₁ from ¬Disjoint γ₁ γ₂
    exact fun h_sym => h h_sym.symm

/-- Separating conjunction is commutative -/
theorem star_comm (P Q : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) ↔ satisfies σ pr γ (Assertion.star Q P) := by
  intro σ pr γ
  constructor
  · -- Forward direction: P * Q → Q * P
    intro h
    -- Unfold the definition of star on the left side
    simp [satisfies] at h ⊢
    -- h gives us: ∃ pr₁ pr₂, resources combine and ∃ γ₁ γ₂, thread queues combine and P, Q hold
    obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_P, h_Q⟩ := h
    -- We need to show: ∃ pr₁' pr₂', permission_combine ∧ ∃ γ₁' γ₂', thread_combine ∧ Q, P hold
    -- Simply swap the roles: let pr₁' = pr₂, pr₂' = pr₁, γ₁' = γ₂, γ₂' = γ₁
    use pr₂, pr₁
    constructor
    · -- Show pr₂ ⊞ pr₁ = pr (commuted permission combination)
      intro a
      have h_perm_comm := perm_add_comm (pr₁ a) (pr₂ a)
      rw [←h_perm_comm]
      exact h_pr_combine a
    · -- Now show ∃ γ₁' γ₂', thread_combine ∧ assertions
      use γ₂, γ₁
      constructor
      · -- Show γ₂ ∪ γ₁ = γ (commuted thread queue combination)
        -- We know ThreadQueues.union γ₁ γ₂ = some γ, need to show ThreadQueues.union γ₂ γ₁ = some γ
        rw [thread_queues_union_comm]
        exact h_γ_combine
      constructor
      · exact h_Q  -- Q holds on (σ, pr₂, γ₂)
      · exact h_P  -- P holds on (σ, pr₁, γ₁)
  · -- Backward direction: Q * P → P * Q (symmetric)
    intro h
    simp [satisfies] at h ⊢
    obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_Q, h_P⟩ := h
    use pr₂, pr₁
    constructor
    · intro a
      have h_perm_comm := perm_add_comm (pr₁ a) (pr₂ a)
      rw [←h_perm_comm]
      exact h_pr_combine a
    · use γ₂, γ₁
      constructor
      · -- Show γ₂ ∪ γ₁ = γ (commuted thread queue combination)
        rw [thread_queues_union_comm]
        exact h_γ_combine
      constructor
      · exact h_P
      · exact h_Q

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

instance : Repr Assertion where
  reprPrec a _ := Assertion.toString a

-- Repr instance for ThreadQueues (now that Assertion Repr is available)
-- Shows internal structure: [(threadId, assertion), ...] for better test coverage analysis
noncomputable instance : Repr ThreadQueues where
  reprPrec γ _ :=
    let pairs := (Finmap.entries γ).toList.map (fun p =>
      s!"({p.1}, {reprStr p.2})")
    let content := String.intercalate ", " pairs
    s!"[{content}]"

-- Well-formedness for Thread Queues
/-- Thread queues are well-formed by definition with Finmap -/
def ThreadQueues.wf (γ : ThreadQueues) : Prop := True

-- Frame Rule Support
-- Paper: "Frame rule" (tech report, page 13)

/-- Frame rule: if P implies Q, then P * R implies Q * R -/
theorem frame_rule (P Q R : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ Q) →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P R) → satisfies σ pr γ (Assertion.star Q R)) := by
  intro h_implies σ pr γ h_star
  -- Unfold the star on the left side
  simp [satisfies] at h_star ⊢
  -- h_star: ∃ pr₁ pr₂, permission_combine ∧ ∃ γ₁ γ₂, thread_combine ∧ P_holds ∧ R_holds
  obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_P, h_R⟩ := h_star
  -- Apply the implication P → Q to get Q on the same resources as P
  have h_Q : satisfies σ pr₁ γ₁ Q := h_implies σ pr₁ γ₁ h_P
  -- Now construct Q * R using the same resource split
  use pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_Q, h_R

/-- Monotonicity of separating conjunction -/
theorem star_mono (P P' Q Q' : Assertion) :
  (∀ σ pr γ, satisfies σ pr γ P → satisfies σ pr γ P') →
  (∀ σ pr γ, satisfies σ pr γ Q → satisfies σ pr γ Q') →
  (∀ σ pr γ, satisfies σ pr γ (Assertion.star P Q) → satisfies σ pr γ (Assertion.star P' Q')) := by
  intro h_P_impl h_Q_impl σ pr γ h_star
  -- Unfold the star on the left side
  simp [satisfies] at h_star ⊢
  -- h_star: ∃ pr₁ pr₂, permission_combine ∧ ∃ γ₁ γ₂, thread_combine ∧ P_holds ∧ Q_holds
  obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_P, h_Q⟩ := h_star
  -- Apply the implications to get P' and Q' on the same resources
  have h_P' : satisfies σ pr₁ γ₁ P' := h_P_impl σ pr₁ γ₁ h_P
  have h_Q' : satisfies σ pr₂ γ₂ Q' := h_Q_impl σ pr₂ γ₂ h_Q
  -- Construct P' * Q' using the same resource split
  use pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_P', h_Q'

-- Missing Mathlib Lemmas (should be contributed upstream)

/-- If a Finmap has empty keys, then it is the empty map -/
lemma finmap_keys_empty_iff_empty {α : Type*} {β : α → Type*} [DecidableEq α] (s : Finmap β) :
  s.keys = Finset.empty → s = ∅ := by
    induction' s using Finmap.induction_on with x s _ _
    contrapose
    rcases x with ⟨list, _⟩
    cases list with
    | nil =>
      intro
      contradiction
    | cons head tail =>
      intro
      apply Finset.nonempty_iff_ne_empty.mp
      exact ⟨head.fst, List.mem_cons_self⟩
-- Additional Useful Lemmas

/-- Empty is neutral for star -/
theorem star_emp_left (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star Assertion.emp P) ↔ satisfies σ pr γ P := by
  intro σ pr γ
  constructor
  · -- Forward direction: emp * P → P
    intro h
    -- Unfold definitions to understand what we have
    simp [satisfies] at h ⊢
    -- h: ∃ pr₁ pr₂, permission_combine ∧ ∃ γ₁ γ₂, thread_combine ∧ emp_holds ∧ P_holds
    obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_emp, h_P⟩ := h
    -- Since emp is satisfied by pr₁, we know pr₁ assigns empty permissions to all actions
    -- h_emp: (σ, pr₁, γ₁) ⊨ Assertion.emp = Assertion.perm (fun _ => FractionDG.empty)
    simp [Assertion.emp, satisfies] at h_emp
    -- h_emp now tells us: pr₁ = (fun _ => FractionDG.empty) ∧ γ₁.isEmpty
    cases h_emp with
    | intro h_pr₁_empty h_γ₁_empty =>
      -- Since pr₁ a ⊞ pr₂ a = some (pr a) and pr₁ a = empty, we have pr₂ a = pr a
      have h_pr₂_eq : ∀ a, pr₂ a = pr a := by
        intro a
        have h_combine : pr₁ a ⊞ pr₂ a = some (pr a) := h_pr_combine a
        rw [h_pr₁_empty] at h_combine
        simp [FractionDG.add] at h_combine
        exact h_combine
      -- Since γ₁ is empty and ThreadQueues.union γ₁ γ₂ = some γ, we have γ₂ = γ
      have h_γ₂_eq : γ₂ = γ := by
        -- γ₁.isEmpty means γ₁ = Finmap.empty
        have h_γ₁_empty_finmap : γ₁ = ∅ := by
          -- If a Finmap's keys are empty, it must be the empty map
          unfold ThreadQueues.isEmpty at h_γ₁_empty
          simp [decide_eq_true_eq] at h_γ₁_empty
          exact finmap_keys_empty_iff_empty γ₁ h_γ₁_empty
        rw [h_γ₁_empty_finmap] at h_γ_combine
        simp [ThreadQueues.union, Finmap.disjoint_empty] at h_γ_combine
        -- h_γ_combine : Finmap.union ∅ γ₂ = γ, we need γ₂ = γ
        -- Use the fact that Finmap.union ∅ γ₂ = γ₂
        have h_empty_union : Finmap.union ∅ γ₂ = γ₂ := by
          exact Finmap.empty_union
        rw [h_empty_union] at h_γ_combine
        exact h_γ_combine
      -- Now we can use h_P: (σ, pr₂, γ₂) ⊨ P with our equalities
      -- Convert (σ, pr₂, γ₂) ⊨ P to (σ, pr, γ) ⊨ P
      have h_pr₂_fun_eq : pr₂ = pr := funext h_pr₂_eq
      rw [h_pr₂_fun_eq, h_γ₂_eq] at h_P
      exact h_P
  · -- Backward direction: P → emp * P
    intro h
    simp [satisfies] at h ⊢
    -- Need to construct a split of resources where emp is satisfied by empty resources
    -- and P is satisfied by the full resources
    use (fun _ => FractionDG.empty), pr
    constructor
    · -- Show empty ⊞ pr = pr (permission combination)
      intro a
      simp [FractionDG.add]
    · -- Show there exist thread queue splits and assertions hold
      use ThreadQueues.empty, γ  -- empty thread queue for emp, full γ for P
      constructor
      · -- Show ThreadQueues.union ThreadQueues.empty γ = some γ (thread queue combination)
        simp [ThreadQueues.union]
        constructor
        · exact Finmap.disjoint_empty γ
        · exact Finmap.empty_union
      constructor
      · -- Show emp is satisfied by (σ, (fun _ => FractionDG.empty), ThreadQueues.empty)
        simp [Assertion.emp, satisfies, ThreadQueues.isEmpty]
        -- Goal: ThreadQueues.empty.keys = Finset.empty
        rfl
      · -- Show P is satisfied by (σ, pr, γ)
        exact h

/-- Empty is neutral for star (right) -/
theorem star_emp_right (P : Assertion) :
  ∀ σ pr γ, satisfies σ pr γ (Assertion.star P Assertion.emp) ↔ satisfies σ pr γ P := by
  intro σ pr γ
  constructor
  · -- Forward direction: P * emp → P
    intro h
    -- Unfold definitions to understand what we have
    simp [satisfies] at h ⊢
    -- h: ∃ pr₁ pr₂, permission_combine ∧ ∃ γ₁ γ₂, thread_combine ∧ P_holds ∧ emp_holds
    obtain ⟨pr₁, pr₂, h_pr_combine, γ₁, γ₂, h_γ_combine, h_P, h_emp⟩ := h
    -- Since emp is satisfied by pr₂, we know pr₂ assigns empty permissions to all actions
    -- h_emp: (σ, pr₂, γ₂) ⊨ Assertion.emp = Assertion.perm (fun _ => FractionDG.empty)
    simp [Assertion.emp, satisfies] at h_emp
    -- h_emp now tells us: pr₂ = (fun _ => FractionDG.empty) ∧ γ₂.isEmpty
    cases h_emp with
    | intro h_pr₂_empty h_γ₂_empty =>
      -- Since pr₁ a ⊞ pr₂ a = some (pr a) and pr₂ a = empty, we have pr₁ a = pr a
      have h_pr₁_eq : ∀ a, pr₁ a = pr a := by
        intro a
        have h_combine : pr₁ a ⊞ pr₂ a = some (pr a) := h_pr_combine a
        rw [h_pr₂_empty] at h_combine
        -- Now h_combine : pr₁ a ⊞ FractionDG.empty = some (pr a)
        -- From perm_add_empty theorem: x ⊞ empty = some x, so pr₁ a = pr a
        have h_add_empty := perm_add_empty (pr₁ a)
        rw [h_add_empty] at h_combine
        injection h_combine
      -- Since γ₂ is empty and ThreadQueues.union γ₁ γ₂ = some γ, we have γ₁ = γ
      have h_γ₁_eq : γ₁ = γ := by
        -- γ₂.isEmpty means γ₂ = Finmap.empty
        have h_γ₂_empty_finmap : γ₂ = ∅ := by
          -- If a Finmap's keys are empty, it must be the empty map
          unfold ThreadQueues.isEmpty at h_γ₂_empty
          simp [decide_eq_true_eq] at h_γ₂_empty
          exact finmap_keys_empty_iff_empty γ₂ h_γ₂_empty
        rw [h_γ₂_empty_finmap] at h_γ_combine
        simp [ThreadQueues.union, Finmap.disjoint_empty] at h_γ_combine
        -- After simp: h_γ_combine : Finmap.Disjoint γ₁ ∅ ∧ Finmap.union γ₁ ∅ = γ
        -- We need γ₁ = γ from the second component
        have h_union_empty : Finmap.union γ₁ ∅ = γ₁ := by
          exact Finmap.union_empty
        rw [h_union_empty] at h_γ_combine
        exact h_γ_combine.2
      -- Now we can use h_P: (σ, pr₁, γ₁) ⊨ P with our equalities
      -- Convert (σ, pr₁, γ₁) ⊨ P to (σ, pr, γ) ⊨ P
      have h_pr₁_fun_eq : pr₁ = pr := funext h_pr₁_eq
      rw [h_pr₁_fun_eq, h_γ₁_eq] at h_P
      exact h_P
  · -- Backward direction: P → P * emp
    intro h
    simp [satisfies] at h ⊢
    -- Need to construct a split of resources where P is satisfied by full resources
    -- and emp is satisfied by empty resources
    use pr, (fun _ => FractionDG.empty)
    constructor
    · -- Show pr ⊞ empty = pr (permission combination)
      intro a
      -- Need to show pr a ⊞ FractionDG.empty = some (pr a)
      -- This follows from perm_add_empty theorem
      exact perm_add_empty (pr a)
    · -- Show there exist thread queue splits and assertions hold
      use γ, ThreadQueues.empty  -- full γ for P, empty thread queue for emp
      constructor
      · -- Show ThreadQueues.union γ ThreadQueues.empty = some γ (thread queue combination)
        simp [ThreadQueues.union]
        constructor
        · exact (Finmap.disjoint_empty γ).symm
        · exact Finmap.union_empty
      constructor
      · -- Show P is satisfied by (σ, pr, γ)
        exact h
      · -- Show emp is satisfied by (σ, (fun _ => FractionDG.empty), ThreadQueues.empty)
        simp [Assertion.emp, satisfies, ThreadQueues.isEmpty]
        -- Goal: ThreadQueues.empty.keys = Finset.empty
        rfl

/-- Full permission implies any permission assertion -/
theorem full_implies_perm (pr : PermDG) :
  ∀ σ γ, satisfies σ (fun _ => FractionDG.full) γ Assertion.full →
         ∃ (pr' : PermDG), (∀ a, pr a ⊞ pr' a = some FractionDG.full) ∧
                          satisfies σ pr γ (Assertion.perm pr) := by
  sorry

/-- Thread assertions are precise -/
theorem thread_precise (E : Expr) (P : Assertion) :
  isPrecise (Assertion.thread E P) := by
  -- TODO: This theorem statement appears to be incorrect!
  -- Thread assertions are NOT precise regarding permissions.
  -- The semantics (line 127-132) only constrains γ = ThreadQueues.singleton t P
  -- but places no constraints on the permission map pr.
  -- Different permission maps can satisfy the same thread assertion:
  -- (σ, pr₁, ThreadQueues.singleton t P) and (σ, pr₂, ThreadQueues.singleton t P) 
  -- both satisfy thread(E, P) even when pr₁ ≠ pr₂.
  -- 
  -- To fix: Either revise the semantics to constrain permissions (e.g., require pr = empty)
  -- or change the theorem to state that thread assertions are "queue-precise" (determine γ uniquely)
  sorry

/-- Permission assertions are precise -/
theorem perm_precise (pr : PermDG) :
  isPrecise (Assertion.perm pr) := by
  -- Unfold the definition of isPrecise and Assertion.perm
  unfold isPrecise satisfies
  intro σ pr₁ pr₂ γ₁ γ₂ h₁ h₂
  -- From the semantics of perm: pr₁ = pr ∧ γ₁.isEmpty and pr₂ = pr ∧ γ₂.isEmpty
  constructor
  · -- Show pr₁ = pr₂
    cases h₁ with | intro h_pr₁_eq h_γ₁_empty =>
    cases h₂ with | intro h_pr₂_eq h_γ₂_empty =>
    rw [h_pr₁_eq, h_pr₂_eq]
  · -- Show γ₁ = γ₂
    cases h₁ with | intro h_pr₁_eq h_γ₁_empty =>
    cases h₂ with | intro h_pr₂_eq h_γ₂_empty =>
    -- Both γ₁ and γ₂ are empty, so they're equal
    -- γ₁.isEmpty means γ₁.keys = ∅, and same for γ₂
    have h₁_empty : γ₁ = ∅ := by
      unfold ThreadQueues.isEmpty at h_γ₁_empty
      simp [decide_eq_true_eq] at h_γ₁_empty
      exact finmap_keys_empty_iff_empty γ₁ h_γ₁_empty
    have h₂_empty : γ₂ = ∅ := by
      unfold ThreadQueues.isEmpty at h_γ₂_empty
      simp [decide_eq_true_eq] at h_γ₂_empty
      exact finmap_keys_empty_iff_empty γ₂ h_γ₂_empty
    rw [h₁_empty, h₂_empty]

-- TODO: Remaining theory to complete (standard separation logic properties)


-- Plausible instances for property-based testing

open Plausible

/-- Shrinkable instance for Assertion -/
instance : Shrinkable Assertion where
  shrink a := match a with
    -- | Assertion.bool _ => [Assertion.true, Assertion.false]
    | Assertion.perm _ => [Assertion.emp]
    -- | Assertion.full => [Assertion.emp]
    | Assertion.false => []
    | Assertion.thread _ _ => [Assertion.false]
    -- | Assertion.imp p q => [p, q, Assertion.true]
    -- | Assertion.star p q => [p, q, Assertion.emp]
    -- | Assertion.wand p q => [p, q, Assertion.true]
    | Assertion.exists _ p => [p]
    | _ => []

/-- Generate atomic assertions (bool, perm, full, false) -/
def genAtomicAssertion : Gen Assertion := do
  let choice ← Gen.choose Nat 0 3 (by omega)
  match choice.val with
  | 0 => do  -- Boolean assertion
    let bexpr ← SampleableExt.interpSample BExpr
    return Assertion.bool bexpr
  | 1 => do  -- Permission assertion
    let perm ← SampleableExt.interpSample PermDG
    return Assertion.perm perm
  | 2 => return Assertion.full
  | _ => return Assertion.false

/-- Generate Assertion with controlled recursion depth -/
def genAssertionWithDepth : Nat → Gen Assertion
  | 0 => genAtomicAssertion  -- Base case: atomic assertions only
  | depth + 1 => do
    let choice ← Gen.choose Nat 0 2 (by omega)
    match choice.val with
    | 0 => genAtomicAssertion  -- Still allow atomic at any depth
    | 1 => do  -- Binary compound assertions
      let op ← Gen.choose Nat 0 2 (by omega)
      let p ← genAssertionWithDepth depth
      let q ← genAssertionWithDepth depth
      match op.val with
      | 0 => return Assertion.imp p q
      | 1 => return Assertion.star p q
      | _ => return Assertion.wand p q
    | _ => do  -- Quantified or thread assertions
      let op ← Gen.choose Nat 0 1 (by omega)
      match op.val with
      | 0 => do  -- Existential quantification
        let varName ← SampleableExt.interpSample VarName
        let p ← genAssertionWithDepth depth
        return Assertion.exists varName.toString p
      | _ => do  -- Thread assertion
        let expr ← SampleableExt.interpSample Expr
        let p ← genAssertionWithDepth depth
        return Assertion.thread expr p
termination_by depth => depth

/-- Enhanced Assertion generator with proper coverage -/
instance : SampleableExt Assertion := SampleableExt.mkSelfContained do
  -- TODO: Hard-coded max depth limit [0,2] may not provide sufficient test coverage
  -- for complex nested assertions. Consider making this configurable
  let maxDepth ← Gen.choose Nat 0 2 (by omega)  -- Limit recursion depth
  genAssertionWithDepth maxDepth.val

/-- Shrinkable instance for ThreadQueues -/
instance : Shrinkable ThreadQueues where
  shrink γ := [ThreadQueues.empty]

/-- Enhanced ThreadQueues generator -/
noncomputable instance : SampleableExt ThreadQueues := SampleableExt.mkSelfContained do
  -- TODO: Hard-coded limit [0,2] for number of threads may not adequately test
  -- concurrent scenarios with higher thread counts
  let numThreads ← Gen.choose Nat 0 2 (by omega)
  let mut result : ThreadQueues := ThreadQueues.empty
  for i in List.range numThreads.val do
    let threadId ← SampleableExt.interpSample ThreadIDs
    let assertion ← genAtomicAssertion  -- Use atomic assertions to avoid infinite recursion
    result := ThreadQueues.update result threadId assertion
  return result
