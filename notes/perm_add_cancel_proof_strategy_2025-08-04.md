# Proof Strategy for perm_add_cancel Theorem

## Theorem Statement
```lean
theorem perm_add_cancel (x y z : FractionDG) :
  x.wf → y.wf → z.wf → 
  ∀ (w : FractionDG), x ⊞ z = some w → y ⊞ z = some w → x = y
```

## High-Level Strategy

The theorem states a cancellation property: if `x ⊞ z = w` and `y ⊞ z = w` for some well-formed permissions, then `x = y`. This is essentially saying that addition with a fixed `z` is injective when restricted to the domain where the addition is defined.

## Key Insights

1. **Well-formedness is crucial**: The `wf` conditions ensure that deny/guar fractions are strictly between 0 and 1, eliminating edge cases.

2. **Addition rules are restrictive**: 
   - Cannot add full to anything
   - Cannot mix deny and guar
   - Same-type fractions add only if sum ≤ 1

3. **Cancellation works because**:
   - For fractions: if π₁ + π = sum and π₂ + π = sum, then π₁ = π₂ (basic arithmetic)
   - For type matching: the result type determines the input types

## Detailed Case Analysis

### Case 1: z = empty
**Status**: ✓ Already proven
- `x ⊞ empty = some x` and `y ⊞ empty = some y`
- Since both equal `w`, we have `x = w = y`

### Case 2: z = full  
**Status**: ✓ Already proven
- Only `empty ⊞ full = some full`
- Any other combination with full yields `none`
- Therefore both `x` and `y` must be `empty`

### Case 3: z = deny π (where 0 < π < 1)
Need to analyze what `x` and `y` can be:

#### Subcase 3.1: x = empty
- Then `empty ⊞ deny π = some (deny π)`, so `w = deny π`
- For `y ⊞ deny π = some (deny π)`:
  - If `y = empty`: ✓ done
  - If `y = full`: `full ⊞ deny π = none` (contradiction)
  - If `y = deny π'`: 
    - `deny π' ⊞ deny π` gives:
      - `some (deny (π' + π))` if π' + π < 1
      - `some full` if π' + π = 1
      - `none` if π' + π > 1
    - For this to equal `deny π`, need π' + π = π, so π' = 0
    - But `y.wf` requires `0 < π'`, contradiction
  - If `y = guar π'`: `guar π' ⊞ deny π = none` (contradiction)
- Therefore `y = empty = x`

#### Subcase 3.2: x = full
- `full ⊞ deny π = none` (contradiction with `x ⊞ z = some w`)

#### Subcase 3.3: x = deny π₁ (where 0 < π₁ < 1)
- `deny π₁ ⊞ deny π = ?`
  - If `π₁ + π < 1`: result is `some (deny (π₁ + π))`, so `w = deny (π₁ + π)`
  - If `π₁ + π = 1`: result is `some full`, so `w = full`
  - If `π₁ + π > 1`: result is `none` (contradiction)

- For `y ⊞ deny π = some w`, need same `w`:
  - If `y = empty`: `empty ⊞ deny π = some (deny π)`
    - If `w = deny (π₁ + π)` with π₁ > 0, then `deny π ≠ deny (π₁ + π)` (contradiction)
    - If `w = full`, then `deny π ≠ full` (contradiction)
  - If `y = full`: `full ⊞ deny π = none` (contradiction)
  - If `y = deny π₂`: 
    - For the same result `w`, need matching sums:
      - Case `w = deny (π₁ + π)`: requires `π₂ + π < 1` and `π₂ + π = π₁ + π`
      - Case `w = full`: requires `π₂ + π = 1` and `π₁ + π = 1`
    - In both cases: `π₂ + π = π₁ + π`, therefore `π₂ = π₁`
    - Therefore `y = deny π₂ = deny π₁ = x`
  - If `y = guar π₂`: `guar π₂ ⊞ deny π = none` (contradiction)

#### Subcase 3.4: x = guar π₁
- `guar π₁ ⊞ deny π = none` (contradiction)

### Case 4: z = guar π (where 0 < π < 1)
**Symmetric to Case 3**, replacing deny with guar throughout:

#### Subcase 4.1: x = empty
- Similar reasoning shows `y = empty = x`

#### Subcase 4.2: x = full
- Contradiction

#### Subcase 4.3: x = deny π₁
- `deny π₁ ⊞ guar π = none` (contradiction)

#### Subcase 4.4: x = guar π₁
- Similar to 3.3, cancellation on fractions gives `y = guar π₁ = x`

## Implementation Strategy

1. **Complete Case 3 (z = deny π)**:
   - Handle each subcase systematically
   - Use well-formedness to derive contradictions
   - Apply arithmetic cancellation for the deny-deny case

2. **Complete Case 4 (z = guar π)**:
   - Mirror the structure of Case 3
   - Can potentially abstract common reasoning

3. **Key lemmas needed**:
   - Arithmetic: `π₁ + π = π₂ + π → π₁ = π₂` for rationals (available via `add_right_cancel` in Mathlib)
   - Injectivity of constructors: `deny π₁ = deny π₂ → π₁ = π₂`
   - Characterization lemmas:
     - When does `x ⊞ deny π = some (deny π')`?
     - When does `x ⊞ deny π = some full`?
     - When does `x ⊞ guar π = some (guar π')`?

## Potential Simplifications

- Could define a helper lemma for the "same type" cases (deny-deny, guar-guar)
- The symmetry between deny and guar cases suggests potential for abstraction
- Consider proving the contrapositive in some subcases

## Testing the Strategy

Before implementing in Lean, verify with concrete examples:
- `deny 0.3 ⊞ deny 0.4 = some (deny 0.7)` and `deny 0.5 ⊞ deny 0.4 = some (deny 0.9)` 
  Different sums confirm cancellation works
- `deny 0.6 ⊞ deny 0.4 = some full` (sum = 1 exactly)
  Both inputs must sum to 1 with the same z

## Proof Structure Outline

```lean
cases z with
| empty => -- ✓ Already done
| full => -- ✓ Already done  
| deny π =>
  cases x with
  | empty => -- Show y must be empty
  | full => -- Contradiction
  | deny π₁ => -- Main case: use arithmetic cancellation
  | guar π₁ => -- Contradiction
| guar π =>
  -- Symmetric to deny case
```

## Critical Observations

1. **The proof is constructive**: We're not just showing existence, but computing exactly what x and y must be given the constraints.

2. **Well-formedness eliminates edge cases**: Without `0 < π < 1`, we'd have to handle π = 0 or π = 1 separately.

3. **Type safety helps**: The fact that deny and guar cannot be added together eliminates many potential cases.

4. **The hardest part**: Proving the arithmetic cancellation for same-type additions (deny+deny, guar+guar) while properly handling the boundary case where the sum equals 1.