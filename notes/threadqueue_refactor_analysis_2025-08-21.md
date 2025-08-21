# ThreadQueue Refactor Analysis

## The Problem

The current `List (ThreadIDs × Assertion)` representation breaks commutativity of union:
- `List.append` is NOT commutative
- This makes `thread_queues_union_comm` unprovable 
- This blocks the proof of `star_comm` (separating conjunction commutativity)

## Mathematical Requirements

From the paper (tech report, page 11):
- `γ ∈ ThreadQueues = ThreadIDs →ᶠⁱⁿ Assertion` 
- Thread queues are **finite partial functions** from thread IDs to assertions
- The union operation `⊎` is defined as **disjoint union of sets**

Key properties needed:
1. **Function property**: Each thread ID maps to at most ONE assertion
2. **Disjoint union**: `γ₁ ⊎ γ₂` is only defined when domains are disjoint
3. **Commutativity**: `γ₁ ⊎ γ₂ = γ₂ ⊎ γ₁` when both are defined

## Analysis of Finset Approach

### Would `Finset (ThreadIDs × Assertion)` work?

**NO**, and here's why:

1. **Duplicate thread IDs are problematic**: 
   - Finset would allow `{(t₁, P), (t₁, Q)}` where `P ≠ Q`
   - This violates the function property - a thread can't have two different postconditions
   - The paper explicitly requires a **partial function**, not a relation

2. **Semantic correctness issues**:
   - The Thread assertion semantics: `γ = singleton t P` 
   - This means the queue contains EXACTLY thread t with assertion P
   - With Finset, we'd need extra well-formedness conditions to ensure uniqueness

3. **Union operation complications**:
   - With Finset: `{(t, P)} ∪ {(t, Q)}` = `{(t, P), (t, Q)}` when `P ≠ Q`
   - This should be undefined (return `none`) per the paper's disjoint union
   - We'd need custom union logic to check for key conflicts

## Better Alternatives

### Option 1: Finmap (Finite Map) - **BEST CHOICE**
```lean
def ThreadQueues : Type := Finmap (fun _ : ThreadIDs => Assertion)
```

**Pros:**
- Directly represents finite partial functions
- Guarantees uniqueness of thread IDs
- Union with disjointness check is natural
- Mathlib has `Finmap.Disjoint` and union operations

**Cons:**
- Previous attempt had issues (but solvable)
- Union returns `Option`, needs careful handling
- Some noncomputable instances

### Option 2: Custom Wrapper Around TreeMap
```lean
structure ThreadQueues where
  map : Std.TreeMap ThreadIDs Assertion compare
  finite : Finset ThreadIDs -- Track domain for finiteness
  domain_match : ∀ t, t ∈ finite ↔ map.contains t
```

**Pros:**
- Full control over implementation
- Can make union commutative by construction
- Decidable equality easy to implement

**Cons:**
- More boilerplate code
- Need to prove properties manually
- Diverges from standard Mathlib patterns

### Option 3: Association List with Canonical Ordering
```lean
structure ThreadQueues where
  list : List (ThreadIDs × Assertion)
  sorted : list.map Prod.fst |>.Sorted
  nodup : list.map Prod.fst |>.Nodup
```

**Pros:**
- List-based, familiar structure
- Canonical form ensures commutativity
- Decidable operations

**Cons:**
- Complex invariants to maintain
- Every operation needs to re-sort
- Performance overhead

## Recommendation

**Use Finmap with proper fixes:**

1. The mathematical model explicitly requires finite partial functions
2. Finmap is the correct abstraction - it's literally "finite map"
3. The previous issues are solvable:
   - Union: Define a custom union that properly handles the Option
   - Decidability: Most operations can be made decidable
   - PBT: Can generate finite explicit mappings for testing

## Implementation Strategy for Finmap

### Key Fixes Needed:

1. **Union operation**:
```lean
def union (γ₁ γ₂ : ThreadQueues) : Option ThreadQueues :=
  if h : Finmap.Disjoint γ₁ γ₂ then
    some (γ₁.union' γ₂ h) -- Use union' with disjointness proof
  else
    none
```

2. **Decidability instances**:
- Make Assertion have DecidableEq
- Use `deriving DecidableEq` where possible
- Provide manual instances only where necessary

3. **Commutativity proof**:
```lean
lemma thread_queues_union_comm (γ₁ γ₂ : ThreadQueues) :
  γ₁.union γ₂ = γ₂.union γ₁ := by
  unfold union
  -- Use Finmap.Disjoint.symm_iff and Finmap.union_comm
```

4. **PBT compatibility**:
- Keep generators simple with explicit finite domains
- Use `Finmap.singleton` and `Finmap.insert` to build test cases
- Avoid generating large maps

## Risks and Mitigation

1. **Risk**: Finmap might not have all needed theorems
   - **Mitigation**: Check Mathlib docs first, prove missing lemmas

2. **Risk**: Noncomputable instances break PBT
   - **Mitigation**: Make only Repr noncomputable, keep operations decidable

3. **Risk**: Complex migration like before
   - **Mitigation**: Do incremental changes, test at each step

## Conclusion

Finmap is the mathematically correct choice. The issues from the previous attempt are implementation details that can be fixed with proper understanding of the Finmap API. Finset would be incorrect as it doesn't enforce the function property required by the paper.