import Plausible

/-!
# Plausible Property-Based Testing Demo

This file demonstrates the Plausible framework for property-based testing in Lean 4.
It shows both positive tests (properties that should hold) and negative tests
(properties that should find counterexamples).

## Usage
- `plausible` tactic: Tests properties and uses `sorry` if no counterexample is found
- `#guard_msgs`: Expects specific messages, useful for negative tests
-/

open Plausible

namespace PlausibleTests

/-! ## Positive Tests: Properties that should be TRUE -/
section PositiveTests

-- Test 1: Addition commutes for natural numbers
example : ∀ x y : Nat, x + y = y + x := by
  plausible

-- Test 2: List reverse is involutive
example : ∀ xs : List Nat, xs.reverse.reverse = xs := by
  plausible

-- Test 3: Integer addition is associative
example : ∀ x y z : Int, (x + y) + z = x + (y + z) := by
  plausible

-- Test 4: List append is associative
example : ∀ xs ys zs : List Nat, (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  plausible

end PositiveTests

/-! ## Negative Tests: Properties that should find counterexamples -/
section NegativeTests

-- Test 1: Subtraction does NOT commute
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ x y : Nat, x - y = y - x := by
  plausible (config := {quiet := true})

-- Test 2: List append length is NOT just the first list's length
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ xs ys : List Nat, (xs ++ ys).length = xs.length := by
  plausible (config := {quiet := true})

-- Test 3: Division is NOT associative
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ x y z : Nat, x ≠ 0 → y ≠ 0 → z ≠ 0 → (x / y) / z = x / (y / z) := by
  plausible (config := {quiet := true})

-- Test 4: List.take doesn't always return the full list
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ (n : Nat) (xs : List Nat), xs.take n = xs := by
  plausible (config := {quiet := true})

-- Test 5: Arrays with equal size are NOT necessarily equal
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ (xs ys : Array Nat), xs.size = ys.size → xs = ys := by
  plausible (config := {quiet := true})

end NegativeTests

/-! ## Demonstrating different configurations -/
section Configurations

-- Using more test instances for better coverage
example : ∀ x y : Nat, x + y = y + x := by
  plausible (config := {numInst := 1000})

-- Using verbose mode (commented as it produces a lot of output)
-- example : ∀ x y : Nat, x + y = y + x := by
--   plausible (config := {numInst := 10, maxSize := 5, numRetries := 10})

end Configurations

/-! ## Validation: Negative tests properly catch unexpected successes -/
section ValidationTests

-- This demonstrates that #guard_msgs properly fails if expected counterexamples aren't found
-- The test below is commented because it would cause build failure (which is the correct behavior):

-- /-- error: Found a counter-example! -/
-- #guard_msgs in  
-- example : ∀ x y : Nat, x + y = y + x := by  -- TRUE property, so no counterexample
--   plausible (config := {quiet := true})
-- 
-- When uncommented, this produces:
-- "❌️ Docstring on `#guard_msgs` does not match generated message"
-- This confirms our negative tests will fail if properties are unexpectedly true.

end ValidationTests

/-! ## Uniform Sampling from Finite Types: The Gen.elements Solution -/
section UniformSampling

/-!
### Important Note on Uniform Sampling

⚠️ `SampleableExt.interpSample (Fin n)` does NOT provide uniform distribution, 
which causes tests with preconditions like `x ≠ y` to fail with "Gave up" messages.
String generators are similarly biased toward empty strings.

✅ **Solution**: Use `Gen.elements` for perfect uniform sampling from finite types.
-/

-- Example 1: Simple 3-element type with uniform sampling
inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr

instance : Inhabited Color where
  default := Color.red

instance : Shrinkable Color where
  shrink _ := []

-- The key pattern: Use Gen.elements for uniform sampling!  
instance : SampleableExt Color := 
  SampleableExt.mkSelfContained (Gen.elements [Color.red, Color.green, Color.blue] (by decide))

-- Test: This should easily satisfy preconditions like x ≠ y
example : ∀ (x y : Color), x ≠ y → x ≠ y := by
  plausible (config := {numInst := 100})

-- Test: Should find counterexamples for false universal claims  
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ (x y : Color), x ≠ y := by
  plausible (config := {quiet := true})

-- Demonstrate the uniform sampling works by showing sample output
-- Uncomment the next line to see uniform distribution:
-- #eval do IO.println "Color samples:"; for _ in [0:10] do IO.print s!"{← (Gen.elements [Color.red, Color.green, Color.blue] (by decide)).run 10} "

-- Sampling demonstration (produces roughly equal distribution):
-- #sample Color  -- Uncomment to see random samples

-- Example 2: Larger finite type (6 elements)
inductive Direction where
  | north | south | east | west | up | down
  deriving DecidableEq, Repr

instance : Inhabited Direction where
  default := Direction.north

instance : Shrinkable Direction where
  shrink d := match d with
    | Direction.north => []
    | _ => [Direction.north]

instance : SampleableExt Direction := 
  SampleableExt.mkSelfContained (Gen.elements [
    Direction.north, Direction.south, Direction.east, 
    Direction.west, Direction.up, Direction.down
  ] (by decide))

-- Test: Preconditions work well with uniform sampling
example : ∀ (d1 d2 : Direction), d1 ≠ d2 → d1 ≠ d2 := by
  plausible (config := {numInst := 200})

/-!
### Key Pattern for Custom Finite Types:

```lean
instance : SampleableExt MyType := 
  SampleableExt.mkSelfContained (Gen.elements [
    MyType.constructor1, 
    MyType.constructor2,
    -- ... all constructors
  ] (by decide))
```

This provides:
- Perfect uniform distribution across constructors
- Reliable satisfaction of preconditions like `x ≠ y`
- Efficient property-based testing without bias
-/

end UniformSampling

end PlausibleTests