import Plausible
import DenyguaranteeV3.Permissions

/-!
# Property-Based Tests for Permissions Theorems

This file tests the SampleableExt instances for permission types
and validates they work correctly for property-based testing.
-/

open Plausible

namespace PermissionsTests

-- Test that permission types can be sampled properly
#sample FractionDG

#sample Action

#sample PermDG

end PermissionsTests