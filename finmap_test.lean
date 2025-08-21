import Mathlib.Data.Finmap

-- Test what Finmap provides
def testType : Type := Finmap (fun _ : Nat => String)

#check Finmap.nil
#check Finmap.empty
#check Finmap.union
#check Finmap.lookup
#check Finmap.insert
#check Finmap.erase
#check Finmap.singleton

-- Check if EmptyCollection instance exists
#check (∅ : testType)

-- Check available constructors
#print Finmap