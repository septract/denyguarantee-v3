# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

This is a Lean 4 formalization project for deny-guarantee reasoning, based on the 2009 paper "Deny-Guarantee Reasoning" by Dodds, Feng, Parkinson, and Vafeiadis. The project formalizes a compositional proof method for reasoning about dynamically scoped concurrency (fork/join operations) that extends traditional rely-guarantee reasoning.

The paper is available locally and online:
* **Local PDF**: `docs/deny-guarantee-reasoning.pdf`
* **Local text**: `docs/deny-guarantee-reasoning.txt`
* Online: https://mikedodds.github.io/files/publications/2009-03-22-deny-guarantee-reasoning.pdf
* Online: https://doi.org/10.1007/978-3-642-00590-9_26

The associated technical report is available locally and online:
* **Local PDF**: `docs/deny-guarantee-tech-report.pdf`
* **Local text**: `docs/deny-guarantee-tech-report.txt`
* Online: https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-736.pdf

## Build Commands

**Preferred (MCP Server):**
- `mcp__lean-lsp__lean_build` - Build Lean projects with detailed diagnostics and LSP restart

**Direct Lake Commands:**
- `lake build` - Build the entire project (including tests)
- `lake build DenyguaranteeV3` - Build only the main library
- `lake build Tests` - Build only the test suite
- `lake build <target file>` - Build a specific file (e.g., `lake build DenyguaranteeV3/Basic.lean`)
- `lake exe denyguarantee-v3` - Build and run the main executable
- `lake clean` - Remove build outputs
- `lake update` - Update dependencies

**Note**: Use MCP server tools for interactive development and `lake` commands for automation or when MCP is unavailable.

## Project Structure

The project follows standard Lean 4 conventions:

- **Main.lean** - Entry point for the executable that imports the main library
- **DenyguaranteeV3.lean** - Root module that imports all library components
- **DenyguaranteeV3/** - Library directory containing implementation modules
  - **Foundation.lean** - Foundational definitions and basic types
  - **Permissions.lean** - Permission algebra formalization
  - **Assertions.lean** - Assertion language and semantics
- **Tests.lean** - Root module that imports all test components
- **Tests/** - Property-based testing using Plausible framework
  - **PlausibleTests.lean** - Demonstration of Plausible testing
- **docs/** - Reference materials including local copies of papers (PDF and text formats)
- **notes/** - Planning and development notes following naming convention `<topic>_<timestamp>.md`

## Architecture

The module hierarchy follows a standard pattern where `DenyguaranteeV3.lean` serves as the root import that brings together all library components. Individual modules in `DenyguaranteeV3/` contain the actual formalization work:

- **Foundation.lean** - Basic types, definitions, and foundational structures
- **Permissions.lean** - Permission algebra with operations and properties
- **Assertions.lean** - Assertion language, semantics, and logical rules

The `Tests/` directory contains property-based tests using the Plausible framework to validate mathematical properties before formal proof development.

## Development Context

The goal is to formalize the complete deny-guarantee logic including the encoding of rely-guarantee reasoning and soundness theorems, following the mathematical development in the paper.

**Implementation Plan**: A detailed formalization plan is available in `notes/formalization_plan_2025-07-30.md`. This plan breaks down the work into 9 stages, each with specific tasks, success criteria, and dependencies.

**Progress Tracking**: See `TODO.md` for a high-level overview of completion status across all 9 stages of the formalization.

## Documentation Conventions

- **Planning notes** should be placed in `notes/` directory with naming pattern `<topic>_<timestamp>.md`
- Use ISO 8601 timestamps (YYYY-MM-DD) for consistency
- Topics should be descriptive (e.g., `permissions_system`, `operational_semantics`, `proof_strategy`)

## Lean Version

Uses Lean 4.21.0 as specified in lean-toolchain.

**CRITICAL**: **NEVER update the Lean toolchain version unless directly asked to do so**. The project must stay on Lean 4.21.0 for stability unless explicitly upgraded at the direct instruction of the user. Any dependency changes should be compatible with the current Lean version, not force a toolchain update. Always pin external dependencies to specific commits/versions that are known to work with Lean 4.21.0.

### Useful Resources
- **Loogle**: https://loogle.lean-lang.org - search over Lean and Mathlib definitions and theorems
- **Mathlib Documentation**: https://leanprover-community.github.io/mathlib4_docs/
- **Syntax/Macros Guide**: https://leanprover-community.github.io/lean4-metaprogramming-book/main/05_syntax.html - for complex notation

## Development Best Practices

When making changes to Lean proof files:

1. Make edits using `sorry` for partial proofs
2. Check builds after each edit using `mcp__lean-lsp__lean_build` or `mcp__lean-lsp__lean_diagnostic_messages` 
3. Fix any errors before proceeding to the next edit
4. Only make multiple changes at once when propagating definition changes

**Interactive Development**: Use `mcp__lean-lsp__lean_goal` and `mcp__lean-lsp__lean_hover_info` frequently to understand proof state and available tactics.

### Issue Tracking

**CRITICAL**: All issues, improvements, or future work that cannot be addressed immediately should be marked with `TODO:` comments in the code. This ensures nothing is forgotten and provides clear documentation of known limitations.

Examples:
- `-- TODO: Add decidable instances for assertion satisfaction testing`
- `-- TODO: Improve ThreadQueues Repr to show internal structure` 
- `-- TODO: Implement soundness theorem for operational semantics`

Do not leave issues unmarked or assume they will be remembered later.

### Stage Completion Verification
Before advancing to next stage:
1. Ensure no compilation errors using `mcp__lean-lsp__lean_build` or `lake build` 
2. Verify zero `sorry` statements in current stage: `grep -r "sorry" DenyguaranteeV3/`
3. Update `TODO.md` to mark stage as completed
4. Cross-reference all definitions against paper sections

**Critical**: At each implementation step, cross-reference the formalization against the original papers to ensure mathematical accuracy:
- Check definitions match the paper's notation and semantics exactly
- Verify that proof rules correspond to those presented in the paper
- Ensure operational semantics captures the intended behavior
- Validate that theorems state the correct properties as claimed in the paper

**Documentation**: Include comments in the Lean code that map back to the original paper structure:
- Reference section numbers and page numbers where definitions appear
- Quote key mathematical notation from the paper when introducing definitions
- Note correspondences between Lean types/functions and paper concepts
- Cross-reference theorem names with paper theorem numbers where applicable

Before committing, ensure:
- Build succeeds using `mcp__lean-lsp__lean_build` or `lake build` for the whole project
- All files are included in the top-level module
- All build files are updated to include new files

## Stage Progression

- **Critical**: Do not advance from one formalization stage to the next until all proofs in the current stage are complete (no `sorry` statements remaining)
- While theorem definitions and proofs should be in separate commits, both must be completed before moving to the next stage
- This ensures each stage provides a solid foundation for subsequent development

## Property-Based Testing

The project uses the **Plausible** framework for property-based testing to validate mathematical properties before formal proof development.

### Dependencies

- **Plausible**: Property-based testing framework (v4.21.0)
- **Mathlib4**: Provides mathematical foundations and testing infrastructure

### Testing Structure

- **Root module**: `Tests.lean` imports all test modules
- **Location**: All tests are located in the `Tests/` directory
- **Organization**: Test files follow the pattern `<ModuleName>Tests.lean`
  - `Tests/PlausibleTests.lean` - Demonstration of Plausible framework

### Build Commands for Tests

**MCP Server (Preferred):**
- `mcp__lean-lsp__lean_build` - Build with diagnostics and error details

**Direct Lake Commands:**
- `lake build Tests` - Build all test modules
- `lake build Tests/PlausibleTests.lean` - Build specific test file
- `lake build` - Build entire project including tests

### Testing Approaches

#### Positive Tests (Properties that should be TRUE)
```lean
example : ∀ x y : Nat, x + y = y + x := by
  plausible
```
- Uses `plausible` tactic directly
- Reports "Unable to find a counter-example" for true properties
- Completes with `sorry` when no counterexample is found

#### Negative Tests (Properties that should find counterexamples)
```lean
/-- error: Found a counter-example! -/
#guard_msgs in
example : ∀ x y : Nat, x - y = y - x := by
  plausible (config := {quiet := true})
```
- Uses `#guard_msgs` to expect specific error messages
- Uses `plausible (config := {quiet := true})` to suppress detailed output
- Tests pass when counterexamples are found as expected

### Configuration Options

- `numInst`: Number of test instances to generate (default: 100)
- `maxSize`: Maximum size of generated data
- `quiet`: Suppress detailed counterexample output
- `numRetries`: Number of retry attempts

### Integration with Development Workflow

- **Before proving theorems**: Use property tests to validate conjectures
- **During proof development**: Test edge cases that formal proofs must handle
- **After completing proofs**: Maintain tests as regression protection
- **Counterexample discovery**: Identify false conjectures before attempting proofs

## Commit Guidelines

- **Keep commit messages short and technical** - describe changes in neutral language
- **No emojis in commit messages** under any circumstances  
- **Don't describe the development process** - focus on what changed, not how it was developed
- **Theorem definitions and proofs should be in separate commits**
- First commit theorem definitions with `sorry` bodies
- Then commit proofs without editing theorem definitions

## PDF Handling

- **Converting PDFs**: Use `pdftotext` command to convert academic papers to text format for analysis
- **Local storage**: Store both PDF and converted text versions in `docs/` directory

## Lean Development with MCP Server

The Lean MCP server (`mcp__lean-lsp__*` tools) provides powerful capabilities that should be preferred over direct `lake` commands where possible:

### **Core Lean Development Tools**
- **`mcp__lean-lsp__lean_build`**: Build Lean projects and restart LSP server
- **`mcp__lean-lsp__lean_file_contents`**: Read Lean files with line numbers
- **`mcp__lean-lsp__lean_diagnostic_messages`**: Get detailed errors, warnings, and info messages

### **Interactive Proof Development** 
- **`mcp__lean-lsp__lean_goal`**: Check proof state at specific locations - essential for understanding proof progress
- **`mcp__lean-lsp__lean_hover_info`**: Get documentation and type information for terms and tactics
- **`mcp__lean-lsp__lean_completions`**: Get code completions for incomplete expressions
- **`mcp__lean-lsp__lean_term_goal`**: Get expected types at specific locations

### **Theorem and Definition Search**
- **`mcp__lean-lsp__lean_leansearch`**: Search theorems using natural language queries
- **`mcp__lean-lsp__lean_loogle`**: Search by type signatures, names, or subexpressions  
- **`mcp__lean-lsp__lean_state_search`**: Find theorems based on current proof state
- **`mcp__lean-lsp__lean_hammer_premise`**: Find relevant premises for proof goals

### **Advanced Features**
- **`mcp__lean-lsp__lean_multi_attempt`**: Test multiple proof approaches simultaneously
- **`mcp__lean-lsp__lean_declaration_file`**: Find where symbols are declared

### **Best Practices**
- **Use MCP tools over `lake` commands** when available - they provide richer information and better error handling
- **Leverage proof state tools** (`lean_goal`, `lean_hover_info`) frequently during proof development
- **Search capabilities** are invaluable for discovering existing theorems and avoiding duplicate work
- **Interactive development** with MCP tools enables rapid iteration and debugging

- Before creating a commit, all linter warnings should be addressed
- Never under any circumstances introduce unchecked assumptions by any means other than through 'sorry' on proofs. This is high priority