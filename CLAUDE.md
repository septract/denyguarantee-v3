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

- `lake build` - Build the entire project
- `lake build <target file>` - Build a specific file (e.g., `lake build DenyguaranteeV3/Basic.lean`)
- `lake exe denyguarantee-v3` - Build and run the main executable
- `lake clean` - Remove build outputs
- `lake update` - Update dependencies

## Project Structure

The project follows standard Lean 4 conventions:

- **Main.lean** - Entry point for the executable that imports the main library
- **DenyguaranteeV3.lean** - Root module that imports all library components
- **DenyguaranteeV3/** - Library directory containing implementation modules
  - **Basic.lean** - Basic definitions and utilities
- **docs/** - Reference materials including local copies of papers (PDF and text formats)
- **notes/** - Planning and development notes following naming convention `<topic>_<timestamp>.md`

## Architecture

The module hierarchy follows a standard pattern where `DenyguaranteeV3.lean` serves as the root import that brings together all library components. Individual modules in `DenyguaranteeV3/` contain the actual formalization work, with `Basic.lean` providing foundational definitions.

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

**CRITICAL**: **NEVER update the Lean toolchain version**. The project must stay on Lean 4.21.0 for stability. Any dependency changes should be compatible with the current Lean version, not force a toolchain update. Always pin external dependencies to specific commits/versions that are known to work with Lean 4.21.0.

### Useful Resources
- **Loogle**: https://loogle.lean-lang.org - search over Lean and Mathlib definitions and theorems
- **Mathlib Documentation**: https://leanprover-community.github.io/mathlib4_docs/
- **Syntax/Macros Guide**: https://leanprover-community.github.io/lean4-metaprogramming-book/main/05_syntax.html - for complex notation

## Development Best Practices

When making changes to Lean proof files:

1. Make edits using `sorry` for partial proofs
2. Run `lake build <target file>` after each edit to check it builds
3. Fix any errors before proceeding to the next edit
4. Only make multiple changes at once when propagating definition changes

### Stage Completion Verification
Before advancing to next stage:
1. Run `lake build` to ensure no compilation errors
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
- `lake build` succeeds for the whole project
- All files are included in the top-level module
- All build files are updated to include new files

## Stage Progression

- **Critical**: Do not advance from one formalization stage to the next until all proofs in the current stage are complete (no `sorry` statements remaining)
- While theorem definitions and proofs should be in separate commits, both must be completed before moving to the next stage
- This ensures each stage provides a solid foundation for subsequent development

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
