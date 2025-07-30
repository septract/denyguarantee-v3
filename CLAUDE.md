# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

This is a Lean 4 formalization project for deny-guarantee reasoning, based on the 2009 paper "Deny-Guarantee Reasoning" by Dodds, Feng, Parkinson, and Vafeiadis. The project formalizes a compositional proof method for reasoning about dynamically scoped concurrency (fork/join operations) that extends traditional rely-guarantee reasoning.

The paper is located online in the following places: 
* https://mikedodds.github.io/files/publications/2009-03-22-deny-guarantee-reasoning.pdf
* https://doi.org/10.1007/978-3-642-00590-9_26

The associated technical report is located here: 
* https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-736.pdf

## Build Commands

- `lake build` - Build the entire project
- `lake exe denyguarantee-v3` - Build and run the main executable
- `lake clean` - Remove build outputs
- `lake update` - Update dependencies

## Project Structure

The project follows standard Lean 4 conventions:

- **Main.lean** - Entry point for the executable that imports the main library
- **DenyguaranteeV2.lean** - Root module that imports all library components
- **notes/** - Planning and development notes following naming convention `<topic>_<timestamp>.md`

## Development Context

The goal is to formalize the complete deny-guarantee logic including the encoding of rely-guarantee reasoning and soundness theorems, following the mathematical development in the paper.

## Documentation Conventions

- **Planning notes** should be placed in `notes/` directory with naming pattern `<topic>_<timestamp>.md`
- Use ISO 8601 timestamps (YYYY-MM-DD) for consistency
- Topics should be descriptive (e.g., `permissions_system`, `operational_semantics`, `proof_strategy`)

## Lean Version

Uses Lean 4.21.0 as specified in lean-toolchain.

## Development Best Practices

