# Sunflower Lean 4 Verification Package

## Contents

- `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`: Pinned Lean (`leanprover/lean4:v4.20.0`) and Mathlib (`v4.20.0`) project configuration with `autoImplicit := false`.
- `Sunflower.lean` and `Sunflower/*.lean`: Complete Lean 4 formalization (`Defs.lean`, `MDSDuality.lean`, `Theorem4.lean`, `Theorem6.lean`, `Warmup.lean`, `SanityChecks.lean`, `Verification.lean`).
- `.lake/build/`: Pre-compiled Windows Lean build artifacts (`.olean`, `.ilean`, `.c`) for `Sunflower`. (`Mathlib` dependencies in `.lake/packages/` are omitted due to size and are pinned via `lake-manifest.json`.)
- `STATUS.md`: Detailed formalization status, verified theorems, scope notes, and axiom summary.
- `VERIFICATION_LOG.txt`: Captured verification run output (`lean --version`, `lake build`, `lake env lean Sunflower/Verification.lean`, and SHA-256 hashes of all source/config files).

## Re-verifying on Another Machine (Cross-Platform / CI)

> **Note**: `.lake/build/` in this archive contains Windows-built artifacts. On Linux, macOS, or in CI environments, clean the local build directory first before fetching Mathlib cache and rebuilding.

1. Install Lean 4 via `elan` (`lean-toolchain` automatically selects `leanprover/lean4:v4.20.0`).
2. Extract this archive and open a terminal in the extracted folder.
3. Run:
   ```bash
   lake clean
   lake exe cache get
   lake build
   lake env lean Sunflower/Verification.lean
   ```
4. Confirm zero errors/warnings, zero `sorry`/`admit`/`axiom`/`native_decide`, and that every `#print axioms` output lists only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
