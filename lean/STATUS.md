# Sunflower Detector Lean 4 Formalization Status

- **Project Root**: `C:\Users\JZC\.gemini\antigravity\scratch\sunflower-lean`
- **Toolchain**: `leanprover/lean4:v4.20.0` (`Mathlib v4.20.0`)
- **Compiler Options**: `autoImplicit := false` enabled in `lakefile.lean`
- **Build Command**: Clean rebuild (`lake build` after clearing `.lake/build`) — exited with code `0` (`Build completed successfully.`, 0 errors, 0 warnings)
- **Axiom Check Command**: `lake env lean Sunflower/Verification.lean` — exited with code `0`
- **Forbidden Tokens Scan**: Case-sensitive scan across `Sunflower.lean` and `Sunflower/*.lean` for `\bsorry\b`, `\bsorryAx\b`, `\badmit\b`, `\baxiom\b`, `\bnative_decide\b`, and `\bLean\.ofReduceBool\b` returned **0 matches**.

---

## Verified Modules & Core Theorems

1. **`Sunflower/Defs.lean`**
   - Core definitions: `pairing`, `perp`, `IsMonochromatic`, `IsRainbow`, `IsMixed`, `IsNormalizedDetector`, `AllRainbowNonzero`, `sliceSubspace`, `fixedAnchorSpace`, `anchoredSpace`, `allDirSpace`, `tensorSpace`, `restrictTo`, `IsMDS`, `polyEvalSpace`.
   - Core lemma: `polyEvalSpace_isMDS` (polynomial evaluation subspaces satisfy the MDS property), `mem_anchoredSpace_iff`, and contraction vanishing lemmas.

2. **`Sunflower/MDSDuality.lean`**
   - `finrank_perp`
   - `lemma2_dual_mds` (MDS duality)
   - `lemma2_exact_support` (exact support characterization)
   - `finrank_tensorSpace`
   - `mem_fixedAnchorSpace_iff_orthogonal_tensorSpace`
   - `omega`, `card_omega`, `lemma3_distinct_grid` (distinct-coordinate grid lemma)

3. **`Sunflower/Theorem4.lean`**
   - `fixedAnchorDetectors`, `anchoredDetectors`
   - `theorem4_exists_iff` (existence iff `d_i ≥ i` for sorted dimensions, `1 ≤ m`)
   - `theorem4_fixed_anchor_dim` (`L_a = (D - 1)⋯(D - m) - ∏(D - d_i)`)
   - `theorem4_full_dim` (`L = D * L_a`)
   - `theorem4_minimal_unique_and_nonzero` (uniqueness of minimal profile detector and all-nonzero rainbow values)

4. **`Sunflower/Theorem6.lean`**
   - Lagrange sign-weight construction: `lagrangeWeight`, `lagrangeWeight_mem_perp`, `lagrangeWeight_sign_initial_segment`
   - `theorem6_exists_iff` (even-petal all-direction detector existence over ordered fields `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`)
   - `theorem6_sum_ge` (`∑ d_i ≥ k(k - 1)/2`)
   - `theorem6_equality_rigidity` (equality iff permutation of `(0, ..., k - 1)`, unique normalized detector, and all rainbow values nonzero)
   - `theorem6_four_petal_corollary` (symmetrized 4-petal corollary: `∑ d_i ≥ 6` without requiring `Monotone d`, and no all-positive profile with `∑ d_i = 6` admits a normalized detector)

5. **`Sunflower/Warmup.lean`**
   - `proposition7_three_petal_counterexample` (`k = 3`, profile `(1, 1, 1)`, rainbow value `-1/2`)
   - `proposition20_gf4_example` (concrete `GF4`, 37-term polynomial certificate `gf4Poly` in profile `(1, 1, 1, 3)`, verified via kernel `decide`/`rfl`)
   - `GF4` 2-MDS check (`polyEvalSpace` with `d = 2`)

6. **`Sunflower/SanityChecks.lean`**
   - Direct concrete instantiations of the main theorems (no pure arithmetic shortcuts):
     - `sanity_gf4_minimal`: `D = 4`, `GF4`, profile `(1, 2)` instantiating `theorem4_fixed_anchor_dim` (`L_a = 0`), `theorem4_full_dim` (`L = 0`), and `theorem4_minimal_unique_and_nonzero`
     - `sanity_gf4_two_two`: `D = 4`, `GF4`, profile `(2, 2)` instantiating `theorem4_fixed_anchor_dim` (`L_a = 2`) and `theorem4_full_dim` (`L = 8`)
     - `sanity_zmod5_one_two_three`, `sanity_zmod5_two_two_three`, `sanity_zmod5_two_three_three`: `D = 5`, `ZMod 5`, instantiating `theorem4_full_dim` (`L = 0, 30, 60`)
     - `sanity_rat_d6_two_three_four`: `D = 6`, `ℚ`, profile `(2, 3, 4)` instantiating `theorem4_full_dim` (`L = 216`)
     - `sanity_rat_d4_four_petal_obstruction`: `D = 4`, `ℚ`, instantiating `theorem6_four_petal_corollary` on `(1, 1, 1, 3)` (contrasting with `proposition20_gf4_example` over `GF(4)`) and unsorted `(1, 0, 2, 2)`

7. **`Sunflower.lean` & `Sunflower/Verification.lean`**
   - `Sunflower.lean` imports `Defs`, `Warmup`, `MDSDuality`, `Theorem4`, `Theorem6`, and `SanityChecks`.
   - `Sunflower/Verification.lean` imports `Sunflower` and runs `#print axioms` on all 14 core theorems and 7 concrete sanity-check theorems (21 theorems total).

---

## Explicitly Excluded Scope (per `BRIEF.md`)

The following sections and statements in `SUB.tex` were explicitly excluded from formalization scope:
- §7 onward (counting optimization, relative entropy, `D = 25`, `γ ≈ 0.34939`, Propositions 8, 11–18)
- Propositions 19 and 21
- The §7 cylinder-cover asymptotic cost `4` claim inside Proposition 20

---

## Formalization Fidelity Notes

- **Theorem 4 (`hm : 1 ≤ m`)**: `SUB.tex` §1 specifies `m = k - 1 ≥ 2`. When `m = 0`, `anchoredSpace U = ⊥` cannot contain a normalized detector even though `∀ i : Fin 0, i + 1 ≤ d i` holds vacuously. `Sunflower/Theorem4.lean` states `hm : 1 ≤ m`, covering all `m ≥ 1`.
- **Theorem 6 (`hk_pos : 0 < k`)**: `SUB.tex` §6 states `k` even; `0` is vacuously even with `Fin 0` empty, whereas `k = m + 1 ≥ 3` in §1. `Sunflower/Theorem6.lean` explicitly requires `hk_pos : 0 < k`.
- **Proposition 20 Scope**: Formalizes `GF4`, the 37-term polynomial, normalized-detector property, all-nonzero rainbow values, agreement with `(a₀ + a₁) / (a₀ + a₂)` and the eq. (15) detector, and membership in profile `(1, 1, 1, 3)`. The §7 cylinder-cover cost claim is excluded with §7.

---

## Exact `#print axioms` Output

Output of `lake env lean Sunflower/Verification.lean`:

```text
'Sunflower.polyEvalSpace_isMDS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.proposition7_three_petal_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.proposition20_gf4_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.lemma2_dual_mds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.lemma2_exact_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.lemma3_distinct_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem4_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem4_fixed_anchor_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem4_full_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem4_minimal_unique_and_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem6_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem6_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem6_equality_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.theorem6_four_petal_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_gf4_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_gf4_two_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_zmod5_one_two_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_zmod5_two_two_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_zmod5_two_three_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_rat_d6_two_three_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sunflower.sanity_rat_d4_four_petal_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
