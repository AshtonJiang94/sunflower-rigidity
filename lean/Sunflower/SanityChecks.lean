import Sunflower.Warmup
import Sunflower.Theorem4
import Sunflower.Theorem6
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Finite Instantiations & Sanity Checks

Direct instantiations of `theorem4_fixed_anchor_dim`, `theorem4_full_dim`,
`theorem4_minimal_unique_and_nonzero`, and `theorem6_four_petal_corollary`
matching the finite-field and rational test instances in `verify_new_structure.py`
and contrasting with `proposition20_gf4_example`.
-/

open scoped BigOperators Finset
open Module

namespace Sunflower

section SanityChecks

private def finToRatEmbedding (D : ℕ) : Fin D ↪ ℚ where
  toFun i := (i.1 : ℚ)
  inj' _ _ h := Fin.ext (Nat.cast_injective h)

/-- `D = 4` over `GF(4)`, minimal profile `(1, 2)`:
`L_a = 0`, `L = 0`, unique normalized anchored detector, and all rainbow values nonzero. -/
theorem sanity_gf4_minimal (a : GF4) :
    let embed : GF4 ↪ GF4 := Function.Embedding.refl GF4
    let d : Fin 2 → ℕ := ![1, 2]
    let U : Fin 2 → Submodule GF4 (GF4 → GF4) := fun i => polyEvalSpace embed (d i)
    (fixedAnchorDetectors U a : Set ((Fin 2 → GF4) → GF4)).Nonempty ∧
    Module.finrank GF4 (fixedAnchorDetectors U a).direction = 0 ∧
    (anchoredDetectors U : Set ((Fin 3 → GF4) → GF4)).Nonempty ∧
    Module.finrank GF4 (anchoredDetectors U).direction = 0 ∧
    (∃! Q : (Fin 3 → GF4) → GF4, Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q) ∧
    (∀ Q : (Fin 3 → GF4) → GF4,
      Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q → AllRainbowNonzero Q) := by
  intro embed d U
  have hMDS : ∀ i : Fin 2, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, GF4.card_eq_four])
  have hd_lt : ∀ i : Fin 2, d i < Fintype.card GF4 := fun i => by
    fin_cases i <;> simp [d, GF4.card_eq_four]
  have hfeas : ∀ i : Fin 2, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hd_min : ∀ i : Fin 2, d i = i.1 + 1 := fun i => by
    fin_cases i <;> rfl
  obtain ⟨hne_a, hdim_a⟩ := theorem4_fixed_anchor_dim (by decide) hMDS hd_lt hfeas a
  obtain ⟨hne_full, hdim_full⟩ := theorem4_full_dim (by decide) hMDS hd_lt hfeas
  obtain ⟨huniq, hrain⟩ := theorem4_minimal_unique_and_nonzero (by decide) hMDS hd_lt hd_min
  rw [GF4.card_eq_four, Fin.prod_univ_two] at hdim_a hdim_full
  dsimp [d] at hdim_a hdim_full
  exact ⟨hne_a, hdim_a, hne_full, hdim_full, huniq, hrain⟩

/-- `D = 4` over `GF(4)`, profile `(2, 2)`: `L_a = 2` and `L = 8`. -/
theorem sanity_gf4_two_two (a : GF4) :
    let embed : GF4 ↪ GF4 := Function.Embedding.refl GF4
    let d : Fin 2 → ℕ := ![2, 2]
    let U : Fin 2 → Submodule GF4 (GF4 → GF4) := fun i => polyEvalSpace embed (d i)
    Module.finrank GF4 (fixedAnchorDetectors U a).direction = 2 ∧
    Module.finrank GF4 (anchoredDetectors U).direction = 8 := by
  intro embed d U
  have hMDS : ∀ i : Fin 2, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, GF4.card_eq_four])
  have hd_lt : ∀ i : Fin 2, d i < Fintype.card GF4 := fun i => by
    fin_cases i <;> simp [d, GF4.card_eq_four]
  have hfeas : ∀ i : Fin 2, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hdim_a := (theorem4_fixed_anchor_dim (by decide) hMDS hd_lt hfeas a).2
  have hdim_full := (theorem4_full_dim (by decide) hMDS hd_lt hfeas).2
  rw [GF4.card_eq_four, Fin.prod_univ_two] at hdim_a hdim_full
  dsimp [d] at hdim_a hdim_full
  exact ⟨hdim_a, hdim_full⟩

/-- `D = 5` over `ZMod 5`, profile `(1, 2, 3)`: `L = 0`. -/
theorem sanity_zmod5_one_two_three :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let embed : ZMod 5 ↪ ZMod 5 := Function.Embedding.refl (ZMod 5)
    let d : Fin 3 → ℕ := ![1, 2, 3]
    let U : Fin 3 → Submodule (ZMod 5) (ZMod 5 → ZMod 5) := fun i => polyEvalSpace embed (d i)
    Module.finrank (ZMod 5) (anchoredDetectors U).direction = 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro embed d U
  have hMDS : ∀ i : Fin 3, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, ZMod.card])
  have hd_lt : ∀ i : Fin 3, d i < Fintype.card (ZMod 5) := fun i => by
    fin_cases i <;> simp [d, ZMod.card]
  have hfeas : ∀ i : Fin 3, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hdim := (theorem4_full_dim (by decide) hMDS hd_lt hfeas).2
  rw [ZMod.card, Fin.prod_univ_three] at hdim
  dsimp [d] at hdim
  exact hdim

/-- `D = 5` over `ZMod 5`, profile `(2, 2, 3)`: `L = 30`. -/
theorem sanity_zmod5_two_two_three :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let embed : ZMod 5 ↪ ZMod 5 := Function.Embedding.refl (ZMod 5)
    let d : Fin 3 → ℕ := ![2, 2, 3]
    let U : Fin 3 → Submodule (ZMod 5) (ZMod 5 → ZMod 5) := fun i => polyEvalSpace embed (d i)
    Module.finrank (ZMod 5) (anchoredDetectors U).direction = 30 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro embed d U
  have hMDS : ∀ i : Fin 3, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, ZMod.card])
  have hd_lt : ∀ i : Fin 3, d i < Fintype.card (ZMod 5) := fun i => by
    fin_cases i <;> simp [d, ZMod.card]
  have hfeas : ∀ i : Fin 3, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hdim := (theorem4_full_dim (by decide) hMDS hd_lt hfeas).2
  rw [ZMod.card, Fin.prod_univ_three] at hdim
  dsimp [d] at hdim
  exact hdim

/-- `D = 5` over `ZMod 5`, profile `(2, 3, 3)`: `L = 60`. -/
theorem sanity_zmod5_two_three_three :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let embed : ZMod 5 ↪ ZMod 5 := Function.Embedding.refl (ZMod 5)
    let d : Fin 3 → ℕ := ![2, 3, 3]
    let U : Fin 3 → Submodule (ZMod 5) (ZMod 5 → ZMod 5) := fun i => polyEvalSpace embed (d i)
    Module.finrank (ZMod 5) (anchoredDetectors U).direction = 60 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro embed d U
  have hMDS : ∀ i : Fin 3, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, ZMod.card])
  have hd_lt : ∀ i : Fin 3, d i < Fintype.card (ZMod 5) := fun i => by
    fin_cases i <;> simp [d, ZMod.card]
  have hfeas : ∀ i : Fin 3, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hdim := (theorem4_full_dim (by decide) hMDS hd_lt hfeas).2
  rw [ZMod.card, Fin.prod_univ_three] at hdim
  dsimp [d] at hdim
  exact hdim

/-- `D = 6` over `ℚ`, profile `(2, 3, 4)`: `L = 216`. -/
theorem sanity_rat_d6_two_three_four :
    let embed : Fin 6 ↪ ℚ := finToRatEmbedding 6
    let d : Fin 3 → ℕ := ![2, 3, 4]
    let U : Fin 3 → Submodule ℚ (Fin 6 → ℚ) := fun i => polyEvalSpace embed (d i)
    Module.finrank ℚ (anchoredDetectors U).direction = 216 := by
  intro embed d U
  have hMDS : ∀ i : Fin 3, IsMDS (U i) (d i) := fun i =>
    polyEvalSpace_isMDS embed (d i) (by
      fin_cases i <;> simp [d, Fintype.card_fin])
  have hd_lt : ∀ i : Fin 3, d i < Fintype.card (Fin 6) := fun i => by
    fin_cases i <;> simp [d, Fintype.card_fin]
  have hfeas : ∀ i : Fin 3, i.1 + 1 ≤ d i := fun i => by
    fin_cases i <;> decide
  have hdim := (theorem4_full_dim (by decide) hMDS hd_lt hfeas).2
  rw [Fintype.card_fin, Fin.prod_univ_three] at hdim
  dsimp [d] at hdim
  exact hdim

/-- Over `ℚ` (`D = 4`), `theorem6_four_petal_corollary` rules out any normalized
detector in profile `(1, 1, 1, 3)` — in direct contrast to `proposition20_gf4_example` over `GF(4)`.
Also verifies the unsorted lower bound on `(1, 0, 2, 2)`. -/
theorem sanity_rat_d4_four_petal_obstruction :
    let embed : Fin 4 ↪ ℚ := finToRatEmbedding 4
    (¬ ∃ Q ∈ allDirSpace (fun i : Fin 4 => polyEvalSpace embed ((![1, 1, 1, 3] : Fin 4 → ℕ) i)),
        IsNormalizedDetector Q) ∧
    (¬ ∃ Q ∈ allDirSpace (fun i : Fin 4 => polyEvalSpace embed ((![1, 0, 2, 2] : Fin 4 → ℕ) i)),
        IsNormalizedDetector Q) := by
  intro embed
  constructor
  · have hcor := theorem6_four_petal_corollary embed (by simp [Fintype.card_fin])
      (d := ![1, 1, 1, 3]) (fun i => by fin_cases i <;> simp [Fintype.card_fin])
    exact hcor.2 (fun i => by fin_cases i <;> decide) (by decide)
  · intro hex
    have hcor := theorem6_four_petal_corollary embed (by simp [Fintype.card_fin])
      (d := ![1, 0, 2, 2]) (fun i => by fin_cases i <;> simp [Fintype.card_fin])
    have hge := hcor.1 hex
    have hsum : (∑ i : Fin 4, (![1, 0, 2, 2] : Fin 4 → ℕ) i) = 5 := by decide
    omega

end SanityChecks

end Sunflower
