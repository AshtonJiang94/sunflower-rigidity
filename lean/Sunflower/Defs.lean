import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Core Definitions for Sunflower Detectors and Specified MDS Spaces

Formalizes §3 of `Sunflower_Integrated_Structure_and_Optimization_EN_20261117_1028_SUB.tex`:
- Nondegenerate bilinear pairing `<f, h> = ∑ a, f a * h a` and orthogonal complement `perp`.
- Monochromatic, rainbow, and mixed tuples; normalized detectors and all-nonzero rainbow condition.
- Slice subspaces, fixed-anchor decomposition space, anchored space, all-direction space,
  and tensor product space `⨅ i, sliceSubspace i (W i)`.
- MDS spaces and polynomial evaluation spaces `polyEvalSpace`, including proof that
  `polyEvalSpace embed d` is `d`-MDS whenever `d ≤ Fintype.card A`.
- Dual contraction vanishing lemmas on `sliceSubspace`, `fixedAnchorSpace`, `anchoredSpace`,
  and `allDirSpace`.
-/

noncomputable section

open scoped BigOperators Finset
open Module

namespace Sunflower

section Pairing

variable {K A : Type*} [Field K] [Fintype A]

/-- Nondegenerate bilinear pairing `⟨f, h⟩ = ∑ a ∈ A, f a * h a` without conjugation (§3). -/
def pairing (f h : A → K) : K :=
  ∑ a : A, f a * h a

@[simp]
lemma pairing_zero_left (h : A → K) : pairing (0 : A → K) h = 0 := by
  simp [pairing]

@[simp]
lemma pairing_zero_right (f : A → K) : pairing f (0 : A → K) = 0 := by
  simp [pairing]

lemma pairing_add_left (f₁ f₂ h : A → K) :
    pairing (f₁ + f₂) h = pairing f₁ h + pairing f₂ h := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma pairing_add_right (f h₁ h₂ : A → K) :
    pairing f (h₁ + h₂) = pairing f h₁ + pairing f h₂ := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_smul_left (c : K) (f h : A → K) :
    pairing (c • f) h = c * pairing f h := by
  simp [pairing, mul_assoc, Finset.mul_sum]

lemma pairing_smul_right (c : K) (f h : A → K) :
    pairing f (c • h) = c * pairing f h := by
  simp [pairing, mul_left_comm, Finset.mul_sum]

lemma pairing_comm (f h : A → K) : pairing f h = pairing h f := by
  simp only [pairing, mul_comm]

/-- Bilinear pairing as a linear map into the dual `(A → K) →ₗ[K] K`. -/
def pairingLM : (A → K) →ₗ[K] ((A → K) →ₗ[K] K) where
  toFun f :=
    { toFun := fun h => pairing f h
      map_add' := fun h₁ h₂ => pairing_add_right f h₁ h₂
      map_smul' := fun c h => by simp [pairing_smul_right] }
  map_add' f₁ f₂ := by ext h; simp [pairing_add_left]
  map_smul' c f := by ext h; simp [pairing_smul_left]

lemma pairingLM_apply (f h : A → K) : pairingLM f h = pairing f h := rfl

lemma pairingLM_injective : Function.Injective (pairingLM (K := K) (A := A)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext a
  have ha := congr_arg (fun L : (A → K) →ₗ[K] K => L (Pi.single a 1)) hf
  simpa [pairingLM_apply, pairing, Pi.single_apply] using ha

/-- Orthogonal complement `U⊥` under the pairing `⟨f, h⟩ = ∑ a, f a * h a`. -/
def perp (U : Submodule K (A → K)) : Submodule K (A → K) where
  carrier := { h | ∀ f ∈ U, pairing f h = 0 }
  zero_mem' := fun f _ => pairing_zero_right f
  add_mem' {h₁ h₂} hh₁ hh₂ f hf := by
    rw [pairing_add_right, hh₁ f hf, hh₂ f hf, add_zero]
  smul_mem' c {h} hh f hf := by
    rw [pairing_smul_right, hh f hf, mul_zero]

lemma mem_perp_iff {U : Submodule K (A → K)} {h : A → K} :
    h ∈ perp U ↔ ∀ f ∈ U, pairing f h = 0 := Iff.rfl

end Pairing

section TuplesAndDetectors

variable {K A : Type*} [Field K]

/-- A tuple is monochromatic if all its entries agree. -/
def IsMonochromatic {k : ℕ} (x : Fin k → A) : Prop :=
  ∀ i j : Fin k, x i = x j

/-- A tuple is rainbow if all its entries are pairwise distinct. -/
def IsRainbow {k : ℕ} (x : Fin k → A) : Prop :=
  Function.Injective x

/-- A tuple is mixed if it is neither monochromatic nor rainbow. -/
def IsMixed {k : ℕ} (x : Fin k → A) : Prop :=
  ¬ IsMonochromatic x ∧ ¬ IsRainbow x

instance decidableIsMonochromatic [DecidableEq A] {k : ℕ} (x : Fin k → A) :
    Decidable (IsMonochromatic x) :=
  inferInstanceAs (Decidable (∀ i j : Fin k, x i = x j))

instance decidableIsRainbow [DecidableEq A] {k : ℕ} (x : Fin k → A) :
    Decidable (IsRainbow x) :=
  inferInstanceAs (Decidable (∀ ⦃i j : Fin k⦄, x i = x j → i = j))

instance decidableIsMixed [DecidableEq A] {k : ℕ} (x : Fin k → A) :
    Decidable (IsMixed x) :=
  inferInstanceAs (Decidable (¬ IsMonochromatic x ∧ ¬ IsRainbow x))

lemma isMonochromatic_const {k : ℕ} (a : A) : IsMonochromatic (fun _ : Fin k => a) :=
  fun _ _ => rfl

lemma isMonochromatic_iff_eq_const {k : ℕ} [NeZero k] (x : Fin k → A) :
    IsMonochromatic x ↔ ∃ a : A, x = fun _ => a := by
  constructor
  · intro h
    refine ⟨x 0, funext fun i => h i 0⟩
  · rintro ⟨a, rfl⟩ i j
    rfl

lemma tuple_trichotomy {k : ℕ} (x : Fin k → A) :
    IsMonochromatic x ∨ IsRainbow x ∨ IsMixed x := by
  by_cases hm : IsMonochromatic x
  · exact Or.inl hm
  · by_cases hr : IsRainbow x
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨hm, hr⟩)

lemma not_isMonochromatic_and_isRainbow {k : ℕ} (hk : 2 ≤ k) (x : Fin k → A) :
    ¬ (IsMonochromatic x ∧ IsRainbow x) := by
  rintro ⟨hm, hr⟩
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  exact h01 (hr (hm ⟨0, by omega⟩ ⟨1, by omega⟩))

/-- A normalized detector equals 1 on monochromatic tuples and 0 on mixed tuples (§3). -/
def IsNormalizedDetector {k : ℕ} (Q : (Fin k → A) → K) : Prop :=
  (∀ x, IsMonochromatic x → Q x = 1) ∧ (∀ x, IsMixed x → Q x = 0)

/-- Separate condition requiring every rainbow value to be nonzero (§3). -/
def AllRainbowNonzero {k : ℕ} (Q : (Fin k → A) → K) : Prop :=
  ∀ x, IsRainbow x → Q x ≠ 0

end TuplesAndDetectors

section Spaces

variable {K A : Type*} [Field K]

/-- Functions on `Fin k → A` whose restriction along coordinate `i` lies in `U` for all fixed
values of the remaining coordinates: `H^{⊗ i} ⊗ U ⊗ H^{⊗ (k - 1 - i)}`. -/
def sliceSubspace {k : ℕ} (i : Fin k) (U : Submodule K (A → K)) :
    Submodule K ((Fin k → A) → K) where
  carrier := { Q | ∀ x : Fin k → A, (fun a => Q (Function.update x i a)) ∈ U }
  zero_mem' _ := U.zero_mem
  add_mem' {Q₁ Q₂} h₁ h₂ x := by
    simpa [Pi.add_def] using U.add_mem (h₁ x) (h₂ x)
  smul_mem' c {Q} h x := by
    simpa [Pi.smul_def] using U.smul_mem c (h x)

lemma mem_sliceSubspace_iff {k : ℕ} {i : Fin k} {U : Submodule K (A → K)}
    {Q : (Fin k → A) → K} :
    Q ∈ sliceSubspace i U ↔ ∀ x : Fin k → A, (fun a => Q (Function.update x i a)) ∈ U :=
  Iff.rfl

/-- Fixed-anchor decomposition space `∑_{i=1}^m H^{⊗(i-1)} ⊗ U_i ⊗ H^{⊗(m-i)}`. -/
def fixedAnchorSpace {m : ℕ} (U : Fin m → Submodule K (A → K)) :
    Submodule K ((Fin m → A) → K) :=
  ⨆ i : Fin m, sliceSubspace i (U i)

/-- Full anchored decomposition space `H ⊗ (∑_{i=1}^m H^{⊗(i-1)} ⊗ U_i ⊗ H^{⊗(m-i)})` (eq. 7). -/
def anchoredSpace {m : ℕ} (U : Fin m → Submodule K (A → K)) :
    Submodule K ((Fin (m + 1) → A) → K) :=
  ⨆ i : Fin m, sliceSubspace i.succ (U i)

/-- All-direction decomposition space `∑_{i=0}^{k-1} H^{⊗ i} ⊗ U_i ⊗ H^{⊗(k-1-i)}` (eq. 16). -/
def allDirSpace {k : ℕ} (U : Fin k → Submodule K (A → K)) :
    Submodule K ((Fin k → A) → K) :=
  ⨆ i : Fin k, sliceSubspace i (U i)

/-- Tensor product subspace `W_1 ⊗ ⋯ ⊗ W_m` inside `(Fin m → A) → K`, realized as the
intersection of slice constraints `⨅ i, sliceSubspace i (W i)`. -/
def tensorSpace {m : ℕ} (W : Fin m → Submodule K (A → K)) :
    Submodule K ((Fin m → A) → K) :=
  ⨅ i : Fin m, sliceSubspace i (W i)

lemma mem_tensorSpace_iff {m : ℕ} {W : Fin m → Submodule K (A → K)} {g : (Fin m → A) → K} :
    g ∈ tensorSpace W ↔ ∀ i : Fin m, g ∈ sliceSubspace i (W i) := by
  simp [tensorSpace]

lemma prod_mem_tensorSpace {m : ℕ} {W : Fin m → Submodule K (A → K)} {h : Fin m → A → K}
    (hh : ∀ i, h i ∈ W i) : (fun x : Fin m → A => ∏ i : Fin m, h i (x i)) ∈ tensorSpace W := by
  rw [mem_tensorSpace_iff]
  intro i x
  classical
  have hprod : (fun a : A => ∏ j : Fin m, h j (Function.update x i a j)) =
      (∏ j ∈ Finset.univ.erase i, h j (x j)) • h i := by
    ext a
    rw [← Finset.mul_prod_erase Finset.univ (fun j => h j (Function.update x i a j))
      (Finset.mem_univ i)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  exact (W i).smul_mem _ (hh i)

lemma sliceSubspace_mono {k : ℕ} (i : Fin k) {U V : Submodule K (A → K)} (hUV : U ≤ V) :
    sliceSubspace (k := k) i U ≤ sliceSubspace i V :=
  fun _ hQ x => hUV (hQ x)

lemma fixedAnchorSpace_le_allDirSpace {m : ℕ} (U : Fin m → Submodule K (A → K)) :
    anchoredSpace U ≤ allDirSpace (Fin.cons (⊥ : Submodule K (A → K)) U) := by
  refine iSup_le fun i => ?_
  exact le_iSup_of_le i.succ (by simp)

/-- Evaluation at a fixed anchor `a : A` maps `anchoredSpace U` into `fixedAnchorSpace U`. -/
def evalAnchorLM {m : ℕ} (a : A) :
    ((Fin (m + 1) → A) → K) →ₗ[K] ((Fin m → A) → K) where
  toFun Q x := Q (Fin.cons a x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mem_anchoredSpace_iff [Fintype A] [DecidableEq A] {m : ℕ}
    {U : Fin m → Submodule K (A → K)} {Q : (Fin (m + 1) → A) → K} :
    Q ∈ anchoredSpace U ↔ ∀ a : A, evalAnchorLM a Q ∈ fixedAnchorSpace U := by
  constructor
  · intro hQ a
    induction hQ using Submodule.iSup_induction' with
    | mem i f hf =>
      refine Submodule.mem_iSup_of_mem i ?_
      intro x
      have hfx := hf (Fin.cons a x)
      have hupd : (fun b => f (Function.update (Fin.cons a x) i.succ b)) =
          (fun b => evalAnchorLM a f (Function.update x i b)) := by
        ext b
        simp [evalAnchorLM, Fin.cons_update]
      rwa [← hupd]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      simpa [map_add] using (fixedAnchorSpace U).add_mem ih₁ ih₂
  · intro hQ
    have h_each : ∀ a : A, ∃ f : Fin m → ((Fin m → A) → K),
        (∀ i, f i ∈ sliceSubspace i (U i)) ∧ evalAnchorLM a Q = ∑ i : Fin m, f i := by
      intro a
      have ha := hQ a
      rw [fixedAnchorSpace, Submodule.mem_iSup_iff_exists_finsupp] at ha
      rcases ha with ⟨φ, hφ_mem, hφ_sum⟩
      refine ⟨fun i => φ i, fun i => hφ_mem i, ?_⟩
      simpa [Finsupp.sum_fintype] using hφ_sum.symm
    choose f hf_mem hf_sum using h_each
    let g : Fin m → (Fin (m + 1) → A) → K :=
      fun i y => f (y 0) i (Fin.tail y)
    have hg_mem : ∀ i : Fin m, g i ∈ sliceSubspace i.succ (U i) := by
      intro i y
      have hy : (fun b : A => g i (Function.update y i.succ b)) =
          (fun b : A => f (y 0) i (Function.update (Fin.tail y) i b)) := by
        ext b
        simp only [g, Function.update_of_ne (Fin.succ_ne_zero i).symm]
        congr 1
        ext j
        simp [Fin.tail, Function.update_apply, Fin.succ_inj]
      rw [hy]
      exact hf_mem (y 0) i (Fin.tail y)
    have hQ_eq : Q = ∑ i : Fin m, g i := by
      ext y
      simp only [Finset.sum_apply, g]
      have hsum := congr_fun (hf_sum (y 0)) (Fin.tail y)
      simp only [evalAnchorLM, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_self_tail,
        Finset.sum_apply] at hsum
      exact hsum
    rw [hQ_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hg_mem i)

end Spaces

section MDSAndPoly

variable {K A : Type*} [Field K]

/-- Coordinate restriction linear map from `A → K` to `S → K`. -/
def restrictTo (S : Finset A) : (A → K) →ₗ[K] (S → K) where
  toFun f a := f a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A `d`-dimensional subspace `U ⊆ K^A` is MDS if restriction to any `d` coordinates
is an isomorphism (§3). Includes `d = 0`. -/
def IsMDS [Fintype A] (U : Submodule K (A → K)) (d : ℕ) : Prop :=
  Module.finrank K U = d ∧
    ∀ S : Finset A, S.card = d → Function.Bijective (fun f : U => restrictTo S f.1)

/-- Polynomial evaluation space `U_d = span { a ↦ (embed a)^j | j < d }`. -/
def polyEvalSpace (embed : A ↪ K) (d : ℕ) : Submodule K (A → K) :=
  Submodule.span K (Set.range fun j : Fin d => fun a : A => (embed a) ^ (j : ℕ))

lemma polyEvalSpace_mono (embed : A ↪ K) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    polyEvalSpace embed d₁ ≤ polyEvalSpace embed d₂ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, rfl⟩

@[simp]
lemma polyEvalSpace_zero (embed : A ↪ K) : polyEvalSpace embed 0 = ⊥ := by
  simp [polyEvalSpace]

lemma polyEvalSpace_basis_linearIndependent_on [Fintype A] (embed : A ↪ K) (d : ℕ)
    (S : Finset A) (hS : S.card = d) :
    LinearIndependent K (fun j : Fin d => restrictTo S (fun a : A => (embed a) ^ (j : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let p : Polynomial K := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hp_eval : ∀ x ∈ S.image embed, p.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, haS, rfl⟩
    have hca := congr_fun hc ⟨a, haS⟩
    simpa [p, restrictTo, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hca
  have hp_deg : p.degree < (S.image embed).card := by
    rw [Finset.card_image_of_injective S embed.injective, hS]
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Polynomial.mem_degreeLT]
    calc
      (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree
          ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ (i : ℕ)).degree :=
            Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := by
            refine add_le_add Polynomial.degree_C_le ?_
            simp [Polynomial.degree_X_pow_le (R := K) i.1]
      _ = (i.1 : WithBot ℕ) := zero_add _
      _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.2
  have hp0 : p = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hp_deg hp_eval
  have hcoeff := congr_arg (fun q : Polynomial K => q.coeff j.1) hp0
  simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hcoeff

lemma polyEvalSpace_basis_linearIndependent [Fintype A] (embed : A ↪ K) (d : ℕ)
    (hd : d ≤ Fintype.card A) :
    LinearIndependent K (fun j : Fin d => fun a : A => (embed a) ^ (j : ℕ)) := by
  rcases @Finset.exists_subset_card_eq A Finset.univ d (by simpa using hd) with ⟨S, -, hS⟩
  have hli := polyEvalSpace_basis_linearIndependent_on embed d S hS
  exact LinearIndependent.of_comp (restrictTo S) (by simpa using hli)

theorem polyEvalSpace_isMDS [Fintype A] (embed : A ↪ K) (d : ℕ)
    (hd : d ≤ Fintype.card A) : IsMDS (polyEvalSpace embed d) d := by
  have hli := polyEvalSpace_basis_linearIndependent embed d hd
  have hrank : Module.finrank K (polyEvalSpace embed d) = d := by
    rw [polyEvalSpace, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hrank, fun S hS => ?_⟩
  let φ : polyEvalSpace embed d →ₗ[K] (S → K) :=
    (restrictTo S).comp (polyEvalSpace embed d).subtype
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨f, hf⟩ hfa
    rw [polyEvalSpace, Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, rfl⟩
    have hliS := polyEvalSpace_basis_linearIndependent_on embed d S hS
    rw [Fintype.linearIndependent_iff] at hliS
    have hc : ∀ j : Fin d, c j = 0 := hliS c (by
      ext ⟨a, ha⟩
      have h0 := congr_fun hfa ⟨a, ha⟩
      simpa [φ, restrictTo] using h0)
    ext a
    simp [hc]
  have hdim : Module.finrank K (polyEvalSpace embed d) = Module.finrank K (S → K) := by
    simp [hrank, hS]
  exact ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ_inj⟩

end MDSAndPoly

section Contraction

variable {K A : Type*} [Field K] [Fintype A]

lemma contract_eq_zero_of_mem_sliceSubspace [DecidableEq A] {k : ℕ} {i : Fin k}
    {U : Submodule K (A → K)} {Q : (Fin k → A) → K} (hQ : Q ∈ sliceSubspace i U)
    {h : Fin k → A → K} (hi : h i ∈ perp U) :
    ∑ x : Fin k → A, Q x * ∏ j : Fin k, h j (x j) = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hA : IsEmpty A
    · haveI := hA
      haveI : IsEmpty (Fin (n + 1) → A) := ⟨fun f => IsEmpty.false (f 0)⟩
      simp
    · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hA
      let ins (a : A) (y : Fin n → A) : Fin (n + 1) → A :=
        Fin.insertNth (α := fun _ => A) i a y
      let e : (Fin (n + 1) → A) ≃ A × (Fin n → A) :=
        { toFun := fun x => (x i, fun j => x (i.succAbove j))
          invFun := fun p => ins p.1 p.2
          left_inv := fun x => by
            ext j
            refine Fin.succAboveCases i ?_ ?_ j
            · simp [ins]
            · intro j'; simp [ins]
          right_inv := fun ⟨a, y⟩ => by
            refine Prod.ext ?_ (funext fun j => ?_)
            · simp [ins]
            · simp [ins] }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hterm : ∀ a : A,
          Q (e.symm (a, y)) * ∏ j : Fin (n + 1), h j (e.symm (a, y) j) =
          (∏ j : Fin n, h (i.succAbove j) (y j)) *
            (Q (Function.update (ins a₀ y) i a) * h i a) := by
        intro a
        have hins : e.symm (a, y) = ins a y := rfl
        have hprod : (∏ j : Fin (n + 1), h j (ins a y j)) =
            h i a * ∏ j : Fin n, h (i.succAbove j) (y j) := by
          rw [Fin.prod_univ_succAbove (fun j => h j (ins a y j)) i]
          simp [ins]
        have hupd : ins a y = Function.update (ins a₀ y) i a := by
          ext j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp [ins]
          · intro j'
            simp [ins, Function.update_of_ne (Fin.succAbove_ne i j')]
        rw [hins, hprod, hupd]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hpair : ∑ a : A, Q (Function.update (ins a₀ y) i a) * h i a = 0 :=
        hi _ (hQ (ins a₀ y))
      rw [hpair, mul_zero]

lemma contract_eq_zero_of_mem_fixedAnchorSpace [DecidableEq A] {m : ℕ}
    {U : Fin m → Submodule K (A → K)} {f : (Fin m → A) → K} (hf : f ∈ fixedAnchorSpace U)
    {h : Fin m → A → K} (hh : ∀ i, h i ∈ perp (U i)) :
    ∑ x : Fin m → A, f x * ∏ i : Fin m, h i (x i) = 0 := by
  induction hf using Submodule.iSup_induction' with
  | mem i g hg => exact contract_eq_zero_of_mem_sliceSubspace hg (hh i)
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]

lemma contract_eq_zero_of_mem_anchoredSpace [DecidableEq A] {m : ℕ}
    {U : Fin m → Submodule K (A → K)} {Q : (Fin (m + 1) → A) → K} (hQ : Q ∈ anchoredSpace U)
    (a : A) {h : Fin m → A → K} (hh : ∀ i, h i ∈ perp (U i)) :
    ∑ x : Fin m → A, Q (Fin.cons a x) * ∏ i : Fin m, h i (x i) = 0 :=
  contract_eq_zero_of_mem_fixedAnchorSpace ((mem_anchoredSpace_iff.mp hQ) a) hh

lemma contract_eq_zero_of_mem_allDirSpace [DecidableEq A] {k : ℕ}
    {U : Fin k → Submodule K (A → K)} {Q : (Fin k → A) → K} (hQ : Q ∈ allDirSpace U)
    {h : Fin k → A → K} (hh : ∀ i, h i ∈ perp (U i)) :
    ∑ x : Fin k → A, Q x * ∏ i : Fin k, h i (x i) = 0 := by
  induction hQ using Submodule.iSup_induction' with
  | mem i g hg => exact contract_eq_zero_of_mem_sliceSubspace hg (hh i)
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]

end Contraction

end Sunflower
