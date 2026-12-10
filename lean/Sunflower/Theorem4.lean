import Sunflower.MDSDuality
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Theorem 4: Complete Affine Classification for Anchored MDS Spaces

Formalizes §5 (`Theorem 4`, label `result:4`, `SUB.tex` line 115):
Suppose each specified `U_i ⊆ K^A` is a `d_i`-dimensional MDS space (`0 ≤ d_i < D`, `1 ≤ m`),
with `d_1 ≤ ⋯ ≤ d_m` (0-indexed `d : Fin m → ℕ`, `Monotone d`). Then:
1. `theorem4_exists_iff`: A normalized anchored detector exists iff `i + 1 ≤ d i` for all `i : Fin m`.
2. `theorem4_fixed_anchor_dim`: For each fixed anchor `a : A`, in the feasible case the affine
   space of fixed-anchor detectors is nonempty and has dimension
   `(D - 1).descFactorial m - ∏ i, (D - d i)`.
3. `theorem4_full_dim`: With unrestricted anchor functions, the full affine space of anchored
   detectors is nonempty and has dimension `D * ((D - 1).descFactorial m - ∏ i, (D - d i))`.
4. `theorem4_minimal_unique_and_nonzero`: At the minimal profile `d i = i + 1`, the detector is
   unique and all its rainbow values are nonzero.
-/

noncomputable section

open scoped BigOperators Finset
open Module AffineSubspace

namespace Sunflower

section AffineDetectors

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

/-- Affine subspace of fixed-anchor normalized detectors at anchor `a : A`. -/
def fixedAnchorDetectors {m : ℕ} (U : Fin m → Submodule K (A → K)) (a : A) :
    AffineSubspace K ((Fin m → A) → K) where
  carrier := { f | f ∈ fixedAnchorSpace U ∧ f (fun _ => a) = 1 ∧
    ∀ x : Fin m → A, IsMixed (Fin.cons a x) → f x = 0 }
  smul_vsub_vadd_mem c f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    refine ⟨?_, ?_, ?_⟩
    · have hsub : f₁ -ᵥ f₂ ∈ fixedAnchorSpace U :=
        (fixedAnchorSpace U).sub_mem hf₁.1 hf₂.1
      exact (fixedAnchorSpace U).add_mem ((fixedAnchorSpace U).smul_mem c hsub) hf₃.1
    · simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hf₁.2.1, hf₂.2.1, hf₃.2.1, sub_self, mul_zero, zero_add]
    · intro x hx
      simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hf₁.2.2 x hx, hf₂.2.2 x hx, hf₃.2.2 x hx, sub_self, mul_zero, zero_add]

/-- Affine subspace of full normalized anchored detectors. -/
def anchoredDetectors {m : ℕ} (U : Fin m → Submodule K (A → K)) :
    AffineSubspace K ((Fin (m + 1) → A) → K) where
  carrier := { Q | Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q }
  smul_vsub_vadd_mem c Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ := by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact (anchoredSpace U).add_mem
        ((anchoredSpace U).smul_mem c ((anchoredSpace U).sub_mem hQ₁.1 hQ₂.1)) hQ₃.1
    · intro x hx
      simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hQ₁.2.1 x hx, hQ₂.2.1 x hx, hQ₃.2.1 x hx, sub_self, mul_zero, zero_add]
    · intro x hx
      simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hQ₁.2.2 x hx, hQ₂.2.2 x hx, hQ₃.2.2 x hx, sub_self, mul_zero, zero_add]

omit [Fintype A] [DecidableEq A] in
lemma mem_fixedAnchorDetectors_iff {m : ℕ} {U : Fin m → Submodule K (A → K)} {a : A}
    {f : (Fin m → A) → K} :
    f ∈ fixedAnchorDetectors U a ↔ f ∈ fixedAnchorSpace U ∧ f (fun _ => a) = 1 ∧
      ∀ x : Fin m → A, IsMixed (Fin.cons a x) → f x = 0 :=
  Iff.rfl

omit [Fintype A] [DecidableEq A] in
lemma mem_anchoredDetectors_iff {m : ℕ} {U : Fin m → Submodule K (A → K)}
    {Q : (Fin (m + 1) → A) → K} :
    Q ∈ anchoredDetectors U ↔ Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q :=
  Iff.rfl

end AffineDetectors

section Theorem4Proofs

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
private lemma isMonochromatic_cons_iff {m : ℕ} (a : A) (x : Fin m → A) :
    IsMonochromatic (Fin.cons a x) ↔ x = fun _ => a := by
  constructor
  · intro h
    ext i
    exact h i.succ 0
  · rintro rfl i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> simp

private lemma isRainbow_cons_iff {m : ℕ} (a : A) (x : Fin m → A) :
    IsRainbow (Fin.cons a x) ↔ x ∈ omega m a := by
  rw [mem_omega_iff]
  constructor
  · intro h
    refine ⟨fun i j hij => Fin.succ_inj.mp (h (by simpa using hij)), fun i hi => ?_⟩
    exact Fin.succ_ne_zero i (h (by simpa using hi))
  · rintro ⟨hinj, hne⟩ i j hij
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at hij
      exact absurd hij.symm (hne j')
    · simp only [Fin.cons_succ, Fin.cons_zero] at hij
      exact absurd hij (hne i')
    · simp only [Fin.cons_succ] at hij
      rw [hinj hij]

private lemma fixed_anchor_tuple_cases {m : ℕ} (hm : 1 ≤ m) (a : A) (x : Fin m → A) :
    ((x = fun _ => a) ∧ ¬ x ∈ omega m a ∧ ¬ IsMixed (Fin.cons a x)) ∨
    (x ∈ omega m a ∧ (x ≠ fun _ => a) ∧ ¬ IsMixed (Fin.cons a x)) ∨
    (IsMixed (Fin.cons a x) ∧ (x ≠ fun _ => a) ∧ ¬ x ∈ omega m a) := by
  rcases tuple_trichotomy (Fin.cons a x) with hmono | hrain | hmix
  · have h1 : x = fun _ => a := (isMonochromatic_cons_iff a x).mp hmono
    have h2 : ¬ x ∈ omega m a := by
      rw [← isRainbow_cons_iff]
      exact fun hr => not_isMonochromatic_and_isRainbow (by omega) _ ⟨hmono, hr⟩
    have h3 : ¬ IsMixed (Fin.cons a x) := fun hm => hm.1 hmono
    exact Or.inl ⟨h1, h2, h3⟩
  · have h2 : x ∈ omega m a := (isRainbow_cons_iff a x).mp hrain
    have h1 : x ≠ fun _ => a := fun hmo =>
      not_isMonochromatic_and_isRainbow (by omega) _ ⟨(isMonochromatic_cons_iff a x).mpr hmo, hrain⟩
    have h3 : ¬ IsMixed (Fin.cons a x) := fun hm => hm.2 hrain
    exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
  · refine Or.inr (Or.inr ⟨hmix, ?_, ?_⟩)
    · exact fun hmo => hmix.1 ((isMonochromatic_cons_iff a x).mpr hmo)
    · rw [← isRainbow_cons_iff]; exact hmix.2

/-- Necessity in Theorem 4: if a normalized anchored detector exists, then `i + 1 ≤ d i`
for every `i : Fin m`. -/
private lemma theorem4_necessity {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hd_mono : Monotone d)
    (hex : ∃ Q ∈ anchoredSpace U, IsNormalizedDetector Q) :
    ∀ i : Fin m, i.1 + 1 ≤ d i := by
  rcases hex with ⟨Q, hQ_mem, hQ_norm⟩
  have hD_pos : 0 < Fintype.card A := lt_of_le_of_lt (Nat.zero_le _) (hd_lt ⟨0, hm⟩)
  haveI : Nonempty A := Fintype.card_pos_iff.mp hD_pos
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let a₀ : A := e ⟨0, hD_pos⟩
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨j, hj⟩
  let T (i : Fin m) : Finset A :=
    Finset.univ.image (fun t : Fin (d i + 1) => e ⟨t.1, lt_of_lt_of_le t.2 (hd_lt i)⟩)
  have hT_card : ∀ i, (T i).card = d i + 1 := by
    intro i
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ ht => by
      have := e.injective ht
      exact Fin.ext (by simpa using congr_arg Fin.val this))]
    simp
  have ha₀_mem : ∀ i, a₀ ∈ T i := by
    intro i
    refine Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, rfl⟩
  have hex_dual : ∀ i, ∃ h ∈ perp (U i), ∀ b : A, h b ≠ 0 ↔ b ∈ T i :=
    fun i => lemma2_exact_support (hMDS i) (T i) (hT_card i)
  choose h hh_perp hh_supp using hex_dual
  have hcontract := contract_eq_zero_of_mem_anchoredSpace hQ_mem a₀ hh_perp
  have hno_rain : ∀ x : Fin m → A, (∀ i, x i ∈ T i) → ¬ IsRainbow (Fin.cons a₀ x) := by
    intro x hx hrain
    have hj_m : j.1 < m := j.2
    let f_inj : Fin (j.1 + 2) → T j := fun r =>
      have hr_lt : r.1 < j.1 + 2 := r.2
      ⟨Fin.cons (α := fun _ => A) a₀ x ⟨r.1, by omega⟩, by
        rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
        · have hcons0 : Fin.cons (α := fun _ => A) a₀ x ⟨r.1, by omega⟩ = a₀ := by
            have : (⟨r.1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext hr0
            rw [this, Fin.cons_zero]
          rw [hcons0]
          exact ha₀_mem j
        · let r' : Fin m := ⟨r.1 - 1, by omega⟩
          have hcons_r : Fin.cons (α := fun _ => A) a₀ x ⟨r.1, by omega⟩ = x r' := by
            have : (⟨r.1, by omega⟩ : Fin (m + 1)) = r'.succ :=
              Fin.ext (by simp [r']; omega)
            rw [this, Fin.cons_succ]
          rw [hcons_r]
          have hr'_le : r' ≤ j := Fin.le_def.mpr (by simp [r']; omega)
          have hdr' : d r' + 1 ≤ d j + 1 := Nat.succ_le_succ (hd_mono hr'_le)
          have hmem := hx r'
          rw [Finset.mem_image] at hmem ⊢
          rcases hmem with ⟨t, _, ht⟩
          refine ⟨⟨t.1, lt_of_lt_of_le t.2 hdr'⟩, Finset.mem_univ _, ht⟩⟩
    have hf_inj : Function.Injective f_inj := by
      intro r₁ r₂ hr
      have hcons_eq : Fin.cons (α := fun _ => A) a₀ x ⟨r₁.1, by have := j.2; omega⟩ =
          Fin.cons (α := fun _ => A) a₀ x ⟨r₂.1, by have := j.2; omega⟩ :=
        congr_arg Subtype.val hr
      have := hrain hcons_eq
      exact Fin.ext (by simpa using congr_arg Fin.val this)
    have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe, hT_card j] at hcard_le
    omega
  have hsum_single : ∑ x : Fin m → A, Q (Fin.cons a₀ x) * ∏ i : Fin m, h i (x i) =
      Q (Fin.cons a₀ (fun _ => a₀)) * ∏ i : Fin m, h i a₀ := by
    refine Finset.sum_eq_single (fun _ => a₀) (fun x _ hx_ne => ?_)
      (fun hmem => absurd (Finset.mem_univ _) hmem)
    by_cases hxT : ∀ i, x i ∈ T i
    · have hnr := hno_rain x hxT
      have hnm : ¬ IsMonochromatic (Fin.cons a₀ x) := by
        rw [isMonochromatic_cons_iff]
        exact hx_ne
      have hmix : IsMixed (Fin.cons a₀ x) := ⟨hnm, hnr⟩
      rw [hQ_norm.2 _ hmix, zero_mul]
    · push_neg at hxT
      rcases hxT with ⟨i₀, hi₀⟩
      have hi₀_zero : h i₀ (x i₀) = 0 :=
        Classical.not_not.mp (mt (hh_supp i₀ (x i₀)).mp hi₀)
      have hprod0 : ∏ i : Fin m, h i (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_zero
      rw [hprod0, mul_zero]
  have hcons0 : Fin.cons a₀ (fun _ : Fin m => a₀) = fun _ => a₀ := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [hsum_single, hcons0, hQ_norm.1 _ (isMonochromatic_const a₀), one_mul] at hcontract
  have hprod_ne : ∏ i : Fin m, h i a₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hh_supp i a₀).mpr (ha₀_mem i)
  exact hprod_ne hcontract

omit [DecidableEq A] in
/-- Fixed-anchor affine classification in the feasible case. -/
private lemma theorem4_fixed_anchor_feasible {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hfeas : ∀ i : Fin m, i.1 + 1 ≤ d i) (a : A) :
    (fixedAnchorDetectors U a : Set ((Fin m → A) → K)).Nonempty ∧
    Module.finrank K (fixedAnchorDetectors U a).direction =
      (Fintype.card A - 1).descFactorial m - ∏ i : Fin m, (Fintype.card A - d i) := by
  classical
  let W : Fin m → Submodule K (A → K) := fun i => perp (U i)
  let h : Fin m → ℕ := fun i => Fintype.card A - d i
  have hWMDS : ∀ i, IsMDS (W i) (h i) :=
    fun i => lemma2_dual_mds (hMDS i) (le_of_lt (hd_lt i))
  have hWpos : ∀ i, 1 ≤ h i := fun i => by dsimp [h]; have := hd_lt i; omega
  have hWle : ∀ i : Fin m, h i ≤ Fintype.card A - (i.1 + 1) :=
    fun i => by dsimp [h]; have := hfeas i; have := hd_lt i; omega
  obtain ⟨_, G, hG_sub, _, hG_bij⟩ := lemma3_distinct_grid a W h hWMDS hWpos hWle
  let resG : tensorSpace W ≃ₗ[K] (G → K) :=
    LinearEquiv.ofBijective
      { toFun := fun g x => g.1 x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } hG_bij
  let dualEval : (omega m a → K) →ₗ[K] (tensorSpace W →ₗ[K] K) :=
    { toFun := fun q =>
        { toFun := fun g => ∑ x : omega m a, q x * g.1 x.1
          map_add' := fun g₁ g₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c g => by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun q₁ q₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by ext g; simp [mul_assoc, Finset.mul_sum] }
  have hsurj : Function.Surjective dualEval := by
    intro φ
    let ψ : (G → K) →ₗ[K] K := φ.comp resG.symm.toLinearMap
    obtain ⟨qG, hqG⟩ := pairingLM_surjective ψ
    let q : omega m a → K := fun x => if hx : x.1 ∈ G then qG ⟨x.1, hx⟩ else 0
    refine ⟨q, ?_⟩
    ext g
    have hsplit : (∑ x : omega m a, q x * g.1 x.1) =
        ∑ y : G, qG y * resG g y := by
      let j : G → omega m a := fun y => ⟨y.1, hG_sub y.2⟩
      have hj_inj : Function.Injective j := fun y₁ y₂ h =>
        Subtype.ext (congr_arg (fun z : omega m a => z.1) h)
      have hsub_eq : (∑ x : omega m a, q x * g.1 x.1) =
          ∑ x ∈ Finset.univ.image j, q x * g.1 x.1 := by
        symm
        rw [Finset.sum_subset (Finset.subset_univ _)]
        intro x _ hx_not
        have hxG : ¬ x.1 ∈ G := by
          intro hxG
          apply hx_not
          exact Finset.mem_image.mpr ⟨⟨x.1, hxG⟩, Finset.mem_univ _, rfl⟩
        simp [q, hxG]
      rw [hsub_eq, Finset.sum_image (fun y₁ _ y₂ _ h => hj_inj h)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [q, j, resG, y.2]
    have hpair : ∑ y : G, qG y * resG g y = φ g := by
      have hp := congr_arg (fun L : (G → K) →ₗ[K] K => L (resG g)) hqG
      simpa [pairingLM_apply, pairing, ψ] using hp
    change ∑ x : omega m a, q x * g.1 x.1 = φ g
    rw [hsplit, hpair]
  let b₀ : tensorSpace W →ₗ[K] K :=
    { toFun := fun g => - g.1 (fun _ => a)
      map_add' := fun g₁ g₂ => by simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c g => by simp [mul_neg] }
  let ext0 : (omega m a → K) →ₗ[K] ((Fin m → A) → K) :=
    { toFun := fun q x => if hx : x ∈ omega m a then q ⟨x, hx⟩ else 0
      map_add' := fun q₁ q₂ => by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c q => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let base (x : Fin m → A) : K := if x = fun _ => a then 1 else 0
  have hext0_inj : Function.Injective ext0 := by
    intro q₁ q₂ hq
    ext ⟨x, hx⟩
    have := congr_fun hq x
    simpa [ext0, hx] using this
  have hmem_iff : ∀ q : omega m a → K,
      ext0 q + base ∈ fixedAnchorDetectors U a ↔ dualEval q = b₀ := by
    intro q
    have hmono_not_om : ¬ (fun _ : Fin m => a) ∈ omega m a := by
      rw [mem_omega_iff]
      intro ⟨_, hne⟩
      exact hne ⟨0, hm⟩ rfl
    have hval_a : (ext0 q + base) (fun _ => a) = 1 := by
      simp [ext0, base, hmono_not_om]
    have hval_mix : ∀ x : Fin m → A, IsMixed (Fin.cons a x) → (ext0 q + base) x = 0 := by
      intro x hmix
      have h1 : x ≠ fun _ => a := fun heq => hmix.1 ((isMonochromatic_cons_iff a x).mpr heq)
      have h2 : ¬ x ∈ omega m a := by rw [← isRainbow_cons_iff]; exact hmix.2
      simp [ext0, base, h1, h2]
    have hmem_anc : ext0 q + base ∈ fixedAnchorSpace U ↔ dualEval q = b₀ := by
      rw [mem_fixedAnchorSpace_iff_orthogonal_tensorSpace]
      have heq_sum : ∀ g : tensorSpace W,
          (∑ x : Fin m → A, (ext0 q + base) x * g.1 x) =
          (∑ x : omega m a, q x * g.1 x.1) + g.1 (fun _ => a) := by
        intro g
        have hsplit : (∑ x : Fin m → A, (ext0 q + base) x * g.1 x) =
            (∑ x ∈ omega m a, (ext0 q + base) x * g.1 x) +
            ∑ x ∈ (omega m a)ᶜ, (ext0 q + base) x * g.1 x := by
          rw [Finset.sum_add_sum_compl]
        have hom : ∑ x ∈ omega m a, (ext0 q + base) x * g.1 x =
            ∑ x : omega m a, q x * g.1 x.1 := by
          rw [← Finset.sum_attach]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : x.1 ≠ fun _ => a := fun h => hmono_not_om (h ▸ x.2)
          simp [ext0, base, x.2, hne]
        have hcomp : ∑ x ∈ (omega m a)ᶜ, (ext0 q + base) x * g.1 x = g.1 (fun _ => a) := by
          have hval0 : (ext0 q + base) (fun _ => a) * g.1 (fun _ => a) = g.1 (fun _ => a) := by
            rw [hval_a, one_mul]
          rw [← hval0]
          refine Finset.sum_eq_single (fun _ : Fin m => a) ?_ ?_
          · intro x hx hne
            have hx' : ¬ x ∈ omega m a := Finset.mem_compl.mp hx
            simp [ext0, base, hx', hne]
          · intro hmem
            exact absurd (Finset.mem_compl.mpr hmono_not_om) hmem
        rw [hsplit, hom, hcomp]
      constructor
      · intro H
        ext g
        have Hg := H g.1 g.2
        rw [heq_sum g] at Hg
        change ∑ x : omega m a, q x * g.1 x.1 = - g.1 (fun _ => a)
        exact eq_neg_of_add_eq_zero_left Hg
      · intro H g hg
        have H' := congr_arg (fun L : tensorSpace W →ₗ[K] K => L ⟨g, hg⟩) H
        have Hg := heq_sum ⟨g, hg⟩
        change ∑ x : Fin m → A, (ext0 q + base) x * g x =
          (∑ x : omega m a, q x * g x.1) + g (fun _ => a) at Hg
        rw [Hg]
        have : ∑ x : omega m a, q x * g x.1 = - g (fun _ => a) := H'
        rw [this, neg_add_cancel]
    constructor
    · intro hf
      exact hmem_anc.mp hf.1
    · intro hq
      exact ⟨hmem_anc.mpr hq, hval_a, hval_mix⟩
  obtain ⟨q₀, hq₀⟩ := hsurj b₀
  let f₀ := ext0 q₀ + base
  have hf₀ : f₀ ∈ fixedAnchorDetectors U a := (hmem_iff q₀).mpr hq₀
  refine ⟨⟨f₀, hf₀⟩, ?_⟩
  have hdir_eq : (fixedAnchorDetectors U a).direction =
      Submodule.map ext0 (LinearMap.ker dualEval) := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hf₀, vadd_eq_add]
    constructor
    · intro hv
      let qv : omega m a → K := fun x => v x.1
      have hq_mem : ext0 (qv + q₀) + base = v + f₀ := by
        ext x
        rcases fixed_anchor_tuple_cases hm a x with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
        · have hv_a : v (fun _ => a) = 0 := by
            have := hv.2.1
            simp only [Pi.add_apply, hf₀.2.1] at this
            exact add_eq_right.mp this
          rw [h1] at h2
          simp [f₀, ext0, base, h1, h2, hv_a]
        · simp [f₀, ext0, base, h1, h2, qv, add_comm]
        · have hv_m : v x = 0 := by
            have := hv.2.2 x h3
            simp only [Pi.add_apply, hf₀.2.2 x h3, add_zero] at this
            exact this
          simp [f₀, ext0, base, h1, h2, hv_m]
      have hdual : dualEval (qv + q₀) = b₀ := (hmem_iff (qv + q₀)).mp (hq_mem ▸ hv)
      have hker : qv ∈ LinearMap.ker dualEval := by
        rw [LinearMap.mem_ker]
        have hadd := map_add dualEval qv q₀
        rw [hdual, hq₀] at hadd
        exact add_eq_right.mp hadd.symm
      refine ⟨qv, hker, ?_⟩
      have h_eq : ext0 qv + ext0 q₀ + base = v + (ext0 q₀ + base) := by
        simpa [map_add, f₀, add_assoc] using hq_mem
      exact add_right_cancel (b := ext0 q₀ + base) (by rw [← add_assoc]; exact h_eq)
    · rintro ⟨qv, hker, rfl⟩
      have hdual : dualEval (qv + q₀) = b₀ := by
        rw [map_add, LinearMap.mem_ker.mp hker, hq₀, zero_add]
      have hmem := (hmem_iff (qv + q₀)).mpr hdual
      simpa [f₀, map_add, add_assoc] using hmem
  have hmap_range : Submodule.map ext0 (LinearMap.ker dualEval) =
      LinearMap.range (ext0.comp (LinearMap.ker dualEval).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hdir_eq, hmap_range, LinearMap.finrank_range_of_inj
    (fun x y hxy => Subtype.ext (hext0_inj hxy))]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker dualEval
  have hrange : LinearMap.range dualEval = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one,
    finrank_tensorSpace] at hrank_null
  have hprod_dim : (∏ i : Fin m, Module.finrank K (W i)) = ∏ i : Fin m, (Fintype.card A - d i) :=
    Finset.prod_congr rfl fun i _ => (hWMDS i).1
  have hdom : Module.finrank K (omega m a → K) = (Fintype.card A - 1).descFactorial m := by
    rw [Module.finrank_pi_fintype]
    simp [card_omega]
  rw [hprod_dim, hdom] at hrank_null
  omega

/-- **Theorem 4 (part 1: existence iff)** (`SUB.tex` line 115):
For `d_1 ≤ ⋯ ≤ d_m < D` (`1 ≤ m`) and `d_i`-MDS spaces `U_i`, a normalized anchored detector
exists iff `i + 1 ≤ d i` for all `i : Fin m`. -/
theorem theorem4_exists_iff {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hd_mono : Monotone d) :
    (∃ Q ∈ anchoredSpace U, IsNormalizedDetector Q) ↔ ∀ i : Fin m, i.1 + 1 ≤ d i := by
  constructor
  · exact theorem4_necessity hm hMDS hd_lt hd_mono
  · intro hfeas
    have hex_a : ∀ a : A, ∃ f, f ∈ fixedAnchorDetectors U a := fun a =>
      (theorem4_fixed_anchor_feasible hm hMDS hd_lt hfeas a).1
    choose f hf using hex_a
    let Q : (Fin (m + 1) → A) → K := fun y => f (y 0) (Fin.tail y)
    refine ⟨Q, ?_, ?_⟩
    · rw [mem_anchoredSpace_iff]
      intro a
      have hfa : evalAnchorLM a Q = f a := by
        ext x; simp [evalAnchorLM, Q]
      rw [hfa]
      exact (hf a).1
    · refine ⟨?_, ?_⟩
      · intro y hy
        have htail : Fin.tail y = fun _ => y 0 := by
          ext i; exact hy i.succ 0
        simpa [Q, htail] using (hf (y 0)).2.1
      · intro y hy
        have hcons : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        exact (hf (y 0)).2.2 (Fin.tail y) (hcons.symm ▸ hy)

omit [DecidableEq A] in
/-- **Theorem 4 (part 2: fixed-anchor affine dimension)** (`SUB.tex` line 115):
In the feasible case, for every anchor `a : A`, `fixedAnchorDetectors U a` is nonempty and has
affine dimension `(D - 1).descFactorial m - ∏ i, (D - d_i)`. -/
theorem theorem4_fixed_anchor_dim {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hfeas : ∀ i : Fin m, i.1 + 1 ≤ d i) (a : A) :
    (fixedAnchorDetectors U a : Set ((Fin m → A) → K)).Nonempty ∧
    Module.finrank K (fixedAnchorDetectors U a).direction =
      (Fintype.card A - 1).descFactorial m - ∏ i : Fin m, (Fintype.card A - d i) :=
  theorem4_fixed_anchor_feasible hm hMDS hd_lt hfeas a

/-- **Theorem 4 (part 3: full anchored affine dimension)** (`SUB.tex` line 115):
With unrestricted anchor functions, in the feasible case `anchoredDetectors U` is nonempty and
has affine dimension `D * ((D - 1).descFactorial m - ∏ i, (D - d_i))`. -/
theorem theorem4_full_dim {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hfeas : ∀ i : Fin m, i.1 + 1 ≤ d i) :
    (anchoredDetectors U : Set ((Fin (m + 1) → A) → K)).Nonempty ∧
    Module.finrank K (anchoredDetectors U).direction =
      Fintype.card A *
        ((Fintype.card A - 1).descFactorial m - ∏ i : Fin m, (Fintype.card A - d i)) := by
  have hex_a : ∀ a : A, ∃ f, f ∈ fixedAnchorDetectors U a := fun a =>
    (theorem4_fixed_anchor_feasible hm hMDS hd_lt hfeas a).1
  choose f₀ hf₀ using hex_a
  let Q₀ : (Fin (m + 1) → A) → K := fun y => f₀ (y 0) (Fin.tail y)
  have hQ₀_anc : Q₀ ∈ anchoredSpace U := by
    rw [mem_anchoredSpace_iff]
    intro a
    have hfa : evalAnchorLM a Q₀ = f₀ a := by ext x; simp [evalAnchorLM, Q₀]
    rw [hfa]
    exact (hf₀ a).1
  have hQ₀_norm : IsNormalizedDetector Q₀ := by
    refine ⟨?_, ?_⟩
    · intro y hy
      have htail : Fin.tail y = fun _ => y 0 := by ext i; exact hy i.succ 0
      simpa [Q₀, htail] using (hf₀ (y 0)).2.1
    · intro y hy
      have hcons : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
      exact (hf₀ (y 0)).2.2 (Fin.tail y) (hcons.symm ▸ hy)
  have hQ₀ : Q₀ ∈ anchoredDetectors U := ⟨hQ₀_anc, hQ₀_norm⟩
  refine ⟨⟨Q₀, hQ₀⟩, ?_⟩
  let splitLM : ((Fin (m + 1) → A) → K) ≃ₗ[K] (A → (Fin m → A) → K) :=
    { toFun := fun V a => evalAnchorLM a V
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun F y => F (y 0) (Fin.tail y)
      left_inv := fun V => by ext y; simp [evalAnchorLM, Fin.cons_self_tail]
      right_inv := fun F => by ext a x; simp [evalAnchorLM] }
  let dirPi : Submodule K (A → (Fin m → A) → K) :=
    Submodule.pi Set.univ fun a => (fixedAnchorDetectors U a).direction
  have hdir_eq : Submodule.map splitLM.toLinearMap (anchoredDetectors U).direction = dirPi := by
    ext W
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_pi, Set.mem_univ,
      forall_true_left, dirPi]
    constructor
    · rintro ⟨V, hV, rfl⟩ a
      rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (hf₀ a), vadd_eq_add]
      rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hQ₀, vadd_eq_add] at hV
      have h1 : evalAnchorLM a (V + Q₀) = splitLM V a + f₀ a := by
        ext x; simp [splitLM, evalAnchorLM, Q₀]
      rw [← h1]
      refine ⟨(mem_anchoredSpace_iff.mp hV.1) a, ?_, ?_⟩
      · exact hV.2.1 (Fin.cons a (fun _ => a)) ((isMonochromatic_cons_iff a _).mpr rfl)
      · intro x hx
        exact hV.2.2 _ hx
    · intro hW
      refine ⟨splitLM.symm W, ?_, splitLM.apply_symm_apply W⟩
      rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hQ₀, vadd_eq_add]
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · rw [mem_anchoredSpace_iff]
        intro a
        have h1 : evalAnchorLM a (splitLM.symm W + Q₀) = W a + f₀ a := by
          ext x; simp [splitLM, evalAnchorLM, Q₀]
        rw [h1]
        have ha := hW a
        rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (hf₀ a), vadd_eq_add] at ha
        exact ha.1
      · intro y hy
        have htail : Fin.tail y = fun _ => y 0 := by ext i; exact hy i.succ 0
        have ha := hW (y 0)
        rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (hf₀ (y 0)), vadd_eq_add] at ha
        simpa [splitLM, Q₀, htail] using ha.2.1
      · intro y hy
        have ha := hW (y 0)
        rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (hf₀ (y 0)), vadd_eq_add] at ha
        have hcons : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        simpa [splitLM, Q₀] using ha.2.2 (Fin.tail y) (hcons.symm ▸ hy)
  have hfin_map : Module.finrank K (anchoredDetectors U).direction =
      Module.finrank K dirPi := by
    rw [← hdir_eq]
    exact (LinearEquiv.finrank_map_eq splitLM _).symm
  have hdirPi_equiv : dirPi ≃ₗ[K] (∀ a : A, (fixedAnchorDetectors U a).direction) :=
    { toFun := fun x a => ⟨x.1 a, x.2 a (Set.mem_univ a)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨fun a => (x a).1, fun a _ => (x a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hfin_map, hdirPi_equiv.finrank_eq, Module.finrank_pi_fintype]
  have hdim_a : ∀ a : A, Module.finrank K (fixedAnchorDetectors U a).direction =
      (Fintype.card A - 1).descFactorial m - ∏ i : Fin m, (Fintype.card A - d i) :=
    fun a => (theorem4_fixed_anchor_feasible hm hMDS hd_lt hfeas a).2
  simp only [hdim_a, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma descFactorial_eq_prod_sub :
    ∀ (D m : ℕ), m ≤ D - 1 →
      (D - 1).descFactorial m = ∏ i : Fin m, (D - (i.1 + 1))
  | D, 0, _ => by simp
  | D, m + 1, hm => by
    rw [Nat.descFactorial_succ, descFactorial_eq_prod_sub D m (by omega),
      Fin.prod_univ_castSucc, mul_comm]
    congr 1
    simp only [Fin.val_last]
    omega

omit [DecidableEq A] in
/-- **Theorem 4 (part 4: minimal profile uniqueness & nonzero rainbow values)** (`SUB.tex` line 115):
At the minimal profile `d i = i + 1` (`1 ≤ m`), the normalized anchored detector is unique and
all its rainbow values are nonzero. -/
theorem theorem4_minimal_unique_and_nonzero {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Submodule K (A → K)} {d : Fin m → ℕ}
    (hMDS : ∀ i, IsMDS (U i) (d i)) (hd_lt : ∀ i, d i < Fintype.card A)
    (hd_min : ∀ i : Fin m, d i = i.1 + 1) :
    (∃! Q : (Fin (m + 1) → A) → K,
      Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q) ∧
    (∀ Q : (Fin (m + 1) → A) → K,
      Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q → AllRainbowNonzero Q) := by
  classical
  have hfeas : ∀ i : Fin m, i.1 + 1 ≤ d i := fun i => by rw [hd_min i]
  have hm_le : m ≤ Fintype.card A - 1 := by
    have hlt := hd_lt ⟨m - 1, by omega⟩
    have hmin := hd_min ⟨m - 1, by omega⟩
    simp only at hmin
    omega
  obtain ⟨⟨Q₀, hQ₀⟩, hdim⟩ := theorem4_full_dim hm hMDS hd_lt hfeas
  have hprod_eq : (∏ i : Fin m, (Fintype.card A - d i)) =
      (Fintype.card A - 1).descFactorial m := by
    rw [descFactorial_eq_prod_sub (Fintype.card A) m hm_le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hd_min i]
  rw [hprod_eq, Nat.sub_self, mul_zero] at hdim
  have hdir_bot : (anchoredDetectors U).direction = ⊥ :=
    Submodule.finrank_eq_zero.mp hdim
  have huniq : ∀ Q, Q ∈ anchoredSpace U ∧ IsNormalizedDetector Q → Q = Q₀ := by
    intro Q hQ
    have hQ' : Q ∈ anchoredDetectors U := hQ
    have hsub : Q - Q₀ ∈ (anchoredDetectors U).direction :=
      AffineSubspace.vsub_mem_direction hQ' hQ₀
    rw [hdir_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hrain : AllRainbowNonzero Q₀ := by
    intro x hrain
    let T (i : Fin m) : Finset A :=
      Finset.univ.image (fun j : Fin (i.1 + 2) => x ⟨j.1, by omega⟩)
    have hT_card : ∀ i : Fin m, (T i).card = d i + 1 := by
      intro i
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj => by
        have := hrain hj
        exact Fin.ext (by simpa using congr_arg Fin.val this))]
      simp [hd_min i]
    have hx0_mem : ∀ i : Fin m, x 0 ∈ T i := fun i =>
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hex_dual : ∀ i, ∃ h ∈ perp (U i), ∀ b : A, h b ≠ 0 ↔ b ∈ T i :=
      fun i => lemma2_exact_support (hMDS i) (T i) (hT_card i)
    choose h hh_perp hh_supp using hex_dual
    have hcontract := contract_eq_zero_of_mem_anchoredSpace hQ₀.1 (x 0) hh_perp
    have hgrid_cases : ∀ y : Fin m → A, (∀ i, y i ∈ T i) →
        y = Fin.tail x ∨ y = (fun _ => x 0) ∨ IsMixed (Fin.cons (x 0) y) := by
      intro y hyT
      rcases tuple_trichotomy (Fin.cons (x 0) y) with hmono | hy_rain | hmix
      · exact Or.inr (Or.inl ((isMonochromatic_cons_iff (x 0) y).mp hmono))
      · refine Or.inl ?_
        have hy_prefix : ∀ n : ℕ, (hn : n ≤ m) → ∀ i : Fin m, i.1 < n → y i = x i.succ := by
          intro n
          induction n with
          | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
          | succ n ih =>
            intro hn i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact ih (by omega) i hlt
            · have hy_mem := hyT i
              rw [Finset.mem_image] at hy_mem
              rcases hy_mem with ⟨j, _, hj⟩
              have hj_le : j.1 ≤ i.1 + 1 := by omega
              rcases Nat.lt_or_eq_of_le hj_le with hj_lt | hj_eq
              · exfalso
                rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
                · have h0 : y i = x 0 := by
                    rw [← hj]
                    congr 1
                    exact Fin.ext hj0
                  have h0' : Fin.cons (α := fun _ => A) (x 0) y i.succ =
                      Fin.cons (α := fun _ => A) (x 0) y 0 := by
                    simpa [Fin.cons_succ, Fin.cons_zero] using h0
                  exact Fin.succ_ne_zero i (hy_rain h0')
                · have hi_lt : i.1 < m := i.2
                  let i' : Fin m := ⟨j.1 - 1, by omega⟩
                  have hi'lt : i'.1 < n := by simp [i']; omega
                  have hi'eq := ih (by omega) i' hi'lt
                  have hx_eq : x ⟨j.1, by omega⟩ = x i'.succ := by
                    congr 1; exact Fin.ext (by simp [i']; omega)
                  have hy_eq : Fin.cons (α := fun _ => A) (x 0) y i.succ =
                      Fin.cons (α := fun _ => A) (x 0) y i'.succ := by
                    have : y i = y i' := by rw [← hj, hx_eq, ← hi'eq]
                    simpa [Fin.cons_succ] using this
                  have := Fin.succ_inj.mp (hy_rain hy_eq)
                  have : i.1 = i'.1 := congr_arg Fin.val this
                  simp only [i'] at this
                  omega
              · rw [← hj]
                congr 1
                exact Fin.ext (by simp; omega)
        ext i
        exact hy_prefix m le_rfl i i.2
      · exact Or.inr (Or.inr hmix)
    have hsum_two : ∑ y : Fin m → A, Q₀ (Fin.cons (x 0) y) * ∏ i : Fin m, h i (y i) =
        Q₀ (Fin.cons (x 0) (Fin.tail x)) * (∏ i : Fin m, h i (x i.succ)) +
        Q₀ (Fin.cons (x 0) (fun _ => x 0)) * (∏ i : Fin m, h i (x 0)) := by
      have hne_tail : Fin.tail x ≠ (fun _ => x 0) := by
        intro h_eq
        have h0 : Fin.tail x ⟨0, hm⟩ = x 0 := congr_fun h_eq ⟨0, hm⟩
        exact Fin.succ_ne_zero ⟨0, hm⟩ (hrain h0)
      have hne_in : Fin.tail x ∉ ({fun _ => x 0} : Finset (Fin m → A)) := by
        simp [hne_tail]
      have hsub : ({Fin.tail x, fun _ => x 0} : Finset (Fin m → A)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ y ∈ Finset.univ \ {Fin.tail x, fun _ => x 0},
          Q₀ (Fin.cons (x 0) y) * ∏ i : Fin m, h i (y i) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy_ne : y ≠ Fin.tail x ∧ y ≠ fun _ => x 0 := by
          simpa using (Finset.mem_sdiff.mp hy).2
        by_cases hyT : ∀ i, y i ∈ T i
        · rcases hgrid_cases y hyT with h1 | h2 | h3
          · exact absurd h1 hy_ne.1
          · exact absurd h2 hy_ne.2
          · rw [hQ₀.2.2 _ h3, zero_mul]
        · push_neg at hyT
          rcases hyT with ⟨i₀, hi₀⟩
          have hi₀_zero : h i₀ (y i₀) = 0 :=
            Classical.not_not.mp (mt (hh_supp i₀ (y i₀)).mp hi₀)
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_zero, mul_zero]
      rw [hrest, zero_add, Finset.sum_pair hne_tail]
      simp [Fin.tail]
    have hcons0 : Fin.cons (x 0) (fun _ : Fin m => x 0) = fun _ => x 0 := by
      ext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hsum_two, Fin.cons_self_tail, hcons0, hQ₀.2.1 _ (isMonochromatic_const (x 0)), one_mul]
      at hcontract
    have hprod_ne : ∏ i : Fin m, h i (x 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (hh_supp i (x 0)).mpr (hx0_mem i)
    intro hQx0
    rw [hQx0, zero_mul, zero_add] at hcontract
    exact hprod_ne hcontract
  refine ⟨⟨Q₀, hQ₀, huniq⟩, fun Q hQ => ?_⟩
  rw [huniq Q hQ]
  exact hrain

end Theorem4Proofs

end Sunflower
