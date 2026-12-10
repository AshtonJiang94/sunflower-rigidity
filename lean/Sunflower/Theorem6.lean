import Sunflower.Theorem4
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Theorem 6: Even-Petal All-Direction Rigidity over Ordered Fields

Formalizes §6 (`Theorem 6`, label `result:6`, `SUB.tex` line 172):
Let `K` be an ordered field (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`),
`A` finite of size `D` with embedding `embed : A ↪ K`, `k` even with `0 < k` and `k ≤ D`,
and `U_i = polyEvalSpace embed (d_i)` with `d_0 ≤ ⋯ ≤ d_{k-1} < D`. Then:
1. `theorem6_exists_iff`: A normalized detector in `allDirSpace U` exists iff `i ≤ d i`
   for all `i : Fin k`.
2. `theorem6_sum_ge`: Consequently `k * (k - 1) / 2 ≤ ∑ i, d i`.
3. `theorem6_equality_rigidity`: For any (not necessarily sorted) profile `d : Fin k → ℕ`
   with `d i < D`, if a normalized detector exists and `∑ i, d i = k * (k - 1) / 2`, then
   `d` is a permutation of `(0, 1, ..., k - 1)`, the detector is unique, and all its rainbow
   entries are nonzero.
4. `theorem6_four_petal_corollary`: For `k = 4`, the minimum total dimension is `6`, and
   no all-positive profile (`∀ i, 0 < d i`) with `∑ i, d i = 6` admits a normalized detector.
-/

noncomputable section

open scoped BigOperators Finset
open Module

namespace Sunflower

section LagrangeDualWeights

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

/-- Lagrange coefficient-extraction dual weight supported on `T : Finset A`:
`w_T(a) = (∏ b ∈ T \ {a}, (embed a - embed b))⁻¹` for `a ∈ T`, and `0` otherwise. -/
def lagrangeWeight (embed : A ↪ K) (T : Finset A) (a : A) : K :=
  if a ∈ T then (∏ b ∈ T.erase a, (embed a - embed b))⁻¹ else 0

omit [Fintype A] in
lemma lagrangeWeight_ne_zero_of_mem (embed : A ↪ K) {T : Finset A} {a : A} (ha : a ∈ T) :
    lagrangeWeight embed T a ≠ 0 := by
  simp only [lagrangeWeight, ha, ↓reduceIte, ne_eq, inv_eq_zero]
  rw [Finset.prod_eq_zero_iff]
  rintro ⟨b, hb, hsub⟩
  rw [sub_eq_zero] at hsub
  exact (Finset.mem_erase.mp hb).1 (embed.injective hsub).symm

omit [Fintype A] in
lemma lagrangeWeight_eq_zero_of_notMem (embed : A ↪ K) {T : Finset A} {a : A} (ha : a ∉ T) :
    lagrangeWeight embed T a = 0 := by
  simp [lagrangeWeight, ha]

private lemma leadingCoeff_basisDivisor {x y : K} (_hxy : x ≠ y) :
    (Lagrange.basisDivisor x y).leadingCoeff = (x - y)⁻¹ := by
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (Polynomial.monic_X_sub_C y).leadingCoeff, mul_one]

omit [Fintype A] in
private lemma coeff_lagrange_basis {T : Finset A} {r : ℕ} (hT : T.card = r + 1)
    (embed : A ↪ K) {a : A} (ha : a ∈ T) :
    (Lagrange.basis T embed a).coeff r = lagrangeWeight embed T a := by
  have hdeg : (Lagrange.basis T embed a).natDegree = r := by
    rw [Lagrange.natDegree_basis embed.injective.injOn ha, hT]
    omega
  rw [← hdeg, Polynomial.coeff_natDegree, Lagrange.basis, Polynomial.leadingCoeff_prod]
  have hprod : (∏ b ∈ T.erase a, (Lagrange.basisDivisor (embed a) (embed b)).leadingCoeff) =
      ∏ b ∈ T.erase a, (embed a - embed b)⁻¹ := by
    refine Finset.prod_congr rfl fun b hb => ?_
    exact leadingCoeff_basisDivisor (fun h => (Finset.mem_erase.mp hb).1 (embed.injective h).symm)
  rw [hprod, Finset.prod_inv_distrib]
  simp [lagrangeWeight, ha]

theorem lagrangeWeight_mem_perp (embed : A ↪ K) {T : Finset A} {r : ℕ} (hT : T.card = r + 1) :
    lagrangeWeight embed T ∈ perp (polyEvalSpace embed r) := by
  intro f hf
  rw [polyEvalSpace] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩
    let p : Polynomial K := Polynomial.X ^ j.1
    have hp_deg : p.degree < T.card := by
      rw [hT]
      calc
        p.degree ≤ (j.1 : WithBot ℕ) := Polynomial.degree_X_pow_le j.1
        _ < (r : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.2
        _ < ((r + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r)
    have hp_eq : p = Lagrange.interpolate T embed (fun a => p.eval (embed a)) :=
      Lagrange.eq_interpolate embed.injective.injOn hp_deg
    have hcoeff := congr_arg (fun q : Polynomial K => q.coeff r) hp_eq
    have hlhs : p.coeff r = 0 := by
      simp [p, Polynomial.coeff_X_pow, j.2.ne.symm]
    have hrhs : (Lagrange.interpolate T embed (fun a => p.eval (embed a))).coeff r =
        ∑ a ∈ T, (embed a) ^ j.1 * lagrangeWeight embed T a := by
      rw [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Polynomial.coeff_C_mul, coeff_lagrange_basis hT embed ha]
      simp [p]
    change p.coeff r = (Lagrange.interpolate T embed (fun a => p.eval (embed a))).coeff r at hcoeff
    rw [hlhs, hrhs] at hcoeff
    have hsum : pairing (fun a => (embed a) ^ j.1) (lagrangeWeight embed T) =
        ∑ a ∈ T, (embed a) ^ j.1 * lagrangeWeight embed T a := by
      simp only [pairing]
      rw [← Finset.sum_add_sum_compl T]
      have hzero : ∑ a ∈ Tᶜ, (embed a) ^ j.1 * lagrangeWeight embed T a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [lagrangeWeight_eq_zero_of_notMem embed (Finset.mem_compl.mp ha), mul_zero]
      rw [hzero, add_zero]
    change pairing (fun a => (embed a) ^ j.1) (lagrangeWeight embed T) = 0
    rw [hsum, ← hcoeff]
  | zero => exact pairing_zero_left _
  | add g₁ g₂ _ _ ih₁ ih₂ => rw [pairing_add_left, ih₁, ih₂, add_zero]
  | smul c g _ ih => rw [pairing_smul_left, ih, mul_zero]

end LagrangeDualWeights

section OrderedSignLemma

variable {K A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [DecidableEq A]

private lemma lagrangeWeight_sign_initial_segment (embed : A ↪ K)
    (enum : Fin (Fintype.card A) → A)
    (henum_inj : Function.Injective enum)
    (henum_mono : ∀ i j : Fin (Fintype.card A), i < j → embed (enum i) < embed (enum j))
    {r l : ℕ} (hr : r < Fintype.card A) (hl : l ≤ r) :
    let T : Finset A := Finset.univ.image (fun t : Fin (r + 1) => enum ⟨t.1, by omega⟩)
    0 < (-1 : K) ^ (r - l) * lagrangeWeight embed T (enum ⟨l, by omega⟩) := by
  intro T
  let l_fin : Fin (r + 1) := ⟨l, by omega⟩
  let a : A := enum ⟨l, by omega⟩
  have ha_mem : a ∈ T := Finset.mem_image.mpr ⟨l_fin, Finset.mem_univ _, rfl⟩
  let f : Fin (r + 1) → A := fun t => enum ⟨t.1, by omega⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ ht => by
    have := henum_inj ht
    exact Fin.ext (by simpa using congr_arg Fin.val this)
  have hT_erase : T.erase a = (Finset.univ.erase l_fin).image f := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true, T]
    constructor
    · rintro ⟨hba, ⟨t, rfl⟩⟩
      exact ⟨t, fun ht => hba (by rw [ht]), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun h => ht (hf_inj h), ⟨t, rfl⟩⟩
  have hprod_eq : (∏ b ∈ T.erase a, (embed a - embed b)) =
      ∏ t ∈ Finset.univ.erase l_fin, (embed a - embed (f t)) := by
    rw [hT_erase, Finset.prod_image fun t₁ _ t₂ _ ht => hf_inj ht]
  let upper : Finset (Fin (r + 1)) := (Finset.univ.erase l_fin).filter (fun t => l_fin < t)
  let lower : Finset (Fin (r + 1)) := (Finset.univ.erase l_fin).filter (fun t => ¬ l_fin < t)
  have hupper_card : upper.card = r - l := by
    have hset : upper = Finset.univ.filter (fun t : Fin (r + 1) => l < t.1) := by
      ext t
      simp only [upper, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Fin.lt_def, l_fin]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    rw [hset]
    let S_up := Finset.univ.filter (fun t : Fin (r + 1) => l < t.1)
    have hbij : Fin (r - l) ≃ { t : Fin (r + 1) // t ∈ S_up } :=
      { toFun := fun s => ⟨⟨l + 1 + s.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩⟩
        invFun := fun t => ⟨t.1.1 - (l + 1), by
          have ht := (Finset.mem_filter.mp t.2).2
          omega⟩
        left_inv := fun s => Fin.ext (by simp)
        right_inv := fun t => by
          apply Subtype.ext
          apply Fin.ext
          have ht := (Finset.mem_filter.mp t.2).2
          simp only
          omega }
    have hcard := Fintype.card_congr hbij
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  have hsplit_prod : (∏ t ∈ Finset.univ.erase l_fin, (embed a - embed (f t))) =
      (-1 : K) ^ (r - l) *
        ((∏ t ∈ lower, (embed a - embed (f t))) *
         (∏ t ∈ upper, (embed (f t) - embed a))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase l_fin) (fun t => l_fin < t)
      (fun t => embed a - embed (f t))]
    have hneg : (∏ t ∈ upper, (embed a - embed (f t))) =
        (-1 : K) ^ (r - l) * ∏ t ∈ upper, (embed (f t) - embed a) := by
      calc
        ∏ t ∈ upper, (embed a - embed (f t))
            = ∏ t ∈ upper, (-1 : K) * (embed (f t) - embed a) := by
                refine Finset.prod_congr rfl fun t _ => by ring
        _ = (∏ _t ∈ upper, (-1 : K)) * ∏ t ∈ upper, (embed (f t) - embed a) :=
              Finset.prod_mul_distrib
        _ = (-1 : K) ^ (r - l) * ∏ t ∈ upper, (embed (f t) - embed a) := by
              rw [Finset.prod_const, hupper_card]
    change (∏ t ∈ upper, (embed a - embed (f t))) *
        (∏ t ∈ lower, (embed a - embed (f t))) = _
    rw [hneg]
    ring
  let P_pos : K := (∏ t ∈ lower, (embed a - embed (f t))) *
    (∏ t ∈ upper, (embed (f t) - embed a))
  have hP_pos : 0 < P_pos := by
    refine mul_pos (Finset.prod_pos fun t ht => ?_) (Finset.prod_pos fun t ht => ?_)
    · have ht' := Finset.mem_filter.mp ht
      have hne := (Finset.mem_erase.mp ht'.1).1
      have hlt_t : t.1 < r + 1 := t.2
      have hnotlt : ¬ l < t.1 := mt (Fin.lt_def (a := l_fin) (b := t)).mpr ht'.2
      have hlt : (⟨t.1, by omega⟩ : Fin (Fintype.card A)) < ⟨l, by omega⟩ :=
        Fin.lt_def.mpr (by
          have : t.1 ≠ l := fun h => hne (Fin.ext h)
          dsimp
          omega)
      exact sub_pos.mpr (henum_mono _ _ hlt)
    · have ht' := Finset.mem_filter.mp ht
      have hlt_t : t.1 < r + 1 := t.2
      have hlt : (⟨l, by omega⟩ : Fin (Fintype.card A)) < ⟨t.1, by omega⟩ :=
        Fin.lt_def.mpr ht'.2
      exact sub_pos.mpr (henum_mono _ _ hlt)
  have hsign : (-1 : K) ^ (r - l) * lagrangeWeight embed T a = P_pos⁻¹ := by
    simp only [lagrangeWeight, ha_mem, ↓reduceIte]
    rw [hprod_eq, hsplit_prod]
    change (-1 : K) ^ (r - l) * ((-1 : K) ^ (r - l) * P_pos)⁻¹ = P_pos⁻¹
    have hP_ne : P_pos ≠ 0 := ne_of_gt hP_pos
    have hm1 : (-1 : K) ^ (r - l) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsq : (-1 : K) ^ (r - l) * (-1 : K) ^ (r - l) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    field_simp [hP_ne, hm1]
  rw [hsign]
  exact inv_pos.mpr hP_pos

end OrderedSignLemma

section Theorem6Proofs

variable {K A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [DecidableEq A]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq A] in
private lemma sum_fin_val_mul_two : ∀ k : ℕ, 2 * ∑ i : Fin k, i.1 = k * (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [sum_fin_val_mul_two k]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq A] in
private lemma sum_fin_val (k : ℕ) : ∑ i : Fin k, i.1 = k * (k - 1) / 2 := by
  have h := sum_fin_val_mul_two k
  omega

private lemma theorem6_necessity (embed : A ↪ K) {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    {d : Fin k → ℕ} (hd_mono : Monotone d)
    (hd_lt : ∀ i : Fin k, d i < Fintype.card A)
    (hex : ∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)), IsNormalizedDetector Q) :
    ∀ i : Fin k, i.1 ≤ d i := by
  rcases hex with ⟨Q, hQ_mem, hQ_norm⟩
  let S_emb : Finset K := Finset.univ.image embed
  have hS_card : S_emb.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ embed.injective, Finset.card_univ]
  let ord : Fin (Fintype.card A) ≃o S_emb := S_emb.orderIsoOfFin hS_card
  let enum : Fin (Fintype.card A) → A := fun i => Classical.choose (Finset.mem_image.mp (ord i).2)
  have henum_spec : ∀ i, embed (enum i) = (ord i).1 :=
    fun i => (Classical.choose_spec (Finset.mem_image.mp (ord i).2)).2
  have henum_inj : Function.Injective enum := by
    intro i₁ i₂ h
    have h1 : (ord i₁).1 = (ord i₂).1 := by rw [← henum_spec i₁, ← henum_spec i₂, h]
    exact ord.injective (Subtype.ext h1)
  have henum_mono : ∀ i j : Fin (Fintype.card A), i < j → embed (enum i) < embed (enum j) := by
    intro i j hij
    rw [henum_spec i, henum_spec j]
    exact ord.strictMono hij
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨j, hj⟩
  let T (i : Fin k) : Finset A :=
    Finset.univ.image (fun t : Fin (d i + 1) => enum ⟨t.1, lt_of_lt_of_le t.2 (hd_lt i)⟩)
  have hT_card : ∀ i, (T i).card = d i + 1 := by
    intro i
    rw [Finset.card_image_of_injective _ fun t₁ t₂ ht => by
      have := henum_inj ht
      exact Fin.ext (by simpa using congr_arg Fin.val this)]
    simp
  let w (i : Fin k) : A → K := lagrangeWeight embed (T i)
  have hw_perp : ∀ i, w i ∈ perp (polyEvalSpace embed (d i)) :=
    fun i => lagrangeWeight_mem_perp embed (hT_card i)
  have hcontract := contract_eq_zero_of_mem_allDirSpace hQ_mem hw_perp
  have hno_rain : ∀ x : Fin k → A, (∀ i, x i ∈ T i) → ¬ IsRainbow x := by
    intro x hx hrain
    have hj_m : j.1 < k := j.2
    let f_inj : Fin (j.1 + 1) → T j := fun r =>
      have hr_lt : r.1 < j.1 + 1 := r.2
      ⟨x ⟨r.1, by omega⟩, by
        let r' : Fin k := ⟨r.1, by omega⟩
        have hr'_le : r' ≤ j := Fin.le_def.mpr (by simp [r']; omega)
        have hdr' : d r' + 1 ≤ d j + 1 := Nat.succ_le_succ (hd_mono hr'_le)
        have hmem := hx r'
        rw [Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨t, _, ht⟩
        exact ⟨⟨t.1, lt_of_lt_of_le t.2 hdr'⟩, Finset.mem_univ _, ht⟩⟩
    have hf_inj : Function.Injective f_inj := fun r₁ r₂ hr => by
      have := hrain (congr_arg Subtype.val hr)
      exact Fin.ext (by simpa using congr_arg Fin.val this)
    have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe, hT_card j] at hcard_le
    omega
  let T0 : Finset A := T ⟨0, hk_pos⟩
  have hsum_T0 : ∑ x : Fin k → A, Q x * ∏ i : Fin k, w i (x i) =
      ∑ a ∈ T0, ∏ i : Fin k, w i a := by
    let diag : Finset (Fin k → A) := T0.image (fun a _ => a)
    have hdiag_inj : Function.Injective (fun a : A => (fun _ : Fin k => a)) := fun a₁ a₂ h =>
      congr_fun h ⟨0, hk_pos⟩
    have hsub : diag ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a₁ _ a₂ _ ha => hdiag_inj ha]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hQ_norm.1 _ (isMonochromatic_const a), one_mul]
    · intro x _ hx_not
      by_cases hxT : ∀ i, x i ∈ T i
      · have hnr := hno_rain x hxT
        by_cases hm : IsMonochromatic x
        · exfalso
          apply hx_not
          refine Finset.mem_image.mpr ⟨x ⟨0, hk_pos⟩, hxT ⟨0, hk_pos⟩, ?_⟩
          ext i
          exact (hm i ⟨0, hk_pos⟩).symm
        · rw [hQ_norm.2 x ⟨hm, hnr⟩, zero_mul]
      · push_neg at hxT
        rcases hxT with ⟨i₀, hi₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (lagrangeWeight_eq_zero_of_notMem embed hi₀),
          mul_zero]
  rw [hsum_T0] at hcontract
  let d0 := d ⟨0, hk_pos⟩
  have hsign_pos : ∀ l : Fin (d0 + 1),
      0 < (-1 : K) ^ (∑ i : Fin k, d i) *
        ∏ i : Fin k, w i (enum ⟨l.1, lt_of_lt_of_le l.2 (hd_lt ⟨0, hk_pos⟩)⟩) := by
    intro l
    have hle_di : ∀ i : Fin k, l.1 ≤ d i := fun i => by
      have h0i := hd_mono (Fin.le_def.mpr (Nat.zero_le i.1) : (⟨0, hk_pos⟩ : Fin k) ≤ i)
      have hl := l.2
      dsimp [d0] at hl
      omega
    have hsign_exp : (-1 : K) ^ (∑ i : Fin k, d i) =
        ∏ i : Fin k, (-1 : K) ^ (d i - l.1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rcases hk_even with ⟨m, rfl⟩
      have hexp : ∑ i : Fin (m + m), d i = (∑ i : Fin (m + m), (d i - l.1)) + (m + m) * l.1 := by
        calc
          ∑ i : Fin (m + m), d i
              = ∑ i : Fin (m + m), ((d i - l.1) + l.1) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  exact (Nat.sub_add_cancel (hle_di i)).symm
          _ = (∑ i : Fin (m + m), (d i - l.1)) + ∑ _i : Fin (m + m), l.1 :=
                Finset.sum_add_distrib
          _ = (∑ i : Fin (m + m), (d i - l.1)) + (m + m) * l.1 := by
                simp [Finset.sum_const, smul_eq_mul]
      rw [hexp, pow_add]
      have heven_pow : (-1 : K) ^ ((m + m) * l.1) = 1 := by
        have hmul : (m + m) * l.1 = 2 * (m * l.1) := by ring
        rw [hmul, pow_mul]
        norm_num
      rw [heven_pow, mul_one]
    rw [hsign_exp, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    exact lagrangeWeight_sign_initial_segment embed enum henum_inj henum_mono
      (hd_lt i) (hle_di i)
  have hsum_T0_idx : (∑ a ∈ T0, ∏ i : Fin k, w i a) =
      ∑ l : Fin (d0 + 1), ∏ i : Fin k, w i (enum ⟨l.1, lt_of_lt_of_le l.2 (hd_lt ⟨0, hk_pos⟩)⟩) := by
    let f0 : Fin (d0 + 1) → A := fun l => enum ⟨l.1, lt_of_lt_of_le l.2 (hd_lt ⟨0, hk_pos⟩)⟩
    have hf0_inj : Function.Injective f0 := fun l₁ l₂ h => by
      have := henum_inj h
      exact Fin.ext (by simpa using congr_arg Fin.val this)
    have hT0_eq : T0 = Finset.univ.image f0 := rfl
    rw [hT0_eq, Finset.sum_image fun l₁ _ l₂ _ hl => hf0_inj hl]
  have hsum_pos : 0 < ∑ l : Fin (d0 + 1), (-1 : K) ^ (∑ i : Fin k, d i) *
      ∏ i : Fin k, w i (enum ⟨l.1, lt_of_lt_of_le l.2 (hd_lt ⟨0, hk_pos⟩)⟩) :=
    Finset.sum_pos (fun l _ => hsign_pos l) Finset.univ_nonempty
  rw [← Finset.mul_sum, ← hsum_T0_idx, hcontract, mul_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- **Theorem 6 (part 1: existence iff)** (`SUB.tex` line 172):
Over an ordered field `K`, for even `k > 0`, `k ≤ D`, and `d_0 ≤ ⋯ ≤ d_{k-1} < D`,
a normalized detector in `allDirSpace (fun i => polyEvalSpace embed (d i))` exists
if and only if `i ≤ d i` for all `i : Fin k`. -/
theorem theorem6_exists_iff (embed : A ↪ K) {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (hk_le : k ≤ Fintype.card A) {d : Fin k → ℕ} (hd_mono : Monotone d)
    (hd_lt : ∀ i : Fin k, d i < Fintype.card A) :
    (∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)), IsNormalizedDetector Q) ↔
      ∀ i : Fin k, i.1 ≤ d i := by
  constructor
  · exact theorem6_necessity embed hk_pos hk_even hd_mono hd_lt
  · intro hfeas
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hm_pos : 1 ≤ m := by
      rcases hk_even with ⟨t, ht⟩
      omega
    let U' : Fin m → Submodule K (A → K) := fun i => polyEvalSpace embed (d i.succ)
    let d' : Fin m → ℕ := fun i => d i.succ
    have hMDS' : ∀ i : Fin m, IsMDS (U' i) (d' i) :=
      fun i => polyEvalSpace_isMDS embed (d' i) (le_of_lt (hd_lt i.succ))
    have hd'_lt : ∀ i : Fin m, d' i < Fintype.card A := fun i => hd_lt i.succ
    have hd'_mono : Monotone d' := fun i j hij =>
      hd_mono (Fin.le_def.mpr (Nat.succ_le_succ (Fin.le_def.mp hij)))
    have hfeas' : ∀ i : Fin m, i.1 + 1 ≤ d' i := fun i => hfeas i.succ
    obtain ⟨Q, hQ_anc, hQ_norm⟩ :=
      (theorem4_exists_iff hm_pos hMDS' hd'_lt hd'_mono).mpr hfeas'
    refine ⟨Q, ?_, hQ_norm⟩
    have hle_space : anchoredSpace U' ≤ allDirSpace (fun i => polyEvalSpace embed (d i)) := by
      refine iSup_le fun i => ?_
      exact le_iSup_of_le i.succ le_rfl
    exact hle_space hQ_anc

/-- **Theorem 6 (part 2: dimension sum lower bound)** (`SUB.tex` line 172):
For even `k > 0`, `k ≤ D`, and `d_0 ≤ ⋯ ≤ d_{k-1} < D`, any feasible profile satisfies
`∑ i, d i ≥ k * (k - 1) / 2`. -/
theorem theorem6_sum_ge (embed : A ↪ K) {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (hk_le : k ≤ Fintype.card A) {d : Fin k → ℕ} (hd_mono : Monotone d)
    (hd_lt : ∀ i : Fin k, d i < Fintype.card A)
    (hex : ∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)), IsNormalizedDetector Q) :
    k * (k - 1) / 2 ≤ ∑ i : Fin k, d i := by
  have hfeas := (theorem6_exists_iff embed hk_pos hk_even hk_le hd_mono hd_lt).mp hex
  rw [← sum_fin_val k]
  exact Finset.sum_le_sum fun i _ => hfeas i

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype A] [DecidableEq A] in
private lemma sliceSubspace_bot {k : ℕ} (i : Fin k) :
    sliceSubspace (K := K) (A := A) i ⊥ = ⊥ := by
  rw [eq_bot_iff]
  intro Q hQ
  ext x
  have hmem : (fun a => Q (Function.update x i a)) ∈ (⊥ : Submodule K (A → K)) := hQ x
  rw [Submodule.mem_bot] at hmem
  have hx := congr_fun hmem (x i)
  simpa using hx

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype A] [DecidableEq A] in
private lemma permute_allDirSpace_iff {k : ℕ} (σ : Equiv.Perm (Fin k))
    (U : Fin k → Submodule K (A → K)) (Q : (Fin k → A) → K) :
    Q ∈ allDirSpace U ↔ (fun x => Q (x ∘ σ.symm)) ∈ allDirSpace (fun i => U (σ i)) := by
  let permLM : ((Fin k → A) → K) ≃ₗ[K] ((Fin k → A) → K) :=
    { toFun := fun f x => f (x ∘ σ.symm)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f x => f (x ∘ σ)
      left_inv := fun f => by ext x; simp [Function.comp_def]
      right_inv := fun f => by ext x; simp [Function.comp_def] }
  have hupd : ∀ (i : Fin k) (x : Fin k → A) (a : A),
      Function.update (x ∘ σ.symm) (σ i) a = (Function.update x i a) ∘ σ.symm := by
    intro i x a
    ext j
    by_cases hj : j = σ i
    · subst hj
      simp only [Function.comp_def, Function.update_self]
      rw [σ.symm_apply_apply]
      simp
    · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, σ.apply_symm_apply])
      simp [Function.comp_def, hj, hne]
  have hslice : ∀ (i : Fin k) (f : (Fin k → A) → K),
      f ∈ sliceSubspace (σ i) (U (σ i)) ↔ permLM f ∈ sliceSubspace i (U (σ i)) := by
    intro i f
    constructor
    · intro hf x
      have hx := hf (x ∘ σ.symm)
      have heq : (fun a => permLM f (Function.update x i a)) =
          (fun a => f (Function.update (x ∘ σ.symm) (σ i) a)) := by
        ext a; simp [permLM, hupd]
      rwa [heq]
    · intro hf x
      have hx := hf (x ∘ σ)
      have heq : (fun a => f (Function.update x (σ i) a)) =
          (fun a => permLM f (Function.update (x ∘ σ) i a)) := by
        ext a
        have h1 : (Function.update (x ∘ σ) i a) ∘ σ.symm = Function.update x (σ i) a := by
          rw [← hupd]
          ext j; simp [Function.comp_def]
        simp [permLM, h1]
      rwa [heq]
  have hsup : Submodule.map permLM.toLinearMap (allDirSpace U) =
      allDirSpace (fun i => U (σ i)) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun j => ?_
      intro f hf
      have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
      rw [Submodule.mem_comap]
      refine Submodule.mem_iSup_of_mem (σ.symm j) ?_
      change permLM f ∈ sliceSubspace (σ.symm j) (U (σ (σ.symm j)))
      rw [← hslice (σ.symm j) f, ← hj]
      exact hf
    · refine iSup_le fun i => ?_
      intro f hf
      refine ⟨permLM.symm f, ?_, permLM.apply_symm_apply f⟩
      refine Submodule.mem_iSup_of_mem (σ i) ?_
      rw [hslice i]
      simpa using hf
  rw [← hsup]
  constructor
  · intro hQ
    exact Submodule.mem_map_of_mem hQ
  · rintro ⟨f, hf, hfeq⟩
    have := permLM.injective hfeq
    rwa [← this]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype A] [DecidableEq A] in
private lemma permute_isNormalizedDetector {k : ℕ} (σ : Equiv.Perm (Fin k))
    (Q : (Fin k → A) → K) :
    IsNormalizedDetector Q ↔ IsNormalizedDetector (fun x => Q (x ∘ σ.symm)) := by
  have hmono : ∀ x : Fin k → A, IsMonochromatic x ↔ IsMonochromatic (x ∘ σ.symm) := by
    intro x
    constructor <;> intro h i j
    · exact h (σ.symm i) (σ.symm j)
    · have hij := h (σ i) (σ j)
      simpa [Function.comp_def, Equiv.symm_apply_apply] using hij
  have hrain : ∀ x : Fin k → A, IsRainbow x ↔ IsRainbow (x ∘ σ.symm) := by
    intro x
    constructor <;> intro h i j hij
    · exact σ.symm.injective (h hij)
    · have h' := h (by
        show (x ∘ σ.symm) (σ i) = (x ∘ σ.symm) (σ j)
        simpa [Function.comp_def, Equiv.symm_apply_apply] using hij)
      exact σ.injective h'
  have hmix : ∀ x : Fin k → A, IsMixed x ↔ IsMixed (x ∘ σ.symm) := fun x => by
    simp [IsMixed, hmono x, hrain x]
  have hcomp_id : ∀ x : Fin k → A, (x ∘ σ) ∘ σ.symm = x := fun x => by
    ext i; simp [Function.comp_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => h1 _ ((hmono x).mp hx), fun x hx => h2 _ ((hmix x).mp hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : IsMonochromatic (x ∘ σ) := (hmono (x ∘ σ)).mpr (by simpa [hcomp_id] using hx)
      have h1' := h1 (x ∘ σ) hx'
      simpa [hcomp_id] using h1'
    · have hx' : IsMixed (x ∘ σ) := (hmix (x ∘ σ)).mpr (by simpa [hcomp_id] using hx)
      have h2' := h2 (x ∘ σ) hx'
      simpa [hcomp_id] using h2'

/-- **Theorem 6 (part 3: equality rigidity)** (`SUB.tex` line 172):
For even `k > 0`, `k ≤ D`, and any (not necessarily sorted) profile `d : Fin k → ℕ` with
`d i < D`, if a normalized detector exists and `∑ i, d i = k * (k - 1) / 2`, then:
- `d` is a permutation of `(0, 1, ..., k - 1)`,
- the normalized detector is unique, and
- all of its rainbow entries are nonzero. -/
theorem theorem6_equality_rigidity (embed : A ↪ K) {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (hk_le : k ≤ Fintype.card A) {d : Fin k → ℕ} (hd_lt : ∀ i : Fin k, d i < Fintype.card A)
    (hex : ∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)), IsNormalizedDetector Q)
    (hsum : ∑ i : Fin k, d i = k * (k - 1) / 2) :
    (∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, d (σ i) = i.1) ∧
    (∃! Q : (Fin k → A) → K,
      Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)) ∧ IsNormalizedDetector Q) ∧
    (∀ Q : (Fin k → A) → K,
      Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)) ∧ IsNormalizedDetector Q →
        AllRainbowNonzero Q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hm_pos : 1 ≤ m := by
    rcases hk_even with ⟨t, ht⟩
    omega
  let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort d
  let d_sorted : Fin (m + 1) → ℕ := d ∘ σ
  have hd_mono : Monotone d_sorted := Tuple.monotone_sort d
  have hd_sorted_lt : ∀ i : Fin (m + 1), d_sorted i < Fintype.card A := fun i => hd_lt (σ i)
  have hex_sorted : ∃ Q' ∈ allDirSpace (fun i => polyEvalSpace embed (d_sorted i)),
      IsNormalizedDetector Q' := by
    rcases hex with ⟨Q, hQ_mem, hQ_norm⟩
    exact ⟨fun x => Q (x ∘ σ.symm),
      (permute_allDirSpace_iff σ (fun i => polyEvalSpace embed (d i)) Q).mp hQ_mem,
      (permute_isNormalizedDetector σ Q).mp hQ_norm⟩
  have hfeas := (theorem6_exists_iff embed hk_pos hk_even hk_le hd_mono hd_sorted_lt).mp
    hex_sorted
  have hsum_sorted : ∑ i : Fin (m + 1), d_sorted i = ∑ i : Fin (m + 1), i.1 := by
    change (∑ i : Fin (m + 1), d (σ i)) = ∑ i : Fin (m + 1), i.1
    rw [Equiv.sum_comp σ d, hsum, sum_fin_val (m + 1)]
  have hd_eq : ∀ i : Fin (m + 1), d_sorted i = i.1 := by
    have hsub_zero : ∑ i : Fin (m + 1), (d_sorted i - i.1) = 0 := by
      have hadd : (∑ i : Fin (m + 1), (d_sorted i - i.1)) + ∑ i : Fin (m + 1), i.1 =
          ∑ i : Fin (m + 1), d_sorted i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hfeas i)
      omega
    intro i
    have hi0 : d_sorted i - i.1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hsub_zero) i (Finset.mem_univ i)
    have hle := hfeas i
    omega
  refine ⟨⟨σ, hd_eq⟩, ?_⟩
  let U_min : Fin m → Submodule K (A → K) := fun i => polyEvalSpace embed (i.1 + 1)
  let d_min : Fin m → ℕ := fun i => i.1 + 1
  have hMDS_min : ∀ i : Fin m, IsMDS (U_min i) (d_min i) := fun i =>
    polyEvalSpace_isMDS embed (d_min i) (by
      have := hd_sorted_lt i.succ
      have := hd_eq i.succ
      dsimp [d_min]
      omega)
  have hd_min_lt : ∀ i : Fin m, d_min i < Fintype.card A := fun i => by
    have := hd_sorted_lt i.succ
    have := hd_eq i.succ
    dsimp [d_min]
    omega
  have hspace_eq : allDirSpace (fun i : Fin (m + 1) => polyEvalSpace embed (d_sorted i)) =
      anchoredSpace U_min := by
    have hcongr : (fun i : Fin (m + 1) => polyEvalSpace embed (d_sorted i)) =
        (fun i : Fin (m + 1) => polyEvalSpace embed i.1) := by
      ext i f; rw [hd_eq i]
    rw [hcongr, allDirSpace, anchoredSpace]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [polyEvalSpace_zero, sliceSubspace_bot]
      · exact le_iSup_of_le i' le_rfl
    · refine iSup_le fun i => ?_
      exact le_iSup_of_le i.succ le_rfl
  obtain ⟨⟨Q₀', ⟨hQ₀'_anc, hQ₀'_norm⟩, hQ₀'_uniq⟩, hQ₀'_rain_all⟩ :=
    theorem4_minimal_unique_and_nonzero hm_pos hMDS_min hd_min_lt (fun _ => rfl)
  have hQ₀'_rain : AllRainbowNonzero Q₀' := hQ₀'_rain_all Q₀' ⟨hQ₀'_anc, hQ₀'_norm⟩
  let Q₀ : (Fin (m + 1) → A) → K := fun x => Q₀' (x ∘ σ)
  have hQ₀_perm : (fun x => Q₀ (x ∘ σ.symm)) = Q₀' := by
    ext x; simp [Q₀, Function.comp_def]
  have hQ₀_mem : Q₀ ∈ allDirSpace (fun i => polyEvalSpace embed (d i)) := by
    rw [permute_allDirSpace_iff σ (fun i => polyEvalSpace embed (d i))]
    change (fun x => Q₀ (x ∘ σ.symm)) ∈ allDirSpace (fun i => polyEvalSpace embed (d_sorted i))
    rw [hQ₀_perm, hspace_eq]
    exact hQ₀'_anc
  have hQ₀_norm : IsNormalizedDetector Q₀ := by
    rw [permute_isNormalizedDetector σ]
    rw [hQ₀_perm]
    exact hQ₀'_norm
  have hQ₀_rain : AllRainbowNonzero Q₀ := by
    intro x hx
    apply hQ₀'_rain (x ∘ σ)
    intro i j hij
    exact σ.injective (hx hij)
  have huniq : ∀ Q, Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)) ∧ IsNormalizedDetector Q →
      Q = Q₀ := by
    rintro Q ⟨hQ_mem, hQ_norm⟩
    let Q' : (Fin (m + 1) → A) → K := fun x => Q (x ∘ σ.symm)
    have hQ'_mem : Q' ∈ anchoredSpace U_min := by
      rw [← hspace_eq]
      exact (permute_allDirSpace_iff σ (fun i => polyEvalSpace embed (d i)) Q).mp hQ_mem
    have hQ'_norm : IsNormalizedDetector Q' := (permute_isNormalizedDetector σ Q).mp hQ_norm
    have hQ'_eq : Q' = Q₀' := hQ₀'_uniq Q' ⟨hQ'_mem, hQ'_norm⟩
    ext x
    have hx := congr_fun hQ'_eq (x ∘ σ)
    simpa [Q', Q₀, Function.comp_def] using hx
  refine ⟨⟨Q₀, ⟨hQ₀_mem, hQ₀_norm⟩, huniq⟩, fun Q hQ => ?_⟩
  rw [huniq Q hQ]
  exact hQ₀_rain

/-- **Theorem 6 (part 4: four-petal corollary)** (`SUB.tex` line 172):
For `k = 4`, the minimum total dimension is `6`, and no all-positive profile (`∀ i, 0 < d i`)
with `∑ i, d i = 6` admits a normalized detector. -/
theorem theorem6_four_petal_corollary (embed : A ↪ K) (hD : 4 ≤ Fintype.card A)
    {d : Fin 4 → ℕ} (hd_lt : ∀ i : Fin 4, d i < Fintype.card A) :
    ((∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)),
      IsNormalizedDetector Q) → 6 ≤ ∑ i : Fin 4, d i) ∧
    ((∀ i : Fin 4, 0 < d i) → ∑ i : Fin 4, d i = 6 →
      ¬ ∃ Q ∈ allDirSpace (fun i => polyEvalSpace embed (d i)), IsNormalizedDetector Q) := by
  constructor
  · rintro ⟨Q, hQ_mem, hQ_norm⟩
    let σ : Equiv.Perm (Fin 4) := Tuple.sort d
    let d_sorted : Fin 4 → ℕ := d ∘ σ
    have hd_mono : Monotone d_sorted := Tuple.monotone_sort d
    have hQ'_mem : (fun x => Q (x ∘ σ.symm)) ∈
        allDirSpace (fun i => polyEvalSpace embed (d_sorted i)) :=
      (permute_allDirSpace_iff σ (fun i => polyEvalSpace embed (d i)) Q).mp hQ_mem
    have hQ'_norm : IsNormalizedDetector (fun x => Q (x ∘ σ.symm)) :=
      (permute_isNormalizedDetector σ Q).mp hQ_norm
    have hsum_sorted : 6 ≤ ∑ i : Fin 4, d_sorted i :=
      theorem6_sum_ge embed (by omega) (by decide) hD hd_mono (fun i => hd_lt (σ i))
        ⟨_, hQ'_mem, hQ'_norm⟩
    have hsum_eq : ∑ i : Fin 4, d_sorted i = ∑ i : Fin 4, d i := Equiv.sum_comp σ d
    omega
  · intro hpos hsum hex
    obtain ⟨⟨σ, hσ⟩, _, _⟩ :=
      theorem6_equality_rigidity embed (by omega) (by decide) hD hd_lt hex (by simpa using hsum)
    have h0 := hσ 0
    have hp := hpos (σ 0)
    omega

end Theorem6Proofs

end Sunflower
