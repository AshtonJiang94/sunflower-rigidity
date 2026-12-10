import Sunflower.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-!
# MDS Duality, Tensor Space Dimension, and Distinct-Coordinate Grid Interpolation

Formalizes §4 and the annihilator duality needed for §5 of
`Sunflower_Integrated_Structure_and_Optimization_EN_20261117_1028_SUB.tex`:
- **Lemma 2** (`lemma2_dual_mds`, `lemma2_exact_support`): Dual of a `d`-MDS space is
  `(D - d)`-MDS, and every `(d + 1)`-subset supports a dual vector with exact support `T`.
- **Tensor dimension & annihilator duality** (`finrank_tensorSpace`,
  `mem_fixedAnchorSpace_iff_orthogonal_tensorSpace`):
  `finrank (tensorSpace W) = ∏ i, finrank (W i)` and
  `fixedAnchorSpace U = perp (tensorSpace (fun i => perp (U i)))`.
- **Lemma 3** (`card_omega`, `lemma3_distinct_grid`):
  Restriction from `tensorSpace W` to `K^{Ω_a}` is injective, and there exists a recursively
  selected grid `G_a ⊆ Ω_a` of size `∏ i, h_i` on which restriction is an isomorphism.
-/

noncomputable section

open scoped BigOperators Finset
open Module

namespace Sunflower

section PerpAndLemma2

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
lemma pairingLM_surjective : Function.Surjective (pairingLM (K := K) (A := A)) := by
  have hdim : Module.finrank K (A → K) = Module.finrank K ((A → K) →ₗ[K] K) := by
    simp [Module.finrank_linearMap]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp pairingLM_injective

/-- Evaluation of pairing against elements of `U`. -/
def evalPairingLM (U : Submodule K (A → K)) : (A → K) →ₗ[K] (U →ₗ[K] K) where
  toFun h :=
    { toFun := fun u => pairing u.1 h
      map_add' := fun u₁ u₂ => pairing_add_left u₁.1 u₂.1 h
      map_smul' := fun c u => by simp [pairing_smul_left] }
  map_add' h₁ h₂ := by ext u; simp [pairing_add_right]
  map_smul' c h := by ext u; simp [pairing_smul_right]

omit [DecidableEq A] in
lemma ker_evalPairingLM (U : Submodule K (A → K)) :
    LinearMap.ker (evalPairingLM U) = perp U := by
  ext h
  simp [evalPairingLM, mem_perp_iff, LinearMap.mem_ker, LinearMap.ext_iff]

omit [DecidableEq A] in
lemma range_evalPairingLM (U : Submodule K (A → K)) :
    LinearMap.range (evalPairingLM U) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  obtain ⟨V, hcompl⟩ := Submodule.exists_isCompl U
  let ψ : (A → K) →ₗ[K] K := φ.comp (Submodule.linearProjOfIsCompl U V hcompl)
  obtain ⟨h, hh⟩ := pairingLM_surjective ψ
  refine ⟨h, ?_⟩
  ext u
  have h1 : evalPairingLM U h u = pairing h u.1 := by
    simp [evalPairingLM, pairing_comm]
  rw [h1, ← pairingLM_apply, hh]
  simp [ψ]

omit [DecidableEq A] in
theorem finrank_perp (U : Submodule K (A → K)) :
    Module.finrank K (perp U) = Fintype.card A - Module.finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (evalPairingLM U)
  rw [range_evalPairingLM, ker_evalPairingLM, finrank_top, Module.finrank_linearMap,
    Module.finrank_self, mul_one, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at h
  omega

/-- **Lemma 2 (part 1)** (`SUB.tex` line 88):
If `U` is a `d`-dimensional MDS space and `d ≤ D`, then `U⊥` is a `(D - d)`-dimensional
MDS space. -/
theorem lemma2_dual_mds {U : Submodule K (A → K)} {d : ℕ}
    (hU : IsMDS U d) (hd : d ≤ Fintype.card A) :
    IsMDS (perp U) (Fintype.card A - d) := by
  have hrank : Module.finrank K (perp U) = Fintype.card A - d := by
    rw [finrank_perp, hU.1]
  refine ⟨hrank, fun S hS => ?_⟩
  let φ : perp U →ₗ[K] (S → K) := (restrictTo S).comp (perp U).subtype
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨w, hw⟩ hw0
    have hwS : ∀ a ∈ S, w a = 0 := fun a ha => congr_fun hw0 ⟨a, ha⟩
    have hSc_card : Sᶜ.card = d := by
      rw [Finset.card_compl, hS]
      omega
    have hbij := hU.2 Sᶜ hSc_card
    have hw_zero : ∀ a : A, w a = 0 := by
      intro a
      by_cases ha : a ∈ S
      · exact hwS a ha
      · have ha' : a ∈ Sᶜ := Finset.mem_compl.mpr ha
        obtain ⟨⟨f, hfU⟩, hf_eq⟩ := hbij.2 (Pi.single ⟨a, ha'⟩ 1)
        have hf_val : ∀ b ∈ Sᶜ, f b = if b = a then 1 else 0 := by
          intro b hb
          have := congr_fun hf_eq ⟨b, hb⟩
          simpa [restrictTo, Pi.single_apply] using this
        have hpair : pairing f w = 0 := hw f hfU
        have hsum : pairing f w = ∑ b ∈ Sᶜ, f b * w b + ∑ b ∈ S, f b * w b := by
          simp only [pairing]
          rw [add_comm, Finset.sum_add_sum_compl S (fun b => f b * w b)]
        rw [hpair] at hsum
        have hS_sum : ∑ b ∈ S, f b * w b = 0 :=
          Finset.sum_eq_zero fun b hb => by rw [hwS b hb, mul_zero]
        have hSc_sum : ∑ b ∈ Sᶜ, f b * w b = w a := by
          calc
            ∑ b ∈ Sᶜ, f b * w b
                = ∑ b ∈ Sᶜ, (if b = a then (1 : K) else 0) * w b := by
                    refine Finset.sum_congr rfl fun b hb => ?_
                    rw [hf_val b hb]
            _ = w a := by simp [ha']
        rw [hS_sum, hSc_sum, add_zero] at hsum
        exact hsum.symm
    ext a
    exact hw_zero a
  have hdim : Module.finrank K (perp U) = Module.finrank K (S → K) := by
    simp [hrank, hS]
  exact ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ_inj⟩

/-- **Lemma 2 (part 2)** (`SUB.tex` line 88):
Every set `T` of `d + 1` coordinates supports a dual vector `w ∈ U⊥` whose support is
exactly `T` (`w a ≠ 0 ↔ a ∈ T`). -/
theorem lemma2_exact_support {U : Submodule K (A → K)} {d : ℕ}
    (hU : IsMDS U d) (T : Finset A) (hT : T.card = d + 1) :
    ∃ w ∈ perp U, ∀ a : A, w a ≠ 0 ↔ a ∈ T := by
  have hD : d + 1 ≤ Fintype.card A := hT ▸ Finset.card_le_univ T
  let Tc : Finset A := Tᶜ
  let φ : perp U →ₗ[K] (Tc → K) := (restrictTo Tc).comp (perp U).subtype
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have h1 : Module.finrank K (perp U) = Fintype.card A - d := by
      rw [finrank_perp, hU.1]
    have h2 : Module.finrank K (Tc → K) = Fintype.card A - (d + 1) := by
      simp [Tc, Finset.card_compl, hT]
    rw [h1, h2] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push_neg at hnot_inj
  rcases hnot_inj with ⟨⟨w, hw⟩, hw_compl, hw_ne⟩
  have hw_out : ∀ a ∉ T, w a = 0 := fun a ha =>
    congr_fun hw_compl ⟨a, Finset.mem_compl.mpr ha⟩
  have hw_ne' : w ≠ 0 := by
    intro h0
    apply hw_ne
    ext a
    simp [h0]
  refine ⟨w, hw, fun a => ⟨fun ha => by_contra fun haT => ha (hw_out a haT), fun haT ha0 => ?_⟩⟩
  have hErase_card : (T.erase a).card = d := by
    rw [Finset.card_erase_of_mem haT, hT]
    omega
  have hbij := hU.2 (T.erase a) hErase_card
  apply hw_ne'
  ext b
  by_cases hb : b ∈ T.erase a
  · obtain ⟨⟨f, hfU⟩, hf_eq⟩ := hbij.2 (Pi.single ⟨b, hb⟩ 1)
    have hf_val : ∀ c ∈ T.erase a, f c = if c = b then 1 else 0 := by
      intro c hc
      have := congr_fun hf_eq ⟨c, hc⟩
      simpa [restrictTo, Pi.single_apply] using this
    have hpair : pairing f w = 0 := hw f hfU
    have hzero_out : ∀ c ∉ T.erase a, w c = 0 := by
      intro c hc
      by_cases hca : c = a
      · subst hca; exact ha0
      · exact hw_out c fun hcT => hc (Finset.mem_erase.mpr ⟨hca, hcT⟩)
    have hsum : pairing f w = ∑ c ∈ T.erase a, f c * w c + ∑ c ∈ (T.erase a)ᶜ, f c * w c := by
      simp only [pairing]
      rw [← Finset.sum_add_sum_compl (T.erase a) (fun c => f c * w c)]
    rw [hpair] at hsum
    have hcomp_sum : ∑ c ∈ (T.erase a)ᶜ, f c * w c = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hzero_out c (Finset.mem_compl.mp hc), mul_zero]
    have hin_sum : ∑ c ∈ T.erase a, f c * w c = w b := by
      calc
        ∑ c ∈ T.erase a, f c * w c
            = ∑ c ∈ T.erase a, (if c = b then (1 : K) else 0) * w c := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [hf_val c hc]
        _ = w b := by simp [hb]
    rw [hcomp_sum, hin_sum, add_zero] at hsum
    exact hsum.symm
  · by_cases hba : b = a
    · subst hba; exact ha0
    · exact hw_out b fun hbT => hb (Finset.mem_erase.mpr ⟨hba, hbT⟩)

end PerpAndLemma2

section TensorSpaceAndAnnihilator

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

private lemma linearMap_apply_eq_sum (φ : (A → K) →ₗ[K] K) (f : A → K) :
    φ f = ∑ a : A, f a * φ (Pi.single (M := fun _ => K) a 1) := by
  classical
  have hf : f = ∑ a : A, f a • (Pi.single (M := fun _ => K) a 1) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  simp [map_sum, map_smul, smul_eq_mul]

omit [Fintype A] [DecidableEq A] in
private lemma sliceSubspace_zero_of_mem_tensorSpace {m : ℕ}
    (W : Fin (m + 1) → Submodule K (A → K)) {g : (Fin (m + 1) → A) → K}
    (hg : g ∈ tensorSpace W) (y : Fin m → A) :
    (fun a : A => g (Fin.cons a y)) ∈ W 0 := by
  by_cases hA : IsEmpty A
  · haveI := hA
    have h0 : (fun a : A => g (Fin.cons a y)) = 0 := funext fun a => IsEmpty.elim hA a
    rw [h0]
    exact (W 0).zero_mem
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hA
    rw [mem_tensorSpace_iff] at hg
    have h0 := hg 0 (Fin.cons a₀ y)
    have hupd : (fun a : A => g (Fin.cons a y)) =
        (fun a : A => g (Function.update (Fin.cons a₀ y) 0 a)) := by
      ext a
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    rwa [hupd]

omit [Fintype A] [DecidableEq A] in
private lemma sliceSubspace_last_of_mem_tensorSpace {m : ℕ}
    (W : Fin (m + 1) → Submodule K (A → K)) {g : (Fin (m + 1) → A) → K}
    (hg : g ∈ tensorSpace W) (y : Fin m → A) :
    (fun b : A => g (Fin.snoc y b)) ∈ W (Fin.last m) := by
  by_cases hA : IsEmpty A
  · haveI := hA
    have h0 : (fun b : A => g (Fin.snoc y b)) = 0 := funext fun b => IsEmpty.elim hA b
    rw [h0]
    exact (W (Fin.last m)).zero_mem
  · obtain ⟨b₀⟩ := not_isEmpty_iff.mp hA
    rw [mem_tensorSpace_iff] at hg
    have hl := hg (Fin.last m) (Fin.snoc y b₀)
    have hupd : (fun b : A => g (Fin.snoc y b)) =
        (fun b : A => g (Function.update (Fin.snoc y b₀) (Fin.last m) b)) := by
      ext b
      congr 1
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro k
        simp [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
    rwa [hupd]

/-- Dimension of the tensor product space `W₁ ⊗ ⋯ ⊗ W_m` equals `∏ i, dim W_i`. -/
theorem finrank_tensorSpace :
    ∀ {m : ℕ} (W : Fin m → Submodule K (A → K)),
      Module.finrank K (tensorSpace W) = ∏ i : Fin m, Module.finrank K (W i)
  | 0, W => by
    have htop : tensorSpace W = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [mem_tensorSpace_iff]
      intro i
      exact Fin.elim0 i
    rw [htop, finrank_top, Fin.prod_univ_zero, Module.finrank_pi_fintype]
    simp
  | m + 1, W => by
    let W₀ := W 0
    let W' := Fin.tail W
    let b := Module.finBasis K W₀
    obtain ⟨V₀, hcompl⟩ := Submodule.exists_isCompl W₀
    let π₀ := Submodule.linearProjOfIsCompl W₀ V₀ hcompl
    let coord (j : Fin (Module.finrank K W₀)) : (A → K) →ₗ[K] K :=
      (b.coord j).comp π₀
    let Φ : tensorSpace W →ₗ[K] (Fin (Module.finrank K W₀) → tensorSpace W') :=
      { toFun := fun g j =>
          ⟨fun y => coord j (fun a => g.1 (Fin.cons a y)), by
            rw [mem_tensorSpace_iff]
            intro i y
            have hlin : (fun b' => coord j (fun a => g.1 (Fin.cons a (Function.update y i b')))) =
                ∑ a : A, coord j (Pi.single (M := fun _ => K) a 1) •
                  (fun b' => g.1 (Function.update (Fin.cons a y) i.succ b')) := by
              ext b'
              rw [linearMap_apply_eq_sum (coord j)]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_update]
              refine Finset.sum_congr rfl fun a _ => mul_comm _ _
            rw [hlin]
            exact Submodule.sum_mem _ fun a _ => (W' i).smul_mem _
              ((mem_tensorSpace_iff.mp g.2) i.succ (Fin.cons a y))⟩
        map_add' := fun g₁ g₂ => by
          ext j y
          change coord j ((fun a => g₁.1 (Fin.cons a y)) + (fun a => g₂.1 (Fin.cons a y))) =
            coord j (fun a => g₁.1 (Fin.cons a y)) + coord j (fun a => g₂.1 (Fin.cons a y))
          exact map_add (coord j) _ _
        map_smul' := fun c g => by
          ext j y
          change coord j (c • fun a => g.1 (Fin.cons a y)) =
            c * coord j (fun a => g.1 (Fin.cons a y))
          exact map_smul (coord j) c _ }
    let Ψ : (Fin (Module.finrank K W₀) → tensorSpace W') →ₗ[K] tensorSpace W :=
      { toFun := fun h =>
          ⟨fun x => ∑ j, (h j).1 (Fin.tail x) * (b j).1 (x 0), by
            rw [mem_tensorSpace_iff]
            intro i x
            refine Fin.cases ?_ ?_ i
            · have hslice : (fun a => ∑ j, (h j).1 (Fin.tail (Function.update x 0 a)) *
                  (b j).1 (Function.update x 0 a 0)) =
                  ∑ j, (h j).1 (Fin.tail x) • (b j).1 := by
                ext a
                have htail : Fin.tail (Function.update x 0 a) = Fin.tail x := by
                  ext k; simp [Fin.tail, Function.update_of_ne (Fin.succ_ne_zero k)]
                simp [htail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [hslice]
              exact Submodule.sum_mem _ fun j _ => W₀.smul_mem _ (b j).2
            · intro i'
              have hslice : (fun b' => ∑ j, (h j).1 (Fin.tail (Function.update x i'.succ b')) *
                  (b j).1 (Function.update x i'.succ b' 0)) =
                  ∑ j, (b j).1 (x 0) •
                    (fun b' => (h j).1 (Function.update (Fin.tail x) i' b')) := by
                ext b'
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Function.update_of_ne (Fin.succ_ne_zero i').symm]
                refine Finset.sum_congr rfl fun j _ => ?_
                have htail : Fin.tail (Function.update x i'.succ b') =
                    Function.update (Fin.tail x) i' b' := by
                  ext k
                  simp [Fin.tail, Function.update_apply, Fin.succ_inj]
                rw [htail, mul_comm]
              rw [hslice]
              exact Submodule.sum_mem _ fun j _ => (W' i').smul_mem _
                ((mem_tensorSpace_iff.mp (h j).2) i' (Fin.tail x))⟩
        map_add' := fun h₁ h₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c h => by ext x; simp [mul_assoc, Finset.mul_sum] }
    let e : tensorSpace W ≃ₗ[K] (Fin (Module.finrank K W₀) → tensorSpace W') :=
      { __ := Φ
        invFun := Ψ
        left_inv := fun g => by
          ext x
          have hmem : (fun a => g.1 (Fin.cons a (Fin.tail x))) ∈ W₀ :=
            sliceSubspace_zero_of_mem_tensorSpace W g.2 (Fin.tail x)
          have hrepr := b.sum_repr ⟨fun a => g.1 (Fin.cons a (Fin.tail x)), hmem⟩
          have heval := congr_arg (fun u : W₀ => u.1 (x 0)) hrepr
          have hπ : π₀ (fun a => g.1 (Fin.cons a (Fin.tail x))) =
              ⟨fun a => g.1 (Fin.cons a (Fin.tail x)), hmem⟩ :=
            Submodule.linearProjOfIsCompl_apply_left hcompl ⟨_, hmem⟩
          change (∑ j, b.coord j (π₀ (fun a => g.1 (Fin.cons a (Fin.tail x)))) *
            (b j).1 (x 0)) = g.1 x
          rw [hπ]
          simpa [Basis.coord_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Fin.cons_self_tail] using heval
        right_inv := fun h => by
          ext j y
          let u : W₀ := ∑ j', (h j').1 y • b j'
          have hsum : (fun a => ∑ j', (h j').1 y * (b j').1 a) = u.1 := by
            ext a; simp [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hπ : π₀ u.1 = u := Submodule.linearProjOfIsCompl_apply_left hcompl u
          change b.coord j (π₀ (fun a => ∑ j', (h j').1 y * (b j').1 a)) = (h j).1 y
          rw [hsum, hπ]
          simp only [u, map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, finrank_tensorSpace W', Fin.prod_univ_succ]
    rfl

omit [DecidableEq A] in
private lemma sum_mul_eq_zero_of_mem_sliceSubspace {k : ℕ} {i : Fin k}
    {U : Submodule K (A → K)} {f g : (Fin k → A) → K}
    (hf : f ∈ sliceSubspace i U) (hg : g ∈ sliceSubspace i (perp U)) :
    ∑ x : Fin k → A, f x * g x = 0 := by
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
            refine Fin.succAboveCases i ?_ ?_ j <;> simp [ins]
          right_inv := fun ⟨a, y⟩ => by
            refine Prod.ext ?_ (funext fun j => ?_) <;> simp [ins] }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hupd : ∀ a : A, e.symm (a, y) = Function.update (ins a₀ y) i a := by
        intro a
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [e, ins]
        · intro j'
          simp [e, ins, Function.update_of_ne (Fin.succAbove_ne i j')]
      simp_rw [hupd]
      exact (hg (ins a₀ y)) _ (hf (ins a₀ y))

omit [Fintype A] [DecidableEq A] in
private lemma smul_tail_mem_fixedAnchorSpace {m : ℕ}
    (U : Fin (m + 1) → Submodule K (A → K))
    {u : (Fin m → A) → K} (hu : u ∈ fixedAnchorSpace (Fin.tail U)) (v : A → K) :
    (fun x : Fin (m + 1) → A => u (Fin.tail x) * v (x 0)) ∈ fixedAnchorSpace U := by
  induction hu using Submodule.iSup_induction' with
  | mem i g hg =>
    refine Submodule.mem_iSup_of_mem i.succ ?_
    intro x
    have hslice : (fun b' : A => g (Fin.tail (Function.update x i.succ b')) *
        v (Function.update x i.succ b' 0)) =
        v (x 0) • (fun b' => g (Function.update (Fin.tail x) i b')) := by
      ext b'
      have htail : Fin.tail (Function.update x i.succ b') =
          Function.update (Fin.tail x) i b' := by
        ext k; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
      rw [htail, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      simp [mul_comm]
    rw [hslice]
    exact (U i.succ).smul_mem _ (hg (Fin.tail x))
  | zero =>
    have h0 : (fun x : Fin (m + 1) → A => (0 : (Fin m → A) → K) (Fin.tail x) * v (x 0)) = 0 := by
      ext x; simp
    rw [h0]
    exact (fixedAnchorSpace U).zero_mem
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : (fun x : Fin (m + 1) → A => (g₁ + g₂) (Fin.tail x) * v (x 0)) =
        (fun x => g₁ (Fin.tail x) * v (x 0)) +
        (fun x => g₂ (Fin.tail x) * v (x 0)) := by
      ext x; simp [add_mul]
    rw [hadd]
    exact (fixedAnchorSpace U).add_mem ih₁ ih₂

omit [DecidableEq A] in
private lemma fixedAnchorSpace_sup_tensorSpace_eq_top :
    ∀ {m : ℕ} (U V : Fin m → Submodule K (A → K)),
      (∀ i, IsCompl (U i) (V i)) →
      fixedAnchorSpace U ⊔ tensorSpace V = ⊤
  | 0, U, V, _ => by
    have hV : tensorSpace V = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [mem_tensorSpace_iff]
      intro i
      exact Fin.elim0 i
    simp [hV]
  | m + 1, U, V, hcompl => by
    rw [eq_top_iff]
    intro f _
    let πU := Submodule.linearProjOfIsCompl (U 0) (V 0) (hcompl 0)
    let πV := Submodule.linearProjOfIsCompl (V 0) (U 0) (hcompl 0).symm
    let fU : (Fin (m + 1) → A) → K := fun x => (πU (fun a => f (Fin.cons a (Fin.tail x)))).1 (x 0)
    let fV : (Fin (m + 1) → A) → K := fun x => (πV (fun a => f (Fin.cons a (Fin.tail x)))).1 (x 0)
    have hf_split : f = fU + fV := by
      ext x
      have hsum := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self
        (hcompl 0) (fun a => f (Fin.cons a (Fin.tail x)))
      have heval := congr_fun hsum (x 0)
      simpa [fU, fV, πU, πV, Fin.cons_self_tail] using heval.symm
    have hfU_mem : fU ∈ fixedAnchorSpace U := by
      refine Submodule.mem_iSup_of_mem 0 ?_
      intro x
      have hslice : (fun a : A => fU (Function.update x 0 a)) =
          (πU (fun a => f (Fin.cons a (Fin.tail x)))).1 := by
        ext a
        have htail : Fin.tail (Function.update x 0 a) = Fin.tail x := by
          ext j; simp [Fin.tail, Function.update_of_ne (Fin.succ_ne_zero j)]
        simp [fU, htail]
      rw [hslice]
      exact (πU _).2
    let b := Module.finBasis K (V 0)
    let c (j : Fin (Module.finrank K (V 0))) : (Fin m → A) → K :=
      fun y => b.equivFun (πV (fun a => f (Fin.cons a y))) j
    have hfV_eq : fV = fun x => ∑ j, c j (Fin.tail x) * (b j).1 (x 0) := by
      ext x
      have hrepr := b.sum_equivFun (πV (fun a => f (Fin.cons a (Fin.tail x))))
      have heval := congr_arg (fun u : V 0 => u.1 (x 0)) hrepr
      simpa [fV, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval.symm
    have hIH := fixedAnchorSpace_sup_tensorSpace_eq_top (Fin.tail U) (Fin.tail V)
      fun i => hcompl i.succ
    have hc_split : ∀ j, ∃ cA ∈ fixedAnchorSpace (Fin.tail U),
        ∃ cT ∈ tensorSpace (Fin.tail V), c j = cA + cT := by
      intro j
      have hmem : c j ∈ fixedAnchorSpace (Fin.tail U) ⊔ tensorSpace (Fin.tail V) := by
        rw [hIH]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨cA, hcA, cT, hcT, heq⟩
      exact ⟨cA, hcA, cT, hcT, heq.symm⟩
    choose cA hcA cT hcT hc_eq using hc_split
    let gA : (Fin (m + 1) → A) → K := fun x => ∑ j, cA j (Fin.tail x) * (b j).1 (x 0)
    let gT : (Fin (m + 1) → A) → K := fun x => ∑ j, cT j (Fin.tail x) * (b j).1 (x 0)
    have hfV_split : fV = gA + gT := by
      ext x
      simp [hfV_eq, gA, gT, hc_eq, add_mul, Finset.sum_add_distrib]
    have hgA_mem : gA ∈ fixedAnchorSpace U := by
      have hgA_sum : gA = ∑ j, (fun x : Fin (m + 1) → A => cA j (Fin.tail x) * (b j).1 (x 0)) := by
        ext x; simp [gA]
      rw [hgA_sum]
      exact Submodule.sum_mem _ fun j _ =>
        smul_tail_mem_fixedAnchorSpace U (hcA j) (b j).1
    have hgT_mem : gT ∈ tensorSpace V := by
      rw [mem_tensorSpace_iff]
      intro i x
      refine Fin.cases ?_ ?_ i
      · have hslice : (fun a => gT (Function.update x 0 a)) =
            ∑ j, cT j (Fin.tail x) • (b j).1 := by
          ext a
          have htail : Fin.tail (Function.update x 0 a) = Fin.tail x := by
            ext k; simp [Fin.tail, Function.update_of_ne (Fin.succ_ne_zero k)]
          simp [gT, htail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hslice]
        exact Submodule.sum_mem _ fun j _ => (V 0).smul_mem _ (b j).2
      · intro i'
        have hslice : (fun b' => gT (Function.update x i'.succ b')) =
            ∑ j, (b j).1 (x 0) • (fun b' => cT j (Function.update (Fin.tail x) i' b')) := by
          ext b'
          have htail : Fin.tail (Function.update x i'.succ b') =
              Function.update (Fin.tail x) i' b' := by
            ext k; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
          simp only [gT, htail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Function.update_of_ne (Fin.succ_ne_zero i').symm]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hslice]
        exact Submodule.sum_mem _ fun j _ => (V i'.succ).smul_mem _
          ((mem_tensorSpace_iff.mp (hcT j)) i' (Fin.tail x))
    rw [hf_split, hfV_split, ← add_assoc]
    exact Submodule.mem_sup.mpr
      ⟨fU + gA, (fixedAnchorSpace U).add_mem hfU_mem hgA_mem, gT, hgT_mem, rfl⟩

/-- Annihilator characterization of the fixed-anchor decomposition space (§5):
`f ∈ fixedAnchorSpace U` iff `f` pairs to zero against every tensor in `tensorSpace (perp ∘ U)`. -/
theorem mem_fixedAnchorSpace_iff_orthogonal_tensorSpace {m : ℕ}
    (U : Fin m → Submodule K (A → K)) (f : (Fin m → A) → K) :
    f ∈ fixedAnchorSpace U ↔
      ∀ g ∈ tensorSpace (fun i => perp (U i)), ∑ x : Fin m → A, f x * g x = 0 := by
  let W : Fin m → Submodule K (A → K) := fun i => perp (U i)
  have hle : fixedAnchorSpace U ≤ perp (tensorSpace W) := by
    intro h hh g hg
    induction hh using Submodule.iSup_induction' with
    | mem i u hu =>
      have hgi : g ∈ sliceSubspace i (perp (U i)) := by
        simpa [W] using (mem_tensorSpace_iff.mp hg) i
      rw [pairing_comm]
      exact sum_mul_eq_zero_of_mem_sliceSubspace hu hgi
    | zero => simp [pairing]
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      simp only [pairing] at ih₁ ih₂ ⊢
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
  have hcompl_ex : ∀ i, ∃ V : Submodule K (A → K), IsCompl (U i) V :=
    fun i => Submodule.exists_isCompl (U i)
  choose V hV using hcompl_ex
  have hsup : fixedAnchorSpace U ⊔ tensorSpace V = ⊤ :=
    fixedAnchorSpace_sup_tensorSpace_eq_top U V hV
  have hfin_V : ∀ i, Module.finrank K (V i) = Module.finrank K (W i) := by
    intro i
    have hUV := Submodule.finrank_add_eq_of_isCompl (hV i)
    rw [Module.finrank_pi_fintype] at hUV
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self,
      mul_one] at hUV
    rw [finrank_perp]
    omega
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (fixedAnchorSpace U) (tensorSpace V)
  rw [hsup, finrank_top, Module.finrank_pi_fintype] at hdim_sup
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one] at hdim_sup
  have hfin_perp_tensor : Module.finrank K (perp (tensorSpace W)) =
      (Fintype.card A) ^ m - Module.finrank K (tensorSpace W) := by
    rw [finrank_perp, Fintype.card_fun, Fintype.card_fin]
  have hfin_ten : Module.finrank K (tensorSpace V) = Module.finrank K (tensorSpace W) := by
    rw [finrank_tensorSpace, finrank_tensorSpace]
    exact Finset.prod_congr rfl fun i _ => hfin_V i
  have hle_dim : Module.finrank K (perp (tensorSpace W)) ≤
      Module.finrank K (fixedAnchorSpace U) := by
    rw [hfin_perp_tensor, ← hfin_ten]
    omega
  have heq : fixedAnchorSpace U = perp (tensorSpace W) :=
    Submodule.eq_of_le_of_finrank_le hle hle_dim
  rw [heq]
  simp only [mem_perp_iff, pairing, W]
  constructor <;> intro H g hg <;> simpa [mul_comm] using H g hg

end TensorSpaceAndAnnihilator

section DistinctGridAndLemma3

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

/-- Distinct non-anchor tuples `Ω_a = {(x₁, ..., x_m) : x_i ∈ A \ {a}, x_i pairwise distinct}`
(eq. 8 of `SUB.tex`). -/
def omega (m : ℕ) (a : A) : Finset (Fin m → A) :=
  Finset.univ.filter (fun x => Function.Injective x ∧ ∀ i : Fin m, x i ≠ a)

lemma mem_omega_iff {m : ℕ} {a : A} {x : Fin m → A} :
    x ∈ omega m a ↔ Function.Injective x ∧ ∀ i : Fin m, x i ≠ a := by
  simp [omega]

theorem card_omega :
    ∀ (m : ℕ) (a : A), (omega m a).card = (Fintype.card A - 1).descFactorial m
  | 0, a => by
    have huniv : omega 0 a = Finset.univ := by
      ext x
      simp only [mem_omega_iff, Finset.mem_univ, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [huniv, Finset.card_univ, Fintype.card_unique, Nat.descFactorial_zero]
  | m + 1, a => by
    let rem (y : Fin m → A) : Finset A := Finset.univ \ insert a (Finset.univ.image y)
    have hsplit : omega (m + 1) a =
        (omega m a).biUnion (fun y => (rem y).image (fun b => Fin.snoc y b)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, mem_omega_iff]
      constructor
      · rintro ⟨hinj, hnea⟩
        refine ⟨Fin.init x, ⟨fun i j hij => Fin.castSucc_inj.mp (hinj hij),
          fun i => hnea i.castSucc⟩, x (Fin.last m), ?_, Fin.snoc_init_self x⟩
        simp only [rem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_image, true_and, not_or, not_exists]
        refine ⟨hnea (Fin.last m), fun i hi => ?_⟩
        exact (Fin.castSucc_lt_last i).ne (hinj hi)
      · rintro ⟨y, ⟨hy_inj, hy_nea⟩, b, hb, rfl⟩
        simp only [rem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_image, true_and, not_or, not_exists] at hb
        refine ⟨?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
            intro hij
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact absurd hij.symm (hb.2 j')
          · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact absurd hij (hb.2 i')
          · simp only [Fin.snoc_castSucc] at hij
            rw [hy_inj hij]
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [Fin.snoc_last] using hb.1
          · simpa [Fin.snoc_castSucc] using hy_nea i'
    rw [hsplit, Finset.card_biUnion]
    · have hterm : ∀ y ∈ omega m a,
          ((rem y).image (fun b => Fin.snoc (α := fun _ => A) y b)).card =
            (Fintype.card A - 1 - m) := by
        intro y hy
        rw [mem_omega_iff] at hy
        rw [Finset.card_image_of_injective (rem y) fun b₁ b₂ hb => by
          simpa using congr_fun hb (Fin.last m)]
        have ha_not : a ∉ Finset.univ.image y := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact hy.2
        have hsub : insert a (Finset.univ.image y) ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff hsub, Finset.card_univ, Finset.card_insert_of_notMem ha_not,
          Finset.card_image_of_injective _ hy.1, Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
        card_omega m a, Nat.descFactorial_succ]
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨b₂, _, heq⟩
      apply hne
      have := congr_arg Fin.init heq
      simpa [Fin.init_snoc] using this.symm

private lemma lemma3_grid_aux :
    ∀ {m : ℕ} (a : A) (W : Fin m → Submodule K (A → K)) (h : Fin m → ℕ),
      (∀ i, IsMDS (W i) (h i)) → (∀ i : Fin m, h i ≤ Fintype.card A - (i.1 + 1)) →
      ∃ G ⊆ omega m a, G.card = ∏ i : Fin m, h i ∧
        Function.Injective (fun f : tensorSpace W => fun x : G => f.1 x.1)
  | 0, a, W, h, _, _ => by
    refine ⟨omega 0 a, Finset.Subset.refl _, ?_, ?_⟩
    · rw [card_omega, Nat.descFactorial_zero, Fin.prod_univ_zero]
    · intro f₁ f₂ hfeq
      ext x
      have hx : x ∈ omega 0 a := by
        simp only [mem_omega_iff]
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      exact congr_fun hfeq ⟨x, hx⟩
  | m + 1, a, W, h, hMDS, hle => by
    have hMDS' : ∀ i : Fin m, IsMDS (Fin.init W i) (Fin.init h i) := fun i => hMDS i.castSucc
    have hle' : ∀ i : Fin m, Fin.init h i ≤ Fintype.card A - (i.1 + 1) :=
      fun i => hle i.castSucc
    obtain ⟨G', hG'_sub, hG'_card, hG'_inj⟩ :=
      lemma3_grid_aux a (Fin.init W) (Fin.init h) hMDS' hle'
    let rem (y : Fin m → A) : Finset A := Finset.univ \ insert a (Finset.univ.image y)
    have hrem_card : ∀ y ∈ G', h (Fin.last m) ≤ (rem y).card := by
      intro y hy
      have hy' := mem_omega_iff.mp (hG'_sub hy)
      have ha_not : a ∉ Finset.univ.image y := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hy'.2
      have hcard : (rem y).card = Fintype.card A - (m + 1) := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
          Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ hy'.1,
          Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      exact hle (Fin.last m)
    have hex_ext : ∀ y ∈ G', ∃ S ⊆ rem y, S.card = h (Fin.last m) :=
      fun y hy => Finset.exists_subset_card_eq (hrem_card y hy)
    choose Ext hExt_sub hExt_card using fun y (hy : y ∈ G') => hex_ext y hy
    let Ext0 (y : Fin m → A) : Finset A := if hy : y ∈ G' then Ext y hy else ∅
    have hExt0_sub : ∀ y ∈ G', Ext0 y ⊆ rem y := fun y hy => by simp [Ext0, hy, hExt_sub]
    have hExt0_card : ∀ y ∈ G', (Ext0 y).card = h (Fin.last m) :=
      fun y hy => by simp [Ext0, hy, hExt_card]
    let G : Finset (Fin (m + 1) → A) :=
      G'.biUnion (fun y => (Ext0 y).image (fun b => Fin.snoc y b))
    refine ⟨G, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨y, hyG', hx_im⟩
      rcases Finset.mem_image.mp hx_im with ⟨b, hb, rfl⟩
      have hb_rem := hExt0_sub y hyG' hb
      have hy_om := mem_omega_iff.mp (hG'_sub hyG')
      simp only [rem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_image, true_and, not_or, not_exists] at hb_rem
      rw [mem_omega_iff]
      refine ⟨?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
          intro hij
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hb_rem.2 j')
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact absurd hij (hb_rem.2 i')
        · simp only [Fin.snoc_castSucc] at hij
          rw [hy_om.1 hij]
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hb_rem.1
        · simpa [Fin.snoc_castSucc] using hy_om.2 i'
    · rw [Finset.card_biUnion]
      · have hterm : ∀ y ∈ G',
            ((Ext0 y).image (fun b => Fin.snoc (α := fun _ => A) y b)).card = h (Fin.last m) := by
          intro y hy
          rw [Finset.card_image_of_injective (Ext0 y) fun b₁ b₂ hb => by
            simpa using congr_fun hb (Fin.last m)]
          exact hExt0_card y hy
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hG'_card,
          Fin.prod_univ_castSucc]
        rfl
      · intro y₁ _ y₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨b₂, _, heq⟩
        apply hne
        have := congr_arg Fin.init heq
        simpa [Fin.init_snoc] using this.symm
    · intro f₁ f₂ hfeq
      let f : tensorSpace W := f₁ - f₂
      have hfG : ∀ x ∈ G, f.1 x = 0 := by
        intro x hx
        have h12 := congr_fun hfeq ⟨x, hx⟩
        simp [f, h12]
      have hf_zero : f = 0 := by
        let Wl := W (Fin.last m)
        let bL := Module.finBasis K Wl
        obtain ⟨Vl, hcomplL⟩ := Submodule.exists_isCompl Wl
        let πL := Submodule.linearProjOfIsCompl Wl Vl hcomplL
        let coord (j : Fin (Module.finrank K Wl)) : (A → K) →ₗ[K] K :=
          ((LinearMap.proj j).comp bL.equivFun.toLinearMap).comp πL
        let fj (j : Fin (Module.finrank K Wl)) : tensorSpace (Fin.init W) :=
          ⟨fun y => coord j (fun b => f.1 (Fin.snoc y b)), by
            rw [mem_tensorSpace_iff]
            intro i y
            have hlin : (fun c => coord j (fun b => f.1 (Fin.snoc (Function.update y i c) b))) =
                ∑ b : A, coord j (Pi.single (M := fun _ => K) b 1) •
                  (fun c => f.1 (Function.update (Fin.snoc y b) i.castSucc c)) := by
              ext c
              rw [linearMap_apply_eq_sum (coord j)]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hupd : Function.update (Fin.snoc y b) i.castSucc c =
                  Fin.snoc (α := fun _ => A) (Function.update y i c) b := by
                ext k
                refine Fin.lastCases ?_ (fun k' => ?_) k
                · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm]
                · simp [Function.update_apply, Fin.castSucc_inj]
              rw [hupd, mul_comm]
            rw [hlin]
            exact Submodule.sum_mem _ fun b _ => (Fin.init W i).smul_mem _
              ((mem_tensorSpace_iff.mp f.2) i.castSucc (Fin.snoc y b))⟩
        have hfj_zero : ∀ j, fj j = 0 := by
          intro j
          apply hG'_inj
          ext ⟨y, hyG'⟩
          have hmem_slice : (fun b => f.1 (Fin.snoc y b)) ∈ Wl :=
            sliceSubspace_last_of_mem_tensorSpace W f.2 y
          have hvanish : ∀ b ∈ Ext0 y, (fun b => f.1 (Fin.snoc y b)) b = 0 := by
            intro b hb
            apply hfG
            exact Finset.mem_biUnion.mpr ⟨y, hyG', Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
          have hMDS_l := (hMDS (Fin.last m)).2 (Ext0 y) (hExt0_card y hyG')
          have heq0 : (⟨fun b => f.1 (Fin.snoc y b), hmem_slice⟩ : Wl) = 0 := by
            apply hMDS_l.1
            ext ⟨b, hb⟩
            exact hvanish b hb
          have heq0_fun : (fun b => f.1 (Fin.snoc y b)) = 0 := congr_arg Subtype.val heq0
          change coord j (fun b => f.1 (Fin.snoc y b)) = 0
          rw [heq0_fun, map_zero]
        ext x
        have hmem_slice : (fun b => f.1 (Fin.snoc (Fin.init x) b)) ∈ Wl :=
          sliceSubspace_last_of_mem_tensorSpace W f.2 (Fin.init x)
        have hrepr := bL.sum_equivFun ⟨fun b => f.1 (Fin.snoc (Fin.init x) b), hmem_slice⟩
        have hπ : πL (fun b => f.1 (Fin.snoc (Fin.init x) b)) = ⟨_, hmem_slice⟩ :=
          Submodule.linearProjOfIsCompl_apply_left hcomplL ⟨_, hmem_slice⟩
        have hcoord0 : ∀ j,
            bL.equivFun ⟨fun b => f.1 (Fin.snoc (Fin.init x) b), hmem_slice⟩ j = 0 := by
          intro j
          have hj := congr_fun (congr_arg Subtype.val (hfj_zero j)) (Fin.init x)
          simpa [fj, coord, hπ] using hj
        have hsum0 : (⟨fun b => f.1 (Fin.snoc (Fin.init x) b), hmem_slice⟩ : Wl) = 0 := by
          rw [← hrepr]
          simp [hcoord0]
        have heval := congr_arg (fun u : Wl => u.1 (x (Fin.last m))) hsum0
        simpa [Fin.snoc_init_self] using heval
      exact sub_eq_zero.mp hf_zero

/-- **Lemma 3** (`SUB.tex` line 97):
Let `W_i ⊆ K^A` be MDS spaces of dimensions `1 ≤ h_i ≤ D - i` (for `1`-indexed `i = 1, ..., m`,
i.e. `h i ≤ D - (i + 1)` for `i : Fin m`). Then:
1. Restriction from `tensorSpace W` to `K^{Ω_a}` is injective.
2. There is a recursively selected grid `G_a ⊆ Ω_a` of size `∏ i, h_i` such that restriction
   from `tensorSpace W` to `K^{G_a}` is an isomorphism. -/
theorem lemma3_distinct_grid {m : ℕ} (a : A)
    (W : Fin m → Submodule K (A → K)) (h : Fin m → ℕ)
    (hMDS : ∀ i, IsMDS (W i) (h i)) (_hpos : ∀ i, 1 ≤ h i)
    (hle : ∀ i : Fin m, h i ≤ Fintype.card A - (i.1 + 1)) :
    Function.Injective (fun f : tensorSpace W => fun x : omega m a => f.1 x.1) ∧
    ∃ G ⊆ omega m a, G.card = ∏ i : Fin m, h i ∧
      Function.Bijective (fun f : tensorSpace W => fun x : G => f.1 x.1) := by
  obtain ⟨G, hG_sub, hG_card, hG_inj⟩ := lemma3_grid_aux a W h hMDS hle
  have hOm_inj : Function.Injective (fun f : tensorSpace W => fun x : omega m a => f.1 x.1) := by
    intro f₁ f₂ hfeq
    apply hG_inj
    ext ⟨x, hx⟩
    exact congr_fun hfeq ⟨x, hG_sub hx⟩
  let φ : tensorSpace W →ₗ[K] (G → K) :=
    { toFun := fun f x => f.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdim : Module.finrank K (tensorSpace W) = Module.finrank K (G → K) := by
    rw [finrank_tensorSpace, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hG_card, smul_eq_mul,
      Module.finrank_self, mul_one]
    exact Finset.prod_congr rfl fun i _ => (hMDS i).1
  have hG_bij : Function.Bijective φ :=
    ⟨hG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hG_inj⟩
  exact ⟨hOm_inj, G, hG_sub, hG_card, hG_bij⟩

end DistinctGridAndLemma3

end Sunflower
