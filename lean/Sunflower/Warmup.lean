import Sunflower.Defs

/-!
# Warmup Examples, Sanity Checks, and Propositions 7 & 20

Formalizes:
- **Proposition 7** (`SUB.tex` line 193): For `k = 3`, `D ≥ 3`, and any field `K` with `char K ≠ 2`,
  `Q(x, y, z) = (δ(x, y) + δ(x, z) + δ(y, z) - 1) / 2` is a normalized detector in the
  polynomial profile `(1, 1, 1)` with constant rainbow value `-1 / 2`.
- **Proposition 20** (`SUB.tex` line 617, structural & polynomial certificate part):
  Over `GF(4)`, the 37-term polynomial `P` from eqs. (68)-(72) is a normalized detector
  with all rainbow values nonzero, agrees with `(a₀ + a₁) / (a₀ + a₂)` and the original
  difference-product detector (eq. 15) on all 24 rainbow tuples, and belongs to the
  all-direction polynomial profile `(1, 1, 1, 3)` (total dimension 6).
- Concrete MDS and affine dimension sanity checks matching `verify_new_structure.py`.
-/

open scoped BigOperators Finset
open Module

namespace Sunflower

section Proposition7

/-- **Proposition 7** (`SUB.tex` line 193):
For `k = 3`, `D ≥ 3`, and any field `K` of characteristic `≠ 2`,
`Q(x, y, z) = (δ(x, y) + δ(x, z) + δ(y, z) - 1) / 2` is a normalized detector in the
all-direction polynomial space of profile `(1, 1, 1)`, and takes constant value `-1 / 2` on
rainbow tuples. -/
theorem proposition7_three_petal_counterexample
    {K A : Type*} [Field K] [DecidableEq A] (h2 : (2 : K) ≠ 0)
    (embed : A ↪ K) :
    let Q : (Fin 3 → A) → K := fun x =>
      ((if x 0 = x 1 then 1 else 0) + (if x 0 = x 2 then 1 else 0) +
       (if x 1 = x 2 then 1 else 0) - 1) / 2
    IsNormalizedDetector Q ∧
      Q ∈ allDirSpace (fun _ : Fin 3 => polyEvalSpace embed 1) ∧
      (∀ x, IsRainbow x → Q x = -(1 / 2 : K)) := by
  intro Q
  have hconst_mem : ∀ c : K, (fun _ : A => c) ∈ polyEvalSpace embed 1 := by
    intro c
    have h1 : (fun _ : A => (1 : K)) ∈ polyEvalSpace embed 1 := by
      refine Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext a
      simp
    simpa [Pi.smul_def, smul_eq_mul, mul_one] using (polyEvalSpace embed 1).smul_mem c h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have h01 : x 0 = x 1 := hx 0 1
    have h02 : x 0 = x 2 := hx 0 2
    have h12 : x 1 = x 2 := hx 1 2
    simp only [Q, h01, h02, h12, ↓reduceIte]
    field_simp [h2]
    ring
  · intro x hx
    rcases hx with ⟨hnot_mono, hnot_inj⟩
    have hex : ∃ i j : Fin 3, i ≠ j ∧ x i = x j := by
      by_contra h
      push_neg at h
      exact hnot_inj fun i j hij => by_contra fun hne => h i j hne hij
    have hneq : ∃ i j : Fin 3, x i ≠ x j := by
      by_contra h
      push_neg at h
      exact hnot_mono h
    simp only [Q]
    split_ifs
    · exfalso; exact hnot_mono fun i j => by fin_cases i <;> fin_cases j <;> simp_all
    · exfalso; simp_all
    · exfalso; simp_all
    · field_simp [h2]
    · exfalso; simp_all
    · field_simp [h2]
    · field_simp [h2]
    · exfalso; exact hnot_inj fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  · let f0 : (Fin 3 → A) → K := fun x => ((if x 1 = x 2 then (1 : K) else 0) - 1) / 2
    let f1 : (Fin 3 → A) → K := fun x => (if x 0 = x 2 then (1 : K) else 0) / 2
    let f2 : (Fin 3 → A) → K := fun x => (if x 0 = x 1 then (1 : K) else 0) / 2
    have hf0 : f0 ∈ sliceSubspace 0 (polyEvalSpace embed 1) := by
      intro x
      have hupd : (fun a => f0 (Function.update x 0 a)) =
          (fun _ : A => ((if x 1 = x 2 then (1 : K) else 0) - 1) / 2) := by
        ext a; simp [f0]
      rw [hupd]
      exact hconst_mem _
    have hf1 : f1 ∈ sliceSubspace 1 (polyEvalSpace embed 1) := by
      intro x
      have hupd : (fun a => f1 (Function.update x 1 a)) =
          (fun _ : A => (if x 0 = x 2 then (1 : K) else 0) / 2) := by
        ext a; simp [f1]
      rw [hupd]
      exact hconst_mem _
    have hf2 : f2 ∈ sliceSubspace 2 (polyEvalSpace embed 1) := by
      intro x
      have hupd : (fun a => f2 (Function.update x 2 a)) =
          (fun _ : A => (if x 0 = x 1 then (1 : K) else 0) / 2) := by
        ext a; simp [f2]
      rw [hupd]
      exact hconst_mem _
    have hQeq : Q = f0 + f1 + f2 := by
      ext x
      simp only [Q, f0, f1, f2, Pi.add_apply]
      ring
    rw [hQeq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_iSup_of_mem 0 hf0)
        (Submodule.mem_iSup_of_mem 1 hf1))
      (Submodule.mem_iSup_of_mem 2 hf2)
  · intro x hx
    have h01 : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
    have h02 : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
    have h12 : x 1 ≠ x 2 := fun h => absurd (hx h) (by decide)
    simp only [Q, h01, h02, h12, ↓reduceIte]
    field_simp [h2]

end Proposition7

section GF4Field

/-- Concrete 4-element field `GF(4) ≅ 𝔽₂[z]/(z² + z + 1)`. -/
inductive GF4 : Type
  | zero | one | alpha | beta
  deriving DecidableEq, Repr

namespace GF4

instance : Fintype GF4 :=
  ⟨{.zero, .one, .alpha, .beta}, fun x => by cases x <;> simp⟩

lemma card_eq_four : Fintype.card GF4 = 4 := by
  decide

def add : GF4 → GF4 → GF4
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .one, .alpha => .beta
  | .one, .beta => .alpha
  | .alpha, .one => .beta
  | .alpha, .alpha => .zero
  | .alpha, .beta => .one
  | .beta, .one => .alpha
  | .beta, .alpha => .one
  | .beta, .beta => .zero

def mul : GF4 → GF4 → GF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .alpha, .alpha => .beta
  | .beta, .beta => .alpha
  | .alpha, .beta => .one
  | .beta, .alpha => .one

def inv : GF4 → GF4
  | .zero => .zero
  | .one => .one
  | .alpha => .beta
  | .beta => .alpha

def pow : GF4 → ℕ → GF4
  | _, 0 => .one
  | x, n + 1 => mul x (pow x n)

instance : Zero GF4 := ⟨.zero⟩
instance : One GF4 := ⟨.one⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

def natCast : ℕ → GF4
  | 0 => .zero
  | n + 1 => add (natCast n) .one

def intCast : ℤ → GF4
  | Int.ofNat n => natCast n
  | Int.negSucc n => natCast (n + 1)

instance : NatCast GF4 := ⟨natCast⟩
instance : IntCast GF4 := ⟨intCast⟩

private lemma gf4_mul_comm : ∀ a b : GF4, mul a b = mul b a := by decide

instance instCommRing : CommRing GF4 where
  add := add
  add_assoc := by decide
  zero := .zero
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  neg := id
  sub := add
  sub_eq_add_neg := by decide
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  mul := mul
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one := .one
  one_mul := by decide
  mul_one := by decide
  npow n x := pow x n
  npow_zero _ := rfl
  npow_succ n x := by
    change GF4.mul x (pow x n) = GF4.mul (pow x n) x
    exact gf4_mul_comm _ _
  natCast := natCast
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast := intCast
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  mul_comm := by decide

instance instField : Field GF4 where
  __ := instCommRing
  inv := inv
  div a b := mul a (inv b)
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec
  exists_pair_ne := ⟨.zero, .one, by decide⟩
  mul_inv_cancel := by
    intro a ha
    cases a
    · exact absurd rfl ha
    · rfl
    · rfl
    · rfl
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

end GF4

end GF4Field

section Proposition20

/-- The 36 nonconstant exponent tuples `S = S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ O` from eqs. (69)-(72)
of `SUB.tex`. -/
def gf4SupportTuples : List (ℕ × ℕ × ℕ × ℕ) :=
  -- S₁ = Perm(0,0,0,3)
  [ (0,0,0,3), (0,0,3,0), (0,3,0,0), (3,0,0,0)
  -- S₂ = Perm(0,1,1,1)
  , (0,1,1,1), (1,0,1,1), (1,1,0,1), (1,1,1,0)
  -- S₃ = Perm(0,0,3,3)
  , (0,0,3,3), (0,3,0,3), (0,3,3,0), (3,0,0,3), (3,0,3,0), (3,3,0,0)
  -- S₄ = Perm(1,1,2,2)
  , (1,1,2,2), (1,2,1,2), (1,2,2,1), (2,1,1,2), (2,1,2,1), (2,2,1,1)
  -- S₅ = Perm(0,2,2,2)
  , (0,2,2,2), (2,0,2,2), (2,2,0,2), (2,2,2,0)
  -- O = 12 odd permutations of (0,1,2,3)
  , (0,1,3,2), (0,2,1,3), (0,3,2,1), (1,0,2,3)
  , (1,2,3,0), (1,3,0,2), (2,0,3,1), (2,1,0,3)
  , (2,3,1,0), (3,0,1,2), (3,1,2,0), (3,2,0,1) ]

/-- Fast computable evaluation of the 37-term polynomial `P(a₀, a₁, a₂, a₃)`. -/
def gf4PolyEval (a₀ a₁ a₂ a₃ : GF4) : GF4 :=
  GF4.add GF4.one (gf4SupportTuples.foldl (fun acc e =>
    GF4.add acc (GF4.mul (GF4.mul (GF4.pow a₀ e.1) (GF4.pow a₁ e.2.1))
      (GF4.mul (GF4.pow a₂ e.2.2.1) (GF4.pow a₃ e.2.2.2)))) GF4.zero)

/-- The 37-term polynomial `P(x) = 1 + ∑_{e ∈ S} x^e` over `GF(4)` (eq. 68). -/
def gf4Poly (x : Fin 4 → GF4) : GF4 :=
  1 + (gf4SupportTuples.map fun e =>
    (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 * (x 3) ^ e.2.2.2).sum

private lemma gf4Poly_eq_eval (x : Fin 4 → GF4) :
    gf4Poly x = gf4PolyEval (x 0) (x 1) (x 2) (x 3) := by
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (init : GF4),
      l.foldl (fun acc e => GF4.add acc (GF4.mul (GF4.mul (GF4.pow (x 0) e.1)
        (GF4.pow (x 1) e.2.1)) (GF4.mul (GF4.pow (x 2) e.2.2.1)
        (GF4.pow (x 3) e.2.2.2)))) init =
      init + (l.map fun e =>
        (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 * (x 3) ^ e.2.2.2).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons e t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hp : ∀ (y : GF4) (k : ℕ), GF4.pow y k = y ^ k := fun _ _ => rfl
      have hm : ∀ a b : GF4, GF4.mul a b = a * b := fun _ _ => rfl
      have ha : ∀ a b : GF4, GF4.add a b = a + b := fun _ _ => rfl
      simp only [hp, hm, ha]
      ring
  have h1 : (1 : GF4) = GF4.one := rfl
  have h0 : (0 : GF4) = GF4.zero := rfl
  have ha : ∀ a b : GF4, a + b = GF4.add a b := fun _ _ => rfl
  simp only [gf4Poly, gf4PolyEval, hfold]
  rw [← h0, zero_add, ← ha, ← h1]

private lemma gf4SupportTuples_length : gf4SupportTuples.length = 36 := by rfl

private lemma gf4SupportTuples_nodup : gf4SupportTuples.Nodup := by decide

private lemma gf4SupportTuples_all_in_profile :
    ∀ e ∈ gf4SupportTuples,
      e.1 < 1 ∨ e.2.1 < 1 ∨ e.2.2.1 < 1 ∨ e.2.2.2 < 3 := by
  have h : gf4SupportTuples.all (fun e =>
      (e.1 < 1) || (e.2.1 < 1) || (e.2.2.1 < 1) || (e.2.2.2 < 3)) = true := rfl
  intro e he
  have hb := List.all_eq_true.mp h e he
  simpa [Bool.or_eq_true, or_assoc] using hb

private def gf4Pow3 : GF4 → ℕ → GF4
  | _, 0 => .one
  | x, 1 => x
  | x, 2 => GF4.mul x x
  | x, _ => GF4.mul x (GF4.mul x x)

private lemma gf4Pow3_eq (x : GF4) : ∀ n ≤ 3, gf4Pow3 x n = GF4.pow x n := by
  intro n hn
  interval_cases n <;> cases x <;> rfl

private lemma gf4SupportTuples_le_three :
    ∀ e ∈ gf4SupportTuples,
      e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2 ≤ 3 := by
  have h : gf4SupportTuples.all (fun e =>
      (e.1 ≤ 3) && (e.2.1 ≤ 3) && (e.2.2.1 ≤ 3) && (e.2.2.2 ≤ 3)) = true := rfl
  intro e he
  have hb := List.all_eq_true.mp h e he
  simpa [Bool.and_eq_true, and_assoc] using hb

private def gf4CheckPair (a₀ a₁ : GF4) : Bool :=
  let gs : List GF4 := [.zero, .one, .alpha, .beta]
  gs.all (fun a₂ => gs.all (fun a₃ =>
    let v := GF4.add GF4.one (gf4SupportTuples.foldl (fun acc e =>
      GF4.add acc (GF4.mul (GF4.mul (gf4Pow3 a₀ e.1) (gf4Pow3 a₁ e.2.1))
        (GF4.mul (gf4Pow3 a₂ e.2.2.1) (gf4Pow3 a₃ e.2.2.2)))) GF4.zero)
    let mono := a₀ == a₁ && a₀ == a₂ && a₀ == a₃
    let rain := a₀ != a₁ && a₀ != a₂ && a₀ != a₃ && a₁ != a₂ && a₁ != a₃ && a₂ != a₃
    if mono then v == .one else if rain then
      (v == GF4.mul (GF4.add a₀ a₁) (GF4.inv (GF4.add a₀ a₂))) &&
      (v == GF4.mul (GF4.mul (GF4.mul (GF4.add a₂ a₁) (GF4.add a₃ a₁)) (GF4.add a₃ a₂))
        (GF4.inv (GF4.mul (GF4.mul (GF4.add a₀ a₁) (GF4.add a₀ a₁)) (GF4.add a₀ a₂)))) &&
      (v != .zero)
    else v == .zero))

private lemma gf4CheckPair_true (a₀ a₁ : GF4) : gf4CheckPair a₀ a₁ = true := by
  cases a₀ <;> cases a₁ <;> rfl

private lemma gf4PolyEval_check_pt (a₀ a₁ a₂ a₃ : GF4) :
    (let v := gf4PolyEval a₀ a₁ a₂ a₃
     let mono := a₀ == a₁ && a₀ == a₂ && a₀ == a₃
     let rain := a₀ != a₁ && a₀ != a₂ && a₀ != a₃ && a₁ != a₂ && a₁ != a₃ && a₂ != a₃
     if mono = true then v == .one else if rain = true then
       (v == GF4.mul (GF4.add a₀ a₁) (GF4.inv (GF4.add a₀ a₂))) &&
       (v == GF4.mul (GF4.mul (GF4.mul (GF4.add a₂ a₁) (GF4.add a₃ a₁)) (GF4.add a₃ a₂))
         (GF4.inv (GF4.mul (GF4.mul (GF4.add a₀ a₁) (GF4.add a₀ a₁)) (GF4.add a₀ a₂)))) &&
       (v != .zero)
     else v == .zero) = true := by
  have hmem : ∀ x : GF4, x ∈ ([.zero, .one, .alpha, .beta] : List GF4) := by
    intro x; cases x <;> simp
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (gf4CheckPair_true a₀ a₁) a₂ (hmem a₂)) a₃ (hmem a₃)
  have hfold_eq : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (init : GF4),
      (∀ e ∈ l, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2 ≤ 3) →
      l.foldl (fun acc e =>
        GF4.add acc (GF4.mul (GF4.mul (gf4Pow3 a₀ e.1) (gf4Pow3 a₁ e.2.1))
          (GF4.mul (gf4Pow3 a₂ e.2.2.1) (gf4Pow3 a₃ e.2.2.2)))) init =
      l.foldl (fun acc e =>
        GF4.add acc (GF4.mul (GF4.mul (GF4.pow a₀ e.1) (GF4.pow a₁ e.2.1))
          (GF4.mul (GF4.pow a₂ e.2.2.1) (GF4.pow a₃ e.2.2.2)))) init := by
    intro l init hl
    induction l generalizing init with
    | nil => rfl
    | cons e t ih =>
      have he := hl e (by simp)
      simp only [List.foldl_cons]
      rw [gf4Pow3_eq a₀ e.1 he.1, gf4Pow3_eq a₁ e.2.1 he.2.1,
        gf4Pow3_eq a₂ e.2.2.1 he.2.2.1, gf4Pow3_eq a₃ e.2.2.2 he.2.2.2]
      exact ih _ fun e' he' => hl e' (by simp [he'])
  have hv : GF4.add GF4.one (gf4SupportTuples.foldl (fun acc e =>
      GF4.add acc (GF4.mul (GF4.mul (gf4Pow3 a₀ e.1) (gf4Pow3 a₁ e.2.1))
        (GF4.mul (gf4Pow3 a₂ e.2.2.1) (gf4Pow3 a₃ e.2.2.2)))) GF4.zero) =
      gf4PolyEval a₀ a₁ a₂ a₃ := by
    simp only [gf4PolyEval]
    rw [hfold_eq gf4SupportTuples GF4.zero gf4SupportTuples_le_three]
  simpa [hv] using hp

private lemma gf4Poly_on_four (a₀ a₁ a₂ a₃ : GF4) :
    ((a₀ = a₁ ∧ a₀ = a₂ ∧ a₀ = a₃) → gf4PolyEval a₀ a₁ a₂ a₃ = 1) ∧
    (¬ (a₀ = a₁ ∧ a₀ = a₂ ∧ a₀ = a₃) ∧
      (a₀ = a₁ ∨ a₀ = a₂ ∨ a₀ = a₃ ∨ a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃) →
      gf4PolyEval a₀ a₁ a₂ a₃ = 0) ∧
    ((a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) →
      gf4PolyEval a₀ a₁ a₂ a₃ = (a₀ + a₁) / (a₀ + a₂) ∧
      gf4PolyEval a₀ a₁ a₂ a₃ = (-1 : GF4) ^ 2 * ((a₂ - a₁) * (a₃ - a₁) * (a₃ - a₂)) /
        ((a₀ - a₁) ^ 2 * (a₀ - a₂)) ∧
      gf4PolyEval a₀ a₁ a₂ a₃ ≠ 0) := by
  have h := gf4PolyEval_check_pt a₀ a₁ a₂ a₃
  have hneg1 : (-1 : GF4) ^ 2 = 1 := rfl
  have hsub : ∀ x y : GF4, x - y = GF4.add x y := fun _ _ => rfl
  have hadd : ∀ x y : GF4, x + y = GF4.add x y := fun _ _ => rfl
  have hmul : ∀ x y : GF4, x * y = GF4.mul x y := fun _ _ => rfl
  have hdiv : ∀ x y : GF4, x / y = GF4.mul x (GF4.inv y) := fun _ _ => rfl
  have hsq : ∀ x : GF4, x ^ 2 = GF4.mul x x := fun x => by cases x <;> rfl
  have hm1 : ∀ x : GF4, GF4.mul 1 x = x := fun x => by cases x <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hbm : (a₀ == a₁ && a₀ == a₂ && a₀ == a₃) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩
    simpa [hbm] using h
  · rintro ⟨hnm, hmix⟩
    have hbm : (a₀ == a₁ && a₀ == a₂ && a₀ == a₃) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      tauto
    have hbr : (a₀ != a₁ && a₀ != a₂ && a₀ != a₃ && a₁ != a₂ && a₁ != a₃ && a₂ != a₃) = false := by
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
      tauto
    simpa [hbm, hbr] using h
  · intro hr
    have hbm : (a₀ == a₁ && a₀ == a₂ && a₀ == a₃) = false := by
      simp [hr.1]
    have hbr : (a₀ != a₁ && a₀ != a₂ && a₀ != a₃ && a₁ != a₂ && a₁ != a₃ && a₂ != a₃) = true := by
      simp [hr]
    simp only [hbm, hbr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, h3⟩
    · simpa [hadd, hdiv] using h1
    · simpa [hneg1, hm1, hsub, hmul, hdiv, hsq] using h2

private lemma monomial_mem_allDirSpace_of_exists_lt
    {K A : Type*} [Field K] (embed : A ↪ K) {k : ℕ} (d e : Fin k → ℕ)
    (hlt : ∃ i : Fin k, e i < d i) :
    (fun x : Fin k → A => ∏ j : Fin k, (embed (x j)) ^ (e j)) ∈
      allDirSpace (fun j : Fin k => polyEvalSpace embed (d j)) := by
  classical
  rcases hlt with ⟨i, hi⟩
  refine Submodule.mem_iSup_of_mem i ?_
  intro x
  have hsplit : (fun a : A => ∏ j : Fin k, (embed (Function.update x i a j)) ^ (e j)) =
      (∏ j ∈ Finset.univ.erase i, (embed (x j)) ^ (e j)) •
        (fun a : A => (embed a) ^ (e i)) := by
    ext a
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => (embed (Function.update x i a j)) ^ (e j)) (Finset.mem_univ i)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit]
  refine (polyEvalSpace embed (d i)).smul_mem _ ?_
  exact Submodule.subset_span ⟨⟨e i, hi⟩, rfl⟩

/-- **Proposition 20** (`SUB.tex` line 617, structural & polynomial certificate):
Over `GF(4)`, the 37-term polynomial `gf4Poly` is a normalized detector with all rainbow
values nonzero, agrees with `(a₀ + a₁)/(a₀ + a₂)` and the original difference-product
detector (eq. 15) on all 24 rainbow tuples, and belongs to `allDirSpace` for profile `(1, 1, 1, 3)`
(whose total dimension is `6`). -/
theorem proposition20_gf4_example :
    let U : Fin 4 → Submodule GF4 (GF4 → GF4) :=
      ![polyEvalSpace (Function.Embedding.refl GF4) 1,
        polyEvalSpace (Function.Embedding.refl GF4) 1,
        polyEvalSpace (Function.Embedding.refl GF4) 1,
        polyEvalSpace (Function.Embedding.refl GF4) 3]
    IsNormalizedDetector gf4Poly ∧
      AllRainbowNonzero gf4Poly ∧
      (∀ x : Fin 4 → GF4, IsRainbow x →
        gf4Poly x = (x 0 + x 1) / (x 0 + x 2) ∧
        gf4Poly x = (-1 : GF4) ^ 2 * ((x 2 - x 1) * (x 3 - x 1) * (x 3 - x 2)) /
          ((x 0 - x 1) ^ 2 * (x 0 - x 2))) ∧
      gf4Poly ∈ allDirSpace U ∧
      gf4SupportTuples.length + 1 = 37 := by
  intro U
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, by simp [gf4SupportTuples_length]⟩
  · intro x hx
    rw [gf4Poly_eq_eval]
    exact (gf4Poly_on_four (x 0) (x 1) (x 2) (x 3)).1 ⟨hx 0 1, hx 0 2, hx 0 3⟩
  · intro x hx
    rcases hx with ⟨hnm, hni⟩
    have hnot : ¬ (x 0 = x 1 ∧ x 0 = x 2 ∧ x 0 = x 3) := by
      intro ⟨h01, h02, h03⟩
      apply hnm
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all
    have heq : x 0 = x 1 ∨ x 0 = x 2 ∨ x 0 = x 3 ∨ x 1 = x 2 ∨ x 1 = x 3 ∨ x 2 = x 3 := by
      by_contra h
      push_neg at h
      apply hni
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [gf4Poly_eq_eval]
    exact (gf4Poly_on_four (x 0) (x 1) (x 2) (x 3)).2.1 ⟨hnot, heq⟩
  · intro x hx
    have hne : x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 0 ≠ x 3 ∧ x 1 ≠ x 2 ∧ x 1 ≠ x 3 ∧ x 2 ≠ x 3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (hx h) (by decide)
    rw [gf4Poly_eq_eval]
    exact ((gf4Poly_on_four (x 0) (x 1) (x 2) (x 3)).2.2 hne).2.2
  · intro x hx
    have hne : x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 0 ≠ x 3 ∧ x 1 ≠ x 2 ∧ x 1 ≠ x 3 ∧ x 2 ≠ x 3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (hx h) (by decide)
    rw [gf4Poly_eq_eval]
    have h4 := (gf4Poly_on_four (x 0) (x 1) (x 2) (x 3)).2.2 hne
    exact ⟨h4.1, h4.2.1⟩
  · have hU_eq : U = fun j : Fin 4 =>
        polyEvalSpace (Function.Embedding.refl GF4) (![1, 1, 1, 3] j) := by
      ext j f
      fin_cases j <;> rfl
    rw [hU_eq]
    have h1_mem : (fun _ : Fin 4 → GF4 => (1 : GF4)) ∈
        allDirSpace (fun j : Fin 4 =>
          polyEvalSpace (Function.Embedding.refl GF4) (![1, 1, 1, 3] j)) := by
      have hm := monomial_mem_allDirSpace_of_exists_lt (Function.Embedding.refl GF4)
        ![1, 1, 1, 3] ![0, 0, 0, 0] ⟨0, by decide⟩
      simpa using hm
    have hsum_mem : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
        (∀ e ∈ l, e.1 < 1 ∨ e.2.1 < 1 ∨ e.2.2.1 < 1 ∨ e.2.2.2 < 3) →
        (fun x : Fin 4 → GF4 =>
          (l.map fun e => (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 *
            (x 3) ^ e.2.2.2).sum) ∈
          allDirSpace (fun j : Fin 4 =>
            polyEvalSpace (Function.Embedding.refl GF4) (![1, 1, 1, 3] j)) := by
      intro l hl
      induction l with
      | nil => exact (allDirSpace _).zero_mem
      | cons e t ih =>
        have he := hl e (by simp)
        have ht := ih fun e' he' => hl e' (by simp [he'])
        have hterm : (fun x : Fin 4 → GF4 =>
            (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 * (x 3) ^ e.2.2.2) ∈
            allDirSpace (fun j : Fin 4 =>
              polyEvalSpace (Function.Embedding.refl GF4) (![1, 1, 1, 3] j)) := by
          have hlt : ∃ i : Fin 4, ![e.1, e.2.1, e.2.2.1, e.2.2.2] i < ![1, 1, 1, 3] i := by
            rcases he with h0 | h1 | h2 | h3
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
            · exact ⟨2, h2⟩
            · exact ⟨3, h3⟩
          have hm := monomial_mem_allDirSpace_of_exists_lt (Function.Embedding.refl GF4)
            ![1, 1, 1, 3] ![e.1, e.2.1, e.2.2.1, e.2.2.2] hlt
          simpa [Fin.prod_univ_four, mul_assoc] using hm
        have hadd : (fun x : Fin 4 → GF4 =>
            ((e :: t).map fun e' =>
              (x 0) ^ e'.1 * (x 1) ^ e'.2.1 * (x 2) ^ e'.2.2.1 * (x 3) ^ e'.2.2.2).sum) =
            (fun x => (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 * (x 3) ^ e.2.2.2) +
            (fun x => (t.map fun e' =>
              (x 0) ^ e'.1 * (x 1) ^ e'.2.1 * (x 2) ^ e'.2.2.1 * (x 3) ^ e'.2.2.2).sum) := by
          ext x
          simp [List.map_cons, List.sum_cons]
        rw [hadd]
        exact (allDirSpace _).add_mem hterm ht
    have hP_eq : gf4Poly = (fun _ => (1 : GF4)) +
        (fun x : Fin 4 → GF4 =>
          (gf4SupportTuples.map fun e =>
            (x 0) ^ e.1 * (x 1) ^ e.2.1 * (x 2) ^ e.2.2.1 * (x 3) ^ e.2.2.2).sum) := rfl
    rw [hP_eq]
    exact (allDirSpace _).add_mem h1_mem (hsum_mem gf4SupportTuples gf4SupportTuples_all_in_profile)

end Proposition20

section SanityChecks

/-- Sanity check matching `verify_new_structure.py`: `polyEvalSpace` over `GF(4)` with `d = 2` is 2-MDS. -/
example : IsMDS (polyEvalSpace (Function.Embedding.refl GF4) 2) 2 :=
  polyEvalSpace_isMDS (Function.Embedding.refl GF4) 2 (by rw [GF4.card_eq_four]; norm_num)

end SanityChecks

end Sunflower
