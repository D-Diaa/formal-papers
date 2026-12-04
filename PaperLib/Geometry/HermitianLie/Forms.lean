module

public import PaperLib.Geometry.HermitianLie.OddDeriv

/-!
# Special Hermitian Forms and Kähler / Pluriclosed (SKT) Criteria

Explicit form calculus on the complexified Chevalley–Eilenberg exterior algebra
`ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))` of a Hermitian metric Lie algebra
`(L, J, ⟪·, ·⟫_ℝ)` with unitary frame `e : J.UnitaryFrame n`:

1. **Special Hermitian forms**:
   - Gauduchon torsion `(1, 0)`-form `e.etaForm`, canonical `(1, 0)`-form `e.zetaForm`, conjugate
     canonical `(0, 1)`-form `e.zetaBarForm`, and top holomorphic `(n, 0)`-form `e.topHolForm`.
2. **Formulas for `∂ω`, `∂̄ω`, `i ∂∂̄ω`, Kähler, and pluriclosed (SKT) criteria**:
   - Exact formulas `I_smul_del_kahlerForm`, `del_kahlerForm`, `dbar_kahlerForm`, and Kähler
     vanishing criteria `del_kahlerForm_eq_zero_iff` and `ceDeriv_kahlerForm_eq_zero_iff`
     (`dω = 0 ↔ T = 0`).
   - Exact formulas `I_smul_del_dbar_kahlerForm_skew` and `I_smul_del_dbar_kahlerForm`, together
     with the pluriclosed (SKT) vanishing criterion `del_dbar_kahlerForm_eq_zero_iff`.

## Main declarations

- `LieAlgebra.HermitianStructure.UnitaryFrame.etaForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.zetaForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.zetaBarForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.topHolForm`.
- `LieAlgebra.HermitianStructure.UnitaryFrame.I_smul_del_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.dbar_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_kahlerForm_eq_zero_iff`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_kahlerForm_eq_zero_iff`.
- `LieAlgebra.HermitianStructure.UnitaryFrame.I_smul_del_dbar_kahlerForm_skew`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.I_smul_del_dbar_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_dbar_kahlerForm_eq_zero_iff`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace LieAlgebra

namespace HermitianStructure.UnitaryFrame

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
variable {J : HermitianStructure L} {n : ℕ}

/-! ### 1. Special Hermitian Forms: `η`, `ζ`, `ζ̄`, and Top Holomorphic Form `Ω` -/

/-- The **Gauduchon torsion `(1, 0)`-form** `η = ∑_i (∑_r (-C^r_{ri} - D^r_{ri} + D^r_{ir})) φ_i`.
-/
def etaForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ∑ i : Fin n, (∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)) • e.form i

/-- Definitional unfolding of `UnitaryFrame.etaForm`. -/
theorem etaForm_def (e : J.UnitaryFrame n) :
    e.etaForm =
      ∑ i : Fin n, (∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)) •
        e.form i := rfl

/-- The **canonical `(1, 0)`-form** `ζ = ∑_i (∑_r D^r_{ri}) φ_i`. -/
def zetaForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ∑ i : Fin n, (∑ r : Fin n, e.structD r r i) • e.form i

/-- Definitional unfolding of `UnitaryFrame.zetaForm`. -/
theorem zetaForm_def (e : J.UnitaryFrame n) :
    e.zetaForm = ∑ i : Fin n, (∑ r : Fin n, e.structD r r i) • e.form i := rfl

/-- The conjugate **canonical `(0, 1)`-form** `ζ̄ = ∑_i \overline{∑_r D^r_{ri}} φ̄_i`. -/
def zetaBarForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ∑ i : Fin n, star (∑ r : Fin n, e.structD r r i) • e.formBar i

/-- Definitional unfolding of `UnitaryFrame.zetaBarForm`. -/
theorem zetaBarForm_def (e : J.UnitaryFrame n) :
    e.zetaBarForm = ∑ i : Fin n, star (∑ r : Fin n, e.structD r r i) • e.formBar i := rfl

/-- The **top holomorphic `(n, 0)`-form** `Ω = φ_0 ∧ φ_1 ∧ ⋯ ∧ φ_{n-1}`. -/
def topHolForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  (List.ofFn e.form).prod

/-- Definitional unfolding of `UnitaryFrame.topHolForm`. -/
theorem topHolForm_def (e : J.UnitaryFrame n) :
    e.topHolForm = (List.ofFn e.form).prod := rfl

private lemma involute_sum_form (e : J.UnitaryFrame n) (c : Fin n → ℂ) :
    CliffordAlgebra.involute (Q := 0) (∑ i : Fin n, c i • e.form i) =
      -(∑ i : Fin n, c i • e.form i) := by
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, e.involute_form, smul_neg]

private lemma involute_sum_formBar (e : J.UnitaryFrame n) (c : Fin n → ℂ) :
    CliffordAlgebra.involute (Q := 0) (∑ i : Fin n, c i • e.formBar i) =
      -(∑ i : Fin n, c i • e.formBar i) := by
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, e.involute_formBar, smul_neg]

@[simp, grind =]
theorem etaForm_zero (e : J.UnitaryFrame 0) : e.etaForm = 0 := by simp [etaForm_def]

@[simp, grind =]
theorem zetaForm_zero (e : J.UnitaryFrame 0) : e.zetaForm = 0 := by simp [zetaForm_def]

@[simp, grind =]
theorem zetaBarForm_zero (e : J.UnitaryFrame 0) : e.zetaBarForm = 0 := by simp [zetaBarForm_def]

@[simp, grind =]
theorem topHolForm_zero (e : J.UnitaryFrame 0) : e.topHolForm = 1 := by simp [topHolForm_def]

@[simp, grind =]
theorem involute_etaForm (e : J.UnitaryFrame n) :
    CliffordAlgebra.involute (Q := 0) e.etaForm = -e.etaForm := by
  rw [etaForm_def]; exact e.involute_sum_form _

@[simp, grind =]
theorem involute_zetaForm (e : J.UnitaryFrame n) :
    CliffordAlgebra.involute (Q := 0) e.zetaForm = -e.zetaForm := by
  rw [zetaForm_def]; exact e.involute_sum_form _

@[simp, grind =]
theorem involute_zetaBarForm (e : J.UnitaryFrame n) :
    CliffordAlgebra.involute (Q := 0) e.zetaBarForm = -e.zetaBarForm := by
  rw [zetaBarForm_def]; exact e.involute_sum_formBar _

/-! ### 2. Formulas for `∂ω`, `∂̄ω`, `i ∂∂̄ω`, Kähler, and Pluriclosed (SKT) Criteria -/

/-- Exact formula for `i • ∂ω`:
`i • ∂ω = -(1 / 2) ∑_{i, j, k} (-C^j_{ik} - D^j_{ik} + D^j_{ki}) φ_i ∧ φ_k ∧ φ̄_j`. -/
theorem I_smul_del_kahlerForm (e : J.UnitaryFrame n) :
    Complex.I • e.del e.kahlerForm =
      -(1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (-e.structC j i k - e.structD j i k + e.structD j k i) •
          (e.form i * e.form k * e.formBar j) := by
  rw [kahlerForm_def, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, map_sum]
  have hterm (j : Fin n) :
      e.del (e.form j * e.formBar j) =
        -(1 / 2 : ℂ) • ∑ i : Fin n, ∑ k : Fin n,
            e.structC j i k • (e.form i * e.form k * e.formBar j) -
          ∑ i : Fin n, ∑ k : Fin n,
            e.structD k j i • (e.form j * e.form i * e.formBar k) := by
    rw [e.del_mul, e.involute_form, neg_mul, ← sub_eq_add_neg, e.del_form, e.del_formBar,
      neg_smul, neg_mul]
    congr 1
    · rw [neg_smul, smul_mul_assoc]; congr 1
      simp only [Finset.sum_mul, smul_mul_assoc]
    · simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc]; exact Finset.sum_comm
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have h1 : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      e.structC j i k • (e.form i * e.form k * e.formBar j) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      e.structC j i k • (e.form i * e.form k * e.formBar j) := Finset.sum_comm
  have h2 : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      e.structD k j i • (e.form j * e.form i * e.formBar k) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      e.structD j i k • (e.form i * e.form k * e.formBar j) := by
    trans ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
        e.structD k j i • (e.form j * e.form i * e.formBar k)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    trans ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        e.structD k j i • (e.form j * e.form i * e.formBar k)
    · exact Finset.sum_comm
    · exact Finset.sum_comm
  have hswap : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      e.structD j k i • (e.form i * e.form k * e.formBar j) =
    -∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      e.structD j i k • (e.form i * e.form k * e.formBar j) := by
    trans ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        e.structD j k i • (e.form i * e.form k * e.formBar j)
    · exact Finset.sum_comm
    trans -∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        e.structD j i k • (e.form i * e.form k * e.formBar j)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [e.form_mul_form_swap k i, neg_mul, smul_neg]
    · exact congrArg Neg.neg Finset.sum_comm
  have h2_skew : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      e.structD j i k • (e.form i * e.form k * e.formBar j) =
    (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (e.structD j i k - e.structD j k i) • (e.form i * e.form k * e.formBar j) := by
    simp only [sub_smul, Finset.sum_sub_distrib, hswap, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  rw [h1, h2, h2_skew]
  have hlin (A B : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
      -(-(1 / 2 : ℂ) • A - (1 / 2 : ℂ) • B) = -(1 / 2 : ℂ) • (-A - B) := by
    simp only [neg_smul, smul_sub, smul_neg]; abel
  rw [hlin]; congr 1
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul, ← sub_smul]; congr 1; ring

/-- Exact formula for `∂ω`:
`∂ω = (i / 2) ∑_{i, j, k} (-C^j_{ik} - D^j_{ik} + D^j_{ki}) φ_i ∧ φ_k ∧ φ̄_j`. -/
theorem del_kahlerForm (e : J.UnitaryFrame n) :
    e.del e.kahlerForm =
      (Complex.I / 2) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (-e.structC j i k - e.structD j i k + e.structD j k i) •
          (e.form i * e.form k * e.formBar j) := by
  have h := congrArg ((-Complex.I) • ·) e.I_smul_del_kahlerForm
  rw [smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, smul_smul] at h
  rw [h]; congr 1; ring

/-- Exact formula for `∂̄ω`:
`∂̄ω = -(i / 2) ∑_{i, j, k} \overline{-C^j_{ik} - D^j_{ik} + D^j_{ki}} φ_j ∧ φ̄_i ∧ φ̄_k`. -/
theorem dbar_kahlerForm (e : J.UnitaryFrame n) :
    e.dbar e.kahlerForm =
      -(Complex.I / 2) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        star (-e.structC j i k - e.structD j i k + e.structD j k i) •
          (e.form j * e.formBar i * e.formBar k) := by
  rw [kahlerForm_def, map_smul, map_sum]
  have hterm (j : Fin n) :
      e.dbar (e.form j * e.formBar j) =
        -∑ i : Fin n, ∑ k : Fin n,
            star (e.structD i j k) • (e.form i * e.formBar k * e.formBar j) +
          (1 / 2 : ℂ) • ∑ i : Fin n, ∑ k : Fin n,
            star (e.structC j i k) • (e.form j * e.formBar i * e.formBar k) := by
    rw [e.dbar_mul, e.involute_form, neg_mul, e.dbar_form, e.dbar_formBar, neg_mul, neg_smul,
      mul_neg, neg_neg]
    congr 1
    · simp only [Finset.sum_mul, smul_mul_assoc]
    · rw [mul_smul_comm]; congr 1; simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have h1 : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      star (e.structC j i k) • (e.form j * e.formBar i * e.formBar k) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (e.structC j i k) • (e.form j * e.formBar i * e.formBar k) := Finset.sum_comm
  have h2 : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      star (e.structD i j k) • (e.form i * e.formBar k * e.formBar j) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (e.structD j k i) • (e.form j * e.formBar i * e.formBar k) := by
    trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        star (e.structD i j k) • (e.form i * e.formBar k * e.formBar j)
    · exact Finset.sum_comm
    trans ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        star (e.structD i j k) • (e.form i * e.formBar k * e.formBar j)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  have hswap : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (e.structD j i k) • (e.form j * e.formBar i * e.formBar k) =
    -∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (e.structD j k i) • (e.form j * e.formBar i * e.formBar k) := by
    trans ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        star (e.structD j i k) • (e.form j * e.formBar i * e.formBar k)
    · exact Finset.sum_comm
    trans -∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        star (e.structD j k i) • (e.form j * e.formBar i * e.formBar k)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, e.formBar_mul_formBar_swap k i, mul_neg, ← mul_assoc, smul_neg]
    · exact congrArg Neg.neg Finset.sum_comm
  have h2_skew : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (e.structD j k i) • (e.form j * e.formBar i * e.formBar k) =
    (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (star (e.structD j k i) - star (e.structD j i k)) •
        (e.form j * e.formBar i * e.formBar k) := by
    simp only [sub_smul, Finset.sum_sub_distrib, hswap, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  rw [h1, h2, h2_skew, smul_add, smul_neg, smul_smul, smul_smul,
    show Complex.I * (1 / 2 : ℂ) = Complex.I / 2 by ring]
  have hcomb (A B : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
      -((Complex.I / 2) • A) + (Complex.I / 2) • B = -(Complex.I / 2) • (A - B) := by
    rw [neg_smul, smul_sub]; abel
  rw [hcomb]; congr 1
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul]; congr 1; simp only [star_add, star_sub, star_neg]; ring

private lemma evalThree_21_monomial (e : J.UnitaryFrame n) (a c b i k j : Fin n) :
    ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b))
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c))
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a))
            (e.form i * e.form k * e.formBar j)))) =
      ((if i = a then 1 else 0) * (if k = c then 1 else 0) -
        (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
        (if j = b then 1 else 0) := by
  rw [mul_assoc, e.contract_form_mul, e.contract_form_mul, e.contract_formBar]
  simp only [coframeBar_apply_frame, map_zero, mul_zero, sub_zero, map_sub, map_smul,
    e.contract_form_mul, e.contract_formBar, coframe_apply_bar, zero_smul, zero_sub, map_neg,
    map_mul, e.algebraMapInv_form, Algebra.algebraMap_eq_smul_one, map_one,
    smul_eq_mul, coframe_apply_frame, coframeBar_apply_bar]
  by_cases hia : i = a <;> by_cases hkc : k = c <;> by_cases hka : k = a <;>
    by_cases hic : i = c <;> by_cases hjb : j = b <;> simp_all

private lemma evalThree_21_on_12 (e : J.UnitaryFrame n) (a c b i k j : Fin n) :
    ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b))
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c))
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a))
            (e.form j * e.formBar i * e.formBar k)))) = 0 := by
  rw [mul_assoc, e.contract_form_mul, e.contract_formBar_mul, e.contract_formBar]
  simp only [coframeBar_apply_frame, zero_smul, map_zero, mul_zero, sub_self, map_smul,
    e.contract_formBar_mul, e.contract_formBar, smul_zero, sub_zero]

private lemma evalThree_del_sum (e : J.UnitaryFrame n) (b a c : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (-e.structC j i k - e.structD j i k + e.structD j k i) *
          (((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) * (if j = b then 1 else 0)) =
      2 * (-e.structC b a c - e.structD b a c + e.structD b c a) := by
  have hj (i : Fin n) :
      ∑ j : Fin n, ∑ k : Fin n,
        (-e.structC j i k - e.structD j i k + e.structD j k i) *
          (((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) * (if j = b then 1 else 0)) =
      ∑ k : Fin n, (-e.structC b i k - e.structD b i k + e.structD b k i) *
        ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
          (if k = a then 1 else 0) * (if i = c then 1 else 0)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_ite]
  simp_rw [hj, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, ∑ k : Fin n,
      (-e.structC b i k - e.structD b i k + e.structD b k i) *
        ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0)) =
      -e.structC b a c - e.structD b a c + e.structD b c a := by simp [mul_ite]
  have h2 : ∑ i : Fin n, ∑ k : Fin n,
      (-e.structC b i k - e.structD b i k + e.structD b k i) *
        ((if k = a then (1 : ℂ) else 0) * (if i = c then 1 else 0)) =
      -e.structC b c a - e.structD b c a + e.structD b a c := by simp [mul_ite]
  rw [h1, h2, e.structC_skew b c a]; ring

/-- **Kähler equivalence (`∂ω = 0`)**: `∂ω = 0` iff all Chern torsion components vanish. -/
theorem del_kahlerForm_eq_zero_iff (e : J.UnitaryFrame n) :
    e.del e.kahlerForm = 0 ↔
      ∀ j i k : Fin n, -e.structC j i k - e.structD j i k + e.structD j k i = 0 := by
  constructor
  · intro h b a c
    have hI : Complex.I • e.del e.kahlerForm = 0 := by rw [h, smul_zero]
    rw [e.I_smul_del_kahlerForm] at hI
    have heval := congrArg (fun x ↦ ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b))
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c))
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a)) x)))) hI
    simp only [map_zero, map_smul, map_sum, smul_eq_mul, e.evalThree_21_monomial,
      e.evalThree_del_sum] at heval
    linear_combination -heval
  · intro h; rw [e.del_kahlerForm]; simp [h]

/-- **Kähler equivalence (`dω = 0`)**: `dω = 0` iff all Chern torsion components vanish. -/
theorem ceDeriv_kahlerForm_eq_zero_iff (e : J.UnitaryFrame n) :
    e.ceDeriv e.kahlerForm = 0 ↔
      ∀ j i k : Fin n, -e.structC j i k - e.structD j i k + e.structD j k i = 0 := by
  refine ⟨fun h ↦ e.del_kahlerForm_eq_zero_iff.mp ?_, fun h ↦ ?_⟩
  · apply e.del_kahlerForm_eq_zero_iff.mpr; intro b a c
    rw [← e.del_add_dbar] at h
    let eval3 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ] ℂ :=
      ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
        CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b)) ∘ₗ
        CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c)) ∘ₗ
        CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a))
    have heval := congrArg eval3 h
    have hdbar0 : eval3 (e.dbar e.kahlerForm) = 0 := by
      rw [e.dbar_kahlerForm]; simp [eval3, map_neg, map_smul, map_sum, e.evalThree_21_on_12]
    rw [map_zero, map_add, hdbar0, add_zero, e.del_kahlerForm] at heval
    simp only [eval3, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul, map_sum,
      smul_eq_mul, e.evalThree_21_monomial, e.evalThree_del_sum] at heval
    have h2 : Complex.I * (-e.structC b a c - e.structD b a c + e.structD b c a) = 0 := by
      linear_combination heval
    exact (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
  · rw [← e.del_add_dbar, e.del_kahlerForm, e.dbar_kahlerForm]; simp [h]

/-! #### Pluriclosed (SKT) Formula and Vanishing Criterion -/

private lemma sktCoeff_conj_symm (e : J.UnitaryFrame n) (i k j l : Fin n) :
    let T := fun b a c ↦ -e.structC b a c - e.structD b a c + e.structD b c a
    ∑ r : Fin n, (-T r i k * star (e.structC r j l) -
        T j i r * star (e.structD k r l) + T j k r * star (e.structD i r l) +
        T l i r * star (e.structD k r j) - T l k r * star (e.structD i r j)) =
      star (∑ r : Fin n, (-T r j l * star (e.structC r i k) -
        T i j r * star (e.structD l r k) + T i l r * star (e.structD j r k) +
        T k j r * star (e.structD l r i) - T k l r * star (e.structD j r i))) := by
  intro T; apply sub_eq_zero.mp
  have hb1 := e.bianchi_CDbar j i k l
  have hb2 := e.bianchi_CDbar l i k j
  have hb3 := congrArg star (e.bianchi_CDbar i j l k)
  have hb4 := congrArg star (e.bianchi_CDbar k j l i)
  rw [star_zero] at hb3 hb4
  have hcomb :
      (∑ r : Fin n, (e.structC r i k * star (e.structD r l j) -
        star (e.structD k r j) * e.structC l i r + star (e.structD i r j) * e.structC l k r +
        e.structD j r k * star (e.structD i l r) - e.structD j r i * star (e.structD k l r))) -
      (∑ r : Fin n, (e.structC r i k * star (e.structD r j l) -
        star (e.structD k r l) * e.structC j i r + star (e.structD i r l) * e.structC j k r +
        e.structD l r k * star (e.structD i j r) - e.structD l r i * star (e.structD k j r))) -
      star (∑ r : Fin n, (e.structC r j l * star (e.structD r k i) -
        star (e.structD l r i) * e.structC k j r + star (e.structD j r i) * e.structC k l r +
        e.structD i r l * star (e.structD j k r) - e.structD i r j * star (e.structD l k r))) +
      star (∑ r : Fin n, (e.structC r j l * star (e.structD r i k) -
        star (e.structD l r k) * e.structC i j r + star (e.structD j r k) * e.structC i l r +
        e.structD k r l * star (e.structD j i r) -
          e.structD k r j * star (e.structD l i r))) = 0 := by
    rw [hb1, hb2, hb3, hb4]; ring
  rw [← hcomb, star_sum, star_sum, star_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [T, star_add, star_sub, star_neg, star_mul, star_star]
  rw [e.structC_skew k j r, e.structC_skew k l r, e.structC_skew i j r, e.structC_skew i l r]
  simp only [star_neg]; ring

private lemma sum5_reorder_1 {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → M) :
    ∑ r, ∑ j, ∑ l, ∑ i, ∑ k, g r j l i k = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, g r j l i k := by
  trans ∑ r, ∑ j, ∑ i, ∑ l, ∑ k, g r j l i k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ r, ∑ i, ∑ j, ∑ l, ∑ k, g r j l i k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ r, ∑ j, ∑ l, ∑ k, g r j l i k
  · exact Finset.sum_comm
  trans ∑ i, ∑ j, ∑ r, ∑ l, ∑ k, g r j l i k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ r, ∑ k, ∑ l, g r j l i k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ k, ∑ r, ∑ l, g r j l i k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum5_reorder_2 {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → M) :
    ∑ i, ∑ r, ∑ l, ∑ j, ∑ k, g i r l j k = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, g i r l j k := by
  trans ∑ i, ∑ r, ∑ j, ∑ l, ∑ k, g i r l j k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ r, ∑ l, ∑ k, g i r l j k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ r, ∑ k, ∑ l, g i r l j k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ k, ∑ r, ∑ l, g i r l j k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum5_reorder_3 {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → M) :
    ∑ i, ∑ j, ∑ r, ∑ l, ∑ k, g i j r l k = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, g i j r l k := by
  trans ∑ i, ∑ j, ∑ r, ∑ k, ∑ l, g i j r l k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ i, ∑ j, ∑ k, ∑ r, ∑ l, g i j r l k
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma del_form_mul_formBar_mul_formBar (e : J.UnitaryFrame n) (r j l : Fin n) :
    e.del (e.form r * e.formBar j * e.formBar l) =
      -(1 / 2 : ℂ) • ∑ i : Fin n, ∑ k : Fin n,
          e.structC r i k • (e.form i * e.form k * e.formBar j * e.formBar l) -
        ∑ p : Fin n, ∑ k : Fin n,
          e.structD p j k • (e.form r * e.form k * e.formBar p * e.formBar l) -
        ∑ p : Fin n, ∑ k : Fin n,
          e.structD p l k • (e.form r * e.form k * e.formBar j * e.formBar p) := by
  rw [e.del_mul, e.del_mul, map_mul, e.involute_form, e.involute_formBar, neg_mul_neg, neg_mul,
    ← sub_eq_add_neg, sub_mul, e.del_form, e.del_formBar, e.del_formBar]
  have hthird :
      e.form r * e.formBar j * ∑ p : Fin n, ∑ k : Fin n, e.structD p l k •
          (e.form k * e.formBar p) =
        -∑ p : Fin n, ∑ k : Fin n,
          e.structD p l k • (e.form r * e.form k * e.formBar j * e.formBar p) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, mul_smul_comm, ← smul_neg]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    calc
      e.form r * e.formBar j * (e.form k * e.formBar p)
        = e.form r * (e.formBar j * e.form k) * e.formBar p := by simp only [mul_assoc]
      _ = -(e.form r * e.form k * e.formBar j * e.formBar p) := by
          rw [e.formBar_mul_form_swap j k, mul_neg, neg_mul]; simp only [mul_assoc]
  rw [hthird, ← sub_eq_add_neg]; congr 1; congr 1
  · rw [neg_smul, neg_mul, neg_mul, neg_smul, smul_mul_assoc, smul_mul_assoc]; congr 2
    simp only [Finset.sum_mul, smul_mul_assoc]
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]

private lemma del_dbar_kahlerForm_part1 (e : J.UnitaryFrame n) (T : Fin n → Fin n → Fin n → ℂ) :
    ∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        star (T r j l) • (-(1 / 2 : ℂ) • ∑ i : Fin n, ∑ k : Fin n,
          e.structC r i k • (e.form i * e.form k * e.formBar j * e.formBar l)) =
      -(1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ r : Fin n, star (T r j l) * e.structC r i k) •
          (e.form i * e.form k * e.formBar j * e.formBar l) := by
  simp only [smul_neg, neg_smul, Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [sum5_reorder_1 (fun r j l i k ↦
    (star (T r j l) * ((1 / 2 : ℂ) * e.structC r i k)) •
      (e.form i * e.form k * e.formBar j * e.formBar l))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

private lemma del_dbar_kahlerForm_part2 (e : J.UnitaryFrame n) (T : Fin n → Fin n → Fin n → ℂ) :
    ∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        star (T r j l) • ∑ p : Fin n, ∑ k : Fin n,
          e.structD p j k • (e.form r * e.form k * e.formBar p * e.formBar l) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ r : Fin n, star (T i r l) * e.structD j r k) •
          (e.form i * e.form k * e.formBar j * e.formBar l) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum5_reorder_2 (fun i r l j k ↦
    (star (T i r l) * e.structD j r k) • (e.form i * e.form k * e.formBar j * e.formBar l))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_smul]

private lemma del_dbar_kahlerForm_part3 (e : J.UnitaryFrame n) (T : Fin n → Fin n → Fin n → ℂ) :
    ∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        star (T r j l) • ∑ p : Fin n, ∑ k : Fin n,
          e.structD p l k • (e.form r * e.form k * e.formBar j * e.formBar p) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ r : Fin n, star (T i j r) * e.structD l r k) •
          (e.form i * e.form k * e.formBar j * e.formBar l) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum5_reorder_3 (fun i j r l k ↦
    (star (T i j r) * e.structD l r k) • (e.form i * e.form k * e.formBar j * e.formBar l))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_smul]

private lemma skew_four_sum_ik (e : J.UnitaryFrame n) (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        f i j k l • (e.form i * e.form k * e.formBar j * e.formBar l) =
      (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (f i j k l - f k j i l) • (e.form i * e.form k * e.formBar j * e.formBar l) := by
  have hsw : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f k j i l • (e.form i * e.form k * e.formBar j * e.formBar l) =
    -∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f i j k l • (e.form i * e.form k * e.formBar j * e.formBar l) := by
    trans ∑ j, ∑ i, ∑ k, ∑ l, f k j i l • (e.form i * e.form k * e.formBar j * e.formBar l)
    · exact Finset.sum_comm
    trans -∑ j, ∑ i, ∑ k, ∑ l, f i j k l • (e.form i * e.form k * e.formBar j * e.formBar l)
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [e.form_mul_form_swap k i, neg_mul, neg_mul, smul_neg]
    · exact congrArg Neg.neg Finset.sum_comm
  simp only [sub_smul, Finset.sum_sub_distrib, hsw, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- **Skew-symmetrized `1 / 4` formula for `i ∂∂̄ω`**:
`i • ∂(∂̄ω) = (1 / 4) ∑_{i, j, k, l} S_{ikjl} φ_i ∧ φ_k ∧ φ̄_j ∧ φ̄_l`. -/
theorem I_smul_del_dbar_kahlerForm_skew (e : J.UnitaryFrame n) :
    Complex.I • e.del (e.dbar e.kahlerForm) =
      (1 / 4 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ r : Fin n,
          (-(-e.structC r i k - e.structD r i k + e.structD r k i) * star (e.structC r j l) -
            (-e.structC j i r - e.structD j i r + e.structD j r i) * star (e.structD k r l) +
            (-e.structC j k r - e.structD j k r + e.structD j r k) * star (e.structD i r l) +
            (-e.structC l i r - e.structD l i r + e.structD l r i) * star (e.structD k r j) -
            (-e.structC l k r - e.structD l k r + e.structD l r k) * star (e.structD i r j))) •
          (e.form i * e.form k * e.formBar j * e.formBar l) := by
  let T : Fin n → Fin n → Fin n → ℂ := fun b a c ↦
    -e.structC b a c - e.structD b a c + e.structD b c a
  rw [e.dbar_kahlerForm, map_smul, smul_smul,
    show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring,
    map_sum]
  have hre_dbar :
      ∑ a : Fin n, e.del (∑ b : Fin n, ∑ c : Fin n,
          star (-e.structC b a c - e.structD b a c + e.structD b c a) •
            (e.form b * e.formBar a * e.formBar c)) =
        ∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          star (T r j l) • e.del (e.form r * e.formBar j * e.formBar l) := by
    simp_rw [map_sum, map_smul]; exact Finset.sum_comm
  rw [hre_dbar]
  simp_rw [e.del_form_mul_formBar_mul_formBar, smul_sub, Finset.sum_sub_distrib,
    del_dbar_kahlerForm_part1 e T, del_dbar_kahlerForm_part2 e T, del_dbar_kahlerForm_part3 e T,
    skew_four_sum_ik e (fun i j k l ↦ ∑ r : Fin n, star (T i r l) * e.structD j r k),
    skew_four_sum_ik e (fun i j k l ↦ ∑ r : Fin n, star (T i j r) * e.structD l r k)]
  have hlin (A B C : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
      (1 / 2 : ℂ) • (-(1 / 2 : ℂ) • A - (1 / 2 : ℂ) • B - (1 / 2 : ℂ) • C) =
        (1 / 4 : ℂ) • (-A - B - C) := by
    simp only [smul_sub, smul_neg, neg_smul, smul_smul]; norm_num
  rw [hlin]; congr 1
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← neg_smul, ← sub_smul, ← sub_smul]; congr 1
  have hcs := e.sktCoeff_conj_symm i k j l
  dsimp only at hcs
  rw [hcs, star_sum]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [T, star_add, star_sub, star_neg, star_mul, star_star]
  rw [e.structC_skew i l r, e.structC_skew k l r]; simp only [star_neg]; ring

/-- **Exact formula for `i ∂∂̄ω`** (un-skew-symmetrized `1 / 2` form):
`i • ∂(∂̄ω) = (1 / 2) ∑_{i, j, k, l} (∑_r (-(1 / 2) T^r_{ik} \overline{C^r_{jl}}
  - T^j_{ir} \overline{D^k_{rl}} + T^j_{kr} \overline{D^i_{rl}})) φ_i ∧ φ_k ∧ φ̄_j ∧ φ̄_l`. -/
theorem I_smul_del_dbar_kahlerForm (e : J.UnitaryFrame n) :
    Complex.I • e.del (e.dbar e.kahlerForm) =
      (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ r : Fin n,
          (-(1 / 2 : ℂ) * (-e.structC r i k - e.structD r i k + e.structD r k i) *
              star (e.structC r j l) -
            (-e.structC j i r - e.structD j i r + e.structD j r i) * star (e.structD k r l) +
            (-e.structC j k r - e.structD j k r + e.structD j r k) * star (e.structD i r l))) •
          (e.form i * e.form k * e.formBar j * e.formBar l) := by
  let T : Fin n → Fin n → Fin n → ℂ := fun b a c ↦
    -e.structC b a c - e.structD b a c + e.structD b c a
  rw [e.I_smul_del_dbar_kahlerForm_skew]
  let F : Fin n → Fin n → Fin n → Fin n → ℂ := fun i j k l ↦
    ∑ r : Fin n,
      (-(1 / 2 : ℂ) * T r i k * star (e.structC r j l) -
        T j i r * star (e.structD k r l) + T j k r * star (e.structD i r l))
  have hswap_jl : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      F i l k j • (e.form i * e.form k * e.formBar j * e.formBar l) =
    -∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      F i j k l • (e.form i * e.form k * e.formBar j * e.formBar l) := by
    trans ∑ i, ∑ k, ∑ j, ∑ l, F i l k j • (e.form i * e.form k * e.formBar j * e.formBar l)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    trans -∑ i, ∑ k, ∑ j, ∑ l, F i j k l • (e.form i * e.form k * e.formBar j * e.formBar l)
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc (e.form i * e.form k), e.formBar_mul_formBar_swap l j, mul_neg, ← mul_assoc,
        smul_neg]
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hhalf_F : (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      F i j k l • (e.form i * e.form k * e.formBar j * e.formBar l) =
    (1 / 4 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (F i j k l - F i l k j) • (e.form i * e.form k * e.formBar j * e.formBar l) := by
    simp only [sub_smul, Finset.sum_sub_distrib, hswap_jl, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  change _ = (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, ∑ l, F i j k l • _
  rw [hhalf_F]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; simp only [F, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [e.structC_skew r l j, star_neg]; ring

private lemma evalFour_22_monomial (e : J.UnitaryFrame n) (a c b d i k j l : Fin n) :
    ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar d))
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b))
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c))
            (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a))
              (e.form i * e.form k * e.formBar j * e.formBar l))))) =
      ((if i = a then 1 else 0) * (if k = c then 1 else 0) -
        (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
      ((if j = b then 1 else 0) * (if l = d then 1 else 0) -
        (if l = b then 1 else 0) * (if j = d then 1 else 0)) := by
  have hassoc : e.form i * e.form k * e.formBar j * e.formBar l =
      e.form i * (e.form k * (e.formBar j * e.formBar l)) := by simp only [mul_assoc]
  rw [hassoc, e.contract_form_mul, e.contract_form_mul, e.contract_formBar_mul, e.contract_formBar]
  simp only [coframeBar_apply_frame, zero_smul, map_zero, mul_zero, sub_self, sub_zero, map_sub,
    map_smul, e.contract_form_mul, e.contract_formBar_mul, e.contract_formBar,
    coframe_apply_bar, zero_sub, map_neg, neg_zero, map_mul, e.algebraMapInv_form,
    e.algebraMapInv_formBar, Algebra.algebraMap_eq_smul_one, map_one, smul_eq_mul,
    coframe_apply_frame, coframeBar_apply_bar, mul_one, zero_mul]
  ring

/-- **Pluriclosed (SKT) vanishing criterion** (`∂∂̄ω = 0`):
`e.del (e.dbar e.kahlerForm) = 0` iff `S_{ikjl} = 0` for all `i < k` and `j < l`. -/
theorem del_dbar_kahlerForm_eq_zero_iff (e : J.UnitaryFrame n) :
    e.del (e.dbar e.kahlerForm) = 0 ↔
      ∀ i k j l : Fin n, i < k → j < l →
        ∑ r : Fin n,
          (-(-e.structC r i k - e.structD r i k + e.structD r k i) * star (e.structC r j l) -
            (-e.structC j i r - e.structD j i r + e.structD j r i) * star (e.structD k r l) +
            (-e.structC j k r - e.structD j k r + e.structD j r k) * star (e.structD i r l) +
            (-e.structC l i r - e.structD l i r + e.structD l r i) * star (e.structD k r j) -
            (-e.structC l k r - e.structD l k r + e.structD l r k) *
              star (e.structD i r j)) = 0 := by
  let S : Fin n → Fin n → Fin n → Fin n → ℂ := fun i k j l ↦
    ∑ r : Fin n,
      (-(-e.structC r i k - e.structD r i k + e.structD r k i) * star (e.structC r j l) -
        (-e.structC j i r - e.structD j i r + e.structD j r i) * star (e.structD k r l) +
        (-e.structC j k r - e.structD j k r + e.structD j r k) * star (e.structD i r l) +
        (-e.structC l i r - e.structD l i r + e.structD l r i) * star (e.structD k r j) -
        (-e.structC l k r - e.structD l k r + e.structD l r k) * star (e.structD i r j))
  have hS_ik (i k j l : Fin n) : S k i j l = -S i k j l := by
    simp only [S, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [e.structC_skew r k i]; ring
  have hS_jl (i k j l : Fin n) : S i k l j = -S i k j l := by
    simp only [S, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [e.structC_skew r l j, star_neg]; ring
  constructor
  · intro h a c b d _ _
    have hI : Complex.I • e.del (e.dbar e.kahlerForm) = 0 := by rw [h, smul_zero]
    rw [e.I_smul_del_dbar_kahlerForm_skew] at hI
    change (1 / 4 : ℂ) • ∑ i, ∑ j, ∑ k, ∑ l, S i k j l • _ = 0 at hI
    have heval := congrArg (fun x ↦ ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar d))
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar b))
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e c))
            (CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a)) x))))) hI
    simp only [map_zero, map_smul, map_sum, smul_eq_mul, e.evalFour_22_monomial] at heval
    have hinner (i j k : Fin n) :
        ∑ l : Fin n, S i k j l *
          (((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
          ((if j = b then 1 else 0) * (if l = d then 1 else 0) -
            (if l = b then 1 else 0) * (if j = d then 1 else 0))) =
        ((if i = a then 1 else 0) * (if k = c then 1 else 0) -
          (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
          (S i k j d * (if j = b then 1 else 0) - S i k j b * (if j = d then 1 else 0)) := by
      have h1 (l : Fin n) : S i k j l *
          (((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
          ((if j = b then 1 else 0) * (if l = d then 1 else 0) -
            (if l = b then 1 else 0) * (if j = d then 1 else 0))) =
        ((if i = a then 1 else 0) * (if k = c then 1 else 0) -
          (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
          (S i k j l * (if l = d then 1 else 0) * (if j = b then 1 else 0) -
            S i k j l * (if l = b then 1 else 0) * (if j = d then 1 else 0)) := by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]; simp [mul_ite]
    simp_rw [hinner] at heval
    have hj_sum (i k : Fin n) :
        ∑ j : Fin n,
          ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
            (S i k j d * (if j = b then 1 else 0) - S i k j b * (if j = d then 1 else 0)) =
        ((if i = a then 1 else 0) * (if k = c then 1 else 0) -
          (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
          (S i k b d - S i k d b) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp [mul_ite]
    have hcomm_jk :
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
            (S i k j d * (if j = b then 1 else 0) - S i k j b * (if j = d then 1 else 0)) =
        ∑ i : Fin n, ∑ k : Fin n,
          ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
            (S i k b d - S i k d b) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ hj_sum i k
    rw [hcomm_jk] at heval
    have hik_sum :
        ∑ i : Fin n, ∑ k : Fin n,
          ((if i = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) -
            (if k = a then 1 else 0) * (if i = c then 1 else 0)) *
            (S i k b d - S i k d b) =
        (S a c b d - S a c d b) - (S c a b d - S c a d b) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> simp [ite_mul]
    rw [hik_sum, hS_jl a c b d, hS_ik a c b d, hS_jl c a b d, hS_ik a c b d] at heval
    change S a c b d = 0; linear_combination heval
  · intro h
    have hall (i k j l : Fin n) : S i k j l = 0 := by
      rcases lt_trichotomy i k with hik | rfl | hki
      · rcases lt_trichotomy j l with hjl | rfl | hlj
        · exact h i k j l hik hjl
        · have hs := hS_jl i k j j
          exact (mul_eq_zero.mp
            (by linear_combination (hs : _) : (2 : ℂ) * S i k j j = 0)).resolve_left two_ne_zero
        · have h0 : S i k l j = 0 := h i k l j hik hlj
          have hs := hS_jl i k j l; linear_combination hs - h0
      · have hs := hS_ik i i j l
        exact (mul_eq_zero.mp
          (by linear_combination (hs : _) : (2 : ℂ) * S i i j l = 0)).resolve_left two_ne_zero
      · rcases lt_trichotomy j l with hjl | rfl | hlj
        · have h0 : S k i j l = 0 := h k i j l hki hjl
          have hs := hS_ik i k j l; linear_combination hs - h0
        · have hs := hS_jl i k j j
          exact (mul_eq_zero.mp
            (by linear_combination (hs : _) : (2 : ℂ) * S i k j j = 0)).resolve_left two_ne_zero
        · have h0 : S k i l j = 0 := h k i l j hki hlj
          have hs1 := hS_jl k i j l; have hs2 := hS_ik i k j l
          linear_combination hs2 + h0 - hs1
    have hI : Complex.I • e.del (e.dbar e.kahlerForm) = 0 := by
      rw [e.I_smul_del_dbar_kahlerForm_skew]
      change (1 / 4 : ℂ) • ∑ i, ∑ j, ∑ k, ∑ l, S i k j l • _ = 0; simp [hall]
    have hI2 := congrArg ((-Complex.I) • ·) hI
    simpa [smul_smul, show -Complex.I * Complex.I = (1 : ℂ) by
      rw [neg_mul, Complex.I_mul_I, neg_neg]] using hI2

end HermitianStructure.UnitaryFrame

end LieAlgebra
