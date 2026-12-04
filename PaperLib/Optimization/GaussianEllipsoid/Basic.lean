module

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Probability.Independence.PositiveAssociation
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.HasLaw

/-!
# Positive-Semidefinite Ellipsoids, Block-LMI Containment, and Gaussian Confidence Ellipsoids

This module develops inverse-free positive-semidefinite ellipsoids in `EuclideanSpace ℝ n` via their
support-function characterization, together with block linear matrix inequality (LMI) halfspace and
covariance upper-bound certificates, multivariate Gaussian chi-squared confidence coverage, and an
intersection lower bound for monotone events of mutually independent processes:

1. **Positive-semidefinite ellipsoids and affine transformations (`namespace Matrix`)**:
   - `Matrix.psdEllipsoid`: `{x | ∀ η, ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ}`, with
     `Matrix.psdEllipsoid_def`, `Matrix.mem_psdEllipsoid_iff`, `Matrix.center_mem_psdEllipsoid`,
     closedness (`Matrix.isClosed_psdEllipsoid`), measurability
     (`Matrix.measurableSet_psdEllipsoid`), and compactness (`Matrix.isCompact_psdEllipsoid`).
   - Rectangular and square-root generator images (`Matrix.psdEllipsoid_eq_image_mul_transpose`,
     `Matrix.psdEllipsoid_eq_image_sqrt`), bridges to `Matrix.factorizedEllipsoid` and
     `Matrix.quadraticEllipsoid` (`Matrix.psdEllipsoid_eq_factorizedEllipsoid`,
     `Matrix.psdEllipsoid_eq_quadraticEllipsoid`), and rectangular affine image invariance
     (`Matrix.image_affine_psdEllipsoid`).
2. **Halfspace containment and covariance upper-bound LMIs (`namespace Matrix`)**:
   - Exact halfspace containment `Matrix.psdEllipsoid_subset_halfspace_iff`.
   - Inverse-free `(1 + m) × (1 + m)` block-PSD halfspace certificate
     `Matrix.psdEllipsoid_smul_subset_halfspace_of_block_posSemidef` (valid for possibly singular
     `W` and boundary slack `b - ⟪a, c⟫_ℝ = 0`).
   - Block-PSD covariance upper-bound Schur inequality and trace bound
     `Matrix.posSemidef_sub_of_fromBlocks_posSemidef`.
3. **Gaussian confidence ellipsoids and positive association (`namespace ProbabilityTheory`)**:
   - Nonnegativity of chi-squared quantiles (`ProbabilityTheory.chiSquaredMeasure_quantile_nonneg`)
     and multivariate Gaussian confidence ellipsoid coverage
     (`ProbabilityTheory.measureReal_psdEllipsoid_ge_of_hasLaw_multivariateGaussian`,
     `ProbabilityTheory.measureReal_affine_psdEllipsoid_ge`).
   - Product lower bound for intersections of monotone Boolean events of mutually independent
     random variables (`ProbabilityTheory.iIndepFun.measureReal_iInter_ge_prod_of_monotone`).
4. **Non-vacuity witnesses on `Fin 2`**:
   - Concrete witnesses `Matrix.exists_image_affine_psdEllipsoid_rect_fin_two`,
     `Matrix.exists_psdEllipsoid_smul_subset_halfspace_block_fin_two`,
     `Matrix.exists_posSemidef_sub_of_fromBlocks_fin_two`,
     `ProbabilityTheory.exists_measureReal_affine_psdEllipsoid_ge_fin_two`, and
     `ProbabilityTheory.exists_measureReal_iInter_ge_prod_of_monotone_fin_two`.

## Main declarations

- `Matrix.psdEllipsoid`, `Matrix.psdEllipsoid_def`, `Matrix.mem_psdEllipsoid_iff`,
  `Matrix.center_mem_psdEllipsoid`, `Matrix.isClosed_psdEllipsoid`,
  `Matrix.measurableSet_psdEllipsoid`, `Matrix.isCompact_psdEllipsoid`,
  `Matrix.psdEllipsoid_eq_image_mul_transpose`, `Matrix.psdEllipsoid_eq_image_sqrt`,
  `Matrix.psdEllipsoid_eq_factorizedEllipsoid`, `Matrix.psdEllipsoid_eq_quadraticEllipsoid`,
  `Matrix.image_affine_psdEllipsoid`.
- `Matrix.psdEllipsoid_subset_halfspace_iff`,
  `Matrix.psdEllipsoid_smul_subset_halfspace_of_block_posSemidef`,
  `Matrix.posSemidef_sub_of_fromBlocks_posSemidef`.
- `ProbabilityTheory.chiSquaredMeasure_quantile_nonneg`,
  `ProbabilityTheory.measureReal_psdEllipsoid_ge_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.measureReal_affine_psdEllipsoid_ge`,
  `ProbabilityTheory.iIndepFun.measureReal_iInter_ge_prod_of_monotone`.
- `Matrix.exists_image_affine_psdEllipsoid_rect_fin_two`,
  `Matrix.exists_psdEllipsoid_smul_subset_halfspace_block_fin_two`,
  `Matrix.exists_posSemidef_sub_of_fromBlocks_fin_two`,
  `ProbabilityTheory.exists_measureReal_affine_psdEllipsoid_ge_fin_two`,
  `ProbabilityTheory.exists_measureReal_iInter_ge_prod_of_monotone_fin_two`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### Positive-Semidefinite Ellipsoids, Generators, and Affine Transformations -/

section PsdEllipsoids

/-- The positive-semidefinite ellipsoid centered at `c : EuclideanSpace ℝ n` with shape matrix
`S : Matrix n n ℝ`, defined by its support-function inequality
`{x | ∀ η : EuclideanSpace ℝ n, ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ}`. -/
def psdEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) (S : Matrix n n ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | ∀ η : EuclideanSpace ℝ n, ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ}

/-- Definitional expansion of `Matrix.psdEllipsoid`. -/
lemma psdEllipsoid_def {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) (S : Matrix n n ℝ) :
    psdEllipsoid c S =
      {x | ∀ η : EuclideanSpace ℝ n, ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ} := by
  rfl

/-- Membership characterization for `Matrix.psdEllipsoid`. -/
@[simp, grind =]
lemma mem_psdEllipsoid_iff {n : Type*} [Fintype n] [DecidableEq n]
    {c x : EuclideanSpace ℝ n} {S : Matrix n n ℝ} :
    x ∈ psdEllipsoid c S ↔
      ∀ η : EuclideanSpace ℝ n, ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ := by
  rfl

/-- When `S` is positive semidefinite, the center `c` belongs to `Matrix.psdEllipsoid c S`. -/
theorem center_mem_psdEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    c ∈ psdEllipsoid c S := by
  rw [mem_psdEllipsoid_iff]
  intro η
  rw [sub_self, inner_zero_right, sq, mul_zero, inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg η.ofLp

/-- Every `Matrix.psdEllipsoid c S` is closed in `EuclideanSpace ℝ n`. -/
theorem isClosed_psdEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) (S : Matrix n n ℝ) :
    IsClosed (psdEllipsoid c S) := by
  have h_eq : psdEllipsoid c S =
      ⋂ η : EuclideanSpace ℝ n,
        {x : EuclideanSpace ℝ n | ⟪η, x - c⟫_ℝ ^ 2 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ} := by
    ext x
    simp [mem_psdEllipsoid_iff]
  rw [h_eq]
  refine isClosed_iInter fun η ↦ isClosed_le ?_ continuous_const
  exact (continuous_const.inner (continuous_id.sub continuous_const)).pow 2

/-- Every `Matrix.psdEllipsoid c S` is Borel measurable in `EuclideanSpace ℝ n`. -/
theorem measurableSet_psdEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) (S : Matrix n n ℝ) :
    MeasurableSet (psdEllipsoid c S) :=
  (isClosed_psdEllipsoid c S).measurableSet

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix n m ℝ) :
    Fᵀ.toEuclideanLin = F.toEuclideanLin.adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial F]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint F

private lemma inner_mul_transpose_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix n m ℝ) (η : EuclideanSpace ℝ n) :
    ⟪η, (F * Fᵀ).toEuclideanLin η⟫_ℝ = ‖F.toEuclideanLin.adjoint η‖ ^ 2 := by
  rw [Matrix.mul_toEuclideanLin_apply, toEuclideanLin_transpose_eq_adjoint,
    ← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Generator image representation of a positive-semidefinite ellipsoid: for any rectangular
matrix `F : Matrix n m ℝ`, `Matrix.psdEllipsoid c (F * Fᵀ)` is the image of the closed unit ball
in `EuclideanSpace ℝ m` under `z ↦ c + F.toEuclideanLin z`. -/
theorem psdEllipsoid_eq_image_mul_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (c : EuclideanSpace ℝ n) (F : Matrix n m ℝ) :
    psdEllipsoid c (F * Fᵀ) =
      (fun z : EuclideanSpace ℝ m ↦ c + F.toEuclideanLin z) '' Metric.closedBall 0 1 := by
  let T : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n := F.toEuclideanLin
  ext x
  rw [mem_psdEllipsoid_iff, Set.mem_image]
  constructor
  · intro hx
    have hbound : ∀ η : EuclideanSpace ℝ n, |⟪η, x - c⟫_ℝ| ≤ ‖T.adjoint η‖ := by
      intro η
      have hsq : ⟪η, x - c⟫_ℝ ^ 2 ≤ ‖T.adjoint η‖ ^ 2 := by
        have h1 := hx η
        rwa [inner_mul_transpose_toEuclideanLin] at h1
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    let R : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range T.adjoint
    have hwd : ∀ η₁ η₂ : EuclideanSpace ℝ n,
        T.adjoint η₁ = T.adjoint η₂ → ⟪η₁, x - c⟫_ℝ = ⟪η₂, x - c⟫_ℝ := by
      intro η₁ η₂ hη
      have h0 : |⟪η₁ - η₂, x - c⟫_ℝ| ≤ 0 := by
        simpa [map_sub, hη] using hbound (η₁ - η₂)
      have hsub0 : ⟪η₁ - η₂, x - c⟫_ℝ = 0 :=
        abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      rw [inner_sub_left, sub_eq_zero] at hsub0
      exact hsub0
    let φ₀ : R →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ⟪y.2.choose, x - c⟫_ℝ
        map_add' := fun y₁ y₂ ↦ by
          have hsum : T.adjoint (y₁ + y₂).2.choose = T.adjoint (y₁.2.choose + y₂.2.choose) := by
            rw [map_add, y₁.2.choose_spec, y₂.2.choose_spec]
            exact (y₁ + y₂).2.choose_spec
          rw [hwd _ _ hsum, inner_add_left]
        map_smul' := fun r y ↦ by
          have hsmul : T.adjoint (r • y).2.choose = T.adjoint (r • y.2.choose) := by
            rw [map_smul, y.2.choose_spec]
            exact (r • y).2.choose_spec
          rw [hwd _ _ hsmul, inner_smul_left]
          simp }
    let φ : StrongDual ℝ R := φ₀.toContinuousLinearMap
    have hφ_norm : ‖φ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun y ↦ ?_
      rw [one_mul, Real.norm_eq_abs]
      change |⟪y.2.choose, x - c⟫_ℝ| ≤ ‖(y : EuclideanSpace ℝ m)‖
      rw [congrArg norm y.2.choose_spec.symm]
      exact hbound y.2.choose
    let z₀ : R := (InnerProductSpace.toDual ℝ R).symm φ
    have hz₀_norm : ‖(z₀ : EuclideanSpace ℝ m)‖ ≤ 1 := by
      change ‖z₀‖ ≤ 1
      rwa [LinearIsometryEquiv.norm_map]
    refine ⟨(z₀ : EuclideanSpace ℝ m), mem_closedBall_zero_iff.mpr hz₀_norm, ?_⟩
    have hinner : ∀ η : EuclideanSpace ℝ n, ⟪η, T (z₀ : EuclideanSpace ℝ m) - (x - c)⟫_ℝ = 0 := by
      intro η
      let y : R := ⟨T.adjoint η, LinearMap.mem_range_self T.adjoint η⟩
      have hφy : φ y = ⟪η, x - c⟫_ℝ := hwd y.2.choose η y.2.choose_spec
      have hdual : φ y = ⟪T.adjoint η, (z₀ : EuclideanSpace ℝ m)⟫_ℝ := by
        have h1 : φ y = (InnerProductSpace.toDual ℝ R z₀) y := by
          simp [z₀]
        rw [h1, InnerProductSpace.toDual_apply_apply]
        exact real_inner_comm y z₀
      rw [inner_sub_right, ← LinearMap.adjoint_inner_left, ← hdual, hφy, sub_self]
    have hzero := hinner (T (z₀ : EuclideanSpace ℝ m) - (x - c))
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero
    rw [hzero, add_sub_cancel]
  · rintro ⟨z, hz, rfl⟩ η
    rw [mem_closedBall_zero_iff] at hz
    rw [add_sub_cancel_left, ← LinearMap.adjoint_inner_left, inner_mul_transpose_toEuclideanLin]
    have hcs : |⟪T.adjoint η, z⟫_ℝ| ≤ ‖T.adjoint η‖ := by
      calc |⟪T.adjoint η, z⟫_ℝ|
          ≤ ‖T.adjoint η‖ * ‖z‖ := abs_real_inner_le_norm (T.adjoint η) z
        _ ≤ ‖T.adjoint η‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ = ‖T.adjoint η‖ := mul_one _
    rw [sq_le_sq, abs_norm]
    exact hcs

/-- Square-root generator image representation of a positive-semidefinite ellipsoid: when
`S.PosSemidef`, `Matrix.psdEllipsoid c S` is the image of the closed unit ball under
`z ↦ c + (CFC.sqrt S).toEuclideanLin z`. -/
theorem psdEllipsoid_eq_image_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    psdEllipsoid c S =
      (fun z : EuclideanSpace ℝ n ↦ c + (CFC.sqrt S).toEuclideanLin z) ''
        Metric.closedBall 0 1 := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hmul : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
    rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  conv_lhs => rw [← hmul]
  exact psdEllipsoid_eq_image_mul_transpose c (CFC.sqrt S)

/-- Every positive-semidefinite ellipsoid `Matrix.psdEllipsoid c S` (`S.PosSemidef`) is compact. -/
theorem isCompact_psdEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    IsCompact (psdEllipsoid c S) := by
  rw [psdEllipsoid_eq_image_sqrt c hS]
  have hcont : Continuous (fun z : EuclideanSpace ℝ n ↦ c + (CFC.sqrt S).toEuclideanLin z) :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional (CFC.sqrt S).toEuclideanLin)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ n) 1).image hcont

/-- Bridge between `Matrix.psdEllipsoid` and `Matrix.factorizedEllipsoid`. -/
theorem psdEllipsoid_eq_factorizedEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) (E : Matrix n n ℝ) :
    psdEllipsoid c (E * Eᵀ) = factorizedEllipsoid c E := by
  rw [psdEllipsoid_eq_image_mul_transpose, factorizedEllipsoid_def]

/-- Bridge between `Matrix.psdEllipsoid` and `Matrix.quadraticEllipsoid` for positive-definite
shape matrices `S.PosDef`. -/
theorem psdEllipsoid_eq_quadraticEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) :
    psdEllipsoid c S = quadraticEllipsoid c S := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hmul : S = CFC.sqrt S * (CFC.sqrt S)ᵀ := by
    rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  rw [quadraticEllipsoid_eq_factorizedEllipsoid c hS hmul, ← psdEllipsoid_eq_factorizedEllipsoid,
    ← hmul]

/-- Rectangular affine transformation law for positive-semidefinite ellipsoids: for
`M : Matrix m n ℝ`, translation `v : EuclideanSpace ℝ m`, center `c : EuclideanSpace ℝ n`, and
positive-semidefinite `S : Matrix n n ℝ`,
`(fun x ↦ M.toEuclideanLin x + v) '' psdEllipsoid c S =
  psdEllipsoid (M.toEuclideanLin c + v) (M * S * Mᵀ)`. -/
theorem image_affine_psdEllipsoid {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (v : EuclideanSpace ℝ m)
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (fun x ↦ M.toEuclideanLin x + v) '' psdEllipsoid c S =
      psdEllipsoid (M.toEuclideanLin c + v) (M * S * Mᵀ) := by
  let R : Matrix n n ℝ := CFC.sqrt S
  have hsymm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hmul : (M * R) * (M * R)ᵀ = M * S * Mᵀ := by
    calc (M * R) * (M * R)ᵀ
        = M * (R * Rᵀ) * Mᵀ := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = M * S * Mᵀ := by rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [psdEllipsoid_eq_image_sqrt c hS, ← hmul, psdEllipsoid_eq_image_mul_transpose, Set.image_image]
  congr 1
  funext z
  rw [map_add, Matrix.mul_toEuclideanLin_apply]
  abel

end PsdEllipsoids

/-! ### Halfspace Containment and Covariance Upper-Bound LMIs -/

section HalfspaceAndCovarianceLMI

/-- Exact halfspace containment characterization for a positive-semidefinite ellipsoid: for
`S.PosSemidef`, `Matrix.psdEllipsoid c S ⊆ {x | ⟪a, x⟫_ℝ ≤ b}` if and only if
`⟪a, c⟫_ℝ ≤ b` and `⟪a, S.toEuclideanLin a⟫_ℝ ≤ (b - ⟪a, c⟫_ℝ) ^ 2`. -/
theorem psdEllipsoid_subset_halfspace_iff {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (a c : EuclideanSpace ℝ n) (b : ℝ) :
    psdEllipsoid c S ⊆ {x | ⟪a, x⟫_ℝ ≤ b} ↔
      ⟪a, c⟫_ℝ ≤ b ∧ ⟪a, S.toEuclideanLin a⟫_ℝ ≤ (b - ⟪a, c⟫_ℝ) ^ 2 := by
  constructor
  · intro hsub
    have hac : ⟪a, c⟫_ℝ ≤ b := hsub (center_mem_psdEllipsoid c hS)
    refine ⟨hac, ?_⟩
    let w : EuclideanSpace ℝ n := (CFC.sqrt S).toEuclideanLin a
    have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hadj : (CFC.sqrt S).toEuclideanLin.adjoint a = w := by
      rw [← toEuclideanLin_transpose_eq_adjoint, hsymm]
    have hSw : ⟪a, S.toEuclideanLin a⟫_ℝ = ‖w‖ ^ 2 := by
      have hmul : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
        rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
      calc ⟪a, S.toEuclideanLin a⟫_ℝ
          = ⟪a, (CFC.sqrt S * (CFC.sqrt S)ᵀ).toEuclideanLin a⟫_ℝ := by rw [hmul]
        _ = ‖(CFC.sqrt S).toEuclideanLin.adjoint a‖ ^ 2 :=
              inner_mul_transpose_toEuclideanLin (CFC.sqrt S) a
        _ = ‖w‖ ^ 2 := by rw [hadj]
    rw [hSw]
    by_cases hw : w = 0
    · simp [hw, sq_nonneg]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let z : EuclideanSpace ℝ n := (‖w‖⁻¹) • w
      have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hx_mem : c + (CFC.sqrt S).toEuclideanLin z ∈ psdEllipsoid c S := by
        rw [psdEllipsoid_eq_image_sqrt c hS]
        exact Set.mem_image_of_mem _ hz_ball
      have hx_le : ⟪a, c + (CFC.sqrt S).toEuclideanLin z⟫_ℝ ≤ b := hsub hx_mem
      have hw_le : ‖w‖ ≤ b - ⟪a, c⟫_ℝ := by
        have h1 : ⟪a, (CFC.sqrt S).toEuclideanLin z⟫_ℝ = ‖w‖ := by
          rw [← LinearMap.adjoint_inner_left, hadj, inner_smul_right, real_inner_self_eq_norm_sq,
            sq, ← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul]
        rw [inner_add_right, h1] at hx_le
        linarith
      exact sq_le_sq' (by linarith) hw_le
  · rintro ⟨hac, hquad⟩ x hx
    rw [mem_psdEllipsoid_iff] at hx
    have hsq : ⟪a, x - c⟫_ℝ ^ 2 ≤ (b - ⟪a, c⟫_ℝ) ^ 2 := (hx a).trans hquad
    have hsub_le : ⟪a, x - c⟫_ℝ ≤ b - ⟪a, c⟫_ℝ :=
      (abs_le_of_sq_le_sq' hsq (sub_nonneg.mpr hac)).2
    rw [inner_sub_right] at hsub_le
    exact (sub_le_sub_iff_right ⟪a, c⟫_ℝ).mp hsub_le

private lemma dotProduct_fromBlocks_sumElim {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q p ℝ) (D : Matrix q q ℝ)
    (u : p → ℝ) (y : q → ℝ) :
    Sum.elim u y ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim u y =
      u ⬝ᵥ A *ᵥ u + u ⬝ᵥ B *ᵥ y + y ⬝ᵥ C *ᵥ u + y ⬝ᵥ D *ᵥ y := by
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Inverse-free `(1 + m) × (1 + m)` block-PSD halfspace certificate for scaled
positive-semidefinite ellipsoids: if the block matrix
`fromBlocks (Matrix.of fun (_ _ : Unit) ↦ b - ⟪a, c⟫_ℝ)
  (√γ • (replicateRow Unit a.ofLp * G * W))
  (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp))
  ((b - ⟪a, c⟫_ℝ) • W)`
is positive semidefinite (where `W.PosSemidef` and `0 ≤ γ`), then
`Matrix.psdEllipsoid c (γ • (G * W * Gᵀ)) ⊆ {x | ⟪a, x⟫_ℝ ≤ b}`. This holds even when `W` is
singular or `b - ⟪a, c⟫_ℝ = 0`. -/
theorem psdEllipsoid_smul_subset_halfspace_of_block_posSemidef
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m m ℝ} (hW : W.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix n m ℝ) (a c : EuclideanSpace ℝ n) (b : ℝ)
    (hLMI : (fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ b - ⟪a, c⟫_ℝ)
      (√γ • (replicateRow Unit a.ofLp * G * W))
      (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp))
      ((b - ⟪a, c⟫_ℝ) • W)).PosSemidef) :
    psdEllipsoid c (γ • (G * W * Gᵀ)) ⊆ {x | ⟪a, x⟫_ℝ ≤ b} := by
  have hGWG : (γ • (G * W * Gᵀ)).PosSemidef := by
    have h1 : (G * W * Gᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hW.mul_mul_conjTranspose_same G
    exact h1.smul hγ
  rw [psdEllipsoid_subset_halfspace_iff hGWG]
  let d : ℝ := b - ⟪a, c⟫_ℝ
  let v : m → ℝ := Gᵀ *ᵥ a.ofLp
  have hWsymm : Wᵀ = W := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hW.isHermitian.eq
  have hquad_ineq : ∀ (t : ℝ) (y : m → ℝ),
      0 ≤ d * t ^ 2 + 2 * t * √γ * (v ⬝ᵥ W *ᵥ y) + d * (y ⬝ᵥ W *ᵥ y) := by
    intro t y
    have hnonneg : 0 ≤ Sum.elim (fun _ : Unit ↦ t) y ⬝ᵥ
        fromBlocks
          (Matrix.of fun (_ _ : Unit) ↦ d)
          (√γ • (replicateRow Unit a.ofLp * G * W))
          (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp))
          (d • W) *ᵥ Sum.elim (fun _ : Unit ↦ t) y := by
      simpa only [star_trivial] using
        hLMI.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ t) y)
    rw [dotProduct_fromBlocks_sumElim] at hnonneg
    have h11 : (fun _ : Unit ↦ t) ⬝ᵥ (Matrix.of fun (_ _ : Unit) ↦ d) *ᵥ (fun _ : Unit ↦ t) =
        d * t ^ 2 := by
      simp [dotProduct, mulVec]
      ring
    have h12 : (fun _ : Unit ↦ t) ⬝ᵥ (√γ • (replicateRow Unit a.ofLp * G * W)) *ᵥ y =
        t * √γ * (v ⬝ᵥ W *ᵥ y) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hrow : (fun _ : Unit ↦ t) ⬝ᵥ (replicateRow Unit a.ofLp * G * W) *ᵥ y =
          t * (v ⬝ᵥ W *ᵥ y) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        have hr : ∀ w : n → ℝ,
            (fun _ : Unit ↦ t) ⬝ᵥ replicateRow Unit a.ofLp *ᵥ w = t * (a.ofLp ⬝ᵥ w) := by
          intro w
          simp [dotProduct, mulVec]
        rw [hr, dotProduct_mulVec, ← mulVec_transpose]
      rw [hrow]
      ring
    have h21 : y ⬝ᵥ (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp)) *ᵥ (fun _ : Unit ↦ t) =
        t * √γ * (v ⬝ᵥ W *ᵥ y) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hcol : replicateCol Unit a.ofLp *ᵥ (fun _ : Unit ↦ t) = t • a.ofLp := by
        ext i
        simp [mulVec, dotProduct, mul_comm]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hcol, mulVec_smul, mulVec_smul, hWsymm,
        dotProduct_smul, smul_eq_mul]
      have hsym : y ⬝ᵥ W *ᵥ v = v ⬝ᵥ W *ᵥ y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hWsymm, dotProduct_comm]
      rw [hsym]
      ring
    have h22 : y ⬝ᵥ (d • W) *ᵥ y = d * (y ⬝ᵥ W *ᵥ y) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h11, h12, h21, h22] at hnonneg
    linarith
  have hd_nonneg : 0 ≤ d := by
    have h := hquad_ineq 1 0
    simpa only [one_pow, mul_one, mulVec_zero, dotProduct_zero, mul_zero, add_zero] using h
  have hac : ⟪a, c⟫_ℝ ≤ b := sub_nonneg.mp hd_nonneg
  refine ⟨hac, ?_⟩
  have hinner_eq : ⟪a, (γ • (G * W * Gᵀ)).toEuclideanLin a⟫_ℝ = γ * (v ⬝ᵥ W *ᵥ v) := by
    rw [inner_toEuclideanLin_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hinner_eq]
  change γ * (v ⬝ᵥ W *ᵥ v) ≤ d ^ 2
  rcases hd_nonneg.eq_or_lt' with hd0 | hd_pos
  · have hzero : √γ * (v ⬝ᵥ W *ᵥ v) = 0 := by
      have h1 : 0 ≤ -2 * (√γ * (v ⬝ᵥ W *ᵥ v)) := by
        have h := hquad_ineq 1 (-v)
        simp only [hd0, zero_mul, one_pow, mul_one, zero_add, add_zero, mulVec_neg,
          dotProduct_neg] at h
        linarith
      have h2 : 0 ≤ 2 * (√γ * (v ⬝ᵥ W *ᵥ v)) := by
        have h := hquad_ineq (-1) (-v)
        simp only [hd0, zero_mul, neg_sq, one_pow, mulVec_neg, dotProduct_neg, add_zero] at h
        linarith
      linarith
    have hγv : γ * (v ⬝ᵥ W *ᵥ v) = 0 := by
      calc γ * (v ⬝ᵥ W *ᵥ v)
          = √γ * √γ * (v ⬝ᵥ W *ᵥ v) := by rw [Real.mul_self_sqrt hγ]
        _ = √γ * (√γ * (v ⬝ᵥ W *ᵥ v)) := mul_assoc _ _ _
        _ = 0 := by rw [hzero, mul_zero]
    rw [hγv, hd0, sq, mul_zero]
  · have h := hquad_ineq 1 ((-(d⁻¹ * √γ)) • v)
    have hquad_vy : v ⬝ᵥ W *ᵥ ((-(d⁻¹ * √γ)) • v) = -(d⁻¹ * √γ) * (v ⬝ᵥ W *ᵥ v) := by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hquad_y : ((-(d⁻¹ * √γ)) • v) ⬝ᵥ W *ᵥ ((-(d⁻¹ * √γ)) • v) =
        (d⁻¹ * √γ) ^ 2 * (v ⬝ᵥ W *ᵥ v) := by
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hquad_vy, hquad_y, one_pow, mul_one] at h
    have hsq_γ : √γ * √γ = γ := Real.mul_self_sqrt hγ
    have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
    have hred : 0 ≤ d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v)) := by
      have hident :
          d + 2 * √γ * (-(d⁻¹ * √γ) * (v ⬝ᵥ W *ᵥ v)) +
            d * ((d⁻¹ * √γ) ^ 2 * (v ⬝ᵥ W *ᵥ v)) =
            d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v)) := by
        calc d + 2 * √γ * (-(d⁻¹ * √γ) * (v ⬝ᵥ W *ᵥ v)) +
              d * ((d⁻¹ * √γ) ^ 2 * (v ⬝ᵥ W *ᵥ v))
            = d - 2 * d⁻¹ * (√γ * √γ) * (v ⬝ᵥ W *ᵥ v) +
                (d * d⁻¹) * d⁻¹ * (√γ * √γ) * (v ⬝ᵥ W *ᵥ v) := by ring
          _ = d - 2 * d⁻¹ * γ * (v ⬝ᵥ W *ᵥ v) + 1 * d⁻¹ * γ * (v ⬝ᵥ W *ᵥ v) := by
                rw [hsq_γ, hd_inv]
          _ = d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v)) := by ring
      linarith
    have hmul_d : 0 ≤ d * (d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v))) :=
      mul_nonneg hd_pos.le hred
    have hident2 : d * (d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v))) = d ^ 2 - γ * (v ⬝ᵥ W *ᵥ v) := by
      calc d * (d - d⁻¹ * (γ * (v ⬝ᵥ W *ᵥ v)))
          = d ^ 2 - (d * d⁻¹) * (γ * (v ⬝ᵥ W *ᵥ v)) := by ring
        _ = d ^ 2 - γ * (v ⬝ᵥ W *ᵥ v) := by rw [hd_inv, one_mul]
    linarith

/-- Covariance upper-bound Schur inequality from a block positive-semidefinite matrix: if `S` and
`W` are symmetric and `fromBlocks S (E * W) (Wᵀ * Eᵀ) W` is positive semidefinite, then
`(S - E * W * Eᵀ).PosSemidef` and `Matrix.trace (E * W * Eᵀ) ≤ Matrix.trace S`. -/
theorem posSemidef_sub_of_fromBlocks_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {S : Matrix n n ℝ} {W : Matrix m m ℝ} (E : Matrix n m ℝ)
    (hS : S.IsSymm) (hW : W.IsSymm)
    (hLMI : (fromBlocks S (E * W) (Wᵀ * Eᵀ) W).PosSemidef) :
    (S - E * W * Eᵀ).PosSemidef ∧ Matrix.trace (E * W * Eᵀ) ≤ Matrix.trace S := by
  have hsymm_diff : (S - E * W * Eᵀ).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, hS.eq]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hW.eq, Matrix.mul_assoc]
  have hquad : ∀ u : n → ℝ, 0 ≤ star u ⬝ᵥ (S - E * W * Eᵀ) *ᵥ u := by
    intro u
    have hnonneg : 0 ≤ Sum.elim u (-(Eᵀ *ᵥ u)) ⬝ᵥ
        fromBlocks S (E * W) (Wᵀ * Eᵀ) W *ᵥ Sum.elim u (-(Eᵀ *ᵥ u)) := by
      simpa only [star_trivial] using
        hLMI.dotProduct_mulVec_nonneg (Sum.elim u (-(Eᵀ *ᵥ u)))
    rw [dotProduct_fromBlocks_sumElim] at hnonneg
    have hcancel : (Wᵀ * Eᵀ) *ᵥ u + W *ᵥ (-(Eᵀ *ᵥ u)) = 0 := by
      rw [← mulVec_mulVec, hW.eq, mulVec_neg, add_neg_cancel]
    have hfirst : S *ᵥ u + (E * W) *ᵥ (-(Eᵀ *ᵥ u)) = (S - E * W * Eᵀ) *ᵥ u := by
      rw [mulVec_neg, mulVec_mulVec, sub_mulVec, sub_eq_add_neg]
    have hrew : u ⬝ᵥ S *ᵥ u + u ⬝ᵥ (E * W) *ᵥ (-(Eᵀ *ᵥ u)) +
          (-(Eᵀ *ᵥ u)) ⬝ᵥ (Wᵀ * Eᵀ) *ᵥ u + (-(Eᵀ *ᵥ u)) ⬝ᵥ W *ᵥ (-(Eᵀ *ᵥ u)) =
        u ⬝ᵥ (S *ᵥ u + (E * W) *ᵥ (-(Eᵀ *ᵥ u))) +
          (-(Eᵀ *ᵥ u)) ⬝ᵥ ((Wᵀ * Eᵀ) *ᵥ u + W *ᵥ (-(Eᵀ *ᵥ u))) := by
      simp only [dotProduct_add]
      ring
    rw [hrew, hfirst, hcancel, dotProduct_zero, add_zero] at hnonneg
    simpa only [star_trivial] using hnonneg
  have hdiff : (S - E * W * Eᵀ).PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm_diff, hquad⟩
  refine ⟨hdiff, ?_⟩
  have htr : 0 ≤ Matrix.trace (S - E * W * Eᵀ) :=
    Finset.sum_nonneg fun i _ ↦ hdiff.diag_nonneg
  rw [Matrix.trace_sub] at htr
  linarith

end HalfspaceAndCovarianceLMI

end Matrix

/-! ### Gaussian Confidence Ellipsoids and Monotone Event Intersections -/

namespace ProbabilityTheory

section GaussianConfidence

/-- The lower `p`-quantile of the chi-squared distribution with `n : ℕ` degrees of freedom is
nonnegative for all `0 ≤ p < 1`. -/
theorem chiSquaredMeasure_quantile_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ (TauCeti.Probability.chiSquaredMeasure n).quantile p := by
  rcases hp0.eq_or_lt' with rfl | hp0'
  · rw [Measure.quantile_of_nonpos _ le_rfl]
  · have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
    exact ordConnected_Ici.quantile_mem
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure n) hp0' hp1

private lemma multivariateGaussian_eq_map_sqrt_basis {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) :
    multivariateGaussian μ S =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x ↦ μ + (CFC.sqrt S).toEuclideanLin
          (∑ i : Fin n, x i • EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : multivariateGaussian μ S =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun z ↦ μ + (CFC.sqrt S).toEuclideanLin z) := by
    rw [multivariateGaussian]
    rfl
  rw [h1, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map]
  · rfl
  · fun_prop
  · fun_prop

/-- **Multivariate Gaussian confidence ellipsoid coverage**: if `X` has multivariate Gaussian
distribution `N(μ, S)` with `S.PosSemidef`, then for every `p ∈ Set.Ioo 0 1`, the chi-squared
quantile `c = (chiSquaredMeasure n).quantile p` satisfies `0 ≤ c` and
`p ≤ P.real {ω | X ω ∈ Matrix.psdEllipsoid μ (c • S)}`. -/
theorem measureReal_psdEllipsoid_ge_of_hasLaw_multivariateGaussian {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ (TauCeti.Probability.chiSquaredMeasure n).quantile p ∧
      p ≤ P.real {ω | X ω ∈ Matrix.psdEllipsoid μ
        ((TauCeti.Probability.chiSquaredMeasure n).quantile p • S)} := by
  let c : ℝ := (TauCeti.Probability.chiSquaredMeasure n).quantile p
  have hc0 : 0 ≤ c := chiSquaredMeasure_quantile_nonneg n hp.1.le hp.2
  refine ⟨hc0, ?_⟩
  let E : Set (EuclideanSpace ℝ (Fin n)) := Matrix.psdEllipsoid μ (c • S)
  have hE_meas : MeasurableSet E := Matrix.measurableSet_psdEllipsoid μ (c • S)
  have hP_eq : P.real {ω | X ω ∈ E} = (multivariateGaussian μ S).real E := by
    change P.real (X ⁻¹' E) = (multivariateGaussian μ S).real E
    simp_rw [measureReal_def]
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hE_meas]
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ μ + (CFC.sqrt S).toEuclideanLin (∑ i : Fin n, x i • b i)
  have hφ_meas : Measurable φ := by fun_prop
  have hG_eq : (multivariateGaussian μ S).real E = ν.real (φ ⁻¹' E) := by
    simp_rw [measureReal_def]
    rw [multivariateGaussian_eq_map_sqrt_basis μ S,
      Measure.map_apply_of_aemeasurable hφ_meas.aemeasurable hE_meas]
  let S₀ : Set (Fin n → ℝ) := {x | ∑ i : Fin n, x i ^ 2 ≤ c}
  have hS₀_sub : S₀ ⊆ φ ⁻¹' E := by
    intro x hx
    rw [Set.mem_preimage, Matrix.mem_psdEllipsoid_iff]
    intro η
    let z : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, x i • b i
    have hz_norm_sq : ‖z‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      have hz_eq : z = WithLp.toLp 2 x := by
        ext i
        simp [z, b, Pi.single_apply]
      rw [hz_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hcs : ⟪η, (CFC.sqrt S).toEuclideanLin z⟫_ℝ ^ 2 ≤
        ⟪η, S.toEuclideanLin η⟫_ℝ * ‖z‖ ^ 2 := by
      have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
      have hadj : (CFC.sqrt S).toEuclideanLin.adjoint η = (CFC.sqrt S).toEuclideanLin η := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hsymm]
      have hS_norm : ‖(CFC.sqrt S).toEuclideanLin η‖ ^ 2 = ⟪η, S.toEuclideanLin η⟫_ℝ := by
        have hmul : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
          rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
        calc ‖(CFC.sqrt S).toEuclideanLin η‖ ^ 2
            = ‖(CFC.sqrt S).toEuclideanLin.adjoint η‖ ^ 2 := by rw [hadj]
          _ = ⟪η, (CFC.sqrt S * (CFC.sqrt S)ᵀ).toEuclideanLin η⟫_ℝ := by
                rw [Matrix.mul_toEuclideanLin_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
                  Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
                  real_inner_self_eq_norm_sq]
          _ = ⟪η, S.toEuclideanLin η⟫_ℝ := by rw [hmul]
      rw [← LinearMap.adjoint_inner_left, hadj, ← hS_norm, ← mul_pow, sq_le_sq,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm ((CFC.sqrt S).toEuclideanLin η) z
    have hηS : 0 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg η.ofLp
    calc ⟪η, φ x - μ⟫_ℝ ^ 2
        = ⟪η, (CFC.sqrt S).toEuclideanLin z⟫_ℝ ^ 2 := by
            simp only [φ, z, add_sub_cancel_left]
      _ ≤ ⟪η, S.toEuclideanLin η⟫_ℝ * ‖z‖ ^ 2 := hcs
      _ ≤ ⟪η, S.toEuclideanLin η⟫_ℝ * c := by
            rw [hz_norm_sq]
            exact mul_le_mul_of_nonneg_left hx hηS
      _ = ⟪η, (c • S).toEuclideanLin η⟫_ℝ := by
            rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, mul_comm]
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) ν :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw_sum :
      HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i ^ 2)
        (TauCeti.Probability.chiSquaredMeasure n) ν := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep fun i ↦
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hS₀_eq : ν.real S₀ = cdf (TauCeti.Probability.chiSquaredMeasure n) c := by
    have hpre : S₀ = (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i ^ 2) ⁻¹' Set.Iic c := rfl
    rw [hpre, cdf_eq_real]
    simp_rw [measureReal_def]
    rw [← hlaw_sum.map_eq,
      Measure.map_apply_of_aemeasurable hlaw_sum.aemeasurable measurableSet_Iic]
  have hcdf_le : p ≤ cdf (TauCeti.Probability.chiSquaredMeasure n) c :=
    Measure.le_cdf_quantile (TauCeti.Probability.chiSquaredMeasure n) hp.2
  rw [hP_eq, hG_eq]
  exact hcdf_le.trans (hS₀_eq ▸ measureReal_mono hS₀_sub)

/-- Affine specialization of
`ProbabilityTheory.measureReal_psdEllipsoid_ge_of_hasLaw_multivariateGaussian`:
if `Z` has centered multivariate Gaussian distribution `N(0, W)` with `W.PosSemidef`, then for any
rectangular matrix `G : Matrix (Fin n) (Fin m) ℝ`, center `μ : EuclideanSpace ℝ (Fin n)`, and
`p ∈ Set.Ioo 0 1`, `c = (chiSquaredMeasure n).quantile p` satisfies `0 ≤ c` and
`p ≤ P.real {ω | μ + G.toEuclideanLin (Z ω) ∈ Matrix.psdEllipsoid μ (c • (G * W * Gᵀ))}`. -/
theorem measureReal_affine_psdEllipsoid_ge {n m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 W) P)
    (G : Matrix (Fin n) (Fin m) ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ (TauCeti.Probability.chiSquaredMeasure n).quantile p ∧
      p ≤ P.real {ω | μ + G.toEuclideanLin (Z ω) ∈ Matrix.psdEllipsoid μ
        ((TauCeti.Probability.chiSquaredMeasure n).quantile p • (G * W * Gᵀ))} := by
  let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ μ + G.toEuclideanLin (Z ω)
  have hlawX : HasLaw X (multivariateGaussian μ (G * W * Gᵀ)) P := by
    have hmap :
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) W).map
          (fun z ↦ G.toEuclideanLin z + μ) =
          multivariateGaussian μ (G * W * Gᵀ) := by
      simpa only [map_zero, zero_add] using
        TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin m)) hW G μ
    have hX_eq : X = (fun z ↦ G.toEuclideanLin z + μ) ∘ Z := by
      ext ω
      simp [X, add_comm]
    rw [hX_eq, ← hmap]
    exact (hasLaw_map (by fun_prop)).comp hZ
  have hGWG : (G * W * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.mul_mul_conjTranspose_same G
  exact measureReal_psdEllipsoid_ge_of_hasLaw_multivariateGaussian hGWG hlawX hp

end GaussianConfidence

section MonotoneIntersection

private lemma mul_integral_le_integral_mul_of_cov_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hcov : 0 ≤ cov[U, V; P]) :
    (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) ≤ ∫ ω, U ω * V ω ∂P := by
  let mU : ℝ := ∫ ω, U ω ∂P
  let mV : ℝ := ∫ ω, V ω ∂P
  have hU1 : Integrable U P := hU.integrable one_le_two
  have hV1 : Integrable V P := hV.integrable one_le_two
  have hUV : Integrable (fun ω ↦ U ω * V ω) P := hU.integrable_mul hV
  have hUmV : Integrable (fun ω ↦ mU * V ω) P := hV1.const_mul mU
  have hmUV : Integrable (fun ω ↦ U ω * mV) P := hU1.mul_const mV
  have hexp : ∀ ω : Ω, (U ω - mU) * (V ω - mV) =
      U ω * V ω - mU * V ω - U ω * mV + mU * mV := fun _ ↦ by ring
  have hcov_eq : cov[U, V; P] = ∫ ω, U ω * V ω ∂P - mU * mV := by
    change ∫ ω, (U ω - mU) * (V ω - mV) ∂P = ∫ ω, U ω * V ω ∂P - mU * mV
    simp_rw [hexp]
    rw [integral_add, integral_sub, integral_sub hUV hUmV, integral_const_mul, integral_mul_const,
      integral_const, probReal_univ, one_smul]
    · change (∫ ω, U ω * V ω ∂P) - mU * mV - mU * mV + mU * mV =
        (∫ ω, U ω * V ω ∂P) - mU * mV
      ring
    · exact hUV.sub hUmV
    · exact hmUV
    · exact (hUV.sub hUmV).sub hmUV
    · exact integrable_const _
  linarith

/-- **Intersection lower bound for monotone events of mutually independent processes**: if
`B : Fin k → Ω → ℝ` is a mutually independent family of measurable random variables on a probability
space `(Ω, P)` and `f : Fin k → (Fin k → ℝ) → ℝ` are coordinatewise nondecreasing, measurable,
`{0, 1}`-valued functions, then
`∏ t : Fin k, P.real {ω | f t (fun i ↦ B i ω) = 1} ≤
  P.real (⋂ t : Fin k, {ω | f t (fun i ↦ B i ω) = 1})`. -/
theorem iIndepFun.measureReal_iInter_ge_prod_of_monotone {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin k → Ω → ℝ} (hB : iIndepFun B P) (hBm : ∀ i, Measurable (B i))
    (f : Fin k → (Fin k → ℝ) → ℝ) (hf_mono : ∀ t, Monotone (f t))
    (hf_meas : ∀ t, Measurable (f t)) (hf_bool : ∀ t x, f t x = 0 ∨ f t x = 1) :
    ∏ t : Fin k, P.real {ω | f t (fun i ↦ B i ω) = 1} ≤
      P.real (⋂ t : Fin k, {ω | f t (fun i ↦ B i ω) = 1}) := by
  have hPA : IsPosAssociated B P := hB.isPosAssociated fun i ↦ (hBm i).aemeasurable
  have hB_meas : Measurable (fun ω (i : Fin k) ↦ B i ω) := measurable_pi_iff.mpr hBm
  let Z : Fin k → Ω → ℝ := fun t ω ↦ f t (fun i ↦ B i ω)
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ (hf_meas t).comp hB_meas
  have hZ_bool : ∀ t ω, Z t ω = 0 ∨ Z t ω = 1 := fun t ω ↦ hf_bool t (fun i ↦ B i ω)
  have hZ_nonneg : ∀ t ω, 0 ≤ Z t ω := fun t ω ↦ by
    rcases hZ_bool t ω with h | h <;> simp [h]
  have hZ_memLp : ∀ t, MemLp (Z t) 2 P := fun t ↦
    MemLp.of_bound (hZ_meas t).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rcases hZ_bool t ω with h | h <;> simp [h])
  let g : ℕ → (Fin k → ℝ) → ℝ := fun m x ↦ ∏ t : Fin k, if (t : ℕ) < m then f t x else 1
  have hg_bool : ∀ m x, g m x = 0 ∨ g m x = 1 := by
    intro m x
    refine Finset.prod_induction (fun t : Fin k ↦ if (t : ℕ) < m then f t x else 1)
      (fun r ↦ r = 0 ∨ r = 1) (fun a b ha hb ↦ ?_) (Or.inr rfl) fun t _ ↦ ?_
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · split_ifs
      · exact hf_bool t x
      · exact Or.inr rfl
  have hg_mono : ∀ m, Monotone (g m) := by
    intro m x y hxy
    dsimp only [g]
    gcongr with t
    · intro t _
      split_ifs
      · rcases hf_bool t x with h | h <;> simp [h]
      · exact zero_le_one
    · split_ifs
      · exact hf_mono t hxy
      · exact le_rfl
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦
    Finset.measurable_prod (Finset.univ : Finset (Fin k)) fun t _ ↦ by
      split_ifs
      · exact hf_meas t
      · exact measurable_const
  have hg_memLp : ∀ m, MemLp (fun ω ↦ g m (fun i ↦ B i ω)) 2 P := fun m ↦
    MemLp.of_bound ((hg_meas m).comp hB_meas).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rcases hg_bool m (fun i ↦ B i ω) with h | h <;> simp [h])
  have hg_succ : ∀ (m : ℕ) (hm : m < k) (x : Fin k → ℝ),
      g (m + 1) x = g m x * f ⟨m, hm⟩ x := by
    intro m hm x
    let t₀ : Fin k := ⟨m, hm⟩
    have hsplit : ∀ t : Fin k,
        (if (t : ℕ) < m + 1 then f t x else 1) =
          (if (t : ℕ) < m then f t x else 1) * (if t = t₀ then f t x else 1) := by
      intro t
      by_cases ht : t = t₀
      · subst ht
        simp [t₀]
      · have hne : (t : ℕ) ≠ m := fun h ↦ ht (Fin.ext h)
        have hlt : (t : ℕ) < m + 1 ↔ (t : ℕ) < m := by omega
        simp [ht, hlt]
    simp_rw [g, hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hind : ∀ m : ℕ, m ≤ k →
      (∏ t : Fin k, if (t : ℕ) < m then ∫ ω, Z t ω ∂P else 1) ≤
        ∫ ω, g m (fun i ↦ B i ω) ∂P := by
    intro m hm
    induction m with
    | zero =>
      simp [g]
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      let t₀ : Fin k := ⟨m, hm_lt⟩
      have hprod_split :
          (∏ t : Fin k, if (t : ℕ) < m + 1 then ∫ ω, Z t ω ∂P else 1) =
            (∏ t : Fin k, if (t : ℕ) < m then ∫ ω, Z t ω ∂P else 1) *
              (∫ ω, Z t₀ ω ∂P) := by
        have hsplit : ∀ t : Fin k,
            (if (t : ℕ) < m + 1 then ∫ ω, Z t ω ∂P else 1) =
              (if (t : ℕ) < m then ∫ ω, Z t ω ∂P else 1) *
                (if t = t₀ then ∫ ω, Z t ω ∂P else 1) := by
          intro t
          by_cases ht : t = t₀
          · subst ht
            simp [t₀]
          · have hne : (t : ℕ) ≠ m := fun h ↦ ht (Fin.ext h)
            have hlt : (t : ℕ) < m + 1 ↔ (t : ℕ) < m := by omega
            simp [ht, hlt]
        simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hprod_split]
      have hZt₀_nonneg : 0 ≤ ∫ ω, Z t₀ ω ∂P := integral_nonneg (hZ_nonneg t₀)
      have hstep1 :
          (∏ t : Fin k, if (t : ℕ) < m then ∫ ω, Z t ω ∂P else 1) * (∫ ω, Z t₀ ω ∂P) ≤
            (∫ ω, g m (fun i ↦ B i ω) ∂P) * (∫ ω, Z t₀ ω ∂P) :=
        mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) hZt₀_nonneg
      have hcov : 0 ≤ cov[fun ω ↦ g m (fun i ↦ B i ω), Z t₀; P] :=
        hPA.covariance_comp_fintype_nonneg (hg_mono m) (hf_mono t₀) (hg_meas m) (hf_meas t₀)
          (hg_memLp m) (hZ_memLp t₀)
      have hstep2 :
          (∫ ω, g m (fun i ↦ B i ω) ∂P) * (∫ ω, Z t₀ ω ∂P) ≤
            ∫ ω, g m (fun i ↦ B i ω) * Z t₀ ω ∂P :=
        mul_integral_le_integral_mul_of_cov_nonneg (hg_memLp m) (hZ_memLp t₀) hcov
      have hg_eq : (fun ω ↦ g (m + 1) (fun i ↦ B i ω)) =
          fun ω ↦ g m (fun i ↦ B i ω) * Z t₀ ω := by
        ext ω
        exact hg_succ m hm_lt (fun i ↦ B i ω)
      rw [hg_eq]
      exact hstep1.trans hstep2
  have hind_k := hind k le_rfl
  have hLHS : (∏ t : Fin k, if (t : ℕ) < k then ∫ ω, Z t ω ∂P else 1) =
      ∏ t : Fin k, P.real {ω | Z t ω = 1} := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [ite_eq_left t.isLt]
    have hind_eq : Z t = ({ω | Z t ω = 1}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : Z t ω = 1
      · simp [hω]
      · have h0 : Z t ω = 0 := (hZ_bool t ω).resolve_right hω
        simp [h0]
    conv_lhs => rw [hind_eq]
    exact integral_indicator_one ((hZ_meas t) (measurableSet_singleton 1))
  have hRHS : (∫ ω, g k (fun i ↦ B i ω) ∂P) = P.real (⋂ t : Fin k, {ω | Z t ω = 1}) := by
    have hind_eq : ∀ ω, g k (fun i ↦ B i ω) =
        (⋂ t : Fin k, {ω | Z t ω = 1}).indicator (1 : Ω → ℝ) ω := by
      intro ω
      by_cases hω : ∀ t : Fin k, Z t ω = 1
      · have hmem : ω ∈ ⋂ t : Fin k, {ω | Z t ω = 1} := Set.mem_iInter.mpr hω
        simp [g, Z, hω, hmem]
      · have hnmem : ω ∉ ⋂ t : Fin k, {ω | Z t ω = 1} := fun h ↦ hω (Set.mem_iInter.mp h)
        push Not at hω
        obtain ⟨t₀, ht₀⟩ := hω
        have h0 : Z t₀ ω = 0 := (hZ_bool t₀ ω).resolve_right ht₀
        rw [Set.indicator_of_notMem hnmem]
        simp only [g, Fin.isLt, ite_true]
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) h0
    simp_rw [hind_eq]
    exact integral_indicator_one
      (MeasurableSet.iInter fun t ↦ (hZ_meas t) (measurableSet_singleton 1))
  rwa [hLHS, hRHS] at hind_k

end MonotoneIntersection

end ProbabilityTheory

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

namespace Matrix

section Witnesses

/-- Concrete `Fin 2` witness for `Matrix.image_affine_psdEllipsoid` under a rectangular map
`M : Matrix (Fin 1) (Fin 2) ℝ`: mapping the `Fin 2` ellipsoid centered at `(1, -1)` with shape
`diagonal ![4, 9]` by `![![1, 2]]` and translation `![3]` produces the `Fin 1` ellipsoid centered
at `![2]` with shape `![![40]]`. -/
theorem exists_image_affine_psdEllipsoid_rect_fin_two :
    ∃ (M : Matrix (Fin 1) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 1))
      (c : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosSemidef ∧
      (fun x ↦ M.toEuclideanLin x + v) '' psdEllipsoid c S =
        psdEllipsoid (WithLp.toLp 2 ![2]) (Matrix.of ![![40]]) ∧
      WithLp.toLp 2 ![2 + √40] ∈ psdEllipsoid (WithLp.toLp 2 ![2]) (Matrix.of ![![40]]) ∧
      WithLp.toLp 2 ![10] ∉ psdEllipsoid (WithLp.toLp 2 ![2]) (Matrix.of ![![40]]) := by
  let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
  have hS : S.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcenter : M.toEuclideanLin c + v = WithLp.toLp 2 ![2] := by
    ext i
    fin_cases i
    simp [M, c, v, toEuclideanLin, toLpLin_apply]
    norm_num
  have hshape : M * S * Mᵀ = Matrix.of ![![40]] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [M, S, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨M, v, c, S, hS, ?_, ?_, ?_⟩
  · rw [image_affine_psdEllipsoid M v c hS, hcenter, hshape]
  · rw [mem_psdEllipsoid_iff]
    intro η
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, toEuclideanLin,
      toLpLin_apply, mulVec, dotProduct]
    have hsq : 0 ≤ (40 : ℝ) := by norm_num
    nlinarith [Real.sq_sqrt hsq, sq_nonneg (η 0)]
  · rw [mem_psdEllipsoid_iff]
    push Not
    refine ⟨WithLp.toLp 2 ![1], ?_⟩
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, toEuclideanLin,
      toLpLin_apply, mulVec, dotProduct]
    norm_num

/-- Concrete `Fin 2` witness for `Matrix.psdEllipsoid_smul_subset_halfspace_of_block_posSemidef`
with singular `W = diagonal ![1, 0]`, `γ = 4`, `G = 1`, `a = (1, 0)`, `c = (1, 2)`, and `b = 3`
(attaining tight boundary slack `b - ⟪a, c⟫_ℝ = 2 = √(4 * 1)`). -/
theorem exists_psdEllipsoid_smul_subset_halfspace_block_fin_two :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
      (a c : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      W.PosSemidef ∧ 0 ≤ γ ∧
      (fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ b - ⟪a, c⟫_ℝ)
        (√γ • (replicateRow Unit a.ofLp * G * W))
        (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp))
        ((b - ⟪a, c⟫_ℝ) • W)).PosSemidef ∧
      psdEllipsoid c (γ • (G * W * Gᵀ)) ⊆ {x | ⟪a, x⟫_ℝ ≤ b} := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let γ : ℝ := 4
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let b : ℝ := 3
  have hW : W.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hγ : (0 : ℝ) ≤ γ := by norm_num
  have hLMI : (fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ b - ⟪a, c⟫_ℝ)
      (√γ • (replicateRow Unit a.ofLp * G * W))
      (√γ • (Wᵀ * Gᵀ * replicateCol Unit a.ofLp))
      ((b - ⟪a, c⟫_ℝ) • W)).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [isHermitian_iff_isSymm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [W, γ, G, a, c, b, fromBlocks, replicateRow, replicateCol, Matrix.mul_apply,
          Fin.sum_univ_two, PiLp.inner_apply]
    · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
        Fin.sum_univ_two, Fin.isValue, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, replicateRow_apply, replicateCol_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      simp only [W, γ, G, a, c, b, hsqrt4, Fin.isValue, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Matrix.transpose_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (z (Sum.inl ()) + z (Sum.inr 0))]
  exact ⟨W, γ, G, a, c, b, hW, hγ, hLMI,
    psdEllipsoid_smul_subset_halfspace_of_block_posSemidef hW hγ G a c b hLMI⟩

/-- Concrete `Fin 2` witness for `Matrix.posSemidef_sub_of_fromBlocks_posSemidef`: taking
`S = diagonal ![2, 5]`, `W = diagonal ![1, 1]`, and `E = diagonal ![1, 2]` satisfies the block PSD
condition with `S - E * W * Eᵀ = diagonal ![1, 1] ≽ 0` and `trace (E * W * Eᵀ) = 5 ≤ 7 = trace S`.
-/
theorem exists_posSemidef_sub_of_fromBlocks_fin_two :
    ∃ (S W E : Matrix (Fin 2) (Fin 2) ℝ),
      S.IsSymm ∧ W.IsSymm ∧
      (fromBlocks S (E * W) (Wᵀ * Eᵀ) W).PosSemidef ∧
      (S - E * W * Eᵀ).PosSemidef ∧ Matrix.trace (E * W * Eᵀ) ≤ Matrix.trace S := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hS : S.IsSymm := isSymm_diagonal _
  have hW : W.IsSymm := isSymm_diagonal _
  have hLMI : (fromBlocks S (E * W) (Wᵀ * Eᵀ) W).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [isHermitian_iff_isSymm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [S, W, E, fromBlocks]
    · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [S, W, E, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inl 0) + z (Sum.inr 0)),
        sq_nonneg (z (Sum.inl 1)), sq_nonneg (2 * z (Sum.inl 1) + z (Sum.inr 1))]
  have hres := posSemidef_sub_of_fromBlocks_posSemidef E hS hW hLMI
  exact ⟨S, W, E, hS, hW, hLMI, hres.1, hres.2⟩

end Witnesses

end Matrix

namespace ProbabilityTheory

section Witnesses

/-- Concrete `Fin 2` witness for `ProbabilityTheory.measureReal_affine_psdEllipsoid_ge` on
standard bivariate Gaussian `N(0, I₂)` with `p = 1 / 2`. -/
theorem exists_measureReal_affine_psdEllipsoid_ge_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Ω → EuclideanSpace ℝ (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2)),
      W.PosSemidef ∧ HasLaw Z (multivariateGaussian 0 W) P ∧
      0 ≤ (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 / 2) ∧
      (1 / 2 : ℝ) ≤ P.real {ω | μ + G.toEuclideanLin (Z ω) ∈ Matrix.psdEllipsoid μ
        ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 / 2) • (G * W * Gᵀ))} := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 W
  have hW : W.PosSemidef := by
    rw [show W = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from Matrix.diagonal_one.symm]
    exact Matrix.PosSemidef.diagonal fun _ ↦ zero_le_one
  have hZ : HasLaw id (multivariateGaussian 0 W) P := ⟨aemeasurable_id, Measure.map_id⟩
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hres := measureReal_affine_psdEllipsoid_ge hW hZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 hp
  exact ⟨EuclideanSpace ℝ (Fin 2), inferInstance, P, id, W, 1, 0, hW, hZ, hres.1, hres.2⟩

/-- Concrete `Fin 2` witness for
`ProbabilityTheory.iIndepFun.measureReal_iInter_ge_prod_of_monotone`
using two independent standard Gaussian coordinates and monotone orthant indicators. -/
theorem exists_measureReal_iInter_ge_prod_of_monotone_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Fin 2 → Ω → ℝ) (f : Fin 2 → (Fin 2 → ℝ) → ℝ),
      iIndepFun B P ∧ (∀ i, Measurable (B i)) ∧
      (∀ t, Monotone (f t)) ∧ (∀ t, Measurable (f t)) ∧
      (∀ t x, f t x = 0 ∨ f t x = 1) ∧
      ∏ t : Fin 2, P.real {ω | f t (fun i ↦ B i ω) = 1} ≤
        P.real (⋂ t : Fin 2, {ω | f t (fun i ↦ B i ω) = 1}) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let B : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun t x ↦ if 0 ≤ x t then 1 else 0
  have hB : iIndepFun B P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hBm : ∀ i, Measurable (B i) := measurable_pi_apply
  have hf_mono : ∀ t, Monotone (f t) := by
    intro t x y hxy
    dsimp only [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact False.elim (hy (hx.trans (hxy t)))
    · exact zero_le_one
    · exact le_rfl
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦
    Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply t))
      measurable_const measurable_const
  have hf_bool : ∀ t x, f t x = 0 ∨ f t x = 1 := fun t x ↦ by
    dsimp only [f]
    split_ifs <;> simp
  exact ⟨Fin 2 → ℝ, inferInstance, P, inferInstance, B, f, hB, hBm, hf_mono, hf_meas, hf_bool,
    hB.measureReal_iInter_ge_prod_of_monotone hBm f hf_mono hf_meas hf_bool⟩

end Witnesses

end ProbabilityTheory
