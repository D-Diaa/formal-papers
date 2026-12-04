module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.Distributions.MonotonePushforward
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Complex Wishart Schur Complements, Gore–Heath–Paulraj Law, and Kac–Murdock–Szegő Matrices

Theory of row-independent complex Gaussian random matrices, orthogonal-projection Schur
complements for complex Gram matrices, the Gore–Heath–Paulraj (2002) Gamma law for the reciprocal
diagonal of an inverse complex Wishart matrix, and Kac–Murdock–Szegő exponential correlation
matrices:

1. **Row-independent complex Gaussian matrices**: `ProbabilityTheory.rowComplexGaussianMeasure`,
   probability measure instance, and right-multiplication covariance transport
   `ProbabilityTheory.hasLaw_mul_of_rowComplexGaussianMeasure`.
2. **Deterministic Schur complement**: `ProbabilityTheory.wishartDiagInvRecip` and the exact
   orthogonal-projection identity `ProbabilityTheory.wishartDiagInvRecip_conjTranspose_mul_self_eq`
   identifying `((Aᴴ * A)⁻¹ m m).re⁻¹` with the squared residual norm
   `‖col m - Submodule.starProjection S_m (col m)‖ ^ 2`.
3. **Gore–Heath–Paulraj Gamma law**:
   `ProbabilityTheory.hasLaw_wishartDiagInvRecip_of_rowComplexGaussian` establishing the
   `gammaMeasure (Nr - M + 1) (S⁻¹ m m).re` law, Erlang Lebesgue density, regularized lower
   incomplete gamma CDF, and reciprocal upper tail via `CFC.sqrt S` decorrelation, unitary basis
   alignment, orthonormal complement projection, and Tonelli integration.
4. **Kac–Murdock–Szegő exponential correlation matrices**: `ProbabilityTheory.kmsCorrMatrix`,
   explicit lower-triangular Cholesky factor `ProbabilityTheory.kmsCholeskyFactor`, positive
   definiteness `ProbabilityTheory.posDef_kmsCorrMatrix` on `|ρ| < 1`, explicit tridiagonal
   inverse `ProbabilityTheory.inv_kmsCorrMatrix` with boundary and interior diagonal formulas,
   and active non-vacuity and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.rowComplexGaussianMeasure`, `ProbabilityTheory.rowComplexGaussianMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_rowComplexGaussianMeasure`,
  `ProbabilityTheory.hasLaw_mul_of_rowComplexGaussianMeasure`.
- `ProbabilityTheory.wishartDiagInvRecip`, `ProbabilityTheory.wishartDiagInvRecip_def`,
  `ProbabilityTheory.posDef_conjTranspose_mul_self_iff_linearIndependent`,
  `ProbabilityTheory.wishartDiagInvRecip_conjTranspose_mul_self_eq`,
  `ProbabilityTheory.wishartDiagInvRecip_conjTranspose_mul_self_eq_of_posDef`.
- `ProbabilityTheory.hasLaw_wishartDiagInvRecip_of_rowComplexGaussian`.
- `ProbabilityTheory.kmsCorrMatrix`, `ProbabilityTheory.kmsCorrMatrix_def`,
  `ProbabilityTheory.kmsCorrMatrix_apply`, `ProbabilityTheory.kmsCholeskyFactor`,
  `ProbabilityTheory.posDef_kmsCorrMatrix`, `ProbabilityTheory.kmsCorrInvMatrix`,
  `ProbabilityTheory.inv_kmsCorrMatrix`, `ProbabilityTheory.re_inv_kmsCorrMatrix_finTwo`,
  `ProbabilityTheory.re_inv_kmsCorrMatrix_boundary`,
  `ProbabilityTheory.re_inv_kmsCorrMatrix_interior`,
  `ProbabilityTheory.re_inv_kmsCorrMatrix_interior_eq`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory Real Set WithLp
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Section 1: Row-Independent Complex Gaussian Random Matrices -/

private lemma measurable_matrixOf {m n : ℕ} :
    Measurable (Matrix.of : (Fin m → Fin n → ℂ) → Matrix (Fin m) (Fin n) ℂ) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Law of an `m × n` complex random matrix with independent rows distributed as
`TauCeti.Probability.properComplexGaussianMeasure 0 C`. -/
noncomputable def rowComplexGaussianMeasure (m : ℕ) {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) : Measure (Matrix (Fin m) (Fin n) ℂ) :=
  (Measure.pi fun _ : Fin m ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) C).map Matrix.of

/-- Definitional expansion of `rowComplexGaussianMeasure`. -/
theorem rowComplexGaussianMeasure_def (m : ℕ) {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    rowComplexGaussianMeasure m C =
      (Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) C).map Matrix.of :=
  rfl

/-- Every `rowComplexGaussianMeasure m C` is a Borel probability measure. -/
instance isProbabilityMeasure_rowComplexGaussianMeasure (m : ℕ) {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) : IsProbabilityMeasure (rowComplexGaussianMeasure m C) := by
  rw [rowComplexGaussianMeasure_def]
  infer_instance

/-- Right multiplication of a row-independent centered complex Gaussian matrix by `B`
transforms the row covariance `C` to `Bᵀ * C * (Bᵀ)ᴴ`. -/
theorem map_mul_rowComplexGaussianMeasure (m : ℕ) {n k : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) (B : Matrix (Fin n) (Fin k) ℂ) :
    (rowComplexGaussianMeasure m C).map (fun H ↦ H * B) =
      rowComplexGaussianMeasure m (Bᵀ * C * (Bᵀ)ᴴ) := by
  have hmul_meas : Measurable (fun H : Matrix (Fin m) (Fin n) ℂ ↦ H * B) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hrow_meas : Measurable (fun z : Fin n → ℂ ↦ Bᵀ *ᵥ z) := by
    rw [measurable_pi_iff]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
  rw [rowComplexGaussianMeasure_def, rowComplexGaussianMeasure_def,
    Measure.map_map hmul_meas measurable_matrixOf]
  have hcomp : (fun H : Matrix (Fin m) (Fin n) ℂ ↦ H * B) ∘ Matrix.of =
      Matrix.of ∘ (fun X : Fin m → Fin n → ℂ ↦ fun i ↦ Bᵀ *ᵥ X i) := by
    ext X i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hpi_meas : Measurable (fun X : Fin m → Fin n → ℂ ↦ fun i ↦ Bᵀ *ᵥ X i) :=
    measurable_pi_iff.mpr fun i ↦ hrow_meas.comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map measurable_matrixOf hpi_meas,
    Measure.pi_map_pi (f := fun _ : Fin m ↦ fun z : Fin n → ℂ ↦ Bᵀ *ᵥ z)
      (fun _ ↦ hrow_meas.aemeasurable)]
  congr 1
  congr 1
  funext i
  simpa using TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin n → ℂ) hC Bᵀ 0

/-- If `H` has law `rowComplexGaussianMeasure m ((σSq : ℂ) • 1)` (`0 ≤ σSq`) and `B` is an
`n × k` complex matrix, then `H * B` has law
`rowComplexGaussianMeasure m ((σSq : ℂ) • (Bᴴ * B)ᵀ)`. -/
theorem hasLaw_mul_of_rowComplexGaussianMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n k : ℕ} {H : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hH : HasLaw H (rowComplexGaussianMeasure m ((σSq : ℂ) • 1)) P) (hσ : 0 ≤ σSq)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    HasLaw (fun ω ↦ H ω * B) (rowComplexGaussianMeasure m ((σSq : ℂ) • (Bᴴ * B)ᵀ)) P := by
  have hC : ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    rw [show ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        σSq • (1 : Matrix (Fin n) (Fin n) ℂ) by ext i j; simp [Complex.real_smul]]
    exact Matrix.PosSemidef.one.smul hσ
  have hcov : Bᵀ * ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Bᵀ)ᴴ =
      (σSq : ℂ) • (Bᴴ * B)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hmap := map_mul_rowComplexGaussianMeasure m hC B
  rw [hcov] at hmap
  exact (HasLaw.mk (continuous_id.matrix_mul continuous_const).measurable.aemeasurable
    hmap).comp hH

/-! ### Section 2: Diagonal Inverse Reciprocal and Deterministic Schur Complement -/

/-- Reciprocal of the real part of the `(m, m)` entry of `Z⁻¹` (totalized to `0` when
`(Z⁻¹ m m).re = 0` or `Z` is singular). -/
noncomputable def wishartDiagInvRecip {M : ℕ} (Z : Matrix (Fin M) (Fin M) ℂ) (m : Fin M) : ℝ :=
  ((Z⁻¹ m m).re)⁻¹

/-- Definitional expansion of `wishartDiagInvRecip`. -/
theorem wishartDiagInvRecip_def {M : ℕ} (Z : Matrix (Fin M) (Fin M) ℂ) (m : Fin M) :
    wishartDiagInvRecip Z m = ((Z⁻¹ m m).re)⁻¹ :=
  rfl

/-- Borel measurability of `Z ↦ wishartDiagInvRecip Z m`. -/
@[fun_prop]
theorem measurable_wishartDiagInvRecip {M : ℕ} (m : Fin M) :
    Measurable (fun Z : Matrix (Fin M) (Fin M) ℂ ↦ wishartDiagInvRecip Z m) := by
  simp only [wishartDiagInvRecip_def]
  exact (Complex.continuous_re.measurable.comp
    (Matrix.measurable_apply.comp TauCeti.measurable_matrix_inv)).inv

private lemma gram_col_eq_conjTranspose_mul_self {Nr M : ℕ} (A : Matrix (Fin Nr) (Fin M) ℂ) :
    Matrix.gram ℂ (fun j : Fin M ↦ WithLp.toLp 2 (A.col j)) = Aᴴ * A := by
  ext i j
  simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.col_apply, RCLike.star_def]
  simp_rw [mul_comm]

/-- For any `Nr × M` complex matrix `A`, `Aᴴ * A` is positive definite if and only if the
columns of `A` are `ℂ`-linearly independent in `EuclideanSpace ℂ (Fin Nr)`. -/
theorem posDef_conjTranspose_mul_self_iff_linearIndependent {Nr M : ℕ}
    (A : Matrix (Fin Nr) (Fin M) ℂ) :
    (Aᴴ * A).PosDef ↔ LinearIndependent ℂ (fun j : Fin M ↦ WithLp.toLp 2 (A.col j)) := by
  rw [← gram_col_eq_conjTranspose_mul_self A, Matrix.posDef_gram_iff_linearIndependent]

/-- Linear independence of the columns of `A` in `EuclideanSpace ℂ (Fin Nr)` is equivalent to
linear independence of `A.col`. -/
theorem linearIndependent_euclideanSpace_col_iff {Nr M : ℕ} (A : Matrix (Fin Nr) (Fin M) ℂ) :
    LinearIndependent ℂ (fun j : Fin M ↦ WithLp.toLp 2 (A.col j)) ↔ LinearIndependent ℂ A.col := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin Nr → ℂ)).symm
  exact LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)

/-- Deterministic orthogonal-projection Schur complement identity: for
`A : Matrix (Fin Nr) (Fin M) ℂ` with `ℂ`-linearly independent columns and `m : Fin M`,
`0 < ((Aᴴ * A)⁻¹ m m).re` and
`wishartDiagInvRecip (Aᴴ * A) m = ‖col m - Submodule.starProjection S_m (col m)‖ ^ 2`, where
`S_m` is the `ℂ`-span of `{col j | j ≠ m}` in `EuclideanSpace ℂ (Fin Nr)`. -/
theorem wishartDiagInvRecip_conjTranspose_mul_self_eq {Nr M : ℕ}
    (A : Matrix (Fin Nr) (Fin M) ℂ)
    (hA : LinearIndependent ℂ (fun j : Fin M ↦ WithLp.toLp 2 (A.col j))) (m : Fin M) :
    let col : Fin M → EuclideanSpace ℂ (Fin Nr) := fun j ↦ WithLp.toLp 2 (A.col j)
    let S_m : Submodule ℂ (EuclideanSpace ℂ (Fin Nr)) := Submodule.span ℂ {col j | j ≠ m}
    0 < ((Aᴴ * A)⁻¹ m m).re ∧
      wishartDiagInvRecip (Aᴴ * A) m = ‖col m - Submodule.starProjection S_m (col m)‖ ^ 2 := by
  intro col S_m
  let P : Fin M → Prop := fun j ↦ j = m
  have hset : {col j | j ≠ m} = Set.range (fun j : {j : Fin M // ¬ P j} ↦ col j.1) := by
    ext x
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, hj, h⟩⟩
  have hSm_eq :
      S_m = Submodule.span ℂ (Set.range fun j : {j : Fin M // ¬ P j} ↦ col j.1) := by
    rw [← hset]
  set p : EuclideanSpace ℂ (Fin Nr) := Submodule.starProjection S_m (col m)
  set r : EuclideanSpace ℂ (Fin Nr) := col m - p
  have hp_mem : p ∈ S_m := Submodule.starProjection_apply_mem S_m (col m)
  rw [hSm_eq, Submodule.mem_span_range_iff_exists_fun] at hp_mem
  obtain ⟨c, hc⟩ := hp_mem
  let w : Fin M → ℂ := fun j ↦ if h : P j then 1 else -c ⟨j, h⟩
  have hw_comb : ∑ j : Fin M, w j • col j = r := by
    have hfst : (∑ j : {j : Fin M // P j}, w j.1 • col j.1) = col m := by
      rw [Fintype.sum_unique]
      have hdef : (default : {j : Fin M // P j}) = ⟨m, rfl⟩ := Subsingleton.elim _ _
      simp [hdef, w, P]
    have hsnd : (∑ j : {j : Fin M // ¬ P j}, w j.1 • col j.1) = -p := by
      have hneg : (∑ j : {j : Fin M // ¬ P j}, w j.1 • col j.1) =
          ∑ j : {j : Fin M // ¬ P j}, -(c j • col j.1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [w, j.2, neg_smul]
      rw [hneg, Finset.sum_neg_distrib, hc]
    have hsplit : (∑ j : Fin M, w j • col j) =
        (∑ j : {j : Fin M // P j}, w j.1 • col j.1) +
          (∑ j : {j : Fin M // ¬ P j}, w j.1 • col j.1) := by
      simpa using (Fintype.sum_subtype_add_sum_subtype P (fun j : Fin M ↦ w j • col j)).symm
    rw [hsplit, hfst, hsnd, ← sub_eq_add_neg]
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0] at hw_comb
    have hwm := Fintype.linearIndependent_iff.mp hA w hw_comb m
    simp [w, P] at hwm
  have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
  have hmulVec_w : A *ᵥ w = r.ofLp := by
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℂ (Fin Nr) ↦ v i) hw_comb
    simpa [Matrix.mulVec, dotProduct, col, Matrix.col_apply, mul_comm] using hi
  have hGram_w : (Aᴴ * A) *ᵥ w = ((‖r‖ ^ 2 : ℝ) : ℂ) • Pi.single m (1 : ℂ) := by
    ext k
    have hk_inner : ((Aᴴ * A) *ᵥ w) k = ⟪col k, r⟫_ℂ := by
      rw [← Matrix.mulVec_mulVec, hmulVec_w, PiLp.inner_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, col, Matrix.col_apply,
        RCLike.inner_apply, RCLike.star_def]
      simp_rw [mul_comm]
    rw [hk_inner]
    by_cases hkm : k = m
    · subst k
      have hp_orth : ⟪r, p⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero (col m) p
          (Submodule.starProjection_apply_mem S_m (col m))
      have hpr : ⟪p, r⟫_ℂ = 0 := by rw [← inner_conj_symm, hp_orth, map_zero]
      have hcol_split : col m = p + r := (add_sub_cancel p (col m)).symm
      rw [hcol_split, inner_add_left, hpr, zero_add, inner_self_eq_norm_sq_to_K]
      simp
    · have hk_mem : col k ∈ S_m := Submodule.subset_span ⟨k, hkm, rfl⟩
      have hrk : ⟪r, col k⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero (col m) (col k) hk_mem
      have hkr : ⟪col k, r⟫_ℂ = 0 := by rw [← inner_conj_symm, hrk, map_zero]
      simp [hkr, hkm]
  have hPos : (Aᴴ * A).PosDef := (posDef_conjTranspose_mul_self_iff_linearIndependent A).mpr hA
  have hUnit : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  have hinv_w : w = ((‖r‖ ^ 2 : ℝ) : ℂ) • ((Aᴴ * A)⁻¹ *ᵥ Pi.single m (1 : ℂ)) := by
    have h := congr_arg ((Aᴴ * A)⁻¹ *ᵥ ·) hGram_w
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact h
  have hwm_eq : (1 : ℂ) = ((‖r‖ ^ 2 : ℝ) : ℂ) * ((Aᴴ * A)⁻¹ m m) := by
    have h := congr_fun hinv_w m
    simpa [w, P, Matrix.mulVec_single] using h
  have hre_eq : (1 : ℝ) = ‖r‖ ^ 2 * ((Aᴴ * A)⁻¹ m m).re := by
    have h := congr_arg Complex.re hwm_eq
    rw [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h
    exact h
  have hre_val : ((Aᴴ * A)⁻¹ m m).re = (‖r‖ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hre_eq.symm
  refine ⟨by rw [hre_val]; exact inv_pos.mpr hr_pos, ?_⟩
  rw [wishartDiagInvRecip_def, hre_val, inv_inv]

/-- Positive-definite form of `wishartDiagInvRecip_conjTranspose_mul_self_eq`. -/
theorem wishartDiagInvRecip_conjTranspose_mul_self_eq_of_posDef {Nr M : ℕ}
    (A : Matrix (Fin Nr) (Fin M) ℂ) (hA : (Aᴴ * A).PosDef) (m : Fin M) :
    let col : Fin M → EuclideanSpace ℂ (Fin Nr) := fun j ↦ WithLp.toLp 2 (A.col j)
    let S_m : Submodule ℂ (EuclideanSpace ℂ (Fin Nr)) := Submodule.span ℂ {col j | j ≠ m}
    0 < ((Aᴴ * A)⁻¹ m m).re ∧
      wishartDiagInvRecip (Aᴴ * A) m = ‖col m - Submodule.starProjection S_m (col m)‖ ^ 2 :=
  wishartDiagInvRecip_conjTranspose_mul_self_eq A
    ((posDef_conjTranspose_mul_self_iff_linearIndependent A).mp hA) m

/-! ### Section 3: Gore–Heath–Paulraj Schur-Complement Gamma Law -/

private lemma inv_conj_of_isUnit {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ} (hS : IsUnit S)
    (W : Matrix (Fin M) (Fin M) ℂ) : (S * W * S)⁻¹ = S⁻¹ * W⁻¹ * S⁻¹ := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  by_cases hW : IsUnit W
  · have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
    refine Matrix.inv_eq_right_inv ?_
    calc (S * W * S) * (S⁻¹ * W⁻¹ * S⁻¹)
        = S * (W * (S * S⁻¹) * W⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (W * W⁻¹) * S⁻¹ := by rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
      _ = S * S⁻¹ := by rw [Matrix.mul_nonsing_inv W hWdet, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv S hSdet
  · have hWdet : W.det = 0 := by
      by_contra h0
      exact hW ((Matrix.isUnit_iff_isUnit_det W).mpr (Ne.isUnit h0))
    have hSWdet : (S * W * S).det = 0 := by simp [Matrix.det_mul, hWdet]
    rw [Matrix.inv_def, hSWdet, Ring.inverse_zero, zero_smul,
      Matrix.inv_def W, hWdet, Ring.inverse_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul]

private lemma exists_unitary_mulVec_single_eq {M : ℕ} (m : Fin M)
    {q : EuclideanSpace ℂ (Fin M)} (hq : ‖q‖ = 1) :
    ∃ Q : Matrix (Fin M) (Fin M) ℂ, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ Q *ᵥ Pi.single m 1 = q.ofLp := by
  have hv : Orthonormal ℂ (({m} : Set (Fin M)).domRestrict (fun _ : Fin M ↦ q)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by simp_all
    subst hij
    simp [hq]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = Fintype.card (Fin M) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let Q : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ b j i
  have hQQ : Qᴴ * Q = 1 := by
    ext j₁ j₂
    have hinner : (Qᴴ * Q) j₁ j₂ = ⟪b j₁, b j₂⟫_ℂ := by
      simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
      simp_rw [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j₁ j₂, Matrix.one_apply]
  have hdet1 : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQQ, Matrix.det_one]
  have hQdet : IsUnit Q.det := ⟨⟨Q.det, Qᴴ.det, mul_comm Q.det Qᴴ.det ▸ hdet1, hdet1⟩, rfl⟩
  have hQinv : Qᴴ = Q⁻¹ := by
    rw [← Matrix.mul_one Qᴴ, ← Matrix.mul_nonsing_inv Q hQdet, ← Matrix.mul_assoc, hQQ,
      Matrix.one_mul]
  refine ⟨Q, hQQ, ?_, ?_⟩
  · rw [hQinv, Matrix.mul_nonsing_inv Q hQdet]
  · ext i
    have hm := congr_arg (fun v : EuclideanSpace ℂ (Fin M) ↦ v i) (hb m (Set.mem_singleton m))
    simpa [Q, Matrix.mulVec_single] using hm

private lemma ae_notMem_span_properComplexGaussianMeasure {Nr k : ℕ} (hk : k < Nr)
    (v : Fin k → EuclideanSpace ℂ (Fin Nr)) :
    ∀ᵐ u ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1,
      WithLp.toLp 2 u ∉ Submodule.span ℂ (Set.range v) := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin Nr)) := Submodule.span ℂ (Set.range v)
  have hfin_lt : Module.finrank ℂ W < Module.finrank ℂ (EuclideanSpace ℂ (Fin Nr)) := by
    calc Module.finrank ℂ W
        ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
      _ ≤ (Finset.univ : Finset (Fin k)).card := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < Nr := hk
      _ = Module.finrank ℂ (EuclideanSpace ℂ (Fin Nr)) := (finrank_euclideanSpace_fin).symm
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hfin_lt
    exact lt_irrefl _ hfin_lt
  have hW_orth_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦
    hW_ne_top ((Submodule.orthogonal_eq_bot_iff).mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot
  let q : EuclideanSpace ℂ (Fin Nr) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hq_mem : q ∈ Wᗮ := Submodule.smul_mem Wᗮ _ hw_mem
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hq_inner : (star q.ofLp ⬝ᵥ (1 : Matrix (Fin Nr) (Fin Nr) ℂ) *ᵥ q.ofLp) = 1 := by
    have h1 : (star q.ofLp ⬝ᵥ (1 : Matrix (Fin Nr) (Fin Nr) ℂ) *ᵥ q.ofLp) = ⟪q, q⟫_ℂ := by
      simp only [dotProduct, Matrix.one_mulVec, PiLp.inner_apply, RCLike.inner_apply,
        Pi.star_apply, RCLike.star_def]
      simp_rw [mul_comm]
    rw [h1, inner_self_eq_norm_sq_to_K, hq_norm]
    simp
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ)
    (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
  let f : (Fin Nr → ℂ) → ℝ := fun u ↦ (star q.ofLp ⬝ᵥ u).re
  have hf_meas : Measurable f := by
    refine Complex.continuous_re.measurable.comp ?_
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hmap : μ.map f = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
    have h := TauCeti.Probability.map_re_dotProduct_properComplexGaussianMeasure
      (0 : Fin Nr → ℂ) q.ofLp Matrix.PosSemidef.one
    rw [hq_inner] at h
    have hval : ((1 : ℂ).re / 2).toNNReal = (2⁻¹ : ℝ≥0) := by ext; norm_num
    rw [hval] at h
    simpa [μ, f] using h
  have hnull : NullSingletonClass (gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by positivity)
  have hae_ne : ∀ᵐ u ∂μ, f u ≠ 0 := by
    have h0 : μ {a | ¬ f a ≠ 0} = 0 := by
      simp only [not_ne_iff]
      change μ (f ⁻¹' {0}) = 0
      rw [← Measure.map_apply hf_meas (measurableSet_singleton (0 : ℝ)), hmap, measure_singleton]
    exact ae_iff.mpr h0
  filter_upwards [hae_ne] with u hu hmem
  have huq : ⟪WithLp.toLp 2 u, q⟫_ℂ = 0 := (Submodule.mem_orthogonal W q).mp hq_mem _ hmem
  have hqu : ⟪q, WithLp.toLp 2 u⟫_ℂ = 0 := by rw [← inner_conj_symm, huq, map_zero]
  have hfu : f u = 0 := by
    have hdot : star q.ofLp ⬝ᵥ u = ⟪q, WithLp.toLp 2 u⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, RCLike.star_def]
      simp_rw [mul_comm]
    dsimp only [f]
    rw [hdot, hqu, Complex.zero_re]
  exact hu hfu

private lemma map_insertNth_pi_properComplexGaussianMeasure {Nr k : ℕ} (m : Fin (k + 1)) :
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1).prod
      (Measure.pi fun _ : Fin Nr ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k → ℂ) 1)).map
      (fun p : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) ↦ fun r ↦ m.insertNth (p.1 r) (p.2 r)) =
      Measure.pi fun _ : Fin Nr ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (k + 1) → ℂ) 1 := by
  let eRow : (Fin (k + 1) → ℂ) ≃ᵐ ℂ × (Fin k → ℂ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) m
  let eProd : (Fin Nr → ℂ × (Fin k → ℂ)) ≃ᵐ (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℂ (Fin k → ℂ) (Fin Nr)
  have h1 : TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1 =
      Measure.pi fun _ : Fin Nr ↦ stdComplexGaussianMeasure :=
    properComplexGaussianMeasure_zero_one_eq_pi (Fin Nr)
  have h2 : (fun _ : Fin Nr ↦ TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k → ℂ) 1) =
      (fun _ : Fin Nr ↦ Measure.pi fun _ : Fin k ↦ stdComplexGaussianMeasure) :=
    funext fun _ ↦ properComplexGaussianMeasure_zero_one_eq_pi (Fin k)
  have h3 : (fun _ : Fin Nr ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (k + 1) → ℂ) 1) =
      (fun _ : Fin Nr ↦ Measure.pi fun _ : Fin (k + 1) ↦ stdComplexGaussianMeasure) :=
    funext fun _ ↦ properComplexGaussianMeasure_zero_one_eq_pi (Fin (k + 1))
  rw [h1, h2, h3]
  have hmp1 := (measurePreserving_arrowProdEquivProdArrow ℂ (Fin k → ℂ) (Fin Nr)
    (fun _ ↦ stdComplexGaussianMeasure)
    (fun _ ↦ Measure.pi fun _ : Fin k ↦ stdComplexGaussianMeasure)).symm
  have hmp2_meas : Measurable (fun f : Fin Nr → ℂ × (Fin k → ℂ) ↦ fun r ↦ eRow.symm (f r)) :=
    measurable_pi_iff.mpr fun r ↦ eRow.symm.measurable.comp (measurable_pi_apply r)
  have hmp2_eq : (Measure.pi fun _ : Fin Nr ↦
      stdComplexGaussianMeasure.prod (Measure.pi fun _ : Fin k ↦ stdComplexGaussianMeasure)).map
      (fun f : Fin Nr → ℂ × (Fin k → ℂ) ↦ fun r ↦ eRow.symm (f r)) =
      Measure.pi fun _ : Fin Nr ↦
        Measure.pi fun _ : Fin (k + 1) ↦ stdComplexGaussianMeasure := by
    rw [Measure.pi_map_pi (f := fun _ : Fin Nr ↦ ⇑eRow.symm)
      (fun _ ↦ eRow.symm.measurable.aemeasurable)]
    congr 1
    funext r
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ stdComplexGaussianMeasure) m).symm.map_eq
  have hcomp : (fun p : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) ↦
      fun r ↦ m.insertNth (p.1 r) (p.2 r)) =
      (fun f : Fin Nr → ℂ × (Fin k → ℂ) ↦ fun r ↦ eRow.symm (f r)) ∘ eProd.symm := by
    ext ⟨u, V⟩ r j
    rfl
  rw [hcomp, ← Measure.map_map hmp2_meas hmp1.measurable, hmp1.map_eq, hmp2_eq]

private lemma linearIndependent_insertNth {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k : ℕ} (m : Fin (k + 1)) (u : E) (v : Fin k → E)
    (hv : LinearIndependent ℂ v) (hu : u ∉ Submodule.span ℂ (Set.range v)) :
    LinearIndependent ℂ (m.insertNth u v) := by
  have hcons := hv.finCons hu
  let e : Fin (k + 1) ≃ Fin (k + 1) :=
    { toFun := m.insertNth 0 Fin.succ
      invFun := Fin.cases m m.succAbove
      left_inv := fun i ↦ by refine m.succAboveCases (by simp) (fun j ↦ by simp) i
      right_inv := fun i ↦ by refine Fin.cases (by simp) (fun j ↦ by simp) i }
  have hcomp : m.insertNth u v = (Fin.cons u v) ∘ e := by
    ext i
    refine m.succAboveCases (by simp [e]) (fun j ↦ by simp [e]) i
  rw [hcomp]
  exact hcons.comp e e.injective

private lemma ae_linearIndependent_cols_pi_properComplexGaussianMeasure :
    ∀ (k Nr : ℕ), k ≤ Nr →
      ∀ᵐ V ∂(Measure.pi fun _ : Fin Nr ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k → ℂ) 1),
        LinearIndependent ℂ (fun j : Fin k ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))
  | 0, _, _ => ae_of_all _ fun _ ↦ linearIndependent_empty_type
  | k + 1, Nr, hk => by
    have hk_lt : k < Nr := hk
    have ih := ae_linearIndependent_cols_pi_properComplexGaussianMeasure k Nr (Nat.le_of_succ_le hk)
    let μ₁ : Measure (Fin Nr → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1
    let μ₂ : Measure (Fin Nr → Fin k → ℂ) :=
      Measure.pi fun _ : Fin Nr ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k → ℂ) 1
    let assemble : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) → (Fin Nr → Fin (k + 1) → ℂ) :=
      fun p r ↦ Fin.insertNth 0 (p.1 r) (p.2 r)
    have hassemble_meas : Measurable assemble := by
      rw [measurable_pi_iff]
      intro r
      rw [measurable_pi_iff]
      intro j
      refine Fin.cases ?_ ?_ j
      · exact (measurable_pi_apply r).comp measurable_fst
      · intro j'
        exact (measurable_pi_apply j').comp ((measurable_pi_apply r).comp measurable_snd)
    have hmap_eq : (μ₁.prod μ₂).map assemble =
        Measure.pi fun _ : Fin Nr ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (k + 1) → ℂ) 1 :=
      map_insertNth_pi_properComplexGaussianMeasure (Nr := Nr) (k := k) 0
    have hset_meas : MeasurableSet {V : Fin Nr → Fin (k + 1) → ℂ |
        LinearIndependent ℂ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))} := by
      have hdet_eq : {V : Fin Nr → Fin (k + 1) → ℂ |
          LinearIndependent ℂ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))} =
          {V : Fin Nr → Fin (k + 1) → ℂ |
            (Matrix.gram ℂ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))).det ≠
              0} := by
        ext V
        exact (Matrix.det_gram_ne_zero_iff_linearIndependent).symm
      rw [hdet_eq]
      have hof_cont : Continuous
          (Matrix.of : (Fin Nr → Fin (k + 1) → ℂ) → Matrix (Fin Nr) (Fin (k + 1)) ℂ) :=
        continuous_matrix fun r j ↦ (continuous_apply j).comp (continuous_apply r)
      have hdet_meas : Measurable fun V : Fin Nr → Fin (k + 1) → ℂ ↦
          (Matrix.gram ℂ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))).det := by
        simp_rw [show ∀ V : Fin Nr → Fin (k + 1) → ℂ,
            Matrix.gram ℂ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j)) =
              (Matrix.of V)ᴴ * Matrix.of V from
          fun V ↦ gram_col_eq_conjTranspose_mul_self (Matrix.of V)]
        exact (hof_cont.matrix_conjTranspose.matrix_mul hof_cont).matrix_det.measurable
      exact isOpen_ne.measurableSet.preimage hdet_meas
    rw [← hmap_eq, ae_map_iff hassemble_meas.aemeasurable hset_meas]
    have hae_prod : ∀ᵐ V : Fin Nr → Fin k → ℂ ∂μ₂, ∀ᵐ u : Fin Nr → ℂ ∂μ₁,
        LinearIndependent ℂ
          (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ assemble (u, V) r j)) := by
      filter_upwards [ih] with V hV
      filter_upwards [ae_notMem_span_properComplexGaussianMeasure hk_lt
        (fun j : Fin k ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))] with u hu
      have hli := hV.finCons hu
      have hfun : (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ assemble (u, V) r j)) =
          Fin.cons (WithLp.toLp 2 u) (fun j : Fin k ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j)) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · ext r
          simp [assemble]
        · intro j'
          ext r
          simp [assemble]
      rw [hfun]
      exact hli
    have hpre_meas : MeasurableSet {p : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) |
        LinearIndependent ℂ
          (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ assemble p r j))} :=
      hset_meas.preimage hassemble_meas
    rw [Measure.ae_prod_iff_ae_ae hpre_meas]
    exact (Measure.ae_ae_comm hpre_meas).mpr hae_prod

private lemma hasLaw_norm_sq_sub_starProjection_properComplexGaussianMeasure
    {Nr k : ℕ} (hk_lt : k < Nr) (V : Fin Nr → Fin k → ℂ)
    (hV : LinearIndependent ℂ (fun j : Fin k ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))) :
    let S_V : Submodule ℂ (EuclideanSpace ℂ (Fin Nr)) :=
      Submodule.span ℂ (Set.range fun j : Fin k ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j))
    HasLaw
      (fun u : Fin Nr → ℂ ↦ ‖WithLp.toLp 2 u - Submodule.starProjection S_V (WithLp.toLp 2 u)‖ ^ 2)
      (gammaMeasure ((Nr - k : ℕ) : ℝ) 1)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1) := by
  intro S_V
  have hdim : Module.finrank ℂ (↥(S_Vᗮ)) = Nr - k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S_V
    rw [finrank_span_eq_card hV, Fintype.card_fin, finrank_euclideanSpace_fin] at hadd
    omega
  let K := Nr - k
  have hK_pos : 0 < K := Nat.sub_pos_of_lt hk_lt
  have hne : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
  let b : OrthonormalBasis (Fin K) ℂ (↥(S_Vᗮ)) :=
    (stdOrthonormalBasis ℂ (↥(S_Vᗮ))).reindex (finCongr hdim)
  let E : Matrix (Fin Nr) (Fin K) ℂ := Matrix.of fun r a ↦ (b a : EuclideanSpace ℂ (Fin Nr)) r
  have hEE : Eᴴ * E = 1 := by
    ext a₁ a₂
    have hinner : (Eᴴ * E) a₁ a₂ = ⟪b a₁, b a₂⟫_ℂ := by
      simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
      simp_rw [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal a₁ a₂, Matrix.one_apply]
  have hproj_eq : ∀ u : Fin Nr → ℂ,
      ‖WithLp.toLp 2 u - Submodule.starProjection S_V (WithLp.toLp 2 u)‖ ^ 2 =
        ∑ a : Fin K, ‖(Eᴴ *ᵥ u) a‖ ^ 2 := by
    intro u
    set x : EuclideanSpace ℂ (Fin Nr) := WithLp.toLp 2 u
    have hx : x - S_V.starProjection x = S_Vᗮ.starProjection x :=
      (eq_sub_of_add_eq' (S_V.starProjection_add_starProjection_orthogonal x)).symm
    have hnorm : ‖S_Vᗮ.starProjection x‖ = ‖S_Vᗮ.orthogonalProjectionOnto x‖ := rfl
    rw [hx, hnorm, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    congr 1
    simp only [E, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, x]
    simp_rw [mul_comm]
  simp_rw [hproj_eq]
  have hAff_meas : Measurable (fun u : Fin Nr → ℂ ↦ Eᴴ *ᵥ u) := by
    rw [measurable_pi_iff]
    intro a
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply r)
  have hAff : HasLaw (fun u : Fin Nr → ℂ ↦ Eᴴ *ᵥ u)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1) := by
    refine ⟨hAff_meas.aemeasurable, ?_⟩
    have h := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin Nr → ℂ) Matrix.PosSemidef.one Eᴴ 0
    simpa [hEE] using h
  simpa [K] using hasLaw_mul_sum_norm_sq_properComplexGaussianMeasure hAff one_pos

private lemma hasLaw_wishartDiagInvRecip_conjTranspose_mul_self_std
    {Nr M : ℕ} (hM : 1 ≤ M) (hMNr : M ≤ Nr) (m : Fin M) :
    HasLaw (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ wishartDiagInvRecip (Uᴴ * U) m)
      (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) 1)
      (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hkNr : k ≤ Nr := Nat.le_of_succ_le hMNr
  have hdim_eq : Nr - (k + 1) + 1 = Nr - k := by omega
  rw [hdim_eq]
  let μ₁ : Measure (Fin Nr → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nr → ℂ) 1
  let μ₂ : Measure (Fin Nr → Fin k → ℂ) :=
    Measure.pi fun _ : Fin Nr ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin k → ℂ) 1
  let assemblePi : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) → Fin Nr → Fin (k + 1) → ℂ :=
    fun p r ↦ m.insertNth (p.1 r) (p.2 r)
  have hassemblePi_meas : Measurable assemblePi := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦ ?_
    refine m.succAboveCases ?_ ?_ j
    · have h : (fun p : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) ↦ assemblePi p r m) =
          fun p ↦ p.1 r := by ext p; simp [assemblePi]
      rw [h]; exact (measurable_pi_apply r).comp measurable_fst
    · intro j'
      have h : (fun p : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) ↦
          assemblePi p r (m.succAbove j')) = fun p ↦ p.2 r j' := by ext p; simp [assemblePi]
      rw [h]; exact (measurable_pi_apply j').comp ((measurable_pi_apply r).comp measurable_snd)
  have hassemble_meas : Measurable (Matrix.of ∘ assemblePi) :=
    measurable_matrixOf.comp hassemblePi_meas
  have hmap_row : (μ₁.prod μ₂).map (Matrix.of ∘ assemblePi) =
      rowComplexGaussianMeasure Nr (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
    have hmap_pi := map_insertNth_pi_properComplexGaussianMeasure (Nr := Nr) (k := k) m
    have hmm := Measure.map_map (μ := μ₁.prod μ₂) measurable_matrixOf hassemblePi_meas
    rw [rowComplexGaussianMeasure_def, ← hmap_pi]; exact hmm.symm
  let g : (Fin Nr → ℂ) × (Fin Nr → Fin k → ℂ) → ℝ :=
    fun p ↦ wishartDiagInvRecip (((Matrix.of ∘ assemblePi) p)ᴴ * (Matrix.of ∘ assemblePi) p) m
  have hg_meas : Measurable g :=
    (measurable_wishartDiagInvRecip m).comp
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable.comp
        hassemble_meas)
  have hcond_law : ∀ᵐ V ∂μ₂, HasLaw (fun u ↦ g (u, V)) (gammaMeasure ((Nr - k : ℕ) : ℝ) 1) μ₁ := by
    filter_upwards [ae_linearIndependent_cols_pi_properComplexGaussianMeasure k Nr hkNr] with V hV
    let vCol : Fin k → EuclideanSpace ℂ (Fin Nr) :=
      fun j ↦ WithLp.toLp 2 (fun r : Fin Nr ↦ V r j)
    let S_V : Submodule ℂ (EuclideanSpace ℂ (Fin Nr)) := Submodule.span ℂ (Set.range vCol)
    have hproj_law := hasLaw_norm_sq_sub_starProjection_properComplexGaussianMeasure hMNr V hV
    refine hproj_law.congr ?_
    filter_upwards [ae_notMem_span_properComplexGaussianMeasure hMNr vCol] with u hu
    have hcol_m : WithLp.toLp 2 (((Matrix.of ∘ assemblePi) (u, V)).col m) = WithLp.toLp 2 u := by
      ext r; simp [assemblePi, Matrix.col_apply]
    have hcol_succ : ∀ j : Fin k,
        WithLp.toLp 2 (((Matrix.of ∘ assemblePi) (u, V)).col (m.succAbove j)) = vCol j := by
      intro j; ext r; simp [assemblePi, Matrix.col_apply, vCol]
    have hli_all : LinearIndependent ℂ
        (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (((Matrix.of ∘ assemblePi) (u, V)).col j)) := by
      have h := linearIndependent_insertNth m (WithLp.toLp 2 u) vCol hV hu
      have hfun : (fun j : Fin (k + 1) ↦
          WithLp.toLp 2 (((Matrix.of ∘ assemblePi) (u, V)).col j)) =
          m.insertNth (WithLp.toLp 2 u) vCol := by
        funext j; refine m.succAboveCases ?_ ?_ j
        · rw [hcol_m]; simp
        · intro j'; rw [hcol_succ j']; simp
      rw [hfun]; exact h
    have hschur :=
      (wishartDiagInvRecip_conjTranspose_mul_self_eq ((Matrix.of ∘ assemblePi) (u, V)) hli_all m).2
    dsimp only at hschur
    have hspan_eq : Submodule.span ℂ
        {WithLp.toLp 2 (((Matrix.of ∘ assemblePi) (u, V)).col j) | j ≠ m} = S_V := by
      congr 1; ext x; constructor
      · rintro ⟨j, hj, rfl⟩; obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨j', (hcol_succ j').symm⟩
      · rintro ⟨j', rfl⟩; exact ⟨m.succAbove j', Fin.succAbove_ne m j', hcol_succ j'⟩
    dsimp only [g]; rw [hschur, hcol_m, hspan_eq]
  have hprod_law : HasLaw g (gammaMeasure ((Nr - k : ℕ) : ℝ) 1) (μ₁.prod μ₂) := by
    refine ⟨hg_meas.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hg_meas hs, Measure.prod_apply_symm (hg_meas hs)]
    have hcongr : (fun V ↦ μ₁ ((fun u ↦ (u, V)) ⁻¹' (g ⁻¹' s))) =ᵐ[μ₂]
        fun _ ↦ gammaMeasure ((Nr - k : ℕ) : ℝ) 1 s := by
      filter_upwards [hcond_law] with V hV
      have hu_meas : Measurable (fun u : Fin Nr → ℂ ↦ g (u, V)) :=
        hg_meas.comp (measurable_id.prodMk measurable_const)
      rw [← hV.map_eq, Measure.map_apply hu_meas hs]; rfl
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  have hgram_meas : Measurable
      (fun U : Matrix (Fin Nr) (Fin (k + 1)) ℂ ↦ wishartDiagInvRecip (Uᴴ * U) m) :=
    (measurable_wishartDiagInvRecip m).comp
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable
  refine ⟨hgram_meas.aemeasurable, ?_⟩
  rw [← hmap_row, Measure.map_map hgram_meas hassemble_meas]; exact hprod_law.map_eq

private lemma wishartDiagInvRecip_conj_eq {Nr M : ℕ} {σh : ℝ} (hσ : 0 < σh)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (m : Fin M)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQQ : Qᴴ * Q = 1) (hQQ' : Q * Qᴴ = 1)
    (hQm : Q *ᵥ Pi.single m 1 =
      (((√((S⁻¹ m m).re))⁻¹ : ℝ) : ℂ) • ((CFC.sqrt S)⁻¹ *ᵥ Pi.single m 1))
    (U : Matrix (Fin Nr) (Fin M) ℂ) :
    wishartDiagInvRecip ((σh ^ 2 : ℂ)⁻¹ • ((U * ((σh : ℂ) • CFC.sqrt S))ᴴ *
        (U * ((σh : ℂ) • CFC.sqrt S)))) m =
      ((S⁻¹ m m).re)⁻¹ * wishartDiagInvRecip ((U * Q)ᴴ * (U * Q)) m := by
  let β : ℝ := (S⁻¹ m m).re
  have hβ_pos : 0 < β := (Complex.pos_iff.mp (hS.inv.diag_pos (i := m))).1
  let C : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt S
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hC_unit : IsUnit C := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hCinv_herm : (C⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hC_herm.eq]
  have hQ_inv : Q⁻¹ = Qᴴ := Matrix.inv_eq_right_inv hQQ'
  have hQH_inv : (Qᴴ)⁻¹ = Q := Matrix.inv_eq_right_inv hQQ
  have hσ0 : (σh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hUR : (σh ^ 2 : ℂ)⁻¹ • ((U * ((σh : ℂ) • C))ᴴ * (U * ((σh : ℂ) • C))) =
      C * (Uᴴ * U) * C := by
    rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      RCLike.star_def, Complex.conj_ofReal, hC_herm.eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul]
    have hsc : (σh ^ 2 : ℂ)⁻¹ * (σh : ℂ) * (σh : ℂ) = 1 := by field_simp [hσ0]
    rw [hsc, one_smul]
    simp only [Matrix.mul_assoc]
  have hUQ_inv : ((U * Q)ᴴ * (U * Q))⁻¹ = Qᴴ * (Uᴴ * U)⁻¹ * Q := by
    rw [Matrix.conjTranspose_mul]
    calc (Qᴴ * Uᴴ * (U * Q))⁻¹
        = (Qᴴ * ((Uᴴ * U) * Q))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * (Uᴴ * U)⁻¹ * (Qᴴ)⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
      _ = Qᴴ * (Uᴴ * U)⁻¹ * Q := by rw [hQ_inv, hQH_inv]
  let v : Fin M → ℂ := C⁻¹ *ᵥ Pi.single m 1
  let q₀ : Fin M → ℂ := ((√β)⁻¹ : ℂ) • v
  have hdiag_eq : ((C * (Uᴴ * U) * C)⁻¹ m m) =
      (β : ℂ) * (((U * Q)ᴴ * (U * Q))⁻¹ m m) := by
    rw [inv_conj_of_isUnit hC_unit, hUQ_inv]
    have h1 : (C⁻¹ * (Uᴴ * U)⁻¹ * C⁻¹) m m = star v ⬝ᵥ ((Uᴴ * U)⁻¹ *ᵥ v) := by
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, v, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul,
        Finset.mul_sum, Pi.star_apply, RCLike.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hj := congr_fun (congr_fun hCinv_herm.eq m) j
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hj
      rw [hj]
      ring
    have h2 : (Qᴴ * (Uᴴ * U)⁻¹ * Q) m m = star q₀ ⬝ᵥ ((Uᴴ * U)⁻¹ *ᵥ q₀) := by
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
        Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hj : Q j m = q₀ j := by simpa [q₀, v, C, β] using congr_fun hQm j
      have hl : Q l m = q₀ l := by simpa [q₀, v, C, β] using congr_fun hQm l
      change star (Q j m) * (Uᴴ * U)⁻¹ j l * Q l m = star (q₀ j) * ((Uᴴ * U)⁻¹ j l * q₀ l)
      rw [hj, hl]
      ring
    have hv_q₀ : v = (√β : ℂ) • q₀ := by
      ext j
      have hrt : (√β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ_pos).ne'
      simp only [q₀, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hrt, one_mul]
    rw [h1, h2, hv_q₀, star_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hβ_pos.le]
  change wishartDiagInvRecip ((σh ^ 2 : ℂ)⁻¹ • ((U * ((σh : ℂ) • C))ᴴ *
    (U * ((σh : ℂ) • C)))) m = β⁻¹ * wishartDiagInvRecip ((U * Q)ᴴ * (U * Q)) m
  rw [hUR, wishartDiagInvRecip_def, wishartDiagInvRecip_def, hdiag_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_inv, mul_comm]

private lemma pdf_and_tails_of_hasLaw_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr M : ℕ} {β : ℝ} (hβ_pos : 0 < β) {Y : Ω → ℝ} {W : Ω → ℝ}
    (hYW : ∀ ω, Y ω = (W ω)⁻¹)
    (hLaw_W : HasLaw W (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β) P) :
    pdf W P =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioi 0)
        (fun x ↦ β * Real.exp (-x * β) / ((Nr - M).factorial : ℝ) *
          (β * x) ^ (Nr - M)) x)) ∧
    (∀ t : ℝ, P.real {ω | W ω ≤ t} =
      TauCeti.regularizedGamma ((Nr - M + 1 : ℕ) : ℝ) (β * t)) ∧
    (∀ t : ℝ, 0 < t → P.real {ω | t < Y ω} =
      TauCeti.regularizedGamma ((Nr - M + 1 : ℕ) : ℝ) (β / t)) := by
  have ha_pos : (0 : ℝ) < ((Nr - M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hpdf : pdf W P =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioi 0)
        (fun x ↦ β * Real.exp (-x * β) / ((Nr - M).factorial : ℝ) *
          (β * x) ^ (Nr - M)) x)) := by
    filter_upwards [TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure hLaw_W,
      (volume : Measure ℝ).ae_ne 0] with x hx hx0
    rw [hx, gammaPDF]
    rcases lt_or_gt_of_ne hx0 with hxlt | hxgt
    · rw [gammaPDFReal, ite_eq_right (not_le.mpr hxlt),
        Set.indicator_of_notMem (not_lt.mpr hxlt.le)]
    · rw [Set.indicator_of_mem hxgt, TauCeti.Probability.gammaPDFReal_nat_eq
        (k := Nr - M + 1) (by omega) hxgt.le, Nat.add_sub_cancel]
      congr 1
      have hpow : β ^ (Nr - M + 1) * x ^ (Nr - M) = β * (β * x) ^ (Nr - M) := by
        rw [pow_succ', mul_pow]; ring
      rw [div_mul_eq_mul_div, hpow]; ring_nf
  have hcdf : ∀ t : ℝ, P.real {ω | W ω ≤ t} =
      TauCeti.regularizedGamma ((Nr - M + 1 : ℕ) : ℝ) (β * t) :=
    TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure ha_pos hβ_pos hLaw_W
  refine ⟨hpdf, hcdf, fun t ht ↦ ?_⟩
  have hpre : {ω | t < Y ω} = {ω | 0 < W ω ∧ W ω < t⁻¹} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hy : 0 < Y ω := ht.trans h
      have hW : 0 < W ω := by rw [hYW ω] at hy; exact inv_pos.mp hy
      have h1 : (Y ω)⁻¹ < t⁻¹ := (inv_lt_inv₀ hy ht).mpr h
      rw [hYW ω, inv_inv] at h1
      exact ⟨hW, h1⟩
    · rintro ⟨h1, h2⟩
      rw [hYW ω]
      simpa using (inv_lt_inv₀ (inv_pos.mpr ht) h1).mpr h2
  rw [hpre, hLaw_W.measureReal_eq measurableSet_Ioo]
  have hIoc : (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β).real (Set.Ioo 0 t⁻¹) =
      (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β).real (Set.Ioc 0 t⁻¹) := by
    simp only [measureReal_def, gammaMeasure, withDensity_apply _ measurableSet_Ioo,
      withDensity_apply _ measurableSet_Ioc]
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  change (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β).real (Set.Ioo 0 t⁻¹) = _
  rw [hIoc, TauCeti.Probability.measureReal_Ioc_gammaMeasure ha_pos hβ_pos (inv_pos.mpr ht).le,
    mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero,
    div_eq_mul_inv]

/-- **Gore–Heath–Paulraj (2002) Schur-complement Gamma law**: if `1 ≤ M`, `M ≤ Nr`, `0 < σh`,
`S : Matrix (Fin M) (Fin M) ℂ` is positive definite, `B : Matrix (Fin Nt) (Fin M) ℂ` satisfies
`Bᴴ * B = S`, and `H` has law `rowComplexGaussianMeasure Nr (((σh ^ 2 : ℝ) : ℂ) • 1)`, then
setting `Z ω := (σh ^ 2 : ℂ)⁻¹ • ((H ω * B)ᴴ * (H ω * B))` and `β := (S⁻¹ m m).re`:
1. `0 < β`;
2. `wishartDiagInvRecip (Z ω) m` has law `gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β`;
3. `pdf (fun ω ↦ wishartDiagInvRecip (Z ω) m) P` agrees almost everywhere with the Erlang density
   `Set.indicator (Set.Ioi 0) (fun x ↦ β * Real.exp (-x * β) / (Nr - M)! * (β * x) ^ (Nr - M))`;
4. `P.real {ω | wishartDiagInvRecip (Z ω) m ≤ t} = TauCeti.regularizedGamma (Nr - M + 1) (β * t)`
   for all `t : ℝ`;
5. `P.real {ω | t < ((Z ω)⁻¹ m m).re} = TauCeti.regularizedGamma (Nr - M + 1) (β / t)` for all
   `0 < t`. -/
theorem hasLaw_wishartDiagInvRecip_of_rowComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Nr Nt M : ℕ}
    (hM : 1 ≤ M) (hMNr : M ≤ Nr) {σh : ℝ} (hσ : 0 < σh)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef)
    {B : Matrix (Fin Nt) (Fin M) ℂ} (hB : Bᴴ * B = S)
    {H : Ω → Matrix (Fin Nr) (Fin Nt) ℂ}
    (hH : HasLaw H (rowComplexGaussianMeasure Nr (((σh ^ 2 : ℝ) : ℂ) • 1)) P)
    (m : Fin M) :
    let Z : Ω → Matrix (Fin M) (Fin M) ℂ :=
      fun ω ↦ (σh ^ 2 : ℂ)⁻¹ • ((H ω * B)ᴴ * (H ω * B))
    let β : ℝ := (S⁻¹ m m).re
    0 < β ∧
      HasLaw (fun ω ↦ wishartDiagInvRecip (Z ω) m)
        (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β) P ∧
      pdf (fun ω ↦ wishartDiagInvRecip (Z ω) m) P =ᵐ[volume]
        (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioi 0)
          (fun x ↦ β * Real.exp (-x * β) / ((Nr - M).factorial : ℝ) *
            (β * x) ^ (Nr - M)) x)) ∧
      (∀ t : ℝ, P.real {ω | wishartDiagInvRecip (Z ω) m ≤ t} =
        TauCeti.regularizedGamma ((Nr - M + 1 : ℕ) : ℝ) (β * t)) ∧
      (∀ t : ℝ, 0 < t → P.real {ω | t < ((Z ω)⁻¹ m m).re} =
        TauCeti.regularizedGamma ((Nr - M + 1 : ℕ) : ℝ) (β / t)) := by
  intro Z β
  have hβ_pos : 0 < β := (Complex.pos_iff.mp (hS.inv.diag_pos (i := m))).1
  have hβ_eq_complex : (β : ℂ) = S⁻¹ m m := by
    have him : (S⁻¹ m m).im = 0 := by
      have h := congr_arg Complex.im (hS.inv.isHermitian.apply m m)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.ext rfl him.symm
  have hHB : HasLaw (fun ω ↦ H ω * B)
      (rowComplexGaussianMeasure Nr (((σh ^ 2 : ℝ) : ℂ) • Sᵀ)) P := by
    simpa [hB] using hasLaw_mul_of_rowComplexGaussianMeasure hH (sq_nonneg σh) B
  let C : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt S
  have hC_sq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hCinv_herm : (C⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hC_herm.eq]
  have hCinv_sq : C⁻¹ * C⁻¹ = S⁻¹ := by
    rw [← Matrix.mul_inv_rev, hC_sq]
  let v : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (C⁻¹ *ᵥ Pi.single m 1)
  have hv_norm_sq : ‖v‖ ^ 2 = β := by
    have hinner : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by simp
    have hdot : ⟪v, v⟫_ℂ = (C⁻¹ * C⁻¹) m m := by
      simp only [v, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congr_fun (congr_fun hCinv_herm.eq m) j
      simp only [Matrix.conjTranspose_apply] at hj
      rw [← RCLike.star_def, hj, mul_comm]
    rw [hdot, hCinv_sq, ← hβ_eq_complex] at hinner
    exact Complex.ofReal_injective hinner
  have hv_norm : ‖v‖ = √β := by
    rw [← hv_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  let q₀ : EuclideanSpace ℂ (Fin M) := ((√β)⁻¹ : ℂ) • v
  have hq₀_norm : ‖q₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg β), hv_norm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hβ_pos).ne']
  obtain ⟨Q, hQQ, hQQ', hQm⟩ := exists_unitary_mulVec_single_eq m hq₀_norm
  let R : Matrix (Fin M) (Fin M) ℂ := (σh : ℂ) • C
  have hR_cov : ((1 : ℝ) : ℂ) • (Rᴴ * R)ᵀ = ((σh ^ 2 : ℝ) : ℂ) • Sᵀ := by
    have hRR : Rᴴ * R = ((σh ^ 2 : ℝ) : ℂ) • S := by
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hC_herm.eq, hC_sq]
      norm_cast
      ring_nf
    rw [Complex.ofReal_one, one_smul, hRR, Matrix.transpose_smul]
  let ψ : Matrix (Fin Nr) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ :=
    fun X ↦ (σh ^ 2 : ℂ)⁻¹ • (Xᴴ * X)
  have hψ_meas : Measurable ψ :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable.const_smul
      ((σh ^ 2 : ℂ)⁻¹)
  have hU_mul_meas : Measurable (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ U * R) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hLaw_Z : HasLaw Z
      ((rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)).map
        (fun U ↦ ψ (U * R))) P := by
    have hU_mul : HasLaw (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ U * R)
        (rowComplexGaussianMeasure Nr (((σh ^ 2 : ℝ) : ℂ) • Sᵀ))
        (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      have hid : HasLaw (id : Matrix (Fin Nr) (Fin M) ℂ → Matrix (Fin Nr) (Fin M) ℂ)
          (rowComplexGaussianMeasure Nr (((1 : ℝ) : ℂ) • 1))
          (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) := by
        rw [Complex.ofReal_one, one_smul]
        exact HasLaw.id
      have hmul := hasLaw_mul_of_rowComplexGaussianMeasure hid zero_le_one R
      rw [hR_cov] at hmul
      exact hmul
    have hZ_eq : Z = ψ ∘ (fun ω ↦ H ω * B) := rfl
    rw [hZ_eq]
    have h1 := (HasLaw.mk hψ_meas.aemeasurable rfl).comp hHB
    rw [← hU_mul.map_eq, Measure.map_map hψ_meas hU_mul_meas] at h1
    exact h1
  have hLaw_W : HasLaw (fun ω ↦ wishartDiagInvRecip (Z ω) m)
      (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β) P := by
    have hU_Q : HasLaw (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ U * Q)
        (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ))
        (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      have hid : HasLaw (id : Matrix (Fin Nr) (Fin M) ℂ → Matrix (Fin Nr) (Fin M) ℂ)
          (rowComplexGaussianMeasure Nr (((1 : ℝ) : ℂ) • 1))
          (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) := by
        rw [Complex.ofReal_one, one_smul]
        exact HasLaw.id
      have hmul := hasLaw_mul_of_rowComplexGaussianMeasure hid zero_le_one Q
      simpa [hQQ] using hmul
    have hbase : HasLaw (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦
          wishartDiagInvRecip ((U * Q)ᴴ * (U * Q)) m)
        (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) 1)
        (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) :=
      (hasLaw_wishartDiagInvRecip_conjTranspose_mul_self_std hM hMNr m).comp hU_Q
    have hmap_scale : (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) 1).map (fun x ↦ β⁻¹ * x) =
        gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β := by
      simpa [one_div] using TauCeti.Probability.gammaMeasure_map_const_mul
        (a := ((Nr - M + 1 : ℕ) : ℝ)) (r := 1) (inv_pos.mpr hβ_pos)
    have hscaled : HasLaw (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦
          β⁻¹ * wishartDiagInvRecip ((U * Q)ᴴ * (U * Q)) m)
        (gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β)
        (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)) :=
      (HasLaw.mk (measurable_const_mul β⁻¹).aemeasurable hmap_scale).comp hbase
    have hQm' : Q *ᵥ Pi.single m 1 =
        (((√((S⁻¹ m m).re))⁻¹ : ℝ) : ℂ) • ((CFC.sqrt S)⁻¹ *ᵥ Pi.single m 1) := by
      simpa [q₀, v, C, β] using hQm
    have halg : (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦
          β⁻¹ * wishartDiagInvRecip ((U * Q)ᴴ * (U * Q)) m) =
        (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ wishartDiagInvRecip (ψ (U * R)) m) :=
      funext fun U ↦ (wishartDiagInvRecip_conj_eq hσ hS m hQQ hQQ' hQm' U).symm
    have hcomp1 := (HasLaw.mk (measurable_wishartDiagInvRecip m).aemeasurable rfl).comp hLaw_Z
    have hmap_fn : Measurable (fun U : Matrix (Fin Nr) (Fin M) ℂ ↦ ψ (U * R)) :=
      hψ_meas.comp hU_mul_meas
    have hmm := Measure.map_map
      (μ := rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ))
      (measurable_wishartDiagInvRecip m) hmap_fn
    have hmap_eq : ((rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)).map
        (fun U ↦ ψ (U * R))).map (fun M' ↦ wishartDiagInvRecip M' m) =
        gammaMeasure ((Nr - M + 1 : ℕ) : ℝ) β := by
      rw [hmm]
      change (rowComplexGaussianMeasure Nr (1 : Matrix (Fin M) (Fin M) ℂ)).map
        (fun U ↦ wishartDiagInvRecip (ψ (U * R)) m) = _
      rw [← halg]
      exact hscaled.map_eq
    rwa [hmap_eq] at hcomp1
  obtain ⟨hpdf, hcdf, htail⟩ := pdf_and_tails_of_hasLaw_gamma hβ_pos
    (Y := fun ω ↦ ((Z ω)⁻¹ m m).re) (fun ω ↦ (inv_inv (((Z ω)⁻¹ m m).re)).symm) hLaw_W
  exact ⟨hβ_pos, hLaw_W, hpdf, hcdf, htail⟩

/-! ### Section 4: Kac–Murdock–Szegő Exponential Correlation Matrix -/

/-- Kac–Murdock–Szegő exponential correlation matrix of size `n × n` with parameter `ρ`,
having `(i, j)` entry `ρ ^ |i - j|`. -/
def kmsCorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ ((ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ)

/-- Definitional expansion of `kmsCorrMatrix`. -/
theorem kmsCorrMatrix_def (n : ℕ) (ρ : ℝ) :
    kmsCorrMatrix n ρ =
      Matrix.of fun i j : Fin n ↦ ((ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `kmsCorrMatrix`. -/
@[simp, grind =]
theorem kmsCorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    kmsCorrMatrix n ρ i j = ((ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ) :=
  rfl

/-- `kmsCorrMatrix n ρ` is Hermitian for all `n` and `ρ`. -/
theorem isHermitian_kmsCorrMatrix (n : ℕ) (ρ : ℝ) : (kmsCorrMatrix n ρ).IsHermitian := by
  ext i j
  have habs : Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  simp [Matrix.conjTranspose_apply, habs]

/-- Explicit lower-triangular Cholesky factor `L` of `kmsCorrMatrix n ρ` for `|ρ| < 1`,
satisfying `L * Lᴴ = kmsCorrMatrix n ρ`. -/
noncomputable def kmsCholeskyFactor (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if (j : ℕ) = 0 then ((ρ ^ (i : ℕ) : ℝ) : ℂ)
    else if (j : ℕ) ≤ (i : ℕ) then ((√(1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ)
    else 0

/-- Definitional expansion of `kmsCholeskyFactor`. -/
theorem kmsCholeskyFactor_def (n : ℕ) (ρ : ℝ) :
    kmsCholeskyFactor n ρ = Matrix.of fun i j : Fin n ↦
      if (j : ℕ) = 0 then ((ρ ^ (i : ℕ) : ℝ) : ℂ)
      else if (j : ℕ) ≤ (i : ℕ) then ((√(1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ)
      else 0 :=
  rfl

/-- `kmsCholeskyFactor n ρ` is lower triangular. -/
theorem isLowerTriangular_kmsCholeskyFactor (n : ℕ) (ρ : ℝ) :
    (kmsCholeskyFactor n ρ).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  have hj0 : (j : ℕ) ≠ 0 := by omega
  have hji : ¬ ((j : ℕ) ≤ (i : ℕ)) := by omega
  simp only [kmsCholeskyFactor, Matrix.of_apply, hj0, ↓reduceIte, hji]

private lemma kmsCholeskyFactor_mul_conjTranspose_of_le {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {i k : Fin n} (hik : (i : ℕ) ≤ (k : ℕ)) :
    (kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ) i k = kmsCorrMatrix n ρ i k := by
  have hd_nonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  let term : ℕ → ℝ := fun j ↦
    if j = 0 then ρ ^ (i : ℕ) * ρ ^ (k : ℕ) else (1 - ρ ^ 2) * ρ ^ ((i : ℕ) + (k : ℕ) - 2 * j)
  have hsum_telescope : ∀ m : ℕ, m ≤ (i : ℕ) →
      ∑ j ∈ Finset.range (m + 1), term j = ρ ^ ((i : ℕ) + (k : ℕ) - 2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp [term, pow_add]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hterm : term (m + 1) = (1 - ρ ^ 2) * ρ ^ ((i : ℕ) + (k : ℕ) - 2 * (m + 1)) := by
        simp [term]
      have hexp : (i : ℕ) + (k : ℕ) - 2 * m = (i : ℕ) + (k : ℕ) - 2 * (m + 1) + 2 := by omega
      rw [hterm, hexp, pow_add]; ring
  have hmat_entry : (kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ) i k =
      ((∑ j ∈ Finset.range ((i : ℕ) + 1), term j : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    have hsplit : (∑ j : Fin n, kmsCholeskyFactor n ρ i j * (kmsCholeskyFactor n ρ)ᴴ j k) =
        ∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then ((term j : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : (j : ℕ) ≤ (i : ℕ)
      · rw [ite_eq_left hji]
        have hjk : (j : ℕ) ≤ (k : ℕ) := hji.trans hik
        by_cases hj0 : (j : ℕ) = 0
        · simp [kmsCholeskyFactor, hj0, term]
        · simp only [kmsCholeskyFactor, Matrix.conjTranspose_apply, Matrix.of_apply, hj0,
            ↓reduceIte, hji, hjk, RCLike.star_def, Complex.conj_ofReal, term]
          rw [← Complex.ofReal_mul]
          congr 1
          have hpow : ρ ^ ((i : ℕ) - (j : ℕ)) * ρ ^ ((k : ℕ) - (j : ℕ)) =
              ρ ^ ((i : ℕ) + (k : ℕ) - 2 * (j : ℕ)) := by
            rw [← pow_add]; congr 1; omega
          calc √(1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ)) *
                (√(1 - ρ ^ 2) * ρ ^ ((k : ℕ) - (j : ℕ)))
              = (√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) *
                  (ρ ^ ((i : ℕ) - (j : ℕ)) * ρ ^ ((k : ℕ) - (j : ℕ))) := by ring
            _ = (1 - ρ ^ 2) * ρ ^ ((i : ℕ) + (k : ℕ) - 2 * (j : ℕ)) := by
                rw [Real.mul_self_sqrt hd_nonneg, hpow]
      · have hij : i < j := Nat.lt_of_not_ge hji
        rw [ite_eq_right hji, isLowerTriangular_kmsCholeskyFactor n ρ hij, zero_mul]
    rw [hsplit]
    have hrange : (∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then ((term j : ℝ) : ℂ) else 0) =
        ∑ j ∈ Finset.range n, if j ≤ (i : ℕ) then ((term j : ℝ) : ℂ) else 0 :=
      Fin.sum_univ_eq_sum_range (α := ℂ)
        (fun m : ℕ ↦ if m ≤ (i : ℕ) then ((term m : ℝ) : ℂ) else 0) n
    rw [hrange]
    calc (∑ j ∈ Finset.range n, if j ≤ (i : ℕ) then ((term j : ℝ) : ℂ) else 0)
        = ∑ j ∈ Finset.range ((i : ℕ) + 1),
            if j ≤ (i : ℕ) then ((term j : ℝ) : ℂ) else 0 :=
          (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦
            ite_eq_right (by simp only [Finset.mem_range, not_lt] at hj; omega)).symm
      _ = ∑ j ∈ Finset.range ((i : ℕ) + 1), ((term j : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_left (by simp only [Finset.mem_range] at hj; omega)
      _ = ((∑ j ∈ Finset.range ((i : ℕ) + 1), term j : ℝ) : ℂ) :=
          (Complex.ofReal_sum _ _).symm
  rw [hmat_entry, hsum_telescope (i : ℕ) le_rfl, kmsCorrMatrix_apply]
  congr 2; omega

/-- Exact Cholesky factorization
`kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ = kmsCorrMatrix n ρ` for `|ρ| < 1`. -/
theorem kmsCholeskyFactor_mul_conjTranspose {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ = kmsCorrMatrix n ρ := by
  ext i k
  rcases le_total (i : ℕ) (k : ℕ) with hik | hki
  · exact kmsCholeskyFactor_mul_conjTranspose_of_le hρ hik
  · have h := congr_arg star (kmsCholeskyFactor_mul_conjTranspose_of_le hρ hki)
    have h1 : star ((kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ) k i) =
        (kmsCholeskyFactor n ρ * (kmsCholeskyFactor n ρ)ᴴ) i k := by
      simpa using congr_fun (congr_fun
        (Matrix.isHermitian_mul_conjTranspose_self (kmsCholeskyFactor n ρ)).eq i) k
    have h2 : star (kmsCorrMatrix n ρ k i) = kmsCorrMatrix n ρ i k := by
      simpa using congr_fun (congr_fun (isHermitian_kmsCorrMatrix n ρ).eq i) k
    rwa [h1, h2] at h

/-- The Kac–Murdock–Szegő matrix `kmsCorrMatrix n ρ` is positive definite for `|ρ| < 1`. -/
theorem posDef_kmsCorrMatrix (n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) : (kmsCorrMatrix n ρ).PosDef := by
  have hd_pos : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hdet : (kmsCholeskyFactor n ρ).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_kmsCholeskyFactor n ρ),
      Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi0 : (i : ℕ) = 0
    · simp [kmsCholeskyFactor, hi0]
    · simp [kmsCholeskyFactor, hi0, (Real.sqrt_pos.mpr hd_pos).ne']
  rw [← kmsCholeskyFactor_mul_conjTranspose hρ]
  exact Matrix.PosDef.mul_conjTranspose_self (kmsCholeskyFactor n ρ)
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)))

/-- Explicit tridiagonal inverse of `kmsCorrMatrix n ρ` for `1 ≤ n` and `|ρ| < 1`. -/
noncomputable def kmsCorrInvMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then
      if (i : ℕ) = 0 ∧ (i : ℕ) + 1 = n then (1 : ℂ)
      else if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ)
      else (((1 + ρ ^ 2) / (1 - ρ ^ 2) : ℝ) : ℂ)
    else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then
      (((-ρ / (1 - ρ ^ 2) : ℝ) : ℂ))
    else 0

/-- Definitional expansion of `kmsCorrInvMatrix`. -/
theorem kmsCorrInvMatrix_def (n : ℕ) (ρ : ℝ) :
    kmsCorrInvMatrix n ρ = Matrix.of fun i j : Fin n ↦
      if i = j then
        if (i : ℕ) = 0 ∧ (i : ℕ) + 1 = n then (1 : ℂ)
        else if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ)
        else (((1 + ρ ^ 2) / (1 - ρ ^ 2) : ℝ) : ℂ)
      else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then
        (((-ρ / (1 - ρ ^ 2) : ℝ) : ℂ))
      else 0 :=
  rfl

private lemma kmsCorrInvMatrix_mul_kmsCorrMatrix {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    kmsCorrInvMatrix n ρ * kmsCorrMatrix n ρ = 1 := by
  have hd_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  ext i k
  rw [Matrix.mul_apply]
  let d : ℝ := 1 - ρ ^ 2
  let f₀ : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
  let fL : Fin n → ℝ := fun j ↦
    if 0 < (i : ℕ) then
      d⁻¹ * ((if (j : ℕ) = (i : ℕ) then ρ ^ 2 else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then -ρ else 0))
    else 0
  let fR : Fin n → ℝ := fun j ↦
    if (i : ℕ) + 1 < n then
      d⁻¹ * ((if (j : ℕ) = (i : ℕ) then ρ ^ 2 else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then -ρ else 0))
    else 0
  have hentry : ∀ j : Fin n, kmsCorrInvMatrix n ρ i j = ((f₀ j + fL j + fR j : ℝ) : ℂ) := by
    intro j
    dsimp only [kmsCorrInvMatrix, Matrix.of_apply, f₀, fL, fR]
    by_cases hji : j = i
    · subst hji
      have hne1 : ¬ ((j : ℕ) + 1 = (j : ℕ)) := by omega
      have hne2 : ¬ ((j : ℕ) = (j : ℕ) + 1) := by omega
      simp only [↓reduceIte, hne1, hne2, add_zero]
      by_cases hi0 : (j : ℕ) = 0 <;> by_cases hin : (j : ℕ) + 1 = n
      · have h1 : ¬ (0 < (j : ℕ)) := by omega
        have h2 : ¬ ((j : ℕ) + 1 < n) := by omega
        rw [ite_eq_left ⟨hi0, hin⟩, ite_eq_right h1, ite_eq_right h2]; simp
      · have h1 : ¬ (0 < (j : ℕ)) := by omega
        have h2 : (j : ℕ) + 1 < n := by omega
        rw [ite_eq_right (fun h ↦ hin h.2), ite_eq_left (Or.inl hi0),
          ite_eq_right h1, ite_eq_left h2]
        congr 1; dsimp [d]; field_simp [hd_ne]; ring
      · have h1 : 0 < (j : ℕ) := by omega
        have h2 : ¬ ((j : ℕ) + 1 < n) := by omega
        rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_left (Or.inr hin),
          ite_eq_left h1, ite_eq_right h2]
        congr 1; dsimp [d]; field_simp [hd_ne]; ring
      · have h1 : 0 < (j : ℕ) := by omega
        have h2 : (j : ℕ) + 1 < n := by omega
        rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_right (not_or.mpr ⟨hi0, hin⟩),
          ite_eq_left h1, ite_eq_left h2]
        congr 1; dsimp [d]; field_simp [hd_ne]; ring
    · have hij : i ≠ j := Ne.symm hji
      have hne_nat : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
      simp only [hij, ↓reduceIte, hji, hne_nat, zero_add]
      by_cases habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1
      · rw [ite_eq_left habs]
        have hsplit : ((j : ℕ) + 1 = (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1) ∨
            ((j : ℕ) + 1 ≠ (i : ℕ) ∧ (j : ℕ) = (i : ℕ) + 1) := by omega
        rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 : 0 < (i : ℕ) := by omega
          rw [ite_eq_left hi0, ite_eq_left h1, ite_eq_right h2]
          simp [d, div_eq_inv_mul]
        · have hin : (i : ℕ) + 1 < n := by omega
          rw [ite_eq_right h1, ite_eq_left hin, ite_eq_left h2]
          simp [d, div_eq_inv_mul]
      · have h1 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
        have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [ite_eq_right habs, ite_eq_right h1, ite_eq_right h2]; simp
  let R : Fin n → ℝ := fun j ↦ ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ))
  have hsum_real : (∑ j : Fin n, kmsCorrInvMatrix n ρ i j * kmsCorrMatrix n ρ j k) =
      (((∑ j : Fin n, f₀ j * R j) + (∑ j : Fin n, fL j * R j) +
        (∑ j : Fin n, fR j * R j) : ℝ) : ℂ) := by
    simp_rw [hentry, kmsCorrMatrix_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1; simp_rw [add_mul, Finset.sum_add_distrib]; rfl
  have hs0 : (∑ j : Fin n, f₀ j * R j) = R i := by simp [f₀]
  have hsL : (∑ j : Fin n, fL j * R j) =
      if (k : ℕ) < (i : ℕ) then -(R i) else 0 := by
    by_cases hi0 : 0 < (i : ℕ)
    · let iPred : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hne_pred : iPred ≠ i := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [iPred] at this; omega
      have hL_eq : ∀ j : Fin n, fL j * R j =
          (if j = i then d⁻¹ * ρ ^ 2 * R i else 0) +
          (if j = iPred then d⁻¹ * (-ρ) * R iPred else 0) := by
        intro j
        have hj2 : (j : ℕ) + 1 = (i : ℕ) ↔ j = iPred := by rw [Fin.ext_iff]; dsimp [iPred]; omega
        change (if 0 < (i : ℕ) then d⁻¹ * ((if (j : ℕ) = (i : ℕ) then ρ ^ 2 else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then -ρ else 0)) else 0) * R j = _
        rw [ite_eq_left hi0]
        by_cases hji : j = i
        · subst hji
          have h1 : (j : ℕ) = (j : ℕ) := rfl
          have h2 : ¬ ((j : ℕ) + 1 = (j : ℕ)) := by omega
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_right hne_pred.symm]; ring
        · have h1 : ¬ ((j : ℕ) = (i : ℕ)) := fun h ↦ hji (Fin.ext h)
          by_cases hjP : j = iPred
          · have h2 : (j : ℕ) + 1 = (i : ℕ) := hj2.mpr hjP
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hji, ite_eq_left hjP, hjP]; ring
          · have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := fun h ↦ hjP (hj2.mp h)
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hji, ite_eq_right hjP]; ring
      simp_rw [hL_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hki : (k : ℕ) < (i : ℕ)
      · rw [ite_eq_left hki]
        have e1 : Int.natAbs ((i : ℤ) - (k : ℤ)) = ((i : ℕ) - (k : ℕ) - 1) + 1 := by omega
        have e2 : Int.natAbs ((iPred : ℤ) - (k : ℤ)) = (i : ℕ) - (k : ℕ) - 1 := by
          dsimp [iPred]; omega
        simp only [R, e1, e2, pow_succ]; dsimp [d]; field_simp [hd_ne]; ring
      · rw [ite_eq_right hki]
        have e1 : Int.natAbs ((i : ℤ) - (k : ℤ)) = (k : ℕ) - (i : ℕ) := by omega
        have e2 : Int.natAbs ((iPred : ℤ) - (k : ℤ)) = ((k : ℕ) - (i : ℕ)) + 1 := by
          dsimp [iPred]; omega
        simp only [R, e1, e2, pow_succ]; ring
    · have hki : ¬ ((k : ℕ) < (i : ℕ)) := by omega
      rw [ite_eq_right hki]
      have hfL0 : ∀ j : Fin n, fL j * R j = 0 := fun j ↦ by
        dsimp only [fL]; rw [ite_eq_right hi0, zero_mul]
      simp_rw [hfL0, Finset.sum_const_zero]
  have hsR : (∑ j : Fin n, fR j * R j) =
      if (i : ℕ) < (k : ℕ) then -(R i) else 0 := by
    by_cases hin : (i : ℕ) + 1 < n
    · let iSucc : Fin n := ⟨(i : ℕ) + 1, hin⟩
      have hne_succ : iSucc ≠ i := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [iSucc] at this; omega
      have hR_eq : ∀ j : Fin n, fR j * R j =
          (if j = i then d⁻¹ * ρ ^ 2 * R i else 0) +
          (if j = iSucc then d⁻¹ * (-ρ) * R iSucc else 0) := by
        intro j
        have hj2 : (j : ℕ) = (i : ℕ) + 1 ↔ j = iSucc := by rw [Fin.ext_iff]
        change (if (i : ℕ) + 1 < n then d⁻¹ * ((if (j : ℕ) = (i : ℕ) then ρ ^ 2 else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then -ρ else 0)) else 0) * R j = _
        rw [ite_eq_left hin]
        by_cases hji : j = i
        · subst hji
          have h1 : (j : ℕ) = (j : ℕ) := rfl
          have h2 : ¬ ((j : ℕ) = (j : ℕ) + 1) := by omega
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_right hne_succ.symm]; ring
        · have h1 : ¬ ((j : ℕ) = (i : ℕ)) := fun h ↦ hji (Fin.ext h)
          by_cases hjS : j = iSucc
          · have h2 : (j : ℕ) = (i : ℕ) + 1 := hj2.mpr hjS
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hji, ite_eq_left hjS, hjS]; ring
          · have h2 : ¬ ((j : ℕ) = (i : ℕ) + 1) := fun h ↦ hjS (hj2.mp h)
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hji, ite_eq_right hjS]; ring
      simp_rw [hR_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hik : (i : ℕ) < (k : ℕ)
      · rw [ite_eq_left hik]
        have e1 : Int.natAbs ((i : ℤ) - (k : ℤ)) = ((k : ℕ) - (i : ℕ) - 1) + 1 := by omega
        have e2 : Int.natAbs ((iSucc : ℤ) - (k : ℤ)) = (k : ℕ) - (i : ℕ) - 1 := by
          dsimp [iSucc]; omega
        simp only [R, e1, e2, pow_succ]; dsimp [d]; field_simp [hd_ne]; ring
      · rw [ite_eq_right hik]
        have e1 : Int.natAbs ((i : ℤ) - (k : ℤ)) = (i : ℕ) - (k : ℕ) := by omega
        have e2 : Int.natAbs ((iSucc : ℤ) - (k : ℤ)) = ((i : ℕ) - (k : ℕ)) + 1 := by
          dsimp [iSucc]; omega
        simp only [R, e1, e2, pow_succ]; ring
    · have hik : ¬ ((i : ℕ) < (k : ℕ)) := by omega
      rw [ite_eq_right hik]
      have hfR0 : ∀ j : Fin n, fR j * R j = 0 := fun j ↦ by
        dsimp only [fR]; rw [ite_eq_right hin, zero_mul]
      simp_rw [hfR0, Finset.sum_const_zero]
  rw [hsum_real, hs0, hsL, hsR]
  rcases lt_trichotomy (i : ℕ) (k : ℕ) with hik | hik | hki
  · have hne : i ≠ k := Fin.ne_of_lt hik
    have hnot : ¬ ((k : ℕ) < (i : ℕ)) := by omega
    rw [Matrix.one_apply_ne hne, ite_eq_right hnot, ite_eq_left hik]; simp
  · have heq : i = k := Fin.ext hik
    subst heq
    rw [Matrix.one_apply_eq, ite_eq_right (lt_irrefl _)]; simp [R]
  · have hne : i ≠ k := Fin.ne_of_gt hki
    have hnot : ¬ ((i : ℕ) < (k : ℕ)) := by omega
    rw [Matrix.one_apply_ne hne, ite_eq_left hki, ite_eq_right hnot]; simp

/-- Explicit tridiagonal inverse of `kmsCorrMatrix n ρ` for `1 ≤ n` and `|ρ| < 1`. -/
theorem inv_kmsCorrMatrix {n : ℕ} (_hn : 1 ≤ n) {ρ : ℝ} (hρ : |ρ| < 1) :
    (kmsCorrMatrix n ρ)⁻¹ = kmsCorrInvMatrix n ρ :=
  Matrix.inv_eq_left_inv (kmsCorrInvMatrix_mul_kmsCorrMatrix hρ)

/-- Diagonal entry of `(kmsCorrMatrix n ρ)⁻¹` at `n = 1`. -/
theorem re_inv_kmsCorrMatrix_one (ρ : ℝ) : ((kmsCorrMatrix 1 ρ)⁻¹ 0 0).re = 1 := by
  have h1 : kmsCorrMatrix 1 ρ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [kmsCorrMatrix]
  simp [h1]

/-- Diagonal entries of `(kmsCorrMatrix 2 ρ)⁻¹` equal `(1 - ρ ^ 2)⁻¹` for `|ρ| < 1`. -/
theorem re_inv_kmsCorrMatrix_finTwo {ρ : ℝ} (hρ : |ρ| < 1) (m : Fin 2) :
    ((kmsCorrMatrix 2 ρ)⁻¹ m m).re = (1 - ρ ^ 2)⁻¹ := by
  rw [inv_kmsCorrMatrix (by omega) hρ]
  fin_cases m
  · simp only [kmsCorrInvMatrix, Matrix.of_apply, Nat.reduceAdd, ↓reduceIte, true_or]
    exact Complex.ofReal_re _
  · simp only [kmsCorrInvMatrix, Matrix.of_apply, one_ne_zero, Nat.reduceAdd, false_and, ↓reduceIte,
      or_true]
    exact Complex.ofReal_re _

/-- Boundary diagonal entries (`m = 0` or `m = n - 1`) of `(kmsCorrMatrix n ρ)⁻¹` equal
`(1 - ρ ^ 2)⁻¹` for `2 ≤ n` and `|ρ| < 1`. -/
theorem re_inv_kmsCorrMatrix_boundary {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : |ρ| < 1)
    {m : Fin n} (hm : m = ⟨0, by omega⟩ ∨ (m : ℕ) = n - 1) :
    ((kmsCorrMatrix n ρ)⁻¹ m m).re = (1 - ρ ^ 2)⁻¹ := by
  rw [inv_kmsCorrMatrix (by omega) hρ]
  rcases hm with rfl | hm_last
  · have hne : ¬ ((0 : ℕ) + 1 = n) := by omega
    simp only [kmsCorrInvMatrix, Matrix.of_apply, ↓reduceIte, and_false, hne, true_or]
    exact Complex.ofReal_re _
  · have hne : ¬ ((m : ℕ) = 0) := by omega
    have hlast : (m : ℕ) + 1 = n := by omega
    simp only [kmsCorrInvMatrix, Matrix.of_apply, ↓reduceIte, hne, false_and, hlast, or_true]
    exact Complex.ofReal_re _

/-- Interior diagonal entries (`0 < m < n - 1`) of `(kmsCorrMatrix n ρ)⁻¹` equal
`(1 + ρ ^ 2) / (1 - ρ ^ 2)` for `|ρ| < 1`. -/
theorem re_inv_kmsCorrMatrix_interior {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {m : Fin n} (hm0 : 0 < (m : ℕ)) (hmn : (m : ℕ) < n - 1) :
    ((kmsCorrMatrix n ρ)⁻¹ m m).re = (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
  rw [inv_kmsCorrMatrix (by omega) hρ]
  have h1 : (m : ℕ) ≠ 0 := by omega
  have h2 : (m : ℕ) + 1 ≠ n := by omega
  simp only [kmsCorrInvMatrix, Matrix.of_apply, ↓reduceIte, h1, h2, and_self, or_self]
  exact Complex.ofReal_re _

/-- Equivalent form `(1 - ρ ^ 4) / (1 - ρ ^ 2) ^ 2` for interior diagonal entries of
`(kmsCorrMatrix n ρ)⁻¹` when `|ρ| < 1` and `0 < m < n - 1`. -/
theorem re_inv_kmsCorrMatrix_interior_eq {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {m : Fin n} (hm0 : 0 < (m : ℕ)) (hmn : (m : ℕ) < n - 1) :
    ((kmsCorrMatrix n ρ)⁻¹ m m).re = (1 - ρ ^ 4) / (1 - ρ ^ 2) ^ 2 := by
  have hd_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [re_inv_kmsCorrMatrix_interior hρ hm0 hmn]
  field_simp [hd_ne]; ring

/-! ### Section 5: Active Non-Vacuity and Sharpness Witnesses -/

/-- Active positive witness for `kmsCorrMatrix` at `n = 2` and `ρ = 1 / 2`: positive definiteness
and exact inverse diagonal `4 / 3`. -/
theorem witness_posDef_kmsCorrMatrix_finTwo :
    (kmsCorrMatrix 2 (1 / 2)).PosDef ∧
      ∀ m : Fin 2, ((kmsCorrMatrix 2 (1 / 2))⁻¹ m m).re = 4 / 3 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨posDef_kmsCorrMatrix 2 hρ, fun m ↦ ?_⟩
  rw [re_inv_kmsCorrMatrix_finTwo hρ m]; norm_num

/-- Active positive witness for `kmsCorrMatrix` at `n = 3` and `ρ = 1 / 2`: positive definiteness,
boundary inverse diagonals `4 / 3`, and interior inverse diagonal `5 / 3`. -/
theorem witness_posDef_kmsCorrMatrix_finThree :
    (kmsCorrMatrix 3 (1 / 2)).PosDef ∧
      ((kmsCorrMatrix 3 (1 / 2))⁻¹ 0 0).re = 4 / 3 ∧
      ((kmsCorrMatrix 3 (1 / 2))⁻¹ 1 1).re = 5 / 3 ∧
      ((kmsCorrMatrix 3 (1 / 2))⁻¹ 2 2).re = 4 / 3 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨posDef_kmsCorrMatrix 3 hρ, ?_, ?_, ?_⟩
  · have h := re_inv_kmsCorrMatrix_boundary (n := 3) (by decide) hρ (Or.inl rfl)
    norm_num at h ⊢; exact h
  · have h := re_inv_kmsCorrMatrix_interior (n := 3) hρ (m := 1) (by decide) (by decide)
    norm_num at h ⊢; exact h
  · have h := re_inv_kmsCorrMatrix_boundary (n := 3) (by decide) hρ (m := 2) (Or.inr rfl)
    norm_num at h ⊢; exact h

/-- Negative sharpness witness at the unit-circle boundary `ρ = 1`: `kmsCorrMatrix 2 1` is singular
and fails positive definiteness. -/
theorem witness_not_posDef_kmsCorrMatrix_one : ¬ (kmsCorrMatrix 2 1).PosDef := by
  intro h
  have hv : (![1, -1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
  have hpos := h.dotProduct_mulVec_pos hv
  have hzero : star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ (kmsCorrMatrix 2 1) *ᵥ ![1, -1] = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, kmsCorrMatrix]
  rw [hzero] at hpos
  exact lt_irrefl (0 : ℂ) hpos

/-- Active end-to-end witness combining Gore–Heath–Paulraj (2002) with the `3 × 3`
Kac–Murdock–Szegő correlation matrix at `ρ = 1 / 2`, `Nr = 4`, `M = 3`, `σh = 1`:
the interior stream `m = 1` achieves `Gamma(2, 5 / 3)` law with explicit Erlang density and
regularized incomplete gamma CDF. -/
theorem witness_goreHeathPaulraj_kmsCorrMatrix_finThree :
    let S : Matrix (Fin 3) (Fin 3) ℂ := kmsCorrMatrix 3 (1 / 2)
    let B : Matrix (Fin 3) (Fin 3) ℂ := CFC.sqrt S
    let P : Measure (Matrix (Fin 4) (Fin 3) ℂ) := rowComplexGaussianMeasure 4 1
    let Z : Matrix (Fin 4) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun H ↦ (H * B)ᴴ * (H * B)
    HasLaw (fun H ↦ wishartDiagInvRecip (Z H) 1) (gammaMeasure 2 (5 / 3)) P ∧
      (∀ t : ℝ, P.real {H | wishartDiagInvRecip (Z H) 1 ≤ t} =
        TauCeti.regularizedGamma 2 ((5 / 3 : ℝ) * t)) := by
  intro S B P Z
  have hS : S.PosDef := witness_posDef_kmsCorrMatrix_finThree.1
  have hB : Bᴴ * B = S := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hH : HasLaw (id : Matrix (Fin 4) (Fin 3) ℂ → Matrix (Fin 4) (Fin 3) ℂ)
      (rowComplexGaussianMeasure 4 (((1 ^ 2 : ℝ) : ℂ) • 1)) P := by simp [P]
  obtain ⟨_, hLaw, _, hcdf, _⟩ := hasLaw_wishartDiagInvRecip_of_rowComplexGaussian
    (Nr := 4) (Nt := 3) (M := 3) (by decide) (by decide) one_pos hS hB hH 1
  have hβ : (S⁻¹ 1 1).re = 5 / 3 := witness_posDef_kmsCorrMatrix_finThree.2.2.1
  have hZ_pt : ∀ H : Matrix (Fin 4) (Fin 3) ℂ,
      ((1 : ℝ) ^ 2 : ℂ)⁻¹ • ((id H * B)ᴴ * (id H * B)) = Z H := fun H ↦ by simp [Z]
  dsimp only at hLaw hcdf
  simp_rw [hZ_pt, hβ] at hLaw hcdf
  norm_num at hLaw hcdf
  exact ⟨hLaw, hcdf⟩

end ProbabilityTheory
