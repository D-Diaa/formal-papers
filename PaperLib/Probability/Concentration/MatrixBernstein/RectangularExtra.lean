module

public import PaperLib.Analysis.Matrix.LowRankTangent
-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
public import PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Realify
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Topology.Instances.Matrix

/-!
# Hermitian and Rectangular Matrix Bernstein Inequalities over `RCLike` Scalars

For matrices over `RCLike` scalar fields (`𝕜 ∈ {ℝ, ℂ}`) under `Matrix.Norms.L2Operator` and the
Loewner partial order `MatrixOrder`, this module extends the canonical real rectangular Matrix
Bernstein inequality `Matrix.matrix_bernstein_rectangular_norm` from
`PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt` to `[RCLike 𝕜]` scalars
via realification `Matrix.realify`, establishes Hermitian and rectangular logarithmic quantile tail
specializations (Tropp 2012, Theorems 1.6 and 6.1), and gives a Frobenius-space linear-operator
Matrix Bernstein reduction via `Matrix.toProdMatrix`:

1. **Block-diagonal Loewner positivity**:
   `posSemidef_fromBlocks_diag_iff`, combined with `l2_opNorm_realify` and `posSemidef_realify_iff`
   from `TauCeti.Analysis.Matrix.Realify`.
2. **Hermitian and rectangular Matrix Bernstein inequalities over `[RCLike 𝕜]`**:
   Transferring `matrix_bernstein_norm` along `Matrix.realify` gives
   `matrix_bernstein_hermitian_norm` and its empty-dimension-safe strict-threshold variant
   `matrix_bernstein_hermitian_norm_of_pos` with prefactor `4 * Fintype.card d`. Transferring the
   canonical real `Matrix.matrix_bernstein_rectangular_norm` from
   `PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt` along `Matrix.realify`
   gives `matrix_bernstein_rectangular_norm_rclike` and
   `matrix_bernstein_rectangular_norm_rclike_of_pos` with prefactor
   `2 * (Fintype.card m + Fintype.card n)` and variance `max ‖V₁‖ ‖V₂‖`, together with
   `matrix_bernstein_rectangular_norm_eq` (prefactor `4 * (Fintype.card m + Fintype.card n)`).
3. **Logarithmic quantile tail specializations**:
   The scalar bound `bernstein_quantile_le_exponent` yields `matrix_bernstein_hermitian_log_tail`,
   `matrix_bernstein_hermitian_log_tail_le`, `matrix_bernstein_rectangular_log_tail`, and
   `matrix_bernstein_rectangular_log_tail_le` at threshold
   `t = √(2 * c * σSq * log N) + (2 / 3) * c * M * log N`.
4. **Frobenius-space linear-operator Matrix Bernstein**:
   The algebra homomorphism `Matrix.toProdMatrix` maps `Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜` to
   `Matrix (m × n) (m × n) 𝕜`, turning Frobenius self-adjointness into `IsHermitian`
   (`isHermitian_toProdMatrix_iff`), Frobenius operator norm bounds into `L2Operator` bounds
   (`l2_opNorm_toProdMatrix_le_iff`), and Frobenius positivity into `PosSemidef`
   (`posSemidef_toProdMatrix_iff`), yielding `hermitianLinearMap_bernstein_log_tail` and
   `hermitianLinearMap_bernstein_log_tail_toProdMatrix`.
5. **Non-vacuity and sharpness witnesses**:
   A non-real complex `Fin 1 × Fin 2` Rademacher witness
   `matrix_bernstein_rectangular_complex_witness` and an empty-dimension sharpness witness
   `not_matrix_bernstein_rectangular_empty_zero_threshold` on `Fin 0 × Fin 0` at `t = 0`.

## Main declarations

* `Matrix.posSemidef_fromBlocks_diag_iff`
* `Matrix.matrix_bernstein_hermitian_norm`, `Matrix.matrix_bernstein_hermitian_norm_of_pos`,
  `Matrix.matrix_bernstein_rectangular_norm_rclike`,
  `Matrix.matrix_bernstein_rectangular_norm_rclike_of_pos`,
  `Matrix.matrix_bernstein_rectangular_norm_eq`
* `Matrix.bernstein_quantile_le_exponent`, `Matrix.matrix_bernstein_hermitian_log_tail`,
  `Matrix.matrix_bernstein_hermitian_log_tail_le`, `Matrix.matrix_bernstein_rectangular_log_tail`,
  `Matrix.matrix_bernstein_rectangular_log_tail_le`
* `Matrix.toProdMatrix`, `Matrix.toProdMatrix_def`, `Matrix.toProdMatrix_apply`,
  `Matrix.toProdMatrix_mulVec`, `Matrix.toProdMatrix_continuous`, `Matrix.toProdMatrix_measurable`,
  `Matrix.toProdMatrix_aemeasurable`, `Matrix.matrixFrobNorm_apply_eq_toLp`,
  `Matrix.isHermitian_toProdMatrix_iff`, `Matrix.l2_opNorm_toProdMatrix_le_iff`,
  `Matrix.posSemidef_toProdMatrix_iff`, `Matrix.hermitianLinearMap_bernstein_log_tail`,
  `Matrix.hermitianLinearMap_bernstein_log_tail_toProdMatrix`
* `Matrix.matrix_bernstein_rectangular_complex_witness`,
  `Matrix.not_matrix_bernstein_rectangular_empty_zero_threshold`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-- Module-local real normed space structure on rectangular matrices with `L2Operator` norm. -/
local instance instNormedSpaceRealMatrix {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : NormedSpace ℝ (Matrix m n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A]
    exact (norm_smul_le _ _).trans_eq (by rw [RCLike.norm_ofReal, Real.norm_eq_abs])

/-! ### 1. Block-Diagonal Loewner Positivity -/

section RealifyAndBlocks

/-- A block-diagonal matrix `fromBlocks A 0 0 B` over `[RCLike 𝕜]` is positive semidefinite if and
only if both diagonal blocks `A` and `B` are positive semidefinite. -/
theorem posSemidef_fromBlocks_diag_iff {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} :
    (fromBlocks A 0 0 B).PosSemidef ↔ A.PosSemidef ∧ B.PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  constructor
  · intro h
    have hH := h.isHermitian
    have hA : A.IsHermitian := by
      ext i j
      simpa using congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) 𝕜 ↦ M (Sum.inl i) (Sum.inl j)) hH.eq
    have hB : B.IsHermitian := by
      ext i j
      simpa using congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) 𝕜 ↦ M (Sum.inr i) (Sum.inr j)) hH.eq
    refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_,
      PosSemidef.of_dotProduct_mulVec_nonneg hB fun y ↦ ?_⟩
    · simpa [dotProduct, mulVec, Fintype.sum_sum_type] using
        h.dotProduct_mulVec_nonneg (Sum.elim x 0)
    · simpa [dotProduct, mulVec, Fintype.sum_sum_type] using
        h.dotProduct_mulVec_nonneg (Sum.elim 0 y)
  · rintro ⟨hA, hB⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.fromBlocks hA.isHermitian conjTranspose_zero hB.isHermitian) fun z ↦ ?_
    have hquad :
        star z ⬝ᵥ (fromBlocks A 0 0 B) *ᵥ z =
          star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) +
            star (z ∘ Sum.inr) ⬝ᵥ B *ᵥ (z ∘ Sum.inr) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    rw [hquad]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

end RealifyAndBlocks

/-! ### 2. Hermitian and Rectangular Matrix Bernstein Inequalities -/

section HermitianAndRectangular

private def realifyCLM (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] :
    Matrix m n 𝕜 →L[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  (realifyLinearMap m n 𝕜).mkContinuous 1 fun A ↦ by
    rw [realifyLinearMap_apply, l2_opNorm_realify, one_mul]

private lemma realifyCLM_apply (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : realifyCLM m n 𝕜 A = A.realify :=
  (LinearMap.mkContinuous_apply _ _ _ A).trans (realifyLinearMap_apply A)

private lemma measurable_realify {m n 𝕜 : Type*} [RCLike 𝕜] :
    Measurable (realify : Matrix m n 𝕜 → Matrix (m ⊕ m) (n ⊕ n) ℝ) := by
  rw [Matrix.measurable_iff]
  intro p q
  rcases p with i | i <;> rcases q with j | j
  · simp only [realify_apply_inl_inl]
    exact RCLike.continuous_re.measurable.comp (Matrix.measurable_apply (i := i) (j := j))
  · simp only [realify_apply_inl_inr]
    exact (RCLike.continuous_im.measurable.comp (Matrix.measurable_apply (i := i) (j := j))).neg
  · simp only [realify_apply_inr_inl]
    exact RCLike.continuous_im.measurable.comp (Matrix.measurable_apply (i := i) (j := j))
  · simp only [realify_apply_inr_inr]
    exact RCLike.continuous_re.measurable.comp (Matrix.measurable_apply (i := i) (j := j))

private lemma realify_le_realify_iff {𝕜 d : Type*} [RCLike 𝕜] [Finite d] {A B : Matrix d d 𝕜} :
    A.realify ≤ B.realify ↔ A ≤ B := by
  simp only [Matrix.le_iff, sub_eq_add_neg, ← realify_neg, ← realify_add, posSemidef_realify_iff]

private lemma integrable_of_aemeasurable_norm_le {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : AEMeasurable f μ) {M : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M hbdd

/-- **Hermitian Matrix Bernstein inequality** over any `[RCLike 𝕜]` scalar field for independent
centered bounded a.e.-Hermitian random matrices `Z i` (`i ∈ s`), with prefactor
`4 * Fintype.card d` (Tropp 2012, Theorem 1.6 via realification). -/
theorem matrix_bernstein_hermitian_norm {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d 𝕜} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  let W : ι → Ω → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ (Z i ω).realify
  have hW_ind : iIndepFun W μ :=
    hZ_ind.comp (fun _ ↦ realify) (fun _ ↦ measurable_realify)
  have hW_meas : ∀ i, AEMeasurable (W i) μ := fun i ↦
    measurable_realify.comp_aemeasurable (hZ_meas i)
  have hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hZ_herm i hi] with ω hω
    exact hω.isSymm_realify
  have hW_mean : ∀ i ∈ s, ∫ ω, W i ω ∂μ = 0 := fun i hi ↦ by
    have hZint : Integrable (Z i) μ :=
      integrable_of_aemeasurable_norm_le (hZ_meas i) (hZ_bdd i hi)
    have hcomp := (realifyCLM d d 𝕜).integral_comp_comm hZint
    simp only [W, ← realifyCLM_apply d d 𝕜]
    rw [hcomp, hZ_mean i hi, map_zero]
  have hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [W, l2_opNorm_realify] using hω
  have hW_var : ∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ ≤ V.realify := by
    have hsum_eq :
        ∑ i ∈ s, ∫ ω, (W i ω) ^ 2 ∂μ = (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).realify := by
      have hterm (i : ι) (hi : i ∈ s) :
          ∫ ω, (W i ω) ^ 2 ∂μ = (∫ ω, (Z i ω) ^ 2 ∂μ).realify := by
        have hZsq_int : Integrable (fun ω ↦ (Z i ω) ^ 2) μ :=
          integrable_of_aemeasurable_norm_le ((hZ_meas i).pow_const 2) (by
            filter_upwards [hZ_bdd i hi] with ω hω
            exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
        have hsq_eq : (fun ω ↦ (W i ω) ^ 2) = fun ω ↦ (realifyCLM d d 𝕜) ((Z i ω) ^ 2) := by
          ext1 ω
          simp only [W, realifyCLM_apply, sq, realify_mul]
        rw [hsq_eq, (realifyCLM d d 𝕜).integral_comp_comm hZsq_int, realifyCLM_apply]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [← realifyCLM_apply d d 𝕜]
      rw [← map_sum]
    rw [hsum_eq, realify_le_realify_iff]
    exact hV_le
  have hbound := matrix_bernstein_norm hW_ind hW_meas hM hW_symm hW_mean hW_bdd hW_var ht
  have hev : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s, W i ω‖} := by
    ext ω
    have hsumW : ∑ i ∈ s, W i ω = (∑ i ∈ s, Z i ω).realify := by
      simp_rw [W, ← realifyCLM_apply d d 𝕜]
      rw [← map_sum]
    simp [hsumW, l2_opNorm_realify]
  rw [hev]
  simpa [Fintype.card_sum, Nat.cast_add, l2_opNorm_realify, show
      (2 : ℝ) * ((Fintype.card d : ℝ) + Fintype.card d) = 4 * Fintype.card d by ring] using hbound

/-- Empty-dimension-safe **Hermitian Matrix Bernstein inequality** over `[RCLike 𝕜]` assuming
strict threshold `0 < t`. -/
theorem matrix_bernstein_hermitian_norm_of_pos {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d 𝕜} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact matrix_bernstein_hermitian_norm hZ_ind hZ_meas hM hZ_herm hZ_mean hZ_bdd hV_le ht.le
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

/-- **Rectangular Matrix Bernstein inequality** over any `[RCLike 𝕜]` scalar field for independent
centered bounded random matrices `Z i : Ω → Matrix m n 𝕜` (`i ∈ s`), with prefactor
`2 * (Fintype.card m + Fintype.card n)` and variance `max ‖V₁‖ ‖V₂‖` (Tropp 2012, Theorem 1.6),
obtained by transferring `Matrix.matrix_bernstein_rectangular_norm` along `Matrix.realify`. -/
theorem matrix_bernstein_rectangular_norm_rclike {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty (m ⊕ n)] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n n 𝕜}
    (hV₁ : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁)
    (hV₂ : ∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  have : Nonempty ((m ⊕ m) ⊕ (n ⊕ n)) := by
    obtain ⟨a | b⟩ := ‹Nonempty (m ⊕ n)›
    · exact ⟨Sum.inl (Sum.inl a)⟩
    · exact ⟨Sum.inr (Sum.inl b)⟩
  let W : ι → Ω → Matrix (m ⊕ m) (n ⊕ n) ℝ := fun i ω ↦ (Z i ω).realify
  have hW_ind : iIndepFun W μ :=
    hZ_ind.comp (fun _ ↦ realify) (fun _ ↦ measurable_realify)
  have hW_meas : ∀ i, AEMeasurable (W i) μ := fun i ↦
    measurable_realify.comp_aemeasurable (hZ_meas i)
  have hW_mean : ∀ i ∈ s, ∫ ω, W i ω ∂μ = 0 := fun i hi ↦ by
    have hZint : Integrable (Z i) μ :=
      integrable_of_aemeasurable_norm_le (hZ_meas i) (hZ_bdd i hi)
    have hcomp := (realifyCLM m n 𝕜).integral_comp_comm hZint
    simp only [W, ← realifyCLM_apply m n 𝕜]
    rw [hcomp, hZ_mean i hi, map_zero]
  have hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [W, l2_opNorm_realify] using hω
  have hW_V₁ : ∑ i ∈ s, ∫ ω, W i ω * (W i ω)ᵀ ∂μ ≤ V₁.realify := by
    have hsum_eq :
        ∑ i ∈ s, ∫ ω, W i ω * (W i ω)ᵀ ∂μ =
          (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ).realify := by
      have hterm (i : ι) (hi : i ∈ s) :
          ∫ ω, W i ω * (W i ω)ᵀ ∂μ = (∫ ω, Z i ω * (Z i ω)ᴴ ∂μ).realify := by
        have hmul₁_meas : AEMeasurable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ := by
          refine aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun c ↦ ?_
          simp only [Matrix.mul_apply, conjTranspose_apply]
          refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
          exact ((Matrix.measurable_apply (i := r) (j := k)).comp_aemeasurable (hZ_meas i)).mul
            (continuous_star.measurable.comp_aemeasurable
              ((Matrix.measurable_apply (i := c) (j := k)).comp_aemeasurable (hZ_meas i)))
        have hmul₁_int : Integrable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ :=
          integrable_of_aemeasurable_norm_le hmul₁_meas (by
            filter_upwards [hZ_bdd i hi] with ω hω
            calc ‖Z i ω * (Z i ω)ᴴ‖ ≤ ‖Z i ω‖ * ‖(Z i ω)ᴴ‖ := l2_opNorm_mul _ _
              _ = ‖Z i ω‖ * ‖Z i ω‖ := by rw [l2_opNorm_conjTranspose]
              _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
        have hmul_eq :
            (fun ω ↦ W i ω * (W i ω)ᵀ) = fun ω ↦ realifyCLM m m 𝕜 (Z i ω * (Z i ω)ᴴ) := by
          ext1 ω
          simp only [W, realifyCLM_apply, realify_mul, realify_conjTranspose]
        rw [hmul_eq, (realifyCLM m m 𝕜).integral_comp_comm hmul₁_int, realifyCLM_apply]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [← realifyCLM_apply m m 𝕜]
      rw [← map_sum]
    rw [hsum_eq, realify_le_realify_iff]
    exact hV₁
  have hW_V₂ : ∑ i ∈ s, ∫ ω, (W i ω)ᵀ * W i ω ∂μ ≤ V₂.realify := by
    have hsum_eq :
        ∑ i ∈ s, ∫ ω, (W i ω)ᵀ * W i ω ∂μ =
          (∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ).realify := by
      have hterm (i : ι) (hi : i ∈ s) :
          ∫ ω, (W i ω)ᵀ * W i ω ∂μ = (∫ ω, (Z i ω)ᴴ * Z i ω ∂μ).realify := by
        have hmul₂_meas : AEMeasurable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ := by
          refine aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun c ↦ ?_
          simp only [Matrix.mul_apply, conjTranspose_apply]
          refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
          exact (continuous_star.measurable.comp_aemeasurable
              ((Matrix.measurable_apply (i := k) (j := r)).comp_aemeasurable (hZ_meas i))).mul
            ((Matrix.measurable_apply (i := k) (j := c)).comp_aemeasurable (hZ_meas i))
        have hmul₂_int : Integrable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
          integrable_of_aemeasurable_norm_le hmul₂_meas (by
            filter_upwards [hZ_bdd i hi] with ω hω
            calc ‖(Z i ω)ᴴ * Z i ω‖ = ‖Z i ω‖ * ‖Z i ω‖ := l2_opNorm_conjTranspose_mul_self _
              _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
        have hmul_eq :
            (fun ω ↦ (W i ω)ᵀ * W i ω) = fun ω ↦ realifyCLM n n 𝕜 ((Z i ω)ᴴ * Z i ω) := by
          ext1 ω
          simp only [W, realifyCLM_apply, realify_mul, realify_conjTranspose]
        rw [hmul_eq, (realifyCLM n n 𝕜).integral_comp_comm hmul₂_int, realifyCLM_apply]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [← realifyCLM_apply n n 𝕜]
      rw [← map_sum]
    rw [hsum_eq, realify_le_realify_iff]
    exact hV₂
  have hbound :=
    matrix_bernstein_rectangular_norm hW_ind hW_meas hM hW_mean hW_bdd hW_V₁ hW_V₂ ht
  have hev : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s, W i ω‖} := by
    ext ω
    have hsumW : ∑ i ∈ s, W i ω = (∑ i ∈ s, Z i ω).realify := by
      simp_rw [W, ← realifyCLM_apply m n 𝕜]
      rw [← map_sum]
    simp [hsumW, l2_opNorm_realify]
  rw [hev]
  simpa [Fintype.card_sum, Nat.cast_add, l2_opNorm_realify, show
      ((Fintype.card m : ℝ) + Fintype.card m) + ((Fintype.card n : ℝ) + Fintype.card n) =
        2 * (Fintype.card m + Fintype.card n : ℝ) by ring] using hbound

/-- Empty-dimension-safe **Rectangular Matrix Bernstein inequality** over `[RCLike 𝕜]` assuming
strict threshold `0 < t`. -/
theorem matrix_bernstein_rectangular_norm_rclike_of_pos {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n n 𝕜}
    (hV₁ : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁)
    (hV₂ : ∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  by_cases hmn : Nonempty (m ⊕ n)
  · exact matrix_bernstein_rectangular_norm_rclike hZ_ind hZ_meas hM hZ_mean hZ_bdd hV₁ hV₂ ht.le
  · have : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    have : IsEmpty m := Function.isEmpty (Sum.inl : m → m ⊕ n)
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have hempty : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = ∅ := by ext ω; simp [h0 ω, not_le.mpr ht]
    rw [hempty, measureReal_empty]; positivity

private lemma two_mul_card_add_le_four (m n : Type*) [Fintype m] [Fintype n] :
    (2 : ℝ) * (Fintype.card m + Fintype.card n : ℝ) ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) := by
  have hm : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  linarith

/-- Direct specialization of `matrix_bernstein_rectangular_norm_rclike` taking
`σ² = max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖`
without separate Loewner upper bounds `V₁` and `V₂`. -/
theorem matrix_bernstein_rectangular_norm_eq {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty (m ⊕ n)] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n 𝕜}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ}
    (hM : 0 ≤ M) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) /
          (max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ +
            M * t / 3)) :=
  (matrix_bernstein_rectangular_norm_rclike hZ_ind hZ_meas hM hZ_mean hZ_bdd le_rfl le_rfl ht).trans
    (mul_le_mul_of_nonneg_right (two_mul_card_add_le_four m n) (by positivity))

end HermitianAndRectangular

/-! ### 3. Logarithmic Quantile Tail Specialization (Tropp 2012, Theorem 6.1) -/

section LogTail

/-- Scalar quantile inequality inverting the Bernstein exponent: for `σSq ≥ 0`, `M ≥ 0`, `u ≥ 0`
with `0 < σSq ∨ 0 < M * u`, setting `t = √(2 * σSq * u) + (2 / 3) * M * u` gives
`u ≤ (t ^ 2 / 2) / (σSq + M * t / 3)`. -/
theorem bernstein_quantile_le_exponent {σSq M u : ℝ} (hσ : 0 ≤ σSq) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (hne : 0 < σSq ∨ 0 < M * u) :
    let t : ℝ := Real.sqrt (2 * σSq * u) + (2 / 3) * M * u
    u ≤ (t ^ 2 / 2) / (σSq + M * t / 3) := by
  intro t
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * σSq * u) := Real.sqrt_nonneg _
  have hdenom : 0 < σSq + M * t / 3 := by
    rcases hne with hσp | hMup
    · have : 0 ≤ M * t / 3 := by positivity
      linarith
    · have hMp : 0 < M := pos_of_mul_pos_left hMup hu
      have ht_pos : 0 < t := by
        have : (2 / 3) * (M * u) ≤ t := by dsimp [t]; linarith
        linarith
      have : 0 < M * t / 3 := by positivity
      linarith
  rw [le_div_iff₀ hdenom]
  have hsq : Real.sqrt (2 * σSq * u) ^ 2 = 2 * σSq * u := Real.sq_sqrt (by positivity)
  have hdiff :
      t ^ 2 / 2 - u * (σSq + M * t / 3) = (1 / 3) * M * u * Real.sqrt (2 * σSq * u) := by
    dsimp [t]; linear_combination (1 / 2) * hsq
  have hdiff_nn : 0 ≤ (1 / 3) * M * u * Real.sqrt (2 * σSq * u) := by positivity
  linarith

private lemma ae_sum_eq_zero_of_norm_le_zero {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix m n 𝕜} {s : Finset ι}
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 0) :
    ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
  exact Finset.sum_eq_zero fun i hi ↦ norm_le_zero_iff.mp (hω i hi)

private lemma exp_neg_mul_log_eq_rpow_neg {N c : ℝ} (hN_pos : 0 < N) :
    Real.exp (-(c * Real.log N)) = N ^ (-c) := by
  rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring

/-- **Hermitian Matrix Bernstein logarithmic tail inequality** (strict threshold `t < ‖∑ Z_i‖`):
holds unconditionally for all `σSq ≥ ‖V‖`, `M ≥ 0`, `N ≥ 1`, `c > 0`, including empty index types
and degenerate variance/scale parameters. -/
theorem matrix_bernstein_hermitian_log_tail {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d 𝕜} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {σSq N c : ℝ} (hσ : ‖V‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} ≤ 4 * (Fintype.card d : ℝ) * N ^ (-c) := by
  intro t
  have hσ_nn : 0 ≤ σSq := (norm_nonneg V).trans hσ
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
  have ht_nn : 0 ≤ t := by positivity
  have hN_pos : 0 < N := by linarith
  by_cases hd : Nonempty d
  · rcases hM.eq_or_lt with rfl | hMpos
    · have hae0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := ae_sum_eq_zero_of_norm_le_zero hZ_bdd
      have hm0 : μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} = 0 := by
        have hsub_null : {ω | t < ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | ∑ i ∈ s, Z i ω ≠ 0} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          intro hzero; rw [hzero, norm_zero] at hω; linarith
        rw [Measure.real, measure_mono_null hsub_null hae0]; simp
      rw [hm0]; positivity
    · rcases hN.eq_or_lt with rfl | hNgt
      · have hcard1 : (1 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
        simp only [Real.one_rpow, mul_one]
        exact measureReal_le_one.trans (by linarith)
      · have hlog_pos : 0 < Real.log N := Real.log_pos hNgt
        let u : ℝ := c * Real.log N
        have hu_pos : 0 < u := mul_pos hc hlog_pos
        have hMu_pos : 0 < M * u := mul_pos hMpos hu_pos
        have ht_pos : 0 < t := by
          have : (2 / 3) * (M * u) ≤ t := by
            dsimp [t, u]; linarith [Real.sqrt_nonneg (2 * c * σSq * Real.log N)]
          linarith
        have hsub : {ω | t < ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
        have htail := (measureReal_mono hsub).trans
          (matrix_bernstein_hermitian_norm hZ_ind hZ_meas hMpos.le hZ_herm hZ_mean hZ_bdd hV_le
            ht_nn)
        have ht_eq : t = Real.sqrt (2 * σSq * u) + (2 / 3) * M * u := by dsimp [t, u]; ring_nf
        have hexp_q := bernstein_quantile_le_exponent hσ_nn hMpos.le hu_pos.le (Or.inr hMu_pos)
        rw [← ht_eq] at hexp_q
        have hdenom_V : 0 < ‖V‖ + M * t / 3 := by positivity
        have hdenom_le : ‖V‖ + M * t / 3 ≤ σSq + M * t / 3 := add_le_add_left hσ (M * t / 3)
        have hdiv_le :
            (t ^ 2 / 2) / (σSq + M * t / 3) ≤ (t ^ 2 / 2) / (‖V‖ + M * t / 3) :=
          div_le_div_of_nonneg_left (by positivity) hdenom_V hdenom_le
        refine htail.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← exp_neg_mul_log_eq_rpow_neg hN_pos]
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]; exact neg_le_neg (hexp_q.trans hdiv_le)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have hempty : {ω | t < ‖∑ i ∈ s, Z i ω‖} = ∅ := by ext ω; simp [h0 ω, not_lt.mpr ht_nn]
    rw [hempty, measureReal_empty]; positivity

/-- **Hermitian Matrix Bernstein logarithmic tail inequality** (non-strict threshold
`t ≤ ‖∑ Z_i‖`) under strict threshold positivity `0 < t`. -/
theorem matrix_bernstein_hermitian_log_tail_le {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d 𝕜} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {σSq N c : ℝ} (hσ : ‖V‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c)
    (ht_pos : 0 < Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ 4 * (Fintype.card d : ℝ) * N ^ (-c) := by
  intro t
  have hσ_nn : 0 ≤ σSq := (norm_nonneg V).trans hσ
  have hN_pos : 0 < N := by linarith
  have hN_gt : 1 < N := by
    by_contra hle; have h1 : N = 1 := le_antisymm (not_lt.mp hle) hN; simp [h1] at ht_pos
  have hlog_pos : 0 < Real.log N := Real.log_pos hN_gt
  let u : ℝ := c * Real.log N
  have hu_pos : 0 < u := mul_pos hc hlog_pos
  by_cases hd : Nonempty d
  · rcases hM.eq_or_lt with rfl | hMpos
    · have hae0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := ae_sum_eq_zero_of_norm_le_zero hZ_bdd
      have hm0 : μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = 0 := by
        have hsub_null : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | ∑ i ∈ s, Z i ω ≠ 0} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          intro hzero; rw [hzero, norm_zero] at hω; linarith
        rw [Measure.real, measure_mono_null hsub_null hae0]; simp
      rw [hm0]; positivity
    · have hMu_pos : 0 < M * u := mul_pos hMpos hu_pos
      have htail := matrix_bernstein_hermitian_norm hZ_ind hZ_meas hMpos.le hZ_herm hZ_mean hZ_bdd
        hV_le ht_pos.le
      have ht_eq : t = Real.sqrt (2 * σSq * u) + (2 / 3) * M * u := by dsimp [t, u]; ring_nf
      have hexp_q := bernstein_quantile_le_exponent hσ_nn hMpos.le hu_pos.le (Or.inr hMu_pos)
      rw [← ht_eq] at hexp_q
      have hdenom_V : 0 < ‖V‖ + M * t / 3 := by positivity
      have hdenom_le : ‖V‖ + M * t / 3 ≤ σSq + M * t / 3 := add_le_add_left hσ (M * t / 3)
      have hdiv_le :
          (t ^ 2 / 2) / (σSq + M * t / 3) ≤ (t ^ 2 / 2) / (‖V‖ + M * t / 3) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_V hdenom_le
      have hrpow : Real.exp (-u) = N ^ (-c) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp [u]; ring
      refine htail.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hrpow]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]; exact neg_le_neg (hexp_q.trans hdiv_le)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have ht_pos' : 0 < t := ht_pos
    have hempty : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = ∅ := by ext ω; simp [h0 ω, not_le.mpr ht_pos']
    rw [hempty, measureReal_empty]; positivity

/-- **Rectangular Matrix Bernstein logarithmic tail inequality** (Tropp 2012, Theorem 6.1,
strict threshold `t < ‖∑ Z_i‖`): holds unconditionally for all `σSq ≥ max ‖V₁‖ ‖V₂‖`, `M ≥ 0`,
`N ≥ 1`, `c > 0`. -/
theorem matrix_bernstein_rectangular_log_tail {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n n 𝕜}
    (hV₁ : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁)
    (hV₂ : ∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂)
    {σSq N c : ℝ} (hσ : max ‖V₁‖ ‖V₂‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) * N ^ (-c) := by
  intro t
  by_cases hmn : Nonempty (m ⊕ n)
  · by_cases hM0 : M = 0
    · subst hM0
      have hae0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := ae_sum_eq_zero_of_norm_le_zero hZ_bdd
      have ht_nn : 0 ≤ t := by
        have hσ_nn : 0 ≤ σSq := (by positivity : 0 ≤ max ‖V₁‖ ‖V₂‖).trans hσ
        have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
        positivity
      have hm0 : μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} = 0 := by
        have hsub_null : {ω | t < ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | ∑ i ∈ s, Z i ω ≠ 0} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          intro hzero; rw [hzero, norm_zero] at hω; linarith
        rw [Measure.real, measure_mono_null hsub_null hae0]; simp
      rw [hm0]; positivity
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      rcases hN.eq_or_lt with rfl | hNgt
      · have hcard1 : (1 : ℝ) ≤ (Fintype.card m : ℝ) + Fintype.card n := by
          rw [← Nat.cast_add, ← Fintype.card_sum]
          exact Nat.one_le_cast.mpr Fintype.card_pos
        simp only [Real.one_rpow, mul_one]
        exact measureReal_le_one.trans (by linarith)
      · have hlog_pos : 0 < Real.log N := Real.log_pos hNgt
        let u : ℝ := c * Real.log N
        have hu_pos : 0 < u := mul_pos hc hlog_pos
        have hMu_pos : 0 < M * u := mul_pos hMpos hu_pos
        have ht_nn : 0 ≤ t := by
          have hσ_nn : 0 ≤ σSq := (by positivity : 0 ≤ max ‖V₁‖ ‖V₂‖).trans hσ
          positivity
        have hsub : {ω | t < ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
        have htail := ((measureReal_mono hsub).trans
          (matrix_bernstein_rectangular_norm_rclike hZ_ind hZ_meas hMpos.le hZ_mean hZ_bdd hV₁ hV₂
            ht_nn)).trans
          (mul_le_mul_of_nonneg_right (two_mul_card_add_le_four m n) (by positivity))
        have hσ_nn : 0 ≤ σSq := (by positivity : 0 ≤ max ‖V₁‖ ‖V₂‖).trans hσ
        have ht_eq : t = Real.sqrt (2 * σSq * u) + (2 / 3) * M * u := by dsimp [t, u]; ring_nf
        have hexp_q := bernstein_quantile_le_exponent hσ_nn hMpos.le hu_pos.le (Or.inr hMu_pos)
        rw [← ht_eq] at hexp_q
        have ht_pos : 0 < t := by
          have : (2 / 3) * (M * u) ≤ t := by
            dsimp [t, u]; linarith [Real.sqrt_nonneg (2 * c * σSq * Real.log N)]
          linarith
        have hdenom_V : 0 < max ‖V₁‖ ‖V₂‖ + M * t / 3 := by positivity
        have hdenom_le : max ‖V₁‖ ‖V₂‖ + M * t / 3 ≤ σSq + M * t / 3 :=
          add_le_add_left hσ (M * t / 3)
        have hdiv_le :
            (t ^ 2 / 2) / (σSq + M * t / 3) ≤ (t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3) :=
          div_le_div_of_nonneg_left (by positivity) hdenom_V hdenom_le
        have hN_pos : 0 < N := by linarith
        refine htail.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← exp_neg_mul_log_eq_rpow_neg hN_pos]
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]; exact neg_le_neg (hexp_q.trans hdiv_le)
  · have : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    have : IsEmpty m := Function.isEmpty (Sum.inl : m → m ⊕ n)
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have hσ_nn : 0 ≤ σSq := (by positivity : 0 ≤ max ‖V₁‖ ‖V₂‖).trans hσ
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
    have ht_nn : 0 ≤ t := by positivity
    have hempty : {ω | t < ‖∑ i ∈ s, Z i ω‖} = ∅ := by ext ω; simp [h0 ω, not_lt.mpr ht_nn]
    rw [hempty, measureReal_empty]; positivity

/-- **Rectangular Matrix Bernstein logarithmic tail inequality** (non-strict threshold
`t ≤ ‖∑ Z_i‖`) under strict threshold positivity `0 < t`. -/
theorem matrix_bernstein_rectangular_log_tail_le {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n n 𝕜}
    (hV₁ : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁)
    (hV₂ : ∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂)
    {σSq N c : ℝ} (hσ : max ‖V₁‖ ‖V₂‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c)
    (ht_pos : 0 < Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) * N ^ (-c) := by
  intro t
  have hσ_nn : 0 ≤ σSq := (by positivity : 0 ≤ max ‖V₁‖ ‖V₂‖).trans hσ
  have hN_pos : 0 < N := by linarith
  have hN_gt : 1 < N := by
    by_contra hle; have h1 : N = 1 := le_antisymm (not_lt.mp hle) hN; simp [h1] at ht_pos
  have hlog_pos : 0 < Real.log N := Real.log_pos hN_gt
  let u : ℝ := c * Real.log N
  have hu_pos : 0 < u := mul_pos hc hlog_pos
  by_cases hmn : Nonempty (m ⊕ n)
  · rcases hM.eq_or_lt with rfl | hMpos
    · have hae0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := ae_sum_eq_zero_of_norm_le_zero hZ_bdd
      have hm0 : μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = 0 := by
        have hsub_null : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | ∑ i ∈ s, Z i ω ≠ 0} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          intro hzero; rw [hzero, norm_zero] at hω; linarith
        rw [Measure.real, measure_mono_null hsub_null hae0]; simp
      rw [hm0]; positivity
    · have hMu_pos : 0 < M * u := mul_pos hMpos hu_pos
      have htail := (matrix_bernstein_rectangular_norm_rclike hZ_ind hZ_meas hMpos.le hZ_mean
        hZ_bdd hV₁ hV₂ ht_pos.le).trans
        (mul_le_mul_of_nonneg_right (two_mul_card_add_le_four m n) (by positivity))
      have ht_eq : t = Real.sqrt (2 * σSq * u) + (2 / 3) * M * u := by dsimp [t, u]; ring_nf
      have hexp_q := bernstein_quantile_le_exponent hσ_nn hMpos.le hu_pos.le (Or.inr hMu_pos)
      rw [← ht_eq] at hexp_q
      have hdenom_V : 0 < max ‖V₁‖ ‖V₂‖ + M * t / 3 := by positivity
      have hdenom_le : max ‖V₁‖ ‖V₂‖ + M * t / 3 ≤ σSq + M * t / 3 :=
        add_le_add_left hσ (M * t / 3)
      have hdiv_le :
          (t ^ 2 / 2) / (σSq + M * t / 3) ≤ (t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_V hdenom_le
      have hrpow : Real.exp (-u) = N ^ (-c) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp [u]; ring
      refine htail.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hrpow]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]; exact neg_le_neg (hexp_q.trans hdiv_le)
  · have : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    have : IsEmpty m := Function.isEmpty (Sum.inl : m → m ⊕ n)
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have ht_pos' : 0 < t := ht_pos
    have hempty : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = ∅ := by ext ω; simp [h0 ω, not_le.mpr ht_pos']
    rw [hempty, measureReal_empty]; positivity

end LogTail

/-! ### 4. Frobenius-Space Linear-Operator Matrix Bernstein -/

section LinearOperatorBernstein

private lemma eq_sum_single_aux {𝕜 m n : Type*} [Semiring 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    A = ∑ q : m × n, A q.1 q.2 • Matrix.single q.1 q.2 (1 : 𝕜) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hq
    have hne : ¬ (q.1 = i ∧ q.2 = j) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (i, j)) h

private lemma trace_conjTranspose_mul_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) :
    (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Fintype.sum_prod_type_right]

section ToProdMatrixDef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def toProdMatrixFun (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) :
    Matrix (m × n) (m × n) 𝕜 :=
  Matrix.of fun p q ↦ (T (Matrix.single q.1 q.2 1)) p.1 p.2

private lemma toProdMatrixFun_mulVec (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) (A : Matrix m n 𝕜)
    (p : m × n) :
    (toProdMatrixFun T *ᵥ (fun q ↦ A q.1 q.2)) p = (T A) p.1 p.2 := by
  have hTA : T A = ∑ q : m × n, A q.1 q.2 • T (Matrix.single q.1 q.2 1) := by
    conv_lhs => rw [eq_sum_single_aux A]
    simp only [map_sum, map_smul]
  rw [hTA]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct,
    toProdMatrixFun, of_apply]
  refine Finset.sum_congr (ι := m × n) (M := 𝕜) rfl fun q _ ↦ ?_
  ring

/-- The canonical `𝕜`-algebra homomorphism sending a linear endomorphism
`T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜` to its matrix representation on `m × n` with `(p, q)` entry
`(T (Matrix.single q.1 q.2 1)) p.1 p.2`. -/
def toProdMatrix :
    (Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) →ₐ[𝕜] Matrix (m × n) (m × n) 𝕜 where
  toFun := toProdMatrixFun
  map_one' := by
    ext p q; simp [toProdMatrixFun, single_apply, Matrix.one_apply, Prod.ext_iff, eq_comm]
  map_mul' T₁ T₂ := by
    ext p q
    simp only [mul_apply_eq_comp, toProdMatrixFun, of_apply, Matrix.mul_apply]
    have hmul := toProdMatrixFun_mulVec T₁ (T₂ (Matrix.single q.1 q.2 1)) p
    simpa [toProdMatrixFun, mulVec, dotProduct] using hmul.symm
  map_zero' := by ext p q; simp [toProdMatrixFun]
  map_add' T₁ T₂ := by ext p q; simp [toProdMatrixFun]
  commutes' c := by
    ext p q
    simp [Algebra.algebraMap_eq_smul_one, toProdMatrixFun, single_apply, Matrix.one_apply,
      Prod.ext_iff, eq_comm]

/-- Definitional expansion of `Matrix.toProdMatrix`. -/
theorem toProdMatrix_def (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) :
    toProdMatrix T = Matrix.of fun p q ↦ (T (Matrix.single q.1 q.2 1)) p.1 p.2 := by
  unfold toProdMatrix; rfl

/-- Entrywise evaluation of `Matrix.toProdMatrix`. -/
@[simp]
theorem toProdMatrix_apply (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) (p q : m × n) :
    toProdMatrix T p q = (T (Matrix.single q.1 q.2 1)) p.1 p.2 := by
  unfold toProdMatrix; rfl

/-- Action of `toProdMatrix T` on vectorized matrices `(q ↦ A q.1 q.2)` reproduces `T A`. -/
theorem toProdMatrix_mulVec (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) (A : Matrix m n 𝕜)
    (p : m × n) :
    (toProdMatrix T *ᵥ (fun q ↦ A q.1 q.2)) p = (T A) p.1 p.2 :=
  toProdMatrixFun_mulVec T A p

/-- Continuity criterion for `Matrix.toProdMatrix`: a family `x ↦ toProdMatrix (T x)` is
continuous whenever `x ↦ T x A` is continuous for every `A` (in particular for standard basis
matrices). -/
theorem toProdMatrix_continuous {X : Type*} [TopologicalSpace X]
    {T : X → Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜} (hT : ∀ A, Continuous fun x ↦ T x A) :
    Continuous fun x ↦ toProdMatrix (T x) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  simp only [toProdMatrix_apply]
  exact ((continuous_apply p.2).comp (continuous_apply p.1)).comp (hT (Matrix.single q.1 q.2 1))

/-- Measurability criterion for `Matrix.toProdMatrix`: `ω ↦ toProdMatrix (T ω)` is measurable
whenever `ω ↦ T ω A` is measurable for every `A`. -/
theorem toProdMatrix_measurable {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜} (hT : ∀ A, Measurable fun ω ↦ T ω A) :
    Measurable fun ω ↦ toProdMatrix (T ω) := by
  rw [Matrix.measurable_iff]
  intro p q
  simpa only [toProdMatrix_apply] using (hT (Matrix.single q.1 q.2 1)).eval_matrix

/-- Almost-everywhere measurability criterion for `Matrix.toProdMatrix`. -/
theorem toProdMatrix_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜} (hT : ∀ A, AEMeasurable (fun ω ↦ T ω A) μ) :
    AEMeasurable (fun ω ↦ toProdMatrix (T ω)) μ := by
  refine aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_pi_iff.mpr fun q ↦ ?_
  simp only [toProdMatrix_apply]
  exact (Matrix.measurable_apply (i := p.1) (j := p.2)).comp_aemeasurable
    (hT (Matrix.single q.1 q.2 1))

omit [DecidableEq m] [DecidableEq n] in
/-- The Frobenius norm of `A : Matrix m n 𝕜` equals the Euclidean norm of its vectorization
`WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)` in `EuclideanSpace 𝕜 (m × n)`. -/
theorem matrixFrobNorm_apply_eq_toLp (A : Matrix m n 𝕜) :
    matrixFrobNorm A =
      ‖(WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2) : EuclideanSpace 𝕜 (m × n))‖ := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg A) (norm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]

/-- `toProdMatrix T` is Hermitian if and only if `T` is self-adjoint with respect to the Frobenius
inner product `⟪A, B⟫_F = (Aᴴ * B).trace`. -/
theorem isHermitian_toProdMatrix_iff (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) :
    (toProdMatrix T).IsHermitian ↔
      ∀ A B : Matrix m n 𝕜, ((T A)ᴴ * B).trace = (Aᴴ * T B).trace := by
  constructor
  · intro hH A B
    rw [trace_conjTranspose_mul_eq_sum, trace_conjTranspose_mul_eq_sum]
    have h1 :
        ∑ p : m × n, star ((T A) p.1 p.2) * B p.1 p.2 =
          ∑ p : m × n, ∑ q : m × n, star (toProdMatrix T p q) * star (A q.1 q.2) * B p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← toProdMatrix_mulVec T A p, mulVec, dotProduct, star_sum]
      simp_rw [star_mul', Finset.sum_mul]
    have h2 :
        ∑ q : m × n, star (A q.1 q.2) * (T B) q.1 q.2 =
          ∑ q : m × n, ∑ p : m × n, star (A q.1 q.2) * (toProdMatrix T q p * B p.1 p.2) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← toProdMatrix_mulVec T B q, mulVec, dotProduct, Finset.mul_sum]
    rw [h1, Finset.sum_comm, h2]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hpq : star (toProdMatrix T p q) = toProdMatrix T q p := by
      simpa [conjTranspose_apply] using congrArg (fun M : Matrix (m × n) (m × n) 𝕜 ↦ M q p) hH.eq
    rw [hpq]; ring
  · intro hself
    ext p q
    have h := hself (Matrix.single q.1 q.2 1) (Matrix.single p.1 p.2 1)
    simp only [trace_conjTranspose_mul_eq_sum, single_apply] at h
    have hL :
        ∑ r : m × n,
            star ((T (Matrix.single q.1 q.2 1)) r.1 r.2) *
              (if p.1 = r.1 ∧ p.2 = r.2 then (1 : 𝕜) else 0) =
          star ((T (Matrix.single q.1 q.2 1)) p.1 p.2) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr
        have hne : ¬ (p.1 = r.1 ∧ p.2 = r.2) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1.symm h2.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    have hR :
        ∑ r : m × n,
            star (if q.1 = r.1 ∧ q.2 = r.2 then (1 : 𝕜) else 0) *
              (T (Matrix.single p.1 p.2 1)) r.1 r.2 =
          (T (Matrix.single p.1 p.2 1)) q.1 q.2 := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr
        have hne : ¬ (q.1 = r.1 ∧ q.2 = r.2) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1.symm h2.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    rw [hL, hR] at h
    simpa [conjTranspose_apply, toProdMatrix_apply] using congrArg star h.symm

/-- For `c ≥ 0`, the Euclidean operator norm of `toProdMatrix T` is at most `c` if and only if
`T` has Frobenius operator norm at most `c`: `∀ A, matrixFrobNorm (T A) ≤ c * matrixFrobNorm A`. -/
theorem l2_opNorm_toProdMatrix_le_iff (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) {c : ℝ}
    (hc : 0 ≤ c) :
    ‖toProdMatrix T‖ ≤ c ↔ ∀ A : Matrix m n 𝕜, matrixFrobNorm (T A) ≤ c * matrixFrobNorm A := by
  have hact (A : Matrix m n 𝕜) :
      (toProdMatrix T).toEuclideanLin (WithLp.toLp 2 (fun q : m × n ↦ A q.1 q.2)) =
        WithLp.toLp 2 (fun p : m × n ↦ (T A) p.1 p.2) := by
    apply WithLp.ofLp_injective 2; ext p; exact toProdMatrix_mulVec T A p
  constructor
  · intro hle A
    let v : EuclideanSpace 𝕜 (m × n) := WithLp.toLp 2 (fun q : m × n ↦ A q.1 q.2)
    rw [matrixFrobNorm_apply_eq_toLp (T A), matrixFrobNorm_apply_eq_toLp A, ← hact A]
    exact ((toProdMatrix T).l2_opNorm_mulVec v).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  · intro hF
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
    let A : Matrix m n 𝕜 := Matrix.of fun i j ↦ x.ofLp (i, j)
    have hx : x = WithLp.toLp 2 (fun q : m × n ↦ A q.1 q.2) := by
      apply WithLp.ofLp_injective 2; ext p; rfl
    change ‖(toProdMatrix T).toEuclideanLin x‖ ≤ c * ‖x‖
    rw [hx, hact A, ← matrixFrobNorm_apply_eq_toLp (T A), ← matrixFrobNorm_apply_eq_toLp A]
    exact hF A

/-- `toProdMatrix T` is positive semidefinite if and only if `T` is Frobenius self-adjoint and
Frobenius-nonnegative (`0 ≤ RCLike.re (Aᴴ * T A).trace` for all `A`). -/
theorem posSemidef_toProdMatrix_iff (T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) :
    (toProdMatrix T).PosSemidef ↔
      (∀ A B : Matrix m n 𝕜, ((T A)ᴴ * B).trace = (Aᴴ * T B).trace) ∧
        ∀ A : Matrix m n 𝕜, 0 ≤ RCLike.re (Aᴴ * T A).trace := by
  constructor
  · intro hpsd
    refine ⟨(isHermitian_toProdMatrix_iff T).mp hpsd.isHermitian, fun A ↦ ?_⟩
    have hq := hpsd.re_dotProduct_nonneg (fun p : m × n ↦ A p.1 p.2)
    have hdot :
        star (fun p : m × n ↦ A p.1 p.2) ⬝ᵥ (toProdMatrix T) *ᵥ (fun p : m × n ↦ A p.1 p.2) =
          (Aᴴ * T A).trace := by
      rw [trace_conjTranspose_mul_eq_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [toProdMatrix_mulVec]; rfl
    rwa [hdot] at hq
  · rintro ⟨hself, hnonneg⟩
    have hH : (toProdMatrix T).IsHermitian := (isHermitian_toProdMatrix_iff T).mpr hself
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    let A : Matrix m n 𝕜 := Matrix.of fun i j ↦ x (i, j)
    have hxA : x = fun q : m × n ↦ A q.1 q.2 := rfl
    have hdot : star x ⬝ᵥ (toProdMatrix T) *ᵥ x = (Aᴴ * T A).trace := by
      rw [hxA, trace_conjTranspose_mul_eq_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [toProdMatrix_mulVec]; rfl
    rw [hdot, RCLike.nonneg_iff]
    refine ⟨hnonneg A, ?_⟩
    have hreal : star (Aᴴ * T A).trace = (Aᴴ * T A).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      exact hself A A
    exact RCLike.conj_eq_iff_im.mp hreal

end ToProdMatrixDef

/-- **Frobenius-space linear-operator Matrix Bernstein log tail inequality**: for independent
centered Frobenius self-adjoint random linear maps `T i ω : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜`
with Frobenius operator norm bound `∀ A, matrixFrobNorm (T i ω A) ≤ M * matrixFrobNorm A` and
variance bound `∑ i ∈ s, ∫ ω, toProdMatrix (T i ω) ^ 2 ∂μ ≤ V`, controls the operator norm
deviation tail `t < ‖∑ i ∈ s, T i ω‖_{F → F}` with prefactor `4 * Fintype.card m * Fintype.card n`.
-/
theorem hermitianLinearMap_bernstein_log_tail {𝕜 m n ι Ω : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ι → Ω → (Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜)}
    (hT_ind : iIndepFun (fun i ω ↦ toProdMatrix (T i ω)) μ)
    (hT_meas : ∀ i, AEMeasurable (fun ω ↦ toProdMatrix (T i ω)) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hT_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ,
      ∀ A B : Matrix m n 𝕜, ((T i ω A)ᴴ * B).trace = (Aᴴ * T i ω B).trace)
    (hT_mean : ∀ i ∈ s, ∀ A : Matrix m n 𝕜, ∫ ω, T i ω A ∂μ = 0)
    (hT_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ,
      ∀ A : Matrix m n 𝕜, matrixFrobNorm (T i ω A) ≤ M * matrixFrobNorm A)
    {V : Matrix (m × n) (m × n) 𝕜}
    (hV_le : ∑ i ∈ s, ∫ ω, toProdMatrix (T i ω) ^ 2 ∂μ ≤ V)
    {σSq N c : ℝ} (hσ : ‖V‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | ∃ A : Matrix m n 𝕜,
        t * matrixFrobNorm A < matrixFrobNorm (∑ i ∈ s, T i ω A)} ≤
      4 * (Fintype.card m * Fintype.card n : ℝ) * N ^ (-c) := by
  intro t
  let Z : ι → Ω → Matrix (m × n) (m × n) 𝕜 := fun i ω ↦ toProdMatrix (T i ω)
  have hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian := fun i hi ↦ by
    filter_upwards [hT_herm i hi] with ω hω
    exact (isHermitian_toProdMatrix_iff (T i ω)).mpr hω
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hT_bdd i hi] with ω hω
    exact (l2_opNorm_toProdMatrix_le_iff (T i ω) hM).mpr hω
  have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0 := fun i hi ↦ by
    have hZint : Integrable (Z i) μ := integrable_of_aemeasurable_norm_le (hT_meas i) (hZ_bdd i hi)
    ext p q
    let evalCLM : Matrix (m × n) (m × n) 𝕜 →L[ℝ] 𝕜 :=
      ({ toFun := fun M ↦ M p q
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
         Matrix (m × n) (m × n) 𝕜 →ₗ[ℝ] 𝕜).mkContinuous 1 fun M ↦
        (norm_apply_le_l2_opNorm M p q).trans_eq (one_mul _).symm
    let matEvalCLM : Matrix m n 𝕜 →L[ℝ] 𝕜 :=
      ({ toFun := fun A ↦ A p.1 p.2
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
         Matrix m n 𝕜 →ₗ[ℝ] 𝕜).mkContinuous 1 fun A ↦
        (norm_apply_le_l2_opNorm A p.1 p.2).trans_eq (one_mul _).symm
    have hTi_int : Integrable (fun ω ↦ T i ω (Matrix.single q.1 q.2 1)) μ := by
      refine Integrable.of_bound ?_ (M * matrixFrobNorm (Matrix.single q.1 q.2 (1 : 𝕜))) ?_
      · have hm : AEMeasurable (fun ω ↦ T i ω (Matrix.single q.1 q.2 1)) μ := by
          refine aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun b ↦ ?_
          exact (Matrix.measurable_apply (i := (a, b)) (j := q)).comp_aemeasurable (hT_meas i)
        exact hm.aestronglyMeasurable
      · filter_upwards [hT_bdd i hi] with ω hω
        exact (l2_opNorm_le_matrixFrobNorm _).trans (hω (Matrix.single q.1 q.2 1))
    have h1 := evalCLM.integral_comp_comm hZint
    have h2 := matEvalCLM.integral_comp_comm hTi_int
    change evalCLM (∫ ω, Z i ω ∂μ) = 0
    rw [← h1]
    change ∫ ω, toProdMatrix (T i ω) p q ∂μ = 0
    simp only [toProdMatrix_apply]
    change ∫ ω, matEvalCLM (T i ω (Matrix.single q.1 q.2 1)) ∂μ = 0
    rw [h2, hT_mean i hi (Matrix.single q.1 q.2 1), map_zero]
  have ht_nn : 0 ≤ t := by
    have hσ_nn : 0 ≤ σSq := (norm_nonneg V).trans hσ
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
    positivity
  have htail := matrix_bernstein_hermitian_log_tail hT_ind hT_meas hM hZ_herm hZ_mean hZ_bdd
    hV_le hσ hN hc
  have hev :
      {ω | ∃ A : Matrix m n 𝕜, t * matrixFrobNorm A < matrixFrobNorm (∑ i ∈ s, T i ω A)} =
        {ω | t < ‖∑ i ∈ s, Z i ω‖} := by
    ext ω
    have hsumZ : ∑ i ∈ s, Z i ω = toProdMatrix (∑ i ∈ s, T i ω) := by
      change ∑ i ∈ s, toProdMatrix (T i ω) = toProdMatrix (∑ i ∈ s, T i ω)
      rw [← map_sum]
    simp only [Set.mem_ofPred_eq, hsumZ]
    simp_rw [← not_le]
    rw [← not_forall, not_iff_not, l2_opNorm_toProdMatrix_le_iff _ ht_nn]
    simp only [LinearMap.sum_apply]
  rw [hev]
  simpa [Fintype.card_prod, Nat.cast_mul] using htail

/-- Companion form of `hermitianLinearMap_bernstein_log_tail` expressed directly in terms of the
spectral norm `‖∑ i ∈ s, toProdMatrix (T i ω)‖`. -/
theorem hermitianLinearMap_bernstein_log_tail_toProdMatrix {𝕜 m n ι Ω : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ι → Ω → (Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜)}
    (hT_ind : iIndepFun (fun i ω ↦ toProdMatrix (T i ω)) μ)
    (hT_meas : ∀ i, AEMeasurable (fun ω ↦ toProdMatrix (T i ω)) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hT_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ,
      ∀ A B : Matrix m n 𝕜, ((T i ω A)ᴴ * B).trace = (Aᴴ * T i ω B).trace)
    (hT_mean : ∀ i ∈ s, ∀ A : Matrix m n 𝕜, ∫ ω, T i ω A ∂μ = 0)
    (hT_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ,
      ∀ A : Matrix m n 𝕜, matrixFrobNorm (T i ω A) ≤ M * matrixFrobNorm A)
    {V : Matrix (m × n) (m × n) 𝕜}
    (hV_le : ∑ i ∈ s, ∫ ω, toProdMatrix (T i ω) ^ 2 ∂μ ≤ V)
    {σSq N c : ℝ} (hσ : ‖V‖ ≤ σSq) (hN : 1 ≤ N) (hc : 0 < c) :
    let t : ℝ := Real.sqrt (2 * c * σSq * Real.log N) + (2 / 3) * c * M * Real.log N
    μ.real {ω | t < ‖∑ i ∈ s, toProdMatrix (T i ω)‖} ≤
      4 * (Fintype.card m * Fintype.card n : ℝ) * N ^ (-c) := by
  intro t
  have ht_nn : 0 ≤ t := by
    have hσ_nn : 0 ≤ σSq := (norm_nonneg V).trans hσ
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
    positivity
  have hmain := hermitianLinearMap_bernstein_log_tail hT_ind hT_meas hM hT_herm hT_mean hT_bdd
    hV_le hσ hN hc
  have hev :
      {ω | t < ‖∑ i ∈ s, toProdMatrix (T i ω)‖} =
        {ω | ∃ A : Matrix m n 𝕜,
          t * matrixFrobNorm A < matrixFrobNorm (∑ i ∈ s, T i ω A)} := by
    ext ω
    have hsumZ : ∑ i ∈ s, toProdMatrix (T i ω) = toProdMatrix (∑ i ∈ s, T i ω) := by
      rw [← map_sum]
    simp only [Set.mem_ofPred_eq, hsumZ]
    simp_rw [← not_le]
    rw [← not_forall, not_iff_not, l2_opNorm_toProdMatrix_le_iff _ ht_nn]
    simp only [LinearMap.sum_apply]
  rwa [hev]

end LinearOperatorBernstein

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma l2_opNorm_complex_row_I_zero :
    ‖(Matrix.of ![![(Complex.I : ℂ), 0]] : Matrix (Fin 1) (Fin 2) ℂ)‖ = 1 := by
  let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(Complex.I : ℂ), 0]]
  refine le_antisymm ?_ ?_
  · refine (l2_opNorm_le_matrixFrobNorm A).trans_eq ?_
    rw [matrixFrobNorm_def, Fin.sum_univ_one, Fin.sum_univ_two]; simp [A]
  · simpa [A] using norm_apply_le_l2_opNorm A 0 0

/-- Non-vacuity complex witness on `Fin 1 × Fin 2`: eight i.i.d. Rademacher multiples of the
non-real matrix `![![Complex.I, 0]]` satisfy every hypothesis of
`matrix_bernstein_rectangular_norm_rclike` at threshold `t = 8` with strictly positive tail
probability and nontrivial upper bound `< 1`. -/
theorem matrix_bernstein_rectangular_complex_witness :
    ∃ (μ : Measure (Fin 8 → Bool)) (Z : Fin 8 → (Fin 8 → Bool) → Matrix (Fin 1) (Fin 2) ℂ)
      (V₁ : Matrix (Fin 1) (Fin 1) ℂ) (V₂ : Matrix (Fin 2) (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂) ∧
      (∃ i ω r c, (Z i ω r c).im ≠ 0) ∧
      0 < μ.real {ω | (8 : ℝ) ≤ ‖∑ i : Fin 8, Z i ω‖} ∧
      μ.real {ω | (8 : ℝ) ≤ ‖∑ i : Fin 8, Z i ω‖} ≤
        4 * (Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℝ) *
          Real.exp (-((8 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 8 / 3)) ∧
      4 * (Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℝ) *
          Real.exp (-((8 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 8 / 3)) < 1 := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change ((2 : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    norm_num [ENNReal.inv_mul_cancel]
  let μ : Measure (Fin 8 → Bool) := Measure.pi fun _ : Fin 8 ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(Complex.I : ℂ), 0]]
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Z : Fin 8 → (Fin 8 → Bool) → Matrix (Fin 1) (Fin 2) ℂ := fun i ω ↦ sgn (ω i) • A
  let V₁ : Matrix (Fin 1) (Fin 1) ℂ := (8 : ℝ) • (A * Aᴴ)
  let V₂ : Matrix (Fin 2) (Fin 2) ℂ := (8 : ℝ) • (Aᴴ * A)
  have hind : iIndepFun Z μ :=
    (iIndepFun_pi fun (_ : Fin 8) ↦ aemeasurable_id).comp
      (fun _ b ↦ sgn b • A) (fun _ ↦ measurable_of_finite _)
  have hmeas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (measurable_of_finite (Z i)).aemeasurable
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i _
    have hmp : MeasurePreserving (fun ω : Fin 8 → Bool ↦ ω i) μ ν :=
      measurePreserving_eval (fun _ : Fin 8 ↦ ν) i
    change ∫ ω, (fun b : Bool ↦ sgn b • A) (ω i) ∂μ = 0
    rw [← integral_map (f := fun b : Bool ↦ sgn b • A)
      (measurable_pi_apply (X := fun _ : Fin 8 ↦ Bool) i).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable,
      hmp.map_eq, integral_fintype Integrable.of_finite]
    simp [ν, sgn]
  have hAnorm : ‖A‖ = 1 := l2_opNorm_complex_row_I_zero
  have hZnorm (i : Fin 8) (ω : Fin 8 → Bool) : ‖Z i ω‖ = 1 := by
    have hsgn : ‖sgn (ω i)‖ = 1 := by cases ω i <;> simp [sgn]
    have hsm : Z i ω = ((sgn (ω i) : ℂ)) • A := by simp [Z]
    rw [hsm, norm_smul, Complex.norm_real, hsgn, one_mul, hAnorm]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 :=
    fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ (hZnorm i ω).le
  have hsq₁ (i : Fin 8) (ω : Fin 8 → Bool) : Z i ω * (Z i ω)ᴴ = A * Aᴴ := by
    have hsgn2 : sgn (ω i) * sgn (ω i) = 1 := by cases ω i <;> norm_num [sgn]
    change (sgn (ω i) • A) * (sgn (ω i) • A)ᴴ = A * Aᴴ
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsgn2,
      one_smul]
  have hsq₂ (i : Fin 8) (ω : Fin 8 → Bool) : (Z i ω)ᴴ * Z i ω = Aᴴ * A := by
    have hsgn2 : sgn (ω i) * sgn (ω i) = 1 := by cases ω i <;> norm_num [sgn]
    change (sgn (ω i) • A)ᴴ * (sgn (ω i) • A) = Aᴴ * A
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsgn2,
      one_smul]
  have hV₁ : ∑ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁ := by
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ = A * Aᴴ := by
      intro i _; simp_rw [hsq₁ i]; rw [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    exact le_rfl
  have hV₂ : ∑ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂ := by
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ = Aᴴ * A := by
      intro i _; simp_rw [hsq₂ i]; rw [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    exact le_rfl
  have him : ∃ i ω r c, (Z i ω r c).im ≠ 0 := ⟨0, fun _ ↦ true, 0, 0, by simp [Z, sgn, A]⟩
  have hpos_prob : 0 < μ.real {ω | (8 : ℝ) ≤ ‖∑ i : Fin 8, Z i ω‖} := by
    let ω₀ : Fin 8 → Bool := fun _ ↦ true
    have hω₀_mem : ω₀ ∈ {ω | (8 : ℝ) ≤ ‖∑ i : Fin 8, Z i ω‖} := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 8)), Z i ω₀ = A := by
        intro i _; simp [Z, ω₀, sgn]
      have hsum : ∑ i : Fin 8, Z i ω₀ = ((8 : ℝ) : ℂ) • A := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
        exact (RCLike.real_smul_eq_coe_smul (8 : ℝ) A).symm
      rw [Set.mem_ofPred_eq, hsum, norm_smul, Complex.norm_real, hAnorm]; norm_num
    have hsing : 0 < μ.real {ω₀} := by
      rw [Measure.real, show {ω₀} = Set.pi Set.univ fun _ : Fin 8 ↦ ({true} : Set Bool) by
        ext ω; simp [funext_iff, ω₀], Measure.pi_pi]
      have hνt : ν {true} = 2⁻¹ := by simp [ν]
      simp [hνt]
    exact hsing.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem))
  have htail := (matrix_bernstein_rectangular_norm_rclike hind hmeas zero_le_one hmean hbdd hV₁ hV₂
    (by norm_num : (0 : ℝ) ≤ 8)).trans
    (mul_le_mul_of_nonneg_right (two_mul_card_add_le_four (Fin 1) (Fin 2)) (by positivity))
  have hmax : max ‖V₁‖ ‖V₂‖ = 8 := by
    have hV₁_norm : ‖V₁‖ = 8 := by
      have h1 : V₁ = ((8 : ℝ) : ℂ) • (A * Aᴴ) :=
        (RCLike.real_smul_eq_coe_smul (8 : ℝ) (A * Aᴴ)).symm
      have hAA : ‖A * Aᴴ‖ = 1 := by
        simpa [l2_opNorm_conjTranspose, hAnorm] using l2_opNorm_conjTranspose_mul_self Aᴴ
      rw [h1, norm_smul, Complex.norm_real, hAA]; norm_num
    have hV₂_norm : ‖V₂‖ = 8 := by
      have h2 : V₂ = ((8 : ℝ) : ℂ) • (Aᴴ * A) :=
        (RCLike.real_smul_eq_coe_smul (8 : ℝ) (Aᴴ * A)).symm
      rw [h2, norm_smul, Complex.norm_real, l2_opNorm_conjTranspose_mul_self A, hAnorm]
      norm_num
    rw [hV₁_norm, hV₂_norm, max_self]
  have hlt_one :
      4 * (Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℝ) *
          Real.exp (-((8 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 8 / 3)) < 1 := by
    rw [hmax, Fintype.card_fin, Fintype.card_fin]
    have hcard : (4 : ℝ) * ((1 : ℕ) + (2 : ℕ) : ℝ) = 12 := by norm_num
    have hexp_eq : -((8 : ℝ) ^ 2 / 2) / (8 + 1 * 8 / 3) = -(3 : ℝ) := by norm_num
    rw [hcard, hexp_eq, Real.exp_neg]
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : (12 : ℝ) < Real.exp 3 := by
      have hp : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    rw [mul_inv_lt_iff₀ (Real.exp_pos 3)]; linarith
  exact ⟨μ, Z, V₁, V₂, hμ_prob, hind, hmeas, hmean, hbdd, hV₁, hV₂, him, hpos_prob, htail, hlt_one⟩

/-- Negative sharpness witness on `m = Fin 0, n = Fin 0` at `t = 0`: every hypothesis of
`matrix_bernstein_rectangular_norm_rclike` except `[Nonempty (m ⊕ n)]` (or `0 < t`) holds, yet the
tail probability equals `1` while the RHS bound equals `0`. -/
theorem not_matrix_bernstein_rectangular_empty_zero_threshold :
    let μ : Measure Unit := Measure.dirac ()
    let Z : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℂ := fun _ _ ↦ 0
    let V₁ : Matrix (Fin 0) (Fin 0) ℂ := 0
    let V₂ : Matrix (Fin 0) (Fin 0) ℂ := 0
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂) ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
      4 * (Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℝ) *
          Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
        4 * (Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℝ) *
          Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3))) := by
  let μ : Measure Unit := Measure.dirac ()
  let Z : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℂ := fun _ _ ↦ 0
  let V₁ : Matrix (Fin 0) (Fin 0) ℂ := 0
  let V₂ : Matrix (Fin 0) (Fin 0) ℂ := 0
  have hind : iIndepFun Z μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS1 : S = {0} := by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by obtain ⟨j, hj⟩ := hSne; rwa [hi, ← Fin.eq_zero j]⟩
      subst hS1; simp
  have hlhs : μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by simp [probReal_univ]
  refine ⟨inferInstance, hind, fun _ ↦ aemeasurable_const, fun _ _ ↦ by simp,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp, by simp, by simp,
    hlhs, by simp, by rw [hlhs]; simp⟩

end Witnesses

end Matrix

end
