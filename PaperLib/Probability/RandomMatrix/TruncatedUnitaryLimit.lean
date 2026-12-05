module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.ComplexGinibre
public import PaperLib.Probability.RandomMatrix.TruncatedUnitary
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Topology.Instances.Matrix

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Asymptotic Gaussian Limit of Truncated Unitary Matrices

Weak convergence of `ProbabilityTheory.scaledTruncatedUnitaryMeasure n L` to
`ProbabilityTheory.stdComplexGaussianMatrix n n` as `L → ∞`, with polynomial-growth moment
convergence.

## Main declarations

* `ae_posDef_conjTranspose_mul_self_stdComplexGaussianMatrix`,
  `tendsto_scaledTruncatedUnitaryMeasure`, `tendsto_of_eq_scaledTruncatedUnitaryMeasure`,
  `tendsto_toProbabilityMeasure_of_eq_scaledTruncatedUnitaryMeasure`,
  `tendstoInDistribution_scaledTruncatedUnitaryMeasure`, `tendsto_pi_of_tendsto_probabilityMeasure`,
  `tendsto_pi_toProbabilityMeasure_of_tendsto`, `tendsto_pi_scaledTruncatedUnitaryMeasure`,
  `integrable_pi_of_entryMomentBound`, `integrable_pi_scaledTruncatedUnitary_or_ginibre`,
  `tendsto_pi_integral_of_entryMomentBound`,
  `tendsto_pi_integral_scaledTruncatedUnitary_or_ginibre`,
  `tendsto_integral_scaledTruncatedUnitaryMeasure_of_polynomialGrowth`,
  `scaledTruncatedUnitaryLimit_one_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators BoundedContinuousFunction ComplexOrder ENNReal InnerProductSpace Matrix
  NNReal Topology

namespace ProbabilityTheory

local instance instSecondCountableUnitaryGroupFinLimit (L : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin L) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin L) (Fin L) ℂ) Subtype.val

local instance instBorelSpaceUnitaryGroupFinLimit (L : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin L) ℂ) := Subtype.borelSpace _

local instance instMeasurableMul₂UnitaryGroupFinLimit (L : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin L) ℂ) := ContinuousMul.measurableMul₂

/-! ### Rectangular Ginibre Gram Nonsingularity -/
private lemma star_mul_self_re_limit (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- For `n ≤ L`, the Gram matrix `Zᴴ * Z` of an `L × n` standard complex Gaussian (Ginibre)
matrix is almost surely strictly positive definite. -/
theorem ae_posDef_conjTranspose_mul_self_stdComplexGaussianMatrix {n L : ℕ} (hn : n ≤ L) :
    ∀ᵐ Z : Matrix (Fin L) (Fin n) ℂ ∂stdComplexGaussianMatrix L n, (Zᴴ * Z).PosDef := by
  rw [stdComplexGaussianMatrix_def]
  filter_upwards [ae_mem_posSemidef_conjTranspose_mul L n 0 1,
    stdComplexGaussianMatrix_def L n ▸
      ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hn] with Z hpsd hdet
  exact hpsd.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet)

/-! ### Polar Coupling and Weak Convergence to Complex Ginibre -/
section PolarAndWeakLimit
open scoped MatrixOrder Matrix.Norms.L2Operator
private def polarFactor {L n : ℕ} (Z : Matrix (Fin L) (Fin n) ℂ) : Matrix (Fin L) (Fin n) ℂ :=
  Z * (CFC.sqrt (Zᴴ * Z))⁻¹

private lemma measurable_matrix_nonsing_inv (n : ℕ) :
    Measurable (Inv.inv : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    rw [show (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹ i j) = fun M ↦ (M.det)⁻¹ * M.adjugate i j by
      ext M; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (continuous_id.matrix_det.measurable.inv).mul
      ((continuous_apply_apply i j).comp continuous_id.matrix_adjugate).measurable

private lemma measurable_polarFactor (L n : ℕ) : Measurable (polarFactor (L := L) (n := n)) :=
  (continuous_fst.matrix_mul continuous_snd).measurable.comp (measurable_id.prodMk
    ((measurable_matrix_nonsing_inv n).comp (CFC.continuousOn_sqrt.comp_continuous
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) fun Z ↦
        Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self Z)).measurable))

private lemma polarFactor_unitary_mul {L n : ℕ} (U : Matrix.unitaryGroup (Fin L) ℂ)
    (Z : Matrix (Fin L) (Fin n) ℂ) : polarFactor ((U : Matrix (Fin L) (Fin L) ℂ) * Z) =
      (U : Matrix (Fin L) (Fin L) ℂ) * polarFactor Z := by
  have hg : ((U : Matrix (Fin L) (Fin L) ℂ) * Z)ᴴ *
      ((U : Matrix (Fin L) (Fin L) ℂ) * Z) = Zᴴ * Z := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Z,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul]
  simp only [polarFactor, hg, Matrix.mul_assoc]

private lemma polarFactor_conjTranspose_mul_self {L n : ℕ} {Z : Matrix (Fin L) (Fin n) ℂ}
    (hZ : (Zᴴ * Z).PosDef) : (polarFactor Z)ᴴ * polarFactor Z = 1 := by
  set H := CFC.sqrt (Zᴴ * Z)
  have hpsd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Zᴴ * Z))
  have hsq : H * H = Zᴴ * Z :=
    CFC.sqrt_mul_sqrt_self (Zᴴ * Z) (Matrix.nonneg_iff_posSemidef.mpr hZ.posSemidef)
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr fun h0 ↦ lt_irrefl (0 : ℂ) (by
    have h := hZ.det_pos; rw [← hsq, Matrix.det_mul, h0, mul_zero] at h; exact h)
  calc (polarFactor Z)ᴴ * polarFactor Z = (H⁻¹)ᴴ * (Zᴴ * Z) * H⁻¹ := by
        simp only [polarFactor, H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (H⁻¹ * H) * (H * H⁻¹) := by
        rw [Matrix.conjTranspose_nonsing_inv, hpsd.isHermitian.eq, ← hsq]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul H hdet, Matrix.mul_nonsing_inv H hdet, Matrix.one_mul]

private lemma map_polarFactor_stdComplexGaussianMatrix {n L : ℕ} (hn : n ≤ L) :
    (stdComplexGaussianMatrix L n).map polarFactor = unitaryCornerMeasure L n L le_rfl hn := by
  let μH := unitaryHaarProbMeasure L; let γ := stdComplexGaussianMatrix L n; ext s hs
  let E : Set (Matrix.unitaryGroup (Fin L) ℂ × Matrix (Fin L) (Fin n) ℂ) :=
    {p | (p.1 : Matrix (Fin L) (Fin L) ℂ) * polarFactor p.2 ∈ s}
  have hE : MeasurableSet E := hs.preimage ((continuous_fst.matrix_mul continuous_snd).measurable
    |>.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_polarFactor L n).comp measurable_snd)))
  have hlhs : (μH.prod γ) E = (γ.map polarFactor) s := by
    rw [Measure.prod_apply hE]
    have hconst (U : Matrix.unitaryGroup (Fin L) ℂ) :
        γ (Prod.mk U ⁻¹' E) = (γ.map polarFactor) s := by
      have hUm : Measurable fun Z : Matrix (Fin L) (Fin n) ℂ ↦
          (U : Matrix (Fin L) (Fin L) ℂ) * Z :=
        (continuous_const.matrix_mul continuous_id).measurable
      rw [show Prod.mk U ⁻¹' E = (fun Z ↦ (U : Matrix (Fin L) (Fin L) ℂ) * Z) ⁻¹'
          (polarFactor ⁻¹' s) by ext Z; simp [E, ← polarFactor_unitary_mul U Z],
        ← Measure.map_apply hUm (hs.preimage (measurable_polarFactor L n)),
        map_mul_left_stdComplexGaussianMatrix L n (Matrix.mem_unitaryGroup_iff.mp U.2),
        Measure.map_apply (measurable_polarFactor L n) hs]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  have hrhs : (μH.prod γ) E = unitaryCornerMeasure L n L le_rfl hn s := by
    rw [Measure.prod_apply_symm hE]; let sub := fun W : Matrix.unitaryGroup (Fin L) ℂ ↦
      (W : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE le_rfl) (Fin.castLE hn)
    have hsub : Measurable sub := Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply (i := Fin.castLE le_rfl i) (j := Fin.castLE hn j)).comp
        measurable_subtype_coe
    have hae : ∀ᵐ Z ∂γ, μH ((fun U ↦ (U, Z)) ⁻¹' E) = unitaryCornerMeasure L n L le_rfl hn s := by
      filter_upwards [ae_posDef_conjTranspose_mul_self_stdComplexGaussianMatrix hn] with Z hZ
      obtain ⟨VZ, hVZ⟩ := exists_unitaryGroup_cols_eq hn _ (polarFactor_conjTranspose_mul_self hZ)
      have hVZm : Measurable (· * VZ : Matrix.unitaryGroup (Fin L) ℂ → _) :=
        measurable_id.mul_const VZ
      rw [show (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ (U, Z)) ⁻¹' E =
          (fun U ↦ U * VZ) ⁻¹' (sub ⁻¹' s) by
        ext U; have hp : (U : Matrix (Fin L) (Fin L) ℂ) * polarFactor Z = sub (U * VZ) := by
          rw [← hVZ]; ext i j; simp [sub, Matrix.mul_apply, Fin.castLE]
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hp],
        ← Measure.map_apply hVZm (hs.preimage hsub), map_mul_right_unitaryHaarProbMeasure VZ,
        unitaryCornerMeasure_def, Measure.map_apply hsub hs]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact hlhs.symm.trans hrhs

private def normalizedGram {L n : ℕ} (Z : Matrix (Fin L) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (L : ℝ)⁻¹ • (Zᴴ * Z)

private lemma nonneg_normalizedGram {L n : ℕ} (Z : Matrix (Fin L) (Fin n) ℂ) :
    0 ≤ normalizedGram Z := smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
  (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self Z))

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    r • M = (r : ℂ) • M := by ext; simp [Complex.real_smul]

private lemma nonsing_inv_real_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, Complex.ofReal_inv]
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc', one_smul, Matrix.mul_nonsing_inv M hM]
  · have hdet0 : M.det = 0 := not_ne_iff.mp fun h ↦ hM (isUnit_iff_ne_zero.mpr h)
    have hcM : ¬ IsUnit ((c : ℂ) • M).det := by rw [Matrix.det_smul, hdet0, mul_zero]; simp
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hcM,
      smul_zero]

private lemma map_scaled_coupled_stdComplexGaussianMatrix {n L : ℕ} (hn : n ≤ L) (hL : 0 < L) :
    (stdComplexGaussianMatrix L n).map (fun Z ↦ Z.submatrix (Fin.castLE hn) id *
      (CFC.sqrt (normalizedGram Z))⁻¹) = scaledTruncatedUnitaryMeasure n L hn := by
  have hsmul : Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt L : ℝ) : ℂ) • A :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply
  have hsub : Measurable fun B : Matrix (Fin L) (Fin n) ℂ ↦
      B.submatrix (Fin.castLE hn) (Fin.castLE le_rfl) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  rw [scaledTruncatedUnitaryMeasure_def,
    ← map_submatrix_castLE_unitaryCornerMeasure hn le_rfl le_rfl hn,
    ← map_polarFactor_stdComplexGaussianMatrix hn,
    Measure.map_map hsub (measurable_polarFactor L n),
    Measure.map_map hsmul (hsub.comp (measurable_polarFactor L n))]; congr 1; ext Z : 1
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hscale : CFC.sqrt (Zᴴ * Z) = Real.sqrt L • CFC.sqrt (normalizedGram Z) := by
    refine CFC.sqrt_unique ?_ (smul_nonneg hs.le (CFC.sqrt_nonneg _))
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg L), CFC.sqrt_mul_sqrt_self _ (nonneg_normalizedGram Z),
      normalizedGram, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), one_smul]
  simp only [Function.comp_apply, show (Fin.castLE le_rfl : Fin n → Fin n) = id by ext; rfl]
  rw [show (polarFactor Z).submatrix (Fin.castLE hn) id =
      Z.submatrix (Fin.castLE hn) id * (CFC.sqrt (Zᴴ * Z))⁻¹ by
        ext i j; simp [polarFactor, Matrix.mul_apply],
    hscale, nonsing_inv_real_smul hs.ne', ← real_smul_eq_complex_smul, Algebra.mul_smul_comm,
    smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

private lemma l2OpNorm_sq_le_sum_entry_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ Real.sqrt S := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x)),
      show ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) x‖ ^ 2 =
        ∑ i : Fin n, ‖∑ j : Fin n, A i j * x.ofLp j‖ ^ 2 by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct],
      show (Real.sqrt S * ‖x‖) ^ 2 =
        ∑ i : Fin n, (∑ j : Fin n, ‖A i j‖ ^ 2) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 by
        rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact Finset.sum_mul _ _ _]
    exact Finset.sum_le_sum fun i _ ↦
      ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul]))).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))
  exact ((sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg S)).mpr hop).trans_eq (Real.sq_sqrt hS)

private lemma integrable_l2OpNorm_sq_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {F : Ω → Matrix (Fin n) (Fin n) ℂ} (hF : Measurable F) {B : ℝ}
    (h : ∀ i j, Integrable (fun ω ↦ ‖F ω i j‖ ^ 2) μ ∧ ∫ ω, ‖F ω i j‖ ^ 2 ∂μ ≤ B) :
    Integrable (fun ω ↦ ‖F ω‖ ^ 2) μ ∧ ∫ ω, ‖F ω‖ ^ 2 ∂μ ≤ (n : ℝ) ^ 2 * B := by
  have hdom := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (h i j).1
  have hint : Integrable (fun ω ↦ ‖F ω‖ ^ 2) μ := hdom.mono'
    ((continuous_norm.pow 2).measurable.comp hF).aestronglyMeasurable (Filter.Eventually.of_forall
      fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact l2OpNorm_sq_le_sum_entry_sq (F ω))
  refine ⟨hint, (integral_mono hint hdom fun ω ↦ l2OpNorm_sq_le_sum_entry_sq (F ω)).trans ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h i j).1]
  exact (Finset.sum_le_sum fun i _ ↦ (integral_finsetSum _ fun j _ ↦ (h i j).1).trans_le
    (Finset.sum_le_sum fun j _ ↦ (h i j).2)).trans_eq (by simp [sq, mul_assoc])

private def rowCenteredGramEntry {n : ℕ} (i j : Fin n) (v : Fin n → ℂ) : ℂ :=
  star (v i) * v j - (1 : Matrix (Fin n) (Fin n) ℂ) i j

private lemma integral_row_gram_entry_eq_zero {n L : ℕ} (r : Fin L) (i j : Fin n) :
    ∫ Z, rowCenteredGramEntry i j (fun k ↦ Z r k) ∂stdComplexGaussianMatrix L n = 0 := by
  have hrow : Measurable fun Z : Matrix (Fin L) (Fin n) ℂ ↦ fun k ↦ Z r k :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hcont : Continuous (rowCenteredGramEntry i j) := by unfold rowCenteredGramEntry; fun_prop
  rw [← integral_map hrow.aemeasurable hcont.aestronglyMeasurable,
    map_row_stdComplexGaussianMatrix L n r]
  have hint := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin n → ℂ) 1 j i
  have hval := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) j i
  simp only [Pi.zero_apply, sub_zero, mul_comm _ (star _)] at hint hval
  dsimp only [rowCenteredGramEntry]; rw [integral_sub hint (integrable_const _), hval,
    show (1 : Matrix (Fin n) (Fin n) ℂ) j i = (1 : Matrix _ _ ℂ) i j by simp [Matrix.one_apply,
      eq_comm], integral_const, probReal_univ, one_smul, sub_self]

private lemma integrable_and_integral_norm_sq_normalizedGram_sub_one_le {n L : ℕ} (hL : 0 < L) :
    Integrable (fun Z ↦ ‖normalizedGram Z - 1‖ ^ 2) (stdComplexGaussianMatrix L n) ∧
      ∫ Z, ‖normalizedGram Z - 1‖ ^ 2 ∂stdComplexGaussianMatrix L n ≤ (15 * (n : ℝ) ^ 2) / L := by
  let γ := stdComplexGaussianMatrix L n; have : IsProbabilityMeasure γ := inferInstance
  have hG : Continuous (normalizedGram (L := L) (n := n)) := by unfold normalizedGram; fun_prop
  have hrow_indep :
      iIndepFun (fun (r : Fin L) (Z : Matrix (Fin L) (Fin n) ℂ) ↦ Z r) γ := by
    dsimp only [γ]; rw [stdComplexGaussianMatrix_def]
    exact iIndepFun_row_complexGaussianMatrix L n 0 1
  have hentry_int (i j : Fin n) : Integrable (fun Z ↦ ‖(normalizedGram Z - 1) i j‖ ^ 2) γ ∧
      ∫ Z, ‖(normalizedGram Z - 1) i j‖ ^ 2 ∂γ ≤ 15 * (L : ℝ)⁻¹ := by
    let W (r : Fin L) (Z : Matrix (Fin L) (Fin n) ℂ) := rowCenteredGramEntry i j fun k ↦ Z r k
    have hW_cont (r : Fin L) : Continuous (W r) := by unfold W rowCenteredGramEntry; fun_prop
    have hW_pt (r : Fin L) (Z : Matrix (Fin L) (Fin n) ℂ) :
        ‖W r Z‖ ^ 2 ≤ 3 * ((‖Z r i‖ ^ 2) ^ 2 + (‖Z r j‖ ^ 2) ^ 2 + 1) := by
      have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
        simp only [Matrix.one_apply]; split_ifs <;> simp
      have ht : ‖W r Z‖ ≤ ‖Z r i‖ * ‖Z r j‖ + 1 :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_star]; linarith)
      nlinarith [norm_nonneg (W r Z), sq_nonneg (‖Z r i‖ - ‖Z r j‖),
        sq_nonneg (‖Z r i‖ ^ 2 - ‖Z r j‖ ^ 2), sq_nonneg (‖Z r i‖ ^ 2 - 1),
        sq_nonneg (‖Z r j‖ ^ 2 - 1)]
    have hW_sq (r : Fin L) : Integrable (fun Z ↦ ‖W r Z‖ ^ 2) γ ∧ ∫ Z, ‖W r Z‖ ^ 2 ∂γ ≤ 15 := by
      have hi2 := integrable_norm_sq_pow_entry_stdComplexGaussianMatrix (m := L) (n := n) r i 2
      have hj2 := integrable_norm_sq_pow_entry_stdComplexGaussianMatrix (m := L) (n := n) r j 2
      have hdom := ((hi2.add hj2).add (integrable_const 1)).const_mul 3
      have hint : Integrable (fun Z ↦ ‖W r Z‖ ^ 2) γ := hdom.mono' (by fun_prop)
        (Filter.Eventually.of_forall fun Z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hW_pt r Z)
      refine ⟨hint, (integral_mono hint hdom (hW_pt r)).trans_eq ((integral_const_mul _ _).trans
        ((congrArg (3 * ·) ((integral_add (hi2.add hj2) (integrable_const 1)).trans
          ((congrArg (· + _) (integral_add hi2 hj2)).trans (by rw [integral_const, probReal_univ,
            one_smul, integral_norm_sq_pow_entry_stdComplexGaussianMatrix r i 2,
            integral_norm_sq_pow_entry_stdComplexGaussianMatrix r j 2])))).trans (by norm_num)))⟩
    have hprod (r s : Fin L) : Integrable (fun Z ↦ star (W r Z) * W s Z) γ :=
      ((hW_sq r).1.add (hW_sq s).1).mono' (by fun_prop) (Filter.Eventually.of_forall fun Z ↦ by
        simp only [Pi.add_apply, norm_mul, norm_star]; nlinarith [sq_nonneg (‖W r Z‖ - ‖W s Z‖)])
    have hpair (r s : Fin L) : Integrable (fun Z ↦ (star (W r Z) * W s Z).re) γ :=
      Complex.reCLM.integrable_comp (hprod r s)
    have hoff (r s : Fin L) (hrs : r ≠ s) : ∫ Z, (star (W r Z) * W s Z).re ∂γ = 0 := by
      have hm : Measurable (rowCenteredGramEntry i j) := by unfold rowCenteredGramEntry; fun_prop
      have h := ((hrow_indep.indepFun hrs).comp (continuous_star.measurable.comp hm) hm)
        |>.integral_mul_eq_mul_integral (continuous_star.comp (hW_cont r)).aestronglyMeasurable
          (hW_cont s).aestronglyMeasurable
      change ∫ Z, star (W r Z) * W s Z ∂γ = (∫ Z, star (W r Z) ∂γ) * (∫ Z, W s Z ∂γ) at h
      rw [integral_row_gram_entry_eq_zero s i j, mul_zero] at h
      exact (Complex.reCLM.integral_comp_comm (hprod r s)).trans (by rw [h]; rfl)
    have hId (Z : Matrix (Fin L) (Fin n) ℂ) : ‖(normalizedGram Z - 1) i j‖ ^ 2 =
        ((L : ℝ)⁻¹) ^ 2 * ∑ r : Fin L, ∑ s : Fin L, (star (W r Z) * W s Z).re := by
      have hent : (normalizedGram Z - 1) i j = (L : ℝ)⁻¹ • ∑ r : Fin L, W r Z := by
        simp only [normalizedGram, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, W, rowCenteredGramEntry, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.real_smul,
          Complex.ofReal_inv, Complex.ofReal_natCast, mul_sub]
        rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hL.ne')]
      rw [hent, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)), mul_pow,
        ← star_mul_self_re_limit (∑ r : Fin L, W r Z), star_sum, Finset.sum_mul, Complex.re_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Complex.re_sum])
    have hsum_int := (integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hpair r s).const_mul (((L : ℝ)⁻¹) ^ 2)
    refine ⟨hsum_int.congr (Filter.Eventually.of_forall fun Z ↦ (hId Z).symm), ?_⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall hId), integral_const_mul,
      integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hpair r s]
    have hinner (r : Fin L) : ∫ Z, (∑ s : Fin L, (star (W r Z) * W s Z).re) ∂γ ≤ 15 := by
      rw [integral_finsetSum _ fun s _ ↦ hpair r s, Finset.sum_eq_single r
        (fun s _ hsr ↦ hoff r s hsr.symm) (by simp)]
      simp_rw [star_mul_self_re_limit]; exact (hW_sq r).2
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hinner r)
      (sq_nonneg _)).trans_eq (by
        have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'; simp; field_simp [hL_ne])
  have hr := integrable_l2OpNorm_sq_of_entries (hG.sub continuous_const).measurable hentry_int
  exact ⟨hr.1, hr.2.trans_eq (by ring)⟩

private lemma continuousWithinAt_inv_cfc_sqrt_one (n : ℕ) :
    ContinuousWithinAt (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (CFC.sqrt M)⁻¹) {M | 0 ≤ M} 1 :=
  (continuousAt_id.matrix_inv (by simp [CFC.sqrt_one] :
    (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)).comp_continuousWithinAt
    (CFC.continuousOn_sqrt 1 (Set.mem_ofPred.mpr zero_le_one))

private lemma tendsto_scaledTruncatedUnitaryMeasure_pos {n : ℕ} (hn_pos : 0 < n) : Filter.Tendsto
    (fun L : {L : ℕ // n ≤ L} ↦ (scaledTruncatedUnitaryMeasure n L.1 L.2).toProbabilityMeasure)
    Filter.atTop (nhds (stdComplexGaussianMatrix n n).toProbabilityMeasure) := by
  rw [MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨MF, hF_bdd⟩ ⟨K, hF_lip⟩; have hF_cont : Continuous F := hF_lip.continuous
  let M' : ℝ := max 0 MF; have hM'_nn : 0 ≤ M' := le_max_left 0 MF
  have hF_bound (A : Matrix (Fin n) (Fin n) ℂ) : ‖F A‖ ≤ |F 0| + M' := by
    have hd := hF_bdd A 0; rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F A) (F 0), le_max_right 0 MF]
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * ((K : ℝ) + 1) * ((n : ℝ) ^ 2 + 2)); have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_inv_cfc_sqrt_one n) η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M' * (15 * (n : ℝ) ^ 2)) / (ε * δ ^ 2))
  refine ⟨⟨max n N₀, le_max_left n N₀⟩, fun L hL_ge ↦ ?_⟩
  have hL_pos : 0 < L.1 := lt_of_lt_of_le hn_pos L.2
  have hL_N₀ : N₀ ≤ L.1 := (le_max_right n N₀).trans hL_ge
  let γ := stdComplexGaussianMatrix L.1 n; have : IsProbabilityMeasure γ := inferInstance
  let Y (Z : Matrix (Fin L.1) (Fin n) ℂ) := Z.submatrix (Fin.castLE L.2) id
  let X (Z : Matrix (Fin L.1) (Fin n) ℂ) := Y Z * (CFC.sqrt (normalizedGram Z))⁻¹
  have hY_meas : Measurable Y := Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hG_cont : Continuous (normalizedGram (L := L.1) (n := n)) := by
    unfold normalizedGram; fun_prop
  have hX_meas : Measurable X := (continuous_fst.matrix_mul continuous_snd).measurable.comp
    (hY_meas.prodMk ((measurable_matrix_nonsing_inv n).comp
      (CFC.continuousOn_sqrt.comp_continuous hG_cont nonneg_normalizedGram).measurable))
  have hY_map : γ.map Y = stdComplexGaussianMatrix n n := by
    rw [← map_submatrix_castLE_stdComplexGaussianMatrix L.2 le_rfl,
      show (Fin.castLE le_rfl : Fin n → Fin n) = id by ext; rfl]
  have hX_map : γ.map X = scaledTruncatedUnitaryMeasure n L.1 L.2 :=
    map_scaled_coupled_stdComplexGaussianMatrix L.2 hL_pos
  have hInt {f : Matrix (Fin L.1) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : Measurable f) :
      Integrable (fun Z ↦ F (f Z)) γ := Integrable.of_bound (μ := γ)
    (hF_cont.measurable.comp hf).aestronglyMeasurable (|F 0| + M')
    (Filter.Eventually.of_forall fun Z ↦ hF_bound (f Z))
  rw [Real.dist_eq, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, ← hX_map,
    integral_map hX_meas.aemeasurable hF_cont.aestronglyMeasurable, ← hY_map,
    integral_map hY_meas.aemeasurable hF_cont.aestronglyMeasurable,
    ← integral_sub (hInt hX_meas) (hInt hY_meas)]
  let badG : Set (Matrix (Fin L.1) (Fin n) ℂ) := {Z | δ ^ 2 ≤ ‖normalizedGram Z - 1‖ ^ 2}
  have hbad : MeasurableSet badG :=
    measurableSet_Ici.preimage (((hG_cont.sub continuous_const).norm).pow 2).measurable
  have hpt (Z : Matrix (Fin L.1) (Fin n) ℂ) : |F (X Z) - F (Y Z)| ≤
      ((K : ℝ) * η) * (‖Y Z‖ ^ 2 + 1) + M' * badG.indicator 1 Z := by
    by_cases hZ : Z ∈ badG
    · rw [Set.indicator_of_mem hZ, Pi.one_apply, mul_one]; have hd := hF_bdd (X Z) (Y Z)
      rw [Real.dist_eq] at hd; have : 0 ≤ ((K : ℝ) * η) * (‖Y Z‖ ^ 2 + 1) := by positivity
      linarith [le_max_right 0 MF]
    · rw [Set.indicator_of_notMem hZ, mul_zero, add_zero]
      have hZG : ‖normalizedGram Z - 1‖ < δ := by
        have : ¬ δ ^ 2 ≤ ‖normalizedGram Z - 1‖ ^ 2 := hZ
        nlinarith [norm_nonneg (normalizedGram Z - 1)]
      have hinv : ‖(CFC.sqrt (normalizedGram Z))⁻¹ - 1‖ < η := by
        simpa only [CFC.sqrt_one, inv_one, dist_eq_norm] using
          hδ (Set.mem_ofPred.mpr (nonneg_normalizedGram Z)) (by rwa [dist_eq_norm])
      have hlip := hF_lip.dist_le_mul (X Z) (Y Z); rw [Real.dist_eq, dist_eq_norm] at hlip
      have hXY : ‖X Z - Y Z‖ ≤ ‖Y Z‖ * η := by
        rw [show X Z - Y Z = Y Z * ((CFC.sqrt (normalizedGram Z))⁻¹ - 1) by simp [X, mul_sub]]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hinv.le (norm_nonneg _))
      have hY_le : ‖Y Z‖ ≤ ‖Y Z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖Y Z‖ - 1)]
      exact (hlip.trans (mul_le_mul_of_nonneg_left hXY (NNReal.coe_nonneg K))).trans
        ((by ring : (K : ℝ) * (‖Y Z‖ * η) = ((K : ℝ) * η) * ‖Y Z‖).trans_le
          (mul_le_mul_of_nonneg_left hY_le (mul_nonneg (NNReal.coe_nonneg K) hη_pos.le)))
  have hY_res := integrable_l2OpNorm_sq_of_entries (μ := γ) hY_meas (B := 1) fun i j ↦
    ⟨by simpa [Y, γ] using (integrable_norm_sq_pow_entry_stdComplexGaussianMatrix
        (Fin.castLE L.2 i) j 1), le_of_eq (by simpa [Y, γ] using
        (integral_norm_sq_pow_entry_stdComplexGaussianMatrix (Fin.castLE L.2 i) j 1))⟩
  have hG_bd := integrable_and_integral_norm_sq_normalizedGram_sub_one_le (n := n) hL_pos
  have hmarkov : γ.real badG ≤ (15 * (n : ℝ) ^ 2) / (δ ^ 2 * (L.1 : ℝ)) := by
    have hm := (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hG_bd.1 (δ ^ 2)).trans hG_bd.2
    rw [le_div_iff₀' (by positivity)]
    have hm' := (le_div_iff₀ (Nat.cast_pos.mpr hL_pos)).mp hm; dsimp only [γ, badG]; linarith
  have h1_int : Integrable (fun Z ↦ ((K : ℝ) * η) * (‖Y Z‖ ^ 2 + 1)) γ :=
    (hY_res.1.add (integrable_const 1)).const_mul ((K : ℝ) * η)
  have h2_int : Integrable (fun Z ↦ M' * badG.indicator 1 Z) γ :=
    ((integrable_const (1 : ℝ)).indicator hbad).const_mul M'
  have hle : |∫ Z, F (X Z) - F (Y Z) ∂γ| ≤ ((K : ℝ) * η) * ((n : ℝ) ^ 2 + 1) +
      M' * ((15 * (n : ℝ) ^ 2) / (δ ^ 2 * (L.1 : ℝ))) :=
    abs_integral_le_integral_abs.trans ((integral_mono ((hInt hX_meas).sub (hInt hY_meas)).norm
      (h1_int.add h2_int) hpt).trans ((integral_add h1_int h2_int).trans_le (by
        rw [integral_const_mul, integral_add hY_res.1 (integrable_const 1), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_indicator_one hbad]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left
          (hY_res.2.trans_eq (mul_one _)) 1) (by positivity))
          (mul_le_mul_of_nonneg_left hmarkov hM'_nn))))
  have ht1 : ((K : ℝ) * η) * ((n : ℝ) ^ 2 + 1) < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [NNReal.coe_nonneg K, sq_nonneg (n : ℝ)]
  have hmul := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hδ_pos))).mp
    (hN₀.trans_le (Nat.cast_le.mpr hL_N₀))
  have ht2 : M' * ((15 * (n : ℝ) ^ 2) / (δ ^ 2 * (L.1 : ℝ))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (mul_pos (sq_pos_of_pos hδ_pos) (Nat.cast_pos.mpr hL_pos))]
    linarith
  linarith
end PolarAndWeakLimit
/-- As `L → ∞` (`L ≥ n`), `scaledTruncatedUnitaryMeasure` converges weakly to Ginibre. -/
theorem tendsto_scaledTruncatedUnitaryMeasure (n : ℕ) : Filter.Tendsto
    (fun L : {L : ℕ // n ≤ L} ↦ (scaledTruncatedUnitaryMeasure n L.1 L.2).toProbabilityMeasure)
    Filter.atTop (nhds (stdComplexGaussianMatrix n n).toProbabilityMeasure) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine tendsto_const_nhds.congr fun L ↦ ProbabilityMeasure.toMeasure_injective ?_
    ext s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · rw [Set.eq_univ_of_forall (s := s) fun y ↦ Subsingleton.elim x y ▸ hx]; simp
  · exact tendsto_scaledTruncatedUnitaryMeasure_pos hn_pos

/-- Any `ℕ`-indexed sequence equal to `scaledTruncatedUnitaryMeasure n L` for `L ≥ n` tends to
`stdComplexGaussianMatrix n n`. -/
theorem tendsto_of_eq_scaledTruncatedUnitaryMeasure {n : ℕ}
    {μ : ℕ → ProbabilityMeasure (Matrix (Fin n) (Fin n) ℂ)}
    (hμ : ∀ L (hn : n ≤ L), (μ L : Measure _) = scaledTruncatedUnitaryMeasure n L hn) :
    Filter.Tendsto μ Filter.atTop (nhds (stdComplexGaussianMatrix n n).toProbabilityMeasure) := by
  let liftL : ℕ → {L : ℕ // n ≤ L} := fun L ↦ if hn : n ≤ L then ⟨L, hn⟩ else ⟨n, le_rfl⟩
  have hlift : Filter.Tendsto liftL Filter.atTop Filter.atTop := Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨M.1, fun L hLM ↦ by
      have hnL : n ≤ L := M.2.trans hLM; simp only [ge_iff_le, liftL, hnL, ↓reduceDIte]; exact hLM⟩
  refine ((tendsto_scaledTruncatedUnitaryMeasure n).comp hlift).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with L hnL
  exact ProbabilityMeasure.toMeasure_injective (by simp [liftL, hnL, hμ L hnL])

/-- `Measure`-valued convenience wrapper for `tendsto_of_eq_scaledTruncatedUnitaryMeasure`. -/
theorem tendsto_toProbabilityMeasure_of_eq_scaledTruncatedUnitaryMeasure {n : ℕ}
    {μ : ℕ → Measure (Matrix (Fin n) (Fin n) ℂ)} [∀ L, IsProbabilityMeasure (μ L)]
    (hμ : ∀ L (hn : n ≤ L), μ L = scaledTruncatedUnitaryMeasure n L hn) :
    Filter.Tendsto (fun L ↦ (μ L).toProbabilityMeasure) Filter.atTop
      (nhds (stdComplexGaussianMatrix n n).toProbabilityMeasure) :=
  tendsto_of_eq_scaledTruncatedUnitaryMeasure fun L hn ↦ by
    rw [Measure.coe_toProbabilityMeasure, hμ L hn]

/-- Convergence in distribution of `id` under `scaledTruncatedUnitaryMeasure` to Ginibre. -/
theorem tendstoInDistribution_scaledTruncatedUnitaryMeasure (n : ℕ) : TendstoInDistribution
    (fun _ : {L : ℕ // n ≤ L} ↦ (id : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ))
    Filter.atTop id (fun L ↦ scaledTruncatedUnitaryMeasure n L.1 L.2)
    (stdComplexGaussianMatrix n n) where
  forall_aemeasurable _ := aemeasurable_id
  aemeasurable_limit := aemeasurable_id
  tendsto := ((tendsto_scaledTruncatedUnitaryMeasure n).mono_right (le_of_eq (by
      congr 1; exact ProbabilityMeasure.toMeasure_injective (by simp)))).congr fun _ ↦
    ProbabilityMeasure.toMeasure_injective (by simp)

/-! ### Weak Convergence of Finite Products -/
/-- Coordinatewise weak convergence on finite Polish products implies product weak convergence. -/
theorem tendsto_pi_of_tendsto_probabilityMeasure {γ ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, TopologicalSpace.PseudoMetrizableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
    {l : Filter γ} {μ : γ → ∀ i, ProbabilityMeasure (α i)} {ν : ∀ i, ProbabilityMeasure (α i)}
    (h : ∀ i, Filter.Tendsto (fun k ↦ μ k i) l (nhds (ν i))) :
    Filter.Tendsto (fun k ↦ ProbabilityMeasure.pi (μ k)) l (nhds (ProbabilityMeasure.pi ν)) :=
  (ProbabilityMeasure.continuous_pi.tendsto ν).comp (tendsto_pi_nhds.mpr h)

/-- Coordinatewise weak convergence of matrix laws implies weak convergence of `Measure.pi`. -/
theorem tendsto_pi_toProbabilityMeasure_of_tendsto {γ ι : Type*} [Fintype ι] {n : ℕ} {l : Filter γ}
    {ν : γ → ι → Measure (Matrix (Fin n) (Fin n) ℂ)}
    {ν_lim : ι → Measure (Matrix (Fin n) (Fin n) ℂ)}
    [∀ m τ, IsProbabilityMeasure (ν m τ)] [∀ τ, IsProbabilityMeasure (ν_lim τ)]
    (h : ∀ τ, Filter.Tendsto (fun m ↦ (ν m τ).toProbabilityMeasure) l
      (nhds (ν_lim τ).toProbabilityMeasure)) :
    Filter.Tendsto (fun m ↦ (Measure.pi (ν m)).toProbabilityMeasure) l
      (nhds (Measure.pi ν_lim).toProbabilityMeasure) := by
  have heq (μ : ι → Measure (Matrix (Fin n) (Fin n) ℂ)) [∀ τ, IsProbabilityMeasure (μ τ)] :
      (Measure.pi μ).toProbabilityMeasure =
        ProbabilityMeasure.pi (fun τ ↦ (μ τ).toProbabilityMeasure) :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  simp_rw [heq]; exact tendsto_pi_of_tendsto_probabilityMeasure h

/-- `T`-fold products of `scaledTruncatedUnitaryMeasure` converge weakly to Ginibre products. -/
theorem tendsto_pi_scaledTruncatedUnitaryMeasure (T n : ℕ) : Filter.Tendsto
    (fun L : {L : ℕ // n ≤ L} ↦
      (Measure.pi fun _ : Fin T ↦ scaledTruncatedUnitaryMeasure n L.1 L.2).toProbabilityMeasure)
    Filter.atTop
      (nhds (Measure.pi fun _ : Fin T ↦ stdComplexGaussianMatrix n n).toProbabilityMeasure) :=
  tendsto_pi_toProbabilityMeasure_of_tendsto fun _ ↦ tendsto_scaledTruncatedUnitaryMeasure n

/-! ### Uniform-Integrability Moment Convergence for Polynomial-Growth Observables -/
private lemma one_add_sum_pow_le {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (q : ℕ) :
    (1 + ∑ a : α, f a) ^ q ≤ ((Fintype.card α : ℝ) + 1) ^ q * (1 + ∑ a : α, (f a) ^ q) := by
  let g : Option α → ℝ := fun x ↦ Option.casesOn x 1 f
  have hg_nn (x : Option α) : 0 ≤ g x := by cases x <;> simp [g, hf]
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ g ⟨none, Finset.mem_univ _⟩
  have hle1 : ∑ x : Option α, g x ≤ (Fintype.card (Option α) : ℝ) * g x₀ :=
    (Finset.sum_le_sum fun x _ ↦ hx₀ x (Finset.mem_univ x)).trans_eq (by simp)
  rw [← (by simp [g] : ∑ x : Option α, g x = 1 + ∑ a : α, f a),
    ← (by simp [g] : ∑ x : Option α, (g x) ^ q = 1 + ∑ a : α, (f a) ^ q),
    ← (by simp : (Fintype.card (Option α) : ℝ) = (Fintype.card α : ℝ) + 1)]
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ ↦ hg_nn x) hle1 q).trans
    ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun x _ ↦ pow_nonneg (hg_nn x) q) (Finset.mem_univ x₀))
      (pow_nonneg (Nat.cast_nonneg _) q)))

private def piEnergy {T n : ℕ} (X : Fin T → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1 + ∑ τ : Fin T, ∑ i : Fin n, ∑ j : Fin n, ‖X τ i j‖ ^ 2

private lemma one_le_piEnergy {T n : ℕ} (X : Fin T → Matrix (Fin n) (Fin n) ℂ) :
    1 ≤ piEnergy X := by
  have := Finset.sum_nonneg fun τ (_ : τ ∈ Finset.univ) ↦ Finset.sum_nonneg fun i
    (_ : i ∈ Finset.univ) ↦ Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖X τ i j‖
  dsimp only [piEnergy]; linarith

private lemma piEnergy_pow_le_dom {T n : ℕ} (q : ℕ) (X : Fin T → Matrix (Fin n) (Fin n) ℂ) :
    (piEnergy X) ^ q ≤ ((T * n ^ 2 : ℝ) + 1) ^ q *
      (1 + ∑ τ : Fin T, ∑ i : Fin n, ∑ j : Fin n, (‖X τ i j‖ ^ 2) ^ q) := by
  simpa only [piEnergy, Fintype.sum_prod_type,
    (by simp [sq] : (Fintype.card (Fin T × Fin n × Fin n) : ℝ) = (T * n ^ 2 : ℝ))] using
    one_add_sum_pow_le (fun p : Fin T × Fin n × Fin n ↦ ‖X p.1 p.2.1 p.2.2‖ ^ 2)
      (fun _ ↦ sq_nonneg _) q

private lemma integrable_coord_pow_pi {T n : ℕ}
    {ν : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)} [∀ τ, IsProbabilityMeasure (ν τ)] {q : ℕ}
    (τ : Fin T) (i j : Fin n) (h : Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ q) (ν τ)) :
    Integrable (fun X ↦ (‖X τ i j‖ ^ 2) ^ q) (Measure.pi ν) ∧
      ∫ X, (‖X τ i j‖ ^ 2) ^ q ∂Measure.pi ν = ∫ A, (‖A i j‖ ^ 2) ^ q ∂(ν τ) := by
  have hmp := MeasureTheory.measurePreserving_eval ν τ
  have hm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦ (‖A i j‖ ^ 2) ^ q :=
    (Matrix.measurable_apply.norm.pow_const 2).pow_const q
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable (measurable_pi_apply τ).aemeasurable).mp
    (hmp.map_eq.symm ▸ h), (integral_map (measurable_pi_apply τ).aemeasurable
      hm.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])⟩

private lemma integrable_and_integral_piEnergy_pow_le {T n : ℕ}
    {ν : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)} [∀ τ, IsProbabilityMeasure (ν τ)] {M : ℝ}
    (q : ℕ) (hν : ∀ τ i j, Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ q) (ν τ) ∧
      ∫ A, (‖A i j‖ ^ 2) ^ q ∂(ν τ) ≤ M) :
    Integrable (fun X ↦ (piEnergy X) ^ q) (Measure.pi ν) ∧ ∫ X, (piEnergy X) ^ q ∂Measure.pi ν ≤
      ((T * n ^ 2 : ℝ) + 1) ^ q * (1 + (T * n ^ 2 : ℝ) * M) := by
  have hcoord (τ : Fin T) (i j : Fin n) := integrable_coord_pow_pi τ i j (hν τ i j).1
  have hcontE : Continuous (piEnergy (T := T) (n := n)) := by unfold piEnergy; fun_prop
  have hsum_int : Integrable (fun X ↦ ∑ τ, ∑ i, ∑ j, (‖X τ i j‖ ^ 2) ^ q) (Measure.pi ν) :=
    integrable_finsetSum Finset.univ fun τ _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hcoord τ i j).1
  have hdom_int := ((integrable_const (1 : ℝ)).add hsum_int).const_mul (((T * n ^ 2 : ℝ) + 1) ^ q)
  have hpow_int : Integrable (fun X ↦ (piEnergy X) ^ q) (Measure.pi ν) :=
    hdom_int.mono' (hcontE.pow q).aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (le_trans zero_le_one (one_le_piEnergy X)) q)]
      exact piEnergy_pow_le_dom q X)
  refine ⟨hpow_int, ((integral_mono hpow_int hdom_int (piEnergy_pow_le_dom q)).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine ((integral_add (integrable_const 1) hsum_int).trans
    (congrArg (· + _) (by rw [integral_const, probReal_univ, one_smul]))).le.trans ?_
  rw [integral_finsetSum _ fun τ _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hcoord τ i j).1]
  exact (add_le_add_right (Finset.sum_le_sum fun τ _ ↦ (integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hcoord τ i j).1).trans_le (Finset.sum_le_sum fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ (hcoord τ i j).1).trans_le (Finset.sum_le_sum fun j _ ↦
        ((hcoord τ i j).2).trans_le (hν τ i j).2))) 1).trans_eq (by simp [sq, mul_assoc])

private lemma entryMoment_scaledTruncatedUnitary_or_ginibre {n : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℂ)}
    (hμ : (∃ (L : ℕ) (hn : n ≤ L), μ = scaledTruncatedUnitaryMeasure n L hn) ∨
      μ = stdComplexGaussianMatrix n n) (i j : Fin n) (q : ℕ) :
    Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ q) μ ∧
      ∫ A, (‖A i j‖ ^ 2) ^ q ∂μ ≤ (Nat.factorial q : ℝ) := by
  rcases hμ with ⟨L, hn, rfl⟩ | rfl
  · exact ⟨integrable_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure hn i j q,
      integral_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure_le hn i j q⟩
  · exact ⟨integrable_norm_sq_pow_entry_stdComplexGaussianMatrix i j q,
      (integral_norm_sq_pow_entry_stdComplexGaussianMatrix i j q).le⟩

/-- Polynomial-growth observables are integrable under finite products with finite entry moments. -/
theorem integrable_pi_of_entryMomentBound {T n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {ν : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)} [∀ τ, IsProbabilityMeasure (ν τ)] {p : ℕ}
    (hν : ∀ τ i j, Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ p) (ν τ))
    {g : (Fin T → Matrix (Fin n) (Fin n) ℂ) → 𝕜} (hg_meas : AEStronglyMeasurable g (Measure.pi ν))
    {C : ℝ} (hC : 0 ≤ C) (hg_bound : ∀ X, ‖g X‖ ≤ C * (1 + ∑ τ, ∑ i, ∑ j, ‖X τ i j‖ ^ 2) ^ p) :
    Integrable g (Measure.pi ν) := by
  have hsum_int : Integrable (fun X ↦ ∑ τ, ∑ i, ∑ j, (‖X τ i j‖ ^ 2) ^ p) (Measure.pi ν) :=
    integrable_finsetSum Finset.univ fun τ _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (integrable_coord_pow_pi τ i j (hν τ i j)).1
  exact (((integrable_const (1 : ℝ)).add hsum_int).const_mul
    (C * ((T * n ^ 2 : ℝ) + 1) ^ p)).mono' hg_meas (Filter.Eventually.of_forall fun X ↦
      (hg_bound X).trans ((mul_le_mul_of_nonneg_left (piEnergy_pow_le_dom p X) hC).trans_eq
        (mul_assoc _ _ _).symm))

/-- Integrability of polynomial-growth observables on truncated-unitary/Ginibre products. -/
theorem integrable_pi_scaledTruncatedUnitary_or_ginibre {T n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {ν : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)} [∀ τ, IsProbabilityMeasure (ν τ)]
    (hν : ∀ τ, (∃ (L : ℕ) (hn : n ≤ L), ν τ = scaledTruncatedUnitaryMeasure n L hn) ∨
      ν τ = stdComplexGaussianMatrix n n)
    {g : (Fin T → Matrix (Fin n) (Fin n) ℂ) → 𝕜} (hg_cont : Continuous g)
    (hg_bound : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ X, ‖g X‖ ≤
      C * (1 + ∑ τ, ∑ i, ∑ j, ‖X τ i j‖ ^ 2) ^ p) : Integrable g (Measure.pi ν) := by
  obtain ⟨C, p, hC, hbound⟩ := hg_bound
  exact integrable_pi_of_entryMomentBound
    (fun τ i j ↦ (entryMoment_scaledTruncatedUnitary_or_ginibre (hν τ) i j p).1)
    hg_cont.aestronglyMeasurable hC hbound

private def cutoffChi (R t : ℝ) : ℝ := max 0 (min 1 (2 - t / R))

/-- Uniform-integrability moment convergence on matrix products under uniform entry moments. -/
theorem tendsto_pi_integral_of_entryMomentBound {ι_seq : Type*} {l : Filter ι_seq} {T n : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] {ν : ι_seq → Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)}
    {ν_lim : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)}
    [∀ m τ, IsProbabilityMeasure (ν m τ)] [∀ τ, IsProbabilityMeasure (ν_lim τ)]
    (htend : ∀ τ, Filter.Tendsto (fun m ↦ (ν m τ).toProbabilityMeasure) l
      (nhds (ν_lim τ).toProbabilityMeasure))
    {M : ℕ → ℝ} (hν_mom : ∀ m τ i j (q : ℕ), Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ q) (ν m τ) ∧
      ∫ A, (‖A i j‖ ^ 2) ^ q ∂(ν m τ) ≤ M q)
    (hlim_mom : ∀ τ i j (q : ℕ), Integrable (fun A ↦ (‖A i j‖ ^ 2) ^ q) (ν_lim τ) ∧
      ∫ A, (‖A i j‖ ^ 2) ^ q ∂(ν_lim τ) ≤ M q)
    {g : (Fin T → Matrix (Fin n) (Fin n) ℂ) → 𝕜} (hg_cont : Continuous g)
    (hg_bound : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ X, ‖g X‖ ≤
      C * (1 + ∑ τ, ∑ i, ∑ j, ‖X τ i j‖ ^ 2) ^ p) :
    Filter.Tendsto (fun m ↦ ∫ X, g X ∂Measure.pi (ν m)) l (nhds (∫ X, g X ∂Measure.pi ν_lim)) := by
  obtain ⟨C, p, hC, hbound⟩ := hg_bound; let M' : ℝ := max 0 (M (p + 1))
  let B : ℝ := ((T * n ^ 2 : ℝ) + 1) ^ (p + 1) * (1 + (T * n ^ 2 : ℝ) * M')
  have hS_m (m : ι_seq) := integrable_and_integral_piEnergy_pow_le (M := M') (p + 1) (ν := ν m)
    fun τ i j ↦ ⟨(hν_mom m τ i j (p + 1)).1, (hν_mom m τ i j (p + 1)).2.trans (le_max_right _ _)⟩
  have hS_lim := integrable_and_integral_piEnergy_pow_le (M := M') (p + 1) (ν := ν_lim)
    fun τ i j ↦ ⟨(hlim_mom τ i j (p + 1)).1, (hlim_mom τ i j (p + 1)).2.trans (le_max_right _ _)⟩
  have hg_int_m (m : ι_seq) := integrable_pi_of_entryMomentBound
    (fun τ i j ↦ (hν_mom m τ i j p).1) hg_cont.aestronglyMeasurable hC hbound
  have hg_int_lim := integrable_pi_of_entryMomentBound
    (fun τ i j ↦ (hlim_mom τ i j p).1) hg_cont.aestronglyMeasurable hC hbound
  have hpi_tend := tendsto_pi_toProbabilityMeasure_of_tendsto htend
  rw [Metric.tendsto_nhds]; intro ε hε; let R : ℝ := max 1 ((3 * C * B) / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let gR_fun : (Fin T → Matrix (Fin n) (Fin n) ℂ) → 𝕜 := fun X ↦ cutoffChi R (piEnergy X) • g X
  have hgR_cont : Continuous gR_fun := ((by unfold cutoffChi; fun_prop : Continuous (cutoffChi R))
    |>.comp (by unfold piEnergy; fun_prop)).smul hg_cont
  have hgR_bdd (X : Fin T → Matrix (Fin n) (Fin n) ℂ) : ‖gR_fun X‖ ≤ C * (2 * R) ^ p := by
    have hc_nn : 0 ≤ cutoffChi R (piEnergy X) := le_max_left 0 _
    dsimp only [gR_fun]; rw [norm_smul, Real.norm_of_nonneg hc_nn]
    by_cases hle : piEnergy X ≤ 2 * R
    · exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
        (norm_nonneg _)).trans ((one_mul _).trans_le ((hbound X).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_trans zero_le_one (one_le_piEnergy X)) hle p) hC)))
    · have hdiv : 2 ≤ piEnergy X / R := (le_div_iff₀ hR_pos).mpr (le_of_not_ge hle)
      rw [show cutoffChi R (piEnergy X) = 0 by simp [cutoffChi, min_eq_right (by linarith :
        2 - piEnergy X / R ≤ 1), max_eq_left (by linarith : 2 - piEnergy X / R ≤ 0)], zero_mul]
      positivity
  let gR := BoundedContinuousFunction.ofNormedAddCommGroup _ hgR_cont (C * (2 * R) ^ p) hgR_bdd
  have htail_pt (X : Fin T → Matrix (Fin n) (Fin n) ℂ) :
      ‖g X - gR X‖ ≤ (C / R) * (piEnergy X) ^ (p + 1) := by
    have hc1 : cutoffChi R (piEnergy X) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [show g X - gR X = (1 - cutoffChi R (piEnergy X)) • g X by
      change g X - cutoffChi R (piEnergy X) • g X = _; rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc1)]
    by_cases hle : piEnergy X ≤ R
    · have hdiv : piEnergy X / R ≤ 1 := (div_le_one hR_pos).mpr hle
      rw [show cutoffChi R (piEnergy X) = 1 by
        simp [cutoffChi, min_eq_left (by linarith : 1 ≤ 2 - piEnergy X / R)], sub_self, zero_mul]
      have := pow_nonneg (le_trans zero_le_one (one_le_piEnergy X)) (p + 1); positivity
    · refine (mul_le_mul (sub_le_self 1 (le_max_left 0 _)) (hbound X) (norm_nonneg _)
        zero_le_one).trans ((one_mul _).trans_le ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
          (pow_nonneg (le_trans zero_le_one (one_le_piEnergy X)) p)
          ((one_le_div hR_pos).mpr (lt_of_not_ge hle).le)) hC).trans_eq (by rw [pow_succ]; ring)))
  have htail_int {μ : Measure (Fin T → Matrix (Fin n) (Fin n) ℂ)} [IsProbabilityMeasure μ]
      (hg_μ : Integrable g μ) (hS_μ : Integrable (fun X ↦ (piEnergy X) ^ (p + 1)) μ)
      (hB_μ : ∫ X, (piEnergy X) ^ (p + 1) ∂μ ≤ B) :
      dist (∫ X, g X ∂μ) (∫ X, gR X ∂μ) ≤ (C / R) * B := by
    have hgR_int := gR.integrable (μ := μ); rw [dist_eq_norm, ← integral_sub hg_μ hgR_int]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hg_μ.sub hgR_int).norm (hS_μ.const_mul _) htail_pt).trans
        ((integral_const_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left hB_μ (div_nonneg hC hR_pos.le))))
  have hCRB : (C / R) * B < ε / 3 := by
    have hmul := (div_lt_iff₀ hε).mp
      ((lt_add_one ((3 * C * B) / ε)).trans_le (le_max_right 1 _))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]; linarith
  have hgR_tend := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hpi_tend gR)
  filter_upwards [hgR_tend (ε / 3) (by positivity)] with m hm
  simp only [Measure.coe_toProbabilityMeasure] at hm
  have htri := dist_triangle4 (∫ X, g X ∂Measure.pi (ν m)) (∫ X, gR X ∂Measure.pi (ν m))
    (∫ X, gR X ∂Measure.pi ν_lim) (∫ X, g X ∂Measure.pi ν_lim)
  rw [dist_comm (∫ X, gR X ∂Measure.pi ν_lim)] at htri
  linarith [htail_int (hg_int_m m) (hS_m m).1 (hS_m m).2, htail_int hg_int_lim hS_lim.1 hS_lim.2]

/-- Moment convergence for mixed products of truncated unitary and Ginibre matrices along `l`. -/
theorem tendsto_pi_integral_scaledTruncatedUnitary_or_ginibre {ι_seq : Type*} {l : Filter ι_seq}
    {T n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ν : ι_seq → Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)}
    {ν_lim : Fin T → Measure (Matrix (Fin n) (Fin n) ℂ)}
    [∀ m τ, IsProbabilityMeasure (ν m τ)] [∀ τ, IsProbabilityMeasure (ν_lim τ)]
    (hν : ∀ m τ, (∃ (L : ℕ) (hn : n ≤ L), ν m τ = scaledTruncatedUnitaryMeasure n L hn) ∨
      ν m τ = stdComplexGaussianMatrix n n)
    (hν_lim : ∀ τ, (∃ (L : ℕ) (hn : n ≤ L), ν_lim τ = scaledTruncatedUnitaryMeasure n L hn) ∨
      ν_lim τ = stdComplexGaussianMatrix n n)
    (htend : ∀ τ, Filter.Tendsto (fun m ↦ (ν m τ).toProbabilityMeasure) l
      (nhds (ν_lim τ).toProbabilityMeasure))
    {g : (Fin T → Matrix (Fin n) (Fin n) ℂ) → 𝕜} (hg_cont : Continuous g)
    (hg_bound : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ X, ‖g X‖ ≤
      C * (1 + ∑ τ, ∑ i, ∑ j, ‖X τ i j‖ ^ 2) ^ p) :
    Filter.Tendsto (fun m ↦ ∫ X, g X ∂Measure.pi (ν m)) l (nhds (∫ X, g X ∂Measure.pi ν_lim)) :=
  tendsto_pi_integral_of_entryMomentBound htend
    (fun m τ i j q ↦ entryMoment_scaledTruncatedUnitary_or_ginibre (hν m τ) i j q)
    (fun τ i j q ↦ entryMoment_scaledTruncatedUnitary_or_ginibre (hν_lim τ) i j q) hg_cont hg_bound

/-- Single-matrix expectation convergence for continuous observables of polynomial growth. -/
theorem tendsto_integral_scaledTruncatedUnitaryMeasure_of_polynomialGrowth {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {g : Matrix (Fin n) (Fin n) ℂ → 𝕜} (hg_cont : Continuous g)
    (hg_bound : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ A, ‖g A‖ ≤ C * (1 + ∑ i, ∑ j, ‖A i j‖ ^ 2) ^ p) :
    Filter.Tendsto
      (fun L : {L : ℕ // n ≤ L} ↦ ∫ A, g A ∂scaledTruncatedUnitaryMeasure n L.1 L.2)
      Filter.atTop (nhds (∫ A, g A ∂stdComplexGaussianMatrix n n)) := by
  obtain ⟨C, p, hC, hbound⟩ := hg_bound
  have heval (μ : Measure (Matrix (Fin n) (Fin n) ℂ)) [IsProbabilityMeasure μ] :
      ∫ X : Fin 1 → _, g (X 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ) = ∫ A, g A ∂μ :=
    (integral_map (measurable_pi_apply 0).aemeasurable hg_cont.aestronglyMeasurable).symm.trans
      (by rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq])
  simpa only [heval] using tendsto_pi_integral_scaledTruncatedUnitary_or_ginibre
    (ν := fun (L : {L : ℕ // n ≤ L}) (_ : Fin 1) ↦ scaledTruncatedUnitaryMeasure n L.1 L.2)
    (ν_lim := fun _ : Fin 1 ↦ stdComplexGaussianMatrix n n) (g := fun X ↦ g (X 0))
    (fun L _ ↦ Or.inl ⟨L.1, L.2, rfl⟩) (fun _ ↦ Or.inr rfl)
    (fun _ ↦ tendsto_scaledTruncatedUnitaryMeasure n) (hg_cont.comp (continuous_apply 0))
    ⟨C, p, hC, fun X ↦ by simpa using hbound (X 0)⟩

/-- Fourth entry-modulus moment under `scaledTruncatedUnitaryMeasure 1 L` tends to `2! = 2`. -/
theorem scaledTruncatedUnitaryLimit_one_witness : Filter.Tendsto
    (fun L : {L : ℕ // 1 ≤ L} ↦ ∫ A : Matrix (Fin 1) (Fin 1) ℂ, ((‖A 0 0‖ ^ 2) ^ 2 : ℂ)
      ∂scaledTruncatedUnitaryMeasure 1 L.1 L.2) Filter.atTop (nhds (2 : ℂ)) := by
  let g : Matrix (Fin 1) (Fin 1) ℂ → ℂ := fun A ↦ (((‖A 0 0‖ ^ 2) ^ 2 : ℝ) : ℂ)
  have hg_eq (A : Matrix (Fin 1) (Fin 1) ℂ) : ((‖A 0 0‖ ^ 2) ^ 2 : ℂ) = g A := by
    dsimp only [g]; push_cast; rfl
  have ht := tendsto_integral_scaledTruncatedUnitaryMeasure_of_polynomialGrowth (g := g)
    (by unfold g; fun_prop) ⟨1, 2, zero_le_one, fun A ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) 2), Fin.sum_univ_one,
        Fin.sum_univ_one, one_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2⟩
  have hlim : ∫ A, g A ∂stdComplexGaussianMatrix 1 1 = (2 : ℂ) := integral_ofReal.trans
    ((congrArg ((↑) : ℝ → ℂ) integral_norm_sq_sq_stdComplexGaussianMatrix_one).trans (by norm_num))
  simpa only [hg_eq, hlim] using ht

end ProbabilityTheory
