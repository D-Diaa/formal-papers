module

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.RandomMatrix.Hermitization
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Matrix Gaussian Series and Probabilistic Lieb Concavity

Probabilistic Lieb concavity over `ℂ` and exact Tropp Theorem 4.1.1 operator-norm expectation
bounds for rectangular complex matrix Gaussian series `∑ k, g k • A k` with standard proper
complex Gaussian coefficients.

## Main declarations

* `Matrix.integral_exp_mem_Icc`, `Matrix.posDef_integral_exp`,
  `Matrix.integral_re_trace_exp_add_le`: probabilistic Lieb concavity (Jensen form) for bounded
  measurable Hermitian complex random matrices.
* `ProbabilityTheory.complexGaussianMatrixSeries`,
  `ProbabilityTheory.complexMatrixVarianceStat`: rectangular complex matrix series
  `∑ k, g k • A k` and its variance proxy `max ‖∑ k, A k * (A k)ᴴ‖ ‖∑ k, (A k)ᴴ * A k‖`, with
  second-moment identities `integral_mul_conjTranspose_complexGaussianMatrixSeries` and
  `integral_conjTranspose_mul_complexGaussianMatrixSeries`.
* `ProbabilityTheory.integrable_opNorm_complexGaussianMatrixSeries`,
  `ProbabilityTheory.integral_opNorm_complexGaussianMatrixSeries_le`: integrability and the exact
  expected Euclidean operator-norm bound `√(2 σ² log(|m| + |n|))` when `2 ≤ |m| + |n|`.
* `ProbabilityTheory.exists_complexGaussianMatrixSeries_fin_two_witness`,
  `ProbabilityTheory.counterexample_complexGaussianMatrixSeries_missing_sqrt`: concrete `Fin 2`
  non-vacuity witness and variance-proxy square-root sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Matrix

/-! ### 1. Probabilistic Lieb Concavity for Complex Hermitian Random Matrices -/

section ComplexLieb

open scoped Matrix.Norms.L2Operator

private lemma cfc_real_exp_eq_exp_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma smul_one_eq_cfc_const_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (c : ℝ) :
    c • (1 : Matrix d d ℂ) = cfc (fun _ : ℝ ↦ c) A := by
  rw [cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private lemma abs_mem_spectrum_le_norm_complex {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ X) :
    |x| ≤ ‖X‖ := by
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [IsHermitian.l2_opNorm_eq_norm_eigenvalues hX]
  exact norm_le_pi_norm hX.eigenvalues i

private lemma continuous_exp_complex (d : Type*) [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℂ → Matrix d d ℂ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℝ (Matrix d d ℂ)
  exact NormedSpace.exp_continuous

private lemma convex_Icc_complex {d : Type*} (A B : Matrix d d ℂ) :
    Convex ℝ (Set.Icc A B) := by
  intro X hX Y hY a c ha hc hac
  have h1 : a • (X - A) + c • (Y - A) = a • X + c • Y - A := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
  have h2 : a • (B - X) + c • (B - Y) = B - (a • X + c • Y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
  exact ⟨Matrix.le_iff.mpr (h1 ▸ ((Matrix.le_iff.mp hX.1).smul ha).add
    ((Matrix.le_iff.mp hY.1).smul hc)), Matrix.le_iff.mpr (h2 ▸
    ((Matrix.le_iff.mp hX.2).smul ha).add ((Matrix.le_iff.mp hY.2).smul hc))⟩

private lemma isClosed_posSemidef_complex (d : Type*) [Finite d] :
    IsClosed {M : Matrix d d ℂ | M.PosSemidef} := by
  cases nonempty_fintype d
  have heq : {M : Matrix d d ℂ | M.PosSemidef} =
      {M : Matrix d d ℂ | Mᴴ = M} ∩
        ⋂ v : d → ℂ, {M : Matrix d d ℂ | 0 ≤ (star v ⬝ᵥ M *ᵥ v).re} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h ↦ ⟨h.isHermitian, fun v ↦ h.re_dotProduct_nonneg v⟩, fun ⟨hH, hv⟩ ↦ ?_⟩
    have hH' : M.IsHermitian := hH
    exact PosSemidef.of_dotProduct_mulVec_nonneg hH' fun v ↦
      Complex.nonneg_iff.mpr ⟨hv v, by
        simpa only [RCLike.im_eq_complex_im] using (hH'.im_star_dotProduct_mulVec_self v).symm⟩
  rw [heq]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun v ↦ ?_)
  exact isClosed_le continuous_const (by fun_prop)

private lemma isClosed_Icc_complex {d : Type*} [Finite d] (A B : Matrix d d ℂ) :
    IsClosed (Set.Icc A B) := by
  have heq : Set.Icc A B =
      (fun X : Matrix d d ℂ ↦ X - A) ⁻¹' {M | M.PosSemidef} ∩
        (fun X : Matrix d d ℂ ↦ B - X) ⁻¹' {M | M.PosSemidef} := by
    ext X
    simp [Set.mem_Icc, Matrix.le_iff]
  rw [heq]
  exact ((isClosed_posSemidef_complex d).preimage (by fun_prop)).inter
    ((isClosed_posSemidef_complex d).preimage (by fun_prop))

private lemma exp_mem_Icc_of_norm_le_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {b : ℝ} (hAb : ‖A‖ ≤ b) :
    exp A ∈ Set.Icc (Real.exp (-b) • (1 : Matrix d d ℂ)) (Real.exp b • (1 : Matrix d d ℂ)) := by
  have hfin := A.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp_complex hA]
  exact ⟨smul_one_eq_cfc_const_complex hA (Real.exp (-b)) ▸ cfc_mono (fun x hx ↦
      Real.exp_le_exp.mpr (abs_le.mp ((abs_mem_spectrum_le_norm_complex hA hx).trans hAb)).1)
      (hfin.continuousOn _) (hfin.continuousOn _),
    smul_one_eq_cfc_const_complex hA (Real.exp b) ▸ cfc_mono (fun x hx ↦
      Real.exp_le_exp.mpr (abs_le.mp ((abs_mem_spectrum_le_norm_complex hA hx).trans hAb)).2)
      (hfin.continuousOn _) (hfin.continuousOn _)⟩

private lemma norm_exp_le_of_isHermitian_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← cfc_real_exp_eq_exp_complex hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  exact Real.exp_le_exp.mpr
    (le_trans (le_abs_self x) ((abs_mem_spectrum_le_norm_complex hA hx).trans hAr))

variable {d Ω : Type*} [Fintype d] [DecidableEq d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_exp_complex {X : Ω → Matrix d d ℂ} (hXm : AEMeasurable X μ)
    (hXh : ∀ᵐ ω ∂μ, (X ω).IsHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    Integrable (fun ω ↦ exp (X ω)) μ :=
  Integrable.of_bound
    ((continuous_exp_complex d).measurable.comp_aemeasurable hXm).aestronglyMeasurable
    (Real.exp b) (by
      filter_upwards [hXh, hXb] with ω hh hb
      exact norm_exp_le_of_isHermitian_complex hh hb)

/-- For an a.e. bounded measurable Hermitian complex random matrix `X`, the Bochner integral
`∫ ω, NormedSpace.exp (X ω) ∂μ` lies in the Loewner interval
`[exp (-b) • 1, exp b • 1]`. -/
theorem integral_exp_mem_Icc {X : Ω → Matrix d d ℂ} (hXm : AEMeasurable X μ)
    (hXh : ∀ᵐ ω ∂μ, (X ω).IsHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    (∫ ω, exp (X ω) ∂μ) ∈
      Set.Icc (Real.exp (-b) • (1 : Matrix d d ℂ)) (Real.exp b • (1 : Matrix d d ℂ)) := by
  have hint := integrable_exp_complex hXm hXh hXb
  have hmem : ∀ᵐ ω ∂μ, exp (X ω) ∈
      Set.Icc (Real.exp (-b) • (1 : Matrix d d ℂ)) (Real.exp b • (1 : Matrix d d ℂ)) := by
    filter_upwards [hXh, hXb] with ω hh hb
    exact exp_mem_Icc_of_norm_le_complex hh hb
  have hpsd {Y : Ω → Matrix d d ℂ} (hYi : Integrable Y μ) (hYp : ∀ᵐ ω ∂μ, (Y ω).PosSemidef) :
      (∫ ω, Y ω ∂μ).PosSemidef := by
    have hHer : (∫ ω, Y ω ∂μ).IsHermitian := by
      ext i j
      let entryCLM (a c : d) : Matrix d d ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M a c
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have hproj (a c : d) : (∫ ω, Y ω ∂μ) a c = ∫ ω, Y ω a c ∂μ :=
        ((entryCLM a c).integral_comp_comm hYi).symm
      rw [conjTranspose_apply, hproj j i, hproj i j, Complex.star_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hYp] with ω hω
      simpa only [Complex.star_def, conjTranspose_apply] using congr_fun₂ hω.isHermitian i j
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHer fun v ↦
      Complex.nonneg_iff.mpr ⟨?_, by
        simpa only [RCLike.im_eq_complex_im] using (hHer.im_star_dotProduct_mulVec_self v).symm⟩
    let quadCLM : Matrix d d ℂ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
          map_add' := fun M₁ M₂ ↦ by simp [add_mulVec, dotProduct_add]
          map_smul' := fun r M ↦ by simp [smul_mulVec, dotProduct_smul] }
    have hquad : (star v ⬝ᵥ (∫ ω, Y ω ∂μ) *ᵥ v).re = ∫ ω, (star v ⬝ᵥ Y ω *ᵥ v).re ∂μ :=
      (quadCLM.integral_comp_comm hYi).symm
    rw [hquad]
    exact integral_nonneg_of_ae (hYp.mono fun ω hω ↦ hω.re_dotProduct_nonneg v)
  have h1 : (∫ ω, (exp (X ω) - Real.exp (-b) • (1 : Matrix d d ℂ)) ∂μ) =
      (∫ ω, exp (X ω) ∂μ) - Real.exp (-b) • (1 : Matrix d d ℂ) := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have h2 : (∫ ω, (Real.exp b • (1 : Matrix d d ℂ) - exp (X ω)) ∂μ) =
      Real.exp b • (1 : Matrix d d ℂ) - ∫ ω, exp (X ω) ∂μ := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  exact ⟨Matrix.le_iff.mpr (h1 ▸ hpsd (hint.sub (integrable_const _))
      (hmem.mono fun _ h ↦ Matrix.le_iff.mp h.1)),
    Matrix.le_iff.mpr (h2 ▸ hpsd ((integrable_const _).sub hint)
      (hmem.mono fun _ h ↦ Matrix.le_iff.mp h.2))⟩

/-- For an a.e. bounded measurable Hermitian complex random matrix `X`, the Bochner integral
`∫ ω, NormedSpace.exp (X ω) ∂μ` is positive definite. -/
theorem posDef_integral_exp {X : Ω → Matrix d d ℂ} (hXm : AEMeasurable X μ)
    (hXh : ∀ᵐ ω ∂μ, (X ω).IsHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    (∫ ω, exp (X ω) ∂μ).PosDef := by
  simpa only [add_sub_cancel] using (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef
    (Matrix.le_iff.mp (integral_exp_mem_Icc hXm hXh hXb).1)

/-- **Complex probabilistic Lieb concavity inequality (Jensen form):** for a deterministic
Hermitian matrix `H : Matrix d d ℂ` and an a.e. bounded measurable Hermitian random matrix `X`
under a probability measure `μ`,
`∫ ω, (exp (H + X ω)).trace.re ∂μ ≤ (exp (H + cfc Real.log (∫ ω, exp (X ω) ∂μ))).trace.re`. -/
theorem integral_re_trace_exp_add_le {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {X : Ω → Matrix d d ℂ} (hXm : AEMeasurable X μ)
    (hXh : ∀ᵐ ω ∂μ, (X ω).IsHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    ∫ ω, (exp (H + X ω)).trace.re ∂μ ≤
      (exp (H + cfc Real.log (∫ ω, exp (X ω) ∂μ))).trace.re := by
  set S : Set (Matrix d d ℂ) :=
    Set.Icc (Real.exp (-b) • (1 : Matrix d d ℂ)) (Real.exp b • (1 : Matrix d d ℂ))
  have hS_sub : S ⊆ {P : Matrix d d ℂ | P.PosDef} := fun P hP ↦ by
    change P.PosDef
    simpa only [add_sub_cancel] using
      (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef (Matrix.le_iff.mp hP.1)
  set g : Matrix d d ℂ → ℝ := fun P ↦ (exp (H + cfc Real.log P)).trace.re
  have htr : Continuous (fun M : Matrix d d ℂ ↦ M.trace.re) := by
    change Continuous fun M : Matrix d d ℂ ↦ (∑ i : d, M i i).re
    fun_prop
  have hgf : (fun ω ↦ (exp (H + X ω)).trace.re) =ᵐ[μ] (g ∘ fun ω ↦ exp (X ω)) := by
    filter_upwards [hXh] with ω hh
    simp only [g, Function.comp_apply, hh.cfc_log_exp]
  have hHz : Integrable (fun ω ↦ (exp (H + X ω)).trace.re) μ :=
    Integrable.of_bound ((htr.comp ((continuous_exp_complex d).comp
      (continuous_const.add continuous_id))).measurable.comp_aemeasurable hXm).aestronglyMeasurable
      ((Fintype.card d : ℝ) * Real.exp (‖H‖ + b)) (by
        filter_upwards [hXh, hXb] with ω hh hb
        have h1 : ‖(exp (H + X ω)).trace.re‖ ≤ ‖(exp (H + X ω)).trace‖ := by
          rw [Real.norm_eq_abs]
          exact Complex.abs_re_le_norm _
        exact h1.trans ((norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_exp_le_of_isHermitian_complex (hH.add hh)
            (by linarith [norm_add_le H (X ω), hb]))
          (Nat.cast_nonneg _))))
  have hconc : ConcaveOn ℝ {P : Matrix d d ℂ | P.PosDef} g := by
    simpa only [g, RCLike.re_eq_complex_re] using concaveOn_re_trace_exp_add_cfc_log hH
  rw [integral_congr_ae hgf]
  exact (hconc.subset hS_sub (convex_Icc_complex _ _)).le_map_integral
    (htr.comp_continuousOn ((continuous_exp_complex d).comp_continuousOn
      (continuousOn_const.add
        ((contDiffOn_cfc_log (n := d) (𝕜 := ℂ) (k := 0)).continuousOn.mono hS_sub))))
    (isClosed_Icc_complex _ _)
    (by
      filter_upwards [hXh, hXb] with ω hh hb
      exact exp_mem_Icc_of_norm_le_complex hh hb)
    (integrable_exp_complex hXm hXh hXb) (hHz.congr hgf)

end ComplexLieb

end Matrix

namespace ProbabilityTheory

/-! ### 2. Complex Matrix Gaussian Series and Second-Moment Variance Identities -/

section SeriesDefs

variable {m n ι : Type*}

/-- The rectangular complex matrix Gaussian series `∑ k, g k • A k` associated with a finite
family `A : ι → Matrix m n ℂ` and coefficient vector `g : ι → ℂ`. -/
def complexGaussianMatrixSeries [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℂ) : Matrix m n ℂ :=
  ∑ k, g k • A k

/-- Definitional expansion of `ProbabilityTheory.complexGaussianMatrixSeries`. -/
theorem complexGaussianMatrixSeries_def [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℂ) :
    complexGaussianMatrixSeries A g = ∑ k, g k • A k :=
  (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.complexGaussianMatrixSeries`. -/
@[simp, grind =]
theorem complexGaussianMatrixSeries_apply [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℂ)
    (i : m) (j : n) :
    complexGaussianMatrixSeries A g i j = ∑ k, g k * A k i j := by
  simp [complexGaussianMatrixSeries_def, Matrix.sum_apply]

/-- At `g = 0`, `complexGaussianMatrixSeries A 0` vanishes. -/
@[simp, grind =]
theorem complexGaussianMatrixSeries_zero_right [Fintype ι] (A : ι → Matrix m n ℂ) :
    complexGaussianMatrixSeries A 0 = 0 := by
  simp [complexGaussianMatrixSeries_def]

/-- For the zero matrix family, `complexGaussianMatrixSeries 0 g` vanishes. -/
@[simp, grind =]
theorem complexGaussianMatrixSeries_zero_left [Fintype ι] (g : ι → ℂ) :
    complexGaussianMatrixSeries (0 : ι → Matrix m n ℂ) g = 0 := by
  simp [complexGaussianMatrixSeries_def]

open scoped Matrix.Norms.L2Operator in
/-- The matrix variance statistic `max ‖∑ k, A k * (A k)ᴴ‖ ‖∑ k, (A k)ᴴ * A k‖` (measured in the
Euclidean `ℓ₂` operator norm) of a finite family `A : ι → Matrix m n ℂ`. -/
def complexMatrixVarianceStat [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq m] [DecidableEq n] (A : ι → Matrix m n ℂ) : ℝ :=
  max ‖∑ k, A k * (A k)ᴴ‖ ‖∑ k, (A k)ᴴ * A k‖

open scoped Matrix.Norms.L2Operator in
/-- Definitional formula for `ProbabilityTheory.complexMatrixVarianceStat`. -/
theorem complexMatrixVarianceStat_def [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq m] [DecidableEq n] (A : ι → Matrix m n ℂ) :
    complexMatrixVarianceStat A = max ‖∑ k, A k * (A k)ᴴ‖ ‖∑ k, (A k)ᴴ * A k‖ :=
  (rfl)

/-- `complexMatrixVarianceStat A` is always nonnegative. -/
theorem complexMatrixVarianceStat_nonneg [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq m] [DecidableEq n] (A : ι → Matrix m n ℂ) :
    0 ≤ complexMatrixVarianceStat A := by
  open scoped Matrix.Norms.L2Operator in
  exact le_trans (norm_nonneg _) (le_max_left _ _)

/-- `complexMatrixVarianceStat 0` equals `0`. -/
@[simp, grind =]
theorem complexMatrixVarianceStat_zero [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq m] [DecidableEq n] :
    complexMatrixVarianceStat (0 : ι → Matrix m n ℂ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  simp [complexMatrixVarianceStat_def]

open scoped Matrix.Norms.L2Operator in
/-- Left Gram variance bound: `‖∑ k, A k * (A k)ᴴ‖ ≤ complexMatrixVarianceStat A`. -/
theorem norm_sum_mul_conjTranspose_le_complexMatrixVarianceStat
    [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (A : ι → Matrix m n ℂ) :
    ‖∑ k, A k * (A k)ᴴ‖ ≤ complexMatrixVarianceStat A :=
  le_max_left _ _

open scoped Matrix.Norms.L2Operator in
/-- Right Gram variance bound: `‖∑ k, (A k)ᴴ * A k‖ ≤ complexMatrixVarianceStat A`. -/
theorem norm_sum_conjTranspose_mul_le_complexMatrixVarianceStat
    [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (A : ι → Matrix m n ℂ) :
    ‖∑ k, (A k)ᴴ * A k‖ ≤ complexMatrixVarianceStat A :=
  le_max_right _ _

end SeriesDefs

section VarianceMoments

open scoped Matrix.Norms.L2Operator

private lemma integrable_mul_conj_std {ι : Type*} [Fintype ι] [DecidableEq ι] (k l : ι) :
    Integrable (fun g : ι → ℂ ↦ g k * star (g l))
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (1 : Matrix ι ι ℂ) k l

private lemma integral_mul_conj_std {ι : Type*} [Fintype ι] [DecidableEq ι] (k l : ι) :
    ∫ g : ι → ℂ, g k * star (g l)
      ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
        (1 : Matrix ι ι ℂ) k l := by
  simpa using integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one k l

private lemma series_mul_conjTranspose_eq_sum {m n ι : Type*} [Fintype n] [Fintype ι]
    (A : ι → Matrix m n ℂ) (g : ι → ℂ) :
    complexGaussianMatrixSeries A g * (complexGaussianMatrixSeries A g)ᴴ =
      ∑ k : ι, ∑ l : ι, (g k * star (g l)) • (A k * (A l)ᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, complexGaussianMatrixSeries_apply, smul_eq_mul, star_sum, star_mul]
  calc ∑ r : n, (∑ k : ι, g k * A k i r) * ∑ l : ι, star (A l j r) * star (g l)
      = ∑ r : n, ∑ k : ι, ∑ l : ι, (g k * star (g l)) * (A k i r * star (A l j r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : ι, ∑ l : ι, (g k * star (g l)) * ∑ r : n, A k i r * star (A l j r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

private lemma conjTranspose_mul_series_eq_sum {m n ι : Type*} [Fintype m] [Fintype ι]
    (A : ι → Matrix m n ℂ) (g : ι → ℂ) :
    (complexGaussianMatrixSeries A g)ᴴ * complexGaussianMatrixSeries A g =
      ∑ k : ι, ∑ l : ι, (g l * star (g k)) • ((A k)ᴴ * A l) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, complexGaussianMatrixSeries_apply, smul_eq_mul, star_sum, star_mul]
  calc ∑ r : m, (∑ k : ι, star (A k r i) * star (g k)) * ∑ l : ι, g l * A l r j
      = ∑ r : m, ∑ k : ι, ∑ l : ι, (g l * star (g k)) * (star (A k r i) * A l r j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : ι, ∑ l : ι, (g l * star (g k)) * ∑ r : m, star (A k r i) * A l r j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

/-- Integrability of `g ↦ Z(g) * Z(g)ᴴ` under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_mul_conjTranspose_complexGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    (A : ι → Matrix m n ℂ) :
    Integrable (fun g ↦ complexGaussianMatrixSeries A g * (complexGaussianMatrixSeries A g)ᴴ)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  simp_rw [series_mul_conjTranspose_eq_sum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_mul_conj_std k l).smul_const (A k * (A l)ᴴ)

/-- Left second-moment identity: under `properComplexGaussianMeasure 0 1`,
`𝔼[Z(g) Z(g)ᴴ] = ∑ k, A k * (A k)ᴴ`. -/
theorem integral_mul_conjTranspose_complexGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    (A : ι → Matrix m n ℂ) :
    ∫ g, complexGaussianMatrixSeries A g * (complexGaussianMatrixSeries A g)ᴴ
      ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
        ∑ k, A k * (A k)ᴴ := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  simp_rw [series_mul_conjTranspose_eq_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_mul_conj_std k l).smul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ (integrable_mul_conj_std k l).smul_const _]
  have hterm (l : ι) :
      ∫ g, (g k * star (g l)) • (A k * (A l)ᴴ) ∂μ =
        if k = l then A k * (A l)ᴴ else 0 := by
    rw [integral_smul_const, integral_mul_conj_std k l, Matrix.one_apply]
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ite_eq_left hkl, one_smul]
    · rw [ite_eq_right hkl, ite_eq_right hkl, zero_smul]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  exact Finset.sum_ite_eq_of_mem Finset.univ k (fun l ↦ A k * (A l)ᴴ) (Finset.mem_univ k)

/-- Integrability of `g ↦ Z(g)ᴴ * Z(g)` under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_conjTranspose_mul_complexGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (A : ι → Matrix m n ℂ) :
    Integrable (fun g ↦ (complexGaussianMatrixSeries A g)ᴴ * complexGaussianMatrixSeries A g)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  simp_rw [conjTranspose_mul_series_eq_sum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_mul_conj_std l k).smul_const ((A k)ᴴ * A l)

/-- Right second-moment identity: under `properComplexGaussianMeasure 0 1`,
`𝔼[Z(g)ᴴ Z(g)] = ∑ k, (A k)ᴴ * A k`. -/
theorem integral_conjTranspose_mul_complexGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (A : ι → Matrix m n ℂ) :
    ∫ g, (complexGaussianMatrixSeries A g)ᴴ * complexGaussianMatrixSeries A g
      ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
        ∑ k, (A k)ᴴ * A k := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  simp_rw [conjTranspose_mul_series_eq_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_mul_conj_std l k).smul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ (integrable_mul_conj_std l k).smul_const _]
  have hterm (l : ι) :
      ∫ g, (g l * star (g k)) • ((A k)ᴴ * A l) ∂μ =
        if k = l then (A k)ᴴ * A l else 0 := by
    rw [integral_smul_const, integral_mul_conj_std l k, Matrix.one_apply]
    by_cases hkl : k = l
    · rw [ite_eq_left hkl.symm, ite_eq_left hkl, one_smul]
    · rw [ite_eq_right (Ne.symm hkl), ite_eq_right hkl, zero_smul]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  exact Finset.sum_ite_eq_of_mem Finset.univ k (fun l ↦ (A k)ᴴ * A l) (Finset.mem_univ k)

end VarianceMoments

/-! ### 3. Exact Tropp Bound for Rectangular Complex Matrix Gaussian Series -/

section TroppComplexGaussianSeries

open scoped Matrix.Norms.L2Operator

private def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma clampReal_neg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampReal R (-x) = -clampReal R x := by
  simp only [clampReal]
  rcases lt_trichotomy x (-R) with h1 | rfl | h1
  · have hx1 : R < -x := by linarith
    rw [min_eq_right (by linarith : x ≤ R), max_eq_left h1.le,
      min_eq_left hx1.le, max_eq_right (by linarith : -R ≤ R), neg_neg]
  · rw [neg_neg, min_eq_right (by linarith : -R ≤ R), max_self,
      min_self, max_eq_right (by linarith : -R ≤ R), neg_neg]
  · rcases le_or_gt x R with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le,
        min_eq_right (by linarith : -x ≤ R), max_eq_right (by linarith : -R ≤ -x)]
    · rw [min_eq_left h2.le, max_eq_right (by linarith : -R ≤ R),
        min_eq_right (by linarith : -x ≤ R), max_eq_left (by linarith : -x ≤ -R)]

private lemma abs_clampReal_le_of_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left (-R) (min R x), max_le (by linarith) (min_le_left R x)⟩

private lemma abs_clampReal_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clampReal R x| ≤ |x| := by
  simp only [clampReal]
  rcases le_or_gt x (-R) with h1 | h1
  · rw [min_eq_right (by linarith : x ≤ R), max_eq_left h1, abs_neg, abs_of_nonneg hR]
    exact (le_neg.mpr h1).trans (neg_le_abs x)
  · rcases le_or_gt x R with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le]
    · rw [min_eq_left h2.le, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg hR]
      exact h2.le.trans (le_abs_self x)

private lemma tendsto_clampReal_atTop (x : ℝ) :
    Tendsto (fun N : ℕ ↦ clampReal (N : ℝ) x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with N hN
  have hxN : |x| ≤ (N : ℝ) := le_trans (Nat.le_ceil |x|) (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := abs_le.mp hxN
  simp only [clampReal, min_eq_right h2, max_eq_right h1]

private lemma cosh_clampReal_le {R : ℝ} (hR : 0 ≤ R) (y x : ℝ) :
    (Real.exp (y * clampReal R x) + Real.exp (-(y * clampReal R x))) / 2 ≤
      (Real.exp (y * x) + Real.exp (-(y * x))) / 2 := by
  have h1 : |y * clampReal R x| ≤ |y * x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_clampReal_le_abs hR x) (abs_nonneg y)
  have hcosh {a b : ℝ} (hab : |a| ≤ |b|) :
      (Real.exp a + Real.exp (-a)) / 2 ≤ (Real.exp b + Real.exp (-b)) / 2 := by
    have hsym (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 =
        (Real.exp |u| + Real.exp (-|u|)) / 2 := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, neg_neg, add_comm]
    rw [hsym a, hsym b]
    set u := |a|
    set v := |b|
    have hu0 : 0 ≤ u := abs_nonneg a
    have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
        (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
      rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add, mul_inv]
      have heu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      have hev : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
      field_simp [heu, hev]
      ring
    have hf1 : 0 ≤ Real.exp v - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
    have hf2 : 0 ≤ 1 - Real.exp (-(u + v)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    linarith [mul_nonneg hf1 hf2]
  exact hcosh h1

private lemma isHermitian_real_smul {d : Type*} {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma abs_eigenvalue_le_norm {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) (i : d) :
    |hX.eigenvalues i| ≤ ‖X‖ := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hX]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hX.eigenvalues i

private lemma continuous_re_trace_cgs (d : Type*) [Fintype d] :
    Continuous (fun M : Matrix d d ℂ ↦ M.trace.re) := by
  change Continuous fun M : Matrix d d ℂ ↦ (∑ i : d, M i i).re
  fun_prop

private lemma norm_re_trace_exp_le_cgs {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖(exp A).trace.re‖ ≤ (Fintype.card d : ℝ) * Real.exp r := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Matrix.norm_exp_le_of_isHermitian_complex hA hAr)
      (Nat.cast_nonneg _)))

private lemma integrable_re_trace_exp_clamped {d κ : Type*} [Fintype d] [DecidableEq d] [Finite κ]
    (B : κ → Matrix d d ℂ) (hB : ∀ j, (B j).IsHermitian) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ)
    (s : Finset κ) (H₀ : Matrix d d ℂ) (hH₀ : H₀.IsHermitian)
    {P : Measure (κ → ℝ)} [IsProbabilityMeasure P] :
    Integrable (fun x : κ → ℝ ↦
      (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re) P := by
  have _ := Fintype.ofFinite κ
  have hc : Continuous (fun x : κ → ℝ ↦
      (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re) :=
    (continuous_re_trace_cgs d).comp ((Matrix.continuous_exp_complex d).comp
      (continuous_const.add (continuous_finsetSum _ fun j _ ↦
        ((continuous_const.mul (continuous_const.max
          (continuous_const.min (continuous_apply j)))).smul continuous_const))))
  refine Integrable.of_bound hc.aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (‖H₀‖ + ∑ j ∈ s, |θ| * R * ‖B j‖)) (ae_of_all _ fun x ↦ ?_)
  refine norm_re_trace_exp_le_cgs
    (hH₀.add (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.isHermitian_zero fun j _ ↦ isHermitian_real_smul (hB j) _)) ?_
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR (x j)) (abs_nonneg θ))
    (norm_nonneg _)

private lemma integral_exp_clampReal_gaussian_le {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    (∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂gaussianReal 0 (2⁻¹ : ℝ≥0)) ≤
      exp ((θ ^ 2 / 4) • H ^ 2) := by
  set ν : Measure ℝ := gaussianReal 0 (2⁻¹ : ℝ≥0)
  have hneg_map : ν.map Neg.neg = ν := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (2⁻¹ : ℝ≥0))
  have hbnd (x : ℝ) : ‖(θ * clampReal R x) • H‖ ≤ |θ| * R * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR x) (abs_nonneg θ))
      (norm_nonneg H)
  have hint_pos : Integrable (fun x : ℝ ↦ exp ((θ * clampReal R x) • H)) ν :=
    Integrable.of_bound
      (((Matrix.continuous_exp_complex d).comp
        ((continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).smul
          continuous_const)).aestronglyMeasurable)
      (Real.exp (|θ| * R * ‖H‖))
      (ae_of_all _ fun x ↦
        Matrix.norm_exp_le_of_isHermitian_complex (isHermitian_real_smul hH _) (hbnd x))
  have hmp_neg : MeasurePreserving Neg.neg ν ν := ⟨measurable_neg, hneg_map⟩
  have hint_neg : Integrable (fun x : ℝ ↦ exp ((-(θ * clampReal R x)) • H)) ν := by
    have hcomp := hmp_neg.integrable_comp_of_integrable hint_pos
    simpa only [Function.comp_def, clampReal_neg hR, mul_neg] using hcomp
  have hsym_int : ∫ x : ℝ, exp ((-(θ * clampReal R x)) • H) ∂ν =
      ∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂ν := by
    have hmap := integral_map measurable_neg.aemeasurable
      (hneg_map.symm ▸ hint_pos.aestronglyMeasurable)
    rw [hneg_map] at hmap
    simpa only [clampReal_neg hR, mul_neg] using hmap.symm
  have hhalf : ∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂ν =
      ∫ x : ℝ, (2⁻¹ : ℝ) • (exp ((θ * clampReal R x) • H) +
        exp ((-(θ * clampReal R x)) • H)) ∂ν := by
    rw [integral_smul, integral_add hint_pos hint_neg, hsym_int, ← two_smul ℝ, smul_smul]
    norm_num
  rw [hhalf, Matrix.le_iff]
  set f_avg : ℝ → Matrix d d ℂ := fun x ↦
    (2⁻¹ : ℝ) • (exp ((θ * clampReal R x) • H) + exp ((-(θ * clampReal R x)) • H))
  have hf_avg_int : Integrable f_avg ν := (hint_pos.add hint_neg).smul (2⁻¹ : ℝ)
  have hHer_diff : (exp ((θ ^ 2 / 4) • H ^ 2) - ∫ x : ℝ, f_avg x ∂ν).IsHermitian := by
    have h1 := (isHermitian_real_smul (hH.pow 2) (θ ^ 2 / 4)).posDef_exp.isHermitian
    have h2 : (∫ x : ℝ, f_avg x ∂ν).IsHermitian := by
      ext i j
      let entryCLM (a c : d) : Matrix d d ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M a c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hproj (a c : d) : (∫ x : ℝ, f_avg x ∂ν) a c = ∫ x : ℝ, f_avg x a c ∂ν :=
        ((entryCLM a c).integral_comp_comm hf_avg_int).symm
      rw [Matrix.conjTranspose_apply, hproj j i, hproj i j, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hxH : (f_avg x).IsHermitian :=
        isHermitian_real_smul
          ((isHermitian_real_smul hH _).posDef_exp.isHermitian.add
            (isHermitian_real_smul hH _).posDef_exp.isHermitian) _
      simpa only [Complex.star_def, Matrix.conjTranspose_apply] using congr_fun₂ hxH i j
    exact h1.sub h2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHer_diff fun v ↦
    Complex.nonneg_iff.mpr ⟨?_, by
      simpa only [RCLike.im_eq_complex_im] using
        (hHer_diff.im_star_dotProduct_mulVec_self v).symm⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
  let quadCLM : Matrix d d ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hquad_int : (star v ⬝ᵥ (∫ x : ℝ, f_avg x ∂ν) *ᵥ v).re =
      ∫ x : ℝ, (star v ⬝ᵥ f_avg x *ᵥ v).re ∂ν :=
    (quadCLM.integral_comp_comm hf_avg_int).symm
  rw [hquad_int]
  set U : Matrix d d ℂ := ↑hH.eigenvectorUnitary
  set lam : d → ℝ := hH.eigenvalues
  set w : d → ℝ := fun i ↦ ‖(Uᴴ *ᵥ v) i‖ ^ 2
  have hquad_cfc (f : ℝ → ℝ) :
      (star v ⬝ᵥ cfc f H *ᵥ v).re = ∑ i : d, f (lam i) * w i := by
    rw [hH.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
      ext p
      simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec,
        Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Function.comp_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfin := H.finite_real_spectrum
  have hexp_c (c : ℝ) : exp (c • H) = cfc (fun s : ℝ ↦ Real.exp (c * s)) H := by
    rw [← Matrix.cfc_real_exp_eq_exp_complex (isHermitian_real_smul hH c),
      ← cfc_comp_smul c Real.exp H Real.continuous_exp.continuousOn hH.isSelfAdjoint]
    rfl
  have hexp_sq : exp ((θ ^ 2 / 4) • H ^ 2) =
      cfc (fun s : ℝ ↦ Real.exp (θ ^ 2 / 4 * s ^ 2)) H := by
    rw [← Matrix.cfc_real_exp_eq_exp_complex (isHermitian_real_smul (hH.pow 2) (θ ^ 2 / 4)),
      show (θ ^ 2 / 4) • H ^ 2 = cfc (fun s : ℝ ↦ θ ^ 2 / 4 * s ^ 2) H by
        rw [cfc_const_mul (θ ^ 2 / 4) _ H (hfin.continuousOn _),
          cfc_pow_id H 2 hH.isSelfAdjoint],
      ← cfc_comp' Real.exp (fun s : ℝ ↦ θ ^ 2 / 4 * s ^ 2) H
        Real.continuous_exp.continuousOn (hfin.continuousOn _)]
  have hpt_eq (x : ℝ) :
      (star v ⬝ᵥ f_avg x *ᵥ v).re =
        ∑ i : d, ((Real.exp (θ * lam i * clampReal R x) +
          Real.exp (-(θ * lam i * clampReal R x))) / 2) * w i := by
    have hcfc : f_avg x =
        cfc (fun s : ℝ ↦ (Real.exp (θ * s * clampReal R x) +
          Real.exp (-(θ * s * clampReal R x))) / 2) H := by
      dsimp only [f_avg]
      rw [hexp_c (θ * clampReal R x), hexp_c (-(θ * clampReal R x)),
        ← cfc_add H _ _ (hfin.continuousOn _) (hfin.continuousOn _),
        show (2⁻¹ : ℝ) • cfc (fun a ↦ Real.exp (θ * clampReal R x * a) +
            Real.exp (-(θ * clampReal R x) * a)) H =
          cfc (fun a ↦ (2⁻¹ : ℝ) * (Real.exp (θ * clampReal R x * a) +
            Real.exp (-(θ * clampReal R x) * a))) H by
          rw [cfc_const_mul (2⁻¹ : ℝ) _ H (hfin.continuousOn _)]]
      refine cfc_congr fun s _ ↦ ?_
      have harg1 : θ * clampReal R x * s = θ * s * clampReal R x := by ring
      have harg2 : -(θ * clampReal R x) * s = -(θ * s * clampReal R x) := by ring
      rw [harg1, harg2]
      ring
    rw [hcfc, hquad_cfc]
  simp_rw [hpt_eq]
  have hint_mgf (t : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
    have h := integrableExpSet_id_gaussianReal (μ := 0) (v := (2⁻¹ : ℝ≥0))
    have ht : t ∈ integrableExpSet id ν := by rw [h]; trivial
    simpa [integrableExpSet] using ht
  have hmgf_val (t : ℝ) : ∫ x : ℝ, Real.exp (t * x) ∂ν = Real.exp (t ^ 2 / 4) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (2⁻¹ : ℝ≥0))) t
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    exact h.trans (by congr 1; push_cast; ring)
  have hint_cosh (t : ℝ) :
      Integrable (fun x : ℝ ↦ (Real.exp (t * x) + Real.exp (-(t * x))) / 2) ν := by
    have h1 := ((hint_mgf t).add (hint_mgf (-t))).div_const 2
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, neg_mul]
  have hint_clamp_cosh (t : ℝ) :
      Integrable (fun x : ℝ ↦ (Real.exp (t * clampReal R x) +
        Real.exp (-(t * clampReal R x))) / 2) ν := by
    refine (hint_cosh t).mono'
      ((((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.max (continuous_const.min continuous_id)))).add
        (Real.continuous_exp.comp ((continuous_const.mul
          (continuous_const.max (continuous_const.min continuous_id))).neg))).div_const
            2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact cosh_clampReal_le hR t x
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_clamp_cosh (θ * lam i)).mul_const (w i),
    hexp_sq, hquad_cfc]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∫ x : ℝ, (Real.exp (θ * lam i * clampReal R x) +
        Real.exp (-(θ * lam i * clampReal R x))) / 2 ∂ν
      ≤ ∫ x : ℝ, (Real.exp (θ * lam i * x) + Real.exp (-(θ * lam i * x))) / 2 ∂ν :=
        integral_mono (hint_clamp_cosh (θ * lam i)) (hint_cosh (θ * lam i))
          (cosh_clampReal_le hR (θ * lam i))
    _ = Real.exp (θ ^ 2 / 4 * lam i ^ 2) := by
        have h1 : (fun x : ℝ ↦ (Real.exp (θ * lam i * x) + Real.exp (-(θ * lam i * x))) / 2) =
            fun x : ℝ ↦ (Real.exp ((θ * lam i) * x) + Real.exp ((-(θ * lam i)) * x)) * 2⁻¹ := by
          ext x
          rw [neg_mul]
          ring
        rw [h1, integral_mul_const, integral_add (hint_mgf _) (hint_mgf _),
          hmgf_val, hmgf_val]
        have hsq1 : (θ * lam i) ^ 2 / 4 = θ ^ 2 / 4 * lam i ^ 2 := by ring
        have hsq2 : (-(θ * lam i)) ^ 2 / 4 = θ ^ 2 / 4 * lam i ^ 2 := by ring
        rw [hsq1, hsq2]
        ring

private lemma real_gaussian_truncated_lieb_induction
    {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ]
    (B : κ → Matrix d d ℂ) (hB : ∀ j, (B j).IsHermitian)
    {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) (s : Finset κ)
    (H₀ : Matrix d d ℂ) (hH₀ : H₀.IsHermitian) :
    ∫ x : κ → ℝ, (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re
      ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) ≤
        (exp (H₀ + ∑ j ∈ s, (θ ^ 2 / 4) • B j ^ 2)).trace.re := by
  classical
  set ν : Measure ℝ := gaussianReal 0 (2⁻¹ : ℝ≥0)
  set P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ ν
  induction s using Finset.cons_induction generalizing H₀ with
  | empty =>
    simp
  | cons a t ha ih =>
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : κ ↦ ν) a
    set F : (κ → ℝ) → ℝ := fun x ↦
      (exp (H₀ + ∑ j ∈ Finset.cons a t ha, (θ * clampReal R (x j)) • B j)).trace.re
    have hF_int : Integrable F P :=
      integrable_re_trace_exp_clamped B hB hR θ (Finset.cons a t ha) H₀ hH₀
    have hF_prod_int : Integrable (fun q : (κ → ℝ) × ℝ ↦ F (Function.update q.1 a q.2))
        (P.prod ν) :=
      hmp.integrable_comp_of_integrable hF_int
    have hpull_F : ∫ x : κ → ℝ, F x ∂P =
        ∫ q : (κ → ℝ) × ℝ, F (Function.update q.1 a q.2) ∂(P.prod ν) := by
      have hmap := integral_map (μ := P.prod ν) hmp.measurable.aemeasurable
        (f := F) (hmp.map_eq.symm ▸ (hF_int.aestronglyMeasurable :
          AEStronglyMeasurable F (Measure.pi fun _ : κ ↦ ν)))
      rw [hmp.map_eq] at hmap
      exact hmap
    rw [hpull_F, integral_prod _ hF_prod_int]
    have hslice (x : κ → ℝ) :
        ∫ u : ℝ, F (Function.update x a u) ∂ν ≤
          (exp ((H₀ + (θ ^ 2 / 4) • B a ^ 2) +
            ∑ j ∈ t, (θ * clampReal R (x j)) • B j)).trace.re := by
      set H_t : Matrix d d ℂ := H₀ + ∑ j ∈ t, (θ * clampReal R (x j)) • B j
      have hHt_her : H_t.IsHermitian :=
        hH₀.add (Finset.sum_induction _ Matrix.IsHermitian
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero
          fun j _ ↦ isHermitian_real_smul (hB j) _)
      have hupd (u : ℝ) : F (Function.update x a u) =
          (exp (H_t + (θ * clampReal R u) • B a)).trace.re := by
        dsimp only [F, H_t]
        rw [Finset.sum_cons, Function.update_self]
        have hsum_eq : ∑ j ∈ t, (θ * clampReal R (Function.update x a u j)) • B j =
            ∑ j ∈ t, (θ * clampReal R (x j)) • B j :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
        rw [hsum_eq]
        congr 3
        abel
      simp_rw [hupd]
      have hXa_meas : AEMeasurable (fun u : ℝ ↦ (θ * clampReal R u) • B a) ν :=
        (((continuous_const.mul (continuous_const.max
          (continuous_const.min continuous_id))).smul continuous_const).measurable.aemeasurable)
      have hXa_her : ∀ᵐ u ∂ν, ((θ * clampReal R u) • B a).IsHermitian :=
        ae_of_all _ fun u ↦ isHermitian_real_smul (hB a) _
      have hXa_bdd : ∀ᵐ u ∂ν, ‖(θ * clampReal R u) • B a‖ ≤ |θ| * R * ‖B a‖ :=
        ae_of_all _ fun u ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR u) (abs_nonneg θ))
            (norm_nonneg _)
      have hlieb := Matrix.integral_re_trace_exp_add_le (μ := ν) hHt_her hXa_meas hXa_her hXa_bdd
      have hpos := Matrix.posDef_integral_exp (μ := ν) hXa_meas hXa_her hXa_bdd
      have hloew := Matrix.cfc_log_le_cfc_log_of_le hpos
        (integral_exp_clampReal_gaussian_le (hB a) hR θ)
      rw [(isHermitian_real_smul (hB a |>.pow 2) (θ ^ 2 / 4)).cfc_log_exp] at hloew
      have hmono := Matrix.re_trace_exp_le_of_le
        (hHt_her.add (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)))
        (add_le_add_right hloew H_t)
      have hle : ∫ u : ℝ, (exp (H_t + (θ * clampReal R u) • B a)).trace.re ∂ν ≤
          (exp (H_t + (θ ^ 2 / 4) • B a ^ 2)).trace.re := by
        simpa only [RCLike.re_eq_complex_re] using hlieb.trans hmono
      have hcomm : H_t + (θ ^ 2 / 4) • B a ^ 2 =
          (H₀ + (θ ^ 2 / 4) • B a ^ 2) + ∑ j ∈ t, (θ * clampReal R (x j)) • B j := by
        dsimp only [H_t]
        abel
      rwa [hcomm] at hle
    have hG_int : Integrable (fun x : κ → ℝ ↦
        (exp ((H₀ + (θ ^ 2 / 4) • B a ^ 2) + ∑ j ∈ t, (θ * clampReal R (x j)) • B j)).trace.re)
        P :=
      integrable_re_trace_exp_clamped B hB hR θ t (H₀ + (θ ^ 2 / 4) • B a ^ 2)
        (hH₀.add (isHermitian_real_smul ((hB a).pow 2) _))
    have hstep1 := integral_mono hF_prod_int.integral_prod_left hG_int hslice
    have hstep2 := ih (H₀ + (θ ^ 2 / 4) • B a ^ 2)
      (hH₀.add (isHermitian_real_smul ((hB a).pow 2) _))
    simpa only [Finset.sum_cons, add_assoc] using hstep1.trans hstep2

private lemma map_complexToRealPi_properComplexGaussianMeasure_zero_one
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map (complexToRealPi ι) =
      Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h, div_eq_mul_inv]
  have hscale : multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      ((2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map (fun z ↦ Real.sqrt (2⁻¹ : ℝ) • z) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      Matrix.PosSemidef.one (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Real.sqrt (2⁻¹ : ℝ))
    simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2⁻¹)] using h.symm
  have h1 := multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (ι ⊕ ι))
  simp only [PiLp.zero_apply] at h1
  have hpi_scale : (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
      (fun x : ι ⊕ ι → ℝ ↦ fun j ↦ Real.sqrt (2⁻¹ : ℝ) * x j) =
      Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    congr 1; funext j
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext; push_cast
    rw [mul_one, Real.sq_sqrt (by positivity)]
  have hpi_comp : (complexToRealPi ι : (ι → ℂ) → (ι ⊕ ι → ℝ)) =
      (EuclideanSpace.equiv (ι ⊕ ι) ℝ) ∘ (complexToRealEuclidean ι) := by
    funext z; exact (ofLp_complexToRealEuclidean ι z).symm
  rw [hpi_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero, hcov, hscale, h1,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), ← hpi_scale]
  congr 1

/-- Integrability of the Euclidean (`ℓ₂`) operator norm `g ↦ ‖complexGaussianMatrixSeries A g‖`
under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_opNorm_complexGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (A : ι → Matrix m n ℂ) :
    Integrable (fun g ↦ ‖complexGaussianMatrixSeries A g‖)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hcont : Continuous (fun g : ι → ℂ ↦ ‖complexGaussianMatrixSeries A g‖) := by
    simp only [complexGaussianMatrixSeries_def]
    exact continuous_norm.comp (continuous_finsetSum _ fun k _ ↦
      (continuous_apply k).smul continuous_const)
  have hbnd : Integrable (fun g : ι → ℂ ↦ ∑ k : ι, ‖g k‖ * ‖A k‖) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) k 1
        (by simp)).integrable le_rfl).norm.mul_const ‖A k‖
  refine hbnd.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), complexGaussianMatrixSeries_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_smul])

private lemma exp_mul_opNorm_le_re_trace_exp_hermitize
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n)
    (M : Matrix m n ℂ) :
    ∀ θ : ℝ, Real.exp (θ * ‖M‖) ≤ (exp (θ • PaperLib.Matrix.hermitize M)).trace.re := by
  intro θ
  have hne : Nonempty (m ⊕ n) := by
    rw [← Fintype.card_pos_iff, Fintype.card_sum]
    omega
  have hH := PaperLib.Matrix.isHermitian_hermitize M
  have hθH : (θ • PaperLib.Matrix.hermitize M).IsHermitian := isHermitian_real_smul hH θ
  have htr_exp : (exp (θ • PaperLib.Matrix.hermitize M)).trace.re =
      ∑ j : m ⊕ n, Real.exp (θ * hH.eigenvalues j) := by
    have hcfc : exp (θ • PaperLib.Matrix.hermitize M) =
        cfc (fun x : ℝ ↦ Real.exp (θ * x)) (PaperLib.Matrix.hermitize M) := by
      rw [← Matrix.cfc_real_exp_eq_exp_complex hθH,
        ← cfc_comp_smul θ Real.exp (PaperLib.Matrix.hermitize M)
          Real.continuous_exp.continuousOn hH.isSelfAdjoint]
      rfl
    rw [hcfc, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum,
      Complex.ofReal_re]
  rw [htr_exp]
  have hmax : ∃ j₀ : m ⊕ n, |hH.eigenvalues j₀| = ‖M‖ := by
    have hnorm := Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH
    rw [PaperLib.Matrix.l2_opNorm_hermitize] at hnorm
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : m ⊕ n ↦ |hH.eigenvalues j|)
    refine ⟨j₀, hj₀.symm.trans ?_⟩
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [hnorm]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
    · rw [hnorm]
      refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j ↦ ?_
      · exact (abs_nonneg (hH.eigenvalues j₀)).trans
          (Finset.le_sup' (fun k : m ⊕ n ↦ |hH.eigenvalues k|) (Finset.mem_univ j₀))
      · simpa only [Real.norm_eq_abs] using
          Finset.le_sup' (fun k : m ⊕ n ↦ |hH.eigenvalues k|) (Finset.mem_univ j)
  obtain ⟨j₀, hj₀⟩ := hmax
  by_cases hpos : 0 ≤ hH.eigenvalues j₀
  · have hval : hH.eigenvalues j₀ = ‖M‖ := by rwa [abs_of_nonneg hpos] at hj₀
    rw [← hval]
    exact Finset.single_le_sum (f := fun j : m ⊕ n ↦ Real.exp (θ * hH.eigenvalues j))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  · push Not at hpos
    have hval : hH.eigenvalues j₀ = -‖M‖ := by
      rw [abs_of_neg hpos] at hj₀
      linarith
    have hneg_her : (-PaperLib.Matrix.hermitize M).IsHermitian := hH.neg
    have hmult_eq : Finset.univ.val.map hH.eigenvalues =
        Finset.univ.val.map hneg_her.eigenvalues := by
      have hcp : (PaperLib.Matrix.hermitize M).charpoly =
          Polynomial.X ^ 0 * (-PaperLib.Matrix.hermitize M).charpoly := by
        simp [PaperLib.Matrix.charpoly_neg_hermitize M]
      simpa using hH.map_eigenvalues_of_charpoly_eq_X_pow_mul hneg_her hcp
    have hmem_neg : ‖M‖ ∈ Finset.univ.val.map hneg_her.eigenvalues := by
      have hspec : ‖M‖ ∈ spectrum ℝ (-PaperLib.Matrix.hermitize M) := by
        have hmem_M : -‖M‖ ∈ spectrum ℝ (PaperLib.Matrix.hermitize M) := by
          rw [hH.spectrum_real_eq_range_eigenvalues]
          exact ⟨j₀, hval⟩
        rw [← spectrum.neg_eq]
        simpa using hmem_M
      rw [hneg_her.spectrum_real_eq_range_eigenvalues] at hspec
      obtain ⟨j₁, hj₁⟩ := hspec
      exact Multiset.mem_map.mpr ⟨j₁, Finset.mem_univ j₁, hj₁⟩
    rw [← hmult_eq, Multiset.mem_map] at hmem_neg
    obtain ⟨j₁, _, hj₁⟩ := hmem_neg
    rw [← hj₁]
    exact Finset.single_le_sum (f := fun j : m ⊕ n ↦ Real.exp (θ * hH.eigenvalues j))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₁)

/-- **Expected Spectral Norm Bound for Rectangular Complex Matrix Gaussian Series.**
For finite index types `m, n, ι` with `2 ≤ Fintype.card m + Fintype.card n` and any family
`A : ι → Matrix m n ℂ`, the expected Euclidean (`ℓ₂`) operator norm of
`Z(g) = ∑ k, g k • A k` under standard proper complex Gaussian coefficients
`g ~ ℂN(0, I_ι)` satisfies the sharp constant `√2` bound
`𝔼[‖Z(g)‖] ≤ √(2 · σ² · log(|m| + |n|))`, where
`σ² = max ‖∑ k, A k * (A k)ᴴ‖ ‖∑ k, (A k)ᴴ * A k‖`. -/
theorem integral_opNorm_complexGaussianMatrixSeries_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq m] [DecidableEq n] [DecidableEq ι]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n)
    (A : ι → Matrix m n ℂ) :
    ∫ g, ‖complexGaussianMatrixSeries A g‖
      ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) ≤
        Real.sqrt (2 * complexMatrixVarianceStat A *
          Real.log (Fintype.card m + Fintype.card n)) := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  set σsq := complexMatrixVarianceStat A
  set D : ℝ := (Fintype.card m : ℝ) + Fintype.card n
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]
    exact_mod_cast hmn
  have hD_pos : 0 < D := by linarith
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  by_cases hσ0 : σsq = 0
  · have hA0 : ∀ k : ι, A k = 0 := fun k ↦ by
      have hmax0 : ‖∑ j, A j * (A j)ᴴ‖ ≤ 0 := by
        simpa only [σsq, hσ0] using norm_sum_mul_conjTranspose_le_complexMatrixVarianceStat A
      have hsum0 : ∑ j, A j * (A j)ᴴ = 0 := norm_le_zero_iff.mp hmax0
      ext i j
      have hdiag : (∑ l, A l * (A l)ᴴ) i i = 0 := by rw [hsum0]; rfl
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum] at hdiag
      have hreal : ∑ l : ι, ∑ r : n, Complex.normSq (A l i r) = 0 :=
        Complex.ofReal_eq_zero.mp hdiag
      have hterm0 : ∑ r : n, Complex.normSq (A k i r) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg
          (fun l _ ↦ Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _) |>.mp hreal k
          (Finset.mem_univ k)
      have hij0 : Complex.normSq (A k i j) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Complex.normSq_nonneg _) |>.mp hterm0 j
          (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hij0
    have hZ0 : ∀ g : ι → ℂ, complexGaussianMatrixSeries A g = 0 := fun g ↦ by
      simp [complexGaussianMatrixSeries_def, hA0]
    simp [hZ0, hσ0, σsq]
  have hσ_pos : 0 < σsq := lt_of_le_of_ne (complexMatrixVarianceStat_nonneg A) (Ne.symm hσ0)
  let B : ι ⊕ ι → Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    Sum.elim (fun k ↦ PaperLib.Matrix.hermitize (A k))
      (fun k ↦ PaperLib.Matrix.hermitize (Complex.I • A k))
  have hB_her (j : ι ⊕ ι) : (B j).IsHermitian := by
    cases j with
    | inl k => exact PaperLib.Matrix.isHermitian_hermitize (A k)
    | inr k => exact PaperLib.Matrix.isHermitian_hermitize (Complex.I • A k)
  have hB_sq_sum : ∑ j : ι ⊕ ι, (B j) ^ 2 =
      (2 : ℝ) • Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k) := by
    rw [Fintype.sum_sum_type]
    have hI (k : ι) : PaperLib.Matrix.hermitize (Complex.I • A k) ^ 2 =
        PaperLib.Matrix.hermitize (A k) ^ 2 := by
      rw [PaperLib.Matrix.hermitize_sq, PaperLib.Matrix.hermitize_sq, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp
    simp only [B, Sum.elim_inl, Sum.elim_inr, hI, PaperLib.Matrix.hermitize_sq, ← two_smul ℝ]
    congr 1
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  have hB_sq_le : ∑ j : ι ⊕ ι, (B j) ^ 2 ≤
      (2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
    rw [hB_sq_sum]
    have hblk_her : (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
        (∑ k, (A k)ᴴ * A k)).IsHermitian :=
      Matrix.IsHermitian.fromBlocks
        (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          Matrix.isHermitian_zero fun k _ ↦ Matrix.isHermitian_mul_conjTranspose_self (A k))
        (by simp)
        (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          Matrix.isHermitian_zero fun k _ ↦ Matrix.isHermitian_conjTranspose_mul_self (A k))
    have hblk_norm : ‖Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k)‖ ≤ σsq := by
      let M_blk := Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k)
      let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M_blk
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hσ_pos.le fun w ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hnorm_sum (z : EuclideanSpace ℂ (m ⊕ n)) :
          ‖z‖ ^ 2 = ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inl)‖ ^ 2 +
            ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inr)‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
      let u : EuclideanSpace ℂ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
      let v : EuclideanSpace ℂ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
      have hw_app : (T w).ofLp =
          Sum.elim ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp) ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp) := by
        simp [T, M_blk, u, v, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
      have hTw : ‖T w‖ ^ 2 =
          ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 +
            ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 := by
        rw [hnorm_sum (T w), hw_app]
        simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hu : ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 ≤ σsq ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((∑ k, A k * (A k)ᴴ).l2_opNorm_mulVec u).trans
            (mul_le_mul_of_nonneg_right
              (norm_sum_mul_conjTranspose_le_complexMatrixVarianceStat A) (norm_nonneg u))) 2
      have hv : ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 ≤ σsq ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((∑ k, (A k)ᴴ * A k).l2_opNorm_mulVec v).trans
            (mul_le_mul_of_nonneg_right
              (norm_sum_conjTranspose_mul_le_complexMatrixVarianceStat A) (norm_nonneg v))) 2
      calc ‖T w‖ ^ 2 = ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 +
            ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 := hTw
        _ ≤ σsq ^ 2 * ‖u‖ ^ 2 + σsq ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
        _ = σsq ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ = (σsq * ‖w‖) ^ 2 := by rw [← hnorm_sum w, mul_pow]
    have hblk_le : Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k) ≤
        σsq • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
      have hfin := (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
        (∑ k, (A k)ᴴ * A k)).finite_real_spectrum
      rw [show σsq • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
          cfc (fun _ : ℝ ↦ σsq) (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
            (∑ k, (A k)ᴴ * A k)) by
        rw [cfc_const σsq _ hblk_her.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
      conv_lhs => rw [← cfc_id' ℝ _ hblk_her.isSelfAdjoint]
      refine cfc_mono (fun y hy ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
      rw [hblk_her.spectrum_real_eq_range_eigenvalues] at hy
      obtain ⟨i, rfl⟩ := hy
      exact (le_abs_self _).trans ((abs_eigenvalue_le_norm hblk_her i).trans hblk_norm)
    rw [Matrix.le_iff] at hblk_le ⊢
    have hsub : (2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) -
        (2 : ℝ) • Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k) =
        (2 : ℝ) • (σsq • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) -
          Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k)) := by
      rw [smul_sub, smul_smul]
    rw [hsub]
    exact hblk_le.smul (by norm_num : (0 : ℝ) ≤ 2)
  have hmgf_bound (θ : ℝ) :
      ∫ g : ι → ℂ, Real.exp (θ * ‖complexGaussianMatrixSeries A g‖) ∂μ ≤
        D * Real.exp (θ ^ 2 / 2 * σsq) ∧
      Integrable (fun g : ι → ℂ ↦ Real.exp (θ * ‖complexGaussianMatrixSeries A g‖)) μ := by
    set P_real : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)
    have hdecomp (g : ι → ℂ) :
        θ • PaperLib.Matrix.hermitize (complexGaussianMatrixSeries A g) =
          ∑ j : ι ⊕ ι, (θ * complexToRealPi ι g j) • B j := by
      have hg (k : ι) : g k • A k =
          (g k).re • A k + (g k).im • (Complex.I • A k) := by
        ext i l
        simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
        nth_rw 1 [← Complex.re_add_im (g k)]
        ring
      have hsum_herm : PaperLib.Matrix.hermitize (complexGaussianMatrixSeries A g) =
          ∑ j : ι ⊕ ι, (complexToRealPi ι g j) • B j := by
        rw [complexGaussianMatrixSeries_def, Fintype.sum_sum_type]
        have hlin : ∀ s : Finset ι,
            PaperLib.Matrix.hermitize (∑ k ∈ s, g k • A k) =
              ∑ k ∈ s, (g k).re • PaperLib.Matrix.hermitize (A k) +
                ∑ k ∈ s, (g k).im • PaperLib.Matrix.hermitize (Complex.I • A k) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons,
              PaperLib.Matrix.hermitize_add, ih, hg a, PaperLib.Matrix.hermitize_add,
              PaperLib.Matrix.hermitize_real_smul, PaperLib.Matrix.hermitize_real_smul]
            abel
        simpa [B] using hlin Finset.univ
      rw [hsum_herm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    have hfatou :
        ∫⁻ x : ι ⊕ ι → ℝ, ENNReal.ofReal
            ((exp (∑ j : ι ⊕ ι, (θ * x j) • B j)).trace.re) ∂P_real ≤
          ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) := by
      let FN (N : ℕ) (x : ι ⊕ ι → ℝ) : ℝ≥0∞ :=
        ENNReal.ofReal ((exp (∑ j : ι ⊕ ι, (θ * clampReal (N : ℝ) (x j)) • B j)).trace.re)
      have hFN_meas (N : ℕ) : Measurable (FN N) := by
        have htr : Continuous (fun M : Matrix (m ⊕ n) (m ⊕ n) ℂ ↦ M.trace.re) := by
          change Continuous fun M : Matrix (m ⊕ n) (m ⊕ n) ℂ ↦ (∑ i : m ⊕ n, M i i).re
          fun_prop
        refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
        exact htr.comp ((Matrix.continuous_exp_complex (m ⊕ n)).comp
          (continuous_finsetSum _ fun j _ ↦
            ((continuous_const.mul (continuous_const.max
              (continuous_const.min (continuous_apply j)))).smul continuous_const)))
      have hFN_lim (x : ι ⊕ ι → ℝ) :
          Tendsto (fun N : ℕ ↦ FN N x) atTop
            (𝓝 (ENNReal.ofReal ((exp (∑ j : ι ⊕ ι, (θ * x j) • B j)).trace.re))) := by
        have htr : Continuous (fun M : Matrix (m ⊕ n) (m ⊕ n) ℂ ↦ M.trace.re) := by
          change Continuous fun M : Matrix (m ⊕ n) (m ⊕ n) ℂ ↦ (∑ i : m ⊕ n, M i i).re
          fun_prop
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        refine (htr.tendsto _).comp ((Matrix.continuous_exp_complex (m ⊕ n)).tendsto _ |>.comp ?_)
        exact tendsto_finsetSum _ fun j _ ↦
          ((tendsto_const_nhds.mul (tendsto_clampReal_atTop (x j))).smul tendsto_const_nhds)
      have hFN_bound (N : ℕ) :
          ∫⁻ x : ι ⊕ ι → ℝ, FN N x ∂P_real ≤
            ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) := by
        have hFN_nn (x : ι ⊕ ι → ℝ) :
            0 ≤ (exp (∑ j : ι ⊕ ι, (θ * clampReal (N : ℝ) (x j)) • B j)).trace.re := by
          have hHx : (∑ j : ι ⊕ ι, (θ * clampReal (N : ℝ) (x j)) • B j).IsHermitian :=
            Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
              Matrix.isHermitian_zero fun j _ ↦ isHermitian_real_smul (hB_her j) _
          have hpd := hHx.posDef_exp
          rw [hpd.isHermitian.trace_eq_sum_eigenvalues]
          simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, Complex.ofReal_re]
          exact Finset.sum_nonneg fun i _ ↦ (hpd.eigenvalues_pos i).le
        have hFN_int : Integrable (fun x : ι ⊕ ι → ℝ ↦
            (exp (∑ j : ι ⊕ ι, (θ * clampReal (N : ℝ) (x j)) • B j)).trace.re) P_real := by
          simpa only [zero_add] using integrable_re_trace_exp_clamped B hB_her (Nat.cast_nonneg N)
            θ Finset.univ 0 Matrix.isHermitian_zero (P := P_real)
        rw [show ∫⁻ x, FN N x ∂P_real = ENNReal.ofReal
            (∫ x, (exp (∑ j : ι ⊕ ι, (θ * clampReal (N : ℝ) (x j)) • B j)).trace.re ∂P_real) from
          (ofReal_integral_eq_lintegral_ofReal hFN_int (ae_of_all _ hFN_nn)).symm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hind := real_gaussian_truncated_lieb_induction B hB_her (Nat.cast_nonneg N) θ
          Finset.univ 0 Matrix.isHermitian_zero
        simp only [zero_add] at hind
        refine hind.trans ?_
        rw [← Finset.smul_sum]
        have hsum_her : ((θ ^ 2 / 4) • ∑ j : ι ⊕ ι, B j ^ 2).IsHermitian :=
          isHermitian_real_smul
            (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
              Matrix.isHermitian_zero fun j _ ↦ (hB_her j).pow 2) _
        have hloew : (θ ^ 2 / 4) • ∑ j : ι ⊕ ι, B j ^ 2 ≤
            (θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
          rw [Matrix.le_iff] at hB_sq_le ⊢
          have h1 := hB_sq_le.smul (by positivity : 0 ≤ θ ^ 2 / 4)
          simpa only [smul_sub, smul_smul, show θ ^ 2 / 4 * (2 * σsq) = θ ^ 2 / 2 * σsq by ring]
            using h1
        have htr_le := Matrix.re_trace_exp_le_of_le hsum_her hloew
        have htr_id : (exp ((θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ))).trace.re =
            D * Real.exp (θ ^ 2 / 2 * σsq) := by
          rw [← Matrix.cfc_real_exp_eq_exp_complex (isHermitian_real_smul Matrix.isHermitian_one _),
            show (θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
              algebraMap ℝ _ (θ ^ 2 / 2 * σsq) from (Algebra.algebraMap_eq_smul_one _).symm,
            cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
            Fintype.card_sum]
          simp only [Complex.real_smul, Nat.cast_add]
          have hcast : (((Fintype.card m : ℂ) + (Fintype.card n : ℂ)) = ((D : ℝ) : ℂ)) := by
            simp [D]
          rw [mul_comm, hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
        simpa only [RCLike.re_eq_complex_re, htr_id] using htr_le
      calc ∫⁻ x, ENNReal.ofReal ((exp (∑ j : ι ⊕ ι, (θ * x j) • B j)).trace.re) ∂P_real
          = ∫⁻ x, liminf (fun N : ℕ ↦ FN N x) atTop ∂P_real :=
            lintegral_congr fun x ↦ ((hFN_lim x).liminf_eq).symm
        _ ≤ liminf (fun N : ℕ ↦ ∫⁻ x, FN N x ∂P_real) atTop :=
            lintegral_liminf_le hFN_meas
        _ ≤ ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) :=
            liminf_le_of_frequently_le' (Frequently.of_forall hFN_bound)
    have hpull :
        ∫⁻ g : ι → ℂ, ENNReal.ofReal
            ((exp (θ • PaperLib.Matrix.hermitize (complexGaussianMatrixSeries A g))).trace.re)
            ∂μ =
          ∫⁻ x : ι ⊕ ι → ℝ, ENNReal.ofReal
            ((exp (∑ j : ι ⊕ ι, (θ * x j) • B j)).trace.re) ∂P_real := by
      have hm_rhs : Measurable (fun x : ι ⊕ ι → ℝ ↦
          ENNReal.ofReal ((exp (∑ j : ι ⊕ ι, (θ * x j) • B j)).trace.re)) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_re_trace_cgs (m ⊕ n)).comp ((Matrix.continuous_exp_complex (m ⊕ n)).comp
            (continuous_finsetSum _ fun j _ ↦
              ((continuous_const.mul (continuous_apply j)).smul continuous_const)))).measurable
      have hmap_eq : μ.map (complexToRealPi ι) = P_real :=
        map_complexToRealPi_properComplexGaussianMeasure_zero_one ι
      rw [← hmap_eq, lintegral_map hm_rhs (complexToRealPi ι).continuous.measurable]
      exact lintegral_congr fun g ↦ by rw [hdecomp g]
    have hpt_le (g : ι → ℂ) :
        Real.exp (θ * ‖complexGaussianMatrixSeries A g‖) ≤
          (exp (θ • PaperLib.Matrix.hermitize (complexGaussianMatrixSeries A g))).trace.re :=
      exp_mul_opNorm_le_re_trace_exp_hermitize hmn _ θ
    have hlin_le :
        ∫⁻ g : ι → ℂ, ENNReal.ofReal (Real.exp (θ * ‖complexGaussianMatrixSeries A g‖)) ∂μ ≤
          ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) :=
      (lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal (hpt_le g)).trans
        (hpull.trans_le hfatou)
    have hcont_lhs : Continuous (fun g : ι → ℂ ↦
        Real.exp (θ * ‖complexGaussianMatrixSeries A g‖)) := by
      simp only [complexGaussianMatrixSeries_def]
      exact Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.comp (continuous_finsetSum _ fun k _ ↦
          (continuous_apply k).smul continuous_const)))
    have hint_exp : Integrable (fun g : ι → ℂ ↦
        Real.exp (θ * ‖complexGaussianMatrixSeries A g‖)) μ := by
      refine (integrable_toReal_of_lintegral_ne_top hcont_lhs.measurable.ennreal_ofReal.aemeasurable
        (hlin_le.trans_lt ENNReal.ofReal_lt_top).ne).congr (ae_of_all _ fun g ↦ ?_)
      exact ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin_le
    exact ⟨hlin_le, hint_exp⟩
  set θ₀ : ℝ := Real.sqrt (2 * Real.log D / σsq)
  obtain ⟨hmgf₀, hint₀⟩ := hmgf_bound θ₀
  have hint_norm := integrable_opNorm_complexGaussianMatrixSeries A
  have hjensen :
      Real.exp (θ₀ * ∫ g, ‖complexGaussianMatrixSeries A g‖ ∂μ) ≤
        ∫ g, Real.exp (θ₀ * ‖complexGaussianMatrixSeries A g‖) ∂μ := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ trivial) (hint_norm.const_mul θ₀) hint₀
  have hexp_bound :
      Real.exp (θ₀ * ∫ g, ‖complexGaussianMatrixSeries A g‖ ∂μ) ≤
        Real.exp (Real.log D + θ₀ ^ 2 / 2 * σsq) := by
    rw [Real.exp_add, Real.exp_log hD_pos]
    exact hjensen.trans hmgf₀
  have hlin_bound := Real.exp_le_exp.mp hexp_bound
  by_cases hlog0 : Real.log D = 0
  · rw [hlog0, mul_zero, Real.sqrt_zero]
    have hD1 : D = 1 := by
      have := congrArg Real.exp hlog0
      rwa [Real.exp_log hD_pos, Real.exp_zero] at this
    linarith
  · have hlog_pos : 0 < Real.log D := lt_of_le_of_ne hlogD_nonneg (Ne.symm hlog0)
    have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr (by positivity)
    have hθ₀_sq : θ₀ ^ 2 = 2 * Real.log D / σsq :=
      Real.sq_sqrt (by positivity)
    have hrhs_eq : Real.log D + θ₀ ^ 2 / 2 * σsq =
        θ₀ * Real.sqrt (2 * σsq * Real.log D) := by
      rw [hθ₀_sq]
      have h1 : Real.log D + (2 * Real.log D / σsq) / 2 * σsq = 2 * Real.log D := by
        field_simp [hσ_pos.ne']
        ring
      have h2 : θ₀ * Real.sqrt (2 * σsq * Real.log D) = 2 * Real.log D := by
        dsimp only [θ₀]
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : 2 * Real.log D / σsq * (2 * σsq * Real.log D) = (2 * Real.log D) ^ 2 := by
          field_simp [hσ_pos.ne']
        rw [hmul, Real.sqrt_sq (by positivity)]
      rw [h1, h2]
    rw [hrhs_eq] at hlin_bound
    exact le_of_mul_le_mul_left hlin_bound hθ₀_pos

end TroppComplexGaussianSeries

/-! ### 4. Non-Vacuity Witness and Variance-Proxy Sharpness Counterexample -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_smul_one_fin_two (c : ℂ) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖c‖ := by
  have hdiag : c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ : Fin 2 ↦ c) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
  simp

private lemma integral_norm_eval_zero_fin_one_complex :
    ∫ g : Fin 1 → ℂ, ‖g 0‖ ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 =
      Real.sqrt Real.pi / 2 := by
  have hmap := map_norm_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one (0 : Fin 1) (by simp)
  have hsub : (fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖) = fun z ↦ ‖z 0‖ := by
    funext z; simp
  rw [hsub] at hmap
  have hmeas : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖) :=
    continuous_norm.measurable.comp (measurable_pi_apply 0)
  have hint := integral_map (μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1)
    hmeas.aemeasurable (f := id)
    (continuous_id.aestronglyMeasurable
      (μ := (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z : Fin 1 → ℂ ↦ ‖z 0‖)))
  rw [hmap] at hint
  have hchi : ∫ x : ℝ, x ∂chiMeasure 2 (Real.sqrt (((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re / 2)) =
      Real.sqrt Real.pi / 2 := by
    simp only [Matrix.one_apply_eq, Complex.one_re]
    rw [integral_id_chiMeasure (by norm_num) (by positivity)]
    have hG32 : Real.Gamma ((2 + 1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
      have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      rw [show (1 / 2 : ℝ) + 1 = (2 + 1 : ℝ) / 2 by ring, Real.Gamma_one_half_eq] at h
      linarith
    have hG1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
    rw [hG32, hG1, div_one]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      norm_num
    rw [show Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 * (Real.sqrt Real.pi / 2) =
        (Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2) * (Real.sqrt Real.pi / 2) by ring, hsqrt, one_mul]
  simpa only [id_eq] using hint.symm.trans hchi

/-- **Non-vacuity witness on `Fin 2`.** For `ι = Fin 1`, `m = n = Fin 2`, and `A 0 = 1`, the
variance statistic equals `1`, the expected operator norm equals `√π / 2 > 0`, and the exact Tropp
bound `√(2 · 1 · log 4)` strictly holds. -/
theorem exists_complexGaussianMatrixSeries_fin_two_witness :
    ∃ A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ,
      complexMatrixVarianceStat A = 1 ∧
      ∫ g, ‖complexGaussianMatrixSeries A g‖
          ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 = Real.sqrt Real.pi / 2 ∧
      ∫ g, ‖complexGaussianMatrixSeries A g‖
          ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 ≤
        Real.sqrt (2 * complexMatrixVarianceStat A *
          Real.log (Fintype.card (Fin 2) + Fintype.card (Fin 2))) := by
  refine ⟨fun _ ↦ 1, ?_, ?_, integral_opNorm_complexGaussianMatrixSeries_le (by decide) _⟩
  · simp [complexMatrixVarianceStat_def]
  · have hpt (g : Fin 1 → ℂ) :
        ‖complexGaussianMatrixSeries (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) g‖ =
          ‖g 0‖ := by
      simp [complexGaussianMatrixSeries_def]
    simp_rw [hpt]
    exact integral_norm_eval_zero_fin_one_complex

/-- **Sharpness counterexample to omitting the square root on `complexMatrixVarianceStat`.**
For every `C > 0`, scaling `A 0 = (α : ℂ) • 1` on `Fin 2` with sufficiently small `α > 0` makes
`C * complexMatrixVarianceStat A * √(log 4) < 𝔼[‖complexGaussianMatrixSeries A g‖]`. -/
theorem counterexample_complexGaussianMatrixSeries_missing_sqrt (C : ℝ) (hC : 0 < C) :
    ∃ α : ℝ, 0 < α ∧
      let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (α : ℂ) • 1
      C * complexMatrixVarianceStat A * Real.sqrt (Real.log 4) <
        ∫ g, ‖complexGaussianMatrixSeries A g‖
          ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set α : ℝ := Real.sqrt Real.pi / (4 * C * Real.sqrt (Real.log 4))
  have hα : 0 < α := by positivity
  refine ⟨α, hα, ?_⟩
  dsimp only
  have hvar : complexMatrixVarianceStat
      (fun _ : Fin 1 ↦ ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = α ^ 2 := by
    rw [complexMatrixVarianceStat_def]
    have hmul : ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq]
    have hmul' : ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hmul, hmul',
      max_self, l2_opNorm_smul_one_fin_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg α)]
  have hexp : ∫ g, ‖complexGaussianMatrixSeries
        (fun _ : Fin 1 ↦ ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) g‖
        ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 = α * (Real.sqrt Real.pi / 2) := by
    have hpt (g : Fin 1 → ℂ) :
        ‖complexGaussianMatrixSeries
          (fun _ : Fin 1 ↦ ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) g‖ = α * ‖g 0‖ := by
      simp only [complexGaussianMatrixSeries_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, smul_smul, l2_opNorm_smul_one_fin_two, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, mul_comm]
    simp_rw [hpt, integral_const_mul, integral_norm_eval_zero_fin_one_complex]
  rw [hvar, hexp]
  have hcancel : C * α ^ 2 * Real.sqrt (Real.log 4) = (1 / 2) * (α * (Real.sqrt Real.pi / 2)) := by
    have hden : 4 * C * Real.sqrt (Real.log 4) ≠ 0 := by positivity
    dsimp only [α]
    field_simp
    ring
  rw [hcancel]
  nlinarith

end Witnesses

end ProbabilityTheory
