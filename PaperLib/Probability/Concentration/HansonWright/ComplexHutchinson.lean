module

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Complex Hermitian Hutchinson Trace Estimation and Real Gaussian Probes

Entrywise matrix expectation and variance, real Gaussian random vectors and matrices, and
complex Hermitian Hutchinson trace estimation probed by real random vectors:

1. **Entrywise matrix expectation and variance (`Matrix`)**: `Matrix.matrixExpectation`,
   `Matrix.matrixVariance`, linearity, transposition, conjugate transposition, trace commutation
   (`Matrix.trace_matrixExpectation`), and non-negativity.
2. **Real Gaussian random vectors and matrices (`ProbabilityTheory`)**:
   `ProbabilityTheory.IsRealGaussianVector` and `ProbabilityTheory.IsRealGaussianMatrix` via
   `iIndepFun` and `HasLaw _ (gaussianReal 0 1) μ`, moments up to order `4`
   (`integral_entry = 0`, `integral_entry_sq = 1`, `variance_entry = 1`,
   `integral_entry_pow_four = 3`), column/row extraction, block independence of columns
   (`IsRealGaussianMatrix.iIndepFun_cols`), transpose/reindex invariance, and concrete nontrivial
   positive and negative witnesses.
3. **Complex quadratic forms, multi-vector estimator, and fourth-moment variance**:
   `ProbabilityTheory.complexQuadForm`, `ProbabilityTheory.reQuadFormReal` bridging to
   `ProbabilityTheory.quadForm` and `ProbabilityTheory.hutchinsonEst` via
   `reQuadFormReal_eq_quadForm` and `reQuadFormReal_eq_hutchinsonEst`, Hermitian reality
   (`isSymm_map_re`, `im_complexQuadForm_eq_zero`), multi-vector `hutchinsonMatrixEst`,
   unbiasedness, exact fourth-moment variance (no assumption on third moments), Rademacher
   (`m₄ = 1`), zero-diagonal, and Gaussian (`m₄ = 3`) specializations, Frobenius upper bounds,
   multi-vector `1 / |k|` variance scaling, and the `A = 1` sharpness counterexample showing that
   standard Gaussian probes retain the diagonal contribution `2 * ∑ i, (Re A_{ii})^2`.

## Main declarations

* `Matrix.matrixExpectation`, `Matrix.matrixExpectation_def`, `Matrix.matrixExpectation_apply`,
  `Matrix.matrixExpectation_zero`, `Matrix.matrixExpectation_const`,
  `Matrix.matrixExpectation_add`, `Matrix.matrixExpectation_smul`,
  `Matrix.matrixExpectation_transpose`, `Matrix.matrixExpectation_conjTranspose`,
  `Matrix.trace_matrixExpectation`.
* `Matrix.matrixVariance`, `Matrix.matrixVariance_def`, `Matrix.matrixVariance_apply`,
  `Matrix.matrixVariance_nonneg`, `Matrix.matrixVariance_zero`, `Matrix.matrixVariance_const`,
  `Matrix.matrixVariance_smul`, `Matrix.matrixVariance_transpose`.
* `ProbabilityTheory.IsRealGaussianVector`, `ProbabilityTheory.isRealGaussianVector_def`,
  `ProbabilityTheory.isRealGaussianVector_iff`, `ProbabilityTheory.IsRealGaussianMatrix`,
  `ProbabilityTheory.isRealGaussianMatrix_def`, `ProbabilityTheory.isRealGaussianMatrix_iff`,
  `ProbabilityTheory.IsRealGaussianMatrix.col`,
  `ProbabilityTheory.IsRealGaussianMatrix.iIndepFun_cols`,
  `ProbabilityTheory.isRealGaussianVector_id_pi`, `ProbabilityTheory.exists_isRealGaussianVector`,
  `ProbabilityTheory.exists_not_isRealGaussianVector`, `ProbabilityTheory.isRealGaussianMatrix_pi`,
  `ProbabilityTheory.exists_isRealGaussianMatrix`,
  `ProbabilityTheory.exists_not_isRealGaussianMatrix`.
* `ProbabilityTheory.complexQuadForm`, `ProbabilityTheory.complexQuadForm_def`,
  `ProbabilityTheory.reQuadFormReal`, `ProbabilityTheory.reQuadFormReal_def`,
  `ProbabilityTheory.reQuadFormReal_eq_quadForm`,
  `ProbabilityTheory.reQuadFormReal_eq_hutchinsonEst`, `ProbabilityTheory.isSymm_map_re`,
  `ProbabilityTheory.im_complexQuadForm_eq_zero`,
  `ProbabilityTheory.complexQuadForm_eq_ofReal_reQuadFormReal`,
  `ProbabilityTheory.hutchinsonMatrixEst`, `ProbabilityTheory.hutchinsonMatrixEst_def`,
  `ProbabilityTheory.hutchinsonMatrixEst_eq_avg`.
* `ProbabilityTheory.integral_complexQuadForm_eq_trace`,
  `ProbabilityTheory.integral_reQuadFormReal_eq_re_trace`,
  `ProbabilityTheory.integral_complexQuadForm_gaussian_eq_trace`,
  `ProbabilityTheory.integral_hutchinsonMatrixEst_gaussian_eq_trace`.
* `ProbabilityTheory.variance_quadForm_eq_of_fourth_moment`,
  `ProbabilityTheory.variance_quadForm_of_isSymm`,
  `ProbabilityTheory.variance_reQuadFormReal_of_isSymm_re`,
  `ProbabilityTheory.variance_reQuadFormReal_eq_offDiagPart`,
  `ProbabilityTheory.variance_reQuadFormReal_eq`,
  `ProbabilityTheory.variance_reQuadFormReal_of_m4_eq_one`,
  `ProbabilityTheory.variance_reQuadFormReal_rademacher`,
  `ProbabilityTheory.variance_reQuadFormReal_of_re_diag_eq_zero`,
  `ProbabilityTheory.variance_reQuadFormReal_of_m4_eq_three`,
  `ProbabilityTheory.variance_reQuadFormReal_gaussian`,
  `ProbabilityTheory.variance_reQuadFormReal_gaussian_le_two_mul_frobenius_norm_sq`,
  `ProbabilityTheory.variance_reQuadFormReal_one_gaussian`,
  `ProbabilityTheory.variance_reQuadFormReal_one_gaussian_ne_offDiag`,
  `ProbabilityTheory.variance_re_hutchinsonMatrixEst_gaussian`,
  `ProbabilityTheory.variance_re_hutchinsonMatrixEst_gaussian_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Entrywise matrix expectation and variance -/

namespace Matrix

variable {Ω m n E : Type*} [MeasurableSpace Ω]

section Expectation

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entrywise Bochner expectation of a random matrix `B : Ω → Matrix m n E`. -/
noncomputable def matrixExpectation (μ : Measure Ω) (B : Ω → Matrix m n E) : Matrix m n E :=
  Matrix.of fun i j ↦ ∫ ω, B ω i j ∂μ

lemma matrixExpectation_def (μ : Measure Ω) (B : Ω → Matrix m n E) :
    matrixExpectation μ B = Matrix.of fun i j ↦ ∫ ω, B ω i j ∂μ := by rfl

@[simp, grind =]
lemma matrixExpectation_apply (μ : Measure Ω) (B : Ω → Matrix m n E) (i : m) (j : n) :
    matrixExpectation μ B i j = ∫ ω, B ω i j ∂μ := by rfl

@[simp]
lemma matrixExpectation_zero (μ : Measure Ω) :
    matrixExpectation μ (0 : Ω → Matrix m n E) = 0 := by ext i j; simp

@[simp]
lemma matrixExpectation_const [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B₀ : Matrix m n E) : matrixExpectation μ (fun _ ↦ B₀) = B₀ := by ext i j; simp

/-- Entrywise expectation is additive on entrywise integrable random matrices. -/
lemma matrixExpectation_add (μ : Measure Ω) {B₁ B₂ : Ω → Matrix m n E}
    (hB₁ : ∀ i j, Integrable (fun ω ↦ B₁ ω i j) μ)
    (hB₂ : ∀ i j, Integrable (fun ω ↦ B₂ ω i j) μ) :
    matrixExpectation μ (fun ω ↦ B₁ ω + B₂ ω) =
      matrixExpectation μ B₁ + matrixExpectation μ B₂ := by
  ext i j; exact integral_add (hB₁ i j) (hB₂ i j)

/-- Entrywise expectation commutes with real scalar multiplication. -/
lemma matrixExpectation_smul (μ : Measure Ω) (c : ℝ) (B : Ω → Matrix m n E) :
    matrixExpectation μ (fun ω ↦ c • B ω) = c • matrixExpectation μ B := by
  ext i j; exact integral_smul c (fun ω ↦ B ω i j)

@[simp]
lemma matrixExpectation_transpose (μ : Measure Ω) (B : Ω → Matrix m n E) :
    matrixExpectation μ (fun ω ↦ (B ω)ᵀ) = (matrixExpectation μ B)ᵀ := by rfl

/-- The trace of `matrixExpectation μ B` equals `∫ ω, (B ω).trace ∂μ` when each diagonal entry is
integrable. -/
lemma trace_matrixExpectation [Fintype n] (μ : Measure Ω) {B : Ω → Matrix n n E}
    (hB : ∀ i : n, Integrable (fun ω ↦ B ω i i) μ) :
    (matrixExpectation μ B).trace = ∫ ω, (B ω).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixExpectation_apply]
  exact (integral_finsetSum Finset.univ fun i _ ↦ hB i).symm

end Expectation

@[simp]
lemma matrixExpectation_conjTranspose (μ : Measure Ω) (B : Ω → Matrix m n ℂ) :
    matrixExpectation μ (fun ω ↦ (B ω)ᴴ) = (matrixExpectation μ B)ᴴ := by
  ext i j; exact integral_conj

/-- Entrywise variance of a real random matrix `B : Ω → Matrix m n ℝ`. -/
noncomputable def matrixVariance (μ : Measure Ω) (B : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ variance (fun ω ↦ B ω i j) μ

lemma matrixVariance_def (μ : Measure Ω) (B : Ω → Matrix m n ℝ) :
    matrixVariance μ B = Matrix.of fun i j ↦ variance (fun ω ↦ B ω i j) μ := by rfl

@[simp, grind =]
lemma matrixVariance_apply (μ : Measure Ω) (B : Ω → Matrix m n ℝ) (i : m) (j : n) :
    matrixVariance μ B i j = variance (fun ω ↦ B ω i j) μ := by rfl

lemma matrixVariance_nonneg (μ : Measure Ω) (B : Ω → Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ matrixVariance μ B i j := variance_nonneg _ _

@[simp]
lemma matrixVariance_zero (μ : Measure Ω) :
    matrixVariance μ (0 : Ω → Matrix m n ℝ) = 0 := by ext i j; exact variance_zero μ

@[simp]
lemma matrixVariance_const (μ : Measure Ω) [IsProbabilityMeasure μ] (B₀ : Matrix m n ℝ) :
    matrixVariance μ (fun _ ↦ B₀) = 0 := by
  ext i j
  rw [matrixVariance_apply, show (fun _ : Ω ↦ B₀ i j) = fun ω ↦ (0 : Ω → ℝ) ω + B₀ i j by
      funext ω; simp,
    variance_add_const aestronglyMeasurable_zero (B₀ i j), variance_zero]; rfl

/-- Scaling a real random matrix by `c` scales its entrywise variance matrix by `c ^ 2`. -/
lemma matrixVariance_smul (μ : Measure Ω) (c : ℝ) (B : Ω → Matrix m n ℝ) :
    matrixVariance μ (fun ω ↦ c • B ω) = (c ^ 2) • matrixVariance μ B := by
  ext i j; exact variance_const_mul c (fun ω ↦ B ω i j) μ

@[simp]
lemma matrixVariance_transpose (μ : Measure Ω) (B : Ω → Matrix m n ℝ) :
    matrixVariance μ (fun ω ↦ (B ω)ᵀ) = (matrixVariance μ B)ᵀ := by rfl

end Matrix

/-! ### 2. Real Gaussian random vectors and matrices -/

namespace ProbabilityTheory

variable {Ω m n m' n' k : Type*}

section GaussianDefs

variable [MeasurableSpace Ω]

private lemma aemeasurable_of_map_eq_gaussianReal {μ : Measure Ω} {f : Ω → ℝ} {m₀ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (h : Measure.map f μ = gaussianReal m₀ v) : AEMeasurable f μ := by
  by_contra hf
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [Measure.map_zero] at h
    exact IsProbabilityMeasure.ne_zero (gaussianReal m₀ v) h.symm
  · have h_dirac := Measure.map_of_not_aemeasurable_of_ne_zero hf hμ
    rw [h] at h_dirac
    have : NullSingletonClass (gaussianReal m₀ v) := nullSingletonClass_gaussianReal hv
    have h1 : (gaussianReal m₀ v) {Classical.ofNonempty} = 0 := measure_singleton _
    rw [h_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h1
    exact one_ne_zero h1

private lemma iIndepFun_blocks_cols [Finite m] [Finite n] {μ : Measure Ω} {W : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ)
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ W ω i j) μ) :
    iIndepFun (fun j ω i ↦ W ω i j) μ := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ AEMeasurable.of_eval fun i ↦ hmeas i j)]
  let e : (m × n → ℝ) ≃ᵐ (n → m → ℝ) :=
    ⟨{ toFun := fun f j i ↦ f (i, j), invFun := fun g p ↦ g p.2 p.1,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
     measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j),
     measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)⟩
  have hprob (i : m) (j : n) : IsProbabilityMeasure (μ.map (fun ω ↦ W ω i j)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas i j) .univ, Set.preimage_univ, measure_univ]⟩
  have he_map : (Measure.pi fun j : n ↦ Measure.pi fun i : m ↦ μ.map (fun ω ↦ W ω i j)).map
      e.symm = Measure.pi fun p : m × n ↦ μ.map (fun ω ↦ W ω p.1 p.2) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun j : n ↦ Set.univ.pi fun i : m ↦ s (i, j) by
      ext f; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, Prod.forall]
      exact forall_comm, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type_right fun p : m × n ↦ μ.map (fun ω ↦ W ω p.1 p.2) (s p)).symm
  rw [show μ.map (fun ω j i ↦ W ω i j) =
        (μ.map (fun (ω : Ω) (p : m × n) ↦ W ω p.1 p.2)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show μ.map (fun (ω : Ω) (p : m × n) ↦ W ω p.1 p.2) =
        Measure.pi fun p ↦ μ.map (fun ω ↦ W ω p.1 p.2) from
      hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2,
    ← he_map, Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext j
  exact ((hindep.precomp (g := fun i ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1)).map_fun_eq_pi_map fun i ↦ hmeas i j).symm

/-- A random vector `w : Ω → m → ℝ` is a real standard Gaussian vector under `μ` if its
coordinates are mutually independent and each coordinate has law `gaussianReal 0 1`. -/
def IsRealGaussianVector (μ : Measure Ω) (w : Ω → m → ℝ) : Prop :=
  iIndepFun (fun i : m ↦ fun ω ↦ w ω i) μ ∧
    ∀ i : m, HasLaw (fun ω ↦ w ω i) (gaussianReal 0 1) μ

lemma isRealGaussianVector_def (μ : Measure Ω) (w : Ω → m → ℝ) :
    IsRealGaussianVector μ w = (iIndepFun (fun i : m ↦ fun ω ↦ w ω i) μ ∧
      ∀ i : m, HasLaw (fun ω ↦ w ω i) (gaussianReal 0 1) μ) := by rfl

lemma isRealGaussianVector_iff (μ : Measure Ω) (w : Ω → m → ℝ) :
    IsRealGaussianVector μ w ↔
      iIndepFun (fun i : m ↦ fun ω ↦ w ω i) μ ∧
        ∀ i : m, HasLaw (fun ω ↦ w ω i) (gaussianReal 0 1) μ := by rfl

/-- Construct `IsRealGaussianVector` from coordinate independence and pushforward equalities
`μ.map (fun ω ↦ w ω i) = gaussianReal 0 1` (`AEMeasurable` is automatic). -/
lemma IsRealGaussianVector.of_map_eq {μ : Measure Ω} {w : Ω → m → ℝ}
    (hind : iIndepFun (fun i : m ↦ fun ω ↦ w ω i) μ)
    (hmap : ∀ i : m, Measure.map (fun ω ↦ w ω i) μ = gaussianReal 0 1) :
    IsRealGaussianVector μ w :=
  ⟨hind, fun i ↦ ⟨aemeasurable_of_map_eq_gaussianReal one_ne_zero (hmap i), hmap i⟩⟩

/-- A random matrix `W : Ω → Matrix m n ℝ` is a real standard Gaussian matrix under `μ` if all
entries `W_{ij}` are mutually independent and each entry has law `gaussianReal 0 1`. -/
def IsRealGaussianMatrix (μ : Measure Ω) (W : Ω → Matrix m n ℝ) : Prop :=
  iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ ∧
    ∀ (i : m) (j : n), HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 1) μ

lemma isRealGaussianMatrix_def (μ : Measure Ω) (W : Ω → Matrix m n ℝ) :
    IsRealGaussianMatrix μ W = (iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ ∧
      ∀ (i : m) (j : n), HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 1) μ) := by rfl

lemma isRealGaussianMatrix_iff (μ : Measure Ω) (W : Ω → Matrix m n ℝ) :
    IsRealGaussianMatrix μ W ↔
      iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ ∧
        ∀ (i : m) (j : n), HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 1) μ := by rfl

/-- Construct `IsRealGaussianMatrix` from entrywise independence and pushforward equalities. -/
lemma IsRealGaussianMatrix.of_map_eq {μ : Measure Ω} {W : Ω → Matrix m n ℝ}
    (hind : iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ)
    (hmap : ∀ i j, Measure.map (fun ω ↦ W ω i j) μ = gaussianReal 0 1) :
    IsRealGaussianMatrix μ W :=
  ⟨hind, fun i j ↦ ⟨aemeasurable_of_map_eq_gaussianReal one_ne_zero (hmap i j), hmap i j⟩⟩

section VectorAPI

variable {μ : Measure Ω} {w : Ω → m → ℝ}

lemma IsRealGaussianVector.iIndepFun (hw : IsRealGaussianVector μ w) :
    ProbabilityTheory.iIndepFun (fun i : m ↦ fun ω ↦ w ω i) μ := by exact hw.1

lemma IsRealGaussianVector.hasLaw_entry (hw : IsRealGaussianVector μ w) (i : m) :
    HasLaw (fun ω ↦ w ω i) (gaussianReal 0 1) μ := by exact hw.2 i

lemma IsRealGaussianVector.aemeasurable_entry (hw : IsRealGaussianVector μ w) (i : m) :
    AEMeasurable (fun ω ↦ w ω i) μ := (hw.hasLaw_entry i).aemeasurable

lemma IsRealGaussianVector.map_entry_eq_gaussianReal (hw : IsRealGaussianVector μ w) (i : m) :
    Measure.map (fun ω ↦ w ω i) μ = gaussianReal 0 1 := (hw.hasLaw_entry i).map_eq

lemma IsRealGaussianVector.isProbabilityMeasure (hw : IsRealGaussianVector μ w) :
    IsProbabilityMeasure μ := hw.iIndepFun.isProbabilityMeasure

lemma IsRealGaussianVector.measure_entry_mem_eq_integral_gaussianPDFReal
    (hw : IsRealGaussianVector μ w) (i : m) {s : Set ℝ} (hs : MeasurableSet s) :
    μ {ω : Ω | w ω i ∈ s} = ENNReal.ofReal (∫ x in s, gaussianPDFReal 0 1 x) := by
  have h := Measure.map_apply_of_aemeasurable (hw.aemeasurable_entry i) hs
  rw [hw.map_entry_eq_gaussianReal i, gaussianReal_apply_eq_integral 0 one_ne_zero s] at h
  exact h.symm

lemma IsRealGaussianVector.integrable_entry_pow (hw : IsRealGaussianVector μ w) (i : m) (r : ℕ) :
    Integrable (fun ω ↦ w ω i ^ r) μ :=
  (hw.hasLaw_entry i).integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 1 r)

lemma IsRealGaussianVector.integrable_entry (hw : IsRealGaussianVector μ w) (i : m) :
    Integrable (fun ω ↦ w ω i) μ := by
  simpa only [pow_one] using hw.integrable_entry_pow i 1

lemma IsRealGaussianVector.memLp_entry (hw : IsRealGaussianVector μ w) (i : m) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ w ω i) p μ :=
  (hw.hasLaw_entry i).memLp (memLp_id_gaussianReal' p hp)

lemma IsRealGaussianVector.integral_entry (hw : IsRealGaussianVector μ w) (i : m) :
    ∫ ω, w ω i ∂μ = 0 := by rw [(hw.hasLaw_entry i).integral_eq, integral_id_gaussianReal]

lemma IsRealGaussianVector.integral_entry_sq (hw : IsRealGaussianVector μ w) (i : m) :
    ∫ ω, w ω i ^ 2 ∂μ = 1 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ w ω i) ω ∂μ = 1
  rw [(hw.hasLaw_entry i).integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]; simp

lemma IsRealGaussianVector.variance_entry (hw : IsRealGaussianVector μ w) (i : m) :
    variance (fun ω ↦ w ω i) μ = 1 := by
  rw [(hw.hasLaw_entry i).variance_eq, variance_id_gaussianReal]; simp

lemma IsRealGaussianVector.integral_entry_pow_four (hw : IsRealGaussianVector μ w) (i : m) :
    ∫ ω, w ω i ^ 4 ∂μ = 3 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 4) ∘ fun ω ↦ w ω i) ω ∂μ = 3
  rw [(hw.hasLaw_entry i).integral_comp (by fun_prop)]
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

lemma IsRealGaussianVector.integral_mul_of_ne (hw : IsRealGaussianVector μ w) {i j : m}
    (hij : i ≠ j) : ∫ ω, w ω i * w ω j ∂μ = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral (hw.iIndepFun.indepFun hij)
    (hw.aemeasurable_entry i).aestronglyMeasurable (hw.aemeasurable_entry j).aestronglyMeasurable,
    hw.integral_entry i, zero_mul]

lemma IsRealGaussianVector.integral_mul_eq_ite [DecidableEq m] (hw : IsRealGaussianVector μ w)
    (i j : m) : ∫ ω, w ω i * w ω j ∂μ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; simpa [sq] using hw.integral_entry_sq i
  · exact hw.integral_mul_of_ne hij

/-- Invariance of `IsRealGaussianVector` under reindexing coordinates by an equivalence. -/
lemma isRealGaussianVector_comp_equiv_iff (μ : Measure Ω) (w : Ω → m → ℝ) (e : m' ≃ m) :
    IsRealGaussianVector μ (fun ω i ↦ w ω (e i)) ↔ IsRealGaussianVector μ w := by
  simp only [isRealGaussianVector_iff]
  refine and_congr ⟨fun h ↦ h.of_precomp e.surjective, fun h ↦ h.precomp e.injective⟩ ?_
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

end VectorAPI

section MatrixAPI

variable {μ : Measure Ω} {W : Ω → Matrix m n ℝ}

lemma IsRealGaussianMatrix.iIndepFun (hW : IsRealGaussianMatrix μ W) :
    ProbabilityTheory.iIndepFun (fun p : m × n ↦ fun ω ↦ W ω p.1 p.2) μ := by exact hW.1

lemma IsRealGaussianMatrix.hasLaw_entry (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 1) μ := by exact hW.2 i j

lemma IsRealGaussianMatrix.aemeasurable_entry (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    AEMeasurable (fun ω ↦ W ω i j) μ := (hW.hasLaw_entry i j).aemeasurable

lemma IsRealGaussianMatrix.map_entry_eq_gaussianReal (hW : IsRealGaussianMatrix μ W)
    (i : m) (j : n) : Measure.map (fun ω ↦ W ω i j) μ = gaussianReal 0 1 :=
  (hW.hasLaw_entry i j).map_eq

lemma IsRealGaussianMatrix.isProbabilityMeasure (hW : IsRealGaussianMatrix μ W) :
    IsProbabilityMeasure μ := hW.iIndepFun.isProbabilityMeasure

/-- Each column of a real Gaussian random matrix is a real Gaussian random vector. -/
lemma IsRealGaussianMatrix.col (hW : IsRealGaussianMatrix μ W) (j : n) :
    IsRealGaussianVector μ (fun ω i ↦ W ω i j) :=
  ⟨hW.iIndepFun.precomp (g := fun i : m ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1,
    fun i ↦ hW.hasLaw_entry i j⟩

lemma IsRealGaussianMatrix.measure_entry_mem_eq_integral_gaussianPDFReal
    (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) {s : Set ℝ} (hs : MeasurableSet s) :
    μ {ω : Ω | W ω i j ∈ s} = ENNReal.ofReal (∫ x in s, gaussianPDFReal 0 1 x) :=
  (hW.col j).measure_entry_mem_eq_integral_gaussianPDFReal i hs

/-- Each row of a real Gaussian random matrix is a real Gaussian random vector. -/
lemma IsRealGaussianMatrix.row (hW : IsRealGaussianMatrix μ W) (i : m) :
    IsRealGaussianVector μ (fun ω j ↦ W ω i j) :=
  ⟨hW.iIndepFun.precomp (g := fun j : n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2,
    fun j ↦ hW.hasLaw_entry i j⟩

/-- The columns of a finite real Gaussian random matrix are mutually independent random vectors. -/
theorem IsRealGaussianMatrix.iIndepFun_cols [Finite m] [Finite n]
    (hW : IsRealGaussianMatrix μ W) : ProbabilityTheory.iIndepFun (fun j ω i ↦ W ω i j) μ :=
  iIndepFun_blocks_cols hW.iIndepFun fun i j ↦ hW.aemeasurable_entry i j

/-- The transpose of a real Gaussian random matrix is a real Gaussian random matrix. -/
lemma IsRealGaussianMatrix.transpose (hW : IsRealGaussianMatrix μ W) :
    IsRealGaussianMatrix μ (fun ω ↦ (W ω)ᵀ) :=
  ⟨hW.iIndepFun.precomp (Equiv.prodComm n m).injective, fun j i ↦ hW.hasLaw_entry i j⟩

lemma IsRealGaussianMatrix.integrable_entry_pow (hW : IsRealGaussianMatrix μ W) (i : m) (j : n)
    (r : ℕ) : Integrable (fun ω ↦ W ω i j ^ r) μ := (hW.col j).integrable_entry_pow i r

lemma IsRealGaussianMatrix.integrable_entry (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    Integrable (fun ω ↦ W ω i j) μ := (hW.col j).integrable_entry i

lemma IsRealGaussianMatrix.integral_entry (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    ∫ ω, W ω i j ∂μ = 0 := (hW.col j).integral_entry i

lemma IsRealGaussianMatrix.integral_entry_sq (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    ∫ ω, W ω i j ^ 2 ∂μ = 1 := (hW.col j).integral_entry_sq i

lemma IsRealGaussianMatrix.variance_entry (hW : IsRealGaussianMatrix μ W) (i : m) (j : n) :
    variance (fun ω ↦ W ω i j) μ = 1 := (hW.col j).variance_entry i

lemma IsRealGaussianMatrix.integral_entry_pow_four (hW : IsRealGaussianMatrix μ W) (i : m)
    (j : n) : ∫ ω, W ω i j ^ 4 ∂μ = 3 := (hW.col j).integral_entry_pow_four i

lemma IsRealGaussianMatrix.integral_mul_of_ne (hW : IsRealGaussianMatrix μ W) {i₁ i₂ : m}
    {j₁ j₂ : n} (hne : (i₁, j₁) ≠ (i₂, j₂)) : ∫ ω, W ω i₁ j₁ * W ω i₂ j₂ ∂μ = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral (hW.iIndepFun.indepFun hne)
    (hW.aemeasurable_entry i₁ j₁).aestronglyMeasurable
    (hW.aemeasurable_entry i₂ j₂).aestronglyMeasurable, hW.integral_entry i₁ j₁, zero_mul]

lemma IsRealGaussianMatrix.integral_mul_eq_ite [DecidableEq m] [DecidableEq n]
    (hW : IsRealGaussianMatrix μ W) (i₁ i₂ : m) (j₁ j₂ : n) :
    ∫ ω, W ω i₁ j₁ * W ω i₂ j₂ ∂μ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simpa [sq] using hW.integral_entry_sq i₁ j₁
  · exact hW.integral_mul_of_ne fun heq ↦ h (Prod.mk.inj heq)

lemma IsRealGaussianMatrix.matrixExpectation_eq_zero (hW : IsRealGaussianMatrix μ W) :
    Matrix.matrixExpectation μ W = 0 := by ext i j; exact hW.integral_entry i j

lemma IsRealGaussianMatrix.matrixExpectation_ofReal_eq_zero (hW : IsRealGaussianMatrix μ W) :
    Matrix.matrixExpectation μ (fun ω ↦ (W ω).map Complex.ofReal) = 0 := by
  ext i j; simp only [Matrix.matrixExpectation_apply, Matrix.map_apply, Matrix.zero_apply]
  rw [integral_complex_ofReal, hW.integral_entry i j, Complex.ofReal_zero]

lemma IsRealGaussianMatrix.matrixVariance_eq_one (hW : IsRealGaussianMatrix μ W) :
    Matrix.matrixVariance μ W = Matrix.of (fun _ _ ↦ 1) := by ext i j; exact hW.variance_entry i j

/-- An `m × Unit` matrix is real Gaussian iff its single column is a real Gaussian vector. -/
lemma isRealGaussianMatrix_unit_iff (μ : Measure Ω) (W : Ω → Matrix m Unit ℝ) :
    IsRealGaussianMatrix μ W ↔ IsRealGaussianVector μ (fun ω i ↦ W ω i ()) := by
  simp only [isRealGaussianMatrix_iff, isRealGaussianVector_iff]
  refine and_congr ?_ ⟨fun h i ↦ h i (), fun h i _ ↦ h i⟩
  exact ⟨fun h ↦ h.precomp (Equiv.prodPUnit m).symm.injective,
    fun h ↦ h.of_precomp (Equiv.prodPUnit m).symm.surjective⟩

lemma isRealGaussianMatrix_replicateCol_unit_iff (μ : Measure Ω) (w : Ω → m → ℝ) :
    IsRealGaussianMatrix μ (fun ω ↦ Matrix.replicateCol Unit (w ω)) ↔
      IsRealGaussianVector μ w :=
  isRealGaussianMatrix_unit_iff μ (fun ω ↦ Matrix.replicateCol Unit (w ω))

/-- Invariance of `IsRealGaussianMatrix` under reindexing rows and columns by equivalences. -/
lemma isRealGaussianMatrix_reindex_iff (μ : Measure Ω) (W : Ω → Matrix m n ℝ)
    (e₁ : m ≃ m') (e₂ : n ≃ n') :
    IsRealGaussianMatrix μ (fun ω ↦ Matrix.reindex e₁ e₂ (W ω)) ↔
      IsRealGaussianMatrix μ W := by
  simp only [isRealGaussianMatrix_iff, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine and_congr
    ⟨fun h ↦ h.of_precomp (e₁.symm.prodCongr e₂.symm).surjective,
      fun h ↦ h.precomp (e₁.symm.prodCongr e₂.symm).injective⟩ ?_
  exact ⟨fun h i j ↦ by simpa using h (e₁ i) (e₂ j), fun h i j ↦ h (e₁.symm i) (e₂.symm j)⟩

end MatrixAPI

end GaussianDefs

section Witnesses

/-- Canonical product-measure construction of a real Gaussian random vector on `m → ℝ`. -/
theorem isRealGaussianVector_id_pi [Fintype m] :
    IsRealGaussianVector (Measure.pi fun _ : m ↦ gaussianReal 0 1) (fun ω i ↦ ω i) := by
  refine ⟨?_, fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : m ↦ gaussianReal 0 1) i).map_eq⟩⟩
  simpa using iIndepFun_pi (μ := fun _ : m ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)

/-- Non-vacuity witness for `IsRealGaussianVector` on a nontrivial probability space (`Fin 2`). -/
theorem exists_isRealGaussianVector :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (w : Ω → Fin 2 → ℝ), IsRealGaussianVector μ w :=
  ⟨Fin 2 → ℝ, inferInstance, inferInstance, Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1,
    inferInstance, fun ω i ↦ ω i, isRealGaussianVector_id_pi⟩

/-- Non-tautology witness: the zero vector on a nontrivial probability space is not Gaussian. -/
theorem exists_not_isRealGaussianVector :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (w : Ω → Fin 2 → ℝ), ¬ IsRealGaussianVector μ w := by
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1,
    inferInstance, 0, fun hw ↦ ?_⟩
  exact one_ne_zero ((hw.variance_entry 0).symm.trans (variance_zero _))

/-- Canonical product-measure construction of a real Gaussian random matrix on `m × n → ℝ`. -/
theorem isRealGaussianMatrix_pi [Fintype m] [Fintype n] :
    IsRealGaussianMatrix (Measure.pi fun _ : m × n ↦ gaussianReal 0 1)
      (fun ω ↦ Matrix.of fun i j ↦ ω (i, j)) := by
  refine ⟨?_, fun i j ↦ ⟨(measurable_pi_apply (i, j)).aemeasurable,
    (measurePreserving_eval (fun _ : m × n ↦ gaussianReal 0 1) (i, j)).map_eq⟩⟩
  simpa using iIndepFun_pi (μ := fun _ : m × n ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)

/-- Non-vacuity witness for `IsRealGaussianMatrix` on a nontrivial probability space. -/
theorem exists_isRealGaussianMatrix :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (W : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      IsRealGaussianMatrix μ W :=
  ⟨Fin 2 × Fin 2 → ℝ, inferInstance, inferInstance,
    Measure.pi fun _ : Fin 2 × Fin 2 ↦ gaussianReal 0 1, inferInstance,
    fun ω ↦ Matrix.of fun i j ↦ ω (i, j), isRealGaussianMatrix_pi⟩

/-- Non-tautology witness: the zero matrix on a nontrivial probability space is not Gaussian. -/
theorem exists_not_isRealGaussianMatrix :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (W : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsRealGaussianMatrix μ W := by
  refine ⟨Fin 2 × Fin 2 → ℝ, inferInstance, inferInstance,
    Measure.pi fun _ : Fin 2 × Fin 2 ↦ gaussianReal 0 1, inferInstance, 0, fun hW ↦ ?_⟩
  exact one_ne_zero ((hW.variance_entry 0 0).symm.trans (variance_zero _))

end Witnesses

/-! ### 3. Complex quadratic forms, multi-vector estimator, and unbiasedness -/

section ComplexForms

/-- Complex quadratic form `wᵀ A w = ∑ i, ∑ j, (w i : ℂ) * A i j * (w j : ℂ)` of a complex square
matrix `A` evaluated on a real probing vector `w : n → ℝ`. -/
def complexQuadForm [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) : ℂ :=
  ∑ i : n, ∑ j : n, (w i : ℂ) * A i j * (w j : ℂ)

lemma complexQuadForm_def [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    complexQuadForm A w = ∑ i : n, ∑ j : n, (w i : ℂ) * A i j * (w j : ℂ) := by rfl

@[simp, grind =]
lemma complexQuadForm_zero_matrix [Fintype n] (w : n → ℝ) :
    complexQuadForm (0 : Matrix n n ℂ) w = 0 := by simp [complexQuadForm_def]

@[simp, grind =]
lemma complexQuadForm_zero_vec [Fintype n] (A : Matrix n n ℂ) :
    complexQuadForm A (0 : n → ℝ) = 0 := by simp [complexQuadForm_def]

lemma complexQuadForm_add_matrix [Fintype n] (A B : Matrix n n ℂ) (w : n → ℝ) :
    complexQuadForm (A + B) w = complexQuadForm A w + complexQuadForm B w := by
  simp only [complexQuadForm_def, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma complexQuadForm_smul_matrix [Fintype n] (c : ℂ) (A : Matrix n n ℂ) (w : n → ℝ) :
    complexQuadForm (c • A) w = c * complexQuadForm A w := by
  simp only [complexQuadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexQuadForm_eq_dotProduct [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    complexQuadForm A w = (fun i ↦ (w i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (w i : ℂ)) := by
  simp only [complexQuadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexQuadForm_eq_conjTranspose_mul_mul [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    complexQuadForm A w =
      ((Matrix.replicateCol Unit fun i ↦ (w i : ℂ))ᴴ * A *
        Matrix.replicateCol Unit fun i ↦ (w i : ℂ)) () () := by
  rw [complexQuadForm_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.replicateCol_apply,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma star_complexQuadForm_eq [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    star (complexQuadForm A w) = complexQuadForm Aᴴ w := by
  simp only [complexQuadForm_def, map_sum, Complex.star_def, map_mul, Complex.conj_ofReal,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexQuadForm_one [Fintype n] [DecidableEq n] (w : n → ℝ) :
    complexQuadForm (1 : Matrix n n ℂ) w = ∑ i : n, (w i : ℂ) ^ 2 := by
  simp [complexQuadForm_def, Matrix.one_apply, sq]

/-- The real part of `complexQuadForm A w`. -/
def reQuadFormReal [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) : ℝ :=
  (complexQuadForm A w).re

lemma reQuadFormReal_def [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    reQuadFormReal A w = (complexQuadForm A w).re := by rfl

@[simp, grind =]
lemma reQuadFormReal_zero_matrix [Fintype n] (w : n → ℝ) :
    reQuadFormReal (0 : Matrix n n ℂ) w = 0 := by simp [reQuadFormReal_def]

@[simp, grind =]
lemma reQuadFormReal_zero_vec [Fintype n] (A : Matrix n n ℂ) :
    reQuadFormReal A (0 : n → ℝ) = 0 := by simp [reQuadFormReal_def]

lemma reQuadFormReal_eq_sum [Fintype n] (A : Matrix n n ℂ) (w : n → ℝ) :
    reQuadFormReal A w = ∑ i : n, ∑ j : n, (A i j).re * w i * w j := by
  simp only [reQuadFormReal_def, complexQuadForm_def, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Direct bridge to `ProbabilityTheory.quadForm`: `reQuadFormReal A` on a real probing vector
equals `quadForm (A.map Complex.re)`. -/
theorem reQuadFormReal_eq_quadForm [Fintype n] (A : Matrix n n ℂ) (X : n → Ω → ℝ) (ω : Ω) :
    reQuadFormReal A (fun i ↦ X i ω) = quadForm (A.map Complex.re) X ω := by
  rw [reQuadFormReal_eq_sum, quadForm_def]; simp only [Matrix.map_apply]

/-- Direct bridge to `ProbabilityTheory.hutchinsonEst`. -/
theorem reQuadFormReal_eq_hutchinsonEst [Fintype n] (A : Matrix n n ℂ) (X : n → Ω → ℝ) (ω : Ω) :
    reQuadFormReal A (fun i ↦ X i ω) = hutchinsonEst (A.map Complex.re) X ω := by
  rw [hutchinsonEst_def, reQuadFormReal_eq_quadForm]

lemma reQuadFormReal_one [Fintype n] [DecidableEq n] (w : n → ℝ) :
    reQuadFormReal (1 : Matrix n n ℂ) w = ∑ i : n, w i ^ 2 := by
  rw [reQuadFormReal_def, complexQuadForm_one]; simp [Complex.re_sum, sq]

/-- The real-part matrix of a complex Hermitian matrix is real symmetric. -/
theorem isSymm_map_re {A : Matrix n n ℂ} (hA : A.IsHermitian) : (A.map Complex.re).IsSymm := by
  ext i j
  have h := congr_fun (congr_fun hA.eq j) i
  simpa [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
    Complex.star_def] using (congr_arg Complex.re h).symm

/-- For a complex Hermitian matrix `A`, `complexQuadForm A w` has vanishing imaginary part. -/
theorem im_complexQuadForm_eq_zero [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (w : n → ℝ) : (complexQuadForm A w).im = 0 := by
  have hconj : star (complexQuadForm A w) = complexQuadForm A w := by
    rw [star_complexQuadForm_eq, hA.eq]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

/-- For a Hermitian matrix `A`, `complexQuadForm A w` equals its real part coerced to `ℂ`. -/
theorem complexQuadForm_eq_ofReal_reQuadFormReal [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (w : n → ℝ) : complexQuadForm A w = (reQuadFormReal A w : ℂ) :=
  Complex.ext rfl (by simp [im_complexQuadForm_eq_zero hA w])

/-- Multi-vector Hutchinson trace estimator
`(|k|⁻¹) * Tr((W.map ofReal)ᴴ * A * (W.map ofReal))`. -/
noncomputable def hutchinsonMatrixEst [Fintype n] [Fintype k] (A : Matrix n n ℂ)
    (W : Matrix n k ℝ) : ℂ :=
  ((Fintype.card k : ℂ)⁻¹) *
    ((W.map Complex.ofReal)ᴴ * A * (W.map Complex.ofReal)).trace

lemma hutchinsonMatrixEst_def [Fintype n] [Fintype k] (A : Matrix n n ℂ) (W : Matrix n k ℝ) :
    hutchinsonMatrixEst A W =
      ((Fintype.card k : ℂ)⁻¹) *
        ((W.map Complex.ofReal)ᴴ * A * (W.map Complex.ofReal)).trace := by rfl

@[simp, grind =]
lemma hutchinsonMatrixEst_zero_matrix [Fintype n] [Fintype k] (W : Matrix n k ℝ) :
    hutchinsonMatrixEst (0 : Matrix n n ℂ) W = 0 := by simp [hutchinsonMatrixEst_def]

@[simp, grind =]
lemma hutchinsonMatrixEst_zero_probes [Fintype n] [Fintype k] (A : Matrix n n ℂ) :
    hutchinsonMatrixEst A (0 : Matrix n k ℝ) = 0 := by
  have h0 : (0 : Matrix n k ℝ).map Complex.ofReal = 0 := by ext i j; simp
  simp [hutchinsonMatrixEst_def, h0]

/-- The multi-vector matrix estimator equals the average of single-vector quadratic forms over the
columns of `W`. -/
theorem hutchinsonMatrixEst_eq_avg [Fintype n] [Fintype k] (A : Matrix n n ℂ)
    (W : Matrix n k ℝ) :
    hutchinsonMatrixEst A W =
      (Fintype.card k : ℂ)⁻¹ * ∑ j : k, complexQuadForm A (fun i ↦ W i j) := by
  rw [hutchinsonMatrixEst_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, complexQuadForm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma re_hutchinsonMatrixEst_eq_avg [Fintype n] [Fintype k] (A : Matrix n n ℂ)
    (W : Matrix n k ℝ) :
    (hutchinsonMatrixEst A W).re =
      (Fintype.card k : ℝ)⁻¹ * ∑ j : k, reQuadFormReal A (fun i ↦ W i j) := by
  have hc : ((Fintype.card k : ℂ)⁻¹) = (((Fintype.card k : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hutchinsonMatrixEst_eq_avg, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]; rfl

lemma im_hutchinsonMatrixEst_eq_zero [Fintype n] [Fintype k] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (W : Matrix n k ℝ) : (hutchinsonMatrixEst A W).im = 0 := by
  have hc : ((Fintype.card k : ℂ)⁻¹) = (((Fintype.card k : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hutchinsonMatrixEst_eq_avg, hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum]
  simp [im_complexQuadForm_eq_zero hA]

/-- Direct bridge to `ProbabilityTheory.hutchinsonSampleEst` for `k = Fin m`. -/
lemma re_hutchinsonMatrixEst_eq_hutchinsonSampleEst [Fintype n] (A : Matrix n n ℂ) (m : ℕ)
    (W : Ω → Matrix n (Fin m) ℝ) (ω : Ω) :
    (hutchinsonMatrixEst A (W ω)).re =
      hutchinsonSampleEst (A.map Complex.re) m (fun q i ω' ↦ W ω' i q) ω := by
  rw [re_hutchinsonMatrixEst_eq_avg, hutchinsonSampleEst_def, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦
    reQuadFormReal_eq_hutchinsonEst A (fun i ω' ↦ W ω' i q) ω

end ComplexForms

section Expectation

variable [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_complex_entry_mul (c : ℂ) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hint : ∀ i, Integrable (fun ω ↦ w ω i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ w ω i ^ 2) μ) (i j : n) :
    Integrable (fun ω ↦ (w ω i : ℂ) * c * (w ω j : ℂ)) μ := by
  classical
  have hreal : Integrable (fun ω ↦ w ω i * w ω j) μ := by
    by_cases hij : i = j
    · subst hij; simpa [sq] using hsq i
    · exact IndepFun.integrable_mul (hindep.indepFun hij) (hint i) (hint j)
  simpa [mul_assoc, mul_left_comm, mul_comm, Complex.ofReal_mul] using hreal.ofReal.const_mul c

/-- Integrability of `ω ↦ complexQuadForm A (w ω)` for independent `L²` real probes. -/
lemma integrable_complexQuadForm [Fintype n] (A : Matrix n n ℂ) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hint : ∀ i, Integrable (fun ω ↦ w ω i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ w ω i ^ 2) μ) :
    Integrable (fun ω ↦ complexQuadForm A (w ω)) μ := by
  simp_rw [complexQuadForm_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_complex_entry_mul (A i j) hindep hint hsq i j

/-- **Unbiasedness of `complexQuadForm`**: for any complex matrix `A` and mutually independent
centered unit-variance real probes `w`, `∫ ω, complexQuadForm A (w ω) ∂μ = A.trace`. -/
theorem integral_complexQuadForm_eq_trace [Fintype n] (A : Matrix n n ℂ) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hint : ∀ i, Integrable (fun ω ↦ w ω i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ w ω i ^ 2) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) :
    ∫ ω, complexQuadForm A (w ω) ∂μ = A.trace := by
  classical
  have hterm (i j : n) : Integrable (fun ω ↦ (w ω i : ℂ) * A i j * (w ω j : ℂ)) μ :=
    integrable_complex_entry_mul (A i j) hindep hint hsq i j
  simp_rw [complexQuadForm_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j,
    Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [show (fun ω ↦ (w ω i : ℂ) * A i j * (w ω j : ℂ)) =
          fun ω ↦ A i j * ((w ω i * w ω j : ℝ) : ℂ) by funext ω; push_cast; ring,
        integral_const_mul, integral_complex_ofReal,
        IndepFun.integral_fun_mul_eq_mul_integral (hindep.indepFun hij.symm)
          (hint i).aestronglyMeasurable (hint j).aestronglyMeasurable,
        hmean i, zero_mul, Complex.ofReal_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    show (fun ω ↦ (w ω i : ℂ) * A i i * (w ω i : ℂ)) =
        fun ω ↦ A i i * ((w ω i ^ 2 : ℝ) : ℂ) by funext ω; push_cast; ring,
    integral_const_mul, integral_complex_ofReal, hvar i, Complex.ofReal_one, mul_one]

/-- Unbiasedness of `reQuadFormReal`: `∫ ω, reQuadFormReal A (w ω) ∂μ = A.trace.re`. -/
theorem integral_reQuadFormReal_eq_re_trace [Fintype n] (A : Matrix n n ℂ) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hint : ∀ i, Integrable (fun ω ↦ w ω i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ w ω i ^ 2) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) :
    ∫ ω, reQuadFormReal A (w ω) ∂μ = A.trace.re := by
  have h := integral_hutchinsonEst_eq_trace (A.map Complex.re) hindep hint hsq hmean hvar
  simpa only [reQuadFormReal_eq_hutchinsonEst A (fun i ω ↦ w ω i),
    Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.re_sum] using h

/-- Unbiasedness of `complexQuadForm` under a real Gaussian probe vector. -/
theorem integral_complexQuadForm_gaussian_eq_trace [Fintype n] (A : Matrix n n ℂ) {w : Ω → n → ℝ}
    (hw : IsRealGaussianVector μ w) : ∫ ω, complexQuadForm A (w ω) ∂μ = A.trace :=
  integral_complexQuadForm_eq_trace A hw.iIndepFun hw.integrable_entry
    (fun i ↦ hw.integrable_entry_pow i 2) hw.integral_entry hw.integral_entry_sq

/-- Unbiasedness of `reQuadFormReal` under a real Gaussian probe vector. -/
theorem integral_reQuadFormReal_gaussian_eq_re_trace [Fintype n] (A : Matrix n n ℂ)
    {w : Ω → n → ℝ} (hw : IsRealGaussianVector μ w) :
    ∫ ω, reQuadFormReal A (w ω) ∂μ = A.trace.re :=
  integral_reQuadFormReal_eq_re_trace A hw.iIndepFun hw.integrable_entry
    (fun i ↦ hw.integrable_entry_pow i 2) hw.integral_entry hw.integral_entry_sq

/-- Unbiasedness of `hutchinsonMatrixEst` under a real Gaussian probe matrix (`k` nonempty). -/
theorem integral_hutchinsonMatrixEst_gaussian_eq_trace [Fintype n] [Fintype k] [Nonempty k]
    (A : Matrix n n ℂ) {W : Ω → Matrix n k ℝ} (hW : IsRealGaussianMatrix μ W) :
    ∫ ω, hutchinsonMatrixEst A (W ω) ∂μ = A.trace := by
  simp_rw [hutchinsonMatrixEst_eq_avg]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    integrable_complexQuadForm A (hW.col j).iIndepFun (hW.col j).integrable_entry
      (fun i ↦ (hW.col j).integrable_entry_pow i 2)]
  simp_rw [fun j ↦ integral_complexQuadForm_gaussian_eq_trace A (hW.col j), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Real-part unbiasedness of `hutchinsonMatrixEst` under a real Gaussian probe matrix. -/
theorem integral_re_hutchinsonMatrixEst_gaussian_eq_re_trace [Fintype n] [Fintype k] [Nonempty k]
    (A : Matrix n n ℂ) {W : Ω → Matrix n k ℝ} (hW : IsRealGaussianMatrix μ W) :
    ∫ ω, (hutchinsonMatrixEst A (W ω)).re ∂μ = A.trace.re := by
  have hint : Integrable (fun ω ↦ hutchinsonMatrixEst A (W ω)) μ := by
    simp_rw [hutchinsonMatrixEst_eq_avg]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_complexQuadForm A (hW.col j).iIndepFun (hW.col j).integrable_entry
        (fun i ↦ (hW.col j).integrable_entry_pow i 2)).const_mul _
  simpa using (integral_re hint).trans
    (congr_arg Complex.re (integral_hutchinsonMatrixEst_gaussian_eq_trace A hW))

end Expectation

/-! ### 4. General exact fourth-moment variance and specializations -/

section Variance

variable [MeasurableSpace Ω] {μ : Measure Ω}

private lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  have h1 := sq_nonneg (x ^ 2 - 1 / 2)
  have h2 := sq_nonneg (|x| - 1 / 2)
  have h3 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

private lemma mul_sq_le_pow_four (a b : ℝ) : (a * b) ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma abs_mul_four_le_pow_four (a b c d : ℝ) :
    |(a * b) * (c * d)| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h1 := sq_nonneg (|a * b| - |c * d|)
  have h2 : |a * b| ^ 2 = (a * b) ^ 2 := sq_abs _
  have h3 : |c * d| ^ 2 = (c * d) ^ 2 := sq_abs _
  have h4 : |(a * b) * (c * d)| = |a * b| * |c * d| := abs_mul _ _
  nlinarith [mul_sq_le_pow_four a b, mul_sq_le_pow_four c d]

private lemma integrable_of_pow_four [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hm : AEMeasurable f μ) (h4 : Integrable (fun ω ↦ f ω ^ 4) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).add h4).mono' hm.aestronglyMeasurable
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_le_one_add_pow_four (f ω))

private lemma integrable_sq_of_pow_four [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hm : AEMeasurable f μ) (h4 : Integrable (fun ω ↦ f ω ^ 4) μ) :
    Integrable (fun ω ↦ f ω ^ 2) μ :=
  ((integrable_const (1 : ℝ)).add h4).mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_one_add_pow_four (f ω))

private lemma memLp_two_mul_of_pow_four {f g : Ω → ℝ} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hf4 : Integrable (fun ω ↦ f ω ^ 4) μ)
    (hg4 : Integrable (fun ω ↦ g ω ^ 4) μ) : MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  have hfg : AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hfg]
  exact ((hf4.add hg4).div_const 2).mono' ((hf.mul hg).pow_const 2).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_sq_le_pow_four (f ω) (g ω))

private lemma integrable_four_mul_of_pow_four {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h1 : AEMeasurable f₁ μ) (h2 : AEMeasurable f₂ μ)
    (h3 : AEMeasurable f₃ μ) (h4 : AEMeasurable f₄ μ)
    (i1 : Integrable (fun ω ↦ f₁ ω ^ 4) μ) (i2 : Integrable (fun ω ↦ f₂ ω ^ 4) μ)
    (i3 : Integrable (fun ω ↦ f₃ ω ^ 4) μ) (i4 : Integrable (fun ω ↦ f₄ ω ^ 4) μ) :
    Integrable (fun ω ↦ (f₁ ω * f₂ ω) * (f₃ ω * f₄ ω)) μ :=
  ((((i1.add i2).add i3).add i4).div_const 4).mono'
    (((h1.mul h2).mul (h3.mul h4)).aestronglyMeasurable)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_mul_four_le_pow_four ..)

private lemma integral_four_factor_offDiag [DecidableEq n] {X : n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1)
    {i j i' j' : n} (hij : i ≠ j) :
    ∫ ω, (X i ω * X j ω) * (X i' ω * X j' ω) ∂μ =
      if (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') then 1 else 0 := by
  have hsm (r : n) := (hmeas r).aestronglyMeasurable
  split_ifs with hmatch
  · have hrew : (fun ω ↦ (X i ω * X j ω) * (X i' ω * X j' ω)) =
        fun ω ↦ X i ω ^ 2 * X j ω ^ 2 := by
      funext ω; rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hind_sq : IndepFun (fun ω ↦ X i ω ^ 2) (fun ω ↦ X j ω ^ 2) μ :=
      (hindep.indepFun hij).comp (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun x : ℝ ↦ x ^ 2)
        (by fun_prop) (by fun_prop)
    rw [hrew, IndepFun.integral_fun_mul_eq_mul_integral hind_sq
      ((hmeas i).pow_const 2).aestronglyMeasurable ((hmeas j).pow_const 2).aestronglyMeasurable,
      hvar i, hvar j, mul_one]
  · have hkill (a b c d : n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
        ∫ ω, X a ω * (X b ω * (X c ω * X d ω)) ∂μ = 0 := by
      let S : Finset n := {a}; let T : Finset n := {b, c, d}
      have hind : IndepFun (X a) (fun ω ↦ X b ω * (X c ω * X d ω)) μ :=
        (hindep.indepFun_finset₀ S T (by simp [S, T, hab, hac, had]) hmeas).comp
          (measurable_pi_apply (⟨a, by simp [S]⟩ : S))
          ((measurable_pi_apply (⟨b, by simp [T]⟩ : T)).mul
            ((measurable_pi_apply (⟨c, by simp [T]⟩ : T)).mul
              (measurable_pi_apply (⟨d, by simp [T]⟩ : T))))
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind (hsm a)
        ((hsm b).mul ((hsm c).mul (hsm d))), hmean a, zero_mul]
    push Not at hmatch
    by_cases hii' : i = i'
    · rw [show (fun ω ↦ (X i ω * X j ω) * (X i' ω * X j' ω)) =
          fun ω ↦ X j ω * (X i ω * (X i' ω * X j' ω)) by funext ω; ring]
      exact hkill j i i' j' hij.symm (hii' ▸ hij.symm) (hmatch.1 hii')
    · by_cases hij' : i = j'
      · rw [show (fun ω ↦ (X i ω * X j ω) * (X i' ω * X j' ω)) =
            fun ω ↦ X j ω * (X i ω * (X i' ω * X j' ω)) by funext ω; ring]
        exact hkill j i i' j' hij.symm (hmatch.2 hij') (hij' ▸ hij.symm)
      · rw [show (fun ω ↦ (X i ω * X j ω) * (X i' ω * X j' ω)) =
            fun ω ↦ X i ω * (X j ω * (X i' ω * X j' ω)) by funext ω; ring]
        exact hkill i j i' j' hij hii' hij'

private lemma integral_diag_mul_offDiag_zero {X : n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {r i j : n} (hij : i ≠ j) :
    ∫ ω, (X r ω ^ 2 - 1) * (X i ω * X j ω) ∂μ = 0 := by
  classical
  have hsm (a : n) := (hmeas a).aestronglyMeasurable
  by_cases hri : r = i
  · subst hri
    have hind : IndepFun (fun ω ↦ (X r ω ^ 2 - 1) * X r ω) (X j) μ :=
      (hindep.indepFun hij).comp (φ := fun x : ℝ ↦ (x ^ 2 - 1) * x) (ψ := id)
        (by fun_prop) measurable_id
    rw [show (fun ω ↦ (X r ω ^ 2 - 1) * (X r ω * X j ω)) =
        fun ω ↦ ((X r ω ^ 2 - 1) * X r ω) * X j ω by funext ω; ring,
      IndepFun.integral_fun_mul_eq_mul_integral hind
        ((((hmeas r).pow_const 2).sub_const 1).mul (hmeas r)).aestronglyMeasurable (hsm j),
      hmean j, mul_zero]
  · let S : Finset n := {i}; let T : Finset n := {r, j}
    have hind : IndepFun (X i) (fun ω ↦ (X r ω ^ 2 - 1) * X j ω) μ :=
      (hindep.indepFun_finset₀ S T (by simp [S, T, hij, Ne.symm hri]) hmeas).comp
        (measurable_pi_apply (⟨i, by simp [S]⟩ : S))
        (((measurable_pi_apply (⟨r, by simp [T]⟩ : T)).pow_const 2 |>.sub measurable_const).mul
          (measurable_pi_apply (⟨j, by simp [T]⟩ : T)))
    rw [show (fun ω ↦ (X r ω ^ 2 - 1) * (X i ω * X j ω)) =
        fun ω ↦ X i ω * ((X r ω ^ 2 - 1) * X j ω) by funext ω; ring,
      IndepFun.integral_fun_mul_eq_mul_integral hind (hsm i)
        ((((hmeas r).pow_const 2).sub_const 1).mul (hmeas j)).aestronglyMeasurable,
      hmean i, zero_mul]

private lemma variance_quadForm_offDiag [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    {X : n → Ω → ℝ} (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) :
    variance (quadForm B.offDiagPart X) μ =
      ∑ i : n, ∑ j : n, B.offDiagPart i j * (B.offDiagPart i j + B.offDiagPart j i) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hint (i : n) : Integrable (X i) μ := integrable_of_pow_four (hmeas i) (hpow4 i)
  have hsq (i : n) : Integrable (fun ω ↦ X i ω ^ 2) μ :=
    integrable_sq_of_pow_four (hmeas i) (hpow4 i)
  have hO_mean : ∫ ω, quadForm B.offDiagPart X ω ∂μ = 0 := by
    rw [integral_quadForm_eq_sum_diag B.offDiagPart hindep hint hsq hmean]; simp
  have hO_meas : AEMeasurable (quadForm B.offDiagPart X) μ := by
    change AEMeasurable (fun ω ↦ quadForm B.offDiagPart X ω) μ
    simp_rw [quadForm_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hmeas i).const_mul _).mul (hmeas j)
  rw [variance_of_integral_eq_zero hO_meas hO_mean]
  have hrew : (fun ω ↦ quadForm B.offDiagPart X ω ^ 2) = fun ω ↦ ∑ p : n × n, ∑ q : n × n,
      (B.offDiagPart p.1 p.2 * B.offDiagPart q.1 q.2) *
        ((X p.1 ω * X p.2 ω) * (X q.1 ω * X q.2 ω)) := by
    funext ω
    have hq : quadForm B.offDiagPart X ω =
        ∑ p : n × n, B.offDiagPart p.1 p.2 * X p.1 ω * X p.2 ω := by
      rw [quadForm_def, ← Fintype.sum_prod_type']
    rw [hq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint4 (p q : n × n) : Integrable (fun ω ↦ (B.offDiagPart p.1 p.2 *
      B.offDiagPart q.1 q.2) * ((X p.1 ω * X p.2 ω) * (X q.1 ω * X q.2 ω))) μ :=
    (integrable_four_mul_of_pow_four (hmeas p.1) (hmeas p.2) (hmeas q.1) (hmeas q.2)
      (hpow4 p.1) (hpow4 p.2) (hpow4 q.1) (hpow4 q.2)).const_mul _
  rw [hrew, integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint4 p q, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun q _ ↦ hint4 (i, j) q]
  by_cases hij : i = j
  · simp [hij]
  · have hterm_q (q : n × n) : ∫ ω, (B.offDiagPart i j * B.offDiagPart q.1 q.2) *
        ((X i ω * X j ω) * (X q.1 ω * X q.2 ω)) ∂μ =
        if q = (i, j) ∨ q = (j, i) then B.offDiagPart i j * B.offDiagPart q.1 q.2 else 0 := by
      rw [integral_const_mul, integral_four_factor_offDiag hindep hmeas hmean hvar hij]
      have hiff : ((i = q.1 ∧ j = q.2) ∨ (i = q.2 ∧ j = q.1)) ↔ q = (i, j) ∨ q = (j, i) := by
        rcases q with ⟨q1, q2⟩; simp only [Prod.mk.injEq]; tauto
      simp [hiff]
    simp_rw [hterm_q]
    rw [Finset.sum_eq_add (i, j) (j, i) (fun h ↦ hij (Prod.mk.inj h).1)
      (fun q _ ⟨hq1, hq2⟩ ↦ by simp [hq1, hq2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [true_or, or_true, ↓reduceIte]; ring

/-- **General exact fourth-moment variance of a real quadratic form**: for any square real matrix
`B` and mutually independent `L⁴` coordinates `X` with mean `0`, variance `1`, and fourth moment
`m₄` (with no assumption on third moments `E[X_i^3]`). -/
theorem variance_quadForm_eq_of_fourth_moment [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    {X : n → Ω → ℝ} {m₄ : ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hpow4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1)
    (hm4 : ∀ i, ∫ ω, X i ω ^ 4 ∂μ = m₄) :
    variance (quadForm B X) μ =
      (m₄ - 1) * (∑ i : n, B i i ^ 2) +
        ∑ i : n, ∑ j : n, B.offDiagPart i j * (B.offDiagPart i j + B.offDiagPart j i) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hint (i : n) : Integrable (X i) μ := integrable_of_pow_four (hmeas i) (hpow4 i)
  have hsq (i : n) : Integrable (fun ω ↦ X i ω ^ 2) μ :=
    integrable_sq_of_pow_four (hmeas i) (hpow4 i)
  let D : Ω → ℝ := fun ω ↦ ∑ i : n, B i i * (X i ω ^ 2 - 1)
  let O : Ω → ℝ := quadForm B.offDiagPart X
  have hsplit : quadForm B X = fun ω ↦ (D + O) ω + B.trace := by
    funext ω; rw [quadForm_eq_diag_add_offDiag B X ω]
    have htr : ∑ i : n, B i i * (X i ω ^ 2 - 1) + B.trace = ∑ i : n, B i i * X i ω ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, mul_sub, mul_one, Finset.sum_sub_distrib]; ring
    dsimp [D, O, Pi.add_apply]; linarith
  have hX2_memLp (i : n) : MemLp (fun ω ↦ X i ω ^ 2) 2 μ := by
    rw [memLp_two_iff_integrable_sq ((hmeas i).pow_const 2).aestronglyMeasurable]
    simpa [← pow_mul] using hpow4 i
  have hD_term (i : n) : MemLp (fun ω ↦ B i i * (X i ω ^ 2 - 1)) 2 μ :=
    ((hX2_memLp i).sub (memLp_const (1 : ℝ))).const_mul (B i i)
  have hD_memLp : MemLp D 2 μ := by
    change MemLp (fun ω ↦ ∑ i ∈ Finset.univ, B i i * (X i ω ^ 2 - 1)) 2 μ
    exact memLp_finsetSum Finset.univ fun i _ ↦ hD_term i
  have hO_term (i j : n) : MemLp (fun ω ↦ B.offDiagPart i j * X i ω * X j ω) 2 μ := by
    simpa [mul_assoc] using
      (memLp_two_mul_of_pow_four (hmeas i) (hmeas j) (hpow4 i) (hpow4 j)).const_mul
        (B.offDiagPart i j)
  have hO_memLp : MemLp O 2 μ := by
    have hO_eq : O = fun ω ↦ ∑ i : n, ∑ j : n, B.offDiagPart i j * X i ω * X j ω :=
      funext fun ω ↦ quadForm_def _ _ ω
    rw [hO_eq]
    exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ hO_term i j
  have hD_mean : ∫ ω, D ω ∂μ = 0 := by
    have hdi (i : n) : Integrable (fun ω ↦ B i i * (X i ω ^ 2 - 1)) μ :=
      ((hsq i).sub (integrable_const (1 : ℝ))).const_mul (B i i)
    change ∫ ω, ∑ i ∈ Finset.univ, B i i * (X i ω ^ 2 - 1) ∂μ = 0
    rw [integral_finsetSum Finset.univ fun i _ ↦ hdi i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_sub (hsq i) (integrable_const 1), hvar i, integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hO_mean : ∫ ω, O ω ∂μ = 0 := by
    dsimp [O]; rw [integral_quadForm_eq_sum_diag B.offDiagPart hindep hint hsq hmean]; simp
  have hcov : covariance D O μ = 0 := by
    rw [covariance_eq_sub hD_memLp hO_memLp, hD_mean, hO_mean, mul_zero, sub_zero]
    change ∫ ω, D ω * O ω ∂μ = 0
    have hmul_int (r i j : n) : Integrable
        (fun ω ↦ (B r r * (X r ω ^ 2 - 1)) * (B.offDiagPart i j * X i ω * X j ω)) μ :=
      (hD_term r).integrable_mul (hO_term i j)
    have hrew : (fun ω ↦ D ω * O ω) = fun ω ↦ ∑ r : n, ∑ i : n, ∑ j : n,
        (B r r * (X r ω ^ 2 - 1)) * (B.offDiagPart i j * X i ω * X j ω) := by
      funext ω; dsimp [D, O]; rw [quadForm_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    rw [hrew, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hmul_int r i j]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hmul_int r i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hmul_int r i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [show (fun ω ↦ (B r r * (X r ω ^ 2 - 1)) * (B.offDiagPart i j * X i ω * X j ω)) =
          fun ω ↦ (B r r * B.offDiagPart i j) * ((X r ω ^ 2 - 1) * (X i ω * X j ω)) by
          funext ω; ring,
        integral_const_mul, integral_diag_mul_offDiag_zero hindep hmeas hmean hij, mul_zero]
  have hvarD : variance D μ = (m₄ - 1) * ∑ i : n, B i i ^ 2 := by
    have hindD : Set.Pairwise (Finset.univ : Finset n) fun i j ↦
        (fun ω ↦ B i i * (X i ω ^ 2 - 1)) ⟂ᵢ[μ] (fun ω ↦ B j j * (X j ω ^ 2 - 1)) :=
      fun i _ j _ hij ↦ (hindep.indepFun hij).comp
        (φ := fun x : ℝ ↦ B i i * (x ^ 2 - 1)) (ψ := fun x : ℝ ↦ B j j * (x ^ 2 - 1))
        (by fun_prop) (by fun_prop)
    have hD_eq : D = ∑ i : n, fun ω ↦ B i i * (X i ω ^ 2 - 1) := by
      funext ω; simp [D, Finset.sum_apply]
    rw [hD_eq, IndepFun.variance_sum (s := Finset.univ)
      (X := fun i ω ↦ B i i * (X i ω ^ 2 - 1)) (fun i _ ↦ hD_term i) hindD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, variance_sub_const ((hmeas i).pow_const 2).aestronglyMeasurable,
      variance_eq_sub (hX2_memLp i), hvar i]
    have hpow : ∫ ω, ((fun x ↦ X i x ^ 2) ^ 2) ω ∂μ = m₄ := by
      simpa only [Pi.pow_apply, ← pow_mul] using hm4 i
    rw [hpow]; ring
  rw [hsplit, variance_add_const (hD_memLp.add hO_memLp).aestronglyMeasurable,
    variance_add hD_memLp hO_memLp, hcov, mul_zero, add_zero, hvarD,
    variance_quadForm_offDiag B hindep hmeas hpow4 hmean hvar]

/-- Exact fourth-moment variance of `quadForm B X` for a symmetric real matrix `B`. -/
theorem variance_quadForm_of_isSymm [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsSymm) {X : n → Ω → ℝ} {m₄ : ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hpow4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1)
    (hm4 : ∀ i, ∫ ω, X i ω ^ 4 ∂μ = m₄) :
    variance (quadForm B X) μ =
      (m₄ - 1) * (∑ i : n, B i i ^ 2) + 2 * ∑ i : n, ∑ j : n, B.offDiagPart i j ^ 2 := by
  rw [variance_quadForm_eq_of_fourth_moment B hindep hmeas hpow4 hmean hvar hm4]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.offDiagPart_apply_of_ne B hij, Matrix.offDiagPart_apply_of_ne B (Ne.symm hij),
      show B j i = B i j by simpa [Matrix.IsSymm] using congr_fun (congr_fun hB i) j]; ring

/-- **Exact fourth-moment variance of `reQuadFormReal A`** when `A.map Complex.re` is symmetric. -/
theorem variance_reQuadFormReal_of_isSymm_re [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : (A.map Complex.re).IsSymm) {w : Ω → n → ℝ} {m₄ : ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = m₄) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      (m₄ - 1) * (∑ i : n, (A i i).re ^ 2) +
        2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2 := by
  have h := variance_quadForm_of_isSymm hA hindep hmeas hpow4 hmean hvar hm4
  simpa only [show quadForm (A.map Complex.re) (fun i ω ↦ w ω i) =
      fun ω ↦ reQuadFormReal A (w ω) from
      funext fun ω ↦ (reQuadFormReal_eq_quadForm A (fun i ω' ↦ w ω' i) ω).symm,
    Matrix.map_apply] using h

/-- Exact fourth-moment variance of `reQuadFormReal A` for Hermitian `A` (`offDiagPart` form). -/
theorem variance_reQuadFormReal_eq_offDiagPart [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {w : Ω → n → ℝ} {m₄ : ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = m₄) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      (m₄ - 1) * (∑ i : n, (A i i).re ^ 2) +
        2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2 :=
  variance_reQuadFormReal_of_isSymm_re (isSymm_map_re hA) hindep hmeas hpow4 hmean hvar hm4

/-- Exact fourth-moment variance of `reQuadFormReal A` for Hermitian `A` (`ite` form). -/
theorem variance_reQuadFormReal_eq [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {w : Ω → n → ℝ} {m₄ : ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = m₄) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      (m₄ - 1) * (∑ i : n, (A i i).re ^ 2) +
        2 * ∑ i : n, ∑ j : n, if i = j then 0 else (A i j).re ^ 2 := by
  rw [variance_reQuadFormReal_eq_offDiagPart hA hindep hmeas hpow4 hmean hvar hm4]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Unit-kurtosis (`m₄ = 1`) specialization: pure off-diagonal variance. -/
theorem variance_reQuadFormReal_of_m4_eq_one [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = 1) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2 := by
  simpa using variance_reQuadFormReal_eq_offDiagPart hA hindep hmeas hpow4 hmean hvar hm4

/-- Rademacher specialization for a Hermitian complex matrix: exact off-diagonal variance. -/
theorem variance_reQuadFormReal_rademacher [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {ε : Ω → n → ℝ} (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) TauCeti.Probability.rademacherMeasure μ) :
    variance (fun ω ↦ reQuadFormReal A (ε ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2 := by
  have h := variance_hutchinsonEst_rademacher (isSymm_map_re hA) hindep hε
  simpa only [show hutchinsonEst (A.map Complex.re) (fun i ω ↦ ε ω i) =
      fun ω ↦ reQuadFormReal A (ε ω) from
      funext fun ω ↦ (reQuadFormReal_eq_hutchinsonEst A (fun i ω' ↦ ε ω' i) ω).symm] using h

/-- Zero-real-diagonal specialization: pure off-diagonal variance for any fourth moment `m₄`. -/
theorem variance_reQuadFormReal_of_re_diag_eq_zero [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hdiag : ∀ i : n, (A i i).re = 0) {w : Ω → n → ℝ} {m₄ : ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = m₄) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2 := by
  rw [variance_reQuadFormReal_eq_offDiagPart hA hindep hmeas hpow4 hmean hvar hm4]; simp [hdiag]

/-- Gaussian-kurtosis (`m₄ = 3`) specialization: `2 * ∑ i, ∑ j, (Re A_{ij})^2`. -/
theorem variance_reQuadFormReal_of_m4_eq_three [Fintype n] {A : Matrix n n ℂ}
    (hA : (A.map Complex.re).IsSymm) {w : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ w ω i) μ) (hmeas : ∀ i, AEMeasurable (fun ω ↦ w ω i) μ)
    (hpow4 : ∀ i, Integrable (fun ω ↦ w ω i ^ 4) μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hvar : ∀ i, ∫ ω, w ω i ^ 2 ∂μ = 1) (hm4 : ∀ i, ∫ ω, w ω i ^ 4 ∂μ = 3) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A i j).re ^ 2 := by
  classical
  rw [variance_reQuadFormReal_of_isSymm_re hA hindep hmeas hpow4 hmean hvar hm4,
    show (3 : ℝ) - 1 = 2 by norm_num, ← mul_add]
  congr 1
  simpa only [Matrix.map_apply] using Matrix.sum_diag_sq_add_sum_offDiagPart_sq (A.map Complex.re)

/-- Gaussian variance formula for any complex matrix whose real part is symmetric. -/
theorem variance_reQuadFormReal_gaussian_of_isSymm_re [Fintype n] {A : Matrix n n ℂ}
    (hA : (A.map Complex.re).IsSymm) {w : Ω → n → ℝ} (hw : IsRealGaussianVector μ w) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A i j).re ^ 2 :=
  variance_reQuadFormReal_of_m4_eq_three hA hw.iIndepFun hw.aemeasurable_entry
    (fun i ↦ hw.integrable_entry_pow i 4) hw.integral_entry hw.integral_entry_sq
    hw.integral_entry_pow_four

/-- **Repaired Gaussian Hutchinson variance formula** for any complex Hermitian matrix `A`:
`variance (fun ω ↦ reQuadFormReal A (w ω)) μ = 2 * ∑ i, ∑ j, (A i j).re ^ 2`. -/
theorem variance_reQuadFormReal_gaussian [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {w : Ω → n → ℝ} (hw : IsRealGaussianVector μ w) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ =
      2 * ∑ i : n, ∑ j : n, (A i j).re ^ 2 :=
  variance_reQuadFormReal_gaussian_of_isSymm_re (isSymm_map_re hA) hw

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm upper bound** for single-vector real Gaussian Hutchinson trace estimation:
`variance (fun ω ↦ reQuadFormReal A (w ω)) μ ≤ 2 * ‖A‖ ^ 2`. -/
theorem variance_reQuadFormReal_gaussian_le_two_mul_frobenius_norm_sq [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {w : Ω → n → ℝ} (hw : IsRealGaussianVector μ w) :
    variance (fun ω ↦ reQuadFormReal A (w ω)) μ ≤ 2 * ‖A‖ ^ 2 := by
  rw [variance_reQuadFormReal_gaussian hA hw, Matrix.frobenius_norm_sq_eq_sum_normSq A]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    zero_le_two
  simp only [Complex.normSq_apply, sq]; linarith [mul_self_nonneg (A i j).im]

/-- **Sharpness evaluation on `A = 1`**: under any real Gaussian probe vector,
`variance (fun ω ↦ reQuadFormReal 1 (w ω)) μ = 2 * Fintype.card n`. -/
theorem variance_reQuadFormReal_one_gaussian [Fintype n] [DecidableEq n] {w : Ω → n → ℝ}
    (hw : IsRealGaussianVector μ w) :
    variance (fun ω ↦ reQuadFormReal (1 : Matrix n n ℂ) (w ω)) μ = 2 * Fintype.card n := by
  rw [variance_reQuadFormReal_gaussian Matrix.isHermitian_one hw]
  simp [Matrix.one_apply, apply_ite Complex.re]

/-- **Erratum counterexample**: for any nonempty finite `n` and real Gaussian probe `w`,
`variance (reQuadFormReal 1 (w ·)) μ = 2 * |n| ≠ 0 = 2 * ∑_{i ≠ j} (Re (I_n)_{ij})^2`. -/
theorem variance_reQuadFormReal_one_gaussian_ne_offDiag [Fintype n] [DecidableEq n] [Nonempty n]
    {w : Ω → n → ℝ} (hw : IsRealGaussianVector μ w) :
    variance (fun ω ↦ reQuadFormReal (1 : Matrix n n ℂ) (w ω)) μ ≠
      2 * ∑ i : n, ∑ j : n, ((1 : Matrix n n ℂ).map Complex.re).offDiagPart i j ^ 2 := by
  rw [variance_reQuadFormReal_one_gaussian hw]
  have hzero (i j : n) : ((1 : Matrix n n ℂ).map Complex.re).offDiagPart i j = 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hoff : (2 : ℝ) * ∑ i : n, ∑ j : n,
      ((1 : Matrix n n ℂ).map Complex.re).offDiagPart i j ^ 2 = 0 := by
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
  rw [hoff]; positivity

private lemma memLp_two_reQuadFormReal_gaussian [Fintype n] (A : Matrix n n ℂ) {w : Ω → n → ℝ}
    (hw : IsRealGaussianVector μ w) : MemLp (fun ω ↦ reQuadFormReal A (w ω)) 2 μ := by
  have heq : (fun ω ↦ reQuadFormReal A (w ω)) =
      fun ω ↦ ∑ i : n, ∑ j : n, (A i j).re * (w ω i * w ω j) := by
    funext ω; rw [reQuadFormReal_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    (memLp_two_mul_of_pow_four (hw.aemeasurable_entry i) (hw.aemeasurable_entry j)
      (hw.integrable_entry_pow i 4) (hw.integrable_entry_pow j 4)).const_mul (A i j).re

/-- **Multi-vector Gaussian variance scaling**: averaging `|k|` independent real Gaussian probes
reduces the variance by a factor of `|k|`. -/
theorem variance_re_hutchinsonMatrixEst_gaussian [Fintype n] [Fintype k] [Nonempty k]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {W : Ω → Matrix n k ℝ}
    (hW : IsRealGaussianMatrix μ W) :
    variance (fun ω ↦ (hutchinsonMatrixEst A (W ω)).re) μ =
      (2 * ∑ i : n, ∑ j : n, (A i j).re ^ 2) / Fintype.card k := by
  have hind_cols : iIndepFun (fun j ω ↦ reQuadFormReal A (fun i ↦ W ω i j)) μ :=
    hW.iIndepFun_cols.comp (fun _ (v : n → ℝ) ↦ reQuadFormReal A v) fun _ ↦ by
      simp_rw [reQuadFormReal_eq_sum]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)
  have hmem (j : k) : MemLp (fun ω ↦ reQuadFormReal A (fun i ↦ W ω i j)) 2 μ :=
    memLp_two_reQuadFormReal_gaussian A (hW.col j)
  have hfun : (fun ω ↦ (hutchinsonMatrixEst A (W ω)).re) =
      fun ω ↦ (Fintype.card k : ℝ)⁻¹ * ∑ j : k, reQuadFormReal A (fun i ↦ W ω i j) :=
    funext fun ω ↦ re_hutchinsonMatrixEst_eq_avg A (W ω)
  rw [hfun, variance_const_mul]
  have hsum : variance (fun ω ↦ ∑ j : k, reQuadFormReal A (fun i ↦ W ω i j)) μ =
      ∑ j : k, variance (fun ω ↦ reQuadFormReal A (fun i ↦ W ω i j)) μ := by
    have heq : (fun ω ↦ ∑ j : k, reQuadFormReal A (fun i ↦ W ω i j)) =
        ∑ j : k, fun ω ↦ reQuadFormReal A (fun i ↦ W ω i j) := by
      funext ω; simp [Finset.sum_apply]
    rw [heq]
    exact IndepFun.variance_sum (fun j _ ↦ hmem j) fun j₁ _ j₂ _ hne ↦ hind_cols.indepFun hne
  rw [hsum]
  simp_rw [fun j ↦ variance_reQuadFormReal_gaussian hA (hW.col j), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hk : (Fintype.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hk]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-vector Gaussian Frobenius variance upper bound**:
`variance (fun ω ↦ (hutchinsonMatrixEst A (W ω)).re) μ ≤ 2 * ‖A‖ ^ 2 / Fintype.card k`. -/
theorem variance_re_hutchinsonMatrixEst_gaussian_le [Fintype n] [Fintype k] [Nonempty k]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {W : Ω → Matrix n k ℝ}
    (hW : IsRealGaussianMatrix μ W) :
    variance (fun ω ↦ (hutchinsonMatrixEst A (W ω)).re) μ ≤
      2 * ‖A‖ ^ 2 / Fintype.card k := by
  rw [variance_re_hutchinsonMatrixEst_gaussian hA hW]
  have hle : 2 * ∑ i : n, ∑ j : n, (A i j).re ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
    rw [← variance_reQuadFormReal_gaussian hA (hW.col (Classical.arbitrary k))]
    exact variance_reQuadFormReal_gaussian_le_two_mul_frobenius_norm_sq hA
      (hW.col (Classical.arbitrary k))
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

end Variance

end ProbabilityTheory
