module

public import PaperLib.Statistics.Asymptotic.MaximumLikelihood.Basic
public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MaximumLikelihood.Normality
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Composite Pearson Chi-Squared Test and Grouped Cramér Regularity

Asymptotic distribution theory of `Statistics.pearsonChiSquaredStat` under composite parametric
null hypotheses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
corresponding:

1. `\label{def:grouped_fisher_info}`: `Statistics.groupedScoreMatrix`,
   `Statistics.groupedFisherMatrix`, `Statistics.standardizedCellResidual`,
   `Statistics.groupedScoreMatrix_def`, `Statistics.groupedScoreMatrix_apply`,
   `Statistics.groupedFisherMatrix_def`, `Statistics.groupedFisherMatrix_apply`,
   `Statistics.isSymm_groupedFisherMatrix`, `Statistics.posSemidef_groupedFisherMatrix`,
   `Statistics.standardizedCellResidual_def`, `Statistics.standardizedCellResidual_apply`,
   `Statistics.norm_sq_standardizedCellResidual`.
2. `\label{lem:orthog_diag_gaussian_norm_sq}`:
   `Statistics.map_norm_sq_multivariateGaussian_of_orthog_diag`,
   `Statistics.tendsto_measureReal_plugInResidual_sub_lin`,
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat_of_plugInResidual`.
3. `\label{thm:fisher_cramer_chi_squared}`:
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat_groupedMLE`.
4. `\label{thm:grouped_cramer_mle}`: `Statistics.isCramerRegularDensity_groupedMultinomial`,
   `Statistics.exists_consistent_groupedMLE`,
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat_groupedScoreRoot`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Statistics

/-! ### 1. Grouped Multinomial Fisher Information and Standardized Cell Residuals -/

section GroupedFisherInfo

variable {κ ι : Type*}

/-- Grouped multinomial score Jacobian matrix
$B_{j,a} = p(\theta_0)_j^{-1/2} \partial_a p_j(\theta_0)$ in `Matrix κ ι ℝ`. -/
def groupedScoreMatrix [DecidableEq ι] (p : EuclideanSpace ℝ ι → κ → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : Matrix κ ι ℝ :=
  Matrix.of fun j a ↦ (√(p θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ p θ j) θ₀ (EuclideanSpace.single a 1)

/-- Definitional formula for `Statistics.groupedScoreMatrix`. -/
theorem groupedScoreMatrix_def [DecidableEq ι] (p : EuclideanSpace ℝ ι → κ → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : groupedScoreMatrix p θ₀ = Matrix.of fun j a ↦
      (√(p θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ p θ j) θ₀ (EuclideanSpace.single a 1) := by rfl

/-- Entrywise evaluation of `Statistics.groupedScoreMatrix`. -/
@[simp, grind =] theorem groupedScoreMatrix_apply [DecidableEq ι]
    (p : EuclideanSpace ℝ ι → κ → ℝ) (θ₀ : EuclideanSpace ℝ ι) (j : κ) (a : ι) :
    groupedScoreMatrix p θ₀ j a =
      (√(p θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ p θ j) θ₀ (EuclideanSpace.single a 1) := by rfl

/-- Grouped multinomial Fisher information matrix $I_{\mathrm{grp}} = B^{\mathsf{T}} B$. -/
def groupedFisherMatrix [Fintype κ] [DecidableEq ι] (p : EuclideanSpace ℝ ι → κ → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (groupedScoreMatrix p θ₀).transpose * groupedScoreMatrix p θ₀

/-- Definitional formula for `Statistics.groupedFisherMatrix`. -/
theorem groupedFisherMatrix_def [Fintype κ] [DecidableEq ι] (p : EuclideanSpace ℝ ι → κ → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : groupedFisherMatrix p θ₀ =
      (groupedScoreMatrix p θ₀).transpose * groupedScoreMatrix p θ₀ := by rfl

/-- Entrywise sum formula for `Statistics.groupedFisherMatrix`. -/
@[simp, grind =] theorem groupedFisherMatrix_apply [Fintype κ] [DecidableEq ι]
    (p : EuclideanSpace ℝ ι → κ → ℝ) (θ₀ : EuclideanSpace ℝ ι) (a b : ι) :
    groupedFisherMatrix p θ₀ a b =
      ∑ j : κ, groupedScoreMatrix p θ₀ j a * groupedScoreMatrix p θ₀ j b := by
  simp [groupedFisherMatrix_def, Matrix.mul_apply]

/-- `Statistics.groupedFisherMatrix` is symmetric. -/
theorem isSymm_groupedFisherMatrix [Fintype κ] [DecidableEq ι] (p : EuclideanSpace ℝ ι → κ → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) : (groupedFisherMatrix p θ₀).IsSymm := by
  ext a b; simp [groupedFisherMatrix_apply, mul_comm]

/-- `Statistics.groupedFisherMatrix` is positive semidefinite. -/
theorem posSemidef_groupedFisherMatrix [Fintype κ] [Finite ι] [DecidableEq ι]
    (p : EuclideanSpace ℝ ι → κ → ℝ) (θ₀ : EuclideanSpace ℝ ι) :
    (groupedFisherMatrix p θ₀).PosSemidef := by
  simpa only [groupedFisherMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (groupedScoreMatrix p θ₀)

/-- Standardized multinomial cell residual vector
$Z_{m,j} = \frac{N_j - m p(\theta_0)_j}{\sqrt{m p(\theta_0)_j}}$ in `EuclideanSpace ℝ κ`. -/
def standardizedCellResidual (m : ℕ) (N : κ → ℕ) (p₀ : κ → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ ((N j : ℝ) - (m : ℝ) * p₀ j) / √((m : ℝ) * p₀ j)

/-- Definitional formula for `Statistics.standardizedCellResidual`. -/
theorem standardizedCellResidual_def (m : ℕ) (N : κ → ℕ) (p₀ : κ → ℝ) :
    standardizedCellResidual m N p₀ =
      WithLp.toLp 2 fun j ↦ ((N j : ℝ) - (m : ℝ) * p₀ j) / √((m : ℝ) * p₀ j) := by rfl

/-- Coordinate evaluation of `Statistics.standardizedCellResidual`. -/
@[simp, grind =] theorem standardizedCellResidual_apply (m : ℕ) (N : κ → ℕ) (p₀ : κ → ℝ)
    (j : κ) : (standardizedCellResidual m N p₀).ofLp j =
      ((N j : ℝ) - (m : ℝ) * p₀ j) / √((m : ℝ) * p₀ j) := by rfl

/-- The squared Euclidean norm of `Statistics.standardizedCellResidual` equals
`Statistics.pearsonChiSquaredStat` whenever all cell weights are nonnegative. -/
theorem norm_sq_standardizedCellResidual [Fintype κ] (m : ℕ) (N : κ → ℕ) {p₀ : κ → ℝ}
    (hp : ∀ j, 0 ≤ p₀ j) : ‖standardizedCellResidual m N p₀‖ ^ 2 =
      pearsonChiSquaredStat m N p₀ := by
  rw [EuclideanSpace.norm_sq_eq, pearsonChiSquaredStat_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, standardizedCellResidual_apply, div_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) (hp j))]

end GroupedFisherInfo

/-! ### 2. Idempotent Gaussian Quadratic Forms and Grouped Projection Identities -/

section IdempotentGaussianQuadratic

private lemma fderiv_sum_eq_zero_of_const_on_open {ι κ : Type*} [Finite ι] [Fintype κ]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ U)
    {p : EuclideanSpace ℝ ι → κ → ℝ} (hp_sum : ∀ θ ∈ U, ∑ j : κ, p θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ p θ j) θ₀) :
    ∑ j : κ, fderiv ℝ (fun θ ↦ p θ j) θ₀ = 0 := by
  let _ := Fintype.ofFinite ι
  have hsum_eq : (fun θ ↦ ∑ j : κ, p θ j) =ᶠ[𝓝 θ₀] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hθ₀) fun θ hθ ↦ hp_sum θ hθ
  have hfd : fderiv ℝ (fun θ ↦ ∑ j : κ, p θ j) θ₀ = 0 := by rw [hsum_eq.fderiv_eq]; simp
  exact ((HasFDerivAt.fun_sum (u := Finset.univ) (A := fun j θ ↦ p θ j)
    fun j _ ↦ (hp_diff j).hasFDerivAt).fderiv).symm.trans hfd

private lemma groupedScoreMatrix_toEuclideanLin_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : EuclideanSpace ℝ ι → κ → ℝ) (θ₀ u : EuclideanSpace ℝ ι) (j : κ) :
    ((groupedScoreMatrix p θ₀).toEuclideanLin u).ofLp j =
      (√(p θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ p θ j) θ₀ u := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  conv_rhs => rw [show u = ∑ a : ι, u.ofLp a • EuclideanSpace.single a (1 : ℝ) from by
    ext b; simp [Pi.single_apply], map_sum]
  simp_rw [map_smul, smul_eq_mul, groupedScoreMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma groupedScoreMatrix_transpose_mulVec_sqrt {κ ι : Type*} [Fintype κ] [Finite ι]
    [DecidableEq ι] {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ U) {p : EuclideanSpace ℝ ι → κ → ℝ} (hp_pos : ∀ j, 0 < p θ₀ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : κ, p θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ p θ j) θ₀) :
    (groupedScoreMatrix p θ₀).transpose *ᵥ (fun j ↦ √(p θ₀ j)) = 0 := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, groupedScoreMatrix_apply,
    Pi.zero_apply]
  simp_rw [show ∀ j, (√(p θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ p θ j) θ₀ (EuclideanSpace.single a 1) *
      √(p θ₀ j) = fderiv ℝ (fun θ ↦ p θ j) θ₀ (EuclideanSpace.single a 1) from fun j ↦ by
    field_simp [(Real.sqrt_pos.mpr (hp_pos j)).ne']]
  simpa using congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
    (fderiv_sum_eq_zero_of_const_on_open hU hθ₀ hp_sum hp_diff)

private lemma posSemidef_of_isSymm_idempotent {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM_symm : M.IsSymm) (hM_idem : M * M = M) : M.PosSemidef := by
  rw [show M = Mᴴ * M by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM_symm.eq, hM_idem]]
  exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma groupedProjection_identities {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ U) {p : EuclideanSpace ℝ ι → κ → ℝ}
    (hp_pos : ∀ j, 0 < p θ₀ j) (hp_sum : ∀ θ ∈ U, ∑ j : κ, p θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ p θ j) θ₀)
    (hI : (groupedFisherMatrix p θ₀).PosDef) :
    let B := groupedScoreMatrix p θ₀; let I_grp := groupedFisherMatrix p θ₀
    let q : κ → ℝ := fun j ↦ √(p θ₀ j); let Q₀ := Matrix.vecMulVec q q
    let P_B := B * I_grp⁻¹ * B.transpose; let M := 1 - Q₀ - P_B
    (1 - Q₀).IsSymm ∧ (1 - Q₀) * (1 - Q₀) = 1 - Q₀ ∧ M.IsSymm ∧ M * M = M ∧
      (1 - P_B) * (1 - Q₀) * (1 - P_B).transpose = M ∧
      M.trace = (Fintype.card κ : ℝ) - 1 - (Fintype.card ι : ℝ) := by
  intro B I_grp q Q₀ P_B M
  have hq_norm : ∑ j : κ, q j * q j = 1 := by
    simp_rw [q, Real.mul_self_sqrt (hp_pos _).le]; exact hp_sum θ₀ hθ₀
  have hQ₀_symm : Q₀.IsSymm := by ext i j; simp [Q₀, Matrix.vecMulVec_apply, mul_comm]
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
    ext i j; simp only [Q₀, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [show (∑ k : κ, q i * q k * (q k * q j)) = q i * (∑ k : κ, q k * q k) * q j from by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      hq_norm, mul_one]
  have hI_inv_symm : I_grp⁻¹.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hI.inv.isHermitian.eq
  have hu : IsUnit I_grp.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hPB_symm : P_B.IsSymm := by
    dsimp only [P_B]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hI_inv_symm.eq, Matrix.mul_assoc]
  have hPB_idem : P_B * P_B = P_B := by
    dsimp only [P_B]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.transpose B, show B.transpose * B = I_grp from rfl,
      ← Matrix.mul_assoc I_grp⁻¹ I_grp, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hBT_Q₀ : B.transpose * Q₀ = 0 := by
    have hmv := groupedScoreMatrix_transpose_mulVec_sqrt hU hθ₀ hp_pos hp_sum hp_diff
    ext a j; simp only [Matrix.mul_apply, Q₀, Matrix.vecMulVec_apply, Matrix.zero_apply]
    rw [show (∑ k : κ, B.transpose a k * (q k * q j)) = (B.transpose *ᵥ q) a * q j from by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc], hmv, Pi.zero_apply,
      zero_mul]
  have hPB_Q₀ : P_B * Q₀ = 0 := by
    dsimp only [P_B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hBT_Q₀, Matrix.mul_zero,
      Matrix.mul_zero]
  have hQ₀_PB : Q₀ * P_B = 0 := by
    have ht := congrArg Matrix.transpose hPB_Q₀
    rwa [Matrix.transpose_mul, hPB_symm.eq, hQ₀_symm.eq, Matrix.transpose_zero] at ht
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hQ₀_symm.eq],
    by rw [sub_mul, one_mul, mul_sub, mul_one, hQ₀_idem]; abel,
    by dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_one, hQ₀_symm.eq, hPB_symm.eq],
    by dsimp only [M]
       calc (1 - Q₀ - P_B) * (1 - Q₀ - P_B) = 1 - Q₀ - P_B - (Q₀ - Q₀ * Q₀ - Q₀ * P_B) -
           (P_B - P_B * Q₀ - P_B * P_B) := by noncomm_ring
         _ = 1 - Q₀ - P_B := by rw [hQ₀_idem, hQ₀_PB, hPB_Q₀, hPB_idem]; noncomm_ring,
    by rw [Matrix.transpose_sub, Matrix.transpose_one, hPB_symm.eq]
       calc (1 - P_B) * (1 - Q₀) * (1 - P_B) = 1 - Q₀ - P_B - P_B + P_B * Q₀ + Q₀ * P_B +
           P_B * P_B - P_B * Q₀ * P_B := by noncomm_ring
         _ = M := by rw [hPB_Q₀, hQ₀_PB,
           hPB_idem]; dsimp only [M]; simp only [Matrix.zero_mul]; abel,
    ?_⟩
  have htr_PB : P_B.trace = (Fintype.card ι : ℝ) := by
    dsimp only [P_B]; rw [Matrix.mul_assoc, Matrix.trace_mul_comm B, Matrix.mul_assoc I_grp⁻¹]
    change (I_grp⁻¹ * (B.transpose * B)).trace = _
    rw [show B.transpose * B = I_grp from rfl, Matrix.nonsing_inv_mul _ hu, Matrix.trace_one]
  dsimp only [M]; rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, htr_PB,
    show Q₀.trace = 1 from by
      simpa [Matrix.trace, Matrix.diag_apply, Q₀, Matrix.vecMulVec_apply] using hq_norm]

/-- If $M \succeq 0$ is orthogonally diagonalized by $U_{\mathrm{mat}}$
($U_{\mathrm{mat}} U_{\mathrm{mat}}^{\mathsf{T}} = I$,
$U_{\mathrm{mat}}^{\mathsf{T}} M U_{\mathrm{mat}} = \mathrm{diag}(d)$ with $d_i \ge 0$),
then the squared Euclidean norm $\lVert Z \rVert^2$ of $Z \sim \mathcal{N}(0, M)$ has the same
law as $\sum_i d_i c_i^2$ for i.i.d. standard normal coordinates $c_i \sim \mathcal{N}(0, 1)$. -/
theorem map_norm_sq_multivariateGaussian_of_orthog_diag {κ : Type*} [Fintype κ]
    [DecidableEq κ] {M U_mat : Matrix κ κ ℝ} (hM_psd : M.PosSemidef)
    (hU_mul : U_mat * U_mat.transpose = 1) {d : κ → ℝ} (hd_nn : ∀ i, 0 ≤ d i)
    (hdiag : U_mat.transpose * M * U_mat = Matrix.diagonal d) :
    (multivariateGaussian (0 : EuclideanSpace ℝ κ) M).map (fun x ↦ ‖x‖ ^ 2) =
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1).map (fun c : κ → ℝ ↦ ∑ i : κ, d i * c i ^ 2) := by
  have hU_norm (x : EuclideanSpace ℝ κ) : ‖U_mat.transpose.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hUt : U_mat.transpose ∈ Matrix.unitaryGroup κ ℝ := by
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mul
    simp_rw [← real_inner_self_eq_norm_sq]; simpa [Matrix.toEuclideanCLM_apply] using
      (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := U_mat.transpose)).mp hUt x x
  have hmap_U : (multivariateGaussian (0 : EuclideanSpace ℝ κ) M).map
      (fun x ↦ U_mat.transpose.toEuclideanLin x) =
      multivariateGaussian (0 : EuclideanSpace ℝ κ) (Matrix.diagonal d) := by
    simpa only [map_zero, add_zero, Matrix.transpose_transpose, hdiag] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ) hM_psd
        U_mat.transpose 0
  let sqD : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ √(d i)
  have hD_cov : sqD * (1 : Matrix κ κ ℝ) * sqD.transpose = Matrix.diagonal d := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hd_nn _)]
  have hmap_D : (multivariateGaussian (0 : EuclideanSpace ℝ κ) 1).map
      (fun x ↦ sqD.toEuclideanLin x) =
      multivariateGaussian (0 : EuclideanSpace ℝ κ) (Matrix.diagonal d) := by
    simpa only [map_zero, add_zero, hD_cov] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ)
        Matrix.PosSemidef.one sqD 0
  rw [show (multivariateGaussian (0 : EuclideanSpace ℝ κ) M).map (fun x ↦ ‖x‖ ^ 2) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ κ) M).map
        (fun x ↦ U_mat.transpose.toEuclideanLin x)).map (fun y ↦ ‖y‖ ^ 2) by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x; exact (hU_norm x).symm,
    hmap_U, ← hmap_D, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext c; simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, sqD, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hd_nn i)]

private lemma map_norm_sq_multivariateGaussian_of_isSymm_idempotent {κ : Type*} [Fintype κ]
    [DecidableEq κ] {M : Matrix κ κ ℝ} (hM_symm : M.IsSymm) (hM_idem : M * M = M) :
    (multivariateGaussian (0 : EuclideanSpace ℝ κ) M).map (fun x ↦ ‖x‖ ^ 2) =
      chiSquaredMeasure M.trace := by
  have hM_psd := posSemidef_of_isSymm_idempotent hM_symm hM_idem; have hHerm := hM_psd.isHermitian
  let eig := hHerm.eigenvalues; let U_mat : Matrix κ κ ℝ :=
    (hHerm.eigenvectorUnitary : Matrix κ κ ℝ)
  have hU_mul : U_mat * U_mat.transpose = 1 := by
    simpa [U_mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hU_mul' : U_mat.transpose * U_mat = 1 := by
    simpa [U_mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hdiag : U_mat.transpose * M * U_mat = Matrix.diagonal eig := by
    have hsp : M = U_mat * Matrix.diagonal eig * U_mat.transpose := by
      simpa [U_mat, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.spectral_theorem
    calc U_mat.transpose * M * U_mat
        = (U_mat.transpose * U_mat) * Matrix.diagonal eig * (U_mat.transpose * U_mat) := by
          conv_lhs => rw [hsp]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eig := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
  have heig_idem (i : κ) : eig i * eig i = eig i := by
    have hsq : Matrix.diagonal eig * Matrix.diagonal eig = Matrix.diagonal eig := by
      calc Matrix.diagonal eig * Matrix.diagonal eig
          = U_mat.transpose * (M * (U_mat * U_mat.transpose) * M) * U_mat := by
            rw [← hdiag]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal eig := by rw [hU_mul, Matrix.mul_one, hM_idem, hdiag]
    simpa [Matrix.diagonal_mul_diagonal] using congrFun (congrFun hsq i) i
  have heig_01 (i : κ) : eig i = 0 ∨ eig i = 1 :=
    (mul_eq_zero.mp (by linarith [heig_idem i])).imp id sub_eq_zero.mp
  let S₁ : Finset κ := Finset.univ.filter fun i ↦ eig i = 1
  rw [map_norm_sq_multivariateGaussian_of_orthog_diag hM_psd hU_mul
      (fun i ↦ by rcases heig_01 i with h | h <;> linarith) hdiag,
    show (fun c : κ → ℝ ↦ ∑ i : κ, eig i * c i ^ 2) = fun c : κ → ℝ ↦ ∑ i : S₁, c i.1 ^ 2 from by
      funext c; rw [Finset.sum_coe_sort S₁ (fun i ↦ c i ^ 2), Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases heig_01 i with h | h <;> simp [eig, h],
    show M.trace = (Fintype.card S₁ : ℝ) from by
      rw [hHerm.trace_eq_sum_eigenvalues, Fintype.card_coe, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases heig_01 i with h | h <;> simp [eig, h]]
  exact (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian ((iIndepFun_pi
      (X := fun _ : κ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp Subtype.coe_injective)
    (fun i ↦ ⟨(measurable_pi_apply i.1).aemeasurable,
      (measurePreserving_eval _ i.1).map_eq⟩)).map_eq

end IdempotentGaussianQuadratic

/-! ### 3. Fisher–Cramér `χ²_{K - 1 - p}` Theorem and Grouped MLE Regularity -/

section FisherCramer

private lemma ncard_filter_eq_sum_ite {Ω : Type*} (X : ℕ → Ω → ℝ) (C : Set ℝ)
    [DecidablePred (· ∈ C)] (m : ℕ) (ω : Ω) :
    (({k : Fin m | X k ω ∈ C} : Set (Fin m)).ncard : ℝ) =
      ∑ k ∈ Finset.range m, if X k ω ∈ C then (1 : ℝ) else 0 := by
  rw [show ({k : Fin m | X k ω ∈ C} : Set (Fin m)) =
      ↑((Finset.univ : Finset (Fin m)).filter fun k ↦ X k.val ω ∈ C) by ext k; simp,
    Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  simpa using (Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω ∈ C then (1 : ℝ) else 0) m)

private lemma aemeasurable_ncard_cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) {C : Set ℝ} (hC : MeasurableSet C) (m : ℕ) :
    AEMeasurable (fun ω ↦ ({k : Fin m | X k ω ∈ C} : Set (Fin m)).ncard) P := by
  classical
  refine (Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦
    ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℕ)).indicator hC).comp_aemeasurable
      (hX k)).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, Set.indicator_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω ∈ C then (1 : ℕ) else 0) m,
    ← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext k; simp

private lemma tendstoInDistribution_standardizedCellResidual {K : ℕ}
    {C : Fin K → Set ℝ} (hC_meas : ∀ j, MeasurableSet (C j))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {Q : Measure ℝ} {p₀ : Fin K → ℝ}
    (hp_pos : ∀ j, 0 < p₀ j) (hQ_eq : ∀ j, Q.real (C j) = p₀ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) Q P) :
    let q : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun j ↦ √(p₀ j)
    TendstoInDistribution (fun (m : ℕ) ω ↦ standardizedCellResidual m
        (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) p₀)
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
      (fun _ ↦ P) (multivariateGaussian 0 (1 - Matrix.vecMulVec q.ofLp q.ofLp)) := by
  classical
  let q : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun j ↦ √(p₀ j)
  let ind : ℝ → EuclideanSpace ℝ (Fin K) := fun x ↦
    WithLp.toLp 2 fun j ↦ (if x ∈ C j then (1 : ℝ) else 0) / √(p₀ j)
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun k ω ↦ ind (X k ω)
  have hind_meas : Measurable ind := (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (Measurable.ite (hC_meas j) measurable_const measurable_const).div_const _)
  have hY_Lp : MemLp (Y 0) 2 P := by
    refine MemLp.of_bound (hind_meas.comp_aemeasurable (hX 0).aemeasurable).aestronglyMeasurable
      (√(∑ j : Fin K, (√(p₀ j))⁻¹ ^ 2)) (.of_forall fun ω ↦ ?_)
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    change ‖(if X 0 ω ∈ C j then (1 : ℝ) else 0) / √(p₀ j)‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs, div_eq_mul_inv]; split_ifs <;> simp
  have hY_coord_mean (j : Fin K) : ∫ ω, (Y 0 ω).ofLp j ∂P = √(p₀ j) := by
    rw [show (fun ω ↦ (Y 0 ω).ofLp j) = fun ω ↦ (C j).indicator (fun _ ↦ (√(p₀ j))⁻¹) (X 0 ω)
        from by ext ω; simp [Y, ind, Set.indicator, div_eq_mul_inv], ← integral_map
      (hX 0).aemeasurable (measurable_const.indicator (hC_meas j)).aestronglyMeasurable,
      (hX 0).map_eq, integral_indicator (hC_meas j), setIntegral_const, smul_eq_mul, hQ_eq j]
    calc p₀ j * (√(p₀ j))⁻¹ = (√(p₀ j) * √(p₀ j)) * (√(p₀ j))⁻¹ := by
          rw [Real.mul_self_sqrt (hp_pos j).le]
      _ = √(p₀ j) := by field_simp [(Real.sqrt_pos.mpr (hp_pos j)).ne']
  have hY_mean : ∫ ω, Y 0 ω ∂P = q := by
    ext j; change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω, Y 0 ω ∂P) = q.ofLp j
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY_Lp.integrable one_le_two)]
    exact hY_coord_mean j
  have hY_cov : TauCeti.covMatrix (P.map (Y 0)) = 1 - Matrix.vecMulVec q.ofLp q.ofLp := by
    refine Matrix.ext fun a b ↦ ?_
    rw [covMatrix_map_apply hY_Lp a b, covariance_eq_sub (hY_Lp.eval_piLp a) (hY_Lp.eval_piLp b)]
    have hprod_int : ∫ ω, (Y 0 ω).ofLp a * (Y 0 ω).ofLp b ∂P = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; rw [show (fun ω ↦ (Y 0 ω).ofLp a * (Y 0 ω).ofLp a) = fun ω ↦
            (C a).indicator (fun _ ↦ (p₀ a)⁻¹) (X 0 ω) from by
          ext ω; dsimp only [Y, ind]; split_ifs with h
          · rw [Set.indicator_of_mem h, div_eq_mul_inv, one_mul, ← mul_inv,
              Real.mul_self_sqrt (hp_pos a).le]
          · simp [Set.indicator_of_notMem h], ← integral_map (hX 0).aemeasurable
            (measurable_const.indicator (hC_meas a)).aestronglyMeasurable, (hX 0).map_eq,
          integral_indicator (hC_meas a), setIntegral_const, smul_eq_mul, hQ_eq a,
          mul_inv_cancel₀ (hp_pos a).ne', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [show (fun ω ↦ (Y 0 ω).ofLp a * (Y 0 ω).ofLp b) = fun _ ↦ (0 : ℝ) from by
          ext ω; dsimp only [Y, ind]; split_ifs with ha hb
          · exact absurd (Set.disjoint_left.mp (hC_disj hab) ha hb) id
          all_goals simp, integral_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    change ∫ ω, (Y 0 ω).ofLp a * (Y 0 ω).ofLp b ∂P -
      (∫ ω, (Y 0 ω).ofLp a ∂P) * (∫ ω, (Y 0 ω).ofLp b ∂P) = _
    rw [hprod_int, hY_coord_mean a, hY_coord_mean b]
    simp [q, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  refine (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian (P := P)
    (P' := multivariateGaussian 0 (1 - Matrix.vecMulVec q.ofLp q.ofLp)) (Z := id)
    (hind.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)) (fun k ↦ (⟨(hX k).aemeasurable,
      (hX 0).aemeasurable, (hX k).map_eq.trans (hX 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) P
      P).comp hind_meas) hY_Lp (hY_cov ▸ HasLaw.id)).congr (fun m ↦ .of_forall fun ω ↦ ?_) .rfl
  ext j; rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, show (∫ ω', (ind ∘ X 0) ω' ∂P) = q from hY_mean,
    standardizedCellResidual_apply, show ∑ k ∈ Finset.range m, ((ind ∘ X k) ω).ofLp j =
      ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard / √(p₀ j) from by
        simp_rw [Function.comp_apply, ind, ncard_filter_eq_sum_ite, Finset.sum_div]]
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    change (√(m : ℝ))⁻¹ * _ = _; dsimp only [q]; rw [Real.sqrt_mul hm_pos.le]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr (hp_pos j)).ne']
    rw [Real.sq_sqrt (hp_pos j).le]; ring

/-- Asymptotic linearization of the standardized plug-in cell residuals
$(N_{m,j} - m p(\hat{\theta}_m)_j) / \sqrt{m p(\theta_0)_j}$ around
$V_{m,j} = Z_{m,j} - p(\theta_0)_j^{-1/2} Dp_j(\theta_0) R_m$ when
$\sqrt{m}(\hat{\theta}_m - \theta_0)$ converges in distribution and
$\sqrt{m}(\hat{\theta}_m - \theta_0) - R_m \xrightarrow{P} 0$. -/
theorem tendsto_measureReal_plugInResidual_sub_lin
    {K p : ℕ} {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hp_pos : ∀ j, 0 < pCell θ₀ j)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ pCell θ j) θ₀)
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {N : ℕ → Ω → Fin K → ℕ}
    {θ_hat R_m : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {V_m : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (hV_def : ∀ m ≥ 1, ∀ ω j, (V_m m ω).ofLp j =
      ((N m ω j : ℝ) - (m : ℝ) * pCell θ₀ j) / √((m : ℝ) * pCell θ₀ j) -
        (√(pCell θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (R_m m ω))
    (hu_clt : TendstoInDistribution (fun (m : ℕ) ω ↦ (m : ℝ).sqrt • (θ_hat m ω - θ₀)) atTop
      Z (fun _ ↦ P) P')
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt •
      (θ_hat m ω - θ₀) - R_m m ω‖}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ dist (WithLp.toLp 2 fun j ↦
      ((N m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j)) (V_m m ω)})
      atTop (𝓝 0) := by
  let p_fun : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin K) := fun θ ↦ WithLp.toLp 2 (pCell θ)
  let p_fderiv := fderiv ℝ p_fun θ₀
  have hp_fun_diff : HasFDerivAt p_fun p_fderiv θ₀ :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.differentiableAt.comp θ₀
      (differentiableAt_pi.mpr hp_diff)).hasFDerivAt
  have hp_fderiv_apply (u : EuclideanSpace ℝ (Fin p)) (j : Fin K) :
      (p_fderiv u).ofLp j = fderiv ℝ (fun θ ↦ pCell θ j) θ₀ u := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp θ₀ hp_fun_diff
    change HasFDerivAt (fun θ ↦ pCell θ j) _ θ₀ at hc
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun M' : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦ M' u) hc.fderiv.symm
  let C₀ : ℝ := ∑ j : Fin K, (√(pCell θ₀ j))⁻¹; let C₁ : ℝ := (C₀ + 1) * (‖p_fderiv‖ + 1)
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC₁_pos : 0 < C₁ := by positivity
  let δ : ℝ := ε / (2 * C₁); have hδ_pos : 0 < δ := by positivity
  have hbad : Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖(m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀) -
      p_fderiv ((m : ℝ).sqrt • (θ_hat m ω - θ₀))‖} +
      P.real {ω | δ ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω‖}) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_measureReal_norm_smul_sub_fderiv_ge
      (r := fun m : ℕ ↦ (m : ℝ).sqrt) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      hu_clt hp_fun_diff hδ_pos).add (hbah δ hδ_pos)
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [eventually_ge_atTop 1, hbad.eventually (gt_mem_nhds hη)] with m hm1 hm_bad
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsm := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsub : {ω | ε ≤ dist (WithLp.toLp 2 fun j ↦ ((N m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) /
      √((m : ℝ) * pCell θ₀ j)) (V_m m ω)} ⊆
      {ω | δ ≤ ‖(m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀) -
          p_fderiv ((m : ℝ).sqrt • (θ_hat m ω - θ₀))‖} ∪
        {ω | δ ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω‖} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union, dist_eq_norm] at hω ⊢; by_contra! hnot
    let err : EuclideanSpace ℝ (Fin K) := (WithLp.toLp 2 fun j ↦ ((N m ω j : ℝ) - (m : ℝ) *
      pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j)) - V_m m ω
    have hnorm_sum : ‖err‖ ≤ ∑ j : Fin K, |err.ofLp j| := by
      conv_lhs => rw [show err = ∑ j : Fin K, err.ofLp j • EuclideanSpace.single j (1 : ℝ) from by
        ext k; simp [Pi.single_apply]]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs])
    have hcoord (j : Fin K) : |err.ofLp j| ≤ (√(pCell θ₀ j))⁻¹ * (‖(m : ℝ).sqrt •
        (p_fun (θ_hat m ω) - p_fun θ₀) - p_fderiv ((m : ℝ).sqrt • (θ_hat m ω - θ₀))‖ +
        ‖p_fderiv‖ * ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω‖) := by
      have hU_j : ((N m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j) =
          ((N m ω j : ℝ) - (m : ℝ) * pCell θ₀ j) / √((m : ℝ) * pCell θ₀ j) -
            (√(pCell θ₀ j))⁻¹ * ((m : ℝ).sqrt * (pCell (θ_hat m ω) j - pCell θ₀ j)) := by
        rw [Real.sqrt_mul hm_pos.le]; field_simp [hsm, (Real.sqrt_pos.mpr (hp_pos j)).ne']
        rw [Real.sq_sqrt hm_pos.le]; ring
      have heq : err.ofLp j = (√(pCell θ₀ j))⁻¹ *
          (p_fderiv (R_m m ω) - (m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀)).ofLp j := by
        change ((N m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j) -
          (V_m m ω).ofLp j = _
        rw [hV_def m hm1 ω j, ← hp_fderiv_apply (R_m m ω) j, hU_j]; simp [p_fun]; ring
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have htmp := PiLp.norm_apply_le
        (p_fderiv (R_m m ω) - (m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀)) j
      rw [Real.norm_eq_abs, norm_sub_rev] at htmp; refine htmp.trans ?_
      rw [show (m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀) - p_fderiv (R_m m ω) =
        ((m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀) - p_fderiv ((m : ℝ).sqrt • (θ_hat m ω -
          θ₀))) + p_fderiv ((m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (p_fderiv.le_opNorm _))
    have hlt1 : ‖(m : ℝ).sqrt • (p_fun (θ_hat m ω) - p_fun θ₀) -
          p_fderiv ((m : ℝ).sqrt • (θ_hat m ω - θ₀))‖ +
        ‖p_fderiv‖ * ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω‖ < δ + (‖p_fderiv‖ + 1) * δ := by
      have := mul_le_mul_of_nonneg_right (by linarith : ‖p_fderiv‖ ≤ ‖p_fderiv‖ + 1)
        (norm_nonneg ((m : ℝ).sqrt • (θ_hat m ω - θ₀) - R_m m ω))
      have := mul_lt_mul_of_pos_left hnot.2 (by positivity : 0 < ‖p_fderiv‖ + 1); linarith [hnot.1]
    have h2 : C₀ * (δ + (‖p_fderiv‖ + 1) * δ) < ε := by
      have hle : C₀ * (δ + (‖p_fderiv‖ + 1) * δ) < (C₀ + 1) * (1 + (‖p_fderiv‖ + 1)) * δ := by
        rw [show C₀ * (δ + (‖p_fderiv‖ + 1) * δ) = C₀ * (1 + (‖p_fderiv‖ + 1)) * δ by ring]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by positivity)) hδ_pos
      exact (hle.trans_le (mul_le_mul_of_nonneg_right (show (C₀ + 1) * (1 + (‖p_fderiv‖ + 1)) ≤
        2 * C₁ by dsimp only [C₁]; nlinarith [norm_nonneg p_fderiv, hC₀_nn]) hδ_pos.le)).trans_eq
        (show 2 * C₁ * δ = ε by dsimp only [δ]; field_simp [hC₁_pos.ne'])
    exact not_le_of_gt ((hnorm_sum.trans ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq
      (Finset.sum_mul _ _ _).symm)).trans_lt ((mul_le_mul_of_nonneg_left hlt1.le hC₀_nn).trans_lt
      h2)) hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans_lt
    hm_bad

/-- Slutsky transfer from convergence in distribution of the standardized plug-in cell residual
vector to convergence in distribution of `Statistics.pearsonChiSquaredStat` to the pushforward
of the limiting law under $z \mapsto \lVert z \rVert^2$. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_of_plugInResidual
    {K p : ℕ} (hK_pos : 0 < K) {θ₀ : EuclideanSpace ℝ (Fin p)}
    {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} (hp_meas : ∀ j, Measurable (fun θ ↦ pCell θ j))
    (hp_pos : ∀ j, 0 < pCell θ₀ j) (hp_cont : ∀ j, ContinuousAt (fun θ ↦ pCell θ j) θ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N_cnt : ℕ → Ω → Fin K → ℕ} (hN_meas : ∀ m j, AEMeasurable (fun ω ↦ N_cnt m ω j) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    {μ_lim : Measure (EuclideanSpace ℝ (Fin K))} [IsProbabilityMeasure μ_lim]
    (hU_clt : TendstoInDistribution (fun (m : ℕ) ω ↦ WithLp.toLp 2 fun j : Fin K ↦
      ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j))
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P) μ_lim) :
    TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m (N_cnt m ω)
        (fun j ↦ pCell (θ_hat m ω) j)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (μ_lim.map (fun z : EuclideanSpace ℝ (Fin K) ↦ ‖z‖ ^ 2)) := by
  classical
  let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK_pos; let p₀ := pCell θ₀
  let p_fun : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin K) := fun θ ↦ WithLp.toLp 2 (pCell θ)
  let U_m (m : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun j ↦
    ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * p₀ j)
  let r_m (m : ℕ) (ω : Ω) := p_fun (θ_hat m ω)
  have hr_aem (m : ℕ) : AEMeasurable (r_m m) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hp_meas j).comp_aemeasurable (hθ_meas m))
  have hr_conv (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ P.real {ω | ε ≤ dist (r_m m ω) (p_fun θ₀)}) atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((PiLp.continuous_toLp 2
      (fun _ : Fin K ↦ ℝ)).continuousAt.comp (continuousAt_pi.mpr hp_cont)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
      (hcons δ hδ_pos)
    simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
    exact not_le_of_gt (hδ (by simpa only [dist_eq_norm] using hlt)) hω
  let g : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦
    ∑ j : Fin K, (z.1.ofLp j) ^ 2 * (p₀ j / max (p₀ j / 2) (z.2.ofLp j))
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul
    (((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).pow 2)
    (Continuous.div continuous_const (continuous_const.max ((continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))) fun _ ↦
      (lt_of_lt_of_le (half_pos (hp_pos j)) (le_max_left _ _)).ne')
  have hg_law : μ_lim.map (fun z ↦ g (z, p_fun θ₀)) = μ_lim.map (fun z ↦ ‖z‖ ^ 2) := by
    congr 1; funext z; simp only [g, p_fun, p₀, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [max_eq_right (by linarith [hp_pos j]), div_self (hp_pos j).ne', mul_one]
  have hg_lim : TendstoInDistribution (fun m ω ↦ g (U_m m ω, r_m m ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (μ_lim.map (fun z ↦ ‖z‖ ^ 2)) :=
    (tendstoInDistribution_congr_target_law (hg_cont.comp (continuous_id.prodMk
      continuous_const)).measurable.aemeasurable (by fun_prop)
      (by simpa [Measure.map_id, Function.comp_def] using hg_law)).mp
      (hU_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge hg_cont hr_aem hr_conv)
  have hstat_aem (m : ℕ) : AEMeasurable (fun ω ↦ pearsonChiSquaredStat m (N_cnt m ω)
      (fun j ↦ pCell (θ_hat m ω) j)) P := by
    simp_rw [pearsonChiSquaredStat_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (((measurable_from_nat.comp_aemeasurable (hN_meas m j)).sub
        (((hp_meas j).comp_aemeasurable (hθ_meas m)).const_mul (m : ℝ))).pow_const 2).div
        (((hp_meas j).comp_aemeasurable (hθ_meas m)).const_mul (m : ℝ))
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ p₀ j / 2)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hg_lim hstat_aem fun ε hε ↦ ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hr_conv δ_min ((Finset.lt_inf'_iff _).mpr fun j _ ↦ half_pos (hp_pos j)))
  filter_upwards [eventually_ge_atTop 1] with m hm1
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hpeq : pearsonChiSquaredStat m (N_cnt m ω) (fun j ↦ pCell (θ_hat m ω) j) =
      g (U_m m ω, r_m m ω) := by
    rw [pearsonChiSquaredStat_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_pos : p₀ j / 2 < pCell (θ_hat m ω) j := by
      have h1 := PiLp.norm_apply_le (r_m m ω - p_fun θ₀) j
      have hlt' : ‖r_m m ω - p_fun θ₀‖ < δ_min := (dist_eq_norm (r_m m ω) (p_fun θ₀)).symm ▸ hlt
      dsimp only [r_m, p_fun, p₀] at h1 hlt'
      have hj_abs : |pCell (θ_hat m ω) j - p₀ j| < δ_min := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans_lt hlt'
      linarith [Finset.inf'_le (fun j' : Fin K ↦ p₀ j' / 2) (Finset.mem_univ j),
        (abs_lt.mp hj_abs).1]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; dsimp only [U_m, r_m, p_fun, p₀]
    rw [max_eq_right hj_pos.le, div_pow, Real.sq_sqrt (mul_nonneg hm_pos.le (hp_pos j).le)]
    field_simp [hm_pos.ne', (hp_pos j).ne', (lt_trans (half_pos (hp_pos j)) hj_pos).ne']
  rw [hpeq, dist_self] at hω; exact not_le_of_gt hε hω

private lemma tendstoInDistribution_plugInResidual_grouped {K p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    (hp_meas : ∀ j, Measurable (fun θ ↦ pCell θ j)) (hp_pos : ∀ j, 0 < pCell θ₀ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ pCell θ j) θ₀)
    (hI : (groupedFisherMatrix pCell θ₀).PosDef)
    {C : Fin K → Set ℝ} (hC_meas : ∀ j, MeasurableSet (C j))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {Q : Measure ℝ} (hQ_eq : ∀ j, Q.real (C j) = pCell θ₀ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) Q P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      (groupedFisherMatrix pCell θ₀)⁻¹.toEuclideanLin
        ((groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin
          (standardizedCellResidual m (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            (pCell θ₀)))‖}) atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ WithLp.toLp 2 fun j : Fin K ↦
        ((({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) /
          √((m : ℝ) * pCell θ₀ j))
        atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
        (multivariateGaussian 0 (1 - Matrix.vecMulVec (fun j ↦ √(pCell θ₀ j))
          (fun j ↦ √(pCell θ₀ j)) - groupedScoreMatrix pCell θ₀ *
            (groupedFisherMatrix pCell θ₀)⁻¹ * (groupedScoreMatrix pCell θ₀).transpose)) := by
  classical
  let B := groupedScoreMatrix pCell θ₀; let I_grp := groupedFisherMatrix pCell θ₀
  let q : Fin K → ℝ := fun j ↦ √(pCell θ₀ j); let Q₀ := Matrix.vecMulVec q q
  let P_B := B * I_grp⁻¹ * B.transpose; let M := 1 - Q₀ - P_B
  obtain ⟨h1Q₀_symm, h1Q₀_idem, _, _, hconj, _⟩ :=
    groupedProjection_identities hU hθ₀ hp_pos hp_sum hp_diff hI
  let N_cnt (m : ℕ) (ω : Ω) (j : Fin K) : ℕ := ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard
  let Z_m (m : ℕ) (ω : Ω) := standardizedCellResidual m (N_cnt m ω) (pCell θ₀)
  have hZ_clt : TendstoInDistribution Z_m atTop id (fun _ ↦ P) (multivariateGaussian 0 (1 - Q₀)) :=
    tendstoInDistribution_standardizedCellResidual hC_meas hC_disj hp_pos hQ_eq hind hX
  let L_IB : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ I_grp⁻¹.toEuclideanLin (B.transpose.toEuclideanLin z)
  have hu_clt : TendstoInDistribution (fun (m : ℕ) ω ↦ (m : ℝ).sqrt • (θ_hat m ω - θ₀)) atTop
      L_IB (fun _ ↦ P) (multivariateGaussian 0 (1 - Q₀)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge (TendstoInDistribution.continuous_comp
      (g := L_IB) ((LinearMap.continuous_of_finiteDimensional _).comp
        (LinearMap.continuous_of_finiteDimensional _)) hZ_clt)
      (fun m ↦ ((hθ_meas m).sub_const θ₀).const_smul (m : ℝ).sqrt) fun ε hε ↦ ?_
    simpa only [Real.dist_eq, dist_eq_norm, norm_sub_rev, Function.comp_apply] using hbah ε hε
  let L_PB : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun z ↦ (1 - P_B).toEuclideanLin z
  have hA_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 - Q₀)).map L_PB =
      multivariateGaussian 0 M := by
    have hm := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
      (posSemidef_of_isSymm_idempotent h1Q₀_symm h1Q₀_idem) (1 - P_B) 0
    dsimp only [L_PB, Q₀, P_B, M, B, I_grp, q] at hm hconj ⊢
    simpa only [map_zero, add_zero, hconj] using hm
  have hA_clt : TendstoInDistribution (fun m ω ↦ L_PB (Z_m m ω)) atTop
      (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (multivariateGaussian 0 M) :=
    (tendstoInDistribution_congr_target_law (TendstoInDistribution.continuous_comp (g := L_PB)
      (LinearMap.continuous_of_finiteDimensional _) hZ_clt).aemeasurable_limit aemeasurable_id
      (by simpa [Function.comp_def] using hA_map)).mp
      (TendstoInDistribution.continuous_comp (g := L_PB)
        (LinearMap.continuous_of_finiteDimensional _) hZ_clt)
  have hV_def (m : ℕ) (_ : 1 ≤ m) (ω : Ω) (j : Fin K) : (L_PB (Z_m m ω)).ofLp j =
      ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell θ₀ j) / √((m : ℝ) * pCell θ₀ j) -
        (√(pCell θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (L_IB (Z_m m ω)) := by
    dsimp only [L_PB]
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec,
      ← groupedScoreMatrix_toEuclideanLin_apply]
    simp [Z_m, standardizedCellResidual_apply, P_B, L_IB, B, I_grp, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hU_aem (m : ℕ) : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun j : Fin K ↦
      ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell (θ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j)) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ ((measurable_from_nat.comp_aemeasurable
        (aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas j) m)).sub
          (((hp_meas j).comp_aemeasurable (hθ_meas m)).const_mul (m : ℝ))).div_const _)
  refine ⟨fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hu_clt hδ,
    tendstoInDistribution_of_tendsto_measure_dist_ge hA_clt hU_aem fun _ hε ↦
      tendsto_measureReal_plugInResidual_sub_lin hp_pos hp_diff hV_def hu_clt hbah hε⟩

/-- **Fisher–Cramér $\chi^2_{K - 1 - p}$ theorem for grouped MLEs**: for $p + 1 \le K$, an open
neighborhood $U \ni \theta_0$, a measurable cell-probability map
$p : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;p) \to \mathrm{Fin}\;K \to \mathbb{R}$
positive at $\theta_0$, summing to $1$ on $U$, differentiable at $\theta_0$ with positive-definite
grouped Fisher information matrix $I_{\mathrm{grp}}$, a measurable partition $C$ with
$Q.\mathrm{real}(C_j) = p(\theta_0)_j$, i.i.d. $X_k \sim Q$, and any estimator sequence
$\hat{\theta}_m$ satisfying the grouped score Bahadur expansion
$\sqrt{m}(\hat{\theta}_m - \theta_0) - I_{\mathrm{grp}}^{-1} B^{\mathsf{T}} Z_m \xrightarrow{P} 0$,
the plugged-in Pearson statistic converges in distribution to
`chiSquaredMeasure ((K : ℝ) - 1 - p)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_groupedMLE
    {K p : ℕ} (hpK : p + 1 ≤ K)
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    (hp_meas : ∀ j, Measurable (fun θ ↦ pCell θ j)) (hp_pos : ∀ j, 0 < pCell θ₀ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ pCell θ j) θ₀)
    (hI : (groupedFisherMatrix pCell θ₀).PosDef)
    {C : Fin K → Set ℝ} (hC_meas : ∀ j, MeasurableSet (C j))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {Q : Measure ℝ} (hQ_eq : ∀ j, Q.real (C j) = pCell θ₀ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) Q P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      (groupedFisherMatrix pCell θ₀)⁻¹.toEuclideanLin
        ((groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin
          (standardizedCellResidual m (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            (pCell θ₀)))‖}) atTop (𝓝 0)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((K : ℝ) - 1 - p)) :=
      isProbabilityMeasure_chiSquaredMeasure (by linarith [(by exact_mod_cast hpK : (p : ℝ) + 1 ≤
        K)])
    TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
        (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (θ_hat m ω) j))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure ((K : ℝ) - 1 - p)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((K : ℝ) - 1 - p)) :=
    isProbabilityMeasure_chiSquaredMeasure (by linarith [(by exact_mod_cast hpK : (p : ℝ) + 1 ≤ K)])
  obtain ⟨_, _, hM_symm, hM_idem, _, htr_M⟩ :=
    groupedProjection_identities hU hθ₀ hp_pos hp_sum hp_diff hI
  obtain ⟨hcons, hU_clt⟩ := tendstoInDistribution_plugInResidual_grouped hU hθ₀ hp_meas hp_pos
    hp_sum hp_diff hI hC_meas hC_disj hQ_eq hind hX hθ_meas hbah
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
      (1 - Matrix.vecMulVec (fun j ↦ √(pCell θ₀ j)) (fun j ↦ √(pCell θ₀ j)) -
        groupedScoreMatrix pCell θ₀ * (groupedFisherMatrix pCell θ₀)⁻¹ *
          (groupedScoreMatrix pCell θ₀).transpose)).map (fun z ↦ ‖z‖ ^ 2) =
      chiSquaredMeasure ((K : ℝ) - 1 - p) := by
    rw [map_norm_sq_multivariateGaussian_of_isSymm_idempotent hM_symm hM_idem]
    congr 1; simpa [Fintype.card_fin] using htr_M
  exact (tendstoInDistribution_congr_target_law (by fun_prop) aemeasurable_id
    (by simpa [Measure.map_id] using hlaw)).mp
    (tendstoInDistribution_pearsonChiSquaredStat_of_plugInResidual (by omega) hp_meas hp_pos
      (fun j ↦ (hp_diff j).continuousAt) (fun m j ↦ aemeasurable_ncard_cell
        (fun k ↦ (hX k).aemeasurable) (hC_meas j) m) hθ_meas hcons hU_clt)

private lemma integral_count_fin {K : ℕ} (g : Fin K → ℝ) :
    ∫ j : Fin K, g j ∂Measure.count = ∑ j : Fin K, g j := by
  have _ : IsFiniteMeasure (Measure.count : Measure (Fin K)) := ⟨by
    rw [← Finset.coe_univ, Measure.count_apply_finset]; exact ENNReal.natCast_lt_top _⟩
  rw [integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma parametricDensityMeasure_count_singleton {K p : ℕ}
    (pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (j : Fin K) :
    parametricDensityMeasure Measure.count (fun k η ↦ pCell η k) θ {j} =
      ENNReal.ofReal (pCell θ j) := by
  rw [parametricDensityMeasure_def, withDensity_apply _ (measurableSet_singleton j),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

private lemma integral_parametricDensityMeasure_count {K p : ℕ}
    (pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (hp_nn : ∀ j, 0 ≤ pCell θ j) (g : Fin K → ℝ) :
    ∫ j : Fin K, g j ∂parametricDensityMeasure Measure.count (fun k η ↦ pCell η k) θ =
      ∑ j : Fin K, pCell θ j * g j := by
  have _ : IsFiniteMeasure (parametricDensityMeasure Measure.count (fun k η ↦ pCell η k) θ) := ⟨by
    rw [show (Set.univ : Set (Fin K)) = ⋃ j ∈ (Finset.univ : Finset (Fin K)), ({j} : Set (Fin K))
      by ext x; simp, measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun _ _ ↦ measurableSet_singleton _)]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ by
      rw [parametricDensityMeasure_count_singleton]; exact ENNReal.ofReal_lt_top⟩
  rw [integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Measure.real_def, parametricDensityMeasure_count_singleton, ENNReal.toReal_ofReal (hp_nn j),
      smul_eq_mul]

private lemma groupedFisherMatrix_eq_densityFisherMatrix {K p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) (pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ)
    (hp_pos : ∀ j, 0 < pCell θ₀ j) (hc2 : ∀ j, ContDiffOn ℝ 2 (fun θ ↦ pCell θ j) U) :
    densityFisherMatrix Measure.count (fun j θ ↦ pCell θ j) θ₀ = groupedFisherMatrix pCell θ₀ := by
  ext a b; rw [densityFisherMatrix_apply, groupedFisherMatrix_apply,
    integral_parametricDensityMeasure_count pCell θ₀ (fun j ↦ (hp_pos j).le)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd := ((hc2 j).contDiffAt (hU.mem_nhds hθ₀)).differentiableAt (by decide)
  rw [singleScoreVec_ofLp_eq_div (hp_pos j) hd a, singleScoreVec_ofLp_eq_div (hp_pos j) hd b,
    groupedScoreMatrix_apply, groupedScoreMatrix_apply]
  field_simp [(hp_pos j).ne', (Real.sqrt_pos.mpr (hp_pos j)).ne']; rw [Real.sq_sqrt (hp_pos j).le]
  ring

private lemma local_lipschitz_of_contDiffOn_one {ι : Type*} [Fintype ι]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ ι}
    {r₀ : ℝ} (hsub : Metric.closedBall θ₀ r₀ ⊆ U) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffOn ℝ 1 h U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Metric.closedBall θ₀ r₀, |h θ - h θ₀| ≤ C * ‖θ - θ₀‖ := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall θ₀ r₀).exists_bound_of_continuousOn
    (((hh.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).norm)
  refine ⟨max C₀ 0, le_max_right _ _, fun θ hθ ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall θ₀ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ ((hh.differentiableOn (by decide)).differentiableAt
        (hU.mem_nhds (hsub hx))).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ (le_abs_self _).trans ((hC₀ x hx).trans (le_max_left _ _)))
      (Metric.mem_closedBall_self (le_trans (norm_nonneg (θ - θ₀))
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ))) hθ

/-- **Grouped multinomial Cramér–Lehmann regularity**: for $C^3$ strictly positive cell
probabilities summing to $1$ on an open set $U \ni \theta_0$ with positive-definite
`Statistics.groupedFisherMatrix`, the discrete family `fun j θ ↦ pCell θ j` on `Fin K` satisfies
`ProbabilityTheory.IsCramerRegularDensity Measure.count U Set.univ`. -/
theorem isCramerRegularDensity_groupedMultinomial {K p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    (hp_pos : ∀ θ ∈ U, ∀ j : Fin K, 0 < pCell θ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hc3 : ∀ j : Fin K, ContDiffOn ℝ 3 (fun θ ↦ pCell θ j) U)
    (hI : (groupedFisherMatrix pCell θ₀).PosDef) :
    IsCramerRegularDensity Measure.count U Set.univ (fun j θ ↦ pCell θ j) θ₀ := by
  let f : Fin K → EuclideanSpace ℝ (Fin p) → ℝ := fun j θ ↦ pCell θ j
  have hc2 (j : Fin K) : ContDiffOn ℝ 2 (fun θ ↦ pCell θ j) U := (hc3 j).of_le (by decide)
  have hp₀_pos (j : Fin K) := hp_pos θ₀ hθ₀ j
  let P₀ := parametricDensityMeasure Measure.count f θ₀
  have _ : IsProbabilityMeasure P₀ := ⟨by
    rw [show P₀ = parametricDensityMeasure Measure.count f θ₀ from rfl,
      parametricDensityMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Eventually.of_forall fun j ↦ (hp₀_pos j).le), integral_count_fin, hp_sum θ₀ hθ₀,
      ENNReal.ofReal_one]⟩
  have hP₀_int (g : Fin K → ℝ) : ∫ j, g j ∂P₀ = ∑ j : Fin K, pCell θ₀ j * g j :=
    integral_parametricDensityMeasure_count pCell θ₀ (fun j ↦ (hp₀_pos j).le) g
  have hlog3 (j : Fin K) : ContDiffOn ℝ 3 (singleLogLik f j) U := by
    rw [singleLogLik_def]; exact (hc3 j).log fun θ hθ ↦ (hp_pos θ hθ j).ne'
  have hsc_mean (a : Fin p) : ∫ j, (singleScoreVec f j θ₀).ofLp a ∂P₀ = 0 := by
    rw [hP₀_int]; simp_rw [show ∀ j, pCell θ₀ j * (singleScoreVec f j θ₀).ofLp a =
        fderiv ℝ (f j) θ₀ (EuclideanSpace.single a 1) from fun j ↦ by
      rw [singleScoreVec_ofLp_eq_div (hp₀_pos j)
        (((hc2 j).contDiffAt (hU.mem_nhds hθ₀)).differentiableAt (by decide)) a,
        mul_div_cancel₀ _ (hp₀_pos j).ne']]
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
      (fderiv_sum_eq_zero_of_const_on_open hU hθ₀ hp_sum fun j ↦
        ((hc2 j).contDiffAt (hU.mem_nhds hθ₀)).differentiableAt (by decide))
  have hbartlett (a b : Fin p) :
      densityFisherMatrix Measure.count f θ₀ a b = -∫ j, singleHessianMat f j θ₀ a b ∂P₀ := by
    rw [hP₀_int, densityFisherMatrix_apply, hP₀_int]
    have hsum_score : (fun η ↦ ∑ j : Fin K, fderiv ℝ (f j) η (EuclideanSpace.single b 1)) =ᶠ[𝓝 θ₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hθ₀] with η hη
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single b 1)) (fderiv_sum_eq_zero_of_const_on_open hU hη hp_sum fun j ↦
          ((hc2 j).contDiffAt (hU.mem_nhds hη)).differentiableAt (by decide))
    have hsum_d2 : ∑ j : Fin K, fderiv ℝ (fun η ↦ fderiv ℝ (f j) η (EuclideanSpace.single b 1)) θ₀
        (EuclideanSpace.single a 1) = 0 := by
      have hfd : fderiv ℝ (fun η ↦ ∑ j : Fin K, fderiv ℝ (f j) η (EuclideanSpace.single b 1)) θ₀ =
          0 := by rw [hsum_score.fderiv_eq]; simp
      have hsum_eq := fderiv_fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((hc2 j).contDiffAt (hU.mem_nhds hθ₀)).hasFDerivAt_fderiv_apply le_rfl
          (EuclideanSpace.single b 1)).differentiableAt
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single a 1)) (hsum_eq.symm.trans hfd)
    have hterm (j : Fin K) :
        pCell θ₀ j * ((singleScoreVec f j θ₀).ofLp a * (singleScoreVec f j θ₀).ofLp b) =
          fderiv ℝ (fun η ↦ fderiv ℝ (f j) η (EuclideanSpace.single b 1)) θ₀
            (EuclideanSpace.single a 1) - pCell θ₀ j * singleHessianMat f j θ₀ a b := by
      have hc2j := (hc2 j).contDiffAt (hU.mem_nhds hθ₀)
      rw [singleHessianMat_apply_eq_sub (hp₀_pos j) hc2j a b,
        singleScoreVec_ofLp_eq_div (hp₀_pos j) (hc2j.differentiableAt (by decide)) a,
        singleScoreVec_ofLp_eq_div (hp₀_pos j) (hc2j.differentiableAt (by decide)) b]
      change pCell θ₀ j * (_ * _) = _ - pCell θ₀ j * (_ / pCell θ₀ j - _)
      field_simp [(hp₀_pos j).ne']; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, hsum_d2, zero_sub]
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  have hr₀_sub := (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_ball
  have hhess1 (j : Fin K) (a b : Fin p)
    : ContDiffOn ℝ 1 (fun θ ↦ singleHessianMat f j θ a b) U := by
    have h2 : ContDiffOn ℝ 2 (fun η ↦ (singleScoreVec f j η).ofLp b) U := by
      simpa [singleScoreVec_ofLp] using ((hlog3 j).fderiv_of_isOpen hU (by decide)).clm_apply
        (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : EuclideanSpace ℝ (Fin p) ↦
          EuclideanSpace.single b (1 : ℝ)) U)
    simpa [singleHessianMat_apply] using (h2.fderiv_of_isOpen hU (by decide)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin p) ↦
        EuclideanSpace.single a (1 : ℝ)) U)
  choose C hC_nn hC_le using fun j a b ↦ local_lipschitz_of_contDiffOn_one hU hr₀_sub (hhess1 j a b)
  let M₀ : ℝ := ∑ j : Fin K, ∑ a : Fin p, ∑ b : Fin p, C j a b
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hC_nn j a b
  rw [isCramerRegularDensity_iff]
  refine ⟨hU, hθ₀, MeasurableSet.univ, fun θ hθ ↦ ⟨measurable_of_countable _,
      fun j _ ↦ hp_pos θ hθ j, fun j hj ↦ absurd (mem_univ j) hj, ?_⟩,
    fun j _ ↦ (hlog3 j).of_le (by decide), fun θ _ ↦ ⟨fun _ ↦ measurable_of_countable _,
      fun _ _ ↦ measurable_of_countable _⟩,
    fun a ↦ ⟨by
      let sc : Fin K → ℝ := fun j ↦ (singleScoreVec f j θ₀).ofLp a
      exact MemLp.of_bound (measurable_of_countable sc).aestronglyMeasurable (∑ j : Fin K, ‖sc j‖)
        (.of_forall fun j ↦ show ‖sc j‖ ≤ ∑ j', ‖sc j'‖ from
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)), hsc_mean a⟩,
    ⟨fun a b ↦ ⟨Integrable.of_finite, hbartlett a b⟩,
      by rwa [groupedFisherMatrix_eq_densityFisherMatrix hU hθ₀ pCell hp₀_pos hc2]⟩,
    ⟨r₀ / 2, half_pos hr₀_pos, hr₀_sub, fun _ ↦ M₀, measurable_const, integrable_const _,
      fun _ ↦ hM₀_nn, fun j _ θ hθ a b ↦ (hC_le j a b θ hθ).trans ?_⟩⟩
  · rw [integral_count_fin]; exact hp_sum θ hθ
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (fun b' _ ↦ hC_nn j a b') (Finset.mem_univ b)).trans
      ((Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hC_nn j a' b')
        (Finset.mem_univ a)).trans (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun a' _ ↦
        Finset.sum_nonneg fun b' _ ↦ hC_nn j' a' b') (Finset.mem_univ j)))

private noncomputable def partitionBinIndex {K : ℕ} (C : Fin K → Set ℝ)
    (hC_union : (⋃ j, C j) = Set.univ) (x : ℝ) : Fin K :=
  Classical.choose (Set.mem_iUnion.mp (hC_union.symm ▸ Set.mem_univ x))

private lemma partitionBinIndex_eq_iff {K : ℕ} {C : Fin K → Set ℝ}
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_union : (⋃ j, C j) = Set.univ) (x : ℝ) (j : Fin K) :
    partitionBinIndex C hC_union x = j ↔ x ∈ C j := by
  have hmem := Classical.choose_spec (Set.mem_iUnion.mp (hC_union.symm ▸ Set.mem_univ x))
  refine ⟨fun h ↦ h ▸ hmem, fun hx ↦ ?_⟩
  by_contra hne; exact Set.disjoint_left.mp (hC_disj hne) hmem hx

private lemma partitionBinIndex_preimage {K : ℕ} {C : Fin K → Set ℝ}
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_union : (⋃ j, C j) = Set.univ) (s : Set (Fin K)) :
    partitionBinIndex C hC_union ⁻¹' s = ⋃ j ∈ s, C j := by
  ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨_, hx, (partitionBinIndex_eq_iff hC_disj hC_union x _).mp rfl⟩,
    fun ⟨j, hj, hxj⟩ ↦ (partitionBinIndex_eq_iff hC_disj hC_union x j).mpr hxj ▸ hj⟩

private lemma measurable_partitionBinIndex {K : ℕ} {C : Fin K → Set ℝ}
    (hC_meas : ∀ j, MeasurableSet (C j)) (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_union : (⋃ j, C j) = Set.univ) : Measurable (partitionBinIndex C hC_union) := fun s _ ↦ by
  rw [partitionBinIndex_preimage hC_disj hC_union s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ hC_meas j

private lemma hasLaw_partitionBinIndex {K p : ℕ} {C : Fin K → Set ℝ}
    (hC_meas : ∀ j, MeasurableSet (C j)) (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_union : (⋃ j, C j) = Set.univ) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hQ_eq : ∀ j, Q.real (C j) = pCell θ₀ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X Q P) :
    HasLaw (fun ω ↦ partitionBinIndex C hC_union (X ω))
      (parametricDensityMeasure Measure.count (fun j θ ↦ pCell θ j) θ₀) P := by
  classical
  have hbin := measurable_partitionBinIndex hC_meas hC_disj hC_union
  refine ⟨hbin.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [show (fun ω ↦ partitionBinIndex C hC_union (X ω)) = partitionBinIndex C hC_union ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hbin.aemeasurable hX.aemeasurable, hX.map_eq]
  ext s _; let fs : Finset (Fin K) := Finset.univ.filter (· ∈ s)
  rw [Measure.map_apply hbin MeasurableSet.of_discrete,
    partitionBinIndex_preimage hC_disj hC_union s,
    show (⋃ j ∈ s, C j) = ⋃ j ∈ fs, C j from by ext x; simp [fs],
    measure_biUnion_finset (fun i _ j _ hij ↦ hC_disj hij) (fun j _ ↦ hC_meas j),
    show s = ⋃ j ∈ fs, ({j} : Set (Fin K)) by ext x; simp [fs],
    measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [parametricDensityMeasure_count_singleton, ← hQ_eq j, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top Q _)]

private lemma sum_bin_fiberwise {K : ℕ} {C : Fin K → Set ℝ}
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hC_union : (⋃ j, C j) = Set.univ)
    {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (g : Fin K → ℝ) :
    ∑ k : Fin m, g (partitionBinIndex C hC_union (X k.val ω)) =
      ∑ j : Fin K, (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) * g j := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m))
    (fun k ↦ partitionBinIndex C hC_union (X k.val ω))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 2; rw [show ({k : Fin m | X k ω ∈ C j} : Set (Fin m)) =
    ↑(Finset.univ.filter fun k : Fin m ↦ partitionBinIndex C hC_union (X k.val ω) = j) by
      ext k; simp [partitionBinIndex_eq_iff hC_disj hC_union], Set.ncard_coe_finset]

private lemma normalizedScoreSum_bin_eq_grouped {K p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} (hp_pos : ∀ j, 0 < pCell θ₀ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hp_diff : ∀ j, DifferentiableAt ℝ (fun θ ↦ pCell θ j) θ₀)
    {C : Fin K → Set ℝ} (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_union : (⋃ j, C j) = Set.univ) {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (ω : Ω) :
    normalizedScoreSum (fun j θ' ↦ pCell θ' j)
        (fun k ω' ↦ partitionBinIndex C hC_union (X k ω')) θ₀ m ω =
      (groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin (standardizedCellResidual m
        (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (pCell θ₀)) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsm := (Real.sqrt_pos.mpr hm_pos).ne'
  ext a; rw [normalizedScoreSum_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have hsum_f : ∑ k : Fin m, (singleScoreVec (fun j θ' ↦ pCell θ' j)
      (partitionBinIndex C hC_union (X k.val ω)) θ₀).ofLp a =
      ∑ j : Fin K, (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) *
        (fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (EuclideanSpace.single a 1) / pCell θ₀ j) := by
    rw [Finset.sum_congr rfl fun k _ ↦ singleScoreVec_ofLp_eq_div (hp_pos _) (hp_diff _) a]
    exact sum_bin_fiberwise hC_disj hC_union X m ω fun j ↦
      fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (EuclideanSpace.single a 1) / pCell θ₀ j
  have hsum_zero : ∑ j : Fin K, fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (EuclideanSpace.single a 1) =
    0 := by
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
      (fderiv_sum_eq_zero_of_const_on_open hU hθ₀ hp_sum hp_diff)
  have hrhs : ∑ j : Fin K, (groupedScoreMatrix pCell θ₀).transpose a j *
      (standardizedCellResidual m (fun j' ↦ ({k : Fin m | X k ω ∈ C j'} : Set (Fin m)).ncard)
        (pCell θ₀)).ofLp j = ((m : ℝ).sqrt)⁻¹ * ∑ j : Fin K,
        ((({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) - (m : ℝ) * pCell θ₀ j) *
          (fderiv ℝ (fun θ ↦ pCell θ j) θ₀ (EuclideanSpace.single a 1) / pCell θ₀ j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, groupedScoreMatrix_apply, standardizedCellResidual_apply,
      Real.sqrt_mul hm_pos.le]
    field_simp [hsm, (Real.sqrt_pos.mpr (hp_pos j)).ne', (hp_pos j).ne']
    rw [Real.sq_sqrt (hp_pos j).le]; ring
  rw [hsum_f, hrhs]; congr 1
  rw [← sub_zero (∑ j : Fin K, _ * _), ← mul_zero (m : ℝ), ← hsum_zero, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [(hp_pos j).ne']

/-- **Fisher–Cramér $\chi^2_{K - 1 - p}$ theorem for consistent grouped score roots**: when
`pCell` is $C^3$ and positive on `U` summing to `1` with positive-definite
`Statistics.groupedFisherMatrix`, any measurable consistent root sequence `θ_hat` of the grouped
multinomial likelihood equations satisfies the grouped score Bahadur expansion and converges in
distribution to `chiSquaredMeasure ((K : ℝ) - 1 - p)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_groupedScoreRoot
    {K p : ℕ} (hpK : p + 1 ≤ K)
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    (hp_meas : ∀ j, Measurable (fun θ ↦ pCell θ j))
    (hp_pos : ∀ θ ∈ U, ∀ j : Fin K, 0 < pCell θ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hc3 : ∀ j : Fin K, ContDiffOn ℝ 3 (fun θ ↦ pCell θ j) U)
    (hI : (groupedFisherMatrix pCell θ₀).PosDef)
    {C : Fin K → Set ℝ} (hC_meas : ∀ j, MeasurableSet (C j))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hC_union : (⋃ j, C j) = Set.univ)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ_eq : ∀ j, Q.real (C j) = pCell θ₀ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) Q P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    (hscore : Tendsto (fun m : ℕ ↦ P.real {ω | fderiv ℝ (fun θ ↦ ∑ j : Fin K,
      (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) * Real.log (pCell θ j))
      (θ_hat m ω) ≠ 0}) atTop (𝓝 0)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((K : ℝ) - 1 - p)) :=
      isProbabilityMeasure_chiSquaredMeasure (by linarith [(by exact_mod_cast hpK : (p : ℝ) + 1 ≤
        K)])
    TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
        (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (θ_hat m ω) j))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure ((K : ℝ) - 1 - p)) := by
  let f : Fin K → EuclideanSpace ℝ (Fin p) → ℝ := fun j θ ↦ pCell θ j
  have hc2 (j : Fin K) : ContDiffOn ℝ 2 (fun θ ↦ pCell θ j) U := (hc3 j).of_le (by decide)
  have hp₀_pos (j : Fin K) := hp_pos θ₀ hθ₀ j
  have hp_diff (j : Fin K) := ((hc2 j).contDiffAt (hU.mem_nhds hθ₀)).differentiableAt (by decide)
  have hreg := isCramerRegularDensity_groupedMultinomial hU hθ₀ hp_pos hp_sum hc3 hI
  let bin := partitionBinIndex C hC_union; let Y : ℕ → Ω → Fin K := fun k ω ↦ bin (X k ω)
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ ↦ bin) (fun _ ↦ measurable_partitionBinIndex hC_meas hC_disj hC_union)
  have hY_law (k : ℕ) : HasLaw (Y k) (parametricDensityMeasure Measure.count f θ₀) P :=
    hasLaw_partitionBinIndex hC_meas hC_disj hC_union hQ_eq (hX k)
  have hscore_iid : Tendsto (fun m ↦ P.real {ω |
      iidScoreVec f (fun i : Fin m ↦ Y i.val ω) (θ_hat m ω) ≠ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top P _)) hscore
    simp only [mem_ofPred_eq] at hω ⊢; intro hfd; apply hω; ext a; rw [iidScoreVec_ofLp]
    have hll_eq : iidLogLik f (fun i : Fin m ↦ Y i.val ω) = fun θ ↦ ∑ j : Fin K,
        (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) * Real.log (pCell θ j) :=
      funext fun θ ↦ by simpa [iidLogLik_apply, singleLogLik_apply] using
        (sum_bin_fiberwise hC_disj hC_union X m ω fun j ↦ Real.log (pCell θ j))
    rw [hll_eq, hfd]; simp
  have hfish := groupedFisherMatrix_eq_densityFisherMatrix hU hθ₀ pCell hp₀_pos hc2
  have hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt •
      (θ_hat m ω - θ₀) - (groupedFisherMatrix pCell θ₀)⁻¹.toEuclideanLin
        ((groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin
          (standardizedCellResidual m (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            (pCell θ₀)))‖}) atTop (𝓝 0) := by
    intro ε hε; refine (tendsto_measureReal_bahadur_remainder_iidScoreVec hreg hY_ind hY_law hcons
      hscore_iid hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1; congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [hfish, normalizedScoreSum_bin_eq_grouped hU hθ₀ hp₀_pos hp_sum hp_diff hC_disj hC_union
      X hm1 ω]
  exact tendstoInDistribution_pearsonChiSquaredStat_groupedMLE hpK hU hθ₀ hp_meas hp₀_pos hp_sum
    hp_diff hI hC_meas hC_disj hQ_eq hind hX hθ_meas hbah

private lemma grouped_slln_fin_sum {K p : ℕ}
    {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → Fin K}
    (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) (parametricDensityMeasure Measure.count (fun j θ ↦ pCell θ j) θ₀) P)
    (g : Fin K → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ i : Fin m, g (Y i.val ω)) / (m : ℝ)) atTop
      (𝓝 (∫ x, g x ∂parametricDensityMeasure Measure.count (fun j θ ↦ pCell θ j) θ₀)) := by
  let P₀ := parametricDensityMeasure Measure.count (fun j θ ↦ pCell θ j) θ₀
  have _ : IsFiniteMeasure P₀ := (show P.map (Y 0) = P₀ from (hY_law 0).map_eq) ▸ inferInstance
  have hint0 : Integrable (fun ω ↦ g (Y 0 ω)) P := (integrable_map_measure
    (measurable_of_countable g).aestronglyMeasurable (hY_law 0).aemeasurable).mp
    ((hY_law 0).map_eq.symm ▸ Integrable.of_finite)
  have hmeq : ∫ ω, g (Y 0 ω) ∂P = ∫ x, g x ∂P₀ := by
    rw [← integral_map (hY_law 0).aemeasurable (measurable_of_countable g).aestronglyMeasurable,
      (hY_law 0).map_eq]
  filter_upwards [strong_law_ae_real (fun n ω ↦ g (Y n ω)) hint0
    (fun _ _ hij ↦ (hY_ind.indepFun hij).comp (measurable_of_countable g)
      (measurable_of_countable g))
    fun n ↦ (IdentDistrib.mk (hY_law n).aemeasurable (hY_law 0).aemeasurable
      ((hY_law n).map_eq.trans (hY_law 0).map_eq.symm)).comp (measurable_of_countable g)]
    with ω hω
  rw [← hmeq]; exact hω.congr fun m ↦ by rw [← Fin.sum_univ_eq_sum_range]

/-- **Existence of strongly consistent grouped multinomial MLEs**: under $C^3$ positive cell
probabilities on $U \ni \theta_0$ with positive-definite `Statistics.groupedFisherMatrix`, there
exists a measurable sequence of estimators `θ_hat m : (Fin K → ℕ) → EuclideanSpace ℝ (Fin p)`
depending solely on the cell counts such that, for any binned i.i.d. sample `X`, `θ_hat m (N_m)`
converges almost surely to `θ₀`, eventually attains a local maximum of the grouped multinomial
log-likelihood and likelihood with vanishing score, and drives Pearson's statistic to
`chiSquaredMeasure ((K : ℝ) - 1 - p)`. -/
theorem exists_consistent_groupedMLE {K p : ℕ} (hpK : p + 1 ≤ K)
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hθ₀ : θ₀ ∈ U) {pCell : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    (hp_meas : ∀ j, Measurable (fun θ ↦ pCell θ j))
    (hp_pos : ∀ θ ∈ U, ∀ j : Fin K, 0 < pCell θ j)
    (hp_sum : ∀ θ ∈ U, ∑ j : Fin K, pCell θ j = 1)
    (hc3 : ∀ j : Fin K, ContDiffOn ℝ 3 (fun θ ↦ pCell θ j) U)
    (hI : (groupedFisherMatrix pCell θ₀).PosDef) :
    ∃ θ_hat : (m : ℕ) → (Fin K → ℕ) → EuclideanSpace ℝ (Fin p),
      (∀ m, Measurable (θ_hat m)) ∧
      ∀ {C : Fin K → Set ℝ} (_ : ∀ j, MeasurableSet (C j))
        (_ : Pairwise fun i j ↦ Disjoint (C i) (C j)) (_ : (⋃ j, C j) = Set.univ)
        {Q : Measure ℝ} [IsProbabilityMeasure Q] (_ : ∀ j, Q.real (C j) = pCell θ₀ j)
        {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (_ : iIndepFun X P) (_ : ∀ k, HasLaw (X k) Q P),
        (∀ᵐ ω ∂P,
          Tendsto (fun m : ℕ ↦ θ_hat m fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            atTop (𝓝 θ₀) ∧
          ∀ᶠ m : ℕ in atTop,
            θ_hat m (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) ∈ U ∧
            IsLocalMax (fun θ ↦ ∑ j : Fin K,
              (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) * Real.log (pCell θ j))
              (θ_hat m fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) ∧
            IsLocalMax (fun θ ↦ ∏ j : Fin K,
              pCell θ j ^ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
              (θ_hat m fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) ∧
            fderiv ℝ (fun θ ↦ ∑ j : Fin K,
              (({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard : ℝ) * Real.log (pCell θ j))
              (θ_hat m fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) = 0) ∧
        let _ : IsProbabilityMeasure (chiSquaredMeasure ((K : ℝ) - 1 - p)) :=
          isProbabilityMeasure_chiSquaredMeasure
            (by linarith [(by exact_mod_cast hpK : (p : ℝ) + 1 ≤ K)])
        TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
            (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            (fun j ↦ pCell (θ_hat m fun j' ↦
              ({k : Fin m | X k ω ∈ C j'} : Set (Fin m)).ncard) j))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure ((K : ℝ) - 1 - p)) := by
  classical
  let f : Fin K → EuclideanSpace ℝ (Fin p) → ℝ := fun j θ ↦ pCell θ j
  have hreg := isCramerRegularDensity_groupedMultinomial hU hθ₀ hp_pos hp_sum hc3 hI
  have hr := isCramerRegularDensity_iff.mp hreg
  let P₀ := parametricDensityMeasure Measure.count f θ₀
  let I₀ := densityFisherMatrix Measure.count f θ₀
  obtain ⟨lam, hlam_pos, hlam_le, _⟩ := hreg.exists_pos_mul_norm_le_fisher
  obtain ⟨r₀, hr₀_pos, hr₀_sub, M, _, hM_int, hM_nn, hM_lip⟩ := hr.2.2.2.2.2.2.2.2
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hr.2.1
  let CM := ∫ x, M x ∂P₀ + 1; let D := (Fintype.card (Fin p) : ℝ) ^ 2 + 1
  have hCM_pos : 0 < CM := add_pos_of_nonneg_of_pos (integral_nonneg hM_nn) zero_lt_one
  have hD_pos : 0 < D := by positivity
  let r₁ : ℝ := min r₀ (lam / (8 * D * CM)); have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  have hr₁_sub : Metric.closedBall θ₀ r₁ ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hr₀_sub
  let grpLogLik (N : Fin K → ℕ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
    ∑ j : Fin K, (N j : ℝ) * Real.log (pCell θ j)
  have hcont (N : Fin K → ℕ) : ContinuousOn (grpLogLik N) (Metric.closedBall θ₀ r₁) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.mul continuousOn_const
      (((hr.2.2.2.2.1 j (mem_univ j)).continuousOn.mono hr₁_sub).congr fun θ _ ↦
        (singleLogLik_apply f j θ).symm)
  choose θ_hat hθ_mem hθ_max using fun (_m : ℕ) (N : Fin K → ℕ) ↦
    (isCompact_closedBall θ₀ r₁).exists_isMaxOn ⟨θ₀,
      Metric.mem_closedBall_self hr₁_pos.le⟩ (hcont N)
  refine ⟨θ_hat, fun _ ↦ measurable_of_countable _, ?_⟩
  intro C hC_meas hC_disj hC_union Q _ hQ_eq Ω _ P _ X hind hX
  let bin := partitionBinIndex C hC_union; let Y : ℕ → Ω → Fin K := fun k ω ↦ bin (X k ω)
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ ↦ bin) (fun _ ↦ measurable_partitionBinIndex hC_meas hC_disj hC_union)
  have hY_law (k : ℕ) : HasLaw (Y k) P₀ P :=
    hasLaw_partitionBinIndex hC_meas hC_disj hC_union hQ_eq (hX k)
  let N_cnt (m : ℕ) (ω : Ω) (j : Fin K) : ℕ := ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard
  have hae : ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ ↦ θ_hat m (N_cnt m ω)) atTop (𝓝 θ₀) ∧ ∀ᶠ m : ℕ in atTop,
        θ_hat m (N_cnt m ω) ∈ U ∧ IsLocalMax (grpLogLik (N_cnt m ω)) (θ_hat m (N_cnt m ω)) ∧
        IsLocalMax (fun θ ↦ ∏ j : Fin K, pCell θ j ^ N_cnt m ω j) (θ_hat m (N_cnt m ω)) ∧
        fderiv ℝ (grpLogLik (N_cnt m ω)) (θ_hat m (N_cnt m ω)) = 0 := by
    filter_upwards [ae_all_iff.mpr fun a : Fin p ↦ (hr.2.2.2.2.2.2.1 a).2 ▸
        grouped_slln_fin_sum hY_ind hY_law (fun x ↦ (singleScoreVec f x θ₀).ofLp a),
      ae_all_iff.mpr fun a : Fin p ↦ ae_all_iff.mpr fun b : Fin p ↦
        (show ∫ x, singleHessianMat f x θ₀ a b ∂P₀ = -I₀ a b by
          linarith [(hr.2.2.2.2.2.2.2.1.1 a b).2]) ▸
          grouped_slln_fin_sum hY_ind hY_law (fun x ↦ singleHessianMat f x θ₀ a b),
      grouped_slln_fin_sum hY_ind hY_law M] with ω hω_sc hω_he hω_M
    let ym : (m : ℕ) → Fin m → Fin K := fun m i ↦ Y i.val ω
    let sm : ℕ → EuclideanSpace ℝ (Fin p) :=
      fun m ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, singleScoreVec f (ym m i) θ₀
    have hsm_tend : Tendsto (fun m ↦ ‖sm m‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun m ↦ ∑ a : Fin p, |(sm m).ofLp a|) (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) ?_
      · conv_lhs => rw [show sm m = ∑ a : Fin p, (sm m).ofLp a • EuclideanSpace.single a (1 : ℝ)
          from by ext b; simp [Pi.single_apply]]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ by
          simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs])
      · have ht := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) ↦ (hω_sc a).abs
        simp only [abs_zero, Finset.sum_const, nsmul_zero] at ht
        exact ht.congr fun m ↦ Finset.sum_congr rfl fun a _ ↦ by simp [sm, ym, div_eq_inv_mul,
          abs_mul]
    have hev_bd : ∀ᶠ m : ℕ in atTop, ‖θ_hat m (N_cnt m ω) - θ₀‖ ≤ (4 / lam) * ‖sm m‖ := by
      filter_upwards [eventually_ge_atTop 1, eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦
          (Metric.tendsto_nhds.mp (hω_he a b) (lam / (4 * D)) (by positivity)).mono fun m hm ↦ by
            simpa only [Real.dist_eq, sub_neg_eq_add] using hm,
        hω_M.eventually (gt_mem_nhds (show ∫ x, M x ∂P₀ < CM by dsimp only [CM]; linarith))] with
        m hm1 hm_he hm_M
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; let d := θ_hat m (N_cnt m ω) - θ₀
      have hd_r₁ : ‖d‖ ≤ r₁ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, d] using hθ_mem m (N_cnt m ω)
      have hll_eq (θ : EuclideanSpace ℝ (Fin p)) : iidLogLik f (ym m) θ =
        grpLogLik (N_cnt m ω) θ := by
        simpa [iidLogLik_apply, singleLogLik_apply, grpLogLik] using
          sum_bin_fiberwise hC_disj hC_union X m ω fun j ↦ Real.log (pCell θ j)
      have hmax_ll : iidLogLik f (ym m) θ₀ ≤ iidLogLik f (ym m) (θ₀ + d) := by
        rw [hll_eq, hll_eq, show θ₀ + d = θ_hat m (N_cnt m ω) by simp [d]]
        exact hθ_max m (N_cnt m ω) (Metric.mem_closedBall_self hr₁_pos.le)
      have hrem := (abs_le.mp <| abs_iidLogLik_sub_quad_le hr.1 hr₀_sub hm1
        (fun i ↦ hr.2.2.2.2.1 _ (mem_univ _)) (fun _ ↦ hM_nn _) (hd_r₁.trans (min_le_left _ _))
        (fun i ↦ hM_lip _ (mem_univ _)) (isSymm_densityFisherMatrix Measure.count f θ₀)
        (by positivity) (fun a b ↦ (hm_he a b).le)).2
      have hquad : (lam / 4) * ‖d‖ ^ 2 ≤ ‖sm m‖ * ‖d‖ := by
        have hD_le : (Fintype.card (Fin p) : ℝ) ^ 2 ≤ D := by dsimp only [D]; linarith
        have h1a : (1 / 2) * (Fintype.card (Fin p) : ℝ) ^ 2 * (lam / (4 * D)) ≤ lam / 8 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (by positivity))
            (by positivity)).trans_eq (by field_simp [hD_pos.ne']; ring)
        have h2a : (∑ i : Fin m, M (ym m i)) * (Fintype.card (Fin p) : ℝ) ^ 2 * ‖d‖ ≤
            (m : ℝ) * (lam / 8) :=
          (mul_le_mul (mul_le_mul (((div_le_iff₀ hm_pos).mp hm_M.le).trans_eq (mul_comm _ _))
            hD_le (by positivity) (by positivity)) (hd_r₁.trans (min_le_right _ _))
            (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hD_pos.ne', hCM_pos.ne'])
        have hinner_m : ⟪∑ i, singleScoreVec f (ym m i) θ₀, d⟫ ≤ (m : ℝ) * (‖sm m‖ * ‖d‖) := by
          rw [← smul_inv_smul₀ hm_pos.ne' (∑ i : Fin m, singleScoreVec f (ym m i) θ₀),
            real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ d) hm_pos.le
        have hlam_m :
            (m : ℝ) * ((lam / 2) * ‖d‖ ^ 2) ≤ (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫ :=
          (by ring : _ = (1 / 2) * (m : ℝ) * (lam * ‖d‖ ^ 2)).trans_le
            (mul_le_mul_of_nonneg_left (hlam_le d) (by positivity))
        dsimp only [I₀] at hlam_m
        change iidLogLik f (ym m) (θ₀ + d) - iidLogLik f (ym m) θ₀ - _ + _ ≤ _ at hrem
        have hmd := mul_nonneg hm_pos.le (sq_nonneg ‖d‖); have hd2 := sq_nonneg ‖d‖
        exact le_of_mul_le_mul_left (by nlinarith [hmd, hd2]) hm_pos
      rcases eq_or_ne ‖d‖ 0 with hd0 | hd0
      · rw [hd0]; positivity
      · exact ((le_div_iff₀' (by positivity : 0 < lam / 4)).mpr <| le_of_mul_le_mul_right
          (by linarith : (lam / 4) * ‖d‖ * ‖d‖ ≤ ‖sm m‖ * ‖d‖)
          (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0))).trans_eq (by ring)
    have htend_θ : Tendsto (fun m : ℕ ↦ θ_hat m (N_cnt m ω)) atTop (𝓝 θ₀) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        hev_bd (by simpa using hsm_tend.const_mul (4 / lam))
    refine ⟨htend_θ, ?_⟩
    filter_upwards [htend_θ.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))]
      with m hm_ball
    have hm_U : θ_hat m (N_cnt m ω) ∈ U := hr₁_sub (Metric.ball_subset_closedBall hm_ball)
    have hloc_ll : IsLocalMax (grpLogLik (N_cnt m ω)) (θ_hat m (N_cnt m ω)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm_ball) fun η hη ↦
        hθ_max m (N_cnt m ω) (Metric.ball_subset_closedBall hη)
    refine ⟨hm_U, hloc_ll, ?_, hloc_ll.fderiv_eq_zero⟩
    filter_upwards [hloc_ll, hU.mem_nhds hm_U] with η hη_le hη_U
    have hexp_eq (θ : EuclideanSpace ℝ (Fin p)) (hθU : θ ∈ U) :
        Real.exp (grpLogLik (N_cnt m ω) θ) = ∏ j : Fin K, pCell θ j ^ N_cnt m ω j := by
      dsimp only [grpLogLik]; rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_nat_mul, Real.exp_log (hp_pos θ hθU j)]
    rw [← hexp_eq η hη_U, ← hexp_eq (θ_hat m (N_cnt m ω)) hm_U]; exact Real.exp_le_exp.mpr hη_le
  have hN_aem (m : ℕ) : AEMeasurable (N_cnt m) P :=
    aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable)
      (hC_meas j) m
  have hθ_aem (m : ℕ) : AEMeasurable (fun ω ↦ θ_hat m (N_cnt m ω)) P :=
    (measurable_of_countable (θ_hat m)).comp_aemeasurable (hN_aem m)
  have hcons : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m (N_cnt m ω) - θ₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_aem (hae.mono fun _ h ↦ h.1) hδ
  have hscore : Tendsto (fun m : ℕ ↦ P.real {ω | fderiv ℝ (grpLogLik (N_cnt m ω))
      (θ_hat m (N_cnt m ω)) ≠ 0}) atTop (𝓝 0) := by
    let ind : ℕ → Ω → ℝ := fun m ω ↦ if fderiv ℝ (grpLogLik (N_cnt m ω)) (θ_hat m (N_cnt m ω)) = 0
      then 0 else 1
    have hind_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ind m ω) atTop (𝓝 0) := hae.mono fun ω ⟨_, hev⟩ ↦
      tendsto_const_nhds.congr' (hev.mono fun m ⟨_, _, _, hfd⟩ ↦
        (ite_eq_left_iff.mpr fun hne ↦ absurd hfd hne).symm)
    refine (tendsto_measureReal_norm_sub_ge_of_ae_tendsto (fun m ↦ ((measurable_of_countable
      fun N ↦ if fderiv ℝ (grpLogLik N) (θ_hat m N) = 0 then (0 : ℝ) else 1).comp_aemeasurable
      (hN_aem m))) hind_ae (by norm_num : (0 : ℝ) < 1 / 2)).congr fun m ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Function.comp_apply]
    split_ifs with h
    · simp [h]
    · simp [h]; norm_num
  exact ⟨hae, tendstoInDistribution_pearsonChiSquaredStat_groupedScoreRoot hpK hU hθ₀ hp_meas
    hp_pos hp_sum hc3 hI hC_meas hC_disj hC_union hQ_eq hind hX hθ_aem hcons hscore⟩

end FisherCramer

end Statistics

end
