module

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Principal Matrix Logarithm: Holomorphic Calculus, Scaling and Squaring, and Scaled DB

This module develops the holomorphic functional calculus characterization, convergent power series,
inverse scaling-and-squaring identities, and determinantal-scaled Denman–Beavers square-root
iteration for the canonical principal matrix logarithm `PaperLib.LieAlgebra.principalMatrixLog`.

1. **Holomorphic functional calculus bridge and uniqueness**: on matrices whose spectrum lies in
   `Complex.slitPlane`, `PaperLib.LieAlgebra.principalMatrixLog` agrees with the Riesz–Dunford
   functional calculus `PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log`, maps the
   spectrum via `Complex.log`, and has eigenvalues strictly inside the open strip
   `-π < Im(μ) < π`; conversely, any matrix `X` with `NormedSpace.exp X = A` and eigenvalues in
   `-π < Im(μ) ≤ π` equals `PaperLib.LieAlgebra.principalMatrixLog A` (Higham 2008, Theorem 1.27).
2. **Convergent power series on the spectral unit disk**: when `spectrum ℂ A ⊆ Metric.ball 0 1`
   (in particular when `spectralRadius ℂ A < 1`), `1 - A` has spectrum in `Complex.slitPlane`,
   and `-PaperLib.LieAlgebra.principalMatrixLog (1 - A)` and
   `PaperLib.LieAlgebra.principalMatrixLog (1 + A)` equal the convergent Mercator power series
   `∑' k, ((k + 1 : ℂ)⁻¹) • A ^ (k + 1)` and
   `∑' k, ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • A ^ (k + 1)` (Higham 2008, p. 273).
3. **Inverse scaling and squaring**: `NumericalAnalysis.principalMatrixRootPow2 A s` computes the
   principal `2^s`-th root
   `NormedSpace.exp (((2 : ℂ) ^ s)⁻¹ • PaperLib.LieAlgebra.principalMatrixLog A)`,
   contracts eigenvalue arguments into `(-π / 2^s, π / 2^s)`, and satisfies
   `PaperLib.LieAlgebra.principalMatrixLog A = (2 ^ s : ℂ) • PaperLib.LieAlgebra.principalMatrixLog`
   applied to any `2^s`-th root `R` of `A` with principal arguments.
4. **Scaled Denman–Beavers iteration**: `NumericalAnalysis.scaledDenmanBeaversStep` and
   `NumericalAnalysis.scaledDenmanBeaversSeq` formalize the determinantal-scaled Denman–Beavers
   coupled iteration (Higham 2008, Eq. 6.28), proving commutation preservation, the invariant
   `X_k = A * Y_k`, the fixed-point characterization `X ^ 2 = A`, and concrete `Fin 2` witnesses.

## Main declarations

- `LieAlgebra.principalMatrixLog_eq_holoCalc`, `LieAlgebra.spectrum_principalMatrixLog`,
  `LieAlgebra.eigenvalue_im_lt_pi_of_spectrum_slitPlane`,
  `LieAlgebra.principalMatrixLog_unique_of_exp`,
  `LieAlgebra.principalMatrixLog_unique_of_exp_spectrum`.
- `LieAlgebra.spectrum_one_sub_subset_slitPlane_of_ball`,
  `LieAlgebra.exp_principalMatrixLog_one_sub_of_ball`,
  `LieAlgebra.neg_principalMatrixLog_one_sub_eq_tsum`,
  `LieAlgebra.principalMatrixLog_one_add_eq_tsum`,
  `LieAlgebra.neg_principalMatrixLog_one_sub_eq_tsum_of_spectralRadius_lt_one`,
  `LieAlgebra.principalMatrixLog_one_add_eq_tsum_of_spectralRadius_lt_one`.
- `NumericalAnalysis.principalMatrixRootPow2`, `NumericalAnalysis.principalMatrixRootPow2_def`,
  `NumericalAnalysis.isUnit_principalMatrixRootPow2`,
  `NumericalAnalysis.principalMatrixRootPow2_zero`,
  `NumericalAnalysis.principalMatrixRootPow2_succ_sq`,
  `NumericalAnalysis.principalMatrixRootPow2_pow`,
  `NumericalAnalysis.spectrum_principalMatrixRootPow2`,
  `NumericalAnalysis.abs_arg_mem_spectrum_principalMatrixRootPow2_lt`,
  `NumericalAnalysis.spectrum_principalMatrixRootPow2_subset_slitPlane`,
  `NumericalAnalysis.principalMatrixLog_eq_two_pow_smul_principalMatrixRootPow2`,
  `NumericalAnalysis.principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_exp`,
  `NumericalAnalysis.principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_abs_arg_lt`.
- `NumericalAnalysis.scaledDenmanBeaversFactor`,
  `NumericalAnalysis.scaledDenmanBeaversFactor_def`,
  `NumericalAnalysis.scaledDenmanBeaversFactor_ne_zero`,
  `NumericalAnalysis.scaledDenmanBeaversStep`, `NumericalAnalysis.scaledDenmanBeaversStep_def`,
  `NumericalAnalysis.scaledDenmanBeaversStep_fst`, `NumericalAnalysis.scaledDenmanBeaversStep_snd`,
  `NumericalAnalysis.scaledDenmanBeaversSeq`, `NumericalAnalysis.scaledDenmanBeaversSeq_zero`,
  `NumericalAnalysis.scaledDenmanBeaversSeq_succ`,
  `NumericalAnalysis.scaledDenmanBeaversStep_commute`,
  `NumericalAnalysis.scaledDenmanBeaversStep_fst_eq`,
  `NumericalAnalysis.scaledDenmanBeaversStep_fst_mul_inv_snd`,
  `NumericalAnalysis.scaledDenmanBeaversSeq_invariant`,
  `NumericalAnalysis.scaledDenmanBeaversSeq_fst_mul_inv_snd`,
  `NumericalAnalysis.scaledDenmanBeaversStep_fixed_sq`,
  `NumericalAnalysis.scaledDenmanBeaversSeq_diagonal_four_one_witness`,
  `NumericalAnalysis.principalMatrixLog_branch_cut_sharpness_witness`.
-/

public section

open Filter Matrix Metric Set Topology

section SharedHelpers

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma differentiableOn_complex_log :
    DifferentiableOn ℂ Complex.log Complex.slitPlane :=
  fun _ hz ↦ (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt

private lemma mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' {A : Matrix m m ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) μ) :
    μ ∈ spectrum ℂ A := by
  have hmem : μ ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) :=
    hμ.mem_spectrum
  rwa [AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := m)) A] at hmem

private lemma hasEigenvalue_toLinAlgEquiv'_of_mem_spectrum {A : Matrix m m ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) :
    Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,
    AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := m)) A]
  exact hμ

private lemma holoCalc_univ_exp (L : Matrix m m ℂ) :
    PaperLib.Matrix.holoCalc Set.univ Complex.exp L = NormedSpace.exp L := by
  have hLR : spectrum ℂ L ⊆
      Metric.ball (0 : ℂ)
        (open scoped Matrix.Norms.L2Operator in ‖L‖ * ‖(1 : Matrix m m ℂ)‖ + 1) :=
    fun z hz ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hle := spectrum.norm_le_norm_mul_of_mem hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
  have hsum_scalar :
      ∀ z ∈ Metric.ball (0 : ℂ)
        (open scoped Matrix.Norms.L2Operator in ‖L‖ * ‖(1 : Matrix m m ℂ)‖ + 1),
        HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * z ^ k) (Complex.exp z) := fun z _ ↦ by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
  have hcalc : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • L ^ k)
      (PaperLib.Matrix.holoCalc Set.univ Complex.exp L) :=
    PaperLib.Matrix.holoCalc_hasSum_pow isOpen_univ (subset_univ _) hLR
      Complex.differentiable_exp.differentiableOn hsum_scalar
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • L ^ k) (NormedSpace.exp L) := by
    refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
    refine (Matrix.exp_series_hasSum_exp_apply L i j).congr_fun fun k ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]
    push_cast
    rfl
  exact hcalc.unique hexp

private lemma isUnit_neg_iff {M : Matrix m m ℂ} : IsUnit (-M) ↔ IsUnit M :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

private lemma isUnit_of_zero_notMem_spectrum {A : Matrix m m ℂ} (h0 : (0 : ℂ) ∉ spectrum ℂ A) :
    IsUnit A := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub,
    isUnit_neg_iff] at h0
  exact h0

private lemma mem_spectrum_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (L : Matrix m m ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (c • L) ↔ c⁻¹ * μ ∈ spectrum ℂ L := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have heq : μ • (1 : Matrix m m ℂ) - c • L = c • ((c⁻¹ * μ) • (1 : Matrix m m ℂ) - L) := by
    rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ hc)]

end SharedHelpers

/-! ### 1. Principal matrix logarithm holomorphic bridge and uniqueness -/

namespace LieAlgebra

open PaperLib.LieAlgebra

section SlitPlaneBridge

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- When every eigenvalue of `A` lies in the slit plane `ℂ \ ℝ≤0`, the Jordan–Chevalley principal
matrix logarithm `PaperLib.LieAlgebra.principalMatrixLog A` coincides with the Riesz–Dunford
holomorphic functional calculus `PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A`. -/
theorem principalMatrixLog_eq_holoCalc {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    principalMatrixLog A = PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A := by
  set L : Matrix m m ℂ := PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A
  have hcomp : PaperLib.Matrix.holoCalc Complex.slitPlane (Complex.exp ∘ Complex.log) A =
      PaperLib.Matrix.holoCalc Set.univ Complex.exp L :=
    (PaperLib.Matrix.holoCalc_comp Complex.isOpen_slitPlane isOpen_univ hA
      differentiableOn_complex_log (fun _ _ ↦ Set.mem_univ _)
      Complex.differentiable_exp.differentiableOn).2
  have hexp_log_id :
      PaperLib.Matrix.holoCalc Complex.slitPlane (Complex.exp ∘ Complex.log) A = A := by
    have hcongr : PaperLib.Matrix.holoCalc Complex.slitPlane (Complex.exp ∘ Complex.log) A =
        PaperLib.Matrix.holoCalc Complex.slitPlane id A :=
      PaperLib.Matrix.holoCalc_congr Complex.isOpen_slitPlane hA fun z hz ↦
        Complex.exp_log (Complex.slitPlane_ne_zero hz)
    exact hcongr.trans (PaperLib.Matrix.holoCalc_id Complex.isOpen_slitPlane hA)
  have hexpL : NormedSpace.exp L = A := by
    rw [← holoCalc_univ_exp L, ← hcomp, hexp_log_id]
  have hspecL : spectrum ℂ L = Complex.log '' spectrum ℂ A :=
    PaperLib.Matrix.spectrum_holoCalc Complex.isOpen_slitPlane hA differentiableOn_complex_log
  have hstrip : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' L : Module.End ℂ (m → ℂ)) μ →
        -Real.pi < μ.im ∧ μ.im ≤ Real.pi := by
    intro μ hμ
    have hmem : μ ∈ Complex.log '' spectrum ℂ A :=
      hspecL ▸ mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' hμ
    obtain ⟨z, -, rfl⟩ := hmem
    exact ⟨Complex.neg_pi_lt_log_im z, Complex.log_im_le_pi z⟩
  rw [← hexpL]
  exact principalMatrixLog_exp_of_eigenvalue_im hstrip

/-- Spectral mapping for the principal matrix logarithm when `spectrum ℂ A ⊆ Complex.slitPlane`:
`spectrum ℂ (principalMatrixLog A) = Complex.log '' spectrum ℂ A`. -/
theorem spectrum_principalMatrixLog {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    spectrum ℂ (principalMatrixLog A) = Complex.log '' spectrum ℂ A := by
  rw [principalMatrixLog_eq_holoCalc hA,
    PaperLib.Matrix.spectrum_holoCalc Complex.isOpen_slitPlane hA differentiableOn_complex_log]

/-- When `spectrum ℂ A ⊆ Complex.slitPlane`, every eigenvalue `μ` of `principalMatrixLog A`
satisfies the strict strip bound `-π < Im(μ) < π`. -/
theorem eigenvalue_im_lt_pi_of_spectrum_slitPlane {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' (principalMatrixLog A) : Module.End ℂ (m → ℂ)) μ) :
    -Real.pi < μ.im ∧ μ.im < Real.pi := by
  have hmem : μ ∈ Complex.log '' spectrum ℂ A :=
    spectrum_principalMatrixLog hA ▸ mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' hμ
  obtain ⟨z, hz, rfl⟩ := hmem
  have hz_arg : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp (hA hz)).1
  rw [Complex.log_im]
  exact ⟨Complex.neg_pi_lt_arg z, (Complex.arg_le_pi z).lt_of_ne hz_arg⟩

/-- Uniqueness of the principal matrix logarithm: if `NormedSpace.exp X = A` and every eigenvalue
`μ` of `X` satisfies `-π < Im(μ) ≤ π`, then `X = principalMatrixLog A`. -/
theorem principalMatrixLog_unique_of_exp {A X : Matrix m m ℂ} (hexp : NormedSpace.exp X = A)
    (hX : ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) μ →
      -Real.pi < μ.im ∧ μ.im ≤ Real.pi) :
    X = principalMatrixLog A := by
  rw [← hexp, principalMatrixLog_exp_of_eigenvalue_im hX]

/-- Spectral form of uniqueness of the principal matrix logarithm: if `NormedSpace.exp X = A` and
every `μ ∈ spectrum ℂ X` satisfies `-π < Im(μ) ≤ π`, then `X = principalMatrixLog A`. -/
theorem principalMatrixLog_unique_of_exp_spectrum {A X : Matrix m m ℂ}
    (hexp : NormedSpace.exp X = A)
    (hX : ∀ μ ∈ spectrum ℂ X, -Real.pi < μ.im ∧ μ.im ≤ Real.pi) :
    X = principalMatrixLog A :=
  principalMatrixLog_unique_of_exp hexp fun μ hμ ↦
    hX μ (mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' hμ)

end SlitPlaneBridge

/-! ### 2. Power series of `-log(I - A)` and `log(I + A)` on the spectral unit disk -/

section PowerSeries

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma mem_spectrum_one_sub_iff (A : Matrix m m ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (1 - A) ↔ 1 - μ ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have heq : μ • (1 : Matrix m m ℂ) - (1 - A) = -((1 - μ) • (1 : Matrix m m ℂ) - A) := by
    rw [sub_smul, one_smul]
    abel
  rw [heq, isUnit_neg_iff]

private lemma mem_spectrum_neg_iff (A : Matrix m m ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (-A) ↔ -μ ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have heq : μ • (1 : Matrix m m ℂ) - (-A) = -((-μ) • (1 : Matrix m m ℂ) - A) := by
    rw [neg_smul]
    abel
  rw [heq, isUnit_neg_iff]

/-- If `spectrum ℂ A ⊆ Metric.ball 0 1`, then `spectrum ℂ (1 - A) ⊆ Complex.slitPlane`. -/
theorem spectrum_one_sub_subset_slitPlane_of_ball {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    spectrum ℂ (1 - A) ⊆ Complex.slitPlane := by
  intro μ hμ
  have h1 : 1 - μ ∈ Metric.ball (0 : ℂ) 1 := hA ((mem_spectrum_one_sub_iff A μ).mp hμ)
  rw [Metric.mem_ball, dist_zero_right] at h1
  have hnorm : ‖-(1 - μ)‖ < 1 := by simpa only [norm_neg] using h1
  simpa only [neg_sub, add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hnorm

/-- If `spectrum ℂ A ⊆ Metric.ball 0 1`, then `1 - A` is invertible and
`NormedSpace.exp (principalMatrixLog (1 - A)) = 1 - A`. -/
theorem exp_principalMatrixLog_one_sub_of_ball {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    IsUnit (1 - A) ∧ NormedSpace.exp (principalMatrixLog (1 - A)) = 1 - A := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ (1 - A) := fun hz ↦
    Complex.zero_notMem_slitPlane (spectrum_one_sub_subset_slitPlane_of_ball hA hz)
  have hu : IsUnit (1 - A) := isUnit_of_zero_notMem_spectrum h0
  exact ⟨hu, exp_principalMatrixLog_of_isUnit hu⟩

/-- Mercator power series for `-principalMatrixLog (1 - A)`: whenever
`spectrum ℂ A ⊆ Metric.ball 0 1`, the matrix series `∑' k, ((k + 1 : ℂ)⁻¹) • A ^ (k + 1)`
converges to `-principalMatrixLog (1 - A)`. -/
theorem neg_principalMatrixLog_one_sub_eq_tsum {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹) • A ^ (k + 1)) (-principalMatrixLog (1 - A)) := by
  have hmaps : Set.MapsTo (fun z : ℂ ↦ 1 - z) (Metric.ball (0 : ℂ) 1) Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz' : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hz'
  have hψ : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hφ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.log (1 - z)) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_complex_log.comp hψ hmaps).neg
  have hsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (k : ℂ)⁻¹ * z ^ k) (-Complex.log (1 - z)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    refine (Complex.hasSum_taylorSeries_neg_log hz).congr_fun fun k ↦ ?_
    ring
  have hcalc_sum : HasSum (fun k : ℕ ↦ (k : ℂ)⁻¹ • A ^ k)
      (PaperLib.Matrix.holoCalc (Metric.ball (0 : ℂ) 1) (fun z ↦ -Complex.log (1 - z)) A) :=
    PaperLib.Matrix.holoCalc_hasSum_pow Metric.isOpen_ball Subset.rfl hA hφ_diff hsum_ball
  have hcomp :
      PaperLib.Matrix.holoCalc (Metric.ball (0 : ℂ) 1)
          (Complex.log ∘ (fun z : ℂ ↦ 1 - z)) A =
        PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log
          (PaperLib.Matrix.holoCalc (Metric.ball (0 : ℂ) 1) (fun z : ℂ ↦ 1 - z) A) :=
    (PaperLib.Matrix.holoCalc_comp Metric.isOpen_ball Complex.isOpen_slitPlane hA hψ hmaps
      differentiableOn_complex_log).2
  have hone_sub :
      PaperLib.Matrix.holoCalc (Metric.ball (0 : ℂ) 1) (fun z : ℂ ↦ 1 - z) A = 1 - A := by
    rw [show (fun z : ℂ ↦ 1 - z) = (fun z ↦ (1 : ℂ) - id z) from rfl,
      PaperLib.Matrix.holoCalc_sub Metric.isOpen_ball hA (differentiableOn_const 1)
        differentiableOn_id,
      PaperLib.Matrix.holoCalc_one Metric.isOpen_ball hA,
      PaperLib.Matrix.holoCalc_id Metric.isOpen_ball hA]
  have hval : PaperLib.Matrix.holoCalc (Metric.ball (0 : ℂ) 1) (fun z ↦ -Complex.log (1 - z)) A =
      -principalMatrixLog (1 - A) := by
    have hneg : (fun z : ℂ ↦ -Complex.log (1 - z)) =
        fun z ↦ (-1 : ℂ) * (Complex.log ∘ (fun w : ℂ ↦ 1 - w)) z := by
      ext z; simp
    rw [hneg, PaperLib.Matrix.holoCalc_smul, hcomp, hone_sub,
      ← principalMatrixLog_eq_holoCalc (spectrum_one_sub_subset_slitPlane_of_ball hA),
      neg_one_smul]
  rw [hval] at hcalc_sum
  have hshift := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℂ)⁻¹ • A ^ k)).mpr hcalc_sum
  have hzero : ∑ i ∈ Finset.range 1, (i : ℂ)⁻¹ • A ^ i = 0 := by simp
  rw [hzero, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  push_cast
  rfl

/-- Mercator power series for `principalMatrixLog (1 + A)`: whenever
`spectrum ℂ A ⊆ Metric.ball 0 1`, the alternating matrix series
`∑' k, ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • A ^ (k + 1)` converges to `principalMatrixLog (1 + A)`. -/
theorem principalMatrixLog_one_add_eq_tsum {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • A ^ (k + 1))
      (principalMatrixLog (1 + A)) := by
  have hnegA : spectrum ℂ (-A) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro μ hμ
    have hmem : -μ ∈ Metric.ball (0 : ℂ) 1 := hA ((mem_spectrum_neg_iff A μ).mp hμ)
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hmem
  have hsum := (neg_principalMatrixLog_one_sub_eq_tsum hnegA).neg
  rw [sub_neg_eq_add, neg_neg] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [show (-A) ^ (k + 1) = ((-1 : ℂ) • A) ^ (k + 1) by rw [neg_one_smul], smul_pow,
    smul_smul, ← neg_smul]
  congr 1
  rw [pow_succ']
  ring

private lemma spectrum_subset_ball_of_spectralRadius_lt_one {A : Matrix m m ℂ}
    (hA : spectralRadius ℂ A < 1) :
    spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1 := by
  intro z hz
  have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital]
    exact le_biSup (fun k ↦ (‖k‖₊ : ENNReal)) hz
  have hlt : (‖z‖₊ : ENNReal) < 1 := hle.trans_lt hA
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe] at hlt
  simpa only [Metric.mem_ball, dist_zero_right, coe_nnNorm, NNReal.coe_one] using
    NNReal.coe_lt_coe.mpr hlt

/-- Whenever `spectralRadius ℂ A < 1`, the power series `∑' k, ((k + 1 : ℂ)⁻¹) • A ^ (k + 1)`
converges to `-principalMatrixLog (1 - A)`. -/
theorem neg_principalMatrixLog_one_sub_eq_tsum_of_spectralRadius_lt_one {A : Matrix m m ℂ}
    (hA : spectralRadius ℂ A < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹) • A ^ (k + 1)) (-principalMatrixLog (1 - A)) :=
  neg_principalMatrixLog_one_sub_eq_tsum (spectrum_subset_ball_of_spectralRadius_lt_one hA)

/-- Whenever `spectralRadius ℂ A < 1`, the alternating power series
`∑' k, ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • A ^ (k + 1)` converges to `principalMatrixLog (1 + A)`. -/
theorem principalMatrixLog_one_add_eq_tsum_of_spectralRadius_lt_one {A : Matrix m m ℂ}
    (hA : spectralRadius ℂ A < 1) :
    HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k / (k + 1 : ℂ)) • A ^ (k + 1))
      (principalMatrixLog (1 + A)) :=
  principalMatrixLog_one_add_eq_tsum (spectrum_subset_ball_of_spectralRadius_lt_one hA)

end PowerSeries

end LieAlgebra

/-! ### 3. Inverse scaling and squaring for the principal matrix logarithm -/

namespace NumericalAnalysis

section InverseScalingSquaring

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The principal `2^s`-th matrix root `A ^ (1 / 2^s)`, defined via the Jordan–Chevalley
principal matrix logarithm by
`NormedSpace.exp (((2 : ℂ) ^ s)⁻¹ • PaperLib.LieAlgebra.principalMatrixLog A)`. -/
noncomputable def principalMatrixRootPow2 (A : Matrix m m ℂ) (s : ℕ) : Matrix m m ℂ :=
  NormedSpace.exp (((2 : ℂ) ^ s)⁻¹ • PaperLib.LieAlgebra.principalMatrixLog A)

/-- Definitional unfolding of `NumericalAnalysis.principalMatrixRootPow2`. -/
theorem principalMatrixRootPow2_def (A : Matrix m m ℂ) (s : ℕ) :
    principalMatrixRootPow2 A s =
      NormedSpace.exp (((2 : ℂ) ^ s)⁻¹ • PaperLib.LieAlgebra.principalMatrixLog A) := by
  rw [principalMatrixRootPow2]

/-- Every principal `2^s`-th matrix root `principalMatrixRootPow2 A s` is invertible. -/
theorem isUnit_principalMatrixRootPow2 (A : Matrix m m ℂ) (s : ℕ) :
    IsUnit (principalMatrixRootPow2 A s) := by
  rw [principalMatrixRootPow2_def]
  exact Matrix.isUnit_exp _

/-- At scaling depth `s = 0`, `principalMatrixRootPow2 A 0 = A` for every invertible `A`. -/
theorem principalMatrixRootPow2_zero {A : Matrix m m ℂ} (hA : IsUnit A) :
    principalMatrixRootPow2 A 0 = A := by
  rw [principalMatrixRootPow2_def, pow_zero, inv_one, one_smul]
  exact PaperLib.LieAlgebra.exp_principalMatrixLog_of_isUnit hA

/-- Squaring step for inverse scaling and squaring:
`(principalMatrixRootPow2 A (s + 1)) ^ 2 = principalMatrixRootPow2 A s`. -/
theorem principalMatrixRootPow2_succ_sq (A : Matrix m m ℂ) (s : ℕ) :
    (principalMatrixRootPow2 A (s + 1)) ^ 2 = principalMatrixRootPow2 A s := by
  rw [principalMatrixRootPow2_def, principalMatrixRootPow2_def, ← Matrix.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s h2
  calc ((2 : ℕ) : ℂ) * ((2 : ℂ) ^ (s + 1))⁻¹
      = 2 * (2 * (2 : ℂ) ^ s)⁻¹ := by rw [pow_succ', Nat.cast_ofNat]
    _ = ((2 : ℂ) ^ s)⁻¹ := by field_simp

/-- Raising `principalMatrixRootPow2 A s` to the `2^s`-th power recovers `A` for every invertible
matrix `A`. -/
theorem principalMatrixRootPow2_pow {A : Matrix m m ℂ} (hA : IsUnit A) (s : ℕ) :
    (principalMatrixRootPow2 A s) ^ (2 ^ s) = A := by
  rw [principalMatrixRootPow2_def, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hmul : ((2 ^ s : ℕ) : ℂ) * ((2 : ℂ) ^ s)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero s (by norm_num))
  rw [hmul, one_smul]
  exact PaperLib.LieAlgebra.exp_principalMatrixLog_of_isUnit hA

/-- Spectral mapping for `principalMatrixRootPow2` when `spectrum ℂ A ⊆ Complex.slitPlane`:
`spectrum ℂ (principalMatrixRootPow2 A s)` equals the image of `spectrum ℂ A` under
`z ↦ Complex.exp (((2 : ℂ) ^ s)⁻¹ * Complex.log z)`. -/
theorem spectrum_principalMatrixRootPow2 {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) (s : ℕ) :
    spectrum ℂ (principalMatrixRootPow2 A s) =
      (fun z : ℂ ↦ Complex.exp (((2 : ℂ) ^ s)⁻¹ * Complex.log z)) '' spectrum ℂ A := by
  have hpsi_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ((2 : ℂ) ^ s)⁻¹ * Complex.log z)
      Complex.slitPlane :=
    differentiableOn_complex_log.const_mul _
  have hcomp :
      PaperLib.Matrix.holoCalc Complex.slitPlane
          (fun z : ℂ ↦ Complex.exp (((2 : ℂ) ^ s)⁻¹ * Complex.log z)) A =
        PaperLib.Matrix.holoCalc Set.univ Complex.exp
          (PaperLib.Matrix.holoCalc Complex.slitPlane
            (fun z : ℂ ↦ ((2 : ℂ) ^ s)⁻¹ * Complex.log z) A) :=
    (PaperLib.Matrix.holoCalc_comp Complex.isOpen_slitPlane isOpen_univ hA hpsi_diff
      (fun _ _ ↦ Set.mem_univ _) Complex.differentiable_exp.differentiableOn).2
  have hroot_eq : principalMatrixRootPow2 A s =
      PaperLib.Matrix.holoCalc Complex.slitPlane
        (fun z : ℂ ↦ Complex.exp (((2 : ℂ) ^ s)⁻¹ * Complex.log z)) A := by
    rw [principalMatrixRootPow2_def, LieAlgebra.principalMatrixLog_eq_holoCalc hA,
      ← PaperLib.Matrix.holoCalc_smul, ← holoCalc_univ_exp, ← hcomp]
  rw [hroot_eq]
  exact PaperLib.Matrix.spectrum_holoCalc Complex.isOpen_slitPlane hA
    (Complex.differentiable_exp.differentiableOn.comp hpsi_diff fun _ _ ↦ Set.mem_univ _)

/-- When `spectrum ℂ A ⊆ Complex.slitPlane`, every eigenvalue `μ` of `principalMatrixRootPow2 A s`
is nonzero and satisfies `|Complex.arg μ| < π / 2^s`. -/
theorem abs_arg_mem_spectrum_principalMatrixRootPow2_lt {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) (s : ℕ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (principalMatrixRootPow2 A s)) :
    μ ≠ 0 ∧ |μ.arg| < Real.pi / (2 : ℝ) ^ s := by
  rw [spectrum_principalMatrixRootPow2 hA s] at hμ
  obtain ⟨z, hz, rfl⟩ := hμ
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  set c : ℝ := ((2 : ℝ) ^ s)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have him : (((2 : ℂ) ^ s)⁻¹ * Complex.log z).im = c * z.arg := by
    have hcoe : ((2 : ℂ) ^ s)⁻¹ = (c : ℂ) := by push_cast [c]; rfl
    rw [hcoe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.log_im]
  have hz_arg_abs : |z.arg| < Real.pi := by
    have hne : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp (hA hz)).1
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, (Complex.arg_le_pi z).lt_of_ne hne⟩
  have him_abs : |(((2 : ℂ) ^ s)⁻¹ * Complex.log z).im| < Real.pi / (2 : ℝ) ^ s := by
    rw [him, abs_mul, abs_of_pos hc_pos, ← div_eq_inv_mul]
    exact div_lt_div_of_pos_right hz_arg_abs (by positivity)
  have him_lt_pi : |(((2 : ℂ) ^ s)⁻¹ * Complex.log z).im| < Real.pi :=
    him_abs.trans_le (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num)))
  have hlog : Complex.log (Complex.exp (((2 : ℂ) ^ s)⁻¹ * Complex.log z)) =
      ((2 : ℂ) ^ s)⁻¹ * Complex.log z := by
    obtain ⟨h1, h2⟩ := abs_lt.mp him_lt_pi
    exact Complex.log_exp h1 h2.le
  rwa [← Complex.log_im, hlog]

/-- When `spectrum ℂ A ⊆ Complex.slitPlane`, the spectrum of `principalMatrixRootPow2 A s` also
remains inside `Complex.slitPlane`. -/
theorem spectrum_principalMatrixRootPow2_subset_slitPlane {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) (s : ℕ) :
    spectrum ℂ (principalMatrixRootPow2 A s) ⊆ Complex.slitPlane := by
  intro μ hμ
  obtain ⟨hμ_ne, harg⟩ := abs_arg_mem_spectrum_principalMatrixRootPow2_lt hA s hμ
  have harg_lt : μ.arg < Real.pi :=
    (abs_lt.mp harg).2.trans_le (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num)))
  exact Complex.mem_slitPlane_iff_arg.mpr ⟨harg_lt.ne, hμ_ne⟩

/-- Inverse scaling-and-squaring identity for any matrix exponential `2^s`-th root: if
`R = NormedSpace.exp X`, `R ^ (2 ^ s) = A`, and every eigenvalue `μ` of `X` satisfies
`-π / 2^s < Im(μ) ≤ π / 2^s`, then `principalMatrixLog A = (2 ^ s : ℂ) • principalMatrixLog R`. -/
theorem principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_exp {A R X : Matrix m m ℂ} {s : ℕ}
    (hR : R = NormedSpace.exp X) (hpow : R ^ (2 ^ s) = A)
    (hX : ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) μ →
      -Real.pi / (2 ^ s : ℝ) < μ.im ∧ μ.im ≤ Real.pi / (2 ^ s : ℝ)) :
    PaperLib.LieAlgebra.principalMatrixLog A =
      (2 ^ s : ℂ) • PaperLib.LieAlgebra.principalMatrixLog R := by
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hc_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hX_strip : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) μ → -Real.pi < μ.im ∧ μ.im ≤ Real.pi := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := hX μ hμ
    have hpi1 : -Real.pi ≤ -Real.pi / (2 ^ s : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self Real.pi_pos.le (by simpa using hc_ge)
    have hpi2 : Real.pi / (2 ^ s : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by simpa using hc_ge)
    exact ⟨hpi1.trans_lt h1, h2.trans hpi2⟩
  have hlogR : PaperLib.LieAlgebra.principalMatrixLog R = X := by
    rw [hR]
    exact PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im hX_strip
  have hA_exp : A = NormedSpace.exp ((2 ^ s : ℂ) • X) := by
    rw [← hpow, hR, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  have hpow_strip : ∀ ν : ℂ, Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' ((2 ^ s : ℂ) • X) : Module.End ℂ (m → ℂ)) ν →
      -Real.pi < ν.im ∧ ν.im ≤ Real.pi := by
    intro ν hν
    have hmem : ν ∈ spectrum ℂ ((2 ^ s : ℂ) • X) :=
      mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' hν
    have hc_ne : ((2 : ℂ) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
    have hmem' : ((2 : ℂ) ^ s)⁻¹ * ν ∈ spectrum ℂ X :=
      (mem_spectrum_smul_of_ne_zero hc_ne X ν).mp (by simpa using hmem)
    obtain ⟨h1, h2⟩ := hX (((2 : ℂ) ^ s)⁻¹ * ν) (hasEigenvalue_toLinAlgEquiv'_of_mem_spectrum hmem')
    have hν_eq : ν = (((2 : ℝ) ^ s : ℝ) : ℂ) * (((2 : ℂ) ^ s)⁻¹ * ν) := by
      have hcoe : (((2 : ℝ) ^ s : ℝ) : ℂ) = (2 : ℂ) ^ s := by push_cast; rfl
      rw [hcoe, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    have hν_im : ν.im = (2 ^ s : ℝ) * (((2 : ℂ) ^ s)⁻¹ * ν).im := by
      conv_lhs => rw [hν_eq]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hν_im]
    have hpos' : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
    exact ⟨by nlinarith [div_mul_cancel₀ (-Real.pi) hpos'.ne'],
      by nlinarith [div_mul_cancel₀ Real.pi hpos'.ne']⟩
  rw [hA_exp, PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im hpow_strip, hlogR]

/-- Inverse scaling-and-squaring identity via eigenvalue arguments: if `R ^ (2 ^ s) = A` and
every `μ ∈ spectrum ℂ R` satisfies `μ ≠ 0` and `|Complex.arg μ| < π / 2^s`, then
`principalMatrixLog A = (2 ^ s : ℂ) • principalMatrixLog R`. -/
theorem principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_abs_arg_lt
    {A R : Matrix m m ℂ} {s : ℕ} (hpow : R ^ (2 ^ s) = A)
    (hR : ∀ μ ∈ spectrum ℂ R, μ ≠ 0 ∧ |Complex.arg μ| < Real.pi / (2 ^ s : ℝ)) :
    PaperLib.LieAlgebra.principalMatrixLog A =
      (2 ^ s : ℂ) • PaperLib.LieAlgebra.principalMatrixLog R := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ R := fun hz ↦ (hR 0 hz).1 rfl
  have hRu : IsUnit R := isUnit_of_zero_notMem_spectrum h0
  have hR_exp : R = NormedSpace.exp (PaperLib.LieAlgebra.principalMatrixLog R) :=
    (PaperLib.LieAlgebra.exp_principalMatrixLog_of_isUnit hRu).symm
  have hR_slit : spectrum ℂ R ⊆ Complex.slitPlane := by
    intro μ hμ
    obtain ⟨hμ_ne, harg⟩ := hR μ hμ
    have harg_lt : μ.arg < Real.pi :=
      (abs_lt.mp harg).2.trans_le (div_le_self Real.pi_pos.le (by
        exact_mod_cast (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ s)))
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨harg_lt.ne, hμ_ne⟩
  refine principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_exp hR_exp hpow fun ν hν ↦ ?_
  have hmem : ν ∈ Complex.log '' spectrum ℂ R :=
    LieAlgebra.spectrum_principalMatrixLog hR_slit ▸
      mem_spectrum_of_hasEigenvalue_toLinAlgEquiv' hν
  obtain ⟨μ, hμ, rfl⟩ := hmem
  rw [Complex.log_im]
  obtain ⟨h1, h2⟩ := abs_lt.mp (hR μ hμ).2
  exact ⟨by simpa [neg_div] using h1, h2.le⟩

/-- Inverse scaling-and-squaring identity for the canonical principal `2^s`-th matrix root:
when `spectrum ℂ A ⊆ Complex.slitPlane`,
`principalMatrixLog A = (2 ^ s : ℂ) • principalMatrixLog (principalMatrixRootPow2 A s)`. -/
theorem principalMatrixLog_eq_two_pow_smul_principalMatrixRootPow2 {A : Matrix m m ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) (s : ℕ) :
    PaperLib.LieAlgebra.principalMatrixLog A =
      (2 ^ s : ℂ) • PaperLib.LieAlgebra.principalMatrixLog (principalMatrixRootPow2 A s) := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ A := fun hz ↦ Complex.zero_notMem_slitPlane (hA hz)
  have hAu : IsUnit A := isUnit_of_zero_notMem_spectrum h0
  exact principalMatrixLog_eq_two_pow_smul_of_pow_eq_of_abs_arg_lt
    (principalMatrixRootPow2_pow hAu s)
    (fun μ hμ ↦ by
      simpa using abs_arg_mem_spectrum_principalMatrixRootPow2_lt hA s hμ)

end InverseScalingSquaring

/-! ### 4. Scaled Denman–Beavers iteration -/

section ScaledDenmanBeavers

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Determinantal scaling factor `μ = (‖det X‖ * ‖det Y‖) ^ (-1 / (2 * |m|))` in the scaled
Denman–Beavers square-root iteration. -/
noncomputable def scaledDenmanBeaversFactor (X Y : Matrix m m ℂ) : ℂ :=
  ((‖X.det‖ * ‖Y.det‖) ^ (-(1 : ℝ) / (2 * (Fintype.card m : ℝ))) : ℝ)

/-- Definitional unfolding of `NumericalAnalysis.scaledDenmanBeaversFactor`. -/
theorem scaledDenmanBeaversFactor_def (X Y : Matrix m m ℂ) :
    scaledDenmanBeaversFactor X Y =
      ((‖X.det‖ * ‖Y.det‖) ^ (-(1 : ℝ) / (2 * (Fintype.card m : ℝ))) : ℝ) := by
  rw [scaledDenmanBeaversFactor]

private lemma scaledDenmanBeaversFactor_real_pos {X Y : Matrix m m ℂ}
    (hX : IsUnit X) (hY : IsUnit Y) :
    0 < (‖X.det‖ * ‖Y.det‖) ^ (-(1 : ℝ) / (2 * (Fintype.card m : ℝ))) := by
  have hXd : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  have hYd : Y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Y).mp hY).ne_zero
  exact Real.rpow_pos_of_pos (mul_pos (norm_pos_iff.mpr hXd) (norm_pos_iff.mpr hYd)) _

/-- When `X` and `Y` are invertible, `scaledDenmanBeaversFactor X Y ≠ 0`. -/
theorem scaledDenmanBeaversFactor_ne_zero {X Y : Matrix m m ℂ}
    (hX : IsUnit X) (hY : IsUnit Y) :
    scaledDenmanBeaversFactor X Y ≠ 0 := by
  rw [scaledDenmanBeaversFactor_def]
  exact Complex.ofReal_ne_zero.mpr (scaledDenmanBeaversFactor_real_pos hX hY).ne'

/-- One step of the determinantal-scaled Denman–Beavers iteration:
`(X', Y') = (2⁻¹ • (μ • X + μ⁻¹ • Y⁻¹), 2⁻¹ • (μ • Y + μ⁻¹ • X⁻¹))`, where
`μ = scaledDenmanBeaversFactor X Y`. -/
noncomputable def scaledDenmanBeaversStep (X Y : Matrix m m ℂ) :
    Matrix m m ℂ × Matrix m m ℂ :=
  let μ := scaledDenmanBeaversFactor X Y
  ((2⁻¹ : ℂ) • (μ • X + μ⁻¹ • Y⁻¹), (2⁻¹ : ℂ) • (μ • Y + μ⁻¹ • X⁻¹))

/-- Definitional unfolding of `NumericalAnalysis.scaledDenmanBeaversStep`. -/
theorem scaledDenmanBeaversStep_def (X Y : Matrix m m ℂ) :
    scaledDenmanBeaversStep X Y =
      let μ := scaledDenmanBeaversFactor X Y
      ((2⁻¹ : ℂ) • (μ • X + μ⁻¹ • Y⁻¹), (2⁻¹ : ℂ) • (μ • Y + μ⁻¹ • X⁻¹)) := by
  rw [scaledDenmanBeaversStep]

/-- First coordinate of `NumericalAnalysis.scaledDenmanBeaversStep`. -/
theorem scaledDenmanBeaversStep_fst (X Y : Matrix m m ℂ) :
    (scaledDenmanBeaversStep X Y).1 =
      (2⁻¹ : ℂ) • (scaledDenmanBeaversFactor X Y • X +
        (scaledDenmanBeaversFactor X Y)⁻¹ • Y⁻¹) := by
  rw [scaledDenmanBeaversStep_def]

/-- Second coordinate of `NumericalAnalysis.scaledDenmanBeaversStep`. -/
theorem scaledDenmanBeaversStep_snd (X Y : Matrix m m ℂ) :
    (scaledDenmanBeaversStep X Y).2 =
      (2⁻¹ : ℂ) • (scaledDenmanBeaversFactor X Y • Y +
        (scaledDenmanBeaversFactor X Y)⁻¹ • X⁻¹) := by
  rw [scaledDenmanBeaversStep_def]

/-- The scaled Denman–Beavers iterate sequence starting from `(A, 1)`. -/
noncomputable def scaledDenmanBeaversSeq (A : Matrix m m ℂ) :
    ℕ → Matrix m m ℂ × Matrix m m ℂ
  | 0 => (A, 1)
  | k + 1 =>
    let p := scaledDenmanBeaversSeq A k
    scaledDenmanBeaversStep p.1 p.2

/-- Initial pair of `NumericalAnalysis.scaledDenmanBeaversSeq`. -/
@[simp]
theorem scaledDenmanBeaversSeq_zero (A : Matrix m m ℂ) :
    scaledDenmanBeaversSeq A 0 = (A, 1) := by
  rw [scaledDenmanBeaversSeq]

/-- Recurrence step for `NumericalAnalysis.scaledDenmanBeaversSeq`. -/
theorem scaledDenmanBeaversSeq_succ (A : Matrix m m ℂ) (k : ℕ) :
    scaledDenmanBeaversSeq A (k + 1) =
      scaledDenmanBeaversStep (scaledDenmanBeaversSeq A k).1 (scaledDenmanBeaversSeq A k).2 := by
  rw [scaledDenmanBeaversSeq]

private lemma commute_inv_right_of_isUnit {X Y : Matrix m m ℂ}
    (hcomm : Commute X Y) (hY : IsUnit Y) :
    Commute X Y⁻¹ := by
  obtain ⟨u, rfl⟩ := hY
  rw [← Matrix.coe_units_inv]
  exact hcomm.units_inv_right

private lemma commute_inv_left_of_isUnit {X Y : Matrix m m ℂ}
    (hcomm : Commute X Y) (hX : IsUnit X) :
    Commute X⁻¹ Y :=
  (commute_inv_right_of_isUnit hcomm.symm hX).symm

/-- Commutation preservation for one step of the scaled Denman–Beavers iteration: if `Commute X Y`
with `X, Y` invertible, then the next iterates `(X', Y') = scaledDenmanBeaversStep X Y` commute
with each other and with both `X` and `Y`. -/
theorem scaledDenmanBeaversStep_commute {X Y : Matrix m m ℂ}
    (hcomm : Commute X Y) (hX : IsUnit X) (hY : IsUnit Y) :
    let p := scaledDenmanBeaversStep X Y
    Commute p.1 p.2 ∧ Commute p.1 X ∧ Commute p.1 Y ∧ Commute p.2 X ∧ Commute p.2 Y := by
  have hXYinv : Commute X Y⁻¹ := commute_inv_right_of_isUnit hcomm hY
  have hXinvY : Commute X⁻¹ Y := commute_inv_left_of_isUnit hcomm hX
  have hXinvYinv : Commute X⁻¹ Y⁻¹ := commute_inv_right_of_isUnit hXinvY hY
  have hXXinv : Commute X X⁻¹ := by
    have hXd := (Matrix.isUnit_iff_isUnit_det X).mp hX
    rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv X hXd, Matrix.nonsing_inv_mul X hXd]
  have hYYinv : Commute Y Y⁻¹ := by
    have hYd := (Matrix.isUnit_iff_isUnit_det Y).mp hY
    rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv Y hYd, Matrix.nonsing_inv_mul Y hYd]
  have hp1X : Commute (scaledDenmanBeaversStep X Y).1 X := by
    rw [scaledDenmanBeaversStep_fst]
    exact ((Commute.refl X).symm.smul_left _).add_left (hXYinv.symm.smul_left _) |>.smul_left _
  have hp1Y : Commute (scaledDenmanBeaversStep X Y).1 Y := by
    rw [scaledDenmanBeaversStep_fst]
    exact (hcomm.smul_left _).add_left (hYYinv.symm.smul_left _) |>.smul_left _
  have hp2X : Commute (scaledDenmanBeaversStep X Y).2 X := by
    rw [scaledDenmanBeaversStep_snd]
    exact (hcomm.symm.smul_left _).add_left (hXXinv.symm.smul_left _) |>.smul_left _
  have hp2Y : Commute (scaledDenmanBeaversStep X Y).2 Y := by
    rw [scaledDenmanBeaversStep_snd]
    exact ((Commute.refl Y).symm.smul_left _).add_left (hXinvY.smul_left _) |>.smul_left _
  have hp1p2 : Commute (scaledDenmanBeaversStep X Y).1 (scaledDenmanBeaversStep X Y).2 := by
    rw [scaledDenmanBeaversStep_fst, scaledDenmanBeaversStep_snd]
    have h1 : Commute (scaledDenmanBeaversFactor X Y • X)
        (scaledDenmanBeaversFactor X Y • Y + (scaledDenmanBeaversFactor X Y)⁻¹ • X⁻¹) :=
      ((hcomm.smul_left _).smul_right _).add_right ((hXXinv.smul_left _).smul_right _)
    have h2 : Commute ((scaledDenmanBeaversFactor X Y)⁻¹ • Y⁻¹)
        (scaledDenmanBeaversFactor X Y • Y + (scaledDenmanBeaversFactor X Y)⁻¹ • X⁻¹) :=
      ((hYYinv.symm.smul_left _).smul_right _).add_right
        ((hXinvYinv.symm.smul_left _).smul_right _)
    exact (h1.add_left h2).smul_left _ |>.smul_right _
  exact ⟨hp1p2, hp1X, hp1Y, hp2X, hp2Y⟩

/-- Exact algebraic invariant across one scaled Denman–Beavers step: if `Commute X Y` and `X, Y`
are invertible, then
`(scaledDenmanBeaversStep X Y).1 = (X * Y⁻¹) * (scaledDenmanBeaversStep X Y).2`. -/
theorem scaledDenmanBeaversStep_fst_eq {X Y : Matrix m m ℂ}
    (hcomm : Commute X Y) (hX : IsUnit X) (hY : IsUnit Y) :
    (scaledDenmanBeaversStep X Y).1 = (X * Y⁻¹) * (scaledDenmanBeaversStep X Y).2 := by
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hYd : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  have hXYinv : Commute X Y⁻¹ := commute_inv_right_of_isUnit hcomm hY
  rw [scaledDenmanBeaversStep_fst, scaledDenmanBeaversStep_snd, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul]
  have hterm1 : (X * Y⁻¹) * Y = X := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Y hYd, Matrix.mul_one]
  have hterm2 : (X * Y⁻¹) * X⁻¹ = Y⁻¹ := by
    rw [hXYinv.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXd, Matrix.mul_one]
  rw [hterm1, hterm2]

/-- Ratio preservation across one scaled Denman–Beavers step when the updated denominator `Y'` is
invertible: `X' * Y'⁻¹ = X * Y⁻¹`. -/
theorem scaledDenmanBeaversStep_fst_mul_inv_snd {X Y : Matrix m m ℂ}
    (hcomm : Commute X Y) (hX : IsUnit X) (hY : IsUnit Y)
    (hY' : IsUnit (scaledDenmanBeaversStep X Y).2) :
    (scaledDenmanBeaversStep X Y).1 * (scaledDenmanBeaversStep X Y).2⁻¹ = X * Y⁻¹ := by
  have hY'd : IsUnit (scaledDenmanBeaversStep X Y).2.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hY'
  rw [scaledDenmanBeaversStep_fst_eq hcomm hX hY, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hY'd, Matrix.mul_one]

/-- Loop invariant for `scaledDenmanBeaversSeq`: if all iterates `(X_j, Y_j)` for `j < k` are
invertible, then `Commute X_k Y_k` and `X_k = A * Y_k`. -/
theorem scaledDenmanBeaversSeq_invariant {A : Matrix m m ℂ} {k : ℕ}
    (hunit : ∀ j < k, IsUnit (scaledDenmanBeaversSeq A j).1 ∧
      IsUnit (scaledDenmanBeaversSeq A j).2) :
    Commute (scaledDenmanBeaversSeq A k).1 (scaledDenmanBeaversSeq A k).2 ∧
      (scaledDenmanBeaversSeq A k).1 = A * (scaledDenmanBeaversSeq A k).2 := by
  induction k with
  | zero =>
    simp only [scaledDenmanBeaversSeq_zero]
    exact ⟨Commute.one_right A, (Matrix.mul_one A).symm⟩
  | succ k ih =>
    have hk_lt : ∀ j < k, IsUnit (scaledDenmanBeaversSeq A j).1 ∧
        IsUnit (scaledDenmanBeaversSeq A j).2 :=
      fun j hj ↦ hunit j (Nat.lt_succ_of_lt hj)
    obtain ⟨hcomm_k, hprod_k⟩ := ih hk_lt
    obtain ⟨hXk, hYk⟩ := hunit k (Nat.lt_succ_self k)
    have hYkd : IsUnit (scaledDenmanBeaversSeq A k).2.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hYk
    have hratio_k : (scaledDenmanBeaversSeq A k).1 * (scaledDenmanBeaversSeq A k).2⁻¹ = A := by
      rw [hprod_k, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hYkd, Matrix.mul_one]
    rw [scaledDenmanBeaversSeq_succ]
    refine ⟨(scaledDenmanBeaversStep_commute hcomm_k hXk hYk).1, ?_⟩
    rw [scaledDenmanBeaversStep_fst_eq hcomm_k hXk hYk, hratio_k]

/-- Ratio invariant for `scaledDenmanBeaversSeq`: if all iterates up to step `k` are invertible,
then `X_k * Y_k⁻¹ = A`. -/
theorem scaledDenmanBeaversSeq_fst_mul_inv_snd {A : Matrix m m ℂ} {k : ℕ}
    (hunit : ∀ j ≤ k, IsUnit (scaledDenmanBeaversSeq A j).1 ∧
      IsUnit (scaledDenmanBeaversSeq A j).2) :
    (scaledDenmanBeaversSeq A k).1 * (scaledDenmanBeaversSeq A k).2⁻¹ = A := by
  have hinv := (scaledDenmanBeaversSeq_invariant fun j hj ↦ hunit j hj.le).2
  have hYkd : IsUnit (scaledDenmanBeaversSeq A k).2.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hunit k le_rfl).2
  rw [hinv, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hYkd, Matrix.mul_one]

/-- Fixed-point theorem for the scaled Denman–Beavers step: on a nonempty index set `m`, if `X`
and `Y` are invertible with `X * Y⁻¹ = A` and `scaledDenmanBeaversStep X Y = (X, Y)`, then the
scaling factor equals `1`, `Y = X⁻¹`, and `X ^ 2 = A`. -/
theorem scaledDenmanBeaversStep_fixed_sq [Nonempty m] {A X Y : Matrix m m ℂ}
    (hX : IsUnit X) (hY : IsUnit Y) (hA : X * Y⁻¹ = A)
    (hfix : scaledDenmanBeaversStep X Y = (X, Y)) :
    scaledDenmanBeaversFactor X Y = 1 ∧ Y = X⁻¹ ∧ X ^ 2 = A := by
  have hXd : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  have hYd : Y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Y).mp hY).ne_zero
  have hP_pos : 0 < ‖X.det‖ * ‖Y.det‖ :=
    mul_pos (norm_pos_iff.mpr hXd) (norm_pos_iff.mpr hYd)
  set n : ℕ := Fintype.card m
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set r : ℝ := (‖X.det‖ * ‖Y.det‖) ^ (-(1 : ℝ) / (2 * (n : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hP_pos _
  have hr_coe : scaledDenmanBeaversFactor X Y = (r : ℂ) := by
    rw [scaledDenmanBeaversFactor_def]
  have hfst : (2⁻¹ : ℂ) • ((r : ℂ) • X + (r : ℂ)⁻¹ • Y⁻¹) = X := by
    have h1 := congrArg Prod.fst hfix
    rw [scaledDenmanBeaversStep_fst, hr_coe] at h1
    exact h1
  have hYinv_eq : Y⁻¹ = (((2 * r - r ^ 2 : ℝ) : ℂ)) • X := by
    have hmul : ((2 : ℂ) * (r : ℂ)) • ((2⁻¹ : ℂ) • ((r : ℂ) • X + (r : ℂ)⁻¹ • Y⁻¹)) =
        ((2 : ℂ) * (r : ℂ)) • X := congrArg (((2 : ℂ) * (r : ℂ)) • ·) hfst
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [smul_smul, mul_assoc, mul_comm (r : ℂ), ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul,
      smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hr_ne, one_smul] at hmul
    have hmul' : Y⁻¹ = ((2 : ℂ) * (r : ℂ) - (r : ℂ) * (r : ℂ)) • X := by
      rw [sub_smul, ← hmul, mul_smul]
      abel
    rw [hmul']
    push_cast
    rw [sq]
  have hdet_inv : (Y⁻¹).det = (((2 * r - r ^ 2 : ℝ) : ℂ)) ^ n * X.det := by
    rw [hYinv_eq, Matrix.det_smul]
  have hYinv_det : (Y⁻¹).det = (Y.det)⁻¹ := by
    have hmul := Matrix.det_nonsing_inv_mul_det Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY)
    exact eq_inv_of_mul_eq_one_left hmul
  have hnorm_det : ‖Y.det‖⁻¹ = |2 * r - r ^ 2| ^ n * ‖X.det‖ := by
    have hnorm := congrArg norm hdet_inv
    rw [hYinv_det, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hr_pow : r ^ (2 * n) = (‖X.det‖ * ‖Y.det‖)⁻¹ := by
    calc r ^ (2 * n)
        = (‖X.det‖ * ‖Y.det‖) ^ ((-(1 : ℝ) / (2 * (n : ℝ))) * ((2 * n : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
      _ = (‖X.det‖ * ‖Y.det‖) ^ (-1 : ℝ) := by
          congr 1
          push_cast
          field_simp [hn_ne]
      _ = (‖X.det‖ * ‖Y.det‖)⁻¹ := Real.rpow_neg_one _
  have hpow_eq : |2 * r - r ^ 2| ^ n = (r ^ 2) ^ n := by
    have hXnorm : ‖X.det‖ ≠ 0 := (norm_pos_iff.mpr hXd).ne'
    have h1 : |2 * r - r ^ 2| ^ n = (‖X.det‖ * ‖Y.det‖)⁻¹ := by
      rw [mul_inv, mul_comm (‖X.det‖⁻¹)]
      exact eq_div_of_mul_eq hXnorm hnorm_det.symm |>.trans (div_eq_mul_inv _ _)
    rw [h1, ← hr_pow]
    ring
  have habs_eq : |2 * r - r ^ 2| = r ^ 2 :=
    (pow_left_inj₀ (abs_nonneg _) (sq_nonneg r) hn_pos.ne').mp hpow_eq
  have hr_one : r = 1 := by
    rcases abs_eq (sq_nonneg r) |>.mp habs_eq with hpos | hneg
    · have hsq : r * r = r := by linarith
      exact mul_left_cancel₀ hr_pos.ne' (by linarith)
    · exfalso
      have h0 : 2 * r = 0 := by linarith
      linarith
  have hfactor : scaledDenmanBeaversFactor X Y = 1 := by
    rw [hr_coe, hr_one, Complex.ofReal_one]
  have hYinv_eq_X : Y⁻¹ = X := by
    rw [hYinv_eq, hr_one]
    norm_num
  have hY_eq : Y = X⁻¹ := by
    have hYd_unit : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
    rw [← Matrix.nonsing_inv_nonsing_inv Y hYd_unit, hYinv_eq_X]
  have hsq : X ^ 2 = A := by
    rw [sq, ← hA, hYinv_eq_X]
  exact ⟨hfactor, hY_eq, hsq⟩

end ScaledDenmanBeavers

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma isUnit_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    IsUnit (Matrix.diagonal d) ↔ ∀ i, d i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

private lemma inv_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma scaledDenmanBeaversStep_diagonal_fin_two {d e : Fin 2 → ℂ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) :
    let μ := scaledDenmanBeaversFactor (Matrix.diagonal d) (Matrix.diagonal e)
    scaledDenmanBeaversStep (Matrix.diagonal d) (Matrix.diagonal e) =
      (Matrix.diagonal fun i ↦ 2⁻¹ * (μ * d i + μ⁻¹ * (e i)⁻¹),
       Matrix.diagonal fun i ↦ 2⁻¹ * (μ * e i + μ⁻¹ * (d i)⁻¹)) := by
  intro μ
  rw [scaledDenmanBeaversStep_def, inv_diagonal_eq hd, inv_diagonal_eq he]
  change ((2⁻¹ : ℂ) • (μ • Matrix.diagonal d + μ⁻¹ • Matrix.diagonal fun i ↦ (e i)⁻¹),
    (2⁻¹ : ℂ) • (μ • Matrix.diagonal e + μ⁻¹ • Matrix.diagonal fun i ↦ (d i)⁻¹)) = _
  ext i j <;> by_cases hij : i = j <;> simp [hij, mul_add]

private lemma scaledDenmanBeaversFactor_diagonal_fin_two (d e : Fin 2 → ℂ) :
    scaledDenmanBeaversFactor (Matrix.diagonal d) (Matrix.diagonal e) =
      ((‖d 0 * d 1‖ * ‖e 0 * e 1‖) ^ (-(1 : ℝ) / 4) : ℝ) := by
  rw [scaledDenmanBeaversFactor_def, Matrix.det_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_two, Fin.prod_univ_two, Fintype.card_fin]
  norm_num

private lemma rpow_neg_one_fourth_eq {P y : ℝ} (hP : 0 < P) (hy : 0 < y) (hpow : y ^ 4 = P⁻¹) :
    P ^ (-(1 : ℝ) / 4) = y := by
  have hr_pos : 0 < P ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hP _
  have hr_pow : (P ^ (-(1 : ℝ) / 4)) ^ 4 = y ^ 4 := by
    calc (P ^ (-(1 : ℝ) / 4)) ^ 4
        = P ^ ((-(1 : ℝ) / 4) * (4 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
      _ = P ^ (-1 : ℝ) := by norm_num
      _ = P⁻¹ := Real.rpow_neg_one P
      _ = y ^ 4 := hpow.symm
  exact (pow_left_inj₀ hr_pos.le hy.le (by norm_num)).mp hr_pow

private lemma diagonal_four_one_step_one :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    let r : ℝ := Real.sqrt 2
    scaledDenmanBeaversSeq A 1 =
      (Matrix.diagonal ![(3 : ℂ) / (r : ℂ), (3 : ℂ) / (2 * (r : ℂ))],
       Matrix.diagonal ![(3 : ℂ) / (4 * (r : ℂ)), (3 : ℂ) / (2 * (r : ℂ))]) := by
  intro A r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq_c : (r : ℂ) ^ 2 = 2 := by exact_mod_cast hr_sq
  rw [scaledDenmanBeaversSeq_succ, scaledDenmanBeaversSeq_zero]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1]
  have hd : ∀ i : Fin 2, (![(4 : ℂ), 1] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have he : ∀ i : Fin 2, (![(1 : ℂ), 1] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hfac : scaledDenmanBeaversFactor (Matrix.diagonal ![(4 : ℂ), 1])
      (Matrix.diagonal ![(1 : ℂ), 1]) = (r⁻¹ : ℂ) := by
    rw [scaledDenmanBeaversFactor_diagonal_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm : ‖(4 : ℂ) * 1‖ * ‖(1 : ℂ) * 1‖ = 4 := by norm_num
    rw [hnorm]
    have h4 : (4 : ℝ) ^ (-(1 : ℝ) / 4) = r⁻¹ := by
      refine rpow_neg_one_fourth_eq (by norm_num) (inv_pos.mpr hr_pos) ?_
      calc (r⁻¹) ^ 4 = ((r ^ 2) ^ 2)⁻¹ := by ring
        _ = 4⁻¹ := by rw [hr_sq]; norm_num
    rw [h4, Complex.ofReal_inv]
  rw [scaledDenmanBeaversStep_diagonal_fin_two hd he, hfac]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp [hr_ne]; ring_nf; rw [hr_sq_c]; norm_num
    · field_simp [hr_ne]; ring_nf; rw [hr_sq_c]; norm_num

private lemma diagonal_four_one_step_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    scaledDenmanBeaversSeq A 2 =
      (Matrix.diagonal ![2, 1], Matrix.diagonal ![2⁻¹, 1]) := by
  intro A
  set r : ℝ := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [scaledDenmanBeaversSeq_succ, diagonal_four_one_step_one]
  set d : Fin 2 → ℂ := ![(3 : ℂ) / (r : ℂ), (3 : ℂ) / (2 * (r : ℂ))]
  set e : Fin 2 → ℂ := ![(3 : ℂ) / (4 * (r : ℂ)), (3 : ℂ) / (2 * (r : ℂ))]
  have hd : ∀ i : Fin 2, d i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact div_ne_zero (by norm_num) hr_ne
    · exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hr_ne)
  have he : ∀ i : Fin 2, e i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hr_ne)
    · exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hr_ne)
  have hfac : scaledDenmanBeaversFactor (Matrix.diagonal d) (Matrix.diagonal e) =
      ((2 * r / 3 : ℝ) : ℂ) := by
    rw [scaledDenmanBeaversFactor_diagonal_fin_two]
    have hnorm1 : ‖d 0 * d 1‖ = 9 / 4 := by
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hprod : ((3 : ℂ) / (r : ℂ)) * ((3 : ℂ) / (2 * (r : ℂ))) = (9 / 4 : ℝ) := by
        have hr_sq_c : (r : ℂ) ^ 2 = 2 := by exact_mod_cast hr_sq
        field_simp [hr_ne]; ring_nf; rw [hr_sq_c]; norm_num
      rw [hprod, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hnorm2 : ‖e 0 * e 1‖ = 9 / 16 := by
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hprod : ((3 : ℂ) / (4 * (r : ℂ))) * ((3 : ℂ) / (2 * (r : ℂ))) = (9 / 16 : ℝ) := by
        have hr_sq_c : (r : ℂ) ^ 2 = 2 := by exact_mod_cast hr_sq
        field_simp [hr_ne]; ring_nf; rw [hr_sq_c]; norm_num
      rw [hprod, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hnorm1, hnorm2]
    have hnum : (9 / 4 : ℝ) * (9 / 16) = 81 / 64 := by norm_num
    rw [hnum]
    have hrpow : (81 / 64 : ℝ) ^ (-(1 : ℝ) / 4) = 2 * r / 3 := by
      refine rpow_neg_one_fourth_eq (by norm_num) (by positivity) ?_
      calc (2 * r / 3) ^ 4 = 16 * (r ^ 2) ^ 2 / 81 := by ring
        _ = (81 / 64)⁻¹ := by rw [hr_sq]; norm_num
    rw [hrpow]
  rw [scaledDenmanBeaversStep_diagonal_fin_two hd he, hfac]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [d, e]
    · field_simp [hr_ne]; norm_num
    · field_simp [hr_ne]; norm_num

private lemma diagonal_two_one_fixed :
    scaledDenmanBeaversStep (Matrix.diagonal ![(2 : ℂ), 1]) (Matrix.diagonal ![(2 : ℂ)⁻¹, 1]) =
      (Matrix.diagonal ![(2 : ℂ), 1], Matrix.diagonal ![(2 : ℂ)⁻¹, 1]) := by
  have hd : ∀ i : Fin 2, (![(2 : ℂ), 1] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have he : ∀ i : Fin 2, (![(2 : ℂ)⁻¹, 1] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hfac : scaledDenmanBeaversFactor (Matrix.diagonal ![(2 : ℂ), 1])
      (Matrix.diagonal ![(2 : ℂ)⁻¹, 1]) = 1 := by
    rw [scaledDenmanBeaversFactor_diagonal_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm : ‖(2 : ℂ) * 1‖ * ‖(2 : ℂ)⁻¹ * 1‖ = 1 := by norm_num
    rw [hnorm, Real.one_rpow, Complex.ofReal_one]
  rw [scaledDenmanBeaversStep_diagonal_fin_two hd he, hfac]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **Non-degenerate `Fin 2` inverse-scaling and scaled Denman–Beavers witness**: for
`A = diag(4, 1)`, `spectrum ℂ A ⊆ Complex.slitPlane`, `principalMatrixRootPow2 A 1 = diag(2, 1)`,
`principalMatrixLog A = 2 • principalMatrixLog (diag(2, 1))`, and `scaledDenmanBeaversSeq A`
stabilizes exactly at `(diag(2, 1), diag(2⁻¹, 1))` for all steps `k ≥ 2` (and hence converges to
that fixed point). -/
theorem scaledDenmanBeaversSeq_diagonal_four_one_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2⁻¹, 1]
    spectrum ℂ A ⊆ Complex.slitPlane ∧
      principalMatrixRootPow2 A 1 = R ∧
      PaperLib.LieAlgebra.principalMatrixLog A =
        (2 : ℂ) • PaperLib.LieAlgebra.principalMatrixLog R ∧
      R ^ 2 = A ∧
      (∀ k : ℕ, 2 ≤ k → scaledDenmanBeaversSeq A k = (R, Y)) ∧
      Filter.Tendsto (scaledDenmanBeaversSeq A) Filter.atTop (𝓝 (R, Y)) := by
  intro A R Y
  have hA_spec : spectrum ℂ A ⊆ Complex.slitPlane := by
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [Complex.mem_slitPlane_iff]
  have hlogA : PaperLib.LieAlgebra.principalMatrixLog A =
      Matrix.diagonal ![Complex.log 4, Complex.log 1] := by
    rw [LieAlgebra.principalMatrixLog_eq_holoCalc hA_spec]
    have hdiag := PaperLib.Matrix.holoCalc_diagonal (n := Fin 2) Complex.isOpen_slitPlane
      (d := ![(4 : ℂ), 1]) (fun i ↦ by fin_cases i <;> simp [Complex.mem_slitPlane_iff])
      differentiableOn_complex_log
    refine hdiag.trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hroot : principalMatrixRootPow2 A 1 = R := by
    rw [principalMatrixRootPow2_def, pow_one, hlogA]
    have hsmul : (2 : ℂ)⁻¹ • Matrix.diagonal ![Complex.log 4, Complex.log 1] =
        Matrix.diagonal ![Complex.log 2, 0] := by
      have hlog4 : (2 : ℂ)⁻¹ * Complex.log 4 = Complex.log 2 := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      ext i j; fin_cases i <;> fin_cases j <;> simp [hlog4]
    rw [hsmul, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  have hscale : PaperLib.LieAlgebra.principalMatrixLog A =
      (2 : ℂ) • PaperLib.LieAlgebra.principalMatrixLog R := by
    have h := principalMatrixLog_eq_two_pow_smul_principalMatrixRootPow2 hA_spec 1
    simpa [pow_one, hroot] using h
  have hR2 : R ^ 2 = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, R, sq, Matrix.mul_apply]; norm_num
  have hseq : ∀ k : ℕ, 2 ≤ k → scaledDenmanBeaversSeq A k = (R, Y) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using diagonal_four_one_step_two
    | succ m ih =>
      rw [Nat.succ_add, scaledDenmanBeaversSeq_succ, ih (by omega)]
      exact diagonal_two_one_fixed
  have htend : Filter.Tendsto (scaledDenmanBeaversSeq A) Filter.atTop (𝓝 (R, Y)) :=
    tendsto_atTop_of_eventually_const fun k hk ↦ hseq k hk
  exact ⟨hA_spec, hroot, hscale, hR2, hseq, htend⟩

/-- **Branch-cut sharpness witness**: for `A = diag(-1, 1)`, `-1 ∉ Complex.slitPlane`, so
`PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A = 0` (the default value outside the
holomorphic locus), whereas `PaperLib.LieAlgebra.principalMatrixLog A = diag(π i, 0) ≠ 0` and
satisfies `NormedSpace.exp (PaperLib.LieAlgebra.principalMatrixLog A) = A`. -/
theorem principalMatrixLog_branch_cut_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 : ℂ), 1]
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Real.pi * Complex.I, 0]
    ¬ (spectrum ℂ A ⊆ Complex.slitPlane) ∧
      PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A = 0 ∧
      PaperLib.LieAlgebra.principalMatrixLog A = L ∧
      PaperLib.LieAlgebra.principalMatrixLog A ≠ 0 ∧
      NormedSpace.exp (PaperLib.LieAlgebra.principalMatrixLog A) = A := by
  intro A L
  have hnot : ¬ (spectrum ℂ A ⊆ Complex.slitPlane) := by
    intro hsub
    have hmem : (-1 : ℂ) ∈ spectrum ℂ A := by
      rw [spectrum_diagonal]
      exact ⟨0, rfl⟩
    have hslit := hsub hmem
    simp [Complex.mem_slitPlane_iff] at hslit
    norm_num at hslit
  have hholo : PaperLib.Matrix.holoCalc Complex.slitPlane Complex.log A = 0 := by
    rw [PaperLib.Matrix.holoCalc_def, ContinuousLinearMap.holoCalc_def]
    have hnot_op : ¬ (IsOpen Complex.slitPlane ∧
        spectrum ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) ⊆ Complex.slitPlane) := by
      rintro ⟨_, hsub⟩
      change spectrum ℂ ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv A) ⊆
        Complex.slitPlane at hsub
      rw [AlgEquiv.spectrum_eq] at hsub
      exact hnot hsub
    split_ifs with h_op
    · exact (hnot_op h_op).elim
    · exact map_zero _
  have hexpL : NormedSpace.exp L = A := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, ← Complex.exp_eq_exp_ℂ]
  have hL_eq : PaperLib.LieAlgebra.principalMatrixLog A = L := by
    refine (LieAlgebra.principalMatrixLog_unique_of_exp_spectrum hexpL ?_).symm
    intro μ hμ
    rw [spectrum_diagonal] at hμ
    obtain ⟨i, rfl⟩ := hμ
    fin_cases i <;> simp [Real.pi_pos, Real.pi_pos.le]
  have hne : PaperLib.LieAlgebra.principalMatrixLog A ≠ 0 := by
    rw [hL_eq]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [L, Real.pi_ne_zero, Complex.I_ne_zero] at h00
  exact ⟨hnot, hholo, hL_eq, hne, hL_eq ▸ hexpL⟩

end Witnesses

end NumericalAnalysis
