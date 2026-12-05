module

public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.RandomMatrixUniversality.WignerEntryTruncation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Real-Symmetric Wigner Entry Truncation and Wigner--GOE Interpolation

Under standard Lean axioms, entry-level truncation, recentering, exact `N⁻¹` off-diagonal variance
normalization,
high-probability `ℓ²` operator-norm closeness, and continuous real Wigner--GOE interpolation with
uniform `θ`-independent moment bounds and sub-Gaussian `ℓ²` operator-norm tails for real symmetric
(`β = 1`) standard Wigner ensembles.

## Main declarations
* Real symmetric reconstruction: `realSymmOfCoord`, `realSymmOfCoord_def`,
  `realSymmOfCoord_apply_of_le`, `realSymmOfCoord_apply_of_gt`, `isHermitian_realSymmOfCoord`,
  `isRealSymmetricEnsemble_realSymmOfCoord`.
* Real-symmetric entry truncation: `truncRealCoord`, `truncRealCoord_def`, `truncRealWignerMatrix`,
  `truncRealWignerMatrix_def`, `isHermitian_truncRealWignerMatrix`,
  `isRealSymmetricEnsemble_truncRealWignerMatrix`, `measurable_truncRealWignerMatrix_apply`.
* Normalized truncated real Wigner ensembles: `IsNormalizedTruncRealWigner`,
  `exists_isNormalizedTruncRealWigner`, `truncRealWignerMatrix_l2_opNorm_sub_tail`,
  `exists_isNormalizedTruncRealWigner_gaussianEnsemble_one`, `not_isNormalizedTruncRealWigner_zero`.
* Continuous real Wigner--GOE interpolation: `interpRealWignerGoe`, `interpRealWignerGoe_def`,
  `interpRealWignerGoe_zero`, `interpRealWignerGoe_pi_div_two`, `isHermitian_interpRealWignerGoe`,
  `isRealSymmetricEnsemble_interpRealWignerGoe`, `measurable_interpRealWignerGoe_apply`,
  `IsNormalizedTruncRealWigner.isAsymptoticWignerMatrix_interpRealWignerGoe`,
  `interpRealMomentSeq`, `interpRealMomentSeq_def`, `hasUniformMoments_interpRealWignerGoe_seq`,
  `measureReal_interpRealWignerGoe_l2_opNorm_gt_le`,
  `IsNormalizedTruncRealWigner.measureReal_interpRealWignerGoe_l2_opNorm_gt_le`.
-/

public section
noncomputable section

open Complex Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### 1. Real symmetric reconstruction from upper-triangular real coordinates -/
section RealSymmCoords

/-- Reconstruct a complex-valued real-symmetric `N × N` matrix from upper-triangular real coords. -/
def realSymmOfCoord {N : ℕ} (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ if i ≤ j then (x (i, j) : ℂ) else (x (j, i) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.realSymmOfCoord`. -/
theorem realSymmOfCoord_def {N : ℕ} (x : Fin N × Fin N → ℝ) :
    realSymmOfCoord x = fun i j ↦ if i ≤ j then (x (i, j) : ℂ) else (x (j, i) : ℂ) := (rfl)

/-- Upper-triangular (including diagonal) entry of `ProbabilityTheory.realSymmOfCoord`. -/
@[simp] theorem realSymmOfCoord_apply_of_le {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (h : i ≤ j) : realSymmOfCoord x i j = (x (i, j) : ℂ) := by
  change (if i ≤ j then (x (i, j) : ℂ) else (x (j, i) : ℂ)) = _; simp [h]

/-- Strictly lower-triangular entry of `ProbabilityTheory.realSymmOfCoord`. -/
@[simp] theorem realSymmOfCoord_apply_of_gt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (h : j < i) : realSymmOfCoord x i j = (x (j, i) : ℂ) := by
  change (if i ≤ j then (x (i, j) : ℂ) else (x (j, i) : ℂ)) = _; simp [h.not_ge]

/-- Every matrix reconstructed by `ProbabilityTheory.realSymmOfCoord` is Hermitian. -/
theorem isHermitian_realSymmOfCoord {N : ℕ} (x : Fin N × Fin N → ℝ) :
    (realSymmOfCoord x).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [realSymmOfCoord_apply_of_gt x hij, realSymmOfCoord_apply_of_le x hij.le]; simp
  · rw [realSymmOfCoord_apply_of_le x le_rfl]; simp
  · rw [realSymmOfCoord_apply_of_le x hji.le, realSymmOfCoord_apply_of_gt x hji]; simp

/-- Every random matrix family built via `realSymmOfCoord` belongs to `IsRealSymmetricEnsemble`. -/
theorem isRealSymmetricEnsemble_realSymmOfCoord {Ω : Type*} {N : ℕ} (X : Ω → Fin N × Fin N → ℝ) :
    IsRealSymmetricEnsemble (fun ω ↦ realSymmOfCoord (X ω)) := by
  rw [isRealSymmetricEnsemble_def]; intro ω i j; rcases le_or_gt i j with hij | hji
  · rw [realSymmOfCoord_apply_of_le _ hij]; simp
  · rw [realSymmOfCoord_apply_of_gt _ hji]; simp

private def symmUpperIdx {N : ℕ} (i j : Fin N) : Fin N × Fin N := if i ≤ j then (i, j) else (j, i)

private lemma symmUpperIdx_self {N : ℕ} (i : Fin N) : symmUpperIdx i i = (i, i) := by
  simp [symmUpperIdx]

private lemma symmUpperIdx_ne_of_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    (symmUpperIdx i j).1 ≠ (symmUpperIdx i j).2 := by
  dsimp only [symmUpperIdx]; split_ifs; exacts [h, h.symm]

private lemma realSymmOfCoord_eq_symmUpperIdx {N : ℕ} (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    realSymmOfCoord x i j = (x (symmUpperIdx i j) : ℂ) := by
  rcases le_or_gt i j with hij | hji
  · rw [realSymmOfCoord_apply_of_le _ hij]; simp [symmUpperIdx, hij]
  · rw [realSymmOfCoord_apply_of_gt _ hji]; simp [symmUpperIdx, hji.not_ge]

private lemma realSymmOfCoord_re {N : ℕ} (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    (realSymmOfCoord x i j).re = x (symmUpperIdx i j) := by
  rw [realSymmOfCoord_eq_symmUpperIdx]; simp

private lemma realSymmOfCoord_sub {N : ℕ} (x y : Fin N × Fin N → ℝ) :
    realSymmOfCoord x - realSymmOfCoord y = realSymmOfCoord (fun p ↦ x p - y p) := by
  ext i j; simp only [Matrix.sub_apply, realSymmOfCoord_eq_symmUpperIdx, Complex.ofReal_sub]

private lemma ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

private lemma norm_eq_abs_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  conv_lhs => rw [← ofReal_re_of_im_eq_zero hz]
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma realSymmOfCoord_re_of_isHermitian {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hH : M.IsHermitian) (him : ∀ i j : Fin N, (M i j).im = 0) :
    realSymmOfCoord (fun p ↦ (M p.1 p.2).re) = M := by
  ext i j; rcases le_or_gt i j with hij | hji
  · rw [realSymmOfCoord_apply_of_le _ hij]; exact ofReal_re_of_im_eq_zero (him i j)
  · rw [realSymmOfCoord_apply_of_gt _ hji]
    have hconj : M i j = star (M j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hH i) j).symm
    rw [show (M j i).re = (M i j).re by simpa [Complex.star_def] using (congr_arg re hconj).symm]
    exact ofReal_re_of_im_eq_zero (him i j)

private lemma norm_realSymmOfCoord_apply {N : ℕ} (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    ‖realSymmOfCoord x i j‖ = |x (symmUpperIdx i j)| := by
  rw [realSymmOfCoord_eq_symmUpperIdx, Complex.norm_real, Real.norm_eq_abs]

private lemma measurable_realSymmOfCoord_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : Fin N × Fin N → Ω → ℝ} (hmeas : ∀ p : Fin N × Fin N, Measurable (X p)) (i j : Fin N) :
    Measurable fun ω ↦ realSymmOfCoord (fun p ↦ X p ω) i j := by
  simp_rw [realSymmOfCoord_eq_symmUpperIdx]
  exact Complex.measurable_ofReal.comp (hmeas (symmUpperIdx i j))
end RealSymmCoords

/-! ### 2. Real-symmetric entry truncation, recentering, and `N⁻¹` off-diagonal rescaling -/
section TruncRealCore

/-- Truncated, recentered, and variance-normalized (`N⁻¹` off-diagonal) real coordinate `p` of `H`
at cutoff `N^(-1/2 + τ)`. -/
def truncRealCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) (ω : Ω) : ℝ :=
  let raw := fun ω' ↦ if |(H ω' p.1 p.2).re| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)
    then (H ω' p.1 p.2).re else 0
  let c := fun ω' ↦ raw ω' - ∫ ω'', raw ω'' ∂P
  if p.1 = p.2 then c ω else (Real.sqrt ((N : ℝ) * ∫ ω', (c ω') ^ 2 ∂P))⁻¹ * c ω

/-- Definitional expansion of `ProbabilityTheory.truncRealCoord`. -/
theorem truncRealCoord_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) (ω : Ω) :
    truncRealCoord H P τ p ω =
      let raw := fun ω' ↦ if |(H ω' p.1 p.2).re| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)
        then (H ω' p.1 p.2).re else 0
      let c := fun ω' ↦ raw ω' - ∫ ω'', raw ω'' ∂P
      if p.1 = p.2 then c ω else (Real.sqrt ((N : ℝ) * ∫ ω', (c ω') ^ 2 ∂P))⁻¹ * c ω := (rfl)

/-- Truncated, recentered, and `N⁻¹` off-diagonal variance-normalized real Wigner matrix. -/
def truncRealWignerMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  realSymmOfCoord (fun p ↦ truncRealCoord H P τ p ω)

/-- Definitional expansion of `ProbabilityTheory.truncRealWignerMatrix`. -/
theorem truncRealWignerMatrix_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (ω : Ω) :
    truncRealWignerMatrix H P τ ω = realSymmOfCoord (fun p ↦ truncRealCoord H P τ p ω) := (rfl)

/-- `ProbabilityTheory.truncRealWignerMatrix` is pointwise Hermitian. -/
theorem isHermitian_truncRealWignerMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (ω : Ω) :
    (truncRealWignerMatrix H P τ ω).IsHermitian := isHermitian_realSymmOfCoord _

/-- `ProbabilityTheory.truncRealWignerMatrix` belongs to `IsRealSymmetricEnsemble`. -/
theorem isRealSymmetricEnsemble_truncRealWignerMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) :
    IsRealSymmetricEnsemble (truncRealWignerMatrix H P τ) :=
  isRealSymmetricEnsemble_realSymmOfCoord _

private def rawRealTrunc {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (τ : ℝ)
    (p : Fin N × Fin N) (ω : Ω) : ℝ :=
  if |(H ω p.1 p.2).re| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) then (H ω p.1 p.2).re else 0

private lemma abs_rawRealTrunc_le {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (τ : ℝ)
    (p : Fin N × Fin N) (ω : Ω) : |rawRealTrunc H τ p ω| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) := by
  unfold rawRealTrunc; split_ifs with hle
  exacts [hle, by simpa using Real.rpow_nonneg (Nat.cast_nonneg N) _]

private def rawRealMean {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) : ℝ :=
  ∫ ω, rawRealTrunc H τ p ω ∂P

private def rawRealVar {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) : ℝ :=
  ∫ ω, (rawRealTrunc H τ p ω - rawRealMean H P τ p) ^ 2 ∂P

private def truncRealScale {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then 1 else (Real.sqrt ((N : ℝ) * rawRealVar H P τ p))⁻¹

private lemma truncRealCoord_eq_scale_mul {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) (ω : Ω) :
    truncRealCoord H P τ p ω =
      truncRealScale H P τ p * (rawRealTrunc H τ p ω - rawRealMean H P τ p) := by
  rw [truncRealCoord_def]; dsimp only [truncRealScale, rawRealTrunc, rawRealMean, rawRealVar]
  split_ifs <;> simp

private def realCoordTruncMap (L m s x : ℝ) : ℝ := s * ((if |x| ≤ L then x else 0) - m)

private lemma measurable_realCoordTruncMap (L m s : ℝ) : Measurable (realCoordTruncMap L m s) :=
  measurable_const.mul ((Measurable.ite (measurableSet_le continuous_abs.measurable
    measurable_const) measurable_id measurable_const).sub measurable_const)

private lemma measurable_truncRealCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) : Measurable (truncRealCoord H P τ p) := by
  rw [show truncRealCoord H P τ p = (realCoordTruncMap ((N : ℝ) ^ (-(1 : ℝ) / 2 + τ))
      (rawRealMean H P τ p) (truncRealScale H P τ p)) ∘ (fun ω ↦ (H ω p.1 p.2).re) from
    funext fun ω ↦ truncRealCoord_eq_scale_mul H P τ p ω]
  exact (measurable_realCoordTruncMap _ _ _).comp (Complex.measurable_re.comp (hmeas p.1 p.2))

/-- Each entry of `truncRealWignerMatrix` is measurable whenever `H` is entrywise measurable. -/
theorem measurable_truncRealWignerMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (τ : ℝ) (i j : Fin N) : Measurable fun ω ↦ truncRealWignerMatrix H P τ ω i j :=
  measurable_realSymmOfCoord_apply (fun p ↦ measurable_truncRealCoord hmeas P τ p) i j
end TruncRealCore

/-! ### 3. Normalized truncated real Wigner ensembles, existence, and operator-norm closeness -/
section NormalizedTruncRealWigner

/-- Normalization, upper-triangular independence, exact `N⁻¹` off-diagonal variance, and entrywise
boundedness of a truncated real-symmetric Wigner ensemble at cutoff scale `N^(-1/2 + τ)`. -/
structure IsNormalizedTruncRealWigner {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (c₂ τ : ℝ) : Prop where
  /-- Every matrix realization is Hermitian. -/
  isHermitian : ∀ ω, (H ω).IsHermitian
  /-- Every matrix realization has purely real entries (`β = 1` symmetry class). -/
  isRealSymmetric : IsRealSymmetricEnsemble H
  /-- Every matrix entry is measurable. -/
  measurable_entry : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j
  /-- Upper-triangular real entries `(H ω i j).re` (`i ≤ j`) are mutually independent under `P`. -/
  indep_upper :
    iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ (H ω p.1.1 p.1.2).re) P
  /-- Every matrix entry has mean-zero real part. -/
  integral_re_eq_zero : ∀ i j : Fin N, ∫ ω, (H ω i j).re ∂P = 0
  /-- Every off-diagonal real part has exact variance `N⁻¹`. -/
  integral_sq_offDiag : ∀ i j : Fin N, i ≠ j → ∫ ω, ((H ω i j).re) ^ 2 ∂P = (N : ℝ)⁻¹
  /-- Every diagonal real part has variance at most `c₂ / N`. -/
  integral_sq_diag_le : ∀ i : Fin N, ∫ ω, ((H ω i i).re) ^ 2 ∂P ≤ c₂ / (N : ℝ)
  /-- Every real part is pointwise bounded by `2 * N^(-1/2 + τ)`. -/
  abs_re_le : ∀ ω (i j : Fin N), |(H ω i j).re| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)

section TruncRealProbHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
private lemma integral_sub_mean_sq_real {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - (∫ ω, f ω ∂P) ^ 2 := by
  set m : ℝ := ∫ ω', f ω' ∂P; have hlin := hf.const_mul (2 * m)
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) P := hf2.sub hlin
  rw [show (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * m) * f ω) + m ^ 2 from
      funext fun _ ↦ by ring, integral_add hsub (integrable_const _),
    integral_sub hf2 hlin, integral_const_mul, integral_const, probReal_univ (μ := P), one_smul]
  ring

private lemma integrable_rawRealTrunc {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (τ : ℝ) (p : Fin N × Fin N) :
    Integrable (rawRealTrunc H τ p) P := by
  have hm : Measurable fun ω ↦ (H ω p.1 p.2).re := Complex.measurable_re.comp (hmeas p.1 p.2)
  exact Integrable.of_bound (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm)
      measurable_const) hm measurable_const).aestronglyMeasurable ((N : ℝ) ^ (-(1 : ℝ) / 2 + τ))
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_rawRealTrunc_le H τ p ω)

private lemma integral_truncRealCoord_eq_zero {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (τ : ℝ) (p : Fin N × Fin N) :
    ∫ ω, truncRealCoord H P τ p ω ∂P = 0 := by
  simp_rw [truncRealCoord_eq_scale_mul]
  rw [integral_const_mul, integral_sub (integrable_rawRealTrunc (P := P) hmeas τ p)
    (integrable_const _), integral_const, probReal_univ (μ := P), one_smul]; simp [rawRealMean]

private lemma integral_sq_diag_truncRealCoord_le {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ}
    (hW : IsStandardWignerMatrix H P c₂) (τ : ℝ) (i : Fin N) :
    ∫ ω, (truncRealCoord H P τ (i, i) ω) ^ 2 ∂P ≤ c₂ / (N : ℝ) := by
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp ((isStandardWignerMatrix_def H P c₂).mp hW).1
    with ⟨_, _, _, _, hmeas, _, hlp, _, _, _, _⟩
  have hraw := integrable_rawRealTrunc (P := P) hmeas τ (i, i)
  have hraw2 : Integrable (fun ω ↦ rawRealTrunc H τ (i, i) ω ^ 2) P :=
    Integrable.of_bound (hraw.aestronglyMeasurable.pow 2) (((N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_rawRealTrunc_le H τ (i, i) ω) 2)
  have htr : ∫ ω, (truncRealCoord H P τ (i, i) ω) ^ 2 ∂P =
      ∫ ω, (rawRealTrunc H τ (i, i) ω - rawRealMean H P τ (i, i)) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [truncRealCoord_eq_scale_mul]; simp [truncRealScale])
  have hmono : ∫ ω, rawRealTrunc H τ (i, i) ω ^ 2 ∂P ≤ ∫ ω, wignerRealCoord (H ω) (i, i) ^ 2 ∂P :=
    integral_mono hraw2 (by simpa [wignerRealCoord_diag] using
      (Complex.reCLM.comp_memLp' (hlp i i)).integrable_sq) fun ω ↦ by
      unfold rawRealTrunc; simp only [wignerRealCoord_diag]; split_ifs <;> simp [sq_nonneg]
  rw [htr, rawRealMean, integral_sub_mean_sq_real hraw hraw2]
  linarith [sq_nonneg (∫ ω, rawRealTrunc H τ (i, i) ω ∂P), hmono,
    integral_sq_wignerRealCoord_diag_le hW i]
end TruncRealProbHelpers

private lemma add_pow_le_two_pow_mul_add_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with hab | hba
  · exact ((pow_le_pow_left₀ (by linarith) (by linarith) q).trans_eq (mul_pow 2 b q)).trans
      (by gcongr; linarith [pow_nonneg ha q])
  · exact ((pow_le_pow_left₀ (by linarith) (by linarith) q).trans_eq (mul_pow 2 a q)).trans
      (by gcongr; linarith [pow_nonneg hb q])

private lemma inv_sqrt_mul_rpow_eq_real {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    (Real.sqrt N)⁻¹ * (N : ℝ) ^ τ = (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) := by
  have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h.le, ← Real.rpow_add h]; congr 1; ring

private lemma sqrt_mul_rpow_neg_half_add_real {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    Real.sqrt N * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) = (N : ℝ) ^ τ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hN)]; congr 1; ring

private lemma exists_nat_rpow_ge_real {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ α := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ α⁻¹); refine ⟨max 1 k, le_max_left _ _, fun N hN ↦ ?_⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _)
    (hk.le.trans (Nat.cast_le.mpr ((le_max_right 1 k).trans hN))) hα.le
  rwa [← Real.rpow_mul hC, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h

private lemma l2_opNorm_le_card_mul_of_forall_norm_le_real {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j : Fin N, ‖A i j‖ ≤ M) : ‖A‖ ≤ (N : ℝ) * M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg N) hM) fun x ↦ ?_
  have hcs : (∑ j : Fin N, ‖x j‖) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq x, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun j ↦ ‖x j‖)
  have hrow (i : Fin N) : ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (N : ℝ) * M ^ 2 * ‖x‖ ^ 2 := by
    have hi : ‖(A *ᵥ x.ofLp) i‖ ≤ M * ∑ j : Fin N, ‖x j‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le (Finset.univ : Finset (Fin N)) (fun j ↦ A i j * x j)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    exact ((pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg M)).trans_eq (by ring))
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [EuclideanSpace.norm_sq_eq]
  exact ((Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply]).trans_le
    (Finset.sum_le_sum fun i _ ↦ hrow i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

section TruncRealAsymptotics
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
variable {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {P : ∀ N, Measure (Ω N)} {c₂ : ℝ} {μ : ℕ → ℝ}
private lemma realEntry_memLp_and_moment_le
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂) (hmom : HasUniformMoments H P μ)
    {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N) {q : ℕ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ Real.sqrt N * (H N ω p.1 p.2).re) q (P N) ∧
    Integrable (fun ω ↦ |Real.sqrt N * (H N ω p.1 p.2).re| ^ q) (P N) ∧
    ∫ ω, |Real.sqrt N * (H N ω p.1 p.2).re| ^ q ∂(P N) ≤ μ q := by
  have hW' := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1
  have hm := ((hasUniformMoments_def H P μ).mp hmom q hq).2 N hN p.1 p.2
  have hle (ω : Ω N) : ‖Real.sqrt N * (H N ω p.1 p.2).re‖ ≤
      ‖((Real.sqrt N : ℝ) : ℂ) * H N ω p.1 p.2‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (H N ω p.1 p.2)) (Real.sqrt_nonneg _)
  have hmem : MemLp (fun ω ↦ Real.sqrt N * (H N ω p.1 p.2).re) q (P N) := hm.1.mono
    (measurable_const.mul (Complex.measurable_re.comp (hW'.2.2.2.2.1 p.1 p.2))).aestronglyMeasurable
    (.of_forall hle)
  have hint_q : Integrable (fun ω ↦ |Real.sqrt N * (H N ω p.1 p.2).re| ^ q) (P N) := by
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow (by omega)
  exact ⟨hmem, hint_q, (integral_mono hint_q (hm.1.integrable_norm_pow (by omega)) fun ω ↦
    pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hle ω) q).trans hm.2⟩

variable [∀ N, IsProbabilityMeasure (P N)]
private lemma truncRealCoord_moment_le_of_scale
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂) (hmom : HasUniformMoments H P μ)
    {τ : ℝ} {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N)
    (hs0 : 0 ≤ truncRealScale (H N) (P N) τ p) (hs43 : truncRealScale (H N) (P N) τ p ≤ 4 / 3)
    {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun ω ↦ |Real.sqrt N * truncRealCoord (H N) (P N) τ p ω| ^ q) (P N) ∧
    ∫ ω, |Real.sqrt N * truncRealCoord (H N) (P N) τ p ω| ^ q ∂(P N) ≤
      (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) := by
  have hμ1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
  have hmeas := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1
  have hmq := realEntry_memLp_and_moment_le hW hmom hN p hq
  have hm1 := realEntry_memLp_and_moment_le hW hmom hN p le_rfl
  have hraw (ω : Ω N) : |Real.sqrt N * rawRealTrunc (H N) τ p ω| ≤
      |Real.sqrt N * (H N ω p.1 p.2).re| := by
    unfold rawRealTrunc; split_ifs; exacts [le_rfl, by rw [mul_zero, abs_zero]; exact abs_nonneg _]
  have hmμ1 : |Real.sqrt N * rawRealMean (H N) (P N) τ p| ≤ μ 1 := by
    rw [rawRealMean, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans ((integral_mono
      ((integrable_rawRealTrunc hmeas τ p).const_mul _).abs
      (by simpa only [pow_one] using hm1.2.1) hraw).trans (by simpa only [pow_one] using hm1.2.2))
  have hpt (ω : Ω N) : |Real.sqrt N * truncRealCoord (H N) (P N) τ p ω| ^ q ≤
      (8 / 3 : ℝ) ^ q * (|Real.sqrt N * (H N ω p.1 p.2).re| ^ q + (μ 1) ^ q) := by
    have hbase : |Real.sqrt N * truncRealCoord (H N) (P N) τ p ω| ≤
        (4 / 3 : ℝ) * (|Real.sqrt N * (H N ω p.1 p.2).re| + μ 1) := by
      rw [show Real.sqrt N * truncRealCoord (H N) (P N) τ p ω = truncRealScale (H N) (P N) τ p *
          (Real.sqrt N * rawRealTrunc (H N) τ p ω - Real.sqrt N * rawRealMean (H N) (P N) τ p) by
          rw [truncRealCoord_eq_scale_mul]; ring, abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hs43 ((abs_sub _ _).trans (by linarith [hraw ω, hmμ1]))
        (abs_nonneg _) (by norm_num)
    exact ((pow_le_pow_left₀ (abs_nonneg _) hbase q).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (add_pow_le_two_pow_mul_add_real (abs_nonneg _) hμ1.le q)
        (by positivity)).trans_eq (by rw [← mul_assoc, ← mul_pow]; norm_num))
  have hsum := hmq.2.1.add (integrable_const ((μ 1) ^ q))
  have hint : Integrable (fun ω ↦ |Real.sqrt N * truncRealCoord (H N) (P N) τ p ω| ^ q) (P N) :=
    (hsum.const_mul ((8 / 3 : ℝ) ^ q)).mono' ((continuous_abs.measurable.comp (measurable_const.mul
      (measurable_truncRealCoord hmeas (P N) τ p))).pow_const q).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) q)]; exact hpt ω)
  refine ⟨hint, (integral_mono hint (hsum.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]; simp only [Pi.add_apply]
  rw [integral_add hmq.2.1 (integrable_const _), integral_const,
    probReal_univ (μ := P N), one_smul]; gcongr; exact hmq.2.2

section WithHyp
variable (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
variable (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
variable (hmom : HasUniformMoments H P μ)
include hW hsym hmom

private lemma rawReal_tail_bounds {τ : ℝ} {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N)
    {q : ℕ} (hq : 3 ≤ q) :
    (P N).real {ω | (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) < |(H N ω p.1 p.2).re|} ≤
      μ q / ((N : ℝ) ^ τ) ^ q ∧
    Real.sqrt N * |rawRealMean (H N) (P N) τ p| ≤ μ q / ((N : ℝ) ^ τ) ^ (q - 1) ∧
    (p.1 ≠ p.2 → 0 ≤ 1 - (N : ℝ) * rawRealVar (H N) (P N) τ p ∧
      1 - (N : ℝ) * rawRealVar (H N) (P N) τ p ≤
        μ q / ((N : ℝ) ^ τ) ^ (q - 2) + (μ q / ((N : ℝ) ^ τ) ^ (q - 1)) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hsqpos := Real.sqrt_pos.mpr hNpos
  set L : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + τ); set T : ℝ := (N : ℝ) ^ τ
  set μ₀ := rawRealMean (H N) (P N) τ p; set v := rawRealVar (H N) (P N) τ p
  have hTpos : 0 < T := Real.rpow_pos_of_pos hNpos τ
  rcases (isStandardWignerMatrix_def _ _ _).mp (hW N hN) with ⟨hA, hoff⟩
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hA
    with ⟨_, _, _, _, hmeas, _, hlp, hmean_c, _, _, _⟩
  have hmq := realEntry_memLp_and_moment_le hW hmom hN p (by omega : 1 ≤ q)
  set Z : Ω N → ℝ := fun ω ↦ Real.sqrt N * (H N ω p.1 p.2).re
  set rawZ : Ω N → ℝ := fun ω ↦ if |Z ω| ≤ T then Z ω else 0
  have hZ_eq (ω : Ω N) : |(H N ω p.1 p.2).re| ≤ L ↔ |Z ω| ≤ T := by
    dsimp only [Z]; rw [abs_mul, abs_of_pos hsqpos, ← le_div_iff₀' hsqpos, div_eq_inv_mul,
      inv_sqrt_mul_rpow_eq_real hN τ]
  have hrawZ (ω : Ω N) : rawZ ω = Real.sqrt N * rawRealTrunc (H N) τ p ω := by
    dsimp only [rawZ, rawRealTrunc, Z]; by_cases hle : |(H N ω p.1 p.2).re| ≤ L
    · rw [ite_eq_left ((hZ_eq ω).mp hle), ite_eq_left hle]
    · rw [ite_eq_right (mt (hZ_eq ω).mpr hle), ite_eq_right hle, mul_zero]
  have hmZ : ∫ ω, rawZ ω ∂(P N) = Real.sqrt N * μ₀ := by
    simp_rw [hrawZ]; exact integral_const_mul _ _
  have hZ_int : Integrable Z (P N) := hmq.1.integrable (by exact_mod_cast (by omega : 1 ≤ q))
  have hrawZ_int : Integrable rawZ (P N) :=
    ((integrable_rawRealTrunc hmeas τ p).const_mul _).congr (.of_forall fun ω ↦ (hrawZ ω).symm)
  have hpow {k : ℕ} (hk : k ≤ q) {ω : Ω N} (hle : ¬|Z ω| ≤ T) :
      |Z ω| ^ k ≤ |Z ω| ^ q / T ^ (q - k) := by
    rw [le_div_iff₀ (pow_pos hTpos (q - k))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTpos.le (lt_of_not_ge hle).le _)
      (pow_nonneg (abs_nonneg _) k)).trans_eq (by rw [← pow_add, show k + (q - k) = q by omega])
  have hre0 : ∫ ω, (H N ω p.1 p.2).re ∂(P N) = 0 := by
    simpa [hmean_c p.1 p.2] using
      Complex.reCLM.integral_comp_comm ((hlp p.1 p.2).integrable one_le_two)
  have hmean : Real.sqrt N * |μ₀| ≤ μ q / T ^ (q - 1) := by
    have hZ0 : ∫ ω, Z ω ∂(P N) = 0 := by dsimp only [Z]; rw [integral_const_mul, hre0, mul_zero]
    rw [← abs_of_pos hsqpos, ← abs_mul, ← hmZ, ← sub_zero (∫ ω, rawZ ω ∂(P N)), ← hZ0,
      ← integral_sub hrawZ_int hZ_int]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hrawZ_int.sub hZ_int).abs
      (hmq.2.1.div_const (T ^ (q - 1))) fun ω ↦ by
        dsimp only [rawZ, Pi.sub_apply]; split_ifs with hle
        · rw [sub_self, abs_zero]; positivity
        · simpa only [zero_sub, abs_neg, pow_one] using hpow (k := 1) (by omega) hle).trans
      (by rw [integral_div]; exact div_le_div_of_nonneg_right hmq.2.2 (pow_nonneg hTpos.le _)))
  refine ⟨(le_div_iff₀' (pow_pos hTpos q)).mpr <| (mul_le_mul_of_nonneg_left (measureReal_mono
      fun ω hω ↦ pow_le_pow_left₀ hTpos.le (lt_of_not_ge (mt (hZ_eq ω).mpr (not_le.mpr hω))).le q)
      (pow_nonneg hTpos.le q)).trans ((mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (P N) fun ω ↦ pow_nonneg (abs_nonneg (Z ω)) q) hmq.2.1 (T ^ q)).trans
        hmq.2.2), hmean, fun hp ↦ ?_⟩
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) (P N) :=
    (hmq.1.mono_exponent (by exact_mod_cast (by omega : 2 ≤ q))).integrable_sq
  have hr2 : Integrable (fun ω ↦ rawZ ω ^ 2) (P N) :=
    Integrable.of_bound (hrawZ_int.aestronglyMeasurable.pow 2) (T ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by dsimp only [rawZ]; split_ifs with hle; exacts [hle, by simpa using hTpos.le]) 2)
  have hre_sq_off : ∫ ω, ((H N ω p.1 p.2).re) ^ 2 ∂(P N) = (N : ℝ)⁻¹ :=
    (integral_congr_ae (.of_forall fun ω ↦ by
      rw [norm_eq_abs_re_of_im_eq_zero
        ((isRealSymmetricEnsemble_def _).mp (hsym N hN) ω p.1 p.2), sq_abs])).trans
      (hoff p.1 p.2 hp)
  have hZ2m : ∫ ω, Z ω ^ 2 ∂(P N) = 1 := by
    rw [show (fun ω ↦ Z ω ^ 2) = fun ω ↦ (N : ℝ) * ((H N ω p.1 p.2).re) ^ 2 from
        funext fun ω ↦ by dsimp only [Z]; rw [mul_pow, Real.sq_sqrt hNpos.le],
      integral_const_mul, hre_sq_off, mul_inv_cancel₀ hNpos.ne']
  have hNv : (N : ℝ) * v = ∫ ω, rawZ ω ^ 2 ∂(P N) - (Real.sqrt N * μ₀) ^ 2 := by
    rw [show v = ∫ ω, (rawRealTrunc (H N) τ p ω - μ₀) ^ 2 ∂(P N) from rfl, ← integral_const_mul,
      show (fun ω ↦ (N : ℝ) * (rawRealTrunc (H N) τ p ω - μ₀) ^ 2) =
        fun ω ↦ (rawZ ω - ∫ ω', rawZ ω' ∂(P N)) ^ 2 from
        funext fun ω ↦ by rw [hmZ, hrawZ ω, ← mul_sub, mul_pow, Real.sq_sqrt hNpos.le],
      integral_sub_mean_sq_real hrawZ_int hr2, hmZ]
  have hdn : 0 ≤ ∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) :=
    integral_nonneg fun ω ↦ by dsimp only [rawZ]; split_ifs <;> simp [sq_nonneg]
  have hdl : ∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) ≤ μ q / T ^ (q - 2) :=
    (integral_mono (hZ2.sub hr2) (hmq.2.1.div_const (T ^ (q - 2))) fun ω ↦ by
      dsimp only [rawZ, Pi.sub_apply]; split_ifs with hle
      · rw [sub_self]; positivity
      · simpa only [zero_pow two_ne_zero, sub_zero, sq_abs] using
          hpow (k := 2) (by omega) hle).trans
      (by rw [integral_div]; exact div_le_div_of_nonneg_right hmq.2.2 (pow_nonneg hTpos.le _))
  have hm2 : (Real.sqrt N * μ₀) ^ 2 ≤ (μ q / T ^ (q - 1)) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_pos hsqpos]; exact pow_le_pow_left₀ (by positivity) hmean 2
  rw [show 1 - (N : ℝ) * v = ∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) + (Real.sqrt N * μ₀) ^ 2 by
    rw [integral_sub hZ2 hr2, hZ2m, hNv]; ring]
  exact ⟨by positivity, by linarith⟩

private lemma rawReal_good_bounds {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (hT : max (2 * μ 3) (8 * (μ 3 + (μ 3) ^ 2)) ≤ (N : ℝ) ^ τ) (p : Fin N × Fin N) :
    |rawRealMean (H N) (P N) τ p| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) / 2 ∧
    0 ≤ truncRealScale (H N) (P N) τ p ∧ truncRealScale (H N) (P N) τ p ≤ 4 / 3 ∧
    (p.1 ≠ p.2 → 9 / 16 ≤ (N : ℝ) * rawRealVar (H N) (P N) τ p ∧
      1 ≤ truncRealScale (H N) (P N) τ p ∧
      truncRealScale (H N) (P N) τ p - 1 ≤ 1 - (N : ℝ) * rawRealVar (H N) (P N) τ p) := by
  have hsqpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  set T : ℝ := (N : ℝ) ^ τ; set v := rawRealVar (H N) (P N) τ p
  set s := truncRealScale (H N) (P N) τ p
  have hTge1 : 1 ≤ T := Real.one_le_rpow (by exact_mod_cast hN) hτ.le
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hTge1
  have htb := rawReal_tail_bounds hW hsym hmom hN p (τ := τ) (q := 3) le_rfl
  have hm_le : |rawRealMean (H N) (P N) τ p| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) / 2 := by
    have h3 : |rawRealMean (H N) (P N) τ p| ≤ (Real.sqrt N)⁻¹ * (T / 2) := by
      rw [inv_mul_eq_div, le_div_iff₀' hsqpos]
      refine (show Real.sqrt N * |rawRealMean (H N) (P N) τ p| ≤ μ 3 / T ^ 2 by
        simpa [T] using htb.2.1).trans ?_
      rw [div_le_div_iff₀ (pow_pos hTpos 2) zero_lt_two]
      nlinarith [(le_max_left (2 * μ 3) _).trans hT, show T ≤ T ^ 3 by nlinarith]
    rw [← inv_sqrt_mul_rpow_eq_real hN τ]; linarith
  have hoff (hp : p.1 ≠ p.2) : 9 / 16 ≤ (N : ℝ) * v ∧ 1 ≤ s ∧ s ≤ 4 / 3 ∧
      s - 1 ≤ 1 - (N : ℝ) * v := by
    have hv := htb.2.2 hp; have hle1 : (N : ℝ) * v ≤ 1 := by linarith [hv.1]
    have hdef : 1 - N * v ≤ μ 3 / T + (μ 3 / T ^ 2) ^ 2 := by simpa [T, v] using hv.2
    have hT2 : (μ 3 / T ^ 2) ^ 2 ≤ (μ 3) ^ 2 / T := by
      rw [div_pow, div_le_div_iff₀ (pow_pos (pow_pos hTpos 2) 2) hTpos]
      have hT4 : T ≤ (T ^ 2) ^ 2 := by
        simpa [← pow_mul] using pow_le_pow_right₀ hTge1 (by omega : 1 ≤ 4)
      nlinarith [sq_nonneg (μ 3)]
    have hdiv : (μ 3 + (μ 3) ^ 2) / T ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℝ) < 8)]
      linarith [(le_max_right (2 * μ 3) _).trans hT]
    have h916 : 9 / 16 ≤ (N : ℝ) * v := by rw [add_div] at hdiv; linarith
    set r := Real.sqrt ((N : ℝ) * v)
    have hr34 : (3 / 4 : ℝ) ≤ r := by
      rw [show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr1 : r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
    rw [show s = r⁻¹ by simp [s, truncRealScale, hp, r, v]]
    refine ⟨h916, (one_le_inv₀ (by linarith)).mpr hr1,
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith), ?_⟩
    have hprod : (r⁻¹ - 1) * (r * (1 + r)) = 1 - (N : ℝ) * v := by
      have hsq : r ^ 2 = (N : ℝ) * v := Real.sq_sqrt (by linarith)
      field_simp [(by linarith : (0 : ℝ) < r).ne']; nlinarith
    nlinarith [show 1 ≤ r * (1 + r) by nlinarith,
      show 0 ≤ r⁻¹ - 1 from sub_nonneg.mpr ((one_le_inv₀ (by linarith)).mpr hr1)]
  refine ⟨hm_le, by dsimp only [s, truncRealScale]; split_ifs <;> positivity, ?_,
    fun hp ↦ let ⟨h1, h2, _, h4⟩ := hoff hp; ⟨h1, h2, h4⟩⟩
  by_cases hp : p.1 = p.2
  · rw [show s = 1 by simp [s, truncRealScale, hp]]; norm_num
  · exact (hoff hp).2.2.1

/-- For all sufficiently large `N ≥ N₀`, `truncRealWignerMatrix` satisfies
`IsNormalizedTruncRealWigner` along with explicit uniform `L^q` moment bounds on its `√N`-rescaled
real entries. -/
theorem exists_isNormalizedTruncRealWigner {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ N, N₀ ≤ N →
        IsNormalizedTruncRealWigner (truncRealWignerMatrix (H N) (P N) τ) (P N) c₂ τ) ∧
      (∀ q, 1 ≤ q → ∀ N, N₀ ≤ N → ∀ i j,
        ∫ ω, |Real.sqrt N * (truncRealWignerMatrix (H N) (P N) τ ω i j).re| ^ q ∂(P N) ≤
          (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q)) := by
  have hμ3 := ((hasUniformMoments_def H P μ).mp hmom 3 (by norm_num)).1
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_nat_rpow_ge_real
    (le_trans (by positivity : (0 : ℝ) ≤ 2 * μ 3) (le_max_left _ (8 * (μ 3 + (μ 3) ^ 2)))) hτ
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_, fun q hq N hN i j ↦ ?_⟩
  · have hN1 : 1 ≤ N := hN₀1.trans hN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        ((isStandardWignerMatrix_def _ _ _).mp (hW N hN1)).1
      with ⟨_, _, _, _, hmeas, hind, _, _, _, _, _⟩
    have habs_coord (ω : Ω N) (p : Fin N × Fin N) :
        |truncRealCoord (H N) (P N) τ p ω| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) := by
      have hg := rawReal_good_bounds hW hsym hmom hτ hN1 (hN₀ N hN) p
      rw [truncRealCoord_eq_scale_mul, abs_mul, abs_of_nonneg hg.2.1]
      exact (mul_le_mul hg.2.2.1 (show |rawRealTrunc (H N) τ p ω - rawRealMean (H N) (P N) τ p| ≤
          3 / 2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) from
          (abs_sub _ _).trans (by linarith [abs_rawRealTrunc_le (H N) τ p ω, hg.1]))
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine ⟨isHermitian_truncRealWignerMatrix _ _ _,
      isRealSymmetricEnsemble_truncRealWignerMatrix _ _ _,
      measurable_truncRealWignerMatrix_apply hmeas _ _, ?_,
      fun i j ↦ by
        simp_rw [truncRealWignerMatrix_def, realSymmOfCoord_re]
        exact integral_truncRealCoord_eq_zero hmeas τ (symmUpperIdx i j),
      fun i j hij ↦ ?_,
      fun i ↦ by
        simp_rw [truncRealWignerMatrix_def, realSymmOfCoord_re, symmUpperIdx_self]
        exact integral_sq_diag_truncRealCoord_le (hW N hN1) τ i,
      fun ω i j ↦ by
        rw [truncRealWignerMatrix_def, realSymmOfCoord_re]; exact habs_coord ω (symmUpperIdx i j)⟩
    · let φ : {p : Fin N × Fin N // p.1 ≤ p.2} → ℂ → ℝ := fun u z ↦
        realCoordTruncMap ((N : ℝ) ^ (-(1 : ℝ) / 2 + τ))
          (rawRealMean (H N) (P N) τ u.1) (truncRealScale (H N) (P N) τ u.1) z.re
      refine (hind.comp φ (fun _ ↦ (measurable_realCoordTruncMap _ _ _).comp
        Complex.measurable_re)).congr fun u ↦ .of_forall fun ω ↦ ?_
      dsimp only [Function.comp_def, φ]
      rw [truncRealWignerMatrix_def, realSymmOfCoord_apply_of_le _ u.2, Complex.ofReal_re]
      exact (truncRealCoord_eq_scale_mul (H N) (P N) τ u.1 ω).symm
    · set p := symmUpperIdx i j; have hp : p.1 ≠ p.2 := symmUpperIdx_ne_of_ne hij
      have hg := (rawReal_good_bounds hW hsym hmom hτ hN1 (hN₀ N hN) p).2.2.2 hp
      set v := rawRealVar (H N) (P N) τ p; have hv_pos : 0 < (N : ℝ) * v := by linarith [hg.1]
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_pos
      simp_rw [truncRealWignerMatrix_def, realSymmOfCoord_re]
      change ∫ ω, (truncRealCoord (H N) (P N) τ p ω) ^ 2 ∂(P N) = (N : ℝ)⁻¹
      simp_rw [truncRealCoord_eq_scale_mul, mul_pow]
      rw [integral_const_mul, show truncRealScale (H N) (P N) τ p = (Real.sqrt ((N : ℝ) * v))⁻¹
        by simp [truncRealScale, hp, v], inv_pow, Real.sq_sqrt hv_pos.le]
      change ((N : ℝ) * v)⁻¹ * v = _; field_simp [hNpos.ne', hv_ne]
  · set p := symmUpperIdx i j
    have hg := rawReal_good_bounds hW hsym hmom hτ (hN₀1.trans hN) (hN₀ N hN) p
    simp_rw [truncRealWignerMatrix_def, realSymmOfCoord_re]
    exact (truncRealCoord_moment_le_of_scale hW hmom (hN₀1.trans hN) p hg.2.1 hg.2.2.1 hq).2

private lemma realCoord_diff_le_on_good {τ D : ℝ} (hτ : 0 < τ) {q N : ℕ} (hq3 : 3 ≤ q)
    (hq_exp : D + τ + 3 ≤ ((q - 2 : ℕ) : ℝ) * τ) (hN1 : 1 ≤ N)
    (hT3 : max (2 * μ 3) (8 * (μ 3 + (μ 3) ^ 2)) ≤ (N : ℝ) ^ τ)
    (hCN : 3 * μ q + (μ q) ^ 2 ≤ (N : ℝ)) {ω : Ω N} {p : Fin N × Fin N}
    (hgood : |(H N ω p.1 p.2).re| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) :
    |(H N ω p.1 p.2).re - truncRealCoord (H N) (P N) τ p ω| ≤ (N : ℝ) ^ (-D) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hNge1 : (1 : ℝ) ≤ N := by norm_cast
  have hμq := ((hasUniformMoments_def H P μ).mp hmom q (by omega)).1
  set T : ℝ := (N : ℝ) ^ τ; set s := truncRealScale (H N) (P N) τ p
  set m := rawRealMean (H N) (P N) τ p
  have htbq := rawReal_tail_bounds hW hsym hmom hN1 p (τ := τ) hq3
  have hgb := rawReal_good_bounds hW hsym hmom hτ hN1 hT3 p
  have hdiv_T {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : q - 2 ≤ k) :
      a / T ^ k ≤ a * (N : ℝ) ^ (-(D + τ + 3)) := by
    rw [div_eq_mul_inv, Real.rpow_neg hNpos.le]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hNpos _) ?_) ha
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    exact (Real.rpow_le_rpow_of_exponent_le hNge1 hq_exp).trans (Real.rpow_le_rpow_of_exponent_le
      hNge1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le))
  have hm_le : |m| ≤ μ q * (N : ℝ) ^ (-(D + τ + 3)) := (le_mul_of_one_le_left (abs_nonneg _)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hNge1)).trans
    (htbq.2.1.trans (hdiv_T hμq.le (by omega)))
  rw [truncRealCoord_eq_scale_mul,
    show rawRealTrunc (H N) τ p ω = (H N ω p.1 p.2).re from ite_eq_left hgood,
    show (H N ω p.1 p.2).re - s * ((H N ω p.1 p.2).re - m) =
      -(s - 1) * (H N ω p.1 p.2).re + s * m by ring]
  have htermB : |s * m| ≤ 2 * μ q * (N : ℝ) ^ (-(D + 3)) := by
    rw [abs_mul, abs_of_nonneg hgb.2.1]
    have h1 := (mul_le_mul hgb.2.2.1 hm_le (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNge1 (z := -(D + 3)) (by linarith)) hμq.le)
        (by norm_num))
    linarith [show (0 : ℝ) ≤ μ q * (N : ℝ) ^ (-(D + 3)) by positivity]
  have htermA : |-(s - 1) * (H N ω p.1 p.2).re| ≤
      (μ q + (μ q) ^ 2) * (N : ℝ) ^ (-(D + 3)) := by
    by_cases hp : p.1 = p.2
    · rw [show s = 1 by simp [s, truncRealScale, hp], sub_self, neg_zero, zero_mul, abs_zero]
      positivity
    · have hoff := hgb.2.2.2 hp; have hvq := (htbq.2.2 hp).2
      have hterm1 := hdiv_T hμq.le (k := q - 2) le_rfl
      have hterm2 : (μ q / T ^ (q - 1)) ^ 2 ≤ (μ q) ^ 2 * (N : ℝ) ^ (-(D + τ + 3)) := by
        rw [div_pow, ← pow_mul]; exact hdiv_T (sq_nonneg _) (by omega)
      have hs_sub : s - 1 ≤ (μ q + μ q ^ 2) * N ^ (-(D + τ + 3)) := by linarith [hoff.2.2]
      rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hoff.2.1)]
      exact (mul_le_mul hs_sub (hgood.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (z := τ)
        (by linarith))) (abs_nonneg _) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring)
  calc |-(s - 1) * (H N ω p.1 p.2).re + s * m|
      ≤ (3 * μ q + (μ q) ^ 2) * (N : ℝ) ^ (-(D + 3)) :=
        ((abs_add_le _ _).trans (add_le_add htermA htermB)).trans_eq (by ring)
    _ ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(D + 3)) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hCN (by positivity)
    _ = (N : ℝ) ^ (-(D + 2)) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-D + -1) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    _ = (N : ℝ) ^ (-D) / (N : ℝ) := by rw [Real.rpow_add hNpos, Real.rpow_neg_one, div_eq_mul_inv]

/-- High-probability `ℓ²` operator-norm closeness between `H` and `truncRealWignerMatrix`. -/
theorem truncRealWignerMatrix_l2_opNorm_sub_tail {τ : ℝ} (hτ : 0 < τ) {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      (P N).real {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncRealWignerMatrix (H N) (P N) τ ω‖} ≤
        (N : ℝ) ^ (-D) := by
  let q : ℕ := Nat.ceil ((D + τ + 3) / τ) + 2
  have hq3 : 3 ≤ q := by
    have : 1 ≤ Nat.ceil ((D + τ + 3) / τ) := Nat.ceil_pos.mpr (div_pos (by linarith) hτ); omega
  have hq_exp : D + τ + 3 ≤ ((q - 2 : ℕ) : ℝ) * τ := by
    rw [show q - 2 = Nat.ceil ((D + τ + 3) / τ) by omega]; exact (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hμq := ((hasUniformMoments_def H P μ).mp hmom q (by omega)).1
  have hμ3 := ((hasUniformMoments_def H P μ).mp hmom 3 (by norm_num)).1
  obtain ⟨N_v, hNv1, hNv⟩ := exists_nat_rpow_ge_real
    (le_trans (by positivity : (0 : ℝ) ≤ 2 * μ 3) (le_max_left _ (8 * (μ 3 + (μ 3) ^ 2)))) hτ
  obtain ⟨N_c, hNc⟩ := exists_nat_gt (3 * μ q + (μ q) ^ 2)
  refine ⟨max N_v N_c, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hNv1.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hNge1 : (1 : ℝ) ≤ N := by norm_cast
  have hT3 := hNv N ((le_max_left _ _).trans hN)
  have hCN : 3 * μ q + (μ q) ^ 2 ≤ (N : ℝ) :=
    hNc.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  set L : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)
  have hsub_union : {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncRealWignerMatrix (H N) (P N) τ ω‖} ⊆
      ⋃ p : Fin N × Fin N, {ω | L < |(H N ω p.1 p.2).re|} := by
    intro ω hω; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hH_rec := realSymmOfCoord_re_of_isHermitian ((hW N hN1).isHermitian ω)
      ((isRealSymmetricEnsemble_def _).mp (hsym N hN1) ω)
    have hdiff_eq : H N ω - truncRealWignerMatrix (H N) (P N) τ ω =
        realSymmOfCoord (fun p ↦ (H N ω p.1 p.2).re - truncRealCoord (H N) (P N) τ p ω) := by
      conv_lhs => rw [← hH_rec, truncRealWignerMatrix_def]
      exact realSymmOfCoord_sub _ _
    have hop := l2_opNorm_le_card_mul_of_forall_norm_le_real
      (A := H N ω - truncRealWignerMatrix (H N) (P N) τ ω) (M := (N : ℝ) ^ (-D) / (N : ℝ))
      (by positivity) fun i j ↦ by
        rw [hdiff_eq, norm_realSymmOfCoord_apply]
        exact realCoord_diff_le_on_good hW hsym hmom hτ hq3 hq_exp hN1 hT3 hCN
          (hnot (symmUpperIdx i j))
    rw [mul_div_cancel₀ _ hNpos.ne'] at hop; exact not_lt.mpr hop hω
  have hTpow_q : (N : ℝ) ^ (D + 3) ≤ ((N : ℝ) ^ τ) ^ q := by
    have h1 : ((q - 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by nlinarith [hq_exp, hτ])
  calc (P N).real {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncRealWignerMatrix (H N) (P N) τ ω‖}
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
          (P N).real {ω | L < |(H N ω p.1 p.2).re|} :=
        (measureReal_mono hsub_union).trans (by
          simpa only [Finset.mem_univ, iUnion_true] using
            measureReal_biUnion_finset_le (μ := P N) (Finset.univ : Finset (Fin N × Fin N))
              (fun p ↦ {ω | L < |(H N ω p.1 p.2).re|}))
    _ ≤ ((N : ℝ) ^ 2) * (μ q / ((N : ℝ) ^ τ) ^ q) :=
        (Finset.sum_le_sum fun p _ ↦
          (rawReal_tail_bounds hW hsym hmom hN1 p (τ := τ) hq3).1).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq])
    _ ≤ ((N : ℝ) ^ 2) * ((N : ℝ) * (N : ℝ) ^ (-(D + 3))) := by
        gcongr
        refine (show μ q / ((N : ℝ) ^ τ) ^ q ≤ μ q * (N : ℝ) ^ (-(D + 3)) by
          rw [div_eq_mul_inv, Real.rpow_neg hNpos.le]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hTpow_q) hμq.le).trans ?_
        gcongr; linarith [sq_nonneg (μ q)]
    _ = (N : ℝ) ^ (-D) := by
        rw [show (N : ℝ) ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-(D + 3))) =
            (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(D + 3)) by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
          ← Real.rpow_add hNpos]; congr 1; ring
end WithHyp
end TruncRealAsymptotics

/-- Active witness: for all sufficiently large `N ≥ 2`, the truncated GOE matrix satisfies
`IsNormalizedTruncRealWigner` with `(c₂, τ) = (2, 1 / 200)`. -/
theorem exists_isNormalizedTruncRealWigner_gaussianEnsemble_one :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      IsNormalizedTruncRealWigner
        (truncRealWignerMatrix (gaussianEnsemble 1 N) (gaussianMatrixMeasure N) (1 / 200))
        (gaussianMatrixMeasure N) 2 (1 / 200) := by
  obtain ⟨N₀, _, hnorm, _⟩ := exists_isNormalizedTruncRealWigner
    (fun N hN ↦ isStandardWignerMatrix_gaussianEnsemble_one N (by omega))
    (fun N _ ↦ isRealSymmetricEnsemble_gaussianEnsemble_one N)
    hasUniformMoments_gaussianEnsemble_one (by norm_num : (0 : ℝ) < 1 / 200)
  exact ⟨max 2 N₀, le_max_left _ _, fun N hN ↦ hnorm N ((le_max_right 2 N₀).trans hN)⟩

/-- Negative witness: for `2 ≤ N`, the identically zero ensemble fails
`IsNormalizedTruncRealWigner` for all `(c₂, τ)` due to vanishing off-diagonal variance. -/
theorem not_isNormalizedTruncRealWigner_zero {N : ℕ} (hN : 2 ≤ N) (c₂ τ : ℝ) :
    ¬ IsNormalizedTruncRealWigner (fun _ : Fin N × Fin N → ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℂ))
      (gaussianMatrixMeasure N) c₂ τ := by
  intro h; have hoff := h.integral_sq_offDiag ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simp only [Matrix.zero_apply, zero_re, zero_pow two_ne_zero, integral_zero] at hoff
  exact (inv_pos.mpr (Nat.cast_pos.mpr (by omega))).ne hoff
end NormalizedTruncRealWigner

/-! ### 4. Real Wigner--GOE interpolation, `IsAsymptoticWignerMatrix`, and operator-norm tail -/
section InterpRealGoe

/-- Continuous trigonometric interpolation between `A` and an independent GOE (`β = 1`) matrix. -/
def interpRealWignerGoe {Ω : Type*} {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℂ) (θ : ℝ)
    (p : Ω × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 1 N p.2

/-- Definitional expansion of `ProbabilityTheory.interpRealWignerGoe`. -/
theorem interpRealWignerGoe_def {Ω : Type*} {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℂ) (θ : ℝ)
    (p : Ω × (Fin N × Fin N → ℝ)) :
    interpRealWignerGoe A θ p = Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 1 N p.2 := (rfl)

/-- At `θ = 0`, `interpRealWignerGoe A 0` recovers `A`. -/
@[simp] theorem interpRealWignerGoe_zero {Ω : Type*} {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℂ)
    (p : Ω × (Fin N × Fin N → ℝ)) : interpRealWignerGoe A 0 p = A p.1 := by
  simp [interpRealWignerGoe_def]

/-- At `θ = π / 2`, `interpRealWignerGoe A (π / 2)` recovers `gaussianEnsemble 1 N`. -/
@[simp] theorem interpRealWignerGoe_pi_div_two {Ω : Type*} {N : ℕ}
    (A : Ω → Matrix (Fin N) (Fin N) ℂ) (p : Ω × (Fin N × Fin N → ℝ)) :
    interpRealWignerGoe A (Real.pi / 2) p = gaussianEnsemble 1 N p.2 := by
  simp [interpRealWignerGoe_def]

/-- `interpRealWignerGoe` is pointwise Hermitian whenever `A` is pointwise Hermitian. -/
theorem isHermitian_interpRealWignerGoe {Ω : Type*} {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ω, (A ω).IsHermitian) (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) :
    (interpRealWignerGoe A θ p).IsHermitian :=
  ((hA p.1).smul (by simp [IsSelfAdjoint])).add
    ((isHermitian_gaussianEnsemble 1 N p.2).smul (by simp [IsSelfAdjoint]))

/-- `interpRealWignerGoe` belongs to `IsRealSymmetricEnsemble` whenever `A` does. -/
theorem isRealSymmetricEnsemble_interpRealWignerGoe {Ω : Type*} {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hA : IsRealSymmetricEnsemble A) (θ : ℝ) :
    IsRealSymmetricEnsemble (interpRealWignerGoe A θ) := by
  rw [isRealSymmetricEnsemble_def] at hA ⊢; intro p i j
  have hG := (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussianEnsemble_one N)
    p.2 i j
  simp [interpRealWignerGoe_def, Complex.real_smul, hA p.1 i j, hG]

private def goeCoordScale (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then (Real.sqrt N)⁻¹ * Real.sqrt 2 else (Real.sqrt N)⁻¹

private lemma gaussianEnsemble_one_eq_realSymmOfCoord {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g = realSymmOfCoord (fun p ↦ goeCoordScale N p * g p) := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij, realSymmOfCoord_apply_of_le _ hij.le]
    simp [goeCoordScale, hij.ne]
  · rw [gaussianEnsemble_apply_self_of_eq_one g rfl i, realSymmOfCoord_apply_of_le _ le_rfl]
    simp [goeCoordScale, mul_assoc]
  · rw [gaussianEnsemble_apply_of_gt_of_eq_one g rfl hji, realSymmOfCoord_apply_of_gt _ hji]
    simp [goeCoordScale, hji.ne]

private lemma measurable_gaussianEnsemble_one_apply (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  simp_rw [gaussianEnsemble_one_eq_realSymmOfCoord]
  exact measurable_realSymmOfCoord_apply (fun p ↦ measurable_const.mul (measurable_pi_apply p)) i j

/-- Entrywise measurability of `ProbabilityTheory.interpRealWignerGoe`. -/
theorem measurable_interpRealWignerGoe_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (θ : ℝ) (i j : Fin N) :
    Measurable fun p : Ω × (Fin N × Fin N → ℝ) ↦ interpRealWignerGoe A θ p i j := by
  simp_rw [interpRealWignerGoe_def, Matrix.add_apply, Matrix.smul_apply]
  exact (((hmeas i j).comp measurable_fst).const_smul (Real.cos θ)).add
    (((measurable_gaussianEnsemble_one_apply N i j).comp measurable_snd).const_smul (Real.sin θ))

private lemma interpRealWignerGoe_eq_realSymmOfCoord {Ω : Type*} {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (A ω).IsHermitian)
    (hsym : IsRealSymmetricEnsemble A) (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) :
    interpRealWignerGoe A θ p = realSymmOfCoord (fun q ↦
      Real.cos θ * (A p.1 q.1 q.2).re + Real.sin θ * (goeCoordScale N q * p.2 q)) := by
  conv_lhs =>
    rw [interpRealWignerGoe_def,
      ← realSymmOfCoord_re_of_isHermitian (hH p.1) ((isRealSymmetricEnsemble_def _).mp hsym p.1),
      gaussianEnsemble_one_eq_realSymmOfCoord]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, realSymmOfCoord_eq_symmUpperIdx,
    Complex.real_smul]; push_cast; ring

private lemma iIndepFun_upper_interpRealWignerGoe {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hH : ∀ ω, (A ω).IsHermitian) (hsym : IsRealSymmetricEnsemble A)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hind : iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ (A ω p.1.1 p.1.2).re) P)
    (θ : ℝ) :
    iIndepFun (fun u : {p : Fin N × Fin N // p.1 ≤ p.2} ↦
      fun p : Ω × (Fin N × Fin N → ℝ) ↦ (interpRealWignerGoe A θ p u.1.1 u.1.2).re)
      (P.prod (gaussianMatrixMeasure N)) := by
  let Idx := {p : Fin N × Fin N // p.1 ≤ p.2}
  let X : Idx → Ω → ℝ := fun u ω ↦ (A ω u.1.1 u.1.2).re
  let Y : Idx → (Fin N × Fin N → ℝ) → ℝ := fun u g ↦ g u.1
  have hXm : ∀ u, Measurable (X u) := fun u ↦ Complex.measurable_re.comp (hmeas u.1.1 u.1.2)
  have hYm : ∀ u, Measurable (Y u) := fun u ↦ measurable_pi_apply u.1
  have hY_ind : iIndepFun Y (gaussianMatrixMeasure N) :=
    (iIndepFun_eval_gaussianMatrixMeasure N).precomp Subtype.val_injective
  have hpair : iIndepFun (fun u (p : Ω × (Fin N × Fin N → ℝ)) ↦ (X u p.1, Y u p.2))
      (P.prod (gaussianMatrixMeasure N)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun u ↦
      (((hXm u).comp measurable_fst).prodMk ((hYm u).comp measurable_snd)).aemeasurable).mpr ?_
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ Idx
    have hmX := Measurable.of_eval hXm; have hmY := Measurable.of_eval hYm
    change ((P.prod (gaussianMatrixMeasure N)).map
      (e.symm ∘ Prod.map (fun ω u ↦ X u ω) (fun g u ↦ Y u g))) = _
    rw [← Measure.map_map e.symm.measurable (hmX.prodMap hmY),
      ← Measure.map_prod_map P (gaussianMatrixMeasure N) hmX hmY,
      hind.map_fun_eq_pi_map (fun u ↦ (hXm u).aemeasurable),
      hY_ind.map_fun_eq_pi_map (fun u ↦ (hYm u).aemeasurable),
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ Idx
        (fun u ↦ P.map (X u)) (fun u ↦ (gaussianMatrixMeasure N).map (Y u))).symm.map_eq]
    congr 1; funext u; exact Measure.map_prod_map P (gaussianMatrixMeasure N) (hXm u) (hYm u)
  refine (hpair.comp (fun u (v : ℝ × ℝ) ↦
      Real.cos θ * v.1 + Real.sin θ * (goeCoordScale N u.1 * v.2))
    fun u ↦ by fun_prop).congr fun u ↦ .of_forall fun p ↦ ?_
  dsimp only [Function.comp_def, X, Y]
  rw [interpRealWignerGoe_eq_realSymmOfCoord hH hsym θ p, realSymmOfCoord_apply_of_le _ u.2,
    Complex.ofReal_re]

/-- Every interpolated matrix `interpRealWignerGoe A θ` built from a normalized truncated real
Wigner matrix `A` is an `IsAsymptoticWignerMatrix` on `P.prod (gaussianMatrixMeasure N)` with
parameters `(1, max c₂ 2, max (max c₂ 2) 1)`. -/
theorem IsNormalizedTruncRealWigner.isAsymptoticWignerMatrix_interpRealWignerGoe
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₂ τ : ℝ} (hnorm : IsNormalizedTruncRealWigner A P c₂ τ) (θ : ℝ) :
    IsAsymptoticWignerMatrix (interpRealWignerGoe A θ)
      (P.prod (gaussianMatrixMeasure N)) 1 (max c₂ 2) (max (max c₂ 2) 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; set Q := P.prod (gaussianMatrixMeasure N)
  rcases (isStandardWignerMatrix_def _ _ _).mp
    (isStandardWignerMatrix_gaussianEnsemble_one N hN) with ⟨hG_asymp, hG_off⟩
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hG_asymp
    with ⟨_, _, _, _, _, _, hG_lp, hG_mean, _, _, hG_hi⟩
  have hA_eq (ω : Ω) (i j : Fin N) : A ω i j = ((A ω i j).re : ℂ) :=
    (ofReal_re_of_im_eq_zero ((isRealSymmetricEnsemble_def _).mp hnorm.isRealSymmetric ω i j)).symm
  have hA_lp (i j : Fin N) : MemLp (fun ω ↦ A ω i j) 2 P :=
    MemLp.of_bound (hnorm.measurable_entry i j).aestronglyMeasurable
      (2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) (.of_forall fun ω ↦ by
        rw [hA_eq ω i j, Complex.norm_real, Real.norm_eq_abs]; exact hnorm.abs_re_le ω i j)
  have hA_mean (i j : Fin N) : ∫ ω, A ω i j ∂P = 0 :=
    (integral_congr_ae (.of_forall fun ω ↦ hA_eq ω i j)).trans
      (by rw [integral_complex_ofReal, hnorm.integral_re_eq_zero i j, Complex.ofReal_zero])
  have hfst := measurePreserving_fst (μ := P) (ν := gaussianMatrixMeasure N)
  have hsnd := measurePreserving_snd (μ := P) (ν := gaussianMatrixMeasure N)
  have hM_lp (i j : Fin N) :
      MemLp (fun p : Ω × (Fin N × Fin N → ℝ) ↦ interpRealWignerGoe A θ p i j) 2 Q :=
    MemLp.ae_eq (.of_forall fun p ↦ by simp [Pi.add_apply, interpRealWignerGoe_def, real_smul])
      ((((hA_lp i j).comp_measurePreserving hfst).const_mul ((Real.cos θ : ℝ) : ℂ)).add
        (((hG_lp i j).comp_measurePreserving hsnd).const_mul ((Real.sin θ : ℝ) : ℂ)))
  have hM_mean (i j : Fin N) : ∫ p, interpRealWignerGoe A θ p i j ∂Q = 0 := by
    have h1 : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.cos θ • A p.1 i j) Q :=
      (((hA_lp i j).comp_measurePreserving hfst).integrable one_le_two).smul (Real.cos θ)
    have h2 : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        Real.sin θ • gaussianEnsemble 1 N p.2 i j) Q :=
      (((hG_lp i j).comp_measurePreserving hsnd).integrable one_le_two).smul (Real.sin θ)
    simp_rw [interpRealWignerGoe_def, Matrix.add_apply, Matrix.smul_apply]
    rw [integral_add h1 h2, integral_smul, integral_smul, integral_fun_fst (fun ω ↦ A ω i j),
      integral_fun_snd (fun g ↦ gaussianEnsemble 1 N g i j), hA_mean i j, hG_mean i j]; simp
  have hM_var (i j : Fin N) : ∫ p, ‖interpRealWignerGoe A θ p i j‖ ^ 2 ∂Q =
      Real.cos θ ^ 2 * ∫ ω, ((A ω i j).re) ^ 2 ∂P +
      Real.sin θ ^ 2 * ∫ g, ‖gaussianEnsemble 1 N g i j‖ ^ 2 ∂(gaussianMatrixMeasure N) := by
    have hM_im := (isRealSymmetricEnsemble_def _).mp
      (isRealSymmetricEnsemble_interpRealWignerGoe hnorm.isRealSymmetric θ)
    have hG_im := (isRealSymmetricEnsemble_def _).mp
      (isRealSymmetricEnsemble_gaussianEnsemble_one N)
    have hG_re_lp := Complex.reCLM.comp_memLp' (hG_lp i j)
    have hA_re_lp := Complex.reCLM.comp_memLp' (hA_lp i j)
    have hG_re_mean : ∫ g, (gaussianEnsemble 1 N g i j).re ∂(gaussianMatrixMeasure N) = 0 := by
      simpa [hG_mean i j] using Complex.reCLM.integral_comp_comm ((hG_lp i j).integrable one_le_two)
    have hG_re_sq : ∫ g, ((gaussianEnsemble 1 N g i j).re) ^ 2 ∂(gaussianMatrixMeasure N) =
        ∫ g, ‖gaussianEnsemble 1 N g i j‖ ^ 2 ∂(gaussianMatrixMeasure N) :=
      integral_congr_ae (.of_forall fun g ↦ by
        dsimp only; rw [norm_eq_abs_re_of_im_eq_zero (hG_im g i j), sq_abs])
    let f1 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦ Real.cos θ ^ 2 * ((A p.1 i j).re) ^ 2
    let f2 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦
      (2 * Real.cos θ * Real.sin θ) * ((A p.1 i j).re * (gaussianEnsemble 1 N p.2 i j).re)
    let f3 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦
      Real.sin θ ^ 2 * ((gaussianEnsemble 1 N p.2 i j).re) ^ 2
    have hf1 : Integrable f1 Q := (hfst.integrable_comp_of_integrable
      hA_re_lp.integrable_sq).const_mul _
    have hf2 : Integrable f2 Q :=
      ((hA_re_lp.integrable one_le_two).mul_prod (hG_re_lp.integrable one_le_two)).const_mul _
    have hf3 : Integrable f3 Q := (hsnd.integrable_comp_of_integrable
      hG_re_lp.integrable_sq).const_mul _
    have hpt (p : Ω × (Fin N × Fin N → ℝ)) :
        ‖interpRealWignerGoe A θ p i j‖ ^ 2 = (f1 p + f2 p) + f3 p := by
      rw [norm_eq_abs_re_of_im_eq_zero (hM_im p i j), sq_abs]
      simp only [interpRealWignerGoe_def, Matrix.add_apply, Matrix.smul_apply, Complex.add_re,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        f1, f2, f3]; ring
    simp_rw [hpt]; rw [integral_add (show Integrable (fun p ↦ f1 p + f2 p) Q from hf1.add hf2) hf3,
      integral_add hf1 hf2]
    simp only [Q, f1, f2, f3, integral_const_mul, integral_fun_fst (fun ω ↦ ((A ω i j).re) ^ 2),
      integral_prod_mul (fun ω ↦ (A ω i j).re) (fun g ↦ (gaussianEnsemble 1 N g i j).re),
      integral_fun_snd (fun g ↦ ((gaussianEnsemble 1 N g i j).re) ^ 2),
      probReal_univ, one_smul, hnorm.integral_re_eq_zero i j, hG_re_mean, hG_re_sq]; ring
  have hM_var_off {i j : Fin N} (hij : i ≠ j) :
      ∫ p, ‖interpRealWignerGoe A θ p i j‖ ^ 2 ∂Q = (N : ℝ)⁻¹ := by
    rw [hM_var i j, hnorm.integral_sq_offDiag i j hij, hG_off i j hij, ← add_mul,
      Real.cos_sq_add_sin_sq, one_mul]
  have hM_var_le (i j : Fin N) :
      ∫ p, ‖interpRealWignerGoe A θ p i j‖ ^ 2 ∂Q ≤ max c₂ 2 / (N : ℝ) := by
    by_cases hij : i = j
    · subst hij; rw [hM_var i i]
      refine (add_le_add (mul_le_mul_of_nonneg_left ((hnorm.integral_sq_diag_le i).trans
          (div_le_div_of_nonneg_right (le_max_left c₂ 2) hNpos.le)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ((hG_hi i i).trans
          (div_le_div_of_nonneg_right (le_max_right c₂ 2) hNpos.le)) (sq_nonneg _))).trans_eq
        (by rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul])
    · rw [hM_var_off hij, ← one_div]
      exact div_le_div_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right c₂ 2))
        hNpos.le
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨zero_lt_one, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right c₂ 2),
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ 1),
    isHermitian_interpRealWignerGoe hnorm.isHermitian θ,
    measurable_interpRealWignerGoe_apply hnorm.measurable_entry θ, ?_, hM_lp, hM_mean, fun i ↦ ?_,
    fun i j hij ↦ by rw [hM_var_off hij, one_div], hM_var_le⟩
  · have hind_re := iIndepFun_upper_interpRealWignerGoe hnorm.isHermitian hnorm.isRealSymmetric
      hnorm.measurable_entry hnorm.indep_upper θ
    have hM_im := (isRealSymmetricEnsemble_def _).mp
      (isRealSymmetricEnsemble_interpRealWignerGoe hnorm.isRealSymmetric θ)
    exact (hind_re.comp (fun _ (x : ℝ) ↦ (x : ℂ))
      (fun _ ↦ Complex.measurable_ofReal)).congr fun u ↦ .of_forall fun p ↦
        ofReal_re_of_im_eq_zero (hM_im p u.1.1 u.1.2)
  · set d := ∫ p, ‖interpRealWignerGoe A θ p i i‖ ^ 2 ∂Q
    have hd_nn : 0 ≤ d := integral_nonneg fun _ ↦ sq_nonneg _; have hd_le := hM_var_le i i
    have hsum : ∑ j : Fin N, ∫ p, ‖interpRealWignerGoe A θ p i j‖ ^ 2 ∂Q =
        d + ((N : ℝ) - 1) * (N : ℝ)⁻¹ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
      rw [Finset.sum_congr rfl fun j hj ↦ hM_var_off (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    rw [show ∑ j : Fin N, ∫ p, ‖interpRealWignerGoe A θ p i j‖ ^ 2 ∂Q - 1 = d - 1 / (N : ℝ) by
      rw [hsum]; field_simp [hNpos.ne']; ring]
    have h1N_nn : 0 ≤ 1 / (N : ℝ) := by positivity
    have hB1 := div_le_div_of_nonneg_right (le_max_left (max c₂ 2) 1) hNpos.le
    have hB2 := div_le_div_of_nonneg_right (le_max_right (max c₂ 2) 1) hNpos.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `θ`-independent moment sequence bounding all `√N`-rescaled `L^q` entry moments of
`interpRealWignerGoe (truncRealWignerMatrix ...)` and GOE fallback matrices. -/
def interpRealMomentSeq (μ : ℕ → ℝ) (q : ℕ) : ℝ :=
  2 ^ q * ((8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) + 2 * Real.exp 1 * Real.Gamma ((q : ℝ) + 1))

/-- Definitional expansion of `ProbabilityTheory.interpRealMomentSeq`. -/
theorem interpRealMomentSeq_def (μ : ℕ → ℝ) (q : ℕ) :
    interpRealMomentSeq μ q = 2 ^ q * ((8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) +
      2 * Real.exp 1 * Real.Gamma ((q : ℝ) + 1)) := (rfl)

private lemma isAsymptoticWignerMatrix_goe_snd {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 1 ≤ N) (P : Measure Ω) [IsProbabilityMeasure P] (c₂ : ℝ) :
    IsAsymptoticWignerMatrix (fun p : Ω × (Fin N × Fin N → ℝ) ↦ gaussianEnsemble 1 N p.2)
      (P.prod (gaussianMatrixMeasure N)) 1 (max c₂ 2) (max (max c₂ 2) 1) := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)
    with ⟨_, _, _, hh, hm, hind, hlp, h0, hrow, hlo, hhi⟩
  have hsnd := measurePreserving_snd (μ := P) (ν := gaussianMatrixMeasure N)
  have hvar (i j : Fin N) : ∫ p : Ω × (Fin N × Fin N → ℝ), ‖gaussianEnsemble 1 N p.2 i j‖ ^ 2
      ∂(P.prod (gaussianMatrixMeasure N)) =
      ∫ g, ‖gaussianEnsemble 1 N g i j‖ ^ 2 ∂(gaussianMatrixMeasure N) := by
    rw [integral_fun_snd (fun g ↦ ‖gaussianEnsemble 1 N g i j‖ ^ 2), probReal_univ, one_smul]
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨zero_lt_one, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right c₂ 2),
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ 1),
    fun p ↦ hh p.2, fun i j ↦ (hm i j).comp measurable_snd, ?_,
    fun i j ↦ (hlp i j).comp_measurePreserving hsnd,
    fun i j ↦ by rw [integral_fun_snd (fun g ↦ gaussianEnsemble 1 N g i j), h0 i j, smul_zero],
    fun i ↦ by
      simp_rw [hvar i _]
      exact (hrow i).trans (div_le_div_of_nonneg_right (le_max_right _ 1) (Nat.cast_nonneg N)),
    fun i j hij ↦ by rw [hvar i j]; exact hlo i j hij,
    fun i j ↦ by
      rw [hvar i j]
      exact (hhi i j).trans (div_le_div_of_nonneg_right (le_max_right c₂ 2) (Nat.cast_nonneg N))⟩
  refine (iIndepFun_iff_map_fun_eq_pi_map fun u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
    ((hm u.1.1 u.1.2).comp measurable_snd).aemeasurable).mpr ?_
  have hm_all : Measurable (fun g (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) ↦
      gaussianEnsemble 1 N g u.1.1 u.1.2) := Measurable.of_eval fun u ↦ hm u.1.1 u.1.2
  have h1 : (P.prod (gaussianMatrixMeasure N)).map
      (fun (p : Ω × (Fin N × Fin N → ℝ)) (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) ↦
        ((fun g ↦ gaussianEnsemble 1 N g u.1.1 u.1.2) ∘ Prod.snd) p) =
      (gaussianMatrixMeasure N).map (fun g (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) ↦
        gaussianEnsemble 1 N g u.1.1 u.1.2) :=
    (Measure.map_map hm_all measurable_snd).symm.trans (congrArg _ hsnd.map_eq)
  refine h1.trans ((hind.map_fun_eq_pi_map (fun u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
    (hm u.1.1 u.1.2).aemeasurable)).trans ?_)
  congr 1; funext u
  exact (congrArg _ hsnd.map_eq).symm.trans (Measure.map_map (hm u.1.1 u.1.2) measurable_snd)

/-- For any threshold `N₀` satisfying the normalized truncation conclusions of
`exists_isNormalizedTruncRealWigner` and any angle sequence `θ : ℕ → ℝ`, the patched interpolated
ensemble `M_seq` on `Q N = (P N).prod (gaussianMatrixMeasure N)` is an `IsAsymptoticWignerMatrix`
for every `N ≥ 1` and satisfies `HasUniformMoments` with the `θ`-independent bound
`interpRealMomentSeq μ`. -/
theorem hasUniformMoments_interpRealWignerGoe_seq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {c₂ : ℝ} {μ : ℕ → ℝ}
    (hmom : HasUniformMoments H P μ) {τ : ℝ} {N₀ : ℕ}
    (hnorm : ∀ N, N₀ ≤ N →
      IsNormalizedTruncRealWigner (truncRealWignerMatrix (H N) (P N) τ) (P N) c₂ τ)
    (hcm : ∀ q, 1 ≤ q → ∀ N, N₀ ≤ N → ∀ i j,
      ∫ ω, |Real.sqrt N * (truncRealWignerMatrix (H N) (P N) τ ω i j).re| ^ q ∂(P N) ≤
        (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q)) (θ : ℕ → ℝ) :
    let M_seq : ∀ N, Ω N × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun N ↦
      if N₀ ≤ N then interpRealWignerGoe (truncRealWignerMatrix (H N) (P N) τ) (θ N)
      else fun p ↦ gaussianEnsemble 1 N p.2
    let Q : ∀ N, Measure (Ω N × (Fin N × Fin N → ℝ)) :=
      fun N ↦ (P N).prod (gaussianMatrixMeasure N)
    (∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (M_seq N) (Q N) 1 (max c₂ 2) (max (max c₂ 2) 1)) ∧
      HasUniformMoments M_seq Q (interpRealMomentSeq μ) := by
  intro M_seq Q
  refine ⟨fun N hN ↦ ?_, (hasUniformMoments_def M_seq Q (interpRealMomentSeq μ)).mpr fun q hq ↦ ?_⟩
  · dsimp only [M_seq, Q]; by_cases hN₀ : N₀ ≤ N
    · rw [ite_eq_left hN₀]
      exact (hnorm N hN₀).isAsymptoticWignerMatrix_interpRealWignerGoe hN (θ N)
    · rw [ite_eq_right hN₀]; exact isAsymptoticWignerMatrix_goe_snd hN (P N) c₂
  · have hμq := ((hasUniformMoments_def H P μ).mp hmom q hq).1
    have hμ1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
    have hG_pos : 0 < Real.Gamma ((q : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    refine ⟨by rw [interpRealMomentSeq_def]; positivity, fun N hN i j ↦ ?_⟩
    have hG_mom :=
      ((hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_one q hq).2 N hN i j
    have hsnd := measurePreserving_snd (μ := P N) (ν := gaussianMatrixMeasure N)
    have hG_snd_lp := hG_mom.1.comp_measurePreserving hsnd
    have hG_snd_int : ∫ p, ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N p.2 i j‖ ^ q ∂(Q N) =
        ∫ g, ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j‖ ^ q
          ∂(gaussianMatrixMeasure N) := by
      dsimp only [Q]
      rw [integral_fun_snd (fun g ↦ ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j‖ ^ q),
        probReal_univ, one_smul]
    dsimp only [M_seq]; by_cases hN₀ : N₀ ≤ N
    · rw [ite_eq_left hN₀]; have hn := hnorm N hN₀
      set A := truncRealWignerMatrix (H N) (P N) τ
      have hfst := measurePreserving_fst (μ := P N) (ν := gaussianMatrixMeasure N)
      have hA_im := (isRealSymmetricEnsemble_def _).mp hn.isRealSymmetric
      have hA_norm (ω : Ω N) :
          ‖((Real.sqrt N : ℝ) : ℂ) * A ω i j‖ = |Real.sqrt N * (A ω i j).re| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          norm_eq_abs_re_of_im_eq_zero (hA_im ω i j), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hA_fst_lp : MemLp (fun p : Ω N × (Fin N × Fin N → ℝ) ↦
          ((Real.sqrt N : ℝ) : ℂ) * A p.1 i j) q (Q N) :=
        (MemLp.of_bound ((hn.measurable_entry i j).const_mul
          ((Real.sqrt N : ℝ) : ℂ)).aestronglyMeasurable
          (Real.sqrt N * (2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ))) (.of_forall fun ω ↦ by
            rw [hA_norm ω, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hn.abs_re_le ω i j)
              (Real.sqrt_nonneg _))).comp_measurePreserving hfst
      have hlin (p : Ω N × (Fin N × Fin N → ℝ)) :
          ((Real.sqrt N : ℝ) : ℂ) * interpRealWignerGoe A (θ N) p i j =
            ((Real.cos (θ N) : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * A p.1 i j) +
              ((Real.sin (θ N) : ℝ) : ℂ) *
                (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N p.2 i j) := by
        simp only [interpRealWignerGoe_def, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul]; ring
      have hM_lp : MemLp (fun p : Ω N × (Fin N × Fin N → ℝ) ↦
          ((Real.sqrt N : ℝ) : ℂ) * interpRealWignerGoe A (θ N) p i j) q (Q N) :=
        MemLp.ae_eq (.of_forall fun p ↦ by dsimp only [Pi.add_apply]; exact (hlin p).symm)
          ((hA_fst_lp.const_mul ((Real.cos (θ N) : ℝ) : ℂ)).add
            (hG_snd_lp.const_mul ((Real.sin (θ N) : ℝ) : ℂ)))
      refine ⟨hM_lp, ?_⟩
      have hpt (p : Ω N × (Fin N × Fin N → ℝ)) :
          ‖((Real.sqrt N : ℝ) : ℂ) * interpRealWignerGoe A (θ N) p i j‖ ^ q ≤
            2 ^ q * (|Real.sqrt N * (A p.1 i j).re| ^ q +
              ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N p.2 i j‖ ^ q) :=
        (pow_le_pow_left₀ (norm_nonneg _) (by
          rw [hlin p]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hA_norm p.1]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one (θ N))
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one (θ N))) q).trans
          (add_pow_le_two_pow_mul_add_real (abs_nonneg _) (norm_nonneg _) q)
      have hA_int : Integrable (fun p : Ω N × (Fin N × Fin N → ℝ) ↦
          |Real.sqrt N * (A p.1 i j).re| ^ q) (Q N) := by
        simpa only [hA_norm] using hA_fst_lp.integrable_norm_pow (by omega)
      have hG_int : Integrable (fun p : Ω N × (Fin N × Fin N → ℝ) ↦
          ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N p.2 i j‖ ^ q) (Q N) :=
        hG_snd_lp.integrable_norm_pow (by omega)
      refine (integral_mono (hM_lp.integrable_norm_pow (by omega))
        ((hA_int.add hG_int).const_mul (2 ^ q)) hpt).trans ?_
      rw [integral_const_mul]; simp only [Pi.add_apply]
      rw [integral_add hA_int hG_int, hG_snd_int]
      have hA_fst_int : ∫ p, |Real.sqrt N * (A p.1 i j).re| ^ q ∂(Q N) =
          ∫ ω, |Real.sqrt N * (A ω i j).re| ^ q ∂(P N) := by
        dsimp only [Q]
        rw [integral_fun_fst (fun ω ↦ |Real.sqrt N * (A ω i j).re| ^ q), probReal_univ, one_smul]
      rw [hA_fst_int, interpRealMomentSeq_def]; gcongr
      exacts [hcm q hq N hN₀ i j, hG_mom.2]
    · rw [ite_eq_right hN₀]; refine ⟨hG_snd_lp, ?_⟩
      rw [hG_snd_int, interpRealMomentSeq_def]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have hterm1 : 0 ≤ (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) := by positivity
      exact hG_mom.2.trans ((by linarith : 2 * Real.exp 1 * Real.Gamma ((q : ℝ) + 1) ≤
        1 * ((8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) + 2 * Real.exp 1 * Real.Gamma ((q : ℝ) + 1))).trans
        (mul_le_mul_of_nonneg_right h2pow (by positivity)))

/-! ### Sub-Gaussian MGF and exponential `ℓ²` operator-norm tail for `interpRealWignerGoe` -/
private lemma hasSubgaussianMGF_mono_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by
    have : (c₁ : ℝ) ≤ (c₂ : ℝ) := hle; nlinarith [sq_nonneg t]))

private lemma hasSubgaussianMGF_id_stdGaussian :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) where
  integrable_exp_mul t := by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  mgf_le t := by rw [mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) t]; simp

private def upperSingletonBlock {N : ℕ} (q : Fin N × Fin N) :
    Finset {p : Fin N × Fin N // p.1 ≤ p.2} :=
  if h : q.1 ≤ q.2 then {⟨q, h⟩} else ∅

private lemma pairwise_disjoint_upperSingletonBlock {N : ℕ} :
    Pairwise (Disjoint on (upperSingletonBlock (N := N))) := by
  intro q₁ q₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu1 hu2
  dsimp only [upperSingletonBlock] at hu1 hu2
  split_ifs at hu1 with h1 <;> split_ifs at hu2 with h2
  · rw [Finset.mem_singleton] at hu1 hu2; exact hne (congrArg Subtype.val (hu1.symm.trans hu2))
  · exact (Finset.notMem_empty u hu2).elim
  · exact (Finset.notMem_empty u hu1).elim
  · exact (Finset.notMem_empty u hu1).elim

private lemma iIndepFun_extend_upper_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : {p : Fin N × Fin N // p.1 ≤ p.2} → Ω → ℝ}
    (hZ_meas : ∀ u, Measurable (Z u)) (hind : iIndepFun Z P) :
    iIndepFun (fun q : Fin N × Fin N ↦ fun ω ↦ if h : q.1 ≤ q.2 then Z ⟨q, h⟩ ω else 0) P := by
  let ψ : (q : Fin N × Fin N) → (upperSingletonBlock q → ℝ) → ℝ := fun q f ↦
    if h : q.1 ≤ q.2 then f ⟨⟨q, h⟩, by simp [upperSingletonBlock, h]⟩ else 0
  have hψ_m : ∀ q, Measurable (ψ q) := fun q ↦ by
    dsimp only [ψ]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  exact ((iIndepFun.finsets_comp (fun u ↦ (hZ_meas u).aemeasurable) hind upperSingletonBlock
    pairwise_disjoint_upperSingletonBlock).comp ψ hψ_m).congr fun _ ↦ .of_forall fun _ ↦ rfl

private lemma wignerRealCoord_eq_ite_re {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (him : ∀ i j : Fin N, (M i j).im = 0) (q : Fin N × Fin N) :
    wignerRealCoord M q = if q.1 ≤ q.2 then (M q.1 q.2).re else 0 := by
  rcases q with ⟨i, j⟩; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.le]
  · simp
  · simp [hji.not_ge, wignerRealCoord_of_gt M hji, him j i]

private lemma hasSubgaussianMGF_re_interpRealWignerGoe {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hH : ∀ ω, (A ω).IsHermitian) (hsym : IsRealSymmetricEnsemble A)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hmean : ∀ i j : Fin N, ∫ ω, (A ω i j).re ∂P = 0)
    (hbound : ∀ ω (i j : Fin N), |(A ω i j).re| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ))
    (θ : ℝ) (u : {p : Fin N × Fin N // p.1 ≤ p.2}) :
    HasSubgaussianMGF
      (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (interpRealWignerGoe A θ p u.1.1 u.1.2).re)
      (⟨(5 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ), by positivity⟩ ^ 2)
      (P.prod (gaussianMatrixMeasure N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set L : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + τ); have hL : 0 ≤ L := Real.rpow_nonneg hNpos.le _
  set Q := P.prod (gaussianMatrixMeasure N)
  have hm_re : Measurable fun ω ↦ (A ω u.1.1 u.1.2).re :=
    Complex.measurable_re.comp (hmeas u.1.1 u.1.2)
  have hA_sg : HasSubgaussianMGF (fun ω ↦ (A ω u.1.1 u.1.2).re) (⟨(2 * L) ^ 2, sq_nonneg _⟩) P :=
    hasSubgaussianMGF_mono_real (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (X := fun ω ↦ (A ω u.1.1 u.1.2).re) (a := -(2 * L)) (b := 2 * L) hm_re.aemeasurable
      (.of_forall fun ω ↦ abs_le.mp (hbound ω u.1.1 u.1.2)) (hmean u.1.1 u.1.2)) (by
      change (((‖2 * L - -(2 * L)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ (2 * L) ^ 2
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
        sub_neg_eq_add, show 2 * L + 2 * L = 4 * L by ring,
        abs_of_nonneg (by positivity : 0 ≤ 4 * L)]; ring_nf; exact le_rfl)
  have h1 : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦
      Real.cos θ * (A p.1 u.1.1 u.1.2).re) (⟨4 * L ^ 2, by positivity⟩) Q :=
    hasSubgaussianMGF_mono_real ((HasSubgaussianMGF.of_map measurable_fst.aemeasurable
      ((measurePreserving_fst (μ := P)
        (ν := gaussianMatrixMeasure N)).map_eq.symm ▸ hA_sg)).const_mul (Real.cos θ)) (by
      change Real.cos θ ^ 2 * (2 * L) ^ 2 ≤ 4 * L ^ 2
      nlinarith [Real.cos_sq_le_one θ, sq_nonneg L])
  set σ : ℝ := goeCoordScale N u.1
  have h2_snd : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦ p.2 u.1) 1 Q :=
    HasSubgaussianMGF.of_map measurable_snd.aemeasurable ((measurePreserving_snd (μ := P)
      (ν := gaussianMatrixMeasure N)).map_eq.symm ▸ HasSubgaussianMGF.of_map (X := id)
        (measurable_pi_apply u.1).aemeasurable
        ((hasLaw_eval_gaussianMatrixMeasure N u.1).map_eq.symm ▸ hasSubgaussianMGF_id_stdGaussian))
  have h2 : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.sin θ * (σ * p.2 u.1))
      (⟨2 * L ^ 2, by positivity⟩) Q :=
    hasSubgaussianMGF_mono_real
      ((h2_snd.const_mul (Real.sin θ * σ)).congr (.of_forall fun _ ↦ by ring)) (by
      change (Real.sin θ * σ) ^ 2 * (1 : ℝ) ≤ 2 * L ^ 2; rw [mul_one, mul_pow]
      have hLsq : (N : ℝ)⁻¹ ≤ L ^ 2 := by
        rw [show L ^ 2 = (N : ℝ)⁻¹ * (N : ℝ) ^ (2 * τ) by
          dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
            ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]; congr 1; push_cast; ring]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hNge1 (by positivity))
      have hσsq : σ ^ 2 ≤ 2 * (N : ℝ)⁻¹ := by
        dsimp only [σ, goeCoordScale]; split_ifs
        · rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt zero_le_two, mul_comm]
        · rw [inv_pow, Real.sq_sqrt hNpos.le]; linarith [inv_nonneg.mpr hNpos.le]
      exact ((mul_le_mul_of_nonneg_right (Real.sin_sq_le_one θ) (sq_nonneg σ)).trans_eq
        (one_mul _)).trans (hσsq.trans (mul_le_mul_of_nonneg_left hLsq zero_le_two)))
  refine hasSubgaussianMGF_mono_real ((h1.add_of_indepFun h2
    (indepFun_prod (measurable_const.mul hm_re)
      (measurable_const.mul (measurable_const.mul (measurable_pi_apply u.1))))).congr
    (.of_forall fun p ↦ ?_)) ?_
  · dsimp only
    rw [interpRealWignerGoe_eq_realSymmOfCoord hH hsym θ p, realSymmOfCoord_apply_of_le _ u.2,
      Complex.ofReal_re]
  · change (4 * L ^ 2 + 2 * L ^ 2 : ℝ) ≤ ((5 / 2 : ℝ) * L) ^ 2; nlinarith [sq_nonneg L]

/-- Sub-Gaussian exponential `ℓ²` operator-norm tail `32 * Real.exp (-N)` above `300 * N^τ` for
`interpRealWignerGoe A θ`. -/
theorem measureReal_interpRealWignerGoe_l2_opNorm_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hH : ∀ ω, (A ω).IsHermitian) (hsym : IsRealSymmetricEnsemble A)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hind : iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ (A ω p.1.1 p.1.2).re) P)
    (hmean : ∀ i j : Fin N, ∫ ω, (A ω i j).re ∂P = 0)
    (hbound : ∀ ω (i j : Fin N), |(A ω i j).re| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) (θ : ℝ) :
    (P.prod (gaussianMatrixMeasure N)).real
        {p | 300 * (N : ℝ) ^ τ < ‖interpRealWignerGoe A θ p‖} ≤ 32 * Real.exp (-(N : ℝ)) := by
  set Q := P.prod (gaussianMatrixMeasure N); set M := interpRealWignerGoe A θ
  let K : ℝ≥0 := ⟨(5 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ), by positivity⟩
  have hM_im := (isRealSymmetricEnsemble_def _).mp
    (isRealSymmetricEnsemble_interpRealWignerGoe hsym θ)
  have hZ_meas : ∀ u : {p : Fin N × Fin N // p.1 ≤ p.2},
      Measurable fun p : Ω × (Fin N × Fin N → ℝ) ↦ (M p u.1.1 u.1.2).re :=
    fun u ↦ Complex.measurable_re.comp (measurable_interpRealWignerGoe_apply hmeas θ u.1.1 u.1.2)
  have hcoord_ind : iIndepFun (fun q : Fin N × Fin N ↦ fun p ↦ wignerRealCoord (M p) q) Q :=
    (iIndepFun_extend_upper_zero hZ_meas
      (iIndepFun_upper_interpRealWignerGoe hH hsym hmeas hind θ)).congr fun q ↦ .of_forall fun p ↦
        by dsimp only; rw [wignerRealCoord_eq_ite_re (hM_im p) q]; split_ifs <;> rfl
  have hcoord_sg (q : Fin N × Fin N) :
      HasSubgaussianMGF (fun p ↦ wignerRealCoord (M p) q) (K ^ 2) Q := by
    by_cases hle : q.1 ≤ q.2
    · exact (hasSubgaussianMGF_re_interpRealWignerGoe hN hτ hH hsym hmeas hmean hbound θ
        ⟨q, hle⟩).congr (.of_forall fun p ↦ by
          dsimp only; rw [wignerRealCoord_eq_ite_re (hM_im p) q, ite_eq_left hle])
    · exact (hasSubgaussianMGF_mono_real HasSubgaussianMGF.fun_zero zero_le).congr
        (.of_forall fun p ↦ by
          dsimp only; rw [wignerRealCoord_eq_ite_re (hM_im p) q, ite_eq_right hle])
  have htail := measureReal_hermitian_l2_opNorm_gt_le (P := Q) (M := M)
    (isHermitian_interpRealWignerGoe hH θ) hcoord_ind (K := K) hcoord_sg
    (t := Real.sqrt N) (Real.sqrt_nonneg N)
  rw [show 32 * (K : ℝ) * (2 * Real.sqrt N + Real.sqrt N) = 240 * (N : ℝ) ^ τ by
      rw [show (K : ℝ) = (5 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ) from rfl,
        show 32 * ((5 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) * (2 * Real.sqrt N + Real.sqrt N) =
          240 * (Real.sqrt N * (N : ℝ) ^ (-(1 : ℝ) / 2 + τ)) by ring,
        sqrt_mul_rpow_neg_half_add_real hN τ], Real.sq_sqrt (Nat.cast_nonneg N)] at htail
  have hsub : {p : Ω × (Fin N × Fin N → ℝ) | 300 * (N : ℝ) ^ τ < ‖M p‖} ⊆
      {p : Ω × (Fin N × Fin N → ℝ) | 240 * (N : ℝ) ^ τ < ‖M p‖} := fun p hp ↦ by
    have := Real.rpow_nonneg (Nat.cast_nonneg N) τ; simp only [mem_ofPred_eq] at hp ⊢; linarith
  exact ((measureReal_mono hsub).trans htail).trans (by linarith [Real.exp_pos (-(N : ℝ))])

/-- Sub-Gaussian exponential `ℓ²` operator-norm tail `32 * Real.exp (-N)` above `300 * N^τ` for
`interpRealWignerGoe A θ` when `A` satisfies `IsNormalizedTruncRealWigner`. -/
theorem IsNormalizedTruncRealWigner.measureReal_interpRealWignerGoe_l2_opNorm_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ τ : ℝ} (hτ : 0 < τ)
    (hnorm : IsNormalizedTruncRealWigner A P c₂ τ) (θ : ℝ) :
    (P.prod (gaussianMatrixMeasure N)).real
        {p | 300 * (N : ℝ) ^ τ < ‖interpRealWignerGoe A θ p‖} ≤ 32 * Real.exp (-(N : ℝ)) :=
  ProbabilityTheory.measureReal_interpRealWignerGoe_l2_opNorm_gt_le hN hτ hnorm.isHermitian
    hnorm.isRealSymmetric hnorm.measurable_entry hnorm.indep_upper hnorm.integral_re_eq_zero
    hnorm.abs_re_le θ

end InterpRealGoe
end ProbabilityTheory
end
