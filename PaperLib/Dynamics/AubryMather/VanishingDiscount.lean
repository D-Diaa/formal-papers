module

public import PaperLib.Dynamics.AubryMather.ActionKernel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Continuous Closed Measures, Mather Measures, and DFIZ Vanishing-Discount Selection

This module develops continuous closed (holonomic) probability measures, continuous Mather
minimizing measures, discounted curve occupation measures, and the Davini–Fathi–Iturriaga–
Zavidovique (DFIZ) vanishing-discount selection theorem on `UnitAddTorus (Fin d) × ℝ^d`:

- Continuous closed (holonomic) probability measures with compact velocity support
  (`Dynamics.IsClosedPhaseMeasure`) and continuous Mather minimizing measures
  (`Dynamics.IsMatherMeasure`), together with `[NeZero d]` positive and negative witnesses and the
  lower action bound `-c ≤ ∫ L dμ` for every closed phase measure.
- Discounted occupation measures (`Dynamics.discountedCurveMeasure`) supported along backward
  bounded-velocity curves on `(-∞, 0]`, their support containment, expectation formulas, and
  integration-by-parts identity against `C¹` periodic gradients.
- Uniform `L^∞` and Lipschitz bounds for periodic discounted viscosity solutions `u_δ + c / δ`,
  Mather-measure inequalities, subsolution lower bounds along calibrated curves, Prokhorov weak-*
  compactness of discounted occupation measures to Mather measures, and the DFIZ selection theorem
  (`Dynamics.IsTonelliHamiltonian.exists_tendstoUniformly_discounted_add_const`,
  `Dynamics.IsTonelliHamiltonian.tendstoUniformly_discounted_add_effectiveHamiltonian`).

## Main declarations

- `Dynamics.IsClosedPhaseMeasure`, `Dynamics.isClosedPhaseMeasure_dirac_zero`,
  `Dynamics.not_isClosedPhaseMeasure_dirac_single`: continuous closed phase measures and witnesses.
- `Dynamics.IsMatherMeasure`, `Dynamics.isMatherMeasure_half_norm_sq_dirac_zero`,
  `Dynamics.not_isMatherMeasure_half_norm_sq_dirac_zero_neg_one`,
  `Dynamics.not_isMatherMeasure_half_norm_sq_dirac_single`,
  `Dynamics.IsTonelliHamiltonian.neg_le_integral_of_isClosedPhaseMeasure`: continuous Mather
  minimizing measures and the action lower bound `-c ≤ ∫ L dμ`.
- `Dynamics.discountedExpMeasure`, `Dynamics.discountedCurveMeasureRaw`,
  `Dynamics.isProbabilityMeasure_discountedCurveMeasureRaw`, `Dynamics.discountedCurveMeasure`,
  `Dynamics.support_discountedCurveMeasure_subset`, `Dynamics.integral_discountedCurveMeasure`,
  `Dynamics.integral_grad_discountedCurveMeasure`: discounted occupation measures along curves.
- `Dynamics.IsTonelliHamiltonian.exists_abs_discounted_add_div_le`,
  `Dynamics.IsTonelliHamiltonian.exists_lipschitz_discounted`,
  `Dynamics.IsTonelliHamiltonian.integral_discounted_add_div_le_zero_of_isMatherMeasure`,
  `Dynamics.IsTonelliHamiltonian.sub_integral_le_discounted_add_div`,
  `Dynamics.exists_subseq_tendsto_discountedCurveMeasure`,
  `Dynamics.IsTonelliHamiltonian.isMatherMeasure_of_tendsto_discountedCurveMeasure`,
  `Dynamics.matherMaximalSubsolution`,
  `Dynamics.IsTonelliHamiltonian.tendstoUniformly_discounted_add_effectiveHamiltonian`,
  `Dynamics.IsTonelliHamiltonian.exists_tendstoUniformly_discounted_add_const`: DFIZ vanishing-
  discount selection theorem and its variational characterization.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace

local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "𝕋" n:max => UnitAddTorus (Fin n)

/-! ### Phase-space support, clamping, and gradient periodicity helpers -/

section PhaseHelpers

variable {d : ℕ}

private noncomputable def clampBall (R : ℝ) (v : 𝔼 d) : 𝔼 d :=
  if R = 0 then 0 else (R / max R ‖v‖) • v

private lemma continuous_clampBall {R : ℝ} (hR : 0 ≤ R) : Continuous (clampBall (d := d) R) := by
  by_cases hR0 : R = 0
  · have h0 : clampBall (d := d) R = fun _ ↦ 0 := funext fun _ ↦ by simp [clampBall, hR0]
    rw [h0]; exact continuous_const
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1 : clampBall (d := d) R = fun v ↦ (R / max R ‖v‖) • v :=
      funext fun _ ↦ by simp [clampBall, hR0]
    rw [h1]
    have hdiv : Continuous (fun v : 𝔼 d ↦ R / max R ‖v‖) :=
      continuous_const.div (continuous_const.max continuous_norm) fun v ↦
        ne_of_gt (lt_of_lt_of_le hpos (le_max_left R ‖v‖))
    exact hdiv.smul continuous_id

private lemma norm_clampBall_le {R : ℝ} (hR : 0 ≤ R) (v : 𝔼 d) :
    ‖clampBall R v‖ ≤ R := by
  by_cases hR0 : R = 0
  · simp [clampBall, hR0]
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hmax : 0 < max R ‖v‖ := lt_of_lt_of_le hpos (le_max_left R ‖v‖)
    simp only [clampBall, hR0, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg (div_nonneg hpos.le hmax.le)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (le_max_right R ‖v‖) hpos.le

private lemma clampBall_eq_self {R : ℝ} {v : 𝔼 d} (hv : ‖v‖ ≤ R) :
    clampBall R v = v := by
  by_cases hR0 : R = 0
  · subst hR0
    have hv0 : ‖v‖ = 0 := le_antisymm hv (norm_nonneg v)
    simp [clampBall, norm_eq_zero.mp hv0]
  · simp only [clampBall, hR0, ↓reduceIte, max_eq_left hv, div_self hR0, one_smul]

private noncomputable def boundedClamp {R : ℝ} (hR : 0 ≤ R)
    {f : 𝕋 d × 𝔼 d → ℝ} (hf : Continuous f) : (𝕋 d × 𝔼 d) →ᵇ ℝ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcomp : IsCompact ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R) :=
    isCompact_univ.prod (isCompact_closedBall 0 R)
  let g : 𝕋 d × 𝔼 d → ℝ := fun zv ↦ f (zv.1, clampBall R zv.2)
  have hg_cont : Continuous g :=
    hf.comp (continuous_fst.prodMk ((continuous_clampBall hR).comp continuous_snd))
  let M : ℝ := sSup ((fun p ↦ |f p|) '' ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R))
  have hbdd : BddAbove ((fun p ↦ |f p|) '' ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R)) :=
    (hcomp.image hf.abs).bddAbove
  exact BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ (2 * max M 0) fun a b ↦ by
    have ha : |g a| ≤ M := le_csSup hbdd ⟨(a.1, clampBall R a.2),
      ⟨mem_univ _, by simpa [mem_closedBall] using norm_clampBall_le hR a.2⟩, rfl⟩
    have hb : |g b| ≤ M := le_csSup hbdd ⟨(b.1, clampBall R b.2),
      ⟨mem_univ _, by simpa [mem_closedBall] using norm_clampBall_le hR b.2⟩, rfl⟩
    rw [Real.dist_eq]
    calc |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
      _ ≤ M + M := add_le_add ha hb
      _ ≤ 2 * max M 0 := by linarith [le_max_left M 0]

private lemma boundedClamp_apply_of_norm_le {R : ℝ} (hR : 0 ≤ R)
    {f : 𝕋 d × 𝔼 d → ℝ} (hf : Continuous f) {zv : 𝕋 d × 𝔼 d} (hv : ‖zv.2‖ ≤ R) :
    boundedClamp hR hf zv = f zv := by
  change f (zv.1, clampBall R zv.2) = f zv
  rw [clampBall_eq_self hv]

private lemma ae_norm_le_of_support_subset {μ : Measure (𝕋 d × 𝔼 d)} {R : ℝ}
    (hsupp : Measure.support μ ⊆ Set.univ ×ˢ closedBall (0 : 𝔼 d) R) :
    ∀ᵐ zv ∂μ, ‖zv.2‖ ≤ R := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  filter_upwards [Measure.support_mem_ae (μ := μ)] with zv hzv
  simpa [mem_closedBall] using (hsupp hzv).2

private lemma integral_eq_integral_boundedClamp {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)}
    {R : ℝ} (hR : 0 ≤ R)
    (hsupp : Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ closedBall (0 : 𝔼 d) R)
    {f : 𝕋 d × 𝔼 d → ℝ} (hf : Continuous f) :
    ∫ zv, f zv ∂(μ : Measure (𝕋 d × 𝔼 d)) =
      ∫ zv, boundedClamp hR hf zv ∂(μ : Measure (𝕋 d × 𝔼 d)) :=
  integral_congr_ae ((ae_norm_le_of_support_subset hsupp).mono fun _ hzv ↦
    (boundedClamp_apply_of_norm_le hR hf hzv).symm)

private lemma integrable_of_continuous_of_support_subset
    {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ closedBall (0 : 𝔼 d) R)
    {f : 𝕋 d × 𝔼 d → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure (𝕋 d × 𝔼 d)) :=
  ((boundedClamp hR hf).integrable (μ := (μ : Measure (𝕋 d × 𝔼 d)))).congr
    ((ae_norm_le_of_support_subset hsupp).mono fun _ hzv ↦ boundedClamp_apply_of_norm_le hR hf hzv)

private lemma isLatticePeriodic_gradient {φ : 𝔼 d → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_per : IsLatticePeriodic φ) : IsLatticePeriodic (gradient φ) := fun x k ↦ by
  have heq : (fun y : 𝔼 d ↦ φ (intShift k y)) = φ := funext fun y ↦ hφ_per y k
  have hsh : HasFDerivAt (intShift k) (ContinuousLinearMap.id ℝ (𝔼 d)) x :=
    (hasFDerivAt_id x).add_const (intLatticeVec k)
  have hfd : HasFDerivAt (fun y : 𝔼 d ↦ φ (intShift k y)) (fderiv ℝ φ (intShift k x)) x := by
    have hc := ((hφ_cd.differentiable one_ne_zero) (intShift k x)).hasFDerivAt.comp x hsh
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
  rw [heq] at hfd
  simp only [gradient, hfd.fderiv]

private lemma continuous_inner_descend_gradient {φ : 𝔼 d → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_per : IsLatticePeriodic φ) :
    Continuous (fun zv : 𝕋 d × 𝔼 d ↦ ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ) := by
  have hg_cont : Continuous (gradient φ) :=
    (toDual ℝ (𝔼 d)).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  exact ((isLatticePeriodic_gradient hφ_cd hφ_per).continuous_descendLatticePeriodic
    hg_cont |>.comp continuous_fst).inner continuous_snd

private lemma IsTonelliHamiltonian.coercive {H : 𝔼 d × 𝔼 d → ℝ} (hH : IsTonelliHamiltonian H)
    (M : ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ x p : 𝔼 d, R ≤ ‖p‖ → M ≤ H (x, p) := by
  obtain ⟨C, hC⟩ := hH.exists_linear_lower_bound 1
  refine ⟨max 1 (M + C), lt_of_lt_of_le one_pos (le_max_left _ _), fun x p hp ↦ ?_⟩
  linarith [hC x p, le_trans (le_max_right 1 (M + C)) hp]

private lemma torusToFundamental_zero : torusToFundamental (0 : 𝕋 d) = 0 := by
  have h0 : (0 : 𝔼 d) ∈ fundamentalCube d := fun i ↦ by simp
  simpa only [toUnitAddTorus_zero] using torusToFundamental_toUnitAddTorus_of_mem h0

private lemma IsTonelliHamiltonian.inner_descend_gradient_le_add_fenchelLagrangian
    {H : 𝔼 d × 𝔼 d → ℝ} (hH : IsTonelliHamiltonian H) (v : 𝔼 d → ℝ) (zv : 𝕋 d × 𝔼 d) :
    ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ ≤
      H (torusToFundamental zv.1, gradient v (torusToFundamental zv.1)) +
        descendPhasePeriodic (fenchelLagrangian H) zv := by
  rw [descendLatticePeriodic_apply, descendPhasePeriodic_apply]
  exact inner_le_add_fenchelDual
    (hH.isLocallyUniformlyConvex_fiber (torusToFundamental zv.1))
    (hH.isSuperlinear_fiber (torusToFundamental zv.1))
    (gradient v (torusToFundamental zv.1)) zv.2

end PhaseHelpers

/-! ### Continuous closed phase measures and Mather minimizing measures -/

section ClosedAndMatherMeasures

variable {d : ℕ}

/-- A **continuous closed (holonomic) probability measure** on `UnitAddTorus (Fin d) × 𝔼 d`: a
probability measure with compact velocity support that annihilates `⟪∇φ(x), v⟫` for every `C¹`
lattice-periodic test function `φ : 𝔼 d → ℝ`. -/
def IsClosedPhaseMeasure (μ : ProbabilityMeasure (𝕋 d × 𝔼 d)) : Prop :=
  (∃ R : ℝ, 0 ≤ R ∧ Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ Metric.closedBall 0 R) ∧
    ∀ φ : 𝔼 d → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic φ →
      ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ ∂(μ : Measure (𝕋 d × 𝔼 d)) = 0

/-- Definitional equality for `Dynamics.IsClosedPhaseMeasure`. -/
lemma isClosedPhaseMeasure_def (μ : ProbabilityMeasure (𝕋 d × 𝔼 d)) :
    IsClosedPhaseMeasure μ =
      ((∃ R : ℝ, 0 ≤ R ∧
          Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ Metric.closedBall 0 R) ∧
        ∀ φ : 𝔼 d → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic φ →
          ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ
            ∂(μ : Measure (𝕋 d × 𝔼 d)) = 0) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsClosedPhaseMeasure`. -/
lemma isClosedPhaseMeasure_iff {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)} :
    IsClosedPhaseMeasure μ ↔
      (∃ R : ℝ, 0 ≤ R ∧
        Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ Metric.closedBall 0 R) ∧
      ∀ φ : 𝔼 d → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic φ →
        ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ ∂(μ : Measure (𝕋 d × 𝔼 d)) = 0 :=
  Iff.rfl

/-- Positive witness: the Dirac probability measure at `(0, 0)` is a closed phase measure. -/
theorem isClosedPhaseMeasure_dirac_zero :
    IsClosedPhaseMeasure
      (⟨Measure.dirac ((0 : 𝕋 d), (0 : 𝔼 d)),
        Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure (𝕋 d × 𝔼 d)) := by
  refine ⟨⟨0, le_rfl, ?_⟩, fun φ _ _ ↦ ?_⟩
  · refine Measure.support_subset_of_isClosed (isClosed_univ.prod isClosed_closedBall) ?_
    simp
  · change ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ ∂Measure.dirac (0, 0) = 0
    simp

/-- Negative witness: for `d ≠ 0`, the Dirac measure at `(0, e₀)` is not a closed phase measure,
detected by the periodic test function `φ(x) = sin(2π x₀)`. -/
theorem not_isClosedPhaseMeasure_dirac_single [NeZero d] :
    ¬ IsClosedPhaseMeasure
      (⟨Measure.dirac ((0 : 𝕋 d), EuclideanSpace.single (0 : Fin d) (1 : ℝ)),
        Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure (𝕋 d × 𝔼 d)) := by
  intro hclosed
  let φ : 𝔼 d → ℝ := fun x ↦ Real.sin (2 * Real.pi * x 0)
  have hproj : ContDiff ℝ 1 (fun x : 𝔼 d ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin d) : 𝔼 d →L[ℝ] ℝ).contDiff
  have hφ_cd : ContDiff ℝ 1 φ := Real.contDiff_sin.comp (contDiff_const.mul hproj)
  have hφ_per : IsLatticePeriodic φ := fun x k ↦ by
    dsimp only [φ]
    rw [intShift_apply, mul_add, mul_comm (2 * Real.pi) (k 0 : ℝ), Real.sin_add_int_mul_two_pi]
  have hgrad0 : gradient φ 0 = (2 * Real.pi) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
    have hfd : HasFDerivAt φ (toDual ℝ (𝔼 d)
        ((2 * Real.pi) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))) 0 := by
      let p₀ : 𝔼 d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
      have hlin : HasFDerivAt (fun x : 𝔼 d ↦ 2 * Real.pi * x 0) ((2 * Real.pi) • p₀) 0 :=
        (p₀.hasFDerivAt (x := 0)).const_mul (2 * Real.pi)
      have hcomp := (Real.hasDerivAt_sin (2 * Real.pi * (0 : 𝔼 d) 0)).comp_hasFDerivAt 0 hlin
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p₀, toDual_apply_apply, EuclideanSpace.inner_single_left]
    simpa using hfd.hasGradientAt.gradient
  have hint := hclosed.2 φ hφ_cd hφ_per
  change ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ
    ∂Measure.dirac ((0 : 𝕋 d), EuclideanSpace.single (0 : Fin d) (1 : ℝ)) = 0 at hint
  rw [integral_dirac' _ _
    (continuous_inner_descend_gradient hφ_cd hφ_per).stronglyMeasurable] at hint
  simp only [descendLatticePeriodic_apply, torusToFundamental_zero, hgrad0, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hint
  have hne : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : 𝔼 d ↦ v 0) h
    simp [EuclideanSpace.single] at h0
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) hint

/-- A closed phase probability measure for a Lagrangian `L` attaining average action `-c`.
When `c` is the effective Hamiltonian (Mañé critical value), every closed phase measure satisfies
`-c ≤ ∫ L dμ` (see `Dynamics.IsTonelliHamiltonian.neg_le_integral_of_isClosedPhaseMeasure`), so
this characterizes a **continuous Mather minimizing measure** at effective level `c`. -/
def IsMatherMeasure (L : 𝔼 d × 𝔼 d → ℝ) (c : ℝ) (μ : ProbabilityMeasure (𝕋 d × 𝔼 d)) : Prop :=
  IsClosedPhaseMeasure μ ∧ ∫ zv, descendPhasePeriodic L zv ∂(μ : Measure (𝕋 d × 𝔼 d)) = -c

/-- Definitional equality for `Dynamics.IsMatherMeasure`. -/
lemma isMatherMeasure_def (L : 𝔼 d × 𝔼 d → ℝ) (c : ℝ) (μ : ProbabilityMeasure (𝕋 d × 𝔼 d)) :
    IsMatherMeasure L c μ =
      (IsClosedPhaseMeasure μ ∧ ∫ zv, descendPhasePeriodic L zv ∂(μ : Measure (𝕋 d × 𝔼 d)) = -c) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsMatherMeasure`. -/
lemma isMatherMeasure_iff {L : 𝔼 d × 𝔼 d → ℝ} {c : ℝ} {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)} :
    IsMatherMeasure L c μ ↔
      IsClosedPhaseMeasure μ ∧ ∫ zv, descendPhasePeriodic L zv ∂(μ : Measure (𝕋 d × 𝔼 d)) = -c :=
  Iff.rfl

/-- Positive witness: for the free kinetic Lagrangian `L(x, v) = (1/2) ‖v‖²` at level `c = 0`,
the Dirac measure at `(0, 0)` is a Mather minimizing measure. -/
theorem isMatherMeasure_half_norm_sq_dirac_zero :
    IsMatherMeasure (fun xv : 𝔼 d × 𝔼 d ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 0
      ⟨Measure.dirac (0, 0), Measure.dirac.isProbabilityMeasure⟩ := by
  refine ⟨isClosedPhaseMeasure_dirac_zero, ?_⟩
  change ∫ zv, descendPhasePeriodic (fun xv : 𝔼 d × 𝔼 d ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) zv
    ∂Measure.dirac (0, 0) = -0
  simp

/-- Negative witness: for `L(x, v) = (1/2) ‖v‖²` at level `c = -1`, `δ_{(0, 0)}` is not Mather
minimizing. -/
theorem not_isMatherMeasure_half_norm_sq_dirac_zero_neg_one :
    ¬ IsMatherMeasure (fun xv : 𝔼 d × 𝔼 d ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) (-1)
      ⟨Measure.dirac (0, 0), Measure.dirac.isProbabilityMeasure⟩ := by
  intro hm
  have h := hm.2
  change ∫ zv, descendPhasePeriodic (fun xv : 𝔼 d × 𝔼 d ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) zv
    ∂Measure.dirac (0, 0) = -(-1) at h
  simp at h

/-- Negative witness: for `d ≠ 0` and `L(x, v) = (1/2) ‖v‖²` at level `c = 0`, `δ_{(0, e₀)}` is
not a Mather minimizing measure. -/
theorem not_isMatherMeasure_half_norm_sq_dirac_single [NeZero d] :
    ¬ IsMatherMeasure (fun xv : 𝔼 d × 𝔼 d ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 0
      ⟨Measure.dirac (0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)),
        Measure.dirac.isProbabilityMeasure⟩ :=
  fun hm ↦ not_isClosedPhaseMeasure_dirac_single hm.1

/-- **Action lower bound for closed phase measures**: if `H` is a periodic `C²` Tonelli
Hamiltonian admitting a periodic viscosity cell solution `w` at level `c`, then every continuous
closed phase measure `μ` satisfies `-c ≤ ∫ L dμ`, where `L = fenchelLagrangian H`. -/
theorem IsTonelliHamiltonian.neg_le_integral_of_isClosedPhaseMeasure {H : 𝔼 d × 𝔼 d → ℝ}
    (hH : IsTonelliHamiltonian H) {w : 𝔼 d → ℝ} {c : ℝ}
    (hw : IsPeriodicViscosityCellSolution H w c)
    {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)} (hμ : IsClosedPhaseMeasure μ) :
    -c ≤ ∫ zv, descendPhasePeriodic (fenchelLagrangian H) zv ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  obtain ⟨R, hR, hsupp⟩ := hμ.1
  obtain ⟨Bw, _, hBw⟩ := hw.2.1.exists_abs_le hw.1
  obtain ⟨Kw, _, hKw_lip⟩ := exists_lipschitz_of_isHJViscositySubsolution hw.1 ⟨Bw, hBw⟩
    hH.coercive hw.2.2.1
  have hL_int : Integrable (descendPhasePeriodic L) (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      (hL.isPhaseLatticePeriodic.continuous_descendPhasePeriodic hL.contDiff.continuous)
  suffices h : ∀ ε : ℝ, 0 < ε →
      -(c + ε) ≤ ∫ zv, descendPhasePeriodic L zv ∂(μ : Measure (𝕋 d × 𝔼 d)) by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [h ε hε]
  intro ε hε
  obtain ⟨v, hv_cd, hv_per, _, hv_pde⟩ := exists_smooth_approx_subsolution
    hH.contDiff.continuous hH.isPhaseLatticePeriodic
    (fun x ↦ IsTonelliLagrangian.convexOn_fiber hH x) hw.2.1 hKw_lip hw.2.2.1 hε
  have hgrad_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦
      ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ) (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      (continuous_inner_descend_gradient hv_cd hv_per)
  have hmono : ∫ zv, (⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ - (c + ε))
      ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
      ∫ zv, descendPhasePeriodic L zv ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
    refine integral_mono (hgrad_int.sub (integrable_const _)) hL_int fun zv ↦ ?_
    have hYF := hH.inner_descend_gradient_le_add_fenchelLagrangian v zv
    have hpde := hv_pde (torusToFundamental zv.1)
    linarith
  rw [integral_sub hgrad_int (integrable_const _), hμ.2 v hv_cd hv_per, integral_const,
    probReal_univ, one_smul, zero_sub] at hmono
  exact hmono

end ClosedAndMatherMeasures

/-! ### Discounted curve occupation measures -/

section DiscountedCurveMeasure

variable {d : ℕ}

/-- The exponential probability measure `δ e^{δ s} ds` restricted to `(-∞, 0]`. -/
noncomputable def discountedExpMeasure (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Iic (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (δ * Real.exp (δ * s)))

/-- Definitional equality for `Dynamics.discountedExpMeasure`. -/
lemma discountedExpMeasure_def (δ : ℝ) :
    discountedExpMeasure δ =
      (volume.restrict (Iic (0 : ℝ))).withDensity
        (fun s ↦ ENNReal.ofReal (δ * Real.exp (δ * s))) :=
  rfl

private lemma integrableOn_exp_mul_Iic {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (δ * s)) (Iic 0) := by
  have hneg := exp_neg_integrableOn_Ioi (0 : ℝ) hδ
  have hmp : MeasurePreserving (fun s : ℝ ↦ -s) volume volume := Measure.measurePreserving_neg _
  have hpre : (fun s : ℝ ↦ -s) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext s; simp
  have hcomp : IntegrableOn (fun s : ℝ ↦ Real.exp (-δ * (-s))) (Iio 0) := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Ioi (0 : ℝ)) (f := fun x ↦ Real.exp (-δ * x))).mpr hneg
    rwa [hpre] at h1
  have hIio : IntegrableOn (fun s : ℝ ↦ Real.exp (δ * s)) (Iio 0) := by
    simpa only [neg_mul, mul_neg, neg_neg] using hcomp
  exact (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr hIio

private lemma integral_discounted_exp_Iic {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) = 1 := by
  have hderiv : ∀ s ∈ Iio (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (δ * Real.exp (δ * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id' s).const_mul δ).exp
    simpa only [mul_one, mul_comm (Real.exp (δ * s)) δ] using h1
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (δ * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (δ * t)) (Iic 0) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
  have hint : IntegrableOn (fun s : ℝ ↦ δ * Real.exp (δ * s)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hδ).const_mul δ
  simpa using integral_Iic_of_hasDerivAt_of_tendsto hcont hderiv hint htend

private lemma isProbabilityMeasure_discountedExpMeasure {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (discountedExpMeasure δ) := ⟨by
  rw [discountedExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic hδ).const_mul δ)
      (Eventually.of_forall fun s ↦ by positivity),
    integral_discounted_exp_Iic hδ, ENNReal.ofReal_one]⟩

/-- Pushforward of `discountedExpMeasure δ` onto `UnitAddTorus (Fin d) × 𝔼 d` along `(γ, V)`. -/
noncomputable def discountedCurveMeasureRaw (δ : ℝ) (γ V : ℝ → 𝔼 d) : Measure (𝕋 d × 𝔼 d) :=
  Measure.map (fun s ↦ (toUnitAddTorus (γ s), V s)) (discountedExpMeasure δ)

/-- Definitional equality for `Dynamics.discountedCurveMeasureRaw`. -/
lemma discountedCurveMeasureRaw_def (δ : ℝ) (γ V : ℝ → 𝔼 d) :
    discountedCurveMeasureRaw δ γ V =
      Measure.map (fun s ↦ (toUnitAddTorus (γ s), V s)) (discountedExpMeasure δ) :=
  rfl

private lemma aemeasurable_curveMap {δ : ℝ} {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) :
    AEMeasurable (fun s ↦ (toUnitAddTorus (γ s), V s)) (discountedExpMeasure δ) := by
  have hcont : ContinuousOn (fun s ↦ (toUnitAddTorus (γ s), V s)) (Iic 0) :=
    (continuous_toUnitAddTorus.comp_continuousOn hγ).prodMk hV
  exact (hcont.aemeasurable measurableSet_Iic).mono_ac (withDensity_absolutelyContinuous _ _)

/-- For `δ > 0` and curves `(γ, V)` continuous on `(-∞, 0]`, the discounted occupation measure
`discountedCurveMeasureRaw δ γ V` is a probability measure. -/
theorem isProbabilityMeasure_discountedCurveMeasureRaw {δ : ℝ} (hδ : 0 < δ) {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) :
    IsProbabilityMeasure (discountedCurveMeasureRaw δ γ V) := by
  have := isProbabilityMeasure_discountedExpMeasure hδ
  refine ⟨?_⟩
  rw [discountedCurveMeasureRaw_def,
    Measure.map_apply_of_aemeasurable (aemeasurable_curveMap hγ hV) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- The **discounted curve occupation probability measure** on `UnitAddTorus (Fin d) × 𝔼 d`
associated to `δ > 0` and a backward curve `(γ, V)` continuous on `(-∞, 0]`. -/
noncomputable def discountedCurveMeasure {δ : ℝ} (hδ : 0 < δ) {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) :
    ProbabilityMeasure (𝕋 d × 𝔼 d) :=
  ⟨discountedCurveMeasureRaw δ γ V, isProbabilityMeasure_discountedCurveMeasureRaw hδ hγ hV⟩

/-- Definitional equality for the underlying measure of `Dynamics.discountedCurveMeasure`. -/
@[simp, grind =]
lemma coe_discountedCurveMeasure {δ : ℝ} (hδ : 0 < δ) {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) :
    (discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) = discountedCurveMeasureRaw δ γ V :=
  rfl

/-- If `‖V s‖ ≤ R` for all `s ≤ 0`, then the discounted curve occupation measure has support
contained in `univ ×ˢ closedBall 0 R`. -/
theorem support_discountedCurveMeasure_subset {δ R : ℝ} (hδ : 0 < δ)
    {γ V : ℝ → 𝔼 d} (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0))
    (hV_bdd : ∀ s ≤ 0, ‖V s‖ ≤ R) :
    Measure.support (discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) ⊆
      Set.univ ×ˢ Metric.closedBall (0 : 𝔼 d) R := by
  have hclosed : IsClosed ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R) :=
    isClosed_univ.prod isClosed_closedBall
  refine Measure.support_subset_of_isClosed hclosed ?_
  change (discountedCurveMeasureRaw δ γ V)
    ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R)ᶜ = 0
  rw [discountedCurveMeasureRaw_def,
    Measure.map_apply_of_aemeasurable (aemeasurable_curveMap hγ hV) hclosed.measurableSet.compl]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply' measurableSet_Iic]
  have hempty : (fun s : ℝ ↦ (toUnitAddTorus (γ s), V s)) ⁻¹'
      ((Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R)ᶜ ∩ Iic 0 = ∅ := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_prod, mem_univ, true_and,
      mem_closedBall, dist_zero_right, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro hnot hs
    exact hnot (hV_bdd s hs)
  rw [hempty, measure_empty]

/-- Integration formula for continuous test functions against `discountedCurveMeasure`. -/
theorem integral_discountedCurveMeasure_of_continuous {δ : ℝ} (hδ : 0 < δ) {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0))
    {f : 𝕋 d × 𝔼 d → ℝ} (hf : Continuous f) :
    ∫ zv, f zv ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * f (toUnitAddTorus (γ s), V s) := by
  rw [coe_discountedCurveMeasure, discountedCurveMeasureRaw_def,
    integral_map (aemeasurable_curveMap hγ hV) hf.aestronglyMeasurable, discountedExpMeasure_def]
  have hmeas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (δ * Real.exp (δ * s))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ * Real.exp (δ * s))]

/-- Integration formula for bounded continuous test functions against `discountedCurveMeasure`. -/
theorem integral_discountedCurveMeasure {δ : ℝ} (hδ : 0 < δ) {γ V : ℝ → 𝔼 d}
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) (f : (𝕋 d × 𝔼 d) →ᵇ ℝ) :
    ∫ zv, f zv ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * f (toUnitAddTorus (γ s), V s) :=
  integral_discountedCurveMeasure_of_continuous hδ hγ hV f.continuous

private lemma hasDerivAt_of_integral_eq_sub {γ V : ℝ → 𝔼 d} (hV : ContinuousOn V (Iic 0))
    (hFTC : ∀ t ≤ 0, ∫ s in t..0, V s = γ 0 - γ t) {s : ℝ} (hs : s < 0) :
    HasDerivAt γ (V s) s := by
  have hV_int : ∀ a ≤ (0 : ℝ), ∀ b ≤ (0 : ℝ), IntervalIntegrable V volume a b := fun a ha b hb ↦
    (hV.mono fun r hr ↦ by
      rw [mem_uIcc] at hr
      change r ≤ 0
      rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith).intervalIntegrable
  have hrepr : ∀ t ∈ Iio (0 : ℝ), γ t = γ (s - 1) + ∫ u in (s - 1)..t, V u := fun t ht ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hV_int (s - 1) (by linarith) t ht.le) (hV_int t ht.le 0 le_rfl)
    rw [hFTC (s - 1) (by linarith), hFTC t ht.le] at hsplit
    have hsub := eq_sub_of_add_eq hsplit
    have hadd := congrArg (fun z : 𝔼 d ↦ γ (s - 1) + z) hsub.symm
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hadd
  have hV_at : ContinuousAt V s := hV.continuousAt (Iic_mem_nhds hs)
  have hV_sm : StronglyMeasurableAtFilter V (𝓝 s) volume :=
    (hV.mono Iio_subset_Iic_self).stronglyMeasurableAtFilter isOpen_Iio s hs
  have hd : HasDerivAt (fun t ↦ γ (s - 1) + ∫ u in (s - 1)..t, V u) (V s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hV_int (s - 1) (by linarith) s hs.le) hV_sm hV_at
    simpa using hi.const_add (γ (s - 1))
  exact hd.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) hrepr)

/-- **Integration by parts along a discounted curve**: if `γ` has continuous bounded velocity `V`
on `(-∞, 0]` satisfying `∫_t^0 V = γ 0 - γ t` and `φ` is `C¹` lattice-periodic, then
`∫ ⟪∇φ, v⟫ dμ_δ = δ (φ(γ 0) - ∫ φ dμ_δ)`. -/
theorem integral_grad_discountedCurveMeasure {δ R : ℝ} (hδ : 0 < δ)
    {γ V : ℝ → 𝔼 d} (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0))
    (hV_bdd : ∀ s ≤ 0, ‖V s‖ ≤ R) (hFTC : ∀ t ≤ 0, ∫ s in t..0, V s = γ 0 - γ t)
    {φ : 𝔼 d → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : IsLatticePeriodic φ) :
    ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ
      ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) =
      δ * (φ (γ 0) - ∫ zv, descendLatticePeriodic φ zv.1
        ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d))) := by
  have hφ_cont : Continuous φ := hφ_cd.continuous
  have hg_cont : Continuous (gradient φ) :=
    (toDual ℝ (𝔼 d)).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  have hg_per : IsLatticePeriodic (gradient φ) := isLatticePeriodic_gradient hφ_cd hφ_per
  obtain ⟨Bφ, _, hBφ⟩ := hφ_per.exists_abs_le hφ_cont
  have hgn_per : IsLatticePeriodic (fun x : 𝔼 d ↦ ‖gradient φ x‖) :=
    fun x k ↦ by dsimp only; rw [hg_per x k]
  obtain ⟨Bg, hBg0, hBg⟩ := hgn_per.exists_abs_le hg_cont.norm
  have hBg' : ∀ x : 𝔼 d, ‖gradient φ x‖ ≤ Bg := fun x ↦ by
    simpa only [abs_of_nonneg (norm_nonneg _)] using hBg x
  have hI1 : IntegrableOn (fun s : ℝ ↦ δ * Real.exp (δ * s) * φ (γ s)) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hδ).const_mul (δ * Bφ)).mono' ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.mul
        (hφ_cont.comp_continuousOn hγ)).aestronglyMeasurable measurableSet_Iic
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ * Real.exp (δ * s))]
      have := mul_le_mul_of_nonneg_left (hBφ (γ s)) (by positivity : 0 ≤ δ * Real.exp (δ * s))
      linarith
  have hI2 : IntegrableOn (fun s : ℝ ↦ Real.exp (δ * s) * ⟪gradient φ (γ s), V s⟫_ℝ) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hδ).const_mul (Bg * R)).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hg_cont.comp_continuousOn hγ).inner hV)).aestronglyMeasurable measurableSet_Iic
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hcs : |⟪gradient φ (γ s), V s⟫_ℝ| ≤ Bg * R :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hBg' (γ s)) (hV_bdd s hs) (norm_nonneg _) hBg0)
      have := mul_le_mul_of_nonneg_left hcs (Real.exp_pos (δ * s)).le
      linarith
  have hderiv : ∀ s ∈ Iio (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t) * φ (γ t))
      (δ * Real.exp (δ * s) * φ (γ s) + Real.exp (δ * s) * ⟪gradient φ (γ s), V s⟫_ℝ) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (δ * Real.exp (δ * s)) s := by
      simpa only [mul_one, mul_comm (Real.exp (δ * s)) δ] using
        ((hasDerivAt_id' s).const_mul δ).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ φ (γ t)) (⟪gradient φ (γ s), V s⟫_ℝ) s := by
      have hfd := ((hφ_cd.differentiable one_ne_zero) (γ s)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_of_integral_eq_sub hV hFTC hs)
      simpa only [Function.comp_def, inner_gradient_left] using hfd
    exact h1.mul h2
  have htend0 : Tendsto (fun t : ℝ ↦ Real.exp (δ * t) * φ (γ t)) atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t ↦ Real.exp (δ * t) * Bφ) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hBφ (γ t)) (Real.exp_pos _).le
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).mul_const Bφ
  have hcont0 : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (δ * t) * φ (γ t)) (Iic 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hφ_cont.comp_continuousOn hγ)) 0 self_mem_Iic
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto hcont0 hderiv (hI1.add hI2) htend0
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at hftc
  rw [integral_add hI1 hI2] at hftc
  have hφ_desc_cont : Continuous (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic φ zv.1) :=
    (hφ_per.continuous_descendLatticePeriodic hφ_cont).comp continuous_fst
  rw [integral_discountedCurveMeasure_of_continuous hδ hγ hV
      (continuous_inner_descend_gradient hφ_cd hφ_per),
    integral_discountedCurveMeasure_of_continuous hδ hγ hV hφ_desc_cont]
  have hEq1 : (∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) *
      ⟪descendLatticePeriodic (gradient φ) (toUnitAddTorus (γ s)), V s⟫_ℝ) =
      δ * ∫ s in Iic (0 : ℝ), Real.exp (δ * s) * ⟪gradient φ (γ s), V s⟫_ℝ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [hg_per.descendLatticePeriodic_toUnitAddTorus, mul_assoc]
  have hEq2 : (∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) *
      descendLatticePeriodic φ (toUnitAddTorus (γ s))) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * φ (γ s) :=
    setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
      rw [hφ_per.descendLatticePeriodic_toUnitAddTorus]
  rw [hEq1, hEq2, ← hftc]
  ring

end DiscountedCurveMeasure

/-! ### DFIZ vanishing-discount selection theorem -/

section VanishingDiscount

variable {d : ℕ} {H : 𝔼 d × 𝔼 d → ℝ}

/-- **Uniform `L^∞` bound on `u_δ + c / δ`**: comparison with `w₀ - c / δ ± ‖w₀‖_∞` yields a
uniform constant `M > 0` such that `|u_δ(x) + c / δ| ≤ M` for all `δ ∈ (0, 1]` and all `x`. -/
theorem IsTonelliHamiltonian.exists_abs_discounted_add_div_le (hH : IsTonelliHamiltonian H)
    {c : ℝ} (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x : 𝔼 d, |u δ x + c / δ| ≤ M := by
  obtain ⟨w₀, hw₀_sol⟩ := hw₀
  obtain ⟨B₀, hB₀, hw₀_bdd⟩ := hw₀_sol.2.1.exists_abs_le hw₀_sol.1
  refine ⟨2 * B₀ + 1, by linarith, fun δ hδ x ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  let w_lo : 𝔼 d → ℝ := fun y ↦ w₀ y - c / δ - B₀
  let w_hi : 𝔼 d → ℝ := fun y ↦ w₀ y - c / δ + B₀
  have hlo_sub : IsDiscountedHJSubsolution H δ 0 w_lo := fun x₀ φ hφ hmax ↦ by
    have hmax' : IsLocalMax (fun y ↦ w₀ y - φ y) x₀ := hmax.mono fun y hy ↦ by
      dsimp only [w_lo] at hy; linarith
    have hc := isHJViscositySubsolution_hamToDual_iff.mp hw₀_sol.2.2.1 x₀ (mem_univ _) φ hφ hmax'
    have hmul : δ * w_lo x₀ = δ * (w₀ x₀ - B₀) - c := by
      dsimp only [w_lo]; field_simp [hδ_pos.ne']; ring
    have hneg : δ * (w₀ x₀ - B₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (by linarith [(abs_le.mp (hw₀_bdd x₀)).2])
    simp only [Pi.zero_apply]; linarith
  have hhi_sup : IsDiscountedHJSupersolution H δ 0 w_hi := fun x₀ ψ hψ hmin ↦ by
    have hmin' : IsLocalMin (fun y ↦ w₀ y - ψ y) x₀ := hmin.mono fun y hy ↦ by
      dsimp only [w_hi] at hy; linarith
    have hc := isHJViscositySupersolution_hamToDual_iff.mp hw₀_sol.2.2.2 x₀ (mem_univ _) ψ hψ hmin'
    have hmul : δ * w_hi x₀ = δ * (w₀ x₀ + B₀) - c := by
      dsimp only [w_hi]; field_simp [hδ_pos.ne']; ring
    have hpos : 0 ≤ δ * (w₀ x₀ + B₀) :=
      mul_nonneg hδ_pos.le (by linarith [(abs_le.mp (hw₀_bdd x₀)).1])
    simp only [Pi.zero_apply]; linarith
  have hle1 := le_of_isDiscountedHJSubsolution_supersolution hH.contDiff.continuous
    hH.isPhaseLatticePeriodic hH.coercive hδ_pos continuous_const (isLatticePeriodic_const 0)
    ((hw₀_sol.1.sub continuous_const).sub continuous_const)
    ((hw₀_sol.2.1.sub (isLatticePeriodic_const _)).sub (isLatticePeriodic_const _))
    (hu δ hδ).1 (hu δ hδ).2.1 hlo_sub (hu δ hδ).2.2.2 x
  have hle2 := le_of_isDiscountedHJSubsolution_supersolution hH.contDiff.continuous
    hH.isPhaseLatticePeriodic hH.coercive hδ_pos continuous_const (isLatticePeriodic_const 0)
    (hu δ hδ).1 (hu δ hδ).2.1
    ((hw₀_sol.1.sub continuous_const).add continuous_const)
    ((hw₀_sol.2.1.sub (isLatticePeriodic_const _)).add (isLatticePeriodic_const _))
    (hu δ hδ).2.2.1 hhi_sup x
  simp only [Pi.sub_apply, Pi.add_apply] at hle1 hle2
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp (hw₀_bdd x)).1], by linarith [(abs_le.mp (hw₀_bdd x)).2]⟩

/-- **Uniform Lipschitz bound on discounted solutions `u_δ`** for `δ ∈ (0, 1]`. -/
theorem IsTonelliHamiltonian.exists_lipschitz_discounted (hH : IsTonelliHamiltonian H)
    {c : ℝ} (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x y : 𝔼 d, |u δ x - u δ y| ≤ K * ‖x - y‖ := by
  obtain ⟨M, hM, hM_bdd⟩ := hH.exists_abs_discounted_add_div_le hw₀ hu
  obtain ⟨K, hK, hK_coerc⟩ := hH.coercive (M + |c| + 1)
  refine ⟨K, hK, fun δ hδ x y ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hu_bdd : ∀ z : 𝔼 d, |u δ z| ≤ M + |c| / δ := fun z ↦ by
    have h1 := hM_bdd δ hδ z
    have h2 : u δ z = (u δ z + c / δ) - c / δ := by ring
    rw [h2]
    calc |(u δ z + c / δ) - c / δ| ≤ |u δ z + c / δ| + |c / δ| := abs_sub _ _
      _ ≤ M + |c| / δ := by rw [abs_div, abs_of_pos hδ_pos]; linarith
  refine lipschitz_of_isDiscountedHJSubsolution (hu δ hδ).1 hu_bdd hK (fun z p hp ↦ ?_)
    (hu δ hδ).2.2.1 x y
  have hmul : |δ| * (M + |c| / δ) = δ * M + |c| := by
    rw [abs_of_pos hδ_pos, mul_add, mul_div_cancel₀ _ hδ_pos.ne']
  have hδM : δ * M ≤ M := by nlinarith [hδ.2, hM]
  linarith [hK_coerc z p hp]

/-- **Mather-measure inequality for discounted viscosity solutions**: for every `δ > 0` and every
Mather minimizing measure `μ` of `L = fenchelLagrangian H` at level `c`,
`∫ (u_δ + c / δ) dμ ≤ 0`. -/
theorem IsTonelliHamiltonian.integral_discounted_add_div_le_zero_of_isMatherMeasure
    (hH : IsTonelliHamiltonian H) {c δ : ℝ} (hδ : 0 < δ) {uδ : 𝔼 d → ℝ}
    (huδ : IsPeriodicDiscountedViscositySolution H δ uδ)
    {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)} (hμ : IsMatherMeasure (fenchelLagrangian H) c μ) :
    ∫ zv, descendLatticePeriodic (fun x ↦ uδ x + c / δ) zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0 := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  obtain ⟨R, hR, hsupp⟩ := hμ.1.1
  obtain ⟨Bu, _, hBu⟩ := huδ.2.1.exists_abs_le huδ.1
  obtain ⟨Ku, hKu, hKu_coerc⟩ := hH.coercive (|δ| * Bu + 1)
  have hlip : ∀ x y : 𝔼 d, |uδ x - uδ y| ≤ Ku * ‖x - y‖ :=
    lipschitz_of_isDiscountedHJSubsolution huδ.1 hBu hKu
      (fun x p hp ↦ by linarith [hKu_coerc x p hp]) huδ.2.2.1
  have huδ_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic uδ zv.1)
      (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      ((huδ.2.1.continuous_descendLatticePeriodic huδ.1).comp continuous_fst)
  have hL_int : Integrable (descendPhasePeriodic L) (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      (hL.isPhaseLatticePeriodic.continuous_descendPhasePeriodic hL.contDiff.continuous)
  have hstep : δ * ∫ zv, descendLatticePeriodic uδ zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ -c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := ε / (δ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨v, hv_cd, hv_per, hv_close, hv_pde⟩ := exists_smooth_approx_discounted_subsolution
      hH.contDiff.continuous hH.isPhaseLatticePeriodic
      (fun x ↦ IsTonelliLagrangian.convexOn_fiber hH x) huδ.2.1 hlip huδ.2.2.1 hη
    have hv_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic v zv.1)
        (μ : Measure (𝕋 d × 𝔼 d)) :=
      integrable_of_continuous_of_support_subset hR hsupp
        ((hv_per.continuous_descendLatticePeriodic hv_cd.continuous).comp continuous_fst)
    have hg_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦
        ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ) (μ : Measure (𝕋 d × 𝔼 d)) :=
      integrable_of_continuous_of_support_subset hR hsupp
        (continuous_inner_descend_gradient hv_cd hv_per)
    have hmono1 : ∫ zv, (δ * descendLatticePeriodic v zv.1 +
        ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ) ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
        ∫ zv, (η + descendPhasePeriodic L zv) ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
      refine integral_mono ((hv_int.const_mul δ).add hg_int)
        ((integrable_const η).add hL_int) fun zv ↦ ?_
      have hYF := hH.inner_descend_gradient_le_add_fenchelLagrangian v zv
      have hpde := hv_pde (torusToFundamental zv.1)
      rw [show descendLatticePeriodic v zv.1 = v (torusToFundamental zv.1) from rfl]
      linarith
    rw [integral_add (hv_int.const_mul δ) hg_int, integral_const_mul,
      hμ.1.2 v hv_cd hv_per, add_zero, integral_add (integrable_const η) hL_int,
      integral_const, probReal_univ, one_smul, hμ.2] at hmono1
    have hmono2 : ∫ zv, descendLatticePeriodic uδ zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
        ∫ zv, (descendLatticePeriodic v zv.1 + η) ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
      refine integral_mono huδ_int (hv_int.add (integrable_const η)) fun zv ↦ ?_
      have hcl := (abs_le.mp (hv_close (torusToFundamental zv.1))).1
      simp only [descendLatticePeriodic_apply]; linarith
    rw [integral_add hv_int (integrable_const η), integral_const, probReal_univ, one_smul] at hmono2
    have hmul2 := mul_le_mul_of_nonneg_left hmono2 hδ.le
    have hηε : η * (δ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hshift : ∫ zv, descendLatticePeriodic (fun x ↦ uδ x + c / δ) zv.1
      ∂(μ : Measure (𝕋 d × 𝔼 d)) =
      (∫ zv, descendLatticePeriodic uδ zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d))) + c / δ := by
    have heq : (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic (fun x ↦ uδ x + c / δ) zv.1) =
        fun zv ↦ descendLatticePeriodic uδ zv.1 + c / δ := funext fun _ ↦ rfl
    rw [heq, integral_add huδ_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hshift]
  have hdiv : ∫ zv, descendLatticePeriodic uδ zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ -c / δ :=
    (le_div_iff₀' hδ).mpr hstep
  linarith [neg_div δ c]

/-- **Calibrated-curve expectation identity**: for a backward discounted calibrated curve `(γ, V)`
for `u_δ` at `x`, `δ u_δ(x) = ∫ L dμ_δ` where `μ_δ` is the discounted curve occupation measure. -/
theorem IsTonelliHamiltonian.mul_discounted_eq_integral_discountedCurveMeasure
    (hH : IsTonelliHamiltonian H) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) {uδ : 𝔼 d → ℝ}
    (huδ_cont : Continuous uδ) (huδ_per : IsLatticePeriodic uδ)
    {x : 𝔼 d} {γ V : ℝ → 𝔼 d} (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0))
    (hV_bdd : ∀ s ≤ 0, ‖V s‖ ≤ R)
    (hcal : ∀ t ≤ 0, uδ x - Real.exp (t * δ) * uδ (γ t) =
      ∫ s in t..0, Real.exp (s * δ) * fenchelLagrangian H (γ s, V s)) :
    δ * uδ x = ∫ zv, descendPhasePeriodic (fenchelLagrangian H) zv
      ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  obtain ⟨Bu, _, hBu⟩ := huδ_per.exists_abs_le huδ_cont
  obtain ⟨ML, _, hML⟩ := hL.isPhaseLatticePeriodic.exists_bound_on_ball hL.contDiff.continuous hR
  have hL_int : IntegrableOn (fun s : ℝ ↦ δ * Real.exp (δ * s) * L (γ s, V s)) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hδ).const_mul (δ * ML)).mono' ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.mul
        (hL.contDiff.continuous.comp_continuousOn (hγ.prodMk hV))).aestronglyMeasurable
        measurableSet_Iic
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ * Real.exp (δ * s))]
      have hLs : |L (γ s, V s)| ≤ ML := by
        simpa only [Real.norm_eq_abs] using hML (γ s) (V s) (hV_bdd s hs)
      have := mul_le_mul_of_nonneg_left hLs (by positivity : 0 ≤ δ * Real.exp (δ * s))
      linarith
  have htend_rhs := intervalIntegral_tendsto_integral_Iic 0 hL_int tendsto_id
  have htend_lhs : Tendsto (fun t : ℝ ↦ δ * (uδ x - Real.exp (t * δ) * uδ (γ t)))
      atBot (𝓝 (δ * uδ x)) := by
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (t * δ) * uδ (γ t)) atBot (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t ↦ Real.exp (δ * t) * Bu) (fun t ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, mul_comm t δ, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hBu (γ t)) (Real.exp_pos _).le
      · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).mul_const Bu
    simpa using (ht0.const_sub (uδ x)).const_mul δ
  have heq : (fun t : ℝ ↦ δ * (uδ x - Real.exp (t * δ) * uδ (γ t))) =ᶠ[atBot]
      (fun t : ℝ ↦ ∫ s in t..0, δ * Real.exp (δ * s) * L (γ s, V s)) := by
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht
    rw [hcal t ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_comm s δ, mul_assoc]
  have hlim := tendsto_nhds_unique (htend_lhs.congr' heq) htend_rhs
  rw [integral_discountedCurveMeasure_of_continuous hδ hγ hV
    (hL.isPhaseLatticePeriodic.continuous_descendPhasePeriodic hL.contDiff.continuous), hlim]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
    rw [hL.isPhaseLatticePeriodic.descendPhasePeriodic_toUnitAddTorus]

/-- **Subsolution lower bound along a discounted calibrated curve**: for every continuous
`ℤ^d`-periodic viscosity subsolution `w` of `H(x, ∇w) ≤ c` and every discounted calibrated curve
`(γ, V)` at `x`, `w(x) - ∫ w dμ_δ ≤ u_δ(x) + c / δ`. -/
theorem IsTonelliHamiltonian.sub_integral_le_discounted_add_div (hH : IsTonelliHamiltonian H)
    {c δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) {uδ w : 𝔼 d → ℝ}
    (huδ_cont : Continuous uδ) (huδ_per : IsLatticePeriodic uδ)
    (hw_cont : Continuous w) (hw_per : IsLatticePeriodic w)
    (hw_sub : IsHJViscositySubsolution (hamToDual H) Set.univ w c)
    {x : 𝔼 d} {γ V : ℝ → 𝔼 d} (hγ0 : γ 0 = x)
    (hγ : ContinuousOn γ (Iic 0)) (hV : ContinuousOn V (Iic 0)) (hV_bdd : ∀ s ≤ 0, ‖V s‖ ≤ R)
    (hFTC : ∀ t ≤ 0, ∫ s in t..0, V s = x - γ t)
    (hcal : ∀ t ≤ 0, uδ x - Real.exp (t * δ) * uδ (γ t) =
      ∫ s in t..0, Real.exp (s * δ) * fenchelLagrangian H (γ s, V s)) :
    w x - ∫ zv, descendLatticePeriodic w zv.1
        ∂(discountedCurveMeasure hδ hγ hV : Measure (𝕋 d × 𝔼 d)) ≤ uδ x + c / δ := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  set μ : ProbabilityMeasure (𝕋 d × 𝔼 d) := discountedCurveMeasure hδ hγ hV
  have hsupp := support_discountedCurveMeasure_subset hδ hγ hV hV_bdd
  have hcal_int := hH.mul_discounted_eq_integral_discountedCurveMeasure hδ hR huδ_cont huδ_per
    hγ hV hV_bdd hcal
  obtain ⟨Bw, _, hBw⟩ := hw_per.exists_abs_le hw_cont
  obtain ⟨Kw, _, hKw_lip⟩ := exists_lipschitz_of_isHJViscositySubsolution hw_cont ⟨Bw, hBw⟩
    hH.coercive hw_sub
  have hw_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic w zv.1)
      (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      ((hw_per.continuous_descendLatticePeriodic hw_cont).comp continuous_fst)
  have hL_int : Integrable (descendPhasePeriodic L) (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      (hL.isPhaseLatticePeriodic.continuous_descendPhasePeriodic hL.contDiff.continuous)
  suffices hmul : δ * (w x - ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d))) ≤
      δ * (uδ x + c / δ) by
    exact le_of_mul_le_mul_left hmul hδ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η : ℝ := ε / (2 * δ + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨v, hv_cd, hv_per, hv_close, hv_pde⟩ := exists_smooth_approx_subsolution
    hH.contDiff.continuous hH.isPhaseLatticePeriodic
    (fun y ↦ IsTonelliLagrangian.convexOn_fiber hH y) hw_per hKw_lip hw_sub hη
  have hv_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic v zv.1)
      (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      ((hv_per.continuous_descendLatticePeriodic hv_cd.continuous).comp continuous_fst)
  have hg_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦
      ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ) (μ : Measure (𝕋 d × 𝔼 d)) :=
    integrable_of_continuous_of_support_subset hR hsupp
      (continuous_inner_descend_gradient hv_cd hv_per)
  have hmono : ∫ zv, ⟪descendLatticePeriodic (gradient v) zv.1, zv.2⟫_ℝ
      ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
      ∫ zv, ((c + η) + descendPhasePeriodic L zv) ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
    refine integral_mono hg_int ((integrable_const _).add hL_int) fun zv ↦ ?_
    have hYF := hH.inner_descend_gradient_le_add_fenchelLagrangian v zv
    have hpde := hv_pde (torusToFundamental zv.1)
    linarith
  have hibp := integral_grad_discountedCurveMeasure hδ hγ hV hV_bdd
    (by simpa only [hγ0] using hFTC) hv_cd hv_per
  rw [hγ0] at hibp
  rw [hibp, integral_add (integrable_const _) hL_int, integral_const, probReal_univ, one_smul,
    ← hcal_int] at hmono
  have hdiff : ∫ zv, descendLatticePeriodic v zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
      (∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d))) + η := by
    have hm : ∫ zv, descendLatticePeriodic v zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤
        ∫ zv, (descendLatticePeriodic w zv.1 + η) ∂(μ : Measure (𝕋 d × 𝔼 d)) := by
      refine integral_mono hv_int (hw_int.add (integrable_const η)) fun zv ↦ ?_
      have hcl := (abs_le.mp (hv_close (torusToFundamental zv.1))).2
      simp only [descendLatticePeriodic_apply]; linarith
    rwa [integral_add hw_int (integrable_const η), integral_const, probReal_univ, one_smul] at hm
  have hvx : w x - η ≤ v x := by linarith [(abs_le.mp (hv_close x)).1]
  have hmul_v : δ * (w x - ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) - 2 * η) ≤
      δ * (v x - ∫ zv, descendLatticePeriodic v zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d))) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hδc : δ * (uδ x + c / δ) = δ * uδ x + c := by
    rw [mul_add, mul_div_cancel₀ c hδ.ne']
  have hηε : η * (2 * δ + 1) = ε := div_mul_cancel₀ ε (by positivity)
  linarith

private lemma support_subset_of_tendsto_probabilityMeasure {R : ℝ}
    {μs : ℕ → ProbabilityMeasure (𝕋 d × 𝔼 d)} {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)}
    (hsupp : ∀ n, Measure.support (μs n : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ closedBall (0 : 𝔼 d) R)
    (htend : Tendsto μs atTop (𝓝 μ)) :
    Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆ Set.univ ×ˢ closedBall (0 : 𝔼 d) R := by
  let gfun : 𝕋 d × 𝔼 d → ℝ := fun zv ↦ min 1 (max 0 (‖zv.2‖ - R))
  have hg_cont : Continuous gfun :=
    continuous_const.min (continuous_const.max (continuous_snd.norm.sub continuous_const))
  have hg_nonneg : ∀ zv, 0 ≤ gfun zv := fun zv ↦ le_min zero_le_one (le_max_left _ _)
  have hg_le1 : ∀ zv, gfun zv ≤ 1 := fun zv ↦ min_le_left _ _
  let g : (𝕋 d × 𝔼 d) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gfun, hg_cont⟩ 1 fun a b ↦ by
      change |gfun a - gfun b| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [hg_nonneg a, hg_le1 b], by linarith [hg_le1 a, hg_nonneg b]⟩
  have hzero : ∀ n, ∫ zv, g zv ∂(μs n : Measure (𝕋 d × 𝔼 d)) = 0 := fun n ↦ by
    refine integral_eq_zero_of_ae ((ae_norm_le_of_support_subset (hsupp n)).mono fun zv hzv ↦ ?_)
    change min (1 : ℝ) (max 0 (‖zv.2‖ - R)) = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hlim : Tendsto (fun n ↦ ∫ zv, g zv ∂(μs n : Measure (𝕋 d × 𝔼 d))) atTop
      (𝓝 (∫ zv, g zv ∂(μ : Measure (𝕋 d × 𝔼 d)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g
  have hint0 : ∫ zv, g zv ∂(μ : Measure (𝕋 d × 𝔼 d)) = 0 :=
    tendsto_nhds_unique hlim (by simp [hzero])
  have hae0 : ∀ᵐ zv ∂(μ : Measure (𝕋 d × 𝔼 d)), g zv = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nonneg)
      (g.integrable (μ := (μ : Measure (𝕋 d × 𝔼 d))))).mp hint0
  refine Measure.support_subset_of_isClosed (isClosed_univ.prod isClosed_closedBall) ?_
  filter_upwards [hae0] with zv hzv
  refine ⟨mem_univ _, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt
  have hpos : 0 < gfun zv := lt_min one_pos (lt_of_lt_of_le (sub_pos.mpr (not_le.mp hgt))
    (le_max_right _ _))
  exact hpos.ne' hzv

/-- **Prokhorov sequential weak-* compactness** for discounted curve occupation measures with
uniformly bounded velocities `‖V_n s‖ ≤ R`. -/
theorem exists_subseq_tendsto_discountedCurveMeasure {R : ℝ}
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    {γ V : ℕ → ℝ → 𝔼 d} (hγ : ∀ n, ContinuousOn (γ n) (Iic 0))
    (hV : ∀ n, ContinuousOn (V n) (Iic 0)) (hV_bdd : ∀ n, ∀ s ≤ 0, ‖V n s‖ ≤ R) :
    ∃ (μ : ProbabilityMeasure (𝕋 d × 𝔼 d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ discountedCurveMeasure (hδ (φ k)) (hγ (φ k)) (hV (φ k))) atTop (𝓝 μ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set K : Set (𝕋 d × 𝔼 d) := (Set.univ : Set (𝕋 d)) ×ˢ closedBall (0 : 𝔼 d) R
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 R)
  let σ : ℕ → Measure (𝕋 d × 𝔼 d) :=
    fun n ↦ (discountedCurveMeasure (hδ n) (hγ n) (hV n) : Measure (𝕋 d × 𝔼 d))
  have htight : IsTightMeasureSet (range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsupp := support_discountedCurveMeasure_subset (hδ n) (hγ n) (hV n) (hV_bdd n)
    have hnull : σ n Kᶜ = 0 := by
      have hae := ae_norm_le_of_support_subset hsupp
      have hsub : Kᶜ ⊆ {zv : 𝕋 d × 𝔼 d | ¬ ‖zv.2‖ ≤ R} := fun zv hzv ↦ by
        simp only [K, mem_compl_iff, mem_prod, mem_univ, true_and, mem_closedBall,
          dist_zero_right] at hzv
        exact hzv
      exact measure_mono_null hsub hae
    rw [hnull]; exact zero_le
  obtain ⟨μ₀, φ, hμ₀_fin, hφ_mono, _, hweak⟩ := TauCeti.finite_measure_subseq_limit σ 1
    (fun n ↦ by change (discountedCurveMeasure (hδ n) (hγ n) (hV n) : Measure (𝕋 d × 𝔼 d)) univ ≤ 1
                rw [measure_univ]) htight
  have hmass1 : μ₀ univ = 1 := by
    have h1 := hweak (BoundedContinuousFunction.const _ (1 : ℝ))
    simp only [BoundedContinuousFunction.const_apply, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h1
    have hreal : μ₀.real univ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have hfin : μ₀ univ ≠ ⊤ := measure_ne_top μ₀ univ
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (μ₀.real univ) = 1
    rw [hreal, ENNReal.ofReal_one]
  let μ : ProbabilityMeasure (𝕋 d × 𝔼 d) := ⟨μ₀, ⟨hmass1⟩⟩
  refine ⟨μ, φ, hφ_mono, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  exact hweak g

/-- **Weak-* limits of discounted calibrated occupation measures are Mather measures**: if
`δ_n ∈ (0, 1]` tends to `0` and the discounted occupation measures along uniformly bounded-velocity
calibrated curves converge weakly to `μ`, then `μ` is a Mather minimizing measure for
`fenchelLagrangian H` at level `c`. -/
theorem IsTonelliHamiltonian.isMatherMeasure_of_tendsto_discountedCurveMeasure
    (hH : IsTonelliHamiltonian H) {c R : ℝ} (hR : 0 ≤ R)
    (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ))
    {δ : ℕ → ℝ} (hδ_mem : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (hδ_tend : Tendsto δ atTop (𝓝 0))
    {x : ℕ → 𝔼 d} {γ V : ℕ → ℝ → 𝔼 d}
    (hγ0 : ∀ n, γ n 0 = x n) (hγ : ∀ n, ContinuousOn (γ n) (Iic 0))
    (hV : ∀ n, ContinuousOn (V n) (Iic 0)) (hV_bdd : ∀ n, ∀ s ≤ 0, ‖V n s‖ ≤ R)
    (hFTC : ∀ n, ∀ t ≤ 0, ∫ s in t..0, V n s = x n - γ n t)
    (hcal : ∀ n, ∀ t ≤ 0, u (δ n) (x n) - Real.exp (t * δ n) * u (δ n) (γ n t) =
      ∫ s in t..0, Real.exp (s * δ n) * fenchelLagrangian H (γ n s, V n s))
    {μ : ProbabilityMeasure (𝕋 d × 𝔼 d)}
    (htend : Tendsto (fun n ↦ discountedCurveMeasure (hδ_mem n).1 (hγ n) (hV n)) atTop (𝓝 μ)) :
    IsMatherMeasure (fenchelLagrangian H) c μ := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  let μn : ℕ → ProbabilityMeasure (𝕋 d × 𝔼 d) :=
    fun n ↦ discountedCurveMeasure (hδ_mem n).1 (hγ n) (hV n)
  have hsupp_n : ∀ n, Measure.support (μn n : Measure (𝕋 d × 𝔼 d)) ⊆
      Set.univ ×ˢ closedBall (0 : 𝔼 d) R :=
    fun n ↦ support_discountedCurveMeasure_subset (hδ_mem n).1 (hγ n) (hV n) (hV_bdd n)
  have hsupp_μ : Measure.support (μ : Measure (𝕋 d × 𝔼 d)) ⊆
      Set.univ ×ˢ closedBall (0 : 𝔼 d) R :=
    support_subset_of_tendsto_probabilityMeasure hsupp_n htend
  have htend_cont : ∀ {f : 𝕋 d × 𝔼 d → ℝ}, Continuous f →
      Tendsto (fun n ↦ ∫ zv, f zv ∂(μn n : Measure (𝕋 d × 𝔼 d))) atTop
        (𝓝 (∫ zv, f zv ∂(μ : Measure (𝕋 d × 𝔼 d)))) := fun {f} hf ↦ by
    have h1 :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (boundedClamp hR hf)
    rw [← integral_eq_integral_boundedClamp hR hsupp_μ hf] at h1
    exact h1.congr fun n ↦ (integral_eq_integral_boundedClamp hR (hsupp_n n) hf).symm
  refine ⟨⟨⟨R, hR, hsupp_μ⟩, fun φ hφ_cd hφ_per ↦ ?_⟩, ?_⟩
  · obtain ⟨Bφ, _, hBφ⟩ := hφ_per.exists_abs_le hφ_cd.continuous
    have hlim1 := htend_cont (continuous_inner_descend_gradient hφ_cd hφ_per)
    have hlim2 : Tendsto (fun n ↦ ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ
        ∂(μn n : Measure (𝕋 d × 𝔼 d))) atTop (𝓝 0) := by
      have hibp : ∀ n, ∫ zv, ⟪descendLatticePeriodic (gradient φ) zv.1, zv.2⟫_ℝ
          ∂(μn n : Measure (𝕋 d × 𝔼 d)) =
          δ n * (φ (x n) - ∫ zv, descendLatticePeriodic φ zv.1
            ∂(μn n : Measure (𝕋 d × 𝔼 d))) := fun n ↦ by
        have h := integral_grad_discountedCurveMeasure (hδ_mem n).1 (hγ n) (hV n) (hV_bdd n)
          (by simpa only [hγ0 n] using hFTC n) hφ_cd hφ_per
        rwa [hγ0 n] at h
      simp_rw [hibp]
      refine squeeze_zero_norm (a := fun n ↦ δ n * (2 * Bφ)) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ_mem n).1]
        have hint_bdd : |∫ zv, descendLatticePeriodic φ zv.1 ∂(μn n : Measure (𝕋 d × 𝔼 d))| ≤
            Bφ := by
          calc |∫ zv, descendLatticePeriodic φ zv.1 ∂(μn n : Measure (𝕋 d × 𝔼 d))|
              ≤ ∫ zv, |descendLatticePeriodic φ zv.1| ∂(μn n : Measure (𝕋 d × 𝔼 d)) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _zv, Bφ ∂(μn n : Measure (𝕋 d × 𝔼 d)) := integral_mono
                (integrable_of_continuous_of_support_subset hR (hsupp_n n)
                  ((hφ_per.continuous_descendLatticePeriodic hφ_cd.continuous).comp
                    continuous_fst)).abs (integrable_const Bφ) fun zv ↦ hBφ _
            _ = Bφ := by simp
        refine mul_le_mul_of_nonneg_left ?_ (hδ_mem n).1.le
        calc |φ (x n) - ∫ zv, descendLatticePeriodic φ zv.1 ∂(μn n : Measure (𝕋 d × 𝔼 d))|
            ≤ |φ (x n)| + |∫ zv, descendLatticePeriodic φ zv.1 ∂(μn n : Measure (𝕋 d × 𝔼 d))| :=
              abs_sub _ _
          _ ≤ 2 * Bφ := by linarith [hBφ (x n)]
      · simpa using hδ_tend.mul_const (2 * Bφ)
    exact tendsto_nhds_unique hlim1 hlim2
  · obtain ⟨M, _, hM_bdd⟩ := hH.exists_abs_discounted_add_div_le hw₀ hu
    have hL_cont : Continuous (descendPhasePeriodic L) :=
      hL.isPhaseLatticePeriodic.continuous_descendPhasePeriodic hL.contDiff.continuous
    have hlim1 := htend_cont hL_cont
    have hcal_eq : ∀ n, ∫ zv, descendPhasePeriodic L zv ∂(μn n : Measure (𝕋 d × 𝔼 d)) =
        δ n * (u (δ n) (x n) + c / δ n) - c := fun n ↦ by
      have h := hH.mul_discounted_eq_integral_discountedCurveMeasure (hδ_mem n).1 hR
        (hu (δ n) (hδ_mem n)).1 (hu (δ n) (hδ_mem n)).2.1 (hγ n) (hV n) (hV_bdd n) (hcal n)
      rw [← h, mul_add, mul_div_cancel₀ c (hδ_mem n).1.ne', add_sub_cancel_right]
    have hlim2 : Tendsto (fun n ↦ ∫ zv, descendPhasePeriodic L zv ∂(μn n : Measure (𝕋 d × 𝔼 d)))
        atTop (𝓝 (-c)) := by
      simp_rw [hcal_eq]
      have ht0 : Tendsto (fun n ↦ δ n * (u (δ n) (x n) + c / δ n)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n ↦ δ n * M) (fun n ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ_mem n).1]
          exact mul_le_mul_of_nonneg_left (hM_bdd (δ n) (hδ_mem n) (x n)) (hδ_mem n).1.le
        · simpa using hδ_tend.mul_const M
      simpa using ht0.sub_const c
    exact tendsto_nhds_unique hlim1 hlim2

/-- The **DFIZ maximal subsolution** at effective level `c`: the pointwise supremum of all
continuous `ℤ^d`-periodic viscosity subsolutions of `H(x, ∇w) ≤ c` having nonpositive integral
against every Mather minimizing measure of `fenchelLagrangian H`. -/
noncomputable def matherMaximalSubsolution (H : 𝔼 d × 𝔼 d → ℝ) (c : ℝ) (x : 𝔼 d) : ℝ :=
  sSup {v : ℝ | ∃ w : 𝔼 d → ℝ, Continuous w ∧ IsLatticePeriodic w ∧
    IsHJViscositySubsolution (hamToDual H) Set.univ w c ∧
    (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
      ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧ v = w x}

/-- Definitional equality for `Dynamics.matherMaximalSubsolution`. -/
lemma matherMaximalSubsolution_def (H : 𝔼 d × 𝔼 d → ℝ) (c : ℝ) :
    matherMaximalSubsolution H c = fun x ↦
      sSup {v : ℝ | ∃ w : 𝔼 d → ℝ, Continuous w ∧ IsLatticePeriodic w ∧
        IsHJViscositySubsolution (hamToDual H) Set.univ w c ∧
        (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
          ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧ v = w x} :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.matherMaximalSubsolution`. -/
@[simp, grind =]
lemma matherMaximalSubsolution_apply (H : 𝔼 d × 𝔼 d → ℝ) (c : ℝ) (x : 𝔼 d) :
    matherMaximalSubsolution H c x =
      sSup {v : ℝ | ∃ w : 𝔼 d → ℝ, Continuous w ∧ IsLatticePeriodic w ∧
        IsHJViscositySubsolution (hamToDual H) Set.univ w c ∧
        (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
          ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧ v = w x} :=
  rfl

private lemma subseq_limit_eq_matherMaximalSubsolution (hH : IsTonelliHamiltonian H)
    {c R : ℝ} (hR : 0 < R) (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ))
    (hcal_ex : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x : 𝔼 d, ∃ γ V : ℝ → 𝔼 d,
      γ 0 = x ∧ ContinuousOn γ (Iic 0) ∧ ContinuousOn V (Iic 0) ∧ (∀ s ≤ 0, ‖V s‖ ≤ R) ∧
      (∀ t ≤ 0, ∫ s in t..0, V s = x - γ t) ∧
      (∀ t ≤ 0, u δ x - Real.exp (t * δ) * u δ (γ t) =
        ∫ s in t..0, Real.exp (s * δ) * fenchelLagrangian H (γ s, V s)))
    {δ : ℕ → ℝ} (hδ_mem : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (hδ_tend : Tendsto δ atTop (𝓝 0))
    {u_lim : 𝔼 d → ℝ}
    (hunif : TendstoUniformly (fun n x ↦ u (δ n) x + c / δ n) u_lim atTop) :
    IsPeriodicViscosityCellSolution H u_lim c ∧
      (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
        ∫ zv, descendLatticePeriodic u_lim zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧
      u_lim = matherMaximalSubsolution H c := by
  have hcell : IsPeriodicViscosityCellSolution H u_lim c :=
    isPeriodicViscosityCellSolution_of_tendstoUniformly_discounted hH.contDiff.continuous
      (fun n ↦ (hδ_mem n).1.ne') hδ_tend (fun n ↦ hu (δ n) (hδ_mem n)) hunif
  have hmather : ∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
      ∫ zv, descendLatticePeriodic u_lim zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0 := fun μ hμ ↦ by
    obtain ⟨Rμ, hRμ, hsuppμ⟩ := hμ.1.1
    have hlim_int : Tendsto (fun n ↦
        ∫ zv, descendLatticePeriodic (fun x ↦ u (δ n) x + c / δ n) zv.1
          ∂(μ : Measure (𝕋 d × 𝔼 d)))
        atTop (𝓝 (∫ zv, descendLatticePeriodic u_lim zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hf_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦
          descendLatticePeriodic (fun x ↦ u (δ n) x + c / δ n) zv.1) (μ : Measure (𝕋 d × 𝔼 d)) :=
        integrable_of_continuous_of_support_subset hRμ hsuppμ
          ((((hu (δ n) (hδ_mem n)).2.1.add (isLatticePeriodic_const _))
            |>.continuous_descendLatticePeriodic
              ((hu (δ n) (hδ_mem n)).1.add continuous_const)).comp continuous_fst)
      have hg_int : Integrable (fun zv : 𝕋 d × 𝔼 d ↦ descendLatticePeriodic u_lim zv.1)
          (μ : Measure (𝕋 d × 𝔼 d)) :=
        integrable_of_continuous_of_support_subset hRμ hsuppμ
          ((hcell.2.1.continuous_descendLatticePeriodic hcell.1).comp continuous_fst)
      rw [Real.dist_eq, ← integral_sub hf_int hg_int]
      have hdiff_per : IsLatticePeriodic (fun x ↦ |u (δ n) x + c / δ n - u_lim x|) :=
        (((hu (δ n) (hδ_mem n)).2.1.add (isLatticePeriodic_const _)).sub hcell.2.1).comp abs
      have hdiff_cont : Continuous (fun x ↦ |u (δ n) x + c / δ n - u_lim x|) :=
        (((hu (δ n) (hδ_mem n)).1.add continuous_const).sub hcell.1).abs
      obtain ⟨x₀, hx₀⟩ := hdiff_per.exists_isMaxOn_univ hdiff_cont
      have hlt : |u (δ n) x₀ + c / δ n - u_lim x₀| < ε := by
        simpa only [Real.dist_eq, abs_sub_comm] using hN n hn x₀
      calc |∫ zv, (descendLatticePeriodic (fun x ↦ u (δ n) x + c / δ n) zv.1 -
            descendLatticePeriodic u_lim zv.1) ∂(μ : Measure (𝕋 d × 𝔼 d))|
          ≤ ∫ zv, |descendLatticePeriodic (fun x ↦ u (δ n) x + c / δ n) zv.1 -
              descendLatticePeriodic u_lim zv.1| ∂(μ : Measure (𝕋 d × 𝔼 d)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _zv, |u (δ n) x₀ + c / δ n - u_lim x₀| ∂(μ : Measure (𝕋 d × 𝔼 d)) :=
            integral_mono (hf_int.sub hg_int).abs (integrable_const _)
              fun zv ↦ hx₀ (mem_univ (torusToFundamental zv.1))
        _ = |u (δ n) x₀ + c / δ n - u_lim x₀| := by simp
        _ < ε := hlt
    exact le_of_tendsto hlim_int (Eventually.of_forall fun n ↦
      hH.integral_discounted_add_div_le_zero_of_isMatherMeasure (hδ_mem n).1
        (hu (δ n) (hδ_mem n)) hμ)
  have hmax : ∀ x : 𝔼 d, ∀ w : 𝔼 d → ℝ, Continuous w → IsLatticePeriodic w →
      IsHJViscositySubsolution (hamToDual H) Set.univ w c →
      (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
        ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) →
      w x ≤ u_lim x := fun x w hw_cont hw_per hw_sub hw_mather ↦ by
    choose γ V hγ0 hγ hV hV_bdd hFTC hcal using fun n ↦ hcal_ex (δ n) (hδ_mem n) x
    obtain ⟨μ, ψ, hψ_mono, hμ_tend⟩ := exists_subseq_tendsto_discountedCurveMeasure
      (fun n ↦ (hδ_mem n).1) hγ hV hV_bdd
    have hμ_mather : IsMatherMeasure (fenchelLagrangian H) c μ :=
      hH.isMatherMeasure_of_tendsto_discountedCurveMeasure hR.le hw₀ hu
        (fun k ↦ hδ_mem (ψ k)) (hδ_tend.comp hψ_mono.tendsto_atTop)
        (fun k ↦ hγ0 (ψ k)) (fun k ↦ hγ (ψ k)) (fun k ↦ hV (ψ k))
        (fun k ↦ hV_bdd (ψ k)) (fun k ↦ hFTC (ψ k)) (fun k ↦ hcal (ψ k)) hμ_tend
    have hlow : ∀ k, w x - ∫ zv, descendLatticePeriodic w zv.1
        ∂(discountedCurveMeasure (hδ_mem (ψ k)).1 (hγ (ψ k)) (hV (ψ k)) : Measure (𝕋 d × 𝔼 d)) ≤
        u (δ (ψ k)) x + c / δ (ψ k) := fun k ↦
      hH.sub_integral_le_discounted_add_div (hδ_mem (ψ k)).1 hR.le
        (hu (δ (ψ k)) (hδ_mem (ψ k))).1 (hu (δ (ψ k)) (hδ_mem (ψ k))).2.1
        hw_cont hw_per hw_sub (hγ0 (ψ k)) (hγ (ψ k)) (hV (ψ k)) (hV_bdd (ψ k))
        (hFTC (ψ k)) (hcal (ψ k))
    obtain ⟨Bw, _, hBw⟩ := hw_per.exists_abs_le hw_cont
    let gw : (𝕋 d × 𝔼 d) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun zv ↦ descendLatticePeriodic w zv.1,
          (hw_per.continuous_descendLatticePeriodic hw_cont).comp continuous_fst⟩
        (2 * Bw) fun a b ↦ by
          change |w (torusToFundamental a.1) - w (torusToFundamental b.1)| ≤ 2 * Bw
          have ha := hBw (torusToFundamental a.1)
          have hb := hBw (torusToFundamental b.1)
          exact (abs_sub _ _).trans (by linarith)
    have hlim_w : Tendsto (fun k ↦ w x - ∫ zv, descendLatticePeriodic w zv.1
        ∂(discountedCurveMeasure (hδ_mem (ψ k)).1 (hγ (ψ k)) (hV (ψ k)) : Measure (𝕋 d × 𝔼 d)))
        atTop (𝓝 (w x - ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)))) :=
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_tend) gw).const_sub (w x)
    have hlim_u : Tendsto (fun k ↦ u (δ (ψ k)) x + c / δ (ψ k)) atTop (𝓝 (u_lim x)) :=
      (hunif.tendsto_at x).comp hψ_mono.tendsto_atTop
    have hle := le_of_tendsto_of_tendsto hlim_w hlim_u (Eventually.of_forall hlow)
    linarith [hw_mather μ hμ_mather]
  refine ⟨hcell, hmather, funext fun x ↦ ?_⟩
  rw [matherMaximalSubsolution_apply]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨u_lim, hcell.1, hcell.2.1, hcell.2.2.1, hmather, rfl⟩
    refine ⟨u_lim x, ?_⟩
    rintro _ ⟨w, hw_cont, hw_per, hw_sub, hw_m, rfl⟩
    exact hmax x w hw_cont hw_per hw_sub hw_m
  · refine csSup_le ⟨u_lim x, u_lim, hcell.1, hcell.2.1, hcell.2.2.1, hmather, rfl⟩ ?_
    rintro _ ⟨w, hw_cont, hw_per, hw_sub, hw_m, rfl⟩
    exact hmax x w hw_cont hw_per hw_sub hw_m

/-- **DFIZ Vanishing-Discount Selection Theorem (explicit limit)**: under the existence of
uniformly bounded-velocity calibrated curves for `δ ∈ (0, 1]`, the shifted discounted viscosity
solutions `u_δ + c / δ` converge uniformly as `δ → 0⁺` to `matherMaximalSubsolution H c`. -/
theorem IsTonelliHamiltonian.tendstoUniformly_discounted_add_effectiveHamiltonian
    (hH : IsTonelliHamiltonian H) {c R : ℝ} (hR : 0 < R)
    (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ))
    (hcal_ex : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x : 𝔼 d, ∃ γ V : ℝ → 𝔼 d,
      γ 0 = x ∧ ContinuousOn γ (Iic 0) ∧ ContinuousOn V (Iic 0) ∧ (∀ s ≤ 0, ‖V s‖ ≤ R) ∧
      (∀ t ≤ 0, ∫ s in t..0, V s = x - γ t) ∧
      (∀ t ≤ 0, u δ x - Real.exp (t * δ) * u δ (γ t) =
        ∫ s in t..0, Real.exp (s * δ) * fenchelLagrangian H (γ s, V s))) :
    TendstoUniformly (fun δ x ↦ u δ x + c / δ) (matherMaximalSubsolution H c) (𝓝[>] 0) := by
  obtain ⟨M, _, hM_bdd⟩ := hH.exists_abs_discounted_add_div_le hw₀ hu
  obtain ⟨K, _, hK_lip⟩ := hH.exists_lipschitz_discounted hw₀ hu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ δ : ℝ in 𝓝[>] 0, ∃ x : 𝔼 d,
      ε ≤ dist (matherMaximalSubsolution H c x) (u δ x + c / δ) := by
    rw [Filter.Frequently]
    intro hev
    apply hnot
    filter_upwards [hev] with δ hδ x
    push Not at hδ
    exact hδ x
  have hseq : ∀ n : ℕ, ∃ δ ∈ Ioc (0 : ℝ) (min 1 (1 / ((n : ℝ) + 1))),
      ∃ x : 𝔼 d, ε ≤ dist (matherMaximalSubsolution H c x) (u δ x + c / δ) := fun n ↦ by
    have hpos : 0 < min (1 : ℝ) (1 / ((n : ℝ) + 1)) := lt_min one_pos (by positivity)
    have hmem : Ioc (0 : ℝ) (min 1 (1 / ((n : ℝ) + 1))) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hpos
    by_contra hnone
    push Not at hnone
    exact hfreq (Filter.mem_of_superset hmem fun δ hδ hbad ↦ by
      obtain ⟨x, hx⟩ := hbad
      exact (hnone δ hδ x).not_ge hx)
  choose δ hδ_int x hx_far using hseq
  have hδ_mem : ∀ n, δ n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨(hδ_int n).1, (hδ_int n).2.trans (min_le_left _ _)⟩
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hδ_mem n).1.le)
      (fun n ↦ (hδ_int n).2.trans (min_le_right _ _)) ?_
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, u_lim, hφ_mono, _, _, _, hunif⟩ :=
    exists_subseq_tendstoUniformly_of_isLatticePeriodic_lipschitz
      (f := fun n x ↦ u (δ n) x + c / δ n) (M := M) (K := K)
      (fun n ↦ (hu (δ n) (hδ_mem n)).2.1.add (isLatticePeriodic_const _))
      (fun n y ↦ hM_bdd (δ n) (hδ_mem n) y)
      (fun n y z ↦ by simpa only [add_sub_add_right_eq_sub] using hK_lip (δ n) (hδ_mem n) y z)
  have ⟨_, _, hlim_eq⟩ := subseq_limit_eq_matherMaximalSubsolution hH hR hw₀ hu hcal_ex
    (fun k ↦ hδ_mem (φ k)) (hδ_tend.comp hφ_mono.tendsto_atTop) hunif
  rw [hlim_eq] at hunif
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.mp hunif ε hε).exists
  exact (hk (x (φ k))).not_ge (hx_far (φ k))

/-- **Davini–Fathi–Iturriaga–Zavidovique (DFIZ) Vanishing-Discount Selection Theorem**: for a
periodic `C²` Tonelli Hamiltonian `H` at Mañé critical level `c`, if periodic discounted viscosity
solutions `u_δ` admit uniformly bounded-velocity calibrated curves on `(-∞, 0]` for `δ ∈ (0, 1]`,
then there exists a unique `u* : 𝔼 d → ℝ` which is a periodic viscosity cell solution (equivalently
backward Lax–Oleinik invariant), is the uniform vanishing-discount limit of `u_δ + c / δ` as
`δ → 0⁺`, integrates nonpositively against every Mather measure, and equals the pointwise supremum
of all such periodic viscosity subsolutions. -/
theorem IsTonelliHamiltonian.exists_tendstoUniformly_discounted_add_const
    (hH : IsTonelliHamiltonian H) {c R : ℝ} (hR : 0 < R)
    (hw₀ : ∃ w₀, IsPeriodicViscosityCellSolution H w₀ c)
    {u : ℝ → 𝔼 d → ℝ} (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, IsPeriodicDiscountedViscositySolution H δ (u δ))
    (hcal_ex : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x : 𝔼 d, ∃ γ V : ℝ → 𝔼 d,
      γ 0 = x ∧ ContinuousOn γ (Iic 0) ∧ ContinuousOn V (Iic 0) ∧ (∀ s ≤ 0, ‖V s‖ ≤ R) ∧
      (∀ t ≤ 0, ∫ s in t..0, V s = x - γ t) ∧
      (∀ t ≤ 0, u δ x - Real.exp (t * δ) * u δ (γ t) =
        ∫ s in t..0, Real.exp (s * δ) * fenchelLagrangian H (γ s, V s))) :
    ∃! u_star : 𝔼 d → ℝ,
      (IsPeriodicViscosityCellSolution H u_star c ∧
        ∀ t : ℝ, 0 < t →
          backwardLaxOleinik (fenchelLagrangian H) t u_star = fun x ↦ u_star x - t * c) ∧
      TendstoUniformly (fun δ x ↦ u δ x + c / δ) u_star (𝓝[>] 0) ∧
      (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
        ∫ zv, descendLatticePeriodic u_star zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧
      (∀ x : 𝔼 d, u_star x = sSup {v : ℝ | ∃ w : 𝔼 d → ℝ, Continuous w ∧ IsLatticePeriodic w ∧
        IsHJViscositySubsolution (hamToDual H) Set.univ w c ∧
        (∀ μ, IsMatherMeasure (fenchelLagrangian H) c μ →
          ∫ zv, descendLatticePeriodic w zv.1 ∂(μ : Measure (𝕋 d × 𝔼 d)) ≤ 0) ∧ v = w x}) := by
  have hunif_nhds := hH.tendstoUniformly_discounted_add_effectiveHamiltonian hR hw₀ hu hcal_ex
  let δn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδn_mem : ∀ n, δn n ∈ Ioc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hδn_tend : Tendsto δn atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hδn_mem n).1⟩
    simpa only [δn, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hunif_seq : TendstoUniformly (fun n x ↦ u (δn n) x + c / δn n)
      (matherMaximalSubsolution H c) atTop :=
    fun s hs ↦ hδn_tend.eventually (hunif_nhds s hs)
  obtain ⟨hcell, hmather, _⟩ := subseq_limit_eq_matherMaximalSubsolution hH hR hw₀ hu hcal_ex
    hδn_mem (tendsto_nhdsWithin_iff.mp hδn_tend).1 hunif_seq
  have hLO := (hH.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik
    hcell.1 hcell.2.1 c).mp hcell
  refine ⟨matherMaximalSubsolution H c,
    ⟨⟨hcell, hLO⟩, hunif_nhds, hmather, fun x ↦ matherMaximalSubsolution_apply H c x⟩, ?_⟩
  rintro u' ⟨-, hu'_unif, -, -⟩
  exact funext fun x ↦ tendsto_nhds_unique (hu'_unif.tendsto_at x) (hunif_nhds.tendsto_at x)

end VanishingDiscount

end Dynamics
