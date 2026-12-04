module

public import PaperLib.Statistics.KernelMethod.RKHSInterop.AronszajnKernelBridge
public import PaperLib.Statistics.KernelMethod.RKHSInterop.MercerGaussianBridge
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.Bochner.PolyaCriterion
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Gaussian.Measure

/-!
# Shift-Invariant Kernels, Bochner Spectral Feature Maps, and Characteristic MMD Identities

This module establishes the harmonic-analytic interoperability bridge between subtraction-form
positive-definite functions (`TauCeti.IsPositiveDefiniteSub`), Bochner spectral measures
(`TauCeti.bochnerMeasure`), Gaussian-process covariance kernels
(`ProbabilityTheory.IsCovarianceKernel`), reproducing kernel Hilbert spaces (`RKHS`), and kernel
maximum mean discrepancy (`RKHS.mmd`):

1. **Shift-invariant positive-definiteness and origin-continuity upgrades**: proves the exact
   equivalences between `Matrix.PosSemidef (fun x y ↦ ψ (x - y))`,
   `ProbabilityTheory.IsCovarianceKernel (fun x y ↦ ψ (x - y))`, and
   `TauCeti.IsPositiveDefiniteSub`, together with the strict positive-definiteness equivalence and
   the upgrade from continuity at `0` to uniform continuity, joint continuity, and uniform diagonal
   boundedness `|ψ z| ≤ ψ 0`.
2. **Bochner `L²` spectral feature maps and canonical RKHS linear isometries**:
   - Constructs the complex Fourier-atom feature map `bochnerFeatureLp Λ : V → Lp ℂ 2 Λ` sending
     `x ↦ (q ↦ fourierAtom (-x) q)` and proves that for `Λ = TauCeti.bochnerMeasure ψ` its `L²`
     inner product recovers `ψ (x - y)`, inducing the canonical `ℂ`-linear isometry
     `bochnerRKHSIsometry : H →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.bochnerMeasure ψ)`.
   - Constructs the real cosine–sine spectral feature map
     `bochnerTrigFeatureLp Λ : V → WithLp 2 (Lp ℝ 2 Λ × Lp ℝ 2 Λ)` and induces the canonical
     `ℝ`-linear isometry `bochnerRealRKHSIsometry` out of any complete real scalar RKHS `H` with
     shift-invariant kernel `ψ (x - y)`.
3. **Bochner spectral integral identities for kernel MMD and full-support metricity**: proves
   automatic strong measurability of `RKHS.kerFun H · 1` for continuous shift-invariant kernels on
   finite-dimensional real inner-product spaces, establishes the spectral MMD identities
   `RKHS.mmd H P Q ^ 2 = ∫ q, ‖signedFourierTransform (P - Q) q‖² ∂Λ` and
   `RKHS.mmd H P Q ^ 2 = ∫ q, ‖charFun P ((-2π) • q) - charFun Q ((-2π) • q)‖² ∂Λ`, characterizes
   MMD metricity on `ProbabilityMeasure V` via `Measure.support Λ = Set.univ`, and deduces both
   `IsCharacteristicKernel` and `Matrix.IsStrictlyPosDef` whenever `Λ` is open-positive.
4. **Concrete shift-invariant kernel families and sharpness**: proves explicit Lebesgue spectral
   density, open-positivity, strict positive definiteness, and characteristicness of
   `ProbabilityTheory.rbfKernel c` (`c > 0`), bridges Pólya's convexity criterion, triangular tent
   kernels (`TauCeti.tentKernel`), and symmetric `α`-stable / Laplace kernels (`e^{-c |x - y|^α}`)
   into `IsCovarianceKernel` and `Matrix.IsStrictlyPosDef`, and exhibits the shift-invariant cosine
   kernel `cos(2π(x - y))` on `ℝ` where `δ_0 ≠ δ_1` has zero MMD.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.PosDefInterop.shiftInvariantKernel_iff_posDefSub`,
  `MeasureTheory.PosDefInterop.isCovarianceKernel_shiftInvariant_iff_posDefSub`,
  `MeasureTheory.PosDefInterop.isStrictlyPosDef_shiftInvariant_ofReal_iff`,
  `MeasureTheory.PosDefInterop.uniformContinuous_and_bdd_of_continuousAt_zero`.
* `MeasureTheory.PosDefInterop.bochnerFeatureLp`,
  `MeasureTheory.PosDefInterop.bochnerRKHSIsometry`,
  `MeasureTheory.PosDefInterop.bochnerTrigFeatureLp`,
  `MeasureTheory.PosDefInterop.bochnerRealRKHSIsometry`.
* `MeasureTheory.PosDefInterop.mmdSq_bochner_spectral_integral_eq`,
  `MeasureTheory.PosDefInterop.mmdSq_bochner_charFun_integral_eq`,
  `MeasureTheory.PosDefInterop.mmd_metric_shiftInvariant_iff_bochnerSupport_eq_univ`,
  `MeasureTheory.PosDefInterop.isCharacteristic_and_strictlyPosDef_of_openPos_bochnerMeasure`.
* `MeasureTheory.PosDefInterop.isOpenPosMeasure_bochnerMeasure_rbfKernel`,
  `MeasureTheory.PosDefInterop.isStrictlyPosDef_and_characteristic_rbfKernel`,
  `MeasureTheory.PosDefInterop.isCovarianceKernel_shiftInvariant_of_polya`,
  `MeasureTheory.PosDefInterop.isCovarianceKernel_and_strictlyPosDef_tentKernel`,
  `MeasureTheory.PosDefInterop.isCovarianceKernel_exp_neg_mul_abs_rpow`,
  `MeasureTheory.PosDefInterop.isStrictlyPosDef_laplaceKernel`,
  `MeasureTheory.PosDefInterop.cosShiftInvariantKernel_not_characteristic`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ComplexOrder ENNReal FourierTransform InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology

namespace MeasureTheory.PosDefInterop

/-! ### 1. Shift-invariant kernels, `IsPositiveDefiniteSub`, and continuity upgrades -/

section ShiftInvariantEquivalences

/-- On any additive commutative group `G`, positive semidefiniteness of the complex shift-invariant
kernel `(x, y) ↦ ψ (x - y)` is equivalent to `TauCeti.IsPositiveDefiniteSub ψ`. -/
theorem shiftInvariantKernel_iff_posDefSub {G : Type*} [AddCommGroup G] (ψ : G → ℂ) :
    Matrix.PosSemidef (fun x y : G ↦ ψ (x - y)) ↔ TauCeti.IsPositiveDefiniteSub ψ :=
  TauCeti.isPositiveDefiniteSub_iff_posSemidef.symm

/-- Real-valued specialization of `shiftInvariantKernel_iff_posDefSub` via complexification
`z ↦ (ψ z : ℂ)`. -/
theorem shiftInvariantKernel_ofReal_iff_posDefSub {G : Type*} [AddCommGroup G] (ψ : G → ℝ) :
    Matrix.PosSemidef (fun x y : G ↦ ψ (x - y)) ↔
      TauCeti.IsPositiveDefiniteSub (fun z : G ↦ (ψ z : ℂ)) :=
  (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).symm.trans
    (shiftInvariantKernel_iff_posDefSub fun z : G ↦ (ψ z : ℂ))

/-- Exact equivalence between shift-invariant Gaussian-process covariance kernels
`ProbabilityTheory.IsCovarianceKernel (fun x y ↦ ψ (x - y))` and
`TauCeti.IsPositiveDefiniteSub (fun z ↦ (ψ z : ℂ))`. -/
theorem isCovarianceKernel_shiftInvariant_iff_posDefSub {G : Type*} [AddCommGroup G]
    (ψ : G → ℝ) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : G ↦ ψ (x - y)) ↔
      TauCeti.IsPositiveDefiniteSub (fun z : G ↦ (ψ z : ℂ)) := by
  rw [PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef,
    shiftInvariantKernel_ofReal_iff_posDefSub]

/-- Equivalence between `Matrix.IsStrictlyPosDef (fun x y ↦ ψ (x - y))` and
`TauCeti.IsStrictlyPositiveDefiniteSub ψ` for `ψ : G → ℂ`. -/
theorem isStrictlyPosDef_shiftInvariant_iff {G : Type*} [AddCommGroup G] (ψ : G → ℂ) :
    Matrix.IsStrictlyPosDef (fun x y : G ↦ ψ (x - y)) ↔
      TauCeti.IsStrictlyPositiveDefiniteSub ψ :=
  TauCeti.isStrictlyPositiveDefiniteSub_iff.symm

/-- Real-valued strict positive-definiteness equivalence for shift-invariant kernels
`(x, y) ↦ ψ (x - y)` on an additive commutative group `G`. -/
theorem isStrictlyPosDef_shiftInvariant_ofReal_iff {G : Type*} [AddCommGroup G] (ψ : G → ℝ) :
    Matrix.IsStrictlyPosDef (fun x y : G ↦ ψ (x - y)) ↔
      TauCeti.IsStrictlyPositiveDefiniteSub (fun z : G ↦ (ψ z : ℂ)) :=
  (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).symm.trans
    (isStrictlyPosDef_shiftInvariant_iff fun z : G ↦ (ψ z : ℂ))

/-- **Origin-continuity and diagonal-bound upgrade** for shift-invariant covariance kernels on a
seminormed additive commutative group: continuity of `ψ` at `0` upgrades automatically to uniform
continuity of `ψ`, joint continuity of `(x, y) ↦ ψ (x - y)`, nonnegativity `0 ≤ ψ 0`, and uniform
boundedness `|ψ z| ≤ ψ 0`. -/
theorem uniformContinuous_and_bdd_of_continuousAt_zero {G : Type*} [SeminormedAddCommGroup G]
    {ψ : G → ℝ} (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : G ↦ ψ (x - y)))
    (h0 : ContinuousAt ψ 0) :
    UniformContinuous ψ ∧
      Continuous (Function.uncurry fun x y : G ↦ ψ (x - y)) ∧
      0 ≤ ψ 0 ∧
      ∀ z : G, |ψ z| ≤ ψ 0 := by
  have hpd : TauCeti.IsPositiveDefiniteSub (fun z : G ↦ (ψ z : ℂ)) :=
    (isCovarianceKernel_shiftInvariant_iff_posDefSub ψ).mp hcov
  have hcont0C : ContinuousAt (fun z : G ↦ (ψ z : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp h0
  have hucC : UniformContinuous (fun z : G ↦ (ψ z : ℂ)) :=
    hpd.uniformContinuous_of_continuousAt_zero hcont0C
  have huc : UniformContinuous ψ := Complex.reCLM.uniformContinuous.comp hucC
  have hjoint : Continuous (Function.uncurry fun x y : G ↦ ψ (x - y)) :=
    huc.continuous.comp (continuous_fst.sub continuous_snd)
  have h0_nonneg : 0 ≤ ψ 0 := by simpa using hpd.map_zero_re_nonneg
  have hbdd : ∀ z : G, |ψ z| ≤ ψ 0 := fun z ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hpd.norm_apply_le_map_zero_re z
  exact ⟨huc, hjoint, h0_nonneg, hbdd⟩

end ShiftInvariantEquivalences

/-! ### 2. Bochner `L²(Λ)` spectral feature maps and canonical RKHS linear isometries -/

section BochnerFeatureIsometries

/-- For any finite Borel measure `Λ` on a real inner-product space `V` and any `x : V`, the
conjugate Fourier atom `q ↦ TauCeti.fourierAtom (-x) q = exp(2πi ⟪x, q⟫_ℝ)` belongs to
`MemLp · 2 Λ`. -/
theorem memLp_bochnerAtom {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (Λ : Measure V) [IsFiniteMeasure Λ] (x : V) :
    MemLp (TauCeti.fourierAtom (-x)) 2 Λ := by
  rw [memLp_two_iff_integrable_sq_norm (TauCeti.continuous_fourierAtom (-x)).aestronglyMeasurable]
  simp_rw [TauCeti.norm_fourierAtom, one_pow]
  exact integrable_const (1 : ℝ)

/-- Complex `L²(Λ)` spectral feature vector `bochnerFeatureLp Λ x : Lp ℂ 2 Λ` representing
`q ↦ TauCeti.fourierAtom (-x) q`. -/
def bochnerFeatureLp {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (Λ : Measure V) [IsFiniteMeasure Λ] (x : V) :
    Lp ℂ 2 Λ :=
  (memLp_bochnerAtom Λ x).toLp (TauCeti.fourierAtom (-x))

/-- The `Lp ℂ 2 Λ` inner product of `bochnerFeatureLp Λ x` and `bochnerFeatureLp Λ y` equals the
Fourier-convention integral `∫ q, TauCeti.fourierAtom (x - y) q ∂Λ`. -/
theorem inner_bochnerFeatureLp_eq_integral {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (Λ : Measure V) [IsFiniteMeasure Λ] (x y : V) :
    ⟪bochnerFeatureLp Λ x, bochnerFeatureLp Λ y⟫_ℂ =
      ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ := by
  rw [L2.inner_def]
  have hx := (memLp_bochnerAtom Λ x).coeFn_toLp
  have hy := (memLp_bochnerAtom Λ y).coeFn_toLp
  refine integral_congr_ae (hx.mp (hy.mono fun q hqy hqx ↦ ?_))
  dsimp only [bochnerFeatureLp]
  rw [hqx, hqy, RCLike.inner_apply, TauCeti.fourierAtom_apply, TauCeti.fourierAtom_apply,
    TauCeti.fourierAtom_apply, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [neg_mul, inner_neg_right, Complex.ofReal_neg, mul_neg, neg_neg, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, inner_sub_right, Complex.ofReal_sub]
  ring

section FiniteDimBochnerIsometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For a continuous positive-definite function `ψ : V → ℂ`, the `L²(bochnerMeasure ψ)` inner
product of `bochnerFeatureLp` recovers the shift-invariant kernel `ψ (x - y)`. -/
theorem inner_bochnerFeatureLp_bochnerMeasure {ψ : V → ℂ} (hcont : Continuous ψ)
    (hpd : TauCeti.IsPositiveDefiniteSub ψ) (x y : V) :
    ⟪bochnerFeatureLp (TauCeti.bochnerMeasure ψ) x,
      bochnerFeatureLp (TauCeti.bochnerMeasure ψ) y⟫_ℂ = ψ (x - y) := by
  rw [inner_bochnerFeatureLp_eq_integral, TauCeti.integral_fourierAtom_bochnerMeasure hcont hpd]

/-- **Canonical complex Bochner `L²` linear isometry out of a shift-invariant scalar RKHS.** -/
def bochnerRKHSIsometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H V ℂ] {ψ : V → ℂ} (hcont : Continuous ψ)
    (hpd : TauCeti.IsPositiveDefiniteSub ψ)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) :
    H →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.bochnerMeasure ψ) :=
  PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry hker (bochnerFeatureLp (TauCeti.bochnerMeasure ψ))
    (inner_bochnerFeatureLp_bochnerMeasure hcont hpd)

/-- `bochnerRKHSIsometry` maps each kernel section `RKHS.kerFun H x 1` to the spectral feature
vector `bochnerFeatureLp (TauCeti.bochnerMeasure ψ) x`. -/
@[simp, grind =]
theorem bochnerRKHSIsometry_kerFun_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H V ℂ] {ψ : V → ℂ}
    (hcont : Continuous ψ) (hpd : TauCeti.IsPositiveDefiniteSub ψ)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) (x : V) :
    bochnerRKHSIsometry hcont hpd hker (RKHS.kerFun H x 1) =
      bochnerFeatureLp (TauCeti.bochnerMeasure ψ) x :=
  PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry_kerFun_one hker _ _ x

/-- **Unique Bochner `L²` feature-map realization theorem**: for any continuous positive-definite
`ψ : V → ℂ` and complete complex scalar RKHS `H` with kernel `ψ (x - y)`, there exists a unique
`ℂ`-linear isometry `T : H →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.bochnerMeasure ψ)` mapping `RKHS.kerFun H x 1`
to `bochnerFeatureLp (TauCeti.bochnerMeasure ψ) x` for all `x : V`. -/
theorem bochnerFeature_induces_rkhsIsometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H V ℂ] {ψ : V → ℂ}
    (hcont : Continuous ψ) (hpd : TauCeti.IsPositiveDefiniteSub ψ)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) :
    ∃! T : H →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.bochnerMeasure ψ),
      ∀ x : V, T (RKHS.kerFun H x 1) = bochnerFeatureLp (TauCeti.bochnerMeasure ψ) x := by
  refine ⟨bochnerRKHSIsometry hcont hpd hker, bochnerRKHSIsometry_kerFun_one hcont hpd hker, ?_⟩
  intro T hT
  exact PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry_unique hker _ _ T hT

omit [FiniteDimensional ℝ V] in
private lemma memLp_cos_two_pi_inner (Λ : Measure V) [IsFiniteMeasure Λ] (x : V) :
    MemLp (fun q : V ↦ Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ)) 2 Λ := by
  have hcont : Continuous (fun q : V ↦ Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_norm.comp hcont).pow 2).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_le_one _

omit [FiniteDimensional ℝ V] in
private lemma memLp_sin_two_pi_inner (Λ : Measure V) [IsFiniteMeasure Λ] (x : V) :
    MemLp (fun q : V ↦ Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ)) 2 Λ := by
  have hcont : Continuous (fun q : V ↦ Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ)) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_norm.comp hcont).pow 2).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_le_one _

/-- Real trigonometric Bochner spectral feature map
`x ↦ (q ↦ cos(2π ⟪x, q⟫_ℝ), q ↦ sin(2π ⟪x, q⟫_ℝ))` in the real Hilbert direct sum
`WithLp 2 (Lp ℝ 2 Λ × Lp ℝ 2 Λ)`. -/
def bochnerTrigFeatureLp (Λ : Measure V) [IsFiniteMeasure Λ] (x : V) :
    WithLp 2 (Lp ℝ 2 Λ × Lp ℝ 2 Λ) :=
  WithLp.toLp 2 ((memLp_cos_two_pi_inner Λ x).toLp _, (memLp_sin_two_pi_inner Λ x).toLp _)

/-- For a continuous real shift-invariant covariance kernel `ψ (x - y)`, the real Hilbert inner
product of `bochnerTrigFeatureLp` against `Λ = TauCeti.bochnerMeasure (fun z ↦ (ψ z : ℂ))`
recovers `ψ (x - y)`. -/
theorem inner_bochnerTrigFeatureLp_bochnerMeasure {ψ : V → ℝ} (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y))) (x y : V) :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    ⟪bochnerTrigFeatureLp Λ x, bochnerTrigFeatureLp Λ y⟫_ℝ = ψ (x - y) := by
  intro Λ
  have hcontC : Continuous fun z : V ↦ (ψ z : ℂ) := Complex.continuous_ofReal.comp hcont
  have hpd : TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
    (isCovarianceKernel_shiftInvariant_iff_posDefSub ψ).mp hcov
  rw [bochnerTrigFeatureLp, bochnerTrigFeatureLp, WithLp.prod_inner_apply]
  dsimp only
  rw [L2.inner_def, L2.inner_def]
  have hcos_x := (memLp_cos_two_pi_inner Λ x).coeFn_toLp
  have hcos_y := (memLp_cos_two_pi_inner Λ y).coeFn_toLp
  have hsin_x := (memLp_sin_two_pi_inner Λ x).coeFn_toLp
  have hsin_y := (memLp_sin_two_pi_inner Λ y).coeFn_toLp
  have hint_cos : Integrable
      (fun q : V ↦ Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.cos (2 * Real.pi * ⟪y, q⟫_ℝ)) Λ := by
    have hc : Continuous (fun q : V ↦
        Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.cos (2 * Real.pi * ⟪y, q⟫_ℝ)) :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one
  have hint_sin : Integrable
      (fun q : V ↦ Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.sin (2 * Real.pi * ⟪y, q⟫_ℝ)) Λ := by
    have hc : Continuous (fun q : V ↦
        Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.sin (2 * Real.pi * ⟪y, q⟫_ℝ)) :=
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id)))
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one
  have h1 : (∫ q, ⟪((memLp_cos_two_pi_inner Λ x).toLp _) q,
      ((memLp_cos_two_pi_inner Λ y).toLp _) q⟫_ℝ ∂Λ) =
      ∫ q, Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.cos (2 * Real.pi * ⟪y, q⟫_ℝ) ∂Λ := by
    refine integral_congr_ae (hcos_x.mp (hcos_y.mono fun q hyq hxq ↦ ?_))
    dsimp only at hxq hyq ⊢
    rw [hxq, hyq, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : (∫ q, ⟪((memLp_sin_two_pi_inner Λ x).toLp _) q,
      ((memLp_sin_two_pi_inner Λ y).toLp _) q⟫_ℝ ∂Λ) =
      ∫ q, Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.sin (2 * Real.pi * ⟪y, q⟫_ℝ) ∂Λ := by
    refine integral_congr_ae (hsin_x.mp (hsin_y.mono fun q hyq hxq ↦ ?_))
    dsimp only at hxq hyq ⊢
    rw [hxq, hyq, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, h2, ← integral_add hint_cos hint_sin]
  have htrig : (fun q : V ↦ Real.cos (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.cos (2 * Real.pi * ⟪y, q⟫_ℝ) +
      Real.sin (2 * Real.pi * ⟪x, q⟫_ℝ) * Real.sin (2 * Real.pi * ⟪y, q⟫_ℝ)) =
      fun q : V ↦ (TauCeti.fourierAtom (x - y) q).re := by
    ext q
    rw [← Real.cos_sub]
    have harg : 2 * Real.pi * ⟪x, q⟫_ℝ - 2 * Real.pi * ⟪y, q⟫_ℝ =
        2 * Real.pi * ⟪x - y, q⟫_ℝ := by
      rw [inner_sub_left]
      ring
    rw [harg, TauCeti.fourierAtom_apply, real_inner_comm (x - y) q]
    have hexp : (-2 * (Real.pi : ℂ) * Complex.I * (⟪x - y, q⟫_ℝ : ℂ)) =
        ((-2 * Real.pi * ⟪x - y, q⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      Complex.sin_ofReal_im, Complex.cos_ofReal_re]
    rw [show -2 * Real.pi * ⟪x - y, q⟫_ℝ = -(2 * Real.pi * ⟪x - y, q⟫_ℝ) by ring, Real.cos_neg]
    ring
  rw [htrig]
  have hre_int := (Complex.reCLM.integral_comp_comm
    (TauCeti.integrable_fourierAtom Λ (x - y))).symm
  simp only [Complex.reCLM_apply] at hre_int
  rw [← hre_int, TauCeti.integral_fourierAtom_bochnerMeasure hcontC hpd (x - y),
    Complex.ofReal_re]

/-- **Canonical real Bochner `L² ⊕₂ L²` linear isometry out of a real shift-invariant RKHS.** -/
def bochnerRealRKHSIsometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ} (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) :
    H →ₗᵢ[ℝ] WithLp 2 (Lp ℝ 2 (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) ×
      Lp ℝ 2 (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ))) :=
  PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry hker
    (bochnerTrigFeatureLp (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)))
    (inner_bochnerTrigFeatureLp_bochnerMeasure hcont hcov)

/-- `bochnerRealRKHSIsometry` maps each kernel section `RKHS.kerFun H x 1` to
`bochnerTrigFeatureLp Λ x`. -/
@[simp, grind =]
theorem bochnerRealRKHSIsometry_kerFun_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ}
    (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) (x : V) :
    bochnerRealRKHSIsometry hcont hcov hker (RKHS.kerFun H x 1) =
      bochnerTrigFeatureLp (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) x :=
  PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry_kerFun_one hker _ _ x

end FiniteDimBochnerIsometry

end BochnerFeatureIsometries

/-! ### 3. Spectral integral formulas for kernel MMD and full-support metricity -/

section SpectralMMD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For any continuous function `ψ : V → ℝ` on a finite-dimensional real inner-product space and
any complete real scalar RKHS `H` with `RKHS.kernel H x y 1 = ψ (x - y)`, the canonical feature
map `x ↦ RKHS.kerFun H x 1` is continuous and hence strongly Borel measurable. -/
theorem stronglyMeasurable_kerFun_of_continuous_shift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ}
    (hcont : Continuous ψ) (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) :
    StronglyMeasurable (fun x : V ↦ RKHS.kerFun H x 1) := by
  have hker_eq : (fun p : V × V ↦ RKHS.kernel H p.1 p.2) =
      fun p : V × V ↦ (ψ (p.1 - p.2)) • ContinuousLinearMap.id ℝ ℝ := by
    ext ⟨x, y⟩
    simp [hker x y]
  have hcont_ker : Continuous (fun p : V × V ↦ RKHS.kernel H p.1 p.2) := by
    rw [hker_eq]
    exact (hcont.comp (continuous_fst.sub continuous_snd)).smul continuous_const
  have hcont_kerFun : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hcont_ker
  exact (hcont_kerFun.clm_apply continuous_const).stronglyMeasurable

omit [FiniteDimensional ℝ V] in
/-- On a finite-dimensional real inner-product space `V`, the Fourier–Stieltjes transform
`SignedMeasure.signedFourierTransform` of a difference `P.toSignedMeasure - Q.toSignedMeasure` of
two finite Borel measures equals `charFun P ((-2π) • q) - charFun Q ((-2π) • q)`. -/
theorem signedFourierTransform_sub_toSignedMeasure (P Q : Measure V)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (q : V) :
    MeasureTheory.SignedMeasure.signedFourierTransform (P.toSignedMeasure - Q.toSignedMeasure) q =
      MeasureTheory.charFun P ((-2 * Real.pi) • q) -
        MeasureTheory.charFun Q ((-2 * Real.pi) • q) := by
  set s := P.toSignedMeasure - Q.toSignedMeasure
  set j := s.toJordanDecomposition
  have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      P.toSignedMeasure - Q.toSignedMeasure := s.toSignedMeasure_toJordanDecomposition
  have hsm_add : (j.posPart + Q).toSignedMeasure = (j.negPart + P).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm j.negPart.toSignedMeasure]
    exact sub_eq_sub_iff_add_eq_add.mp hs_eq
  have hmeas_add : j.posPart + Q = j.negPart + P := by
    ext E hE
    have hE' : (j.posPart + Q).toSignedMeasure E = (j.negPart + P).toSignedMeasure E := by
      rw [hsm_add]
    simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ E) (measure_ne_top _ E)).mp hE'
  have hint (μ : Measure V) [IsFiniteMeasure μ] : Integrable (TauCeti.fourierAtom q) μ :=
    TauCeti.integrable_fourierAtom μ q
  have hsum : (∫ x, TauCeti.fourierAtom q x ∂(j.posPart + Q)) =
      (∫ x, TauCeti.fourierAtom q x ∂(j.negPart + P)) := by
    rw [hmeas_add]
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at hsum
  rw [MeasureTheory.SignedMeasure.signedFourierTransform_def]
  dsimp only
  rw [← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul (μ := P) q,
    ← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul (μ := Q) q]
  linear_combination hsum

/-- **Bochner spectral `L²` integral identity for squared kernel MMD** (`signedFourierTransform`
form): for any continuous shift-invariant covariance kernel `k(x, y) = ψ(x - y)` on `V`, any
complete real scalar RKHS `H` with kernel `k`, and any finite Borel measures `P, Q` on `V`,
`RKHS.mmd H P Q ^ 2` equals the `L²(Λ)` norm squared of
`signedFourierTransform (P.toSignedMeasure - Q.toSignedMeasure)`. -/
theorem mmdSq_bochner_spectral_integral_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ}
    (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y))
    (P Q : Measure V) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    RKHS.mmd H P Q ^ 2 =
      ∫ q, ‖MeasureTheory.SignedMeasure.signedFourierTransform
        (P.toSignedMeasure - Q.toSignedMeasure) q‖ ^ 2 ∂Λ := by
  intro Λ
  obtain ⟨_, hjoint, _, hbdd₀⟩ :=
    uniformContinuous_and_bdd_of_continuousAt_zero hcov hcont.continuousAt
  have hpsd : Matrix.PosSemidef (fun x y : V ↦ ψ (x - y)) :=
    (PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef _).mp hcov
  have hsm := stronglyMeasurable_kerFun_of_continuous_shift hcont hker
  have hbdd : ∀ x y : V, |ψ (x - y)| ≤ ψ 0 := fun x y ↦ hbdd₀ (x - y)
  rw [PaperLib.RKHS.RKHSInterop.mmd_sq_eq_signedMeasure_kernelQuadForm hker hjoint.measurable
    hsm hbdd P Q]
  exact MeasureTheory.SignedMeasure.kernelQuadForm_translationInvariant_eq hcont hpsd
    (P.toSignedMeasure - Q.toSignedMeasure)

/-- **Characteristic-function spectral integral identity for squared kernel MMD**:
`RKHS.mmd H P Q ^ 2 = ∫ q, ‖charFun P ((-2π) • q) - charFun Q ((-2π) • q)‖ ^ 2 ∂Λ`. -/
theorem mmdSq_bochner_charFun_integral_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ}
    (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y))
    (P Q : Measure V) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    RKHS.mmd H P Q ^ 2 =
      ∫ q, ‖MeasureTheory.charFun P ((-2 * Real.pi) • q) -
        MeasureTheory.charFun Q ((-2 * Real.pi) • q)‖ ^ 2 ∂Λ := by
  intro Λ
  rw [mmdSq_bochner_spectral_integral_eq hcont hcov hker P Q]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  rw [signedFourierTransform_sub_toSignedMeasure P Q q]

/-- **Full-support characterization of MMD metricity** on `ProbabilityMeasure V` for continuous
shift-invariant covariance kernels on a nontrivial finite-dimensional real inner-product space `V`.
-/
theorem mmd_metric_shiftInvariant_iff_bochnerSupport_eq_univ [Nontrivial V] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {ψ : V → ℝ}
    (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) :
    (∀ P Q : ProbabilityMeasure V, RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q) ↔
      Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ := by
  obtain ⟨_, hjoint, _, hbdd₀⟩ :=
    uniformContinuous_and_bdd_of_continuousAt_zero hcov hcont.continuousAt
  have hpsd : Matrix.PosSemidef (fun x y : V ↦ ψ (x - y)) :=
    (PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef _).mp hcov
  have hsm := stronglyMeasurable_kerFun_of_continuous_shift hcont hker
  have hbdd : ∀ x y : V, |ψ (x - y)| ≤ ψ 0 := fun x y ↦ hbdd₀ (x - y)
  rw [PaperLib.RKHS.RKHSInterop.mmd_metric_iff_characteristicKernel hker hjoint.measurable hsm hbdd,
    MeasureTheory.SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
      hcont hpsd]

/-- Whenever the Bochner spectral measure `Λ = TauCeti.bochnerMeasure (fun z ↦ (ψ z : ℂ))` of a
continuous real shift-invariant covariance kernel is open-positive (`[Λ.IsOpenPosMeasure]`), the
kernel `(x, y) ↦ ψ (x - y)` has full spectral support `Measure.support Λ = Set.univ`, is strictly
positive definite on finite distinct configurations (`Matrix.IsStrictlyPosDef`), and is
characteristic (`MeasureTheory.SignedMeasure.IsCharacteristicKernel`). -/
theorem isCharacteristic_and_strictlyPosDef_of_openPos_bochnerMeasure {ψ : V → ℝ}
    (hcont : Continuous ψ)
    (hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)))
    [(TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).IsOpenPosMeasure] :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    Measure.support Λ = Set.univ ∧
      Matrix.IsStrictlyPosDef (fun x y : V ↦ ψ (x - y)) ∧
      MeasureTheory.SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ ψ (x - y)) := by
  intro Λ
  have hcontC : Continuous fun z : V ↦ (ψ z : ℂ) := Complex.continuous_ofReal.comp hcont
  have hpd : TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
    (isCovarianceKernel_shiftInvariant_iff_posDefSub ψ).mp hcov
  have hpsd : Matrix.PosSemidef (fun x y : V ↦ ψ (x - y)) :=
    (PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef _).mp hcov
  have hsupp : Measure.support Λ = Set.univ := by
    ext q
    simp only [Measure.support_eq_forall_isOpen, Set.mem_univ, iff_true]
    intro u hqu hu
    exact pos_iff_ne_zero.mpr (hu.measure_ne_zero Λ ⟨q, hqu⟩)
  have hstrict : Matrix.IsStrictlyPosDef (fun x y : V ↦ ψ (x - y)) := by
    rw [isStrictlyPosDef_shiftInvariant_ofReal_iff]
    have hrep : (fun v : V ↦ ∫ q, TauCeti.fourierAtom v q ∂Λ) = fun z : V ↦ (ψ z : ℂ) :=
      funext (TauCeti.integral_fourierAtom_bochnerMeasure hcontC hpd)
    rw [← hrep]
    exact TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom Λ
  have hchar : MeasureTheory.SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ ψ (x - y)) := by
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · rw [MeasureTheory.SignedMeasure.isCharacteristicKernel_def]
      intro s hs_zero hs_ne
      exfalso
      apply hs_ne
      ext E _
      have h0 : s Set.univ = 0 := (MeasureTheory.SignedMeasure.isZeroMass_iff s).mp hs_zero
      rcases Set.eq_empty_or_nonempty E with rfl | ⟨x, hx⟩
      · simp
      · have hE_univ : E = Set.univ := by
          ext y
          simpa [Subsingleton.elim y x] using hx
        rw [hE_univ]
        simpa using h0
    · exact
        (MeasureTheory.SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
          hcont hpsd).mpr hsupp
  exact ⟨hsupp, hstrict, hchar⟩

end SpectralMMD

/-! ### 4. Concrete Gaussian RBF, Pólya, tent, symmetric `α`-stable, and cosine witnesses -/

section ConcreteShiftInvariantKernels

/-- For every `c > 0` on a finite-dimensional real inner-product space `V`, the Bochner spectral
measure of the Gaussian profile `z ↦ (Real.exp (-c * ‖z‖ ^ 2) : ℂ)` is open-positive
(`IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_bochnerMeasure_rbfKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {c : ℝ} (hc : 0 < c) :
    (TauCeti.bochnerMeasure fun z : V ↦ (Real.exp (-c * ‖z‖ ^ 2) : ℂ)).IsOpenPosMeasure := by
  let d : ℝ := (Module.finrank ℝ V : ℝ) / 2
  let b : ℝ := Real.pi ^ 2 / c
  have hb : 0 < b := by positivity
  let κ : ℝ := (b / Real.pi) ^ d
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by positivity) d
  let ρ : V → ℝ := fun q ↦ κ * Real.exp (-b * ‖q‖ ^ 2)
  have hρ_pos : ∀ q : V, 0 < ρ q := fun q ↦ mul_pos hκ (Real.exp_pos _)
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_norm.pow 2))))
  have hρ_int : Integrable ρ volume := by
    have hcexp := TauCeti.integrable_cexp_neg_mul_sq_norm (V := V) hb
    have hre : Integrable (fun q : V ↦ Real.exp (-b * ‖q‖ ^ 2)) volume := by
      have heq : (fun q : V ↦ Real.exp (-b * ‖q‖ ^ 2)) =
          fun q : V ↦ (Complex.exp (-(b * ‖q‖ ^ 2 : ℝ))).re := by
        ext q
        rw [← Complex.ofReal_neg, Complex.exp_ofReal_re, neg_mul]
      rw [heq]
      exact Complex.reCLM.integrable_comp hcexp
    exact hre.const_mul κ
  let μ : Measure V := volume.withDensity fun q ↦ ENNReal.ofReal (ρ q)
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hρ_int.2
  have hμ_eq : μ = TauCeti.bochnerMeasure fun z : V ↦ (Real.exp (-c * ‖z‖ ^ 2) : ℂ) := by
    refine TauCeti.eq_bochnerMeasure μ fun v ↦ ?_
    rw [integral_withDensity_eq_integral_toReal_smul hρ_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : (∫ q : V, (ENNReal.ofReal (ρ q)).toReal • TauCeti.fourierAtom v q) =
        (κ : ℂ) * ∫ q : V, TauCeti.fourierAtom v q *
          Complex.exp (-(b : ℂ) * (‖q‖ : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_pos q).le, Complex.real_smul]
      dsimp only [ρ]
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp_eq : ((-b * ‖q‖ ^ 2 : ℝ) : ℂ) = -(b : ℂ) * (‖q‖ : ℂ) ^ 2 := by
        push_cast; ring
      rw [hexp_eq]
      ring
    rw [h1, ← TauCeti.fourier_eq_integral_fourierAtom_mul,
      fourier_gaussian_innerProductSpace (show 0 < (b : ℂ).re by simpa using hb) v]
    have hpow_eq : ((Real.pi : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) =
        (((Real.pi / b) ^ d : ℝ) : ℂ) := by
      have hd_eq : (Module.finrank ℝ V / 2 : ℂ) = (d : ℂ) := by
        dsimp only [d]; push_cast; rfl
      rw [hd_eq, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    have hκ_cancel : (κ : ℂ) * (((Real.pi / b) ^ d : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hmul_one : κ * (Real.pi / b) ^ d = 1 := by
        dsimp only [κ]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hfrac : (b / Real.pi) * (Real.pi / b) = 1 := by
          field_simp [Real.pi_ne_zero, hb.ne']
        rw [hfrac, Real.one_rpow]
      rw [hmul_one, Complex.ofReal_one]
    have hexp_v : -(Real.pi : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2 / (b : ℂ) =
        ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [b]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast
      field_simp [hpi, hcC]
    rw [hpow_eq, ← mul_assoc, hκ_cancel, one_mul, hexp_v, Complex.ofReal_exp]
  rw [← hμ_eq]
  refine ⟨fun U hU hU_ne ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := hU_ne
  let δ : ℝ := ρ ξ₀ / 2
  have hδ : 0 < δ := half_pos (hρ_pos ξ₀)
  let W : Set V := U ∩ {ξ : V | δ < ρ ξ}
  have hW_open : IsOpen W := hU.inter (isOpen_lt continuous_const hρ_cont)
  have hW_ne : W.Nonempty := ⟨ξ₀, hξ₀, half_lt_self (hρ_pos ξ₀)⟩
  have hle : ENNReal.ofReal δ * volume W ≤ μ U := calc
    ENNReal.ofReal δ * volume W = ∫⁻ _ in W, ENNReal.ofReal δ ∂volume := by
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ ξ in W, ENNReal.ofReal (ρ ξ) ∂volume :=
      setLIntegral_mono' hW_open.measurableSet fun ξ hξ ↦ ENNReal.ofReal_le_ofReal hξ.2.le
    _ = μ W := (withDensity_apply _ hW_open.measurableSet).symm
    _ ≤ μ U := measure_mono Set.inter_subset_left
  exact pos_iff_ne_zero.mp <| lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (hW_open.measure_ne_zero volume hW_ne)) hle

/-- **Strict positive definiteness and characteristicness of `ProbabilityTheory.rbfKernel c`**
(`c > 0`) on any finite-dimensional real inner-product space `V`. -/
theorem isStrictlyPosDef_and_characteristic_rbfKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDef (ProbabilityTheory.rbfKernel (V := V) c) ∧
      MeasureTheory.SignedMeasure.IsCharacteristicKernel
        (ProbabilityTheory.rbfKernel (V := V) c) := by
  let ψ : V → ℝ := fun z ↦ Real.exp (-c * ‖z‖ ^ 2)
  have hψ_cont : Continuous ψ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hrbf_eq : ProbabilityTheory.rbfKernel (V := V) c = fun x y : V ↦ ψ (x - y) := by
    ext x y
    rw [ProbabilityTheory.rbfKernel_def]
  have hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : V ↦ ψ (x - y)) := by
    rw [← hrbf_eq]
    exact PaperLib.RKHS.RKHSInterop.isCovarianceKernel_rbfKernel hc.le
  have : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).IsOpenPosMeasure :=
    isOpenPosMeasure_bochnerMeasure_rbfKernel hc
  obtain ⟨_, hstrict, hchar⟩ :=
    isCharacteristic_and_strictlyPosDef_of_openPos_bochnerMeasure hψ_cont hcov
  rw [hrbf_eq]
  exact ⟨hstrict, hchar⟩

/-- **Pólya convexity criterion for shift-invariant Gaussian-process covariance kernels**: any even
nonnegative function `F : ℝ → ℝ` bounded above and convex on `[0, ∞)` and continuous at `0` defines
a continuous shift-invariant covariance kernel `(x, y) ↦ F (x - y)` on `ℝ`. -/
theorem isCovarianceKernel_shiftInvariant_of_polya {F : ℝ → ℝ} (hEven : Function.Even F)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hBdd : BddAbove (F '' Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) (hCont0 : ContinuousAt F 0) :
    Continuous F ∧ ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ F (x - y)) := by
  obtain ⟨hCont, hPD, _, _⟩ := TauCeti.polya_criterion hEven hNonneg hBdd hCvx hCont0
  exact ⟨hCont, (isCovarianceKernel_shiftInvariant_iff_posDefSub F).mpr hPD⟩

/-- **Triangular tent shift-invariant kernel `(x, y) ↦ TauCeti.tentKernel a (x - y)`**:
defines a Gaussian-process covariance kernel for all `a : ℝ`, and is strictly positive definite on
`ℝ` whenever `0 < a` via Wendland's `L¹` theorem. -/
theorem isCovarianceKernel_and_strictlyPosDef_tentKernel {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ TauCeti.tentKernel a (x - y)) ∧
      Matrix.IsStrictlyPosDef (fun x y : ℝ ↦ TauCeti.tentKernel a (x - y)) := by
  have hpd : TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (TauCeti.tentKernel a t : ℂ)) :=
    TauCeti.isPositiveDefiniteSub_tentKernel a
  have hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ TauCeti.tentKernel a (x - y)) :=
    (isCovarianceKernel_shiftInvariant_iff_posDefSub _).mpr hpd
  refine ⟨hcov, (isStrictlyPosDef_shiftInvariant_ofReal_iff (TauCeti.tentKernel a)).mpr ?_⟩
  have hcontC : Continuous (fun t : ℝ ↦ (TauCeti.tentKernel a t : ℂ)) :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_tentKernel a)
  have hintC : Integrable (fun t : ℝ ↦ (TauCeti.tentKernel a t : ℂ)) volume := by
    have hdom : Integrable (Set.indicator (Set.Icc (-a) a) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet
        (1 : ℝ) (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
    refine hdom.mono' hcontC.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (TauCeti.tentKernel_nonneg a t)]
    by_cases ht : |t| ≤ a
    · have hmem : t ∈ Set.Icc (-a) a := abs_le.mp ht
      rw [Set.indicator_of_mem hmem]
      exact TauCeti.tentKernel_le_one a t
    · push Not at ht
      have hnot : t ∉ Set.Icc (-a) a := fun hmem ↦ not_le_of_gt ht (abs_le.mpr hmem)
      rw [Set.indicator_of_notMem hnot, TauCeti.tentKernel_eq_zero_of_le_abs ht.le]
  have hne : ∃ v : ℝ, (TauCeti.tentKernel a v : ℂ) ≠ 0 :=
    ⟨0, by rw [TauCeti.tentKernel_zero_right ha]; exact one_ne_zero⟩
  exact hpd.isStrictlyPositiveDefiniteSub_of_integrable hcontC hintC hne

/-- **Symmetric `α`-stable shift-invariant covariance kernel** `(x, y) ↦ Real.exp (-c * |x - y|^α)`
for `0 ≤ α ≤ 1` and `0 ≤ c` on `ℝ`. -/
theorem isCovarianceKernel_exp_neg_mul_abs_rpow {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hc : 0 ≤ c) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ Real.exp (-c * |x - y| ^ α)) :=
  (isCovarianceKernel_shiftInvariant_iff_posDefSub _).mpr
    (TauCeti.isPositiveDefiniteSub_exp_neg_mul_abs_rpow hα0 hα1 hc)

/-- **Laplace / Ornstein–Uhlenbeck exponential kernel** `(x, y) ↦ Real.exp (-c * |x - y|)` (`c > 0`)
is both a Gaussian-process covariance kernel and strictly positive definite on `ℝ`. -/
theorem isStrictlyPosDef_laplaceKernel {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ Real.exp (-c * |x - y|)) ∧
      Matrix.IsStrictlyPosDef (fun x y : ℝ ↦ Real.exp (-c * |x - y|)) := by
  have hpd : TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-c * |t|) : ℂ)) := by
    simpa [Real.rpow_one] using
      TauCeti.isPositiveDefiniteSub_exp_neg_mul_abs_rpow zero_le_one le_rfl hc.le
  have hcov : ProbabilityTheory.IsCovarianceKernel (fun x y : ℝ ↦ Real.exp (-c * |x - y|)) :=
    (isCovarianceKernel_shiftInvariant_iff_posDefSub (fun t : ℝ ↦ Real.exp (-c * |t|))).mpr hpd
  refine ⟨hcov,
    (isStrictlyPosDef_shiftInvariant_ofReal_iff (fun t : ℝ ↦ Real.exp (-c * |t|))).mpr ?_⟩
  have hcontC : Continuous (fun t : ℝ ↦ (Real.exp (-c * |t|) : ℂ)) := by fun_prop
  have hint_half : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hint_real : Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) volume := by
    have hpos : Integrable (Set.indicator (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-c * t))) volume := by
      rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
      have hcongr : IntegrableOn (Set.indicator (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-c * t)))
          (Set.Ioi 0) volume :=
        hint_half.congr_fun
          (fun t ht ↦ by simp [Set.indicator_of_mem (Set.mem_Ici.mpr (le_of_lt ht))])
          measurableSet_Ioi
      rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici] at hcongr
    have hneg : Integrable (fun t : ℝ ↦
        Set.indicator (Set.Ici 0) (fun u : ℝ ↦ Real.exp (-c * u)) (-t)) volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ) |>.integrable_comp_of_integrable hpos
    refine (hpos.add hneg).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases ht : 0 ≤ t
    · have h1 : (0 : ℝ) ≤ -t → Real.exp (-c * -t) ≥ 0 := fun _ ↦ (Real.exp_pos _).le
      have hnn : 0 ≤ Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ Real.exp (-c * u)) (-t) :=
        Set.indicator_apply_nonneg h1
      rw [abs_of_nonneg ht, Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      linarith
    · push Not at ht
      have hnt : (0 : ℝ) ≤ -t := by linarith
      rw [abs_of_neg ht, Set.indicator_of_notMem (Set.notMem_Ici.mpr ht),
        Set.indicator_of_mem (Set.mem_Ici.mpr hnt), zero_add]
  have hintC : Integrable (fun t : ℝ ↦ (Real.exp (-c * |t|) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint_real
  exact hpd.isStrictlyPositiveDefiniteSub_of_integrable hcontC hintC ⟨0, by simp⟩

/-- **Sharpness of full spectral support on `ℝ`**: the continuous shift-invariant cosine kernel
`K(x, y) = cos(2π(x - y))` is a Gaussian-process covariance kernel on `ℝ`, yet fails
`IsCharacteristicKernel` and assigns zero MMD to the distinct Dirac laws `δ_0 ≠ δ_1`. -/
theorem cosShiftInvariantKernel_not_characteristic :
    let K : ℝ → ℝ → ℝ := fun x y ↦ Real.cos (2 * Real.pi * (x - y))
    ProbabilityTheory.IsCovarianceKernel K ∧
      ¬ MeasureTheory.SignedMeasure.IsCharacteristicKernel K ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H ℝ ℝ),
        (∀ x y : ℝ, RKHS.kernel H x y 1 = K x y) ∧
        RKHS.mmd H (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 0 ∧
        (Measure.dirac (0 : ℝ) : Measure ℝ) ≠ Measure.dirac (1 : ℝ) := by
  intro K
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)]
  have hΦ : ∀ x y : ℝ, ⟪Φ x, Φ y⟫_ℝ = K x y := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    have htrig : Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * x) +
        Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x) =
        Real.cos (2 * Real.pi * x - 2 * Real.pi * y) := by
      rw [Real.cos_sub]; ring
    rw [htrig]
    dsimp only [K]
    congr 1
    ring
  have hcov : ProbabilityTheory.IsCovarianceKernel K :=
    (PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef K).mpr
      (TauCeti.posSemidef_of_inner_eq hΦ)
  obtain ⟨H, hN, hIP, hC, hR, _, hker, _⟩ :=
    PaperLib.RKHS.RKHSInterop.gpKernel_to_aronszajnRKHS hcov
  have hcontψ : Continuous (fun z : ℝ ↦ Real.cos (2 * Real.pi * z)) := by fun_prop
  have hmmd_sq : RKHS.mmd H (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ^ 2 = 0 := by
    have hsm := stronglyMeasurable_kerFun_of_continuous_shift hcontψ hker
    have hmeas : Measurable (Function.uncurry K) :=
      (hcontψ.comp (continuous_fst.sub continuous_snd)).measurable
    have hbdd : ∀ x y : ℝ, |K x y| ≤ 1 := fun x y ↦ Real.abs_cos_le_one _
    rw [PaperLib.RKHS.RKHSInterop.mmd_sq_eq_signedMeasure_kernelQuadForm hker hmeas hsm hbdd,
      MeasureTheory.SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd]
    simp [K, Real.cos_two_pi]
  have hmmd0 : RKHS.mmd H (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 0 :=
    sq_eq_zero_iff.mp hmmd_sq
  have hdirac_ne : (Measure.dirac (0 : ℝ) : Measure ℝ) ≠ Measure.dirac (1 : ℝ) := by
    intro heq
    have hval := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) heq
    simp at hval
  have hnot_char : ¬ MeasureTheory.SignedMeasure.IsCharacteristicKernel K := by
    have hsm := stronglyMeasurable_kerFun_of_continuous_shift hcontψ hker
    have hmeas : Measurable (Function.uncurry K) :=
      (hcontψ.comp (continuous_fst.sub continuous_snd)).measurable
    have hbdd : ∀ x y : ℝ, |K x y| ≤ 1 := fun x y ↦ Real.abs_cos_le_one _
    rw [← PaperLib.RKHS.RKHSInterop.mmd_metric_iff_characteristicKernel hker hmeas hsm hbdd]
    intro hsep
    let P : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
    have hPQ : P = Q := (hsep P Q).mp hmmd0
    exact hdirac_ne (congrArg ProbabilityMeasure.toMeasure hPQ)
  exact ⟨hcov, hnot_char, H, hN, hIP, hC, hR, hker, hmmd0, hdirac_ne⟩

end ConcreteShiftInvariantKernels

end MeasureTheory.PosDefInterop
