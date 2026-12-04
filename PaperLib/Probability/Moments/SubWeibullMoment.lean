module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Moment-Based Sub-Weibull Norm and Parameter

This file develops the theory of the moment-based sub-Weibull parameter
$$\|X\|_{\varphi_\theta} := \sup_{k \ge 1}
  \left(\frac{\mathbb{E}[\|X\|^{\theta k}]}{k!}\right)^{1/(\theta k)}$$
for random variables $X : \Omega \to E$ taking values in a seminormed additive commutative group
$E$ over a measure space $(\Omega, \mu)$.

At $\theta = 2$ and $\theta = 1$, this quantity specializes to the moment-based sub-Gaussian
parameter `normSubGaussianParam` and sub-exponential parameter `normSubExponentialParam`,
respectively. We establish the extended-real and real definitions, basic homogeneity, symmetry,
monotonicity, and constant-function identities, $L^{\theta k}$ and Bochner moment bounds, the
triangle inequality for $\theta \ge 1$ via Minkowski's inequality in $L^{\theta k}$,
almost-everywhere vanishing characterization on normed groups, the variance bound
$\sqrt{\mathrm{Var}(X)} \le \|X\|_{\varphi_2}$, and the exact value for a Rademacher random
variable.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definitions and unfolding API -/

section Definitions

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Extended-real moment-based sub-Weibull parameter of order $\theta$:
$$\|X\|_{\varphi_\theta} := \sup_{k \ge 1}
  \left(\frac{\int \|X\|^{\theta k}\,d\mu}{k!}\right)^{1/(\theta k)}.$$ -/
def eMomentSubWeibullNorm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : 1 ≤ k),
    ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^ (1 / (θ * (k : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.eMomentSubWeibullNorm`. -/
lemma eMomentSubWeibullNorm_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    eMomentSubWeibullNorm θ X μ =
      ⨆ (k : ℕ) (_ : 1 ≤ k),
        ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^
          (1 / (θ * (k : ℝ))) := by
  rfl

/-- Real-valued moment-based sub-Weibull parameter of order $\theta$, obtained by applying
`ENNReal.toReal` to `eMomentSubWeibullNorm`. -/
def momentSubWeibullNorm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : ℝ :=
  (eMomentSubWeibullNorm θ X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.momentSubWeibullNorm`. -/
lemma momentSubWeibullNorm_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    momentSubWeibullNorm θ X μ = (eMomentSubWeibullNorm θ X μ).toReal := by
  rfl

/-- Membership predicate asserting that the moment-based sub-Weibull parameter of order $\theta$
is finite. -/
def MemMomentSubWeibull (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : Prop :=
  eMomentSubWeibullNorm θ X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemMomentSubWeibull`. -/
lemma memMomentSubWeibull_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    MemMomentSubWeibull θ X μ = (eMomentSubWeibullNorm θ X μ ≠ ⊤) := by
  rfl

/-- Characterization of `MemMomentSubWeibull` as finiteness of `eMomentSubWeibullNorm`. -/
@[simp, grind =]
theorem memMomentSubWeibull_iff (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    MemMomentSubWeibull θ X μ ↔ eMomentSubWeibullNorm θ X μ ≠ ⊤ := by
  rfl

/-- Characterization of `MemMomentSubWeibull` as `eMomentSubWeibullNorm < ⊤`. -/
theorem memMomentSubWeibull_iff_lt_top (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    MemMomentSubWeibull θ X μ ↔ eMomentSubWeibullNorm θ X μ < ⊤ :=
  lt_top_iff_ne_top.symm

/-- For a finite moment-based sub-Weibull variable, coercing `momentSubWeibullNorm` back to
$\mathbb{R}_{\ge 0}^\infty$ recovers `eMomentSubWeibullNorm`. -/
theorem ofReal_momentSubWeibullNorm {θ : ℝ} {X : Ω → E} {μ : Measure Ω}
    (hX : MemMomentSubWeibull θ X μ) :
    ENNReal.ofReal (momentSubWeibullNorm θ X μ) = eMomentSubWeibullNorm θ X μ := by
  rw [momentSubWeibullNorm_def, ENNReal.ofReal_toReal hX]

/-- Extended-real moment-based sub-Gaussian parameter ($\theta = 2$). -/
def eNormSubGaussianParam (X : Ω → E) (μ : Measure Ω) : ℝ≥0∞ :=
  eMomentSubWeibullNorm 2 X μ

/-- Definitional expansion of `ProbabilityTheory.eNormSubGaussianParam`. -/
lemma eNormSubGaussianParam_def (X : Ω → E) (μ : Measure Ω) :
    eNormSubGaussianParam X μ = eMomentSubWeibullNorm 2 X μ := by
  rfl

/-- Real-valued moment-based sub-Gaussian parameter ($\theta = 2$). -/
def normSubGaussianParam (X : Ω → E) (μ : Measure Ω) : ℝ :=
  momentSubWeibullNorm 2 X μ

/-- Definitional expansion of `ProbabilityTheory.normSubGaussianParam`. -/
lemma normSubGaussianParam_def (X : Ω → E) (μ : Measure Ω) :
    normSubGaussianParam X μ = momentSubWeibullNorm 2 X μ := by
  rfl

/-- Extended-real moment-based sub-exponential parameter ($\theta = 1$). -/
def eNormSubExponentialParam (X : Ω → E) (μ : Measure Ω) : ℝ≥0∞ :=
  eMomentSubWeibullNorm 1 X μ

/-- Definitional expansion of `ProbabilityTheory.eNormSubExponentialParam`. -/
lemma eNormSubExponentialParam_def (X : Ω → E) (μ : Measure Ω) :
    eNormSubExponentialParam X μ = eMomentSubWeibullNorm 1 X μ := by
  rfl

/-- Real-valued moment-based sub-exponential parameter ($\theta = 1$). -/
def normSubExponentialParam (X : Ω → E) (μ : Measure Ω) : ℝ :=
  momentSubWeibullNorm 1 X μ

/-- Definitional expansion of `ProbabilityTheory.normSubExponentialParam`. -/
lemma normSubExponentialParam_def (X : Ω → E) (μ : Measure Ω) :
    normSubExponentialParam X μ = momentSubWeibullNorm 1 X μ := by
  rfl

end Definitions

/-! ### Private helper lemmas -/

private lemma mul_natCast_pos {θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hk : 1 ≤ k) :
    0 < θ * (k : ℝ) :=
  mul_pos hθ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)))

private lemma one_le_mul_natCast {θ : ℝ} {k : ℕ} (hθ : 1 ≤ θ) (hk : 1 ≤ k) :
    1 ≤ θ * (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

private lemma enorm_rpow_term_eq_eLpNorm'_div {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hk : 1 ≤ k)
    (X : Ω → E) (μ : Measure Ω) :
    ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^ (1 / (θ * (k : ℝ))) =
      eLpNorm' X (θ * (k : ℝ)) μ / (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) := by
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
  rw [ENNReal.div_rpow_of_nonneg _ _ hinv_nonneg, eLpNorm'_eq_lintegral_eNorm]

/-! ### Basic structural properties -/

section BasicProperties

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The real moment-based sub-Weibull parameter is always nonnegative. -/
theorem momentSubWeibullNorm_nonneg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    0 ≤ momentSubWeibullNorm θ X μ :=
  ENNReal.toReal_nonneg

/-- Upper-bound characterization of `eMomentSubWeibullNorm` by individual $k$-th moment terms. -/
theorem eMomentSubWeibullNorm_le_iff {θ : ℝ} (X : Ω → E) (μ : Measure Ω) (C : ℝ≥0∞) :
    eMomentSubWeibullNorm θ X μ ≤ C ↔
      ∀ k : ℕ, 1 ≤ k →
        ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^
          (1 / (θ * (k : ℝ))) ≤ C := by
  rw [eMomentSubWeibullNorm_def]
  exact iSup₂_le_iff

/-- For $\theta > 0$, the zero function has zero extended sub-Weibull parameter. -/
theorem eMomentSubWeibullNorm_zero {θ : ℝ} (hθ : 0 < θ) (μ : Measure Ω) :
    eMomentSubWeibullNorm θ (0 : Ω → E) μ = 0 := by
  refine le_antisymm ?_ bot_le
  rw [eMomentSubWeibullNorm_le_iff]
  intro k hk
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hinv_pos : 0 < 1 / (θ * (k : ℝ)) := one_div_pos.mpr hp_pos
  have hint : ∫⁻ ω, (‖(0 : Ω → E) ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ = 0 := by
    simp [ENNReal.zero_rpow_of_pos hp_pos]
  rw [hint, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hinv_pos]

/-- For $\theta > 0$, the zero function has zero real sub-Weibull parameter. -/
theorem momentSubWeibullNorm_zero {θ : ℝ} (hθ : 0 < θ) (μ : Measure Ω) :
    momentSubWeibullNorm θ (0 : Ω → E) μ = 0 := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_zero hθ μ, ENNReal.toReal_zero]

/-- For $\theta > 0$, the zero function belongs to the sub-Weibull class. -/
theorem MemMomentSubWeibull.zero {θ : ℝ} (hθ : 0 < θ) (μ : Measure Ω) :
    MemMomentSubWeibull θ (0 : Ω → E) μ := by
  rw [memMomentSubWeibull_iff, eMomentSubWeibullNorm_zero hθ μ]
  exact ENNReal.zero_ne_top

/-- Negation invariance of `eMomentSubWeibullNorm`. -/
theorem eMomentSubWeibullNorm_neg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    eMomentSubWeibullNorm θ (-X) μ = eMomentSubWeibullNorm θ X μ := by
  simp only [eMomentSubWeibullNorm_def, Pi.neg_apply, eNorm_neg]

/-- Negation invariance of `momentSubWeibullNorm`. -/
theorem momentSubWeibullNorm_neg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    momentSubWeibullNorm θ (-X) μ = momentSubWeibullNorm θ X μ := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_neg, momentSubWeibullNorm_def]

/-- Membership in `MemMomentSubWeibull` is invariant under negation. -/
theorem MemMomentSubWeibull.neg {θ : ℝ} {X : Ω → E} {μ : Measure Ω}
    (hX : MemMomentSubWeibull θ X μ) : MemMomentSubWeibull θ (-X) μ := by
  rwa [memMomentSubWeibull_iff, eMomentSubWeibullNorm_neg]

/-- Passing to the scalar norm `fun ω ↦ ‖X ω‖` leaves `eMomentSubWeibullNorm` unchanged. -/
theorem eMomentSubWeibullNorm_norm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    eMomentSubWeibullNorm θ (fun ω ↦ ‖X ω‖) μ = eMomentSubWeibullNorm θ X μ := by
  simp only [eMomentSubWeibullNorm_def, eNorm_norm]

/-- Passing to the scalar norm `fun ω ↦ ‖X ω‖` leaves `momentSubWeibullNorm` unchanged. -/
theorem momentSubWeibullNorm_norm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    momentSubWeibullNorm θ (fun ω ↦ ‖X ω‖) μ = momentSubWeibullNorm θ X μ := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_norm, momentSubWeibullNorm_def]

/-- Almost-everywhere equality of norms preserves `eMomentSubWeibullNorm`. -/
theorem eMomentSubWeibullNorm_congr_norm_ae {θ : ℝ} {X : Ω → E} {Y : Ω → F} {μ : Measure Ω}
    (h : ∀ᵐ ω ∂μ, ‖X ω‖ = ‖Y ω‖) :
    eMomentSubWeibullNorm θ X μ = eMomentSubWeibullNorm θ Y μ := by
  simp only [eMomentSubWeibullNorm_def]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  congr 2
  refine lintegral_congr_ae (h.mono fun ω hω ↦ ?_)
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, hω]

/-- Almost-everywhere equality preserves `eMomentSubWeibullNorm`. -/
theorem eMomentSubWeibullNorm_congr_ae {θ : ℝ} {X Y : Ω → E} {μ : Measure Ω}
    (h : X =ᵐ[μ] Y) :
    eMomentSubWeibullNorm θ X μ = eMomentSubWeibullNorm θ Y μ :=
  eMomentSubWeibullNorm_congr_norm_ae (h.mono fun _ hω ↦ congrArg norm hω)

/-- Almost-everywhere equality preserves `momentSubWeibullNorm`. -/
theorem momentSubWeibullNorm_congr_ae {θ : ℝ} {X Y : Ω → E} {μ : Measure Ω}
    (h : X =ᵐ[μ] Y) :
    momentSubWeibullNorm θ X μ = momentSubWeibullNorm θ Y μ := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_congr_ae h, momentSubWeibullNorm_def]

/-- Almost-everywhere equality preserves `MemMomentSubWeibull`. -/
theorem MemMomentSubWeibull.congr_ae {θ : ℝ} {X Y : Ω → E} {μ : Measure Ω}
    (hX : MemMomentSubWeibull θ X μ) (h : X =ᵐ[μ] Y) :
    MemMomentSubWeibull θ Y μ := by
  rwa [memMomentSubWeibull_iff, ← eMomentSubWeibullNorm_congr_ae h]

/-- Monotonicity of `eMomentSubWeibullNorm` under almost-everywhere pointwise norm domination. -/
theorem eMomentSubWeibullNorm_mono_ae {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {Y : Ω → F}
    {μ : Measure Ω} (h : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖) :
    eMomentSubWeibullNorm θ X μ ≤ eMomentSubWeibullNorm θ Y μ := by
  rw [eMomentSubWeibullNorm_le_iff]
  intro k hk
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
  refine le_trans ?_ (le_iSup₂ (f := fun (k : ℕ) (_ : 1 ≤ k) ↦
    ((∫⁻ ω, (‖Y ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^ (1 / (θ * (k : ℝ)))) k hk)
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) hinv_nonneg
  refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
  refine ENNReal.rpow_le_rpow ?_ hp_pos.le
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hω

/-- Monotonicity of `MemMomentSubWeibull` under almost-everywhere pointwise norm domination. -/
theorem MemMomentSubWeibull.mono_ae {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {Y : Ω → F}
    {μ : Measure Ω} (hY : MemMomentSubWeibull θ Y μ) (h : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖) :
    MemMomentSubWeibull θ X μ :=
  ne_top_of_le_ne_top hY (eMomentSubWeibullNorm_mono_ae hθ h)

/-- Monotonicity of `momentSubWeibullNorm` under almost-everywhere pointwise norm domination
by a finite sub-Weibull variable. -/
theorem momentSubWeibullNorm_mono_ae {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {Y : Ω → F}
    {μ : Measure Ω} (hY : MemMomentSubWeibull θ Y μ) (h : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖) :
    momentSubWeibullNorm θ X μ ≤ momentSubWeibullNorm θ Y μ :=
  ENNReal.toReal_mono hY (eMomentSubWeibullNorm_mono_ae hθ h)

/-- Positive homogeneity of `eMomentSubWeibullNorm` under scalar multiplication. -/
theorem eMomentSubWeibullNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {θ : ℝ} (hθ : 0 < θ) (a : 𝕜) (X : Ω → E) (μ : Measure Ω) :
    eMomentSubWeibullNorm θ (a • X) μ = ‖a‖ₑ * eMomentSubWeibullNorm θ X μ := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, eMomentSubWeibullNorm_zero hθ μ, eNorm_zero, zero_mul]
  · simp only [eMomentSubWeibullNorm_def]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hk ↦ ?_
    have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
    have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
    have hpow_ne_top : (‖a‖ₑ) ^ (θ * (k : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top
    have hint : ∫⁻ ω, (‖(a • X) ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ =
        (‖a‖ₑ) ^ (θ * (k : ℝ)) * ∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ := by
      rw [← lintegral_const_mul' _ _ hpow_ne_top]
      refine lintegral_congr fun ω ↦ ?_
      rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [hint, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hinv_nonneg,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Positive homogeneity of `momentSubWeibullNorm` under scalar multiplication. -/
theorem momentSubWeibullNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {θ : ℝ} (hθ : 0 < θ) (a : 𝕜) (X : Ω → E) (μ : Measure Ω) :
    momentSubWeibullNorm θ (a • X) μ = ‖a‖ * momentSubWeibullNorm θ X μ := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_const_smul hθ a X μ, ENNReal.toReal_mul,
    toReal_eNorm, momentSubWeibullNorm_def]

/-- Scalar multiplication preserves `MemMomentSubWeibull`. -/
theorem MemMomentSubWeibull.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {θ : ℝ} (hθ : 0 < θ) (a : 𝕜) {X : Ω → E} {μ : Measure Ω}
    (hX : MemMomentSubWeibull θ X μ) :
    MemMomentSubWeibull θ (a • X) μ := by
  rw [memMomentSubWeibull_iff, eMomentSubWeibullNorm_const_smul hθ a X μ]
  exact ENNReal.mul_ne_top eNorm_ne_top hX

/-- On a probability space, a constant function `fun _ ↦ c` has extended sub-Weibull parameter
equal to `‖c‖ₑ` for every $\theta > 0$. -/
theorem eMomentSubWeibullNorm_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (c : E) :
    eMomentSubWeibullNorm θ (fun _ ↦ c) μ = ‖c‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [eMomentSubWeibullNorm_le_iff]
    intro k hk
    have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
    have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
    rw [lintegral_const, measure_univ, mul_one]
    have hfac : (1 : ℝ≥0∞) ≤ (k.factorial : ℝ≥0∞) := by
      exact_mod_cast Nat.factorial_pos k
    calc
      ((‖c‖ₑ) ^ (θ * (k : ℝ)) / (k.factorial : ℝ≥0∞)) ^ (1 / (θ * (k : ℝ)))
          ≤ ((‖c‖ₑ) ^ (θ * (k : ℝ)) / 1) ^ (1 / (θ * (k : ℝ))) :=
            ENNReal.rpow_le_rpow (ENNReal.div_le_div_left hfac _) hinv_nonneg
      _ = ((‖c‖ₑ) ^ (θ * (k : ℝ))) ^ (1 / (θ * (k : ℝ))) := by rw [div_one]
      _ = ‖c‖ₑ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  · have h1 := le_iSup₂ (f := fun (k : ℕ) (_ : 1 ≤ k) ↦
      ((∫⁻ _ : Ω, (‖c‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^
        (1 / (θ * (k : ℝ)))) 1 le_rfl
    rw [eMomentSubWeibullNorm_def]
    refine le_trans ?_ h1
    simp only [lintegral_const, measure_univ, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ.ne', ENNReal.rpow_one]

/-- On a probability space, a constant function `fun _ ↦ c` has real sub-Weibull parameter
equal to `‖c‖` for every $\theta > 0$. -/
theorem momentSubWeibullNorm_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (c : E) :
    momentSubWeibullNorm θ (fun _ ↦ c) μ = ‖c‖ := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_const hθ c, toReal_eNorm]

/-- On a probability space, every constant function belongs to `MemMomentSubWeibull` for
$\theta > 0$. -/
theorem MemMomentSubWeibull.const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (c : E) :
    MemMomentSubWeibull θ (fun _ ↦ c) μ := by
  rw [memMomentSubWeibull_iff, eMomentSubWeibullNorm_const hθ c]
  exact eNorm_ne_top

end BasicProperties

/-! ### Moment bounds and $L^{\theta k}$ membership -/

section MomentsAndLp

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Extended-real moment bound: for $\theta > 0$ and $k \ge 1$,
$\int \|X\|^{\theta k}\,d\mu \le k!\,\|X\|_{\varphi_\theta}^{\theta k}$. -/
theorem lintegral_enorm_rpow_le_of_eMomentSubWeibullNorm
    {θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hk : 1 ≤ k) (X : Ω → E) (μ : Measure Ω) :
    ∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ ≤
      (k.factorial : ℝ≥0∞) * (eMomentSubWeibullNorm θ X μ) ^ (θ * (k : ℝ)) := by
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hterm : ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^
      (1 / (θ * (k : ℝ))) ≤ eMomentSubWeibullNorm θ X μ :=
    (eMomentSubWeibullNorm_le_iff X μ _).mp le_rfl k hk
  have hrpow := ENNReal.rpow_le_rpow hterm hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
  have hfac_ne_zero : (k.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_ne_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm (k.factorial : ℝ≥0∞)]
  exact (ENNReal.div_le_iff_le_mul (Or.inl hfac_ne_zero) (Or.inl hfac_ne_top)).mp hrpow

/-- Extended $L^{\theta k}$ bound in terms of `eMomentSubWeibullNorm`: for $\theta > 0$, $k \ge 1$,
and an a.e. strongly measurable random variable $X$,
$\|X\|_{L^{\theta k}} \le (k!)^{1/(\theta k)} \|X\|_{\varphi_\theta}$. -/
theorem eLpNorm_mul_nat_le_of_eMomentSubWeibullNorm
    {θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hk : 1 ≤ k) {X : Ω → E} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) :
    eLpNorm X (ENNReal.ofReal (θ * (k : ℝ))) μ ≤
      (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) * eMomentSubWeibullNorm θ X μ := by
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
  have hp0 : ENNReal.ofReal (θ * (k : ℝ)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal (θ * (k : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hXm, ENNReal.toReal_ofReal hp_pos.le]
  have hterm : ((∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ) / (k.factorial : ℝ≥0∞)) ^
      (1 / (θ * (k : ℝ))) ≤ eMomentSubWeibullNorm θ X μ :=
    (eMomentSubWeibullNorm_le_iff X μ _).mp le_rfl k hk
  rw [enorm_rpow_term_eq_eLpNorm'_div hθ hk X μ] at hterm
  have hfac_pos : (0 : ℝ≥0∞) < (k.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.factorial_pos k
  have hfac_rpow_ne_zero : (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) ≠ 0 := by
    rw [ne_eq, ENNReal.rpow_eq_zero_iff]
    push Not
    exact ⟨fun h ↦ (hfac_pos.ne' h).elim, fun h ↦ (ENNReal.natCast_ne_top _ h).elim⟩
  have hfac_rpow_ne_top : (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hinv_nonneg (ENNReal.natCast_ne_top _)
  rw [mul_comm ((k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))))]
  exact (ENNReal.div_le_iff_le_mul (Or.inl hfac_rpow_ne_zero) (Or.inl hfac_rpow_ne_top)).mp hterm

/-- Every finite moment-based sub-Weibull random variable belongs to $L^{\theta k}(\mu)$ for all
integers $k \ge 1$. -/
theorem MemMomentSubWeibull.memLp_mul_nat
    {θ : ℝ} {X : Ω → E} {μ : Measure Ω}
    (hX : MemMomentSubWeibull θ X μ) (hXm : AEStronglyMeasurable X μ)
    (hθ : 0 < θ) {k : ℕ} (hk : 1 ≤ k) :
    MemLp X (ENNReal.ofReal (θ * (k : ℝ))) μ := by
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hinv_nonneg : 0 ≤ 1 / (θ * (k : ℝ)) := by positivity
  refine lt_of_le_of_lt (eLpNorm_mul_nat_le_of_eMomentSubWeibullNorm hθ hk hXm) ?_
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hinv_nonneg (ENNReal.natCast_ne_top _))
    ((memMomentSubWeibull_iff_lt_top θ X μ).mp hX)

/-- Real Bochner-integral moment bound: for $\theta > 0$, $k \ge 1$, and a measurable variable
with finite sub-Weibull parameter,
$\int \|X\|^{\theta k}\,d\mu \le k!\,\|X\|_{\varphi_\theta}^{\theta k}$. -/
theorem integral_norm_rpow_le_of_memMomentSubWeibull
    {θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hk : 1 ≤ k) {X : Ω → E} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hX : MemMomentSubWeibull θ X μ) :
    ∫ ω, ‖X ω‖ ^ (θ * (k : ℝ)) ∂μ ≤
      (k.factorial : ℝ) * (momentSubWeibullNorm θ X μ) ^ (θ * (k : ℝ)) := by
  have hp_pos : 0 < θ * (k : ℝ) := mul_natCast_pos hθ hk
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ ‖X ω‖ ^ (θ * (k : ℝ)) :=
    Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ (θ * (k : ℝ))) μ :=
    (hXm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  have hcongr : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ (θ * (k : ℝ))) ∂μ =
      ∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  rw [hcongr]
  have hrhs_ne_top :
      (k.factorial : ℝ≥0∞) * (eMomentSubWeibullNorm θ X μ) ^ (θ * (k : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hX)
  calc
    (∫⁻ ω, (‖X ω‖ₑ) ^ (θ * (k : ℝ)) ∂μ).toReal
        ≤ ((k.factorial : ℝ≥0∞) * (eMomentSubWeibullNorm θ X μ) ^ (θ * (k : ℝ))).toReal :=
          ENNReal.toReal_mono hrhs_ne_top
            (lintegral_enorm_rpow_le_of_eMomentSubWeibullNorm hθ hk X μ)
    _ = (k.factorial : ℝ) * (momentSubWeibullNorm θ X μ) ^ (θ * (k : ℝ)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
            momentSubWeibullNorm_def]

end MomentsAndLp

/-! ### Triangle inequality and vanishing characterization -/

section TriangleAndZero

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- Triangle inequality for `eMomentSubWeibullNorm` when $\theta \ge 1$, deduced from Minkowski's
inequality in $L^{\theta k}(\mu)$ for each $k \ge 1$. -/
theorem eMomentSubWeibullNorm_add_le [SeminormedAddCommGroup E]
    {θ : ℝ} (hθ : 1 ≤ θ) {X Y : Ω → E} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eMomentSubWeibullNorm θ (X + Y) μ ≤
      eMomentSubWeibullNorm θ X μ + eMomentSubWeibullNorm θ Y μ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rw [eMomentSubWeibullNorm_le_iff]
  intro k hk
  have hp_ge_one : 1 ≤ θ * (k : ℝ) := one_le_mul_natCast hθ hk
  rw [enorm_rpow_term_eq_eLpNorm'_div hθ_pos hk (X + Y) μ]
  calc
    eLpNorm' (X + Y) (θ * (k : ℝ)) μ / (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ)))
        ≤ (eLpNorm' X (θ * (k : ℝ)) μ + eLpNorm' Y (θ * (k : ℝ)) μ) /
            (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) :=
          ENNReal.div_le_div_right (eLpNorm'_add_le hX hY hp_ge_one) _
    _ = eLpNorm' X (θ * (k : ℝ)) μ / (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) +
        eLpNorm' Y (θ * (k : ℝ)) μ / (k.factorial : ℝ≥0∞) ^ (1 / (θ * (k : ℝ))) :=
          ENNReal.add_div
    _ ≤ eMomentSubWeibullNorm θ X μ + eMomentSubWeibullNorm θ Y μ := by
          rw [← enorm_rpow_term_eq_eLpNorm'_div hθ_pos hk X μ,
            ← enorm_rpow_term_eq_eLpNorm'_div hθ_pos hk Y μ]
          exact add_le_add
            ((eMomentSubWeibullNorm_le_iff X μ _).mp le_rfl k hk)
            ((eMomentSubWeibullNorm_le_iff Y μ _).mp le_rfl k hk)

/-- Closure of `MemMomentSubWeibull` under addition when $\theta \ge 1$. -/
theorem MemMomentSubWeibull.add [SeminormedAddCommGroup E]
    {θ : ℝ} (hθ : 1 ≤ θ) {X Y : Ω → E} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : MemMomentSubWeibull θ X μ) (hY : MemMomentSubWeibull θ Y μ) :
    MemMomentSubWeibull θ (X + Y) μ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hX, hY⟩)
    (eMomentSubWeibullNorm_add_le hθ hXm hYm)

/-- Triangle inequality for `momentSubWeibullNorm` when $\theta \ge 1$. -/
theorem momentSubWeibullNorm_add_le [SeminormedAddCommGroup E]
    {θ : ℝ} (hθ : 1 ≤ θ) {X Y : Ω → E} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : MemMomentSubWeibull θ X μ) (hY : MemMomentSubWeibull θ Y μ) :
    momentSubWeibullNorm θ (X + Y) μ ≤
      momentSubWeibullNorm θ X μ + momentSubWeibullNorm θ Y μ := by
  calc
    momentSubWeibullNorm θ (X + Y) μ
        ≤ (eMomentSubWeibullNorm θ X μ + eMomentSubWeibullNorm θ Y μ).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hY⟩)
            (eMomentSubWeibullNorm_add_le hθ hXm hYm)
    _ = momentSubWeibullNorm θ X μ + momentSubWeibullNorm θ Y μ :=
          ENNReal.toReal_add hX hY

/-- On a seminormed group, `eMomentSubWeibullNorm θ X μ = 0` holds if and only if
`‖X ω‖ₑ = 0` almost everywhere. -/
theorem eMomentSubWeibullNorm_eq_zero_iff_enorm [SeminormedAddCommGroup E]
    {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω} (hXm : AEStronglyMeasurable X μ) :
    eMomentSubWeibullNorm θ X μ = 0 ↔ ∀ᵐ ω ∂μ, ‖X ω‖ₑ = 0 := by
  constructor
  · intro h0
    have h1 := lintegral_enorm_rpow_le_of_eMomentSubWeibullNorm hθ le_rfl X μ
    rw [h0, Nat.cast_one, mul_one, Nat.factorial_one, Nat.cast_one, one_mul,
      ENNReal.zero_rpow_of_pos hθ, nonpos_iff_eq_zero] at h1
    have hmeas : AEMeasurable (fun ω ↦ (‖X ω‖ₑ) ^ θ) μ := hXm.eNorm.pow_const θ
    have hae := (lintegral_eq_zero_iff' hmeas).mp h1
    refine hae.mono fun ω hω ↦ ?_
    simpa [ENNReal.rpow_eq_zero_iff, hθ, not_lt_of_gt hθ] using hω
  · intro hae
    have hnorm : ∀ᵐ ω ∂μ, ‖X ω‖ = ‖(0 : Ω → E) ω‖ := hae.mono fun ω hω ↦ by
      simp [← toReal_eNorm, hω]
    rw [eMomentSubWeibullNorm_congr_norm_ae hnorm, eMomentSubWeibullNorm_zero hθ μ]

/-- On a normed group, `eMomentSubWeibullNorm θ X μ = 0` if and only if $X = 0$ almost
everywhere. -/
theorem eMomentSubWeibullNorm_eq_zero_iff [NormedAddCommGroup E]
    {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω} (hXm : AEStronglyMeasurable X μ) :
    eMomentSubWeibullNorm θ X μ = 0 ↔ X =ᵐ[μ] 0 := by
  rw [eMomentSubWeibullNorm_eq_zero_iff_enorm hθ hXm]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦ by
    simp [eNorm_eq_zero])

/-- On a normed group, a finite sub-Weibull variable has zero real parameter if and only if
$X = 0$ almost everywhere. -/
theorem momentSubWeibullNorm_eq_zero_iff [NormedAddCommGroup E]
    {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hX : MemMomentSubWeibull θ X μ) :
    momentSubWeibullNorm θ X μ = 0 ↔ X =ᵐ[μ] 0 := by
  rw [momentSubWeibullNorm_def, ENNReal.toReal_eq_zero_iff]
  have htop : eMomentSubWeibullNorm θ X μ ≠ ⊤ := (memMomentSubWeibull_iff θ X μ).mp hX
  simp [htop, eMomentSubWeibullNorm_eq_zero_iff hθ hXm]

end TriangleAndZero

/-! ### Variance bound and Rademacher example -/

section VarianceAndWitness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The standard deviation of a real-valued sub-Gaussian random variable is bounded above by its
moment-based sub-Gaussian parameter: $\sqrt{\mathrm{Var}(X)} \le \|X\|_{\varphi_2}$. -/
theorem sqrt_variance_le_normSubGaussianParam {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ) (hX : MemMomentSubWeibull 2 X μ) :
    Real.sqrt (variance X μ) ≤ normSubGaussianParam X μ := by
  have hvar : variance X μ ≤ ∫ ω, (X ω) ^ 2 ∂μ :=
    variance_le_expectation_sq hXm
  have hsq : ∫ ω, (X ω) ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ (2 * ((1 : ℕ) : ℝ)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Nat.cast_one, mul_one, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hmom := integral_norm_rpow_le_of_memMomentSubWeibull
    (θ := 2) (k := 1) two_pos le_rfl hXm hX
  have hrhs : (Nat.factorial 1 : ℝ) * (momentSubWeibullNorm 2 X μ) ^ (2 * ((1 : ℕ) : ℝ)) =
      (normSubGaussianParam X μ) ^ 2 := by
    rw [Nat.factorial_one, Nat.cast_one, one_mul, mul_one, Real.rpow_two,
      ← normSubGaussianParam_def]
  have hle : variance X μ ≤ (normSubGaussianParam X μ) ^ 2 := by
    calc
      variance X μ ≤ ∫ ω, (X ω) ^ 2 ∂μ := hvar
      _ = ∫ ω, ‖X ω‖ ^ (2 * ((1 : ℕ) : ℝ)) ∂μ := hsq
      _ ≤ (Nat.factorial 1 : ℝ) * (momentSubWeibullNorm 2 X μ) ^ (2 * ((1 : ℕ) : ℝ)) := hmom
      _ = (normSubGaussianParam X μ) ^ 2 := hrhs
  calc
    Real.sqrt (variance X μ) ≤ Real.sqrt ((normSubGaussianParam X μ) ^ 2) :=
      Real.sqrt_le_sqrt hle
    _ = normSubGaussianParam X μ :=
      Real.sqrt_sq (momentSubWeibullNorm_nonneg 2 X μ)

/-- Exact extended sub-Weibull parameter of a Rademacher random variable:
$\|\varepsilon\|_{\varphi_\theta} = 1$ for every $\theta > 0$. -/
theorem eMomentSubWeibullNorm_id_rademacherMeasure {θ : ℝ} (hθ : 0 < θ) :
    eMomentSubWeibullNorm θ (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure,
      ‖(id : ℝ → ℝ) x‖ = ‖(fun _ : ℝ ↦ (1 : ℝ)) x‖ := by
    have hpm := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
    refine hpm.mono fun x hx ↦ ?_
    rcases hx with rfl | rfl <;> simp
  rw [eMomentSubWeibullNorm_congr_norm_ae hae, eMomentSubWeibullNorm_const hθ (1 : ℝ), eNorm_one]

/-- Exact real sub-Weibull parameter of a Rademacher random variable:
$\|\varepsilon\|_{\varphi_\theta} = 1$ for every $\theta > 0$. -/
theorem momentSubWeibullNorm_id_rademacherMeasure {θ : ℝ} (hθ : 0 < θ) :
    momentSubWeibullNorm θ (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 := by
  rw [momentSubWeibullNorm_def, eMomentSubWeibullNorm_id_rademacherMeasure hθ, ENNReal.toReal_one]

/-- The identity random variable under `TauCeti.Probability.rademacherMeasure` satisfies
`MemMomentSubWeibull θ` with exact parameter $1$ for every $\theta > 0$. -/
theorem memMomentSubWeibull_id_rademacherMeasure {θ : ℝ} (hθ : 0 < θ) :
    MemMomentSubWeibull θ (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      momentSubWeibullNorm θ (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 :=
  ⟨by rw [memMomentSubWeibull_iff, eMomentSubWeibullNorm_id_rademacherMeasure hθ]
      exact ENNReal.one_ne_top,
    momentSubWeibullNorm_id_rademacherMeasure hθ⟩

end VarianceAndWitness

end ProbabilityTheory

end
