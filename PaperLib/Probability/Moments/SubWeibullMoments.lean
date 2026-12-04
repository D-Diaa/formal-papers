module

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Moments.SubExponential

import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Sub-Weibull Moment Growth, $L^p$ Closures, and Distributional Bridges

Reusable theory of real random variables with sub-Weibull $L^p$ moment growth of order
$\varphi > 0$:

1. **Core predicate (`HasSubWeibullMoments`)**: `0 < K`, `0 < φ`, explicit integrability
   `Integrable (fun ω ↦ |X ω| ^ p) μ` for all `p ≥ 1` (guarding against Mathlib's totalized
   zero Bochner integral for non-integrable functions), and the moment bound
   `(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ)` for all `p ≥ 1`, together with the
   two-constant characterization `hasSubWeibullMoments_exists_two_const_iff`.
2. **Projections and algebraic closures**: `Integrable`, `MemLp`, a.e.-congruence, parameter
   monotonicity, `|X|`, `-X`, nonzero scalar multiplication, Minkowski addition via
   `eLpNorm_add_le`, and Cauchy–Schwarz product closure at harmonic order
   `φ₁ * φ₂ / (φ₁ + φ₂)`.
3. **Textbook bridges**: bounded random variables on sub-probability spaces for arbitrary
   `φ > 0`, `HasSubWeibullTail.hasSubWeibullMoments`,
   `HasSubgaussianMGF.hasSubWeibullMoments`, and
   `TauCeti.Probability.HasSubexponentialMGF.hasSubWeibullMoments`.
4. **Canonical and separation witnesses**: `TauCeti.Probability.rademacherMeasure`, centered
   `gaussianReal`, `TauCeti.Probability.weibullMeasure`, and a finite-mean heavy-tailed
   distribution on `ℕ` whose second moment diverges.

## Main declarations

* `ProbabilityTheory.HasSubWeibullMoments`, `ProbabilityTheory.hasSubWeibullMoments_def`,
  `ProbabilityTheory.hasSubWeibullMoments_iff`,
  `ProbabilityTheory.hasSubWeibullMoments_exists_two_const_iff`.
* `ProbabilityTheory.HasSubWeibullMoments.pos_param`,
  `ProbabilityTheory.HasSubWeibullMoments.pos_order`,
  `ProbabilityTheory.HasSubWeibullMoments.integrable_abs_rpow`,
  `ProbabilityTheory.HasSubWeibullMoments.integral_abs_rpow_le`,
  `ProbabilityTheory.HasSubWeibullMoments.integrable_abs_pow`,
  `ProbabilityTheory.HasSubWeibullMoments.integral_abs_pow_le`,
  `ProbabilityTheory.HasSubWeibullMoments.integrable`,
  `ProbabilityTheory.HasSubWeibullMoments.memLp`,
  `ProbabilityTheory.HasSubWeibullMoments.memLp_of_lt_top`.
* `ProbabilityTheory.HasSubWeibullMoments.congr`,
  `ProbabilityTheory.HasSubWeibullMoments.mono`,
  `ProbabilityTheory.HasSubWeibullMoments.abs`,
  `ProbabilityTheory.HasSubWeibullMoments.neg`,
  `ProbabilityTheory.HasSubWeibullMoments.const_mul`,
  `ProbabilityTheory.HasSubWeibullMoments.add`,
  `ProbabilityTheory.HasSubWeibullMoments.add_min`,
  `ProbabilityTheory.HasSubWeibullMoments.sub`,
  `ProbabilityTheory.HasSubWeibullMoments.mul`.
* `ProbabilityTheory.HasSubWeibullMoments.of_ae_abs_le`,
  `ProbabilityTheory.HasSubWeibullTail.hasSubWeibullMoments`,
  `ProbabilityTheory.HasSubgaussianMGF.hasSubWeibullMoments`,
  `TauCeti.Probability.HasSubexponentialMGF.hasSubWeibullMoments`.
* `ProbabilityTheory.hasSubWeibullMoments_id_rademacherMeasure`,
  `ProbabilityTheory.exists_hasSubWeibullMoments_id_gaussianReal`,
  `ProbabilityTheory.exists_hasSubWeibullMoments_id_weibullMeasure`,
  `ProbabilityTheory.not_hasSubWeibullMoments_of_not_integrable_abs_rpow`,
  `ProbabilityTheory.exists_not_hasSubWeibullMoments_of_not_integrable`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Core definition and two-constant equivalence -/

section Definition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable `X` has sub-Weibull moments of scale `K > 0` and order `φ > 0`
under `μ` if `|X| ^ p` is integrable and `(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ)`
for every real `p ≥ 1`. Requiring `Integrable (fun ω ↦ |X ω| ^ p) μ` explicitly prevents
Mathlib's zero convention for non-integrable Bochner integrals from vacuous satisfaction. -/
def HasSubWeibullMoments (X : Ω → ℝ) (μ : Measure Ω) (K φ : ℝ) : Prop :=
  0 < K ∧ 0 < φ ∧
    (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
    (∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ))

/-- Definitional expansion of `ProbabilityTheory.HasSubWeibullMoments`. -/
theorem hasSubWeibullMoments_def (X : Ω → ℝ) (μ : Measure Ω) (K φ : ℝ) :
    HasSubWeibullMoments X μ K φ =
      (0 < K ∧ 0 < φ ∧
        (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
        (∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ))) :=
  propext Iff.rfl

/-- Characterization of `ProbabilityTheory.HasSubWeibullMoments`. -/
@[simp, grind =]
theorem hasSubWeibullMoments_iff (X : Ω → ℝ) (μ : Measure Ω) (K φ : ℝ) :
    HasSubWeibullMoments X μ K φ ↔
      0 < K ∧ 0 < φ ∧
        (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
        (∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ)) :=
  Iff.rfl

/-- Equivalence between single-parameter sub-Weibull moments at order `φ > 0` and the
two-constant form `Cφ * K₀ * p ^ (1 / φ)`. -/
theorem hasSubWeibullMoments_exists_two_const_iff (X : Ω → ℝ) (μ : Measure Ω)
    {φ : ℝ} (hφ : 0 < φ) :
    (∃ K : ℝ, HasSubWeibullMoments X μ K φ) ↔
      ∃ K₀ Cφ : ℝ, 0 < K₀ ∧ 0 < Cφ ∧
        (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
        (∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ Cφ * K₀ * p ^ (1 / φ)) := by
  constructor
  · rintro ⟨K, hK, _, hint, hbound⟩
    exact ⟨K, 1, hK, zero_lt_one, hint, fun p hp ↦ by
      simpa only [one_mul] using hbound p hp⟩
  · rintro ⟨K₀, Cφ, hK₀, hCφ, hint, hbound⟩
    exact ⟨Cφ * K₀, mul_pos hCφ hK₀, hφ, hint, hbound⟩

end Definition

/-! ### 2. Projections, Lp embeddings, and closure properties -/

section ProjectionsAndClosures

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
variable {K K' K₁ K₂ φ φ' φ₁ φ₂ : ℝ}

/-- Positive scale parameter extracted from `HasSubWeibullMoments`. -/
theorem HasSubWeibullMoments.pos_param (h : HasSubWeibullMoments X μ K φ) : 0 < K :=
  (hasSubWeibullMoments_iff X μ K φ).mp h |>.1

/-- Positive order parameter extracted from `HasSubWeibullMoments`. -/
theorem HasSubWeibullMoments.pos_order (h : HasSubWeibullMoments X μ K φ) : 0 < φ :=
  (hasSubWeibullMoments_iff X μ K φ).mp h |>.2.1

/-- Integrability of `|X| ^ p` for every real `p ≥ 1`. -/
theorem HasSubWeibullMoments.integrable_abs_rpow (h : HasSubWeibullMoments X μ K φ)
    {p : ℝ} (hp : 1 ≤ p) : Integrable (fun ω ↦ |X ω| ^ p) μ :=
  ((hasSubWeibullMoments_iff X μ K φ).mp h).2.2.1 p hp

/-- Real-power $L^p$ moment bound `(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ)` for `p ≥ 1`. -/
theorem HasSubWeibullMoments.integral_abs_rpow_le (h : HasSubWeibullMoments X μ K φ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * p ^ (1 / φ) :=
  ((hasSubWeibullMoments_iff X μ K φ).mp h).2.2.2 p hp

/-- Integrability of `|X| ^ m` for every positive natural exponent `m ≥ 1`. -/
theorem HasSubWeibullMoments.integrable_abs_pow (h : HasSubWeibullMoments X μ K φ)
    {m : ℕ} (hm : 1 ≤ m) : Integrable (fun ω ↦ |X ω| ^ m) μ := by
  simpa only [Real.rpow_natCast] using
    h.integrable_abs_rpow (Nat.one_le_cast.mpr hm)

/-- Natural-power moment bound `∫ ω, |X ω| ^ m ∂μ ≤ (K * m ^ (1 / φ)) ^ m` for `m ≥ 1`. -/
theorem HasSubWeibullMoments.integral_abs_pow_le (h : HasSubWeibullMoments X μ K φ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |X ω| ^ m ∂μ ≤ (K * (m : ℝ) ^ (1 / φ)) ^ m := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_real
  have hbound := h.integral_abs_rpow_le hm_real
  have hint_nn : 0 ≤ ∫ ω, |X ω| ^ (m : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hbound hm_pos.le
  rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  simpa only [Real.rpow_natCast] using hpow

/-- Every a.e.-measurable random variable with sub-Weibull moments is integrable. -/
theorem HasSubWeibullMoments.integrable (h : HasSubWeibullMoments X μ K φ)
    (hX : AEMeasurable X μ) : Integrable X μ :=
  (h.integrable_abs_rpow le_rfl).mono' hX.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])

/-- Every a.e.-measurable random variable with sub-Weibull moments belongs to `L^p(μ)` for all
real `p ≥ 1`. -/
theorem HasSubWeibullMoments.memLp (h : HasSubWeibullMoments X μ K φ)
    (hX : AEMeasurable X μ) {p : ℝ} (hp : 1 ≤ p) :
    MemLp X (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hfin : ∫⁻ ω, ‖|X ω| ^ p‖ₑ ∂μ < ⊤ := (h.integrable_abs_rpow hp).hasFiniteIntegral
  have heq : (fun ω ↦ ‖X ω‖ₑ ^ p) = fun ω ↦ ‖|X ω| ^ p‖ₑ := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  simpa only [heq] using hfin.ne

/-- On a finite measure space, an a.e.-measurable random variable with sub-Weibull moments
belongs to `L^p(μ)` for every `p ≠ ⊤`. -/
theorem HasSubWeibullMoments.memLp_of_lt_top [IsFiniteMeasure μ]
    (h : HasSubWeibullMoments X μ K φ) (hX : AEMeasurable X μ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) : MemLp X p μ := by
  have hle : p ≤ ENNReal.ofReal (max 1 p.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hp]
    exact ENNReal.ofReal_le_ofReal (le_max_right 1 p.toReal)
  exact (h.memLp hX (le_max_left 1 p.toReal)).mono_exponent hle

/-- Almost-everywhere congruence for `HasSubWeibullMoments`. -/
theorem HasSubWeibullMoments.congr (h : HasSubWeibullMoments X μ K φ)
    (hXY : X =ᵐ[μ] Y) : HasSubWeibullMoments Y μ K φ := by
  rw [hasSubWeibullMoments_iff]
  refine ⟨h.pos_param, h.pos_order, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact (h.integrable_abs_rpow hp).congr (hXY.mono fun _ hω ↦ by simp [hω])
  · rw [integral_congr_ae (hXY.symm.mono fun _ hω ↦ congrArg (fun x ↦ |x| ^ p) hω)]
    exact h.integral_abs_rpow_le hp

/-- Monotonicity of `HasSubWeibullMoments` in the scale `K ≤ K'` and order `0 < φ' ≤ φ`. -/
theorem HasSubWeibullMoments.mono (h : HasSubWeibullMoments X μ K φ)
    (hK : K ≤ K') (hφ0 : 0 < φ') (hφ : φ' ≤ φ) :
    HasSubWeibullMoments X μ K' φ' := by
  rw [hasSubWeibullMoments_iff]
  refine ⟨h.pos_param.trans_le hK, hφ0, fun _ hp ↦ h.integrable_abs_rpow hp, fun p hp ↦ ?_⟩
  refine (h.integral_abs_rpow_le hp).trans ?_
  have hexp : 1 / φ ≤ 1 / φ' := one_div_le_one_div_of_le hφ0 hφ
  exact mul_le_mul hK (Real.rpow_le_rpow_of_exponent_le hp hexp)
    (Real.rpow_nonneg (zero_le_one.trans hp) _) (h.pos_param.trans_le hK).le

/-- Absolute value preserves `HasSubWeibullMoments` with the same parameters. -/
theorem HasSubWeibullMoments.abs (h : HasSubWeibullMoments X μ K φ) :
    HasSubWeibullMoments (fun ω ↦ |X ω|) μ K φ := by
  rw [hasSubWeibullMoments_iff]
  refine ⟨h.pos_param, h.pos_order, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simpa only [abs_abs] using h.integrable_abs_rpow hp
  · simpa only [abs_abs] using h.integral_abs_rpow_le hp

/-- Negation preserves `HasSubWeibullMoments` with the same parameters. -/
theorem HasSubWeibullMoments.neg (h : HasSubWeibullMoments X μ K φ) :
    HasSubWeibullMoments (-X) μ K φ := by
  rw [hasSubWeibullMoments_iff]
  refine ⟨h.pos_param, h.pos_order, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simpa only [Pi.neg_apply, abs_neg] using h.integrable_abs_rpow hp
  · simpa only [Pi.neg_apply, abs_neg] using h.integral_abs_rpow_le hp

/-- Nonzero scalar multiplication scales the sub-Weibull moment parameter `K` by `|a|`. -/
theorem HasSubWeibullMoments.const_mul (h : HasSubWeibullMoments X μ K φ)
    {a : ℝ} (ha : a ≠ 0) :
    HasSubWeibullMoments (fun ω ↦ a * X ω) μ (|a| * K) φ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  rw [hasSubWeibullMoments_iff]
  refine ⟨mul_pos ha_pos h.pos_param, h.pos_order, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp0 : 0 ≤ p := zero_le_one.trans hp
    simpa only [abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg _)] using
      (h.integrable_abs_rpow hp).const_mul (|a| ^ p)
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have heq : (fun ω ↦ |a * X ω| ^ p) = fun ω ↦ |a| ^ p * |X ω| ^ p := by
      ext ω
      rw [abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg _)]
    rw [heq, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.integral_abs_rpow_le hp) (abs_nonneg a)

/-- Minkowski addition closure for sub-Weibull random variables of common order `φ`:
using `eLpNorm_add_le`, the sum `X + Y` has scale `K₁ + K₂` and order `φ`. -/
theorem HasSubWeibullMoments.add (hX : HasSubWeibullMoments X μ K₁ φ)
    (hXm : AEMeasurable X μ) (hY : HasSubWeibullMoments Y μ K₂ φ)
    (hYm : AEMeasurable Y μ) :
    HasSubWeibullMoments (fun ω ↦ X ω + Y ω) μ (K₁ + K₂) φ := by
  rw [hasSubWeibullMoments_iff]
  refine ⟨add_pos hX.pos_param hY.pos_param, hX.pos_order, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hXY : MemLp (X + Y) (ENNReal.ofReal p) μ :=
      (hX.memLp hXm hp).add (hY.memLp hYm hp)
    simpa only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hXY.integrable_norm_rpow hp0 hp_top
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    have hXp : MemLp X (ENNReal.ofReal p) μ := hX.memLp hXm hp
    have hYp : MemLp Y (ENNReal.ofReal p) μ := hY.memLp hYm hp
    have hXYp : MemLp (X + Y) (ENNReal.ofReal p) μ := hXp.add hYp
    have htri : (eLpNorm (X + Y) (ENNReal.ofReal p) μ).toReal ≤
        (eLpNorm X (ENNReal.ofReal p) μ).toReal + (eLpNorm Y (ENNReal.ofReal p) μ).toReal := by
      rw [← ENNReal.toReal_add hXp.eLpNorm_ne_top hYp.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXp.eLpNorm_ne_top, hYp.eLpNorm_ne_top⟩)
        (eLpNorm_add_le hp1)
    rw [toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hXYp.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hXp.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hYp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le] at htri
    simp only [Pi.add_apply, Real.norm_eq_abs, one_div] at htri ⊢
    calc
      (∫ ω, |X ω + Y ω| ^ p ∂μ) ^ p⁻¹
        ≤ (∫ ω, |X ω| ^ p ∂μ) ^ p⁻¹ + (∫ ω, |Y ω| ^ p ∂μ) ^ p⁻¹ := htri
      _ ≤ K₁ * p ^ φ⁻¹ + K₂ * p ^ φ⁻¹ :=
          add_le_add (by simpa only [one_div] using hX.integral_abs_rpow_le hp)
            (by simpa only [one_div] using hY.integral_abs_rpow_le hp)
      _ = (K₁ + K₂) * p ^ φ⁻¹ := by ring

/-- Minkowski addition closure for possibly distinct orders `φ₁, φ₂ > 0`, yielding order
`min φ₁ φ₂`. -/
theorem HasSubWeibullMoments.add_min (hX : HasSubWeibullMoments X μ K₁ φ₁)
    (hXm : AEMeasurable X μ) (hY : HasSubWeibullMoments Y μ K₂ φ₂)
    (hYm : AEMeasurable Y μ) :
    HasSubWeibullMoments (fun ω ↦ X ω + Y ω) μ (K₁ + K₂) (min φ₁ φ₂) :=
  have hmin : 0 < min φ₁ φ₂ := lt_min hX.pos_order hY.pos_order
  (hX.mono le_rfl hmin (min_le_left _ _)).add hXm
    (hY.mono le_rfl hmin (min_le_right _ _)) hYm

/-- Difference closure for sub-Weibull random variables of common order `φ`. -/
theorem HasSubWeibullMoments.sub (hX : HasSubWeibullMoments X μ K₁ φ)
    (hXm : AEMeasurable X μ) (hY : HasSubWeibullMoments Y μ K₂ φ)
    (hYm : AEMeasurable Y μ) :
    HasSubWeibullMoments (fun ω ↦ X ω - Y ω) μ (K₁ + K₂) φ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using hX.add hXm hY.neg hYm.neg

/-- Cauchy–Schwarz product closure: if `X` and `Y` have sub-Weibull moments of orders `φ₁` and
`φ₂`, then `X * Y` has sub-Weibull moments of harmonic-type order `φ₁ * φ₂ / (φ₁ + φ₂)` and
scale `K₁ * K₂ * 2 ^ (1 / φ₁ + 1 / φ₂)`. -/
theorem HasSubWeibullMoments.mul (hX : HasSubWeibullMoments X μ K₁ φ₁)
    (hY : HasSubWeibullMoments Y μ K₂ φ₂) :
    HasSubWeibullMoments (fun ω ↦ X ω * Y ω) μ
      (K₁ * K₂ * (2 : ℝ) ^ (1 / φ₁ + 1 / φ₂)) (φ₁ * φ₂ / (φ₁ + φ₂)) := by
  have hφ₁ : 0 < φ₁ := hX.pos_order
  have hφ₂ : 0 < φ₂ := hY.pos_order
  have hφ : 0 < φ₁ * φ₂ / (φ₁ + φ₂) := div_pos (mul_pos hφ₁ hφ₂) (add_pos hφ₁ hφ₂)
  have hK : 0 < K₁ * K₂ * (2 : ℝ) ^ (1 / φ₁ + 1 / φ₂) :=
    mul_pos (mul_pos hX.pos_param hY.pos_param) (by positivity)
  have hmem₂ : ∀ {Z : Ω → ℝ} {KZ φZ p : ℝ},
      HasSubWeibullMoments Z μ KZ φZ → 1 ≤ p →
      MemLp (fun ω ↦ |Z ω| ^ p) 2 μ := by
    intro Z KZ φZ p hZ hp
    have hp2 : 1 ≤ 2 * p := by linarith
    have hint_p := hZ.integrable_abs_rpow hp
    have hint_2p := hZ.integrable_abs_rpow hp2
    have heq : (fun ω ↦ ‖|Z ω| ^ p‖ₑ ^ (2 : ℝ)) = fun ω ↦ ‖|Z ω| ^ (2 * p)‖ₑ := by
      ext ω
      have hnn : 0 ≤ |Z ω| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      rw [Real.eNorm_eq_ofReal hnn, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two, ← Real.rpow_mul (abs_nonneg _),
        mul_comm p 2]
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hint_p.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    simpa only [heq] using hint_2p.hasFiniteIntegral.ne
  rw [hasSubWeibullMoments_iff]
  refine ⟨hK, hφ, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have heq : (fun ω ↦ |X ω * Y ω| ^ p) = fun ω ↦ |X ω| ^ p * |Y ω| ^ p := by
      ext ω
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq]
    exact (hmem₂ hX hp).integrable_mul (hmem₂ hY hp)
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp2 : 1 ≤ 2 * p := by linarith
    have hX2 : MemLp (fun ω ↦ |X ω| ^ p) (ENNReal.ofReal 2) μ := by
      simpa only [ENNReal.ofReal_ofNat] using hmem₂ hX hp
    have hY2 : MemLp (fun ω ↦ |Y ω| ^ p) (ENNReal.ofReal 2) μ := by
      simpa only [ENNReal.ofReal_ofNat] using hmem₂ hY hp
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hX2 hY2
    have hlhs : ∫ ω, ‖|X ω| ^ p‖ * ‖|Y ω| ^ p‖ ∂μ = ∫ ω, |X ω * Y ω| ^ p ∂μ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hsqX : ∫ ω, ‖|X ω| ^ p‖ ^ (2 : ℝ) ∂μ = ∫ ω, |X ω| ^ (2 * p) ∂μ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
    have hsqY : ∫ ω, ‖|Y ω| ^ p‖ ^ (2 : ℝ) ∂μ = ∫ ω, |Y ω| ^ (2 * p) ∂μ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
    rw [hlhs, hsqX, hsqY] at hcs
    have hI_nn : 0 ≤ ∫ ω, |X ω * Y ω| ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hIX_nn : 0 ≤ ∫ ω, |X ω| ^ (2 * p) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hIY_nn : 0 ≤ ∫ ω, |Y ω| ^ (2 * p) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow := Real.rpow_le_rpow hI_nn hcs (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hIX_nn _) (Real.rpow_nonneg hIY_nn _),
      ← Real.rpow_mul hIX_nn, ← Real.rpow_mul hIY_nn,
      show (1 : ℝ) / 2 * (1 / p) = 1 / (2 * p) by ring] at hrpow
    have hbx := hX.integral_abs_rpow_le hp2
    have hby := hY.integral_abs_rpow_le hp2
    have hmul : (∫ ω, |X ω| ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (∫ ω, |Y ω| ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
        (K₁ * (2 * p) ^ (1 / φ₁)) * (K₂ * (2 * p) ^ (1 / φ₂)) :=
      mul_le_mul hbx hby (Real.rpow_nonneg hIY_nn _) (by positivity [hX.pos_param])
    refine hrpow.trans (hmul.trans_eq ?_)
    have hexp : 1 / (φ₁ * φ₂ / (φ₁ + φ₂)) = 1 / φ₁ + 1 / φ₂ := by
      field_simp [hφ₁.ne', hφ₂.ne']
      ring
    rw [hexp]
    calc
      K₁ * (2 * p) ^ (1 / φ₁) * (K₂ * (2 * p) ^ (1 / φ₂))
        = K₁ * K₂ * ((2 * p) ^ (1 / φ₁) * (2 * p) ^ (1 / φ₂)) := by ring
      _ = K₁ * K₂ * (2 * p) ^ (1 / φ₁ + 1 / φ₂) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * p)]
      _ = K₁ * K₂ * (2 : ℝ) ^ (1 / φ₁ + 1 / φ₂) * p ^ (1 / φ₁ + 1 / φ₂) := by
          rw [Real.mul_rpow zero_le_two hp_pos.le]; ring

end ProjectionsAndClosures

/-! ### 3. Textbook bridges -/

section Bridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma rpow_inv_le_max_one {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    a ^ (1 / p) ≤ max a 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases le_or_gt a 1 with ha1 | ha1
  · exact (Real.rpow_le_one ha.le ha1 (by positivity)).trans (le_max_right _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le ha1.le (div_le_one hp_pos |>.mpr hp)).trans_eq
      (Real.rpow_one a)).trans (le_max_left _ _)

private lemma rpow_one_div_le_exp_one {p : ℝ} (hp : 1 ≤ p) :
    p ^ (1 / p) ≤ Real.exp 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [Real.rpow_def_of_pos hp_pos]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log p ≤ p := by linarith [Real.log_le_sub_one_of_pos hp_pos]
  calc
    Real.log p * (1 / p) ≤ p * (1 / p) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 1 := mul_one_div_cancel hp_pos.ne'

private lemma gamma_div_add_one_rpow_le {p φ : ℝ} (hp : 1 ≤ p) (hφ : 0 < φ) :
    (Real.Gamma (p / φ + 1)) ^ (1 / p) ≤
      (1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hC_pos : 0 ≤ (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1 := by positivity
  by_cases hpf : p ≤ φ
  · have hmem : p / φ + 1 ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by linarith [div_nonneg hp_pos.le hφ.le], by linarith [(div_le_one hφ).mpr hpf]⟩
    have hg_nn : 0 ≤ Real.Gamma (p / φ + 1) :=
      (Real.Gamma_pos_of_pos (by linarith [hmem.1])).le
    have hg1 : (Real.Gamma (p / φ + 1)) ^ (1 / p) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow hg_nn (gamma_le_one_of_mem_Icc hmem) (by positivity : 0 ≤ 1 / p)
    have h1p : (1 : ℝ) ≤ p ^ (1 / φ) := Real.one_le_rpow hp (by positivity)
    calc
      (Real.Gamma (p / φ + 1)) ^ (1 / p) ≤ 1 := hg1
      _ ≤ 1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1 := by linarith
      _ ≤ (1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) :=
          le_mul_of_one_le_right (by positivity) h1p
  · push Not at hpf
    have hpf1 : 1 ≤ p / φ := (one_le_div hφ).mpr hpf.le
    set m : ℕ := Nat.ceil (p / φ)
    have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (div_pos hp_pos hφ)
    have hm_ge : p / φ ≤ (m : ℝ) := Nat.le_ceil (p / φ)
    have hm_lt : (m : ℝ) < p / φ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm_le_two : (m : ℝ) ≤ 2 * (p / φ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hgam_le : Real.Gamma (p / φ + 1) ≤ (m.factorial : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial m]
      exact gamma_le_gamma_of_one_le (by linarith) (by linarith)
        (by linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm1])
    have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have hgam_nn : 0 ≤ Real.Gamma (p / φ + 1) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have h1 : (Real.Gamma (p / φ + 1)) ^ (1 / p) ≤ (m : ℝ) ^ ((m : ℝ) / p) := by
      have hpow := Real.rpow_le_rpow hgam_nn (hgam_le.trans hfac_le) (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_natCast (m : ℝ) m, ← Real.rpow_mul hm_pos.le,
        mul_one_div] at hpow
    have h2 : (m : ℝ) ^ ((m : ℝ) / p) ≤ ((2 / φ) * p) ^ (1 / φ + 1 / p) := by
      have hbase_ge : 1 ≤ (2 / φ) * p := by
        calc
          (1 : ℝ) ≤ 2 * (p / φ) := by linarith
          _ = (2 / φ) * p := by ring
      have hexp_le : (m : ℝ) / p ≤ 1 / φ + 1 / p := by
        have : (m : ℝ) ≤ p / φ + 1 := hm_lt.le
        calc
          (m : ℝ) / p ≤ (p / φ + 1) / p := div_le_div_of_nonneg_right this hp_pos.le
          _ = 1 / φ + 1 / p := by field_simp [hp_pos.ne', hφ.ne']
      calc
        (m : ℝ) ^ ((m : ℝ) / p)
          ≤ ((2 / φ) * p) ^ ((m : ℝ) / p) :=
            Real.rpow_le_rpow hm_pos.le (hm_le_two.trans_eq (by ring)) (by positivity)
        _ ≤ ((2 / φ) * p) ^ (1 / φ + 1 / p) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge hexp_le
    have h3 : ((2 / φ) * p) ^ (1 / φ + 1 / p) =
        (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / φ) * p ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) hp_pos.le,
        Real.rpow_add (by positivity : 0 < 2 / φ),
        Real.rpow_add hp_pos]
      ring
    have h4 : (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / φ) * p ^ (1 / p) ≤
        ((2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) := by
      have ha := rpow_inv_le_max_one (by positivity : 0 < 2 / φ) hp
      have hb := rpow_one_div_le_exp_one hp
      have hsub : (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / p) ≤
          (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1 := by
        calc
          (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / p)
            ≤ (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * p ^ (1 / p) := by
              gcongr
          _ ≤ (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1 := by
              gcongr
      calc
        (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / φ) * p ^ (1 / p)
          = ((2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / p)) * p ^ (1 / φ) := by ring
        _ ≤ ((2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) := by
            gcongr
    calc
      (Real.Gamma (p / φ + 1)) ^ (1 / p)
        ≤ (m : ℝ) ^ ((m : ℝ) / p) := h1
      _ ≤ ((2 / φ) * p) ^ (1 / φ + 1 / p) := h2
      _ = (2 / φ) ^ (1 / φ) * (2 / φ) ^ (1 / p) * p ^ (1 / φ) * p ^ (1 / p) := h3
      _ ≤ ((2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) := h4
      _ ≤ (1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) * p ^ (1 / φ) := by
          gcongr; linarith

/-- Any a.e.-bounded random variable `|X| ≤ M` (`M > 0`) on a sub-probability space has
sub-Weibull moments of scale `M` and every positive order `φ > 0`. -/
theorem HasSubWeibullMoments.of_ae_abs_le (hμ : μ Set.univ ≤ 1)
    (hX : AEMeasurable X μ) {M φ : ℝ} (hM : 0 < M) (hφ : 0 < φ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    HasSubWeibullMoments X μ M φ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hμ_real : μ.real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using hμ)
  have hint : ∀ {p : ℝ}, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ := by
    intro p hp
    refine (integrable_const (M ^ p)).mono'
      ((continuous_abs.measurable.comp_aemeasurable hX).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) hω (zero_le_one.trans hp)
  rw [hasSubWeibullMoments_iff]
  refine ⟨hM, hφ, fun _ hp ↦ hint hp, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hI_le : ∫ ω, |X ω| ^ p ∂μ ≤ M ^ p := by
    calc
      ∫ ω, |X ω| ^ p ∂μ ≤ ∫ _ : Ω, M ^ p ∂μ :=
        integral_mono_ae (hint hp) (integrable_const (M ^ p))
          (hb.mono fun _ hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp_pos.le)
      _ = M ^ p * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ M ^ p * 1 := mul_le_mul_of_nonneg_left hμ_real (Real.rpow_nonneg hM.le p)
      _ = M ^ p := mul_one _
  have hI_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrpow : (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ M := by
    calc
      (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
        ≤ (M ^ p) ^ (1 / p) := Real.rpow_le_rpow hI_nn hI_le (by positivity)
      _ = M := by rw [← Real.rpow_mul hM.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  exact hrpow.trans (le_mul_of_one_le_right hM.le (Real.one_le_rpow hp (by positivity)))

/-- Every a.e.-measurable sub-Weibull tail random variable (`HasSubWeibullTail X μ c K φ`) has
sub-Weibull moments of the same order `φ`. -/
theorem HasSubWeibullTail.hasSubWeibullMoments {c K φ : ℝ}
    (h : HasSubWeibullTail X μ c K φ) (hX : AEMeasurable X μ) :
    ∃ K' : ℝ, HasSubWeibullMoments X μ K' φ := by
  obtain ⟨hc, hK, hφ, _⟩ := (hasSubWeibullTail_iff X μ c K φ).mp h
  let K' : ℝ := max c 1 * K * (1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1)
  have hK' : 0 < K' := by positivity
  refine ⟨K', ?_⟩
  rw [hasSubWeibullMoments_iff]
  refine ⟨hK', hφ, fun p hp ↦ h.integrable_abs_rpow hX (zero_lt_one.trans_le hp), fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hI_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hgam_pos : 0 < Real.Gamma (p / φ + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hrpow : (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤
      c ^ (1 / p) * K * (Real.Gamma (p / φ + 1)) ^ (1 / p) := by
    calc
      (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
        ≤ (c * K ^ p * Real.Gamma (p / φ + 1)) ^ (1 / p) :=
          Real.rpow_le_rpow hI_nn (h.integral_abs_rpow_le hX hp_pos) (by positivity)
      _ = (c * K ^ p) ^ (1 / p) * (Real.Gamma (p / φ + 1)) ^ (1 / p) :=
          Real.mul_rpow (mul_nonneg hc.le (Real.rpow_nonneg hK.le p)) hgam_pos.le
      _ = c ^ (1 / p) * (K ^ p) ^ (1 / p) * (Real.Gamma (p / φ + 1)) ^ (1 / p) := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hK.le p)]
      _ = c ^ (1 / p) * K * (Real.Gamma (p / φ + 1)) ^ (1 / p) := by
          rw [← Real.rpow_mul hK.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hc_le : c ^ (1 / p) ≤ max c 1 := rpow_inv_le_max_one hc hp
  have hg_le := gamma_div_add_one_rpow_le hp hφ
  calc
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
      ≤ c ^ (1 / p) * K * (Real.Gamma (p / φ + 1)) ^ (1 / p) := hrpow
    _ ≤ (max c 1 * K) * ((1 + (2 / φ) ^ (1 / φ) * max (2 / φ) 1 * Real.exp 1) *
          p ^ (1 / φ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc_le hK.le) hg_le
          (Real.rpow_nonneg hgam_pos.le _) (by positivity)
    _ = K' * p ^ (1 / φ) := by simp only [K']; ring

/-- Every sub-Gaussian random variable with positive variance proxy `c > 0` has sub-Weibull
moments of order `2`. -/
theorem HasSubgaussianMGF.hasSubWeibullMoments {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    ∃ K : ℝ, HasSubWeibullMoments X μ K 2 :=
  (h.hasSubWeibullTail hc).hasSubWeibullMoments h.aemeasurable

private lemma abs_pow_le_factorial_mul_exp_sum {K x : ℝ} (hK : 0 < K) (m : ℕ) :
    |x| ^ m ≤ (m.factorial : ℝ) * K ^ m *
      (Real.exp (K⁻¹ * x) + Real.exp ((-K⁻¹) * x)) := by
  have h1 : (|x| / K) ^ m / (m.factorial : ℝ) ≤ Real.exp (|x| / K) :=
    Real.pow_div_factorial_le_exp (|x| / K) (div_nonneg (abs_nonneg x) hK.le) m
  have hexp : Real.exp (|x| / K) ≤ Real.exp (K⁻¹ * x) + Real.exp ((-K⁻¹) * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, div_eq_inv_mul]
      linarith [Real.exp_nonneg ((-K⁻¹) * x)]
    · rw [abs_of_nonpos hx, show (-x) / K = (-K⁻¹) * x by ring]
      linarith [Real.exp_nonneg (K⁻¹ * x)]
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 : (|x| / K) ^ m ≤
      (m.factorial : ℝ) * (Real.exp (K⁻¹ * x) + Real.exp ((-K⁻¹) * x)) :=
    (div_le_iff₀ hm_pos).mp (h1.trans hexp) |>.trans_eq (by ring)
  rw [div_pow] at h2
  have hKm : 0 < K ^ m := pow_pos hK m
  exact ((div_le_iff₀ hKm).mp h2).trans_eq (by ring)

end Bridges

end ProbabilityTheory

namespace TauCeti.Probability.HasSubexponentialMGF

open MeasureTheory ProbabilityTheory Real

/-- Every Vershynin sub-exponential random variable (`TauCeti.Probability.HasSubexponentialMGF`)
on a probability space has sub-Weibull moments of order `1`. -/
theorem hasSubWeibullMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (h : HasSubexponentialMGF X K μ) :
    ∃ K' : ℝ, HasSubWeibullMoments X μ K' 1 := by
  have hK : 0 < K := h.parameter_pos
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hYm : AEMeasurable Y μ := (h.integrable.sub (integrable_const _)).aemeasurable
  have hint_pos : Integrable (fun ω ↦ Real.exp (K⁻¹ * Y ω)) μ :=
    h.integrable_exp_mul_centered K⁻¹ (by simp [abs_of_pos (inv_pos.mpr hK)])
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-K⁻¹) * Y ω)) μ :=
    h.integrable_exp_mul_centered (-K⁻¹) (by simp [abs_of_pos (inv_pos.mpr hK)])
  have hmgf_pos : ∫ ω, Real.exp (K⁻¹ * Y ω) ∂μ ≤ Real.exp 1 := by
    have hb := h.centered_mgf_le K⁻¹ (by simp [abs_of_pos (inv_pos.mpr hK)])
    have h1 : K ^ 2 * K⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hK.ne', one_pow]
    rwa [mgf, h1] at hb
  have hmgf_neg : ∫ ω, Real.exp ((-K⁻¹) * Y ω) ∂μ ≤ Real.exp 1 := by
    have hb := h.centered_mgf_le (-K⁻¹) (by simp [abs_of_pos (inv_pos.mpr hK)])
    have h1 : K ^ 2 * (-K⁻¹) ^ 2 = 1 := by
      rw [neg_sq, ← mul_pow, mul_inv_cancel₀ hK.ne', one_pow]
    rwa [mgf, h1] at hb
  have hint_m : ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ m) μ ∧
      ∫ ω, |Y ω| ^ m ∂μ ≤ (m.factorial : ℝ) * K ^ m * (2 * Real.exp 1) := by
    intro m
    have hdom_int : Integrable (fun ω ↦ (m.factorial : ℝ) * K ^ m *
        (Real.exp (K⁻¹ * Y ω) + Real.exp ((-K⁻¹) * Y ω))) μ :=
      (hint_pos.add hint_neg).const_mul _
    have hpt : ∀ ω, |Y ω| ^ m ≤ (m.factorial : ℝ) * K ^ m *
        (Real.exp (K⁻¹ * Y ω) + Real.exp ((-K⁻¹) * Y ω)) := fun ω ↦
      abs_pow_le_factorial_mul_exp_sum hK m
    have hint_Y : Integrable (fun ω ↦ |Y ω| ^ m) μ :=
      hdom_int.mono' ((continuous_abs.measurable.comp_aemeasurable hYm).pow_const m
        ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
          exact hpt ω)
    refine ⟨hint_Y, ?_⟩
    calc
      ∫ ω, |Y ω| ^ m ∂μ
        ≤ ∫ ω, (m.factorial : ℝ) * K ^ m *
            (Real.exp (K⁻¹ * Y ω) + Real.exp ((-K⁻¹) * Y ω)) ∂μ :=
          integral_mono hint_Y hdom_int hpt
      _ = (m.factorial : ℝ) * K ^ m *
            (∫ ω, Real.exp (K⁻¹ * Y ω) ∂μ + ∫ ω, Real.exp ((-K⁻¹) * Y ω) ∂μ) := by
          rw [integral_const_mul, integral_add hint_pos hint_neg]
      _ ≤ (m.factorial : ℝ) * K ^ m * (2 * Real.exp 1) := by
          have hadd : ∫ ω, Real.exp (K⁻¹ * Y ω) ∂μ + ∫ ω, Real.exp ((-K⁻¹) * Y ω) ∂μ ≤
              2 * Real.exp 1 := by linarith
          exact mul_le_mul_of_nonneg_left hadd (by positivity)
  have hmem_m : ∀ {m : ℕ}, 1 ≤ m → MemLp Y (ENNReal.ofReal (m : ℝ)) μ := by
    intro m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm0 : ENNReal.ofReal (m : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm_pos
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 ENNReal.ofReal_ne_top
      hYm.aestronglyMeasurable, ENNReal.toReal_ofReal hm_pos.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have heq : (fun ω ↦ ‖Y ω‖ₑ ^ (m : ℝ)) = fun ω ↦ ‖|Y ω| ^ m‖ₑ := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal (pow_nonneg (abs_nonneg _) m),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le, Real.rpow_natCast]
    simpa only [heq] using (hint_m m).1.hasFiniteIntegral.ne
  have hY_sw : HasSubWeibullMoments Y μ (4 * Real.exp 1 * K) 1 := by
    rw [hasSubWeibullMoments_iff]
    refine ⟨by positivity, zero_lt_one, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · set m : ℕ := Nat.ceil p
      have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
      have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
      have hmem_p : MemLp Y (ENNReal.ofReal p) μ :=
        (hmem_m hm1).mono_exponent (ENNReal.ofReal_le_ofReal hpm)
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hmem_p.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    · set m : ℕ := Nat.ceil p
      have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
      have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
      have hm_le : (m : ℝ) ≤ 2 * p := by
        have hm_lt : (m : ℝ) < p + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hp)
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hmono := rpow_integral_abs_rpow_le_of_le hp_pos hpm (hmem_m hm1)
      have hint_eq : ∫ ω, |Y ω| ^ (m : ℝ) ∂μ = ∫ ω, |Y ω| ^ m ∂μ := by
        refine integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_natCast])
      have hIm_nn : 0 ≤ ∫ ω, |Y ω| ^ m ∂μ :=
        integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m
      have hfac_le : (m.factorial : ℝ) ^ (1 / (m : ℝ)) ≤ (m : ℝ) := by
        have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
        calc
          (m.factorial : ℝ) ^ (1 / (m : ℝ))
            ≤ ((m : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hfac (by positivity)
          _ = (m : ℝ) := by
              rw [← Real.rpow_natCast (m : ℝ) m, ← Real.rpow_mul hm_pos.le,
                mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      have hexp2 : (2 * Real.exp 1) ^ (1 / (m : ℝ)) ≤ 2 * Real.exp 1 := by
        have h1_le : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        exact (Real.rpow_le_rpow_of_exponent_le h1_le (div_le_one hm_pos |>.mpr hm_ge1)).trans_eq
          (Real.rpow_one _)
      have hbound_m : (∫ ω, |Y ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤
          (2 * p) * K * (2 * Real.exp 1) := by
        calc
          (∫ ω, |Y ω| ^ m ∂μ) ^ (1 / (m : ℝ))
            ≤ ((m.factorial : ℝ) * K ^ m * (2 * Real.exp 1)) ^ (1 / (m : ℝ)) :=
              Real.rpow_le_rpow hIm_nn (hint_m m).2 (by positivity)
          _ = (m.factorial : ℝ) ^ (1 / (m : ℝ)) * K * (2 * Real.exp 1) ^ (1 / (m : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hK.le m),
                ← Real.rpow_natCast K m, ← Real.rpow_mul hK.le,
                mul_one_div_cancel hm_pos.ne', Real.rpow_one]
          _ ≤ (m : ℝ) * K * (2 * Real.exp 1) := by
              gcongr
          _ ≤ (2 * p) * K * (2 * Real.exp 1) := by gcongr
      calc
        (∫ ω, |Y ω| ^ p ∂μ) ^ (1 / p)
          ≤ (∫ ω, |Y ω| ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) := hmono
        _ = (∫ ω, |Y ω| ^ m ∂μ) ^ (1 / (m : ℝ)) := by rw [hint_eq]
        _ ≤ (2 * p) * K * (2 * Real.exp 1) := hbound_m
        _ = (4 * Real.exp 1 * K) * p ^ (1 / (1 : ℝ)) := by
            rw [div_one, Real.rpow_one]; ring
  let M : ℝ := |μ[X]| + 1
  have hconst : HasSubWeibullMoments (fun _ : Ω ↦ μ[X]) μ M 1 :=
    HasSubWeibullMoments.of_ae_abs_le measure_univ.le aemeasurable_const
      (by positivity : 0 < M) zero_lt_one
      (ae_of_all _ fun _ ↦ by linarith [abs_nonneg (μ[X])])
  have hXeq : (fun ω ↦ Y ω + μ[X]) = X := by ext ω; dsimp [Y]; ring
  refine ⟨4 * Real.exp 1 * K + M, ?_⟩
  simpa only [hXeq] using hY_sw.add hYm hconst aemeasurable_const

end TauCeti.Probability.HasSubexponentialMGF

namespace ProbabilityTheory

/-! ### 4. Canonical and separation witnesses -/

section Witnesses

/-- Every symmetric Rademacher random variable (`TauCeti.Probability.rademacherMeasure`) has
sub-Weibull moments of scale `1` and every order `φ > 0`. -/
theorem hasSubWeibullMoments_id_rademacherMeasure (φ : ℝ) (hφ : 0 < φ) :
    HasSubWeibullMoments id TauCeti.Probability.rademacherMeasure 1 φ := by
  have hb : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |id x| ≤ 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id).mono fun x hx ↦
        hx.elim (fun h ↦ by dsimp only [id] at h ⊢; rw [h]; norm_num)
          (fun h ↦ by dsimp only [id] at h ⊢; rw [h]; norm_num)
  exact HasSubWeibullMoments.of_ae_abs_le measure_univ.le measurable_id.aemeasurable
    zero_lt_one hφ hb

/-- Every centered Gaussian law `gaussianReal 0 v` with `v > 0` has sub-Weibull moments of
order `2`. -/
theorem exists_hasSubWeibullMoments_id_gaussianReal (v : ℝ≥0) (hv : 0 < v) :
    ∃ K : ℝ, HasSubWeibullMoments id (gaussianReal 0 v) K 2 := by
  have hsg : HasSubgaussianMGF id v (gaussianReal 0 v) :=
    { integrable_exp_mul := fun t ↦ integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by
        rw [mgf_id_gaussianReal]
        simp [mul_comm (v : ℝ) (t ^ 2)] }
  exact hsg.hasSubWeibullMoments hv

/-- Every Weibull law `weibullMeasure φ K` (`φ, K > 0`) has sub-Weibull moments of order `φ`. -/
theorem exists_hasSubWeibullMoments_id_weibullMeasure {φ K : ℝ} (hφ : 0 < φ) (hK : 0 < K) :
    ∃ K' : ℝ, HasSubWeibullMoments id (TauCeti.Probability.weibullMeasure φ K) K' φ :=
  (hasSubWeibullTail_id_weibullMeasure hφ hK).1.hasSubWeibullMoments measurable_id.aemeasurable

/-- If `|X| ^ p` fails to be integrable for some `p ≥ 1`, then `X` fails `HasSubWeibullMoments`
for all parameters `(K, φ)`. -/
theorem not_hasSubWeibullMoments_of_not_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (hnot : ¬ Integrable (fun ω ↦ |X ω| ^ p) μ) (K φ : ℝ) :
    ¬ HasSubWeibullMoments X μ K φ :=
  fun h ↦ hnot (h.integrable_abs_rpow hp)

/-- Separation witness for the integrability guard: on `(ℕ, μ)` with `μ({n}) = 2 ^ (-(n + 1))`,
`X(n) = (√2) ^ n` is integrable (`Integrable X μ`), yet `|X| ^ 2` is not integrable (so
`∫ ω, |X ω| ^ 2 ∂μ = 0` by totalization) and `HasSubWeibullMoments X μ K φ` fails for all
`K, φ : ℝ`. -/
theorem exists_not_hasSubWeibullMoments_of_not_integrable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ Integrable X μ ∧
        ¬ Integrable (fun ω ↦ |X ω| ^ (2 : ℝ)) μ ∧
        (∫ ω, |X ω| ^ (2 : ℝ) ∂μ) = 0 ∧
        ∀ K φ : ℝ, ¬ HasSubWeibullMoments X μ K φ := by
  let μ : Measure ℕ :=
    Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hμ_sing (n : ℕ) : μ {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    rw [Measure.sum_apply _ (measurableSet_singleton n),
      tsum_eq_single n fun m hmn ↦ by simp [hmn]]
    simp
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ .univ]
    simp_rw [show ∀ n : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) Set.univ =
        (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n from fun n ↦ by simp [pow_succ'],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        rw [← ENNReal.inv_two_add_inv_two]
        exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)]
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)⟩
  let X : ℕ → ℝ := fun n ↦ (Real.sqrt 2) ^ n
  have hX : Measurable X := measurable_of_countable X
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 2 / 2)
  have hq_lt : q < 1 := by
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  have hInt : Integrable X μ := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    have hterm (n : ℕ) : ‖X n‖ₑ * μ {n} = (2 : ℝ≥0∞)⁻¹ * q ^ n := by
      have hX_nn : 0 ≤ X n := pow_nonneg (Real.sqrt_nonneg 2) n
      rw [hμ_sing n, Real.eNorm_eq_ofReal hX_nn, pow_succ', mul_left_comm,
        show ENNReal.ofReal ((Real.sqrt 2) ^ n) * (2 : ℝ≥0∞)⁻¹ ^ n = q ^ n by
          rw [ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← mul_pow]
          congr 1
          dsimp only [q]
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ENNReal.ofReal_inv_of_pos
            two_pos, ENNReal.ofReal_ofNat]]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr two_pos)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_lt))
  have hnot2 : ¬ Integrable (fun ω ↦ |X ω| ^ (2 : ℝ)) μ := fun h2 ↦ by
    have hlin : ∫⁻ n, ‖|X n| ^ (2 : ℝ)‖ₑ ∂μ = ⊤ := by
      rw [lintegral_countable']
      have hterm2 (n : ℕ) : ‖|X n| ^ (2 : ℝ)‖ₑ * μ {n} = (2 : ℝ≥0∞)⁻¹ := by
        have hX_nn : 0 ≤ X n := pow_nonneg (Real.sqrt_nonneg 2) n
        have hsq : |X n| ^ (2 : ℝ) = (2 : ℝ) ^ n := by
          rw [abs_of_nonneg hX_nn, Real.rpow_two]
          calc
            ((Real.sqrt 2) ^ n) ^ 2 = ((Real.sqrt 2) ^ 2) ^ n := by
              rw [← pow_mul, mul_comm, pow_mul]
            _ = (2 : ℝ) ^ n := by rw [Real.sq_sqrt zero_le_two]
        rw [hsq, Real.eNorm_eq_ofReal (pow_nonneg zero_le_two n),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, hμ_sing n, pow_succ, ← mul_assoc,
          ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      simp_rw [hterm2]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    have hf := h2.hasFiniteIntegral
    rw [HasFiniteIntegral, hlin] at hf
    exact lt_irrefl ⊤ hf
  exact ⟨ℕ, inferInstance, inferInstance, μ, hμ, X, hX, hInt, hnot2,
    integral_undef hnot2, fun K φ ↦ not_hasSubWeibullMoments_of_not_integrable_abs_rpow
      (by norm_num) hnot2 K φ⟩

end Witnesses

end ProbabilityTheory
end
