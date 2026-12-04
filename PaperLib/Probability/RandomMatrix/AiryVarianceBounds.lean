module

public import PaperLib.Probability.RandomMatrix.AiryBridgeBounds
public import PaperLib.Probability.StochasticAiry.LocalTime
public import PaperLib.Probability.StochasticAiry.ReflectedBridge
public import PaperLib.Probability.StochasticAiry.WhiteNoise

import PaperLib.Probability.StochasticAiry.FormDomain
import PaperLib.Probability.StochasticAiry.LocalTimeBounds
import PaperLib.Probability.StochasticAiry.LocalTimeMeasurability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dirichlet Feynman–Kac Variance Representation

Establishes the exact `ℝ≥0∞` variance representation for any family of random variables satisfying
the Dirichlet (`w = ⊤`) Stochastic Airy Feynman–Kac semigroup trace identity, together with the
basic positivity, bound, and joint measurability lemmas for the bridge weight and local time
pairings, using only standard Lean axioms.

## Main declarations

* `PaperLib.Probability.dirichletBridgeWeight`: Airy-potential and Dirichlet boundary-killing
  weight along a reflected Brownian bridge.
* `PaperLib.Probability.dirichletVarianceENNReal`: exact `ℝ≥0∞` variance functional produced by
  integrating out the scaled white noise in the squared Feynman–Kac representation.
* `PaperLib.Probability.dirichletVarianceMainTermENNReal`: linearized, frozen-weight main term
  `M₀(t)` in `ℝ≥0∞`.
* `PaperLib.Probability.dirichletVarianceMainTerm`: real-valued main term `M₀(t)`.
* `PaperLib.Probability.dirichletVariance_eq_toReal`: exact variance formula
  `variance Z P_W = (dirichletVarianceENNReal β B P_B t).toReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Probability

section VarianceRepresentation

/-- Dirichlet Feynman–Kac bridge weight `exp(-(1/2) ⟨L_t, V⟩) · 1_{𝔏_t^0 = 0}` along the
reflected Brownian bridge `X_t^{x,x}`. -/
def dirichletBridgeWeight {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential) *
    boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω)

/-- Definitional unfolding of `dirichletBridgeWeight`. -/
theorem dirichletBridgeWeight_def {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) :
    dirichletBridgeWeight t x B ω =
      Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential) *
        boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω) := by rfl

/-- Exact `ℝ≥0∞` variance functional obtained by integrating out the scaled white noise from the
squared Dirichlet Feynman–Kac trace formula. -/
def dirichletVarianceENNReal {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
      ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
        ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
          Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
          (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β) - 1))
        ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))

/-- Definitional unfolding of `dirichletVarianceENNReal`. -/
theorem dirichletVarianceENNReal_def {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) :
    dirichletVarianceENNReal β B P_B t =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
              (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) - 1))
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by rfl

/-- Linearized, frozen-weight main term `M₀(t)` in `ℝ≥0∞` for the Dirichlet trace variance. -/
def dirichletVarianceMainTermENNReal {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
      Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
      ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
        ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
          (reflectedLocalTime t y B q.2) / β)
        ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))

/-- Definitional unfolding of `dirichletVarianceMainTermENNReal`. -/
theorem dirichletVarianceMainTermENNReal_def {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) :
    dirichletVarianceMainTermENNReal β B P_B t =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by rfl

/-- Real-valued main term `M₀(t)` for the Dirichlet trace variance. -/
def dirichletVarianceMainTerm {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) : ℝ :=
  (dirichletVarianceMainTermENNReal β B P_B t).toReal

/-- Definitional unfolding of `dirichletVarianceMainTerm`. -/
theorem dirichletVarianceMainTerm_def {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) :
    dirichletVarianceMainTerm β B P_B t =
      (dirichletVarianceMainTermENNReal β B P_B t).toReal := by rfl

/-- Nonnegativity of the Airy potential pairing `⟨L_t^{x,x}, V⟩`. -/
theorem halfLineInner_reflectedLocalTime_airyPotential_nonneg {Ω_B : Type*}
    (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) :
    0 ≤ halfLineInner (reflectedLocalTime t x B ω) airyPotential := by
  rw [halfLineInner_def]
  exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
    mul_nonneg (reflectedLocalTime_nonneg t x B ω a) (by simpa [airyPotential_apply] using ha.le)

/-- Nonnegativity of `dirichletBridgeWeight`. -/
theorem dirichletBridgeWeight_nonneg {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) : 0 ≤ dirichletBridgeWeight t x B ω :=
  mul_nonneg (Real.exp_pos _).le (boundaryKillWeight_nonneg ⊤ _)

/-- Upper bound `dirichletBridgeWeight t x B ω ≤ exp(-(1/2) ⟨L_t^{x,x}, V⟩)`. -/
theorem dirichletBridgeWeight_le_exp {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    dirichletBridgeWeight t x B ω ≤
      Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential) := by
  unfold dirichletBridgeWeight
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (boundaryKillWeight_top_le_one (originBoundaryLocalTime t x B ω)) (Real.exp_pos _).le

/-- Uniform upper bound `dirichletBridgeWeight t x B ω ≤ 1`. -/
theorem dirichletBridgeWeight_le_one {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) : dirichletBridgeWeight t x B ω ≤ 1 :=
  (dirichletBridgeWeight_le_exp t x B ω).trans (Real.exp_le_one_iff.mpr (by
    linarith [halfLineInner_reflectedLocalTime_airyPotential_nonneg t x B ω]))

/-- Nonnegativity of the half-line inner product `⟨L_t^{x,x}, L_u^{y,y}⟩`. -/
theorem halfLineInner_reflectedLocalTime_nonneg {Ω_B : Type*}
    (t u x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω₁ ω₂ : Ω_B × ℝ) :
    0 ≤ halfLineInner (reflectedLocalTime t x B ω₁) (reflectedLocalTime u y B ω₂) := by
  rw [halfLineInner_def]
  exact setIntegral_nonneg measurableSet_Ioi fun a _ ↦
    mul_nonneg (reflectedLocalTime_nonneg t x B ω₁ a) (reflectedLocalTime_nonneg u y B ω₂ a)

/-- AM–GM inequality `⟨L_t^{x,x}, L_u^{y,y}⟩ ≤ (1/2) (‖L_t^{x,x}‖₂² + ‖L_u^{y,y}‖₂²)`. -/
theorem halfLineInner_reflectedLocalTime_le_half_sum {Ω_B : Type*}
    (t u x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω₁ ω₂ : Ω_B × ℝ) :
    halfLineInner (reflectedLocalTime t x B ω₁) (reflectedLocalTime u y B ω₂) ≤
      (1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B ω₁) +
        halfLineL2NormSq (reflectedLocalTime u y B ω₂)) := by
  have h1 := memLp_reflectedLocalTime t x B ω₁
  have h2 := memLp_reflectedLocalTime u y B ω₂
  have hmul : Integrable (fun a ↦ reflectedLocalTime t x B ω₁ a * reflectedLocalTime u y B ω₂ a)
      saoHalfLineMeasure := h1.integrable_mul h2
  have hsq1 : Integrable (fun a ↦ reflectedLocalTime t x B ω₁ a ^ 2) saoHalfLineMeasure :=
    h1.integrable_sq
  have hsq2 : Integrable (fun a ↦ reflectedLocalTime u y B ω₂ a ^ 2) saoHalfLineMeasure :=
    h2.integrable_sq
  rw [halfLineInner_def, halfLineL2NormSq_def, halfLineL2NormSq_def]
  change ∫ a, reflectedLocalTime t x B ω₁ a * reflectedLocalTime u y B ω₂ a ∂saoHalfLineMeasure ≤
    (1 / 2 : ℝ) * ((∫ a, reflectedLocalTime t x B ω₁ a ^ 2 ∂saoHalfLineMeasure) +
      ∫ a, reflectedLocalTime u y B ω₂ a ^ 2 ∂saoHalfLineMeasure)
  rw [← integral_add hsq1 hsq2, ← integral_const_mul]
  exact integral_mono hmul ((hsq1.add hsq2).const_mul (1 / 2 : ℝ)) fun a ↦ by
    nlinarith [sq_nonneg (reflectedLocalTime t x B ω₁ a - reflectedLocalTime u y B ω₂ a)]

/-- Joint Borel measurability of `(x, ω) ↦ dirichletBridgeWeight t x B ω`. -/
@[fun_prop]
theorem measurable_dirichletBridgeWeight_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun q : ℝ × (Ω_B × ℝ) ↦ dirichletBridgeWeight t q.1 B q.2) :=
  (Real.measurable_exp.comp (measurable_const.mul
    (measurable_halfLineInner_reflectedLocalTime_airyPotential hB t))).mul
    ((measurable_boundaryKillWeight ⊤).comp (measurable_originBoundaryLocalTime_joint hB t))

/-- Joint Borel measurability of `(x, ω) ↦ ‖L_t^{x,x}‖₂²`. -/
@[fun_prop]
theorem measurable_halfLineL2NormSq_reflectedLocalTime_joint {Ω_B : Type*}
    [MeasurableSpace Ω_B] {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun q : ℝ × (Ω_B × ℝ) ↦ halfLineL2NormSq (reflectedLocalTime t q.1 B q.2)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have heq : (fun q : ℝ × (Ω_B × ℝ) ↦ halfLineL2NormSq (reflectedLocalTime t q.1 B q.2)) =
      fun q ↦ ‖(memLp_reflectedLocalTime t q.1 B q.2).toLp (reflectedLocalTime t q.1 B q.2)‖ ^ 2 :=
    funext fun q ↦ (norm_toLp_sq_eq_halfLineL2NormSq (memLp_reflectedLocalTime t q.1 B q.2)).symm
  rw [heq]
  exact (continuous_norm.pow 2).measurable.comp (measurable_reflectedLocalTime_toLp_joint hB t)

private lemma measurable_saoWhiteNoise_reflectedLocalTime_joint {Ω_W Ω_B : Type*}
    [MeasurableSpace Ω_W] [MeasurableSpace Ω_B] (β : ℝ) {W : ℝ≥0 → Ω_W → ℝ}
    (hW : ∀ s : ℝ≥0, Measurable (W s)) {B : ℝ≥0 → Ω_B → ℝ}
    (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦
      saoWhiteNoise β W (reflectedLocalTime t p.2.1 B p.2.2) p.1) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have heq : (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦
        saoWhiteNoise β W (reflectedLocalTime t p.2.1 B p.2.2) p.1) =
      fun p ↦ Function.uncurry (saoWhiteNoiseL2 β W)
        ((memLp_reflectedLocalTime t p.2.1 B p.2.2).toLp (reflectedLocalTime t p.2.1 B p.2.2),
          p.1) :=
    funext fun p ↦ saoWhiteNoise_of_memLp β W (memLp_reflectedLocalTime t p.2.1 B p.2.2) p.1
  rw [heq]
  exact (measurable_uncurry_saoWhiteNoiseL2 β hW).comp
    (((measurable_reflectedLocalTime_toLp_joint hB t).comp measurable_snd).prodMk measurable_fst)

private lemma lintegral_weighted_exp_halfLineL2NormSq_lt_top {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x) *
        ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
          Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
          ∂reflectedBridgeMeasure P_B) < ⊤ := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    lintegral_halfLineL2NormSq_pow_mul_exp_le hB hBm (2 * lam) (by positivity) 0
  let C_pot : ℝ := 1 + 4 * 1 * Real.sqrt (8 * Real.pi) * Real.exp (2 * (1 : ℝ) ^ 2)
  have hC_pot_pos : 0 < C_pot := by positivity
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hinner (x : ℝ) (hx : 0 < x) :
      (∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
          Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
          ∂reflectedBridgeMeasure P_B) ≤
        ENNReal.ofReal (Real.sqrt (C_pot * C₀) * Real.exp (-(1 / 2 : ℝ) * t * x)) := by
    let f : Ω_B × ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
      (Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential))
    let g : Ω_B × ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
      (Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω)))
    have hf_m : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_halfLineInner_reflectedLocalTime_airyPotential hBm t).comp
        (measurable_const.prodMk measurable_id))))
    have hg_m : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_halfLineL2NormSq_reflectedLocalTime hBm t x)))
    have hpt : ∀ ω, ENNReal.ofReal (dirichletBridgeWeight t x B ω *
        Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω))) ≤ f ω * g ω := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (dirichletBridgeWeight_le_exp t x B ω) (Real.exp_pos _).le)
    have hf2 : (∫⁻ ω, f ω ^ (2 : ℝ) ∂reflectedBridgeMeasure P_B) ≤
        ENNReal.ofReal (C_pot * Real.exp (-t * x)) := by
      have heq : ∀ ω, f ω ^ (2 : ℝ) = ENNReal.ofReal
          (Real.exp (-1 * halfLineInner (reflectedLocalTime t x B ω) airyPotential)) := fun ω ↦ by
        dsimp only [f]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; rw [← Real.exp_mul]; congr 1; ring
      simp_rw [heq]
      simpa only [neg_one_mul, C_pot] using
        lintegral_exp_neg_airyPotential_le hB hBm hBc one_pos ht ht1 hx
    have hg2 : (∫⁻ ω, g ω ^ (2 : ℝ) ∂reflectedBridgeMeasure P_B) ≤ ENNReal.ofReal C₀ := by
      have heq : ∀ ω, g ω ^ (2 : ℝ) = ENNReal.ofReal
          (halfLineL2NormSq (reflectedLocalTime t x B ω) ^ 0 *
            Real.exp ((2 * lam) * halfLineL2NormSq (reflectedLocalTime t x B ω))) := fun ω ↦ by
        dsimp only [g]
        rw [pow_zero, one_mul,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; rw [← Real.exp_mul]; congr 1; ring
      simp_rw [heq]
      have h := hC₀ ht ht1 hx
      simpa only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using h
    calc (∫⁻ ω, ENNReal.ofReal (dirichletBridgeWeight t x B ω *
            Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω)))
            ∂reflectedBridgeMeasure P_B)
        ≤ ∫⁻ ω, f ω * g ω ∂reflectedBridgeMeasure P_B := lintegral_mono hpt
      _ ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂reflectedBridgeMeasure P_B) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, g ω ^ (2 : ℝ) ∂reflectedBridgeMeasure P_B) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ h22 hf_m.aemeasurable hg_m.aemeasurable
      _ ≤ ENNReal.ofReal (C_pot * Real.exp (-t * x)) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (C_pot * C₀) * Real.exp (-(1 / 2 : ℝ) * t * x)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (by positivity)]
          congr 1
          rw [show C_pot * Real.exp (-t * x) * C₀ =
              (C_pot * C₀) * (Real.exp (-(1 / 2 : ℝ) * t * x)) ^ 2 by
            rw [sq, ← Real.exp_add, show -(1 / 2 : ℝ) * t * x + -(1 / 2 : ℝ) * t * x = -t * x by
              ring]
            ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  calc (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x) *
          ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
            Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
            ∂reflectedBridgeMeasure P_B)
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 / Real.sqrt (2 * Real.pi * t)) *
          ENNReal.ofReal (Real.sqrt (C_pot * C₀) * Real.exp (-(1 / 2 : ℝ) * t * x)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (reflectedHeatKernel_le ht x x)) (hinner x hx)
    _ = ENNReal.ofReal (2 / Real.sqrt (2 * Real.pi * t) * Real.sqrt (C_pot * C₀)) *
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x)) := by
        have hrew (x : ℝ) : ENNReal.ofReal (2 / Real.sqrt (2 * Real.pi * t)) *
            ENNReal.ofReal (Real.sqrt (C_pot * C₀) * Real.exp (-(1 / 2 : ℝ) * t * x)) =
            ENNReal.ofReal (2 / Real.sqrt (2 * Real.pi * t) * Real.sqrt (C_pot * C₀)) *
              ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring_nf
        simp_rw [hrew]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / Real.sqrt (2 * Real.pi * t) * Real.sqrt (C_pot * C₀)) *
          ENNReal.ofReal (((1 / 2 : ℝ) * t)⁻¹) := by
        rw [lintegral_Ioi_exp_neg_mul_le (by positivity)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private def fkIntegrand {Ω_W Ω_B : Type*} (β : ℝ) (W : ℝ≥0 → Ω_W → ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (t : ℝ) (ω : Ω_W) (x : ℝ) (ω_X : Ω_B × ℝ) : ℝ :=
  reflectedHeatKernel t x x * dirichletBridgeWeight t x B ω_X *
    Real.exp (-(1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω)

private lemma fkIntegrand_nonneg {Ω_W Ω_B : Type*} (β : ℝ) (W : ℝ≥0 → Ω_W → ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (t : ℝ) (ω : Ω_W) (x : ℝ) (ω_X : Ω_B × ℝ) :
    0 ≤ fkIntegrand β W B t ω x ω_X :=
  mul_nonneg (mul_nonneg (reflectedHeatKernel_nonneg t x x)
    (dirichletBridgeWeight_nonneg t x B ω_X)) (Real.exp_pos _).le

private lemma measurable_fkIntegrand {Ω_W Ω_B : Type*} [MeasurableSpace Ω_W] [MeasurableSpace Ω_B]
    (β : ℝ) {W : ℝ≥0 → Ω_W → ℝ} (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {B : ℝ≥0 → Ω_B → ℝ} (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦ fkIntegrand β W B t p.1 p.2.1 p.2.2) := by
  have hm_k : Measurable (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦ reflectedHeatKernel t p.2.1 p.2.1) :=
    measurable_uncurry_reflectedHeatKernel.comp
      (measurable_const.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  have hm_w : Measurable (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦
      dirichletBridgeWeight t p.2.1 B p.2.2) :=
    (measurable_dirichletBridgeWeight_joint hB_meas t).comp measurable_snd
  have hm_e : Measurable (fun p : Ω_W × (ℝ × (Ω_B × ℝ)) ↦
      Real.exp (-(1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t p.2.1 B p.2.2) p.1)) :=
    Real.measurable_exp.comp (measurable_const.mul
      (measurable_saoWhiteNoise_reflectedLocalTime_joint β hW_meas hB_meas t))
  exact (hm_k.mul hm_w).mul hm_e

private lemma lintegral_exp_neg_half_saoWhiteNoise {Ω_W Ω_B : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    (B : ℝ≥0 → Ω_B → ℝ) (t x : ℝ) (ω_X : Ω_B × ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
        saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω)) ∂P_W) =
      ENNReal.ofReal (Real.exp ((1 / (2 * β)) *
        halfLineL2NormSq (reflectedLocalTime t x B ω_X))) := by
  have heq := (hW.isScaledWhiteNoise_saoWhiteNoise hβ).integral_exp_neg_half_eq
    (memLp_reflectedLocalTime t x B ω_X)
  have hint : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) *
      saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω)) P_W := by
    by_contra h
    exact (Real.exp_pos _).ne' (heq.symm.trans (integral_undef h))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), heq]

private lemma lintegral_exp_neg_half_add_saoWhiteNoise {Ω_W Ω_B : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    (B : ℝ≥0 → Ω_B → ℝ) (t x y : ℝ) (ω₁ ω₂ : Ω_B × ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
        (saoWhiteNoise β W (reflectedLocalTime t x B ω₁) ω +
          saoWhiteNoise β W (reflectedLocalTime t y B ω₂) ω))) ∂P_W) =
      ENNReal.ofReal (Real.exp ((1 / (2 * β)) *
        (halfLineL2NormSq (reflectedLocalTime t x B ω₁) +
          halfLineL2NormSq (reflectedLocalTime t y B ω₂)) +
        halfLineInner (reflectedLocalTime t x B ω₁) (reflectedLocalTime t y B ω₂) / β)) := by
  have heq := (hW.isScaledWhiteNoise_saoWhiteNoise hβ).integral_exp_neg_half_add_eq
    (memLp_reflectedLocalTime t x B ω₁) (memLp_reflectedLocalTime t y B ω₂)
  have hint : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) *
      (saoWhiteNoise β W (reflectedLocalTime t x B ω₁) ω +
        saoWhiteNoise β W (reflectedLocalTime t y B ω₂) ω))) P_W := by
    by_contra h
    exact (Real.exp_pos _).ne' (heq.symm.trans (integral_undef h))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), heq]

private lemma ae_ofReal_eq_lintegral_fkIntegrand {Ω_W Ω_B : Type*}
    [MeasurableSpace Ω_W] [MeasurableSpace Ω_B] {P_W : Measure Ω_W} {P_B : Measure Ω_B}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    (hW_meas : ∀ s : ℝ≥0, Measurable (W s)) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (hB_cont : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {Z : Ω_W → ℝ}
    (hZ : ∀ᵐ ω ∂P_W, Z ω =
      ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel t x x *
        ∫ ω_X : Ω_B × ℝ,
          Real.exp (-(1 / 2 : ℝ) *
            halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
            (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B)) :
    (∀ᵐ ω ∂P_W, 0 ≤ Z ω ∧
      ENNReal.ofReal (Z ω) =
        ∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) ∧
    (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P_W) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x) *
        ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
          Real.exp ((1 / (2 * β)) * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
          ∂(reflectedBridgeMeasure P_B) := by
  have _ : IsProbabilityMeasure P_W := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hg_meas := measurable_fkIntegrand β hW_meas hB_meas t
  have hton1 :
      (∫⁻ ω, (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) ∂P_W) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x) *
          ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
            Real.exp ((1 / (2 * β)) * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
            ∂(reflectedBridgeMeasure P_B) := by
    have hm_en : Measurable (fun q : Ω_W × (ℝ × (Ω_B × ℝ)) ↦
        ENNReal.ofReal (fkIntegrand β W B t q.1 q.2.1 q.2.2)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    rw [lintegral_lintegral_swap hm_en.aemeasurable,
      lintegral_prod _ (hm_en.lintegral_prod_left').aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hrew (ω_X : Ω_B × ℝ) : (∫⁻ ω, ENNReal.ofReal (fkIntegrand β W B t ω x ω_X) ∂P_W) =
        ENNReal.ofReal (reflectedHeatKernel t x x) *
          ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
            Real.exp ((1 / (2 * β)) * halfLineL2NormSq (reflectedLocalTime t x B ω_X))) := by
      have hfac (ω : Ω_W) : ENNReal.ofReal (fkIntegrand β W B t ω x ω_X) =
          ENNReal.ofReal (reflectedHeatKernel t x x * dirichletBridgeWeight t x B ω_X) *
            ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
              saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω)) := by
        simp only [fkIntegrand, ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg t x x)
          (dirichletBridgeWeight_nonneg t x B ω_X))]
      simp_rw [hfac]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_exp_neg_half_saoWhiteNoise hβ hW B t x ω_X,
        ENNReal.ofReal_mul (reflectedHeatKernel_nonneg t x x), mul_assoc,
        ← ENNReal.ofReal_mul (dirichletBridgeWeight_nonneg t x B ω_X)]
    simp_rw [hrew]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hI₁_lt := lintegral_weighted_exp_halfLineL2NormSq_lt_top hB hB_meas hB_cont
    (by positivity : (0 : ℝ) ≤ 1 / (2 * β)) ht ht1
  have hae_fin : ∀ᵐ ω ∂P_W, (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) < ⊤ :=
    ae_lt_top ((ENNReal.measurable_ofReal.comp hg_meas).lintegral_prod_right')
      (hton1.symm ▸ hI₁_lt.ne)
  have hZ_ofReal : ∀ᵐ ω ∂P_W, 0 ≤ Z ω ∧
      ENNReal.ofReal (Z ω) = ∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B)) := by
    filter_upwards [hZ, hae_fin] with ω hZω hfinω
    have hgω_m : Measurable (fun p : ℝ × (Ω_B × ℝ) ↦ fkIntegrand β W B t ω p.1 p.2) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    have hprod_eq : (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ ω_X, ENNReal.ofReal (fkIntegrand β W B t ω x ω_X)
          ∂(reflectedBridgeMeasure P_B) :=
      lintegral_prod _ (ENNReal.measurable_ofReal.comp hgω_m).aemeasurable
    have hfin_x : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        (∫⁻ ω_X, ENNReal.ofReal (fkIntegrand β W B t ω x ω_X)
          ∂(reflectedBridgeMeasure P_B)) < ⊤ :=
      ae_lt_top ((ENNReal.measurable_ofReal.comp hgω_m).lintegral_prod_right')
        (hprod_eq ▸ hfinω.ne)
    have hinner_eq : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (reflectedHeatKernel t x x *
          ∫ ω_X, Real.exp (-(1 / 2 : ℝ) *
            halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
            (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
            boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
            ∂(reflectedBridgeMeasure P_B)) =
          ∫⁻ ω_X, ENNReal.ofReal (fkIntegrand β W B t ω x ω_X)
            ∂(reflectedBridgeMeasure P_B) := by
      filter_upwards [hfin_x] with x hxfin
      have hg_x_m : Measurable (fun ω_X ↦ fkIntegrand β W B t ω x ω_X) :=
        hgω_m.comp (measurable_const.prodMk measurable_id)
      have hint_x : Integrable (fun ω_X ↦ fkIntegrand β W B t ω x ω_X)
          (reflectedBridgeMeasure P_B) := by
        refine ⟨hg_x_m.aestronglyMeasurable, ?_⟩
        simpa [hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall (fkIntegrand_nonneg β W B t ω x))] using hxfin
      have hpt_eq : ∀ ω_X, reflectedHeatKernel t x x *
          (Real.exp (-(1 / 2 : ℝ) *
            halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
            (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
            boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)) =
          fkIntegrand β W B t ω x ω_X := fun ω_X ↦ by
        simp only [fkIntegrand, dirichletBridgeWeight]
        rw [show -(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
            (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω =
            -(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω_X) airyPotential +
            (-(1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) by ring,
          Real.exp_add]
        ring
      rw [← integral_const_mul]
      simp_rw [hpt_eq]
      exact ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall (fkIntegrand_nonneg β W B t ω x))
    have houter_nn : ∀ x, 0 ≤ reflectedHeatKernel t x x *
        ∫ ω_X, Real.exp (-(1 / 2 : ℝ) *
          halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
          (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B) := fun x ↦
      mul_nonneg (reflectedHeatKernel_nonneg t x x)
        (integral_nonneg fun ω_X ↦ mul_nonneg (Real.exp_pos _).le (boundaryKillWeight_nonneg ⊤ _))
    have houter_eq_ae : (fun x ↦ reflectedHeatKernel t x x *
        ∫ ω_X, Real.exp (-(1 / 2 : ℝ) *
          halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
          (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun x ↦ (∫⁻ ω_X, ENNReal.ofReal (fkIntegrand β W B t ω x ω_X)
          ∂(reflectedBridgeMeasure P_B)).toReal := by
      filter_upwards [hinner_eq] with x hx
      rw [← hx, ENNReal.toReal_ofReal (houter_nn x)]
    have houter_meas : AEStronglyMeasurable (fun x ↦ reflectedHeatKernel t x x *
        ∫ ω_X, Real.exp (-(1 / 2 : ℝ) *
          halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
          (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp hgω_m).lintegral_prod_right')).aestronglyMeasurable.congr
          houter_eq_ae.symm
    have houter_int : Integrable (fun x ↦ reflectedHeatKernel t x x *
        ∫ ω_X, Real.exp (-(1 / 2 : ℝ) *
          halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
          (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ⟨houter_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall houter_nn),
        lintegral_congr_ae hinner_eq, ← hprod_eq]
      exact hfinω
    refine ⟨hZω.symm ▸ integral_nonneg houter_nn, ?_⟩
    rw [hZω, ofReal_integral_eq_lintegral_ofReal houter_int (Eventually.of_forall houter_nn),
      lintegral_congr_ae hinner_eq, ← hprod_eq]
  exact ⟨hZ_ofReal, (lintegral_congr_ae (hZ_ofReal.mono fun _ h ↦ h.2)).trans hton1⟩

private lemma lintegral_prod_sq_swap {Ω_W X Y : Type*}
    [MeasurableSpace Ω_W] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω_W} [SFinite P] {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {f : Ω_W → X × Y → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ ω, (∫⁻ p, f ω p ∂(μ.prod ν)) * (∫⁻ q, f ω q ∂(μ.prod ν)) ∂P) =
      ∫⁻ x, ∫⁻ y, ∫⁻ q : Y × Y, (∫⁻ ω, f ω (x, q.1) * f ω (y, q.2) ∂P) ∂(ν.prod ν) ∂μ ∂μ := by
  let H : Ω_W → (X × Y) × (X × Y) → ℝ≥0∞ := fun ω pq ↦ f ω pq.1 * f ω pq.2
  have hH : Measurable (Function.uncurry H) :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmul (ω : Ω_W) :
      (∫⁻ p, f ω p ∂(μ.prod ν)) * (∫⁻ q, f ω q ∂(μ.prod ν)) =
        ∫⁻ pq, H ω pq ∂((μ.prod ν).prod (μ.prod ν)) :=
    (lintegral_prod_mul (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  rw [lintegral_congr hmul, lintegral_lintegral_swap hH.aemeasurable]
  have hK : Measurable (fun pq : (X × Y) × (X × Y) ↦ ∫⁻ ω, H ω pq ∂P) :=
    hH.lintegral_prod_left'
  rw [lintegral_prod _ hK.aemeasurable, lintegral_prod _ (hK.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm_x : Measurable (fun p : Y × (X × Y) ↦ ∫⁻ ω, H ω ((x, p.1), p.2) ∂P) :=
    hK.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h1 (ω₁ : Y) :
      (∫⁻ q, (∫⁻ ω, H ω ((x, ω₁), q) ∂P) ∂(μ.prod ν)) =
        ∫⁻ y, ∫⁻ ω₂, (∫⁻ ω, H ω ((x, ω₁), (y, ω₂)) ∂P) ∂ν ∂μ :=
    lintegral_prod _ (hm_x.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [lintegral_congr h1]
  have hm_swap : Measurable (fun r : Y × X ↦
      ∫⁻ ω₂, (∫⁻ ω, H ω ((x, r.1), (r.2, ω₂)) ∂P) ∂ν) :=
    (hm_x.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_swap.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hm_y : Measurable (fun q : Y × Y ↦ ∫⁻ ω, H ω ((x, q.1), (y, q.2)) ∂P) :=
    hm_x.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (lintegral_prod _ hm_y.aemeasurable).symm

private lemma lintegral_fkIntegrand_mul_whiteNoise {Ω_W Ω_B : Type*}
    [MeasurableSpace Ω_W] {P_W : Measure Ω_W}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    (B : ℝ≥0 → Ω_B → ℝ) (t x y : ℝ) (ω₁ ω₂ : Ω_B × ℝ) :
    (∫⁻ ω, ENNReal.ofReal (fkIntegrand β W B t ω x ω₁) *
        ENNReal.ofReal (fkIntegrand β W B t ω y ω₂) ∂P_W) =
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
      ENNReal.ofReal (dirichletBridgeWeight t x B ω₁ * dirichletBridgeWeight t y B ω₂ *
        Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B ω₁) +
          halfLineL2NormSq (reflectedLocalTime t y B ω₂)) +
          halfLineInner (reflectedLocalTime t x B ω₁)
            (reflectedLocalTime t y B ω₂) / β)) := by
  have hfac (ω : Ω_W) :
      ENNReal.ofReal (fkIntegrand β W B t ω x ω₁) *
        ENNReal.ofReal (fkIntegrand β W B t ω y ω₂) =
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
        (dirichletBridgeWeight t x B ω₁ * dirichletBridgeWeight t y B ω₂)) *
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
        (saoWhiteNoise β W (reflectedLocalTime t x B ω₁) ω +
          saoWhiteNoise β W (reflectedLocalTime t y B ω₂) ω))) := by
    rw [← ENNReal.ofReal_mul (fkIntegrand_nonneg β W B t ω x ω₁),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (reflectedHeatKernel_nonneg t x x)
        (reflectedHeatKernel_nonneg t y y))
        (mul_nonneg (dirichletBridgeWeight_nonneg t x B ω₁)
          (dirichletBridgeWeight_nonneg t y B ω₂)))]
    congr 1
    unfold fkIntegrand
    have hexp :
        Real.exp (-(1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω₁) ω) *
        Real.exp (-(1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t y B ω₂) ω) =
        Real.exp (-(1 / 2 : ℝ) *
          (saoWhiteNoise β W (reflectedLocalTime t x B ω₁) ω +
            saoWhiteNoise β W (reflectedLocalTime t y B ω₂) ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [lintegral_congr hfac, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_neg_half_add_saoWhiteNoise hβ hW B t x y ω₁ ω₂,
    ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg t x x)
      (reflectedHeatKernel_nonneg t y y)), mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (dirichletBridgeWeight_nonneg t x B ω₁)
      (dirichletBridgeWeight_nonneg t y B ω₂))]

private lemma lintegral_sq_fkIntegrand_eq {Ω_W Ω_B : Type*}
    [MeasurableSpace Ω_W] [MeasurableSpace Ω_B] {P_W : Measure Ω_W} {P_B : Measure Ω_B}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    (hW_meas : ∀ s : ℝ≥0, Measurable (W s)) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    (∫⁻ ω, (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) *
        (∫⁻ q, ENNReal.ofReal (fkIntegrand β W B t ω q.1 q.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) ∂P_W) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
                halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β))
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
  have _ : IsProbabilityMeasure P_W := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hf : Measurable (Function.uncurry
      (fun (ω : Ω_W) (p : ℝ × (Ω_B × ℝ)) ↦ ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp (measurable_fkIntegrand β hW_meas hB_meas t)
  have h1 := lintegral_prod_sq_swap (P := P_W) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := reflectedBridgeMeasure P_B) hf
  refine h1.trans (lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_)
  rw [← lintegral_const_mul'
    (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y))
    (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
      ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
        Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
          halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β))) ENNReal.ofReal_ne_top]
  exact lintegral_congr fun q ↦ lintegral_fkIntegrand_mul_whiteNoise hβ hW B t x y q.1 q.2

private lemma lintegral_I₂_split_and_lt_top {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (hB_cont : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    let I₁ : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x) *
      ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
        Real.exp ((1 / (2 * β)) * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
        ∂(reflectedBridgeMeasure P_B)
    let I₂ : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
        ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
              halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β))
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))
    I₂ = I₁ * I₁ + dirichletVarianceENNReal β B P_B t ∧ I₂ < ⊤ := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let f1 (lam : ℝ) : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (reflectedHeatKernel t x x) *
      ∫⁻ ω_X, ENNReal.ofReal (dirichletBridgeWeight t x B ω_X *
        Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω_X)))
        ∂(reflectedBridgeMeasure P_B)
  have hf1_meas (lam : ℝ) : Measurable (f1 lam) := by
    have hk : Measurable (fun x : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel t x x)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_id)))
    have hw : Measurable (fun q : ℝ × (Ω_B × ℝ) ↦ ENNReal.ofReal
        (dirichletBridgeWeight t q.1 B q.2 *
          Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t q.1 B q.2)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_dirichletBridgeWeight_joint hB_meas t).mul
        (Real.measurable_exp.comp
          (measurable_const.mul (measurable_halfLineL2NormSq_reflectedLocalTime_joint hB_meas t))))
    exact hk.mul hw.lintegral_prod_right'
  have hf1_prod (lam : ℝ) (x y : ℝ) :
      f1 lam x * f1 lam y =
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp (lam * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2))))
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
    have hm (z : ℝ) : Measurable (fun ω : Ω_B × ℝ ↦ ENNReal.ofReal (dirichletBridgeWeight t z B ω *
        Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t z B ω)))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_dirichletBridgeWeight_joint hB_meas t).comp
          (measurable_const.prodMk measurable_id)).mul
        (Real.measurable_exp.comp (measurable_const.mul
          (measurable_halfLineL2NormSq_reflectedLocalTime hB_meas t z))))
    dsimp only [f1]
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (reflectedHeatKernel_nonneg t x x),
      ← lintegral_prod_mul (hm x).aemeasurable (hm y).aemeasurable]
    congr 1
    refine lintegral_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _)
      (Real.exp_pos _).le), mul_add, Real.exp_add]
    congr 1; ring
  have hsq_f1 (lam : ℝ) :
      (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), f1 lam x * f1 lam y) =
        (∫⁻ x in Set.Ioi (0 : ℝ), f1 lam x) * (∫⁻ y in Set.Ioi (0 : ℝ), f1 lam y) := by
    simp_rw [lintegral_const_mul _ (hf1_meas lam)]
    exact lintegral_mul_const _ (hf1_meas lam)
  dsimp only
  constructor
  · have hinner_add (x y : ℝ) :
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
                halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β))
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
          f1 (1 / (2 * β)) x * f1 (1 / (2 * β)) y +
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
                ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
                  Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                    halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
                  (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
                    (reflectedLocalTime t y B q.2) / β) - 1))
                ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
      rw [hf1_prod (1 / (2 * β)) x y, ← mul_add]
      congr 1
      have hbase_m : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal
          (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2))))) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_dirichletBridgeWeight_joint hB_meas t).comp
              (measurable_const.prodMk measurable_fst)).mul
            ((measurable_dirichletBridgeWeight_joint hB_meas t).comp
              (measurable_const.prodMk measurable_snd))).mul
          (Real.measurable_exp.comp (measurable_const.mul
            (((measurable_halfLineL2NormSq_reflectedLocalTime hB_meas t x).comp measurable_fst).add
            ((measurable_halfLineL2NormSq_reflectedLocalTime hB_meas t y).comp measurable_snd)))))
      rw [← lintegral_add_left hbase_m]
      refine lintegral_congr fun q ↦ ?_
      have hW_nn : 0 ≤ halfLineInner (reflectedLocalTime t x B q.1)
          (reflectedLocalTime t y B q.2) / β :=
        div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
      have hA_nn : 0 ≤ dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
          Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))) :=
        mul_nonneg (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _)
          (dirichletBridgeWeight_nonneg _ _ _ _)) (Real.exp_pos _).le
      rw [← ENNReal.ofReal_add hA_nn (mul_nonneg hA_nn (by linarith [Real.one_le_exp hW_nn]))]
      congr 1; rw [Real.exp_add]; ring
    simp_rw [hinner_add, lintegral_add_left ((hf1_meas (1 / (2 * β))).const_mul _)]
    have hm_x : Measurable (fun x : ℝ ↦
        ∫⁻ y in Set.Ioi (0 : ℝ), f1 (1 / (2 * β)) x * f1 (1 / (2 * β)) y) := by
      simp_rw [lintegral_const_mul _ (hf1_meas (1 / (2 * β)))]
      exact (hf1_meas (1 / (2 * β))).mul_const _
    rw [lintegral_add_left hm_x, hsq_f1]
    rfl
  · have hJ_lt : (∫⁻ x in Set.Ioi (0 : ℝ), f1 (1 / β) x) < ⊤ :=
      lintegral_weighted_exp_halfLineL2NormSq_lt_top hB hB_meas hB_cont (by positivity) ht ht1
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hJ_lt hJ_lt)
    rw [← hsq_f1 (1 / β)]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
    rw [hf1_prod (1 / β) x y]
    refine mul_le_mul_right (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_) _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _) (dirichletBridgeWeight_nonneg _ _ _ _))
    have hcs := halfLineInner_reflectedLocalTime_le_half_sum t t x y B q.1 q.2
    have hcs' : halfLineInner (reflectedLocalTime t x B q.1)
        (reflectedLocalTime t y B q.2) / β ≤
        (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by
      calc halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β
          ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
            div_le_div_of_nonneg_right hcs hβ.le
        _ = (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by ring
    linarith [show (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
        halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
      (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
        halfLineL2NormSq (reflectedLocalTime t y B q.2)) =
      (1 / β) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
        halfLineL2NormSq (reflectedLocalTime t y B q.2)) by ring]

/-- Finiteness of `dirichletVarianceENNReal β B P_B t` for `0 < t ≤ 1`. -/
theorem dirichletVarianceENNReal_lt_top {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (hB_cont : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    dirichletVarianceENNReal β B P_B t < ⊤ := by
  obtain ⟨hsplit, hlt⟩ := lintegral_I₂_split_and_lt_top hβ hB hB_meas hB_cont ht ht1
  exact le_add_self.trans_lt (hsplit ▸ hlt)

/-- **Exact `ℝ≥0∞` Variance Representation** for any random variable `Z` satisfying the Dirichlet
(`w = ⊤`) Stochastic Airy Feynman–Kac identity `P_W`-almost surely: `Z` is square-integrable and
`variance Z P_W = (dirichletVarianceENNReal β B P_B t).toReal`. -/
theorem dirichletVariance_eq_toReal {Ω_W Ω_B : Type*} [MeasurableSpace Ω_W] [MeasurableSpace Ω_B]
    {P_W : Measure Ω_W} {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β)
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    (hB_cont : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {Z : Ω_W → ℝ}
    (hZ : ∀ᵐ ω ∂P_W, Z ω =
      ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel t x x *
        ∫ ω_X : Ω_B × ℝ,
          Real.exp (-(1 / 2 : ℝ) *
            halfLineInner (reflectedLocalTime t x B ω_X) airyPotential -
            (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime t x B ω_X) ω) *
          boundaryKillWeight ⊤ (originBoundaryLocalTime t x B ω_X)
          ∂(reflectedBridgeMeasure P_B)) :
    variance Z P_W = (dirichletVarianceENNReal β B P_B t).toReal ∧
      dirichletVarianceENNReal β B P_B t < ⊤ := by
  have _ : IsProbabilityMeasure P_W := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hZ_ofReal, hI₁_eq⟩ :=
    ae_ofReal_eq_lintegral_fkIntegrand hβ hW hW_meas hB hB_meas hB_cont ht ht1 hZ
  have hI₁_lt := lintegral_weighted_exp_halfLineL2NormSq_lt_top hB hB_meas hB_cont
    (by positivity : (0 : ℝ) ≤ 1 / (2 * β)) ht ht1
  obtain ⟨hI₂_split, hI₂_lt⟩ := lintegral_I₂_split_and_lt_top hβ hB hB_meas hB_cont ht ht1
  have hZ_ae_eq : Z =ᵐ[P_W] fun ω ↦
      (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))).toReal := by
    filter_upwards [hZ_ofReal] with ω ⟨hnn, hof⟩
    rw [← hof, ENNReal.toReal_ofReal hnn]
  have hZ_meas : AEStronglyMeasurable Z P_W := by
    have hm : Measurable (fun ω : Ω_W ↦
        (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))).toReal) :=
      ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp
          (measurable_fkIntegrand β hW_meas hB_meas t)).lintegral_prod_right')
    exact hm.aestronglyMeasurable.congr hZ_ae_eq.symm
  have hZ_int : Integrable Z P_W := by
    refine ⟨hZ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hZ_ofReal.mono fun _ h ↦ h.1), hI₁_eq]
    exact hI₁_lt
  have hsq_eq : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P_W) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) +
                halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β))
            ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) := by
    have hae_sq : (fun ω ↦ ENNReal.ofReal (Z ω ^ 2)) =ᵐ[P_W] fun ω ↦
        (∫⁻ p, ENNReal.ofReal (fkIntegrand β W B t ω p.1 p.2)
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) *
          (∫⁻ q, ENNReal.ofReal (fkIntegrand β W B t ω q.1 q.2)
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (reflectedBridgeMeasure P_B))) := by
      filter_upwards [hZ_ofReal] with ω ⟨hnn, hof⟩
      rw [sq, ENNReal.ofReal_mul hnn, hof]
    rw [lintegral_congr_ae hae_sq, lintegral_sq_fkIntegrand_eq hβ hW hW_meas hB hB_meas t]
  have hV_lt : dirichletVarianceENNReal β B P_B t < ⊤ :=
    (le_add_self).trans_lt (hI₂_split ▸ hI₂_lt)
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P_W := by
    refine ⟨hZ_meas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω)), hsq_eq]
    exact hI₂_lt
  have hZ_memLp : MemLp Z 2 P_W := (memLp_two_iff_integrable_sq hZ_meas).mpr hZ_sq_int
  have hE1 : ∫ ω, Z ω ∂P_W = (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P_W).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (hZ_ofReal.mono fun _ h ↦ h.1),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hZ_ofReal.mono fun _ h ↦ h.1))]
  have hE2 : ∫ ω, Z ω ^ 2 ∂P_W = (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P_W).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_sq_int
        (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ sq_nonneg (Z ω))]
  refine ⟨?_, hV_lt⟩
  rw [variance_eq_sub hZ_memLp]
  change (∫ ω, Z ω ^ 2 ∂P_W) - (∫ ω, Z ω ∂P_W) ^ 2 = (dirichletVarianceENNReal β B P_B t).toReal
  rw [hE2, hE1, hsq_eq, hI₁_eq, sq, ← ENNReal.toReal_mul, hI₂_split,
    ENNReal.toReal_add (ENNReal.mul_lt_top hI₁_lt hI₁_lt).ne hV_lt.ne, add_sub_cancel_left]

end VarianceRepresentation

end PaperLib.Probability
