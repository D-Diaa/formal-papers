module

public import PaperLib.Probability.StochasticAiry.FormDomain
public import PaperLib.Probability.StochasticAiry.ReflectedBridge
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Geometric.Basic
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Scaled Real White Noise on `(0, ∞)` and Dyadic Wiener–Itô Construction

Defines the predicate `IsScaledWhiteNoise β ξ P` for a centered Gaussian white noise on
`L²((0, ∞))` with covariance `(4 / β) ⟪f, g⟫`, establishes its Gaussian law and exponential
moment identities (`IsScaledWhiteNoise.hasLaw`, `IsScaledWhiteNoise.mgf`,
`IsScaledWhiteNoise.integral_exp_neg_half_eq`, `IsScaledWhiteNoise.integral_exp_neg_half_add_eq`),
introduces the smooth-core quadratic form `saoQuadraticForm`, and constructs the canonical dyadic
scaled white noise `saoWhiteNoise β W` from any standard real Brownian motion `W`.

## Main declarations

* `ProbabilityTheory.IsScaledWhiteNoise`, `ProbabilityTheory.IsScaledWhiteNoise.hasLaw`,
  `ProbabilityTheory.IsScaledWhiteNoise.mgf`,
  `ProbabilityTheory.IsScaledWhiteNoise.integral_exp_neg_half_eq`,
  `ProbabilityTheory.IsScaledWhiteNoise.integral_exp_neg_half_add_eq`,
  `ProbabilityTheory.saoQuadraticForm`: scaled real white noise predicate, exponential moments,
  and smooth-core quadratic form.
* `ProbabilityTheory.saoDyadicInterval`, `ProbabilityTheory.saoDyadicInd`,
  `ProbabilityTheory.saoDyadicProj`, `ProbabilityTheory.tendsto_saoDyadicProj`,
  `ProbabilityTheory.saoDyadicScaleIdx`: orthogonal dyadic step projections and deterministic
  stopping scales.
* `ProbabilityTheory.saoDyadicWienerSum`, `ProbabilityTheory.saoWhiteNoiseL2`,
  `ProbabilityTheory.saoWhiteNoise`, `ProbabilityTheory.saoWhiteNoise_congr_rat`,
  `ProbabilityTheory.ae_saoWhiteNoise_eq_of_ae_rat`,
  `ProbabilityTheory.measurable_uncurry_saoWhiteNoiseL2`: canonical dyadic scaled white noise,
  rational-time dependence, and joint Borel measurability.
* `ProbabilityTheory.hasLaw_saoWhiteNoiseL2`, `ProbabilityTheory.mgf_saoWhiteNoiseL2`,
  `ProbabilityTheory.variance_saoWhiteNoiseL2`, `ProbabilityTheory.covariance_saoWhiteNoiseL2`,
  `ProbabilityTheory.saoWhiteNoiseL2_eq_of_ae_tendsto_ge`,
  `ProbabilityTheory.IsBrownianReal.isScaledWhiteNoise_saoWhiteNoise`: exact Gaussian law,
  exponential moments, covariance, and `IsScaledWhiteNoise` realization.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Scaled White Noise Predicate and Core Quadratic Form -/

section ScaledWhiteNoisePredicate

/-- A scaled real white noise of Dyson index `β > 0` on `(0, ∞)` under `P`: a centered Gaussian
linear functional on square-integrable functions with covariance `(4 / β) ⟪f, g⟫_{L²((0, ∞))}`. -/
structure IsScaledWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    (ξ : (ℝ → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Strictly positive Dyson index `β > 0`. -/
  pos : 0 < β
  /-- Joint Gaussianity across all square-integrable test functions on `(0, ∞)`. -/
  isGaussianProcess :
    IsGaussianProcess (fun f : {f : ℝ → ℝ // MemLp f 2 saoHalfLineMeasure} ↦ ξ f.1) P
  /-- Invariance up to `P`-null sets under `saoHalfLineMeasure`-almost-everywhere equality. -/
  ae_congr : ∀ ⦃f g : ℝ → ℝ⦄, MemLp f 2 saoHalfLineMeasure → MemLp g 2 saoHalfLineMeasure →
    f =ᵐ[saoHalfLineMeasure] g → ξ f =ᵐ[P] ξ g
  /-- Almost-sure additivity on `L²((0, ∞))`. -/
  ae_add : ∀ ⦃f g : ℝ → ℝ⦄, MemLp f 2 saoHalfLineMeasure → MemLp g 2 saoHalfLineMeasure →
    ξ (f + g) =ᵐ[P] ξ f + ξ g
  /-- Almost-sure real homogeneity on `L²((0, ∞))`. -/
  ae_smul : ∀ (c : ℝ) ⦃f : ℝ → ℝ⦄, MemLp f 2 saoHalfLineMeasure → ξ (c • f) =ᵐ[P] c • ξ f
  /-- Centeredness `E_P[ξ(f)] = 0` for every `f ∈ L²((0, ∞))`. -/
  integral_eq_zero : ∀ ⦃f : ℝ → ℝ⦄, MemLp f 2 saoHalfLineMeasure → ∫ ω, ξ f ω ∂P = 0
  /-- Scaled isometric covariance `E_P[ξ(f) ξ(g)] = (4 / β) ∫_{(0, ∞)} f g`. -/
  integral_mul_eq : ∀ ⦃f g : ℝ → ℝ⦄, MemLp f 2 saoHalfLineMeasure →
    MemLp g 2 saoHalfLineMeasure →
    ∫ ω, ξ f ω * ξ g ω ∂P = (4 / β) * ∫ x, f x * g x ∂saoHalfLineMeasure

/-- Any space carrying an `IsScaledWhiteNoise` is a probability space. -/
theorem IsScaledWhiteNoise.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) :
    IsProbabilityMeasure P :=
  hξ.isGaussianProcess.isProbabilityMeasure

/-- Each marginal `ξ φ` (`φ ∈ L²((0, ∞))`) of an `IsScaledWhiteNoise` has a Gaussian law. -/
theorem IsScaledWhiteNoise.hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 saoHalfLineMeasure) :
    HasGaussianLaw (ξ φ) P :=
  hξ.isGaussianProcess.hasGaussianLaw_eval ⟨φ, hφ⟩

/-- Exact Gaussian law `ξ(φ) ~ N(0, (4 / β) ‖φ‖₂²)` for `φ ∈ L²((0, ∞))`. -/
theorem IsScaledWhiteNoise.hasLaw {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 saoHalfLineMeasure) :
    HasLaw (ξ φ) (gaussianReal 0 ((4 / β) * halfLineL2NormSq φ).toNNReal) P := by
  have _ := hξ.isProbabilityMeasure
  have hG : HasGaussianLaw (ξ φ) P := hξ.hasGaussianLaw hφ
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hξ.integral_eq_zero hφ,
    variance_of_integral_eq_zero hG.aemeasurable (hξ.integral_eq_zero hφ)]
  have hsq : ∫ ω, (ξ φ ω) ^ 2 ∂P = (4 / β) * halfLineL2NormSq φ := by
    simp_rw [sq]; rw [hξ.integral_mul_eq hφ hφ, halfLineL2NormSq_def]
    simp_rw [← sq]
  rw [hsq]

/-- Moment generating function `E_P[exp(θ · ξ(φ))] = exp((2 / β) θ² ‖φ‖₂²)`. -/
theorem IsScaledWhiteNoise.mgf {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 saoHalfLineMeasure) (θ : ℝ) :
    ∫ ω, Real.exp (θ * ξ φ ω) ∂P = Real.exp ((2 / β) * θ ^ 2 * halfLineL2NormSq φ) := by
  have hβ := hξ.pos
  have h := mgf_gaussianReal (hξ.hasLaw hφ) θ
  change (∫ ω, Real.exp (θ * ξ φ ω) ∂P) = _ at h
  rw [h, Real.coe_toNNReal _ (mul_nonneg (by positivity) (halfLineL2NormSq_nonneg φ))]
  congr 1; simp only [zero_mul, zero_add]; ring

/-- Exponential moment identity `E_P[exp(-(1/2) ξ(φ))] = exp((1 / (2 β)) ‖φ‖₂²)`. -/
theorem IsScaledWhiteNoise.integral_exp_neg_half_eq {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 saoHalfLineMeasure) :
    ∫ ω, Real.exp (-(1 / 2) * ξ φ ω) ∂P = Real.exp ((1 / (2 * β)) * halfLineL2NormSq φ) := by
  have hβ := hξ.pos
  rw [hξ.mgf hφ (-(1 / 2))]
  congr 1; field_simp [hβ.ne']

/-- Bilinear exponential moment identity
`E_P[exp(-(1/2)(ξ(f) + ξ(g)))] = exp((1 / (2 β))(‖f‖₂² + ‖g‖₂²) + ⟨f, g⟩ / β)`. -/
theorem IsScaledWhiteNoise.integral_exp_neg_half_add_eq {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ξ : (ℝ → ℝ) → Ω → ℝ} {P : Measure Ω} (hξ : IsScaledWhiteNoise β ξ P) {f g : ℝ → ℝ}
    (hf : MemLp f 2 saoHalfLineMeasure) (hg : MemLp g 2 saoHalfLineMeasure) :
    ∫ ω, Real.exp (-(1 / 2) * (ξ f ω + ξ g ω)) ∂P =
      Real.exp ((1 / (2 * β)) * (halfLineL2NormSq f + halfLineL2NormSq g) +
        halfLineInner f g / β) := by
  have hβ := hξ.pos
  have hae : (fun ω ↦ Real.exp (-(1 / 2) * (ξ f ω + ξ g ω))) =ᵐ[P]
      fun ω ↦ Real.exp (-(1 / 2) * ξ (f + g) ω) :=
    (hξ.ae_add hf hg).mono fun ω hω ↦ by dsimp only; rw [hω, Pi.add_apply]
  rw [integral_congr_ae hae, hξ.integral_exp_neg_half_eq (hf.add hg),
    halfLineL2NormSq_add hf hg]
  congr 1; field_simp [hβ.ne']; ring

/-- Core quadratic form `saoQuadraticForm w ξ φ ω` of the stochastic Airy operator with boundary
parameter `w : WithTop ℝ` and white noise functional `ξ : (ℝ → ℝ) → Ω → ℝ`. -/
def saoQuadraticForm {Ω : Type*} (w : WithTop ℝ) (ξ : (ℝ → ℝ) → Ω → ℝ) (φ : ℝ → ℝ)
    (ω : Ω) : ℝ :=
  (match w with | (w₀ : ℝ) => w₀ * (φ 0) ^ 2 | ⊤ => 0) +
    halfLineL2NormSq (deriv φ) + halfLineL2NormSq (fun x ↦ Real.sqrt x * φ x) +
    ξ (fun x ↦ (φ x) ^ 2) ω

/-- Definitional expansion of `ProbabilityTheory.saoQuadraticForm`. -/
theorem saoQuadraticForm_def {Ω : Type*} (w : WithTop ℝ) (ξ : (ℝ → ℝ) → Ω → ℝ) (φ : ℝ → ℝ)
    (ω : Ω) :
    saoQuadraticForm w ξ φ ω =
      (match w with | (w₀ : ℝ) => w₀ * (φ 0) ^ 2 | ⊤ => 0) +
        halfLineL2NormSq (deriv φ) + halfLineL2NormSq (fun x ↦ Real.sqrt x * φ x) +
        ξ (fun x ↦ (φ x) ^ 2) ω := by rfl

@[simp, grind =]
theorem saoQuadraticForm_coe {Ω : Type*} (w₀ : ℝ) (ξ : (ℝ → ℝ) → Ω → ℝ) (φ : ℝ → ℝ) (ω : Ω) :
    saoQuadraticForm (w₀ : WithTop ℝ) ξ φ ω =
      w₀ * (φ 0) ^ 2 + halfLineL2NormSq (deriv φ) +
        halfLineL2NormSq (fun x ↦ Real.sqrt x * φ x) + ξ (fun x ↦ (φ x) ^ 2) ω := by rfl

@[simp, grind =]
theorem saoQuadraticForm_top {Ω : Type*} (ξ : (ℝ → ℝ) → Ω → ℝ) (φ : ℝ → ℝ) (ω : Ω) :
    saoQuadraticForm ⊤ ξ φ ω =
      halfLineL2NormSq (deriv φ) + halfLineL2NormSq (fun x ↦ Real.sqrt x * φ x) +
        ξ (fun x ↦ (φ x) ^ 2) ω := by
  simp [saoQuadraticForm_def]

theorem saoQuadraticForm_coe_eq_top_of_zero {Ω : Type*} (w₀ : ℝ) (ξ : (ℝ → ℝ) → Ω → ℝ)
    {φ : ℝ → ℝ} (h0 : φ 0 = 0) (ω : Ω) :
    saoQuadraticForm (w₀ : WithTop ℝ) ξ φ ω = saoQuadraticForm ⊤ ξ φ ω := by
  simp [h0]

/-- Integral representation of `saoQuadraticForm` expanding `‖√x φ‖₂² = ∫ x in Ioi 0, x φ(x)²`. -/
theorem saoQuadraticForm_eq_setIntegral {Ω : Type*} (w : WithTop ℝ) (ξ : (ℝ → ℝ) → Ω → ℝ)
    (φ : ℝ → ℝ) (ω : Ω) :
    saoQuadraticForm w ξ φ ω =
      (match w with | (w₀ : ℝ) => w₀ * (φ 0) ^ 2 | ⊤ => 0) +
        (∫ x in Set.Ioi (0 : ℝ), (deriv φ x) ^ 2) +
        (∫ x in Set.Ioi (0 : ℝ), x * (φ x) ^ 2) + ξ (fun x ↦ (φ x) ^ 2) ω := by
  rw [saoQuadraticForm_def, halfLineL2NormSq_def, halfLineL2NormSq_def]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [mul_pow, Real.sq_sqrt hx.le]

end ScaledWhiteNoisePredicate

/-! ### 2. Dyadic Step Projections and Deterministic Stopping Scales -/

section DyadicProjections

private def dyadicNNReal (n j : ℕ) : ℝ≥0 := (((j : ℚ) / (2 : ℚ) ^ n : ℝ)).toNNReal

private lemma coe_dyadicNNReal (n j : ℕ) : (dyadicNNReal n j : ℝ) = (j : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  dsimp only [dyadicNNReal]
  have hnn : (0 : ℝ) ≤ ((j : ℚ) / (2 : ℚ) ^ n : ℝ) := by positivity
  rw [Real.coe_toNNReal _ hnn]
  push_cast
  rw [div_eq_mul_inv, inv_pow]

private lemma dyadicNNReal_le (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadicNNReal n i ≤ dyadicNNReal n j := by
  rw [← NNReal.coe_le_coe, coe_dyadicNNReal, coe_dyadicNNReal]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)

private lemma coe_dyadicNNReal_succ_sub (n j : ℕ) :
    (dyadicNNReal n (j + 1) : ℝ) - (dyadicNNReal n j : ℝ) = (2 : ℝ)⁻¹ ^ n := by
  rw [coe_dyadicNNReal, coe_dyadicNNReal, Nat.cast_add, Nat.cast_one]; ring

private lemma two_pow_sub_mul_inv_pow {m n : ℕ} (hmn : m ≤ n) :
    (2 : ℝ) ^ (n - m) * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ m := by
  have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hne1 : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [inv_pow, inv_pow, h2]; field_simp [hne1, hne2]

private lemma dyadicNNReal_mul_pow {m n : ℕ} (hmn : m ≤ n) (i : ℕ) :
    dyadicNNReal n (i * 2 ^ (n - m)) = dyadicNNReal m i := by
  ext; rw [coe_dyadicNNReal, coe_dyadicNNReal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, two_pow_sub_mul_inv_pow hmn]

/-- Half-open dyadic interval `(j 2⁻ⁿ, (j + 1) 2⁻ⁿ]`. -/
abbrev saoDyadicInterval (n j : ℕ) : Set ℝ :=
  Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)

/-- Definitional expansion of `ProbabilityTheory.saoDyadicInterval`. -/
theorem saoDyadicInterval_def (n j : ℕ) :
    saoDyadicInterval n j =
      Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) := by rfl

private lemma saoDyadicInterval_subset_Ioi (n j : ℕ) :
    saoDyadicInterval n j ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_le_of_lt (by positivity) hx.1

private lemma disjoint_saoDyadicInterval (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (saoDyadicInterval n i) (saoDyadicInterval n j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun _ hx1 hx2 ↦ ?_
  have hle : ((i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n ≤ (j : ℝ) * (2 : ℝ)⁻¹ ^ n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
  linarith [hx1.2, hx2.1]

private abbrev indIoc (a b : ℝ) : SAOHalfLineL2 :=
  indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top a b) (1 : ℝ)

private lemma indIoc_append {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    indIoc a c = indIoc a b + indIoc b c := by
  have hd : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hu := indicatorConstLp_disjoint_union (μ := saoHalfLineMeasure) (p := 2)
    measurableSet_Ioc measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top a b)
    (saoHalfLineMeasure_Ioc_ne_top b c) hd (1 : ℝ)
  rw [← hu]; simp_rw [Ioc_union_Ioc_eq_Ioc hab hbc]

private lemma norm_indIoc_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖indIoc a b‖ ≤ Real.sqrt (b - a) := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (fun _ (hx : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha hx.1), Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Indicator in `L²((0, ∞))` of the dyadic interval `(j 2⁻ⁿ, (j + 1) 2⁻ⁿ]`. -/
def saoDyadicInd (n j : ℕ) : SAOHalfLineL2 :=
  indIoc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)

/-- Definitional expansion of `ProbabilityTheory.saoDyadicInd`. -/
theorem saoDyadicInd_def (n j : ℕ) :
    saoDyadicInd n j = indicatorConstLp 2 (s := saoDyadicInterval n j) measurableSet_Ioc
      (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ) := by rfl

/-- Pairing `⟪saoDyadicInd n j, g⟫` equals the integral of `g` over `saoDyadicInterval n j`. -/
theorem inner_saoDyadicInd_eq_setIntegral (n j : ℕ) (g : SAOHalfLineL2) :
    ⟪saoDyadicInd n j, g⟫_ℝ = ∫ x in saoDyadicInterval n j, (g : ℝ → ℝ) x := by
  rw [saoDyadicInd_def, L2.inner_def]
  calc ∫ x, ⟪indicatorConstLp 2 (s := saoDyadicInterval n j) measurableSet_Ioc
        (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ) x, g x⟫_ℝ ∂saoHalfLineMeasure
      = ∫ x, (saoDyadicInterval n j).indicator (fun y ↦ g y) x ∂saoHalfLineMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2)
          (s := saoDyadicInterval n j) (hs := measurableSet_Ioc)
          (hμs := saoHalfLineMeasure_Ioc_ne_top _ _) (c := (1 : ℝ))] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx]
        by_cases hm : x ∈ saoDyadicInterval n j <;> simp [hm]
    _ = ∫ x in saoDyadicInterval n j, (g : ℝ → ℝ) x := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (saoDyadicInterval_subset_Ioi n j)]

private lemma inner_saoDyadicInd_self (n j : ℕ) :
    ⟪saoDyadicInd n j, saoDyadicInd n j⟫_ℝ = (2 : ℝ)⁻¹ ^ n := by
  rw [real_inner_self_eq_norm_sq, saoDyadicInd_def,
    norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), measureReal_def, saoDyadicInterval_def,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (saoDyadicInterval_subset_Ioi n j),
    Real.volume_Ioc, show ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n - (j : ℝ) * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n
      by ring, ENNReal.toReal_ofReal (by positivity)]

private lemma inner_saoDyadicInd_of_ne (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    ⟪saoDyadicInd n i, saoDyadicInd n j⟫_ℝ = 0 := by
  rw [inner_saoDyadicInd_eq_setIntegral]
  have hae : (saoDyadicInd n j : ℝ → ℝ) =ᵐ[volume.restrict (saoDyadicInterval n i)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (saoDyadicInterval_subset_Ioi n i)
      (indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := saoDyadicInterval n j)
        (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top _ _) (c := (1 : ℝ))),
      ae_restrict_mem measurableSet_Ioc] with x hx hxi
    rw [saoDyadicInd_def, hx, Pi.zero_apply, Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_saoDyadicInterval n hij) hxi)]
  exact (integral_congr_ae hae).trans (by simp)

private lemma sum_Ico_saoDyadicInd_eq (n p q : ℕ) (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, saoDyadicInd n j =
      indIoc ((p : ℝ) * (2 : ℝ)⁻¹ ^ n) ((q : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq; clear hpq
  induction d with
  | zero => simp [indIoc, indicatorConstLp_empty]
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p d), ih, saoDyadicInd]
    have h1 : (p : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ ((p + d : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right p d) (by positivity)
    have h2 : ((p + d : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ (((p + d : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc : (((p + d + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ n =
        (((p + d : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by push_cast; rfl
    rw [hc, ← indIoc_append h1 h2]

private lemma saoDyadicInd_eq_sum_of_le {m n : ℕ} (hmn : m ≤ n) (i : ℕ) :
    saoDyadicInd m i =
      ∑ j ∈ Finset.Ico (i * 2 ^ (n - m)) ((i + 1) * 2 ^ (n - m)), saoDyadicInd n j := by
  rw [sum_Ico_saoDyadicInd_eq n _ _ (Nat.mul_le_mul_right _ (Nat.le_succ i)), saoDyadicInd]
  have h1 : (((i * 2 ^ (n - m) : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ n = (i : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    push_cast; rw [mul_assoc, two_pow_sub_mul_inv_pow hmn]
  have h2 : ((((i + 1) * 2 ^ (n - m) : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ n =
      ((i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
    push_cast; rw [mul_assoc, two_pow_sub_mul_inv_pow hmn]
  simp_rw [h1, h2]

/-- Orthogonal dyadic step-function projection `S_n : L²((0, ∞)) →L[ℝ] L²((0, ∞))` onto step
functions supported on `(0, 2ⁿ]` with mesh `2⁻ⁿ`. -/
def saoDyadicProj (n : ℕ) : SAOHalfLineL2 →L[ℝ] SAOHalfLineL2 :=
  ∑ j ∈ Finset.range (4 ^ n),
    ((2 : ℝ) ^ n) • (innerSL ℝ (saoDyadicInd n j)).smulRight (saoDyadicInd n j)

theorem saoDyadicProj_apply (n : ℕ) (g : SAOHalfLineL2) :
    saoDyadicProj n g =
      ∑ j ∈ Finset.range (4 ^ n), ((2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ) • saoDyadicInd n j := by
  simp only [saoDyadicProj, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

private lemma inner_saoDyadicProj (n : ℕ) (f g : SAOHalfLineL2) :
    ⟪saoDyadicProj n f, g⟫_ℝ =
      ∑ j ∈ Finset.range (4 ^ n),
        (2 : ℝ) ^ n * ⟪saoDyadicInd n j, f⟫_ℝ * ⟪saoDyadicInd n j, g⟫_ℝ := by
  rw [saoDyadicProj_apply, sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, mul_assoc]

private lemma saoDyadicProj_symm (n : ℕ) (f g : SAOHalfLineL2) :
    ⟪saoDyadicProj n f, g⟫_ℝ = ⟪f, saoDyadicProj n g⟫_ℝ := by
  rw [inner_saoDyadicProj, real_inner_comm (saoDyadicProj n g) f, inner_saoDyadicProj]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma saoDyadicProj_saoDyadicInd (n j : ℕ) :
    saoDyadicProj n (saoDyadicInd n j) = if j < 4 ^ n then saoDyadicInd n j else 0 := by
  rw [saoDyadicProj_apply]
  by_cases hj : j < 4 ^ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single j]
    · rw [inner_saoDyadicInd_self, inv_pow, mul_inv_cancel₀ (by positivity), one_smul]
    · intro k _ hkj; rw [inner_saoDyadicInd_of_ne n hkj, mul_zero, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := fun h ↦ hj (h ▸ Finset.mem_range.mp hk)
    rw [inner_saoDyadicInd_of_ne n hkj, mul_zero, zero_smul]

private lemma saoDyadicProj_idem (n : ℕ) (g : SAOHalfLineL2) :
    saoDyadicProj n (saoDyadicProj n g) = saoDyadicProj n g := by
  have h1 : saoDyadicProj n (saoDyadicProj n g) =
      ∑ j ∈ Finset.range (4 ^ n), ((2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ) •
        saoDyadicProj n (saoDyadicInd n j) := by
    conv_lhs => rw [saoDyadicProj_apply n g]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  rw [h1, saoDyadicProj_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [saoDyadicProj_saoDyadicInd, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h]

private lemma norm_saoDyadicProj_sq (n : ℕ) (g : SAOHalfLineL2) :
    ‖saoDyadicProj n g‖ ^ 2 =
      ∑ j ∈ Finset.range (4 ^ n), (2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, saoDyadicProj_symm, saoDyadicProj_idem,
    real_inner_comm (saoDyadicProj n g) g, inner_saoDyadicProj]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pythagoras_saoDyadicProj (n : ℕ) (g : SAOHalfLineL2) :
    ‖g - saoDyadicProj n g‖ ^ 2 + ‖saoDyadicProj n g‖ ^ 2 = ‖g‖ ^ 2 := by
  have ho : ⟪g - saoDyadicProj n g, saoDyadicProj n g⟫_ℝ = 0 := by
    rw [inner_sub_left, saoDyadicProj_symm n g (saoDyadicProj n g), saoDyadicProj_idem, sub_self]
  have h := norm_add_sq_real (g - saoDyadicProj n g) (saoDyadicProj n g)
  rw [sub_add_cancel, ho, mul_zero, add_zero] at h; exact h.symm

private lemma norm_saoDyadicProj_le (n : ℕ) (g : SAOHalfLineL2) :
    ‖saoDyadicProj n g‖ ≤ ‖g‖ := by
  have hnn : 0 ≤ ‖g - saoDyadicProj n g‖ ^ 2 := sq_nonneg _
  have hpyth := pythagoras_saoDyadicProj n g
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg g)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For every `g ∈ L²((0, ∞))`, `saoDyadicProj n g → g` in `L²((0, ∞))` as `n → ∞`. -/
theorem tendsto_saoDyadicProj (g : SAOHalfLineL2) :
    Tendsto (fun n ↦ saoDyadicProj n g) atTop (𝓝 g) := by
  let M : Submodule ℝ SAOHalfLineL2 :=
    { carrier := {f | Tendsto (fun n ↦ saoDyadicProj n f) atTop (𝓝 f)}
      add_mem' := fun {a b} ha hb ↦ by change Tendsto _ _ _; simpa only [map_add] using ha.add hb
      zero_mem' := by change Tendsto _ _ _; simpa only [map_zero] using tendsto_const_nhds
      smul_mem' := fun c {a} ha ↦ by
        change Tendsto _ _ _; simpa only [map_smul] using ha.const_smul c }
  have hM_closed : IsClosed (M : Set SAOHalfLineL2) := by
    refine isClosed_of_closure_subset fun f hf ↦ ?_
    rw [Metric.mem_closure_iff] at hf; change Tendsto _ _ _; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨h, hhM, hdist⟩ := hf (ε / 3) (by positivity); rw [dist_eq_norm] at hdist
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhM (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    have hnh : ‖h - saoDyadicProj n h‖ < ε / 3 := by
      simpa only [dist_comm, dist_eq_norm] using hN n hn
    have hsub : f - saoDyadicProj n f =
        (f - h) + (h - saoDyadicProj n h) + saoDyadicProj n (h - f) := by rw [map_sub]; abel
    have htri : ‖f - saoDyadicProj n f‖ ≤
        ‖f - h‖ + ‖h - saoDyadicProj n h‖ + ‖saoDyadicProj n (h - f)‖ := by
      rw [hsub]
      linarith [norm_add_le ((f - h) + (h - saoDyadicProj n h)) (saoDyadicProj n (h - f)),
        norm_add_le (f - h) (h - saoDyadicProj n h)]
    linarith [(norm_saoDyadicProj_le n (h - f)).trans_eq (norm_sub_rev h f)]
  have hind_mem (m i : ℕ) (hi : i < 4 ^ m) : saoDyadicInd m i ∈ M := by
    change Tendsto (fun n ↦ saoDyadicProj n (saoDyadicInd m i)) atTop (𝓝 (saoDyadicInd m i))
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hmn ↦ ?_
    rw [saoDyadicInd_eq_sum_of_le hmn i, map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 4 ^ n := (Finset.mem_Ico.mp hj).2.trans_le <|
      calc (i + 1) * 2 ^ (n - m) ≤ 4 ^ m * 4 ^ (n - m) :=
            Nat.mul_le_mul (Nat.succ_le_of_lt hi) (Nat.pow_le_pow_left (by norm_num) _)
        _ = 4 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [saoDyadicProj_saoDyadicInd, ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h]
  have hind0 (c : ℝ) (hc : 0 < c) : indIoc 0 c ∈ M := by
    change indIoc 0 c ∈ (M : Set SAOHalfLineL2)
    rw [← hM_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ))
      one_lt_two) c).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
      (ε ^ 2) (sq_pos_of_pos hε)
    let m := max N₁ N₂
    have hc_le : c ≤ (2 : ℝ) ^ m := hN₁ m (le_max_left _ _)
    let q : ℕ := ⌊c * (2 : ℝ) ^ m⌋₊
    have hq_le : q ≤ 4 ^ m := Nat.floor_le_of_le <| by
      rw [Nat.cast_pow, Nat.cast_ofNat,
        show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right hc_le (by positivity)
    let v := ∑ i ∈ Finset.Ico 0 q, saoDyadicInd m i
    refine ⟨v, M.sum_mem fun i hi ↦ hind_mem m i ((Finset.mem_Ico.mp hi).2.trans_le hq_le), ?_⟩
    have hqc : (q : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ c := by
      have h := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ c * (2 : ℝ) ^ m))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one] at h
    have hdiff : indIoc 0 c - v = indIoc ((q : ℝ) * (2 : ℝ)⁻¹ ^ m) c := by
      dsimp only [v]; rw [sum_Ico_saoDyadicInd_eq m 0 q (Nat.zero_le q), Nat.cast_zero, zero_mul,
        indIoc_append (by positivity) hqc, add_sub_cancel_left]
    have hcq_le : c - (q : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ m := by
      have hlt := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (c * (2 : ℝ) ^ m))
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)
      rw [sub_mul, one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
        mul_one] at hlt
      linarith
    rw [dist_eq_norm, hdiff, ← Real.sqrt_sq hε.le]
    refine (norm_indIoc_le (by positivity) hqc).trans_lt (Real.sqrt_lt_sqrt (sub_nonneg.mpr hqc) ?_)
    exact hcq_le.trans_lt (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ m)]
        using hN₂ m (le_max_right _ _))
  suffices htop : M = ⊤ by exact show g ∈ M by rw [htop]; trivial
  apply top_unique; rw [← dense_span_indicatorConstLp_Ioc_pos]
  refine Submodule.topologicalClosure_minimal _ ?_ hM_closed; rw [Submodule.span_le]
  rintro _ ⟨a, b, ha, hab, rfl⟩
  have hsplit : indIoc a b = indIoc 0 b - indIoc 0 a := by
    rw [indIoc_append ha.le hab.le, add_sub_cancel_left]
  change indIoc a b ∈ M; rw [hsplit]; exact M.sub_mem (hind0 b (ha.trans hab)) (hind0 a ha)

private def saoDyadicScaleSet (k : ℕ) (g : SAOHalfLineL2) : Set ℕ :=
  {n : ℕ | ‖g - saoDyadicProj n g‖ ^ 2 ≤ (8 : ℝ)⁻¹ ^ k}

private lemma nonempty_saoDyadicScaleSet (k : ℕ) (g : SAOHalfLineL2) :
    (saoDyadicScaleSet k g).Nonempty := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_saoDyadicProj g)
    (Real.sqrt ((8 : ℝ)⁻¹ ^ k)) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨N, ?_⟩; change ‖g - saoDyadicProj N g‖ ^ 2 ≤ (8 : ℝ)⁻¹ ^ k
  have h := hN N le_rfl; rw [dist_comm, dist_eq_norm] at h
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ (8 : ℝ)⁻¹ ^ k)]
    using pow_le_pow_left₀ (norm_nonneg _) h.le 2

/-- Deterministic dyadic stopping scale `N_k(g) := inf {n : ℕ | ‖g - S_n g‖₂² ≤ 8⁻ᵏ}`. -/
def saoDyadicScaleIdx (k : ℕ) (g : SAOHalfLineL2) : ℕ := sInf (saoDyadicScaleSet k g)

/-- Definitional expansion of `ProbabilityTheory.saoDyadicScaleIdx`. -/
theorem saoDyadicScaleIdx_def (k : ℕ) (g : SAOHalfLineL2) :
    saoDyadicScaleIdx k g = sInf {n : ℕ | ‖g - saoDyadicProj n g‖ ^ 2 ≤ (8 : ℝ)⁻¹ ^ k} := by rfl

/-- At `n = saoDyadicScaleIdx k g`, the squared `L²` projection error is at most `8⁻ᵏ`. -/
theorem norm_sub_saoDyadicProj_saoDyadicScaleIdx_sq_le (k : ℕ) (g : SAOHalfLineL2) :
    ‖g - saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2 ≤ (8 : ℝ)⁻¹ ^ k :=
  Nat.sInf_mem (nonempty_saoDyadicScaleSet k g)

/-- `saoDyadicScaleIdx` is nondecreasing in `k`. -/
theorem monotone_saoDyadicScaleIdx (g : SAOHalfLineL2) :
    Monotone fun k ↦ saoDyadicScaleIdx k g := fun _ k₂ hk ↦
  Nat.sInf_le ((norm_sub_saoDyadicProj_saoDyadicScaleIdx_sq_le k₂ g).trans
    (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 8⁻¹) (by norm_num) hk))

/-- For each `k : ℕ`, `g ↦ saoDyadicScaleIdx k g` is Borel measurable on `SAOHalfLineL2`. -/
theorem measurable_saoDyadicScaleIdx (k : ℕ) :
    Measurable[borel SAOHalfLineL2] (saoDyadicScaleIdx k) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  refine measurable_to_countable' fun m ↦ ?_
  have hset_meas (n : ℕ) : MeasurableSet {g : SAOHalfLineL2 | n ∈ saoDyadicScaleSet k g} :=
    measurableSet_le
      (((continuous_norm.comp (continuous_id.sub (saoDyadicProj n).continuous)).pow 2).measurable)
      measurable_const
  have heq : saoDyadicScaleIdx k ⁻¹' {m} =
      {g | m ∈ saoDyadicScaleSet k g} ∩ ⋂ j < m, {g | j ∈ saoDyadicScaleSet k g}ᶜ := by
    ext g
    simp only [mem_preimage, mem_singleton_iff, saoDyadicScaleIdx, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h ▸ ⟨Nat.sInf_mem (nonempty_saoDyadicScaleSet k g),
        fun _ hj hjmem ↦ not_le.mpr hj (Nat.sInf_le hjmem)⟩,
      fun ⟨hm, hlt⟩ ↦ le_antisymm (Nat.sInf_le hm) (le_of_not_gt fun h ↦
        hlt _ h (Nat.sInf_mem (nonempty_saoDyadicScaleSet k g)))⟩
  rw [heq]
  exact (hset_meas m).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦
    (hset_meas j).compl)

end DyadicProjections

/-! ### 3. Canonical Dyadic White Noise on `L²((0, ∞))` -/

section DyadicWhiteNoise

/-- Dyadic Wiener–Itô step sum `I_W^{(n)}(g)(ω)` at scale `n : ℕ`. -/
def saoDyadicWienerSum {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (g : SAOHalfLineL2) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (4 ^ n),
    (2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ *
      (W (dyadicNNReal n (j + 1)) ω - W (dyadicNNReal n j) ω)

theorem saoDyadicWienerSum_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (g : SAOHalfLineL2)
    (ω : Ω) :
    saoDyadicWienerSum W n g ω =
      ∑ j ∈ Finset.range (4 ^ n),
        (2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ *
          (W (((j + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n : ℝ).toNNReal ω -
            W ((j : ℚ) / (2 : ℚ) ^ n : ℝ).toNNReal ω) := by
  simp [saoDyadicWienerSum, dyadicNNReal]

@[simp]
theorem saoDyadicWienerSum_zero_right {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    saoDyadicWienerSum W n 0 ω = 0 := by simp [saoDyadicWienerSum]

@[simp]
theorem saoDyadicWienerSum_zero_process {Ω : Type*} (n : ℕ) (g : SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum (0 : ℝ≥0 → Ω → ℝ) n g ω = 0 := by simp [saoDyadicWienerSum]

private lemma saoDyadicWienerSum_add {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (f g : SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum W n (f + g) ω =
      saoDyadicWienerSum W n f ω + saoDyadicWienerSum W n g ω := by
  simp only [saoDyadicWienerSum, inner_add_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma saoDyadicWienerSum_sub {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (f g : SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum W n (f - g) ω =
      saoDyadicWienerSum W n f ω - saoDyadicWienerSum W n g ω := by
  simp only [saoDyadicWienerSum, inner_sub_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma saoDyadicWienerSum_smul {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (c : ℝ)
    (g : SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum W n (c • g) ω = c * saoDyadicWienerSum W n g ω := by
  simp only [saoDyadicWienerSum, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma saoDyadicWienerSum_saoDyadicInd {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {n j : ℕ}
    (hj : j < 4 ^ n) (ω : Ω) :
    saoDyadicWienerSum W n (saoDyadicInd n j) ω =
      W (dyadicNNReal n (j + 1)) ω - W (dyadicNNReal n j) ω := by
  rw [saoDyadicWienerSum, Finset.sum_eq_single j]
  · rw [inner_saoDyadicInd_self, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  · intro i _ hij; rw [inner_saoDyadicInd_of_ne n hij, mul_zero, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim

private lemma saoDyadicWienerSum_finset_sum {Ω ι : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (s : Finset ι) (f : ι → SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum W n (∑ i ∈ s, f i) ω = ∑ i ∈ s, saoDyadicWienerSum W n (f i) ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, saoDyadicWienerSum_add, ih, Finset.sum_cons]

private lemma saoDyadicWienerSum_eq_comp_proj_of_le {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (f : SAOHalfLineL2) (ω : Ω) :
    saoDyadicWienerSum W m f ω = saoDyadicWienerSum W n (saoDyadicProj m f) ω := by
  rw [saoDyadicProj_apply, saoDyadicWienerSum_finset_sum, saoDyadicWienerSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [saoDyadicWienerSum_smul, saoDyadicInd_eq_sum_of_le hmn i, saoDyadicWienerSum_finset_sum]
  congr 1
  calc W (dyadicNNReal m (i + 1)) ω - W (dyadicNNReal m i) ω
      = W (dyadicNNReal n ((i + 1) * 2 ^ (n - m))) ω -
          W (dyadicNNReal n (i * 2 ^ (n - m))) ω := by
        rw [dyadicNNReal_mul_pow hmn (i + 1), dyadicNNReal_mul_pow hmn i]
    _ = ∑ j ∈ Finset.Ico (i * 2 ^ (n - m)) ((i + 1) * 2 ^ (n - m)),
          (W (dyadicNNReal n (j + 1)) ω - W (dyadicNNReal n j) ω) :=
        (Finset.sum_Ico_sub (fun j ↦ W (dyadicNNReal n j) ω)
          (Nat.mul_le_mul_right _ (Nat.le_succ i))).symm
    _ = ∑ j ∈ Finset.Ico (i * 2 ^ (n - m)) ((i + 1) * 2 ^ (n - m)),
          saoDyadicWienerSum W n (saoDyadicInd n j) ω := by
        refine Finset.sum_congr rfl fun j hj ↦ (saoDyadicWienerSum_saoDyadicInd W ?_ ω).symm
        calc j < (i + 1) * 2 ^ (n - m) := (Finset.mem_Ico.mp hj).2
          _ ≤ 4 ^ m * 4 ^ (n - m) :=
            Nat.mul_le_mul (Nat.succ_le_of_lt hi') (Nat.pow_le_pow_left (by norm_num) _)
          _ = 4 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]

/-- Canonical pathwise dyadic scaled white noise `ξ_{β, W}(g)(ω)` on `SAOHalfLineL2`. -/
def saoWhiteNoiseL2 {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : SAOHalfLineL2) (ω : Ω) : ℝ :=
  @ite ℝ (0 < β ∧ CauchySeq (fun k ↦ saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω))
    (Classical.propDecidable _)
    ((2 / Real.sqrt β) * EReal.toReal (Filter.liminf
      (fun k ↦ ((saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω : ℝ) : EReal)) atTop)) 0

/-- Definitional expansion of `ProbabilityTheory.saoWhiteNoiseL2`. -/
theorem saoWhiteNoiseL2_def {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : SAOHalfLineL2) (ω : Ω) :
    saoWhiteNoiseL2 β W g ω =
      @ite ℝ (0 < β ∧ CauchySeq (fun k ↦ saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω))
        (Classical.propDecidable _)
        ((2 / Real.sqrt β) * EReal.toReal (Filter.liminf
          (fun k ↦ ((saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω : ℝ) : EReal)) atTop))
        0 := by rfl

/-- Canonical dyadic scaled white noise `saoWhiteNoise β W f ω` on functions `f : ℝ → ℝ`
(returning `0` when `f` is not in `L²((0, ∞))`). -/
def saoWhiteNoise {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  @dite ℝ (MemLp f 2 saoHalfLineMeasure) (Classical.propDecidable _)
    (fun hf ↦ saoWhiteNoiseL2 β W (hf.toLp f) ω) (fun _ ↦ 0)

/-- Definitional expansion of `ProbabilityTheory.saoWhiteNoise`. -/
theorem saoWhiteNoise_def {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    saoWhiteNoise β W f ω =
      @dite ℝ (MemLp f 2 saoHalfLineMeasure) (Classical.propDecidable _)
        (fun hf ↦ saoWhiteNoiseL2 β W (hf.toLp f) ω) (fun _ ↦ 0) := by rfl

theorem saoWhiteNoise_of_memLp {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 saoHalfLineMeasure) (ω : Ω) :
    saoWhiteNoise β W f ω = saoWhiteNoiseL2 β W (hf.toLp f) ω := by simp [saoWhiteNoise_def, hf]

private lemma saoWhiteNoiseL2_eq_of_tendsto {Ω : Type*} {β : ℝ} (hβ : 0 < β)
    {W : ℝ≥0 → Ω → ℝ} {g : SAOHalfLineL2} {ω : Ω} {L : ℝ}
    (htend : Tendsto (fun k ↦ saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω) atTop (𝓝 L)) :
    saoWhiteNoiseL2 β W g ω = (2 / Real.sqrt β) * L := by
  rw [saoWhiteNoiseL2_def]; split_ifs with hcond
  · have htE : Tendsto (fun k ↦ ((saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω : ℝ) : EReal))
        atTop (𝓝 (L : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp htend
    rw [htE.liminf_eq, EReal.toReal_coe]
  · exact absurd ⟨hβ, htend.cauchySeq⟩ hcond

@[simp, grind =]
theorem saoWhiteNoiseL2_zero_right {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoWhiteNoiseL2 β W 0 ω = 0 := by
  by_cases hβ : 0 < β
  · simpa using saoWhiteNoiseL2_eq_of_tendsto hβ (L := 0) (by simp)
  · simp [saoWhiteNoiseL2_def, hβ]

@[simp, grind =]
theorem saoWhiteNoise_zero_right {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoWhiteNoise β W 0 ω = 0 := by
  rw [saoWhiteNoise_of_memLp β W MemLp.zero ω, MemLp.toLp_zero, saoWhiteNoiseL2_zero_right]

@[simp, grind =]
theorem saoWhiteNoiseL2_zero_process {Ω : Type*} (β : ℝ) (g : SAOHalfLineL2) (ω : Ω) :
    saoWhiteNoiseL2 β (0 : ℝ≥0 → Ω → ℝ) g ω = 0 := by
  by_cases hβ : 0 < β
  · simpa using saoWhiteNoiseL2_eq_of_tendsto hβ (L := 0) (by simp)
  · simp [saoWhiteNoiseL2_def, hβ]

@[simp, grind =]
theorem saoWhiteNoise_zero_process {Ω : Type*} (β : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    saoWhiteNoise β (0 : ℝ≥0 → Ω → ℝ) f ω = 0 := by rw [saoWhiteNoise_def]; split_ifs <;> simp

/-- `saoWhiteNoiseL2` depends on `W` only at nonnegative rational times. -/
theorem saoWhiteNoiseL2_congr_rat {Ω : Type*} (β : ℝ) {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (g : SAOHalfLineL2) {ω : Ω}
    (h : ∀ q : ℚ, 0 ≤ q → W₁ (q : ℝ).toNNReal ω = W₂ (q : ℝ).toNNReal ω) :
    saoWhiteNoiseL2 β W₁ g ω = saoWhiteNoiseL2 β W₂ g ω := by
  have hsum (k : ℕ) : saoDyadicWienerSum W₁ (saoDyadicScaleIdx k g) g ω =
      saoDyadicWienerSum W₂ (saoDyadicScaleIdx k g) g ω := by
    dsimp only [saoDyadicWienerSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := h (((j + 1 : ℕ) : ℚ) / (2 : ℚ) ^ saoDyadicScaleIdx k g) (by positivity)
    have h2 := h ((j : ℚ) / (2 : ℚ) ^ saoDyadicScaleIdx k g) (by positivity)
    change _ * (W₁ (dyadicNNReal (saoDyadicScaleIdx k g) (j + 1)) ω -
        W₁ (dyadicNNReal (saoDyadicScaleIdx k g) j) ω) =
      _ * (W₂ (dyadicNNReal (saoDyadicScaleIdx k g) (j + 1)) ω -
        W₂ (dyadicNNReal (saoDyadicScaleIdx k g) j) ω)
    rw [dyadicNNReal, dyadicNNReal] at *; push_cast at h1 h2 ⊢; rw [h1, h2]
  have hfnE : (fun k ↦ ((saoDyadicWienerSum W₁ (saoDyadicScaleIdx k g) g ω : ℝ) : EReal)) =
      fun k ↦ ((saoDyadicWienerSum W₂ (saoDyadicScaleIdx k g) g ω : ℝ) : EReal) :=
    funext fun k ↦ congrArg _ (hsum k)
  rw [saoWhiteNoiseL2_def, saoWhiteNoiseL2_def, funext hsum, hfnE]

/-- `saoWhiteNoise` depends on `W` only at nonnegative rational times. -/
theorem saoWhiteNoise_congr_rat {Ω : Type*} (β : ℝ) {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (f : ℝ → ℝ) {ω : Ω}
    (h : ∀ q : ℚ, 0 ≤ q → W₁ (q : ℝ).toNNReal ω = W₂ (q : ℝ).toNNReal ω) :
    saoWhiteNoise β W₁ f ω = saoWhiteNoise β W₂ f ω := by
  rw [saoWhiteNoise_def, saoWhiteNoise_def]; split_ifs with hf
  · exact saoWhiteNoiseL2_congr_rat β (hf.toLp f) h
  · rfl

/-- Almost-everywhere agreement of `W₁` and `W₂` at nonnegative rationals implies almost-everywhere
agreement of `saoWhiteNoise`. -/
theorem ae_saoWhiteNoise_eq_of_ae_rat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℝ) {W₁ W₂ : ℝ≥0 → Ω → ℝ} (f : ℝ → ℝ)
    (h : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q → W₁ (q : ℝ).toNNReal ω = W₂ (q : ℝ).toNNReal ω) :
    saoWhiteNoise β W₁ f =ᵐ[P] saoWhiteNoise β W₂ f :=
  h.mono fun _ hω ↦ saoWhiteNoise_congr_rat β f hω

private lemma measurable_saoWhiteNoiseL2_of_measurable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (β : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s))
    {G : α → SAOHalfLineL2} {f : α → Ω}
    (hG : @Measurable α SAOHalfLineL2 _ (borel SAOHalfLineL2) G) (hf : Measurable f) :
    Measurable fun a ↦ saoWhiteNoiseL2 β W (G a) (f a) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have hsum_meas (n : ℕ) : Measurable fun a : α ↦ saoDyadicWienerSum W n (G a) (f a) :=
    Finset.measurable_sum _ fun j _ ↦
      (measurable_const.mul ((innerSL ℝ (saoDyadicInd n j)).continuous.measurable.comp hG)).mul
        (((hW _).sub (hW _)).comp hf)
  let seq (k : ℕ) (a : α) : ℝ := saoDyadicWienerSum W (saoDyadicScaleIdx k (G a)) (G a) (f a)
  have hseq_meas (k : ℕ) : Measurable (seq k) := by
    have hidx : Measurable fun a : α ↦ saoDyadicScaleIdx k (G a) :=
      (measurable_saoDyadicScaleIdx k).comp hG
    intro s hs
    have heq : seq k ⁻¹' s = ⋃ n : ℕ,
        ((fun a : α ↦ saoDyadicScaleIdx k (G a)) ⁻¹' {n}) ∩
          (fun a : α ↦ saoDyadicWienerSum W n (G a) (f a)) ⁻¹' s := by ext a; simp [seq]
    rw [heq]; exact .iUnion fun n ↦ (hidx (measurableSet_singleton n)).inter (hsum_meas n hs)
  have hcauchy_meas : MeasurableSet {a : α | CauchySeq fun k ↦ seq k a} := by
    have heq : {a : α | CauchySeq fun k ↦ seq k a} =
        {a : α | ∃ c, Tendsto (fun k ↦ seq k a) atTop (𝓝 c)} := by
      ext a; exact ⟨cauchySeq_tendsto_of_complete, fun ⟨_, h⟩ ↦ h.cauchySeq⟩
    rw [heq]; exact MeasureTheory.measurableSet_exists_tendsto hseq_meas
  exact Measurable.ite ((MeasurableSet.const (0 < β)).inter hcauchy_meas)
    (measurable_const.mul (Measurable.ereal_toReal (Measurable.liminf fun k ↦
      (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (hseq_meas k)))) measurable_const

/-- Joint Borel measurability of `(g, ω) ↦ saoWhiteNoiseL2 β W g ω` on `SAOHalfLineL2 × Ω`
(equipped with `borel SAOHalfLineL2` on the first factor) when every `W s` is measurable. -/
theorem measurable_uncurry_saoWhiteNoiseL2 {Ω : Type*} [mΩ : MeasurableSpace Ω] (β : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    @Measurable (SAOHalfLineL2 × Ω) ℝ (@Prod.instMeasurableSpace SAOHalfLineL2 Ω
      (borel SAOHalfLineL2) mΩ) _ (Function.uncurry (saoWhiteNoiseL2 β W)) :=
  @measurable_saoWhiteNoiseL2_of_measurable (SAOHalfLineL2 × Ω) Ω
    (@Prod.instMeasurableSpace SAOHalfLineL2 Ω (borel SAOHalfLineL2) mΩ) mΩ β W hW
    Prod.fst Prod.snd (@measurable_fst _ _ (borel SAOHalfLineL2) mΩ)
    (@measurable_snd _ _ (borel SAOHalfLineL2) mΩ)

/-- Joint measurability of `a ↦ saoWhiteNoiseL2 β W (G a) (f a)` for strongly measurable `G` and
measurable `f` when every `W s` is measurable. -/
theorem measurable_saoWhiteNoiseL2_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (β : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s))
    {G : α → SAOHalfLineL2} {f : α → Ω} (hG : StronglyMeasurable G) (hf : Measurable f) :
    Measurable fun a ↦ saoWhiteNoiseL2 β W (G a) (f a) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  exact measurable_saoWhiteNoiseL2_of_measurable β hW hG.measurable hf

/-- Coordinate Borel measurability of `ω ↦ saoWhiteNoiseL2 β W g ω` when every `W s` is
measurable. -/
theorem measurable_saoWhiteNoiseL2 {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (g : SAOHalfLineL2) :
    Measurable (saoWhiteNoiseL2 β W g) :=
  measurable_saoWhiteNoiseL2_comp β hW stronglyMeasurable_const measurable_id

/-- Coordinate Borel measurability of `ω ↦ saoWhiteNoise β W f ω` when every `W s` is measurable. -/
theorem measurable_saoWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (f : ℝ → ℝ) :
    Measurable (saoWhiteNoise β W f) := by
  by_cases hf : MemLp f 2 saoHalfLineMeasure
  · rw [show saoWhiteNoise β W f = saoWhiteNoiseL2 β W (hf.toLp f) from
      funext fun ω ↦ saoWhiteNoise_of_memLp β W hf ω]
    exact measurable_saoWhiteNoiseL2 β hW (hf.toLp f)
  · rw [show saoWhiteNoise β W f = fun _ ↦ 0 from funext fun ω ↦ by simp [saoWhiteNoise_def, hf]]
    exact measurable_const

private lemma hasGaussianLaw_saoDyadicWienerSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (n : ℕ) (g : SAOHalfLineL2) :
    HasGaussianLaw (saoDyadicWienerSum W n g) P := by
  let S : Finset ℝ≥0 := (Finset.range (4 ^ n + 1)).image (dyadicNNReal n)
  have hmem (j : ℕ) (hj : j ≤ 4 ^ n) : dyadicNNReal n j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  have hGP : IsGaussianProcess (fun _ : Unit ↦ saoDyadicWienerSum W n g) P :=
    hW.isGaussianProcess.of_isGaussianProcess fun _ ↦ ⟨S,
      ∑ j : Fin (4 ^ n), ((2 : ℝ) ^ n * ⟪saoDyadicInd n j.1, g⟫_ℝ) •
        (ContinuousLinearMap.proj (R := ℝ) ⟨dyadicNNReal n (j.1 + 1),
          hmem (j.1 + 1) (Nat.succ_le_of_lt j.2)⟩ -
          ContinuousLinearMap.proj (R := ℝ) ⟨dyadicNNReal n j.1, hmem j.1 j.2.le⟩),
      fun _ ↦ by
        simp only [saoDyadicWienerSum, sum_apply, smul_apply, sub_apply,
          ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul,
          ← Fin.sum_univ_eq_sum_range]⟩
  exact hGP.hasGaussianLaw_eval ()

private lemma integral_saoDyadicWienerSum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (n : ℕ) (g : SAOHalfLineL2) :
    ∫ ω, saoDyadicWienerSum W n g ω ∂P = 0 := by
  let term (j : ℕ) (ω : Ω) : ℝ :=
    (2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ *
      (W (dyadicNNReal n (j + 1)) ω - W (dyadicNNReal n j) ω)
  have hfin : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ j ∈ s, term j ω) P ∧
      ∫ ω, (∑ j ∈ s, term j ω) ∂P = 0 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      simp_rw [Finset.sum_cons]
      have hj_int : Integrable (term j) P :=
        ((hW.integrable_eval _).sub (hW.integrable_eval _)).const_mul _
      refine ⟨hj_int.fun_add ih.1, ?_⟩
      rw [integral_add hj_int ih.1, ih.2, add_zero]; dsimp only [term]
      rw [integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
        hW.integral_eval, hW.integral_eval, sub_self, mul_zero]
  exact (hfin (Finset.range (4 ^ n))).2

private lemma integral_sq_saoDyadicWienerSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ) (g : SAOHalfLineL2) :
    ∫ ω, (saoDyadicWienerSum W n g ω) ^ 2 ∂P = ‖saoDyadicProj n g‖ ^ 2 := by
  obtain ⟨W', hW', hW'_meas, -, hae⟩ := hW.exists_measurable_modification
  have hae_sum : (fun ω ↦ (saoDyadicWienerSum W n g ω) ^ 2) =ᵐ[P]
      fun ω ↦ (saoDyadicWienerSum W' n g ω) ^ 2 :=
    hae.mono fun ω hω ↦ by
      dsimp only [saoDyadicWienerSum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hω, hω]
  rw [integral_congr_ae hae_sum]
  have hfilt := hW'.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    (fun t ↦ (hW'_meas t).stronglyMeasurable)
  have _ : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hiso := hfilt.integral_sq_sum_mul_sub (τ := dyadicNNReal n) (n := 4 ^ n)
    (a := fun j _ ↦ (2 : ℝ) ^ n * ⟪saoDyadicInd n j, g⟫_ℝ)
    (fun _ _ _ _ hij ↦ dyadicNNReal_le n hij)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _)
  dsimp only [saoDyadicWienerSum]; rw [hiso, norm_saoDyadicProj_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const, probReal_univ, one_smul, coe_dyadicNNReal_succ_sub, inv_pow]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

private lemma ae_summable_saoDyadicWienerSum_sub_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2)
    (m : ℕ → ℕ) (hm : ∀ k, saoDyadicScaleIdx k g ≤ m k) :
    ∀ᵐ ω ∂P, Summable fun k ↦ |saoDyadicWienerSum W (m k) g ω -
      saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω| := by
  have _ : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let D (k : ℕ) (ω : Ω) : ℝ :=
    saoDyadicWienerSum W (m k) g ω - saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω
  have hD_eq (k : ℕ) :
      D k = saoDyadicWienerSum W (m k) (g - saoDyadicProj (saoDyadicScaleIdx k g) g) :=
    funext fun ω ↦ by
      dsimp only [D]
      rw [saoDyadicWienerSum_eq_comp_proj_of_le W (hm k) g ω, saoDyadicWienerSum_sub]
  have hD_memLp (k : ℕ) : MemLp (D k) 2 P := by
    rw [hD_eq k]; exact (hasGaussianLaw_saoDyadicWienerSum hW.toIsPreBrownianReal _ _).memLp_two
  have hD_ae (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal |D k ω|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable
        (hD_memLp k).aestronglyMeasurable.aemeasurable)
  have hD_int (k : ℕ) : ∫ ω, |D k ω| ∂P ≤ (2 : ℝ)⁻¹ ^ k := by
    have hint_abs : Integrable (fun ω ↦ |D k ω|) P := ((hD_memLp k).integrable one_le_two).abs
    have hint_sq : Integrable (fun ω ↦ (D k ω) ^ 2) P := (hD_memLp k).integrable_sq
    have hpt (ω : Ω) : 2 * |D k ω| ≤ (4 : ℝ)⁻¹ ^ k + (4 : ℝ) ^ k * (D k ω) ^ 2 := by
      have hsq : 0 ≤ ((2 : ℝ)⁻¹ ^ k - (2 : ℝ) ^ k * |D k ω|) ^ 2 := sq_nonneg _
      have hprod : (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * |D k ω|) = |D k ω| := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      have ha2 : ((2 : ℝ)⁻¹ ^ k) ^ 2 = (4 : ℝ)⁻¹ ^ k := by rw [← pow_mul, pow_mul']; norm_num
      have hb2 : ((2 : ℝ) ^ k * |D k ω|) ^ 2 = (4 : ℝ) ^ k * (D k ω) ^ 2 := by
        rw [mul_pow, sq_abs, ← pow_mul, pow_mul']; norm_num
      nlinarith
    have hint := integral_mono (hint_abs.const_mul 2)
      ((integrable_const ((4 : ℝ)⁻¹ ^ k)).fun_add (hint_sq.const_mul ((4 : ℝ) ^ k))) hpt
    rw [integral_const_mul, integral_add (integrable_const _) (hint_sq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hint
    have hsq_le : ∫ ω, (D k ω) ^ 2 ∂P ≤ (8 : ℝ)⁻¹ ^ k := by
      have hc (ω : Ω) : D k ω =
          saoDyadicWienerSum W (m k) (g - saoDyadicProj (saoDyadicScaleIdx k g) g) ω :=
        congrFun (hD_eq k) ω
      simp_rw [hc]; rw [integral_sq_saoDyadicWienerSum hW]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_saoDyadicProj_le (m k) _) 2).trans
        (norm_sub_saoDyadicProj_saoDyadicScaleIdx_sq_le k g)
    have h48 : (4 : ℝ) ^ k * (8 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k := by rw [← mul_pow]; norm_num
    have h42 : (4 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k)
    linarith
  have htsum_lt : ∫⁻ ω, ∑' k, ENNReal.ofReal |D k ω| ∂P < ⊤ := by
    rw [lintegral_tsum hD_ae]
    calc ∑' k, ∫⁻ ω, ENNReal.ofReal |D k ω| ∂P
        ≤ ∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := tsum_le_tsum fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (((hD_memLp k).integrable one_le_two).abs)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hD_int k)
      _ = ENNReal.ofReal (∑' k : ℕ, (2 : ℝ)⁻¹ ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by positivity) (by norm_num))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hD_ae) htsum_lt.ne] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)

private lemma ae_tendsto_saoDyadicWienerSum_of_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2)
    (m : ℕ → ℕ) (hm : ∀ k, saoDyadicScaleIdx k g ≤ m k) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ saoDyadicWienerSum W (m k) g ω -
      saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω) atTop (𝓝 0) :=
  (ae_summable_saoDyadicWienerSum_sub_of_ge hW g m hm).mono fun _ hsum ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using
      hsum.tendsto_atTop_zero)

private lemma ae_tendsto_saoDyadicWienerSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω) atTop (𝓝 L) ∧
        saoWhiteNoiseL2 β W g ω = (2 / Real.sqrt β) * L := by
  filter_upwards [ae_summable_saoDyadicWienerSum_sub_of_ge hW g
    (fun k ↦ saoDyadicScaleIdx (k + 1) g)
    (fun k ↦ monotone_saoDyadicScaleIdx g (Nat.le_succ k))] with ω hsum
  have hdist : Summable fun k ↦ dist (saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω)
      (saoDyadicWienerSum W (saoDyadicScaleIdx (k + 1) g) g ω) :=
    hsum.congr fun _ ↦ by rw [dist_comm, Real.dist_eq]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  exact ⟨L, hL, saoWhiteNoiseL2_eq_of_tendsto hβ hL⟩

/-- For any majorizing dyadic schedule `m k ≥ saoDyadicScaleIdx k g`, if
`saoDyadicWienerSum W (m k) g ω → L` then `P`-almost surely
`saoWhiteNoiseL2 β W g ω = (2 / √β) * L`. -/
theorem saoWhiteNoiseL2_eq_of_ae_tendsto_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2)
    (m : ℕ → ℕ) (hm : ∀ k, saoDyadicScaleIdx k g ≤ m k) :
    ∀ᵐ ω ∂P, ∀ L : ℝ,
      Tendsto (fun k ↦ saoDyadicWienerSum W (m k) g ω) atTop (𝓝 L) →
        saoWhiteNoiseL2 β W g ω = (2 / Real.sqrt β) * L := by
  filter_upwards [ae_tendsto_saoDyadicWienerSum hβ hW g,
    ae_tendsto_saoDyadicWienerSum_of_ge hW g m hm] with ω ⟨L₀, hL₀, heq⟩ hdiff L hL
  have h1 : Tendsto (fun k ↦ saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω) atTop (𝓝 L) := by
    simpa using hL.sub hdiff
  rw [heq, tendsto_nhds_unique hL₀ h1]

/-- Under a standard Brownian motion `W` and `β > 0`, `saoWhiteNoiseL2 β W g` has centered Gaussian
law `gaussianReal 0 ((4 / β) * ‖g‖²).toNNReal` for every `g ∈ SAOHalfLineL2`. -/
theorem hasLaw_saoWhiteNoiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2) :
    HasLaw (saoWhiteNoiseL2 β W g) (gaussianReal 0 ((4 / β) * ‖g‖ ^ 2).toNNReal) P := by
  have _ : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let Y (k : ℕ) (ω : Ω) : ℝ :=
    (2 / Real.sqrt β) * saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω
  have hY_gauss (k : ℕ) : HasGaussianLaw (Y k) P :=
    (hasGaussianLaw_saoDyadicWienerSum hW.toIsPreBrownianReal _ g).fun_smul (2 / Real.sqrt β)
  have hY_mean (k : ℕ) : ∫ ω, Y k ω ∂P = 0 := by
    dsimp only [Y]; rw [integral_const_mul,
      integral_saoDyadicWienerSum_eq_zero hW.toIsPreBrownianReal, mul_zero]
  have hY_var (k : ℕ) : Var[Y k; P] =
      (4 / β) * ‖saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hY_gauss k).aemeasurable (hY_mean k)]
    have hsq_eq : (fun ω ↦ (Y k ω) ^ 2) =
        fun ω ↦ (4 / β) * (saoDyadicWienerSum W (saoDyadicScaleIdx k g) g ω) ^ 2 := by
      ext ω; dsimp only [Y]; rw [mul_pow, div_pow, Real.sq_sqrt hβ.le]; ring
    rw [hsq_eq, integral_const_mul, integral_sq_saoDyadicWienerSum hW]
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (saoWhiteNoiseL2 β W g ω)) := by
    filter_upwards [ae_tendsto_saoDyadicWienerSum hβ hW g] with _ ⟨_, hL, heq⟩
    rw [heq]; exact hL.const_mul (2 / Real.sqrt β)
  have haemeas : AEMeasurable (saoWhiteNoiseL2 β W g) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ (hY_gauss k).aemeasurable) hae_lim
  refine ⟨haemeas, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hcf_Y (k : ℕ) : charFun (P.map (Y k)) t =
      cexp (-((t : ℂ) ^ 2 * ((4 / β) * ‖saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2)) / 2) := by
    rw [(hY_gauss k).map_eq_gaussianReal, hY_mean k, hY_var k, charFun_gaussianReal,
      Real.coe_toNNReal _ (by positivity)]; push_cast; ring_nf
  have htend_norm : Tendsto (fun k ↦ ‖saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2)
      atTop (𝓝 (‖g‖ ^ 2)) := by
    have hpyth (k : ℕ) : ‖saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2 =
        ‖g‖ ^ 2 - ‖g - saoDyadicProj (saoDyadicScaleIdx k g) g‖ ^ 2 := by
      linarith [pythagoras_saoDyadicProj (saoDyadicScaleIdx k g) g]
    simp_rw [hpyth]
    simpa using tendsto_const_nhds.sub (squeeze_zero (fun _ ↦ sq_nonneg _)
      (norm_sub_saoDyadicProj_saoDyadicScaleIdx_sq_le · g)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)))
  have htend_rhs : Tendsto (fun k ↦ charFun (P.map (Y k)) t) atTop
      (𝓝 (charFun (gaussianReal 0 ((4 / β) * ‖g‖ ^ 2).toNNReal) t)) := by
    simp_rw [hcf_Y, charFun_gaussianReal,
      Real.coe_toNNReal _ (by positivity : 0 ≤ (4 / β) * ‖g‖ ^ 2)]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hc : Continuous fun x : ℝ ↦ cexp (-((t : ℂ) ^ 2 * ((4 / β : ℂ) * (x : ℂ))) / 2) := by
      fun_prop
    have h1 := (hc.tendsto (‖g‖ ^ 2)).comp htend_norm
    have hgoal : cexp (-((t : ℂ) ^ 2 * ((4 / β : ℂ) * ((‖g‖ ^ 2 : ℝ) : ℂ))) / 2) =
        cexp (-((((4 / β) * ‖g‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      congr 1; push_cast; ring
    rw [hgoal] at h1
    exact h1.congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
  have htend_lhs : Tendsto (fun k ↦ charFun (P.map (Y k)) t) atTop
      (𝓝 (charFun (P.map (saoWhiteNoiseL2 β W g)) t)) := by
    have hcf_int (X : Ω → ℝ) (hX : AEMeasurable X P) :
        charFun (P.map X) t = ∫ ω, cexp ((t : ℂ) * (X ω : ℂ) * I) ∂P := by
      rw [charFun_apply_real, integral_map hX (by fun_prop)]
    simp_rw [hcf_int _ (hY_gauss _).aemeasurable, hcf_int _ haemeas]
    have hc : Continuous fun x : ℝ ↦ cexp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ (hc.measurable.comp_aemeasurable (hY_gauss k).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp, show ((t : ℂ) * (Y k ω : ℂ) * I).re = 0 by simp, Real.exp_zero]) ?_
    filter_upwards [hae_lim] with _ hω; exact (hc.tendsto _).comp hω
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Moment generating function `E_P[exp(θ · saoWhiteNoiseL2 β W g)] = exp((2 / β) θ² ‖g‖²)`. -/
theorem mgf_saoWhiteNoiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2)
    (θ : ℝ) :
    ∫ ω, Real.exp (θ * saoWhiteNoiseL2 β W g ω) ∂P = Real.exp ((2 / β) * θ ^ 2 * ‖g‖ ^ 2) := by
  have h := mgf_gaussianReal (hasLaw_saoWhiteNoiseL2 hβ hW g) θ
  rw [mgf] at h; rw [h, Real.coe_toNNReal _ (by positivity)]; congr 1; ring

/-- Variance formula `Var_P[saoWhiteNoiseL2 β W g] = (4 / β) ‖g‖²`. -/
theorem variance_saoWhiteNoiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (g : SAOHalfLineL2) :
    Var[saoWhiteNoiseL2 β W g; P] = (4 / β) * ‖g‖ ^ 2 := by
  have hlaw := hasLaw_saoWhiteNoiseL2 hβ hW g
  have hv := variance_map (μ := P) aemeasurable_id hlaw.aemeasurable
  rw [hlaw.map_eq, Function.id_comp] at hv
  have hid : Var[id; gaussianReal 0 ((4 / β) * ‖g‖ ^ 2).toNNReal] =
      ((4 / β) * ‖g‖ ^ 2).toNNReal := variance_fun_id_gaussianReal
  exact hv.symm.trans (hid.trans (Real.coe_toNNReal _ (by positivity)))

/-- Almost-sure additivity of `saoWhiteNoiseL2 β W` on `SAOHalfLineL2`. -/
theorem ae_saoWhiteNoiseL2_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (f g : SAOHalfLineL2) :
    saoWhiteNoiseL2 β W (f + g) =ᵐ[P] saoWhiteNoiseL2 β W f + saoWhiteNoiseL2 β W g := by
  let m (k : ℕ) : ℕ :=
    max (saoDyadicScaleIdx k (f + g)) (max (saoDyadicScaleIdx k f) (saoDyadicScaleIdx k g))
  filter_upwards [ae_tendsto_saoDyadicWienerSum hβ hW (f + g),
    ae_tendsto_saoDyadicWienerSum hβ hW f, ae_tendsto_saoDyadicWienerSum hβ hW g,
    ae_tendsto_saoDyadicWienerSum_of_ge hW (f + g) m (fun _ ↦ le_max_left _ _),
    ae_tendsto_saoDyadicWienerSum_of_ge hW f m (fun _ ↦ (le_max_left _ _).trans (le_max_right _ _)),
    ae_tendsto_saoDyadicWienerSum_of_ge hW g m (fun _ ↦
      (le_max_right _ _).trans (le_max_right _ _))] with ω
    ⟨Lfg, hLfg, heq_fg⟩ ⟨Lf, hLf, heq_f⟩ ⟨Lg, hLg, heq_g⟩ hdfg hdf hdg
  have hm_fg : Tendsto (fun k ↦ saoDyadicWienerSum W (m k) (f + g) ω) atTop (𝓝 Lfg) := by
    simpa using hdfg.add hLfg
  have hm_f : Tendsto (fun k ↦ saoDyadicWienerSum W (m k) f ω) atTop (𝓝 Lf) := by
    simpa using hdf.add hLf
  have hm_g : Tendsto (fun k ↦ saoDyadicWienerSum W (m k) g ω) atTop (𝓝 Lg) := by
    simpa using hdg.add hLg
  have hL_eq : Lfg = Lf + Lg := tendsto_nhds_unique hm_fg
    (by simpa only [saoDyadicWienerSum_add] using hm_f.add hm_g)
  rw [Pi.add_apply, heq_fg, heq_f, heq_g, hL_eq, mul_add]

/-- Almost-sure real homogeneity of `saoWhiteNoiseL2 β W` on `SAOHalfLineL2`. -/
theorem ae_saoWhiteNoiseL2_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (c : ℝ) (g : SAOHalfLineL2) :
    saoWhiteNoiseL2 β W (c • g) =ᵐ[P] c • saoWhiteNoiseL2 β W g := by
  let m (k : ℕ) : ℕ := max (saoDyadicScaleIdx k (c • g)) (saoDyadicScaleIdx k g)
  filter_upwards [ae_tendsto_saoDyadicWienerSum hβ hW (c • g),
    ae_tendsto_saoDyadicWienerSum hβ hW g,
    ae_tendsto_saoDyadicWienerSum_of_ge hW (c • g) m (fun _ ↦ le_max_left _ _),
    ae_tendsto_saoDyadicWienerSum_of_ge hW g m (fun _ ↦ le_max_right _ _)] with ω
    ⟨Lcg, hLcg, heq_cg⟩ ⟨Lg, hLg, heq_g⟩ hdcg hdg
  have hm_cg : Tendsto (fun k ↦ saoDyadicWienerSum W (m k) (c • g) ω) atTop (𝓝 Lcg) := by
    simpa using hdcg.add hLcg
  have hm_g : Tendsto (fun k ↦ saoDyadicWienerSum W (m k) g ω) atTop (𝓝 Lg) := by
    simpa using hdg.add hLg
  have hL_eq : Lcg = c * Lg := tendsto_nhds_unique hm_cg
    (by simpa only [saoDyadicWienerSum_smul] using hm_g.const_mul c)
  rw [Pi.smul_apply, smul_eq_mul, heq_cg, heq_g, hL_eq]; ring

/-- Scaled isometric covariance `E_P[saoWhiteNoiseL2 β W f * saoWhiteNoiseL2 β W g] =
(4 / β) * ⟪f, g⟫_ℝ`. -/
theorem covariance_saoWhiteNoiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (f g : SAOHalfLineL2) :
    ∫ ω, saoWhiteNoiseL2 β W f ω * saoWhiteNoiseL2 β W g ω ∂P = (4 / β) * ⟪f, g⟫_ℝ := by
  have hmean (h : SAOHalfLineL2) : ∫ ω, saoWhiteNoiseL2 β W h ω ∂P = 0 :=
    (hasLaw_saoWhiteNoiseL2 hβ hW h).integral_eq.trans integral_id_gaussianReal
  have hsq (h : SAOHalfLineL2) : ∫ ω, (saoWhiteNoiseL2 β W h ω) ^ 2 ∂P = (4 / β) * ‖h‖ ^ 2 := by
    rw [← variance_of_integral_eq_zero (hasLaw_saoWhiteNoiseL2 hβ hW h).aemeasurable (hmean h),
      variance_saoWhiteNoiseL2 hβ hW h]
  have hmemLp (h : SAOHalfLineL2) : MemLp (saoWhiteNoiseL2 β W h) 2 P :=
    (hasLaw_saoWhiteNoiseL2 hβ hW h).hasGaussianLaw.memLp_two
  have hsq_add : ∫ ω, (saoWhiteNoiseL2 β W (f + g) ω) ^ 2 ∂P =
      ∫ ω, ((saoWhiteNoiseL2 β W f ω) ^ 2 + (saoWhiteNoiseL2 β W g ω) ^ 2 +
        2 * (saoWhiteNoiseL2 β W f ω * saoWhiteNoiseL2 β W g ω)) ∂P :=
    integral_congr_ae ((ae_saoWhiteNoiseL2_add hβ hW f g).mono fun ω hω ↦ by
      dsimp only; rw [hω, Pi.add_apply]; ring)
  have hint_prod : Integrable (fun ω ↦ saoWhiteNoiseL2 β W f ω * saoWhiteNoiseL2 β W g ω) P :=
    (hmemLp f).integrable_mul (hmemLp g)
  rw [integral_add (((hmemLp f).integrable_sq).fun_add ((hmemLp g).integrable_sq))
      (hint_prod.const_mul 2),
    integral_add (hmemLp f).integrable_sq (hmemLp g).integrable_sq, integral_const_mul,
    hsq (f + g), hsq f, hsq g, norm_add_sq_real] at hsq_add
  linarith

/-- For any standard Brownian motion `W` and `β > 0`, `saoWhiteNoise β W` is a scaled real white
noise of Dyson index `β` on `(0, ∞)`. -/
theorem IsBrownianReal.isScaledWhiteNoise_saoWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    IsScaledWhiteNoise β (saoWhiteNoise β W) P where
  pos := hβ
  isGaussianProcess := by
    refine ⟨fun I ↦ ?_⟩; classical
    have hae_meas : AEMeasurable
        (fun ω ↦ I.restrict (fun x ↦ saoWhiteNoise β W x.1 ω)) P :=
      AEMeasurable.of_eval fun i ↦ by
        rw [show (fun ω ↦ I.restrict (fun x ↦ saoWhiteNoise β W x.1 ω) i) =
          saoWhiteNoiseL2 β W (i.1.2.toLp i.1.1) from
          funext fun ω ↦ saoWhiteNoise_of_memLp β W i.1.2 ω]
        exact (hasLaw_saoWhiteNoiseL2 hβ hW _).aemeasurable
    refine { aemeasurable := hae_meas, isGaussian_map := ?_ }
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let c (i : I) : ℝ := L (Pi.single i 1)
    let g_sum : SAOHalfLineL2 := ∑ i : I, c i • i.1.2.toLp i.1.1
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      conv_lhs => rw [show x = ∑ i : I, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply],
        map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hae_lin : (L ∘ fun ω ↦ I.restrict (fun x ↦ saoWhiteNoise β W x.1 ω)) =ᵐ[P]
        saoWhiteNoiseL2 β W g_sum := by
      have hfin : ∀ s : Finset I,
          (fun ω ↦ ∑ i ∈ s, c i * saoWhiteNoiseL2 β W (i.1.2.toLp i.1.1) ω) =ᵐ[P]
            saoWhiteNoiseL2 β W (∑ i ∈ s, c i • i.1.2.toLp i.1.1) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => filter_upwards with _; simp
        | cons a s _ ih =>
          filter_upwards [ih, ae_saoWhiteNoiseL2_add hβ hW (c a • a.1.2.toLp a.1.1)
              (∑ i ∈ s, c i • i.1.2.toLp i.1.1),
            ae_saoWhiteNoiseL2_smul hβ hW (c a) (a.1.2.toLp a.1.1)] with ω h1 h2 h3
          rw [Finset.sum_cons, Finset.sum_cons, h2, Pi.add_apply, h3, Pi.smul_apply,
            smul_eq_mul, h1]
      filter_upwards [hfin Finset.univ] with ω hω
      simp only [Function.comp_apply, hL_eq, Finset.restrict_def]; rw [← hω]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [saoWhiteNoise_of_memLp β W i.1.2 ω]
    refine ⟨0, ((4 / β) * ‖g_sum‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hae_meas, Measure.map_congr hae_lin]
    exact (hasLaw_saoWhiteNoiseL2 hβ hW g_sum).map_eq
  ae_congr := fun _ _ hf hg hfg ↦ Eventually.of_forall fun ω ↦ by
    rw [saoWhiteNoise_of_memLp β W hf ω, saoWhiteNoise_of_memLp β W hg ω,
      MemLp.toLp_congr hf hg hfg]
  ae_add := fun f g hf hg ↦ by
    filter_upwards [ae_saoWhiteNoiseL2_add hβ hW (hf.toLp f) (hg.toLp g)] with ω hω
    rw [saoWhiteNoise_of_memLp β W (hf.add hg) ω, MemLp.toLp_add hf hg, hω, Pi.add_apply,
      Pi.add_apply, saoWhiteNoise_of_memLp β W hf ω, saoWhiteNoise_of_memLp β W hg ω]
  ae_smul := fun c f hf ↦ by
    filter_upwards [ae_saoWhiteNoiseL2_smul hβ hW c (hf.toLp f)] with ω hω
    rw [saoWhiteNoise_of_memLp β W (hf.const_smul c) ω, MemLp.toLp_const_smul c hf, hω,
      Pi.smul_apply, Pi.smul_apply, saoWhiteNoise_of_memLp β W hf ω]
  integral_eq_zero := fun f hf ↦ by
    rw [show saoWhiteNoise β W f = saoWhiteNoiseL2 β W (hf.toLp f) from
      funext fun ω ↦ saoWhiteNoise_of_memLp β W hf ω]
    exact (hasLaw_saoWhiteNoiseL2 hβ hW (hf.toLp f)).integral_eq.trans integral_id_gaussianReal
  integral_mul_eq := fun f g hf hg ↦ by
    rw [show saoWhiteNoise β W f = saoWhiteNoiseL2 β W (hf.toLp f) from
        funext fun ω ↦ saoWhiteNoise_of_memLp β W hf ω,
      show saoWhiteNoise β W g = saoWhiteNoiseL2 β W (hg.toLp g) from
        funext fun ω ↦ saoWhiteNoise_of_memLp β W hg ω,
      covariance_saoWhiteNoiseL2 hβ hW (hf.toLp f) (hg.toLp g), L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]

end DyadicWhiteNoise

end ProbabilityTheory
