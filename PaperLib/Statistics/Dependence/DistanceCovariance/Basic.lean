module

public import PaperLib.Statistics.Dependence.DistanceCovariance.Sample
public import PaperLib.Statistics.Dependence.DistanceCovariance.Weight
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Population Distance Covariance, Independence Characterization, and Empirical Identity

This module develops population distance covariance on Euclidean spaces (`p ≥ 1`, `q ≥ 1`),
re-exporting the sample distance covariance API
(`PaperLib.Statistics.Dependence.DistanceCovariance.Sample`) and the cosine-weight subordination
identity (`PaperLib.Statistics.Dependence.DistanceCovariance.Weight`):

- Joint characteristic functions `ProbabilityTheory.jointCharFun` and squared population distance
  covariance `ProbabilityTheory.distCovSq`.
- Complex covariance Cauchy–Schwarz inequality and variance-norm identity
  (`ProbabilityTheory.norm_integral_mul_sub_mul_sq_le`,
  `ProbabilityTheory.integral_norm_sub_integral_sq`).
- Integrability and first-moment finiteness bound
  `distCovSq X Y μ ≤ 4 * (∫ ω, ‖X ω‖ ∂μ) * (∫ ω, ‖Y ω‖ ∂μ)`.
- Székely–Rizzo–Bakirov independence characterization (`distCovSq X Y μ = 0 ↔ X ⟂ᵢ[μ] Y`).
- Exact empirical identity (`empiricalDistCovSq x y = distCovSq Prod.fst Prod.snd μ̂`), yielding
  nonnegativity of `empiricalDistCovSq` on Euclidean spaces.

## Main declarations

- `ProbabilityTheory.jointCharFun`, `ProbabilityTheory.distCovSq`: joint characteristic function
  and squared population distance covariance.
- `ProbabilityTheory.distCovSq_nonneg`, `ProbabilityTheory.distCovSq_comm`,
  `ProbabilityTheory.distCovSq_zero_measure`, `ProbabilityTheory.distCovSq_const_left`,
  `ProbabilityTheory.distCovSq_const_right`: fundamental structural properties.
- `ProbabilityTheory.norm_integral_mul_sub_mul_sq_le`,
  `ProbabilityTheory.integral_norm_sub_integral_sq`,
  `ProbabilityTheory.norm_jointCharFun_sub_mul_sq_le`: complex covariance Cauchy–Schwarz bounds.
- `ProbabilityTheory.one_sub_norm_charFun_sq_eq_integral_prod`,
  `ProbabilityTheory.integrable_one_sub_norm_sq_charFun_mul_distCovWeight`,
  `ProbabilityTheory.integral_one_sub_norm_sq_charFun_mul_distCovWeight`,
  `ProbabilityTheory.integral_one_sub_norm_sq_charFun_mul_distCovWeight_le`: marginal singular
  integral identities and bounds.
- `ProbabilityTheory.integrable_distCovSq_integrand`, `ProbabilityTheory.distCovSq_le`:
  integrability and Cauchy–Schwarz first-moment bound.
- `ProbabilityTheory.distCovSq_eq_zero_iff_indepFun`: characterization of independence.
- `ProbabilityTheory.empiricalDistCovSq_eq_distCovSq_empirical`,
  `ProbabilityTheory.empiricalDistCovSq_nonneg_euclidean`: exact empirical identity and Euclidean
  sample nonnegativity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-- Joint characteristic function
$\varphi_{X, Y}(t, s) = \int_\Omega \exp(i(\langle X(\omega), t\rangle +
\langle Y(\omega), s\rangle))\,d\mu(\omega)$ of inner-product-space-valued random elements. -/
def jointCharFun {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (μ : Measure Ω) (t : E) (s : F) : ℂ :=
  ∫ ω, Complex.exp ((⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) * Complex.I) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.jointCharFun`. -/
lemma jointCharFun_def {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (μ : Measure Ω) (t : E) (s : F) :
    jointCharFun X Y μ t s =
      ∫ ω, Complex.exp ((⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) * Complex.I) ∂μ :=
  rfl

/-- Symmetry of `jointCharFun` under swapping the two random elements and frequency arguments. -/
theorem jointCharFun_comm {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (μ : Measure Ω) (t : E) (s : F) :
    jointCharFun X Y μ t s = jointCharFun Y X μ s t := by
  simp only [jointCharFun_def, add_comm]

/-- Evaluating `jointCharFun` at `(0, 0)` yields the total mass `μ.real Set.univ`. -/
@[simp, grind =]
theorem jointCharFun_zero_zero {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (μ : Measure Ω) :
    jointCharFun X Y μ 0 0 = (μ.real Set.univ : ℂ) := by
  simp [jointCharFun_def]

/-- Evaluating `jointCharFun` under the zero measure yields `0`. -/
@[simp, grind =]
theorem jointCharFun_zero_measure {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Ω → E) (Y : Ω → F) (t : E) (s : F) :
    jointCharFun X Y (0 : Measure Ω) t s = 0 := by
  simp [jointCharFun_def]

/-- Marginal evaluation of `jointCharFun` at `s = 0` recovers `charFun (μ.map X) t`. -/
theorem jointCharFun_zero_right {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Ω → E} {Y : Ω → F} {μ : Measure Ω} (hX : AEMeasurable X μ) (t : E) :
    jointCharFun X Y μ t 0 = charFun (μ.map X) t := by
  rw [jointCharFun_def, charFun_apply, integral_map hX (by fun_prop)]
  simp

/-- Marginal evaluation of `jointCharFun` at `t = 0` recovers `charFun (μ.map Y) s`. -/
theorem jointCharFun_zero_left {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {X : Ω → E} {Y : Ω → F} {μ : Measure Ω} (hY : AEMeasurable Y μ) (s : F) :
    jointCharFun X Y μ 0 s = charFun (μ.map Y) s := by
  rw [jointCharFun_comm]
  exact jointCharFun_zero_right hY s

/-- Squared population distance covariance
$\mathcal{V}^2(X, Y) = \int_{\mathbb{R}^p \times \mathbb{R}^q} |\varphi_{X, Y}(t, s) -
\varphi_X(t)\varphi_Y(s)|^2 w_p(t) w_q(s)\,dt\,ds$ for `EuclideanSpace`-valued random vectors. -/
def distCovSq {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) (μ : Measure Ω) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
    ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
      (distCovWeight p z.1 * distCovWeight q z.2)

/-- Definitional unfolding of `ProbabilityTheory.distCovSq`. -/
lemma distCovSq_def {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) (μ : Measure Ω) :
    distCovSq X Y μ =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
          (distCovWeight p z.1 * distCovWeight q z.2) :=
  rfl

/-- Squared population distance covariance is nonnegative for any `X`, `Y`, and `μ`. -/
theorem distCovSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) (μ : Measure Ω) :
    0 ≤ distCovSq X Y μ := by
  rw [distCovSq_def]
  exact integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (distCovWeight_nonneg p z.1) (distCovWeight_nonneg q z.2))

/-- Squared population distance covariance vanishes under the zero measure. -/
@[simp, grind =]
theorem distCovSq_zero_measure {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) :
    distCovSq X Y (0 : Measure Ω) = 0 := by
  simp [distCovSq_def]

/-- Symmetry of squared population distance covariance in its two random-vector arguments. -/
theorem distCovSq_comm {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) (μ : Measure Ω) :
    distCovSq X Y μ = distCovSq Y X μ := by
  rw [distCovSq_def, distCovSq_def]
  have hswap : MeasurePreserving
      (Prod.swap : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) →
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) volume volume :=
    Measure.measurePreserving_swap
  rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [Prod.swap]
  rw [jointCharFun_comm X Y μ z.2 z.1, mul_comm (charFun (μ.map X) z.2),
    mul_comm (distCovWeight p z.2)]

/-- Squared population distance covariance vanishes when the first random vector is constant under
a probability measure. -/
@[simp]
theorem distCovSq_const_left {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : EuclideanSpace ℝ (Fin p))
    {Y : Ω → EuclideanSpace ℝ (Fin q)} (hY : AEMeasurable Y μ) :
    distCovSq (fun _ : Ω ↦ c) Y μ = 0 := by
  rw [distCovSq_def]
  have hzero : ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      jointCharFun (fun _ : Ω ↦ c) Y μ z.1 z.2 -
        charFun (μ.map (fun _ : Ω ↦ c)) z.1 * charFun (μ.map Y) z.2 = 0 := by
    intro z
    rw [jointCharFun_def, Measure.map_const, measure_univ, one_smul, charFun_dirac,
      charFun_apply, integral_map hY (by fun_prop), ← integral_const_mul]
    have heq : (fun ω ↦ Complex.exp ((⟪c, z.1⟫_ℝ + ⟪Y ω, z.2⟫_ℝ) * Complex.I)) =
        fun ω ↦ Complex.exp (⟪c, z.1⟫_ℝ * Complex.I) *
          Complex.exp (⟪Y ω, z.2⟫_ℝ * Complex.I) := by
      ext ω; rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    rw [heq, sub_self]
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, integral_zero]

/-- Squared population distance covariance vanishes when the second random vector is constant under
a probability measure. -/
@[simp]
theorem distCovSq_const_right {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : AEMeasurable X μ) (c : EuclideanSpace ℝ (Fin q)) :
    distCovSq X (fun _ : Ω ↦ c) μ = 0 := by
  rw [distCovSq_comm]
  exact distCovSq_const_left c hX

/-- Complex covariance Cauchy–Schwarz inequality: for square-integrable `U, V : Ω → ℂ` on a
probability space, `‖∫ U * V - (∫ U) * (∫ V)‖ ^ 2 ≤ (∫ ‖U - ∫ U‖ ^ 2) * (∫ ‖V - ∫ V‖ ^ 2)`. -/
theorem norm_integral_mul_sub_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℂ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ‖(∫ ω, U ω * V ω ∂μ) - (∫ ω, U ω ∂μ) * (∫ ω, V ω ∂μ)‖ ^ 2 ≤
      (∫ ω, ‖U ω - ∫ ω', U ω' ∂μ‖ ^ 2 ∂μ) * (∫ ω, ‖V ω - ∫ ω', V ω' ∂μ‖ ^ 2 ∂μ) := by
  set mU : ℂ := ∫ ω, U ω ∂μ
  set mV : ℂ := ∫ ω, V ω ∂μ
  have hU1 : Integrable U μ := hU.integrable one_le_two
  have hV1 : Integrable V μ := hV.integrable one_le_two
  have hUV : Integrable (fun ω ↦ U ω * V ω) μ := hU.integrable_mul hV
  have hU' : MemLp (fun ω ↦ U ω - mU) 2 μ := hU.sub (memLp_const mU)
  have hV' : MemLp (fun ω ↦ V ω - mV) 2 μ := hV.sub (memLp_const mV)
  have hcov_eq : (∫ ω, U ω * V ω ∂μ) - mU * mV =
      ∫ ω, (U ω - mU) * (V ω - mV) ∂μ := by
    have hsplit : (fun ω ↦ (U ω - mU) * (V ω - mV)) =
        fun ω ↦ (U ω * V ω - U ω * mV) - (mU * V ω - mU * mV) := by
      ext ω; ring
    have h1 : Integrable (fun ω ↦ U ω * V ω - U ω * mV) μ := hUV.sub (hU1.mul_const mV)
    have h2 : Integrable (fun ω ↦ mU * V ω - mU * mV) μ :=
      (hV1.const_mul mU).sub (integrable_const _)
    rw [hsplit, integral_sub h1 h2, integral_sub hUV (hU1.mul_const mV),
      integral_sub (hV1.const_mul mU) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, U ω * V ω ∂μ) - mU * mV =
      ((∫ ω, U ω * V ω ∂μ) - mU * mV) - (mU * mV - mU * mV)
    ring
  rw [hcov_eq]
  have hnorm_le : ‖∫ ω, (U ω - mU) * (V ω - mV) ∂μ‖ ≤
      ∫ ω, ‖U ω - mU‖ * ‖V ω - mV‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans_eq (by congr 1; ext ω; exact norm_mul _ _)
  have hA2 : Integrable (fun ω ↦ ‖U ω - mU‖ ^ 2) μ := hU'.norm.integrable_sq
  have hB2 : Integrable (fun ω ↦ ‖V ω - mV‖ ^ 2) μ := hV'.norm.integrable_sq
  have hAB : Integrable (fun ω ↦ ‖U ω - mU‖ * ‖V ω - mV‖) μ := hU'.norm.integrable_mul hV'.norm
  have hcs : (∫ ω, ‖U ω - mU‖ * ‖V ω - mV‖ ∂μ) ^ 2 ≤
      (∫ ω, ‖U ω - mU‖ ^ 2 ∂μ) * (∫ ω, ‖V ω - mV‖ ^ 2 ∂μ) := by
    by_cases hB0 : ∫ ω, ‖V ω - mV‖ ^ 2 ∂μ = 0
    · have hBae : ∀ᵐ ω ∂μ, ‖V ω - mV‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hB2).mp hB0
      have hAB0 : ∫ ω, ‖U ω - mU‖ * ‖V ω - mV‖ ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hBae] with ω hω
        simp [sq_eq_zero_iff.mp hω]
      simp [hAB0, hB0]
    · set a := ∫ ω, ‖U ω - mU‖ ^ 2 ∂μ
      set b := ∫ ω, ‖U ω - mU‖ * ‖V ω - mV‖ ∂μ
      set c := ∫ ω, ‖V ω - mV‖ ^ 2 ∂μ
      have hc_pos : 0 < c := (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' hB0
      have hquad : 0 ≤ ∫ ω, (c * ‖U ω - mU‖ - b * ‖V ω - mV‖) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (c * ‖U ω - mU‖ - b * ‖V ω - mV‖) ^ 2) =
          fun ω ↦ (c ^ 2 * ‖U ω - mU‖ ^ 2 - 2 * c * b * (‖U ω - mU‖ * ‖V ω - mV‖)) +
            b ^ 2 * ‖V ω - mV‖ ^ 2 := by
        ext ω; ring
      have hsub : Integrable
          (fun ω ↦ c ^ 2 * ‖U ω - mU‖ ^ 2 - 2 * c * b * (‖U ω - mU‖ * ‖V ω - mV‖)) μ :=
        (hA2.const_mul (c ^ 2)).sub (hAB.const_mul (2 * c * b))
      rw [hexp, integral_add hsub (hB2.const_mul (b ^ 2)),
        integral_sub (hA2.const_mul (c ^ 2)) (hAB.const_mul (2 * c * b)),
        integral_const_mul, integral_const_mul, integral_const_mul] at hquad
      nlinarith
  exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm_le).trans hcs

/-- Variance-norm identity for complex square-integrable functions on a probability space:
`∫ ‖U ω - ∫ U‖ ^ 2 ∂μ = (∫ ‖U ω‖ ^ 2 ∂μ) - ‖∫ U‖ ^ 2`. -/
theorem integral_norm_sub_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℂ} (hU : MemLp U 2 μ) :
    ∫ ω, ‖U ω - ∫ ω', U ω' ∂μ‖ ^ 2 ∂μ = (∫ ω, ‖U ω‖ ^ 2 ∂μ) - ‖∫ ω, U ω ∂μ‖ ^ 2 := by
  set m : ℂ := ∫ ω, U ω ∂μ
  have hU1 : Integrable U μ := hU.integrable one_le_two
  have hU2 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.norm.integrable_sq
  have hcross : Integrable (fun ω ↦ (U ω * conj m).re) μ :=
    Complex.reCLM.integrable_comp (hU1.mul_const (conj m))
  have hsub : Integrable (fun ω ↦ ‖U ω‖ ^ 2 - 2 * (U ω * conj m).re) μ :=
    hU2.sub (hcross.const_mul 2)
  have hexp : ∀ ω, ‖U ω - m‖ ^ 2 = ‖U ω‖ ^ 2 - 2 * (U ω * conj m).re + ‖m‖ ^ 2 := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hexp]
  rw [integral_add hsub (integrable_const (‖m‖ ^ 2)), integral_sub hU2 (hcross.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hre : ∫ ω, (U ω * conj m).re ∂μ = ‖m‖ ^ 2 := by
    change ∫ ω, Complex.reCLM (U ω * conj m) ∂μ = ‖m‖ ^ 2
    rw [Complex.reCLM.integral_comp_comm (hU1.mul_const (conj m)), integral_mul_const]
    change (m * conj m).re = ‖m‖ ^ 2
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre]
  ring

/-- Pointwise Cauchy–Schwarz upper bound for the characteristic-function discrepancy:
`‖φ_{X, Y}(t, s) - φ_X(t) φ_Y(s)‖ ^ 2 ≤ (1 - ‖φ_X(t)‖ ^ 2) * (1 - ‖φ_Y(s)‖ ^ 2)`. -/
theorem norm_jointCharFun_sub_mul_sq_le {Ω E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {X : Ω → E} {Y : Ω → F} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (t : E) (s : F) :
    ‖jointCharFun X Y μ t s - charFun (μ.map X) t * charFun (μ.map Y) s‖ ^ 2 ≤
      (1 - ‖charFun (μ.map X) t‖ ^ 2) * (1 - ‖charFun (μ.map Y) s‖ ^ 2) := by
  let U : Ω → ℂ := fun ω ↦ Complex.exp (⟪X ω, t⟫_ℝ * Complex.I)
  let V : Ω → ℂ := fun ω ↦ Complex.exp (⟪Y ω, s⟫_ℝ * Complex.I)
  have hU_norm : ∀ ω, ‖U ω‖ = 1 := fun ω ↦ Complex.norm_exp_ofReal_mul_I _
  have hV_norm : ∀ ω, ‖V ω‖ = 1 := fun ω ↦ Complex.norm_exp_ofReal_mul_I _
  have hU_Lp : MemLp U 2 μ := MemLp.of_bound
    (((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable.comp_aemeasurable hX).aestronglyMeasurable)
    1 (ae_of_all _ fun ω ↦ by rw [hU_norm])
  have hV_Lp : MemLp V 2 μ := MemLp.of_bound
    (((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable.comp_aemeasurable hY).aestronglyMeasurable)
    1 (ae_of_all _ fun ω ↦ by rw [hV_norm])
  have hU_int : ∫ ω, U ω ∂μ = charFun (μ.map X) t := by
    rw [charFun_apply, integral_map hX (by fun_prop)]
  have hV_int : ∫ ω, V ω ∂μ = charFun (μ.map Y) s := by
    rw [charFun_apply, integral_map hY (by fun_prop)]
  have hUV_int : ∫ ω, U ω * V ω ∂μ = jointCharFun X Y μ t s := by
    rw [jointCharFun_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [U, V, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hcs := norm_integral_mul_sub_mul_sq_le hU_Lp hV_Lp
  rw [integral_norm_sub_integral_sq hU_Lp, integral_norm_sub_integral_sq hV_Lp,
    hUV_int, hU_int, hV_int] at hcs
  have hU1 : ∫ ω, ‖U ω‖ ^ 2 ∂μ = 1 := by simp [hU_norm]
  have hV1 : ∫ ω, ‖V ω‖ ^ 2 ∂μ = 1 := by simp [hV_norm]
  rwa [hU1, hV1] at hcs

/-- Symmetrized identity `1 - ‖φ_X(t)‖ ^ 2 = ∫ (1 - cos ⟪t, X ω₁ - X ω₂⟫) ∂(μ.prod μ)`. -/
theorem one_sub_norm_charFun_sq_eq_integral_prod {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {X : Ω → E} (hX : AEMeasurable X μ) (t : E) :
    1 - ‖charFun (μ.map X) t‖ ^ 2 =
      ∫ p : Ω × Ω, (1 - Real.cos ⟪t, X p.1 - X p.2⟫_ℝ) ∂(μ.prod μ) := by
  let U : Ω → ℂ := fun ω ↦ Complex.exp (⟪X ω, t⟫_ℝ * Complex.I)
  have hU_int : ∫ ω, U ω ∂μ = charFun (μ.map X) t := by
    rw [charFun_apply, integral_map hX (by fun_prop)]
  have hprod_c : ((‖charFun (μ.map X) t‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : Ω × Ω, Complex.exp (⟪X p.1 - X p.2, t⟫_ℝ * Complex.I) ∂(μ.prod μ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hU_int, ← integral_conj,
      ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [U, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
    congr 1; ring
  have hint_c : Integrable (fun p : Ω × Ω ↦
      Complex.exp (⟪X p.1 - X p.2, t⟫_ℝ * Complex.I)) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
    have hm1 : AEMeasurable (fun p : Ω × Ω ↦ X p.1) (μ.prod μ) :=
      hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm2 : AEMeasurable (fun p : Ω × Ω ↦ X p.2) (μ.prod μ) :=
      hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_fst.sub continuous_snd).inner continuous_const)).mul
        continuous_const)).measurable.comp_aemeasurable (hm1.prodMk hm2)).aestronglyMeasurable
  have hre_pt : ∀ p : Ω × Ω,
      (Complex.exp (⟪X p.1 - X p.2, t⟫_ℝ * Complex.I)).re = Real.cos ⟪t, X p.1 - X p.2⟫_ℝ := by
    intro p
    rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, real_inner_comm]
    ring
  have hnorm_eq : ‖charFun (μ.map X) t‖ ^ 2 =
      ∫ p : Ω × Ω, Real.cos ⟪t, X p.1 - X p.2⟫_ℝ ∂(μ.prod μ) := by
    have hre := congrArg Complex.re hprod_c
    rw [Complex.ofReal_re] at hre
    have hcomm := Complex.reCLM.integral_comp_comm hint_c
    change ∫ p : Ω × Ω, (Complex.exp (⟪X p.1 - X p.2, t⟫_ℝ * Complex.I)).re ∂(μ.prod μ) =
      (∫ p : Ω × Ω, Complex.exp (⟪X p.1 - X p.2, t⟫_ℝ * Complex.I) ∂(μ.prod μ)).re at hcomm
    rw [hre, ← hcomm]
    exact integral_congr_ae (ae_of_all _ fun p ↦ hre_pt p)
  have hint_cos : Integrable (fun p : Ω × Ω ↦ Real.cos ⟪t, X p.1 - X p.2⟫_ℝ) (μ.prod μ) :=
    (Complex.reCLM.integrable_comp hint_c).congr (ae_of_all _ fun p ↦ hre_pt p)
  rw [integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ, one_smul,
    hnorm_eq]

private lemma lintegral_one_sub_norm_sq_charFun_mul_distCovWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p)
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : Measurable X) :
    ∫⁻ t : EuclideanSpace ℝ (Fin p),
      ENNReal.ofReal ((1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) =
      ∫⁻ q : Ω × Ω, ENNReal.ofReal ‖X q.1 - X q.2‖ ∂(μ.prod μ) := by
  have hrewrite : ∀ t : EuclideanSpace ℝ (Fin p),
      ENNReal.ofReal ((1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) =
        ∫⁻ q : Ω × Ω,
          ENNReal.ofReal ((1 - Real.cos ⟪t, X q.1 - X q.2⟫_ℝ) * distCovWeight p t)
          ∂(μ.prod μ) := by
    intro t
    have hint_q : Integrable (fun q : Ω × Ω ↦
        (1 - Real.cos ⟪t, X q.1 - X q.2⟫_ℝ) * distCovWeight p t) (μ.prod μ) := by
      refine (integrable_const (2 * distCovWeight p t)).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · have hinner_q : Measurable (fun q : Ω × Ω ↦ ⟪t, X q.1 - X q.2⟫_ℝ) :=
          (continuous_const.inner continuous_id).measurable.comp
            ((hX.comp measurable_fst).sub (hX.comp measurable_snd))
        exact ((measurable_const.sub (Real.continuous_cos.measurable.comp hinner_q)).mul
          measurable_const).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          (distCovWeight_nonneg p t))]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos ⟪t, X q.1 - X q.2⟫_ℝ])
          (distCovWeight_nonneg p t)
    rw [one_sub_norm_charFun_sq_eq_integral_prod hX.aemeasurable t, ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun q ↦
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (distCovWeight_nonneg p t))]
  simp_rw [hrewrite]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun q ↦ ?_
    have hnn : ∀ t : EuclideanSpace ℝ (Fin p),
        0 ≤ (1 - Real.cos ⟪t, X q.1 - X q.2⟫_ℝ) * distCovWeight p t :=
      fun t ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (distCovWeight_nonneg p t)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_one_sub_cos_mul_distCovWeight hp (X q.1 - X q.2)) (ae_of_all _ hnn),
      integral_one_sub_cos_mul_distCovWeight hp]
  · refine Measurable.aemeasurable ?_
    have hinner : Measurable (fun z : EuclideanSpace ℝ (Fin p) × (Ω × Ω) ↦
        ⟪z.1, X z.2.1 - X z.2.2⟫_ℝ) :=
      continuous_inner.measurable.comp
        (measurable_fst.prodMk ((hX.comp (measurable_fst.comp measurable_snd)).sub
          (hX.comp (measurable_snd.comp measurable_snd))))
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (Real.continuous_cos.measurable.comp hinner)).mul
        ((measurable_distCovWeight p).comp measurable_fst))

/-- Integrability of `(1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t` for any integrable
measurable random vector `X : Ω → EuclideanSpace ℝ (Fin p)` (`p ≥ 1`). -/
theorem integrable_one_sub_norm_sq_charFun_mul_distCovWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p)
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : Measurable X) (hX_int : Integrable X μ) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) := by
  have hprod_int : Integrable (fun q : Ω × Ω ↦ ‖X q.1 - X q.2‖) (μ.prod μ) :=
    ((hX_int.comp_fst μ).sub (hX_int.comp_snd μ)).norm
  have hm : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) :=
    (measurable_const.sub ((measurable_charFun.norm).pow_const 2)).mul (measurable_distCovWeight p)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnn : ∀ t : EuclideanSpace ℝ (Fin p),
      0 ≤ (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t := fun t ↦ by
    have hle := norm_charFun_le_one (μ := μ.map X) t
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (charFun (μ.map X) t)]))
      (distCovWeight_nonneg p t)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn),
    lintegral_one_sub_norm_sq_charFun_mul_distCovWeight hp hX,
    ← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Exact marginal singular integral identity:
`∫ t, (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t = ∫ q, ‖X q.1 - X q.2‖ ∂(μ.prod μ)`. -/
theorem integral_one_sub_norm_sq_charFun_mul_distCovWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p)
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : Measurable X) (hX_int : Integrable X μ) :
    ∫ t : EuclideanSpace ℝ (Fin p),
      (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t =
      ∫ q : Ω × Ω, ‖X q.1 - X q.2‖ ∂(μ.prod μ) := by
  have hprod_int : Integrable (fun q : Ω × Ω ↦ ‖X q.1 - X q.2‖) (μ.prod μ) :=
    ((hX_int.comp_fst μ).sub (hX_int.comp_snd μ)).norm
  have hnn : ∀ t : EuclideanSpace ℝ (Fin p),
      0 ≤ (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t := fun t ↦ by
    have hle := norm_charFun_le_one (μ := μ.map X) t
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (charFun (μ.map X) t)]))
      (distCovWeight_nonneg p t)
  have h := ofReal_integral_eq_lintegral_ofReal
    (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hp hX hX_int) (ae_of_all _ hnn)
  rw [lintegral_one_sub_norm_sq_charFun_mul_distCovWeight hp hX,
    ← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ fun _ ↦ norm_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (integral_nonneg fun _ ↦ norm_nonneg _)).mp h

/-- First-moment upper bound on the marginal singular integral:
`∫ t, (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t ≤ 2 * ∫ ω, ‖X ω‖ ∂μ`. -/
theorem integral_one_sub_norm_sq_charFun_mul_distCovWeight_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p)
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : Measurable X) (hX_int : Integrable X μ) :
    ∫ t : EuclideanSpace ℝ (Fin p),
      (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t ≤
      2 * ∫ ω, ‖X ω‖ ∂μ := by
  rw [integral_one_sub_norm_sq_charFun_mul_distCovWeight hp hX hX_int]
  have h1 : Integrable (fun q : Ω × Ω ↦ ‖X q.1‖) (μ.prod μ) := hX_int.norm.comp_fst μ
  have h2 : Integrable (fun q : Ω × Ω ↦ ‖X q.2‖) (μ.prod μ) := hX_int.norm.comp_snd μ
  calc
    ∫ q : Ω × Ω, ‖X q.1 - X q.2‖ ∂(μ.prod μ)
        ≤ ∫ q : Ω × Ω, (‖X q.1‖ + ‖X q.2‖) ∂(μ.prod μ) :=
          integral_mono (((hX_int.comp_fst μ).sub (hX_int.comp_snd μ)).norm) (h1.add h2)
            fun q ↦ norm_sub_le (X q.1) (X q.2)
    _ = (∫ q : Ω × Ω, ‖X q.1‖ ∂(μ.prod μ)) + ∫ q : Ω × Ω, ‖X q.2‖ ∂(μ.prod μ) :=
          integral_add h1 h2
    _ = 2 * ∫ ω, ‖X ω‖ ∂μ := by
          rw [integral_fun_fst (fun ω ↦ ‖X ω‖), integral_fun_snd (fun ω ↦ ‖X ω‖),
            probReal_univ, one_smul]
          ring

/-- Continuity of the joint characteristic function `(t, s) ↦ jointCharFun X Y μ t s` under any
finite measure `μ`. -/
theorem continuous_jointCharFun {Ω E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y) :
    Continuous (fun z : E × F ↦ jointCharFun X Y μ z.1 z.2) := by
  refine continuous_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · intro z
    exact ((Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)).add
        (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const))).mul
        continuous_const)).measurable.comp (hX.prodMk hY)).aestronglyMeasurable
  · intro z
    exact ae_of_all _ fun ω ↦ by
      rw [← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I]
  · exact ae_of_all _ fun ω ↦ by fun_prop

/-- Integrability of the population distance covariance integrand whenever `X` and `Y` are
measurable and integrable (`p ≥ 1`, `q ≥ 1`). -/
theorem integrable_distCovSq_integrand {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : Measurable X) (hY : Measurable Y) (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
        (distCovWeight p z.1 * distCovWeight q z.2)) := by
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * distCovWeight p z.1) *
      ((1 - ‖charFun (μ.map Y) z.2‖ ^ 2) * distCovWeight q z.2)) :=
    (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hp hX hX_int).mul_prod
      (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hq hY hY_int)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
        (distCovWeight p z.1 * distCovWeight q z.2)) := by
    have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        jointCharFun X Y μ z.1 z.2) := (continuous_jointCharFun hX hY).measurable
    have h2 : Measurable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        charFun (μ.map X) z.1 * charFun (μ.map Y) z.2) :=
      ((measurable_charFun (μ := μ.map X)).comp measurable_fst).mul
        ((measurable_charFun (μ := μ.map Y)).comp measurable_snd)
    exact (((h1.sub h2).norm).pow_const 2).mul
      (((measurable_distCovWeight p).comp measurable_fst).mul
        ((measurable_distCovWeight q).comp measurable_snd))
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hw_nn : 0 ≤ distCovWeight p z.1 * distCovWeight q z.2 :=
    mul_nonneg (distCovWeight_nonneg p z.1) (distCovWeight_nonneg q z.2)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
  have hcs := norm_jointCharFun_sub_mul_sq_le (μ := μ) hX.aemeasurable hY.aemeasurable z.1 z.2
  calc
    ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
        (distCovWeight p z.1 * distCovWeight q z.2)
        ≤ ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * (1 - ‖charFun (μ.map Y) z.2‖ ^ 2)) *
            (distCovWeight p z.1 * distCovWeight q z.2) :=
          mul_le_mul_of_nonneg_right hcs hw_nn
    _ = ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * distCovWeight p z.1) *
          ((1 - ‖charFun (μ.map Y) z.2‖ ^ 2) * distCovWeight q z.2) := by ring

/-- **Cauchy–Schwarz finiteness bound** for population distance covariance: for integrable
measurable random vectors `X` and `Y` (`p ≥ 1`, `q ≥ 1`),
`distCovSq X Y μ ≤ 4 * (∫ ω, ‖X ω‖ ∂μ) * (∫ ω, ‖Y ω‖ ∂μ)`. -/
theorem distCovSq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : Measurable X) (hY : Measurable Y) (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    distCovSq X Y μ ≤ 4 * (∫ ω, ‖X ω‖ ∂μ) * (∫ ω, ‖Y ω‖ ∂μ) := by
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * distCovWeight p z.1) *
      ((1 - ‖charFun (μ.map Y) z.2‖ ^ 2) * distCovWeight q z.2)) :=
    (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hp hX hX_int).mul_prod
      (integrable_one_sub_norm_sq_charFun_mul_distCovWeight hq hY hY_int)
  have hle1 : distCovSq X Y μ ≤
      (∫ t : EuclideanSpace ℝ (Fin p), (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) *
      (∫ s : EuclideanSpace ℝ (Fin q), (1 - ‖charFun (μ.map Y) s‖ ^ 2) * distCovWeight q s) := by
    rw [distCovSq_def, ← integral_prod_mul]
    refine integral_mono (integrable_distCovSq_integrand hp hq hX hY hX_int hY_int) hdom fun z ↦ ?_
    have hw_nn : 0 ≤ distCovWeight p z.1 * distCovWeight q z.2 :=
      mul_nonneg (distCovWeight_nonneg p z.1) (distCovWeight_nonneg q z.2)
    have hcs := norm_jointCharFun_sub_mul_sq_le (μ := μ) hX.aemeasurable hY.aemeasurable z.1 z.2
    calc
      ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
          (distCovWeight p z.1 * distCovWeight q z.2)
          ≤ ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * (1 - ‖charFun (μ.map Y) z.2‖ ^ 2)) *
              (distCovWeight p z.1 * distCovWeight q z.2) :=
            mul_le_mul_of_nonneg_right hcs hw_nn
      _ = ((1 - ‖charFun (μ.map X) z.1‖ ^ 2) * distCovWeight p z.1) *
            ((1 - ‖charFun (μ.map Y) z.2‖ ^ 2) * distCovWeight q z.2) := by ring
  have hX_bd := integral_one_sub_norm_sq_charFun_mul_distCovWeight_le hp hX hX_int
  have hY_bd := integral_one_sub_norm_sq_charFun_mul_distCovWeight_le hq hY hY_int
  have hY_nn : 0 ≤ ∫ s : EuclideanSpace ℝ (Fin q),
      (1 - ‖charFun (μ.map Y) s‖ ^ 2) * distCovWeight q s := by
    rw [integral_one_sub_norm_sq_charFun_mul_distCovWeight hq hY hY_int]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have hX_norm_nn : 0 ≤ 2 * ∫ ω, ‖X ω‖ ∂μ :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)
  calc
    distCovSq X Y μ
        ≤ (∫ t, (1 - ‖charFun (μ.map X) t‖ ^ 2) * distCovWeight p t) *
            (∫ s, (1 - ‖charFun (μ.map Y) s‖ ^ 2) * distCovWeight q s) := hle1
    _ ≤ (2 * ∫ ω, ‖X ω‖ ∂μ) * (2 * ∫ ω, ‖Y ω‖ ∂μ) := mul_le_mul hX_bd hY_bd hY_nn hX_norm_nn
    _ = 4 * (∫ ω, ‖X ω‖ ∂μ) * (∫ ω, ‖Y ω‖ ∂μ) := by ring

/-- **Székely–Rizzo–Bakirov Independence Characterization**: for integrable measurable random
vectors `X : Ω → EuclideanSpace ℝ (Fin p)` and `Y : Ω → EuclideanSpace ℝ (Fin q)` (`p ≥ 1`,
`q ≥ 1`) on a probability space, `distCovSq X Y μ = 0 ↔ X ⟂ᵢ[μ] Y`. -/
theorem distCovSq_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : Measurable X) (hY : Measurable Y) (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    distCovSq X Y μ = 0 ↔ X ⟂ᵢ[μ] Y := by
  have hchar_eq : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      charFun (μ.map (fun ω ↦ WithLp.toLp 2 (X ω, Y ω))) z =
      jointCharFun X Y μ (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
    intro z
    have hXY : AEMeasurable (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) μ :=
      ((MeasurableEquiv.toLp 2 _).measurable.comp (hX.prodMk hY)).aemeasurable
    rw [charFun_apply, jointCharFun_def, integral_map hXY (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [WithLp.prod_inner_apply]
  have hindep_iff : X ⟂ᵢ[μ] Y ↔ ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      jointCharFun X Y μ z.1 z.2 = charFun (μ.map X) z.1 * charFun (μ.map Y) z.2 := by
    rw [indepFun_iff_charFun_prod hX.aemeasurable hY.aemeasurable]
    exact ⟨fun h z ↦ by simpa [hchar_eq] using h (WithLp.toLp 2 z),
      fun h z ↦ by rw [hchar_eq]; exact h (WithLp.ofLp z)⟩
  rw [hindep_iff]
  constructor
  · intro h0
    rw [distCovSq_def] at h0
    set G : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ := fun z ↦
      ‖jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2‖ ^ 2 *
        (distCovWeight p z.1 * distCovWeight q z.2)
    have hint : Integrable G volume := integrable_distCovSq_integrand hp hq hX hY hX_int hY_int
    have hnn : ∀ z, 0 ≤ G z := fun z ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (distCovWeight_nonneg p z.1)
        (distCovWeight_nonneg q z.2))
    have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q), G z = 0 := by
      have hG0 : G =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ) :=
        (integral_eq_zero_iff_of_nonneg (f := G) (μ := volume) hnn hint).mp h0
      filter_upwards [hG0] with z hz
      exact hz
    have hne1 : ∀ᵐ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q), z.1 ≠ 0 := by
      have h0p : ∀ᵐ t : EuclideanSpace ℝ (Fin p), t ≠ 0 := by
        rw [ae_iff]; convert volume_singleton_zero_euclideanSpace hp using 2; ext t; simp
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae h0p
    have hne2 : ∀ᵐ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q), z.2 ≠ 0 := by
      have h0q : ∀ᵐ s : EuclideanSpace ℝ (Fin q), s ≠ 0 := by
        rw [ae_iff]; convert volume_singleton_zero_euclideanSpace hq using 2; ext s; simp
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae h0q
    have hae_diff : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2) =ᵐ[volume]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hae, hne1, hne2] with z hz hz1 hz2
      have hw_pos : 0 < distCovWeight p z.1 * distCovWeight q z.2 :=
        mul_pos (distCovWeight_pos hz1) (distCovWeight_pos hz2)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hw_pos.ne'))
    have hcontX : Continuous (charFun (μ.map X)) := by
      have h := (continuous_jointCharFun hX hY (μ := μ)).comp
        (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin q)))))
      exact h.congr fun t ↦ jointCharFun_zero_right hX.aemeasurable t
    have hcontY : Continuous (charFun (μ.map Y)) := by
      have h := (continuous_jointCharFun hX hY (μ := μ)).comp
        ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin p)))).prodMk continuous_id)
      exact h.congr fun s ↦ jointCharFun_zero_left hY.aemeasurable s
    have hcont_diff : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        jointCharFun X Y μ z.1 z.2 - charFun (μ.map X) z.1 * charFun (μ.map Y) z.2) :=
      (continuous_jointCharFun hX hY).sub
        ((hcontX.comp continuous_fst).mul (hcontY.comp continuous_snd))
    have hall := Measure.eq_of_ae_eq hae_diff hcont_diff continuous_const
    intro z
    exact sub_eq_zero.mp (congrFun hall z)
  · intro h
    rw [distCovSq_def]
    simp [h]

private lemma norm_sq_avg_sub_prod_symm {κ : Type*} [Fintype κ] [Nonempty κ]
    (α β : κ → ℝ) :
    (‖((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp (((α j + β j : ℝ) : ℂ) * Complex.I) -
      (((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp ((α j : ℂ) * Complex.I)) *
      (((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp ((β j : ℂ) * Complex.I))‖ ^ 2 +
     ‖((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp (((-α j + β j : ℝ) : ℂ) * Complex.I) -
      (((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp (((-α j : ℝ) : ℂ) * Complex.I)) *
      (((Fintype.card κ : ℝ)⁻¹ : ℂ) * ∑ j, Complex.exp ((β j : ℂ) * Complex.I))‖ ^ 2) / 2 =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ *
        ∑ j, ∑ k, (1 - Real.cos (α j - α k)) * (1 - Real.cos (β j - β k)) +
      (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, (1 - Real.cos (α j - α k))) *
      (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, (1 - Real.cos (β j - β k))) -
      2 * (((Fintype.card κ : ℝ) ^ 3)⁻¹ *
        ∑ j, ∑ k, ∑ l, (1 - Real.cos (α j - α k)) * (1 - Real.cos (β j - β l))) := by
  set n : ℝ := (Fintype.card κ : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp_re : ∀ θ : ℝ, (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := fun θ ↦ by
    rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm_sum : ∀ γ : κ → ℝ,
      ‖((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((γ j : ℂ) * Complex.I)‖ ^ 2 =
      (n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (γ j - γ k) := by
    intro γ
    have h1 : ((‖((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((γ j : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        (((n ^ 2)⁻¹ : ℝ) : ℂ) *
          ∑ j, ∑ k, Complex.exp (((γ j - γ k : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul, Complex.conj_ofReal, map_sum]
      have hmul : (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((γ j : ℂ) * Complex.I)) *
          (((n⁻¹ : ℝ) : ℂ) * ∑ k, conj (Complex.exp ((γ k : ℂ) * Complex.I))) =
          (((n ^ 2)⁻¹ : ℝ) : ℂ) *
            ((∑ j, Complex.exp ((γ j : ℂ) * Complex.I)) *
              (∑ k, conj (Complex.exp ((γ k : ℂ) * Complex.I)))) := by
        push_cast; ring
      rw [hmul, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
        Complex.ofReal_sub]
      congr 1; ring
    have hre := congrArg Complex.re h1
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, hexp_re] using hre
  have hcross_re : ∀ γ δ : κ → ℝ,
      ((((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I)) *
        conj ((((n⁻¹ : ℝ) : ℂ) * ∑ k, Complex.exp ((γ k : ℂ) * Complex.I)) *
              (((n⁻¹ : ℝ) : ℂ) * ∑ l, Complex.exp ((δ l : ℂ) * Complex.I)))).re =
      (n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos ((γ j - γ k) + (δ j - δ l)) := by
    intro γ δ
    have h1 : (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I)) *
        conj ((((n⁻¹ : ℝ) : ℂ) * ∑ k, Complex.exp ((γ k : ℂ) * Complex.I)) *
              (((n⁻¹ : ℝ) : ℂ) * ∑ l, Complex.exp ((δ l : ℂ) * Complex.I))) =
        (((n ^ 3)⁻¹ : ℝ) : ℂ) *
          ∑ j, ∑ k, ∑ l, Complex.exp ((((γ j - γ k) + (δ j - δ l) : ℝ) : ℂ) * Complex.I) := by
      simp only [map_mul, Complex.conj_ofReal, map_sum]
      have hfac : (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I)) *
          ((((n⁻¹ : ℝ) : ℂ) * ∑ k, conj (Complex.exp ((γ k : ℂ) * Complex.I))) *
           (((n⁻¹ : ℝ) : ℂ) * ∑ l, conj (Complex.exp ((δ l : ℂ) * Complex.I)))) =
          (((n ^ 3)⁻¹ : ℝ) : ℂ) *
            ((∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I)) *
              ((∑ k, conj (Complex.exp ((γ k : ℂ) * Complex.I))) *
               (∑ l, conj (Complex.exp ((δ l : ℂ) * Complex.I))))) := by
        push_cast; ring
      rw [hfac]; congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.re_sum, hexp_re]
  have hexpand_sq : ∀ γ δ : κ → ℝ,
      ‖((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I) -
        (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((γ j : ℂ) * Complex.I)) *
        (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((δ j : ℂ) * Complex.I))‖ ^ 2 =
      (n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos ((γ j - γ k) + (δ j - δ k)) +
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (γ j - γ k)) *
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (δ j - δ k)) -
        2 * ((n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos ((γ j - γ k) + (δ j - δ l))) := by
    intro γ δ
    set A : ℂ := ((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp (((γ j + δ j : ℝ) : ℂ) * Complex.I)
    set B : ℂ := (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((γ j : ℂ) * Complex.I)) *
        (((n⁻¹ : ℝ) : ℂ) * ∑ j, Complex.exp ((δ j : ℂ) * Complex.I))
    have hsq : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (A * conj B).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    rw [hsq]
    have hA : ‖A‖ ^ 2 = (n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos ((γ j - γ k) + (δ j - δ k)) := by
      simpa only [show ∀ j k, (γ j + δ j) - (γ k + δ k) = (γ j - γ k) + (δ j - δ k) from
        fun j k ↦ by ring] using hnorm_sum (fun j ↦ γ j + δ j)
    have hB : ‖B‖ ^ 2 = ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (γ j - γ k)) *
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (δ j - δ k)) := by
      rw [norm_mul, mul_pow, hnorm_sum γ, hnorm_sum δ]
    rw [hA, hB, hcross_re γ δ]
  have hcos_avg : ∀ u v : ℝ, (Real.cos (u + v) + Real.cos (-u + v)) / 2 =
      Real.cos u * Real.cos v := fun u v ↦ by
    rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
  rw [show (((Fintype.card κ : ℝ)⁻¹ : ℂ)) = ((n⁻¹ : ℝ) : ℂ) by simp [n],
    hexpand_sq α β, hexpand_sq (fun j ↦ -α j) β]
  have hneg_sub : ∀ j k, (-α j) - (-α k) = -(α j - α k) := fun j k ↦ by ring
  simp_rw [hneg_sub, Real.cos_neg]
  have havg2 : ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos ((α j - α k) + (β j - β k)) +
      (n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (-(α j - α k) + (β j - β k))) / 2 =
      (n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (α j - α k) * Real.cos (β j - β k) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ hcos_avg (α j - α k) (β j - β k)
  have havg3 : ((n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos ((α j - α k) + (β j - β l)) +
      (n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos (-(α j - α k) + (β j - β l))) / 2 =
      (n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos (α j - α k) * Real.cos (β j - β l) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ hcos_avg (α j - α k) (β j - β l)
  set a : κ → κ → ℝ := fun j k ↦ 1 - Real.cos (α j - α k)
  set b : κ → κ → ℝ := fun j k ↦ 1 - Real.cos (β j - β k)
  have hcomb :
      ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos ((α j - α k) + (β j - β k)) +
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (α j - α k)) *
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (β j - β k)) -
        2 * ((n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos ((α j - α k) + (β j - β l))) +
       ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (-(α j - α k) + (β j - β k)) +
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (α j - α k)) *
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, Real.cos (β j - β k)) -
        2 * ((n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, Real.cos (-(α j - α k) + (β j - β l))))) / 2 =
      (n ^ 2)⁻¹ * ∑ j, ∑ k, (1 - a j k) * (1 - b j k) +
        ((n ^ 2)⁻¹ * ∑ j, ∑ k, (1 - a j k)) * ((n ^ 2)⁻¹ * ∑ j, ∑ k, (1 - b j k)) -
        2 * ((n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, (1 - a j k) * (1 - b j l)) := by
    have h1 : ∀ j k, 1 - a j k = Real.cos (α j - α k) := fun j k ↦ by simp [a]
    have h2 : ∀ j k, 1 - b j k = Real.cos (β j - β k) := fun j k ↦ by simp [b]
    simp_rw [h1, h2]
    linarith [havg2, havg3]
  rw [hcomb]
  have hS1 : (n ^ 2)⁻¹ * ∑ j, ∑ k, (1 - a j k) * (1 - b j k) =
      1 - (n ^ 2)⁻¹ * ∑ j, ∑ k, a j k - (n ^ 2)⁻¹ * ∑ j, ∑ k, b j k +
        (n ^ 2)⁻¹ * ∑ j, ∑ k, a j k * b j k := by
    simp_rw [show ∀ j k, (1 - a j k) * (1 - b j k) = 1 - a j k - b j k + a j k * b j k from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    change (n ^ 2)⁻¹ * (n * n - ∑ j, ∑ k, a j k - ∑ j, ∑ k, b j k + ∑ j, ∑ k, a j k * b j k) = _
    field_simp
  have hS2 : ∀ γ : κ → κ → ℝ, (n ^ 2)⁻¹ * ∑ j, ∑ k, (1 - γ j k) =
      1 - (n ^ 2)⁻¹ * ∑ j, ∑ k, γ j k := fun γ ↦ by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (n ^ 2)⁻¹ * (n * n - ∑ j, ∑ k, γ j k) = _; field_simp
  have hS3 : (n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, (1 - a j k) * (1 - b j l) =
      1 - (n ^ 2)⁻¹ * ∑ j, ∑ k, a j k - (n ^ 2)⁻¹ * ∑ j, ∑ l, b j l +
        (n ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, a j k * b j l := by
    simp_rw [show ∀ j k l, (1 - a j k) * (1 - b j l) = 1 - a j k - b j l + a j k * b j l from
      fun _ _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpa : ∑ j, ∑ k, n * a j k = n * ∑ j, ∑ k, a j k := by simp_rw [← Finset.mul_sum]
    have hpb : ∑ j, n * ∑ l, b j l = n * ∑ j, ∑ l, b j l := by simp_rw [← Finset.mul_sum]
    change (n ^ 3)⁻¹ * (n * (n * n) - (∑ j, ∑ k, n * a j k) - (∑ j, n * ∑ l, b j l) +
      ∑ j, ∑ k, ∑ l, a j k * b j l) = _
    rw [hpa, hpb]; field_simp
  rw [hS1, hS2 a, hS2 b, hS3]; ring

/-- **Székely–Rizzo–Bakirov Exact Empirical Identity**: for any nonempty finite paired sample
`(x, y)` in `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)` (`p ≥ 1`, `q ≥ 1`), the squared
sample distance covariance equals the population squared distance covariance of the coordinate
projections under the joint empirical probability measure. -/
theorem empiricalDistCovSq_eq_distCovSq_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (x : κ → EuclideanSpace ℝ (Fin p)) (y : κ → EuclideanSpace ℝ (Fin q)) :
    empiricalDistCovSq x y =
      distCovSq Prod.fst Prod.snd
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (x i, y i)) :
          Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) := by
  let μhat : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (x i, y i)) :
      Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
  have hjoint : ∀ t s, jointCharFun Prod.fst Prod.snd μhat t s =
      ((Fintype.card κ : ℝ)⁻¹ : ℂ) *
        ∑ i, Complex.exp (((⟪x i, t⟫_ℝ + ⟪y i, s⟫_ℝ : ℝ) : ℂ) * Complex.I) := fun t s ↦ by
    rw [jointCharFun_def, TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop)]
    simp [Complex.real_smul]
  have hmargX : ∀ t, charFun (μhat.map Prod.fst) t = ((Fintype.card κ : ℝ)⁻¹ : ℂ) *
      ∑ i, Complex.exp ((⟪x i, t⟫_ℝ : ℂ) * Complex.I) := fun t ↦ by
    rw [← jointCharFun_zero_right measurable_fst.aemeasurable (Y := Prod.snd), hjoint]; simp
  have hmargY : ∀ s, charFun (μhat.map Prod.snd) s = ((Fintype.card κ : ℝ)⁻¹ : ℂ) *
      ∑ i, Complex.exp ((⟪y i, s⟫_ℝ : ℂ) * Complex.I) := fun s ↦ by
    rw [← jointCharFun_zero_left measurable_snd.aemeasurable (X := Prod.fst), hjoint]; simp
  have hX_int : Integrable Prod.fst μhat := by
    rw [show μhat = _ from TauCeti.Probability.empiricalMeasureOfFintype_toMeasure _]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  have hY_int : Integrable Prod.snd μhat := by
    rw [show μhat = _ from TauCeti.Probability.empiricalMeasureOfFintype_toMeasure _]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  have hint := integrable_distCovSq_integrand hp hq measurable_fst measurable_snd hX_int hY_int
  set F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ := fun z ↦
    ‖jointCharFun Prod.fst Prod.snd μhat z.1 z.2 -
      charFun (μhat.map Prod.fst) z.1 * charFun (μhat.map Prod.snd) z.2‖ ^ 2 *
      (distCovWeight p z.1 * distCovWeight q z.2)
  have hmp_neg : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ (-z.1, z.2))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hemb_neg : MeasurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ (-z.1, z.2)) :=
    (Homeomorph.prodCongr (Homeomorph.neg _) (Homeomorph.refl _)).measurableEmbedding
  have hsymm : distCovSq Prod.fst Prod.snd μhat = ∫ z, (F z + F (-z.1, z.2)) / 2 := by
    let τ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) →
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) := fun z ↦ (-z.1, z.2)
    have hint_neg : Integrable (fun z ↦ F (τ z)) volume :=
      (hmp_neg.integrable_comp_emb hemb_neg).mpr hint
    have hint_eq : ∫ z, F (τ z) = ∫ z, F z := hmp_neg.integral_comp hemb_neg F
    change distCovSq Prod.fst Prod.snd μhat = ∫ z, (F z + F (τ z)) / 2
    rw [distCovSq_def, integral_div, integral_add hint hint_neg, hint_eq]
    change ∫ z, F z = ((∫ z, F z) + ∫ z, F z) / 2; ring
  rw [hsymm, empiricalDistCovSq_eq_vStat]
  let kX (a b : κ) (t : EuclideanSpace ℝ (Fin p)) : ℝ :=
    (1 - Real.cos ⟪t, x a - x b⟫_ℝ) * distCovWeight p t
  let kY (c d : κ) (s : EuclideanSpace ℝ (Fin q)) : ℝ :=
    (1 - Real.cos ⟪s, y c - y d⟫_ℝ) * distCovWeight q s
  let gX (t : EuclideanSpace ℝ (Fin p)) : ℝ :=
    ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, kX j k t
  let gY (s : EuclideanSpace ℝ (Fin q)) : ℝ :=
    ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, kY j k s
  let f1 (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
    ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, kX j k z.1 * kY j k z.2
  let f2 (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ := gX z.1 * gY z.2
  let f3 (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
    2 * (((Fintype.card κ : ℝ) ^ 3)⁻¹ * ∑ j, ∑ k, ∑ l, kX j k z.1 * kY j l z.2)
  have hpt : ∀ z, (F z + F (-z.1, z.2)) / 2 = (f1 z + f2 z) - f3 z := by
    intro z
    simp only [F, f1, f2, f3, gX, gY, kX, kY, distCovWeight_neg, hjoint, hmargX, hmargY,
      inner_neg_right]
    rw [show ∀ a b w : ℝ, (a * w + b * w) / 2 = ((a + b) / 2) * w from fun _ _ _ ↦ by ring,
      norm_sq_avg_sub_prod_symm (fun i ↦ ⟪x i, z.1⟫_ℝ) (fun i ↦ ⟪y i, z.2⟫_ℝ)]
    have hx : ∀ j k, ⟪x j, z.1⟫_ℝ - ⟪x k, z.1⟫_ℝ = ⟪z.1, x j - x k⟫_ℝ := fun j k ↦ by
      rw [← inner_sub_left, real_inner_comm]
    have hy : ∀ j k, ⟪y j, z.2⟫_ℝ - ⟪y k, z.2⟫_ℝ = ⟪z.2, y j - y k⟫_ℝ := fun j k ↦ by
      rw [← inner_sub_left, real_inner_comm]
    simp_rw [hx, hy]
    have hdist2 : ∀ (c : ℝ) (f : κ → κ → ℝ) (w : ℝ),
        (c * ∑ j, ∑ k, f j k) * w = c * ∑ j, ∑ k, f j k * w := fun c f w ↦ by
      rw [mul_assoc, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    have hdist3 : ∀ (c : ℝ) (f : κ → κ → κ → ℝ) (w : ℝ),
        (c * ∑ j, ∑ k, ∑ l, f j k l) * w = c * ∑ j, ∑ k, ∑ l, f j k l * w := fun c f w ↦ by
      rw [mul_assoc, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    rw [sub_mul, add_mul, mul_assoc (2 : ℝ), hdist2 _ _ (_ * _), hdist3]
    have hmid :
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, (1 - Real.cos ⟪z.1, x j - x k⟫_ℝ)) *
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, (1 - Real.cos ⟪z.2, y j - y k⟫_ℝ)) *
        (distCovWeight p z.1 * distCovWeight q z.2) =
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ *
          ∑ j, ∑ k, (1 - Real.cos ⟪z.1, x j - x k⟫_ℝ) * distCovWeight p z.1) *
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ *
          ∑ j, ∑ k, (1 - Real.cos ⟪z.2, y j - y k⟫_ℝ) * distCovWeight q z.2) := by
      rw [← hdist2 _ _ (distCovWeight p z.1), ← hdist2 _ _ (distCovWeight q z.2)]; ring
    rw [hmid]
    congr 1
    · congr 1; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · congr 1; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm_int : ∀ a b c d : κ, Integrable (fun z : EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin q) ↦ kX a b z.1 * kY c d z.2) := fun a b c d ↦
    (integrable_one_sub_cos_mul_distCovWeight hp (x a - x b)).mul_prod
      (integrable_one_sub_cos_mul_distCovWeight hq (y c - y d))
  have hterm_val : ∀ a b c d : κ, (∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      kX a b z.1 * kY c d z.2) = dist (x a) (x b) * dist (y c) (y d) := fun a b c d ↦ by
    rw [Measure.volume_eq_prod, integral_prod_mul (kX a b) (kY c d),
      integral_one_sub_cos_mul_distCovWeight hp, integral_one_sub_cos_mul_distCovWeight hq,
      dist_eq_norm, dist_eq_norm]
  have hgX_int : Integrable gX := (integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_one_sub_cos_mul_distCovWeight hp _).const_mul _
  have hgY_int : Integrable gY := (integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_one_sub_cos_mul_distCovWeight hq _).const_mul _
  have hgX_val : ∫ t, gX t = ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (x j) (x k) := by
    simp only [gX, kX]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_one_sub_cos_mul_distCovWeight hp _]
    simp_rw [integral_finsetSum _ fun k _ ↦ integrable_one_sub_cos_mul_distCovWeight hp _,
      integral_one_sub_cos_mul_distCovWeight hp, dist_eq_norm]
  have hgY_val : ∫ s, gY s = ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (y j) (y k) := by
    simp only [gY, kY]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_one_sub_cos_mul_distCovWeight hq _]
    simp_rw [integral_finsetSum _ fun k _ ↦ integrable_one_sub_cos_mul_distCovWeight hq _,
      integral_one_sub_cos_mul_distCovWeight hq, dist_eq_norm]
  have hI1 : Integrable f1 := (integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hterm_int j k j k).const_mul _
  have hI2 : Integrable f2 := hgX_int.mul_prod hgY_int
  have hI3 : Integrable f3 := ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hterm_int j k j l).const_mul _).const_mul _
  have hval1 : ∫ z, f1 z = ((Fintype.card κ : ℝ) ^ 2)⁻¹ *
      ∑ j, ∑ k, dist (x j) (x k) * dist (y j) (y k) := by
    simp only [f1]
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k j k]
    simp_rw [integral_finsetSum _ fun k _ ↦ hterm_int _ k _ k, hterm_val]
  have hval2 : ∫ z, f2 z =
      (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (x j) (x k)) *
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (y j) (y k)) := by
    simp only [f2]; rw [Measure.volume_eq_prod, integral_prod_mul gX gY, hgX_val, hgY_val]
  have hval3 : ∫ z, f3 z = 2 * (((Fintype.card κ : ℝ) ^ 3)⁻¹ *
      ∑ j, ∑ k, ∑ l, dist (x j) (x k) * dist (y j) (y l)) := by
    simp only [f3]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int j k j l]
    simp_rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int _ k _ l,
      integral_finsetSum _ fun l _ ↦ hterm_int _ _ _ l, hterm_val]
  simp_rw [hpt]
  have hI12 : Integrable (fun z ↦ f1 z + f2 z) := hI1.add hI2
  rw [integral_sub hI12 hI3, integral_add hI1 hI2, hval1, hval2, hval3]

/-- Nonnegativity of squared sample distance covariance on Euclidean spaces (`p ≥ 1`, `q ≥ 1`). -/
theorem empiricalDistCovSq_nonneg_euclidean {κ : Type*} [Fintype κ] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (x : κ → EuclideanSpace ℝ (Fin p)) (y : κ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ empiricalDistCovSq x y := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [empiricalDistCovSq_def]
  · rw [empiricalDistCovSq_eq_distCovSq_empirical hp hq x y]
    exact distCovSq_nonneg _ _ _

end ProbabilityTheory
