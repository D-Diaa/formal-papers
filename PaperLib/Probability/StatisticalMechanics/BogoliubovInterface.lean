module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Two-Sided Bogoliubov Interface Inequality and Thermodynamic Quality Factors

Classical measure-theoretic and bipartite quantum matrix formulations of the two-sided Bogoliubov
inequality for coupled Hamiltonians $H = H_0 + U$, together with thermodynamic quality factors and
corridor bounds.

## Main declarations

* `ProbabilityTheory.boltzmannPartition`, `ProbabilityTheory.boltzmannDensity`,
  `ProbabilityTheory.boltzmannMeasure`, `ProbabilityTheory.isProbabilityMeasure_boltzmannMeasure`,
  `ProbabilityTheory.interfaceFreeEnergy`: classical Boltzmann partition function, normalized
  density, Gibbs probability measure, and interface free-energy difference
  $\Delta F = -\beta^{-1} \log(Z / Z_0)$.
* `ProbabilityTheory.two_sided_bogoliubov_measure`,
  `ProbabilityTheory.two_sided_bogoliubov_measure_strict`,
  `ProbabilityTheory.boltzmannPartition_prod`, `ProbabilityTheory.boltzmannMeasure_prod`,
  `ProbabilityTheory.two_sided_bogoliubov_classical`: two-sided Bogoliubov bounds
  $\langle U \rangle_{H, \beta} \le \Delta F \le \langle U \rangle_{H_0, \beta}$ on general
  measure spaces and bipartite product spaces $(\Omega_1 \times \Omega_2, \mu_1 \otimes \mu_2)$.
* `Matrix.quantumInterfaceFreeEnergy`,
  `Matrix.quantumInterfaceFreeEnergy_eq_neg_inv_mul_log_div`,
  `Matrix.two_sided_bogoliubov_quantum`: bipartite quantum interface free energy and two-sided
  trace bracket
  $\mathrm{Re}\mathrm{Tr}(U \rho_{H, \beta}) \le \Delta F \le
  \mathrm{Re}\mathrm{Tr}(U (\rho_{H_1, \beta} \otimes \rho_{H_2, \beta}))$.
* `ProbabilityTheory.thermoQualityFactor`, `ProbabilityTheory.thermoQualityMax`,
  `ProbabilityTheory.thermoQualityMin`, `ProbabilityTheory.thermoQualityFactor_le_max`,
  `ProbabilityTheory.thermoQualityMin_le_of_same_sign`,
  `ProbabilityTheory.thermoQualityFactor_le_of_max_le`: thermodynamic quality factor and upper/lower
  corridor bounds, plus two-spin classical and two-qubit quantum witnesses and a sign-reversal
  counterexample.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

/-! ### 1. Classical Boltzmann Measures and Two-Sided Bogoliubov Inequality -/

namespace ProbabilityTheory

section ClassicalBoltzmann

/-- Classical Boltzmann partition function
$Z_\mu(H, \beta) = \int \exp(-\beta H(\omega))\,d\mu(\omega)$ for a reference measure $\mu$
and Hamiltonian $H : \Omega \to \mathbb{R}$ at inverse temperature $\beta \in \mathbb{R}$. -/
noncomputable def boltzmannPartition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) : ℝ :=
  ∫ ω, Real.exp (-β * H ω) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.boltzmannPartition`. -/
theorem boltzmannPartition_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) :
    boltzmannPartition μ H β = ∫ ω, Real.exp (-β * H ω) ∂μ := rfl

/-- The classical Boltzmann partition function vanishes under the zero measure. -/
@[simp, grind =]
theorem boltzmannPartition_zero_measure {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → ℝ) (β : ℝ) :
    boltzmannPartition (0 : Measure Ω) H β = 0 := by
  simp [boltzmannPartition_def]

/-- At inverse temperature $\beta = 0$, the Boltzmann partition function under a probability
measure equals $1$. -/
@[simp, grind =]
theorem boltzmannPartition_zero_beta {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → ℝ) :
    boltzmannPartition μ H 0 = 1 := by
  simp [boltzmannPartition_def]

/-- For a constant Hamiltonian $H \equiv c$ under a probability measure, the Boltzmann partition
function equals $\exp(-(\beta c))$. -/
@[simp]
theorem boltzmannPartition_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c β : ℝ) :
    boltzmannPartition μ (fun _ ↦ c) β = Real.exp (-(β * c)) := by
  simp [boltzmannPartition_def]

/-- The classical Boltzmann partition function is always nonnegative. -/
theorem boltzmannPartition_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) :
    0 ≤ boltzmannPartition μ H β :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Positivity of `boltzmannPartition μ H β` automatically implies Bochner integrability of the
unnormalized Boltzmann weight $\omega \mapsto \exp(-\beta H(\omega))$ with respect to $\mu$. -/
theorem integrable_exp_neg_mul_of_boltzmannPartition_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ} (hZ : 0 < boltzmannPartition μ H β) :
    Integrable (fun ω ↦ Real.exp (-β * H ω)) μ := by
  by_contra hnot
  have h0 : boltzmannPartition μ H β = 0 := integral_undef hnot
  linarith

/-- Whenever `μ ≠ 0` and $\omega \mapsto \exp(-\beta H(\omega))$ is $\mu$-integrable, the
Boltzmann partition function is strictly positive. -/
theorem boltzmannPartition_pos_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] {H : Ω → ℝ} {β : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (-β * H ω)) μ) :
    0 < boltzmannPartition μ H β :=
  integral_exp_pos hint

/-- Normalized Boltzmann probability density
$p_{\mu, H, \beta}(\omega) = Z_\mu(H, \beta)^{-1} \exp(-\beta H(\omega))$ with respect to $\mu$.
-/
noncomputable def boltzmannDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) : Ω → ℝ :=
  fun ω ↦ (boltzmannPartition μ H β)⁻¹ * Real.exp (-β * H ω)

/-- Definitional unfolding of `ProbabilityTheory.boltzmannDensity`. -/
theorem boltzmannDensity_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) :
    boltzmannDensity μ H β = fun ω ↦ (boltzmannPartition μ H β)⁻¹ * Real.exp (-β * H ω) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.boltzmannDensity`. -/
@[simp, grind =]
theorem boltzmannDensity_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) (ω : Ω) :
    boltzmannDensity μ H β ω = (boltzmannPartition μ H β)⁻¹ * Real.exp (-(β * H ω)) := by
  simp [boltzmannDensity_def]

/-- The normalized Boltzmann density is pointwise nonnegative. -/
theorem boltzmannDensity_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) (ω : Ω) :
    0 ≤ boltzmannDensity μ H β ω :=
  mul_nonneg (inv_nonneg.mpr (boltzmannPartition_nonneg μ H β)) (Real.exp_pos _).le

/-- Whenever `0 < boltzmannPartition μ H β`, the Boltzmann density is strictly positive everywhere.
-/
theorem boltzmannDensity_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (H : Ω → ℝ) (β : ℝ) (hZ : 0 < boltzmannPartition μ H β) (ω : Ω) :
    0 < boltzmannDensity μ H β ω :=
  mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

/-- Whenever `0 < boltzmannPartition μ H β`, the Boltzmann density is Bochner integrable with
respect to $\mu$. -/
theorem integrable_boltzmannDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ} (hZ : 0 < boltzmannPartition μ H β) :
    Integrable (boltzmannDensity μ H β) μ := by
  have hint := (integrable_exp_neg_mul_of_boltzmannPartition_pos hZ).const_mul
    (boltzmannPartition μ H β)⁻¹
  simpa [boltzmannDensity_def] using hint

/-- Whenever `0 < boltzmannPartition μ H β`, the integral of `boltzmannDensity μ H β` against
$\mu$ equals $1$. -/
theorem integral_boltzmannDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ} (hZ : 0 < boltzmannPartition μ H β) :
    ∫ ω, boltzmannDensity μ H β ω ∂μ = 1 := by
  simp_rw [boltzmannDensity_def, integral_const_mul, ← boltzmannPartition_def]
  exact inv_mul_cancel₀ hZ.ne'

/-- Normalized Boltzmann–Gibbs probability measure $\mu_{H, \beta} = p_{\mu, H, \beta}\,d\mu$
constructed via `MeasureTheory.Measure.withDensity`. -/
noncomputable def boltzmannMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (boltzmannDensity μ H β ω))

/-- Definitional unfolding of `ProbabilityTheory.boltzmannMeasure`. -/
theorem boltzmannMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (β : ℝ) :
    boltzmannMeasure μ H β =
      μ.withDensity (fun ω ↦ ENNReal.ofReal (boltzmannDensity μ H β ω)) :=
  rfl

/-- The Boltzmann measure under the zero reference measure is zero. -/
@[simp, grind =]
theorem boltzmannMeasure_zero_measure {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → ℝ) (β : ℝ) :
    boltzmannMeasure (0 : Measure Ω) H β = 0 := by
  simp [boltzmannMeasure_def]

/-- Whenever `0 < boltzmannPartition μ H β`, `boltzmannMeasure μ H β` is a probability measure. -/
theorem isProbabilityMeasure_boltzmannMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ} (hZ : 0 < boltzmannPartition μ H β) :
    IsProbabilityMeasure (boltzmannMeasure μ H β) where
  measure_univ := by
    have hint : Integrable (boltzmannDensity μ H β) μ := integrable_boltzmannDensity hZ
    rw [boltzmannMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (boltzmannDensity_nonneg μ H β)),
      integral_boltzmannDensity hZ, ENNReal.ofReal_one]

/-- Expectation of `f : Ω → ℝ` under `boltzmannMeasure μ H β` expressed as a `μ`-integral against
`boltzmannDensity μ H β`. -/
theorem integral_boltzmannMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ} (hZ : 0 < boltzmannPartition μ H β)
    (f : Ω → ℝ) :
    ∫ ω, f ω ∂(boltzmannMeasure μ H β) = ∫ ω, boltzmannDensity μ H β ω * f ω ∂μ := by
  have hint : Integrable (boltzmannDensity μ H β) μ := integrable_boltzmannDensity hZ
  have hw_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (boltzmannDensity μ H β ω)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
  have hw_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (boltzmannDensity μ H β ω) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [boltzmannMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_top]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (boltzmannDensity_nonneg μ H β ω)]

/-- Classical interface free-energy difference $\Delta F = -\beta^{-1} \log(Z / Z_0)$ between a
coupled partition function $Z$ and decoupled reference partition function $Z_0$ at inverse
temperature $\beta$. -/
noncomputable def interfaceFreeEnergy (β Z Z₀ : ℝ) : ℝ :=
  -β⁻¹ * Real.log (Z / Z₀)

/-- Definitional unfolding of `ProbabilityTheory.interfaceFreeEnergy`. -/
theorem interfaceFreeEnergy_def (β Z Z₀ : ℝ) :
    interfaceFreeEnergy β Z Z₀ = -β⁻¹ * Real.log (Z / Z₀) := rfl

/-- At $\beta = 0$, the interface free energy vanishes by totalized division. -/
@[simp, grind =]
theorem interfaceFreeEnergy_zero_beta (Z Z₀ : ℝ) :
    interfaceFreeEnergy 0 Z Z₀ = 0 := by
  simp [interfaceFreeEnergy_def]

/-- When $Z = Z_0$, the interface free energy vanishes. -/
@[simp, grind =]
theorem interfaceFreeEnergy_self (β Z : ℝ) :
    interfaceFreeEnergy β Z Z = 0 := by
  by_cases hZ : Z = 0 <;> simp [interfaceFreeEnergy_def, hZ]

/-- For unit reference partition function $Z_0 = 1$, $\Delta F = -(\beta^{-1} \log Z)$. -/
@[simp, grind =]
theorem interfaceFreeEnergy_one_right (β Z : ℝ) :
    interfaceFreeEnergy β Z 1 = -(β⁻¹ * Real.log Z) := by
  simp [interfaceFreeEnergy_def]

private lemma integral_exp_neg_mul_sub_boltzmannMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H₀ U : Ω → ℝ} {β : ℝ} (c : ℝ)
    (hZ₀ : 0 < boltzmannPartition μ H₀ β) :
    ∫ ω, Real.exp (-β * (U ω - c)) ∂(boltzmannMeasure μ H₀ β) =
      Real.exp (β * c) *
        (boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β / boltzmannPartition μ H₀ β) := by
  rw [integral_boltzmannMeasure hZ₀]
  have hpw (ω : Ω) :
      boltzmannDensity μ H₀ β ω * Real.exp (-β * (U ω - c)) =
        ((boltzmannPartition μ H₀ β)⁻¹ * Real.exp (β * c)) *
          Real.exp (-β * (H₀ ω + U ω)) := by
    rw [boltzmannDensity_def, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpw, integral_const_mul, ← boltzmannPartition_def]
  ring

private lemma integral_exp_pos_mul_sub_boltzmannMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H₀ U : Ω → ℝ} {β : ℝ} (c : ℝ)
    (hZ : 0 < boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β) :
    ∫ ω, Real.exp (β * (U ω - c)) ∂(boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β) =
      Real.exp (-(β * c)) *
        (boltzmannPartition μ H₀ β / boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β) := by
  rw [integral_boltzmannMeasure hZ]
  have hpw (ω : Ω) :
      boltzmannDensity μ (fun ω ↦ H₀ ω + U ω) β ω * Real.exp (β * (U ω - c)) =
        ((boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)⁻¹ * Real.exp (-(β * c))) *
          Real.exp (-β * H₀ ω) := by
    rw [boltzmannDensity_def, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpw, integral_const_mul, ← boltzmannPartition_def]
  ring

private lemma integral_affine_centered_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : ℝ) {U : Ω → ℝ} (hU : Integrable U P) :
    ∫ ω, (a * (U ω - ∫ η, U η ∂P) + 1) ∂P = 1 := by
  have hint : Integrable (fun ω ↦ a * (U ω - ∫ η, U η ∂P)) P :=
    (hU.sub (integrable_const _)).const_mul a
  rw [integral_add hint (integrable_const 1), integral_const_mul,
    integral_sub hU (integrable_const _), integral_const, integral_const, probReal_univ,
    one_smul, smul_eq_mul, sub_self, mul_zero, zero_add, one_mul]

/-- **Two-sided classical Bogoliubov inequality (general measure form)**: for a reference measure
`μ`, unperturbed Hamiltonian `H₀ : Ω → ℝ`, perturbation `U : Ω → ℝ`, and inverse temperature `β > 0`
with positive partition functions `Z₀ = Z_μ(H₀, β)` and `Z = Z_μ(H₀ + U, β)`, the interface free
energy `ΔF = -β⁻¹ log(Z / Z₀)` satisfies
$$\langle U \rangle_{H_0 + U, \beta} \le \Delta F \le \langle U \rangle_{H_0, \beta}.$$ -/
theorem two_sided_bogoliubov_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H₀ U : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (hZ₀ : 0 < boltzmannPartition μ H₀ β)
    (hZ : 0 < boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
    (hU : Integrable U (boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β))
    (hU₀ : Integrable U (boltzmannMeasure μ H₀ β)) :
    ∫ ω, U ω ∂(boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β) ≤
      interfaceFreeEnergy β (boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
        (boltzmannPartition μ H₀ β) ∧
    interfaceFreeEnergy β (boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
      (boltzmannPartition μ H₀ β) ≤
      ∫ ω, U ω ∂(boltzmannMeasure μ H₀ β) := by
  set P₀ := boltzmannMeasure μ H₀ β
  set P := boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β
  set Z₀ := boltzmannPartition μ H₀ β
  set Z := boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β
  set E₀ := ∫ ω, U ω ∂P₀
  set E := ∫ ω, U ω ∂P
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_boltzmannMeasure hZ₀
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boltzmannMeasure hZ
  have hlower : E ≤ interfaceFreeEnergy β Z Z₀ := by
    have hint_aff : Integrable (fun ω ↦ β * (U ω - E) + 1) P :=
      ((hU.sub (integrable_const E)).const_mul β).add (integrable_const 1)
    have hexp_eq : ∫ ω, Real.exp (β * (U ω - E)) ∂P = Real.exp (-(β * E)) * (Z₀ / Z) :=
      integral_exp_pos_mul_sub_boltzmannMeasure E hZ
    have hexp_pos : 0 < ∫ ω, Real.exp (β * (U ω - E)) ∂P := by
      rw [hexp_eq]
      exact mul_pos (Real.exp_pos _) (div_pos hZ₀ hZ)
    have hint_exp : Integrable (fun ω ↦ Real.exp (β * (U ω - E))) P := by
      by_contra hnot
      have h0 : ∫ ω, Real.exp (β * (U ω - E)) ∂P = 0 := integral_undef hnot
      linarith
    have hmono := integral_mono hint_aff hint_exp fun ω ↦ Real.add_one_le_exp (β * (U ω - E))
    rw [integral_affine_centered_eq_one β hU, hexp_eq] at hmono
    have hle_div : Real.exp (β * E) ≤ Z₀ / Z := by
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (β * E)).le
      rw [mul_one, ← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at hmul
      exact hmul
    have hlog := Real.log_le_log (Real.exp_pos (β * E)) hle_div
    rw [Real.log_exp, Real.log_div hZ₀.ne' hZ.ne'] at hlog
    have hlog_neg : β * E ≤ -Real.log (Z / Z₀) := by
      rw [Real.log_div hZ.ne' hZ₀.ne']
      linarith
    have hmul_inv := mul_le_mul_of_nonneg_left hlog_neg (inv_pos.mpr hβ).le
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, mul_neg, ← neg_mul,
      ← interfaceFreeEnergy_def] at hmul_inv
    exact hmul_inv
  have hupper : interfaceFreeEnergy β Z Z₀ ≤ E₀ := by
    have hint_aff : Integrable (fun ω ↦ -β * (U ω - E₀) + 1) P₀ :=
      ((hU₀.sub (integrable_const E₀)).const_mul (-β)).add (integrable_const 1)
    have hexp_eq : ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ = Real.exp (β * E₀) * (Z / Z₀) :=
      integral_exp_neg_mul_sub_boltzmannMeasure E₀ hZ₀
    have hexp_pos : 0 < ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ := by
      rw [hexp_eq]
      exact mul_pos (Real.exp_pos _) (div_pos hZ hZ₀)
    have hint_exp : Integrable (fun ω ↦ Real.exp (-β * (U ω - E₀))) P₀ := by
      by_contra hnot
      have h0 : ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ = 0 := integral_undef hnot
      linarith
    have hmono := integral_mono hint_aff hint_exp fun ω ↦ Real.add_one_le_exp (-β * (U ω - E₀))
    rw [integral_affine_centered_eq_one (-β) hU₀, hexp_eq] at hmono
    have hle_div : Real.exp (-(β * E₀)) ≤ Z / Z₀ := by
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-(β * E₀))).le
      rw [mul_one, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul,
        ← Real.exp_neg] at hmul
      exact hmul
    have hlog := Real.log_le_log (Real.exp_pos (-(β * E₀))) hle_div
    rw [Real.log_exp] at hlog
    have hmul_inv := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hβ).le
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hmul_inv
    rw [interfaceFreeEnergy_def, neg_mul]
    linarith
  exact ⟨hlower, hupper⟩

/-- **Strict two-sided classical Bogoliubov inequality**: when $U$ is not almost everywhere constant
under $\mu_{H_0 + U, \beta}$ and $\mu_{H_0, \beta}$ respectively, both Bogoliubov inequalities are
strict:
$$\langle U \rangle_{H_0 + U, \beta} < \Delta F < \langle U \rangle_{H_0, \beta}.$$ -/
theorem two_sided_bogoliubov_measure_strict {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H₀ U : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (hZ₀ : 0 < boltzmannPartition μ H₀ β)
    (hZ : 0 < boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
    (hU : Integrable U (boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β))
    (hU₀ : Integrable U (boltzmannMeasure μ H₀ β))
    (hnot_ae : ¬ (U =ᵐ[boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β]
      fun _ ↦ ∫ ω, U ω ∂(boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β)))
    (hnot_ae₀ : ¬ (U =ᵐ[boltzmannMeasure μ H₀ β]
      fun _ ↦ ∫ ω, U ω ∂(boltzmannMeasure μ H₀ β))) :
    ∫ ω, U ω ∂(boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β) <
      interfaceFreeEnergy β (boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
        (boltzmannPartition μ H₀ β) ∧
    interfaceFreeEnergy β (boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β)
      (boltzmannPartition μ H₀ β) <
      ∫ ω, U ω ∂(boltzmannMeasure μ H₀ β) := by
  set P₀ := boltzmannMeasure μ H₀ β
  set P := boltzmannMeasure μ (fun ω ↦ H₀ ω + U ω) β
  set Z₀ := boltzmannPartition μ H₀ β
  set Z := boltzmannPartition μ (fun ω ↦ H₀ ω + U ω) β
  set E₀ := ∫ ω, U ω ∂P₀
  set E := ∫ ω, U ω ∂P
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_boltzmannMeasure hZ₀
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boltzmannMeasure hZ
  have hlower : E < interfaceFreeEnergy β Z Z₀ := by
    have hint_aff : Integrable (fun ω ↦ β * (U ω - E) + 1) P :=
      ((hU.sub (integrable_const E)).const_mul β).add (integrable_const 1)
    have hexp_eq : ∫ ω, Real.exp (β * (U ω - E)) ∂P = Real.exp (-(β * E)) * (Z₀ / Z) :=
      integral_exp_pos_mul_sub_boltzmannMeasure E hZ
    have hexp_pos : 0 < ∫ ω, Real.exp (β * (U ω - E)) ∂P := by
      rw [hexp_eq]
      exact mul_pos (Real.exp_pos _) (div_pos hZ₀ hZ)
    have hint_exp : Integrable (fun ω ↦ Real.exp (β * (U ω - E))) P := by
      by_contra hnot
      have h0 : ∫ ω, Real.exp (β * (U ω - E)) ∂P = 0 := integral_undef hnot
      linarith
    have hle : (fun ω ↦ β * (U ω - E) + 1) ≤ᵐ[P] fun ω ↦ Real.exp (β * (U ω - E)) :=
      Eventually.of_forall fun ω ↦ Real.add_one_le_exp (β * (U ω - E))
    have hne_ae : ¬ ((fun ω ↦ β * (U ω - E) + 1) =ᵐ[P] fun ω ↦ Real.exp (β * (U ω - E))) := by
      intro hae
      apply hnot_ae
      filter_upwards [hae] with ω hω
      by_contra hne
      have hne_mul : β * (U ω - E) ≠ 0 := mul_ne_zero hβ.ne' (sub_ne_zero.mpr hne)
      exact (Real.add_one_lt_exp hne_mul).ne hω
    have hlt := lt_of_le_of_ne (integral_mono_ae hint_aff hint_exp hle)
      ((integral_eq_iff_of_ae_le hint_aff hint_exp hle).not.mpr hne_ae)
    rw [integral_affine_centered_eq_one β hU, hexp_eq] at hlt
    have hlt_div : Real.exp (β * E) < Z₀ / Z := by
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (β * E))
      rw [mul_one, ← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at hmul
      exact hmul
    have hlog := Real.log_lt_log (Real.exp_pos (β * E)) hlt_div
    rw [Real.log_exp, Real.log_div hZ₀.ne' hZ.ne'] at hlog
    have hlog_neg : β * E < -Real.log (Z / Z₀) := by
      rw [Real.log_div hZ.ne' hZ₀.ne']
      linarith
    have hmul_inv := mul_lt_mul_of_pos_left hlog_neg (inv_pos.mpr hβ)
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, mul_neg, ← neg_mul,
      ← interfaceFreeEnergy_def] at hmul_inv
    exact hmul_inv
  have hupper : interfaceFreeEnergy β Z Z₀ < E₀ := by
    have hint_aff : Integrable (fun ω ↦ -β * (U ω - E₀) + 1) P₀ :=
      ((hU₀.sub (integrable_const E₀)).const_mul (-β)).add (integrable_const 1)
    have hexp_eq : ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ = Real.exp (β * E₀) * (Z / Z₀) :=
      integral_exp_neg_mul_sub_boltzmannMeasure E₀ hZ₀
    have hexp_pos : 0 < ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ := by
      rw [hexp_eq]
      exact mul_pos (Real.exp_pos _) (div_pos hZ hZ₀)
    have hint_exp : Integrable (fun ω ↦ Real.exp (-β * (U ω - E₀))) P₀ := by
      by_contra hnot
      have h0 : ∫ ω, Real.exp (-β * (U ω - E₀)) ∂P₀ = 0 := integral_undef hnot
      linarith
    have hle : (fun ω ↦ -β * (U ω - E₀) + 1) ≤ᵐ[P₀] fun ω ↦ Real.exp (-β * (U ω - E₀)) :=
      Eventually.of_forall fun ω ↦ Real.add_one_le_exp (-β * (U ω - E₀))
    have hne_ae :
        ¬ ((fun ω ↦ -β * (U ω - E₀) + 1) =ᵐ[P₀] fun ω ↦ Real.exp (-β * (U ω - E₀))) := by
      intro hae
      apply hnot_ae₀
      filter_upwards [hae] with ω hω
      by_contra hne
      have hne_mul : -β * (U ω - E₀) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hβ.ne') (sub_ne_zero.mpr hne)
      exact (Real.add_one_lt_exp hne_mul).ne hω
    have hlt := lt_of_le_of_ne (integral_mono_ae hint_aff hint_exp hle)
      ((integral_eq_iff_of_ae_le hint_aff hint_exp hle).not.mpr hne_ae)
    rw [integral_affine_centered_eq_one (-β) hU₀, hexp_eq] at hlt
    have hlt_div : Real.exp (-(β * E₀)) < Z / Z₀ := by
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-(β * E₀)))
      rw [mul_one, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul,
        ← Real.exp_neg] at hmul
      exact hmul
    have hlog := Real.log_lt_log (Real.exp_pos (-(β * E₀))) hlt_div
    rw [Real.log_exp] at hlog
    have hmul_inv := mul_lt_mul_of_pos_left hlog (inv_pos.mpr hβ)
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hmul_inv
    rw [interfaceFreeEnergy_def, neg_mul]
    linarith
  exact ⟨hlower, hupper⟩

/-- Product factorization of the classical Boltzmann partition function for decoupled Hamiltonians
$H(x, y) = H_1(x) + H_2(y)$ on $(\Omega_1 \times \Omega_2, \mu_1 \otimes \mu_2)$. -/
theorem boltzmannPartition_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (H₁ : Ω₁ → ℝ) (H₂ : Ω₂ → ℝ) (β : ℝ) :
    boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β =
      boltzmannPartition μ₁ H₁ β * boltzmannPartition μ₂ H₂ β := by
  simp only [boltzmannPartition_def, mul_add, Real.exp_add]
  exact integral_prod_mul (fun x ↦ Real.exp (-β * H₁ x)) (fun y ↦ Real.exp (-β * H₂ y))

/-- Product factorization of the classical Boltzmann–Gibbs measure for decoupled Hamiltonians
$H(x, y) = H_1(x) + H_2(y)$ on $(\Omega_1 \times \Omega_2, \mu_1 \otimes \mu_2)$. -/
theorem boltzmannMeasure_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (H₁ : Ω₁ → ℝ) (H₂ : Ω₂ → ℝ) (β : ℝ) :
    boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β =
      (boltzmannMeasure μ₁ H₁ β).prod (boltzmannMeasure μ₂ H₂ β) := by
  have : SFinite (boltzmannMeasure μ₂ H₂ β) := by
    rw [boltzmannMeasure_def]
    exact Measure.withDensity.instSFinite
  by_cases hZ₁ : boltzmannPartition μ₁ H₁ β = 0
  · have hZ12 : boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β = 0 := by
      rw [boltzmannPartition_prod, hZ₁, zero_mul]
    have hM₁ : boltzmannMeasure μ₁ H₁ β = 0 := by
      simp [boltzmannMeasure_def, hZ₁]
    have hM12 : boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β = 0 := by
      simp [boltzmannMeasure_def, hZ12]
    rw [hM12, hM₁, Measure.zero_prod]
  by_cases hZ₂ : boltzmannPartition μ₂ H₂ β = 0
  · have hZ12 : boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β = 0 := by
      rw [boltzmannPartition_prod, hZ₂, mul_zero]
    have hM₂ : boltzmannMeasure μ₂ H₂ β = 0 := by
      simp [boltzmannMeasure_def, hZ₂]
    have hM12 : boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β = 0 := by
      simp [boltzmannMeasure_def, hZ12]
    rw [hM12, hM₂, Measure.prod_zero]
  have hZ₁_pos : 0 < boltzmannPartition μ₁ H₁ β :=
    lt_of_le_of_ne (boltzmannPartition_nonneg μ₁ H₁ β) (Ne.symm hZ₁)
  have hZ₂_pos : 0 < boltzmannPartition μ₂ H₂ β :=
    lt_of_le_of_ne (boltzmannPartition_nonneg μ₂ H₂ β) (Ne.symm hZ₂)
  have hw₁_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (boltzmannDensity μ₁ H₁ β x)) μ₁ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (integrable_boltzmannDensity hZ₁_pos).aestronglyMeasurable.aemeasurable
  have hw₂_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (boltzmannDensity μ₂ H₂ β y)) μ₂ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (integrable_boltzmannDensity hZ₂_pos).aestronglyMeasurable.aemeasurable
  rw [boltzmannMeasure_def, boltzmannMeasure_def, boltzmannMeasure_def,
    prod_withDensity₀ hw₁_meas hw₂_meas]
  refine withDensity_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (boltzmannDensity_nonneg μ₁ H₁ β p.1)]
  congr 1
  simp only [boltzmannDensity_def, boltzmannPartition_prod, mul_inv, mul_add, Real.exp_add]
  ring

/-- **Two-sided classical bipartite Bogoliubov inequality**: for two subsystems
$(\Omega_1, \mu_1, H_1)$ and $(\Omega_2, \mu_2, H_2)$ coupled by an interface interaction
$U : \Omega_1 \times \Omega_2 \to \mathbb{R}$ at inverse temperature $\beta > 0$, the interface
free energy $\Delta F = -\beta^{-1} \log(Z / (Z_1 Z_2))$ satisfies
$$\langle U \rangle_{\mu_{H, \beta}} \le \Delta F \le
\langle U \rangle_{\mu_{H_1, \beta} \otimes \mu_{H_2, \beta}}.$$ -/
theorem two_sided_bogoliubov_classical {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {H₁ : Ω₁ → ℝ} {H₂ : Ω₂ → ℝ} {U : Ω₁ × Ω₂ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hZ₁ : 0 < boltzmannPartition μ₁ H₁ β)
    (hZ₂ : 0 < boltzmannPartition μ₂ H₂ β)
    (hZ : 0 < boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2 + U p) β)
    (hU : Integrable U (boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2 + U p) β))
    (hU₀ : Integrable U ((boltzmannMeasure μ₁ H₁ β).prod (boltzmannMeasure μ₂ H₂ β))) :
    ∫ p, U p ∂(boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2 + U p) β) ≤
      interfaceFreeEnergy β
        (boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2 + U p) β)
        (boltzmannPartition μ₁ H₁ β * boltzmannPartition μ₂ H₂ β) ∧
    interfaceFreeEnergy β
      (boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2 + U p) β)
      (boltzmannPartition μ₁ H₁ β * boltzmannPartition μ₂ H₂ β) ≤
      ∫ p, U p ∂((boltzmannMeasure μ₁ H₁ β).prod (boltzmannMeasure μ₂ H₂ β)) := by
  have hZ₀ : 0 < boltzmannPartition (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β := by
    rw [boltzmannPartition_prod]
    exact mul_pos hZ₁ hZ₂
  have hU₀' : Integrable U (boltzmannMeasure (μ₁.prod μ₂) (fun p ↦ H₁ p.1 + H₂ p.2) β) := by
    rwa [boltzmannMeasure_prod]
  have hbog := two_sided_bogoliubov_measure hβ hZ₀ hZ hU hU₀'
  rwa [boltzmannPartition_prod, boltzmannMeasure_prod] at hbog

end ClassicalBoltzmann

end ProbabilityTheory

/-! ### 2. Quantum Bipartite Two-Sided Bogoliubov Inequality -/

namespace Matrix

open scoped Kronecker

section QuantumBogoliubov

/-- Quantum interface free-energy difference $\Delta F = F_\beta(H) - F_\beta(H_0)$ between
Hamiltonians $H, H_0 \in \mathrm{Mat}_{m \times m}(\mathbb{k})$ at inverse temperature $\beta$,
defined via `Matrix.gibbsFreeEnergy` at temperature $\varepsilon = \beta^{-1}$. -/
noncomputable def quantumInterfaceFreeEnergy {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (H H₀ : Matrix m m 𝕜) (β : ℝ) : ℝ :=
  gibbsFreeEnergy H β⁻¹ - gibbsFreeEnergy H₀ β⁻¹

/-- Definitional unfolding of `Matrix.quantumInterfaceFreeEnergy`. -/
theorem quantumInterfaceFreeEnergy_def {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (H H₀ : Matrix m m 𝕜) (β : ℝ) :
    quantumInterfaceFreeEnergy H H₀ β = gibbsFreeEnergy H β⁻¹ - gibbsFreeEnergy H₀ β⁻¹ := rfl

/-- The quantum interface free energy between a Hamiltonian and itself vanishes. -/
@[simp, grind =]
theorem quantumInterfaceFreeEnergy_self {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (H : Matrix m m 𝕜) (β : ℝ) :
    quantumInterfaceFreeEnergy H H β = 0 :=
  sub_self _

/-- At inverse temperature $\beta = 0$, the quantum interface free energy vanishes. -/
@[simp, grind =]
theorem quantumInterfaceFreeEnergy_zero_beta {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (H H₀ : Matrix m m 𝕜) :
    quantumInterfaceFreeEnergy H H₀ 0 = 0 := by
  simp [quantumInterfaceFreeEnergy_def]

/-- For Hermitian matrices $H_1, H_2$ and any real scalar $c \in \mathbb{R}$,
$\mathrm{Re}\mathrm{Tr}\exp(-(c \cdot (H_1 \oplus H_2))) =
\mathrm{Re}\mathrm{Tr}\exp(-(c \cdot H_1)) \cdot
\mathrm{Re}\mathrm{Tr}\exp(-(c \cdot H_2))$. -/
theorem IsHermitian.re_trace_exp_neg_smul_kroneckerSum {𝕜 m₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {H₁ : Matrix m₁ m₁ 𝕜} (hH₁ : H₁.IsHermitian)
    {H₂ : Matrix m₂ m₂ 𝕜} (hH₂ : H₂.IsHermitian) (c : ℝ) :
    RCLike.re (NormedSpace.exp (-(c • Matrix.kroneckerSum H₁ H₂))).trace =
      RCLike.re (NormedSpace.exp (-(c • H₁))).trace *
        RCLike.re (NormedSpace.exp (-(c • H₂))).trace := by
  have hK₁ : (-(c • H₁)).IsHermitian := (hH₁.smul (IsSelfAdjoint.all c)).neg
  have hK₂ : (-(c • H₂)).IsHermitian := (hH₂.smul (IsSelfAdjoint.all c)).neg
  have hneg : -(c • Matrix.kroneckerSum H₁ H₂) =
      Matrix.kroneckerSum (-(c • H₁)) (-(c • H₂)) := by
    rw [← neg_smul, smul_kroneckerSum, neg_smul, neg_smul]
  rw [hneg, exp_kroneckerSum, trace_kronecker]
  rw [hK₁.trace_exp_eq_ofReal_re, hK₂.trace_exp_eq_ofReal_re, ← RCLike.ofReal_mul]
  simp only [RCLike.ofReal_re]

/-- For Hermitian Hamiltonians $H_1, H_2$ and any temperature $\varepsilon \in \mathbb{R}$, the
Gibbs density matrix of the Kronecker sum $H_1 \oplus H_2$ factors as the Kronecker product of
the subsystem Gibbs density matrices. -/
theorem IsHermitian.gibbsDensity_kroneckerSum {𝕜 m₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {H₁ : Matrix m₁ m₁ 𝕜} (hH₁ : H₁.IsHermitian)
    {H₂ : Matrix m₂ m₂ 𝕜} (hH₂ : H₂.IsHermitian) (ε : ℝ) :
    gibbsDensity (Matrix.kroneckerSum H₁ H₂) ε = gibbsDensity H₁ ε ⊗ₖ gibbsDensity H₂ ε := by
  have hneg : -(ε⁻¹ • Matrix.kroneckerSum H₁ H₂) =
      Matrix.kroneckerSum (-(ε⁻¹ • H₁)) (-(ε⁻¹ • H₂)) := by
    rw [← neg_smul, smul_kroneckerSum, neg_smul, neg_smul]
  rw [gibbsDensity_def, gibbsDensity_def, gibbsDensity_def,
    IsHermitian.re_trace_exp_neg_smul_kroneckerSum hH₁ hH₂ ε⁻¹, hneg, exp_kroneckerSum,
    smul_kronecker, kronecker_smul, smul_smul, mul_inv]

/-- Explicit log-partition-ratio representation of `Matrix.quantumInterfaceFreeEnergy` relative to a
decoupled Kronecker-sum Hamiltonian $H_0 = H_1 \oplus H_2$ at inverse temperature $\beta > 0$. -/
theorem quantumInterfaceFreeEnergy_eq_neg_inv_mul_log_div {𝕜 m₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [DecidableEq m₁] [Nonempty m₁] [Fintype m₂] [DecidableEq m₂] [Nonempty m₂]
    {H₁ : Matrix m₁ m₁ 𝕜} {H₂ : Matrix m₂ m₂ 𝕜}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {H : Matrix (m₁ × m₂) (m₁ × m₂) 𝕜} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    quantumInterfaceFreeEnergy H (kroneckerSum H₁ H₂) β =
      -β⁻¹ * Real.log
        (RCLike.re (NormedSpace.exp (-(β • H))).trace /
          (RCLike.re (NormedSpace.exp (-(β • H₁))).trace *
            RCLike.re (NormedSpace.exp (-(β • H₂))).trace)) := by
  have hK : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hK₁ : (-(β • H₁)).IsHermitian := (hH₁.smul (IsSelfAdjoint.all β)).neg
  have hK₂ : (-(β • H₂)).IsHermitian := (hH₂.smul (IsSelfAdjoint.all β)).neg
  have hZ : 0 < RCLike.re (NormedSpace.exp (-(β • H))).trace := hK.re_trace_exp_pos
  have hZ₁ : 0 < RCLike.re (NormedSpace.exp (-(β • H₁))).trace := hK₁.re_trace_exp_pos
  have hZ₂ : 0 < RCLike.re (NormedSpace.exp (-(β • H₂))).trace := hK₂.re_trace_exp_pos
  rw [quantumInterfaceFreeEnergy_def, gibbsFreeEnergy_def, gibbsFreeEnergy_def, inv_inv,
    IsHermitian.re_trace_exp_neg_smul_kroneckerSum hH₁ hH₂ β,
    Real.log_div hZ.ne' (mul_pos hZ₁ hZ₂).ne']
  have hβ_pos : 0 < β := hβ
  ring

/-- **Two-sided quantum bipartite Bogoliubov inequality**: for finite-dimensional quantum
subsystems $m_1, m_2$ with Hermitian Hamiltonians $H_1, H_2$, Hermitian interaction $U$ on
$m_1 \times m_2$, coupled Hamiltonian $H = H_1 \oplus H_2 + U$, and inverse temperature $\beta > 0$,
the quantum interface free energy $\Delta F = F_\beta(H) - F_\beta(H_1 \oplus H_2)$ satisfies
$$\mathrm{Re}\mathrm{Tr}(U \rho_{H, \beta}) \le \Delta F \le
\mathrm{Re}\mathrm{Tr}\bigl(U (\rho_{H_1, \beta} \otimes \rho_{H_2, \beta})\bigr).$$ -/
theorem two_sided_bogoliubov_quantum {𝕜 m₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [DecidableEq m₁] [Nonempty m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₂]
    {H₁ : Matrix m₁ m₁ 𝕜} {H₂ : Matrix m₂ m₂ 𝕜} {U : Matrix (m₁ × m₂) (m₁ × m₂) 𝕜}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (hU : U.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    RCLike.re (U * gibbsDensity (kroneckerSum H₁ H₂ + U) β⁻¹).trace ≤
      quantumInterfaceFreeEnergy (kroneckerSum H₁ H₂ + U) (kroneckerSum H₁ H₂) β ∧
    quantumInterfaceFreeEnergy (kroneckerSum H₁ H₂ + U) (kroneckerSum H₁ H₂) β ≤
      RCLike.re (U * (gibbsDensity H₁ β⁻¹ ⊗ₖ gibbsDensity H₂ β⁻¹)).trace := by
  set H₀ := kroneckerSum H₁ H₂
  set H := H₀ + U
  have hH₀ : H₀.IsHermitian := hH₁.kroneckerSum hH₂
  have hH : H.IsHermitian := hH₀.add hU
  have hε : 0 < β⁻¹ := inv_pos.mpr hβ
  set ρ₀ := gibbsDensity H₀ β⁻¹
  set ρ := gibbsDensity H β⁻¹
  have hρ₀ : ρ₀.IsDensityMatrix := hH₀.isDensityMatrix_gibbsDensity β⁻¹
  have hρ : ρ.IsDensityMatrix := hH.isDensityMatrix_gibbsDensity β⁻¹
  have hupper_var := hH.gibbsFreeEnergy_le hε hρ₀
  have hupper_eq := hH₀.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy hε
  have hlower_var := hH₀.gibbsFreeEnergy_le hε hρ
  have hlower_eq := hH.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy hε
  have hsplit_ρ₀ : RCLike.re (H * ρ₀).trace =
      RCLike.re (H₀ * ρ₀).trace + RCLike.re (U * ρ₀).trace := by
    rw [show H = H₀ + U from rfl, Matrix.add_mul, trace_add, map_add]
  have hsplit_ρ : RCLike.re (H * ρ).trace =
      RCLike.re (H₀ * ρ).trace + RCLike.re (U * ρ).trace := by
    rw [show H = H₀ + U from rfl, Matrix.add_mul, trace_add, map_add]
  rw [quantumInterfaceFreeEnergy_def, ← IsHermitian.gibbsDensity_kroneckerSum hH₁ hH₂ β⁻¹]
  exact ⟨by linarith, by linarith⟩

end QuantumBogoliubov

end Matrix

/-! ### 3. Thermodynamic Quality Factor, Corridor Bounds, and Witnesses -/

namespace ProbabilityTheory

section QualityFactors

/-- Thermodynamic quality factor $Q(\Delta F, E_{\mathrm{ref}}) = |\Delta F| / |E_{\mathrm{ref}}|$
normalizing an interface free-energy shift $\Delta F$ against a reference energy scale
$E_{\mathrm{ref}}$. -/
noncomputable def thermoQualityFactor (ΔF Eref : ℝ) : ℝ :=
  |ΔF| / |Eref|

/-- Definitional unfolding of `ProbabilityTheory.thermoQualityFactor`. -/
theorem thermoQualityFactor_def (ΔF Eref : ℝ) :
    thermoQualityFactor ΔF Eref = |ΔF| / |Eref| := rfl

/-- The thermodynamic quality factor of zero free-energy shift is $0$. -/
@[simp, grind =]
theorem thermoQualityFactor_zero_left (Eref : ℝ) :
    thermoQualityFactor 0 Eref = 0 := by
  simp [thermoQualityFactor_def]

/-- The thermodynamic quality factor with zero reference energy vanishes by totalized division. -/
@[simp, grind =]
theorem thermoQualityFactor_zero_right (ΔF : ℝ) :
    thermoQualityFactor ΔF 0 = 0 := by
  simp [thermoQualityFactor_def]

/-- Negating $\Delta F$ preserves `thermoQualityFactor`. -/
@[simp, grind =]
theorem thermoQualityFactor_neg_left (ΔF Eref : ℝ) :
    thermoQualityFactor (-ΔF) Eref = thermoQualityFactor ΔF Eref := by
  simp [thermoQualityFactor_def]

/-- Negating $E_{\mathrm{ref}}$ preserves `thermoQualityFactor`. -/
@[simp, grind =]
theorem thermoQualityFactor_neg_right (ΔF Eref : ℝ) :
    thermoQualityFactor ΔF (-Eref) = thermoQualityFactor ΔF Eref := by
  simp [thermoQualityFactor_def]

/-- The thermodynamic quality factor is always nonnegative. -/
theorem thermoQualityFactor_nonneg (ΔF Eref : ℝ) :
    0 ≤ thermoQualityFactor ΔF Eref :=
  div_nonneg (abs_nonneg ΔF) (abs_nonneg Eref)

/-- Upper corridor envelope
$Q_{\max}(E_{\mathrm{lower}}, E_{\mathrm{upper}}, E_{\mathrm{ref}}) =
\max(|E_{\mathrm{lower}}|, |E_{\mathrm{upper}}|) / |E_{\mathrm{ref}}|$. -/
noncomputable def thermoQualityMax (Elower Eupper Eref : ℝ) : ℝ :=
  max |Elower| |Eupper| / |Eref|

/-- Definitional unfolding of `ProbabilityTheory.thermoQualityMax`. -/
theorem thermoQualityMax_def (Elower Eupper Eref : ℝ) :
    thermoQualityMax Elower Eupper Eref = max |Elower| |Eupper| / |Eref| := rfl

/-- When $E_{\mathrm{ref}} = 0$, `thermoQualityMax` vanishes by totalized division. -/
@[simp, grind =]
theorem thermoQualityMax_zero_right (Elower Eupper : ℝ) :
    thermoQualityMax Elower Eupper 0 = 0 := by
  simp [thermoQualityMax_def]

/-- When $E_{\mathrm{lower}} = E_{\mathrm{upper}} = E$, `thermoQualityMax` collapses to
`thermoQualityFactor E Eref`. -/
@[simp, grind =]
theorem thermoQualityMax_self (E Eref : ℝ) :
    thermoQualityMax E E Eref = thermoQualityFactor E Eref := by
  simp [thermoQualityMax_def, thermoQualityFactor_def]

/-- Symmetry of `thermoQualityMax` in its two endpoint arguments. -/
theorem thermoQualityMax_comm (E₁ E₂ Eref : ℝ) :
    thermoQualityMax E₁ E₂ Eref = thermoQualityMax E₂ E₁ Eref := by
  simp [thermoQualityMax_def, max_comm]

/-- `thermoQualityMax` is always nonnegative. -/
theorem thermoQualityMax_nonneg (Elower Eupper Eref : ℝ) :
    0 ≤ thermoQualityMax Elower Eupper Eref :=
  div_nonneg (le_max_of_le_left (abs_nonneg Elower)) (abs_nonneg Eref)

/-- Lower corridor envelope
$Q_{\min}(E_{\mathrm{lower}}, E_{\mathrm{upper}}, E_{\mathrm{ref}}) =
\min(|E_{\mathrm{lower}}|, |E_{\mathrm{upper}}|) / |E_{\mathrm{ref}}|$. -/
noncomputable def thermoQualityMin (Elower Eupper Eref : ℝ) : ℝ :=
  min |Elower| |Eupper| / |Eref|

/-- Definitional unfolding of `ProbabilityTheory.thermoQualityMin`. -/
theorem thermoQualityMin_def (Elower Eupper Eref : ℝ) :
    thermoQualityMin Elower Eupper Eref = min |Elower| |Eupper| / |Eref| := rfl

/-- When $E_{\mathrm{ref}} = 0$, `thermoQualityMin` vanishes by totalized division. -/
@[simp, grind =]
theorem thermoQualityMin_zero_right (Elower Eupper : ℝ) :
    thermoQualityMin Elower Eupper 0 = 0 := by
  simp [thermoQualityMin_def]

/-- When $E_{\mathrm{lower}} = E_{\mathrm{upper}} = E$, `thermoQualityMin` collapses to
`thermoQualityFactor E Eref`. -/
@[simp, grind =]
theorem thermoQualityMin_self (E Eref : ℝ) :
    thermoQualityMin E E Eref = thermoQualityFactor E Eref := by
  simp [thermoQualityMin_def, thermoQualityFactor_def]

/-- Symmetry of `thermoQualityMin` in its two endpoint arguments. -/
theorem thermoQualityMin_comm (E₁ E₂ Eref : ℝ) :
    thermoQualityMin E₁ E₂ Eref = thermoQualityMin E₂ E₁ Eref := by
  simp [thermoQualityMin_def, min_comm]

/-- `thermoQualityMin` is always nonnegative. -/
theorem thermoQualityMin_nonneg (Elower Eupper Eref : ℝ) :
    0 ≤ thermoQualityMin Elower Eupper Eref :=
  div_nonneg (le_min (abs_nonneg Elower) (abs_nonneg Eupper)) (abs_nonneg Eref)

/-- **Upper quality-factor corridor bound**: any
$\Delta F \in [E_{\mathrm{lower}}, E_{\mathrm{upper}}]$ satisfies
`thermoQualityFactor ΔF Eref ≤ thermoQualityMax Elower Eupper Eref` unconditionally for all
`Eref : ℝ`. -/
theorem thermoQualityFactor_le_max {Elower ΔF Eupper Eref : ℝ}
    (h1 : Elower ≤ ΔF) (h2 : ΔF ≤ Eupper) :
    thermoQualityFactor ΔF Eref ≤ thermoQualityMax Elower Eupper Eref := by
  rw [thermoQualityFactor_def, thermoQualityMax_def]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg Eref)
  rw [abs_le]
  constructor
  · have hle : |Elower| ≤ max |Elower| |Eupper| := le_max_left _ _
    linarith [neg_abs_le Elower]
  · have hle : |Eupper| ≤ max |Elower| |Eupper| := le_max_right _ _
    linarith [le_abs_self Eupper]

/-- **Strict upper quality-factor corridor bound**: when $E_{\mathrm{lower}} < \Delta F <
E_{\mathrm{upper}}$ and $E_{\mathrm{ref}} \ne 0$, `thermoQualityFactor ΔF Eref <
thermoQualityMax Elower Eupper Eref`. -/
theorem thermoQualityFactor_lt_max {Elower ΔF Eupper Eref : ℝ}
    (h1 : Elower < ΔF) (h2 : ΔF < Eupper) (hEref : Eref ≠ 0) :
    thermoQualityFactor ΔF Eref < thermoQualityMax Elower Eupper Eref := by
  rw [thermoQualityFactor_def, thermoQualityMax_def]
  refine div_lt_div_of_pos_right ?_ (abs_pos.mpr hEref)
  rw [abs_lt]
  constructor
  · have hle : |Elower| ≤ max |Elower| |Eupper| := le_max_left _ _
    linarith [neg_abs_le Elower]
  · have hle : |Eupper| ≤ max |Elower| |Eupper| := le_max_right _ _
    linarith [le_abs_self Eupper]

/-- **Lower quality-factor corridor bound**: when $E_{\mathrm{lower}} \le \Delta F \le
E_{\mathrm{upper}}$ and the endpoints share a weak sign ($0 \le E_{\mathrm{lower}} \cdot
E_{\mathrm{upper}}$), `thermoQualityMin Elower Eupper Eref ≤ thermoQualityFactor ΔF Eref`
unconditionally for all `Eref : ℝ`. -/
theorem thermoQualityMin_le_of_same_sign {Elower ΔF Eupper Eref : ℝ}
    (h1 : Elower ≤ ΔF) (h2 : ΔF ≤ Eupper) (hsgn : 0 ≤ Elower * Eupper) :
    thermoQualityMin Elower Eupper Eref ≤ thermoQualityFactor ΔF Eref := by
  rw [thermoQualityMin_def, thermoQualityFactor_def]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg Eref)
  rcases mul_nonneg_iff.mp hsgn with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hΔ : 0 ≤ ΔF := hl.trans h1
    rw [abs_of_nonneg hl, abs_of_nonneg hΔ]
    exact (min_le_left _ _).trans h1
  · have hΔ : ΔF ≤ 0 := h2.trans hu
    rw [abs_of_nonpos hu, abs_of_nonpos hΔ]
    exact (min_le_right _ _).trans (neg_le_neg h2)

/-- **Strict lower quality-factor corridor bound**: when $E_{\mathrm{lower}} < \Delta F <
E_{\mathrm{upper}}$, $0 \le E_{\mathrm{lower}} \cdot E_{\mathrm{upper}}$, and
$E_{\mathrm{ref}} \ne 0$, `thermoQualityMin Elower Eupper Eref < thermoQualityFactor ΔF Eref`. -/
theorem thermoQualityMin_lt_of_same_sign {Elower ΔF Eupper Eref : ℝ}
    (h1 : Elower < ΔF) (h2 : ΔF < Eupper) (hsgn : 0 ≤ Elower * Eupper) (hEref : Eref ≠ 0) :
    thermoQualityMin Elower Eupper Eref < thermoQualityFactor ΔF Eref := by
  rw [thermoQualityMin_def, thermoQualityFactor_def]
  refine div_lt_div_of_pos_right ?_ (abs_pos.mpr hEref)
  rcases mul_nonneg_iff.mp hsgn with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hΔ : 0 ≤ ΔF := hl.trans h1.le
    rw [abs_of_nonneg hl, abs_of_nonneg hΔ]
    exact (min_le_left _ _).trans_lt h1
  · have hΔ : ΔF ≤ 0 := h2.le.trans hu
    rw [abs_of_nonpos hu, abs_of_nonpos hΔ]
    exact (min_le_right _ _).trans_lt (neg_lt_neg h2)

/-- **Envelope certificate for thermodynamic quality**: if $E_{\mathrm{lower}} \le \Delta F \le
E_{\mathrm{upper}}$ and `thermoQualityMax Elower Eupper Eref ≤ ε`, then
`thermoQualityFactor ΔF Eref ≤ ε`. -/
theorem thermoQualityFactor_le_of_max_le {Elower ΔF Eupper Eref ε : ℝ}
    (h1 : Elower ≤ ΔF) (h2 : ΔF ≤ Eupper) (hmax : thermoQualityMax Elower Eupper Eref ≤ ε) :
    thermoQualityFactor ΔF Eref ≤ ε :=
  (thermoQualityFactor_le_max h1 h2).trans hmax

end QualityFactors

/-! ### 4. Non-Vacuity Witnesses and Sharpness Counterexample -/

section Witnesses

private lemma bool_prod_integral_eq_sum (f : Bool × Bool → ℝ) :
    ∫ p : Bool × Bool, f p ∂((Measure.count : Measure Bool).prod Measure.count) =
      (f (false, false) + f (false, true)) + (f (true, false) + f (true, true)) := by
  have hint : Integrable f ((Measure.count : Measure Bool).prod Measure.count) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable
      (|f (false, false)| + |f (false, true)| + |f (true, false)| + |f (true, true)|)
      (Eventually.of_forall fun p ↦ by
        rcases p with ⟨a, b⟩
        cases a <;> cases b <;> simp only [Real.norm_eq_abs] <;>
          linarith [abs_nonneg (f (false, false)), abs_nonneg (f (false, true)),
            abs_nonneg (f (true, false)), abs_nonneg (f (true, true))])
  rw [integral_prod f hint]
  simp_rw [integral_count, Fintype.sum_bool, add_comm (f (false, true)),
    add_comm (f (true, true)), add_comm (f (true, false) + f (true, true))]

private lemma bool_prod_boltzmannPartition_pos (H : Bool × Bool → ℝ) (β : ℝ) :
    0 < boltzmannPartition ((Measure.count : Measure Bool).prod Measure.count) H β := by
  rw [boltzmannPartition_def, bool_prod_integral_eq_sum]
  positivity

private lemma bool_boltzmannPartition_pos (H : Bool → ℝ) (β : ℝ) :
    0 < boltzmannPartition (Measure.count : Measure Bool) H β := by
  rw [boltzmannPartition_def, integral_count, Fintype.sum_bool]
  positivity

private lemma bool_prod_boltzmannMeasure_singleton_ne_zero (H : Bool × Bool → ℝ) (β : ℝ)
    (hZ : 0 < boltzmannPartition ((Measure.count : Measure Bool).prod Measure.count) H β)
    (p : Bool × Bool) :
    boltzmannMeasure ((Measure.count : Measure Bool).prod Measure.count) H β {p} ≠ 0 := by
  rw [boltzmannMeasure_def, withDensity_apply _ (measurableSet_singleton p),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (Measurable.of_discrete)]
  have hdens : ENNReal.ofReal (boltzmannDensity
      ((Measure.count : Measure Bool).prod Measure.count) H β p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (boltzmannDensity_pos H β hZ p)).ne'
  have hcnt : ((Measure.count : Measure Bool).prod Measure.count) {p} ≠ 0 := by
    rcases p with ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  exact mul_ne_zero hcnt hdens

/-- **Non-vacuity two-spin classical witness**: on `Bool × Bool` with product counting measure,
single-site Hamiltonians `H₁ b = if b then 1 else 0`, `H₂ b = if b then 1 else 0`, ferromagnetic
interface coupling `U (a, b) = if a = b then -1 else 0`, inverse temperature `β = 1`, and
reference energy `Eref = -2`, both Bogoliubov bounds are strict (`Elower < ΔF < Eupper`) and the
quality factor lies strictly inside the open corridor `(0, 1)`. -/
theorem exists_twoSpin_strict_bogoliubov_and_corridor :
    ∃ (H₁ H₂ : Bool → ℝ) (U : Bool × Bool → ℝ),
      let μ₁ : Measure Bool := Measure.count
      let μ₂ : Measure Bool := Measure.count
      let β : ℝ := 1
      let Eref : ℝ := -2
      let H : Bool × Bool → ℝ := fun p ↦ H₁ p.1 + H₂ p.2 + U p
      let ΔF : ℝ := interfaceFreeEnergy β
        (boltzmannPartition (μ₁.prod μ₂) H β)
        (boltzmannPartition μ₁ H₁ β * boltzmannPartition μ₂ H₂ β)
      let Elower : ℝ := ∫ p, U p ∂(boltzmannMeasure (μ₁.prod μ₂) H β)
      let Eupper : ℝ := ∫ p, U p ∂((boltzmannMeasure μ₁ H₁ β).prod (boltzmannMeasure μ₂ H₂ β))
      0 < boltzmannPartition μ₁ H₁ β ∧
      0 < boltzmannPartition μ₂ H₂ β ∧
      0 < boltzmannPartition (μ₁.prod μ₂) H β ∧
      Integrable U (boltzmannMeasure (μ₁.prod μ₂) H β) ∧
      Integrable U ((boltzmannMeasure μ₁ H₁ β).prod (boltzmannMeasure μ₂ H₂ β)) ∧
      Elower < ΔF ∧ ΔF < Eupper ∧
      0 < thermoQualityMin Elower Eupper Eref ∧
      thermoQualityMin Elower Eupper Eref < thermoQualityFactor ΔF Eref ∧
      thermoQualityFactor ΔF Eref < thermoQualityMax Elower Eupper Eref ∧
      thermoQualityMax Elower Eupper Eref < 1 := by
  let H₁ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let H₂ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let U : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then -1 else 0
  let μ₁ : Measure Bool := Measure.count
  let μ₂ : Measure Bool := Measure.count
  let H₀ : Bool × Bool → ℝ := fun p ↦ H₁ p.1 + H₂ p.2
  let H : Bool × Bool → ℝ := fun p ↦ H₁ p.1 + H₂ p.2 + U p
  have hZ₁ : 0 < boltzmannPartition μ₁ H₁ 1 := bool_boltzmannPartition_pos H₁ 1
  have hZ₂ : 0 < boltzmannPartition μ₂ H₂ 1 := bool_boltzmannPartition_pos H₂ 1
  have hZ₀ : 0 < boltzmannPartition (μ₁.prod μ₂) H₀ 1 := bool_prod_boltzmannPartition_pos H₀ 1
  have hZ : 0 < boltzmannPartition (μ₁.prod μ₂) H 1 := bool_prod_boltzmannPartition_pos H 1
  have hP₀ : IsProbabilityMeasure (boltzmannMeasure (μ₁.prod μ₂) H₀ 1) :=
    isProbabilityMeasure_boltzmannMeasure hZ₀
  have hP : IsProbabilityMeasure (boltzmannMeasure (μ₁.prod μ₂) H 1) :=
    isProbabilityMeasure_boltzmannMeasure hZ
  have hU_bdd : ∀ p : Bool × Bool, ‖U p‖ ≤ 1 := fun ⟨a, b⟩ ↦ by
    cases a <;> cases b <;> simp [U]
  have hU_int : Integrable U (boltzmannMeasure (μ₁.prod μ₂) H 1) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall hU_bdd)
  have hU₀_int : Integrable U (boltzmannMeasure (μ₁.prod μ₂) H₀ 1) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall hU_bdd)
  have hU₀_prod_int :
      Integrable U ((boltzmannMeasure μ₁ H₁ 1).prod (boltzmannMeasure μ₂ H₂ 1)) := by
    rwa [← boltzmannMeasure_prod μ₁ μ₂ H₁ H₂ 1]
  let Elower : ℝ := ∫ p, U p ∂(boltzmannMeasure (μ₁.prod μ₂) H 1)
  let Eupper_base : ℝ := ∫ p, U p ∂(boltzmannMeasure (μ₁.prod μ₂) H₀ 1)
  have hZ_val : boltzmannPartition (μ₁.prod μ₂) H 1 =
      Real.exp 1 + 3 * Real.exp (-1) := by
    rw [boltzmannPartition_def, bool_prod_integral_eq_sum]
    simp only [H, H₁, H₂, U]
    norm_num
    ring
  have hZ₀_val : boltzmannPartition (μ₁.prod μ₂) H₀ 1 =
      1 + 2 * Real.exp (-1) + Real.exp (-2) := by
    rw [boltzmannPartition_def, bool_prod_integral_eq_sum]
    simp only [H₀, H₁, H₂]
    norm_num
    ring
  have hElower_val :
      Elower = -(Real.exp 1 + Real.exp (-1)) / (Real.exp 1 + 3 * Real.exp (-1)) := by
    dsimp only [Elower]
    rw [integral_boltzmannMeasure hZ]
    simp_rw [boltzmannDensity_def, mul_assoc]
    rw [integral_const_mul, bool_prod_integral_eq_sum, hZ_val]
    simp only [H, H₁, H₂, U]
    norm_num
    ring
  have hEupper_val :
      Eupper_base = -(1 + Real.exp (-2)) / (1 + 2 * Real.exp (-1) + Real.exp (-2)) := by
    dsimp only [Eupper_base]
    rw [integral_boltzmannMeasure hZ₀]
    simp_rw [boltzmannDensity_def, mul_assoc]
    rw [integral_const_mul, bool_prod_integral_eq_sum, hZ₀_val]
    simp only [H₀, H₁, H₂, U]
    norm_num
    ring
  have hElower_gt : -1 < Elower := by
    rw [hElower_val, lt_div_iff₀ (by positivity)]
    linarith [Real.exp_pos (-1)]
  have hElower_lt0 : Elower < 0 := by
    rw [hElower_val]
    exact div_neg_of_neg_of_pos (by linarith [Real.exp_pos 1, Real.exp_pos (-1)]) (by positivity)
  have hEupper_gt : -1 < Eupper_base := by
    rw [hEupper_val, lt_div_iff₀ (by positivity)]
    linarith [Real.exp_pos (-1)]
  have hEupper_lt0 : Eupper_base < 0 := by
    rw [hEupper_val]
    exact div_neg_of_neg_of_pos (by linarith [Real.exp_pos (-2)]) (by positivity)
  have hnot_ae : ¬ (U =ᵐ[boltzmannMeasure (μ₁.prod μ₂) H 1] fun _ ↦ Elower) := by
    intro hae
    have hff : (boltzmannMeasure (μ₁.prod μ₂) H 1) {(false, false)} = 0 := by
      have hsub : {(false, false)} ⊆ {p : Bool × Bool | U p ≠ Elower} := by
        intro p hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        simp only [Set.mem_ofPred_eq, U, ↓reduceIte]
        linarith
      exact measure_mono_null hsub (ae_iff.mp hae)
    exact bool_prod_boltzmannMeasure_singleton_ne_zero H 1 hZ (false, false) hff
  have hnot_ae₀ : ¬ (U =ᵐ[boltzmannMeasure (μ₁.prod μ₂) H₀ 1] fun _ ↦ Eupper_base) := by
    intro hae
    have hff : (boltzmannMeasure (μ₁.prod μ₂) H₀ 1) {(false, false)} = 0 := by
      have hsub : {(false, false)} ⊆ {p : Bool × Bool | U p ≠ Eupper_base} := by
        intro p hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        simp only [Set.mem_ofPred_eq, U, ↓reduceIte]
        linarith
      exact measure_mono_null hsub (ae_iff.mp hae)
    exact bool_prod_boltzmannMeasure_singleton_ne_zero H₀ 1 hZ₀ (false, false) hff
  have hstrict := two_sided_bogoliubov_measure_strict zero_lt_one hZ₀ hZ hU_int hU₀_int
    hnot_ae hnot_ae₀
  rw [boltzmannPartition_prod μ₁ μ₂ H₁ H₂ 1] at hstrict
  have hEupper_eq :
      ∫ p, U p ∂((boltzmannMeasure μ₁ H₁ 1).prod (boltzmannMeasure μ₂ H₂ 1)) = Eupper_base := by
    rw [← boltzmannMeasure_prod μ₁ μ₂ H₁ H₂ 1]
  set ΔF : ℝ := interfaceFreeEnergy 1
    (boltzmannPartition (μ₁.prod μ₂) H 1)
    (boltzmannPartition μ₁ H₁ 1 * boltzmannPartition μ₂ H₂ 1)
  have hlt1 : Elower < ΔF := hstrict.1
  have hlt2 : ΔF < Eupper_base := hstrict.2
  have hsgn : 0 ≤ Elower * Eupper_base :=
    mul_nonneg_of_nonpos_of_nonpos hElower_lt0.le hEupper_lt0.le
  have hQmin_pos : 0 < thermoQualityMin Elower Eupper_base (-2) := by
    rw [thermoQualityMin_def, abs_of_nonpos hElower_lt0.le, abs_of_nonpos hEupper_lt0.le,
      min_eq_right (by linarith)]
    norm_num
    linarith
  have hQmin_lt : thermoQualityMin Elower Eupper_base (-2) < thermoQualityFactor ΔF (-2) :=
    thermoQualityMin_lt_of_same_sign hlt1 hlt2 hsgn (by norm_num)
  have hQ_lt_max : thermoQualityFactor ΔF (-2) < thermoQualityMax Elower Eupper_base (-2) :=
    thermoQualityFactor_lt_max hlt1 hlt2 (by norm_num)
  have hQmax_lt_one : thermoQualityMax Elower Eupper_base (-2) < 1 := by
    rw [thermoQualityMax_def, abs_of_nonpos hElower_lt0.le, abs_of_nonpos hEupper_lt0.le,
      max_eq_left (by linarith)]
    norm_num
    linarith
  refine ⟨H₁, H₂, U, hZ₁, hZ₂, hZ, hU_int, hU₀_prod_int, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlt1
  · rwa [hEupper_eq]
  · rwa [hEupper_eq]
  · rwa [hEupper_eq]
  · rwa [hEupper_eq]
  · rwa [hEupper_eq]

/-- **Sharpness counterexample for the same-sign hypothesis in `thermoQualityMin_le_of_same_sign`**:
taking `Elower = -1`, `ΔF = 0`, `Eupper = 1`, and `Eref = 1` satisfies `Elower ≤ ΔF ≤ Eupper` with
opposite signs (`Elower * Eupper = -1 < 0`), while `thermoQualityFactor 0 1 = 0 < 1 =
thermoQualityMin (-1) 1 1`. -/
theorem exists_thermoQualityFactor_lt_min_of_opposite_signs :
    ∃ Elower ΔF Eupper Eref : ℝ,
      Elower ≤ ΔF ∧ ΔF ≤ Eupper ∧ Elower * Eupper < 0 ∧
      thermoQualityFactor ΔF Eref < thermoQualityMin Elower Eupper Eref := by
  refine ⟨-1, 0, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  simp [thermoQualityFactor_def, thermoQualityMin_def]

end Witnesses

end ProbabilityTheory

namespace Matrix

open scoped Kronecker

section QuantumWitness

/-- **Non-vacuity two-qubit diagonal quantum witness**: on `Fin 2 × Fin 2` over `ℂ` at inverse
temperature `β = 1`, diagonal single-qubit Hamiltonians `H₁ = diag(1, 0)`, `H₂ = diag(1, 0)` and
diagonal ferromagnetic coupling `U = diag(-1, 0, 0, -1)` satisfy all hypotheses of
`Matrix.two_sided_bogoliubov_quantum` with strictly distinct trace bounds
`Re Tr(U ρ_{H, 1}) < Re Tr(U (ρ_{H₁, 1} ⊗ₖ ρ_{H₂, 1}))`. -/
theorem exists_twoQubit_quantum_bogoliubov_witness :
    ∃ (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      H₁.IsHermitian ∧ H₂.IsHermitian ∧ U.IsHermitian ∧
      let H := kroneckerSum H₁ H₂ + U
      RCLike.re (U * gibbsDensity H 1⁻¹).trace ≤
        quantumInterfaceFreeEnergy H (kroneckerSum H₁ H₂) 1 ∧
      quantumInterfaceFreeEnergy H (kroneckerSum H₁ H₂) 1 ≤
        RCLike.re (U * (gibbsDensity H₁ 1⁻¹ ⊗ₖ gibbsDensity H₂ 1⁻¹)).trace ∧
      RCLike.re (U * gibbsDensity H 1⁻¹).trace <
        RCLike.re (U * (gibbsDensity H₁ 1⁻¹ ⊗ₖ gibbsDensity H₂ 1⁻¹)).trace := by
  let d₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let d₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let dU : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then -1 else 0
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal d₁
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal d₂
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := diagonal dU
  have hH₁ : H₁.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H₁, d₁]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H₂, d₂]
  have hU : U.IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [U, dU]
  have hbog := two_sided_bogoliubov_quantum hH₁ hH₂ hU zero_lt_one
  have hH₀_diag : kroneckerSum H₁ H₂ = diagonal (fun p : Fin 2 × Fin 2 ↦ d₁ p.1 + d₂ p.2) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [kroneckerSum_apply, H₁, H₂, d₁, d₂]
  have hH_diag : kroneckerSum H₁ H₂ + U =
      diagonal (fun p : Fin 2 × Fin 2 ↦ d₁ p.1 + d₂ p.2 + dU p) := by
    rw [hH₀_diag, ← diagonal_add]
    simp [U]
  have hexp_H : NormedSpace.exp (-((1 : ℝ) • (kroneckerSum H₁ H₂ + U))) =
      diagonal (fun p : Fin 2 × Fin 2 ↦ NormedSpace.exp (-(d₁ p.1 + d₂ p.2 + dU p))) := by
    rw [one_smul, hH_diag, diagonal_neg, Matrix.exp_diagonal]
    congr 1
    ext p
    exact Pi.coe_exp _ p
  have hexp_H₀ : NormedSpace.exp (-((1 : ℝ) • kroneckerSum H₁ H₂)) =
      diagonal (fun p : Fin 2 × Fin 2 ↦ NormedSpace.exp (-(d₁ p.1 + d₂ p.2))) := by
    rw [one_smul, hH₀_diag, diagonal_neg, Matrix.exp_diagonal]
    congr 1
    ext p
    exact Pi.coe_exp _ p
  have hZ_val : RCLike.re (NormedSpace.exp (-((1 : ℝ) • (kroneckerSum H₁ H₂ + U)))).trace =
      Real.exp 1 + 3 * Real.exp (-1) := by
    rw [hexp_H, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [d₁, d₂, dU, ↓reduceIte, Fin.isValue, zero_ne_one, add_zero, map_add,
      ← Complex.exp_eq_exp_ℂ]
    norm_num
    rw [show Complex.exp (1 : ℂ) = Complex.exp ((1 : ℝ) : ℂ) by norm_num,
      show Complex.exp (-1 : ℂ) = Complex.exp ((-1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.exp_ofReal_re]
    ring
  have hZ₀_val : RCLike.re (NormedSpace.exp (-((1 : ℝ) • kroneckerSum H₁ H₂))).trace =
      1 + 2 * Real.exp (-1) + Real.exp (-2) := by
    rw [hexp_H₀, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [d₁, d₂, ↓reduceIte, Fin.isValue, map_add, ← Complex.exp_eq_exp_ℂ]
    norm_num
    rw [show Complex.exp (-1 : ℂ) = Complex.exp ((-1 : ℝ) : ℂ) by norm_num,
      show Complex.exp (-2 : ℂ) = Complex.exp ((-2 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.exp_ofReal_re]
    ring
  have htr_H : RCLike.re (U * gibbsDensity (kroneckerSum H₁ H₂ + U) 1⁻¹).trace =
      -(Real.exp 1 + Real.exp (-1)) / (Real.exp 1 + 3 * Real.exp (-1)) := by
    dsimp only [U]
    rw [gibbsDensity_def, inv_inv, hZ_val, Matrix.mul_smul, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hexp_H, diagonal_mul_diagonal,
      trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [d₁, d₂, dU, ↓reduceIte, Fin.isValue, zero_ne_one, add_zero, neg_mul, one_mul,
      zero_mul, map_add, map_neg, ← Complex.exp_eq_exp_ℂ]
    norm_num
    rw [show Complex.exp (1 : ℂ) = Complex.exp ((1 : ℝ) : ℂ) by norm_num,
      show Complex.exp (-1 : ℂ) = Complex.exp ((-1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.exp_ofReal_re]
    ring
  have htr_H₀ : RCLike.re (U * (gibbsDensity H₁ 1⁻¹ ⊗ₖ gibbsDensity H₂ 1⁻¹)).trace =
      -(1 + Real.exp (-2)) / (1 + 2 * Real.exp (-1) + Real.exp (-2)) := by
    rw [← IsHermitian.gibbsDensity_kroneckerSum hH₁ hH₂ 1⁻¹]
    dsimp only [U]
    rw [gibbsDensity_def, inv_inv, hZ₀_val,
      Matrix.mul_smul, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hexp_H₀,
      diagonal_mul_diagonal, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [d₁, d₂, dU, ↓reduceIte, Fin.isValue, zero_ne_one, add_zero, neg_mul, one_mul,
      zero_mul, map_add, map_neg, ← Complex.exp_eq_exp_ℂ]
    norm_num
    rw [show Complex.exp (-2 : ℂ) = Complex.exp ((-2 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re]
    ring
  have hlt : RCLike.re (U * gibbsDensity (kroneckerSum H₁ H₂ + U) 1⁻¹).trace <
      RCLike.re (U * (gibbsDensity H₁ 1⁻¹ ⊗ₖ gibbsDensity H₂ 1⁻¹)).trace := by
    rw [htr_H, htr_H₀, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    have hexp0 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      simp
    have hgt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hpos1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    nlinarith [sq_nonneg (Real.exp (-1) - 1)]
  exact ⟨H₁, H₂, U, hH₁, hH₂, hU, hbog.1, hbog.2, hlt⟩

end QuantumWitness

end Matrix
