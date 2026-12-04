/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real-Gas Mixtures, Pipe Enthalpy Relaxation, and Joule–Thomson Throttling

This module develops reusable real-analysis and thermodynamic infrastructure for steady
one-dimensional real-gas mixture flow in pipes:

1. **Specific enthalpy, Helmholtz real-gas equations of state, and molar mixtures**: specific
   enthalpy $h = e + p/\rho$, the ideal-plus-residual Helmholtz compressibility factor
   $z = 1 + \delta\,\partial_\delta \alpha^{\mathrm{r}}$, the real-gas pressure relation
   $p = z \rho_{\mathrm{m}} R T$, molar-fraction weighted mixture molar mass
   $\bar{\mu}(\mu, \zeta) = \sum_i \zeta_i \mu_i$ over finite species distributions
   `ProbabilityTheory.IsProbDist`, strict molar-mass reduction under lighter-species dilution, and
   mixture mass density $\rho = \rho_{\mathrm{m}} \bar{\mu}$.
2. **Stationary 1D pipe enthalpy ODE and exponential soil-temperature relaxation**: the
   stationary axial enthalpy balance $H'(x) = -\pi D c_h (T(x) - T_s) (\mu / Q_m)$ on $[0, L]$,
   adiabatic isoenthalpic conservation when $c_h = 0$, the exact exponential soil-temperature
   relaxation profile under constant isobaric heat capacity $c_p \neq 0$ (proved via an
   integrating factor and `Convex.is_const_of_fderivWithin_eq_zero`), asymptotic convergence to
   soil temperature $T_s$, and interval containment between initial and ambient temperatures.
3. **Multivariate Fréchet Joule–Thomson throttling**: the Joule–Thomson coefficient
   $\mu_{\mathrm{JT}} = -(\partial H / \partial P)_T / (\partial H / \partial T)_P$, the
   general isoenthalpic chain-rule identity $T' = \mu_{\mathrm{JT}} P'$ along any differentiable
   parameterized curve $s \mapsto (T(s), P(s))$ on which $s \mapsto H(T(s), P(s))$ has vanishing
   derivative, specialization to pressure-parameterized isoenthalpic curves $P \mapsto T(P)$, and
   exact Fréchet analysis of the linearized non-ideal enthalpy $H(T, P) = c_p T - a P$.
4. **Dense-phase envelope boundary predicate**: the saturation-pressure margin
   $P - P_{\mathrm{sat}}(T, \zeta)$ and the strict dense-phase predicate
   $P_{\mathrm{sat}}(T, \zeta) < P$, together with pressure monotonicity, saturation-curve
   antitonicity, cooling preservation for monotone saturation curves, and nontrivial witnesses.

## Main definitions

- `PaperLib.PipeFlow.specificEnthalpy`: specific enthalpy $e + p / \rho$.
- `PaperLib.PipeFlow.helmholtzCompressibility`, `PaperLib.PipeFlow.realGasPressure`: Helmholtz
  residual compressibility factor and real-gas equation of state pressure.
- `PaperLib.PipeFlow.mixtureMolarMass`, `PaperLib.PipeFlow.massDensity`: molar-fraction weighted
  mixture molar mass and mixture mass density on finite species index types.
- `PaperLib.PipeFlow.pipeEnthalpyRhs`, `PaperLib.PipeFlow.SatisfiesPipeEnthalpyODEOn`,
  `PaperLib.PipeFlow.soilRelaxationRate`, `PaperLib.PipeFlow.soilRelaxationTemp`: stationary 1D
  pipe enthalpy balance, soil-temperature relaxation rate, and exponential relaxation profile.
- `PaperLib.PipeFlow.jouleThomsonCoeff`, `PaperLib.PipeFlow.nonIdealEnthalpy`: Joule–Thomson
  throttling coefficient and linearized non-ideal gas enthalpy.
- `PaperLib.PipeFlow.phaseBoundaryMargin`, `PaperLib.PipeFlow.IsAbovePhaseBoundary`:
  saturation-pressure margin and strict dense-phase envelope predicate.

## Main results

- `PaperLib.PipeFlow.specificEnthalpy_of_realGas`,
  `PaperLib.PipeFlow.helmholtzCompressibility_eq_one_iff`,
  `PaperLib.PipeFlow.realGasPressure_helmholtz_decomp`: ideal-plus-residual pressure
  decomposition and real-gas specific enthalpy simplification.
- `PaperLib.PipeFlow.mixtureMolarMass_pos`,
  `PaperLib.PipeFlow.mixtureMolarMass_le_of_forall_le`,
  `PaperLib.PipeFlow.le_mixtureMolarMass_of_forall_le`,
  `PaperLib.PipeFlow.mixtureMolarMass_pi_single`,
  `PaperLib.PipeFlow.mixtureMolarMass_lt_of_dilution`, `PaperLib.PipeFlow.massDensity_pos`:
  mixture molar-mass bounds, dilution strict inequality, and mass-density positivity on
  `ProbabilityTheory.IsProbDist`.
- `PaperLib.PipeFlow.eq_at_zero_of_satisfiesPipeEnthalpyODEOn_zero_heatTransfer`,
  `PaperLib.PipeFlow.eq_soilRelaxationTemp_of_satisfiesPipeEnthalpyODEOn`,
  `PaperLib.PipeFlow.tendsto_soilRelaxationTemp_atTop`,
  `PaperLib.PipeFlow.soilRelaxationTemp_mem_Icc_of_le`,
  `PaperLib.PipeFlow.soilRelaxationTemp_mem_Icc_of_ge`,
  `PaperLib.PipeFlow.satisfiesPipeEnthalpyODEOn_soilRelaxation`: adiabatic isoenthalpic
  conservation, exact exponential soil-temperature relaxation, asymptotic convergence, and
  qualitative bounds.
- `PaperLib.PipeFlow.hasDerivAt_temp_eq_jouleThomson_mul_pressure`,
  `PaperLib.PipeFlow.hasDerivAt_eq_jouleThomsonCoeff_of_isoenthalpic`,
  `PaperLib.PipeFlow.hasFDerivAt_nonIdealEnthalpy`,
  `PaperLib.PipeFlow.hasDerivAt_isoenthalpic_nonIdealEnthalpy`: Fréchet-derivative
  Joule–Thomson throttling law and linearized non-ideal enthalpy analysis.
- `PaperLib.PipeFlow.isAbovePhaseBoundary_iff_phaseBoundaryMargin_pos`,
  `PaperLib.PipeFlow.IsAbovePhaseBoundary.mono_pressure`,
  `PaperLib.PipeFlow.IsAbovePhaseBoundary.anti_psat`,
  `PaperLib.PipeFlow.IsAbovePhaseBoundary.of_cooling_le`: dense-phase envelope margin
  characterization, monotonicity, and nontrivial positive and negative witnesses.

## References

- A. J. Chorin and J. E. Marsden, *A Mathematical Introduction to Fluid Mechanics*,
  Springer, 1979. DOI: `10.1007/978-1-4684-0082-3`.
- A. Bermúdez, X. López, and M. E. Vázquez-Cendón, *Numerical solution of non-isothermal
  non-adiabatic flow of real gases in pipelines*, Journal of Computational Physics 323 (2016),
  126–148. DOI: `10.1016/j.jcp.2016.07.020`.
- R. A. Buckingham and J. Corner, *Tables of second virial and low-pressure Joule–Thomson
  coefficients for intermolecular potentials with exponential repulsion*, Proceedings of the
  Royal Society of London. Series A 189 (1947), 118–129. DOI: `10.1098/rspa.1947.0032`.
- S. Wu, R. Z. Ríos-Mercado, E. A. Boyd, and L. R. Scott, *Model relaxations for the fuel cost
  minimization of steady-state gas pipeline networks*, Mathematical and Computer Modelling 31
  (2000), 197–220. DOI: `10.1016/s0895-7177(99)00232-0`.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib.PipeFlow

/-! ### Specific Enthalpy, Helmholtz Real-Gas EoS, and Molar Mixtures -/

section RealGasMixtures

/-- Specific enthalpy $h = e + p / \rho$ expressed in terms of specific internal energy $e$,
pressure $p$, and mass density $\rho$. -/
noncomputable def specificEnthalpy (e p ρ : ℝ) : ℝ :=
  e + p / ρ

/-- Unfolding formula for `PaperLib.PipeFlow.specificEnthalpy`. -/
lemma specificEnthalpy_def (e p ρ : ℝ) :
    specificEnthalpy e p ρ = e + p / ρ :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.specificEnthalpy`. -/
@[grind =]
lemma specificEnthalpy_apply (e p ρ : ℝ) :
    specificEnthalpy e p ρ = e + p / ρ :=
  by rfl

/-- Helmholtz real-gas compressibility factor $z = 1 + \delta\,\partial_\delta \alpha^{\mathrm{r}}$
as a function of reduced density $\delta$ and residual Helmholtz derivative
`dAlphaRes` $= \partial_\delta \alpha^{\mathrm{r}}$. -/
def helmholtzCompressibility (δ dAlphaRes : ℝ) : ℝ :=
  1 + δ * dAlphaRes

/-- Unfolding formula for `PaperLib.PipeFlow.helmholtzCompressibility`. -/
lemma helmholtzCompressibility_def (δ dAlphaRes : ℝ) :
    helmholtzCompressibility δ dAlphaRes = 1 + δ * dAlphaRes :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.helmholtzCompressibility`. -/
@[grind =]
lemma helmholtzCompressibility_apply (δ dAlphaRes : ℝ) :
    helmholtzCompressibility δ dAlphaRes = 1 + δ * dAlphaRes :=
  by rfl

/-- For nonzero reduced density $\delta \neq 0$, the Helmholtz compressibility factor equals $1$
if and only if the residual derivative $\partial_\delta \alpha^{\mathrm{r}}$ vanishes. -/
theorem helmholtzCompressibility_eq_one_iff {δ dAlphaRes : ℝ} (hδ : δ ≠ 0) :
    helmholtzCompressibility δ dAlphaRes = 1 ↔ dAlphaRes = 0 := by
  rw [helmholtzCompressibility_apply]
  constructor
  · intro h
    have hmul : δ * dAlphaRes = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hδ
  · intro h
    simp [h]

/-- Real-gas equation of state pressure $p = z \rho_{\mathrm{m}} R T$ in terms of compressibility
factor $z$, molar density $\rho_{\mathrm{m}}$, universal gas constant $R$, and temperature $T$. -/
def realGasPressure (z ρm R T : ℝ) : ℝ :=
  z * ρm * R * T

/-- Unfolding formula for `PaperLib.PipeFlow.realGasPressure`. -/
lemma realGasPressure_def (z ρm R T : ℝ) :
    realGasPressure z ρm R T = z * ρm * R * T :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.realGasPressure`. -/
@[grind =]
lemma realGasPressure_apply (z ρm R T : ℝ) :
    realGasPressure z ρm R T = z * ρm * R * T :=
  by rfl

/-- Ideal-plus-residual decomposition of the real-gas pressure under the Helmholtz compressibility
factor $z = 1 + \delta\,\partial_\delta \alpha^{\mathrm{r}}$. -/
theorem realGasPressure_helmholtz_decomp (δ dAlphaRes ρm R T : ℝ) :
    realGasPressure (helmholtzCompressibility δ dAlphaRes) ρm R T =
      ρm * R * T + δ * dAlphaRes * ρm * R * T := by
  rw [realGasPressure_apply, helmholtzCompressibility_apply]
  ring

/-- For nonzero molar density $\rho_{\mathrm{m}} \neq 0$, substituting the real-gas pressure
$p = z \rho_{\mathrm{m}} R T$ and mass density $\rho = \rho_{\mathrm{m}} \bar{\mu}$ into
specific enthalpy yields $e + z R T / \bar{\mu}$. -/
theorem specificEnthalpy_of_realGas {e z ρm R T μBar : ℝ} (hρm : ρm ≠ 0) :
    specificEnthalpy e (realGasPressure z ρm R T) (ρm * μBar) = e + z * R * T / μBar := by
  rw [specificEnthalpy_apply, realGasPressure_apply]
  have hfrac : z * ρm * R * T / (ρm * μBar) = z * R * T / μBar := by
    calc
      z * ρm * R * T / (ρm * μBar) = (ρm * (z * R * T)) / (ρm * μBar) := by ring
      _ = z * R * T / μBar := mul_div_mul_left (z * R * T) μBar hρm
  rw [hfrac]

/-- Molar-fraction weighted mixture molar mass $\bar{\mu}(\mu, \zeta) = \sum_i \zeta_i \mu_i$ for
component molar masses $\mu : \iota \to \mathbb{R}$ and molar fractions
$\zeta : \iota \to \mathbb{R}$ on a finite species index type $\iota$. -/
def mixtureMolarMass {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) : ℝ :=
  ∑ i, ζ i * μ i

/-- Unfolding formula for `PaperLib.PipeFlow.mixtureMolarMass`. -/
lemma mixtureMolarMass_def {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) :
    mixtureMolarMass μ ζ = ∑ i, ζ i * μ i :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.mixtureMolarMass`. -/
@[grind =]
lemma mixtureMolarMass_apply {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) :
    mixtureMolarMass μ ζ = ∑ i, ζ i * μ i :=
  by rfl

/-- The mixture molar mass of a probability distribution of molar fractions is strictly positive
whenever every component molar mass is strictly positive. -/
theorem mixtureMolarMass_pos {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ}
    (hζ : ProbabilityTheory.IsProbDist ζ) (hμ : ∀ i, 0 < μ i) :
    0 < mixtureMolarMass μ ζ := by
  rw [mixtureMolarMass_apply]
  obtain ⟨i₀, hi₀⟩ := hζ.exists_pos
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hζ.nonneg i) (hμ i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hμ i₀)⟩

/-- If every component molar mass satisfies $\mu_i \le M$, then the mixture molar mass under any
molar-fraction probability distribution satisfies $\bar{\mu}(\mu, \zeta) \le M$. -/
theorem mixtureMolarMass_le_of_forall_le {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ} {M : ℝ}
    (hζ : ProbabilityTheory.IsProbDist ζ) (hM : ∀ i, μ i ≤ M) :
    mixtureMolarMass μ ζ ≤ M := by
  rw [mixtureMolarMass_apply]
  calc
    ∑ i, ζ i * μ i ≤ ∑ i, ζ i * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM i) (hζ.nonneg i)
    _ = (∑ i, ζ i) * M := (Finset.sum_mul Finset.univ ζ M).symm
    _ = M := by rw [hζ.sum_eq_one, one_mul]

/-- If every component molar mass satisfies $m \le \mu_i$, then the mixture molar mass under any
molar-fraction probability distribution satisfies $m \le \bar{\mu}(\mu, \zeta)$. -/
theorem le_mixtureMolarMass_of_forall_le {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ} {m : ℝ}
    (hζ : ProbabilityTheory.IsProbDist ζ) (hm : ∀ i, m ≤ μ i) :
    m ≤ mixtureMolarMass μ ζ := by
  rw [mixtureMolarMass_apply]
  calc
    m = (∑ i, ζ i) * m := by rw [hζ.sum_eq_one, one_mul]
    _ = ∑ i, ζ i * m := Finset.sum_mul Finset.univ ζ m
    _ ≤ ∑ i, ζ i * μ i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (hζ.nonneg i)

/-- For a pure species represented by the Dirac molar-fraction vector `Pi.single i₀ 1`, the mixture
molar mass equals the species molar mass $\mu_{i_0}$. -/
@[simp, grind =]
theorem mixtureMolarMass_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (i₀ : ι) :
    mixtureMolarMass μ (Pi.single i₀ (1 : ℝ)) = μ i₀ := by
  rw [mixtureMolarMass_apply]
  simp [Pi.single_apply]

/-- Strict dilution reduction of mixture molar mass: if $\zeta$ is a molar-fraction probability
distribution with $\zeta_{i_0} < 1$ and every other species $j \neq i_0$ is strictly lighter
($\mu_j < \mu_{i_0}$), then $\bar{\mu}(\mu, \zeta) < \mu_{i_0}$. -/
theorem mixtureMolarMass_lt_of_dilution {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ} {i₀ : ι}
    (hζ : ProbabilityTheory.IsProbDist ζ) (himp : ζ i₀ < 1)
    (hlight : ∀ j, j ≠ i₀ → μ j < μ i₀) :
    mixtureMolarMass μ ζ < μ i₀ := by
  classical
  have hsum_rest : ∑ j ∈ Finset.univ.erase i₀, ζ j = 1 - ζ i₀ := by
    have hadd := Finset.add_sum_erase Finset.univ ζ (Finset.mem_univ i₀)
    linarith [hζ.sum_eq_one]
  have hrest_pos : 0 < ∑ j ∈ Finset.univ.erase i₀, ζ j := by linarith
  have hex : ∃ j ∈ Finset.univ.erase i₀, 0 < ζ j := by
    by_contra! hle
    have hzero : ∑ j ∈ Finset.univ.erase i₀, ζ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hle j ‹_›) (hζ.nonneg j)
    linarith [hrest_pos]
  obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := hex
  have hj₀_ne : j₀ ≠ i₀ := Finset.ne_of_mem_erase hj₀_mem
  have hstrict :
      ∑ j ∈ Finset.univ.erase i₀, ζ j * μ j < ∑ j ∈ Finset.univ.erase i₀, ζ j * μ i₀ := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨j₀, hj₀_mem, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hlight j (Finset.ne_of_mem_erase hj)).le (hζ.nonneg j)
    · exact mul_lt_mul_of_pos_left (hlight j₀ hj₀_ne) hj₀_pos
  have hsplit_lhs :
      mixtureMolarMass μ ζ = ζ i₀ * μ i₀ + ∑ j ∈ Finset.univ.erase i₀, ζ j * μ j := by
    rw [mixtureMolarMass_apply, ← Finset.add_sum_erase Finset.univ (fun i ↦ ζ i * μ i)
      (Finset.mem_univ i₀)]
  have hsplit_rhs :
      μ i₀ = ζ i₀ * μ i₀ + ∑ j ∈ Finset.univ.erase i₀, ζ j * μ i₀ := by
    rw [← Finset.sum_mul, hsum_rest]
    ring
  linarith

/-- Mixture mass density $\rho = \rho_{\mathrm{m}} \bar{\mu}(\mu, \zeta)$ obtained from molar
density $\rho_{\mathrm{m}}$ and molar-fraction weighted mixture molar mass. -/
def massDensity {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) (ρm : ℝ) : ℝ :=
  ρm * mixtureMolarMass μ ζ

/-- Unfolding formula for `PaperLib.PipeFlow.massDensity`. -/
lemma massDensity_def {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) (ρm : ℝ) :
    massDensity μ ζ ρm = ρm * mixtureMolarMass μ ζ :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.massDensity`. -/
@[grind =]
lemma massDensity_apply {ι : Type*} [Fintype ι] (μ ζ : ι → ℝ) (ρm : ℝ) :
    massDensity μ ζ ρm = ρm * mixtureMolarMass μ ζ :=
  by rfl

/-- The mixture mass density is strictly positive whenever the molar density is positive, the
molar fractions form a probability distribution, and every component molar mass is positive. -/
theorem massDensity_pos {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ} {ρm : ℝ}
    (hρm : 0 < ρm) (hζ : ProbabilityTheory.IsProbDist ζ) (hμ : ∀ i, 0 < μ i) :
    0 < massDensity μ ζ ρm := by
  rw [massDensity_apply]
  exact mul_pos hρm (mixtureMolarMass_pos hζ hμ)

end RealGasMixtures

/-! ### Stationary 1D Pipe Enthalpy ODE and Exponential Soil-Temperature Relaxation -/

section PipeEnthalpyODE

/-- Right-hand side of the stationary one-dimensional pipe enthalpy balance
$H'(x) = -\pi D c_h (T - T_s) (\mu / Q_m)$, where $D$ is pipe diameter, $c_h$ is the heat
transfer coefficient, $T_s$ is ambient soil temperature, $\mu$ is molar mass, $Q_m$ is mass
flow rate, and $T$ is local fluid temperature. -/
noncomputable def pipeEnthalpyRhs (D ch Ts μ Qm T : ℝ) : ℝ :=
  -Real.pi * D * ch * (T - Ts) * (μ / Qm)

/-- Unfolding formula for `PaperLib.PipeFlow.pipeEnthalpyRhs`. -/
lemma pipeEnthalpyRhs_def (D ch Ts μ Qm T : ℝ) :
    pipeEnthalpyRhs D ch Ts μ Qm T = -Real.pi * D * ch * (T - Ts) * (μ / Qm) :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.pipeEnthalpyRhs`. -/
@[grind =]
lemma pipeEnthalpyRhs_apply (D ch Ts μ Qm T : ℝ) :
    pipeEnthalpyRhs D ch Ts μ Qm T = -Real.pi * D * ch * (T - Ts) * (μ / Qm) :=
  by rfl

/-- Predicate stating that an enthalpy profile $H : \mathbb{R} \to \mathbb{R}$ and temperature
profile $T : \mathbb{R} \to \mathbb{R}$ satisfy the stationary 1D pipe enthalpy ODE on $[0, L]$
with positive pipe length $L > 0$ and nonzero mass flow rate $Q_m \neq 0$. -/
def SatisfiesPipeEnthalpyODEOn (D ch Ts μ Qm L : ℝ) (H T : ℝ → ℝ) : Prop :=
  0 < L ∧ Qm ≠ 0 ∧
    ∀ x ∈ Icc 0 L, HasDerivWithinAt H (pipeEnthalpyRhs D ch Ts μ Qm (T x)) (Icc 0 L) x

/-- Unfolding formula for `PaperLib.PipeFlow.SatisfiesPipeEnthalpyODEOn`. -/
lemma satisfiesPipeEnthalpyODEOn_def (D ch Ts μ Qm L : ℝ) (H T : ℝ → ℝ) :
    SatisfiesPipeEnthalpyODEOn D ch Ts μ Qm L H T =
      (0 < L ∧ Qm ≠ 0 ∧
        ∀ x ∈ Icc 0 L, HasDerivWithinAt H (pipeEnthalpyRhs D ch Ts μ Qm (T x)) (Icc 0 L) x) :=
  by rfl

/-- Characterization of `PaperLib.PipeFlow.SatisfiesPipeEnthalpyODEOn`. -/
@[grind =]
lemma satisfiesPipeEnthalpyODEOn_iff {D ch Ts μ Qm L : ℝ} {H T : ℝ → ℝ} :
    SatisfiesPipeEnthalpyODEOn D ch Ts μ Qm L H T ↔
      0 < L ∧ Qm ≠ 0 ∧
        ∀ x ∈ Icc 0 L, HasDerivWithinAt H (pipeEnthalpyRhs D ch Ts μ Qm (T x)) (Icc 0 L) x :=
  Iff.rfl

/-- Spatial soil-temperature relaxation rate $\lambda = \pi D c_h \mu / (Q_m c_p)$ governing
exponential thermal equilibration along a buried pipe with constant isobaric heat capacity $c_p$. -/
noncomputable def soilRelaxationRate (D ch μ Qm cp : ℝ) : ℝ :=
  Real.pi * D * ch * μ / (Qm * cp)

/-- Unfolding formula for `PaperLib.PipeFlow.soilRelaxationRate`. -/
lemma soilRelaxationRate_def (D ch μ Qm cp : ℝ) :
    soilRelaxationRate D ch μ Qm cp = Real.pi * D * ch * μ / (Qm * cp) :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.soilRelaxationRate`. -/
@[grind =]
lemma soilRelaxationRate_apply (D ch μ Qm cp : ℝ) :
    soilRelaxationRate D ch μ Qm cp = Real.pi * D * ch * μ / (Qm * cp) :=
  by rfl

/-- Exact exponential soil-temperature relaxation profile
$T(x) = T_s + (T_0 - T_s) \exp(-\lambda x)$ with $\lambda = \mathrm{soilRelaxationRate}$. -/
noncomputable def soilRelaxationTemp (T₀ Ts D ch μ Qm cp x : ℝ) : ℝ :=
  Ts + (T₀ - Ts) * Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x)

/-- Unfolding formula for `PaperLib.PipeFlow.soilRelaxationTemp`. -/
lemma soilRelaxationTemp_def (T₀ Ts D ch μ Qm cp x : ℝ) :
    soilRelaxationTemp T₀ Ts D ch μ Qm cp x =
      Ts + (T₀ - Ts) * Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x) :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.soilRelaxationTemp`. -/
@[grind =]
lemma soilRelaxationTemp_apply (T₀ Ts D ch μ Qm cp x : ℝ) :
    soilRelaxationTemp T₀ Ts D ch μ Qm cp x =
      Ts + (T₀ - Ts) * Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x) :=
  by rfl

/-- Helper: a real-valued function with vanishing derivative within $[0, L]$ ($L > 0$) is constant
on $[0, L]$. -/
private lemma eq_at_zero_of_hasDerivWithinAt_zero {L : ℝ} {f : ℝ → ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) x) :
    ∀ x ∈ Icc 0 L, f x = f 0 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hdiff : DifferentiableOn ℝ f (Icc 0 L) :=
    fun x hx ↦ (hf x hx).differentiableWithinAt
  have hfderiv : ∀ x ∈ Icc 0 L, fderivWithin ℝ f (Icc 0 L) x = 0 := by
    intro x hx
    have hfd : HasFDerivWithinAt f ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)))
        (Icc 0 L) x := (hf x hx).hasFDerivWithinAt
    rw [hfd.fderivWithin (huniq x hx)]
    ext
    simp
  intro x hx
  exact (convex_Icc 0 L).is_const_of_fderivWithin_eq_zero hdiff hfderiv hx
    ⟨le_rfl, hL.le⟩

/-- Adiabatic isoenthalpic conservation: when the heat transfer coefficient vanishes ($c_h = 0$),
any solution of the stationary pipe enthalpy ODE on $[0, L]$ has constant enthalpy
$H(x) = H(0)$ for all $x \in [0, L]$. -/
theorem eq_at_zero_of_satisfiesPipeEnthalpyODEOn_zero_heatTransfer
    {D Ts μ Qm L : ℝ} {H T : ℝ → ℝ}
    (hode : SatisfiesPipeEnthalpyODEOn D 0 Ts μ Qm L H T) :
    ∀ x ∈ Icc 0 L, H x = H 0 := by
  obtain ⟨hL, _, hderiv⟩ := satisfiesPipeEnthalpyODEOn_iff.mp hode
  refine eq_at_zero_of_hasDerivWithinAt_zero hL fun x hx ↦ ?_
  simpa [pipeEnthalpyRhs_apply] using hderiv x hx

/-- Exact exponential soil-temperature relaxation theorem: if $(H, T)$ satisfies the stationary
1D pipe enthalpy ODE on $[0, L]$, $H(x) = H_0 + c_p (T(x) - T_0)$ on $[0, L]$ with $c_p \neq 0$,
and $T(0) = T_0$, then $T(x)$ equals `soilRelaxationTemp T₀ Ts D ch μ Qm cp x` for all
$x \in [0, L]$. -/
theorem eq_soilRelaxationTemp_of_satisfiesPipeEnthalpyODEOn
    {D ch Ts μ Qm L cp H₀ T₀ : ℝ} {H T : ℝ → ℝ}
    (hode : SatisfiesPipeEnthalpyODEOn D ch Ts μ Qm L H T)
    (hcp : cp ≠ 0)
    (hconst : ∀ x ∈ Icc 0 L, H x = H₀ + cp * (T x - T₀))
    (hT0 : T 0 = T₀) :
    ∀ x ∈ Icc 0 L, T x = soilRelaxationTemp T₀ Ts D ch μ Qm cp x := by
  obtain ⟨hL, hQm, hHderiv⟩ := satisfiesPipeEnthalpyODEOn_iff.mp hode
  set lam : ℝ := soilRelaxationRate D ch μ Qm cp
  have hTderiv : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun y ↦ T y - Ts) (-lam * (T x - Ts)) (Icc 0 L) x := by
    intro x hx
    have hH_eq : HasDerivWithinAt (fun y ↦ (H y - H₀) / cp + (T₀ - Ts))
        ((pipeEnthalpyRhs D ch Ts μ Qm (T x) - 0) / cp + 0) (Icc 0 L) x :=
      (((hHderiv x hx).sub (hasDerivWithinAt_const x (Icc 0 L) H₀)).div_const cp).add
        (hasDerivWithinAt_const x (Icc 0 L) (T₀ - Ts))
    have hcongr : ∀ y ∈ Icc 0 L, T y - Ts = (H y - H₀) / cp + (T₀ - Ts) := by
      intro y hy
      rw [hconst y hy]
      field_simp [hcp]
      ring
    have hval : (pipeEnthalpyRhs D ch Ts μ Qm (T x) - 0) / cp + 0 = -lam * (T x - Ts) := by
      rw [pipeEnthalpyRhs_apply]
      change (-Real.pi * D * ch * (T x - Ts) * (μ / Qm) - 0) / cp + 0 =
        -(Real.pi * D * ch * μ / (Qm * cp)) * (T x - Ts)
      field_simp [hQm, hcp]
      ring
    rw [hval] at hH_eq
    exact hH_eq.congr hcongr (hcongr x hx)
  have hfactor : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun y ↦ (T y - Ts) * Real.exp (lam * y)) 0 (Icc 0 L) x := by
    intro x hx
    have hexp : HasDerivWithinAt (fun y ↦ Real.exp (lam * y)) (Real.exp (lam * x) * lam)
        (Icc 0 L) x := by
      have hlin : HasDerivWithinAt (fun y ↦ lam * y) lam (Icc 0 L) x := by
        simpa using (hasDerivWithinAt_id x (Icc 0 L)).const_mul lam
      simpa [mul_comm] using hlin.exp
    have hprod := (hTderiv x hx).mul hexp
    have hzero : (-lam * (T x - Ts)) * Real.exp (lam * x) +
        (T x - Ts) * (Real.exp (lam * x) * lam) = 0 := by ring
    rwa [hzero] at hprod
  have hconst_factor := eq_at_zero_of_hasDerivWithinAt_zero hL hfactor
  intro x hx
  have hfx := hconst_factor x hx
  simp only [mul_zero, Real.exp_zero, mul_one, hT0] at hfx
  rw [soilRelaxationTemp_apply]
  have hexp_mul :
      (T x - Ts) = (T₀ - Ts) * Real.exp (-lam * x) := by
    calc
      T x - Ts = ((T x - Ts) * Real.exp (lam * x)) * Real.exp (-(lam * x)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = (T₀ - Ts) * Real.exp (-(lam * x)) := by rw [hfx]
      _ = (T₀ - Ts) * Real.exp (-lam * x) := by ring_nf
  linarith

/-- At the pipe inlet $x = 0$, the soil-relaxation temperature profile equals $T_0$. -/
@[simp, grind =]
lemma soilRelaxationTemp_zero (T₀ Ts D ch μ Qm cp : ℝ) :
    soilRelaxationTemp T₀ Ts D ch μ Qm cp 0 = T₀ := by
  simp [soilRelaxationTemp_apply]

/-- If the inlet temperature equals the ambient soil temperature ($T_0 = T_s$), then the
soil-relaxation profile is identically $T_s$. -/
lemma soilRelaxationTemp_eq_const_of_eq (Ts D ch μ Qm cp x : ℝ) :
    soilRelaxationTemp Ts Ts D ch μ Qm cp x = Ts := by
  simp [soilRelaxationTemp_apply]

/-- When the spatial relaxation rate $\lambda = \mathrm{soilRelaxationRate}(D, c_h, \mu, Q_m, c_p)$
is strictly positive, the soil-relaxation temperature profile converges to ambient soil
temperature $T_s$ as $x \to +\infty$. -/
theorem tendsto_soilRelaxationTemp_atTop {T₀ Ts D ch μ Qm cp : ℝ}
    (hlam : 0 < soilRelaxationRate D ch μ Qm cp) :
    Tendsto (soilRelaxationTemp T₀ Ts D ch μ Qm cp) atTop (𝓝 Ts) := by
  have hneg : Tendsto (fun x : ℝ ↦ -(soilRelaxationRate D ch μ Qm cp) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hmul : Tendsto
      (fun x : ℝ ↦ Ts + (T₀ - Ts) * Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x))
      atTop (𝓝 (Ts + (T₀ - Ts) * 0)) :=
    (hexp.const_mul (T₀ - Ts)).const_add Ts
  have hfun : soilRelaxationTemp T₀ Ts D ch μ Qm cp =
      fun x : ℝ ↦ Ts + (T₀ - Ts) * Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x) := by
    ext x
    exact soilRelaxationTemp_apply T₀ Ts D ch μ Qm cp x
  rw [hfun]
  simpa using hmul

/-- For nonnegative relaxation rate and $x \ge 0$, if $T_0 \le T_s$ then the soil-relaxation
temperature remains in $[T_0, T_s]$. -/
theorem soilRelaxationTemp_mem_Icc_of_le {T₀ Ts D ch μ Qm cp x : ℝ}
    (hlam : 0 ≤ soilRelaxationRate D ch μ Qm cp) (hx : 0 ≤ x) (hT : T₀ ≤ Ts) :
    soilRelaxationTemp T₀ Ts D ch μ Qm cp x ∈ Icc T₀ Ts := by
  rw [soilRelaxationTemp_apply]
  set e : ℝ := Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x)
  have he_pos : 0 ≤ e := (Real.exp_pos _).le
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : T₀ - Ts ≤ 0 := sub_nonpos.mpr hT
  constructor
  · nlinarith [hdiff]
  · nlinarith [hdiff]

/-- For nonnegative relaxation rate and $x \ge 0$, if $T_s \le T_0$ then the soil-relaxation
temperature remains in $[T_s, T_0]$. -/
theorem soilRelaxationTemp_mem_Icc_of_ge {T₀ Ts D ch μ Qm cp x : ℝ}
    (hlam : 0 ≤ soilRelaxationRate D ch μ Qm cp) (hx : 0 ≤ x) (hT : Ts ≤ T₀) :
    soilRelaxationTemp T₀ Ts D ch μ Qm cp x ∈ Icc Ts T₀ := by
  rw [soilRelaxationTemp_apply]
  set e : ℝ := Real.exp (-(soilRelaxationRate D ch μ Qm cp) * x)
  have he_pos : 0 ≤ e := (Real.exp_pos _).le
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : 0 ≤ T₀ - Ts := sub_nonneg.mpr hT
  constructor
  · nlinarith [hdiff]
  · nlinarith [hdiff]

/-- Forward verification: the affine enthalpy profile paired with `soilRelaxationTemp` satisfies
`SatisfiesPipeEnthalpyODEOn` whenever $L > 0$, $Q_m \neq 0$, and $c_p \neq 0$. -/
theorem satisfiesPipeEnthalpyODEOn_soilRelaxation
    {D ch Ts μ Qm L cp H₀ T₀ : ℝ} (hL : 0 < L) (hQm : Qm ≠ 0) (hcp : cp ≠ 0) :
    SatisfiesPipeEnthalpyODEOn D ch Ts μ Qm L
      (fun x ↦ H₀ + cp * (soilRelaxationTemp T₀ Ts D ch μ Qm cp x - T₀))
      (soilRelaxationTemp T₀ Ts D ch μ Qm cp) := by
  refine satisfiesPipeEnthalpyODEOn_iff.mpr ⟨hL, hQm, fun x _ ↦ ?_⟩
  set lam : ℝ := soilRelaxationRate D ch μ Qm cp
  have hlin : HasDerivAt (fun y ↦ -lam * y) (-lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-lam)
  have hexp : HasDerivAt (fun y ↦ Real.exp (-lam * y)) (Real.exp (-lam * x) * (-lam)) x := by
    simpa [mul_comm] using hlin.exp
  have hTfun : soilRelaxationTemp T₀ Ts D ch μ Qm cp =
      fun y ↦ Ts + (T₀ - Ts) * Real.exp (-lam * y) := by
    ext y
    exact soilRelaxationTemp_apply T₀ Ts D ch μ Qm cp y
  have hT : HasDerivAt (soilRelaxationTemp T₀ Ts D ch μ Qm cp)
      ((T₀ - Ts) * (Real.exp (-lam * x) * (-lam))) x := by
    rw [hTfun]
    exact (hexp.const_mul (T₀ - Ts)).const_add Ts
  have hH : HasDerivAt (fun y ↦ H₀ + cp * (soilRelaxationTemp T₀ Ts D ch μ Qm cp y - T₀))
      (cp * ((T₀ - Ts) * (Real.exp (-lam * x) * (-lam)))) x := by
    simpa using ((hT.sub (hasDerivAt_const x T₀)).const_mul cp).const_add H₀
  have hval : cp * ((T₀ - Ts) * (Real.exp (-lam * x) * (-lam))) =
      pipeEnthalpyRhs D ch Ts μ Qm (soilRelaxationTemp T₀ Ts D ch μ Qm cp x) := by
    rw [pipeEnthalpyRhs_apply, soilRelaxationTemp_apply]
    change cp * ((T₀ - Ts) * (Real.exp (-(Real.pi * D * ch * μ / (Qm * cp)) * x) *
      (-(Real.pi * D * ch * μ / (Qm * cp))))) =
      -Real.pi * D * ch *
        (Ts + (T₀ - Ts) * Real.exp (-(Real.pi * D * ch * μ / (Qm * cp)) * x) - Ts) * (μ / Qm)
    field_simp [hQm, hcp]
    ring
  rw [hval] at hH
  exact hH.hasDerivWithinAt

/-- Nontrivial positive witness on $\mathbb{R}$ for
`PaperLib.PipeFlow.SatisfiesPipeEnthalpyODEOn`. -/
theorem exists_satisfiesPipeEnthalpyODEOn :
    ∃ (H T : ℝ → ℝ), SatisfiesPipeEnthalpyODEOn 1 1 280 1 1 1 H T :=
  ⟨fun x ↦ 0 + 1 * (soilRelaxationTemp 300 280 1 1 1 1 1 x - 300),
    soilRelaxationTemp 300 280 1 1 1 1 1,
    satisfiesPipeEnthalpyODEOn_soilRelaxation one_pos one_ne_zero one_ne_zero⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `PaperLib.PipeFlow.SatisfiesPipeEnthalpyODEOn`:
constant enthalpy with fluid temperature strictly above ambient soil temperature violates the
nonzero heat-loss ODE. -/
theorem exists_not_satisfiesPipeEnthalpyODEOn :
    ∃ (H T : ℝ → ℝ), ¬ SatisfiesPipeEnthalpyODEOn 1 1 280 1 1 1 H T := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 300, fun h ↦ ?_⟩
  obtain ⟨_, _, hderiv⟩ := satisfiesPipeEnthalpyODEOn_iff.mp h
  have h1 := hderiv 0 ⟨le_rfl, zero_le_one⟩
  have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 1) 0 :=
    hasDerivWithinAt_const 0 (Icc 0 1) 0
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩
  have heq : pipeEnthalpyRhs 1 1 280 1 1 300 = 0 := by
    rw [← h1.derivWithin huniq, h0.derivWithin huniq]
  rw [pipeEnthalpyRhs_apply] at heq
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

end PipeEnthalpyODE

/-! ### Multivariate Fréchet Joule–Thomson Throttling -/

section JouleThomson

/-- Joule–Thomson throttling coefficient
$\mu_{\mathrm{JT}} = -(\partial H / \partial P)_T / (\partial H / \partial T)_P$
expressed in terms of the partial derivatives of enthalpy with respect to pressure and
temperature. -/
noncomputable def jouleThomsonCoeff (dHdP_T dHdT_P : ℝ) : ℝ :=
  -dHdP_T / dHdT_P

/-- Unfolding formula for `PaperLib.PipeFlow.jouleThomsonCoeff`. -/
lemma jouleThomsonCoeff_def (dHdP_T dHdT_P : ℝ) :
    jouleThomsonCoeff dHdP_T dHdT_P = -dHdP_T / dHdT_P :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.jouleThomsonCoeff`. -/
@[grind =]
lemma jouleThomsonCoeff_apply (dHdP_T dHdT_P : ℝ) :
    jouleThomsonCoeff dHdP_T dHdT_P = -dHdP_T / dHdT_P :=
  by rfl

/-- General Fréchet Joule–Thomson throttling law along any differentiable parameterized curve
$s \mapsto (T(s), P(s))$: if $H : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has Fréchet
derivative $L_H$ at $(T(s_0), P(s_0))$ with nonzero temperature partial derivative
$L_H(1, 0) \neq 0$, and $s \mapsto H(T(s), P(s))$ has vanishing derivative at $s_0$, then
$T'(s_0) = \mu_{\mathrm{JT}}(L_H(0, 1), L_H(1, 0)) \, P'(s_0)$. -/
theorem hasDerivAt_temp_eq_jouleThomson_mul_pressure
    {H : ℝ × ℝ → ℝ} {LH : ℝ × ℝ →L[ℝ] ℝ} {T P : ℝ → ℝ} {s₀ T' P' : ℝ}
    (hH : HasFDerivAt H LH (T s₀, P s₀))
    (hdT : LH (1, 0) ≠ 0)
    (hT : HasDerivAt T T' s₀)
    (hP : HasDerivAt P P' s₀)
    (hiso : HasDerivAt (fun s ↦ H (T s, P s)) 0 s₀) :
    T' = jouleThomsonCoeff (LH (0, 1)) (LH (1, 0)) * P' := by
  have hcomp : HasDerivAt (fun s ↦ H (T s, P s)) (LH (T', P')) s₀ :=
    hH.comp_hasDerivAt s₀ (hT.prodMk hP)
  have hzero : LH (T', P') = 0 := hcomp.unique hiso
  have hdecomp : (T', P') = T' • ((1 : ℝ), (0 : ℝ)) + P' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
  rw [jouleThomsonCoeff_apply]
  field_simp [hdT]
  linarith

/-- Pressure-parameterized Joule–Thomson law: if $T : \mathbb{R} \to \mathbb{R}$ is
differentiable at $p$ and describes an isoenthalpic curve $H(T(q), q) = H_0$ for all $q$, where
$H$ has Fréchet derivative $L_H$ at $(T(p), p)$ with $L_H(1, 0) \neq 0$, then
$T$ has derivative $\mu_{\mathrm{JT}}(L_H(0, 1), L_H(1, 0))$ at $p$. -/
theorem hasDerivAt_eq_jouleThomsonCoeff_of_isoenthalpic
    {H : ℝ × ℝ → ℝ} {LH : ℝ × ℝ →L[ℝ] ℝ} {T : ℝ → ℝ} {p H₀ : ℝ}
    (hH : HasFDerivAt H LH (T p, p))
    (hdT : LH (1, 0) ≠ 0)
    (hTdiff : DifferentiableAt ℝ T p)
    (hiso : ∀ q, H (T q, q) = H₀) :
    HasDerivAt T (jouleThomsonCoeff (LH (0, 1)) (LH (1, 0))) p := by
  have hconst : HasDerivAt (fun q ↦ H (T q, q)) 0 p := by
    have hfun : (fun q ↦ H (T q, q)) = fun _ ↦ H₀ := funext hiso
    rw [hfun]
    exact hasDerivAt_const p H₀
  have hTderiv : HasDerivAt T (deriv T p) p := hTdiff.hasDerivAt
  have heq := hasDerivAt_temp_eq_jouleThomson_mul_pressure hH hdT hTderiv (hasDerivAt_id p) hconst
  rw [mul_one] at heq
  rwa [← heq]

/-- Linearized non-ideal gas enthalpy $H(T, P) = c_p T - a P$ with constant isobaric heat
capacity $c_p$ and pressure-enthalpy sensitivity $a$. -/
def nonIdealEnthalpy (cp a : ℝ) (tp : ℝ × ℝ) : ℝ :=
  cp * tp.1 - a * tp.2

/-- Unfolding formula for `PaperLib.PipeFlow.nonIdealEnthalpy`. -/
lemma nonIdealEnthalpy_def (cp a : ℝ) (tp : ℝ × ℝ) :
    nonIdealEnthalpy cp a tp = cp * tp.1 - a * tp.2 :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.nonIdealEnthalpy`. -/
@[grind =]
lemma nonIdealEnthalpy_apply (cp a : ℝ) (tp : ℝ × ℝ) :
    nonIdealEnthalpy cp a tp = cp * tp.1 - a * tp.2 :=
  by rfl

/-- Exact Fréchet derivative of `PaperLib.PipeFlow.nonIdealEnthalpy` at any
$(T, P) \in \mathbb{R}^2$. -/
theorem hasFDerivAt_nonIdealEnthalpy (cp a : ℝ) (tp : ℝ × ℝ) :
    HasFDerivAt (nonIdealEnthalpy cp a)
      (cp • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ) tp := by
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    cp • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfun : nonIdealEnthalpy cp a = L := by
    ext x
    simp [L, nonIdealEnthalpy_apply]
  rw [hfun]
  exact L.hasFDerivAt

/-- Isoenthalpic throttling slope for the linearized non-ideal enthalpy $H(T, P) = c_p T - a P$:
for $c_p \neq 0$, any differentiable isoenthalpic temperature curve $P \mapsto T(P)$ has exact
Joule–Thomson derivative $a / c_p$. -/
theorem hasDerivAt_isoenthalpic_nonIdealEnthalpy
    {cp a p H₀ : ℝ} {T : ℝ → ℝ}
    (hcp : cp ≠ 0)
    (hTdiff : DifferentiableAt ℝ T p)
    (hiso : ∀ q, nonIdealEnthalpy cp a (T q, q) = H₀) :
    HasDerivAt T (a / cp) p := by
  have hH := hasFDerivAt_nonIdealEnthalpy cp a (T p, p)
  have hdT :
      (cp • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) ≠ 0 := by
    simpa using hcp
  have hjt := hasDerivAt_eq_jouleThomsonCoeff_of_isoenthalpic hH hdT hTdiff hiso
  simpa [jouleThomsonCoeff_apply] using hjt

end JouleThomson

/-! ### Dense-Phase Envelope Boundary Predicate -/

section PhaseBoundary

/-- Pressure margin $P - P_{\mathrm{sat}}(T, \zeta)$ above a composition-dependent phase
saturation boundary $P_{\mathrm{sat}}(T, \zeta)$. -/
def phaseBoundaryMargin {ι : Type*} (Psat : ℝ → (ι → ℝ) → ℝ) (P T : ℝ) (ζ : ι → ℝ) : ℝ :=
  P - Psat T ζ

/-- Unfolding formula for `PaperLib.PipeFlow.phaseBoundaryMargin`. -/
lemma phaseBoundaryMargin_def {ι : Type*} (Psat : ℝ → (ι → ℝ) → ℝ) (P T : ℝ) (ζ : ι → ℝ) :
    phaseBoundaryMargin Psat P T ζ = P - Psat T ζ :=
  by rfl

/-- Evaluation formula for `PaperLib.PipeFlow.phaseBoundaryMargin`. -/
@[grind =]
lemma phaseBoundaryMargin_apply {ι : Type*} (Psat : ℝ → (ι → ℝ) → ℝ) (P T : ℝ) (ζ : ι → ℝ) :
    phaseBoundaryMargin Psat P T ζ = P - Psat T ζ :=
  by rfl

/-- Dense-phase envelope predicate asserting that operating pressure $P$ lies strictly above the
saturation pressure $P_{\mathrm{sat}}(T, \zeta)$ at temperature $T$ and composition $\zeta$. -/
def IsAbovePhaseBoundary {ι : Type*} (Psat : ℝ → (ι → ℝ) → ℝ) (P T : ℝ) (ζ : ι → ℝ) : Prop :=
  Psat T ζ < P

/-- Unfolding formula for `PaperLib.PipeFlow.IsAbovePhaseBoundary`. -/
lemma isAbovePhaseBoundary_def {ι : Type*} (Psat : ℝ → (ι → ℝ) → ℝ) (P T : ℝ) (ζ : ι → ℝ) :
    IsAbovePhaseBoundary Psat P T ζ = (Psat T ζ < P) :=
  by rfl

/-- Characterization of `PaperLib.PipeFlow.IsAbovePhaseBoundary`. -/
@[grind =]
lemma isAbovePhaseBoundary_iff {ι : Type*} {Psat : ℝ → (ι → ℝ) → ℝ} {P T : ℝ} {ζ : ι → ℝ} :
    IsAbovePhaseBoundary Psat P T ζ ↔ Psat T ζ < P :=
  Iff.rfl

/-- A state lies strictly above the phase boundary if and only if its phase-boundary pressure
margin is strictly positive. -/
theorem isAbovePhaseBoundary_iff_phaseBoundaryMargin_pos {ι : Type*}
    {Psat : ℝ → (ι → ℝ) → ℝ} {P T : ℝ} {ζ : ι → ℝ} :
    IsAbovePhaseBoundary Psat P T ζ ↔ 0 < phaseBoundaryMargin Psat P T ζ := by
  rw [isAbovePhaseBoundary_iff, phaseBoundaryMargin_apply, sub_pos]

/-- Raising pressure preserves the dense-phase condition
`PaperLib.PipeFlow.IsAbovePhaseBoundary`. -/
theorem IsAbovePhaseBoundary.mono_pressure {ι : Type*}
    {Psat : ℝ → (ι → ℝ) → ℝ} {P₁ P₂ T : ℝ} {ζ : ι → ℝ}
    (h : IsAbovePhaseBoundary Psat P₁ T ζ) (hP : P₁ ≤ P₂) :
    IsAbovePhaseBoundary Psat P₂ T ζ :=
  lt_of_lt_of_le h hP

/-- Lowering the saturation-pressure boundary preserves
`PaperLib.PipeFlow.IsAbovePhaseBoundary`. -/
theorem IsAbovePhaseBoundary.anti_psat {ι : Type*}
    {Psat₁ Psat₂ : ℝ → (ι → ℝ) → ℝ} {P T : ℝ} {ζ : ι → ℝ}
    (h : IsAbovePhaseBoundary Psat₂ P T ζ) (hPsat : Psat₁ T ζ ≤ Psat₂ T ζ) :
    IsAbovePhaseBoundary Psat₁ P T ζ :=
  lt_of_le_of_lt hPsat h

/-- Cooling preservation: if the saturation pressure $t \mapsto P_{\mathrm{sat}}(t, \zeta)$ is
monotone nondecreasing in temperature, then cooling from $T$ to $T' \le T$ at fixed pressure $P$
preserves `PaperLib.PipeFlow.IsAbovePhaseBoundary`. -/
theorem IsAbovePhaseBoundary.of_cooling_le {ι : Type*}
    {Psat : ℝ → (ι → ℝ) → ℝ} {P T T' : ℝ} {ζ : ι → ℝ}
    (hmono : Monotone fun t ↦ Psat t ζ) (hT : T' ≤ T)
    (h : IsAbovePhaseBoundary Psat P T ζ) :
    IsAbovePhaseBoundary Psat P T' ζ :=
  lt_of_le_of_lt (hmono hT) h

/-- Nontrivial positive witness for `PaperLib.PipeFlow.IsAbovePhaseBoundary` on a two-species
carrier `Fin 2` with a valid molar-fraction distribution. -/
theorem exists_isAbovePhaseBoundary :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (Psat : ℝ → (ι → ℝ) → ℝ)
      (P T : ℝ) (ζ : ι → ℝ),
      ProbabilityTheory.IsProbDist ζ ∧ IsAbovePhaseBoundary Psat P T ζ :=
  ⟨Fin 2, inferInstance, inferInstance, fun t _ ↦ t, 100, 50, Pi.single 0 1,
    ProbabilityTheory.isProbDist_pi_single 0, by rw [isAbovePhaseBoundary_iff]; norm_num⟩

/-- Nontrivial negative witness for `PaperLib.PipeFlow.IsAbovePhaseBoundary` on a two-species
carrier `Fin 2` with a valid molar-fraction distribution. -/
theorem exists_not_isAbovePhaseBoundary :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (Psat : ℝ → (ι → ℝ) → ℝ)
      (P T : ℝ) (ζ : ι → ℝ),
      ProbabilityTheory.IsProbDist ζ ∧ ¬ IsAbovePhaseBoundary Psat P T ζ :=
  ⟨Fin 2, inferInstance, inferInstance, fun t _ ↦ t, 50, 100, Pi.single 0 1,
    ProbabilityTheory.isProbDist_pi_single 0, by rw [isAbovePhaseBoundary_iff]; norm_num⟩

end PhaseBoundary

end PaperLib.PipeFlow
