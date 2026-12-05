module

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticDifferentialEquation.DossSussmann.Flow
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# Doss–Sussmann Canonical Examples and Diffusion/Geometric Bridges

Formalizes the Itô-form Doss–Sussmann reduced equation
(`PaperLib.ProbabilityTheory.SolvesItoDossSussmannReduced`), the equivalence between
constant unit-dispersion Doss–Sussmann flows and pathwise additive-noise equations
(`PaperLib.Probability.Diffusion.AdditiveNoise`), the linear-volatility Stratonovich drift
reduction (`PaperLib.Probability.Diffusion.Generator`), and the sample-path bridge to geometric
Brownian motion (`TauCeti.Probability.geometricBrownianMotion`) when the driving path starts at
zero.

## Main definitions

* `PaperLib.ProbabilityTheory.SolvesItoDossSussmannReduced`: Itô-form Doss–Sussmann reduced
  integral equation formed via `itoToStratonovichDrift`.

## Main results

* `PaperLib.ProbabilityTheory.solvesItoDossSussmannReduced_iff`: definitional characterization of
  `SolvesItoDossSussmannReduced`.
* `PaperLib.ProbabilityTheory.solvesDossSussmannReduced_constDispersionFlow_one_iff`: equivalence
  between constant unit-dispersion reduced solutions and pathwise additive-noise SDE solutions
  for continuous driving paths.
* `PaperLib.ProbabilityTheory.itoToStratonovichDrift_linear`,
  `PaperLib.ProbabilityTheory.dossSussmannReducedField_linDispersionFlow`,
  `PaperLib.ProbabilityTheory.solvesItoDossSussmannReduced_linDispersionFlow_iff`: linear
  Stratonovich drift identity, autonomous linear reduced field, and closed-form exponential
  solution.
* `PaperLib.ProbabilityTheory.dossSussmannReconstruct_linDispersionFlow_eq_geometricBrownianMotion`:
  sample-path reconstruction identity with `TauCeti.Probability.geometricBrownianMotion` when
  `W 0 ω₀ = 0`.

## References

* Hector J. Sussmann, *On the Gap Between Deterministic and Stochastic Ordinary Differential
  Equations*, Ann. Probab. **6** (1978), no. 1, 19–41, `doi:10.1214/aop/1176995608`.
* Ioannis Karatzas and Steven E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed.,
  Springer, 1998, `doi:10.1007/978-1-4612-0949-2`.
* Philip E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Springer, 2005,
  `doi:10.1007/978-3-662-10061-5`.
-/

public section

open MeasureTheory Filter Set Real Function ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff

namespace PaperLib.ProbabilityTheory

section ExamplesAndBridges

/-- Itô-form Doss–Sussmann reduced equation formed with `itoToStratonovichDrift` `b` `σ`. -/
@[expose] def SolvesItoDossSussmannReduced (σ : ℝ → ℝ) (Φ J : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x₀ : ℝ)
    (w Y : ℝ≥0 → ℝ) : Prop :=
  SolvesDossSussmannReduced Φ J (itoToStratonovichDrift b σ) x₀ w Y

/-- Characterization of `SolvesItoDossSussmannReduced` via `itoToStratonovichDrift`. -/
@[simp, grind =] lemma solvesItoDossSussmannReduced_iff {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} {x₀ : ℝ} {w Y : ℝ≥0 → ℝ} :
    SolvesItoDossSussmannReduced σ Φ J b x₀ w Y ↔
      SolvesDossSussmannReduced Φ J (itoToStratonovichDrift b σ) x₀ w Y := Iff.rfl

/-- Bridge between `SolvesDossSussmannReduced` at $\sigma_0 = 1$ and `SolvesPathwiseAdditiveSDE`. -/
theorem solvesDossSussmannReduced_constDispersionFlow_one_iff {b : ℝ → ℝ} {x₀ : ℝ}
    {w Y : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesDossSussmannReduced (constDispersionFlow 1) constDispersionVar b x₀ w Y ↔
      SolvesPathwiseAdditiveSDE b x₀ w (dossSussmannReconstruct (constDispersionFlow 1) w Y) := by
  rw [solvesDossSussmannReduced_iff, solvesPathwiseAdditiveSDE_iff]
  have hc : ∀ t : ℝ≥0,
      (∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField (constDispersionFlow 1)
        constDispersionVar b w s.toNNReal (Y s.toNNReal)) =
      ∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal + (w s.toNNReal - w 0)) := fun t ↦
    intervalIntegral.integral_congr fun s _ ↦ by simp [dossSussmannReducedField_apply]
  refine ⟨fun ⟨hYc, hYe⟩ ↦ ⟨(isGlobalDispersionFlow_constDispersionFlow 1).continuous_comp₂
    (hw.sub continuous_const) hYc, fun t ↦ ?_⟩, fun ⟨hXc, hXe⟩ ↦ ⟨?_, fun t ↦ ?_⟩⟩
  · have hsub := hYe t
    rw [hc t] at hsub
    simp only [dossSussmannReconstruct_apply, constDispersionFlow_apply, one_mul]
    linarith
  · exact (show Y = fun t ↦ dossSussmannReconstruct (constDispersionFlow 1) w Y t - (w t - w 0) by
      ext t
      simp [dossSussmannReconstruct_apply]) ▸ hXc.sub (hw.sub continuous_const)
  · have hxt := hXe t
    rw [hc t]
    simp only [dossSussmannReconstruct_apply, constDispersionFlow_apply, one_mul] at hxt
    linarith

/-- Linear Stratonovich drift identity for $b(x) = \mu x$ and $\sigma(x) = \sigma_0 x$. -/
theorem itoToStratonovichDrift_linear (μ σ₀ x : ℝ) :
    itoToStratonovichDrift (fun u ↦ μ * u) (fun u ↦ σ₀ * u) x =
      (μ - (1 / 2 : ℝ) * σ₀ ^ 2) * x := by
  rw [itoToStratonovichDrift_apply, show deriv (fun u : ℝ ↦ σ₀ * u) x = σ₀ by simp]
  ring

/-- Autonomous linear reduced field $(\mu - \sigma_0^2 / 2) y$ under `linDispersionFlow`. -/
theorem dossSussmannReducedField_linDispersionFlow (μ σ₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0)
    (y : ℝ) :
    dossSussmannReducedField (linDispersionFlow σ₀) (linDispersionVar σ₀)
      (itoToStratonovichDrift (fun u ↦ μ * u) (fun u ↦ σ₀ * u)) w t y =
      (μ - σ₀ ^ 2 / 2) * y := by
  rw [dossSussmannReducedField_apply, itoToStratonovichDrift_linear, linDispersionFlow_apply,
    linDispersionVar_apply]
  field_simp [(Real.exp_pos (σ₀ * (w t - w 0))).ne']

/-- Closed-form characterization of the linear Itô-form reduced equation. -/
theorem solvesItoDossSussmannReduced_linDispersionFlow_iff {μ σ₀ x₀ : ℝ} {w Y : ℝ≥0 → ℝ} :
    SolvesItoDossSussmannReduced (fun u ↦ σ₀ * u) (linDispersionFlow σ₀) (linDispersionVar σ₀)
      (fun u ↦ μ * u) x₀ w Y ↔
      ∀ t : ℝ≥0, Y t = x₀ * Real.exp ((μ - σ₀ ^ 2 / 2) * (t : ℝ)) := by
  let α : ℝ := μ - σ₀ ^ 2 / 2
  let Y₀ : ℝ≥0 → ℝ := fun t ↦ x₀ * Real.exp (α * (t : ℝ))
  have hY₀ : SolvesPathwiseAdditiveSDE (fun y ↦ α * y) x₀ 0 Y₀ := by
    rw [solvesPathwiseAdditiveSDE_iff]
    refine ⟨by fun_prop, fun t ↦ ?_⟩
    have hc : (∫ s in (0 : ℝ)..(t : ℝ), α * Y₀ s.toNNReal) =
        ∫ s in (0 : ℝ)..(t : ℝ), x₀ * (α * Real.exp (α * s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      change α * (x₀ * Real.exp (α * (s.toNNReal : ℝ))) = _
      rw [Real.coe_toNNReal s hs.1]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (((by simpa using ((hasDerivAt_id s).const_mul α).exp :
        HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s)).const_mul
          x₀).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s ↦ x₀ * (α * Real.exp (α * s))).intervalIntegrable
        0 (t : ℝ))
    simp only [Pi.zero_apply, sub_zero, add_zero, mul_zero, Real.exp_zero, mul_one] at hftc ⊢
    rw [hc]
    dsimp [Y₀]
    linarith
  have h_iff : SolvesItoDossSussmannReduced (fun u ↦ σ₀ * u) (linDispersionFlow σ₀)
      (linDispersionVar σ₀) (fun u ↦ μ * u) x₀ w Y ↔
      SolvesPathwiseAdditiveSDE (fun y ↦ α * y) x₀ 0 Y := by
    rw [solvesItoDossSussmannReduced_iff, solvesDossSussmannReduced_iff,
      solvesPathwiseAdditiveSDE_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
    rw [intervalIntegral.integral_congr fun s _ ↦
      dossSussmannReducedField_linDispersionFlow μ σ₀ w s.toNNReal (Y s.toNNReal)]
    simp [α]
  exact h_iff.trans ⟨fun hY t ↦ congrFun (hY.unique (abs_nonneg α)
    (fun y₁ y₂ ↦ by rw [← mul_sub, abs_mul]) hY₀) t, fun hY ↦ funext hY ▸ hY₀⟩

/-- Positive witness for `SolvesDossSussmannReduced`: $t \mapsto e^t$ ($\mu = 3/2$). -/
private theorem solvesDossSussmannReduced_exp_witness (w : ℝ≥0 → ℝ) :
    SolvesDossSussmannReduced (linDispersionFlow 1) (linDispersionVar 1)
      (itoToStratonovichDrift (fun u ↦ (3 / 2 : ℝ) * u) (fun u ↦ 1 * u)) 1 w
      (fun t : ℝ≥0 ↦ Real.exp (t : ℝ)) :=
  solvesItoDossSussmannReduced_iff.mp <| (solvesItoDossSussmannReduced_linDispersionFlow_iff
    (μ := 3 / 2) (σ₀ := 1) (x₀ := 1) (w := w)).mpr fun _ ↦ by ring_nf

/-- Negative witness for `SolvesDossSussmannReduced`: $Y \equiv 1$ fails the exponential ODE. -/
private theorem not_solvesDossSussmannReduced_const_witness (w : ℝ≥0 → ℝ) :
    ¬ SolvesDossSussmannReduced (linDispersionFlow 1) (linDispersionVar 1)
      (itoToStratonovichDrift (fun u ↦ (3 / 2 : ℝ) * u) (fun u ↦ 1 * u)) 1 w (fun _ ↦ 1) := by
  intro h
  have h1 := (solvesItoDossSussmannReduced_linDispersionFlow_iff
    (μ := 3 / 2) (σ₀ := 1) (x₀ := 1) (w := w) (Y := fun _ ↦ 1)).mp h 1
  simp only [NNReal.coe_one, one_mul] at h1
  linarith [show (1 : ℝ) < Real.exp ((3 / 2 - 1 ^ 2 / 2) * 1) by
    rw [Real.one_lt_exp_iff]
    norm_num]

/-- Bridge to `TauCeti.Probability.geometricBrownianMotion` when $W_0(\omega_0) = 0$. -/
theorem dossSussmannReconstruct_linDispersionFlow_eq_geometricBrownianMotion {Ω : Type*}
    (x₀ μ σ₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω₀ : Ω} (hW0 : W 0 ω₀ = 0) (t : ℝ≥0) :
    dossSussmannReconstruct (linDispersionFlow σ₀) (fun s ↦ W s ω₀)
      (fun s ↦ x₀ * Real.exp ((μ - σ₀ ^ 2 / 2) * (s : ℝ))) t =
      TauCeti.Probability.geometricBrownianMotion x₀ μ σ₀ W t ω₀ := by
  rw [dossSussmannReconstruct_apply, linDispersionFlow_apply,
    TauCeti.Probability.geometricBrownianMotion_def, hW0, sub_zero, mul_assoc, ← Real.exp_add]

end ExamplesAndBridges

end PaperLib.ProbabilityTheory

end
