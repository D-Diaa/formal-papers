module

public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Harmonic Energy-Error Expectation and HMC Acceptance Rate for Symplectic Maps

Exact expected harmonic-oscillator energy error and closed-form Hybrid Monte Carlo (HMC)
Metropolis acceptance probability for $2 \times 2$ symplectic maps and two-stage symmetric splitting
integrators (Blanes–Casas–Sanz-Serna 2014):

 *  `NumericalAnalysis.harmonicEnergyError`,
   `NumericalAnalysis.integral_harmonicEnergyError_eq_trace`,
   `NumericalAnalysis.integrable_prod_gaussianReal_moments`, the exact $I$-step identity
   `NumericalAnalysis.integral_harmonicEnergyError_twoStage_eq`
   ($\mathbb{E}[\Delta] = \sin^2(I \theta)\,\rho(h, b)$), the BCSS inequality
   $0 \le \mathbb{E}[\Delta] \le \rho(h, b)$
   (`NumericalAnalysis.integral_harmonicEnergyError_twoStage_le`), exact energy conservation at the
   period-$2$ resonance `(2 * √2, 1/4)`
   (`NumericalAnalysis.harmonicEnergyError_quarter_two_sqrt_two`),
   and multidimensional normal-mode superposition
   (`NumericalAnalysis.sum_integral_harmonicEnergyError_le`).
2. **Closed-form HMC Metropolis acceptance probability**:
   `NumericalAnalysis.hmcAcceptanceFactor`, strict anti-monotonicity
   `NumericalAnalysis.strictAntiOn_hmcAcceptanceFactor`, the exact Gaussian acceptance identity
   `NumericalAnalysis.integral_hmcAccept_symplectic_eq`
   ($\mathbb{E}[\min(1, e^{-\Delta})] = \frac{4}{\pi}\arctan(\sqrt{1 + s/2} - \sqrt{s/2})$ for
   $M \in \mathrm{SL}_2(\mathbb{R})$ with $s = \mathbb{E}[\Delta]$), and its two-stage
   specialization `NumericalAnalysis.integral_hmcAccept_twoStage_eq` with lower bound
   `NumericalAnalysis.hmcAcceptanceFactor_bcssRhoReal_le_integral_hmcAccept_twoStage`.

## Main declarations

- `NumericalAnalysis.harmonicEnergyError`, `NumericalAnalysis.harmonicEnergyError_def`,
  `NumericalAnalysis.harmonicEnergyError_one`, `NumericalAnalysis.harmonicEnergyError_expand`,
  `NumericalAnalysis.integral_harmonicEnergyError_eq_trace`,
  `NumericalAnalysis.integrable_prod_gaussianReal_moments`,
  `NumericalAnalysis.integral_harmonicEnergyError_twoStage_eq`,
  `NumericalAnalysis.integral_harmonicEnergyError_twoStage_le`,
  `NumericalAnalysis.harmonicEnergyError_quarter_two_sqrt_two`,
  `NumericalAnalysis.sum_integral_harmonicEnergyError_le`.
- `NumericalAnalysis.hmcAcceptanceFactor`, `NumericalAnalysis.hmcAcceptanceFactor_def`,
  `NumericalAnalysis.hmcAcceptanceFactor_zero`,
  `NumericalAnalysis.strictAntiOn_hmcAcceptanceFactor`,
  `NumericalAnalysis.integral_hmcAccept_symplectic_eq`,
  `NumericalAnalysis.integral_hmcAccept_twoStage_eq`,
  `NumericalAnalysis.hmcAcceptanceFactor_bcssRhoReal_le_integral_hmcAccept_twoStage`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix Topology ENNReal

namespace NumericalAnalysis

section EnergyErrorAndHMC

/-- Energy error $\Delta_M(q, p) = \frac{1}{2}(\|M(q, p)\|^2 - (q^2 + p^2))$ for a $2 \times 2$
real linear map $M$ on the standard harmonic oscillator. -/
noncomputable def harmonicEnergyError (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  (((M *ᵥ ![z.1, z.2]) 0) ^ 2 + ((M *ᵥ ![z.1, z.2]) 1) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) / 2

/-- Definitional unfolding of `NumericalAnalysis.harmonicEnergyError`. -/
lemma harmonicEnergyError_def (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    harmonicEnergyError M z =
      (((M *ᵥ ![z.1, z.2]) 0) ^ 2 + ((M *ᵥ ![z.1, z.2]) 1) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) / 2 :=
  rfl

/-- Exact energy conservation for the identity propagator `M = 1`. -/
@[simp, grind =]
theorem harmonicEnergyError_one (z : ℝ × ℝ) :
    harmonicEnergyError (1 : Matrix (Fin 2) (Fin 2) ℝ) z = 0 := by
  simp [harmonicEnergyError_def]

/-- Quadratic-form expansion of `harmonicEnergyError M z`. -/
lemma harmonicEnergyError_expand (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    harmonicEnergyError M z =
      ((M 0 0 ^ 2 + M 1 0 ^ 2 - 1) * z.1 ^ 2 +
        (M 0 1 ^ 2 + M 1 1 ^ 2 - 1) * z.2 ^ 2 +
        2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (z.1 * z.2)) / 2 := by
  simp only [harmonicEnergyError_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Expectation of `harmonicEnergyError M` under any finite-second-moment probability measure `μ`
with unit second moments and zero correlation equals `(trace (Mᵀ * M) - 2) / 2`. -/
theorem integral_harmonicEnergyError_eq_trace {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ z : ℝ × ℝ, harmonicEnergyError M z ∂μ = ((Mᵀ * M).trace - 2) / 2 := by
  have heq : (fun z : ℝ × ℝ ↦ harmonicEnergyError M z) =
      fun z ↦ ((M 0 0 ^ 2 + M 1 0 ^ 2 - 1) / 2) * z.1 ^ 2 +
        ((M 0 1 ^ 2 + M 1 1 ^ 2 - 1) / 2) * z.2 ^ 2 +
        (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (z.1 * z.2) := by
    funext z; rw [harmonicEnergyError_expand]; ring
  have h12 : Integrable (fun z : ℝ × ℝ ↦
      ((M 0 0 ^ 2 + M 1 0 ^ 2 - 1) / 2) * z.1 ^ 2 +
        ((M 0 1 ^ 2 + M 1 1 ^ 2 - 1) / 2) * z.2 ^ 2) μ :=
    (hx2.const_mul _).add (hy2.const_mul _)
  rw [heq]
  change ∫ z : ℝ × ℝ,
      (((M 0 0 ^ 2 + M 1 0 ^ 2 - 1) / 2) * z.1 ^ 2 +
        ((M 0 1 ^ 2 + M 1 1 ^ 2 - 1) / 2) * z.2 ^ 2) +
      (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (z.1 * z.2) ∂μ = ((Mᵀ * M).trace - 2) / 2
  rw [integral_add h12 (hxy.const_mul _),
    integral_add (hx2.const_mul _) (hy2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hx2_eq, hy2_eq, hxy_eq]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
  ring

/-- Standard bivariate normal `μ₀ = (gaussianReal 0 1).prod (gaussianReal 0 1)` satisfies the
moment hypotheses of `integral_harmonicEnergyError_eq_trace`. -/
lemma integrable_prod_gaussianReal_moments :
    let μ₀ := (gaussianReal 0 1).prod (gaussianReal 0 1)
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ₀ ∧
      Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ₀ ∧
      Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ₀ ∧
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ₀ = 1) ∧
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ₀ = 1) ∧
      (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ₀ = 0) := by
  intro μ₀
  have hm1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := hm1.integrable_sq
  have hint_id : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := hm1.integrable one_le_two
  have hsq_val : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral hm1.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  have hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ₀ :=
    (measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).integrable_comp_of_integrable hint_sq
  have hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ₀ :=
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).integrable_comp_of_integrable hint_sq
  have hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ₀ := hint_id.mul_prod hint_id
  refine ⟨hx2, hy2, hxy, ?_, ?_, ?_⟩
  · rw [integral_prod _ hx2]
    simp [integral_const, probReal_univ, hsq_val]
  · rw [integral_prod _ hy2]
    simp [integral_const, probReal_univ, hsq_val]
  · rw [show (fun z : ℝ × ℝ ↦ z.1 * z.2) = fun z : ℝ × ℝ ↦ (id z.1) * (id z.2) from rfl,
      integral_prod_mul]
    simp [integral_id_gaussianReal]

/-- **Exact BCSS Energy-Error Identity on the Standard Harmonic Oscillator**:
for `h ≠ 0`, `0 < twoStageStabilityDenom h b`, and any `I : ℕ`,
`E[Δ] = sin^2(I * θ) * bcssRhoReal h b`, where `θ = arccos (twoStageOscA h b)`. -/
theorem integral_harmonicEnergyError_twoStage_eq {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {h b : ℝ} (hh : h ≠ 0) (hden : 0 < twoStageStabilityDenom h b) (I : ℕ) :
    ∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z ∂μ =
      Real.sin ((I : ℝ) * Real.arccos (twoStageOscA h b)) ^ 2 * bcssRhoReal h b := by
  have hA_sq : twoStageOscA h b ^ 2 < 1 := by
    have h1 := (one_sub_twoStageOscA_sq h b).1
    have h2 := (one_sub_twoStageOscA_sq h b).2
    have hpos : 0 < (h ^ 2 / 4) * twoStageStabilityDenom h b :=
      mul_pos (div_pos (sq_pos_of_ne_zero hh) (by norm_num)) hden
    linarith
  have hA : |twoStageOscA h b| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hA1 : -1 < twoStageOscA h b ∧ twoStageOscA h b < 1 := abs_lt.mp hA
  set θ := Real.arccos (twoStageOscA h b)
  have hcos : Real.cos θ = twoStageOscA h b := Real.cos_arccos hA1.1.le hA1.2.le
  have hsin_sq : Real.sin θ ^ 2 = twoStageOscB h b * twoStageOscC h b := by
    have h1 := (one_sub_twoStageOscA_sq h b).1
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2) (Real.arccos_lt_pi.mpr hA1.1)
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  set α := twoStageOscB h b / Real.sin θ
  set β := twoStageOscC h b / Real.sin θ
  have hαβ : α * β = 1 := by
    dsimp [α, β]; rw [div_mul_div_comm, ← sq, ← hsin_sq, div_self (pow_ne_zero 2 hsin_ne)]
  rw [integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq,
    twoStageOscillatorMatrix_pow_of_abs_lt_one hA I]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  have htr : ((Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ) +
      (-β * Real.sin ((I : ℝ) * θ)) * (-β * Real.sin ((I : ℝ) * θ))) +
      (α * Real.sin ((I : ℝ) * θ) * (α * Real.sin ((I : ℝ) * θ)) +
      Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ)) - 2) / 2 =
      Real.sin ((I : ℝ) * θ) ^ 2 * ((α - β) ^ 2 / 2) := by
    have htrig : Real.cos ((I : ℝ) * θ) ^ 2 = 1 - Real.sin ((I : ℝ) * θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((I : ℝ) * θ)]
    have halphabeta : α ^ 2 + β ^ 2 - 2 = (α - β) ^ 2 := by
      calc α ^ 2 + β ^ 2 - 2 = α ^ 2 + β ^ 2 - 2 * 1 := by ring
        _ = α ^ 2 + β ^ 2 - 2 * (α * β) := by rw [hαβ]
        _ = (α - β) ^ 2 := by ring
    calc ((Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ) +
        (-β * Real.sin ((I : ℝ) * θ)) * (-β * Real.sin ((I : ℝ) * θ))) +
        (α * Real.sin ((I : ℝ) * θ) * (α * Real.sin ((I : ℝ) * θ)) +
        Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ)) - 2) / 2
        = (2 * Real.cos ((I : ℝ) * θ) ^ 2 +
            Real.sin ((I : ℝ) * θ) ^ 2 * (α ^ 2 + β ^ 2) - 2) / 2 := by
          ring
      _ = (2 * (1 - Real.sin ((I : ℝ) * θ) ^ 2) +
            Real.sin ((I : ℝ) * θ) ^ 2 * (α ^ 2 + β ^ 2) - 2) / 2 := by
          rw [htrig]
      _ = Real.sin ((I : ℝ) * θ) ^ 2 * ((α ^ 2 + β ^ 2 - 2) / 2) := by ring
      _ = Real.sin ((I : ℝ) * θ) ^ 2 * ((α - β) ^ 2 / 2) := by rw [halphabeta]
  rw [htr, ← div_two_mul_eq_bcssRhoReal hh hden]
  congr 1
  dsimp [α, β]
  rw [← sub_div, div_pow, hsin_sq]
  ring

/-- **BCSS Energy-Error Inequality**: $0 \le \mathbb{E}[\Delta] \le \rho(h, b)$ for all
$I \in \mathbb{N}$ whenever $h \ne 0$ and $0 < D(h, b)$. -/
theorem integral_harmonicEnergyError_twoStage_le {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {h b : ℝ} (hh : h ≠ 0) (hden : 0 < twoStageStabilityDenom h b) (I : ℕ) :
    0 ≤ ∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z ∂μ ∧
      ∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z ∂μ ≤
        bcssRhoReal h b := by
  rw [integral_harmonicEnergyError_twoStage_eq hx2 hy2 hxy hx2_eq hy2_eq hxy_eq hh hden I]
  have hrho : 0 ≤ bcssRhoReal h b := bcssRhoReal_nonneg h b
  have hsin_le : Real.sin ((I : ℝ) * Real.arccos (twoStageOscA h b)) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq ((I : ℝ) * Real.arccos (twoStageOscA h b))
    linarith [sq_nonneg (Real.cos ((I : ℝ) * Real.arccos (twoStageOscA h b)))]
  exact ⟨mul_nonneg (sq_nonneg _) hrho, mul_le_of_le_one_left hrho hsin_le⟩

/-- At the removable resonance `(2 * √2, 1 / 4)`, `harmonicEnergyError` vanishes identically for
every `I : ℕ` (since `M^I = (-1)^I * 1`). -/
theorem harmonicEnergyError_quarter_two_sqrt_two (I : ℕ) (z : ℝ × ℝ) :
    harmonicEnergyError (twoStageOscillatorMatrix (2 * Real.sqrt 2) (1 / 4) ^ I) z = 0 := by
  have hpow : twoStageOscillatorMatrix (2 * Real.sqrt 2) (1 / 4) ^ I =
      ((-1 : ℝ) ^ I) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [twoStageOscillatorMatrix_quarter_two_sqrt_two]
    induction I with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_one, smul_neg,
        pow_succ, mul_neg_one, neg_smul]
  rw [harmonicEnergyError_def, hpow, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsq : (((-1 : ℝ) ^ I) * z.1) ^ 2 + (((-1 : ℝ) ^ I) * z.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    have hs : ((-1 : ℝ) ^ I) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (((-1 : ℝ) ^ I) * z.1) ^ 2 + (((-1 : ℝ) ^ I) * z.2) ^ 2
        = (((-1 : ℝ) ^ I) ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by ring
      _ = z.1 ^ 2 + z.2 ^ 2 := by rw [hs, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Multidimensional normal-mode energy-error superposition bound: if each mode `j` has angular
frequency `ω j` with `ω j * Δt ≠ 0` and positive stability denominator, the summed expected
nondimensional energy errors are bounded by `∑ j, bcssRhoReal (ω j * Δt) b`. -/
theorem sum_integral_harmonicEnergyError_le {ι : Type*} [Fintype ι] {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {ω : ι → ℝ} {Δt b : ℝ} (hω : ∀ j, ω j * Δt ≠ 0)
    (hden : ∀ j, 0 < twoStageStabilityDenom (ω j * Δt) b) (I : ℕ) :
    0 ≤ ∑ j : ι,
        ∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix (ω j * Δt) b ^ I) z ∂μ ∧
      ∑ j : ι,
        ∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix (ω j * Δt) b ^ I) z ∂μ ≤
        ∑ j : ι, bcssRhoReal (ω j * Δt) b := by
  have hmode := fun j ↦ integral_harmonicEnergyError_twoStage_le hx2 hy2 hxy hx2_eq hy2_eq hxy_eq
    (hω j) (hden j) I
  exact ⟨Finset.sum_nonneg fun j _ ↦ (hmode j).1, Finset.sum_le_sum fun j _ ↦ (hmode j).2⟩

/-- Closed-form HMC Gaussian acceptance rate factor as a function of `s = E[Δ] ≥ 0`:
$A_{\mathrm{HMC}}(s) = \frac{4}{\pi} \arctan(\sqrt{1 + s/2} - \sqrt{s/2})$. -/
noncomputable def hmcAcceptanceFactor (s : ℝ) : ℝ :=
  (4 / Real.pi) * Real.arctan (Real.sqrt (1 + s / 2) - Real.sqrt (s / 2))

/-- Definitional unfolding of `NumericalAnalysis.hmcAcceptanceFactor`. -/
lemma hmcAcceptanceFactor_def (s : ℝ) :
    hmcAcceptanceFactor s =
      (4 / Real.pi) * Real.arctan (Real.sqrt (1 + s / 2) - Real.sqrt (s / 2)) := rfl

/-- Zero energy error yields HMC acceptance probability `1`. -/
@[simp, grind =]
theorem hmcAcceptanceFactor_zero : hmcAcceptanceFactor 0 = 1 := by
  rw [hmcAcceptanceFactor_def]; simp [Real.arctan_one, Real.pi_ne_zero]

/-- Strict anti-monotonicity of `hmcAcceptanceFactor` on `[0, ∞)`: smaller expected energy error `s`
gives strictly higher HMC Metropolis acceptance probability. -/
theorem strictAntiOn_hmcAcceptanceFactor :
    StrictAntiOn hmcAcceptanceFactor (Set.Ici (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [hmcAcceptanceFactor_def, hmcAcceptanceFactor_def]
  have hs₁0 : 0 ≤ s₁ := hs₁
  have hs₂0 : 0 ≤ s₂ := hs₂
  refine mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) (div_pos (by norm_num) Real.pi_pos)
  have hconj : ∀ s : ℝ, 0 ≤ s →
      Real.sqrt (1 + s / 2) - Real.sqrt (s / 2) =
        1 / (Real.sqrt (1 + s / 2) + Real.sqrt (s / 2)) := fun s hs ↦ by
    have hpos : 0 < Real.sqrt (1 + s / 2) + Real.sqrt (s / 2) :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
    rw [eq_div_iff hpos.ne']
    have hsq1 : Real.sqrt (1 + s / 2) ^ 2 = 1 + s / 2 := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (s / 2) ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  rw [hconj s₁ hs₁0, hconj s₂ hs₂0]
  refine one_div_lt_one_div_of_lt
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)) ?_
  have hlt1 : Real.sqrt (1 + s₁ / 2) < Real.sqrt (1 + s₂ / 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hlt2 : Real.sqrt (s₁ / 2) < Real.sqrt (s₂ / 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  linarith

private lemma two_by_two_symplectic_trace_ge_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) : 2 ≤ (Mᵀ * M).trace := by
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
  have hsq : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 ≥ 0 := by positivity
  nlinarith

private lemma orthogonal_symm_diag_two_by_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hAsymm : A.IsSymm) (hAdet : A.det = 1) (hAtr : 0 < A.trace) :
    ∃ (θ : ℝ) (μ : ℝ), 1 ≤ μ ∧
      (μ ^ 2 + μ⁻¹ ^ 2 = A.trace) ∧
      (∀ z : ℝ × ℝ,
        let w : ℝ × ℝ := (Real.cos θ * z.1 + Real.sin θ * z.2,
          -Real.sin θ * z.1 + Real.cos θ * z.2)
        ![z.1, z.2] ⬝ᵥ (A *ᵥ ![z.1, z.2]) = μ ^ 2 * w.1 ^ 2 + μ⁻¹ ^ 2 * w.2 ^ 2) := by
  have hsymm_eq : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hAsymm 1) 0
    simpa [Matrix.IsSymm] using this.symm
  have hdisc : 0 ≤ (A 0 0 - A 1 1) ^ 2 + (2 * A 0 1) ^ 2 := by positivity
  set d := Real.sqrt ((A 0 0 - A 1 1) ^ 2 + (2 * A 0 1) ^ 2)
  have hd_sq : d ^ 2 = (A 0 0 - A 1 1) ^ 2 + (2 * A 0 1) ^ 2 := Real.sq_sqrt hdisc
  set lam₁ := (A 0 0 + A 1 1 + d) / 2
  set lam₂ := (A 0 0 + A 1 1 - d) / 2
  have hsum : lam₁ + lam₂ = A.trace := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  have hprod : lam₁ * lam₂ = 1 := by
    rw [Matrix.det_fin_two, hsymm_eq] at hAdet
    dsimp [lam₁, lam₂]; nlinarith [hd_sq]
  have hlam₁_ge : 1 ≤ lam₁ := by
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hle : lam₂ ≤ lam₁ := by dsimp [lam₁, lam₂]; linarith
    have htr2 : 2 ≤ A.trace := by
      rw [← hsum]
      nlinarith [hprod, show 0 ≤ (lam₁ - lam₂) ^ 2 from sq_nonneg _,
        show 0 < lam₁ + lam₂ from by rw [hsum]; exact hAtr]
    linarith
  set μ := Real.sqrt lam₁
  have hμ_ge : 1 ≤ μ := Real.one_le_sqrt.mpr hlam₁_ge
  have hμ_sq : μ ^ 2 = lam₁ := Real.sq_sqrt (by linarith)
  have hμ_inv_sq : μ⁻¹ ^ 2 = lam₂ := by
    rw [inv_pow, hμ_sq]
    exact inv_eq_of_mul_eq_one_right hprod
  by_cases hd0 : d = 0
  · have hAeq : A 0 0 = A 1 1 ∧ A 0 1 = 0 := by
      have : (A 0 0 - A 1 1) ^ 2 + (2 * A 0 1) ^ 2 = 0 := by rw [← hd_sq, hd0]; norm_num
      constructor <;> nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (2 * A 0 1)]
    refine ⟨0, μ, hμ_ge, by rw [hμ_sq, hμ_inv_sq, hsum], fun z ↦ ?_⟩
    have hlameq : lam₁ = A 0 0 ∧ lam₂ = A 0 0 := by
      dsimp [lam₁, lam₂]; rw [hAeq.1, hd0]; constructor <;> ring
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero, neg_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hμ_sq, hμ_inv_sq, hlameq.1, hlameq.2, hAeq.1, hAeq.2, hsymm_eq]
    ring
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    let c : ℂ := ⟨(A 0 0 - A 1 1) / d, (2 * A 0 1) / d⟩
    have hc_norm : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      have : ((A 0 0 - A 1 1) / d) * ((A 0 0 - A 1 1) / d) +
          ((2 * A 0 1) / d) * ((2 * A 0 1) / d) = 1 := by
        field_simp [hd0]; linarith [hd_sq]
      rw [this, Real.sqrt_one]
    have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
    set θ := c.arg / 2
    have hcos2 : Real.cos (2 * θ) = (A 0 0 - A 1 1) / d := by
      have h2θ : 2 * θ = c.arg := by ring
      rw [h2θ, Complex.cos_arg hc_ne, hc_norm, div_one]
    have hsin2 : Real.sin (2 * θ) = (2 * A 0 1) / d := by
      have h2θ : 2 * θ = c.arg := by ring
      rw [h2θ, Complex.sin_arg c, hc_norm, div_one]
    refine ⟨θ, μ, hμ_ge, by rw [hμ_sq, hμ_inv_sq, hsum], fun z ↦ ?_⟩
    dsimp only
    rw [hμ_sq, hμ_inv_sq]
    have hcos_dbl : Real.cos θ ^ 2 - Real.sin θ ^ 2 = (A 0 0 - A 1 1) / d := by
      linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ, hcos2]
    have hsin_dbl : 2 * Real.sin θ * Real.cos θ = (2 * A 0 1) / d := by
      rw [← Real.sin_two_mul, hsin2]
    have hquad : lam₁ * (Real.cos θ * z.1 + Real.sin θ * z.2) ^ 2 +
        lam₂ * (-Real.sin θ * z.1 + Real.cos θ * z.2) ^ 2 =
        ((lam₁ + lam₂) / 2) * (z.1 ^ 2 + z.2 ^ 2) +
          ((lam₁ - lam₂) / 2) * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (z.1 ^ 2 - z.2 ^ 2) +
            2 * (2 * Real.sin θ * Real.cos θ) * (z.1 * z.2)) := by
      calc lam₁ * (Real.cos θ * z.1 + Real.sin θ * z.2) ^ 2 +
            lam₂ * (-Real.sin θ * z.1 + Real.cos θ * z.2) ^ 2
          = ((lam₁ + lam₂) / 2) * (z.1 ^ 2 + z.2 ^ 2) *
              (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            ((lam₁ - lam₂) / 2) * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (z.1 ^ 2 - z.2 ^ 2) +
              2 * (2 * Real.sin θ * Real.cos θ) * (z.1 * z.2)) := by ring
        _ = ((lam₁ + lam₂) / 2) * (z.1 ^ 2 + z.2 ^ 2) +
            ((lam₁ - lam₂) / 2) * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (z.1 ^ 2 - z.2 ^ 2) +
              2 * (2 * Real.sin θ * Real.cos θ) * (z.1 * z.2)) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hquad, hcos_dbl, hsin_dbl]
    have hsum_eq : (lam₁ + lam₂) / 2 = (A 0 0 + A 1 1) / 2 := by dsimp [lam₁, lam₂]; ring
    have hdiff_eq : (lam₁ - lam₂) / 2 = d / 2 := by dsimp [lam₁, lam₂]; ring
    rw [hsum_eq, hdiff_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hsymm_eq]
    field_simp [hd0]
    ring

private lemma rotation_neg_measurePreserving_gaussianReal (θ : ℝ) :
    MeasurePreserving
      (fun z : ℝ × ℝ ↦ (Real.cos θ * z.1 + Real.sin θ * z.2,
        -Real.sin θ * z.1 + Real.cos θ * z.2))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hrot : MeasurePreserving
      (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1)
      (by simp [integral_id_gaussianReal]) θ⟩
  have hfun : (fun z : ℝ × ℝ ↦
      (Real.cos θ * z.1 + Real.sin θ * z.2, -Real.sin θ * z.1 + Real.cos θ * z.2)) =
      (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    funext z
    ext <;> simp [ContinuousLinearMap.rotation_apply, add_comm]
  rw [hfun]
  exact hrot

private lemma integral_Ioi_mul_exp_neg_half_sq :
    ∫ r : ℝ in Ioi 0, r * Real.exp (-r ^ 2 / 2) = 1 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r := by
      have hp := (hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have h2 := (h1.exp).neg
    refine h2.congr_deriv ?_
    ring
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) (Ioi 0) volume := by
    have hglob : Integrable (fun r : ℝ ↦ r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq (by norm_num)
    refine (hglob.congr (ae_of_all _ fun r ↦ ?_)).integrableOn
    ring_nf
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) Filter.atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 by norm_num]
    refine Filter.Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      (Filter.tendsto_neg_atTop_atBot.comp hsq)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  norm_num

private lemma volume_sector_polar (μ : ℝ) (hμ : 0 < μ) :
    volume.real {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} =
      4 * Real.arctan (μ⁻¹) := by
  set S : Set ℝ := {θ | μ * |Real.cos θ| ≤ |Real.sin θ|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have harctan_pos : 0 < Real.arctan μ := Real.arctan_pos.mpr hμ
  have hq1 : S ∩ Ioo 0 (Real.pi / 2) = Ico (Real.arctan μ) (Real.pi / 2) := by
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ico, S]
    constructor
    · rintro ⟨hle, h0, h2⟩
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      rw [abs_of_pos hc, abs_of_pos hs] at hle
      have htan : μ ≤ Real.tan θ := by rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc]; exact hle
      have harc : Real.arctan μ ≤ θ := by
        by_contra hlt; push Not at hlt
        have h1 := Real.arctan_strictMono.monotone htan
        rw [Real.arctan_tan (by linarith) h2] at h1
        linarith
      exact ⟨harc, h2⟩
    · rintro ⟨ha, h2⟩
      have h0 : 0 < θ := lt_of_lt_of_le harctan_pos ha
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have htan : μ ≤ Real.tan θ := by
        by_contra hlt; push Not at hlt
        have h1 := Real.arctan_strictMono hlt
        rw [Real.arctan_tan (by linarith) h2] at h1
        linarith
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
      exact ⟨by rw [abs_of_pos hc, abs_of_pos hs]; exact htan, h0, h2⟩
  have hvol_q1 : volume.real (S ∩ Ioo 0 (Real.pi / 2)) = Real.arctan (μ⁻¹) := by
    rw [hq1, Real.volume_real_Ico,
      max_eq_left (by linarith [Real.arctan_lt_pi_div_two μ] : 0 ≤ Real.pi / 2 - Real.arctan μ),
      Real.arctan_inv_of_pos hμ]
  have hneg_map : S ∩ Ioo (-Real.pi / 2) 0 = Neg.neg '' (S ∩ Ioo 0 (Real.pi / 2)) := by
    ext θ; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_image, S]
    constructor
    · rintro ⟨hle, h1, h0⟩
      refine ⟨-θ, ⟨by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hle, by linarith,
        by linarith⟩, neg_neg θ⟩
    · rintro ⟨φ, ⟨hle, h0, h2⟩, rfl⟩
      exact ⟨by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hle, by linarith, by linarith⟩
  have hvol_q4 : volume.real (S ∩ Ioo (-Real.pi / 2) 0) = Real.arctan (μ⁻¹) := by
    rw [hneg_map, ← hvol_q1, measureReal_def, measureReal_def]
    congr 1
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      ((hS_meas.inter (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi / 2))).nullMeasurableSet)
    rw [show Neg.neg '' (S ∩ Ioo 0 (Real.pi / 2)) =
        Neg.neg ⁻¹' (S ∩ Ioo 0 (Real.pi / 2)) from by
      ext x; simp only [mem_image, mem_preimage, neg_eq_iff_eq_neg, exists_eq_right]]
    exact hmp
  have hpi_sub : S ∩ Ioo (Real.pi / 2) Real.pi =
      (fun φ ↦ Real.pi - φ) '' (S ∩ Ioo 0 (Real.pi / 2)) := by
    ext θ; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_image, S]
    constructor
    · rintro ⟨hle, h2, hpi⟩
      refine ⟨Real.pi - θ, ⟨?_, by linarith, by linarith⟩, by ring⟩
      simpa [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] using hle
    · rintro ⟨φ, ⟨hle, h0, h2⟩, rfl⟩
      exact ⟨by simpa [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] using hle,
        by linarith, by linarith⟩
  have hvol_q2 : volume.real (S ∩ Ioo (Real.pi / 2) Real.pi) = Real.arctan (μ⁻¹) := by
    rw [hpi_sub, ← hvol_q1, measureReal_def, measureReal_def]
    congr 1
    have hpre : (fun φ : ℝ ↦ Real.pi - φ) '' (S ∩ Ioo 0 (Real.pi / 2)) =
        (fun φ : ℝ ↦ Real.pi - φ) ⁻¹' (S ∩ Ioo 0 (Real.pi / 2)) := by
      ext x; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨Real.pi - x, hx, by ring⟩
    have hmp : MeasurePreserving (fun φ : ℝ ↦ Real.pi - φ) volume volume := by
      have hfn : (fun φ : ℝ ↦ Real.pi - φ) = (fun x ↦ Real.pi + x) ∘ Neg.neg := by
        funext x; dsimp; ring
      rw [hfn]
      exact (measurePreserving_add_left volume Real.pi).comp (Measure.measurePreserving_neg volume)
    rw [hpre]
    exact hmp.measure_preimage ((hS_meas.inter measurableSet_Ioo).nullMeasurableSet)
  have hneg_pi : S ∩ Ioo (-Real.pi) (-Real.pi / 2) =
      Neg.neg '' (S ∩ Ioo (Real.pi / 2) Real.pi) := by
    ext θ; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_image, S]
    constructor
    · rintro ⟨hle, h1, h2⟩
      refine ⟨-θ, ⟨by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hle, by linarith,
        by linarith⟩, neg_neg θ⟩
    · rintro ⟨φ, ⟨hle, h1, h2⟩, rfl⟩
      exact ⟨by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hle, by linarith, by linarith⟩
  have hvol_q3 : volume.real (S ∩ Ioo (-Real.pi) (-Real.pi / 2)) = Real.arctan (μ⁻¹) := by
    rw [hneg_pi, ← hvol_q2, measureReal_def, measureReal_def]
    congr 1
    rw [show Neg.neg '' (S ∩ Ioo (Real.pi / 2) Real.pi) =
        Neg.neg ⁻¹' (S ∩ Ioo (Real.pi / 2) Real.pi) from by
      ext x; simp only [mem_image, mem_preimage, neg_eq_iff_eq_neg, exists_eq_right]]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      ((hS_meas.inter measurableSet_Ioo).nullMeasurableSet)
  let Q1 := S ∩ Ioo (-Real.pi) (-Real.pi / 2)
  let Q2 := S ∩ Ioo (-Real.pi / 2) 0
  let Q3 := S ∩ Ioo 0 (Real.pi / 2)
  let Q4 := S ∩ Ioo (Real.pi / 2) Real.pi
  have hQ1m : MeasurableSet Q1 := hS_meas.inter measurableSet_Ioo
  have hQ2m : MeasurableSet Q2 := hS_meas.inter measurableSet_Ioo
  have hQ3m : MeasurableSet Q3 := hS_meas.inter measurableSet_Ioo
  have hQ4m : MeasurableSet Q4 := hS_meas.inter measurableSet_Ioo
  have hfin_lt : ∀ {A : Set ℝ}, A ⊆ Ioo (-Real.pi) Real.pi → volume A ≠ ⊤ := fun hA ↦
    ((measure_mono hA).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  have hQ1f : volume Q1 ≠ ⊤ :=
    hfin_lt (inter_subset_right.trans fun x hx ↦ ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
  have hQ2f : volume Q2 ≠ ⊤ := hfin_lt (inter_subset_right.trans fun x hx ↦
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
  have hQ3f : volume Q3 ≠ ⊤ := hfin_lt (inter_subset_right.trans fun x hx ↦
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
  have hQ4f : volume Q4 ≠ ⊤ :=
    hfin_lt (inter_subset_right.trans fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have hd12 : Disjoint Q1 Q2 :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [hx1.2.2, hx2.2.1, Real.pi_pos]
  have hd123 : Disjoint (Q1 ∪ Q2) Q3 := Set.disjoint_iff.mpr fun x ⟨hx12, hx3⟩ ↦ by
    rcases hx12 with hx1 | hx2
    · linarith [hx1.2.2, hx3.2.1, Real.pi_pos]
    · linarith [hx2.2.2, hx3.2.1, Real.pi_pos]
  have hd1234 : Disjoint (Q1 ∪ Q2 ∪ Q3) Q4 :=
    Set.disjoint_iff.mpr fun x ⟨hx123, hx4⟩ ↦ by
      rcases hx123 with (hx1 | hx2) | hx3
      · linarith [hx1.2.2, hx4.2.1, Real.pi_pos]
      · linarith [hx2.2.2, hx4.2.1, Real.pi_pos]
      · linarith [hx3.2.2, hx4.2.1, Real.pi_pos]
  have hae : ({θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} : Set ℝ) =ᵐ[volume]
      (Q1 ∪ Q2 ∪ Q3 ∪ Q4) := by
    have hdiff : ({θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} \
        (Q1 ∪ Q2 ∪ Q3 ∪ Q4)) ⊆ ({0, Real.pi / 2, -Real.pi / 2} : Set ℝ) := by
      intro θ ⟨⟨hIoo, hS⟩, hnot⟩
      by_contra hnot3
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot3
      apply hnot
      rcases lt_trichotomy θ (-Real.pi / 2) with h1 | h1 | h1
      · exact Or.inl (Or.inl (Or.inl ⟨hS, hIoo.1, h1⟩))
      · exact False.elim (hnot3.2.2 h1)
      · rcases lt_trichotomy θ 0 with h2 | h2 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨hS, h1, h2⟩))
        · exact False.elim (hnot3.1 h2)
        · rcases lt_trichotomy θ (Real.pi / 2) with h3 | h3 | h3
          · exact Or.inl (Or.inr ⟨hS, h2, h3⟩)
          · exact False.elim (hnot3.2.1 h3)
          · exact Or.inr ⟨hS, h3, hIoo.2⟩
    have hsub : (Q1 ∪ Q2 ∪ Q3 ∪ Q4) ⊆
        {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} := by
      intro θ hθ
      rcases hθ with ((⟨hS, hI⟩ | ⟨hS, hI⟩) | ⟨hS, hI⟩) | ⟨hS, hI⟩ <;>
        exact ⟨⟨by linarith [hI.1, Real.pi_pos], by linarith [hI.2, Real.pi_pos]⟩, hS⟩
    have hnull_diff : volume ({θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} \
        (Q1 ∪ Q2 ∪ Q3 ∪ Q4)) = 0 := by
      have h3 : volume ({0, Real.pi / 2, -Real.pi / 2} : Set ℝ) = 0 :=
        Set.Finite.measure_zero (by simp : ({0, Real.pi / 2, -Real.pi / 2} : Set ℝ).Finite) volume
      exact measure_mono_null hdiff h3
    refine Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr ?_)
    have hsymm : {θ | ¬(θ ∈ {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} ↔
        θ ∈ Q1 ∪ Q2 ∪ Q3 ∪ Q4)} ⊆
        {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} \
          (Q1 ∪ Q2 ∪ Q3 ∪ Q4) := by
      intro θ hθ
      change ¬(θ ∈ {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} ↔
        θ ∈ Q1 ∪ Q2 ∪ Q3 ∪ Q4) at hθ
      by_cases hmem : θ ∈ Q1 ∪ Q2 ∪ Q3 ∪ Q4
      · exact False.elim (hθ ⟨fun _ ↦ hmem, fun _ ↦ hsub hmem⟩)
      · exact ⟨by_contra fun hnot ↦ hθ ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hmem⟩, hmem⟩
    exact measure_mono_null hsymm hnull_diff
  have hQ12f : volume (Q1 ∪ Q2) ≠ ⊤ := by
    rw [measure_union hd12 hQ2m]; exact ENNReal.add_ne_top.mpr ⟨hQ1f, hQ2f⟩
  have hQ123f : volume (Q1 ∪ Q2 ∪ Q3) ≠ ⊤ := by
    rw [measure_union hd123 hQ3m]; exact ENNReal.add_ne_top.mpr ⟨hQ12f, hQ3f⟩
  rw [measureReal_congr hae, measureReal_union hd1234 hQ4m hQ123f hQ4f,
    measureReal_union hd123 hQ3m hQ12f hQ3f, measureReal_union hd12 hQ2m hQ1f hQ2f,
    hvol_q3, hvol_q4, hvol_q1, hvol_q2]
  ring

private lemma gaussian_prod_integral_eq (f : ℝ × ℝ → ℝ)
    (hf : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ z : ℝ × ℝ, f z ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ z : ℝ × ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) * f z := by
  have h1ne : (1 : NNReal) ≠ 0 := one_ne_zero
  have hpdf_eq : ∀ x y : ℝ, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y =
      (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := fun x y ↦ by
    dsimp [gaussianPDFReal]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    simp only [mul_one, sub_zero]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by
          rw [mul_inv]; ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
          rw [hsq, ← Real.exp_add]; congr 2; ring
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦
      (2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) * f z) volume := by
    have hf' : Integrable f ((volume.prod volume).withDensity
        (fun z : ℝ × ℝ ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)) := by
      rw [← MeasureTheory.prod_withDensity₀ (measurable_gaussianPDF 0 1).aemeasurable
          (measurable_gaussianPDF 0 1).aemeasurable,
        ← gaussianReal_of_var_ne_zero 0 h1ne]
      exact hf
    have hmeas_prod : Measurable
        (fun z : ℝ × ℝ ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
      ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)
    have hlt_top : ∀ᵐ z ∂(volume.prod volume),
        gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 < ⊤ :=
      ae_of_all _ fun z ↦ ENNReal.mul_lt_top (by simp [gaussianPDF_def]) (by simp [gaussianPDF_def])
    rw [integrable_withDensity_iff hmeas_prod hlt_top] at hf'
    rw [Measure.volume_eq_prod]
    refine hf'.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [gaussianPDF]
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), hpdf_eq]
    ring
  rw [integral_prod f hf]
  rw [Measure.volume_eq_prod] at hprod_int
  rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
  simp_rw [integral_gaussianReal_eq_integral_smul h1ne, smul_eq_mul]
  congr 1 with x
  rw [← integral_const_mul]
  congr 1 with y
  calc gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 y * f (x, y))
      = (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) * f (x, y) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) * f (x, y) := by rw [hpdf_eq]

private lemma gaussian_prod_integral_iterated (f : ℝ × ℝ → ℝ)
    (hf : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ z : ℝ × ℝ, f z ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ x : ℝ, ∫ y : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) * f (x, y) := by
  have h1ne : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [integral_prod f hf]
  simp_rw [integral_gaussianReal_eq_integral_smul h1ne, smul_eq_mul]
  congr 1 with x
  rw [← integral_const_mul]
  congr 1 with y
  dsimp [gaussianPDFReal]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  simp only [mul_one, sub_zero]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * f (x, y))
      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) * f (x, y) := by
        rw [mul_inv]; ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) * f (x, y) := by
        rw [hsq, ← Real.exp_add]; congr 3; ring

private lemma integral_gaussian_sector (μ : ℝ) (hμ : 0 < μ) :
    ∫ z : ℝ × ℝ,
      Set.indicator {z : ℝ × ℝ | μ * |z.1| ≤ |z.2|} (fun _ ↦ (1 : ℝ)) z
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (2 / Real.pi) * Real.arctan (μ⁻¹) := by
  have hmeas_sec : MeasurableSet {z : ℝ × ℝ | μ * |z.1| ≤ |z.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hint_ind : Integrable
      (Set.indicator {z : ℝ × ℝ | μ * |z.1| ≤ |z.2|} (fun _ ↦ (1 : ℝ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).indicator hmeas_sec
  rw [gaussian_prod_integral_eq _ hint_ind]
  rw [← integral_comp_polarCoord_symm]
  have heq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • ((2 * Real.pi)⁻¹ *
        Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2) *
        Set.indicator {z : ℝ × ℝ | μ * |z.1| ≤ |z.2|} (fun _ ↦ (1 : ℝ)) (polarCoord.symm p)))
      (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-p.1 ^ 2 / 2)) *
        ((2 * Real.pi)⁻¹ * Set.indicator {θ : ℝ | μ * |Real.cos θ| ≤ |Real.sin θ|}
          (fun _ ↦ (1 : ℝ)) p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have hrad : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hiff : μ * |p.1 * Real.cos p.2| ≤ |p.1 * Real.sin p.2| ↔
        μ * |Real.cos p.2| ≤ |Real.sin p.2| := by
      rw [abs_mul, abs_mul, abs_of_pos hr, mul_left_comm]
      exact mul_le_mul_iff_right₀ hr
    rw [hrad]
    by_cases hmem : μ * |Real.cos p.2| ≤ |Real.sin p.2|
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]; ring
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]; ring
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2))
      (g := fun θ : ℝ ↦ (2 * Real.pi)⁻¹ *
        Set.indicator {θ : ℝ | μ * |Real.cos θ| ≤ |Real.sin θ|} (fun _ ↦ (1 : ℝ)) θ),
    integral_Ioi_mul_exp_neg_half_sq, one_mul, integral_const_mul]
  have hS_meas : MeasurableSet {θ : ℝ | μ * |Real.cos θ| ≤ |Real.sin θ|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hinter : Ioo (-Real.pi) Real.pi ∩ {θ : ℝ | μ * |Real.cos θ| ≤ |Real.sin θ|} =
      {θ ∈ Ioo (-Real.pi) Real.pi | μ * |Real.cos θ| ≤ |Real.sin θ|} := rfl
  rw [hinter, volume_sector_polar μ hμ]
  ring

/-- **Exact Closed-Form HMC Metropolis Acceptance Rate for $2 \times 2$ Symplectic Maps**:
for any $M \in \mathrm{SL}_2(\mathbb{R})$ ($\det M = 1$) with expected harmonic energy error
$s = \frac{1}{2}(\mathrm{tr}(M^\top M) - 2) \ge 0$, the expected Metropolis acceptance probability
under the standard Gaussian target $\mathcal{N}(0, I_2)$ equals
$\frac{4}{\pi} \arctan(\sqrt{1 + s / 2} - \sqrt{s / 2})$. -/
theorem integral_hmcAccept_symplectic_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    ∫ z : ℝ × ℝ, min 1 (Real.exp (-harmonicEnergyError M z))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      hmcAcceptanceFactor (((Mᵀ * M).trace - 2) / 2) := by
  set μ₀ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hA_symm : (Mᵀ * M).IsSymm := Matrix.isSymm_transpose_mul_self M
  have hA_det : (Mᵀ * M).det = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, hdet, one_mul]
  have hA_tr2 : 2 ≤ (Mᵀ * M).trace := two_by_two_symplectic_trace_ge_two hdet
  obtain ⟨θ, μ, hμ_ge, hμ_tr, hdiag⟩ :=
    orthogonal_symm_diag_two_by_two hA_symm hA_det (by linarith)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge
  set s := ((Mᵀ * M).trace - 2) / 2
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hμ_inv_eq : μ⁻¹ = Real.sqrt (1 + s / 2) - Real.sqrt (s / 2) := by
    have hsum_sq : (μ + μ⁻¹) ^ 2 = 4 + 2 * s := by
      have h1 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ_pos.ne'
      dsimp [s]; nlinarith [hμ_tr]
    have hdiff_sq : (μ - μ⁻¹) ^ 2 = 2 * s := by
      have h1 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ_pos.ne'
      dsimp [s]; nlinarith [hμ_tr]
    have hsum_eq : μ + μ⁻¹ = 2 * Real.sqrt (1 + s / 2) := by
      have h1 : 0 ≤ μ + μ⁻¹ := by positivity
      have h2 : 0 ≤ 2 * Real.sqrt (1 + s / 2) := by positivity
      have hsq : (μ + μ⁻¹) ^ 2 = (2 * Real.sqrt (1 + s / 2)) ^ 2 := by
        rw [hsum_sq, mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith
    have hdiff_eq : μ - μ⁻¹ = 2 * Real.sqrt (s / 2) := by
      have h1 : 0 ≤ μ - μ⁻¹ := by
        have : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ_ge
        linarith
      have h2 : 0 ≤ 2 * Real.sqrt (s / 2) := by positivity
      have hsq : (μ - μ⁻¹) ^ 2 = (2 * Real.sqrt (s / 2)) ^ 2 := by
        rw [hdiff_sq, mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith
    linarith
  let R : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (Real.cos θ * z.1 + Real.sin θ * z.2, -Real.sin θ * z.1 + Real.cos θ * z.2)
  have hR_mp : MeasurePreserving R μ₀ μ₀ := rotation_neg_measurePreserving_gaussianReal θ
  let Δd : ℝ × ℝ → ℝ := fun w ↦ ((μ ^ 2 - 1) * w.1 ^ 2 + (μ⁻¹ ^ 2 - 1) * w.2 ^ 2) / 2
  have hΔ_eq : ∀ z : ℝ × ℝ, harmonicEnergyError M z = Δd (R z) := fun z ↦ by
    have hnorm : ((M *ᵥ ![z.1, z.2]) 0) ^ 2 + ((M *ᵥ ![z.1, z.2]) 1) ^ 2 =
        ![z.1, z.2] ⬝ᵥ ((Mᵀ * M) *ᵥ ![z.1, z.2]) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hRnorm : (R z).1 ^ 2 + (R z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      dsimp [R]
      calc (Real.cos θ * z.1 + Real.sin θ * z.2) ^ 2 +
            (-Real.sin θ * z.1 + Real.cos θ * z.2) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by ring
        _ = z.1 ^ 2 + z.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    rw [harmonicEnergyError_def, hnorm, hdiag z, ← hRnorm]
    dsimp [Δd, R]; ring
  simp_rw [hΔ_eq]
  have hR_emb : MeasurableEmbedding R := by
    let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := R
        invFun := fun w ↦ (Real.cos θ * w.1 - Real.sin θ * w.2,
          Real.sin θ * w.1 + Real.cos θ * w.2)
        map_add' := fun a b ↦ by ext <;> dsimp [R] <;> ring
        map_smul' := fun c a ↦ by ext <;> dsimp [R] <;> ring
        left_inv := fun z ↦ by
          ext <;> dsimp [R]
          · linear_combination z.1 * Real.cos_sq_add_sin_sq θ
          · linear_combination z.2 * Real.cos_sq_add_sin_sq θ
        right_inv := fun w ↦ by
          ext <;> dsimp [R]
          · linear_combination w.1 * Real.cos_sq_add_sin_sq θ
          · linear_combination w.2 * Real.cos_sq_add_sin_sq θ }
    let eHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toEquiv := eLin.toEquiv
        continuous_toFun := by dsimp [eLin, R]; fun_prop
        continuous_invFun := by dsimp [eLin]; fun_prop }
    exact eHomeo.measurableEmbedding
  rw [hR_mp.integral_comp hR_emb (fun w ↦ min 1 (Real.exp (-Δd w)))]
  rcases hμ_ge.eq_or_lt with hμ1 | hμ_gt
  · have hΔ0 : ∀ w : ℝ × ℝ, Δd w = 0 := fun w ↦ by
      dsimp [Δd]; rw [← hμ1]; norm_num
    simp_rw [hΔ0, neg_zero, Real.exp_zero, min_self]
    rw [integral_const, probReal_univ, one_smul, hmcAcceptanceFactor_def, ← hμ_inv_eq, ← hμ1,
      inv_one, Real.arctan_one]
    field_simp [Real.pi_ne_zero]
  · have hΔ_sign : ∀ w : ℝ × ℝ, Δd w ≤ 0 ↔ μ * |w.1| ≤ |w.2| := fun w ↦ by
      have hfac : Δd w = ((μ ^ 2 - 1) / (2 * μ ^ 2)) * (μ ^ 2 * w.1 ^ 2 - w.2 ^ 2) := by
        dsimp [Δd]; field_simp [hμ_pos.ne']; ring
      have hc_pos : 0 < (μ ^ 2 - 1) / (2 * μ ^ 2) :=
        div_pos (by nlinarith) (by positivity)
      rw [hfac, mul_nonpos_iff]
      have hiff : μ ^ 2 * w.1 ^ 2 - w.2 ^ 2 ≤ 0 ↔ μ * |w.1| ≤ |w.2| := by
        have hsq_eq : μ ^ 2 * w.1 ^ 2 = (μ * |w.1|) ^ 2 := by rw [mul_pow, sq_abs]
        have hsq_eq2 : w.2 ^ 2 = |w.2| ^ 2 := (sq_abs w.2).symm
        rw [sub_nonpos, hsq_eq, hsq_eq2, sq_le_sq₀ (by positivity) (abs_nonneg _)]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hiff.mp h2
        · linarith
      · intro h; exact Or.inl ⟨hc_pos.le, hiff.mpr h⟩
    set S_le : Set (ℝ × ℝ) := {w : ℝ × ℝ | μ * |w.1| ≤ |w.2|}
    have hS_meas : MeasurableSet S_le :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have hsplit : ∀ w : ℝ × ℝ, min 1 (Real.exp (-Δd w)) =
        S_le.indicator (fun _ ↦ (1 : ℝ)) w +
          S_leᶜ.indicator (fun w ↦ Real.exp (-Δd w)) w := fun w ↦ by
      by_cases hw : w ∈ S_le
      · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (by simpa using hw), add_zero]
        exact min_eq_left (Real.one_le_exp (by linarith [(hΔ_sign w).mpr hw]))
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem hw, zero_add]
        have hgt : 0 < Δd w := lt_of_not_ge (mt (hΔ_sign w).mp hw)
        exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
    have hint1 : Integrable (S_le.indicator (fun _ ↦ (1 : ℝ))) μ₀ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hint2 : Integrable (S_leᶜ.indicator (fun w ↦ Real.exp (-Δd w))) μ₀ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun w ↦ ?_)
      · exact ((Real.continuous_exp.comp (by dsimp [Δd]; fun_prop)).measurable.indicator
          hS_meas.compl).aestronglyMeasurable
      · by_cases hw : w ∈ S_leᶜ
        · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hgt : 0 < Δd w := lt_of_not_ge (mt (hΔ_sign w).mp hw)
          exact Real.exp_le_one_iff.mpr (by linarith)
        · rw [Set.indicator_of_notMem hw, norm_zero]; norm_num
    simp_rw [hsplit]
    rw [integral_add hint1 hint2, integral_gaussian_sector μ hμ_pos]
    have hsec2 : ∫ w : ℝ × ℝ, S_leᶜ.indicator (fun w ↦ Real.exp (-Δd w)) w ∂μ₀ =
        (2 / Real.pi) * Real.arctan (μ⁻¹) := by
      have h1ne : (1 : NNReal) ≠ 0 := one_ne_zero
      rw [gaussian_prod_integral_iterated _ hint2]
      have hsimp : ∀ x y : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) *
          S_leᶜ.indicator (fun w ↦ Real.exp (-Δd w)) (x, y) =
          (2 * Real.pi)⁻¹ * Real.exp (-((μ * x) ^ 2 + (μ⁻¹ * y) ^ 2) / 2) *
            Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ)) (μ * x, μ⁻¹ * y) := by
        intro x y
        have hiff : μ * |x| ≤ |y| ↔ ¬(μ * |μ⁻¹ * y| < |μ * x|) := by
          rw [not_lt, abs_mul, abs_mul, abs_of_pos hμ_pos, abs_of_pos (inv_pos.mpr hμ_pos),
            ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
        by_cases h : μ * |x| ≤ |y|
        · rw [Set.indicator_of_notMem (by simpa [S_le] using h),
            Set.indicator_of_notMem (by simp only [mem_ofPred_eq]; exact hiff.mp h),
            mul_zero, mul_zero]
        · have hm2 : μ * |μ⁻¹ * y| < |μ * x| := by
            have := mt hiff.mpr (by simpa using h)
            simpa using this
          rw [Set.indicator_of_mem (by simpa [S_le] using h),
            Set.indicator_of_mem (by simpa [mem_ofPred_eq] using hm2),
            mul_one, mul_assoc, ← Real.exp_add]
          congr 2; dsimp [Δd]; ring
      simp_rw [hsimp]
      have hsub_y : ∀ x : ℝ,
          (∫ y : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-((μ * x) ^ 2 + (μ⁻¹ * y) ^ 2) / 2) *
              Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|}
                (fun _ ↦ (1 : ℝ)) (μ * x, μ⁻¹ * y)) =
            μ * ∫ v : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-((μ * x) ^ 2 + v ^ 2) / 2) *
              Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ)) (μ * x, v) := by
        intro x
        have h := Measure.integral_comp_mul_left
          (fun v : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-((μ * x) ^ 2 + v ^ 2) / 2) *
            Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ)) (μ * x, v)) μ⁻¹
        simpa [inv_inv, abs_of_pos hμ_pos, smul_eq_mul] using h
      simp_rw [hsub_y]
      rw [integral_const_mul]
      have hsub_x := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ ∫ v : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(u ^ 2 + v ^ 2) / 2) *
          Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ)) (u, v)) μ
      rw [hsub_x, smul_eq_mul, abs_of_pos (inv_pos.mpr hμ_pos), ← mul_assoc,
        mul_inv_cancel₀ hμ_pos.ne', one_mul]
      have hswap_mp : MeasurePreserving Prod.swap μ₀ μ₀ := Measure.measurePreserving_swap
      have hlt_meas : MeasurableSet {p : ℝ × ℝ | μ * |p.2| < |p.1|} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      have hint_lt : Integrable
          (Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ))) μ₀ :=
        (integrable_const (1 : ℝ)).indicator hlt_meas
      rw [← gaussian_prod_integral_iterated _ hint_lt]
      have hswap_eq : ∫ p : ℝ × ℝ,
          Set.indicator {p : ℝ × ℝ | μ * |p.2| < |p.1|} (fun _ ↦ (1 : ℝ)) p ∂μ₀ =
          ∫ p : ℝ × ℝ,
            Set.indicator {p : ℝ × ℝ | μ * |p.1| < |p.2|} (fun _ ↦ (1 : ℝ)) p ∂μ₀ := by
        rw [← hswap_mp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
        rfl
      rw [hswap_eq, ← integral_gaussian_sector μ hμ_pos]
      refine integral_congr_ae ?_
      have hnull_eq : μ₀ {p : ℝ × ℝ | μ * |p.1| = |p.2|} = 0 := by
        rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
        have hzero : ∀ x : ℝ,
            gaussianReal 0 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | μ * |p.1| = |p.2|}) = 0 := by
          intro x
          have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | μ * |p.1| = |p.2|} ⊆
              ({μ * |x|, -(μ * |x|)} : Set ℝ) := by
            intro y hy
            simp only [mem_preimage, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hy ⊢
            rcases eq_or_eq_neg_of_abs_eq hy.symm with h | h <;> simp [h]
          refine measure_mono_null hsub ?_
          rw [gaussianReal_of_var_ne_zero 0 h1ne]
          exact Set.Finite.measure_zero
            (by simp : ({μ * |x|, -(μ * |x|)} : Set ℝ).Finite) _
        simp_rw [hzero, lintegral_zero]
      filter_upwards [compl_mem_ae_iff.mpr hnull_eq] with p hp
      simp only [mem_compl_iff, mem_ofPred_eq] at hp
      by_cases hlt : μ * |p.1| < |p.2|
      · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hlt.le]
      · have hnotle : ¬(μ * |p.1| ≤ |p.2|) := fun hle ↦ hlt (lt_of_le_of_ne hle hp)
        rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hnotle]
    rw [hsec2, hmcAcceptanceFactor_def, ← hμ_inv_eq]
    ring

/-- **Exact HMC Acceptance Rate for Two-Stage Integrators**: for any step size `h`, parameter `b`,
and step count `I : ℕ`, the expected Metropolis acceptance probability under `N(0, I_2)` equals
`hmcAcceptanceFactor (E[Δ])`. -/
theorem integral_hmcAccept_twoStage_eq (h b : ℝ) (I : ℕ) :
    ∫ z : ℝ × ℝ, min 1 (Real.exp (-harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      hmcAcceptanceFactor (∫ z : ℝ × ℝ, harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  obtain ⟨hx2, hy2, hxy, hx2_eq, hy2_eq, hxy_eq⟩ := integrable_prod_gaussianReal_moments
  have hdet : (twoStageOscillatorMatrix h b ^ I).det = 1 := by
    rw [Matrix.det_pow, det_twoStageOscillatorMatrix, one_pow]
  rw [integral_hmcAccept_symplectic_eq hdet,
    integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq]

/-- **BCSS Lower Bound on HMC Acceptance Probability**: whenever `h ≠ 0` and
`0 < twoStageStabilityDenom h b`, the Gaussian HMC Metropolis acceptance probability of `I`
two-stage steps is bounded below by `hmcAcceptanceFactor (bcssRhoReal h b)`. -/
theorem hmcAcceptanceFactor_bcssRhoReal_le_integral_hmcAccept_twoStage
    {h b : ℝ} (hh : h ≠ 0) (hden : 0 < twoStageStabilityDenom h b) (I : ℕ) :
    hmcAcceptanceFactor (bcssRhoReal h b) ≤
      ∫ z : ℝ × ℝ, min 1 (Real.exp (-harmonicEnergyError (twoStageOscillatorMatrix h b ^ I) z))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨hx2, hy2, hxy, hx2_eq, hy2_eq, hxy_eq⟩ := integrable_prod_gaussianReal_moments
  have hle :=
    integral_harmonicEnergyError_twoStage_le hx2 hy2 hxy hx2_eq hy2_eq hxy_eq hh hden I
  rw [integral_hmcAccept_twoStage_eq]
  exact strictAntiOn_hmcAcceptanceFactor.antitoneOn hle.1 (bcssRhoReal_nonneg h b) hle.2

end EnergyErrorAndHMC

end NumericalAnalysis
