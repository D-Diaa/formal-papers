module

public import PaperLib.Probability.Distributions.GeneralizedBeta.Defs

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Generalized Beta Hypergeometric-Type Laplace Transforms, Uniqueness, and Analyticity

This module establishes the closed-form evaluations, compact-interval determinacy, real
continuity, and several-variable complex analyticity of the hypergeometric-type Laplace
transforms `ProbabilityTheory.hypergeomLaplace`, `ProbabilityTheory.complexHypergeomLaplace`,
and `ProbabilityTheory.hypergeomLaplaceInf` introduced in
`PaperLib.Probability.Distributions.GeneralizedBeta.Defs`:

1. **Closed-form transforms and ratio invariance**: evaluation of `hypergeomLaplace` on
   `ProbabilityTheory.generalizedBetaIIMeasure` in terms of `ProbabilityTheory.beta` and
   `PaperLib.Complex.ordinaryHypergeometricCut`
   (`ProbabilityTheory.hypergeomLaplace_generalizedBetaIIMeasure`), its Gamma-quotient /
   Pochhammer presentation, the $\gamma$-independent involution ratio
   `ProbabilityTheory.hypergeomLaplace_generalizedBetaIIMeasure_div_eq`, and the limiting
   transform on `TauCeti.Probability.betaPrimeMeasure`
   (`ProbabilityTheory.hypergeomLaplaceInf_betaPrimeMeasure`).
2. **Law uniqueness on `(0, ∞)`**: pushforward along the Cayley charts `w ↦ w / (1 + w)` and
   `w ↦ (1 + w)⁻¹` onto `[0, 1]` reduces uniqueness of finite (in particular probability) measures
   on `(0, ∞)` to compact-interval moment determinacy, covering `hypergeomLaplace` at `(k, 0, 0)`
   and `(0, 0, k)`, `hypergeomLaplaceInf`, positive-index variants for probability measures, and
   the `(1 + γ * w) ^ m * (1 + w) ^ (-(k + m : ℤ))` weighted-measure moment problem.
3. **Real continuity and complex analyticity**: local dominated convergence yields continuity of
   `hypergeomLaplace` on `{(s, θ, σ) : ℝ × ℝ × ℝ | 0 ≤ s + θ ∧ 0 ≤ σ}`, while parametric
   differentiation under the integral sign and finite-dimensional Osgood analyticity prove complex
   differentiability and analyticity of `complexHypergeomLaplace` on
   `ProbabilityTheory.laplaceAnalyticDomain` (and its subset
   `ProbabilityTheory.laplaceJointDomain`).

## Main declarations

* **Closed-form transforms**:
  `ProbabilityTheory.hypergeomLaplace_generalizedBetaIIMeasure`,
  `ProbabilityTheory.hypergeomLaplace_generalizedBetaIIMeasure_eq_gamma`,
  `ProbabilityTheory.hypergeomLaplace_generalizedBetaIIMeasure_div_eq`,
  `ProbabilityTheory.hypergeomLaplaceInf_betaPrimeMeasure`.
* **Law uniqueness on `(0, ∞)`**:
  `ProbabilityTheory.eq_of_forall_hypergeomLaplaceInf_fst_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplaceInf_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplace_fst_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplace_thd_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplace_fst_pos_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplace_thd_pos_eq`,
  `ProbabilityTheory.eq_of_forall_hypergeomLaplaceInf_pos_eq`,
  `ProbabilityTheory.eq_of_forall_integral_div_one_add_pow_eq`.
* **Domains, continuity, and holomorphy**:
  `ProbabilityTheory.laplaceAnalyticDomain`, `ProbabilityTheory.laplaceAnalyticDomain_def`,
  `ProbabilityTheory.mem_laplaceAnalyticDomain_iff`,
  `ProbabilityTheory.laplaceJointDomain`, `ProbabilityTheory.laplaceJointDomain_def`,
  `ProbabilityTheory.mem_laplaceJointDomain_iff`,
  `ProbabilityTheory.laplaceJointDomain_subset_laplaceAnalyticDomain`,
  `ProbabilityTheory.isOpen_laplaceAnalyticDomain`,
  `ProbabilityTheory.convex_laplaceAnalyticDomain`,
  `ProbabilityTheory.isOpen_laplaceJointDomain`, `ProbabilityTheory.convex_laplaceJointDomain`,
  `ProbabilityTheory.continuousOn_hypergeomLaplace`,
  `ProbabilityTheory.continuousOn_hypergeomLaplaceInf`,
  `ProbabilityTheory.continuousOn_complexHypergeomLaplace`,
  `ProbabilityTheory.differentiableOn_complexHypergeomLaplace`,
  `ProbabilityTheory.analyticOnNhd_complexHypergeomLaplace`,
  `ProbabilityTheory.differentiableOn_complexHypergeomLaplace_joint`,
  `ProbabilityTheory.analyticOnNhd_complexHypergeomLaplace_joint`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Closed-Form Transforms of Generalized Second-Kind Beta and Beta-Prime Laws -/

section ClosedForm

/-- Closed-form evaluation of `hypergeomLaplace` on `generalizedBetaIIMeasure ν p q γ` for
`0 < p`, `0 < q`, `-q < ν < p`, `0 < γ`, `0 ≤ s + θ`, and `0 ≤ σ`. -/
theorem hypergeomLaplace_generalizedBetaIIMeasure {ν p q γ s θ σ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ)
    (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    hypergeomLaplace (generalizedBetaIIMeasure ν p q γ) γ s θ σ =
      γ ^ θ *
        (beta (s + θ + q + ν) (σ + p - ν) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((θ + p + ν : ℝ) : ℂ)
            ((s + θ + q + ν : ℝ) : ℂ) ((s + θ + σ + p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re) /
        (beta (q + ν) (p - ν) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
            ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re) := by
  let N := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  have hmem : ∀ᵐ w ∂generalizedBetaIIMeasure ν p q γ, 0 < w :=
    ae_mem_Ioi_generalizedBetaIIMeasure ν p q γ
  have hkern :
      (fun x : ℝ ↦ generalizedBetaIIPDFReal ν p q γ x •
          (x ^ (s + θ) * (1 + x) ^ (-(s + σ)) * (1 + γ * x) ^ (-θ))) =
        (Ioi (0 : ℝ)).indicator fun x ↦
          (x ^ (s + θ + q + ν - 1) * (1 + γ * x) ^ (-(θ + p + ν)) *
            (1 + x) ^ ((θ + p + ν) - (s + θ + σ + p + q))) / N := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hx0 : 0 < x := hx
      have h1x : 0 < 1 + x := by linarith
      have h1γx : 0 < 1 + γ * x := by positivity
      rw [indicator_of_mem hx, smul_eq_mul, generalizedBetaIIPDFReal_of_pos hp hq hqν hνp hγ hx0]
      change (x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) / N) *
          (x ^ (s + θ) * (1 + x) ^ (-(s + σ)) * (1 + γ * x) ^ (-θ)) =
        (x ^ (s + θ + q + ν - 1) * (1 + γ * x) ^ (-(θ + p + ν)) *
          (1 + x) ^ ((θ + p + ν) - (s + θ + σ + p + q))) / N
      rw [div_mul_eq_mul_div]
      congr 1
      calc
        (x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))) *
            (x ^ (s + θ) * (1 + x) ^ (-(s + σ)) * (1 + γ * x) ^ (-θ))
          = (x ^ (q + ν - 1) * x ^ (s + θ)) *
              ((1 + γ * x) ^ (-(p + ν)) * (1 + γ * x) ^ (-θ)) *
              ((1 + x) ^ (-(q - ν)) * (1 + x) ^ (-(s + σ))) := by ring
        _ = x ^ (s + θ + q + ν - 1) * (1 + γ * x) ^ (-(θ + p + ν)) *
              (1 + x) ^ ((θ + p + ν) - (s + θ + σ + p + q)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add h1γx, ← Real.rpow_add h1x,
              show q + ν - 1 + (s + θ) = s + θ + q + ν - 1 by ring,
              show -(p + ν) + -θ = -(θ + p + ν) by ring,
              show -(q - ν) + -(s + σ) = (θ + p + ν) - (s + θ + σ + p + q) by ring]
    · rw [indicator_of_notMem hx, generalizedBetaIIPDFReal_of_nonpos ν p q γ (not_lt.mp hx),
        zero_smul]
  have hint := Real.integral_Ioi_rpow_mul_one_add_mul_rpow
    (a := θ + p + ν) (b := s + θ + q + ν) (c := s + θ + σ + p + q) hγ
    (by linarith) (by linarith)
  rw [show s + θ + σ + p + q - (s + θ + q + ν) = σ + p - ν by ring] at hint
  rw [hypergeomLaplace_eq_gamma_rpow_integral hγ hmem s θ σ,
    integral_generalizedBetaIIMeasure_eq, hkern, integral_indicator measurableSet_Ioi,
    integral_div, hint, mul_div_assoc']

/-- Gamma-quotient (Pochhammer) presentation of `hypergeomLaplace` on
`generalizedBetaIIMeasure ν p q γ`. -/
theorem hypergeomLaplace_generalizedBetaIIMeasure_eq_gamma {ν p q γ s θ σ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ)
    (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    hypergeomLaplace (generalizedBetaIIMeasure ν p q γ) γ s θ σ =
      γ ^ θ *
        ((Real.Gamma (q + ν + (s + θ)) / Real.Gamma (q + ν)) *
          (Real.Gamma (p - ν + σ) / Real.Gamma (p - ν)) /
          (Real.Gamma (p + q + (s + θ + σ)) / Real.Gamma (p + q))) *
        ((PaperLib.Complex.ordinaryHypergeometricCut ((θ + p + ν : ℝ) : ℂ)
            ((s + θ + q + ν : ℝ) : ℂ) ((s + θ + σ + p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re /
          (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
            ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re) := by
  rw [hypergeomLaplace_generalizedBetaIIMeasure hp hq hqν hνp hγ hst hσ]
  have h1 : Real.Gamma (q + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (p - ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : Real.Gamma (s + θ + σ + p + q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hF : (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re ≠ 0 :=
    (Complex.re_ordinaryHypergeometricCut_pos (p + ν) (by linarith) (by linarith)
      (sub_lt_self 1 hγ)).ne'
  rw [beta, beta, show s + θ + q + ν + (σ + p - ν) = p + q + (s + θ + σ) by ring,
    show q + ν + (p - ν) = p + q by ring,
    show s + θ + q + ν = q + ν + (s + θ) by ring,
    show σ + p - ν = p - ν + σ by ring,
    show s + θ + σ + p + q = p + q + (s + θ + σ) by ring]
  field_simp [h1, h2, h3, h4, hF]

/-- The ratio `L_X^{(γ)}(s, θ, σ) / L_U^{(γ)}(s, σ, θ)` for `X ~ GB_II(lam, a, b; γ)` and
`U ~ GB_II(-lam, a, b; γ)` is independent of `γ > 0` whenever `|lam| < min a b` and
`θ, σ, s + θ, s + σ ≥ 0`. -/
theorem hypergeomLaplace_generalizedBetaIIMeasure_div_eq {lam a b γ s θ σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : |lam| < min a b) (hγ : 0 < γ)
    (hst : 0 ≤ s + θ) (hss : 0 ≤ s + σ) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) :
    hypergeomLaplace (generalizedBetaIIMeasure lam a b γ) γ s θ σ /
        hypergeomLaplace (generalizedBetaIIMeasure (-lam) a b γ) γ s σ θ =
      ((Real.Gamma (a - lam + σ) / Real.Gamma (a - lam)) *
          (Real.Gamma (b + lam + s + θ) / Real.Gamma (b + lam))) /
        ((Real.Gamma (a + lam + θ) / Real.Gamma (a + lam)) *
          (Real.Gamma (b - lam + s + σ) / Real.Gamma (b - lam))) := by
  obtain ⟨hmin, hmax⟩ := abs_lt.mp hlam
  have ha_m : -a < lam := by linarith [min_le_left a b]
  have ha_p : lam < a := by linarith [min_le_left a b]
  have hb_m : -b < lam := by linarith [min_le_right a b]
  have hb_p : lam < b := by linarith [min_le_right a b]
  have hn := hypergeomLaplace_generalizedBetaIIMeasure ha hb hb_m ha_p hγ hst hσ (s := s) (θ := θ)
  have hd := hypergeomLaplace_generalizedBetaIIMeasure ha hb (by linarith : -b < -lam)
    (by linarith : -lam < a) hγ hss hθ (s := s) (θ := σ)
  have hz : 1 - γ < 1 := sub_lt_self 1 hγ
  have hnc_top : ∀ k : ℕ, s + θ + σ + a + b ≠ -(k : ℝ) :=
    fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnc_bot : ∀ k : ℕ, a + b ≠ -(k : ℝ) :=
    fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heul_top :
      (PaperLib.Complex.ordinaryHypergeometricCut ((θ + a + lam : ℝ) : ℂ)
          ((s + θ + b + lam : ℝ) : ℂ) ((s + θ + σ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re =
        γ ^ (σ - θ - 2 * lam) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((σ + a - lam : ℝ) : ℂ)
            ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ)
            ((1 - γ : ℝ) : ℂ)).re := by
    rw [Complex.re_ordinaryHypergeometricCut_euler_transform _ _ hnc_top hz,
      show (1 : ℝ) - (1 - γ) = γ by ring,
      show s + θ + σ + a + b - (θ + a + lam) - (s + θ + b + lam) = σ - θ - 2 * lam by ring,
      show s + θ + σ + a + b - (θ + a + lam) = s + σ + b - lam by ring,
      show s + θ + σ + a + b - (s + θ + b + lam) = σ + a - lam by ring,
      show s + θ + σ + a + b = s + σ + θ + a + b by ring]
    congr 1
    exact Complex.re_ordinaryHypergeometricCut_symm _ _ _ hz
  have heul_bot :
      (PaperLib.Complex.ordinaryHypergeometricCut ((a + lam : ℝ) : ℂ) ((b + lam : ℝ) : ℂ)
          ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re =
        γ ^ (-2 * lam) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((a + -lam : ℝ) : ℂ) ((b + -lam : ℝ) : ℂ)
            ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re := by
    rw [Complex.re_ordinaryHypergeometricCut_euler_transform _ _ hnc_bot hz,
      show (1 : ℝ) - (1 - γ) = γ by ring,
      show a + b - (a + lam) - (b + lam) = -2 * lam by ring,
      show a + b - (a + lam) = b + -lam by ring,
      show a + b - (b + lam) = a + -lam by ring]
    congr 1
    exact Complex.re_ordinaryHypergeometricCut_symm _ _ _ hz
  have hγ_pow : γ ^ θ * γ ^ (σ - θ - 2 * lam) / γ ^ (-2 * lam) = γ ^ σ := by
    rw [← Real.rpow_add hγ, ← Real.rpow_sub hγ]
    congr 1
    ring
  have hF₁ : (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam + σ : ℝ) : ℂ)
      ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re ≠ 0 :=
    (Complex.re_ordinaryHypergeometricCut_pos (a - lam + σ) (by linarith) (by linarith) hz).ne'
  have hF₂ : (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam : ℝ) : ℂ) ((b - lam : ℝ) : ℂ)
      ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re ≠ 0 :=
    (Complex.re_ordinaryHypergeometricCut_pos (a - lam) (by linarith) (by linarith) hz).ne'
  have hF_top :
      (PaperLib.Complex.ordinaryHypergeometricCut ((σ + a - lam : ℝ) : ℂ)
          ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re =
        (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam + σ : ℝ) : ℂ)
          ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re := by
    congr 2; ring
  have hF_num : (PaperLib.Complex.ordinaryHypergeometricCut ((σ + a + -lam : ℝ) : ℂ)
      ((s + σ + b + -lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re =
      (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam + σ : ℝ) : ℂ)
        ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re := by
    congr 2; ring
  have hF_bot :
      (PaperLib.Complex.ordinaryHypergeometricCut ((a + -lam : ℝ) : ℂ) ((b + -lam : ℝ) : ℂ)
          ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re =
        (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam : ℝ) : ℂ) ((b - lam : ℝ) : ℂ)
          ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re := rfl
  have hγσ : γ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hγ σ).ne'
  have hγ2 : γ ^ (-2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hγ (-2 * lam)).ne'
  have hg1 : Real.Gamma (a - lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (b + lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg3 : Real.Gamma (a + lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg4 : Real.Gamma (b - lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg5 : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg6 : Real.Gamma (s + θ + σ + a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg7 : Real.Gamma (a - lam + σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg8 : Real.Gamma (b + lam + s + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg9 : Real.Gamma (a + lam + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg10 : Real.Gamma (b - lam + s + σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hn, hd, heul_top, heul_bot, hF_top, hF_num, hF_bot]
  rw [beta, beta, beta, beta]
  rw [show s + θ + b + lam + (σ + a - lam) = s + θ + σ + a + b by ring,
    show b + lam + (a - lam) = a + b by ring,
    show s + σ + b + -lam + (θ + a - -lam) = s + θ + σ + a + b by ring,
    show b + -lam + (a - -lam) = a + b by ring,
    show s + θ + b + lam = b + lam + s + θ by ring,
    show σ + a - lam = a - lam + σ by ring,
    show s + σ + b + -lam = b - lam + s + σ by ring,
    show θ + a - -lam = a + lam + θ by ring,
    show b + -lam = b - lam by ring,
    show a - -lam = a + lam by ring]
  calc
    γ ^ θ * (Real.Gamma (b + lam + s + θ) * Real.Gamma (a - lam + σ) /
          Real.Gamma (s + θ + σ + a + b) * (γ ^ (σ - θ - 2 * lam) *
            (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam + σ : ℝ) : ℂ)
              ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ)
              ((1 - γ : ℝ) : ℂ)).re)) /
        (Real.Gamma (b + lam) * Real.Gamma (a - lam) / Real.Gamma (a + b) * (γ ^ (-2 * lam) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam : ℝ) : ℂ) ((b - lam : ℝ) : ℂ)
            ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re)) /
      (γ ^ σ * (Real.Gamma (b - lam + s + σ) * Real.Gamma (a + lam + θ) /
            Real.Gamma (s + θ + σ + a + b) *
            (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam + σ : ℝ) : ℂ)
              ((s + σ + b - lam : ℝ) : ℂ) ((s + σ + θ + a + b : ℝ) : ℂ)
              ((1 - γ : ℝ) : ℂ)).re) /
          (Real.Gamma (b - lam) * Real.Gamma (a + lam) / Real.Gamma (a + b) *
            (PaperLib.Complex.ordinaryHypergeometricCut ((a - lam : ℝ) : ℂ) ((b - lam : ℝ) : ℂ)
              ((a + b : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re))
      = (γ ^ θ * γ ^ (σ - θ - 2 * lam) / γ ^ (-2 * lam)) *
          ((Real.Gamma (a - lam + σ) / Real.Gamma (a - lam)) *
            (Real.Gamma (b + lam + s + θ) / Real.Gamma (b + lam))) /
          (γ ^ σ * ((Real.Gamma (a + lam + θ) / Real.Gamma (a + lam)) *
            (Real.Gamma (b - lam + s + σ) / Real.Gamma (b - lam)))) := by
        field_simp [hF₁, hF₂, hγ2, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
    _ = ((Real.Gamma (a - lam + σ) / Real.Gamma (a - lam)) *
            (Real.Gamma (b + lam + s + θ) / Real.Gamma (b + lam))) /
          ((Real.Gamma (a + lam + θ) / Real.Gamma (a + lam)) *
            (Real.Gamma (b - lam + s + σ) / Real.Gamma (b - lam))) := by
        rw [hγ_pow]
        field_simp [hγσ, hg1, hg2, hg3, hg4]

/-- Closed-form evaluation of `hypergeomLaplaceInf` on `TauCeti.Probability.betaPrimeMeasure a b`
for `0 < a`, `0 < b`, `0 ≤ s`, and `0 ≤ σ`. -/
theorem hypergeomLaplaceInf_betaPrimeMeasure {a b s σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hσ : 0 ≤ σ) :
    hypergeomLaplaceInf (TauCeti.Probability.betaPrimeMeasure a b) s σ =
      beta (s + a) (σ + b) / beta a b := by
  have hbp :
      TauCeti.Probability.betaPrimeMeasure a b =
        generalizedBetaIIMeasure ((a - b) / 2) ((a + b) / 2) ((a + b) / 2) 1 := by
    rw [generalizedBetaIIMeasure_one_eq_betaPrimeMeasure (by linarith) (by linarith)
      (by linarith) (by linarith), show (a + b) / 2 + (a - b) / 2 = a by ring,
      show (a + b) / 2 - (a - b) / 2 = b by ring]
  have hnc1 : ∀ k : ℕ, s + 0 + σ + (a + b) / 2 + (a + b) / 2 ≠ -(k : ℝ) :=
    fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnc2 : ∀ k : ℕ, (a + b) / 2 + (a + b) / 2 ≠ -(k : ℝ) :=
    fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hbp, ← hypergeomLaplace_zero_mid _ 1 s σ,
    hypergeomLaplace_generalizedBetaIIMeasure (by linarith) (by linarith)
      (by linarith) (by linarith) zero_lt_one (by simpa using hs) hσ]
  rw [sub_self, Real.rpow_zero, one_mul,
    show s + 0 + (a + b) / 2 + (a - b) / 2 = s + a by ring,
    show σ + (a + b) / 2 - (a - b) / 2 = σ + b by ring,
    show 0 + (a + b) / 2 + (a - b) / 2 = a by ring,
    show (a + b) / 2 + (a - b) / 2 = a by ring,
    show (a + b) / 2 - (a - b) / 2 = b by ring,
    Complex.re_ordinaryHypergeometricCut_zero _ (s + a) hnc1,
    Complex.re_ordinaryHypergeometricCut_zero _ a hnc2,
    mul_one, mul_one]

end ClosedForm

/-! ### 2. Uniqueness of Laws on `(0, ∞)` from Transform Moments -/

section Uniqueness

private lemma eq_of_forall_integral_pow_comp_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf_mem : ∀ w > 0, f w ∈ Icc (0 : ℝ) 1)
    (hgf : ∀ w > 0, g (f w) = w)
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (hmom : ∀ k : ℕ, ∫ w, f w ^ k ∂μ₁ = ∫ w, f w ^ k ∂μ₂) :
    μ₁ = μ₂ := by
  have hsupp (ρ : Measure ℝ) (hρ : ∀ᵐ w ∂ρ, 0 < w) : (ρ.map f) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    change (ρ.map f) {a | a ∉ Icc (0 : ℝ) 1} = 0
    rw [← ae_iff]
    refine (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr ?_
    exact hρ.mono fun w hw ↦ hf_mem w hw
  have hmap_eq : μ₁.map f = μ₂.map f := by
    refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
      (hsupp μ₁ hμ₁) (hsupp μ₂ hμ₂) fun k ↦ ?_
    rw [integral_map hf.aemeasurable (by fun_prop), integral_map hf.aemeasurable (by fun_prop)]
    exact hmom k
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ w ∂ρ, 0 < w) : (ρ.map f).map g = ρ := by
    rw [Measure.map_map hg hf]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hρ.mono fun w hw ↦ hgf w hw
  calc
    μ₁ = (μ₁.map f).map g := (hback μ₁ hμ₁).symm
    _ = (μ₂.map f).map g := congrArg (Measure.map g) hmap_eq
    _ = μ₂ := hback μ₂ hμ₂

/-- Uniqueness of finite (in particular probability) measures on `(0, ∞)` from all natural-order
first moments `hypergeomLaplaceInf μ k 0`. -/
theorem eq_of_forall_hypergeomLaplaceInf_fst_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, hypergeomLaplaceInf μ₁ k 0 = hypergeomLaplaceInf μ₂ k 0) :
    μ₁ = μ₂ := by
  refine eq_of_forall_integral_pow_comp_eq (f := fun w : ℝ ↦ w / (1 + w))
    (g := fun u : ℝ ↦ u / (1 - u)) (by fun_prop) (by fun_prop)
    (fun w hw ↦ ⟨div_nonneg hw.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩)
    (fun w hw ↦ by field_simp [(show 1 + w ≠ 0 by linarith)]; ring) hμ₁ hμ₂ fun k ↦ ?_
  simpa [hypergeomLaplaceInf_def, Real.rpow_natCast] using heq k

/-- Uniqueness of finite (in particular probability) measures on `(0, ∞)` from all natural-order
second moments `hypergeomLaplaceInf μ 0 k`. -/
theorem eq_of_forall_hypergeomLaplaceInf_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, hypergeomLaplaceInf μ₁ 0 k = hypergeomLaplaceInf μ₂ 0 k) :
    μ₁ = μ₂ := by
  refine eq_of_forall_integral_pow_comp_eq (f := fun w : ℝ ↦ (1 + w)⁻¹)
    (g := fun u : ℝ ↦ u⁻¹ - 1) (by fun_prop) (by fun_prop)
    (fun w hw ↦ ⟨(inv_pos.mpr (by linarith)).le, inv_le_one_of_one_le₀ (by linarith)⟩)
    (fun w hw ↦ by field_simp [(show 1 + w ≠ 0 by linarith)]; ring) hμ₁ hμ₂ fun k ↦ ?_
  simpa [hypergeomLaplaceInf_def, Real.rpow_natCast, one_div] using heq k

/-- Uniqueness of finite (in particular probability) measures on `(0, ∞)` from
`hypergeomLaplace μ γ k 0 0` for all `k : ℕ`. -/
theorem eq_of_forall_hypergeomLaplace_fst_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {γ : ℝ}
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, hypergeomLaplace μ₁ γ k 0 0 = hypergeomLaplace μ₂ γ k 0 0) :
    μ₁ = μ₂ := by
  refine eq_of_forall_hypergeomLaplaceInf_fst_eq hμ₁ hμ₂ fun k ↦ ?_
  simpa only [hypergeomLaplace_zero_mid] using heq k

/-- Uniqueness of finite (in particular probability) measures on `(0, ∞)` from
`hypergeomLaplace μ γ 0 0 k` for all `k : ℕ`. -/
theorem eq_of_forall_hypergeomLaplace_thd_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {γ : ℝ}
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, hypergeomLaplace μ₁ γ 0 0 k = hypergeomLaplace μ₂ γ 0 0 k) :
    μ₁ = μ₂ := by
  refine eq_of_forall_hypergeomLaplaceInf_eq hμ₁ hμ₂ fun k ↦ ?_
  simpa only [hypergeomLaplace_zero_mid] using heq k

/-- Uniqueness of probability measures on `(0, ∞)` from positive-order `hypergeomLaplace μ γ k 0 0`
for `k ≥ 1`. -/
theorem eq_of_forall_hypergeomLaplace_fst_pos_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {γ : ℝ}
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, 0 < k → hypergeomLaplace μ₁ γ k 0 0 = hypergeomLaplace μ₂ γ k 0 0) :
    μ₁ = μ₂ := by
  refine eq_of_forall_hypergeomLaplace_fst_eq (γ := γ) hμ₁ hμ₂ fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k => exact heq (k + 1) (Nat.succ_pos k)

/-- Uniqueness of probability measures on `(0, ∞)` from positive-order `hypergeomLaplace μ γ 0 0 k`
for `k ≥ 1`. -/
theorem eq_of_forall_hypergeomLaplace_thd_pos_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {γ : ℝ}
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, 0 < k → hypergeomLaplace μ₁ γ 0 0 k = hypergeomLaplace μ₂ γ 0 0 k) :
    μ₁ = μ₂ := by
  refine eq_of_forall_hypergeomLaplace_thd_eq (γ := γ) hμ₁ hμ₂ fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k => exact heq (k + 1) (Nat.succ_pos k)

/-- Uniqueness of probability measures on `(0, ∞)` from positive-order `hypergeomLaplaceInf μ 0 k`
for `k ≥ 1`. -/
theorem eq_of_forall_hypergeomLaplaceInf_pos_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w)
    (heq : ∀ k : ℕ, 0 < k → hypergeomLaplaceInf μ₁ 0 k = hypergeomLaplaceInf μ₂ 0 k) :
    μ₁ = μ₂ := by
  refine eq_of_forall_hypergeomLaplaceInf_eq hμ₁ hμ₂ fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k => exact heq (k + 1) (Nat.succ_pos k)

/-- Uniqueness of finite (in particular probability) measures on `(0, ∞)` from weighted
inverse-shift moments `∫ w, (1 + γ * w) ^ m * (1 + w) ^ (-(k + m : ℤ)) ∂μ` for all `k : ℕ`, with
`0 ≤ γ`. -/
theorem eq_of_forall_integral_div_one_add_pow_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {γ : ℝ} {m : ℕ}
    (hμ₁ : ∀ᵐ w ∂μ₁, 0 < w) (hμ₂ : ∀ᵐ w ∂μ₂, 0 < w) (hγ : 0 ≤ γ)
    (heq : ∀ k : ℕ,
      ∫ w, (1 + γ * w) ^ m * (1 + w) ^ (-(k + m : ℤ)) ∂μ₁ =
        ∫ w, (1 + γ * w) ^ m * (1 + w) ^ (-(k + m : ℤ)) ∂μ₂) :
    μ₁ = μ₂ := by
  let ψ : ℝ → ℝ := fun w ↦ ((1 + γ * w) / (1 + w)) ^ m
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_pos : ∀ {w : ℝ}, 0 < w → 0 < ψ w := fun {w} hw ↦ by
    have h1w : 0 < 1 + w := by linarith
    have h1γw : 0 < 1 + γ * w := by nlinarith
    exact pow_pos (div_pos h1γw h1w) m
  have hψ_le : ∀ {w : ℝ}, 0 < w → ψ w ≤ (max γ 1) ^ m := fun {w} hw ↦ by
    have h1w : 0 < 1 + w := by linarith
    have h1γw : 0 ≤ 1 + γ * w := by nlinarith
    have hnum : 1 + γ * w ≤ max γ 1 * (1 + w) := by
      have hm1 : γ ≤ max γ 1 := le_max_left γ 1
      have hm2 : 1 ≤ max γ 1 := le_max_right γ 1
      nlinarith
    exact pow_le_pow_left₀ (div_nonneg h1γw h1w.le) ((div_le_iff₀ h1w).mpr hnum) m
  let ν₁ := μ₁.withDensity fun w ↦ ENNReal.ofReal (ψ w)
  let ν₂ := μ₂.withDensity fun w ↦ ENNReal.ofReal (ψ w)
  have hfin : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ w ∂ρ, 0 < w) →
      IsFiniteMeasure (ρ.withDensity fun w ↦ ENNReal.ofReal (ψ w)) := by
    intro ρ _ hρ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ w, ENNReal.ofReal (ψ w) ∂ρ
        ≤ ∫⁻ _, ENNReal.ofReal ((max γ 1) ^ m) ∂ρ :=
          lintegral_mono_ae (hρ.mono fun w hw ↦ ENNReal.ofReal_le_ofReal (hψ_le hw))
      _ = ENNReal.ofReal ((max γ 1) ^ m) * ρ univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ)
  have instν₁ : IsFiniteMeasure ν₁ := hfin μ₁ hμ₁
  have instν₂ : IsFiniteMeasure ν₂ := hfin μ₂ hμ₂
  have hν₁ : ∀ᵐ w ∂ν₁, 0 < w := hμ₁.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hν₂ : ∀ᵐ w ∂ν₂, 0 < w := hμ₂.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hν_eq : ν₁ = ν₂ := by
    refine eq_of_forall_integral_pow_comp_eq (f := fun w : ℝ ↦ (1 + w)⁻¹)
      (g := fun u : ℝ ↦ u⁻¹ - 1) (by fun_prop) (by fun_prop)
      (fun w hw ↦ ⟨(inv_pos.mpr (by linarith)).le, inv_le_one_of_one_le₀ (by linarith)⟩)
      (fun w hw ↦ by field_simp [(show 1 + w ≠ 0 by linarith)]; ring) hν₁ hν₂ fun k ↦ ?_
    have hint (ρ : Measure ℝ) (hρ : ∀ᵐ w ∂ρ, 0 < w) :
        ∫ w, ((1 + w)⁻¹) ^ k ∂(ρ.withDensity fun w ↦ ENNReal.ofReal (ψ w)) =
          ∫ w, (1 + γ * w) ^ m * (1 + w) ^ (-(k + m : ℤ)) ∂ρ := by
      rw [TauCeti.Probability.integral_withDensity_ofReal hψ_meas.aemeasurable
        (hρ.mono fun w hw ↦ (hψ_pos hw).le)]
      refine integral_congr_ae (hρ.mono fun w hw ↦ ?_)
      have h1w : 1 + w ≠ 0 := by linarith
      dsimp only [ψ]
      rw [smul_eq_mul, div_pow, inv_pow, zpow_neg, ← Nat.cast_add, zpow_natCast, pow_add]
      field_simp [h1w]
    rw [hint μ₁ hμ₁, hint μ₂ hμ₂, heq k]
  have hcancel (ρ : Measure ℝ) (hρ : ∀ᵐ w ∂ρ, 0 < w) :
      (ρ.withDensity fun w ↦ ENNReal.ofReal (ψ w)).withDensity
        (fun w ↦ (ENNReal.ofReal (ψ w))⁻¹) = ρ :=
    withDensity_inv_same₀ hψ_meas.ennreal_ofReal.aemeasurable
      (hρ.mono fun w hw ↦ ENNReal.ofReal_ne_zero_iff.mpr (hψ_pos hw))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  calc
    μ₁ = ν₁.withDensity (fun w ↦ (ENNReal.ofReal (ψ w))⁻¹) := (hcancel μ₁ hμ₁).symm
    _ = ν₂.withDensity (fun w ↦ (ENNReal.ofReal (ψ w))⁻¹) :=
      congrArg (fun ρ ↦ ρ.withDensity fun w ↦ (ENNReal.ofReal (ψ w))⁻¹) hν_eq
    _ = μ₂ := hcancel μ₂ hμ₂

end Uniqueness

/-! ### 3. Analyticity Domains, Continuity, and Complex Differentiability -/

section Analyticity

/-- Open half-space domain in `ℂ × ℂ × ℂ` on which `complexHypergeomLaplace μ γ s θ σ` is
holomorphic for every finite measure concentrated on `(0, ∞)`:
`D₀ = {(s, θ, σ) | 0 < (s + θ).re ∧ 0 < σ.re}`. -/
def laplaceAnalyticDomain : Set (ℂ × ℂ × ℂ) :=
  {z | 0 < (z.1 + z.2.1).re ∧ 0 < z.2.2.re}

/-- Definitional characterization of `laplaceAnalyticDomain`. -/
theorem laplaceAnalyticDomain_def :
    laplaceAnalyticDomain = {z : ℂ × ℂ × ℂ | 0 < (z.1 + z.2.1).re ∧ 0 < z.2.2.re} := rfl

/-- Membership characterization for `laplaceAnalyticDomain`. -/
@[simp, grind =]
theorem mem_laplaceAnalyticDomain_iff (z : ℂ × ℂ × ℂ) :
    z ∈ laplaceAnalyticDomain ↔ 0 < (z.1 + z.2.1).re ∧ 0 < z.2.2.re := Iff.rfl

/-- Symmetric joint holomorphic domain in `ℂ × ℂ × ℂ` appearing in the two-sided ratio equations:
`D = {(s, θ, σ) | 0 < (s + θ).re ∧ 0 < (s + σ).re ∧ 0 < θ.re ∧ 0 < σ.re}`. -/
def laplaceJointDomain : Set (ℂ × ℂ × ℂ) :=
  {z | 0 < (z.1 + z.2.1).re ∧ 0 < (z.1 + z.2.2).re ∧ 0 < z.2.1.re ∧ 0 < z.2.2.re}

/-- Definitional characterization of `laplaceJointDomain`. -/
theorem laplaceJointDomain_def :
    laplaceJointDomain =
      {z : ℂ × ℂ × ℂ | 0 < (z.1 + z.2.1).re ∧ 0 < (z.1 + z.2.2).re ∧
        0 < z.2.1.re ∧ 0 < z.2.2.re} := rfl

/-- Membership characterization for `laplaceJointDomain`. -/
@[simp, grind =]
theorem mem_laplaceJointDomain_iff (z : ℂ × ℂ × ℂ) :
    z ∈ laplaceJointDomain ↔
      0 < (z.1 + z.2.1).re ∧ 0 < (z.1 + z.2.2).re ∧ 0 < z.2.1.re ∧ 0 < z.2.2.re := Iff.rfl

/-- `laplaceJointDomain` is a subset of `laplaceAnalyticDomain`. -/
theorem laplaceJointDomain_subset_laplaceAnalyticDomain :
    laplaceJointDomain ⊆ laplaceAnalyticDomain := fun _ hz ↦ ⟨hz.1, hz.2.2.2⟩

/-- `laplaceAnalyticDomain` is open in `ℂ × ℂ × ℂ`. -/
theorem isOpen_laplaceAnalyticDomain : IsOpen laplaceAnalyticDomain :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ (z.1 + z.2.1).re)).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ z.2.2.re))

/-- `laplaceAnalyticDomain` is convex over `ℝ`. -/
theorem convex_laplaceAnalyticDomain : Convex ℝ laplaceAnalyticDomain := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_
  simp only [mem_laplaceAnalyticDomain_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

/-- `laplaceJointDomain` is open in `ℂ × ℂ × ℂ`. -/
theorem isOpen_laplaceJointDomain : IsOpen laplaceJointDomain :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ (z.1 + z.2.1).re)).inter
    ((isOpen_lt continuous_const
        (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ (z.1 + z.2.2).re)).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ z.2.1.re)).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ × ℂ × ℂ ↦ z.2.2.re))))

/-- `laplaceJointDomain` is convex over `ℝ`. -/
theorem convex_laplaceJointDomain : Convex ℝ laplaceJointDomain := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_
  simp only [mem_laplaceJointDomain_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
    by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩

private lemma unit_ratio_pos_lt_one' {w : ℝ} (hw : 0 < w) :
    0 < w / (1 + w) ∧ w / (1 + w) < 1 ∧ 0 < 1 / (1 + w) ∧ 1 / (1 + w) < 1 := by
  have h1w : 0 < 1 + w := by linarith
  exact ⟨div_pos hw h1w, (div_lt_one h1w).mpr (by linarith),
    div_pos one_pos h1w, (div_lt_one h1w).mpr (by linarith)⟩

private lemma ratio_bounds_of_pos' {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w) :
    0 < γ * w / (1 + γ * w) ∧ γ * w / (1 + γ * w) < 1 ∧
      min γ 1 ≤ γ * (1 + w) / (1 + γ * w) ∧ γ * (1 + w) / (1 + γ * w) ≤ max γ 1 := by
  have hγw : 0 < γ * w := mul_pos hγ hw
  have h1γw : 0 < 1 + γ * w := by linarith
  refine ⟨div_pos hγw h1γw, (div_lt_one h1γw).mpr (by linarith), ?_, ?_⟩
  · rw [le_div_iff₀ h1γw]
    nlinarith [min_le_left γ 1, min_le_right γ 1]
  · rw [div_le_iff₀ h1γw]
    nlinarith [le_max_left γ 1, le_max_right γ 1]

private lemma norm_complex_kernel_le {γ w ε M : ℝ} (hγ : 0 < γ) (hw : 0 < w)
    {s θ σ : ℂ} (hst : ε ≤ (s + θ).re) (hσ : ε ≤ σ.re) (hθ : |θ.re| ≤ M) :
    ‖((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
        ((1 / (1 + w) : ℝ) : ℂ) ^ σ‖ ≤
      max ((min γ 1) ^ (-M)) ((max γ 1) ^ M) * (w / (1 + w)) ^ ε * (1 / (1 + w)) ^ ε := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := unit_ratio_pos_lt_one' hw
  obtain ⟨hgw0, _, hc_min, hc_max⟩ := ratio_bounds_of_pos' hγ hw
  have hm_pos : 0 < min γ 1 := lt_min hγ zero_lt_one
  have hc0 : 0 < γ * (1 + w) / (1 + γ * w) := lt_of_lt_of_le hm_pos hc_min
  have hfac : γ * w / (1 + γ * w) = (w / (1 + w)) * (γ * (1 + w) / (1 + γ * w)) := by
    field_simp [(show 1 + w ≠ 0 by linarith)]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.norm_cpow_eq_rpow_re_of_pos hgw0, Complex.norm_cpow_eq_rpow_re_of_pos hb0,
    hfac, Real.mul_rpow ha0.le hc0.le,
    show (w / (1 + w)) ^ s.re * ((w / (1 + w)) ^ θ.re *
        (γ * (1 + w) / (1 + γ * w)) ^ θ.re) * (1 / (1 + w)) ^ σ.re =
      (γ * (1 + w) / (1 + γ * w)) ^ θ.re *
        (w / (1 + w)) ^ (s + θ).re * (1 / (1 + w)) ^ σ.re by
      rw [← mul_assoc ((w / (1 + w)) ^ s.re), ← Real.rpow_add ha0, Complex.add_re]
      ring]
  have h1 : (w / (1 + w)) ^ (s + θ).re ≤ (w / (1 + w)) ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hst
  have h2 : (1 / (1 + w)) ^ σ.re ≤ (1 / (1 + w)) ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hσ
  have h3a : (min γ 1) ^ θ.re ≤ (min γ 1) ^ (-M) :=
    Real.rpow_le_rpow_of_exponent_ge hm_pos (min_le_right γ 1) (neg_le_of_abs_le hθ)
  have h3b : (max γ 1) ^ θ.re ≤ (max γ 1) ^ M :=
    Real.rpow_le_rpow_of_exponent_le (le_max_right γ 1) (le_of_abs_le hθ)
  have h3 : (γ * (1 + w) / (1 + γ * w)) ^ θ.re ≤
      max ((min γ 1) ^ (-M)) ((max γ 1) ^ M) := by
    rcases le_or_gt 0 θ.re with hθ0 | hθ0
    · exact ((Real.rpow_le_rpow hc0.le hc_max hθ0).trans h3b).trans (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_nonpos hm_pos hc_min hθ0.le).trans h3a).trans (le_max_left _ _)
  have _ha_nn : 0 ≤ (w / (1 + w)) ^ (s + θ).re := Real.rpow_nonneg ha0.le _
  have _hb_nn : 0 ≤ (1 / (1 + w)) ^ σ.re := Real.rpow_nonneg hb0.le _
  have _hc_nn : 0 ≤ (γ * (1 + w) / (1 + γ * w)) ^ θ.re := Real.rpow_nonneg hc0.le _
  have _hεa_nn : 0 ≤ (w / (1 + w)) ^ ε := Real.rpow_nonneg ha0.le _
  gcongr

private lemma rpow_mul_abs_log_le {x ε : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hε : 0 < ε) :
    x ^ ε * |Real.log x| ≤ ε⁻¹ := by
  have hlog : Real.log x < 0 := Real.log_neg hx0 hx1
  rw [abs_of_neg hlog]
  have hexp := Real.add_one_le_exp (-(ε * Real.log x))
  have hle : -(ε * Real.log x) ≤ (x ^ ε)⁻¹ := by
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x) ε, ← Real.exp_neg]
    linarith
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  calc
    x ^ ε * (-Real.log x) = ε⁻¹ * (x ^ ε * (-(ε * Real.log x))) := by
      field_simp [hε.ne']
    _ ≤ ε⁻¹ * (x ^ ε * (x ^ ε)⁻¹) := by gcongr
    _ = ε⁻¹ := by rw [mul_inv_cancel₀ hxε.ne', mul_one]

/-- Continuity of `(s, θ, σ) ↦ hypergeomLaplace μ γ s θ σ` on `{(s, θ, σ) | 0 ≤ s + θ ∧ 0 ≤ σ}`
for any finite measure concentrated on `(0, ∞)` and `0 < γ`. -/
theorem continuousOn_hypergeomLaplace {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ hypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      {z : ℝ × ℝ × ℝ | 0 ≤ z.1 + z.2.1 ∧ 0 ≤ z.2.2} := by
  let S : Set (ℝ × ℝ × ℝ) := {z | 0 ≤ z.1 + z.2.1 ∧ 0 ≤ z.2.2}
  let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun z w ↦
    (w / (1 + w)) ^ z.1 * (γ * w / (1 + γ * w)) ^ z.2.1 * (1 / (1 + w)) ^ z.2.2
  have hfun : (fun z : ℝ × ℝ × ℝ ↦ hypergeomLaplace μ γ z.1 z.2.1 z.2.2) =
      fun z ↦ ∫ w, F z w ∂μ := funext fun z ↦ hypergeomLaplace_def μ γ z.1 z.2.1 z.2.2
  rw [hfun]
  intro z₀ hz₀
  let M : ℝ := ‖z₀.2.1‖ + 1
  let C : ℝ := max ((min γ 1) ^ (-M)) ((max γ 1) ^ M)
  have hsub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ ∫ w, F z w ∂μ) (S ∩ Metric.closedBall z₀ 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro z _
      exact (by fun_prop : Measurable (F z)).aestronglyMeasurable
    · intro z hz
      filter_upwards [hμ] with w hw
      have hθ : |z.2.1| ≤ M := by
        have hd : ‖z.2.1 - z₀.2.1‖ ≤ 1 :=
          ((norm_fst_le (z.2 - z₀.2)).trans (norm_snd_le (z - z₀))).trans
            ((dist_eq_norm z z₀).symm.trans_le (Metric.mem_closedBall.mp hz.2))
        calc
          |z.2.1| = ‖z.2.1‖ := (Real.norm_eq_abs _).symm
          _ = ‖z₀.2.1 + (z.2.1 - z₀.2.1)‖ := by ring_nf
          _ ≤ ‖z₀.2.1‖ + ‖z.2.1 - z₀.2.1‖ := norm_add_le _ _
          _ ≤ M := by dsimp only [M]; linarith
      have hle := norm_complex_kernel_le hγ hw
        (s := (z.1 : ℂ)) (θ := (z.2.1 : ℂ)) (σ := (z.2.2 : ℂ))
        (by simpa using hz.1.1) (by simpa using hz.1.2) (by simpa using hθ)
      obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one' hw
      obtain ⟨hgw0, _, _, _⟩ := ratio_bounds_of_pos' hγ hw
      have hC : ‖F z w‖ =
          ‖((w / (1 + w) : ℝ) : ℂ) ^ (z.1 : ℂ) *
            ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ (z.2.1 : ℂ) *
            ((1 / (1 + w) : ℝ) : ℂ) ^ (z.2.2 : ℂ)‖ := by
        rw [← Complex.ofReal_cpow ha0.le, ← Complex.ofReal_cpow hgw0.le,
          ← Complex.ofReal_cpow hb0.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.norm_real]
      rw [hC]
      simpa only [Real.rpow_zero, mul_one] using hle
    · filter_upwards [hμ] with w hw
      obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one' hw
      obtain ⟨hgw0, _, _, _⟩ := ratio_bounds_of_pos' hγ hw
      refine Continuous.continuousOn ?_
      exact (((Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl ha0.ne')).mul
        (Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl hgw0.ne'))).mul
        (Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl hb0.ne')))
  exact (hsub.continuousWithinAt
    ⟨hz₀, Metric.mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (Metric.closedBall_mem_nhds z₀ zero_lt_one))

/-- Continuity of `(s, σ) ↦ hypergeomLaplaceInf μ s σ` on `{(s, σ) | 0 ≤ s ∧ 0 ≤ σ}` for any
finite measure concentrated on `(0, ∞)`. -/
theorem continuousOn_hypergeomLaplaceInf {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 < w) :
    ContinuousOn (fun z : ℝ × ℝ ↦ hypergeomLaplaceInf μ z.1 z.2)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  have hcomp : (fun z : ℝ × ℝ ↦ hypergeomLaplaceInf μ z.1 z.2) =
      (fun z : ℝ × ℝ × ℝ ↦ hypergeomLaplace μ 1 z.1 z.2.1 z.2.2) ∘
        fun z : ℝ × ℝ ↦ (z.1, (0, z.2)) := by
    ext z
    simp [hypergeomLaplace_zero_mid]
  rw [hcomp]
  exact (continuousOn_hypergeomLaplace hμ zero_lt_one).comp (by fun_prop) fun z hz ↦
    ⟨by simpa using hz.1, hz.2⟩

/-- Continuity of `(s, θ, σ) ↦ complexHypergeomLaplace μ γ s θ σ` on
`{(s, θ, σ) : ℂ × ℂ × ℂ | 0 ≤ (s + θ).re ∧ 0 ≤ σ.re}` for any finite measure concentrated on
`(0, ∞)` and `0 < γ`. -/
theorem continuousOn_complexHypergeomLaplace {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    ContinuousOn (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      {z : ℂ × ℂ × ℂ | 0 ≤ (z.1 + z.2.1).re ∧ 0 ≤ z.2.2.re} := by
  let S : Set (ℂ × ℂ × ℂ) := {z | 0 ≤ (z.1 + z.2.1).re ∧ 0 ≤ z.2.2.re}
  let F : (ℂ × ℂ × ℂ) → ℝ → ℂ := fun z w ↦
    ((w / (1 + w) : ℝ) : ℂ) ^ z.1 * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ z.2.1 *
      ((1 / (1 + w) : ℝ) : ℂ) ^ z.2.2
  have hfun : (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2) =
      fun z ↦ ∫ w, F z w ∂μ := funext fun z ↦ complexHypergeomLaplace_def μ γ z.1 z.2.1 z.2.2
  rw [hfun]
  intro z₀ hz₀
  let M : ℝ := ‖z₀.2.1‖ + 1
  let C : ℝ := max ((min γ 1) ^ (-M)) ((max γ 1) ^ M)
  have hsub : ContinuousOn (fun z : ℂ × ℂ × ℂ ↦ ∫ w, F z w ∂μ) (S ∩ Metric.closedBall z₀ 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro z _
      exact (by fun_prop : Measurable (F z)).aestronglyMeasurable
    · intro z hz
      filter_upwards [hμ] with w hw
      have hθ : |z.2.1.re| ≤ M := by
        have hd : ‖z.2.1 - z₀.2.1‖ ≤ 1 :=
          ((norm_fst_le (z.2 - z₀.2)).trans (norm_snd_le (z - z₀))).trans
            ((dist_eq_norm z z₀).symm.trans_le (Metric.mem_closedBall.mp hz.2))
        have hre : |z.2.1.re| ≤ ‖z.2.1‖ := Complex.abs_re_le_norm z.2.1
        calc
          |z.2.1.re| ≤ ‖z.2.1‖ := hre
          _ = ‖z₀.2.1 + (z.2.1 - z₀.2.1)‖ := by ring_nf
          _ ≤ ‖z₀.2.1‖ + ‖z.2.1 - z₀.2.1‖ := norm_add_le _ _
          _ ≤ M := by dsimp only [M]; linarith
      have hle := norm_complex_kernel_le hγ hw hz.1.1 hz.1.2 hθ
      simpa only [Real.rpow_zero, mul_one] using hle
    · filter_upwards [hμ] with w hw
      obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one' hw
      obtain ⟨hgw0, _, _, _⟩ := ratio_bounds_of_pos' hγ hw
      refine Continuous.continuousOn ?_
      exact (((continuous_fst.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))).mul
        ((continuous_fst.comp continuous_snd).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hgw0.ne')))).mul
        ((continuous_snd.comp continuous_snd).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hb0.ne'))))
  exact (hsub.continuousWithinAt
    ⟨hz₀, Metric.mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (Metric.closedBall_mem_nhds z₀ zero_lt_one))

/-- Complex differentiability of `(s, θ, σ) ↦ complexHypergeomLaplace μ γ s θ σ` on
`laplaceAnalyticDomain = {z : ℂ × ℂ × ℂ | 0 < (z.1 + z.2.1).re ∧ 0 < z.2.2.re}` for any finite
measure concentrated on `(0, ∞)` and `0 < γ`. -/
theorem differentiableOn_complexHypergeomLaplace {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      laplaceAnalyticDomain := by
  let p₁ : (ℂ × ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let p₂ : (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let p₃ : (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  have hp₁_norm : ‖p₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [p₁] using norm_fst_le z
  have hp₂_norm : ‖p₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [p₂] using (norm_fst_le z.2).trans (norm_snd_le z)
  have hp₃_norm : ‖p₃‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [p₃] using (norm_snd_le z.2).trans (norm_snd_le z)
  let F : (ℂ × ℂ × ℂ) → ℝ → ℂ := fun z w ↦
    ((w / (1 + w) : ℝ) : ℂ) ^ z.1 * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ z.2.1 *
      ((1 / (1 + w) : ℝ) : ℂ) ^ z.2.2
  let F' : (ℂ × ℂ × ℂ) → ℝ → (ℂ × ℂ × ℂ) →L[ℂ] ℂ := fun z w ↦
    (F z w * (Real.log (w / (1 + w)) : ℂ)) • p₁ +
      (F z w * (Real.log (γ * w / (1 + γ * w)) : ℂ)) • p₂ +
      (F z w * (Real.log (1 / (1 + w)) : ℂ)) • p₃
  have hfun : (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2) =
      fun z ↦ ∫ w, F z w ∂μ := funext fun z ↦ complexHypergeomLaplace_def μ γ z.1 z.2.1 z.2.2
  rw [hfun]
  intro z₀ hz₀
  obtain ⟨hz₀1, hz₀2⟩ := (mem_laplaceAnalyticDomain_iff z₀).mp hz₀
  let ε : ℝ := min ((z₀.1 + z₀.2.1).re / 2) (z₀.2.2.re / 2)
  have hε : 0 < ε := lt_min (half_pos hz₀1) (half_pos hz₀2)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let M : ℝ := ‖z₀.2.1‖ + r
  let H₀ : ℝ := max ((min γ 1) ^ (-M)) ((max γ 1) ^ M)
  let L₀ : ℝ := max |Real.log (min γ 1)| |Real.log (max γ 1)|
  let C : ℝ := H₀ * ε⁻¹ + (H₀ * ε⁻¹ + H₀ * L₀) + H₀ * ε⁻¹
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Filter.Eventually.of_forall fun z ↦ (by fun_prop : Measurable (F z)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ :=
    integrable_complexHypergeomLaplace_integrand hμ hγ
      (by simpa [Complex.add_re] using hz₀1.le) hz₀2.le
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hm1 : Measurable fun w : ℝ ↦ F z₀ w * (Real.log (w / (1 + w)) : ℂ) := by fun_prop
    have hm2 : Measurable fun w : ℝ ↦ F z₀ w * (Real.log (γ * w / (1 + γ * w)) : ℂ) := by fun_prop
    have hm3 : Measurable fun w : ℝ ↦ F z₀ w * (Real.log (1 / (1 + w)) : ℂ) := by fun_prop
    have ha1 : AEStronglyMeasurable
        (fun w ↦ (F z₀ w * (Real.log (w / (1 + w)) : ℂ)) • p₁) μ :=
      (continuous_id.smul continuous_const).comp_aestronglyMeasurable hm1.aestronglyMeasurable
    have ha2 : AEStronglyMeasurable
        (fun w ↦ (F z₀ w * (Real.log (γ * w / (1 + γ * w)) : ℂ)) • p₂) μ :=
      (continuous_id.smul continuous_const).comp_aestronglyMeasurable hm2.aestronglyMeasurable
    have ha3 : AEStronglyMeasurable
        (fun w ↦ (F z₀ w * (Real.log (1 / (1 + w)) : ℂ)) • p₃) μ :=
      (continuous_id.smul continuous_const).comp_aestronglyMeasurable hm3.aestronglyMeasurable
    exact (ha1.add ha2).add ha3
  have h_bound : ∀ᵐ w ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z w‖ ≤ C := by
    filter_upwards [hμ] with w hw z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨ha0, ha1, hb0, hb1⟩ := unit_ratio_pos_lt_one' hw
    obtain ⟨_, _, hc_min, hc_max⟩ := ratio_bounds_of_pos' hγ hw
    have hm_pos : 0 < min γ 1 := lt_min hγ zero_lt_one
    have hc0 : 0 < γ * (1 + w) / (1 + γ * w) := lt_of_lt_of_le hm_pos hc_min
    have hst : ε ≤ (z.1 + z.2.1).re := by
      have h1 : |(z.1 - z₀.1).re| ≤ ‖z - z₀‖ :=
        (Complex.abs_re_le_norm _).trans (norm_fst_le (z - z₀))
      have h2 : |(z.2.1 - z₀.2.1).re| ≤ ‖z - z₀‖ :=
        (Complex.abs_re_le_norm _).trans ((norm_fst_le (z.2 - z₀.2)).trans (norm_snd_le (z - z₀)))
      have hε1 : ε ≤ (z₀.1 + z₀.2.1).re / 2 := min_le_left _ _
      simp only [Complex.add_re, Complex.sub_re] at h1 h2 hε1 ⊢
      dsimp only [r] at hz
      linarith [abs_le.mp h1, abs_le.mp h2]
    have hσ : ε ≤ z.2.2.re := by
      have h3 : |(z.2.2 - z₀.2.2).re| ≤ ‖z - z₀‖ :=
        (Complex.abs_re_le_norm _).trans ((norm_snd_le (z.2 - z₀.2)).trans (norm_snd_le (z - z₀)))
      have hε2 : ε ≤ z₀.2.2.re / 2 := min_le_right _ _
      simp only [Complex.sub_re] at h3
      dsimp only [r] at hz
      linarith [abs_le.mp h3]
    have hθ : |z.2.1.re| ≤ M := by
      have hd : ‖z.2.1 - z₀.2.1‖ ≤ r :=
        ((norm_fst_le (z.2 - z₀.2)).trans (norm_snd_le (z - z₀))).trans hz.le
      calc
        |z.2.1.re| ≤ ‖z.2.1‖ := Complex.abs_re_le_norm z.2.1
        _ = ‖z₀.2.1 + (z.2.1 - z₀.2.1)‖ := by ring_nf
        _ ≤ ‖z₀.2.1‖ + ‖z.2.1 - z₀.2.1‖ := norm_add_le _ _
        _ ≤ M := by dsimp only [M]; linarith
    have hF_le : ‖F z w‖ ≤ H₀ * (w / (1 + w)) ^ ε * (1 / (1 + w)) ^ ε :=
      norm_complex_kernel_le hγ hw hst hσ hθ
    have haε_le1 : (w / (1 + w)) ^ ε ≤ 1 := Real.rpow_le_one ha0.le ha1.le hε.le
    have hbε_le1 : (1 / (1 + w)) ^ ε ≤ 1 := Real.rpow_le_one hb0.le hb1.le hε.le
    have _haε_nn : 0 ≤ (w / (1 + w)) ^ ε := Real.rpow_nonneg ha0.le _
    have _hbε_nn : 0 ≤ (1 / (1 + w)) ^ ε := Real.rpow_nonneg hb0.le _
    have _hH₀_nn : 0 ≤ H₀ := le_trans (Real.rpow_nonneg hm_pos.le _) (le_max_left _ _)
    have hterm1 : ‖F z w‖ * |Real.log (w / (1 + w))| ≤ H₀ * ε⁻¹ := by
      calc
        ‖F z w‖ * |Real.log (w / (1 + w))|
          ≤ (H₀ * (w / (1 + w)) ^ ε * (1 / (1 + w)) ^ ε) * |Real.log (w / (1 + w))| := by
            gcongr
        _ ≤ (H₀ * (w / (1 + w)) ^ ε * 1) * |Real.log (w / (1 + w))| := by gcongr
        _ = H₀ * ((w / (1 + w)) ^ ε * |Real.log (w / (1 + w))|) := by ring
        _ ≤ H₀ * ε⁻¹ := by gcongr; exact rpow_mul_abs_log_le ha0 ha1 hε
    have hterm3 : ‖F z w‖ * |Real.log (1 / (1 + w))| ≤ H₀ * ε⁻¹ := by
      calc
        ‖F z w‖ * |Real.log (1 / (1 + w))|
          ≤ (H₀ * (w / (1 + w)) ^ ε * (1 / (1 + w)) ^ ε) * |Real.log (1 / (1 + w))| := by
            gcongr
        _ ≤ (H₀ * 1 * (1 / (1 + w)) ^ ε) * |Real.log (1 / (1 + w))| := by gcongr
        _ = H₀ * ((1 / (1 + w)) ^ ε * |Real.log (1 / (1 + w))|) := by ring
        _ ≤ H₀ * ε⁻¹ := by gcongr; exact rpow_mul_abs_log_le hb0 hb1 hε
    have hlog_h : |Real.log (γ * (1 + w) / (1 + γ * w))| ≤ L₀ := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · calc
          -L₀ ≤ -|Real.log (min γ 1)| := neg_le_neg (le_max_left _ _)
          _ ≤ Real.log (min γ 1) := neg_abs_le _
          _ ≤ Real.log (γ * (1 + w) / (1 + γ * w)) := Real.log_le_log hm_pos hc_min
      · calc
          Real.log (γ * (1 + w) / (1 + γ * w))
            ≤ Real.log (max γ 1) := Real.log_le_log hc0 hc_max
          _ ≤ |Real.log (max γ 1)| := le_abs_self _
          _ ≤ L₀ := le_max_right _ _
    have hfac : γ * w / (1 + γ * w) = (w / (1 + w)) * (γ * (1 + w) / (1 + γ * w)) := by
      field_simp [(show 1 + w ≠ 0 by linarith)]
    have hlog_b : |Real.log (γ * w / (1 + γ * w))| ≤ |Real.log (w / (1 + w))| + L₀ := by
      rw [hfac, Real.log_mul ha0.ne' hc0.ne']
      exact (abs_add_le _ _).trans (add_le_add le_rfl hlog_h)
    have hF_le_H₀ : ‖F z w‖ ≤ H₀ := by
      calc
        ‖F z w‖ ≤ H₀ * (w / (1 + w)) ^ ε * (1 / (1 + w)) ^ ε := hF_le
        _ ≤ H₀ * 1 * 1 := by gcongr
        _ = H₀ := by ring
    have hterm2 : ‖F z w‖ * |Real.log (γ * w / (1 + γ * w))| ≤ H₀ * ε⁻¹ + H₀ * L₀ := by
      calc
        ‖F z w‖ * |Real.log (γ * w / (1 + γ * w))|
          ≤ ‖F z w‖ * (|Real.log (w / (1 + w))| + L₀) := by gcongr
        _ = ‖F z w‖ * |Real.log (w / (1 + w))| + ‖F z w‖ * L₀ := mul_add _ _ _
        _ ≤ H₀ * ε⁻¹ + H₀ * L₀ := add_le_add hterm1 (mul_le_mul_of_nonneg_right hF_le_H₀
            (le_trans (abs_nonneg _) (le_max_left _ _)))
    calc
      ‖F' z w‖
        ≤ ‖(F z w * (Real.log (w / (1 + w)) : ℂ)) • p₁ +
              (F z w * (Real.log (γ * w / (1 + γ * w)) : ℂ)) • p₂‖ +
            ‖(F z w * (Real.log (1 / (1 + w)) : ℂ)) • p₃‖ := norm_add_le _ _
      _ ≤ ‖(F z w * (Real.log (w / (1 + w)) : ℂ)) • p₁‖ +
            ‖(F z w * (Real.log (γ * w / (1 + γ * w)) : ℂ)) • p₂‖ +
            ‖(F z w * (Real.log (1 / (1 + w)) : ℂ)) • p₃‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖F z w‖ * |Real.log (w / (1 + w))| * ‖p₁‖ +
            ‖F z w‖ * |Real.log (γ * w / (1 + γ * w))| * ‖p₂‖ +
            ‖F z w‖ * |Real.log (1 / (1 + w))| * ‖p₃‖ := by
          simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖F z w‖ * |Real.log (w / (1 + w))| * 1 +
            ‖F z w‖ * |Real.log (γ * w / (1 + γ * w))| * 1 +
            ‖F z w‖ * |Real.log (1 / (1 + w))| * 1 := by gcongr
      _ = ‖F z w‖ * |Real.log (w / (1 + w))| +
            ‖F z w‖ * |Real.log (γ * w / (1 + γ * w))| +
            ‖F z w‖ * |Real.log (1 / (1 + w))| := by ring
      _ ≤ C := by dsimp only [C]; linarith
  have h_diff : ∀ᵐ w ∂μ, ∀ z ∈ Metric.ball z₀ r, HasFDerivAt (F · w) (F' z w) z := by
    filter_upwards [hμ] with w hw z _
    obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one' hw
    obtain ⟨hgw0, _, _, _⟩ := ratio_bounds_of_pos' hγ hw
    have haC : ((w / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have hgwC : ((γ * w / (1 + γ * w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgw0.ne'
    have hbC : ((1 / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
    have h1 := (p₁.hasFDerivAt (x := z)).const_cpow (Or.inl haC)
    have h2 := (p₂.hasFDerivAt (x := z)).const_cpow (Or.inl hgwC)
    have h3 := (p₃.hasFDerivAt (x := z)).const_cpow (Or.inl hbC)
    refine ((h1.mul h2).mul h3).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hlog1 : Complex.log ((w / (1 + w) : ℝ) : ℂ) = (Real.log (w / (1 + w)) : ℂ) :=
      (Complex.ofReal_log ha0.le).symm
    have hlog2 : Complex.log ((γ * w / (1 + γ * w) : ℝ) : ℂ) =
        (Real.log (γ * w / (1 + γ * w)) : ℂ) := (Complex.ofReal_log hgw0.le).symm
    have hlog3 : Complex.log ((1 / (1 + w) : ℝ) : ℂ) = (Real.log (1 / (1 + w)) : ℂ) :=
      (Complex.ofReal_log hb0.le).symm
    have hp1z : p₁ z = z.1 := rfl
    have hp2z : p₂ z = z.2.1 := rfl
    have hp3z : p₃ z = z.2.2 := rfl
    simp only [F, F', Pi.mul_apply, hlog1, hlog2, hlog3, hp1z, hp2z, hp3z,
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff
  exact hd.differentiableAt.differentiableWithinAt

/-- Complex analyticity of `(s, θ, σ) ↦ complexHypergeomLaplace μ γ s θ σ` on
`laplaceAnalyticDomain` for any finite measure concentrated on `(0, ∞)` and `0 < γ`. -/
theorem analyticOnNhd_complexHypergeomLaplace {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      laplaceAnalyticDomain :=
  (differentiableOn_complexHypergeomLaplace hμ hγ).analyticOnNhd_of_finiteDimensional
    isOpen_laplaceAnalyticDomain

/-- Complex differentiability of `(s, θ, σ) ↦ complexHypergeomLaplace μ γ s θ σ` on
`laplaceJointDomain`. -/
theorem differentiableOn_complexHypergeomLaplace_joint {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      laplaceJointDomain :=
  (differentiableOn_complexHypergeomLaplace hμ hγ).mono
    laplaceJointDomain_subset_laplaceAnalyticDomain

/-- Complex analyticity of `(s, θ, σ) ↦ complexHypergeomLaplace μ γ s θ σ` on
`laplaceJointDomain`. -/
theorem analyticOnNhd_complexHypergeomLaplace_joint {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × ℂ ↦ complexHypergeomLaplace μ γ z.1 z.2.1 z.2.2)
      laplaceJointDomain :=
  (analyticOnNhd_complexHypergeomLaplace hμ hγ).mono
    laplaceJointDomain_subset_laplaceAnalyticDomain

end Analyticity

end ProbabilityTheory

end
