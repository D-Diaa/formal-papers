module

public import PaperLib.Statistics.GeneralizedLinear.Core.LogisticPoissonDeviance
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Legendre-Bregman Deviance and Canonical-Link MLE Coercivity

This module develops convex duality, Legendre-Bregman divergences, and maximum likelihood
coercivity and uniqueness for canonical-link exponential-dispersion generalized linear models
(GLMs):

1. **Legendre-Fenchel Conjugate and Legendre-Bregman Deviance**: defines `cumulantConjugate`,
   `cumulantLegendreReal`, and `legendreBregmanDiv`, proves the attainment formula at interior
   mean parameters, `(b^*)'(μ(η)) = η` and `(b^*)''(μ(η)) = 1 / V(η)`, strict convexity of
   `b^*`, `D_b`, and `D_{b^*}`, exact equivalence between GLM deviance and Legendre-Bregman
   divergence, and closed forms for Gaussian, Bernoulli-logistic, and Poisson GLMs
   (`glmCumulantBregmanDeviance_strictConvex`).
2. **Coercivity and Interior Existence/Uniqueness of the Canonical-Link MLE**: establishes the
   Wedderburn / Barndorff-Nielsen interior criterion for general `CanonicalGLM` with linear
   coercivity, `Filter.cocompact` divergence, existence and uniqueness, and instantiations for
   Gaussian, Bernoulli-logistic (Albert-Anderson), and Poisson GLMs
   (`canonicalLink_mle_unique_coercive`).

## References

* P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  doi:10.1007/978-1-4899-3242-6.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Now Publishers, 2007, doi:10.1561/9781601981851.
* R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press, 1970,
  doi:10.1515/9781400873173.
* R. W. M. Wedderburn, *On the Existence and Uniqueness of the Maximum Likelihood Estimates for
  Certain Generalized Linear Models*, Biometrika (1976), doi:10.1093/biomet/63.1.27.
* A. Albert and J. A. Anderson, *On the Existence of Maximum Likelihood Estimates in Logistic
  Regression Models*, Biometrika (1984), doi:10.1093/biomet/71.1.1.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace PaperLib.Statistics.GeneralizedLinear

open Matrix Filter
open scoped Topology

/-! ### Section 1: Canonical Cumulant Conjugate and Legendre-Bregman Deviance -/

/-- The Legendre-Fenchel conjugate $b^*(y) = \sup_{\eta \in \mathbb{R}} (\eta y - b(\eta))$
of a canonical GLM's log-partition function, valued in `EReal`. -/
def cumulantConjugate (m : CanonicalGLM) (y : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun η ↦ (m.logPartition η : EReal)) y

/-- Defining equation for `cumulantConjugate`. -/
theorem cumulantConjugate_def (m : CanonicalGLM) (y : ℝ) :
    cumulantConjugate m y =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun η ↦ (m.logPartition η : EReal)) y := by
  rfl

/-- Supremum characterization of `cumulantConjugate`. -/
theorem cumulantConjugate_apply (m : CanonicalGLM) (y : ℝ) :
    cumulantConjugate m y =
      ⨆ η : ℝ, (((η * y : ℝ) : EReal) - (m.logPartition η : EReal)) := by
  rw [cumulantConjugate_def, TauCeti.fenchelConjugate_apply]; rfl

/-- Every natural parameter $\eta$ bounds `cumulantConjugate m y` from below. -/
theorem sub_le_cumulantConjugate (m : CanonicalGLM) (η y : ℝ) :
    ((η * y - m.logPartition η : ℝ) : EReal) ≤ cumulantConjugate m y := by
  have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun t ↦ (m.logPartition t : EReal)) η y
  simpa only [cumulantConjugate_def, LinearMap.mul_apply', ← EReal.coe_sub] using h

/-- `cumulantConjugate m y` is never `⊥`. -/
theorem cumulantConjugate_ne_bot (m : CanonicalGLM) (y : ℝ) : cumulantConjugate m y ≠ ⊥ := by
  rw [cumulantConjugate_def]
  exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
    (f := fun η ↦ (m.logPartition η : EReal)) (x := (0 : ℝ)) (EReal.coe_ne_top _) y

/-- Fenchel-Young inequality for `cumulantConjugate` in `EReal`. -/
theorem fenchelYoung_cumulantConjugate (m : CanonicalGLM) (η y : ℝ) :
    ((η * y : ℝ) : EReal) ≤ (m.logPartition η : EReal) + cumulantConjugate m y := by
  rw [cumulantConjugate_def]
  simpa only [LinearMap.mul_apply'] using TauCeti.le_add_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (f := fun t ↦ (m.logPartition t : EReal)) (x := η) (y := y) (EReal.coe_ne_bot _)
    (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
      (f := fun t ↦ (m.logPartition t : EReal)) (x := (0 : ℝ)) (EReal.coe_ne_top _) y)

/-- The real-valued Legendre conjugate $b^*(y) \in \mathbb{R}$. -/
def cumulantLegendreReal (m : CanonicalGLM) (y : ℝ) : ℝ :=
  (cumulantConjugate m y).toReal

/-- Defining equation for `cumulantLegendreReal`. -/
theorem cumulantLegendreReal_def (m : CanonicalGLM) (y : ℝ) :
    cumulantLegendreReal m y = (cumulantConjugate m y).toReal := by rfl

/-- Evaluation of `cumulantLegendreReal`. -/
@[grind =]
theorem cumulantLegendreReal_apply (m : CanonicalGLM) (y : ℝ) :
    cumulantLegendreReal m y = (cumulantConjugate m y).toReal := by rfl

/-- Whenever $\mu(\tilde{\theta}) = y$, the supremum defining `cumulantConjugate m y` is attained
at $\tilde{\theta}$, yielding $b^*(y) = y \tilde{\theta} - b(\tilde{\theta})$ in `EReal`. -/
theorem cumulantConjugate_eq_coe_of_meanFn_eq (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) :
    cumulantConjugate m y = ((y * θTilde - m.logPartition θTilde : ℝ) : EReal) := by
  apply le_antisymm
  · rw [cumulantConjugate_def]
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ)
      (f := fun η ↦ (m.logPartition η : EReal)) fun η ↦ ?_
    simp only [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hb := bregmanDiv_nonneg m η θTilde
    rw [CanonicalGLM.bregmanDiv_def, hθ] at hb
    linarith
  · simpa only [mul_comm θTilde y] using sub_le_cumulantConjugate m θTilde y

/-- Whenever $\mu(\tilde{\theta}) = y$,
`cumulantLegendreReal m y = y * θTilde - m.logPartition θTilde`. -/
theorem cumulantLegendreReal_eq_of_meanFn_eq (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) :
    cumulantLegendreReal m y = y * θTilde - m.logPartition θTilde := by
  rw [cumulantLegendreReal_def, cumulantConjugate_eq_coe_of_meanFn_eq m hθ, EReal.toReal_coe]

/-- Real Fenchel-Young inequality $\eta y \le b(\eta) + b^*(y)$ whenever $b^*(y) \ne \top$. -/
theorem fenchelYoung_cumulantLegendreReal (m : CanonicalGLM) {η y : ℝ}
    (hfin : cumulantConjugate m y ≠ ⊤) :
    η * y ≤ m.logPartition η + cumulantLegendreReal m y := by
  rw [cumulantConjugate_def] at hfin
  rw [cumulantLegendreReal_def, cumulantConjugate_def]
  simpa only [LinearMap.mul_apply', EReal.toReal_coe] using
    TauCeti.le_toReal_add_toReal_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (f := fun t ↦ (m.logPartition t : EReal)) (x := η) (y := y) (EReal.coe_ne_top _) hfin

/-- The Legendre-Bregman divergence
$D_{b^*}(y, \mu_0) = b^*(y) - b^*(\mu_0) - \eta_0 (y - \mu_0)$. -/
def legendreBregmanDiv (m : CanonicalGLM) (y μ₀ η₀ : ℝ) : ℝ :=
  cumulantLegendreReal m y - cumulantLegendreReal m μ₀ - η₀ * (y - μ₀)

/-- Defining equation for `legendreBregmanDiv`. -/
theorem legendreBregmanDiv_def (m : CanonicalGLM) (y μ₀ η₀ : ℝ) :
    legendreBregmanDiv m y μ₀ η₀ =
      cumulantLegendreReal m y - cumulantLegendreReal m μ₀ - η₀ * (y - μ₀) := by rfl

/-- Evaluation of `legendreBregmanDiv`. -/
@[grind =]
theorem legendreBregmanDiv_apply (m : CanonicalGLM) (y μ₀ η₀ : ℝ) :
    legendreBregmanDiv m y μ₀ η₀ =
      cumulantLegendreReal m y - cumulantLegendreReal m μ₀ - η₀ * (y - μ₀) := by rfl

/-- The Legendre-Bregman divergence vanishes on the diagonal $y = \mu_0$. -/
@[simp]
theorem legendreBregmanDiv_self (m : CanonicalGLM) (μ₀ η₀ : ℝ) :
    legendreBregmanDiv m μ₀ μ₀ η₀ = 0 := by rw [legendreBregmanDiv_def]; ring

/-- Identification `legendreBregmanDiv m y (m.meanFn η) η = m.bregmanDiv η θTilde` when
$\mu(\tilde{\theta}) = y$. -/
theorem legendreBregmanDiv_eq_bregmanDiv (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    legendreBregmanDiv m y (m.meanFn η) η = m.bregmanDiv η θTilde := by
  rw [legendreBregmanDiv_def, cumulantLegendreReal_eq_of_meanFn_eq m hθ,
    cumulantLegendreReal_eq_of_meanFn_eq m (rfl : m.meanFn η = m.meanFn η),
    CanonicalGLM.bregmanDiv_def, hθ]; ring

/-- Unit deviance equals twice the Legendre-Bregman divergence. -/
theorem unitDeviance_eq_two_legendreBregmanDiv (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    m.unitDeviance y θTilde η = 2 * legendreBregmanDiv m y (m.meanFn η) η := by
  rw [unitDeviance_eq_two_bregmanDiv m hθ η, legendreBregmanDiv_eq_bregmanDiv m hθ η]

/-- Scaled unit deviance equals twice the scaled Legendre-Bregman divergence. -/
theorem scaledUnitDeviance_eq_two_legendreBregmanDiv (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    m.dispersion⁻¹ * m.unitDeviance y θTilde η =
      2 * m.dispersion⁻¹ * legendreBregmanDiv m y (m.meanFn η) η := by
  rw [unitDeviance_eq_two_legendreBregmanDiv m hθ η]; ring

/-- Total GLM deviance equals twice the sum of Legendre-Bregman divergences. -/
theorem glmDeviance_eq_two_legendreBregmanSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    m.glmDeviance X y θTilde β =
      2 * ∑ i : ι, legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ β) i)) ((X *ᵥ β) i) := by
  rw [CanonicalGLM.glmDeviance_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ unitDeviance_eq_two_legendreBregmanDiv m (hθ i) _

/-- Scaled GLM deviance equals twice the scaled sum of Legendre-Bregman divergences. -/
theorem scaledGlmDeviance_eq_two_legendreBregmanSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    m.scaledGlmDeviance X y θTilde β =
      2 * m.dispersion⁻¹ *
        ∑ i : ι, legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ β) i)) ((X *ᵥ β) i) := by
  rw [CanonicalGLM.scaledGlmDeviance_def, glmDeviance_eq_two_legendreBregmanSum m X y θTilde hθ β]
  ring

/-- Under $V > 0$, $D_b(\eta_1, \eta_2) > 0$ for distinct $\eta_1 \ne \eta_2$. -/
theorem bregmanDiv_pos_of_ne (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    {η₁ η₂ : ℝ} (hne : η₁ ≠ η₂) : 0 < m.bregmanDiv η₁ η₂ := by
  rw [CanonicalGLM.bregmanDiv_def]
  have hsm := strictMono_meanFn m hvar
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope m.logPartition m.meanFn hlt
      (continuous_logPartition m).continuousOn (fun x _ ↦ hasDerivAt_logPartition m x)
    have hd := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hs.symm
    linarith [mul_pos (sub_pos.mpr (hsm hξ.2)) (sub_pos.mpr hlt)]
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope m.logPartition m.meanFn hgt
      (continuous_logPartition m).continuousOn (fun x _ ↦ hasDerivAt_logPartition m x)
    have hd := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hs.symm
    linarith [mul_pos (sub_pos.mpr (hsm hξ.1)) (sub_pos.mpr hgt)]

/-- Under $V > 0$, $D_b(\eta_1, \eta_2) = 0 \iff \eta_1 = \eta_2$. -/
theorem bregmanDiv_eq_zero_iff (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (η₁ η₂ : ℝ) : m.bregmanDiv η₁ η₂ = 0 ↔ η₁ = η₂ :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (bregmanDiv_pos_of_ne m hvar hne).ne' h0, fun h ↦ by simp [h]⟩

/-- Under $V > 0$, $\eta \mapsto D_b(\eta, \eta_0)$ is strictly convex. -/
theorem strictConvexOn_bregmanDiv_left (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (η₀ : ℝ) : StrictConvexOn ℝ Set.univ (fun η ↦ m.bregmanDiv η η₀) := by
  refine ⟨convex_univ, fun η₁ _ η₂ _ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_logPartition m hvar).2 (Set.mem_univ η₁) (Set.mem_univ η₂) hne
    ha hb hab
  simp only [CanonicalGLM.bregmanDiv_def, smul_eq_mul] at hsc ⊢
  have haff : (a * η₁ + b * η₂) - η₀ = a * (η₁ - η₀) + b * (η₂ - η₀) := by
    calc (a * η₁ + b * η₂) - η₀ = (a * η₁ + b * η₂) - (a + b) * η₀ := by rw [hab, one_mul]
      _ = a * (η₁ - η₀) + b * (η₂ - η₀) := by ring
  have hconst : (a + b) * m.logPartition η₀ = m.logPartition η₀ := by rw [hab, one_mul]
  rw [haff]; linarith

private lemma cumulantLegendreReal_local_window (m : CanonicalGLM) {η₀ : ℝ}
    (hvar : 0 < m.varFn η₀) :
    ∃ δ > 0, Set.Ioo (m.meanFn (η₀ - δ)) (m.meanFn (η₀ + δ)) ∈ 𝓝 (m.meanFn η₀) ∧
      (∀ t ∈ Set.Ioo (η₀ - δ) (η₀ + δ), 0 < m.varFn t) ∧
      (∀ y ∈ Set.Ioo (m.meanFn (η₀ - δ)) (m.meanFn (η₀ + δ)),
        ∃ θ ∈ Set.Ioo (η₀ - δ) (η₀ + δ), m.meanFn θ = y) ∧
      (∀ y₁ ∈ Set.Ioo (m.meanFn (η₀ - δ)) (m.meanFn (η₀ + δ)),
        ∀ y₂ ∈ Set.Ioo (m.meanFn (η₀ - δ)) (m.meanFn (η₀ + δ)),
        ∀ θ₁ ∈ Set.Icc (η₀ - δ) (η₀ + δ), ∀ θ₂ ∈ Set.Icc (η₀ - δ) (η₀ + δ),
        m.meanFn θ₁ = y₁ → m.meanFn θ₂ = y₂ →
        |cumulantLegendreReal m y₁ - cumulantLegendreReal m y₂ - θ₂ * (y₁ - y₂)| ≤
          (2 / m.varFn η₀) * |y₁ - y₂| ^ 2 ∧ |θ₁ - θ₂| ≤ (2 / m.varFn η₀) * |y₁ - y₂|) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_varFn m).continuousAt (x := η₀)) (m.varFn η₀ / 2) (half_pos hvar)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hlb : ∀ t ∈ Set.Icc (η₀ - δ) (η₀ + δ), m.varFn η₀ / 2 ≤ m.varFn t := fun t ht ↦ by
    dsimp only [δ] at ht
    have hv := hball (x := t) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hδ₀], by linarith [ht.2, hδ₀]⟩)
    rw [Real.dist_eq, abs_lt] at hv; linarith
  have hwin : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc (η₀ - δ) (η₀ + δ) → t₂ ∈ Set.Icc (η₀ - δ) (η₀ + δ) →
      t₁ ≤ t₂ → (m.varFn η₀ / 2) * (t₂ - t₁) ≤ m.meanFn t₂ - m.meanFn t₁ := by
    intro t₁ t₂ ht₁ ht₂ hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope m.meanFn m.varFn hlt
      (continuous_meanFn m).continuousOn (fun x _ ↦ hasDerivAt_meanFn m x)
    rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hs.symm]
    exact mul_le_mul_of_nonneg_right (hlb ξ ⟨le_trans ht₁.1 hξ.1.le, le_trans hξ.2.le ht₂.2⟩)
      (sub_pos.mpr hlt).le
  have hw1 : m.meanFn (η₀ - δ) < m.meanFn η₀ := by
    have h := hwin (η₀ - δ) η₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith [mul_pos (half_pos hvar) (by linarith : 0 < η₀ - (η₀ - δ))]
  have hw2 : m.meanFn η₀ < m.meanFn (η₀ + δ) := by
    have h := hwin η₀ (η₀ + δ) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [mul_pos (half_pos hvar) (by linarith : 0 < η₀ + δ - η₀)]
  refine ⟨δ, hδ, Ioo_mem_nhds hw1 hw2,
    fun t ht ↦ lt_of_lt_of_le (half_pos hvar) (hlb t (Set.Ioo_subset_Icc_self ht)),
    fun y hy ↦ ?_, fun y₁ _ y₂ _ θ₁ hθ₁ θ₂ hθ₂ h1 h2 ↦ ?_⟩
  · obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc (by linarith : η₀ - δ ≤ η₀ + δ)
      (continuous_meanFn m).continuousOn ⟨hy.1.le, hy.2.le⟩
    exact ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 fun h ↦ by subst h; rw [hθ_eq] at hy; exact hy.1.ne' rfl,
      lt_of_le_of_ne hθ_mem.2 fun h ↦ by subst h; rw [hθ_eq] at hy; exact hy.2.ne rfl⟩, hθ_eq⟩
  · have hθ_dist : |θ₁ - θ₂| ≤ (2 / m.varFn η₀) * |y₁ - y₂| := by
      have hpos : 0 < m.varFn η₀ / 2 := half_pos hvar
      rcases le_total θ₁ θ₂ with hle | hle
      · have hw := hwin θ₁ θ₂ hθ₁ hθ₂ hle; rw [h1, h2] at hw
        have hy_le : y₁ ≤ y₂ := by linarith [mul_nonneg hpos.le (sub_nonneg.mpr hle)]
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hy_le)]
        calc -(θ₁ - θ₂) = θ₂ - θ₁ := by ring
          _ ≤ (y₂ - y₁) / (m.varFn η₀ / 2) := (le_div_iff₀' hpos).mpr hw
          _ = (2 / m.varFn η₀) * -(y₁ - y₂) := by field_simp; ring
      · have hw := hwin θ₂ θ₁ hθ₂ hθ₁ hle; rw [h1, h2] at hw
        have hy_le : y₂ ≤ y₁ := by linarith [mul_nonneg hpos.le (sub_nonneg.mpr hle)]
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hy_le)]
        calc θ₁ - θ₂ ≤ (y₁ - y₂) / (m.varFn η₀ / 2) := (le_div_iff₀' hpos).mpr hw
          _ = (2 / m.varFn η₀) * (y₁ - y₂) := by field_simp
    have hsand1 :
        0 ≤ cumulantLegendreReal m y₁ - cumulantLegendreReal m y₂ - θ₂ * (y₁ - y₂) := by
      rw [cumulantLegendreReal_eq_of_meanFn_eq m h1, cumulantLegendreReal_eq_of_meanFn_eq m h2]
      have hb := bregmanDiv_nonneg m θ₂ θ₁; rw [CanonicalGLM.bregmanDiv_def, h1] at hb; linarith
    have hsand2 : cumulantLegendreReal m y₁ - cumulantLegendreReal m y₂ - θ₂ * (y₁ - y₂) ≤
        (y₁ - y₂) * (θ₁ - θ₂) := by
      rw [cumulantLegendreReal_eq_of_meanFn_eq m h1, cumulantLegendreReal_eq_of_meanFn_eq m h2]
      have hb := bregmanDiv_nonneg m θ₁ θ₂; rw [CanonicalGLM.bregmanDiv_def, h2] at hb; linarith
    have habs : |cumulantLegendreReal m y₁ - cumulantLegendreReal m y₂ - θ₂ * (y₁ - y₂)| ≤
        |y₁ - y₂| * |θ₁ - θ₂| := by
      rw [abs_of_nonneg hsand1]
      exact hsand2.trans ((le_abs_self _).trans (abs_mul (y₁ - y₂) (θ₁ - θ₂)).le)
    refine ⟨?_, hθ_dist⟩
    calc |cumulantLegendreReal m y₁ - cumulantLegendreReal m y₂ - θ₂ * (y₁ - y₂)|
        ≤ |y₁ - y₂| * |θ₁ - θ₂| := habs
      _ ≤ |y₁ - y₂| * ((2 / m.varFn η₀) * |y₁ - y₂|) :=
            mul_le_mul_of_nonneg_left hθ_dist (abs_nonneg _)
      _ = (2 / m.varFn η₀) * |y₁ - y₂| ^ 2 := by ring

/-- Inverse-function first derivative: whenever $0 < V(\eta_0)$, $(b^*)'(\mu(\eta_0)) = \eta_0$. -/
theorem hasDerivAt_cumulantLegendreReal (m : CanonicalGLM) {η₀ : ℝ} (hvar : 0 < m.varFn η₀) :
    HasDerivAt (cumulantLegendreReal m) η₀ (m.meanFn η₀) := by
  obtain ⟨δ, _, hU, _, hsurj, hquad⟩ := cumulantLegendreReal_local_window m hvar
  set μ₀ : ℝ := m.meanFn η₀; set C : ℝ := 2 / m.varFn η₀
  have hC : 0 < C := by dsimp [C]; positivity
  rw [hasDerivAt_iff_tendsto]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hU, Metric.ball_mem_nhds μ₀ (div_pos hε hC)] with y hyU hyb
  rw [Real.dist_eq, sub_zero, smul_eq_mul]
  by_cases hy0 : y = μ₀
  · subst hy0; simpa using hε
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hsurj y hyU
  have hq := (hquad y hyU μ₀ (mem_of_mem_nhds hU) θ (Set.Ioo_subset_Icc_self hθ_mem)
    η₀ ⟨by linarith, by linarith⟩ hθ_eq rfl).1
  have hnorm_pos : 0 < |y - μ₀| := abs_pos.mpr (sub_ne_zero.mpr hy0)
  have hdiv : |y - μ₀|⁻¹ * |cumulantLegendreReal m y - cumulantLegendreReal m μ₀ -
      (y - μ₀) * η₀| ≤ C * |y - μ₀| := by
    rw [mul_comm (y - μ₀) η₀]
    calc |y - μ₀|⁻¹ * |cumulantLegendreReal m y - cumulantLegendreReal m μ₀ - η₀ * (y - μ₀)|
        ≤ |y - μ₀|⁻¹ * (C * |y - μ₀| ^ 2) :=
          mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hnorm_pos.le)
      _ = C * |y - μ₀| := by field_simp [hnorm_pos.ne']
  rw [Metric.mem_ball, Real.dist_eq] at hyb
  have hlt : C * |y - μ₀| < ε := by
    calc C * |y - μ₀| < C * (ε / C) := mul_lt_mul_of_pos_left hyb hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  exact hdiv.trans_lt hlt

/-- Value of `deriv (cumulantLegendreReal m)` at $\mu(\eta_0)$ whenever $0 < V(\eta_0)$. -/
theorem deriv_cumulantLegendreReal (m : CanonicalGLM) {η₀ : ℝ} (hvar : 0 < m.varFn η₀) :
    deriv (cumulantLegendreReal m) (m.meanFn η₀) = η₀ :=
  (hasDerivAt_cumulantLegendreReal m hvar).deriv

/-- Derivative formula for `legendreBregmanDiv` when $0 < V(\eta_0)$. -/
theorem legendreBregmanDiv_eq_deriv_bregmanDiv (m : CanonicalGLM) (y : ℝ) {η₀ : ℝ}
    (hvar : 0 < m.varFn η₀) :
    legendreBregmanDiv m y (m.meanFn η₀) η₀ =
      cumulantLegendreReal m y - cumulantLegendreReal m (m.meanFn η₀) -
        deriv (cumulantLegendreReal m) (m.meanFn η₀) * (y - m.meanFn η₀) := by
  rw [legendreBregmanDiv_def, deriv_cumulantLegendreReal m hvar]

/-- Inverse-function second derivative: whenever $0 < V(\eta_0)$,
$(b^*)''(\mu(\eta_0)) = 1 / V(\eta_0)$. -/
theorem hasDerivAt_deriv_cumulantLegendreReal (m : CanonicalGLM) {η₀ : ℝ}
    (hvar : 0 < m.varFn η₀) :
    HasDerivAt (deriv (cumulantLegendreReal m)) (m.varFn η₀)⁻¹ (m.meanFn η₀) := by
  obtain ⟨δ, _, hU, hvarU, hsurj, hquad⟩ := cumulantLegendreReal_local_window m hvar
  set μ₀ : ℝ := m.meanFn η₀; set C : ℝ := 2 / m.varFn η₀
  have hC : 0 < C := by dsimp [C]; positivity
  have hfg : ∀ᶠ y in 𝓝 μ₀, m.meanFn (deriv (cumulantLegendreReal m) y) = y := by
    filter_upwards [hU] with y hy
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hsurj y hy
    rw [← hθ_eq, deriv_cumulantLegendreReal m (hvarU θ hθ_mem)]
  have hcont : ContinuousAt (deriv (cumulantLegendreReal m)) μ₀ := by
    rw [ContinuousAt]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hU, Metric.ball_mem_nhds μ₀ (div_pos hε hC)] with y hyU hyb
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hsurj y hyU
    have hdy : deriv (cumulantLegendreReal m) y = θ := by
      rw [← hθ_eq]; exact deriv_cumulantLegendreReal m (hvarU θ hθ_mem)
    rw [hdy, deriv_cumulantLegendreReal m hvar, Real.dist_eq]
    have hle := (hquad y hyU μ₀ (mem_of_mem_nhds hU) θ (Set.Ioo_subset_Icc_self hθ_mem)
      η₀ ⟨by linarith, by linarith⟩ hθ_eq rfl).2
    rw [Metric.mem_ball, Real.dist_eq] at hyb
    calc |θ - η₀| ≤ C * |y - μ₀| := hle
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hyb hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have hf : HasDerivAt m.meanFn (m.varFn η₀) (deriv (cumulantLegendreReal m) μ₀) := by
    rw [deriv_cumulantLegendreReal m hvar]; exact hasDerivAt_meanFn m η₀
  exact HasDerivAt.of_local_left_inverse hcont hf hvar.ne' hfg

/-- Convexity of the mean-parameter range `Set.range m.meanFn`. -/
theorem convex_range_meanFn (m : CanonicalGLM) : Convex ℝ (Set.range m.meanFn) := by
  rw [← Set.image_univ]
  exact (isPreconnected_univ.image m.meanFn (continuous_meanFn m).continuousOn).convex

/-- Strict convexity of $b^*$ on $\mathrm{range}(\mu)$ whenever $V(\eta) > 0$. -/
theorem strictConvexOn_cumulantLegendreReal (m : CanonicalGLM)
    (hvar : ∀ η : ℝ, 0 < m.varFn η) :
    StrictConvexOn ℝ (Set.range m.meanFn) (cumulantLegendreReal m) := by
  refine ⟨convex_range_meanFn m, ?_⟩
  rintro _ ⟨η₁, rfl⟩ _ ⟨η₂, rfl⟩ hne a b ha hb hab
  obtain ⟨η, hη⟩ := (convex_range_meanFn m) ⟨η₁, rfl⟩ ⟨η₂, rfl⟩ ha.le hb.le hab
  simp only [smul_eq_mul] at hη ⊢
  rw [← hη,
    cumulantLegendreReal_eq_of_meanFn_eq m (rfl : m.meanFn η = m.meanFn η),
    cumulantLegendreReal_eq_of_meanFn_eq m (rfl : m.meanFn η₁ = m.meanFn η₁),
    cumulantLegendreReal_eq_of_meanFn_eq m (rfl : m.meanFn η₂ = m.meanFn η₂)]
  have hη_ne₁ : η ≠ η₁ := by
    rintro rfl
    have h1 : a * m.meanFn η + b * m.meanFn η₂ = (a + b) * m.meanFn η := by
      calc a * m.meanFn η + b * m.meanFn η₂ = m.meanFn η := hη.symm
        _ = (a + b) * m.meanFn η := by rw [hab, one_mul]
    have hdiff : b * (m.meanFn η₂ - m.meanFn η) = 0 := by linarith
    exact hne ((mul_eq_zero.mp hdiff).resolve_left hb.ne' |> sub_eq_zero.mp).symm
  have hpos1 := bregmanDiv_pos_of_ne m hvar hη_ne₁
  have hnn2 := bregmanDiv_nonneg m η η₂
  have hbd1 := CanonicalGLM.bregmanDiv_def m η η₁
  have hbd2 := CanonicalGLM.bregmanDiv_def m η η₂
  have hconst : (a + b) * m.logPartition η = m.logPartition η := by rw [hab, one_mul]
  have hid : a * (m.meanFn η₁ * η₁ - m.logPartition η₁) +
      b * (m.meanFn η₂ * η₂ - m.logPartition η₂) - (m.meanFn η * η - m.logPartition η) =
      a * m.bregmanDiv η η₁ + b * m.bregmanDiv η η₂ := by
    rw [hbd1, hbd2, hη]; linarith [hconst]
  linarith [add_pos_of_pos_of_nonneg (mul_pos ha hpos1) (mul_nonneg hb.le hnn2)]

/-- Strict convexity of $y \mapsto D_{b^*}(y, \mu_0)$ on $\mathrm{range}(\mu)$ when $V > 0$. -/
theorem strictConvexOn_legendreBregmanDiv_left (m : CanonicalGLM)
    (hvar : ∀ η : ℝ, 0 < m.varFn η) (μ₀ η₀ : ℝ) :
    StrictConvexOn ℝ (Set.range m.meanFn) (fun y ↦ legendreBregmanDiv m y μ₀ η₀) := by
  refine ⟨convex_range_meanFn m, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_cumulantLegendreReal m hvar).2 hy₁ hy₂ hne ha hb hab
  simp only [legendreBregmanDiv_def, smul_eq_mul] at hsc ⊢
  have haff : (a * y₁ + b * y₂) - μ₀ = a * (y₁ - μ₀) + b * (y₂ - μ₀) := by
    calc (a * y₁ + b * y₂) - μ₀ = (a * y₁ + b * y₂) - (a + b) * μ₀ := by rw [hab, one_mul]
      _ = a * (y₁ - μ₀) + b * (y₂ - μ₀) := by ring
  have hconst : (a + b) * cumulantLegendreReal m μ₀ = cumulantLegendreReal m μ₀ := by
    rw [hab, one_mul]
  rw [haff]; linarith

/-- Nonnegativity of `legendreBregmanDiv` when $\mu(\tilde{\theta}) = y$. -/
theorem legendreBregmanDiv_nonneg_of_meanFn_eq (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) : 0 ≤ legendreBregmanDiv m y (m.meanFn η) η := by
  rw [legendreBregmanDiv_eq_bregmanDiv m hθ η]; exact bregmanDiv_nonneg m η θTilde

/-- Positivity of `legendreBregmanDiv` for distinct mean parameters when $V > 0$. -/
theorem legendreBregmanDiv_pos_of_ne (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    {y θTilde η : ℝ} (hθ : m.meanFn θTilde = y) (hne : y ≠ m.meanFn η) :
    0 < legendreBregmanDiv m y (m.meanFn η) η := by
  rw [legendreBregmanDiv_eq_bregmanDiv m hθ η]
  exact bregmanDiv_pos_of_ne m hvar fun heq ↦ hne (by rw [← hθ, heq])

/-! ### Concrete Cumulant Conjugates and Divergences: Gaussian, Logistic, Poisson -/

private theorem gaussianCanonicalGLM_logPartition_sub (a b : ℝ) :
    gaussianCanonicalGLM.logPartition a - gaussianCanonicalGLM.logPartition b =
      a ^ 2 / 2 - b ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ gaussianCanonicalGLM.logPartition x - x ^ 2 / 2
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := fun x ↦ by
    have hsub := (hasDerivAt_logPartition gaussianCanonicalGLM x).sub
      (by simpa using (hasDerivAt_pow 2 x).div_const 2)
    rw [gaussianCanonicalGLM_meanFn, sub_self] at hsub; exact hsub
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) a b
  dsimp [f] at hconst; linarith

private lemma cumulantConjugate_eq_zero_of_nonpos_of_attain (m : CanonicalGLM) (y : ℝ)
    (hle : ∀ η : ℝ, η * y - m.logPartition η ≤ 0)
    (hatt : ∀ r : ℝ, r < 0 → ∃ η : ℝ, η * y - m.logPartition η = r) :
    cumulantConjugate m y = 0 := by
  apply le_antisymm
  · rw [cumulantConjugate_def]
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ)
      (f := fun η ↦ (m.logPartition η : EReal)) fun η ↦ ?_
    simpa only [LinearMap.mul_apply', ← EReal.coe_sub, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] using hle η
  · by_contra! hlt
    have hnb := cumulantConjugate_ne_bot m y; have hnt := hlt.ne_top
    have hreal : (cumulantConjugate m y).toReal < 0 := by
      rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hnt hnb]
    set r : ℝ := (cumulantConjugate m y).toReal / 2
    obtain ⟨η, hη⟩ := hatt r (by dsimp [r]; linarith)
    have hsub := sub_le_cumulantConjugate m η y
    rw [hη, ← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff] at hsub
    dsimp [r] at hsub; linarith

/-- Normalized Legendre conjugate identity for the Gaussian GLM: $b^*(y) - b^*(0) = y^2 / 2$. -/
@[simp]
theorem cumulantLegendreReal_gaussian_sub_zero (y : ℝ) :
    cumulantLegendreReal gaussianCanonicalGLM y - cumulantLegendreReal gaussianCanonicalGLM 0 =
      y ^ 2 / 2 := by
  rw [cumulantLegendreReal_eq_of_meanFn_eq gaussianCanonicalGLM (gaussianCanonicalGLM_meanFn y),
    cumulantLegendreReal_eq_of_meanFn_eq gaussianCanonicalGLM (gaussianCanonicalGLM_meanFn 0)]
  linarith [gaussianCanonicalGLM_logPartition_sub y 0]

/-- Gaussian Legendre conjugate formula up to basepoint: $b^*(y) = y^2 / 2 - b(0)$. -/
theorem cumulantLegendreReal_gaussian (y : ℝ) :
    cumulantLegendreReal gaussianCanonicalGLM y =
      y ^ 2 / 2 - gaussianCanonicalGLM.logPartition 0 := by
  rw [cumulantLegendreReal_eq_of_meanFn_eq gaussianCanonicalGLM (gaussianCanonicalGLM_meanFn y)]
  linarith [gaussianCanonicalGLM_logPartition_sub y 0]

/-- Exact Legendre-Bregman divergence of the Gaussian GLM:
$D_{b^*}(y, \eta) = (y - \eta)^2 / 2$. -/
theorem legendreBregmanDiv_gaussian (y η : ℝ) :
    legendreBregmanDiv gaussianCanonicalGLM y (gaussianCanonicalGLM.meanFn η) η =
      (y - η) ^ 2 / 2 := by
  linarith [unitDeviance_eq_two_legendreBregmanDiv gaussianCanonicalGLM
    (gaussianCanonicalGLM_meanFn y) η, gaussianCanonicalGLM_unitDeviance y η]

/-- Exact Legendre conjugate of the Bernoulli-logistic GLM for $y \in (0, 1)$. -/
theorem cumulantLegendreReal_logistic {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    cumulantLegendreReal logisticCanonicalGLM y =
      y * Real.log y + (1 - y) * Real.log (1 - y) := by
  have hy1' : 0 < 1 - y := sub_pos.mpr hy1
  set θ : ℝ := Real.log (y / (1 - y))
  have hmean : logisticCanonicalGLM.meanFn θ = y := by
    rw [logisticCanonicalGLM_meanFn]; dsimp [θ]
    rw [Real.exp_log (div_pos hy0 hy1')]; field_simp [hy1'.ne']; ring
  have hlogp : logisticCanonicalGLM.logPartition θ = -Real.log (1 - y) := by
    rw [logisticCanonicalGLM_logPartition]; dsimp [θ]; rw [Real.exp_log (div_pos hy0 hy1')]
    rw [show 1 + y / (1 - y) = (1 - y)⁻¹ by field_simp [hy1'.ne']; ring, Real.log_inv]
  rw [cumulantLegendreReal_eq_of_meanFn_eq logisticCanonicalGLM hmean, hlogp]
  dsimp [θ]; rw [Real.log_div hy0.ne' hy1'.ne']; ring

/-- Boundary value of the Bernoulli-logistic conjugate at $y = 0$: $b^*(0) = 0$. -/
@[simp]
theorem cumulantConjugate_logistic_zero : cumulantConjugate logisticCanonicalGLM 0 = 0 := by
  refine cumulantConjugate_eq_zero_of_nonpos_of_attain logisticCanonicalGLM 0 (fun η ↦ ?_)
    fun r hr ↦ ?_
  · rw [mul_zero, zero_sub, logisticCanonicalGLM_logPartition, neg_nonpos]
    exact Real.log_nonneg (by linarith [Real.exp_pos η])
  · have hexp : 1 < Real.exp (-r) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hr)
    refine ⟨Real.log (Real.exp (-r) - 1), ?_⟩
    rw [mul_zero, zero_sub, logisticCanonicalGLM_logPartition,
      Real.exp_log (sub_pos.mpr hexp), add_sub_cancel, Real.log_exp, neg_neg]

/-- Real boundary value of the Bernoulli-logistic conjugate at $y = 0$. -/
@[simp]
theorem cumulantLegendreReal_logistic_zero : cumulantLegendreReal logisticCanonicalGLM 0 = 0 := by
  rw [cumulantLegendreReal_def, cumulantConjugate_logistic_zero, EReal.toReal_zero]

/-- Boundary value of the Bernoulli-logistic conjugate at $y = 1$: $b^*(1) = 0$. -/
@[simp]
theorem cumulantConjugate_logistic_one : cumulantConjugate logisticCanonicalGLM 1 = 0 := by
  refine cumulantConjugate_eq_zero_of_nonpos_of_attain logisticCanonicalGLM 1 (fun η ↦ ?_)
    fun r hr ↦ ?_
  · rw [mul_one, logisticCanonicalGLM_logPartition, sub_nonpos]
    calc η = Real.log (Real.exp η) := (Real.log_exp η).symm
      _ ≤ Real.log (1 + Real.exp η) := Real.log_le_log (Real.exp_pos η) (by linarith)
  · have hexp : 1 < Real.exp (-r) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hr)
    refine ⟨-Real.log (Real.exp (-r) - 1), ?_⟩
    rw [mul_one, logisticCanonicalGLM_logPartition,
      Real.exp_neg (Real.log (Real.exp (-r) - 1)), Real.exp_log (sub_pos.mpr hexp)]
    have hdiv : 1 + (Real.exp (-r) - 1)⁻¹ = Real.exp (-r) / (Real.exp (-r) - 1) := by
      field_simp [ne_of_gt (sub_pos.mpr hexp)]; ring
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' (sub_pos.mpr hexp).ne', Real.log_exp]; ring

/-- Real boundary value of the Bernoulli-logistic conjugate at $y = 1$. -/
@[simp]
theorem cumulantLegendreReal_logistic_one : cumulantLegendreReal logisticCanonicalGLM 1 = 0 := by
  rw [cumulantLegendreReal_def, cumulantConjugate_logistic_one, EReal.toReal_zero]

/-- Exact Bernoulli KL divergence formula for the logistic Legendre-Bregman divergence. -/
theorem legendreBregmanDiv_logistic {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (η : ℝ) :
    legendreBregmanDiv logisticCanonicalGLM y (logisticCanonicalGLM.meanFn η) η =
      y * Real.log (y / logisticCanonicalGLM.meanFn η) +
        (1 - y) * Real.log ((1 - y) / (1 - logisticCanonicalGLM.meanFn η)) := by
  have hy1' : 0 < 1 - y := sub_pos.mpr hy1
  have hmean : logisticCanonicalGLM.meanFn (Real.log (y / (1 - y))) = y := by
    rw [logisticCanonicalGLM_meanFn, Real.exp_log (div_pos hy0 hy1')]; field_simp [hy1'.ne']; ring
  linarith [unitDeviance_eq_two_legendreBregmanDiv logisticCanonicalGLM hmean η,
    logisticCanonicalGLM_unitDeviance_eq_kl hy0 hy1 η]

/-- Exact Legendre conjugate of the Poisson log-linear GLM for $y > 0$. -/
theorem cumulantLegendreReal_poisson {y : ℝ} (hy : 0 < y) :
    cumulantLegendreReal poissonCanonicalGLM y = y * Real.log y - y := by
  have hmean : poissonCanonicalGLM.meanFn (Real.log y) = y := by
    rw [poissonCanonicalGLM_meanFn, Real.exp_log hy]
  rw [cumulantLegendreReal_eq_of_meanFn_eq poissonCanonicalGLM hmean,
    poissonCanonicalGLM_logPartition, Real.exp_log hy]

/-- Boundary value of the Poisson conjugate at $y = 0$: $b^*(0) = 0$. -/
@[simp]
theorem cumulantConjugate_poisson_zero : cumulantConjugate poissonCanonicalGLM 0 = 0 := by
  refine cumulantConjugate_eq_zero_of_nonpos_of_attain poissonCanonicalGLM 0 (fun η ↦ ?_)
    fun r hr ↦ ?_
  · rw [mul_zero, zero_sub, poissonCanonicalGLM_logPartition, neg_nonpos]
    exact (Real.exp_pos η).le
  · refine ⟨Real.log (-r), ?_⟩
    rw [mul_zero, zero_sub, poissonCanonicalGLM_logPartition, Real.exp_log (neg_pos.mpr hr),
      neg_neg]

/-- Real boundary value of the Poisson conjugate at $y = 0$. -/
@[simp]
theorem cumulantLegendreReal_poisson_zero : cumulantLegendreReal poissonCanonicalGLM 0 = 0 := by
  rw [cumulantLegendreReal_def, cumulantConjugate_poisson_zero, EReal.toReal_zero]

/-- Exact Poisson KL divergence formula for the Legendre-Bregman divergence when $y > 0$. -/
theorem legendreBregmanDiv_poisson {y : ℝ} (hy : 0 < y) (η : ℝ) :
    legendreBregmanDiv poissonCanonicalGLM y (poissonCanonicalGLM.meanFn η) η =
      y * Real.log (y / Real.exp η) - (y - Real.exp η) := by
  have hmean : poissonCanonicalGLM.meanFn (Real.log y) = y := by
    rw [poissonCanonicalGLM_meanFn, Real.exp_log hy]
  linarith [unitDeviance_eq_two_legendreBregmanDiv poissonCanonicalGLM hmean η,
    poissonCanonicalGLM_unitDeviance hy η]

/-- Headline Legendre-Bregman deviance and strict convexity theorem for canonical GLMs and
Gaussian, Bernoulli-logistic, and Poisson specializations. -/
theorem glmCumulantBregmanDeviance_strictConvex :
    (∀ m : CanonicalGLM, (∀ η : ℝ, 0 < m.varFn η) →
      StrictConvexOn ℝ Set.univ m.logPartition ∧
      StrictConvexOn ℝ (Set.range m.meanFn) (cumulantLegendreReal m) ∧
      (∀ η₀ : ℝ, StrictConvexOn ℝ Set.univ (fun η ↦ m.bregmanDiv η η₀)) ∧
      (∀ μ₀ η₀ : ℝ,
        StrictConvexOn ℝ (Set.range m.meanFn) (fun y ↦ legendreBregmanDiv m y μ₀ η₀)) ∧
      (∀ η : ℝ, HasDerivAt (cumulantLegendreReal m) η (m.meanFn η) ∧
        HasDerivAt (deriv (cumulantLegendreReal m)) (m.varFn η)⁻¹ (m.meanFn η)) ∧
      (∀ y θTilde η : ℝ, m.meanFn θTilde = y →
        m.unitDeviance y θTilde η = 2 * legendreBregmanDiv m y (m.meanFn η) η ∧
        legendreBregmanDiv m y (m.meanFn η) η = m.bregmanDiv η θTilde ∧
        m.dispersion⁻¹ * m.unitDeviance y θTilde η =
          2 * m.dispersion⁻¹ * legendreBregmanDiv m y (m.meanFn η) η)) ∧
    (∀ y η : ℝ,
      cumulantLegendreReal gaussianCanonicalGLM y =
        y ^ 2 / 2 - gaussianCanonicalGLM.logPartition 0 ∧
      legendreBregmanDiv gaussianCanonicalGLM y (gaussianCanonicalGLM.meanFn η) η =
        (y - η) ^ 2 / 2) ∧
    (∀ y η : ℝ, 0 < y → y < 1 →
      cumulantLegendreReal logisticCanonicalGLM y =
        y * Real.log y + (1 - y) * Real.log (1 - y) ∧
      legendreBregmanDiv logisticCanonicalGLM y (logisticCanonicalGLM.meanFn η) η =
        y * Real.log (y / logisticCanonicalGLM.meanFn η) +
          (1 - y) * Real.log ((1 - y) / (1 - logisticCanonicalGLM.meanFn η))) ∧
    (∀ y η : ℝ, 0 < y →
      cumulantLegendreReal poissonCanonicalGLM y = y * Real.log y - y ∧
      legendreBregmanDiv poissonCanonicalGLM y (poissonCanonicalGLM.meanFn η) η =
        y * Real.log (y / Real.exp η) - (y - Real.exp η)) :=
  ⟨fun m hvar ↦ ⟨strictConvexOn_logPartition m hvar, strictConvexOn_cumulantLegendreReal m hvar,
      strictConvexOn_bregmanDiv_left m hvar, strictConvexOn_legendreBregmanDiv_left m hvar,
      fun η ↦ ⟨hasDerivAt_cumulantLegendreReal m (hvar η),
        hasDerivAt_deriv_cumulantLegendreReal m (hvar η)⟩,
      fun _ _ η hθ ↦ ⟨unitDeviance_eq_two_legendreBregmanDiv m hθ η,
        legendreBregmanDiv_eq_bregmanDiv m hθ η,
        scaledUnitDeviance_eq_two_legendreBregmanDiv m hθ η⟩⟩,
    fun y η ↦ ⟨cumulantLegendreReal_gaussian y, legendreBregmanDiv_gaussian y η⟩,
    fun _ η hy0 hy1 ↦ ⟨cumulantLegendreReal_logistic hy0 hy1,
      legendreBregmanDiv_logistic hy0 hy1 η⟩,
    fun _ η hy ↦ ⟨cumulantLegendreReal_poisson hy, legendreBregmanDiv_poisson hy η⟩⟩

/-! ### Section 2: Canonical-Link MLE Coercivity, Interior Criterion, and Uniqueness -/

/-- Under $V > 0$, a single-coordinate Bregman divergence grows at least linearly away from
$\theta_0$. -/
theorem bregmanDiv_linear_coercive (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (θ₀ : ℝ) : ∃ c > 0, ∀ η : ℝ, c * |η - θ₀| - c ≤ m.bregmanDiv η θ₀ := by
  have hsm := strictMono_meanFn m hvar
  set c : ℝ := min (m.meanFn (θ₀ + 1) - m.meanFn θ₀) (m.meanFn θ₀ - m.meanFn (θ₀ - 1))
  have hc : 0 < c := lt_min (sub_pos.mpr (hsm (by linarith))) (sub_pos.mpr (hsm (by linarith)))
  refine ⟨c, hc, fun η ↦ ?_⟩
  rcases le_total η (θ₀ - 1) with hle | hge
  · have h3 := bregmanDiv_three_point m η (θ₀ - 1) θ₀
    have hb1 := bregmanDiv_nonneg m η (θ₀ - 1); have hb2 := bregmanDiv_nonneg m (θ₀ - 1) θ₀
    have hmul : c * ((θ₀ - 1) - η) ≤ (m.meanFn (θ₀ - 1) - m.meanFn θ₀) * (η - (θ₀ - 1)) := by
      calc c * ((θ₀ - 1) - η) ≤ (m.meanFn θ₀ - m.meanFn (θ₀ - 1)) * ((θ₀ - 1) - η) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (m.meanFn (θ₀ - 1) - m.meanFn θ₀) * (η - (θ₀ - 1)) := by ring
    calc c * |η - θ₀| - c = c * ((θ₀ - 1) - η) := by rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ m.bregmanDiv η θ₀ := by linarith
  · rcases le_total η (θ₀ + 1) with hle2 | hge2
    · have habs : |η - θ₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (show c * |η - θ₀| - c ≤ 0 by nlinarith).trans (bregmanDiv_nonneg m η θ₀)
    · have h3 := bregmanDiv_three_point m η (θ₀ + 1) θ₀
      have hb1 := bregmanDiv_nonneg m η (θ₀ + 1); have hb2 := bregmanDiv_nonneg m (θ₀ + 1) θ₀
      have hmul : c * (η - (θ₀ + 1)) ≤ (m.meanFn (θ₀ + 1) - m.meanFn θ₀) * (η - (θ₀ + 1)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      calc c * |η - θ₀| - c = c * (η - (θ₀ + 1)) := by rw [abs_of_nonneg (by linarith)]; ring
        _ ≤ m.bregmanDiv η θ₀ := by linarith

/-- Whenever $X^{\top}\mu(\tilde{\theta}) = X^{\top} y$, `m.negLogLik X y β` equals a Bregman
sum plus a constant independent of $\beta$. -/
theorem negLogLik_eq_bregmanSum_add_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hInt : Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y) (β : κ → ℝ) :
    m.negLogLik X y β = ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) +
      ∑ i : ι, (m.logPartition (θTilde i) - m.meanFn (θTilde i) * θTilde i) := by
  have hdot : ∑ i : ι, y i * (X *ᵥ β) i = ∑ i : ι, m.meanFn (θTilde i) * (X *ᵥ β) i := by
    change y ⬝ᵥ (X *ᵥ β) = m.meanVec θTilde ⬝ᵥ (X *ᵥ β)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hInt,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  calc m.negLogLik X y β = ∑ i : ι, m.logPartition ((X *ᵥ β) i) - ∑ i : ι, y i * (X *ᵥ β) i := by
          rw [CanonicalGLM.negLogLik_def, Finset.sum_sub_distrib]
    _ = ∑ i : ι, (m.logPartition ((X *ᵥ β) i) - m.meanFn (θTilde i) * (X *ᵥ β) i) := by
          rw [hdot, ← Finset.sum_sub_distrib]
    _ = ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) +
          ∑ i : ι, (m.logPartition (θTilde i) - m.meanFn (θTilde i) * θTilde i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [CanonicalGLM.bregmanDiv_def]; ring

private lemma nonempty_of_injective_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (hX : Function.Injective X.mulVec) (k₀ : κ) :
    (Finset.univ : Finset ι).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
  have h10 : (EuclideanSpace.single k₀ (1 : ℝ)).ofLp ≠ 0 := fun h0 ↦ by
    have hk := congrFun h0 k₀; simp at hk
  exact h10 (hX (funext fun i ↦ False.elim (h.false i)))

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i : ι, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hgen Finset.univ

private lemma design_l2_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (hX : Function.Injective X.mulVec) (k₀ : κ) :
    ∃ μX > 0, ∀ β : EuclideanSpace ℝ κ, μX * ‖β‖ ^ 2 ≤ ∑ i : ι, (X *ᵥ β.ofLp) i ^ 2 := by
  classical
  have _ := nonempty_of_injective_mulVec X hX k₀
  let l2Sq : EuclideanSpace ℝ κ → ℝ := fun u ↦ ∑ i : ι, (X *ᵥ u.ofLp) i ^ 2
  have hl2_cont : Continuous l2Sq := continuous_sum_univ fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
      (Matrix.toEuclideanLin X).toContinuousLinearMap.continuous).congr
      (fun u ↦ by simp [Matrix.toLpLin_apply]) |>.pow 2
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ κ) 1).exists_isMinOn
    ⟨EuclideanSpace.single k₀ 1, by simp⟩ hl2_cont.continuousOn
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖u₀‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h0]
    rw [Metric.mem_sphere, dist_zero_right] at hu₀_mem; linarith
  have hXu₀ : X *ᵥ u₀.ofLp ≠ 0 := fun h0 ↦ hu₀_ne (hX (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (X *ᵥ u₀.ofLp) i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hXu₀ (funext h)
  have hμ_pos : 0 < l2Sq u₀ := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (f := fun i ↦ (X *ᵥ u₀.ofLp) i ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀))
  refine ⟨l2Sq u₀, hμ_pos, fun β ↦ ?_⟩
  rcases eq_or_ne β 0 with rfl | hβ_ne
  · simp [l2Sq]
  have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
  set u : EuclideanSpace ℝ κ := ‖β‖⁻¹ • β
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have hlin_u : l2Sq β = ‖β‖ ^ 2 * l2Sq u := by
    dsimp [l2Sq, u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm : (X *ᵥ (‖β‖⁻¹ • β).ofLp) i = ‖β‖⁻¹ * (X *ᵥ β.ofLp) i := by simp [Matrix.mulVec_smul]
    change (X *ᵥ β.ofLp) i ^ 2 = ‖β‖ ^ 2 * (X *ᵥ (‖β‖⁻¹ • β).ofLp) i ^ 2
    rw [hsm, mul_pow, inv_pow]; field_simp [hnorm_pos.ne']
  change l2Sq u₀ * ‖β‖ ^ 2 ≤ l2Sq β; rw [hlin_u, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu₀_min hu_sphere) (sq_nonneg _)

/-- General Wedderburn / Barndorff-Nielsen linear coercivity for canonical GLMs under $V > 0$,
full column rank, and $X^{\top}\mu(\tilde{\theta}) = X^{\top} y$. -/
theorem canonicalGLM_negLogLik_coercive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (hX : Function.Injective X.mulVec)
    (hInt : ∃ θTilde : ι → ℝ, Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y) :
    ∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ, c * ‖WithLp.toLp 2 β‖ - C ≤ m.negLogLik X y β := by
  classical
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
  · refine ⟨1, zero_lt_one, |m.negLogLik X y 0|, fun β ↦ ?_⟩
    have hβ0 : β = 0 := Subsingleton.elim β 0; subst hβ0
    have hnorm : ‖(WithLp.toLp 2 (0 : κ → ℝ) : EuclideanSpace ℝ κ)‖ = 0 := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [hnorm, mul_zero, zero_sub]; linarith [neg_abs_le (m.negLogLik X y 0)]
  · obtain ⟨θTilde, hθ⟩ := hInt
    obtain ⟨μX, hμX, hX_l2⟩ := design_l2_lower_bound X hX k₀
    have hX_l1 : ∀ β : EuclideanSpace ℝ κ,
        Real.sqrt μX * ‖β‖ ≤ ∑ i : ι, |(X *ᵥ β.ofLp) i| := fun β ↦ by
      have hsq_eq : ∑ i : ι, (X *ᵥ β.ofLp) i ^ 2 = ∑ i : ι, |(X *ᵥ β.ofLp) i| ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      have hsq : μX * ‖β‖ ^ 2 ≤ (∑ i : ι, |(X *ᵥ β.ofLp) i|) ^ 2 := by
        have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i ↦ |(X *ᵥ β.ofLp) i|) fun _ _ ↦ abs_nonneg _
        rw [← hsq_eq] at hle
        exact (hX_l2 β).trans hle
      calc Real.sqrt μX * ‖β‖ = Real.sqrt μX * Real.sqrt (‖β‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg _)]
        _ = Real.sqrt (μX * ‖β‖ ^ 2) := (Real.sqrt_mul hμX.le _).symm
        _ ≤ Real.sqrt ((∑ i : ι, |(X *ᵥ β.ofLp) i|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ∑ i : ι, |(X *ᵥ β.ofLp) i| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    choose ci hci_pos hci_bound using fun i : ι ↦ bregmanDiv_linear_coercive m hvar (θTilde i)
    have hι_ne := nonempty_of_injective_mulVec X hX k₀
    set cMin : ℝ := Finset.univ.inf' hι_ne ci
    have hcMin_pos : 0 < cMin := by
      obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_inf' hι_ne ci
      change 0 < Finset.univ.inf' hι_ne ci; rw [hiStar]; exact hci_pos iStar
    set C₀ : ℝ := ∑ i : ι, (m.logPartition (θTilde i) - m.meanFn (θTilde i) * θTilde i)
    set C₁ : ℝ := ∑ i : ι, ci i * (1 + |θTilde i|)
    refine ⟨cMin * Real.sqrt μX, mul_pos hcMin_pos (Real.sqrt_pos.mpr hμX), C₁ - C₀, fun β ↦ ?_⟩
    rw [negLogLik_eq_bregmanSum_add_const m X y θTilde hθ β]
    have hsum_lb :
        cMin * (∑ i : ι, |(X *ᵥ β) i|) - C₁ ≤ ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) := by
      calc cMin * (∑ i : ι, |(X *ᵥ β) i|) - C₁
          = ∑ i : ι, (cMin * |(X *ᵥ β) i| - ci i * (1 + |θTilde i|)) := by
              dsimp [C₁]; rw [Finset.mul_sum, Finset.sum_sub_distrib]
        _ ≤ ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) := Finset.sum_le_sum fun i _ ↦ by
              have h1 := hci_bound i ((X *ᵥ β) i)
              have h2 := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub ((X *ᵥ β) i) (θTilde i))
                (hci_pos i).le
              have h3 := mul_le_mul_of_nonneg_right (Finset.inf'_le ci (Finset.mem_univ i))
                (abs_nonneg ((X *ᵥ β) i))
              linarith
    have hl1 := mul_le_mul_of_nonneg_left (hX_l1 (WithLp.toLp 2 β)) hcMin_pos.le
    change _ ≤ ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) + C₀; linarith

/-- Linear coercivity implies `Filter.Tendsto f (cocompact _) atTop`. -/
theorem tendsto_cocompact_of_linear_coercive {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ β : EuclideanSpace ℝ κ, c * ‖β‖ - C ≤ f β) :
    Tendsto f (cocompact (EuclideanSpace ℝ κ)) atTop := by
  rw [tendsto_atTop]; intro M; set R : ℝ := max 0 ((M + C) / c + 1)
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).compl_mem_cocompact fun β hβ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hβ
  have hmul : M + C < c * ‖β‖ :=
    (div_lt_iff₀' hc).mp (lt_of_le_of_lt (by linarith [le_max_right (0 : ℝ) ((M + C) / c + 1)]) hβ)
  calc M ≤ c * ‖β‖ - C := by linarith
    _ ≤ f β := hbound β

/-- Continuous linearly coercive functions on `EuclideanSpace ℝ κ` attain a global minimum. -/
theorem exists_isMinOn_of_continuous_linear_coercive {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} (hcont : Continuous f) {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ β : EuclideanSpace ℝ κ, c * ‖β‖ - C ≤ f β) :
    ∃ βHat : EuclideanSpace ℝ κ, IsMinOn f Set.univ βHat := by
  set R : ℝ := max 0 ((f 0 + C + 1) / c); have hR_nn : 0 ≤ R := le_max_left 0 _
  obtain ⟨βHat, _, hβHat_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nn⟩ hcont.continuousOn
  refine ⟨βHat, fun β _ ↦ ?_⟩
  by_cases hmem : β ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R
  · exact hβHat_min hmem
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
    have hmul : f 0 + C + 1 < c * ‖β‖ :=
      (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_right 0 _) hmem)
    calc f βHat ≤ f 0 := hβHat_min (Metric.mem_closedBall_self hR_nn)
      _ ≤ c * ‖β‖ - C := by linarith
      _ ≤ f β := hbound β

/-- Continuity of `fun β : EuclideanSpace ℝ κ ↦ m.negLogLik X y β.ofLp`. -/
theorem continuous_negLogLik_euclidean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    Continuous (fun β : EuclideanSpace ℝ κ ↦ m.negLogLik X y β.ofLp) :=
  continuous_iff_continuousAt.mpr fun β ↦ (negLogLik_grad_eq_design_residual m X y β).continuousAt

/-- Under $V > 0$, full column rank, and $X^{\top}\mu(\tilde{\theta}) = X^{\top} y$, the
canonical-link negative log-likelihood is coercive and has a unique global minimizer. -/
theorem canonicalGLM_mle_unique_of_interior {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (hX : Function.Injective X.mulVec)
    (hInt : ∃ θTilde : ι → ℝ, Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y) :
    Tendsto (fun β : EuclideanSpace ℝ κ ↦ m.negLogLik X y β.ofLp)
        (cocompact (EuclideanSpace ℝ κ)) atTop ∧
      (∃! βHat : κ → ℝ, IsMinOn (m.negLogLik X y) Set.univ βHat) := by
  obtain ⟨c, hc, C, hbound⟩ := canonicalGLM_negLogLik_coercive m X y hvar hX hInt
  have hbound' : ∀ β : EuclideanSpace ℝ κ, c * ‖β‖ - C ≤ m.negLogLik X y β.ofLp := fun β ↦ by
    simpa only [WithLp.toLp_ofLp] using hbound β.ofLp
  obtain ⟨βHat, hβHat⟩ := exists_isMinOn_of_continuous_linear_coercive
    (continuous_negLogLik_euclidean m X y) hc hbound'
  refine ⟨tendsto_cocompact_of_linear_coercive hc hbound',
    ⟨βHat.ofLp, fun β _ ↦ hβHat (Set.mem_univ (WithLp.toLp 2 β)), fun β' hβ' ↦
      unique_isMinOn_negLogLik m X y hvar hX hβ'
        (fun β _ ↦ hβHat (Set.mem_univ (WithLp.toLp 2 β)))⟩⟩

/-- Wedderburn / Barndorff-Nielsen necessary and sufficient criterion for existence of a
canonical-link MLE. -/
theorem canonicalGLM_mle_exists_iff_interior {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (hX : Function.Injective X.mulVec) :
    (∃ βHat : κ → ℝ, IsMinOn (m.negLogLik X y) Set.univ βHat) ↔
      (∃ θTilde : ι → ℝ, Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y) :=
  ⟨fun ⟨βHat, hmin⟩ ↦ ⟨X *ᵥ βHat, (isMinOn_negLogLik_iff_normalEq m X y βHat).mp hmin⟩,
   fun hInt ↦ let ⟨βHat, hmin, _⟩ := (canonicalGLM_mle_unique_of_interior m X y hvar hX hInt).2
     ⟨βHat, hmin⟩⟩

/-- Unconditional unique coercive MLE for the Gaussian canonical GLM under full column rank. -/
theorem gaussianGLM_mle_unique_coercive {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hX : Function.Injective X.mulVec) :
    (∃ μ > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
      μ * ‖WithLp.toLp 2 β‖ ^ 2 - C ≤ gaussianCanonicalGLM.negLogLik X y β) ∧
      (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
        c * ‖WithLp.toLp 2 β‖ - C ≤ gaussianCanonicalGLM.negLogLik X y β) ∧
      Tendsto (fun β : EuclideanSpace ℝ κ ↦ gaussianCanonicalGLM.negLogLik X y β.ofLp)
        (cocompact (EuclideanSpace ℝ κ)) atTop ∧
      (∃! βHat : κ → ℝ, IsMinOn (gaussianCanonicalGLM.negLogLik X y) Set.univ βHat) ∧
      IsMinOn (gaussianCanonicalGLM.negLogLik X y) Set.univ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
  have hvar : ∀ η : ℝ, 0 < gaussianCanonicalGLM.varFn η := fun η ↦ by simp
  have hInt : ∃ θTilde : ι → ℝ, Xᵀ *ᵥ gaussianCanonicalGLM.meanVec θTilde = Xᵀ *ᵥ y :=
    ⟨y, by congr 1; ext i; simp⟩
  obtain ⟨htend, huniq⟩ := canonicalGLM_mle_unique_of_interior gaussianCanonicalGLM X y hvar hX hInt
  have hquad : ∃ μ > 0, ∃ Cq : ℝ, ∀ β : κ → ℝ,
      μ * ‖WithLp.toLp 2 β‖ ^ 2 - Cq ≤ gaussianCanonicalGLM.negLogLik X y β := by
    classical
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
    · refine ⟨1, zero_lt_one, |gaussianCanonicalGLM.negLogLik X y 0|, fun β ↦ ?_⟩
      have hβ0 : β = 0 := Subsingleton.elim β 0; subst hβ0
      have hnorm : ‖(WithLp.toLp 2 (0 : κ → ℝ) : EuclideanSpace ℝ κ)‖ = 0 := by
        rw [EuclideanSpace.norm_eq]; simp
      rw [hnorm, zero_pow two_ne_zero, mul_zero, zero_sub]
      linarith [neg_abs_le (gaussianCanonicalGLM.negLogLik X y 0)]
    · obtain ⟨μX, hμX, hX_l2⟩ := design_l2_lower_bound X hX k₀
      refine ⟨μX / 4, by positivity,
        ∑ i : ι, y i ^ 2 + (Fintype.card ι : ℝ) * |gaussianCanonicalGLM.logPartition 0|,
        fun β ↦ ?_⟩
      have hnll : gaussianCanonicalGLM.negLogLik X y β =
          (1 / 2 : ℝ) * ∑ i : ι, ((X *ᵥ β) i - y i) ^ 2 - (1 / 2 : ℝ) * ∑ i : ι, y i ^ 2 +
            (Fintype.card ι : ℝ) * gaussianCanonicalGLM.logPartition 0 := by
        rw [CanonicalGLM.negLogLik_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hc : (Fintype.card ι : ℝ) * gaussianCanonicalGLM.logPartition 0 =
            ∑ _i : ι, gaussianCanonicalGLM.logPartition 0 := by simp
        rw [hc, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        linarith [gaussianCanonicalGLM_logPartition_sub ((X *ᵥ β) i) 0]
      have hsq : ∑ i : ι, (X *ᵥ β) i ^ 2 ≤
          2 * ∑ i : ι, ((X *ᵥ β) i - y i) ^ 2 + 2 * ∑ i : ι, y i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by linarith [sq_nonneg ((X *ᵥ β) i - 2 * y i)]
      have hcard_abs : -((Fintype.card ι : ℝ) * |gaussianCanonicalGLM.logPartition 0|) ≤
          (Fintype.card ι : ℝ) * gaussianCanonicalGLM.logPartition 0 := by
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (gaussianCanonicalGLM.logPartition 0))
          (Nat.cast_nonneg (Fintype.card ι))]
      have hl2 := hX_l2 (WithLp.toLp 2 β)
      change μX * ‖WithLp.toLp 2 β‖ ^ 2 ≤ ∑ i : ι, (X *ᵥ β) i ^ 2 at hl2; linarith
  have hmle_sol :
      IsMinOn (gaussianCanonicalGLM.negLogLik X y) Set.univ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
    classical
    rw [isMinOn_negLogLik_iff_normalEq]
    have hmean : ∀ v : ι → ℝ, gaussianCanonicalGLM.meanVec v = v := fun v ↦ funext fun _ ↦ by simp
    have hdiag : Matrix.diagonal (gaussianCanonicalGLM.varVec (X *ᵥ 0)) = (1 : Matrix ι ι ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdet : IsUnit (Xᵀ * X).det := by
      rw [← show gaussianCanonicalGLM.fisherInfo X 0 = Xᵀ * X by
        rw [CanonicalGLM.fisherInfo_def, hdiag, Matrix.mul_one]]
      exact isUnit_det_fisherInfo gaussianCanonicalGLM X 0 (fun _ ↦ hvar _) hX
    rw [hmean, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  exact ⟨hquad, canonicalGLM_negLogLik_coercive gaussianCanonicalGLM X y hvar hX hInt,
    htend, huniq, hmle_sol⟩

/-- Bernoulli-logistic canonical-link MLE existence, uniqueness, and coercivity iff
`NoLinearSeparation X y`. -/
theorem logisticGLM_mle_unique_coercive_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hy : ∀ i : ι, y i = 0 ∨ y i = 1)
    (hX : Function.Injective X.mulVec) :
    ((∃ βHat : κ → ℝ, IsMinOn (logisticCanonicalGLM.negLogLik X y) Set.univ βHat) ↔
        NoLinearSeparation X y) ∧
      (NoLinearSeparation X y →
        (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
          c * ‖WithLp.toLp 2 β‖ - C ≤ logisticCanonicalGLM.negLogLik X y β) ∧
        Tendsto (fun β : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y β.ofLp)
          (cocompact (EuclideanSpace ℝ κ)) atTop ∧
        (∃! βHat : κ → ℝ, IsMinOn (logisticCanonicalGLM.negLogLik X y) Set.univ βHat)) := by
  have hiff := logisticMLE_exists_iff_noSeparation_criterion X y hy hX
  refine ⟨hiff, fun hnosep ↦ ?_⟩
  obtain ⟨β₀, hmin₀⟩ := hiff.mpr hnosep
  have hInt : ∃ θTilde : ι → ℝ, Xᵀ *ᵥ logisticCanonicalGLM.meanVec θTilde = Xᵀ *ᵥ y :=
    ⟨X *ᵥ β₀, (isMinOn_negLogLik_iff_normalEq logisticCanonicalGLM X y β₀).mp hmin₀⟩
  exact ⟨canonicalGLM_negLogLik_coercive logisticCanonicalGLM X y
      logisticCanonicalGLM_varFn_pos hX hInt,
    canonicalGLM_mle_unique_of_interior logisticCanonicalGLM X y
      logisticCanonicalGLM_varFn_pos hX hInt⟩

/-- Poisson log-linear canonical-link MLE existence, uniqueness, and coercivity under the interior
condition `∃ θTilde, Xᵀ *ᵥ (Real.exp ∘ θTilde) = Xᵀ *ᵥ y` and under `∀ i, 0 < y i`. -/
theorem poissonGLM_mle_unique_coercive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hX : Function.Injective X.mulVec) :
    ((∃ βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat) ↔
        (∃ θTilde : ι → ℝ, Xᵀ *ᵥ (Real.exp ∘ θTilde) = Xᵀ *ᵥ y)) ∧
      ((∃ θTilde : ι → ℝ, Xᵀ *ᵥ (Real.exp ∘ θTilde) = Xᵀ *ᵥ y) →
        (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
          c * ‖WithLp.toLp 2 β‖ - C ≤ poissonCanonicalGLM.negLogLik X y β) ∧
        Tendsto (fun β : EuclideanSpace ℝ κ ↦ poissonCanonicalGLM.negLogLik X y β.ofLp)
          (cocompact (EuclideanSpace ℝ κ)) atTop ∧
        (∃! βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat)) ∧
      ((∀ i : ι, 0 < y i) →
        (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
          c * ‖WithLp.toLp 2 β‖ - C ≤ poissonCanonicalGLM.negLogLik X y β) ∧
        Tendsto (fun β : EuclideanSpace ℝ κ ↦ poissonCanonicalGLM.negLogLik X y β.ofLp)
          (cocompact (EuclideanSpace ℝ κ)) atTop ∧
        (∃! βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat)) := by
  have hmean_eq : ∀ θTilde : ι → ℝ, poissonCanonicalGLM.meanVec θTilde = Real.exp ∘ θTilde :=
    fun θTilde ↦ funext fun i ↦ by simp
  have hiff := canonicalGLM_mle_exists_iff_interior poissonCanonicalGLM X y
    poissonCanonicalGLM_varFn_pos hX
  simp_rw [hmean_eq] at hiff
  have hofInt : (∃ θTilde : ι → ℝ, Xᵀ *ᵥ (Real.exp ∘ θTilde) = Xᵀ *ᵥ y) →
      (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
        c * ‖WithLp.toLp 2 β‖ - C ≤ poissonCanonicalGLM.negLogLik X y β) ∧
      Tendsto (fun β : EuclideanSpace ℝ κ ↦ poissonCanonicalGLM.negLogLik X y β.ofLp)
        (cocompact (EuclideanSpace ℝ κ)) atTop ∧
      (∃! βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat) := fun hInt ↦ by
    have hInt' : ∃ θTilde : ι → ℝ, Xᵀ *ᵥ poissonCanonicalGLM.meanVec θTilde = Xᵀ *ᵥ y := by
      simpa only [hmean_eq] using hInt
    exact ⟨canonicalGLM_negLogLik_coercive poissonCanonicalGLM X y poissonCanonicalGLM_varFn_pos
        hX hInt',
      canonicalGLM_mle_unique_of_interior poissonCanonicalGLM X y poissonCanonicalGLM_varFn_pos
        hX hInt'⟩
  refine ⟨hiff, hofInt, fun hy_pos ↦ hofInt ⟨fun i ↦ Real.log (y i), ?_⟩⟩
  congr 1; exact funext fun i ↦ Real.exp_log (hy_pos i)

/-- Headline canonical-link MLE coercivity, existence, and uniqueness theorem packaging the
general Wedderburn / Barndorff-Nielsen criterion alongside Gaussian, logistic, and Poisson GLMs. -/
theorem canonicalLink_mle_unique_coercive.{u, v} :
    (∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ),
      (∀ η : ℝ, 0 < m.varFn η) → Function.Injective X.mulVec →
      (((∃ βHat : κ → ℝ, IsMinOn (m.negLogLik X y) Set.univ βHat) ↔
          (∃ θTilde : ι → ℝ, Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y)) ∧
        ((∃ θTilde : ι → ℝ, Xᵀ *ᵥ m.meanVec θTilde = Xᵀ *ᵥ y) →
          (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
            c * ‖WithLp.toLp 2 β‖ - C ≤ m.negLogLik X y β) ∧
          Tendsto (fun β : EuclideanSpace ℝ κ ↦ m.negLogLik X y β.ofLp)
            (cocompact (EuclideanSpace ℝ κ)) atTop ∧
          (∃! βHat : κ → ℝ, IsMinOn (m.negLogLik X y) Set.univ βHat)))) ∧
    (∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (X : Matrix ι κ ℝ) (y : ι → ℝ), Function.Injective X.mulVec →
      (∃ μ > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
        μ * ‖WithLp.toLp 2 β‖ ^ 2 - C ≤ gaussianCanonicalGLM.negLogLik X y β) ∧
      Tendsto (fun β : EuclideanSpace ℝ κ ↦ gaussianCanonicalGLM.negLogLik X y β.ofLp)
        (cocompact (EuclideanSpace ℝ κ)) atTop ∧
      (∃! βHat : κ → ℝ, IsMinOn (gaussianCanonicalGLM.negLogLik X y) Set.univ βHat) ∧
      IsMinOn (gaussianCanonicalGLM.negLogLik X y) Set.univ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) ∧
    (∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℝ) (y : ι → ℝ), (∀ i : ι, y i = 0 ∨ y i = 1) →
      Function.Injective X.mulVec →
      ((∃ βHat : κ → ℝ, IsMinOn (logisticCanonicalGLM.negLogLik X y) Set.univ βHat) ↔
          NoLinearSeparation X y) ∧
      (NoLinearSeparation X y →
        (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
          c * ‖WithLp.toLp 2 β‖ - C ≤ logisticCanonicalGLM.negLogLik X y β) ∧
        Tendsto (fun β : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y β.ofLp)
          (cocompact (EuclideanSpace ℝ κ)) atTop ∧
        (∃! βHat : κ → ℝ, IsMinOn (logisticCanonicalGLM.negLogLik X y) Set.univ βHat))) ∧
    (∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℝ) (y : ι → ℝ), Function.Injective X.mulVec →
      ((∃ βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat) ↔
          (∃ θTilde : ι → ℝ, Xᵀ *ᵥ (Real.exp ∘ θTilde) = Xᵀ *ᵥ y)) ∧
      ((∀ i : ι, 0 < y i) →
        (∃ c > 0, ∃ C : ℝ, ∀ β : κ → ℝ,
          c * ‖WithLp.toLp 2 β‖ - C ≤ poissonCanonicalGLM.negLogLik X y β) ∧
        Tendsto (fun β : EuclideanSpace ℝ κ ↦ poissonCanonicalGLM.negLogLik X y β.ofLp)
          (cocompact (EuclideanSpace ℝ κ)) atTop ∧
        (∃! βHat : κ → ℝ, IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat))) :=
  ⟨fun m X y hvar hX ↦ ⟨canonicalGLM_mle_exists_iff_interior m X y hvar hX, fun hInt ↦
    ⟨canonicalGLM_negLogLik_coercive m X y hvar hX hInt,
      canonicalGLM_mle_unique_of_interior m X y hvar hX hInt⟩⟩,
    fun X y hX ↦ let ⟨hq, _, ht, hu, hs⟩ :=
      gaussianGLM_mle_unique_coercive X y hX; ⟨hq, ht, hu, hs⟩,
    fun X y hy hX ↦ logisticGLM_mle_unique_coercive_iff X y hy hX,
    fun X y hX ↦ let ⟨hi, _, hp⟩ := poissonGLM_mle_unique_coercive X y hX; ⟨hi, hp⟩⟩

end PaperLib.Statistics.GeneralizedLinear

end
