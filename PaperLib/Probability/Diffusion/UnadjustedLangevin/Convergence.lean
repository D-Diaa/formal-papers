module

public import PaperLib.Probability.Diffusion.UnadjustedLangevin.Invariance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Wasserstein Convergence of the Unadjusted Langevin Algorithm

This module establishes the one-step $L^2$-Wasserstein contraction theory of Dalalyan and
Karagulyan (2019) for the Unadjusted Langevin Algorithm (ULA) and its deterministic and
stochastic gradient perturbations on `EuclideanSpace ℝ (Fin d)` when the potential `U` is
differentiable, `μ`-strongly convex (`0 < μ`), and has `L`-Lipschitz gradient (`(μ : ℝ) ≤ L`):

1. **Deterministic gradient-step contraction
   (`PaperLib.ProbabilityTheory.norm_sub_smul_gradient_sub_le`)**:
   applies Baillon–Haddad cocoercivity to `z ↦ U z - (μ / 2) * ‖z‖ ^ 2` to prove
   `‖(x - y) - h • (gradient U x - gradient U y)‖ ≤ max (1 - μ * h) ((L : ℝ) * h - 1) * ‖x - y‖`.
2. **Stationary Langevin short-time discretization bounds**: for `Y₀ ~ gibbsMeasure volume 1 U`
   independent of a standard `d`-dimensional Brownian motion `W`, bounds path displacement by
   `s * √((L : ℝ) * d) + √(2 * d * s)` and drift discretization error by
   `(7 * √2 / 6) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)` and
   `1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)` for `0 ≤ h ≤ 2 / (L : ℝ)`.
3. **Dalalyan–Karagulyan Proposition 2
   (`PaperLib.ProbabilityTheory.wassersteinEDist_sq_perturbedUla_le`,
   `PaperLib.ProbabilityTheory.wassersteinEDist_perturbedUla_le`,
   `PaperLib.ProbabilityTheory.wassersteinEDist_ula_le`)**:
   proves the squared and unsquared one-step $W_2$ contraction bounds for perturbed and exact ULA.

## Main results

* `PaperLib.ProbabilityTheory.norm_sub_smul_gradient_sub_le`.
* `PaperLib.ProbabilityTheory.rpow_integral_norm_langevinFlow_sub_le`,
  `PaperLib.ProbabilityTheory.rpow_integral_norm_integral_gradient_langevinFlow_sub_le_sharp`,
  `PaperLib.ProbabilityTheory.rpow_integral_norm_integral_gradient_langevinFlow_sub_le`.
* `PaperLib.ProbabilityTheory.wassersteinEDist_sq_perturbedUla_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_perturbedUla_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_ula_le`.

## References

* A. S. Dalalyan and A. Karagulyan, *User-friendly guarantees for the Langevin Monte Carlo with
  inaccurate gradient*, Stochastic Process. Appl. 129 (2019), 5278–5311,
  DOI: 10.1016/j.spa.2019.02.016.
* A. Durmus and É. Moulines, *High-dimensional Bayesian inference via the unadjusted Langevin
  algorithm*, Bernoulli 25 (2019), 2854–2882, DOI: 10.3150/18-BEJ1073.
* A. S. Dalalyan, *Theoretical guarantees for approximate sampling from smooth and log-concave
  densities*, J. R. Stat. Soc. Ser. B 79 (2017), 651–676, DOI: 10.1111/rssb.12183.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology WithLp
open PaperLib.Optimization.FirstOrder
open scoped ENNReal Gradient InnerProductSpace NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Deterministic gradient-step contraction -/

section GradientStepContraction

private lemma hasFDerivAt_mul_half_norm_sq {d : ℕ} (c : ℝ) (z : Euc(d)) :
    HasFDerivAt (fun w : Euc(d) ↦ (c / 2) * ‖w‖ ^ 2) (innerSL ℝ (c • z)) z := by
  rw [show (fun w : Euc(d) ↦ (c / 2) * ‖w‖ ^ 2) =
      c • fun w : Euc(d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 from
      funext fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    show innerSL ℝ (c • z) = c • innerSL ℝ z from by ext w; simp]
  exact (hasFDerivAt_half_norm_sq z).const_smul c

private lemma lipschitzWith_gradient_sub_smul {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hμL : μ ≤ L) :
    LipschitzWith (NNReal.mk ((L : ℝ) - μ) (sub_nonneg.mpr hμL))
      (fun z : Euc(d) ↦ gradient U z - μ • z) := by
  let M : ℝ≥0 := NNReal.mk ((L : ℝ) - μ) (sub_nonneg.mpr hμL)
  change LipschitzWith M (fun z : Euc(d) ↦ gradient U z - μ • z)
  let φ : Euc(d) → ℝ := fun z ↦ U z - (μ / 2) * ‖z‖ ^ 2
  let g : Euc(d) → Euc(d) := fun z ↦ gradient U z - μ • z
  have hU_fd : ∀ z : Euc(d), HasFDerivAt U (innerSL ℝ (gradient U z)) z := fun z ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hU_diff z).hasGradientAt
  have hφ_fd : ∀ z : Euc(d), HasFDerivAt φ (innerSL ℝ (g z)) z := fun z ↦ by
    convert (hU_fd z).sub (hasFDerivAt_mul_half_norm_sq μ z) using 1; ext w; simp [g]
  have hφ_breg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (fun z ↦ (hφ_fd z).differentiableAt)).mp (strongConvexOn_iff_convex.mp hU_sc)
  let ψ : Euc(d) → ℝ := fun z ↦ (L : ℝ) / 2 * ‖z‖ ^ 2 - U z
  have hψ_fd : ∀ z : Euc(d), HasFDerivAt ψ (innerSL ℝ ((L : ℝ) • z - gradient U z)) z := fun z ↦ by
    convert (hasFDerivAt_mul_half_norm_sq (L : ℝ) z).sub (hU_fd z) using 1; ext w; simp
  have hψ_conv : ConvexOn ℝ univ ψ := by
    rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hψ_fd z).hasFDerivWithinAt)]
    intro u _ v _
    have hsub : (innerSL ℝ ((L : ℝ) • u - gradient U u) -
        innerSL ℝ ((L : ℝ) • v - gradient U v)) (u - v) =
        (L : ℝ) * ‖u - v‖ ^ 2 - ⟪gradient U u - gradient U v, u - v⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply]
      rw [← inner_sub_left, show ((L : ℝ) • u - gradient U u) - ((L : ℝ) • v - gradient U v) =
          (L : ℝ) • (u - v) - (gradient U u - gradient U v) by module,
        inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    have hcs : ⟪gradient U u - gradient U v, u - v⟫_ℝ ≤ (L : ℝ) * ‖u - v‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have h1 := hU_lip.dist_le_mul u v; rw [dist_eq_norm, dist_eq_norm] at h1
        calc ‖gradient U u - gradient U v‖ * ‖u - v‖
            ≤ ((L : ℝ) * ‖u - v‖) * ‖u - v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = (L : ℝ) * ‖u - v‖ ^ 2 := by ring)
    linarith
  have hψ_breg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (fun z ↦ (hψ_fd z).differentiableAt)).mp hψ_conv
  have hφ_breg_le : ∀ u v : Euc(d), bregmanDivergence φ u v ≤ ((L : ℝ) - μ) / 2 * ‖u - v‖ ^ 2 := by
    intro u v; have h1 := hψ_breg_nn u v
    rw [(hψ_fd v).bregmanDivergence_eq] at h1; rw [(hφ_fd v).bregmanDivergence_eq]
    have h1a : ((innerSL ℝ) ((L : ℝ) • v - gradient U v)) (u - v) =
        (L : ℝ) * ⟪v, u - v⟫_ℝ - ⟪gradient U v, u - v⟫_ℝ := by
      rw [innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    have h2a : ((innerSL ℝ) (g v)) (u - v) = ⟪gradient U v, u - v⟫_ℝ - μ * ⟪v, u - v⟫_ℝ := by
      simp only [g, innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
      conv_lhs => rw [show u = v + (u - v) by abel, norm_add_sq_real]
    dsimp only [ψ, φ] at h1 ⊢; rw [h1a] at h1; rw [h2a]; nlinarith
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y; rw [dist_eq_norm, dist_eq_norm]; change ‖g x - g y‖ ≤ ((L : ℝ) - μ) * ‖x - y‖
  have hquad_ineq : ∀ t : ℝ,
      0 ≤ ⟪g x - g y, x - y⟫_ℝ + (((L : ℝ) - μ) * t ^ 2 - 2 * t) * ‖g x - g y‖ ^ 2 := by
    intro t; let z₁ := x - t • (g x - g y); let z₂ := y - t • (g y - g x)
    have hb1 := hφ_breg_nn z₁ y; have hb2 := hφ_breg_nn z₂ x
    have h3p1 := (hφ_fd x).bregmanDivergence_three_point (hφ_fd y) z₁
    have h3p2 := (hφ_fd y).bregmanDivergence_three_point (hφ_fd x) z₂
    have hsymm := (hφ_fd x).bregmanDivergence_add_symm (hφ_fd y)
    have hd1 : (innerSL ℝ (g x) - innerSL ℝ (g y)) (z₁ - x) = -t * ‖g x - g y‖ ^ 2 := by
      rw [show z₁ - x = (-t) • (g x - g y) by simp [z₁], sub_apply, innerSL_apply_apply,
        innerSL_apply_apply, ← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
    have hd2 : (innerSL ℝ (g y) - innerSL ℝ (g x)) (z₂ - y) = -t * ‖g x - g y‖ ^ 2 := by
      rw [show z₂ - y = (-t) • (g y - g x) by simp [z₂], sub_apply, innerSL_apply_apply,
        innerSL_apply_apply, ← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_sub_rev]
    have hxy : (innerSL ℝ (g x) - innerSL ℝ (g y)) (x - y) = ⟪g x - g y, x - y⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    have hyx : (innerSL ℝ (g y) - innerSL ℝ (g x)) (y - x) = ⟪g x - g y, x - y⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply]
      rw [← inner_sub_left, show g y - g x = -(g x - g y) by abel,
        show y - x = -(x - y) by abel, inner_neg_neg]
    have hu1 := (hφ_breg_le z₁ x).trans_eq (by
      rw [show z₁ - x = (-t) • (g x - g y) by simp [z₁], norm_smul, norm_neg,
        Real.norm_eq_abs, mul_pow, sq_abs])
    have hu2 := (hφ_breg_le z₂ y).trans_eq (by
      rw [show z₂ - y = (-t) • (g y - g x) by simp [z₂], norm_smul, norm_neg,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev])
    linarith
  by_cases h0 : g x = g y
  · rw [h0, sub_self, norm_zero]; exact mul_nonneg (sub_nonneg.mpr hμL) (norm_nonneg _)
  · have hpos : 0 < ‖g x - g y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    rcases eq_or_lt_of_le (sub_nonneg.mpr hμL) with hM0 | hMpos
    · exfalso
      have hspec := hquad_ineq ((⟪g x - g y, x - y⟫_ℝ + 1) / (2 * ‖g x - g y‖ ^ 2))
      rw [← hM0, zero_mul, zero_sub] at hspec
      have halg : -(2 * ((⟪g x - g y, x - y⟫_ℝ + 1) / (2 * ‖g x - g y‖ ^ 2))) * ‖g x - g y‖ ^ 2 =
          -(⟪g x - g y, x - y⟫_ℝ + 1) := by field_simp [hpos.ne']
      linarith
    · have hspec := hquad_ineq (((L : ℝ) - μ)⁻¹)
      have halg : (((L : ℝ) - μ) * (((L : ℝ) - μ)⁻¹) ^ 2 - 2 * ((L : ℝ) - μ)⁻¹) *
          ‖g x - g y‖ ^ 2 = -(((L : ℝ) - μ)⁻¹ * ‖g x - g y‖ ^ 2) := by
        field_simp [hMpos.ne']; ring
      rw [halg] at hspec
      have hcs : ((L : ℝ) - μ)⁻¹ * ‖g x - g y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ :=
        (by linarith : ((L : ℝ) - μ)⁻¹ * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ).trans
          (real_inner_le_norm _ _)
      have hmul : ‖g x - g y‖ * ‖g x - g y‖ ≤ (((L : ℝ) - μ) * ‖x - y‖) * ‖g x - g y‖ := by
        calc ‖g x - g y‖ * ‖g x - g y‖
            = ((L : ℝ) - μ) * (((L : ℝ) - μ)⁻¹ * ‖g x - g y‖ ^ 2) := by
                rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, sq]
          _ ≤ ((L : ℝ) - μ) * (‖g x - g y‖ * ‖x - y‖) :=
                mul_le_mul_of_nonneg_left hcs hMpos.le
          _ = (((L : ℝ) - μ) * ‖x - y‖) * ‖g x - g y‖ := by ring
      exact le_of_mul_le_mul_right hmul hpos

/-- **Deterministic gradient-step contraction**: for differentiable `U` with
`StrongConvexOn univ μ U` and `LipschitzWith L (gradient U)` (`(μ : ℝ) ≤ L`), and any step size
`h ≥ 0`,
`‖(x - y) - h • (gradient U x - gradient U y)‖ ≤ max (1 - μ * h) ((L : ℝ) * h - 1) * ‖x - y‖`. -/
theorem norm_sub_smul_gradient_sub_le {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hμL : μ ≤ L)
    {h : ℝ} (hh : 0 ≤ h) (x y : Euc(d)) :
    ‖(x - y) - h • (gradient U x - gradient U y)‖ ≤
      max (1 - μ * h) ((L : ℝ) * h - 1) * ‖x - y‖ := by
  let φ : Euc(d) → ℝ := fun z ↦ U z - (μ / 2) * ‖z‖ ^ 2
  let g : Euc(d) → Euc(d) := fun z ↦ gradient U z - μ • z
  have hg_grad : ∀ z : Euc(d), HasGradientAt φ (g z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hU_diff z).hasGradientAt).sub
      (hasFDerivAt_mul_half_norm_sq μ z) using 1; ext w; simp [g]
  have hbh := baillon_haddad_of_hasGradientAt (strongConvexOn_iff_convex.mp hU_sc) hg_grad
    (lipschitzWith_gradient_sub_smul hU_diff hU_sc hU_lip hμL) y x
  have hmid : ‖(gradient U x - gradient U y) - ((μ + L) / 2) • (x - y)‖ ≤
      (((L : ℝ) - μ) / 2) * ‖x - y‖ := by
    rw [show (gradient U x - gradient U y) - ((μ + L) / 2) • (x - y) =
      (g x - g y) - (((L : ℝ) - μ) / 2) • (x - y) by simp only [g]; module]
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hμL) zero_le_two) (norm_nonneg _))).mp ?_
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg (sub_nonneg.mpr hμL) zero_le_two)]
    have hbh' : ‖g x - g y‖ ^ 2 ≤ ((L : ℝ) - μ) * ⟪g x - g y, x - y⟫_ℝ := hbh
    nlinarith
  rw [show (x - y) - h • (gradient U x - gradient U y) =
    (1 - h * (μ + L) / 2) • (x - y) -
      h • ((gradient U x - gradient U y) - ((μ + L) / 2) • (x - y)) by module]
  calc ‖(1 - h * (μ + L) / 2) • (x - y) -
        h • ((gradient U x - gradient U y) - ((μ + L) / 2) • (x - y))‖
      ≤ ‖(1 - h * (μ + L) / 2) • (x - y)‖ +
          ‖h • ((gradient U x - gradient U y) - ((μ + L) / 2) • (x - y))‖ := norm_sub_le _ _
    _ = |1 - h * (μ + L) / 2| * ‖x - y‖ +
          h * ‖(gradient U x - gradient U y) - ((μ + L) / 2) • (x - y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hh]
    _ ≤ |1 - h * (μ + L) / 2| * ‖x - y‖ + h * ((((L : ℝ) - μ) / 2) * ‖x - y‖) := by gcongr
    _ = (|1 - h * (μ + L) / 2| + h * ((L : ℝ) - μ) / 2) * ‖x - y‖ := by ring
    _ = max (1 - μ * h) ((L : ℝ) * h - 1) * ‖x - y‖ := by
        congr 1
        rcases le_total 0 (1 - h * (μ + L) / 2) with h1 | h1
        · rw [abs_of_nonneg h1, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos h1, max_eq_right (by linarith)]; ring

end GradientStepContraction

/-! ### Section 2: Stationary Langevin short-time discretization bounds -/

section StationaryDiscretization

private lemma memLp_of_hasLaw_gibbsMeasure {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU_sc : StrongConvexOn univ μ U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Euc(d)}
    (hZ : HasLaw Z (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (p : ℝ≥0) : MemLp Z p P :=
  TauCeti.memLp_of_hasFiniteMoment_map hZ.aemeasurable
    (hZ.map_eq ▸ hasFiniteMoment_gibbsMeasure hμ hU_sc p)

private lemma memLp_of_map_eq {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → Euc(d)} {g : Ω' → Euc(d)} {p : ℝ≥0∞}
    (hf : Measurable f) (hg : AEStronglyMeasurable g P') (hmap : P.map f = P'.map g)
    (hg_mem : MemLp g p P') : MemLp f p P := by
  have h1 : MemLp id p (P'.map g) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).mpr hg_mem
  exact (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).mp (hmap ▸ h1)

private lemma hasFiniteMoment_map_of_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Euc(d)} {p : ℝ≥0∞} (hZ : MemLp Z p P) :
    TauCeti.HasFiniteMoment p (P.map Z) := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  have hmap := (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mpr hmap

private lemma toReal_eLpNorm_two_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → Euc(d)} (hu : MemLp u 2 P) :
    (eLpNorm u 2 P).toReal = (∫ ω, ‖u ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two],
    ← ofReal_integral_eq_lintegral_ofReal hu.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma memLp_and_rpow_le_of_lintegral_rpow_enorm {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → Euc(d)}
    (hu_meas : AEStronglyMeasurable u P) {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ ω, ‖u ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal B) :
    MemLp u 2 P ∧ (∫ ω, ‖u ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ B := by
  have hmem : MemLp u 2 P := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_meas,
      ENNReal.toReal_ofNat]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm_two_eq hmem,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_meas,
    ENNReal.toReal_ofNat]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

private lemma rpow_integral_norm_add_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → Euc(d)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, ‖f ω + g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (∫ ω, ‖f ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) + (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  change (∫ ω, ‖(f + g) ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ _
  rw [← toReal_eLpNorm_two_eq (hf.add hg), ← toReal_eLpNorm_two_eq hf,
    ← toReal_eLpNorm_two_eq hg]
  exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩).ne
    (eLpNorm_add_le (by norm_num))).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne)

private lemma measurable_uncurry_langevinFlow {d : ℕ} {U : Euc(d) → ℝ} {L : ℝ≥0}
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀' : Ω → Euc(d)} (hY₀'_meas : Measurable Y₀') :
    Measurable (Function.uncurry fun r ω ↦
      pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀' ω) (max 0 r)) := by
  have h_eval : ∀ r ≥ 0, Measurable (fun ω ↦
      pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀' ω) r) := fun r hr ↦ by
    rw [show (fun ω ↦ pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀' ω) r) =
      fun ω ↦ pathwiseFlow (fun x ↦ -gradient U x)
        (fun u ↦ Matrix.toEuclideanLin (diffSqrt 1) (W u ω)) (Y₀' ω) r from
      funext fun ω ↦ by simp [diffSqrt_one, map_smul]]
    exact (hW.measurable_uncurry_pathwiseFlow hU_lip.neg (diffSqrt 1) hr).comp
      (hY₀'_meas.prodMk measurable_id)
  refine measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ?_)
    (fun r ↦ h_eval (max 0 r) (le_max_left 0 r))
  exact (continuous_pathwiseFlow (fun x ↦ -gradient U x)
    ((continuous_const (y := √2)).smul (hW.continuous_path ω)) (Y₀' ω)).comp
    (continuous_const.max continuous_id)

private lemma norm_enorm_intervalIntegral_le_lintegral {d : ℕ} {f : ℝ → Euc(d)} {a : ℝ}
    (ha : 0 ≤ a) (hf_cont : Continuous f) :
    ‖∫ r in (0 : ℝ)..a, f r‖ₑ ≤ ∫⁻ r in Ioc 0 a, ‖f (max 0 r)‖ₑ ∂volume := by
  have hint : IntegrableOn (fun r ↦ ‖f r‖) (Ioc 0 a) volume :=
    hf_cont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : ‖∫ r in (0 : ℝ)..a, f r‖ ≤ ∫ r in (0 : ℝ)..a, ‖f r‖ :=
    intervalIntegral.norm_integral_le_integral_norm ha
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [intervalIntegral.integral_of_le ha (f := fun r ↦ ‖f r‖),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
    simp [max_eq_right hr.1.le, ofReal_norm]

private lemma memLp_and_rpow_of_minkowski_Ioc {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {f f' : ℝ → Ω → Euc(d)} {g : ℝ → Ω → ℝ} {φ : ℝ → ℝ} {a B : ℝ} (hB : 0 ≤ B)
    (hD_meas : AEStronglyMeasurable (fun ω ↦ ∫ r in (0 : ℝ)..a, f r ω) P)
    (hae_eq : ∀ᵐ ω ∂P, ∀ r, f r ω = f' r ω)
    (hpt : ∀ ω, ‖∫ r in (0 : ℝ)..a, f' r ω‖ₑ ≤
      ∫⁻ r in Ioc 0 a, ENNReal.ofReal (g (max 0 r) ω))
    (hg_meas : Measurable (Function.uncurry fun r ω ↦ ENNReal.ofReal (g (max 0 r) ω)))
    (hslice : ∀ r ∈ Ioc 0 a,
      (∫⁻ ω, ENNReal.ofReal (g (max 0 r) ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (φ r))
    (hφ_int : ∫⁻ r in Ioc 0 a, ENNReal.ofReal (φ r) ≤ ENNReal.ofReal B) :
    MemLp (fun ω ↦ ∫ r in (0 : ℝ)..a, f r ω) 2 P ∧
      (∫ ω, ‖∫ r in (0 : ℝ)..a, f r ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ B := by
  have hg_swap : AEMeasurable
      (Function.uncurry fun ω r ↦ ENNReal.ofReal (g (max 0 r) ω))
      (P.prod (volume.restrict (Ioc 0 a))) :=
    (hg_meas.comp measurable_swap :
      Measurable (Function.uncurry fun ω r ↦ ENNReal.ofReal (g (max 0 r) ω))).aemeasurable
  have h1 : (∫⁻ ω, ‖∫ r in (0 : ℝ)..a, f r ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
      (∫⁻ ω, (∫⁻ r in Ioc 0 a, ENNReal.ofReal (g (max 0 r) ω)) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    have hcongr : (∫⁻ ω, ‖∫ r in (0 : ℝ)..a, f r ω‖ₑ ^ (2 : ℝ) ∂P) =
        ∫⁻ ω, ‖∫ r in (0 : ℝ)..a, f' r ω‖ₑ ^ (2 : ℝ) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_eq] with ω hω
      exact congrArg (fun v : Euc(d) ↦ ‖v‖ₑ ^ (2 : ℝ))
        (intervalIntegral.integral_congr fun r _ ↦ hω r)
    rw [hcongr]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hpt ω) zero_le_two)
      (by positivity)
  have h2 := @TauCeti.lintegral_Lp_lintegral_le Ω ℝ _ _ P (volume.restrict (Ioc 0 a)) _ _
    (fun ω r ↦ ENNReal.ofReal (g (max 0 r) ω)) hg_swap (2 : ℝ) one_le_two
  have h3 : ∫⁻ r in Ioc 0 a,
      (∫⁻ ω, ENNReal.ofReal (g (max 0 r) ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ∂volume ≤
      ∫⁻ r in Ioc 0 a, ENNReal.ofReal (φ r) :=
    setLIntegral_mono' measurableSet_Ioc hslice
  exact memLp_and_rpow_le_of_lintegral_rpow_enorm hD_meas hB ((h1.trans h2).trans (h3.trans hφ_int))

private lemma integrable_gradient_sq_gibbsMeasure {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_sc : StrongConvexOn univ μ U) (hU_lip : LipschitzWith L (gradient U)) :
    Integrable (fun x : Euc(d) ↦ ‖gradient U x‖ ^ 2)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  have hdom : ∀ x : Euc(d), ‖gradient U x‖ ^ 2 ≤
      2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    have h1 := hU_lip.dist_le_mul x 0; rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖gradient U x‖ ≤ ‖gradient U 0‖ + (L : ℝ) * ‖x‖ := by
      linarith [norm_sub_norm_le (gradient U x) (gradient U 0)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖gradient U 0‖ - (L : ℝ) * ‖x‖)]
  exact ((integrable_const _).add
    ((integrable_norm_pow_gibbsMeasure hμ hU_sc 2).const_mul _)).mono'
    (hU_lip.continuous.norm.pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom x)

private lemma memLp_and_rpow_integral_langevin_drift {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P) {s : ℝ} (hs : 0 ≤ s) :
    let Y : ℝ → Ω → Euc(d) := fun r ω ↦
      pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀ ω) r
    MemLp (fun ω ↦ ∫ r in (0 : ℝ)..s, -gradient U (Y r ω)) 2 P ∧
      (∫ ω, ‖∫ r in (0 : ℝ)..s, -gradient U (Y r ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
        s * √((L : ℝ) * d) := by
  have _ := hW.isProbabilityMeasure; have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let Y : ℝ → Ω → Euc(d) := fun r ω ↦
    pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀ ω) r
  let Y₀' := hY₀.aemeasurable.mk Y₀; have hY₀'_ae : Y₀ =ᵐ[P] Y₀' := hY₀.aemeasurable.ae_eq_mk
  let Y' : ℝ → Ω → Euc(d) := fun r ω ↦
    pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀' ω) r
  have hY'_joint := measurable_uncurry_langevinFlow hU_lip hW hY₀.aemeasurable.measurable_mk
  have hD_ae : (fun ω ↦ ∫ r in (0 : ℝ)..s, -gradient U (Y r ω)) =ᵐ[P]
      (fun ω ↦ ∫ r in Ioc 0 s, -gradient U (Y' (max 0 r) ω)) := by
    filter_upwards [hY₀'_ae] with ω (hω : Y₀ ω = Y₀' ω)
    rw [intervalIntegral.integral_of_le hs (f := fun r ↦ -gradient U (Y r ω))]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [Y, Y', hω, max_eq_right hr.1.le]
  have hD_sm : StronglyMeasurable
      (Function.uncurry fun r ω ↦ -gradient U (Y' (max 0 r) ω)) :=
    (hU_lip.continuous.measurable.neg.comp hY'_joint).stronglyMeasurable
  have hD_meas : AEStronglyMeasurable (fun ω ↦ ∫ r in (0 : ℝ)..s, -gradient U (Y r ω)) P :=
    hD_sm.integral_prod_left.aestronglyMeasurable.congr hD_ae.symm
  refine memLp_and_rpow_of_minkowski_Ioc
    (f := fun r ω ↦ -gradient U (Y r ω))
    (f' := fun r ω ↦ -gradient U (Y' r ω))
    (g := fun r ω ↦ ‖gradient U (Y' r ω)‖)
    (φ := fun _ ↦ √((L : ℝ) * d)) (by positivity) hD_meas
    (hY₀'_ae.mono fun ω (hω : Y₀ ω = Y₀' ω) r ↦ by simp only [Y, Y', hω]) (fun ω ↦ ?_)
    ((hU_lip.continuous.measurable.comp hY'_joint).norm.ennreal_ofReal) (fun r hr ↦ ?_)
    (by simp [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hs, mul_comm])
  · refine (norm_enorm_intervalIntegral_le_lintegral hs (hU_lip.continuous.neg.comp
      (continuous_pathwiseFlow _ ((continuous_const (y := √2)).smul (hW.continuous_path ω))
        (Y₀' ω)))).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [ofReal_norm]
    exact eNorm_neg _
  · rw [max_eq_right hr.1.le]
    have hYr_law := hasLaw_langevinFlow_gibbsMeasure hμ hU_diff hU_sc hU_lip hW hY₀ hindep hr.1.le
    have hint_Y : Integrable (fun ω ↦ ‖gradient U (Y r ω)‖ ^ 2) P :=
      (integrable_map_measure (hU_lip.continuous.norm.pow 2).aestronglyMeasurable
        hYr_law.aemeasurable).mp (hYr_law.map_eq.symm ▸
          integrable_gradient_sq_gibbsMeasure hμ hU_sc hU_lip)
    have hfish : ∫ ω, ‖gradient U (Y r ω)‖ ^ 2 ∂P ≤ (L : ℝ) * d :=
      (hYr_law.integral_comp (hU_lip.continuous.norm.pow 2).aestronglyMeasurable) ▸
        integral_norm_gradient_sq_gibbsMeasure_le hμ hU_diff hU_sc hU_lip
    have hlin : (∫⁻ ω, ENNReal.ofReal ‖gradient U (Y' r ω)‖ ^ (2 : ℝ) ∂P) =
        ENNReal.ofReal (∫ ω, ‖gradient U (Y r ω)‖ ^ 2 ∂P) := by
      have hae : (fun ω ↦ ENNReal.ofReal ‖gradient U (Y' r ω)‖ ^ (2 : ℝ)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (‖gradient U (Y r ω)‖ ^ 2) := by
        filter_upwards [hY₀'_ae] with ω hω
        rw [show Y' r ω = Y r ω by simp [Y, Y', hω],
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint_Y (.of_forall fun _ ↦ sq_nonneg _)]
    rw [hlin]
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfish) (by positivity)).trans_eq (by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow])

/-- **Stationary Langevin short-time path displacement bound**: if `Y₀ ~ gibbsMeasure volume 1 U`
is independent of the standard `d`-dimensional Brownian motion `W`, then for every `s ≥ 0`,
`(∫ ω, ‖pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r ω) (Y₀ ω) s - Y₀ ω‖ ^ 2 ∂P)`
`^ (1 / 2 : ℝ)` is at most `s * √((L : ℝ) * d) + √(2 * d * s)`. -/
theorem rpow_integral_norm_langevinFlow_sub_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P) {s : ℝ} (hs : 0 ≤ s) :
    (∫ ω, ‖pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r ω) (Y₀ ω) s -
      Y₀ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ s * √((L : ℝ) * d) + √(2 * d * s) := by
  have _ := hW.isProbabilityMeasure
  let Y : ℝ → Ω → Euc(d) := fun r ω ↦
    pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀ ω) r
  change (∫ ω, ‖Y s ω - Y₀ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ s * √((L : ℝ) * d) + √(2 * d * s)
  have hsplit : (fun ω ↦ Y s ω - Y₀ ω) =
      fun ω ↦ (∫ r in (0 : ℝ)..s, -gradient U (Y r ω)) + √2 • W s ω := by
    funext ω
    have heq : Y s ω = (Y₀ ω + ∫ r in (0 : ℝ)..s, -gradient U (Y r ω)) +
        (((fun _ : ℝ ↦ (√2 : ℝ)) • fun t ↦ W t ω) s -
         ((fun _ : ℝ ↦ (√2 : ℝ)) • fun t ↦ W t ω) 0) :=
      pathwiseFlow_eq_integral hU_lip.neg
        ((continuous_const (y := √2)).smul (hW.continuous_path ω)) (Y₀ ω) s
    have hzero : ((fun _ : ℝ ↦ (√2 : ℝ)) • fun t ↦ W t ω) 0 = 0 := by simp [hW.init_zero ω]
    have hsval : ((fun _ : ℝ ↦ (√2 : ℝ)) • fun t ↦ W t ω) s = √2 • W s ω := rfl
    rw [heq, hzero, sub_zero, hsval]; abel
  obtain ⟨hdrift_mem, hdrift_le⟩ :=
    memLp_and_rpow_integral_langevin_drift hμ hU_diff hU_sc hU_lip hW hY₀ hindep hs
  have hnoise_eq : (fun ω ↦ √2 • W s ω) =
      fun ω ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s ω - W 0 ω) := by
    funext ω; ext i
    change √2 * (W s ω).ofLp i =
      ((Matrix.toEuclideanLin (diffSqrt 1)) (W s ω - W 0 ω)).ofLp i
    simp [Matrix.toEuclideanLin, hW.init_zero ω]
  have hnoise_mem : MemLp (fun ω ↦ √2 • W s ω) 2 P := by
    have h2 := hW.memLp_toEuclideanLin_sub (diffSqrt 1) le_rfl hs two_pos
    rw [ENNReal.ofReal_ofNat] at h2
    exact hnoise_eq ▸ h2
  have hnoise_le : (∫ ω, ‖√2 • W s ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ √(2 * d * s) := by
    simp_rw [congrFun hnoise_eq]
    rw [hW.integral_norm_toEuclideanLin_sub_sq (diffSqrt 1) le_rfl hs,
      trace_transpose_mul_diffSqrt Matrix.PosSemidef.one]
    simp only [Matrix.trace_one, Fintype.card_fin, sub_zero, Real.sqrt_eq_rpow]
    exact le_rfl
  simp_rw [congrFun hsplit]
  exact (rpow_integral_norm_add_sq_le hdrift_mem hnoise_mem).trans (add_le_add hdrift_le hnoise_le)

private lemma memLp_and_rpow_integral_gradient_langevin_sub {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hL : 0 < (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P) {h : ℝ} (hh0 : 0 ≤ h) (hhL : h ≤ 2 / (L : ℝ)) :
    let Y : ℝ → Ω → Euc(d) := fun r ω ↦
      pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀ ω) r
    MemLp (fun ω ↦ ∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))) 2 P ∧
      (∫ ω, ‖∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
        (7 * √2 / 6) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by
  have _ := hW.isProbabilityMeasure; have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let Y : ℝ → Ω → Euc(d) := fun r ω ↦
    pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀ ω) r
  let Y₀' := hY₀.aemeasurable.mk Y₀; have hY₀'_meas := hY₀.aemeasurable.measurable_mk
  have hY₀'_ae : Y₀ =ᵐ[P] Y₀' := hY₀.aemeasurable.ae_eq_mk
  let Y' : ℝ → Ω → Euc(d) := fun r ω ↦
    pathwiseFlow (fun x ↦ -gradient U x) (fun u ↦ √2 • W u ω) (Y₀' ω) r
  have hY'_joint := measurable_uncurry_langevinFlow hU_lip hW hY₀'_meas
  have hD_ae : (fun ω ↦ ∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))) =ᵐ[P]
      (fun ω ↦ ∫ s in Ioc 0 h, (gradient U (Y' (max 0 s) ω) - gradient U (Y₀' ω))) := by
    filter_upwards [hY₀'_ae] with ω (hω : Y₀ ω = Y₀' ω)
    rw [intervalIntegral.integral_of_le hh0 (f := fun s ↦ gradient U (Y s ω) - gradient U (Y₀ ω))]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [Y, Y', hω, max_eq_right hs.1.le]
  have hD_sm : StronglyMeasurable
      (Function.uncurry fun s ω ↦ gradient U (Y' (max 0 s) ω) - gradient U (Y₀' ω)) :=
    ((hU_lip.continuous.measurable.comp hY'_joint).sub
      (hU_lip.continuous.measurable.comp (hY₀'_meas.comp measurable_snd))).stronglyMeasurable
  have hD_meas : AEStronglyMeasurable
      (fun ω ↦ ∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))) P :=
    hD_sm.integral_prod_left.aestronglyMeasurable.congr hD_ae.symm
  let B : ℝ := (7 * √2 / 6) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)
  let g_bnd : ℝ → ℝ := fun s ↦ (L : ℝ) * (s * √((L : ℝ) * d) + √(2 * d * s))
  refine memLp_and_rpow_of_minkowski_Ioc
    (f := fun s ω ↦ gradient U (Y s ω) - gradient U (Y₀ ω))
    (f' := fun s ω ↦ gradient U (Y' s ω) - gradient U (Y₀' ω))
    (g := fun s ω ↦ (L : ℝ) * ‖Y' s ω - Y₀' ω‖)
    (φ := g_bnd) (by positivity) hD_meas
    (hY₀'_ae.mono fun ω (hω : Y₀ ω = Y₀' ω) s ↦ by simp only [Y, Y', hω])
    (fun ω ↦ ?_)
    ((measurable_const.mul (hY'_joint.sub (hY₀'_meas.comp measurable_snd)).norm).ennreal_ofReal)
    (fun s hs ↦ ?_) ?_
  · have hcont : Continuous (fun s ↦ gradient U (Y' s ω) - gradient U (Y₀' ω)) :=
      (hU_lip.continuous.comp (continuous_pathwiseFlow (fun x ↦ -gradient U x)
        ((continuous_const (y := √2)).smul (hW.continuous_path ω)) (Y₀' ω))).sub
        (continuous_const (y := gradient U (Y₀' ω)))
    refine (norm_enorm_intervalIntegral_le_lintegral hh0 hcont).trans
      (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
    rw [← ofReal_norm, max_eq_right hs.1.le]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [dist_eq_norm] using hU_lip.dist_le_mul (Y' s ω) (Y₀' ω))
  · rw [max_eq_right hs.1.le]
    have hYs_law := hasLaw_langevinFlow_gibbsMeasure hμ hU_diff hU_sc hU_lip hW hY₀ hindep hs.1.le
    have hsub_mem : MemLp (fun ω ↦ Y s ω - Y₀ ω) 2 P :=
      (memLp_of_hasLaw_gibbsMeasure hμ hU_sc hYs_law 2).sub
        (memLp_of_hasLaw_gibbsMeasure hμ hU_sc hY₀ 2)
    have hint_s : Integrable (fun ω ↦ ((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2) P := by
      rw [show (fun ω ↦ ((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2) =
        fun ω ↦ (L : ℝ) ^ 2 * ‖Y s ω - Y₀ ω‖ ^ 2 from funext fun ω ↦ by ring]
      exact hsub_mem.norm.integrable_sq.const_mul _
    have hlin : (∫⁻ ω, ENNReal.ofReal ((L : ℝ) * ‖Y' s ω - Y₀' ω‖) ^ (2 : ℝ) ∂P) =
        ENNReal.ofReal (∫ ω, ((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2 ∂P) := by
      have hae : (fun ω ↦ ENNReal.ofReal ((L : ℝ) * ‖Y' s ω - Y₀' ω‖) ^ (2 : ℝ)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2) := by
        filter_upwards [hY₀'_ae] with ω hω
        rw [show Y' s ω = Y s ω by simp [Y, Y', hω], hω,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ sq_nonneg _)]
    have heq_int : (∫ ω, ((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2 ∂P) ^ (1 / (2 : ℝ)) =
        (L : ℝ) * (∫ ω, ‖Y s ω - Y₀ ω‖ ^ 2 ∂P) ^ (1 / (2 : ℝ)) := by
      rw [show (fun ω ↦ ((L : ℝ) * ‖Y s ω - Y₀ ω‖) ^ 2) =
        fun ω ↦ (L : ℝ) ^ 2 * ‖Y s ω - Y₀ ω‖ ^ 2 from funext fun ω ↦ by ring,
        integral_const_mul,
        Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul L.coe_nonneg]; norm_num
    have hle_gbnd := heq_int ▸ mul_le_mul_of_nonneg_left
      (rpow_integral_norm_langevinFlow_sub_le hμ hU_diff hU_sc hU_lip hW hY₀ hindep hs.1.le)
      L.coe_nonneg
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle_gbnd
  · have hg_cont : Continuous g_bnd := by dsimp only [g_bnd]; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          dsimp [g_bnd]; have := hs.1.le; positivity),
      ← intervalIntegral.integral_of_le hh0 (f := g_bnd)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (L : ℝ) * √((L : ℝ) * d) * s) volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 h
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ (L : ℝ) * √(2 * d) * s ^ (1 / (2 : ℝ))) volume 0 h :=
      (continuous_const.mul
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num)))).intervalIntegrable 0 h
    have hrew : ∫ s in (0 : ℝ)..h, g_bnd s =
        ∫ s in (0 : ℝ)..h, ((L : ℝ) * √((L : ℝ) * d) * s +
          (L : ℝ) * √(2 * d) * s ^ (1 / (2 : ℝ))) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hh0] at hs; dsimp only [g_bnd]
        rw [show (2 : ℝ) * (d : ℝ) * s = s * (2 * d) by ring, Real.sqrt_mul hs.1,
          ← Real.sqrt_eq_rpow s]; ring
    rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have hLh : √((L : ℝ) * h) ≤ √2 := Real.sqrt_le_sqrt ((le_div_iff₀' hL).mp hhL)
    have hpow_h : h ^ 2 / 2 = (1 / 2) * √h * h ^ (3 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hh0 with rfl | hh_pos
      · simp
      · rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hh_pos,
          show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]; ring
    have hterm1 : ((L : ℝ) * √((L : ℝ) * d)) * (h ^ 2 / 2) ≤
        (√2 / 2) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by
      rw [hpow_h, Real.sqrt_mul L.coe_nonneg, Real.mul_rpow (by positivity) (Nat.cast_nonneg d),
        ← Real.rpow_natCast h 3, ← Real.rpow_mul hh0,
        show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num, ← Real.sqrt_eq_rpow d]
      calc ((L : ℝ) * (√(L : ℝ) * √d)) * ((1 / 2) * √h * h ^ (3 / 2 : ℝ))
          = (1 / 2) * (L : ℝ) * (√(L : ℝ) * √h) * (h ^ (3 / 2 : ℝ) * √d) := by ring
        _ = (1 / 2) * (L : ℝ) * √((L : ℝ) * h) * (h ^ (3 / 2 : ℝ) * √d) := by
            rw [← Real.sqrt_mul L.coe_nonneg h]
        _ ≤ (1 / 2) * (L : ℝ) * √2 * (h ^ (3 / 2 : ℝ) * √d) := by gcongr
        _ = (√2 / 2) * (L : ℝ) * (h ^ (3 / 2 : ℝ) * √d) := by ring
    have hterm2 : ((L : ℝ) * √(2 * d)) * (h ^ (1 / 2 + 1 : ℝ) / (1 / 2 + 1)) =
        (2 * √2 / 3) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, Real.mul_rpow (by positivity) (Nat.cast_nonneg d),
        ← Real.rpow_natCast h 3, ← Real.rpow_mul hh0, ← Real.sqrt_eq_rpow d]; norm_num; ring
    rw [hterm2]
    calc ((L : ℝ) * √((L : ℝ) * d)) * (h ^ 2 / 2) +
          (2 * √2 / 3) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)
        ≤ (√2 / 2) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
            (2 * √2 / 3) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := add_le_add hterm1 le_rfl
      _ = B := by dsimp only [B]; ring

/-- **Stationary Langevin short-time drift discretization bound (sharp `(7 * √2 / 6)`
constant)**: for `Y₀ ~ gibbsMeasure volume 1 U` independent of standard Brownian motion `W`,
`0 < L`, and `0 ≤ h ≤ 2 / (L : ℝ)`,
`(∫ ω, ‖∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)`
is at most `(7 * √2 / 6) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)`. -/
theorem rpow_integral_norm_integral_gradient_langevinFlow_sub_le_sharp {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hL : 0 < (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P) {h : ℝ} (hh0 : 0 ≤ h) (hhL : h ≤ 2 / (L : ℝ)) :
    (∫ ω, ‖∫ s in (0 : ℝ)..h,
      (gradient U (pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r ω) (Y₀ ω) s) -
        gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (7 * √2 / 6) * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) :=
  (memLp_and_rpow_integral_gradient_langevin_sub hμ hU_diff hU_sc hU_lip hL hW hY₀ hindep
    hh0 hhL).2

/-- **Stationary Langevin short-time drift discretization bound (`1.65` constant)**:
for `Y₀ ~ gibbsMeasure volume 1 U` independent of standard Brownian motion `W`, `0 < L`, and
`0 ≤ h ≤ 2 / (L : ℝ)`,
`(∫ ω, ‖∫ s in (0 : ℝ)..h, (gradient U (Y s ω) - gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)`
is at most `1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)`. -/
theorem rpow_integral_norm_integral_gradient_langevinFlow_sub_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hL : 0 < (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P) {h : ℝ} (hh0 : 0 ≤ h) (hhL : h ≤ 2 / (L : ℝ)) :
    (∫ ω, ‖∫ s in (0 : ℝ)..h,
      (gradient U (pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r ω) (Y₀ ω) s) -
        gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by
  have hsharp := rpow_integral_norm_integral_gradient_langevinFlow_sub_le_sharp
    hμ hU_diff hU_sc hU_lip hL hW hY₀ hindep hh0 hhL
  have hconst : 7 * √2 / 6 ≤ (1.65 : ℝ) :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mp
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  calc (∫ ω, ‖∫ s in (0 : ℝ)..h,
        (gradient U (pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r ω) (Y₀ ω) s) -
          gradient U (Y₀ ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
      ≤ (7 * √2 / 6) * ((L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)) := by
          simpa only [mul_assoc] using hsharp
    _ ≤ 1.65 * ((L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by ring

end StationaryDiscretization

/-! ### Section 3: Dalalyan–Karagulyan Proposition 2 (perturbed ULA `W₂` contraction) -/

section PerturbedUlaContraction

private lemma indepFun_comp_measurePreserving {Ω Ω' β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g P)
    {φ : Ω' → Ω} (hmp : MeasurePreserving φ P' P) :
    IndepFun (f ∘ φ) (g ∘ φ) P' := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp hmp.measurable).aemeasurable (hg.comp hmp.measurable).aemeasurable,
    show P'.map (fun ω' ↦ ((f ∘ φ) ω', (g ∘ φ) ω')) = P.map (fun ω ↦ (f ω, g ω)) from by
      change P'.map ((fun ω ↦ (f ω, g ω)) ∘ φ) = P.map (fun ω ↦ (f ω, g ω))
      rw [← Measure.map_map (hf.prodMk hg) hmp.measurable, hmp.map_eq],
    ← Measure.map_map hf hmp.measurable, ← Measure.map_map hg hmp.measurable, hmp.map_eq]
  exact h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

private lemma isStandardBrownianVec_comp_measurePreserving {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ : Ω' → Ω} (hmp : MeasurePreserving φ P' P) :
    IsStandardBrownianVec (fun s ω' ↦ W s (φ ω')) P' := by
  have _ := hW.isProbabilityMeasure
  have _ : IsProbabilityMeasure P' :=
    ⟨(hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ⟩
  refine ⟨fun ω' ↦ hW.init_zero (φ ω'), fun ω' ↦ hW.continuous_path (φ ω'),
    fun t ↦ (hW.measurable_eval t).comp hmp.measurable,
    fun i ↦ ⟨fun I ↦ ((hW.coord_preBrownian i).hasLaw I).comp hmp.hasLaw⟩, ?_⟩
  have hmeas : ∀ i : Fin d, Measurable (fun (η : Ω) (t : ℝ≥0) ↦ W t η i) := fun i ↦
    .of_eval fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval t)
  change iIndepFun (fun i ↦ (fun (η : Ω) (t : ℝ≥0) ↦ W t η i) ∘ φ) P'
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hmeas i).comp hmp.measurable).aemeasurable]
  calc P'.map (fun ω (i : Fin d) ↦ ((fun η (t : ℝ≥0) ↦ W t η i) ∘ φ) ω)
      = P'.map ((fun η (i : Fin d) (t : ℝ≥0) ↦ W t η i) ∘ φ) := rfl
    _ = P.map (fun η (i : Fin d) (t : ℝ≥0) ↦ W t η i) := by
        rw [← Measure.map_map (.of_eval hmeas) hmp.measurable, hmp.map_eq]
    _ = Measure.pi fun i ↦ P.map (fun η (t : ℝ≥0) ↦ W t η i) :=
        hW.coord_indep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable
    _ = Measure.pi fun i ↦ P'.map ((fun η (t : ℝ≥0) ↦ W t η i) ∘ φ) := by
        congr 1; funext i; rw [← hmp.map_eq, Measure.map_map (hmeas i) hmp.measurable]

private lemma rpow_integral_norm_add₃_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ : Ω → Euc(d)} (hf₁ : MemLp f₁ 2 P) (hf₂ : MemLp f₂ 2 P) (hf₃ : MemLp f₃ 2 P) :
    (∫ ω, ‖f₁ ω + f₂ ω + f₃ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (∫ ω, ‖f₁ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) + (∫ ω, ‖f₂ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        (∫ ω, ‖f₃ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
  (rpow_integral_norm_add_sq_le (hf₁.add hf₂) hf₃).trans
    (add_le_add (rpow_integral_norm_add_sq_le hf₁ hf₂) le_rfl)

private lemma sq_integral_le_integral_sq_of_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Euc(d)} (hf : MemLp f 2 P) :
    ‖∫ ω, f ω ∂P‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, f ω ∂P‖ ≤ ∫ ω, ‖f ω‖ ∂P := norm_integral_le_integral_norm f
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ zero_le_one)
    (by convert hf.norm; norm_num) (memLp_const (1 : ℝ))
  simp only [mul_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul, show ((1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 1 by norm_num] at hcs
  have hpow := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2
  have hsq_id : ((∫ a, ‖f a‖ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂P := by
    simp_rw [Real.rpow_two]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hpow.trans_eq hsq_id)

private lemma eLpNorm_edist_two_sq_eq_ofReal_integral {d : ℕ} (γ : Measure (Euc(d) × Euc(d)))
    (hγ_int : Integrable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) γ) :
    (eLpNorm (fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) 2 γ) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ) := by
  have h1 := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
    measurable_edist.aemeasurable (f := fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) (μ := γ)
  have h2 := TauCeti.lintegral_edist_sq_eq_ofReal_integral hγ_int
  simp only [ENNReal.rpow_two, ENNReal.toReal_ofNat] at h1 ⊢
  exact h1.trans h2

private lemma integral_inner_eq_zero_on_coupling {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ζ_det ζ_stoch R : Ω → Euc(d)}
    (hX : MemLp X 2 P) (hζ_det : MemLp ζ_det 2 P) (hζ_stoch : MemLp ζ_stoch 2 P)
    (hR : HasLaw R (stdGaussian (Euc(d))) P)
    (horth : ∀ v : Ω → Euc(d), MemLp v 2 P →
      Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, ζ_det ω, R ω)) inferInstance] v →
      ∫ ω, ⟪v ω, ζ_stoch ω⟫_ℝ ∂P = 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ψ : Ω₀ → Euc(d) × Euc(d)} (hψ_meas : Measurable ψ)
    (hmap_eq : P₀.map ψ = P.map (fun ω ↦ (hX.aemeasurable.mk X ω, hR.aemeasurable.mk R ω)))
    {F₀ : Ω₀ → Euc(d)} (hF₀ : MemLp F₀ 2 P₀) :
    let X' : Ω → Euc(d) := hX.aemeasurable.mk X
    let zd' : Ω → Euc(d) := hζ_det.aemeasurable.mk ζ_det
    let zs' : Ω → Euc(d) := hζ_stoch.aemeasurable.mk ζ_stoch
    let R' : Ω → Euc(d) := hR.aemeasurable.mk R
    let μ_XR_Z := P.map (fun ω ↦ ((X' ω, R' ω), (zd' ω, zs' ω)))
    let P_full := P₀ ⊗ₘ (μ_XR_Z.condKernel.comap ψ hψ_meas)
    ∫ p : Ω₀ × (Euc(d) × Euc(d)), ⟪F₀ p.1, p.2.2⟫_ℝ ∂P_full = 0 := by
  let X' := hX.aemeasurable.mk X; let zd' := hζ_det.aemeasurable.mk ζ_det
  let zs' := hζ_stoch.aemeasurable.mk ζ_stoch; let R' := hR.aemeasurable.mk R
  have hX'_m := hX.aemeasurable.measurable_mk; have hzd'_m := hζ_det.aemeasurable.measurable_mk
  have hzs'_m := hζ_stoch.aemeasurable.measurable_mk; have hR'_m := hR.aemeasurable.measurable_mk
  have hX'_ae := hX.aemeasurable.ae_eq_mk; have hzs'_ae := hζ_stoch.aemeasurable.ae_eq_mk
  have hR'_ae := hR.aemeasurable.ae_eq_mk; have hzs'_mem : MemLp zs' 2 P := hζ_stoch.ae_eq hzs'_ae
  let φ_Ω : Ω → (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) :=
    fun ω ↦ ((X' ω, R' ω), (zd' ω, zs' ω))
  have hφ_Ω_m : Measurable φ_Ω := (hX'_m.prodMk hR'_m).prodMk (hzd'_m.prodMk hzs'_m)
  let μ_XR_Z := P.map φ_Ω
  have hdis := Measure.disintegrate μ_XR_Z
  let κ := μ_XR_Z.condKernel.comap ψ hψ_meas; let P_full := P₀ ⊗ₘ κ
  have hfst_eq : μ_XR_Z.fst = P.map (fun ω ↦ (X' ω, R' ω)) := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ_Ω_m]; rfl
  have hmap_fst : P₀.map ψ = μ_XR_Z.fst := hmap_eq.trans hfst_eq.symm
  have hproj_map : P_full.map (Prod.map ψ id) = μ_XR_Z := by
    rw [Measure.map_prodMap_compProd_comap P₀ μ_XR_Z.condKernel hψ_meas, hmap_fst, hdis]
  have hzs_full_mem : MemLp (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ p.2.2) 2 P_full :=
    memLp_of_map_eq (measurable_snd.comp measurable_snd) hzs'_m.aestronglyMeasurable (by
      change P_full.map ((Prod.snd ∘ Prod.snd) ∘ Prod.map ψ id) =
        P.map ((Prod.snd ∘ Prod.snd) ∘ φ_Ω)
      rw [← Measure.map_map (measurable_snd.comp measurable_snd) (hψ_meas.prodMap measurable_id),
        ← Measure.map_map (measurable_snd.comp measurable_snd) hφ_Ω_m, hproj_map]) hzs'_mem
  have hF_full_mem := hF₀.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd P₀ κ⟩
  have hint_prod : Integrable (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ ⟪F₀ p.1, p.2.2⟫_ℝ) P_full :=
    (hF_full_mem.norm.integrable_mul hzs_full_mem.norm).mono'
      (hF_full_mem.aestronglyMeasurable.inner hzs_full_mem.aestronglyMeasurable)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hint_μ : Integrable (fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ q.2.2)
      (μ_XR_Z.fst ⊗ₘ μ_XR_Z.condKernel) := by
    rw [hdis]
    exact (integrable_map_measure (measurable_snd.comp measurable_snd).aestronglyMeasurable
      hφ_Ω_m.aemeasurable).mpr (hzs'_mem.integrable one_le_two)
  have hint_sq_μ : Integrable (fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ ‖q.2.2‖ ^ 2)
      (μ_XR_Z.fst ⊗ₘ μ_XR_Z.condKernel) := by
    rw [hdis]
    exact (integrable_map_measure
      ((measurable_snd.comp measurable_snd).norm.pow_const 2).aestronglyMeasurable
      hφ_Ω_m.aemeasurable).mpr hzs'_mem.norm.integrable_sq
  have hae_int_cond := (MeasureTheory.Measure.integrable_compProd_iff
    hint_μ.aestronglyMeasurable).mp hint_μ |>.1
  have hae_sq_cond := (MeasureTheory.Measure.integrable_compProd_iff
    hint_sq_μ.aestronglyMeasurable).mp hint_sq_μ |>.1
  let m_raw : Euc(d) × Euc(d) → Euc(d) :=
    fun x ↦ ∫ z : Euc(d) × Euc(d), z.2 ∂(μ_XR_Z.condKernel x)
  have hm_aestr := (MeasureTheory.Integrable.integral_compProd hint_μ).aestronglyMeasurable
  let v₀ := hm_aestr.aemeasurable.mk m_raw; have hv₀_m := hm_aestr.aemeasurable.measurable_mk
  have hv₀_ae : m_raw =ᵐ[μ_XR_Z.fst] v₀ := hm_aestr.aemeasurable.ae_eq_mk
  have hv₀_mem_fst : MemLp v₀ 2 μ_XR_Z.fst := by
    refine (memLp_two_iff_integrable_sq_norm hv₀_m.aestronglyMeasurable).mpr ?_
    have hdom : ∀ᵐ x ∂μ_XR_Z.fst,
        ‖v₀ x‖ ^ 2 ≤ ∫ z : Euc(d) × Euc(d), ‖z.2‖ ^ 2 ∂(μ_XR_Z.condKernel x) := by
      filter_upwards [hv₀_ae, hae_sq_cond] with x hx hsq_x; rw [← hx]
      exact sq_integral_le_integral_sq_of_memLp
        ((memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).mpr hsq_x)
    exact (MeasureTheory.Integrable.integral_compProd hint_sq_μ).mono'
      (hv₀_m.norm.pow_const 2).aestronglyMeasurable
      (hdom.mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hv'_mem : MemLp (fun ω ↦ v₀ (X' ω, R' ω)) 2 P := by
    have h1 : MemLp v₀ 2 (P.map fun ω ↦ (X' ω, R' ω)) := hfst_eq ▸ hv₀_mem_fst
    exact (memLp_map_measure_iff hv₀_m.aestronglyMeasurable
      (hX'_m.prodMk hR'_m).aemeasurable).mp h1
  let v : Ω → Euc(d) := fun ω ↦ v₀ (X ω, R ω)
  have hv_ae : v =ᵐ[P] fun ω ↦ v₀ (X' ω, R' ω) := by
    filter_upwards [hX'_ae, hR'_ae] with ω h1 h2
    change v₀ (X ω, R ω) = v₀ (X' ω, R' ω); rw [h1, h2]
  have horth_v := horth v (hv'_mem.ae_eq hv_ae.symm)
    ((hv₀_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hint_v_zs : Integrable (fun ω ↦ ⟪v₀ (X' ω, R' ω), zs' ω⟫_ℝ) P :=
    (hv'_mem.norm.integrable_mul hzs'_mem.norm).mono'
      ((hv₀_m.comp (hX'_m.prodMk hR'_m)).aestronglyMeasurable.inner hzs'_m.aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hv₀_sq_zero : ∫ x, ‖v₀ x‖ ^ 2 ∂μ_XR_Z.fst = 0 := by
    have h1a : ∫ ω, ⟪v ω, zs' ω⟫_ℝ ∂P = 0 := by
      rw [← horth_v]
      exact integral_congr_ae
        (hzs'_ae.mono fun ω (h : ζ_stoch ω = zs' ω) ↦ by dsimp only; rw [h])
    have h1 : ∫ ω, ⟪v₀ (X' ω, R' ω), zs' ω⟫_ℝ ∂P = 0 := by
      rw [← h1a]
      exact integral_congr_ae
        (hv_ae.mono fun ω (h : v ω = v₀ (X' ω, R' ω)) ↦ by dsimp only; rw [h])
    have hm_in_μ : AEStronglyMeasurable
        (fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ ⟪v₀ q.1, q.2.2⟫_ℝ) (P.map φ_Ω) :=
      ((hv₀_m.comp (measurable_fst :
          Measurable fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦
            q.1)).aestronglyMeasurable.inner
        ((measurable_snd :
          Measurable fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ q.2).snd.aestronglyMeasurable))
    have hint_v_μ : Integrable
        (fun q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ ⟪v₀ q.1, q.2.2⟫_ℝ)
        (μ_XR_Z.fst ⊗ₘ μ_XR_Z.condKernel) := by
      rw [hdis]; exact (integrable_map_measure hm_in_μ hφ_Ω_m.aemeasurable).mpr hint_v_zs
    have hφ_map : ∫ q : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)), ⟪v₀ q.1, q.2.2⟫_ℝ ∂(P.map φ_Ω) =
        ∫ ω, ⟪v₀ (X' ω, R' ω), zs' ω⟫_ℝ ∂P :=
      integral_map hφ_Ω_m.aemeasurable hm_in_μ
    have hcomp_v := MeasureTheory.Measure.integral_compProd hint_v_μ
    rw [hdis] at hcomp_v
    have h2 : ∫ ω, ⟪v₀ (X' ω, R' ω), zs' ω⟫_ℝ ∂P = ∫ x, ‖v₀ x‖ ^ 2 ∂μ_XR_Z.fst := by
      rw [← hφ_map, hcomp_v]
      refine integral_congr_ae ?_
      filter_upwards [hv₀_ae, hae_int_cond] with x hx hint_x
      have hcomm := (innerSL ℝ (v₀ x)).integral_comp_comm hint_x
      simp only [innerSL_apply_apply] at hcomm
      rw [hcomm]; change ⟪v₀ x, m_raw x⟫_ℝ = ‖v₀ x‖ ^ 2; rw [hx, real_inner_self_eq_norm_sq]
    linarith
  have hm_zero_fst : ∀ᵐ x ∂μ_XR_Z.fst, m_raw x = 0 := by
    have hv₀_zero := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (‖v₀ x‖))
      hv₀_mem_fst.norm.integrable_sq).mp hv₀_sq_zero
    filter_upwards [hv₀_ae, hv₀_zero] with x hx hsq
    rw [hx]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcomp : ∫ p : Ω₀ × (Euc(d) × Euc(d)), ⟪F₀ p.1, p.2.2⟫_ℝ ∂(P₀ ⊗ₘ κ) =
      ∫ q : Ω₀, ∫ z : Euc(d) × Euc(d), ⟪F₀ q, z.2⟫_ℝ ∂(κ q) ∂P₀ :=
    MeasureTheory.Measure.integral_compProd hint_prod
  change ∫ p : Ω₀ × (Euc(d) × Euc(d)), ⟪F₀ p.1, p.2.2⟫_ℝ ∂(P₀ ⊗ₘ κ) = 0
  rw [hcomp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_of_ae_map hψ_meas.aemeasurable (hmap_fst ▸ hm_zero_fst),
    ae_of_ae_map hψ_meas.aemeasurable (hmap_fst ▸ hae_int_cond)] with q hmq hint_q
  change ∫ z : Euc(d) × Euc(d), ⟪F₀ q, z.2⟫_ℝ ∂(μ_XR_Z.condKernel (ψ q)) = 0
  have hcomm := (innerSL ℝ (F₀ q)).integral_comp_comm hint_q
  simp only [innerSL_apply_apply] at hcomm
  rw [hcomm]; change ⟪F₀ q, m_raw (ψ q)⟫_ℝ = 0; rw [hmq, inner_zero_right]

/-- **Dalalyan–Karagulyan (2019) Proposition 2 (squared `W₂` one-step bound for perturbed ULA)**:
for differentiable, `μ`-strongly convex `U` (`0 < μ`) with `L`-Lipschitz gradient (`(μ : ℝ) ≤ L`),
step size `0 < h ≤ 2 / (L : ℝ)`, `X, ζ_det, ζ_stoch ∈ L²(P)`, `R ~ stdGaussian (Euc(d))`
independent of `(X, ζ_det)`, and `ζ_stoch` orthogonal to `L²(σ(X, ζ_det, R))`,
`(W₂(Law(X_next), gibbsMeasure volume 1 U)) ^ 2 ≤`
`(ρ * W₂(Law(X), gibbsMeasure volume 1 U) + 1.65 * L * (h ^ 3 * d) ^ (1 / 2) +`
`h * ‖ζ_det‖_{L²}) ^ 2 + h ^ 2 * ‖ζ_stoch‖_{L²} ^ 2`, where
`ρ = max (1 - μ * h) ((L : ℝ) * h - 1)`. -/
theorem wassersteinEDist_sq_perturbedUla_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hμL : μ ≤ L)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 2 / (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ζ_det ζ_stoch R : Ω → Euc(d)}
    (hX : MemLp X 2 P) (hζ_det : MemLp ζ_det 2 P) (hζ_stoch : MemLp ζ_stoch 2 P)
    (hR : HasLaw R (stdGaussian (Euc(d))) P)
    (hindep : IndepFun R (fun ω ↦ (X ω, ζ_det ω)) P)
    (horth : ∀ v : Ω → Euc(d), MemLp v 2 P →
      Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, ζ_det ω, R ω)) inferInstance] v →
      ∫ ω, ⟪v ω, ζ_stoch ω⟫_ℝ ∂P = 0) :
    (TauCeti.wassersteinEDist 2
      (Measure.map (fun ω ↦ X ω - h • gradient U (X ω) + h • ζ_det ω +
        h • ζ_stoch ω + √(2 * h) • R ω) P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ^ 2 ≤
      (max (1 - μ * h) ((L : ℝ) * h - 1) *
          (TauCeti.wassersteinEDist 2 (Measure.map X P)
            (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal +
        1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
        h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 +
      h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P := by
  have hL_pos : 0 < (L : ℝ) := hμ.trans_le hμL
  let gibbs : Measure (Euc(d)) := MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U
  have _ : IsProbabilityMeasure gibbs := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let ν : Measure (Euc(d)) := Measure.map X P
  have hν_mom := hasFiniteMoment_map_of_memLp hX
  have hπ_mom := hasFiniteMoment_gibbsMeasure hμ hU_sc 2
  have hW_ne_top : TauCeti.wassersteinEDist 2 ν gibbs ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hπ_mom).mp hν_mom
  let X' := hX.aemeasurable.mk X; let zd' := hζ_det.aemeasurable.mk ζ_det
  let zs' := hζ_stoch.aemeasurable.mk ζ_stoch; let R' := hR.aemeasurable.mk R
  have hX'_m := hX.aemeasurable.measurable_mk; have hzd'_m := hζ_det.aemeasurable.measurable_mk
  have hzs'_m := hζ_stoch.aemeasurable.measurable_mk; have hR'_m := hR.aemeasurable.measurable_mk
  have hX'_ae := hX.aemeasurable.ae_eq_mk; have hzd'_ae := hζ_det.aemeasurable.ae_eq_mk
  have hzs'_ae := hζ_stoch.aemeasurable.ae_eq_mk; have hR'_ae := hR.aemeasurable.ae_eq_mk
  have hzd'_mem : MemLp zd' 2 P := hζ_det.ae_eq hzd'_ae
  have hzs'_mem : MemLp zs' 2 P := hζ_stoch.ae_eq hzs'_ae
  have hR'_law : HasLaw R' (stdGaussian (Euc(d))) P :=
    ⟨hR'_m.aemeasurable, (Measure.map_congr hR'_ae).symm.trans hR.map_eq⟩
  have hind_R'X' : IndepFun R' X' P :=
    (hindep.comp measurable_id measurable_fst).congr hR'_ae hX'_ae
  let X_next : Ω → Euc(d) := fun ω ↦
    X ω - h • gradient U (X ω) + h • ζ_det ω + h • ζ_stoch ω + √(2 * h) • R ω
  let X_next' : Ω → Euc(d) := fun ω ↦
    X' ω - h • gradient U (X' ω) + h • zd' ω + h • zs' ω + √(2 * h) • R' ω
  have hmap_next : P.map X_next = P.map X_next' := by
    refine Measure.map_congr ?_
    filter_upwards [hX'_ae, hzd'_ae, hzs'_ae, hR'_ae] with ω h1 h2 h3 h4
    change X ω - h • gradient U (X ω) + h • ζ_det ω + h • ζ_stoch ω + √(2 * h) • R ω =
      X' ω - h • gradient U (X' ω) + h • zd' ω + h • zs' ω + √(2 * h) • R' ω
    rw [h1, h2, h3, h4]
  obtain ⟨Ω_W, mΩ_W, P_W, W, hW⟩ := exists_isStandardBrownianVec d
  let _ := mΩ_W; have _ := hW.isProbabilityMeasure
  let ρ : ℝ := max (1 - μ * h) ((L : ℝ) * h - 1)
  have hρ_nn : 0 ≤ ρ := by
    rcases le_total 0 (1 - μ * h) with h1 | h1
    · exact le_max_of_le_left h1
    · exact le_max_of_le_right (by nlinarith)
  let w₀ : ℝ := (TauCeti.wassersteinEDist 2 ν gibbs).toReal
  have hzd_int_eq : ∫ ω, ‖zd' ω‖ ^ 2 ∂P = ∫ ω, ‖ζ_det ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hzd'_ae] with ω (hω : ζ_det ω = zd' ω)
    rw [hω]
  have hzs_int_eq : ∫ ω, ‖zs' ω‖ ^ 2 ∂P = ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hzs'_ae] with ω (hω : ζ_stoch ω = zs' ω)
    rw [hω]
  have hzd_zs_orth : ∫ ω, ⟪zd' ω, zs' ω⟫_ℝ ∂P = 0 := by
    have h0 := horth ζ_det hζ_det
      ((measurable_fst.comp measurable_snd).comp (measurable_iff_comap_le.mpr le_rfl))
    have h1 : ∫ ω, ⟪zd' ω, ζ_stoch ω⟫_ℝ ∂P = 0 := by
      rw [← h0]; refine integral_congr_ae ?_
      filter_upwards [hzd'_ae] with ω hω
      rw [hω]
    rw [← h1]; refine integral_congr_ae ?_
    filter_upwards [hzs'_ae] with ω hω
    rw [hω]
  have heps_bound : ∀ ε : ℝ, 0 < ε →
      (TauCeti.wassersteinEDist 2 (P.map X_next) gibbs).toReal ^ 2 ≤
        (ρ * (w₀ + ε) + 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
          h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 +
        h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P := by
    intro ε hε
    have hW_lt : TauCeti.wassersteinEDist 2 ν gibbs < ENNReal.ofReal (w₀ + ε) := by
      rw [← ENNReal.ofReal_toReal hW_ne_top]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    obtain ⟨γ, hγ_coup, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW_lt
    have _ : IsProbabilityMeasure γ :=
      ⟨by rw [← Measure.fst_univ, hγ_coup.fst_eq]; exact measure_univ⟩
    have hγ_int : Integrable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) γ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hγ_coup.fst_eq ▸ hν_mom) (hγ_coup.snd_eq ▸ hπ_mom)
    have hγ_cost_le : (∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ) ^ (1 / 2 : ℝ) ≤ w₀ + ε := by
      have h2 := (ENNReal.rpow_le_rpow hγ_lt.le zero_le_two).trans_eq
        (by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two])
      have h3 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
        ((eLpNorm_edist_two_sq_eq_ofReal_integral γ hγ_int) ▸ h2)
      refine
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) h3 (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    let Ω₀ := (Euc(d) × Euc(d)) × Ω_W; let P₀ := γ.prod P_W
    let ψ : Ω₀ → Euc(d) × Euc(d) := fun q ↦ (q.1.1, (1 / √h) • W h q.2)
    have hψ_meas : Measurable ψ := (measurable_fst.comp measurable_fst).prodMk
      (((hW.measurable_eval h).comp measurable_snd).const_smul (1 / √h))
    have hW_std : P_W.map (fun ω_W ↦ (1 / √h) • W h ω_W) = stdGaussian (Euc(d)) := by
      have hlaw_Wh := (hW.hasLaw_sub_smul_stdGaussian le_rfl hh_pos.le).map_eq
      simp only [hW.init_zero, sub_zero] at hlaw_Wh
      rw [show (fun ω_W ↦ (1 / √h) • W h ω_W) =
          (fun y : Euc(d) ↦ (1 / √h) • y) ∘ (fun ω_W ↦ W h ω_W) from rfl,
        ← Measure.map_map (measurable_const_smul _) (hW.measurable_eval h), hlaw_Wh,
        Measure.map_map (measurable_const_smul _) (measurable_const_smul _),
        show (fun y : Euc(d) ↦ (1 / √h) • y) ∘ (fun x : Euc(d) ↦ √h • x) = id from
          funext fun x ↦ by simp [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne'],
        Measure.map_id]
    have hP₀_map_ψ : P₀.map ψ = ν.prod (stdGaussian (Euc(d))) := by
      have hfst_γ : γ.map Prod.fst = ν := by rw [← Measure.fst, hγ_coup.fst_eq]
      have hsnd_W : P_W.map ((1 / √h) • W h) = stdGaussian (Euc(d)) := hW_std
      have hm := Measure.map_prod_map_of_aemeasurable γ P_W measurable_fst.aemeasurable
        ((hW.measurable_eval h).const_smul (1 / √h)).aemeasurable
      rw [hfst_γ, hsnd_W] at hm
      exact hm.symm
    let φ_Ω : Ω → (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) :=
      fun ω ↦ ((X' ω, R' ω), (zd' ω, zs' ω))
    have hφ_Ω_m : Measurable φ_Ω := (hX'_m.prodMk hR'_m).prodMk (hzd'_m.prodMk hzs'_m)
    let μ_XR_Z := P.map φ_Ω
    have hμ_fst : μ_XR_Z.fst = ν.prod (stdGaussian (Euc(d))) := by
      rw [Measure.fst, Measure.map_map measurable_fst hφ_Ω_m]
      change P.map (fun ω ↦ (X' ω, R' ω)) = ν.prod (stdGaussian (Euc(d)))
      rw [hind_R'X'.symm.map_prod_eq_prod_map_map hX'_m.aemeasurable hR'_m.aemeasurable,
        ← Measure.map_congr hX'_ae, hR'_law.map_eq]
    have hmap_eq : P₀.map ψ = P.map (fun ω ↦ (X' ω, R' ω)) := by
      rw [hP₀_map_ψ, ← hμ_fst, Measure.fst, Measure.map_map measurable_fst hφ_Ω_m]; rfl
    let κ := μ_XR_Z.condKernel.comap ψ hψ_meas; let P_full := P₀ ⊗ₘ κ
    have hP_full_map : P_full.map (Prod.map ψ id) = μ_XR_Z := by
      rw [Measure.map_prodMap_compProd_comap P₀ μ_XR_Z.condKernel hψ_meas, hP₀_map_ψ, ← hμ_fst,
        Measure.disintegrate]
    let X_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ p.1.1.1
    let Y₀_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ p.1.1.2
    let zd_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ p.2.1
    let zs_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ p.2.2
    let R_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ (1 / √h) • W h p.1.2
    have hX_f_m : Measurable X_f := measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hY₀_f_m : Measurable Y₀_f := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hzd_f_m : Measurable zd_f := measurable_fst.comp measurable_snd
    have hzs_f_m : Measurable zs_f := measurable_snd.comp measurable_snd
    have hR_f_m : Measurable R_f :=
      ((hW.measurable_eval h).comp (measurable_snd.comp measurable_fst)).const_smul (1 / √h)
    have hmp0 : MeasurePreserving (Prod.fst : Ω₀ × (Euc(d) × Euc(d)) → Ω₀) P_full P₀ :=
      ⟨measurable_fst, Measure.fst_compProd P₀ κ⟩
    have hmp_W : MeasurePreserving (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ p.1.2) P_full P_W :=
      ⟨measurable_snd.comp measurable_fst, by
        change P_full.map (Prod.snd ∘ Prod.fst) = P_W
        rw [← Measure.map_map measurable_snd measurable_fst, hmp0.map_eq, ← Measure.snd,
          Measure.snd_prod]⟩
    have hW_f := isStandardBrownianVec_comp_measurePreserving hW hmp_W
    have hmp_pair : MeasurePreserving (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ p.1.1) P_full γ :=
      ⟨measurable_fst.comp measurable_fst, by
        change P_full.map (Prod.fst ∘ Prod.fst) = γ
        rw [← Measure.map_map measurable_fst measurable_fst, hmp0.map_eq, ← Measure.fst,
          Measure.fst_prod]⟩
    have hY₀_f_law : HasLaw Y₀_f gibbs P_full := ⟨hY₀_f_m.aemeasurable, by
      change P_full.map (Prod.snd ∘ fun p ↦ p.1.1) = gibbs
      rw [← Measure.map_map measurable_snd hmp_pair.measurable, hmp_pair.map_eq,
        ← Measure.snd, hγ_coup.snd_eq]⟩
    have hind_Y₀_W : IndepFun Y₀_f (fun p s ↦ W s p.1.2) P_full :=
      indepFun_comp_measurePreserving
        (measurable_snd.comp measurable_fst)
        (measurable_pi_iff.mpr fun s ↦ (hW.measurable_eval s).comp measurable_snd)
        ((indepFun_prod measurable_snd measurable_id).comp measurable_id
          (measurable_pi_iff.mpr hW.measurable_eval)) hmp0
    let X_next_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦
      X_f p - h • gradient U (X_f p) + h • zd_f p + h • zs_f p + √(2 * h) • R_f p
    have hX_next_f_m : Measurable X_next_f :=
      (((hX_f_m.sub ((hU_lip.continuous.measurable.comp hX_f_m).const_smul h)).add
        (hzd_f_m.const_smul h)).add (hzs_f_m.const_smul h)).add (hR_f_m.const_smul √(2 * h))
    have hmap_next_f : P_full.map X_next_f = P.map X_next := by
      let g_next : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) → Euc(d) := fun t ↦
        t.1.1 - h • gradient U t.1.1 + h • t.2.1 + h • t.2.2 + √(2 * h) • t.1.2
      have hg_next_m : Measurable g_next :=
        ((((measurable_fst.comp measurable_fst).sub ((hU_lip.continuous.measurable.comp
            (measurable_fst.comp measurable_fst)).const_smul h)).add
          ((measurable_fst.comp measurable_snd).const_smul h)).add
          ((measurable_snd.comp measurable_snd).const_smul h)).add
          ((measurable_snd.comp measurable_fst).const_smul √(2 * h))
      rw [hmap_next, show X_next_f = g_next ∘ Prod.map ψ id from rfl,
        show X_next' = g_next ∘ φ_Ω from rfl,
        ← Measure.map_map hg_next_m (hψ_meas.prodMap measurable_id),
        ← Measure.map_map hg_next_m hφ_Ω_m, hP_full_map]
    let Y_f : ℝ → Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun s p ↦
      pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r p.1.2) (Y₀_f p) s
    have hY_h_law :=
      hasLaw_langevinFlow_gibbsMeasure hμ hU_diff hU_sc hU_lip hW_f hY₀_f_law hind_Y₀_W hh_pos.le
    let T₁_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦
      (X_f p - Y₀_f p) - h • (gradient U (X_f p) - gradient U (Y₀_f p))
    let T₂_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦
      ∫ s in (0 : ℝ)..h, (gradient U (Y_f s p) - gradient U (Y₀_f p))
    let T₃_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ h • zd_f p
    let T₄_f : Ω₀ × (Euc(d) × Euc(d)) → Euc(d) := fun p ↦ h • zs_f p
    have hT₁_m : Measurable T₁_f := (hX_f_m.sub hY₀_f_m).sub
      (((hU_lip.continuous.measurable.comp hX_f_m).sub
        (hU_lip.continuous.measurable.comp hY₀_f_m)).const_smul h)
    have hT₁_pt : ∀ p, ‖T₁_f p‖ ≤ ρ * ‖X_f p - Y₀_f p‖ := fun p ↦
      norm_sub_smul_gradient_sub_le hU_diff hU_sc hU_lip hμL hh_pos.le (X_f p) (Y₀_f p)
    have hpair_sq : Integrable (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ ‖X_f p - Y₀_f p‖ ^ 2) P_full :=
      (integrable_map_measure ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
        hmp_pair.measurable.aemeasurable).mp (hmp_pair.map_eq.symm ▸ hγ_int)
    have hT₁_mem : MemLp T₁_f 2 P_full := by
      refine (memLp_two_iff_integrable_sq_norm hT₁_m.aestronglyMeasurable).mpr ?_
      refine (hpair_sq.const_mul (ρ ^ 2)).mono' (hT₁_m.norm.pow_const 2).aestronglyMeasurable ?_
      refine .of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hT₁_pt p) 2
    have hT₁_le : (∫ p, ‖T₁_f p‖ ^ 2 ∂P_full) ^ (1 / 2 : ℝ) ≤ ρ * (w₀ + ε) := by
      have hint_le : ∫ p, ‖T₁_f p‖ ^ 2 ∂P_full ≤
          ρ ^ 2 * ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ := by
        have hm_f : Measurable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) :=
          (continuous_fst.sub continuous_snd).norm.pow 2 |>.measurable
        have hmap_int : ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ =
            ∫ p : Ω₀ × (Euc(d) × Euc(d)), ‖X_f p - Y₀_f p‖ ^ 2 ∂P_full := by
          rw [← hmp_pair.map_eq,
            integral_map hmp_pair.measurable.aemeasurable hm_f.aestronglyMeasurable]
        rw [hmap_int, ← integral_const_mul]
        exact integral_mono hT₁_mem.norm.integrable_sq (hpair_sq.const_mul _) fun p ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hT₁_pt p) 2).trans_eq (mul_pow _ _ _)
      calc (∫ p, ‖T₁_f p‖ ^ 2 ∂P_full) ^ (1 / 2 : ℝ)
          ≤ (ρ ^ 2 * ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hint_le (by positivity)
        _ = ρ * (∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
              ← Real.rpow_natCast, ← Real.rpow_mul hρ_nn]; norm_num
        _ ≤ ρ * (w₀ + ε) := mul_le_mul_of_nonneg_left hγ_cost_le hρ_nn
    obtain ⟨hT₂_mem, _⟩ := memLp_and_rpow_integral_gradient_langevin_sub hμ hU_diff hU_sc hU_lip
      hL_pos hW_f hY₀_f_law hind_Y₀_W hh_pos.le hh_le
    have hT₂_le := rpow_integral_norm_integral_gradient_langevinFlow_sub_le hμ hU_diff hU_sc
      hU_lip hL_pos hW_f hY₀_f_law hind_Y₀_W hh_pos.le hh_le
    have hzd_map : P_full.map zd_f = P.map zd' := by
      change P_full.map ((Prod.fst ∘ Prod.snd) ∘ Prod.map ψ id) =
        P.map ((Prod.fst ∘ Prod.snd) ∘ φ_Ω)
      rw [← Measure.map_map (measurable_fst.comp measurable_snd) (hψ_meas.prodMap measurable_id),
        ← Measure.map_map (measurable_fst.comp measurable_snd) hφ_Ω_m, hP_full_map]
    have hzs_map : P_full.map zs_f = P.map zs' := by
      change P_full.map ((Prod.snd ∘ Prod.snd) ∘ Prod.map ψ id) =
        P.map ((Prod.snd ∘ Prod.snd) ∘ φ_Ω)
      rw [← Measure.map_map (measurable_snd.comp measurable_snd) (hψ_meas.prodMap measurable_id),
        ← Measure.map_map (measurable_snd.comp measurable_snd) hφ_Ω_m, hP_full_map]
    have hzd_f_mem := memLp_of_map_eq hzd_f_m hzd'_m.aestronglyMeasurable hzd_map hzd'_mem
    have hzs_f_mem := memLp_of_map_eq hzs_f_m hzs'_m.aestronglyMeasurable hzs_map hzs'_mem
    have hT₃_mem : MemLp T₃_f 2 P_full := hzd_f_mem.const_smul h
    have hT₄_mem : MemLp T₄_f 2 P_full := hzs_f_mem.const_smul h
    have hT₃_le : (∫ p, ‖T₃_f p‖ ^ 2 ∂P_full) ^ (1 / 2 : ℝ) =
        h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
      rw [show (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ ‖T₃_f p‖ ^ 2) = fun p ↦ h ^ 2 * ‖zd_f p‖ ^ 2 from
          funext fun p ↦ by simp [T₃_f, norm_smul, Real.norm_of_nonneg hh_pos.le, mul_pow],
        integral_const_mul, Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
      congr 2
      · norm_num
      · exact (integral_map hzd_f_m.aemeasurable
          (continuous_norm.pow 2).aestronglyMeasurable).symm.trans
          (hzd_map ▸ (integral_map hzd'_m.aemeasurable
            (continuous_norm.pow 2).aestronglyMeasurable).trans hzd_int_eq)
    have hT₄_sq : ∫ p, ‖T₄_f p‖ ^ 2 ∂P_full = h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P := by
      rw [show (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ ‖T₄_f p‖ ^ 2) = fun p ↦ h ^ 2 * ‖zs_f p‖ ^ 2 from
          funext fun p ↦ by simp [T₄_f, norm_smul, Real.norm_of_nonneg hh_pos.le, mul_pow],
        integral_const_mul]
      exact congrArg (h ^ 2 * ·) ((integral_map hzs_f_m.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm.trans
        (hzs_map ▸ (integral_map hzs'_m.aemeasurable
          (continuous_norm.pow 2).aestronglyMeasurable).trans hzs_int_eq))
    have hdiff_eq : ∀ p : Ω₀ × (Euc(d) × Euc(d)),
        X_next_f p - Y_f h p = (T₁_f p + T₂_f p + T₃_f p) + T₄_f p := fun p ↦ by
      have hflow := pathwiseFlow_eq_integral hU_lip.neg
        ((continuous_const (y := √2)).smul (hW_f.continuous_path p)) (Y₀_f p) h
      have hzero_noise : ((fun _ : ℝ ↦ (√2 : ℝ)) • fun t ↦ W t p.1.2) 0 = 0 := by
        simp [hW.init_zero p.1.2]
      rw [hzero_noise, sub_zero] at hflow
      have hnoise : √(2 * h) • R_f p = √2 • W h p.1.2 := by
        simp only [R_f, smul_smul]; congr 1
        rw [Real.sqrt_mul zero_le_two]; field_simp [(Real.sqrt_pos.mpr hh_pos).ne']
      have hint_split : (∫ s in (0 : ℝ)..h, -gradient U (Y_f s p)) =
          -(h • gradient U (Y₀_f p)) -
            ∫ s in (0 : ℝ)..h, (gradient U (Y_f s p) - gradient U (Y₀_f p)) := by
        have hcont_Y : Continuous (fun s ↦ gradient U (Y_f s p)) :=
          hU_lip.continuous.comp (continuous_pathwiseFlow (fun x ↦ -gradient U x)
            ((continuous_const (y := √2)).smul (hW_f.continuous_path p)) (Y₀_f p))
        have hsub_int : ∫ s in (0 : ℝ)..h, (gradient U (Y_f s p) - gradient U (Y₀_f p)) =
            (∫ s in (0 : ℝ)..h, gradient U (Y_f s p)) - h • gradient U (Y₀_f p) := by
          rw [intervalIntegral.integral_sub (hcont_Y.intervalIntegrable 0 h)
            intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
        rw [hsub_int, intervalIntegral.integral_neg]; module
      have hY_eq : Y_f h p =
          (Y₀_f p + ∫ s in (0 : ℝ)..h, -gradient U (Y_f s p)) + √(2 * h) • R_f p := by
        rw [hnoise]; exact hflow
      rw [hY_eq, hint_split]; dsimp only [X_next_f, T₁_f, T₂_f, T₃_f, T₄_f]; rw [smul_sub]; module
    let F₀ : Ω₀ → Euc(d) := fun q ↦
      ((q.1.1 - q.1.2) - h • (gradient U q.1.1 - gradient U q.1.2)) +
        ∫ s in Ioc 0 h,
          (gradient U (pathwiseFlow (fun x ↦ -gradient U x)
            (fun r ↦ √2 • W r q.2) q.1.2 (max 0 s)) - gradient U q.1.2)
    have hF₀_eq_int : ∀ q : Ω₀, F₀ q =
        ((q.1.1 - q.1.2) - h • (gradient U q.1.1 - gradient U q.1.2)) +
          ∫ s in (0 : ℝ)..h,
            (gradient U (pathwiseFlow (fun x ↦ -gradient U x) (fun r ↦ √2 • W r q.2) q.1.2 s) -
              gradient U q.1.2) := fun q ↦ by
      dsimp only [F₀]; rw [intervalIntegral.integral_of_le hh_pos.le]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [max_eq_right hs.1.le]
    have hF₀_mem : MemLp F₀ 2 P₀ := by
      have hY₀_m : Measurable (fun q : Ω₀ ↦ q.1.2) := measurable_snd.comp measurable_fst
      have hmp₀_W : MeasurePreserving (Prod.snd : Ω₀ → Ω_W) P₀ P_W :=
        ⟨measurable_snd, Measure.snd_prod⟩
      have hW₀ := isStandardBrownianVec_comp_measurePreserving hW hmp₀_W
      have hflow₀ := measurable_uncurry_langevinFlow hU_lip hW₀ hY₀_m
      have hsm₀ : StronglyMeasurable
          (Function.uncurry fun (s : ℝ) (q : Ω₀) ↦
            gradient U (pathwiseFlow (fun x ↦ -gradient U x)
              (fun r ↦ √2 • W r q.2) q.1.2 (max 0 s)) - gradient U q.1.2) :=
        ((hU_lip.continuous.measurable.comp hflow₀).sub
          (hU_lip.continuous.measurable.comp (hY₀_m.comp measurable_snd))).stronglyMeasurable
      have hF₀_m : Measurable F₀ :=
        (((measurable_fst.comp measurable_fst).sub hY₀_m).sub
          (((hU_lip.continuous.measurable.comp (measurable_fst.comp measurable_fst)).sub
            (hU_lip.continuous.measurable.comp hY₀_m)).const_smul h)).add
          (MeasureTheory.StronglyMeasurable.integral_prod_left
            (μ := volume.restrict (Ioc 0 h)) hsm₀).measurable
      have h12 : MemLp (F₀ ∘ Prod.fst) 2 P_full := by
        rw [show (F₀ ∘ Prod.fst : Ω₀ × (Euc(d) × Euc(d)) → Euc(d)) = fun p ↦ T₁_f p + T₂_f p from
          funext fun p ↦ hF₀_eq_int p.1]
        exact hT₁_mem.add hT₂_mem
      rw [← hmp0.map_eq]
      exact (memLp_map_measure_iff hF₀_m.aestronglyMeasurable hmp0.measurable.aemeasurable).mpr h12
    have horth₁₂ : ∫ p, ⟪T₁_f p + T₂_f p, zs_f p⟫_ℝ ∂P_full = 0 := by
      rw [show (fun p : Ω₀ × (Euc(d) × Euc(d)) ↦ ⟪T₁_f p + T₂_f p, zs_f p⟫_ℝ) =
          fun p ↦ ⟪F₀ p.1, p.2.2⟫_ℝ from funext fun p ↦ by rw [← hF₀_eq_int p.1]]
      exact integral_inner_eq_zero_on_coupling hX hζ_det hζ_stoch hR horth hψ_meas hmap_eq hF₀_mem
    have horth₃ : ∫ p, ⟪zd_f p, zs_f p⟫_ℝ ∂P_full = 0 := by
      have hm_in : Measurable (fun t : (Euc(d) × Euc(d)) × (Euc(d) × Euc(d)) ↦ ⟪t.2.1, t.2.2⟫_ℝ) :=
        (measurable_fst.comp measurable_snd).inner (measurable_snd.comp measurable_snd)
      have him := integral_map (μ := P_full)
        (hψ_meas.prodMap measurable_id).aemeasurable hm_in.aestronglyMeasurable
      have him2 := integral_map (μ := P) hφ_Ω_m.aemeasurable hm_in.aestronglyMeasurable
      rw [hP_full_map] at him
      exact (show ∫ p, ⟪zd_f p, zs_f p⟫_ℝ ∂P_full = _ from him.symm).trans
        (him2.trans hzd_zs_orth)
    have hcross_zero : ∫ p, ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ ∂P_full = 0 := by
      have hint_a : Integrable (fun p ↦ ⟪T₁_f p + T₂_f p, zs_f p⟫_ℝ) P_full :=
        ((hT₁_mem.add hT₂_mem).norm.integrable_mul hzs_f_mem.norm).mono'
          ((hT₁_mem.add hT₂_mem).aestronglyMeasurable.inner hzs_f_mem.aestronglyMeasurable)
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hint_b : Integrable (fun p ↦ ⟪zd_f p, zs_f p⟫_ℝ) P_full :=
        (hzd_f_mem.norm.integrable_mul hzs_f_mem.norm).mono'
          (hzd_f_mem.aestronglyMeasurable.inner hzs_f_mem.aestronglyMeasurable)
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      rw [show (fun p ↦ ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ) =
          (fun p ↦ h * ⟪T₁_f p + T₂_f p, zs_f p⟫_ℝ + (h * h) * ⟪zd_f p, zs_f p⟫_ℝ) from
          funext fun p ↦ by
            simp only [T₃_f, T₄_f, inner_add_left, inner_smul_left, inner_smul_right,
              starRingEnd_apply, star_trivial]; ring,
        integral_add (hint_a.const_mul h) (hint_b.const_mul (h * h)),
        integral_const_mul, integral_const_mul, horth₁₂, horth₃, mul_zero, mul_zero, add_zero]
    have hdiff_mem : MemLp (fun p ↦ X_next_f p - Y_f h p) 2 P_full := by
      rw [show (fun p ↦ X_next_f p - Y_f h p) = (T₁_f + T₂_f + T₃_f) + T₄_f from funext hdiff_eq]
      exact ((hT₁_mem.add hT₂_mem).add hT₃_mem).add hT₄_mem
    have hpyth : ∫ p, ‖X_next_f p - Y_f h p‖ ^ 2 ∂P_full =
        ∫ p, ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 ∂P_full + ∫ p, ‖T₄_f p‖ ^ 2 ∂P_full := by
      have hexp : ∀ p, ‖X_next_f p - Y_f h p‖ ^ 2 =
          (‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 +
            2 * ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ) + ‖T₄_f p‖ ^ 2 :=
        fun p ↦ by rw [hdiff_eq p, norm_add_sq_real]
      have h123_mem : MemLp (fun p ↦ T₁_f p + T₂_f p + T₃_f p) 2 P_full :=
        (hT₁_mem.add hT₂_mem).add hT₃_mem
      have h123_sq_int := h123_mem.norm.integrable_sq; have hT₄_sq_int := hT₄_mem.norm.integrable_sq
      have hint_cross : Integrable (fun p ↦ 2 * ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ) P_full :=
        (h123_mem.norm.integrable_mul hT₄_mem.norm).const_mul 2 |>.mono'
          ((h123_mem.aestronglyMeasurable.inner hT₄_mem.aestronglyMeasurable).const_mul 2)
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two)
      rw [integral_congr_ae (Eventually.of_forall hexp),
        integral_add (f := fun p ↦ ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 +
            2 * ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ) (g := fun p ↦ ‖T₄_f p‖ ^ 2)
          (h123_sq_int.add hint_cross) hT₄_sq_int,
        integral_add (f := fun p ↦ ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2)
          (g := fun p ↦ 2 * ⟪T₁_f p + T₂_f p + T₃_f p, T₄_f p⟫_ℝ) h123_sq_int hint_cross,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
    have h123_sq : ∫ p, ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 ∂P_full ≤
        (ρ * (w₀ + ε) + 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
          h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by
      have htri := rpow_integral_norm_add₃_sq_le hT₁_mem hT₂_mem hT₃_mem
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
        (by linarith : (∫ p, ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 ∂P_full) ^ (1 / 2 : ℝ) ≤
          ρ * (w₀ + ε) + 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
            h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) 2
      have hid_sq : ((∫ p, ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 ∂P_full) ^ (1 / 2 : ℝ)) ^ 2 =
          ∫ p, ‖T₁_f p + T₂_f p + T₃_f p‖ ^ 2 ∂P_full := by
        rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num
      linarith
    have hY_f_m : Measurable (Y_f h) := by
      rw [show Y_f h = (fun q : Euc(d) × Ω_W ↦ pathwiseFlow (fun x ↦ -gradient U x)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r q.2)) q.1 h) ∘
          (fun p ↦ (Y₀_f p, p.1.2)) from funext fun p ↦ by simp [Y_f, diffSqrt_one, map_smul]]
      exact (hW.measurable_uncurry_pathwiseFlow hU_lip.neg (diffSqrt 1) hh_pos.le).comp
        (hY₀_f_m.prodMk (measurable_snd.comp measurable_fst))
    let γ_next := P_full.map (fun p ↦ (X_next_f p, Y_f h p))
    have hcoup_next : TauCeti.IsCoupling γ_next (P.map X_next) gibbs :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hX_next_f_m.prodMk hY_f_m)]
          exact hmap_next_f,
       by rw [Measure.snd, Measure.map_map measurable_snd (hX_next_f_m.prodMk hY_f_m)]
          exact hY_h_law.map_eq⟩
    have hγ_next_int : Integrable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) γ_next :=
      (integrable_map_measure (g := fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2)
        ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
        (hX_next_f_m.prodMk hY_f_m).aemeasurable).mpr hdiff_mem.norm.integrable_sq
    have hW_next_rpow : TauCeti.wassersteinEDist 2 (P.map X_next) gibbs ^ 2 ≤
        ENNReal.ofReal (∫ p, ‖X_next_f p - Y_f h p‖ ^ 2 ∂P_full) := by
      have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hcoup_next
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
      rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hγ_next_int] at h1
      dsimp only [γ_next] at h1
      rwa [integral_map (f := fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2)
        (hX_next_f_m.prodMk hY_f_m).aemeasurable
        ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable] at h1
    have hto : (TauCeti.wassersteinEDist 2 (P.map X_next) gibbs).toReal ^ 2 ≤
        ∫ p, ‖X_next_f p - Y_f h p‖ ^ 2 ∂P_full := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_next_rpow
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    linarith
  have hcont : Continuous (fun ε : ℝ ↦
      (ρ * (w₀ + ε) + 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
        h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 +
      h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P) := by fun_prop
  have hle : (TauCeti.wassersteinEDist 2 (P.map X_next) gibbs).toReal ^ 2 ≤
      (ρ * (w₀ + 0) + 1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
        h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 +
      h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P :=
    ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_iff.mpr (.of_forall heps_bound))
  rw [add_zero] at hle
  exact hle

/-- **Dalalyan–Karagulyan (2019) Proposition 2 (unsquared `W₂` one-step bound for perturbed ULA)**:
for differentiable, `μ`-strongly convex `U` (`0 < μ`) with `L`-Lipschitz gradient (`(μ : ℝ) ≤ L`),
step size `0 < h ≤ 2 / (L : ℝ)`, `X, ζ_det, ζ_stoch ∈ L²(P)`, `R ~ stdGaussian (Euc(d))`
independent of `(X, ζ_det)`, and `ζ_stoch` orthogonal to `L²(σ(X, ζ_det, R))`,
`W₂(Law(X_next), gibbsMeasure volume 1 U) ≤`
`ρ * W₂(Law(X), gibbsMeasure volume 1 U) + 1.65 * L * (h ^ 3 * d) ^ (1 / 2) +`
`h * ‖ζ_det‖_{L²} + h * ‖ζ_stoch‖_{L²}`. -/
theorem wassersteinEDist_perturbedUla_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hμL : μ ≤ L)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 2 / (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ζ_det ζ_stoch R : Ω → Euc(d)}
    (hX : MemLp X 2 P) (hζ_det : MemLp ζ_det 2 P) (hζ_stoch : MemLp ζ_stoch 2 P)
    (hR : HasLaw R (stdGaussian (Euc(d))) P)
    (hindep : IndepFun R (fun ω ↦ (X ω, ζ_det ω)) P)
    (horth : ∀ v : Ω → Euc(d), MemLp v 2 P →
      Measurable[MeasurableSpace.comap (fun ω ↦ (X ω, ζ_det ω, R ω)) inferInstance] v →
      ∫ ω, ⟪v ω, ζ_stoch ω⟫_ℝ ∂P = 0) :
    (TauCeti.wassersteinEDist 2
      (Measure.map (fun ω ↦ X ω - h • gradient U (X ω) + h • ζ_det ω +
        h • ζ_stoch ω + √(2 * h) • R ω) P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ≤
      max (1 - μ * h) ((L : ℝ) * h - 1) *
        (TauCeti.wassersteinEDist 2 (Measure.map X P)
          (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal +
      1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
      h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) +
      h * (∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have hsq := wassersteinEDist_sq_perturbedUla_le hμ hU_diff hU_sc hU_lip hμL hh_pos hh_le
    hX hζ_det hζ_stoch hR hindep horth
  have hρ_nn : 0 ≤ max (1 - μ * h) ((L : ℝ) * h - 1) := by
    rcases le_total 0 (1 - μ * h) with h1 | h1
    · exact le_max_of_le_left h1
    · exact le_max_of_le_right (by nlinarith)
  have hA_nn : 0 ≤ max (1 - μ * h) ((L : ℝ) * h - 1) *
      (TauCeti.wassersteinEDist 2 (Measure.map X P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal +
      1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) +
      h * (∫ ω, ‖ζ_det ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    have _ := ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 2 (Measure.map X P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U))
    positivity
  have hB_sq : (h * (∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 =
      h ^ 2 * ∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp (by
    nlinarith [mul_nonneg hA_nn
      (by positivity : 0 ≤ h * (∫ ω, ‖ζ_stoch ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))])

/-- **Dalalyan–Karagulyan (2019) Proposition 2 (exact ULA specialization)**:
for differentiable, `μ`-strongly convex `U` (`0 < μ`) with `L`-Lipschitz gradient (`(μ : ℝ) ≤ L`),
step size `0 < h ≤ 2 / (L : ℝ)`, `X ∈ L²(P)`, and `R ~ stdGaussian (Euc(d))` independent of `X`,
`W₂(Law(X - h • ∇U(X) + √(2h) • R), gibbsMeasure volume 1 U) ≤`
`max (1 - μ * h) ((L : ℝ) * h - 1) * W₂(Law(X), gibbsMeasure volume 1 U) +`
`1.65 * L * (h ^ 3 * d) ^ (1 / 2)`. -/
theorem wassersteinEDist_ula_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) (hμL : μ ≤ L)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 2 / (L : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : Ω → Euc(d)} (hX : MemLp X 2 P)
    (hR : HasLaw R (stdGaussian (Euc(d))) P) (hindep : IndepFun R X P) :
    (TauCeti.wassersteinEDist 2
      (Measure.map (fun ω ↦ X ω - h • gradient U (X ω) + √(2 * h) • R ω) P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ≤
      max (1 - μ * h) ((L : ℝ) * h - 1) *
        (TauCeti.wassersteinEDist 2 (Measure.map X P)
          (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal +
      1.65 * (L : ℝ) * (h ^ 3 * d) ^ (1 / 2 : ℝ) := by
  have hind' : IndepFun R (fun ω ↦ (X ω, (0 : Euc(d)))) P :=
    hindep.comp measurable_id (measurable_id.prodMk measurable_const)
  simpa only [Pi.zero_apply, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
    mul_zero] using
    wassersteinEDist_perturbedUla_le hμ hU_diff hU_sc hU_lip hμL hh_pos hh_le
      hX (MemLp.zero (p := 2) (μ := P)) (MemLp.zero (p := 2) (μ := P)) hR hind'
      (fun _ _ _ ↦ by simp)

end PerturbedUlaContraction
end PaperLib.ProbabilityTheory
