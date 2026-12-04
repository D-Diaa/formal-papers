/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_5.AnnihilatorParam
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_5.HomogeneousMellin

import Mathlib.Analysis.Complex.Circle
import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1

/-!
# Poisson Summation Formula on $\mathbb{R}_{>0}$-Modulated Groups with Isolated Singularities

This module establishes the Poisson Summation Formula on an $\mathbb{R}_{>0}$-modulated locally
compact abelian group $(G, |\cdot|_G, \tau)$ (`HarmonicAnalysis.SchwartzBruhat.ModulatedGroup`)
for $\chi_0|_{G_1}$-homogeneous functions with finitely many isolated jump singularities and
super-exponential logarithmic decay, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Unified shifted/twisted Poisson summation (`tendsto_poisson_jump_twisted`)**:
   For any $\gamma \in G$ with $|\gamma|_G > 1$, $\chi_0 \in \widehat{G}$, and
   $\chi_0|_{G_1}$-homogeneous $\phi \colon G \to \mathbb{C}$ whose section profile $\phi_\tau$ is
   piecewise $C^1$ away from a finite singularity set $S \subset (0, \infty)$ with
   super-exponential logarithmic decay, any real phase shift $t_1 \in \mathbb{R}$, and every
   $x \in G$, redefining $\phi$ on the singularity fibers by its fiberwise jump average
   $\phi_{\mathrm{avg}} = M.\mathrm{fiberJumpAvg}\,\phi$ yields
   \[
     \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
       \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{\frac{2\pi i m}{\log |\gamma|_G} - i t_1}\right)
       |x|_G^{-\frac{2\pi i m}{\log |\gamma|_G}}
     \xrightarrow{N \to \infty}
     \sum_{n \in \mathbb{Z}}
       \chi_0(\gamma^n x)\,|\gamma^n x|_G^{-i t_1}\,\phi_{\mathrm{avg}}(\gamma^n x).
   \]
2. **$\chi_0$-twisted and $(\gamma^{\mathbb{Z}})^\perp$-annihilator Poisson summation formulas**:
   - Setting $t_1 = 0$ yields the $\chi_0$-twisted identity (`tendsto_poisson_jump_charTwist` and
     its negated-index form `tendsto_poisson_jump_charTwist_neg`), whose two sides are invariant
     under $G_1$-translations (`poisson_charTwist_tsum_ker_independent`).
   - Setting $t_1 = t_0 = M.\mathrm{gammaPhase}\,\gamma\,h\gamma\,\chi_0 \in
     [0, 2\pi / \log |\gamma|_G)$ (characterized by $\chi_0(\gamma) = |\gamma|_G^{i t_0}$) yields
     the $(\gamma^{\mathbb{Z}})^\perp$-annihilator formula (`tendsto_poisson_jump_annihilator`,
     `tendsto_poisson_jump_annihilator_neg`, and `tendsto_poisson_jump_annihilator_untwisted`).
   - Specializations cover piecewise smooth functions (`tendsto_poisson_jump_of_piecewiseSmooth`,
     `tendsto_poisson_jump_annihilator_of_piecewiseSmooth`), characters trivial at $\gamma$
     (`tendsto_poisson_jump_of_gamma_trivial`), and continuity orbits
     (`tendsto_poisson_jump_of_notMem`).

## Main results

All results below live in `PaperLib.HarmonicAnalysis.SchwartzBruhat.ModulatedGroup`:

* `tendsto_poisson_jump_twisted`
* `tendsto_poisson_jump_charTwist`, `tendsto_poisson_jump_charTwist_neg`
* `tendsto_poisson_jump_annihilator`, `tendsto_poisson_jump_annihilator_neg`,
  `tendsto_poisson_jump_annihilator_untwisted`
* `tendsto_poisson_jump_of_piecewiseSmooth`, `tendsto_poisson_jump_annihilator_of_piecewiseSmooth`
* `tendsto_poisson_jump_of_gamma_trivial`, `tendsto_poisson_jump_of_notMem`
* `poisson_charTwist_tsum_ker_independent`

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, New York, 2014,
  doi:10.1007/978-1-4939-1194-3.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press,
  2004, doi:10.1017/cbo9781139165372.
* A. Weil, "Sur certains groupes d'opérateurs unitaires", *Acta Math.* **111** (1964),
  143–211, doi:10.1007/bf02391012.

## Tags

Poisson summation, modulated group, Mellin transform, Pontryagin duality, jump singularities
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open HarmonicAnalysis.SchwartzBruhat HarmonicAnalysis.SchwartzBruhat.ModulatedGroup
open scoped ContDiff NNReal NumberField Real

namespace PaperLib.HarmonicAnalysis.SchwartzBruhat

namespace ModulatedGroup

/-! ### 1. Unified Shifted Poisson Summation with Isolated Jump Singularities -/

section PoissonJump

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G)

omit [MeasurableSpace G] [BorelSpace G] in
private lemma realNorm_zpow_mul (γ x : G) (n : ℤ) :
    M.realNorm (γ ^ n * x) = M.realNorm x * M.realNorm γ ^ n := by
  have hpow : M.realNorm (γ ^ n) = M.realNorm γ ^ n := by
    simp [M.realNorm_def]
  rw [M.realNorm_mul, hpow, mul_comm]

private lemma isLogCharVal_one {θ : ℝ} (hθ : 0 < θ) :
    IsLogCharVal θ hθ (1 : zpowSubgroup θ hθ →* Circle) 0 := by
  refine ⟨by simp, fun m ↦ ?_⟩
  simp

private lemma hasOneSidedLims_of_isPiecewiseC1Pos {φ : ℝ → ℂ} {S : Finset ℝ}
    (hreg : IsPiecewiseC1Pos φ S) {t : ℝ} (ht : 0 < t) :
    (∃ l, Tendsto φ (𝓝[>] t) (𝓝 l)) ∧ (∃ l, Tendsto φ (𝓝[<] t) (𝓝 l)) := by
  have hcomp := hreg.comp_exp
  have hlog : Real.exp (Real.log t) = t := Real.exp_log ht
  constructor
  · obtain ⟨l, hl⟩ := hcomp.hasRightLim_all (Real.log t)
    exact ⟨l, by simpa [hlog] using tendsto_comp_exp_nhdsGT_iff.mp hl⟩
  · obtain ⟨l, hl⟩ := hcomp.hasLeftLim_all (Real.log t)
    exact ⟨l, by simpa [hlog] using tendsto_comp_exp_nhdsLT_iff.mp hl⟩

/-- **Unified shifted Poisson Summation Formula with isolated jump singularities on an
$\mathbb{R}_{>0}$-modulated LCA group**:
for $\gamma \in G$ with $|\gamma|_G > 1$, $\chi_0 \in \widehat{G}$, $\chi_0|_{G_1}$-homogeneous
$\phi$ with piecewise-$C^1$ section profile away from a finite set $S$ and super-exponential
logarithmic decay, any real shift $t_1 \in \mathbb{R}$, and any $x \in G$,
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{\frac{2\pi i m}{\log |\gamma|_G} - i t_1}\right)
    |x|_G^{-\frac{2\pi i m}{\log |\gamma|_G}}
  \xrightarrow{N \to \infty}
  \sum_{n \in \mathbb{Z}}
    \chi_0(\gamma^n x)\,|\gamma^n x|_G^{-i t_1}\,\phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_twisted {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ))
    (t₁ : ℝ) (x : G) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₁)) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 (∑' n : ℤ,
        (χ₀ (γ ^ n * x) : ℂ) *
          (M.realNorm (γ ^ n * x) : ℂ) ^ (-Complex.I * (t₁ : ℂ)) *
          M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  -- Step 1: Absorb `|·|_G^{-i t₁}` into `χ₁`, reducing to the untwisted `t₁ = 0` profile.
  let χ₁ : PontryaginDual G := χ₀ * M.normImagChar (-t₁)
  have hres : M.restrictKer χ₀ = M.restrictKer χ₁ := by
    simp [χ₁]
  have hϕ₁ : M.IsKerHomogeneous χ₁ ϕ := M.isKerHomogeneous_of_restrictKer_eq hres hϕ
  have hreg₁ : IsPiecewiseC1Pos (M.sectionProfile (charTwist χ₁ ϕ)) S :=
    M.isPiecewiseC1Pos_sectionProfile_charTwist hreg
  have hdec₁ : HasLogSuperExpDecay (M.sectionProfile (charTwist χ₁ ϕ)) :=
    M.hasLogSuperExpDecay_sectionProfile_charTwist hreg hdec
  have hint : Integrable ϕ M.haarMeasure :=
    M.integrable_haarMeasure_of_piecewiseC1 hϕ hreg hdec
  have hθ : 0 < M.realNorm γ := zero_lt_one.trans hγ
  have hθ1 : M.realNorm γ ≠ 1 := hγ.ne'
  have hlog_pos : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  -- Step 2: Apply 1D multiplicative Poisson summation on `ℝ_{>0}` to the section profile.
  have hbase := tendsto_multiplicative_poisson hreg₁ hdec₁ hθ hθ1 1
    (isLogCharVal_one hθ) 0 (M.realNorm_pos x)
  have hrhs : (∑' n : ℤ,
        ((M.realNorm x * M.realNorm γ ^ n : ℝ) : ℂ) ^ (0 : ℂ) *
          ((1 : zpowSubgroup (M.realNorm γ) hθ →* Circle) (zpowGen (M.realNorm γ) hθ ^ n) : ℂ) *
          symmLimAvg (M.sectionProfile (charTwist χ₁ ϕ)) (M.realNorm x * M.realNorm γ ^ n)) =
      ∑' n : ℤ,
        (χ₀ (γ ^ n * x) : ℂ) *
          (M.realNorm (γ ^ n * x) : ℂ) ^ (-Complex.I * (t₁ : ℂ)) *
          M.fiberJumpAvg ϕ (γ ^ n * x) := by
    refine tsum_congr fun n ↦ ?_
    simp only [Complex.cpow_zero, map_zpow, MonoidHom.one_apply, one_zpow, Circle.coe_one, one_mul]
    rw [← realNorm_zpow_mul M γ x n]
    have hlim := hasOneSidedLims_of_isPiecewiseC1Pos hreg (M.realNorm_pos (γ ^ n * x))
    rw [← M.charTwist_fiberJumpAvg_eq_symmLimAvg hϕ₁ hlim.1 hlim.2]
    change ((χ₀ (γ ^ n * x) * M.normImagChar (-t₁) (γ ^ n * x) : Circle) : ℂ) *
        M.fiberJumpAvg ϕ (γ ^ n * x) = _
    have hexp : Complex.I * ((-t₁ : ℝ) : ℂ) = -Complex.I * (t₁ : ℂ) := by
      push_cast
      ring
    rw [Circle.coe_mul, M.coe_normImagChar_eq_cpow, hexp]
  rw [hrhs] at hbase
  -- Step 3: Match the Mellin coefficients with the Fourier transform on `G`.
  refine hbase.congr fun N ↦ ?_
  rw [abs_of_pos hlog_pos, Complex.ofReal_inv]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hchar_eq : χ₁ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ)) =
      χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₁) := by
    dsimp only [χ₁]
    rw [mul_assoc, ← M.normImagChar_add, neg_add_eq_sub]
  have hmellin :
      mellin (M.sectionProfile (charTwist χ₁ ϕ))
        (0 + 0 + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)) =
      fourierTransform M.haarMeasure ϕ
        (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₁)) := by
    rw [← hchar_eq, M.fourierTransform_mul_normImagChar_eq_mellin hϕ₁ hint]
    congr 1
    push_cast
    ring
  rw [hmellin, zero_add, mul_comm]

/-! ### 2. The $\chi_0$-Twisted and $(\gamma^{\mathbb{Z}})^\perp$-Annihilator Formulas -/

/-- **$\chi_0$-twisted Poisson Summation Formula with isolated jump singularities**:
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{\frac{2\pi i m}{\log |\gamma|_G}}\right)
    |x|_G^{-\frac{2\pi i m}{\log |\gamma|_G}}
  \xrightarrow{N \to \infty}
  \sum_{n \in \mathbb{Z}} \chi_0(\gamma^n x)\,\phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_charTwist {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  simpa only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one] using
    tendsto_poisson_jump_twisted M hγ χ₀ hϕ hreg hdec 0 x

private lemma sum_Icc_neg_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f m = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f (-m) := by
  refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro _ _ _ _ h; omega
  · intro m hm; exact ⟨-m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega), neg_neg m⟩
  · intro _ _; rw [neg_neg]

/-- **Negated-index $\chi_0$-twisted Poisson Summation Formula**:
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{-\frac{2\pi i m}{\log |\gamma|_G}}\right)
    |x|_G^{\frac{2\pi i m}{\log |\gamma|_G}}
  \xrightarrow{N \to \infty}
  \sum_{n \in \mathbb{Z}} \chi_0(\gamma^n x)\,\phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_charTwist_neg {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (-(2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ)))) *
          (M.realNorm x : ℂ) ^
            (2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)))
      atTop
      (𝓝 (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  refine (tendsto_poisson_jump_charTwist M hγ χ₀ hϕ hreg hdec x).congr fun N ↦ ?_
  rw [sum_Icc_neg_eq N]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  · congr 2; push_cast; ring
  · push_cast; ring

omit [MeasurableSpace G] [BorelSpace G] in
private lemma gammaAdjustedChar_coe_apply {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) (y : G) :
    (M.gammaAdjustedChar γ hγ χ₀ y : ℂ) =
      (χ₀ y : ℂ) * (M.realNorm y : ℂ) ^ (-Complex.I * (M.gammaPhase γ hγ χ₀ : ℂ)) := by
  rw [M.gammaAdjustedChar_def]
  change ((χ₀ y * M.normImagChar (-M.gammaPhase γ hγ χ₀) y : Circle) : ℂ) = _
  rw [Circle.coe_mul, M.coe_normImagChar_eq_cpow]
  congr 2
  push_cast
  ring

/-- **$(\gamma^{\mathbb{Z}})^\perp$-annihilator Poisson Summation Formula with isolated jump
singularities**: letting $t_0 = M.\mathrm{gammaPhase}\,\gamma\,h\gamma\,\chi_0 \in
[0, 2\pi / \log |\gamma|_G)$ satisfy $\chi_0(\gamma) = |\gamma|_G^{i t_0}$,
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{\frac{2\pi i m}{\log |\gamma|_G} - i t_0}\right)
    |x|_G^{-\frac{2\pi i m}{\log |\gamma|_G} + i t_0}
  \xrightarrow{N \to \infty}
  \chi_0(x) \sum_{n \in \mathbb{Z}} \phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_annihilator {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    let t₀ : ℝ := M.gammaPhase γ hγ χ₀
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₀)) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)) +
              Complex.I * (t₀ : ℂ)))
      atTop
      (𝓝 ((χ₀ x : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  intro t₀
  have hx0 : (M.realNorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.realNorm_ne_zero x)
  have hbase := (tendsto_poisson_jump_twisted M hγ χ₀ hϕ hreg hdec t₀ x).const_mul
    ((M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ)))
  have hrhs : (M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ)) *
        (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) *
          (M.realNorm (γ ^ n * x) : ℂ) ^ (-Complex.I * (t₀ : ℂ)) *
          M.fiberJumpAvg ϕ (γ ^ n * x)) =
      (χ₀ x : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hadj : (M.gammaAdjustedChar γ hγ χ₀ (γ ^ n * x) : ℂ) =
        (M.gammaAdjustedChar γ hγ χ₀ x : ℂ) := by
      rw [map_mul, M.gammaAdjustedChar_apply_zpow, one_mul]
    have hcoeff : (M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ)) *
          ((χ₀ (γ ^ n * x) : ℂ) * (M.realNorm (γ ^ n * x) : ℂ) ^ (-Complex.I * (t₀ : ℂ))) =
        (χ₀ x : ℂ) := by
      rw [(gammaAdjustedChar_coe_apply M hγ χ₀ (γ ^ n * x)).symm, hadj,
        gammaAdjustedChar_coe_apply M hγ χ₀ x]
      calc (M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ)) *
            ((χ₀ x : ℂ) * (M.realNorm x : ℂ) ^ (-Complex.I * (t₀ : ℂ)))
          = (χ₀ x : ℂ) * ((M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ)) *
              (M.realNorm x : ℂ) ^ (-Complex.I * (t₀ : ℂ))) := by ring
        _ = (χ₀ x : ℂ) * (M.realNorm x : ℂ) ^ (Complex.I * (t₀ : ℂ) + -Complex.I * (t₀ : ℂ)) := by
            rw [← Complex.cpow_add _ _ hx0]
        _ = (χ₀ x : ℂ) := by
            rw [show Complex.I * (t₀ : ℂ) + -Complex.I * (t₀ : ℂ) = 0 by ring, Complex.cpow_zero,
              mul_one]
    rw [← mul_assoc, hcoeff]
  rw [hrhs] at hbase
  refine hbase.congr fun N ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_left_comm, ← Complex.cpow_add _ _ hx0]
  congr 2
  ring

/-- **Negated-index $(\gamma^{\mathbb{Z}})^\perp$-annihilator Poisson Summation Formula**:
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}\!\left(\chi_0\,|\cdot|_G^{-\frac{2\pi i m}{\log |\gamma|_G} - i t_0}\right)
    |x|_G^{\frac{2\pi i m}{\log |\gamma|_G} + i t_0}
  \xrightarrow{N \to \infty}
  \chi_0(x) \sum_{n \in \mathbb{Z}} \phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_annihilator_neg {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    let t₀ : ℝ := M.gammaPhase γ hγ χ₀
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (-(2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ)) - t₀)) *
          (M.realNorm x : ℂ) ^
            (2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ) +
              Complex.I * (t₀ : ℂ)))
      atTop
      (𝓝 ((χ₀ x : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  intro t₀
  refine (tendsto_poisson_jump_annihilator M hγ χ₀ hϕ hreg hdec x).congr fun N ↦ ?_
  rw [sum_Icc_neg_eq N]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  · congr 2; push_cast; ring
  · push_cast; ring

/-- **Untwisted $(\gamma^{\mathbb{Z}})^\perp$-annihilator Poisson Summation Formula**:
writing $\eta_m \coloneqq \chi_0\,|\cdot|_G^{\frac{2\pi i m}{\log |\gamma|_G} - i t_0} \in
(\gamma^{\mathbb{Z}})^\perp$,
\[
  \frac{1}{\log |\gamma|_G} \sum_{m=-N}^{N}
    \widehat{\phi}(\eta_m)\,(\eta_m(x))^{-1}
  \xrightarrow{N \to \infty}
  \sum_{n \in \mathbb{Z}} \phi_{\mathrm{avg}}(\gamma^n x).
\] -/
theorem tendsto_poisson_jump_annihilator_untwisted {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    let t₀ : ℝ := M.gammaPhase γ hγ χ₀
    let η : ℤ → PontryaginDual G := fun m ↦
      χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₀)
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ (η m) * ((η m x : ℂ)⁻¹))
      atTop
      (𝓝 (∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  intro t₀ η
  have hχx : (χ₀ x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hbase := (tendsto_poisson_jump_annihilator M hγ χ₀ hϕ hreg hdec x).const_mul ((χ₀ x : ℂ)⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ hχx, one_mul] at hbase
  refine hbase.congr fun N ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hηx : ((η m x : ℂ)⁻¹) =
      (χ₀ x : ℂ)⁻¹ * (M.realNorm x : ℂ) ^
        (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)) +
          Complex.I * (t₀ : ℂ)) := by
    change (((χ₀ x * M.normImagChar
      (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₀) x : Circle) : ℂ)⁻¹) = _
    rw [Circle.coe_mul, mul_inv, M.coe_normImagChar_eq_cpow, ← Complex.cpow_neg]
    congr 2
    push_cast
    ring
  rw [hηx]
  ring

/-! ### 3. Specializations: Smooth Case, Trivial Phase, Continuity Orbits, and Fiber Independence -/

/-- Piecewise smooth specialization of
`PaperLib.HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.tendsto_poisson_jump_charTwist`. -/
theorem tendsto_poisson_jump_of_piecewiseSmooth {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseSmoothPos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x))) :=
  tendsto_poisson_jump_charTwist M hγ χ₀ hϕ hreg.toPiecewiseC1Pos hdec x

/-- Piecewise smooth specialization of
`PaperLib.HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.tendsto_poisson_jump_annihilator`. -/
theorem tendsto_poisson_jump_annihilator_of_piecewiseSmooth {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseSmoothPos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    let t₀ : ℝ := M.gammaPhase γ hγ χ₀
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - t₀)) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)) +
              Complex.I * (t₀ : ℂ)))
      atTop
      (𝓝 ((χ₀ x : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x))) :=
  tendsto_poisson_jump_annihilator M hγ χ₀ hϕ hreg.toPiecewiseC1Pos hdec x

/-- When `χ₀ γ = 1`, `M.gammaPhase γ hγ χ₀ = 0` and the annihilator and $\chi_0$-twisted Poisson
summation formulas coincide directly. -/
theorem tendsto_poisson_jump_of_gamma_trivial {γ : G} (hγ : 1 < M.realNorm γ)
    {χ₀ : PontryaginDual G} (hχγ : χ₀ γ = 1) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) (x : G) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 ((χ₀ x : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  have ht0 : M.gammaPhase γ hγ χ₀ = 0 := M.gammaPhase_eq_zero_of_apply_eq_one hγ hχγ
  simpa only [ht0, sub_zero, Complex.ofReal_zero, mul_zero, add_zero] using
    tendsto_poisson_jump_annihilator M hγ χ₀ hϕ hreg hdec x

/-- Continuity-orbit specialization: if `M.realNorm (γ ^ n * x) ∉ S` for all `n : ℤ`, then
`M.fiberJumpAvg ϕ (γ ^ n * x) = ϕ (γ ^ n * x)` throughout the orbit sum. -/
theorem tendsto_poisson_jump_of_notMem {γ : G} (hγ : 1 < M.realNorm γ)
    (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ))
    {x : G} (hdisj : ∀ n : ℤ, M.realNorm (γ ^ n * x) ∉ S) :
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * ϕ (γ ^ n * x))) := by
  have hbase := tendsto_poisson_jump_charTwist M hγ χ₀ hϕ hreg hdec x
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have heq : (∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x)) =
      ∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * ϕ (γ ^ n * x) := by
    refine tsum_congr fun n ↦ ?_
    have hcont : ContinuousAt (M.sectionProfile ϕ) (M.realNorm (γ ^ n * x)) :=
      hreg.contDiffOn.continuousOn.continuousAt
        (hopen.mem_nhds ⟨M.realNorm_pos _, hdisj n⟩)
    rw [M.fiberJumpAvg_eq_of_continuousAt hϕ hcont]
  rwa [heq] at hbase

omit [MeasurableSpace G] [BorelSpace G] in
/-- Independence of the $\chi_0$-twisted orbit sum from the compact $G_1$-component of $x$. -/
theorem poisson_charTwist_tsum_ker_independent (χ₀ : PontryaginDual G) {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (γ x : G) (k : M.ker) :
    (∑' n : ℤ, (χ₀ (γ ^ n * ((k : G) * x)) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * ((k : G) * x))) =
      ∑' n : ℤ, (χ₀ (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x) := by
  refine tsum_congr fun n ↦ ?_
  have hlim₁ := hasOneSidedLims_of_isPiecewiseC1Pos hreg (M.realNorm_pos (γ ^ n * ((k : G) * x)))
  have hlim₂ := hasOneSidedLims_of_isPiecewiseC1Pos hreg (M.realNorm_pos (γ ^ n * x))
  rw [M.charTwist_fiberJumpAvg_eq_symmLimAvg hϕ hlim₁.1 hlim₁.2,
    M.charTwist_fiberJumpAvg_eq_symmLimAvg hϕ hlim₂.1 hlim₂.2,
    M.realNorm_mul, M.realNorm_mul, (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2, one_mul,
    M.realNorm_mul]

end PoissonJump

end ModulatedGroup

/-! ### 4. Internal Non-Degenerate Intended-Domain Sanity Checks -/

section NonVacuityWitnesses

private lemma isPiecewiseSmoothPos_of_eqOn_halfGaussJump {f : ℝ → ℂ}
    (heq_pos : EqOn f halfGaussJump (Ioi (0 : ℝ))) :
    IsPiecewiseSmoothPos f {1} := by
  have h0 := isPiecewiseSmoothPos_halfGaussJump
  refine
    { pos := h0.pos
      contDiffOn := h0.contDiffOn.congr fun t ht ↦ heq_pos ht.1
      hasRightLim_eulerIter := fun k t ht ↦ ?_
      hasLeftLim_eulerIter := fun k t ht ↦ ?_ }
  · obtain ⟨l, hl⟩ := h0.hasRightLim_eulerIter k t ht
    refine ⟨l, hl.congr' ?_⟩
    have heq := eulerHomogOp_iterate_congr_open k isOpen_Ioi heq_pos
    filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
    exact (heq ((h0.pos t ht).trans hu)).symm
  · obtain ⟨l, hl⟩ := h0.hasLeftLim_eulerIter k t ht
    refine ⟨l, hl.congr' ?_⟩
    have heq := eulerHomogOp_iterate_congr_open k isOpen_Ioi heq_pos
    filter_upwards [Ioo_mem_nhdsLT (h0.pos t ht)] with u hu
    exact (heq hu.1).symm

private lemma hasLogSuperExpDecay_of_eqOn_halfGaussJump {f : ℝ → ℂ}
    (heq_pos : EqOn f halfGaussJump (Ioi (0 : ℝ))) :
    HasLogSuperExpDecay f := by
  intro N
  obtain ⟨C, hC, T, hT, h⟩ := hasLogSuperExpDecay_halfGaussJump N
  refine ⟨C, hC, T, hT, fun t ht hlog ↦ ?_⟩
  have hfev : f =ᶠ[𝓝 t] halfGaussJump := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using heq_pos hu
  rw [heq_pos ht, eulerHomogOp_congr_nhds hfev]
  exact h t ht hlog

private theorem circleProdRPos_jump_witness :
    let _m : MeasurableSpace (Circle × ℝ≥0ˣ) := borel (Circle × ℝ≥0ˣ)
    have _hBorel : BorelSpace (Circle × ℝ≥0ˣ) := ⟨rfl⟩
    let M : ModulatedGroup (Circle × ℝ≥0ˣ) := ModulatedGroup.prodCompact Circle
    let γ : Circle × ℝ≥0ˣ := (-1, expPosReal 1)
    let χ₀ : PontryaginDual (Circle × ℝ≥0ˣ) := ContinuousMonoidHom.fst Circle ℝ≥0ˣ
    let ϕ : Circle × ℝ≥0ˣ → ℂ := fun p ↦ (p.1 : ℂ)⁻¹ * halfGaussJump ((p.2 : ℝ≥0) : ℝ)
    ∃ (hγ : 1 < M.realNorm γ),
      M.IsKerHomogeneous χ₀ ϕ ∧
      IsPiecewiseSmoothPos (M.sectionProfile ϕ) {1} ∧
      HasLogSuperExpDecay (M.sectionProfile ϕ) ∧
      M.fiberRightLim ϕ (1, 1) - M.fiberLeftLim ϕ (1, 1) = -1 ∧
      M.fiberJumpAvg ϕ (1, 1) = 1 / 2 ∧
      M.gammaPhase γ hγ χ₀ = Real.pi ∧
      Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            fourierTransform M.haarMeasure ϕ
              (χ₀ * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
            (M.realNorm (1, 1) : ℂ) ^
              (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
        atTop
        (𝓝 (∑' n : ℤ, (χ₀ (γ ^ n * (1, 1)) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * (1, 1)))) ∧
      Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            fourierTransform M.haarMeasure ϕ
              (χ₀ * M.normImagChar
                (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ χ₀)) *
            (M.realNorm (1, 1) : ℂ) ^
              (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ)) +
                Complex.I * (M.gammaPhase γ hγ χ₀ : ℂ)))
        atTop
        (𝓝 ((χ₀ (1, 1) : ℂ) * ∑' n : ℤ, M.fiberJumpAvg ϕ (γ ^ n * (1, 1)))) := by
  intro _m _hBorel M γ χ₀ ϕ
  have hγ_norm : M.realNorm γ = Real.exp 1 := by
    change ((expPosReal 1 : ℝ≥0) : ℝ) = Real.exp 1
    exact expPosReal_coe 1
  have hγ : 1 < M.realNorm γ := by
    rw [hγ_norm]
    exact Real.one_lt_exp_iff.mpr one_pos
  have hϕ_hom : M.IsKerHomogeneous χ₀ ϕ := by
    rw [M.isKerHomogeneous_def]
    intro k x
    have hk2 : k.1.2 = 1 := MonoidHom.mem_ker.mp k.2
    change (((k.1.1⁻¹ * x.1 : Circle) : ℂ)⁻¹) *
        halfGaussJump (((k.1.2⁻¹ * x.2 : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (k.1.1 : ℂ) * ((x.1 : ℂ)⁻¹ * halfGaussJump ((x.2 : ℝ≥0) : ℝ))
    rw [hk2, inv_one, one_mul, Circle.coe_mul, Circle.coe_inv, mul_inv, inv_inv, mul_assoc]
  have hprof : M.sectionProfile ϕ = fun t : ℝ ↦ if 0 < t then halfGaussJump t else 0 := by
    funext t
    rw [M.sectionProfile_def]
    split_ifs with ht
    · change ((1 : Circle) : ℂ)⁻¹ * halfGaussJump (((expPosReal (Real.log t) : ℝ≥0) : ℝ)) =
        halfGaussJump t
      rw [expPosReal_coe, Real.exp_log ht]
      simp
    · rfl
  have hprof_eq_pos : EqOn (M.sectionProfile ϕ) halfGaussJump (Ioi (0 : ℝ)) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    simp only [hprof, ht0, ↓reduceIte]
  have hprof_ev : ∀ {t : ℝ}, 0 < t → M.sectionProfile ϕ =ᶠ[𝓝 t] halfGaussJump := fun {t} ht ↦ by
    filter_upwards [Ioi_mem_nhds ht] with u hu using hprof_eq_pos hu
  have hreg : IsPiecewiseSmoothPos (M.sectionProfile ϕ) {1} :=
    isPiecewiseSmoothPos_of_eqOn_halfGaussJump hprof_eq_pos
  have hdec : HasLogSuperExpDecay (M.sectionProfile ϕ) :=
    hasLogSuperExpDecay_of_eqOn_halfGaussJump hprof_eq_pos
  have hfst : (M.splitEquiv (1, 1)).1 = 1 := by
    apply Subtype.ext
    rw [M.coe_splitEquiv_fst]
    change (1 : Circle × ℝ≥0ˣ) * (M.sectionHom (M.norm 1))⁻¹ = 1
    simp
  have hnorm1 : M.realNorm (1, 1) = 1 := M.realNorm_one
  have hfib_eq : (fun t : ℝ ↦ if 0 < t then
      ϕ (M.sectionHom (expPosReal (Real.log t)) * ((1 : M.ker) : Circle × ℝ≥0ˣ)) else 0) =
      M.sectionProfile ϕ := by
    funext t
    rw [M.sectionProfile_def]
    split_ifs <;> simp
  have hR : M.fiberRightLim ϕ (1, 1) = rightLim halfGaussJump 1 := by
    rw [M.fiberRightLim_def, hfst, hnorm1, hfib_eq]
    obtain ⟨l, hl⟩ := isPiecewiseSmoothPos_halfGaussJump.hasRightLim_eulerIter 0 1 (by simp)
    rw [Function.iterate_zero_apply] at hl
    have hl' := hl.congr' ((hprof_ev zero_lt_one).filter_mono nhdsWithin_le_nhds |>.symm)
    rw [rightLim_eq_of_tendsto hl', rightLim_eq_of_tendsto hl]
  have hL : M.fiberLeftLim ϕ (1, 1) = leftLim halfGaussJump 1 := by
    rw [M.fiberLeftLim_def, hfst, hnorm1, hfib_eq]
    obtain ⟨l, hl⟩ := isPiecewiseSmoothPos_halfGaussJump.hasLeftLim_eulerIter 0 1 (by simp)
    rw [Function.iterate_zero_apply] at hl
    have hl' := hl.congr' ((hprof_ev zero_lt_one).filter_mono nhdsWithin_le_nhds |>.symm)
    rw [leftLim_eq_of_tendsto hl', leftLim_eq_of_tendsto hl]
  have hjump : M.fiberRightLim ϕ (1, 1) - M.fiberLeftLim ϕ (1, 1) = -1 := by
    rw [hR, hL, jump_halfGaussJump_one]
  have havg : M.fiberJumpAvg ϕ (1, 1) = 1 / 2 := by
    rw [M.fiberJumpAvg_def, hR, hL, ← symmLimAvg_apply, symmLimAvg_halfGaussJump_one]
  have hphase : M.gammaPhase γ hγ χ₀ = Real.pi := by
    have hlog : Real.log (M.realNorm γ) = 1 := by rw [hγ_norm, Real.log_exp]
    exact (M.existsUnique_gammaPhase γ hγ χ₀).unique
      ⟨M.gammaPhase_mem_Ico γ hγ χ₀, M.exp_gammaPhase_eq γ hγ χ₀⟩
      ⟨⟨Real.pi_pos.le, by rw [hlog, div_one]; linarith [Real.pi_pos]⟩, by
        rw [hlog, mul_one]
        apply Subtype.ext
        change Complex.exp (Real.pi * Complex.I) = ((-1 : Circle) : ℂ)
        rw [Complex.exp_pi_mul_I]
        rfl⟩
  have hpois1 := ModulatedGroup.tendsto_poisson_jump_of_piecewiseSmooth M hγ χ₀ hϕ_hom hreg hdec
    (1, 1)
  have hpois2 :=
    ModulatedGroup.tendsto_poisson_jump_annihilator_of_piecewiseSmooth M hγ χ₀ hϕ_hom hreg hdec
      (1, 1)
  exact ⟨hγ, hϕ_hom, hreg, hdec, hjump, havg, hphase, hpois1, hpois2⟩

private theorem ideleClassGroup_poisson_jump_witness (K : Type*) [Field K] [NumberField K]
    [MeasurableSpace (NumberField.IdeleClassGroup (𝓞 K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (𝓞 K) K)]
    (w : NumberField.InfinitePlace K) (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    let M := ModulatedGroup.ideleClassGroup K w
    let γ := M.sectionHom (expPosReal 1)
    let ϕ : NumberField.IdeleClassGroup (𝓞 K) K → ℂ := fun c ↦ halfGaussJump (M.realNorm c)
    Tendsto (fun N : ℕ ↦ ((Real.log (M.realNorm γ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierTransform M.haarMeasure ϕ
            (1 * M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ))) *
          (M.realNorm x : ℂ) ^
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (Real.log (M.realNorm γ) : ℂ))))
      atTop
      (𝓝 (∑' n : ℤ, ((1 : PontryaginDual _) (γ ^ n * x) : ℂ) * M.fiberJumpAvg ϕ (γ ^ n * x))) := by
  intro M γ ϕ
  have hγ : 1 < M.realNorm γ := by
    rw [M.realNorm_sectionHom, expPosReal_coe]
    exact Real.one_lt_exp_iff.mpr one_pos
  have hϕ_hom : M.IsKerHomogeneous 1 ϕ := by
    rw [M.isKerHomogeneous_def]
    intro k c
    simp only [ϕ, M.realNorm_mul, M.realNorm_inv, (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2,
      inv_one, one_mul]
    change _ = ((1 : Circle) : ℂ) * _
    simp
  have hprof_eq_pos : EqOn (M.sectionProfile ϕ) halfGaussJump (Ioi (0 : ℝ)) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    simp only [M.sectionProfile_def, ht0, ↓reduceIte, ϕ, M.realNorm_sectionHom, expPosReal_coe,
      Real.exp_log ht0]
  have hreg : IsPiecewiseSmoothPos (M.sectionProfile ϕ) {1} :=
    isPiecewiseSmoothPos_of_eqOn_halfGaussJump hprof_eq_pos
  have hdec : HasLogSuperExpDecay (M.sectionProfile ϕ) :=
    hasLogSuperExpDecay_of_eqOn_halfGaussJump hprof_eq_pos
  exact ModulatedGroup.tendsto_poisson_jump_of_piecewiseSmooth M hγ 1 hϕ_hom hreg hdec x

end NonVacuityWitnesses

end PaperLib.HarmonicAnalysis.SchwartzBruhat
