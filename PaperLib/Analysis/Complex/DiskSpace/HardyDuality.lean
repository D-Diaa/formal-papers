/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import PaperLib.Analysis.Complex.PolydiskHardy.Basic
import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Closed Boundary Submodule and Complex-Linear Cauchy Duality of Disc Hardy Spaces $H^p(\mathbb{D})$

Establishes the analytic Fourier characterization of the isometric boundary range
`Set.range (Complex.DiskHardySpace.boundaryLp p)` in $L^p(\mathbb{T})$ ($1 \le p < \infty$),
the closed boundary submodule equivalence for `Complex.DiskHardySpace p`, and M. Riesz's
complex-linear Cauchy pairing duality `Complex.DiskHardySpace.cauchyDualEquiv` identifying
`StrongDual ℂ (Complex.DiskHardySpace p)` with `Complex.DiskHardySpace q` for Hölder conjugate
exponents $1 < p, q < \infty$ (`p.HolderConjugate q`), completely in Lean with standard axioms:

1. **Boundary $L^p$ Fourier characterization ($1 \le p < \infty$)**:
   `boundaryLp_monomial_ae_eq`, `boundaryLp_monomial_eq_fourierLp`,
   `isClosed_range_boundaryLp`, `mem_range_boundaryLp_iff`, and
   `exists_boundaryLp_eq_of_fourierCoeff_neg_eq_zero` via Fejér–Cesàro approximation in
   $L^p(\mathbb{T})$, `fourierCoeff_boundaryLp_nat`, and `fourierCoeff_boundaryLp_neg`.
2. **Closed boundary submodule ($1 \le p < \infty$)**:
   `boundarySubmodule`, `isClosed_boundarySubmodule`, `boundarySubmoduleEquiv`, and
   `coe_boundarySubmoduleEquiv_apply` transporting `DiskHardySpace p` isometrically onto the
   closed boundary subspace of `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`.
3. **Complex-linear Cauchy pairing ($1 < p, q < \infty$, `p.HolderConjugate q`)**:
   `cauchyPairing` ($\langle f, g \rangle_{\mathrm{Cauchy}} =
   \int_{\mathbb{T}} f^*(e^{2\pi i\theta}) g^*(e^{-2\pi i\theta})\,\mathrm{d}\theta$),
   `norm_cauchyPairing_le`, `norm_cauchyPairing_apply_le`, `cauchyPairing_symm`,
   `cauchyPairing_monomial_right`, `cauchyPairing_monomial_left`, `cauchyPairing_monomial_monomial`,
   `cauchyPairing_radDil_right`, `cauchyPairing_radDil_left`, and Abel-sum limit formulas.
4. **Banach-space Cauchy duality isomorphism ($1 < p, q < \infty$)**:
   `cauchyPairing_injective`, `cauchyPairing_surjective` (via Hahn–Banach extension, `Lp.dualEquiv`,
   circle reflection, and the M. Riesz projection `carleson_hunt_exists_circleRieszProj_Lp`),
   `cauchyDualEquiv`, Schwarz-conjugation compatibility, Taylor-functional preimages, and the
   holomorphic Cauchy reproducing-kernel preimage `cauchyDualEquiv_symm_evalCLM_apply_of_mem`.

## Main declarations

* `Complex.DiskHardySpace.isClosed_range_boundaryLp`,
  `Complex.DiskHardySpace.mem_range_boundaryLp_iff`,
  `Complex.DiskHardySpace.exists_boundaryLp_eq_of_fourierCoeff_neg_eq_zero`.
* `Complex.DiskHardySpace.boundarySubmodule`,
  `Complex.DiskHardySpace.isClosed_boundarySubmodule`,
  `Complex.DiskHardySpace.boundarySubmoduleEquiv`.
* `Complex.DiskHardySpace.cauchyPairing`,
  `Complex.DiskHardySpace.cauchyPairing_symm`,
  `Complex.DiskHardySpace.cauchyPairing_monomial_right`,
  `Complex.DiskHardySpace.cauchyPairing_monomial_left`,
  `Complex.DiskHardySpace.cauchyPairing_radDil_right`,
  `Complex.DiskHardySpace.cauchyPairing_radDil_left`.
* `Complex.DiskHardySpace.cauchyDualEquiv`,
  `Complex.DiskHardySpace.cauchyDualEquiv_symm_taylorCoeffCLM`,
  `Complex.DiskHardySpace.cauchyDualEquiv_symm_evalCLM_apply_of_mem`.
-/

public section

noncomputable section

open AddCircle Filter MeasureTheory Metric PolydiscHardyCore Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex.DiskHardySpace

/-! ### Section 1: Boundary $L^p$ Range Characterization via Vanishing Negative Fourier Modes -/

section BoundaryRange

private instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma hp_pos {p : ℝ} [Fact (1 ≤ p)] : (0 : ℝ) < p :=
  lt_of_lt_of_le zero_lt_one Fact.out

private lemma measurePreserving_neg_unitCircleMeasure :
    MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ -θ) unitCircleMeasure unitCircleMeasure := by
  change MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ -θ)
    (AddCircle.haarAddCircle (T := 1)) (AddCircle.haarAddCircle (T := 1))
  exact Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))

/-- Two continuous `ℂ`-linear maps out of `DiskHardySpace p` agreeing on all monomials are equal. -/
theorem eq_of_eq_on_monomial' {p : ℝ} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T₁ T₂ : DiskHardySpace p →L[ℂ] E}
    (h : ∀ n : ℕ, T₁ (monomial p n) = T₂ (monomial p n)) :
    T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardySpace p)) :=
    fun _ hg ↦ Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x)
      (by rintro _ ⟨n, rfl⟩; exact h n) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hg
  exact ContinuousLinearMap.ext fun g ↦ congrFun
    (Continuous.ext_on (dense_span_monomial p) T₁.continuous T₂.continuous hspan) g

/-- For every `n : ℕ`, the boundary function `boundaryLp p (monomial p n)` equals the `n`-th
Fourier character `fourierLp (ENNReal.ofReal p) n` in
`Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`. -/
theorem boundaryLp_monomial_eq_fourierLp (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    boundaryLp p (monomial p n) =
      (fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ) :
        Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) := by
  have hp0 : 0 < p := hp_pos (p := p)
  set q : ℝ≥0∞ := ENNReal.ofReal p
  let target : Lp ℂ q unitCircleMeasure := fourierLp (T := 1) q (n : ℤ)
  have hχ_eq : ∀ θ : AddCircle (1 : ℝ), fourier (T := 1) (n : ℤ) θ = circleChar θ ^ n :=
    fun θ ↦ (circleChar_pow n θ).symm
  have hlim_target : Tendsto (fun r : ℝ ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 (monomial p n) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcont_pow : Tendsto (fun r : ℝ ↦ |r ^ n - 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      rw [show (0 : ℝ) = |(1 : ℝ) ^ n - 1| by simp]
      exact (((continuous_pow n).sub continuous_const).abs.tendsto 1).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcont_pow
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]
    have hfour_target : (target : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fourier (T := 1) (n : ℤ) :=
      coeFn_fourierLp (T := 1) q (n : ℤ)
    have hae : ((radialSliceLp p r hr.1 hr.2 (monomial p n) - target :
        Lp ℂ q unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun θ ↦ ((r : ℂ) ^ n - 1) * circleChar θ ^ n := by
      filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr.1 hr.2 (monomial p n)) target,
        radialSliceLp_ae_eq r hr.1 hr.2 (monomial p n), hfour_target] with θ hsub hrad hfour
      have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]; exact hr.2
      rw [hsub, Pi.sub_apply, hrad, monomial_apply_of_mem n hmem, hfour, hχ_eq θ, mul_pow]; ring
    have haesm : AEStronglyMeasurable
        (fun θ : AddCircle (1 : ℝ) ↦ ((r : ℂ) ^ n - 1) * circleChar θ ^ n) unitCircleMeasure :=
      (continuous_const.mul (continuous_circleChar.pow n)).aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top haesm,
      eLpNorm', ENNReal.toReal_ofReal hp0.le]
    have henorm : ∀ θ : AddCircle (1 : ℝ),
        ‖((r : ℂ) ^ n - 1) * circleChar θ ^ n‖ₑ ^ p = ENNReal.ofReal (|r ^ n - 1| ^ p) :=
      fun θ ↦ by
        rw [← ofReal_norm, norm_mul, norm_pow, norm_circleChar, one_pow, mul_one,
          show ((r : ℂ) ^ n - 1) = ((r ^ n - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    simp_rw [henorm, lintegral_const, measure_univ, mul_one]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity),
      ← Real.rpow_mul (abs_nonneg _), one_div, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  exact tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p (monomial p n)) hlim_target

/-- Almost-everywhere evaluation of `boundaryLp p (monomial p n)` on `AddCircle (1 : ℝ)`. -/
theorem boundaryLp_monomial_ae_eq (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    (boundaryLp p (monomial p n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ circleChar θ ^ n := by
  rw [boundaryLp_monomial_eq_fourierLp]
  have h1 : ((fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ) :
      Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fourier (T := 1) (n : ℤ) :=
    coeFn_fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ)
  filter_upwards [h1] with θ hθ
  exact hθ.trans (circleChar_pow n θ).symm

/-- The range of `boundaryLp p` is a closed set in `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`. -/
theorem isClosed_range_boundaryLp (p : ℝ) [Fact (1 ≤ p)] :
    IsClosed (Set.range (boundaryLp p)) :=
  (boundaryLp p).isometry.isClosedEmbedding.isClosed_range

/-- **Fourier characterization of the boundary range of $H^p(\mathbb{D})$** ($1 \le p < \infty$):
an element `F : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure` belongs to `Set.range (boundaryLp p)` if
and only if all of its negative Fourier coefficients vanish (`∀ k < 0, fourierCoeff F k = 0`). -/
theorem mem_range_boundaryLp_iff (p : ℝ) [Fact (1 ≤ p)]
    (F : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    F ∈ Set.range (boundaryLp p) ↔
      ∀ k : ℤ, k < 0 → fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) k = 0 := by
  refine ⟨by rintro ⟨f, rfl⟩ k hk; exact fourierCoeff_boundaryLp_neg p hk f, fun hF ↦ ?_⟩
  let F_haar : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) := F
  let C_N : ℕ → Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    fun N ↦ circleCesaroMeanLp (T := 1) (ENNReal.ofReal p) N F_haar
  have hlim_norm : Tendsto (fun N : ℕ ↦ ‖C_N N - F‖) atTop (𝓝 0) :=
    tendsto_norm_circleCesaroMeanLp_sub (ENNReal.ofReal p) ENNReal.ofReal_ne_top F_haar
  have hlim : Tendsto C_N atTop (𝓝 F) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm
  refine (isClosed_range_boundaryLp p).mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  let c : ℕ → ℂ := fun n ↦
    ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) (n : ℤ)
  let f_N : DiskHardySpace p := ∑ n ∈ Finset.range N, c n • monomial p n
  refine ⟨f_N, ?_⟩
  have hmap : boundaryLp p f_N = ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ
      (∑ n ∈ Finset.range N, c n • fourier (T := 1) (n : ℤ)) := by
    dsimp only [f_N]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [LinearIsometry.map_smul, ContinuousLinearMap.map_smul, boundaryLp_monomial_eq_fourierLp]
    rfl
  rw [hmap]
  apply Lp.ext
  have h1 : ((ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ
      (∑ n ∈ Finset.range N, c n • fourier (T := 1) (n : ℤ))) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      unitCircleMeasure] ⇑(∑ n ∈ Finset.range N, c n • fourier (T := 1) (n : ℤ)) :=
    ContinuousMap.coeFn_toLp unitCircleMeasure _
  have h2 : (C_N N : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] circleCesaroMean N F_haar :=
    coeFn_circleCesaroMeanLp (T := 1) (ENNReal.ofReal p) N F_haar
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, ContinuousMap.sum_apply, circleCesaroMean_eq_sum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsub : Finset.image (fun n : ℕ ↦ (n : ℤ)) (Finset.range N) ⊆
        Finset.Ioo (-(N : ℤ)) N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Ioo]; omega
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hfc_eq : fourierCoeff (F_haar : AddCircle (1 : ℝ) → ℂ) (n : ℤ) =
          fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) (n : ℤ) := rfl
      simp only [ContinuousMap.smul_apply, smul_eq_mul, Int.cast_natCast, c, hfc_eq]; ring
    · intro k hk hnot
      have hk_neg : k < 0 := by
        by_contra hk_nn
        push Not at hk_nn
        apply hnot
        rw [Finset.mem_image]
        refine ⟨k.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hk_nn⟩
        rw [Finset.mem_Ioo] at hk; omega
      change ((1 - |(k : ℝ)| / N : ℝ) : ℂ) •
          (fourier (T := 1) k x • fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) k) = 0
      simp [hF k hk_neg]

/-- Existence and uniqueness of the Hardy preimage of any `F ∈ L^p(𝕋)` with vanishing negative
Fourier coefficients. -/
theorem exists_boundaryLp_eq_of_fourierCoeff_neg_eq_zero (p : ℝ) [Fact (1 ≤ p)]
    (F : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure)
    (hF : ∀ k : ℤ, k < 0 → fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) k = 0) :
    ∃! f : DiskHardySpace p, boundaryLp p f = F := by
  obtain ⟨f, hf⟩ := (mem_range_boundaryLp_iff p F).mpr hF
  exact ⟨f, hf, fun g hg ↦ (boundaryLp p).injective (hg.trans hf.symm)⟩

end BoundaryRange

/-! ### Section 2: Closed Boundary Submodule of $H^p(\mathbb{D})$ ($1 \le p < \infty$) -/

section BoundarySubmodule

/-- The closed submodule of `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure` spanned by the boundary
values of `DiskHardySpace p`. -/
def boundarySubmodule (p : ℝ) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :=
  LinearMap.range (boundaryLp p).toLinearMap

/-- `boundarySubmodule p` is closed in `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`. -/
theorem isClosed_boundarySubmodule (p : ℝ) [Fact (1 ≤ p)] :
    IsClosed (boundarySubmodule p : Set (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure)) :=
  isClosed_range_boundaryLp p

/-- Canonical `ℂ`-linear isometric equivalence between `DiskHardySpace p` and
`boundarySubmodule p`. -/
def boundarySubmoduleEquiv (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p ≃ₗᵢ[ℂ] boundarySubmodule p :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (boundaryLp p).toLinearMap.rangeRestrict
      norm_map' := fun f ↦ (boundaryLp p).norm_map f }
    (boundaryLp p).toLinearMap.surjective_rangeRestrict

@[simp]
theorem coe_boundarySubmoduleEquiv_apply (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    (boundarySubmoduleEquiv p f : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) =
      boundaryLp p f := by
  rfl

end BoundarySubmodule

/-! ### Section 3: Complex-Linear Cauchy Pairing on $H^p(\mathbb{D}) \times H^q(\mathbb{D})$ -/

section CauchyPairing

private instance instFactZeroLtOne' : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Circle reflection `θ ↦ -θ` as a `ℂ`-linear isometric equivalence on
`Lp ℂ (ENNReal.ofReal q) unitCircleMeasure`. -/
def circleFlipLp (q : ℝ) [Fact (1 ≤ q)] :
    Lp ℂ (ENNReal.ofReal q) unitCircleMeasure ≃ₗᵢ[ℂ]
      Lp ℂ (ENNReal.ofReal q) unitCircleMeasure :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    measurePreserving_neg_unitCircleMeasure
    measurePreserving_neg_unitCircleMeasure
    (Eventually.of_forall fun θ ↦ neg_neg θ)

/-- Almost-everywhere evaluation of `circleFlipLp q G`. -/
theorem coeFn_circleFlipLp {q : ℝ} [Fact (1 ≤ q)]
    (G : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure) :
    (circleFlipLp q G : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun θ ↦ G (-θ) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    measurePreserving_neg_unitCircleMeasure
    measurePreserving_neg_unitCircleMeasure
    (Eventually.of_forall fun θ ↦ neg_neg θ) G

/-- `circleFlipLp q` is involutive: `circleFlipLp q (circleFlipLp q G) = G`. -/
@[simp]
theorem circleFlipLp_involutive {q : ℝ} [Fact (1 ≤ q)]
    (G : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure) :
    circleFlipLp q (circleFlipLp q G) = G := by
  apply Lp.ext
  have h1 := coeFn_circleFlipLp (circleFlipLp q G)
  have h2 := measurePreserving_neg_unitCircleMeasure.quasiMeasurePreserving.ae_eq_comp
    (coeFn_circleFlipLp G)
  filter_upwards [h1, h2] with θ hθ1 hθ2
  exact hθ1.trans (by simpa [Function.comp_apply] using hθ2)

/-- Circle reflection reverses Fourier indices on `Lp ℂ (ENNReal.ofReal q) unitCircleMeasure`. -/
theorem fourierCoeff_circleFlipLp {q : ℝ} [Fact (1 ≤ q)]
    (G : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure) (k : ℤ) :
    fourierCoeff (circleFlipLp q G : AddCircle (1 : ℝ) → ℂ) k =
      fourierCoeff (G : AddCircle (1 : ℝ) → ℂ) (-k) := by
  have hae : (circleFlipLp q G : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun θ ↦ G (-θ) := coeFn_circleFlipLp G
  rw [fourierCoeff_congr_ae hae]
  exact TauCeti.fourierCoeff_comp_neg (T := 1) G k

/-- **Complex-linear Cauchy pairing** on $H^p(\mathbb{D}) \times H^q(\mathbb{D})$ for Hölder
conjugate exponents `p.HolderConjugate q`:
$$
  \langle f, g \rangle_{\mathrm{Cauchy}}
  := \int_{\mathbb{T}} f^*(e^{2\pi i \theta})\, g^*(e^{-2\pi i \theta}) \, \mathrm{d}\theta,
$$
bundled as a continuous `ℂ`-linear map `DiskHardySpace q →L[ℂ] StrongDual ℂ (DiskHardySpace p)`. -/
def cauchyPairing (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) :
    DiskHardySpace q →L[ℂ] StrongDual ℂ (DiskHardySpace p) :=
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  (ContinuousLinearMap.precomp ℂ (boundaryLp p).toContinuousLinearMap).comp
    ((MeasureTheory.Lp.toDual ℂ unitCircleMeasure (ENNReal.ofReal q)
        (ENNReal.ofReal p)).toContinuousLinearMap.comp
      ((circleFlipLp q).toLinearIsometry.toContinuousLinearMap.comp
        (boundaryLp q).toContinuousLinearMap))

/-- Definitional integral formula for `cauchyPairing p q hpq g f`. -/
theorem cauchyPairing_def (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (g : DiskHardySpace q) (f : DiskHardySpace p) :
    cauchyPairing p q hpq g f =
      ∫ θ : AddCircle (1 : ℝ),
        (circleFlipLp q (boundaryLp q g) : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure := by
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  dsimp only [cauchyPairing, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  exact MeasureTheory.Lp.toDual_apply _ _

/-- Pointwise integral formula for `cauchyPairing` in terms of `θ ↦ boundaryLp q g (-θ)`. -/
@[grind =]
theorem cauchyPairing_apply (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (g : DiskHardySpace q) (f : DiskHardySpace p) :
    cauchyPairing p q hpq g f =
      ∫ θ : AddCircle (1 : ℝ),
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-θ) ∂unitCircleMeasure := by
  rw [cauchyPairing_def]
  exact integral_congr_ae ((coeFn_circleFlipLp (boundaryLp q g)).mono fun θ hθ ↦ by
    dsimp only at hθ ⊢; rw [hθ, mul_comm])

/-- Contractive operator-norm bound `‖cauchyPairing p q hpq g‖ ≤ ‖g‖`. -/
theorem norm_cauchyPairing_apply_le {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) :
    ‖cauchyPairing p q hpq g‖ ≤ ‖g‖ := by
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ ?_
  have heq : cauchyPairing p q hpq g f =
      MeasureTheory.Lp.toDual ℂ unitCircleMeasure (ENNReal.ofReal q) (ENNReal.ofReal p)
        (circleFlipLp q (boundaryLp q g)) (boundaryLp p f) := by
    rw [cauchyPairing_def, MeasureTheory.Lp.toDual_apply]
  calc ‖cauchyPairing p q hpq g f‖
      = ‖MeasureTheory.Lp.toDual ℂ unitCircleMeasure (ENNReal.ofReal q) (ENNReal.ofReal p)
          (circleFlipLp q (boundaryLp q g)) (boundaryLp p f)‖ := by rw [heq]
    _ ≤ ‖MeasureTheory.Lp.toDual ℂ unitCircleMeasure (ENNReal.ofReal q) (ENNReal.ofReal p)
          (circleFlipLp q (boundaryLp q g))‖ * ‖boundaryLp p f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖g‖ * ‖f‖ := by
        rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map,
          (boundaryLp q).norm_map, (boundaryLp p).norm_map]

/-- Contractive operator-norm bound `‖cauchyPairing p q hpq‖ ≤ 1`. -/
theorem norm_cauchyPairing_le {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    ‖cauchyPairing p q hpq‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    rw [one_mul]; exact norm_cauchyPairing_apply_le hpq g

/-- Bilinear Hölder bound `‖cauchyPairing p q hpq g f‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_cauchyPairing_apply_apply_le {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p) :
    ‖cauchyPairing p q hpq g f‖ ≤ ‖g‖ * ‖f‖ :=
  ((cauchyPairing p q hpq g).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_cauchyPairing_apply_le hpq g) (norm_nonneg f))

/-- **Symmetry of the Cauchy pairing** under swapping `(p, q)` and `(f, g)`:
`cauchyPairing p q hpq g f = cauchyPairing q p hpq.symm f g`. -/
theorem cauchyPairing_symm {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (g : DiskHardySpace q) (f : DiskHardySpace p) :
    cauchyPairing p q hpq g f = cauchyPairing q p hpq.symm f g := by
  rw [cauchyPairing_apply, cauchyPairing_apply]
  have hneg : ∫ θ : AddCircle (1 : ℝ),
      (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (-θ) *
        (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-(-θ)) ∂unitCircleMeasure =
      ∫ θ : AddCircle (1 : ℝ),
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-θ) ∂unitCircleMeasure := by
    change ∫ θ : AddCircle (1 : ℝ),
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (-θ) *
          (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-(-θ)) ∂AddCircle.haarAddCircle =
      ∫ θ : AddCircle (1 : ℝ),
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-θ) ∂AddCircle.haarAddCircle
    exact integral_neg_eq_self
      (fun θ : AddCircle (1 : ℝ) ↦
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLp q g : AddCircle (1 : ℝ) → ℂ) (-θ))
      AddCircle.haarAddCircle
  rw [← hneg]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by dsimp only; rw [neg_neg, mul_comm])

/-- Evaluating `cauchyPairing p q hpq g` on `monomial p n` recovers `taylorCoeffCLM q n g`. -/
@[simp, grind =]
theorem cauchyPairing_monomial_right {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (n : ℕ) :
    cauchyPairing p q hpq g (monomial p n) = taylorCoeffCLM q n g := by
  rw [cauchyPairing_def]
  set Fg : AddCircle (1 : ℝ) → ℂ := (circleFlipLp q (boundaryLp q g) : AddCircle (1 : ℝ) → ℂ)
  have hae : (fun θ : AddCircle (1 : ℝ) ↦ Fg θ *
        (boundaryLp p (monomial p n) : AddCircle (1 : ℝ) → ℂ) θ) =ᵐ[unitCircleMeasure]
      fun θ ↦ fourier (T := 1) (-(-(n : ℤ))) θ • Fg θ := by
    filter_upwards [boundaryLp_monomial_ae_eq p n] with θ hθ
    rw [hθ, neg_neg, circleChar_pow n θ, smul_eq_mul, mul_comm]
  have hfc : ∫ θ : AddCircle (1 : ℝ), fourier (T := 1) (-(-(n : ℤ))) θ • Fg θ
      ∂unitCircleMeasure = fourierCoeff Fg (-(n : ℤ)) := rfl
  rw [integral_congr_ae hae, hfc, fourierCoeff_circleFlipLp, neg_neg, fourierCoeff_boundaryLp_nat]

/-- Evaluating `cauchyPairing p q hpq (monomial q m) f` recovers `taylorCoeffCLM p m f`. -/
@[simp, grind =]
theorem cauchyPairing_monomial_left {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (m : ℕ) (f : DiskHardySpace p) :
    cauchyPairing p q hpq (monomial q m) f = taylorCoeffCLM p m f := by
  rw [cauchyPairing_symm hpq, cauchyPairing_monomial_right hpq.symm]

/-- Exact biorthogonality of monomials under `cauchyPairing`:
`cauchyPairing p q hpq (monomial q m) (monomial p n) = δ_{m, n}`. -/
theorem cauchyPairing_monomial_monomial {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (m n : ℕ) :
    cauchyPairing p q hpq (monomial q m) (monomial p n) = if n = m then 1 else 0 := by
  rw [cauchyPairing_monomial_right, taylorCoeffCLM_monomial]

/-- Radial-dilation Taylor series formula on the right (`0 ≤ r < 1`):
`cauchyPairing p q hpq g (radDil p r hr0 hr1 f) = ∑' n, a_n(f) * a_n(g) * r ^ n`. -/
theorem cauchyPairing_radDil_right {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cauchyPairing p q hpq g (radDil p r hr0 hr1 f) =
      ∑' n : ℕ, taylorCoeffCLM p n f * taylorCoeffCLM q n g * (r : ℂ) ^ n := by
  have hsum_mon : Summable (fun n : ℕ ↦
      (taylorCoeffCLM p n f * (r : ℂ) ^ n) • monomial p n) :=
    Summable.of_norm_bounded (summable_norm_taylorCoeff_mul_pow f hr0 hr1) fun n ↦ by
      rw [norm_smul, norm_monomial, mul_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0]
  have hrad_eq : radDil p r hr0 hr1 f =
      ∑' n : ℕ, (taylorCoeffCLM p n f * (r : ℂ) ^ n) • monomial p n := by
    apply ext_of_taylorCoeffCLM_eq; intro k
    rw [taylorCoeffCLM_radDil, (taylorCoeffCLM p k).map_tsum hsum_mon,
      tsum_eq_single k fun n hnk ↦ by simp [taylorCoeffCLM_monomial, hnk.symm]]
    simp [taylorCoeffCLM_monomial, mul_comm]
  rw [hrad_eq, (cauchyPairing p q hpq g).map_tsum hsum_mon]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearMap.map_smul, cauchyPairing_monomial_right, smul_eq_mul]; ring

/-- Radial-dilation Taylor series formula on the left (`0 ≤ r < 1`). -/
theorem cauchyPairing_radDil_left {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cauchyPairing p q hpq (radDil q r hr0 hr1 g) f =
      ∑' n : ℕ, taylorCoeffCLM p n f * taylorCoeffCLM q n g * (r : ℂ) ^ n := by
  rw [cauchyPairing_symm hpq, cauchyPairing_radDil_right hpq.symm f g hr0 hr1]
  exact tsum_congr fun n ↦ by ring

/-- Abel-sum limit formula for `cauchyPairing`:
`∑' n, a_n(f) * a_n(g) * r ^ n → cauchyPairing p q hpq g f` as `r → 1⁻`. -/
theorem tendsto_tsum_taylorCoeff_pow_cauchyPairing {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, taylorCoeffCLM p n f * taylorCoeffCLM q n g * (r : ℂ) ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (cauchyPairing p q hpq g f)) := by
  have hcont := ((cauchyPairing p q hpq g).continuous.tendsto f).comp (tendsto_radDil p f)
  refine hcont.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hr, cauchyPairing_radDil_right hpq g f hr.1 hr.2]

end CauchyPairing

/-! ### Section 4: M. Riesz Complex-Linear Cauchy Duality Isomorphism ($1 < p, q < \infty$) -/

section CauchyDualityIsomorphism

private instance instFactZeroLtOne'' : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- `cauchyPairing p q hpq` is injective. -/
theorem cauchyPairing_injective {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    Function.Injective (cauchyPairing p q hpq) := fun g₁ g₂ h ↦
  ext_of_taylorCoeffCLM_eq fun n ↦ by
    simpa only [cauchyPairing_monomial_right] using
      congrArg (fun Λ : StrongDual ℂ (DiskHardySpace p) ↦ Λ (monomial p n)) h

/-- **M. Riesz Cauchy representation on $H^p(\mathbb{D})^*$** ($1 < p, q < \infty$,
`p.HolderConjugate q`): every continuous linear functional `Λ : StrongDual ℂ (DiskHardySpace p)` is
represented via `cauchyPairing p q hpq` by a unique `g : DiskHardySpace q`, with quantitative norm
control governed by the M. Riesz projection on $L^q(\mathbb{T})$. -/
theorem exists_cauchyPairing_eq {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : StrongDual ℂ (DiskHardySpace p),
      ∃ g : DiskHardySpace q, cauchyPairing p q hpq g = Λ ∧ ‖g‖ ≤ C * ‖Λ‖ := by
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  have hp_lt : 1 < p := hpq.lt
  have hq_lt : 1 < q := hpq.symm.lt
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp_lt)]
  have hq_enn : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq_lt)]
  obtain ⟨P, _, _, _, hP_fc⟩ :=
    AddCircle.carleson_hunt_exists_circleRieszProj_Lp (T := 1) hq_enn ENNReal.ofReal_ne_top
  refine ⟨‖P‖ + 1, by positivity, fun Λ ↦ ?_⟩
  let S := boundarySubmodule p
  let e := boundarySubmoduleEquiv p
  let ΛS : StrongDual ℂ S := Λ.comp (e.symm.toLinearIsometry.toContinuousLinearMap)
  have hΛS_norm : ‖ΛS‖ ≤ ‖Λ‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    have h1 : ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [one_mul]; exact (e.symm.norm_map y).le
    nlinarith [norm_nonneg Λ]
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq S ΛS
  let H : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure :=
    (MeasureTheory.Lp.dualEquiv ℂ unitCircleMeasure (ENNReal.ofReal q) (ENNReal.ofReal p)
      hp_enn ENNReal.ofReal_ne_top).symm Ψ
  have hH_norm : ‖H‖ ≤ ‖Λ‖ := by
    calc ‖H‖ = ‖Ψ‖ := LinearIsometryEquiv.norm_map _ Ψ
      _ = ‖ΛS‖ := hΨ_norm
      _ ≤ ‖Λ‖ := hΛS_norm
  let H_flip : Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := 1)) := circleFlipLp q H
  let G_haar : Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := 1)) := P H_flip
  let G : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure := G_haar
  have hG_neg : ∀ k : ℤ, k < 0 → fourierCoeff (G : AddCircle (1 : ℝ) → ℂ) k = 0 := fun k hk ↦ by
    change fourierCoeff (G_haar : AddCircle (1 : ℝ) → ℂ) k = 0
    rw [hP_fc H_flip k, ite_eq_right (not_le.mpr hk)]
  obtain ⟨g, hg_eq⟩ := (mem_range_boundaryLp_iff q G).mpr hG_neg
  refine ⟨g, ?_, ?_⟩
  · refine eq_of_eq_on_monomial' fun n ↦ ?_
    rw [cauchyPairing_monomial_right, ← fourierCoeff_boundaryLp_nat q n g, hg_eq]
    change fourierCoeff (G_haar : AddCircle (1 : ℝ) → ℂ) (n : ℤ) = Λ (monomial p n)
    rw [hP_fc H_flip (n : ℤ), ite_eq_left (Int.natCast_nonneg n)]
    change fourierCoeff (circleFlipLp q H : AddCircle (1 : ℝ) → ℂ) (n : ℤ) = Λ (monomial p n)
    rw [fourierCoeff_circleFlipLp, fourierCoeff, ← unitCircleMeasure_def]
    have hΨ_mon : Λ (monomial p n) = Ψ (boundaryLp p (monomial p n)) := by
      have hx : boundaryLp p (monomial p n) ∈ S := ⟨monomial p n, rfl⟩
      have he : e.symm ⟨boundaryLp p (monomial p n), hx⟩ = monomial p n :=
        e.symm_apply_apply (monomial p n)
      calc Λ (monomial p n)
          = ΛS ⟨boundaryLp p (monomial p n), hx⟩ := by simp [ΛS, he]
        _ = Ψ (boundaryLp p (monomial p n)) := (hΨ_ext ⟨boundaryLp p (monomial p n), hx⟩).symm
    rw [hΨ_mon, ← MeasureTheory.Lp.integral_dualEquiv_symm_mul
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal p) hp_enn ENNReal.ofReal_ne_top Ψ]
    refine integral_congr_ae ((boundaryLp_monomial_ae_eq p n).mono fun θ hθ ↦ ?_)
    dsimp only [H] at hθ ⊢
    rw [hθ, neg_neg, circleChar_pow n θ, smul_eq_mul, mul_comm]
  · have hG_norm : ‖G‖ ≤ ‖P‖ * ‖H_flip‖ := P.le_opNorm H_flip
    have hHf_norm : ‖H_flip‖ = ‖H‖ := LinearIsometryEquiv.norm_map (circleFlipLp q) H
    calc ‖g‖ = ‖boundaryLp q g‖ := ((boundaryLp q).norm_map g).symm
      _ = ‖G‖ := by rw [hg_eq]
      _ ≤ ‖P‖ * ‖H_flip‖ := hG_norm
      _ = ‖P‖ * ‖H‖ := by rw [hHf_norm]
      _ ≤ (‖P‖ + 1) * ‖Λ‖ := by nlinarith [norm_nonneg P, norm_nonneg Λ, hH_norm]

/-- `cauchyPairing p q hpq` is surjective onto `StrongDual ℂ (DiskHardySpace p)` for Hölder
conjugate exponents `p.HolderConjugate q`. -/
theorem cauchyPairing_surjective {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    Function.Surjective (cauchyPairing p q hpq) := fun Λ ↦ by
  obtain ⟨_, _, hsurj⟩ := exists_cauchyPairing_eq hpq
  obtain ⟨g, hg, _⟩ := hsurj Λ
  exact ⟨g, hg⟩

/-- **M. Riesz Cauchy Duality Isomorphism**: for $1 < p, q < \infty$ with `p.HolderConjugate q`,
`cauchyPairing p q hpq` is a `ℂ`-linear topological Banach-space isomorphism
`DiskHardySpace q ≃L[ℂ] StrongDual ℂ (DiskHardySpace p)`. -/
def cauchyDualEquiv (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) :
    DiskHardySpace q ≃L[ℂ] StrongDual ℂ (DiskHardySpace p) :=
  ContinuousLinearEquiv.ofBijective (cauchyPairing p q hpq)
    (LinearMap.ker_eq_bot.mpr (cauchyPairing_injective hpq))
    (LinearMap.range_eq_top.mpr (cauchyPairing_surjective hpq))

/-- Coercion of `cauchyDualEquiv` to a continuous linear map equals `cauchyPairing`. -/
theorem cauchyDualEquiv_def (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    (cauchyDualEquiv p q hpq : DiskHardySpace q →L[ℂ] StrongDual ℂ (DiskHardySpace p)) =
      cauchyPairing p q hpq := by
  ext g f; rfl

@[simp, grind =]
theorem cauchyDualEquiv_apply (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) :
    cauchyDualEquiv p q hpq g = cauchyPairing p q hpq g := by
  ext f; rfl

/-- Contractive upper bound `‖cauchyDualEquiv p q hpq g‖ ≤ ‖g‖`. -/
theorem norm_cauchyDualEquiv_le {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) :
    ‖cauchyDualEquiv p q hpq g‖ ≤ ‖g‖ := by
  rw [cauchyDualEquiv_apply]
  exact norm_cauchyPairing_apply_le hpq g

/-- Compatibility of `cauchyPairing` with Schwarz conjugation `conjInvolution`:
`cauchyPairing p q hpq (conjInvolution q g) (conjInvolution p f) =
star (cauchyPairing p q hpq g f)`. -/
theorem cauchyPairing_conjInvolution {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p) :
    cauchyPairing p q hpq (conjInvolution q g) (conjInvolution p f) =
      star (cauchyPairing p q hpq g f) := by
  let L₁ : DiskHardySpace p →L[ℂ] ℂ :=
    ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp
      ((cauchyPairing p q hpq (conjInvolution q g)).comp
        ((conjInvolution p).toContinuousLinearEquiv : DiskHardySpace p →L⋆[ℂ] DiskHardySpace p))
  have hL : L₁ = cauchyPairing p q hpq g := eq_of_eq_on_monomial' fun n ↦ by
    change star (cauchyPairing p q hpq (conjInvolution q g)
      (conjInvolution p (monomial p n))) = cauchyPairing p q hpq g (monomial p n)
    rw [conjInvolution_monomial, cauchyPairing_monomial_right, cauchyPairing_monomial_right,
      taylorCoeffCLM_conjInvolution, star_star]
  simpa [L₁] using congrArg (fun Λ : DiskHardySpace p →L[ℂ] ℂ ↦ star (Λ f)) hL

/-- Explicit preimage of `taylorCoeffCLM p n` under `cauchyDualEquiv p q hpq`:
`(cauchyDualEquiv p q hpq).symm (taylorCoeffCLM p n) = monomial q n`. -/
@[simp]
theorem cauchyDualEquiv_symm_taylorCoeffCLM {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) :
    (cauchyDualEquiv p q hpq).symm (taylorCoeffCLM p n) = monomial q n := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine eq_of_eq_on_monomial' fun k ↦ ?_
  rw [cauchyDualEquiv_apply, cauchyPairing_monomial_monomial, taylorCoeffCLM_monomial]
  by_cases hkn : k = n <;> simp [hkn, Ne.symm]

/-- Explicit preimage of point evaluation at `0` under `cauchyDualEquiv p q hpq`. -/
@[simp]
theorem cauchyDualEquiv_symm_evalCLM_zero {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    (cauchyDualEquiv p q hpq).symm (evalCLM p 0 (mem_ball_self zero_lt_one)) =
      monomial q 0 := by
  rw [show evalCLM p 0 (mem_ball_self zero_lt_one) = taylorCoeffCLM p 0 by
    ext f; simp [evalCLM_apply, taylorCoeffCLM_eq_iteratedDeriv],
    cauchyDualEquiv_symm_taylorCoeffCLM]

/-- **Holomorphic Cauchy reproducing-kernel preimage**: for every `w, z ∈ ball 0 1`, the preimage
of `evalCLM p w hw` under `cauchyDualEquiv p q hpq` evaluates at `z` to `(1 - w * z)⁻¹` (with no
complex conjugation on `w`, reflecting complex linearity of `cauchyDualEquiv`). -/
theorem cauchyDualEquiv_symm_evalCLM_apply_of_mem {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (cauchyDualEquiv p q hpq).symm (evalCLM p w hw) z = (1 - w * z)⁻¹ := by
  set g : DiskHardySpace q := (cauchyDualEquiv p q hpq).symm (evalCLM p w hw)
  have hg_eq : cauchyPairing p q hpq g = evalCLM p w hw := by
    rw [← cauchyDualEquiv_apply]
    exact (cauchyDualEquiv p q hpq).apply_symm_apply (evalCLM p w hw)
  have hcoeff : ∀ n : ℕ, taylorCoeffCLM q n g = w ^ n := fun n ↦ by
    have hn := congrArg (fun Λ : StrongDual ℂ (DiskHardySpace p) ↦ Λ (monomial p n)) hg_eq
    simpa [cauchyPairing_monomial_right, evalCLM_apply, monomial_apply_of_mem n hw] using hn
  exact ((hasSum_taylorCoeffCLM_mul_pow g hz).congr_fun fun n ↦ by
    rw [hcoeff n, mul_pow]).unique
    (hasSum_geometric_of_norm_lt_one (by
      rw [norm_mul]
      nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]))

end CauchyDualityIsomorphism

end Complex.DiskHardySpace

end
