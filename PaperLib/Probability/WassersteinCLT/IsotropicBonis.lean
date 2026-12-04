/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.WassersteinCLT.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
import PaperLib.Meta.Megatheorem

/-!
# Bonis's Multivariate Quadratic Wasserstein Central Limit Theorem for Isotropic Laws

Formalizes Thomas Bonis's optimal-rate multivariate central limit theorem in the quadratic
Wasserstein distance $W_2$ for centered isotropic probability measures on $\mathbb{R}^N$ with
finite fourth moment (T. Bonis, *Probab. Theory Relat. Fields* **178** (2020), 827–860,
Theorem 1), together with its inner-product isotropy, scalar fourth-moment, finite-dimensional
Hilbert-space, and univariate Rademacher corollaries, as well as unconditional base-case (under
standard Lean axioms)
and hypothesis-sharpness witnesses.

## Main declarations

- `ProbabilityTheory.bonis_isotropic_wasserstein_clt`: canonical `megatheorem` for Bonis's Theorem 1
  bounding $W_2^2(S_k(\mu), \mathcal{N}(0, I_N)) \le C (\sqrt{N}/k) \|M_4(\mu)\|_{\mathrm{HS}}$.
- `ProbabilityTheory.bonis_isotropic_wasserstein_clt_inner`,
  `ProbabilityTheory.bonis_isotropic_wasserstein_clt_inner_frobenius`: inner-product isotropy
  formulations (`@[megatheorem_corollary]`).
- `ProbabilityTheory.bonis_isotropic_wasserstein_clt_fourth_moment`: scalar fourth-moment
  formulation (`@[megatheorem_corollary]`).
- `ProbabilityTheory.bonis_isotropic_wasserstein_clt_hilbert`,
  `ProbabilityTheory.bonis_isotropic_wasserstein_clt_hilbert_fourth_moment`: isometric transfer to
  finite-dimensional real Hilbert spaces (`@[megatheorem_corollary]`).
- `ProbabilityTheory.bonis_wasserstein_clt_rademacher`: $O(1/k)$ quadratic Wasserstein CLT for
  symmetric Rademacher sums (`@[megatheorem_corollary]`).
- `ProbabilityTheory.wassersteinEDist_iidScaledSumLaw_stdGaussian_eq_zero`,
  `ProbabilityTheory.stdGaussian_bonis_premises`,
  `ProbabilityTheory.not_bonis_bound_const_zero`,
  `ProbabilityTheory.not_bonis_bound_zero_samples`,
  `ProbabilityTheory.not_bonis_bound_uncentered`: unconditional base-case (under standard Lean
  axioms), joint
  non-vacuity, and hypothesis-sharpness theorems.
-/

public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Canonical megatheorem: Bonis's isotropic multivariate $W_2$ CLT -/

/-- **Bonis's Isotropic Multivariate Quadratic Wasserstein Central Limit Theorem**
(T. Bonis, *Probab. Theory Relat. Fields* **178** (2020), no. 3–4, 827–860, Theorem 1):
there exists a universal constant $C > 0$ such that for all dimensions $N \ge 1$, sample sizes
$k \ge 1$, and centered isotropic Borel probability measures $\mu$ on $\mathbb{R}^N$ with finite
fourth moment $\int \|y\|_2^4 \,\mathrm{d}\mu(y) < \infty$, the normalized $k$-sample independent
sum law $S_k(\mu)$ satisfies
$$W_2\bigl(S_k(\mu), \mathcal{N}(0, I_N)\bigr)^2 \le
  C\,\frac{\sqrt{N}}{k}\,\|M_4(\mu)\|_{\mathrm{HS}},$$
where $M_4(\mu)_{ij} = \int y_i y_j \|y\|_2^2 \,\mathrm{d}\mu(y)$ is equipped with the Frobenius
(Hilbert--Schmidt) norm.
-/
megatheorem bonis_isotropic_wasserstein_clt :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖)

/-! ### Corollaries of Bonis's theorem -/

/-- Inner-product isotropy formulation of Bonis's $W_2$ central limit theorem retaining
`‖fourthMomentMatrix μ‖` (`\label{cor:wclt-bonis-inner}`). -/
@[megatheorem_corollary]
theorem bonis_isotropic_wasserstein_clt_inner_frobenius :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        (∀ u v : EuclideanSpace ℝ (Fin N), ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫) →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖) := by
  obtain ⟨C, hC, hbonis⟩ := bonis_isotropic_wasserstein_clt
  refine ⟨C, hC, fun N k μ hN hk hprob hmean hiso h4 ↦ ?_⟩
  have h2 : MemLp id 2 μ := memLp_id_two_of_integrable_norm_pow_four h4
  have hcov : TauCeti.covMatrix μ = 1 := covMatrix_eq_one_of_integral_zero_of_inner h2 hmean hiso
  exact hbonis N k μ hN hk hprob hmean hcov h4

/-- Inner-product isotropy formulation of Bonis's $W_2$ central limit theorem with explicit
entrywise Hilbert--Schmidt square root (`\label{cor:wclt-bonis-inner}`). -/
@[megatheorem_corollary]
theorem bonis_isotropic_wasserstein_clt_inner :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        (∀ u v : EuclideanSpace ℝ (Fin N), ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫) →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) *
            Real.sqrt (∑ i : Fin N, ∑ j : Fin N,
              (∫ y, y.ofLp i * y.ofLp j * ‖y‖ ^ 2 ∂μ) ^ 2)) := by
  obtain ⟨C, hC, hbonis⟩ := bonis_isotropic_wasserstein_clt_inner_frobenius
  refine ⟨C, hC, fun N k μ hN hk hprob hmean hiso h4 ↦ ?_⟩
  simpa only [frobenius_norm_fourthMomentMatrix_eq_sqrt_sum, fourthMomentMatrix_apply] using
    hbonis N k μ hN hk hprob hmean hiso h4

/-- Scalar fourth-moment formulation of Bonis's $W_2$ central limit theorem bounding
$W_2^2(S_k(\mu), \mathcal{N}(0, I_N)) \le C (\sqrt{N}/k) \int \|y\|_2^4 \,\mathrm{d}\mu(y)$
(`\label{cor:wclt-bonis-fourth-moment}`). -/
@[megatheorem_corollary]
theorem bonis_isotropic_wasserstein_clt_fourth_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ∫ y, ‖y‖ ^ 4 ∂μ) := by
  obtain ⟨C, hC, hbonis⟩ := bonis_isotropic_wasserstein_clt
  refine ⟨C, hC, fun N k μ hN hk hprob hmean hcov h4 ↦ ?_⟩
  refine (hbonis N k μ hN hk hprob hmean hcov h4).trans (ENNReal.ofReal_le_ofReal ?_)
  have hfac : 0 ≤ C * (Real.sqrt (N : ℝ) / (k : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left (frobenius_norm_fourthMomentMatrix_le_integral_norm_pow_four h4)
    hfac

universe u

/-- Isometric transfer of Bonis's $W_2$ central limit theorem along any linear isometric
equivalence $e \colon H \to \mathbb{R}^N$ of a finite-dimensional real Hilbert space $H$,
retaining $\|M_4(e_\# \mu)\|_{\mathrm{HS}}$ (`\label{cor:wclt-bonis-hilbert}`). -/
@[megatheorem_corollary]
theorem bonis_isotropic_wasserstein_clt_hilbert :
    ∃ C : ℝ, 0 < C ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        [MeasurableSpace H] [BorelSpace H] (N k : ℕ) (μ : Measure H)
        (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        (∀ u v : H, ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫) →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k) (stdGaussian H) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix (μ.map e)‖) := by
  obtain ⟨C, hC, hbonis⟩ := bonis_isotropic_wasserstein_clt_inner_frobenius
  refine ⟨C, hC, fun {H} _ _ _ _ _ N k μ e hN hk hprob hmean hiso h4 ↦ ?_⟩
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := μ.map e
  have he_meas : Measurable (e : H → EuclideanSpace ℝ (Fin N)) := e.continuous.measurable
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_mean : ∫ x, x ∂ν = 0 := by
    let L : H →L[ℝ] EuclideanSpace ℝ (Fin N) := e.toContinuousLinearEquiv.toContinuousLinearMap
    have hmap : ∫ x, x ∂(μ.map L) = L (∫ y, y ∂μ) :=
      L.integral_id_map (integrable_id_of_integrable_norm_pow_four h4)
    change ∫ x, x ∂(μ.map L) = 0
    rw [hmap, hmean, map_zero]
  have hν_iso : ∀ u v : EuclideanSpace ℝ (Fin N), ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂ν = ⟪u, v⟫ := by
    intro u v
    have hf_meas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪u, x⟫ * ⟪v, x⟫) ν := by
      fun_prop
    rw [integral_map he_meas.aemeasurable hf_meas]
    have hadj : ∀ y : H, ⟪u, e y⟫ * ⟪v, e y⟫ = ⟪e.symm u, y⟫ * ⟪e.symm v, y⟫ := fun y ↦ by
      rw [← e.inner_map_map (e.symm u) y, e.apply_symm_apply,
        ← e.inner_map_map (e.symm v) y, e.apply_symm_apply]
    simp_rw [hadj]
    rw [hiso (e.symm u) (e.symm v), e.symm.inner_map_map]
  have hν_4 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 4) ν := by
    have hf_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 4) ν := by
      fun_prop
    rw [integrable_map_measure hf_meas he_meas.aemeasurable]
    simpa [Function.comp_def, e.norm_map] using h4
  rw [← wassersteinEDist_two_sq_map_linearIsometryEquiv e,
    iidScaledSumLaw_map_linearIsometryEquiv μ k e, stdGaussian_map e]
  exact hbonis N k ν hN hk hν_prob hν_mean hν_iso hν_4

/-- Coordinate-free scalar fourth-moment version of `bonis_isotropic_wasserstein_clt_hilbert`
(`\label{cor:wclt-bonis-hilbert}`). -/
@[megatheorem_corollary]
theorem bonis_isotropic_wasserstein_clt_hilbert_fourth_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        [MeasurableSpace H] [BorelSpace H] (k : ℕ) (μ : Measure H),
        1 ≤ Module.finrank ℝ H → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        (∀ u v : H, ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫) →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k) (stdGaussian H) ^ (2 : ℝ) ≤
          ENNReal.ofReal
            (C * (Real.sqrt (Module.finrank ℝ H : ℝ) / (k : ℝ)) * ∫ y, ‖y‖ ^ 4 ∂μ) := by
  obtain ⟨C, hC, hhilb⟩ := bonis_isotropic_wasserstein_clt_hilbert.{u}
  refine ⟨C, hC, fun {H} _ _ _ _ _ k μ hN hk hprob hmean hiso h4 ↦ ?_⟩
  let N := Module.finrank ℝ H
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := (stdOrthonormalBasis ℝ H).repr
  refine (hhilb N k μ e hN hk hprob hmean hiso h4).trans (ENNReal.ofReal_le_ofReal ?_)
  have he_meas : Measurable (e : H → EuclideanSpace ℝ (Fin N)) := e.continuous.measurable
  have hf_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 4) (μ.map e) := by
    fun_prop
  have hν_4 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 4) (μ.map e) := by
    rw [integrable_map_measure hf_meas he_meas.aemeasurable]
    simpa [Function.comp_def, e.norm_map] using h4
  have hint_eq : ∫ x, ‖x‖ ^ 4 ∂(μ.map e) = ∫ y, ‖y‖ ^ 4 ∂μ := by
    rw [integral_map he_meas.aemeasurable hf_meas]
    simp [e.norm_map]
  have hfac : 0 ≤ C * (Real.sqrt (N : ℝ) / (k : ℝ)) := by positivity
  calc
    C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix (μ.map e)‖
      ≤ C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ∫ x, ‖x‖ ^ 4 ∂(μ.map e) :=
          mul_le_mul_of_nonneg_left
            (frobenius_norm_fourthMomentMatrix_le_integral_norm_pow_four hν_4) hfac
    _ = C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ∫ y, ‖y‖ ^ 4 ∂μ := by rw [hint_eq]

private lemma rademacher_map_bonis_props :
    let μ := rademacherLaw.map euclideanSpaceFinOneEquiv
    IsProbabilityMeasure μ ∧
      (∫ y, y ∂μ = 0) ∧
      TauCeti.covMatrix μ = 1 ∧
      Integrable (fun y ↦ ‖y‖ ^ 4) μ ∧
      (∫ y, ‖y‖ ^ 4 ∂μ = 1) := by
  dsimp only
  set e := euclideanSpaceFinOneEquiv
  set μ := rademacherLaw.map e
  have he_meas : Measurable (e : ℝ → EuclideanSpace ℝ (Fin 1)) := e.continuous.measurable
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmean : ∫ y, y ∂μ = 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := e.toContinuousLinearEquiv.toContinuousLinearMap
    have hmap : ∫ y, y ∂(rademacherLaw.map L) = L (∫ r, r ∂rademacherLaw) :=
      L.integral_id_map (integrable_rademacherLaw id)
    change ∫ y, y ∂(rademacherLaw.map L) = 0
    rw [hmap, integral_id_rademacherLaw, map_zero]
  have h4 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 4) μ := by
    have hf_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 4) μ := by
      fun_prop
    rw [integrable_map_measure hf_meas he_meas.aemeasurable]
    exact integrable_rademacherLaw _
  have h4_val : ∫ y, ‖y‖ ^ 4 ∂μ = 1 := by
    have hf_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 4) μ := by
      fun_prop
    rw [integral_map he_meas.aemeasurable hf_meas]
    simp_rw [e.norm_map]
    rw [integral_rademacherLaw]
    norm_num
  have hiso : ∀ u v : EuclideanSpace ℝ (Fin 1), ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫ := by
    intro u v
    have hf_meas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, y⟫ * ⟪v, y⟫) μ := by
      fun_prop
    rw [integral_map he_meas.aemeasurable hf_meas, integral_rademacherLaw]
    have h1 : ⟪u, e 1⟫ = u.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [e]
    have hm1 : ⟪u, e (-1)⟫ = -u.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [e]
    have hv1 : ⟪v, e 1⟫ = v.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [e]
    have hvm1 : ⟪v, e (-1)⟫ = -v.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [e]
    rw [h1, hm1, hv1, hvm1, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hcov : TauCeti.covMatrix μ = 1 :=
    covMatrix_eq_one_of_integral_zero_of_inner (memLp_id_two_of_integrable_norm_pow_four h4)
      hmean hiso
  exact ⟨hprob, hmean, hcov, h4, h4_val⟩

/-- **Univariate Rademacher Quadratic Wasserstein CLT** (`\label{cor:wclt-bonis-rademacher}`):
there exists a universal constant $C > 0$ such that for all $k \ge 1$, the normalized $k$-sample
Rademacher sum law satisfies $W_2(S_k(\rho), \mathcal{N}(0, 1))^2 \le C / k$. -/
@[megatheorem_corollary]
theorem bonis_wasserstein_clt_rademacher :
    ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, 1 ≤ k →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw rademacherLaw k)
            (gaussianReal 0 1) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C / (k : ℝ)) := by
  obtain ⟨C, hC, hbonis⟩ := bonis_isotropic_wasserstein_clt_fourth_moment
  obtain ⟨hprob, hmean, hcov, h4, h4_val⟩ := rademacher_map_bonis_props
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  rw [← wassersteinEDist_two_sq_map_linearIsometryEquiv euclideanSpaceFinOneEquiv,
    iidScaledSumLaw_map_linearIsometryEquiv rademacherLaw k euclideanSpaceFinOneEquiv,
    map_euclideanSpaceFinOneEquiv_gaussianReal]
  have hb := hbonis 1 k (rademacherLaw.map euclideanSpaceFinOneEquiv) le_rfl hk hprob hmean hcov h4
  simpa only [Nat.cast_one, Real.sqrt_one, h4_val, mul_one, mul_one_div] using hb

/-! ### Unconditional base-case (under standard Lean axioms), non-vacuity, and hypothesis-sharpness
  theorems -/

/-- Joint satisfaction of all distributional premises of `bonis_isotropic_wasserstein_clt` on the
standard Gaussian measure $\mathcal{N}(0, I_N)$ (`\label{prop:wclt-bonis-gaussian-base}`). -/
theorem stdGaussian_bonis_premises (N : ℕ) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin N))
    IsProbabilityMeasure μ ∧
      (∫ y, y ∂μ = 0) ∧
      TauCeti.covMatrix μ = 1 ∧
      Integrable (fun y ↦ ‖y‖ ^ 4) μ :=
  ⟨inferInstance, integral_id_stdGaussian, covMatrix_stdGaussian,
    integrable_norm_pow_four_of_isGaussian _⟩

/-- **Gaussian Base Case** (`\label{prop:wclt-bonis-gaussian-base}`): for all $N \in \mathbb{N}$
and $k \ge 1$, the normalized $k$-sample sum of $\mathcal{N}(0, I_N)$ has zero squared
$2$-Wasserstein distance to $\mathcal{N}(0, I_N)$. -/
theorem wassersteinEDist_iidScaledSumLaw_stdGaussian_eq_zero (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.wassersteinEDist 2 (iidScaledSumLaw (stdGaussian (EuclideanSpace ℝ (Fin N))) k)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) = 0 := by
  rw [iidScaledSumLaw_stdGaussian hk, TauCeti.wassersteinEDist_self,
    ENNReal.zero_rpow_of_pos two_pos]

/-- **Sharpness of $C > 0$** (`\label{prop:wclt-bonis-sharp-const}`): the inequality in
`bonis_isotropic_wasserstein_clt` fails at $C = 0$, witnessed by the pushed-forward Rademacher law
on $\mathbb{R}^1$ at $N = 1, k = 1$. -/
theorem not_bonis_bound_const_zero :
    ¬ ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal ((0 : ℝ) * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖) := by
  intro hall
  obtain ⟨hprob, hmean, hcov, h4, -⟩ := rademacher_map_bonis_props
  set e := euclideanSpaceFinOneEquiv
  set μ := rademacherLaw.map e
  have hle := hall 1 1 μ le_rfl le_rfl hprob hmean hcov h4
  rw [zero_mul, zero_mul, ENNReal.ofReal_zero, iidScaledSumLaw_one] at hle
  have hsq0 : TauCeti.wassersteinEDist 2 μ (stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (2 : ℝ) =
      0 := nonpos_iff_eq_zero.mp hle
  have hW0 : TauCeti.wassersteinEDist 2 μ (stdGaussian (EuclideanSpace ℝ (Fin 1))) = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.mp hsq0 with ⟨h0, -⟩ | ⟨-, hneg⟩
    · exact h0
    · linarith
  have heq : μ = stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
    (TauCeti.wassersteinEDist_eq_zero_iff (p := 2) two_ne_zero ENNReal.ofNat_ne_top μ _).mp hW0
  have hrad : rademacherLaw = gaussianReal 0 1 := by
    calc
      rademacherLaw = (μ.map e.symm) := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp [Function.comp_def]
      _ = (stdGaussian (EuclideanSpace ℝ (Fin 1))).map e.symm := by rw [heq]
      _ = ((gaussianReal 0 1).map e).map e.symm := by
        rw [← map_euclideanSpaceFinOneEquiv_gaussianReal]
      _ = gaussianReal 0 1 := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp [Function.comp_def]
  exact rademacherLaw_ne_gaussianReal hrad

/-- **Sharpness of $k \ge 1$** (`\label{prop:wclt-bonis-sharp-samples}`): for every $C \in
\mathbb{R}$, omitting the hypothesis $1 \le k$ falsifies the bound in
`bonis_isotropic_wasserstein_clt` at $N = 1, k = 0, \mu = \mathcal{N}(0, I_1)$. -/
theorem not_bonis_bound_zero_samples (C : ℝ) :
    ¬ ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖) := by
  intro hall
  obtain ⟨hprob, hmean, hcov, h4⟩ := stdGaussian_bonis_premises 1
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  have hle := hall 1 0 γ le_rfl hprob hmean hcov h4
  rw [Nat.cast_zero, div_zero, mul_zero, zero_mul, ENNReal.ofReal_zero, iidScaledSumLaw_zero] at hle
  have hsq0 : TauCeti.wassersteinEDist 2 (Measure.dirac 0) γ ^ (2 : ℝ) = 0 :=
    nonpos_iff_eq_zero.mp hle
  have hW0 : TauCeti.wassersteinEDist 2 (Measure.dirac 0) γ = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.mp hsq0 with ⟨h0, -⟩ | ⟨-, hneg⟩
    · exact h0
    · linarith
  have heq : (Measure.dirac 0 : Measure (EuclideanSpace ℝ (Fin 1))) = γ :=
    (TauCeti.wassersteinEDist_eq_zero_iff (p := 2) two_ne_zero ENNReal.ofNat_ne_top _ _).mp hW0
  let e := euclideanSpaceFinOneEquiv
  have hdirac : (Measure.dirac (0 : ℝ)) = gaussianReal 0 1 := by
    calc
      Measure.dirac (0 : ℝ) = (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map e.symm := by
        simp
      _ = γ.map e.symm := by rw [heq]
      _ = ((gaussianReal 0 1).map e).map e.symm := by
        dsimp only [γ, e]
        rw [← map_euclideanSpaceFinOneEquiv_gaussianReal]
      _ = gaussianReal 0 1 := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp [Function.comp_def]
  have h1 : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = 1 := by simp
  have h2 : gaussianReal 0 1 {(0 : ℝ)} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton (0 : ℝ)
  rw [hdirac, h2] at h1
  exact zero_ne_one h1

/-- **Sharpness of $\int y \,\mathrm{d}\mu(y) = 0$** (`\label{prop:wclt-bonis-sharp-centering}`):
for every $C \in \mathbb{R}$, omitting the centering hypothesis falsifies the bound in
`bonis_isotropic_wasserstein_clt` on $\mu = \mathcal{N}(e_0, I_1)$ for large $k$. -/
theorem not_bonis_bound_uncentered (C : ℝ) :
    ¬ ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖) := by
  intro hall
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian u₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hcov : TauCeti.covMatrix μ = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian u₀ Matrix.PosSemidef.one
  have h4 : Integrable (fun y ↦ ‖y‖ ^ 4) μ := integrable_norm_pow_four_of_isGaussian μ
  let B : ℝ := max C 0 * ‖fourthMomentMatrix μ‖
  have hB_nonneg : 0 ≤ B := mul_nonneg (le_max_right C 0) (norm_nonneg _)
  let k : ℕ := Nat.ceil B + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle := hall 1 k μ le_rfl hk hprob hcov h4
  have hsum : iidScaledSumLaw μ k =
      multivariateGaussian (Real.sqrt (k : ℝ) • u₀) (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    iidScaledSumLaw_multivariateGaussian u₀ Matrix.PosSemidef.one hk
  have hW : TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (2 : ℝ) = ENNReal.ofReal (k : ℝ) := by
    rw [hsum, ← multivariateGaussian_zero_one,
      TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two Matrix.PosDef.one
        Matrix.PosSemidef.one]
    have h0_nn : 0 ≤ TauCeti.gaussianWassersteinSq (0 : EuclideanSpace ℝ (Fin 1)) 0 1 1 :=
      TauCeti.gaussianWassersteinSq_nonneg Matrix.PosDef.one Matrix.PosSemidef.one 0 0
    have h0_ofReal :
        ENNReal.ofReal (TauCeti.gaussianWassersteinSq (0 : EuclideanSpace ℝ (Fin 1)) 0 1 1) =
          0 := by
      rw [← TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two Matrix.PosDef.one
        Matrix.PosSemidef.one 0 0, TauCeti.wassersteinEDist_self,
        ENNReal.zero_rpow_of_pos two_pos]
    have h0_eq : TauCeti.gaussianWassersteinSq (0 : EuclideanSpace ℝ (Fin 1)) 0 1 1 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp h0_ofReal) h0_nn
    have hu0 : ‖u₀‖ = 1 := by
      simp [u₀, PiLp.norm_single]
    have hnorm : ‖Real.sqrt (k : ℝ) • u₀ - 0‖ ^ 2 = (k : ℝ) := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu0, mul_one,
        Real.sq_sqrt hk_pos.le]
    rw [TauCeti.gaussianWassersteinSq_def] at h0_eq ⊢
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at h0_eq
    congr 1
    linarith [hnorm, h0_eq]
  rw [hW, Nat.cast_one, Real.sqrt_one] at hle
  have hrhs_le_B : C * (1 / (k : ℝ)) * ‖fourthMomentMatrix μ‖ ≤ B := by
    have hdiv_le : 1 / (k : ℝ) ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      exact div_le_one_of_le₀ hk1 hk_pos.le
    calc
      C * (1 / (k : ℝ)) * ‖fourthMomentMatrix μ‖
        ≤ max C 0 * (1 / (k : ℝ)) * ‖fourthMomentMatrix μ‖ := by
            have h1 : C ≤ max C 0 := le_max_left C 0
            have h2 : 0 ≤ 1 / (k : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) (norm_nonneg _)
      _ ≤ max C 0 * 1 * ‖fourthMomentMatrix μ‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_le (le_max_right C 0)) (norm_nonneg _)
      _ = B := by simp [B]
  have hle' : ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal B :=
    hle.trans (ENNReal.ofReal_le_ofReal hrhs_le_B)
  have hk_le_B : (k : ℝ) ≤ B := (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp hle'
  have hB_lt_k : B < (k : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hcast : (k : ℝ) = (Nat.ceil B : ℝ) + 1 := by simp [k]
    linarith
  linarith

end ProbabilityTheory
