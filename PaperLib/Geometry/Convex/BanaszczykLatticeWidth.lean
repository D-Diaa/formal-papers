module

public import PaperLib.Geometry.IsotropicConvex.LogConcavePillars

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Geometry.Convex.BanaszczykLatticeWidth.GaussianPoisson
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Banaszczyk–Litvak–Pajor–Szarek Lattice-Width Bound via $MM^*$

This module gives an unconditional proof, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), of the Banaszczyk–Litvak–Pajor–Szarek (BLPS)
lattice-width upper bound: for every dimension $n \ge 1$, every convex body
$K \subseteq \mathbb{R}^n$ disjoint from $\mathbb{Z}^n$, and every invertible affine image
$K' = e(K)$ containing $0$ in its interior,
$$\mathrm{width}_{\mathbb{Z}^n}(K) \le \frac{160}{\pi}\, n\, \ell(K'),$$
where $\ell(K') = M(K') M^*(K')$ is the $MM^*$ product.

The proof combines multidimensional Gaussian Poisson summation and the symmetric Gaussian shift
inequality from `PaperLib.Geometry.Convex.BanaszczykLatticeWidth.GaussianPoisson` with Gaussian
convolution transference and Markov's inequality for the gauge and support function of $K'$.

## Main declarations

- `PaperLib.ConvexBody.latticeWidth_le_const_mul_mmStarProduct`: explicit-constant BLPS
  lattice-width upper bound $\mathrm{width}_{\mathbb{Z}^n}(K) \le (160/\pi)\,n\,\ell(K')$.

## References

- W. Banaszczyk (1993), "New bounds in some transference theorems in the geometry of numbers",
  *Math. Ann.* **296**, no. 1, 625–635 (DOI: `10.1007/BF01445125`).
- W. Banaszczyk, A. E. Litvak, A. Pajor, and S. J. Szarek (1999), "The flatness theorem for
  nonsymmetric convex bodies via the local theory of Banach spaces", *Math. Oper. Res.* **24**,
  no. 3, 728–750 (DOI: `10.1287/moor.24.3.728`).
- S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou (2014), *Geometry of Isotropic
  Convex Bodies*, Mathematical Surveys and Monographs **196**, AMS
  (DOI: `10.1090/surv/196`, ISBN `978-1-4704-1456-6`).
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.ConvexBody

/-! ### 1. Gaussian Convolution and Dual Theta Lower Bound -/

private abbrev intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

private lemma intVec_zero (n : ℕ) : intVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

private def stdGaussDens (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

private lemma stdGaussDens_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stdGaussDens n x := by
  dsimp only [stdGaussDens]
  positivity

private lemma continuous_stdGaussDens (n : ℕ) : Continuous (stdGaussDens n) := by
  unfold stdGaussDens
  fun_prop

private lemma measurable_stdGaussDens (n : ℕ) : Measurable (stdGaussDens n) :=
  (continuous_stdGaussDens n).measurable

private lemma lintegral_stdGaussDens_eq_one (n : ℕ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (stdGaussDens n x) ∂volume = 1 := by
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin n))) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, finrank_euclideanSpace_fin] at h1
  exact h1

private lemma lintegral_stdGaussDens_conv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (stdGaussDens n (x - y)) * ENNReal.ofReal (stdGaussDens n y) ∂volume =
    ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)) := by
  let S : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.smulOfNeZero ℝ _ (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos).ne'
  have hdet_S : LinearMap.det S.toLinearMap = (Real.sqrt 2) ^ n := by
    change LinearMap.det ((Real.sqrt 2) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_ne : LinearMap.det S.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' S).ne_zero
  have hfactor (y : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal (stdGaussDens n (x - y)) * ENNReal.ofReal (stdGaussDens n y) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)) *
          ENNReal.ofReal (stdGaussDens n (S (y - (1 / 2 : ℝ) • x))) := by
    rw [← ENNReal.ofReal_mul (stdGaussDens_nonneg n _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [stdGaussDens, S]
    simp only [LinearEquiv.smulOfNeZero_apply]
    have hnorm_id : ‖x - y‖ ^ 2 + ‖y‖ ^ 2 = ‖x‖ ^ 2 / 2 + 2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 2), real_inner_comm y x]
      ring
    have hSnorm : ‖Real.sqrt 2 • (y - (1 / 2 : ℝ) • x)‖ ^ 2 =
        2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt two_pos.le]
    rw [hSnorm]
    calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / 2) *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
        = (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-(‖x - y‖ ^ 2 + ‖y‖ ^ 2) / 2) := by
          rw [show -(‖x - y‖ ^ 2 + ‖y‖ ^ 2) / 2 = -‖x - y‖ ^ 2 / 2 + -‖y‖ ^ 2 / 2 by ring,
            Real.exp_add]
          ring
      _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
              Real.exp (-(2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2) / 2)) := by
          rw [hnorm_id, show -(‖x‖ ^ 2 / 2 + 2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2) / 2 =
            -‖x‖ ^ 2 / 4 + -(2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2) / 2 by ring, Real.exp_add]
          ring
  simp_rw [hfactor]
  have hmeas_S : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (stdGaussDens n (S (y - (1 / 2 : ℝ) • x)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_stdGaussDens n).comp
      (S.toContinuousLinearEquiv.continuous.measurable.comp (measurable_id.sub measurable_const)))
  rw [lintegral_const_mul _ hmeas_S]
  have hshift : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (stdGaussDens n (S (y - (1 / 2 : ℝ) • x))) ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (stdGaussDens n (S y)) ∂volume := by
    simpa [sub_eq_add_neg] using
      lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun y ↦ ENNReal.ofReal (stdGaussDens n (S y))) (-((1 / 2 : ℝ) • x))
  rw [hshift]
  have hmap : Measure.map S (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |(LinearMap.det S.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure _)) hdet_ne
  have hscale : ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (stdGaussDens n (S y)) ∂volume =
      ENNReal.ofReal ((Real.sqrt 2) ^ n)⁻¹ := by
    have hme := (S.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableEmbedding
    have h1 := hme.lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun y ↦ ENNReal.ofReal (stdGaussDens n y))
    change ∫⁻ y, ENNReal.ofReal (stdGaussDens n y) ∂Measure.map S volume =
      ∫⁻ y, ENNReal.ofReal (stdGaussDens n (S y)) ∂volume at h1
    rw [← h1, hmap, lintegral_smul_measure, lintegral_stdGaussDens_eq_one, smul_eq_mul, mul_one,
      hdet_S, abs_of_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr two_pos) n))]
  rw [hscale, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((Real.sqrt 2) ^ n)⁻¹ =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
    have h2 : ((Real.sqrt 2) ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
      congr 1; ring
    rw [h2, ← Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) two_pos.le]
    congr 1; ring
  calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) * ((Real.sqrt 2) ^ n)⁻¹
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((Real.sqrt 2) ^ n)⁻¹) * Real.exp (-‖x‖ ^ 2 / 4) := by
        ring
    _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) := by rw [hpow]

private lemma dual_theta_sum_ge_third {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n))
    {U H : Set (EuclideanSpace ℝ (Fin n))}
    (hT_disj : ∀ z : Fin n → ℤ, T (intVec z) + b ∉ U)
    (hHH_sub : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ U)
    (hHc_meas : MeasurableSet Hᶜ)
    (hmarkov_H : stdGaussian (EuclideanSpace ℝ (Fin n)) Hᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ)) :
    (1 / 3 : ℝ) ≤ ∑' m : {m : Fin n → ℤ // m ≠ 0},
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2) := by
  set γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  set S : ℝ := ∑' m : {m : Fin n → ℤ // m ≠ 0},
    Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2)
  have hsum_dual : Summable (fun m : Fin n → ℤ ↦
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
    simpa [neg_mul] using
      summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv T.symm) 0
        (by positivity : 0 < 2 * Real.pi ^ 2)
  have hS_full : (∑' m : Fin n → ℤ,
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) = 1 + S := by
    rw [hsum_dual.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)]
    have h0 : Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec (0 : Fin n → ℤ))‖ ^ 2)
        = 1 := by simp [intVec_zero]
    rw [h0]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := {m : Fin n → ℤ | m ≠ 0})
      (fun m hm ↦ by intro h0; simp [h0] at hm)]
    exact tsum_congr fun m ↦ by have h : m.1 ≠ 0 := m.2; simp [h]
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hmeas_prod (z : Fin n → ℤ) : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y))) *
        ENNReal.ofReal (stdGaussDens n y)) := by
    have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_stdGaussDens n).comp
        (measurable_const.add (measurable_const.sub measurable_id)))
    have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (stdGaussDens n y)) :=
      ENNReal.measurable_ofReal.comp (measurable_stdGaussDens n)
    exact h1.mul h2
  have hpt (z : Fin n → ℤ) :
      ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖T (intVec z) + b‖ ^ 2 / 4)) ≤
        (2 : ℝ≥0∞) * ∫⁻ y in Hᶜ,
          ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y))) *
            ENNReal.ofReal (stdGaussDens n y) ∂volume := by
    rw [← lintegral_stdGaussDens_conv n (T (intVec z) + b)]
    have hpw (y : EuclideanSpace ℝ (Fin n)) :
        ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
            ENNReal.ofReal (stdGaussDens n y) ≤
          Hᶜ.indicator (fun y ↦ ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
            ENNReal.ofReal (stdGaussDens n y)) y +
          Hᶜ.indicator (fun w ↦ ENNReal.ofReal (stdGaussDens n w) *
            ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - w)))
            (T (intVec z) + b - y) := by
      by_cases hy : y ∈ Hᶜ
      · simp only [indicator_of_mem hy]; exact le_self_add
      · have hyH : y ∈ H := by simpa using hy
        have hxy : T (intVec z) + b - y ∈ Hᶜ := by
          intro hmem
          have hsum := hHH_sub _ hmem _ hyH
          rw [sub_add_cancel] at hsum
          exact hT_disj z hsum
        simp only [indicator_of_notMem hy, indicator_of_mem hxy, zero_add, sub_sub_cancel]
        exact le_rfl
    have hmeas_ind : Measurable (Hᶜ.indicator (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
          ENNReal.ofReal (stdGaussDens n y))) := by
      have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y))) :=
        ENNReal.measurable_ofReal.comp ((measurable_stdGaussDens n).comp
          (measurable_const.sub measurable_id))
      have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (stdGaussDens n y)) :=
        ENNReal.measurable_ofReal.comp (measurable_stdGaussDens n)
      exact (h1.mul h2).indicator hHc_meas
    calc ∫⁻ y, ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
            ENNReal.ofReal (stdGaussDens n y) ∂volume
        ≤ ∫⁻ y, (Hᶜ.indicator (fun y ↦ ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
              ENNReal.ofReal (stdGaussDens n y)) y +
            Hᶜ.indicator (fun w ↦ ENNReal.ofReal (stdGaussDens n w) *
              ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - w)))
              (T (intVec z) + b - y)) ∂volume := lintegral_mono hpw
      _ = (∫⁻ y, Hᶜ.indicator (fun y ↦ ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - y)) *
              ENNReal.ofReal (stdGaussDens n y)) y ∂volume) +
          (∫⁻ y, Hᶜ.indicator (fun w ↦ ENNReal.ofReal (stdGaussDens n w) *
              ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - w)))
              (T (intVec z) + b - y) ∂volume) := lintegral_add_left hmeas_ind _
      _ = (2 : ℝ≥0∞) * ∫⁻ y in Hᶜ,
            ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y))) *
              ENNReal.ofReal (stdGaussDens n y) ∂volume := by
          have hswap := lintegral_sub_left_eq_self
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun w ↦ Hᶜ.indicator (fun w ↦ ENNReal.ofReal (stdGaussDens n w) *
              ENNReal.ofReal (stdGaussDens n (T (intVec z) + b - w))) w) (T (intVec z) + b)
          rw [hswap, lintegral_indicator hHc_meas, lintegral_indicator hHc_meas, two_mul]
          congr 1
          · refine setLIntegral_congr_fun hHc_meas fun y _ ↦ by rw [add_sub_assoc]
          · refine setLIntegral_congr_fun hHc_meas fun y _ ↦ by rw [mul_comm, add_sub_assoc]
  have htsum_le :
      (∑' z : Fin n → ℤ, ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖T (intVec z) + b‖ ^ 2 / 4))) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) * γ Hᶜ := by
    calc (∑' z : Fin n → ℤ, ENNReal.ofReal ((4 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖T (intVec z) + b‖ ^ 2 / 4)))
        ≤ ∑' z : Fin n → ℤ, (2 : ℝ≥0∞) * ∫⁻ y in Hᶜ,
            ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y))) *
              ENNReal.ofReal (stdGaussDens n y) ∂volume := tsum_le_tsum hpt
      _ = (2 : ℝ≥0∞) * ∫⁻ y in Hᶜ,
            (∑' z : Fin n → ℤ, ENNReal.ofReal (stdGaussDens n (T (intVec z) + (b - y)))) *
              ENNReal.ofReal (stdGaussDens n y) ∂volume := by
          rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun z ↦ (hmeas_prod z).aemeasurable)]
          congr 1
          refine setLIntegral_congr_fun hHc_meas fun y _ ↦ ?_
          rw [ENNReal.tsum_mul_right]
      _ ≤ (2 : ℝ≥0∞) * ∫⁻ y in Hᶜ,
            ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) *
              ENNReal.ofReal (stdGaussDens n y) ∂volume := by
          gcongr with y
          have hsum_y : Summable (fun z : Fin n → ℤ ↦ stdGaussDens n (T (intVec z) + (b - y))) := by
            dsimp only [stdGaussDens]
            simpa [neg_div, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
              (summable_exp_neg_mul_linearEquiv_sq T (b - y)
                (by norm_num : (0 : ℝ) < 1 / 2)).mul_left ((2 * Real.pi) ^ (-(n : ℝ) / 2))
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ stdGaussDens_nonneg n _) hsum_y]
          exact ENNReal.ofReal_le_ofReal (hS_full ▸ tsum_gaussian_le_dual T (b - y))
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) * γ Hᶜ := by
          have hmeas_g : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
              ENNReal.ofReal (stdGaussDens n y)) :=
            ENNReal.measurable_ofReal.comp (measurable_stdGaussDens n)
          rw [lintegral_const_mul _ hmeas_g, mul_assoc]
          congr 2
          dsimp only [γ]
          rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm, withDensity_apply _ hHc_meas,
            finrank_euclideanSpace_fin]
          rfl
  have hsum_lhs2 : Summable (fun z : Fin n → ℤ ↦
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖T (intVec z) + b‖ ^ 2 / 4)) := by
    simpa [neg_div, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (summable_exp_neg_mul_linearEquiv_sq T b (by norm_num : (0 : ℝ) < 1 / 4)).mul_left
        ((4 * Real.pi) ^ (-(n : ℝ) / 2))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_lhs2] at htsum_le
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' T).ne_zero
  have hchain : ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 - S)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S))) := by
    calc ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 - S))
        ≤ ENNReal.ofReal (∑' z : Fin n → ℤ,
            (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖T (intVec z) + b‖ ^ 2 / 4)) :=
          ENNReal.ofReal_le_ofReal (tsum_gaussian_sqrt_two_ge_dual T b)
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) * γ Hᶜ :=
          htsum_le
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) *
            ENNReal.ofReal (1 / 4 : ℝ) := by gcongr
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S)) *
            ENNReal.ofReal (1 / 4 : ℝ) := by congr 2; norm_num
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (|LinearMap.det T.toLinearMap|⁻¹ * (1 + S))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hineq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hcancel : 1 - S ≤ (1 / 2 : ℝ) * (1 + S) := by
    have hpos : 0 < |LinearMap.det T.toLinearMap|⁻¹ := inv_pos.mpr hdet_pos
    nlinarith
  linarith

private lemma exists_dual_vec_mem_symm_body {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_meas : MeasurableSet V)
    (hV_sym : ∀ y ∈ V, -y ∈ V)
    (hV_conv : Convex ℝ V)
    (hV_meas_ge : ENNReal.ofReal (9 / 10 : ℝ) ≤ stdGaussian (EuclideanSpace ℝ (Fin n)) V)
    (hS_ge : (1 / 3 : ℝ) ≤ ∑' m : {m : Fin n → ℤ // m ≠ 0},
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2)) :
    ∃ m : Fin n → ℤ, m ≠ 0 ∧ Real.pi • adjointLinearEquiv T.symm (intVec m) ∈ V := by
  set γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  set S : ℝ := ∑' m : {m : Fin n → ℤ // m ≠ 0},
    Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2)
  have hsum_dual : Summable (fun m : Fin n → ℤ ↦
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
    simpa [neg_mul] using
      summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv T.symm) 0
        (by positivity : 0 < 2 * Real.pi ^ 2)
  have hS_full : (∑' m : Fin n → ℤ,
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) = 1 + S := by
    rw [hsum_dual.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)]
    have h0 : Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec (0 : Fin n → ℤ))‖ ^ 2)
        = 1 := by simp [intVec_zero]
    rw [h0]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := {m : Fin n → ℤ | m ≠ 0})
      (fun m hm ↦ by intro h0; simp [h0] at hm)]
    exact tsum_congr fun m ↦ by have h : m.1 ≠ 0 := m.2; simp [h]
  by_contra hno
  push Not at hno
  let u : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ (2 * Real.pi) • adjointLinearEquiv T.symm (intVec m)
  have hdisj_tr :
      Pairwise (Function.onFun Disjoint fun m : Fin n → ℤ ↦ (fun y ↦ u m + y) '' V) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨v₁, hv₁, hx₁⟩ ⟨v₂, hv₂, hx₂⟩
    have hdiff : u (m₁ - m₂) = v₂ - v₁ := by
      have hu_sub : u (m₁ - m₂) = u m₁ - u m₂ := by
        dsimp only [u]
        have hint_sub : intVec (m₁ - m₂) = intVec m₁ - intVec m₂ := by ext i; simp [intVec]
        rw [hint_sub, map_sub, smul_sub]
      rw [hu_sub]
      have heq : u m₁ + v₁ = u m₂ + v₂ := hx₁.trans hx₂.symm
      calc u m₁ - u m₂ = (u m₁ + v₁) - u m₂ - v₁ := by abel
        _ = (u m₂ + v₂) - u m₂ - v₁ := by rw [heq]
        _ = v₂ - v₁ := by abel
    have hmid : (1 / 2 : ℝ) • u (m₁ - m₂) ∈ V := by
      rw [hdiff, show (1 / 2 : ℝ) • (v₂ - v₁) = (1 / 2 : ℝ) • v₂ + (1 / 2 : ℝ) • (-v₁) by module]
      exact hV_conv hv₂ (hV_sym v₁ hv₁) (by norm_num) (by norm_num) (by norm_num)
    have hpi : (1 / 2 : ℝ) • u (m₁ - m₂) =
        Real.pi • adjointLinearEquiv T.symm (intVec (m₁ - m₂)) := by
      dsimp only [u]; rw [smul_smul]; congr 1; ring
    exact hno (m₁ - m₂) (sub_ne_zero.mpr hne) (hpi ▸ hmid)
  have hsum_le_one : (∑' m : Fin n → ℤ, γ ((fun y ↦ u m + y) '' V)) ≤ 1 := by
    rw [← measure_iUnion hdisj_tr (fun m ↦
      (Homeomorph.addLeft (u m)).measurableEmbedding.measurableSet_image.mpr hV_meas)]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hlower : ENNReal.ofReal ((9 / 10 : ℝ) * (1 + S)) ≤
      ∑' m : Fin n → ℤ, γ ((fun y ↦ u m + y) '' V) := by
    calc ENNReal.ofReal ((9 / 10 : ℝ) * (1 + S))
        = ENNReal.ofReal (9 / 10 : ℝ) *
            ENNReal.ofReal (∑' m : Fin n → ℤ,
              Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
          rw [hS_full, ENNReal.ofReal_mul (by norm_num)]
      _ = ∑' m : Fin n → ℤ, ENNReal.ofReal (9 / 10 : ℝ) *
            ENNReal.ofReal (Real.exp (-2 * Real.pi ^ 2 *
              ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.exp_nonneg _) hsum_dual,
            ENNReal.tsum_mul_left]
      _ ≤ ∑' m : Fin n → ℤ, γ ((fun y ↦ u m + y) '' V) := by
          refine tsum_le_tsum fun m ↦ ?_
          have hunorm : -‖u m‖ ^ 2 / 2 =
              -2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2 := by
            dsimp only [u]
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            ring
          rw [mul_comm, ← hunorm]
          calc ENNReal.ofReal (Real.exp (-‖u m‖ ^ 2 / 2)) * ENNReal.ofReal (9 / 10 : ℝ)
              ≤ ENNReal.ofReal (Real.exp (-‖u m‖ ^ 2 / 2)) * γ V := by gcongr
            _ ≤ γ ((fun y ↦ u m + y) '' V) := stdGaussian_add_symm_ge hV_meas hV_sym (u m)
  have hle1 : ENNReal.ofReal ((9 / 10 : ℝ) * (1 + S)) ≤ ENNReal.ofReal 1 := by
    simpa using hlower.trans hsum_le_one
  have hS_le := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
  linarith

/-! ### 2. Assembly of the BLPS Lattice-Width Bound -/

/-- **Banaszczyk–Litvak–Pajor–Szarek (BLPS) lattice-width bound via $MM^*$** (proved
unconditionally under standard Lean axioms): for every dimension $n \ge 1$, every convex body
$K \subseteq \mathbb{R}^n$ disjoint from $\mathbb{Z}^n$, and every invertible affine image
$K' = e(K)$ containing $0$ in its interior,
$$\mathrm{width}_{\mathbb{Z}^n}(K) \le \frac{160}{\pi}\, n\, \ell(K').$$ -/
theorem latticeWidth_le_const_mul_mmStarProduct {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hdisj : ∀ z : Fin n → ℤ, (WithLp.toLp 2 fun i ↦ (z i : ℝ)) ∉ (K : Set _))
    (K' : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (he : (K' : Set (EuclideanSpace ℝ (Fin n))) = e '' (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin n)))) :
    latticeWidth (K : Set (EuclideanSpace ℝ (Fin n))) ≤
      (160 / Real.pi) * (n : ℝ) * K'.mmStarProduct := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  set ℓ : ℝ := ∫ x, gauge (K' : Set (EuclideanSpace ℝ (Fin n))) x ∂γ
  set ℓstar : ℝ := ∫ x, K'.innerSupportFun x ∂γ
  have hnorm_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ := by
    have h1 := ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
      (E := EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hnorm_le : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ ≤ Real.sqrt n := by
    simpa [finrank_euclideanSpace_fin] using
      ConvexBody.integral_norm_stdGaussian_le_sqrt_finrank (E := EuclideanSpace ℝ (Fin n))
  have h1_le_mm : (1 : ℝ) ≤ K'.mmStarProduct := K'.one_le_mmStarProduct h0'
  have hM_pos : 0 < K'.meanNorm := by
    by_contra h
    have h0 : K'.meanNorm = 0 := le_antisymm (le_of_not_gt h) K'.meanNorm_nonneg
    rw [mmStarProduct_def, h0, zero_mul] at h1_le_mm; linarith
  have hMs_pos : 0 < K'.meanRadius := by
    by_contra h
    have h0 : K'.meanRadius = 0 := le_antisymm (le_of_not_gt h) K'.meanRadius_nonneg
    rw [mmStarProduct_def, h0, mul_zero] at h1_le_mm; linarith
  have hℓ_eq : ℓ = (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ) * K'.meanNorm :=
    K'.integral_gauge_stdGaussian_eq h0'
  have hℓs_eq : ℓstar = (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ) * K'.meanRadius :=
    K'.integral_innerSupportFun_stdGaussian_eq
  have hℓ_pos : 0 < ℓ := by rw [hℓ_eq]; positivity
  have hℓs_pos : 0 < ℓstar := by rw [hℓs_eq]; positivity
  have hℓ_prod : ℓ * ℓstar ≤ (n : ℝ) * K'.mmStarProduct := by
    rw [hℓ_eq, hℓs_eq, mmStarProduct_def]
    have hsq : (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ) ^ 2 ≤ (n : ℝ) := by
      have := mul_self_le_mul_self hnorm_pos.le hnorm_le
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at this
    calc (∫ x, ‖x‖ ∂γ) * K'.meanNorm * ((∫ x, ‖x‖ ∂γ) * K'.meanRadius)
        = (∫ x, ‖x‖ ∂γ) ^ 2 * (K'.meanNorm * K'.meanRadius) := by ring
      _ ≤ (n : ℝ) * (K'.meanNorm * K'.meanRadius) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg K'.meanNorm_nonneg K'.meanRadius_nonneg)
  have hsupp_int (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Integrable (fun x ↦ L.innerSupportFun x) γ := by
    obtain ⟨C, hC⟩ := L.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    refine ((ConvexBody.integrable_stdGaussian_norm_pow
        (E := EuclideanSpace ℝ (Fin n)) one_ne_zero).const_mul (max C 0)).mono'
      L.continuous_innerSupportFun.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hle : |L.innerSupportFun x| ≤ max C 0 * ‖x‖ := by
      have hbd (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ (L : Set _)) :
          |⟪y, x⟫| ≤ max C 0 * ‖x‖ := by
        calc |⟪y, x⟫| ≤ ‖y‖ * ‖x‖ := abs_real_inner_le_norm y x
          _ ≤ max C 0 * ‖x‖ := by
              have hyC : ‖y‖ ≤ C := by simpa [mem_closedBall_zero_iff] using hC hy
              gcongr; exact hyC.trans (le_max_left C 0)
      rw [abs_le]
      obtain ⟨y₀, hy₀⟩ := L.nonempty
      constructor
      · exact (abs_le.mp (hbd y₀ hy₀)).1.trans (L.inner_le_innerSupportFun x hy₀)
      · rw [innerSupportFun_def]
        refine csSup_le (L.nonempty.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (abs_le.mp (hbd y hy)).2
    simpa [Real.norm_eq_abs, pow_one] using hle
  have hgauge_int : Integrable (fun x ↦ gauge (K' : Set (EuclideanSpace ℝ (Fin n))) x) γ := by
    have heq : (fun x ↦ gauge (K' : Set (EuclideanSpace ℝ (Fin n))) x) =
        fun x ↦ (K'.polarBody h0').innerSupportFun x :=
      funext fun x ↦ K'.gauge_eq_innerSupportFun_polarBody h0' x
    rw [heq]; exact hsupp_int (K'.polarBody h0')
  let T₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e.linear
  set a₀ : EuclideanSpace ℝ (Fin n) := e 0
  have he_apply (x : EuclideanSpace ℝ (Fin n)) : e x = T₀ x + a₀ := by
    have h := e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
    simpa [T₀, a₀, vadd_eq_add] using h
  set t : ℝ := 8 * ℓ
  have ht : 0 < t := by positivity
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    T₀.trans (LinearEquiv.smulOfNeZero ℝ _ t ht.ne')
  set b : EuclideanSpace ℝ (Fin n) := t • a₀
  set U : Set (EuclideanSpace ℝ (Fin n)) := t • (K' : Set (EuclideanSpace ℝ (Fin n)))
  set H : Set (EuclideanSpace ℝ (Fin n)) := (4 * ℓ) • (K' : Set (EuclideanSpace ℝ (Fin n)))
  have hT_disj (z : Fin n → ℤ) : T (intVec z) + b ∉ U := by
    rintro ⟨y, hyK', hy_eq⟩
    have h1 : t • e (intVec z) = t • y := by
      rw [he_apply, smul_add]; exact hy_eq.symm
    have h2 : e (intVec z) = y := smul_right_injective _ ht.ne' h1
    have h3 : e (intVec z) ∈ e '' (K : Set _) := by rw [← he, h2]; exact hyK'
    obtain ⟨x, hxK, hxe⟩ := h3
    have hxz : x = intVec z := e.injective hxe
    rw [hxz] at hxK
    exact hdisj z hxK
  have hHH_sub : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ U := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v,
      K'.convex hu hv (by norm_num) (by norm_num) (by norm_num), ?_⟩
    dsimp only [t]; module
  have hHc_meas : MeasurableSet Hᶜ := (K'.isCompact.smul (4 * ℓ)).isClosed.measurableSet.compl
  have hmarkov_H : γ Hᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hsub : Hᶜ ⊆ {x | 4 * ℓ ≤ gauge (K' : Set (EuclideanSpace ℝ (Fin n))) x} := by
      intro x hx
      by_contra hlt
      have habs : Absorbent ℝ (K' : Set (EuclideanSpace ℝ (Fin n))) :=
        absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0')
      obtain ⟨r, hr0, hrl, y, hyK', rfl⟩ := exists_lt_of_gauge_lt habs (lt_of_not_ge hlt)
      have h0K' : (0 : EuclideanSpace ℝ (Fin n)) ∈ (K' : Set _) := interior_subset h0'
      have hratio0 : 0 ≤ r / (4 * ℓ) := div_nonneg hr0.le (by positivity)
      have hratio1 : r / (4 * ℓ) ≤ 1 := (div_le_one (by positivity)).mpr hrl.le
      have hmem : (r / (4 * ℓ)) • y ∈ (K' : Set _) := by
        simpa using K'.convex h0K' hyK' (sub_nonneg.mpr hratio1) hratio0 (sub_add_cancel _ _)
      refine hx ⟨(r / (4 * ℓ)) • y, hmem, ?_⟩
      dsimp only
      rw [smul_smul, mul_div_cancel₀ r (by positivity : (4 * ℓ : ℝ) ≠ 0)]
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ gauge_nonneg _)
      hgauge_int (4 * ℓ)
    have hreal : (4 * ℓ) * (γ Hᶜ).toReal ≤ ℓ := by
      calc (4 * ℓ) * (γ Hᶜ).toReal
          ≤ (4 * ℓ) * (γ {x | 4 * ℓ ≤ gauge (K' : Set _) x}).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono hsub)) (by positivity)
        _ ≤ ℓ := hmk
    have hreal' : (γ Hᶜ).toReal ≤ 1 / 4 := by nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top γ Hᶜ)]
    exact ENNReal.ofReal_le_ofReal hreal'
  have hS_ge := dual_theta_sum_ge_third T b hT_disj hHH_sub hHc_meas hmarkov_H
  set R : ℝ := 20 * ℓstar
  have hR : 0 < R := by positivity
  set V : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | K'.innerSupportFun x + K'.innerSupportFun (-x) ≤ R}
  have hV_meas : MeasurableSet V :=
    (isClosed_le (K'.continuous_innerSupportFun.add
      (K'.continuous_innerSupportFun.comp continuous_neg)) continuous_const).measurableSet
  have hV_sym : ∀ y ∈ V, -y ∈ V := fun y hy ↦ by
    change K'.innerSupportFun (-y) + K'.innerSupportFun (- -y) ≤ R
    rw [neg_neg, add_comm]; exact hy
  have hsupp_add (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
      K'.innerSupportFun (x₁ + x₂) ≤ K'.innerSupportFun x₁ + K'.innerSupportFun x₂ := by
    rw [innerSupportFun_def]
    refine csSup_le (K'.nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [inner_add_right]
    exact add_le_add (K'.inner_le_innerSupportFun x₁ hy) (K'.inner_le_innerSupportFun x₂ hy)
  have hV_conv : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    change K'.innerSupportFun (a • x + b • y) + K'.innerSupportFun (-(a • x + b • y)) ≤ R
    have h1 := hsupp_add (a • x) (b • y)
    rw [K'.innerSupportFun_smul_of_nonneg x ha, K'.innerSupportFun_smul_of_nonneg y hb] at h1
    have h2 : K'.innerSupportFun (-(a • x + b • y)) ≤
        a * K'.innerSupportFun (-x) + b * K'.innerSupportFun (-y) := by
      rw [neg_add, ← smul_neg, ← smul_neg]
      have h2' := hsupp_add (a • (-x)) (b • (-y))
      rwa [K'.innerSupportFun_smul_of_nonneg (-x) ha,
        K'.innerSupportFun_smul_of_nonneg (-y) hb] at h2'
    have hx' : K'.innerSupportFun x + K'.innerSupportFun (-x) ≤ R := hx
    have hy' : K'.innerSupportFun y + K'.innerSupportFun (-y) ≤ R := hy
    nlinarith
  have hV_meas_ge : ENNReal.ofReal (9 / 10 : ℝ) ≤ γ V := by
    let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    have hpres : γ.map f = γ := by
      dsimp only [γ]
      rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
      ext s hs
      rw [Measure.map_apply f.continuous.measurable hs,
        withDensity_apply _ (f.continuous.measurable hs), withDensity_apply _ hs,
        ← lintegral_indicator (f.continuous.measurable hs), ← lintegral_indicator hs]
      have hch := lintegral_neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun x ↦ s.indicator (fun x ↦ ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / 2))) x)
      rw [← hch]
      refine lintegral_congr fun x ↦ ?_
      change (f ⁻¹' s).indicator _ x = s.indicator _ (-x)
      by_cases hx : -x ∈ s
      · have hx' : x ∈ f ⁻¹' s := hx; simp [hx, hx']
      · have hx' : x ∉ f ⁻¹' s := hx; simp [hx, hx']
    have hmp : MeasurePreserving f γ γ := ⟨f.continuous.measurable, hpres⟩
    have hneg_supp_int : Integrable (fun x ↦ K'.innerSupportFun (-x)) γ :=
      hmp.integrable_comp_of_integrable (hsupp_int K')
    have hneg_int : ∫ x, K'.innerSupportFun (-x) ∂γ = ℓstar := by
      have hmap := integral_map (μ := γ) f.continuous.measurable.aemeasurable
        (f := fun x ↦ K'.innerSupportFun x)
        (by rw [hpres]; exact (hsupp_int K').aestronglyMeasurable)
      rw [hpres] at hmap
      exact hmap.symm
    have h0K' : (0 : EuclideanSpace ℝ (Fin n)) ∈ (K' : Set _) := interior_subset h0'
    have hnonneg (x : EuclideanSpace ℝ (Fin n)) :
        0 ≤ K'.innerSupportFun x + K'.innerSupportFun (-x) := by
      have h1 : 0 ≤ K'.innerSupportFun x := by simpa using K'.inner_le_innerSupportFun x h0K'
      have h2 : 0 ≤ K'.innerSupportFun (-x) := by
        simpa using K'.inner_le_innerSupportFun (-x) h0K'
      linarith
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnonneg)
      ((hsupp_int K').add hneg_supp_int) R
    rw [integral_add (hsupp_int K') hneg_supp_int, hneg_int] at hmk
    have hsub : Vᶜ ⊆ {x | R ≤ K'.innerSupportFun x + K'.innerSupportFun (-x)} := fun x hx ↦
      show R ≤ K'.innerSupportFun x + K'.innerSupportFun (-x) from le_of_not_ge hx
    have hVc_real : (γ Vᶜ).toReal ≤ 1 / 10 := by
      have h1 : R * (γ Vᶜ).toReal ≤ ℓstar + ℓstar := by
        calc R * (γ Vᶜ).toReal
            ≤ R * (γ {x | R ≤ K'.innerSupportFun x + K'.innerSupportFun (-x)}).toReal :=
              mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono hsub)) hR.le
          _ ≤ ℓstar + ℓstar := hmk
      dsimp only [R] at h1; nlinarith
    have htot : (γ V).toReal + (γ Vᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top γ V) (measure_ne_top γ Vᶜ),
        measure_add_measure_compl hV_meas, measure_univ, ENNReal.toReal_one]
    rw [← ENNReal.ofReal_toReal (measure_ne_top γ V)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨m, hm_ne, hm_V⟩ :=
    exists_dual_vec_mem_symm_body T hV_meas hV_sym hV_conv hV_meas_ge hS_ge
  set w : EuclideanSpace ℝ (Fin n) := adjointLinearEquiv T₀.symm (intVec m)
  have hadj_T : adjointLinearEquiv T.symm (intVec m) = t⁻¹ • w := by
    apply ext_inner_left ℝ
    intro y
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap,
      inner_smul_right]
    dsimp only [w]
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap]
    change ⟪T₀.symm (t⁻¹ • y), intVec m⟫ = t⁻¹ * ⟪T₀.symm y, intVec m⟫
    rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hwm_V : (Real.pi / t) • w ∈ V := by
    have heq : Real.pi • adjointLinearEquiv T.symm (intVec m) = (Real.pi / t) • w := by
      rw [hadj_T, smul_smul, div_eq_mul_inv]
    exact heq ▸ hm_V
  have hpi_t_pos : 0 < Real.pi / t := by positivity
  have hhw : K'.innerSupportFun w + K'.innerSupportFun (-w) ≤
      (160 / Real.pi) * (n : ℝ) * K'.mmStarProduct := by
    have h1 : K'.innerSupportFun ((Real.pi / t) • w) +
        K'.innerSupportFun (-((Real.pi / t) • w)) ≤ R := hwm_V
    rw [← smul_neg, K'.innerSupportFun_smul_of_nonneg w hpi_t_pos.le,
      K'.innerSupportFun_smul_of_nonneg (-w) hpi_t_pos.le] at h1
    have h2 : K'.innerSupportFun w + K'.innerSupportFun (-w) ≤ (t / Real.pi) * R := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t / Real.pi)
      have hcancel : (t / Real.pi) * (Real.pi / t * K'.innerSupportFun w +
          Real.pi / t * K'.innerSupportFun (-w)) =
          K'.innerSupportFun w + K'.innerSupportFun (-w) := by
        field_simp [Real.pi_ne_zero, ht.ne']
      linarith
    have h3 : (t / Real.pi) * R = (160 / Real.pi) * (ℓ * ℓstar) := by dsimp only [t, R]; ring
    calc K'.innerSupportFun w + K'.innerSupportFun (-w)
        ≤ (160 / Real.pi) * (ℓ * ℓstar) := h3 ▸ h2
      _ ≤ (160 / Real.pi) * ((n : ℝ) * K'.mmStarProduct) :=
          mul_le_mul_of_nonneg_left hℓ_prod (by positivity)
      _ = (160 / Real.pi) * (n : ℝ) * K'.mmStarProduct := by ring
  have hbdd : BddBelow {v : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧
      v = sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
            ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' (K : Set _)) -
          sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
            ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' (K : Set _))} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    have hcomp : IsCompact ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' (K : Set _)) :=
      K.isCompact.image (continuous_id.inner continuous_const)
    obtain ⟨y, hy⟩ := K.nonempty
    exact sub_nonneg.mpr
      ((csInf_le hcomp.bddBelow ⟨y, hy, rfl⟩).trans (le_csSup hcomp.bddAbove ⟨y, hy, rfl⟩))
  have hwidth_le : latticeWidth (K : Set (EuclideanSpace ℝ (Fin n))) ≤
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) -
        sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) :=
    csInf_le hbdd ⟨m, hm_ne, rfl⟩
  have hinner_m (x : EuclideanSpace ℝ (Fin n)) : ⟪x, intVec m⟫ = ⟪e x, w⟫ - ⟪a₀, w⟫ := by
    have h1 : ⟪T₀ x, w⟫ = ⟪x, intVec m⟫ := by
      dsimp only [w]
      rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap,
        T₀.symm_apply_apply]
    rw [he_apply x, inner_add_left, h1]; ring
  have hKm_comp : IsCompact ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) :=
    K.isCompact.image (continuous_id.inner continuous_const)
  have hK'w_comp : IsCompact ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, w⟫) '' (K' : Set _)) :=
    K'.isCompact.image (continuous_id.inner continuous_const)
  have hsup_eq :
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) =
        K'.innerSupportFun w - ⟪a₀, w⟫ := by
    rw [innerSupportFun_def]
    apply le_antisymm
    · refine csSup_le (K.nonempty.image _) ?_
      rintro _ ⟨x, hxK, rfl⟩
      dsimp only
      rw [hinner_m x]
      have hle : ⟪e x, w⟫ ≤ sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, w⟫) '' (K' : Set _)) :=
        le_csSup hK'w_comp.bddAbove ⟨e x, he.symm ▸ ⟨x, hxK, rfl⟩, rfl⟩
      linarith
    · rw [sub_le_iff_le_add]
      refine csSup_le (K'.nonempty.image _) ?_
      rintro _ ⟨y, hyK', rfl⟩
      rw [he] at hyK'
      obtain ⟨x, hxK, rfl⟩ := hyK'
      have hle : ⟪x, intVec m⟫ ≤
          sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) :=
        le_csSup hKm_comp.bddAbove ⟨x, hxK, rfl⟩
      rw [hinner_m x] at hle
      dsimp only; linarith
  have hinf_eq :
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) =
        -K'.innerSupportFun (-w) - ⟪a₀, w⟫ := by
    have hK'nw_comp :
        IsCompact ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, -w⟫) '' (K' : Set _)) :=
      K'.isCompact.image (continuous_id.inner continuous_const)
    rw [innerSupportFun_def]
    apply le_antisymm
    · suffices h : sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, -w⟫) '' (K' : Set _)) ≤
          -sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) - ⟪a₀, w⟫ by
        linarith
      refine csSup_le (K'.nonempty.image _) ?_
      rintro _ ⟨y, hyK', rfl⟩
      rw [he] at hyK'
      obtain ⟨x, hxK, rfl⟩ := hyK'
      have hle : sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, intVec m⟫) '' (K : Set _)) ≤
          ⟪x, intVec m⟫ := csInf_le hKm_comp.bddBelow ⟨x, hxK, rfl⟩
      rw [hinner_m x] at hle
      dsimp only
      rw [inner_neg_right]
      linarith
    · refine le_csInf (K.nonempty.image _) ?_
      rintro _ ⟨x, hxK, rfl⟩
      dsimp only
      rw [hinner_m x]
      have hle : ⟪e x, -w⟫ ≤
          sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, -w⟫) '' (K' : Set _)) :=
        le_csSup hK'nw_comp.bddAbove ⟨e x, he.symm ▸ ⟨x, hxK, rfl⟩, rfl⟩
      rw [inner_neg_right] at hle
      linarith
  calc latticeWidth (K : Set (EuclideanSpace ℝ (Fin n)))
      ≤ (K'.innerSupportFun w - ⟪a₀, w⟫) - (-K'.innerSupportFun (-w) - ⟪a₀, w⟫) := by
        rw [← hsup_eq, ← hinf_eq]; exact hwidth_le
    _ = K'.innerSupportFun w + K'.innerSupportFun (-w) := by ring
    _ ≤ (160 / Real.pi) * (n : ℝ) * K'.mmStarProduct := hhw

end PaperLib.ConvexBody
