/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Krylov–Safonov Weak Harnack on Balls and Second Difference Quotients

This module derives the Krylov–Safonov Weak Harnack inequality on Euclidean balls from the
dyadic-cube power decay theorem `TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`
via translation to a centered dyadic cube and layer-cake integration, and passes to the limit
$h \to 0^+$ for centered second difference quotients $\Delta^2_{h, \gamma} u$ of $C^2$ functions
to obtain the Weak Harnack inequality for $M_\gamma(\rho R) - \partial_{\gamma\gamma} u$.

## Main declarations

* `TauCeti.PDE.exists_weakHarnack_ball`: Krylov–Safonov Weak Harnack inequality on balls.
* `TauCeti.PDE.fderiv_fderiv_eq_dotProduct_hessianMatrix`: second Fréchet derivative as Hessian
  quadratic form.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_eq_trace_hessianMatrix`: coordinate elliptic operator as
  matrix trace.
* `TauCeti.PDE.secondDiff_eq_hessian_quad`: mean-value identity for centered second difference
  quotients.
* `TauCeti.PDE.weakHarnack_hessian_dir`: Weak Harnack inequality for $M_\gamma(\rho R) -
  \partial_{\gamma\gamma} u$.

## Source correspondence

* D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.22 and Section 17.4.
* L. A. Caffarelli & X. Cabré, *Fully Nonlinear Elliptic Equations*, Chapters 4 and 6.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section WeakHarnackBall

/-- Translation invariance of the second Fréchet derivative on `ℝ^N`. -/
theorem fderiv_fderiv_comp_add_right {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (d y : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ u (z + d))) y = fderiv ℝ (fderiv ℝ u) (y + d) := by
  have h1 : fderiv ℝ (fun z ↦ u (z + d)) = fun z ↦ fderiv ℝ u (z + d) := by
    ext z v
    rw [fderiv_comp_add_right]
  rw [h1]
  ext v w
  rw [fderiv_comp_add_right]

/-- Scaling of the second Fréchet derivative by a constant factor. -/
private lemma fderiv_fderiv_const_mul' {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ c * u z)) y v w = c * fderiv ℝ (fderiv ℝ u) y v w := by
  have h1 : (fun z ↦ c * u z) = c • u := rfl
  rw [h1, fderiv_fderiv_const_smul]
  simp [smul_eq_mul]

/-- The Lebesgue integral of `t ↦ t^(-2)` over `(1, ∞)` equals `1`. -/
private lemma lintegral_Ioi_one_rpow_neg_two :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (zero_le_one.trans ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- **Krylov–Safonov Weak Harnack Inequality on Euclidean Balls**:
for `N ≥ 1` and ellipticity ratio `κ > 0`, there exist constants `C_W > 0` and `0 < p₀ ≤ 1/2`
depending only on `N` and `κ` such that for any nonnegative `C²` supersolution `u` of a uniformly
elliptic equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ u ≤ F₀` on `B(x₀, 32 √N R)` with `Λ ≤ κ λ`, if `u(y) ≤ m` at some
point `y ∈ B(x₀, R)` (`m ≥ 0`), then
`⨍_{B(x₀, R)} u^{p₀} ≤ (C_W (m + R² F₀ / λ))^{p₀}`. -/
theorem exists_weakHarnack_ball (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) :
    ∃ C_W p₀ : ℝ, 0 < C_W ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧
      ∀ ⦃lam Lam R m F₀ : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ (Fin N)⦄
        ⦃a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ⦄
        ⦃u : EuclideanSpace ℝ (Fin N) → ℝ⦄,
        0 < R → 0 ≤ m → 0 ≤ F₀ →
        UniformlyEllipticOn (ball x₀ (32 * √(N : ℝ) * R)) a lam Lam → Lam ≤ κ * lam →
        ContinuousOn u (closedBall x₀ (32 * √(N : ℝ) * R)) →
        ContDiffOn ℝ 2 u (ball x₀ (32 * √(N : ℝ) * R)) →
        (∀ x ∈ closedBall x₀ (32 * √(N : ℝ) * R), 0 ≤ u x) →
        (∀ x ∈ ball x₀ (32 * √(N : ℝ) * R),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ F₀) →
        (∃ y ∈ ball x₀ R, u y ≤ m) →
        (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (u x) ^ p₀) ≤
          (C_W * (m + R ^ 2 * F₀ / lam)) ^ p₀ := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hsqN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN_pos)
  obtain ⟨C_pd, ε, ε₀, hC_pd, hε, hε₀, hPD⟩ :=
    exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := Fin N) hκ
  set p₀ : ℝ := min (ε / 2) (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_min (by positivity) (by norm_num)
  have hp₀_le_half : p₀ ≤ 1 / 2 := min_le_right _ _
  have hp₀_le_eps : 2 * p₀ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  set ρ : ℝ := 32 * √(N : ℝ)
  have hρ_pos : 0 < ρ := by positivity
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C_cube : ℝ := (8 : ℝ) ^ N / ω₁
  have hC_cube : 0 < C_cube := by positivity
  set C_rhs : ℝ := (1 + ω₁ ^ ((N : ℝ)⁻¹) * ρ ^ 2) / ε₀
  have hC_rhs : 0 < C_rhs := by positivity
  set C_int : ℝ := 1 + C_pd * C_cube
  have hC_int : 0 < C_int := by positivity
  set C_W : ℝ := C_int ^ (p₀⁻¹) * max 1 C_rhs
  have hC_W : 0 < C_W := by positivity
  refine ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_le_half, ?_⟩
  intro lam Lam R m F₀ x₀ a u hR hm hF₀ ha hLam hcont hu hnn hsuper ⟨y₀, hy₀_mem, hy₀_le⟩
  have hlam : 0 < lam := ha.pos
  have hρR_gt : R < ρ * R := by nlinarith
  have hball_sub : ball x₀ R ⊆ ball x₀ (ρ * R) := ball_subset_ball hρR_gt.le
  have hcball_sub : closedBall x₀ R ⊆ closedBall x₀ (ρ * R) :=
    closedBall_subset_closedBall hρR_gt.le
  -- Prove the estimate with an additive slack `δ > 0`, then let `δ → 0⁺`.
  suffices hslack : ∀ δ : ℝ, 0 < δ →
      (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (u x) ^ p₀) ≤
        C_int * (m + C_rhs * (R ^ 2 * F₀ / lam) + δ) ^ p₀ by
    have hlim : (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (u x) ^ p₀) ≤
        C_int * (m + C_rhs * (R ^ 2 * F₀ / lam)) ^ p₀ := by
      have htend : Tendsto (fun n : ℕ ↦ C_int * (m + C_rhs * (R ^ 2 * F₀ / lam) +
          ((n : ℝ) + 1)⁻¹) ^ p₀) atTop
          (𝓝 (C_int * (m + C_rhs * (R ^ 2 * F₀ / lam)) ^ p₀)) := by
        have hbase : Tendsto (fun n : ℕ ↦ m + C_rhs * (R ^ 2 * F₀ / lam) + ((n : ℝ) + 1)⁻¹)
            atTop (𝓝 (m + C_rhs * (R ^ 2 * F₀ / lam))) := by
          simpa [one_div] using
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_const_nhds.mul
          ((Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp hbase)
      exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hslack _ (by positivity))
    have hbase_le : m + C_rhs * (R ^ 2 * F₀ / lam) ≤
        max 1 C_rhs * (m + R ^ 2 * F₀ / lam) := by
      have h1 : m ≤ max 1 C_rhs * m := by nlinarith [le_max_left (1 : ℝ) C_rhs]
      have h2 : C_rhs * (R ^ 2 * F₀ / lam) ≤ max 1 C_rhs * (R ^ 2 * F₀ / lam) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C_rhs) (by positivity)
      linarith
    calc (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (u x) ^ p₀)
        ≤ C_int * (m + C_rhs * (R ^ 2 * F₀ / lam)) ^ p₀ := hlim
      _ ≤ C_int * (max 1 C_rhs * (m + R ^ 2 * F₀ / lam)) ^ p₀ := by gcongr
      _ = (C_W * (m + R ^ 2 * F₀ / lam)) ^ p₀ := by
          dsimp only [C_W]
          rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg hC_int.le _) (by positivity),
            ← Real.rpow_mul hC_int.le, inv_mul_cancel₀ hp₀_pos.ne', Real.rpow_one]
  intro δ hδ
  set s : ℝ := m + C_rhs * (R ^ 2 * F₀ / lam) + δ
  have hs_pos : 0 < s := by positivity
  -- Pick dyadic level `k : ℤ` with `4 R ≤ 2^k < 8 R`.
  set k : ℤ := ⌈Real.logb 2 (4 * R)⌉
  have h2k_ge : 4 * R ≤ (2 : ℝ) ^ k := by
    have hlog : Real.logb 2 (4 * R) ≤ (k : ℝ) := Int.le_ceil _
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rwa [Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_intCast] at h1
  have h2k_lt : (2 : ℝ) ^ k < 8 * R := by
    have hlog : (k : ℝ) < Real.logb 2 (4 * R) + 1 := Int.ceil_lt_add_one _
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog
    rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
      Real.rpow_one, Real.rpow_intCast] at h1
    linarith
  have h2k_pos : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set m₀ : Fin N → ℤ := 0
  set c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k
  set R_pd : ℝ := 4 * 2 ^ k * √(N : ℝ)
  have hR_pd_pos : 0 < R_pd := by positivity
  have hR_pd_le : R_pd ≤ ρ * R := by dsimp only [R_pd, ρ]; nlinarith
  set d : EuclideanSpace ℝ (Fin N) := x₀ - c
  -- Translated rescaled data on `B(c, R_pd)`.
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ s⁻¹ * u (z + d)
  let a' : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ a (z + d)
  let f' : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ s⁻¹ * F₀
  have hshift_ball : ∀ z ∈ ball c R_pd, z + d ∈ ball x₀ (ρ * R) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have hdist : dist (z + d) x₀ = dist z c := by
      simp only [dist_eq_norm, d]; abel_nf
    linarith
  have hshift_cball : ∀ z ∈ closedBall c R_pd, z + d ∈ closedBall x₀ (ρ * R) := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    have hdist : dist (z + d) x₀ = dist z c := by
      simp only [dist_eq_norm, d]; abel_nf
    linarith
  have ha' : UniformlyEllipticOn (ball c R_pd) a' lam Lam :=
    uniformlyEllipticOn_iff.mpr
      ⟨ha.pos, ha.le, fun z hz ↦ (uniformlyEllipticOn_iff.mp ha).2.2 (hshift_ball z hz)⟩
  have hv_cont : ContinuousOn v (closedBall c R_pd) :=
    continuousOn_const.mul (hcont.comp (continuous_id.add continuous_const).continuousOn
      hshift_cball)
  have hv_cd : ContDiffOn ℝ 2 v (ball c R_pd) :=
    contDiffOn_const.mul (hu.comp (contDiff_id.add contDiff_const).contDiffOn hshift_ball)
  have hv_nn : ∀ z ∈ closedBall c R_pd, 0 ≤ v z := fun z hz ↦
    mul_nonneg (inv_pos.mpr hs_pos).le (hnn _ (hshift_cball z hz))
  have hv_super : ∀ z ∈ ball c R_pd, ∑ i, ∑ j, a' z i j * fderiv ℝ (fderiv ℝ v) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f' z := fun z hz ↦ by
    have hhess : ∀ i j, fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = s⁻¹ * fderiv ℝ (fderiv ℝ u) (z + d)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j ↦ by
      simp only [v]
      rw [fderiv_fderiv_const_mul', fderiv_fderiv_comp_add_right]
    calc ∑ i, ∑ j, a' z i j * fderiv ℝ (fderiv ℝ v) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        = s⁻¹ * ∑ i, ∑ j, a' z i j * fderiv ℝ (fderiv ℝ u) (z + d)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hhess i j]; ring
      _ ≤ f' z := mul_le_mul_of_nonneg_left (hsuper (z + d) (hshift_ball z hz))
          (inv_pos.mpr hs_pos).le
  have hf'_lp : ENNReal.ofReal R_pd * eLpNorm (fun z ↦ (f' z)⁺) (Fintype.card (Fin N))
      (volume.restrict (ball c R_pd)) ≤ ENNReal.ofReal (ε₀ * lam) := by
    have hpos_eq : (fun z ↦ (f' z)⁺) = fun _ : EuclideanSpace ℝ (Fin N) ↦ s⁻¹ * F₀ := by
      ext z; exact posPart_eq_self.mpr (by positivity)
    rw [hpos_eq, eLpNorm_const' (c := s⁻¹ * F₀) (by simp [Fintype.card_fin, hN_pos.ne'])
      (by simp [Fintype.card_fin])]
    simp only [Measure.restrict_apply_univ, Fintype.card_fin, Real.eNorm_eq_ofReal
      (show 0 ≤ s⁻¹ * F₀ by positivity), ENNReal.toReal_natCast]
    rw [Measure.addHaar_ball_of_pos volume c hR_pd_pos, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ
        (Fin N))) (r := 1)).ne,
      show (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal = ω₁ from rfl,
      ← ENNReal.ofReal_mul (pow_nonneg hR_pd_pos.le N), one_div,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hR_pd_pos.le N) hω₁_pos.le)
        (by positivity),
      Real.mul_rpow (pow_nonneg hR_pd_pos.le N) hω₁_pos.le,
      ← Real.rpow_natCast R_pd N, ← Real.rpow_mul hR_pd_pos.le,
      mul_inv_cancel₀ hN_r.ne', Real.rpow_one,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR_pd_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : R_pd * (s⁻¹ * F₀ * (R_pd * ω₁ ^ (N : ℝ)⁻¹)) =
        s⁻¹ * (F₀ * (R_pd ^ 2 * ω₁ ^ (N : ℝ)⁻¹)) := by ring
    rw [h1, inv_mul_le_iff₀ hs_pos]
    have hR2 : R_pd ^ 2 ≤ (ρ * R) ^ 2 := pow_le_pow_left₀ hR_pd_pos.le hR_pd_le 2
    have hnum : F₀ * (R_pd ^ 2 * ω₁ ^ (N : ℝ)⁻¹) ≤ F₀ * ((ρ * R) ^ 2 * ω₁ ^ (N : ℝ)⁻¹) := by
      gcongr
    have hcrhs : (ω₁ ^ (N : ℝ)⁻¹ * ρ ^ 2) / ε₀ ≤ C_rhs := by
      dsimp only [C_rhs]
      exact div_le_div_of_nonneg_right (by linarith) hε₀.le
    have hstep : F₀ * ((ρ * R) ^ 2 * ω₁ ^ (N : ℝ)⁻¹) ≤ ε₀ * lam * (C_rhs * (R ^ 2 * F₀ / lam)) := by
      have hmul := mul_le_mul_of_nonneg_right hcrhs (show 0 ≤ ε₀ * R ^ 2 * F₀ by positivity)
      have hlhs : ω₁ ^ (N : ℝ)⁻¹ * ρ ^ 2 / ε₀ * (ε₀ * R ^ 2 * F₀) =
          F₀ * ((ρ * R) ^ 2 * ω₁ ^ (N : ℝ)⁻¹) := by field_simp [hε₀.ne']
      have hrhs : C_rhs * (ε₀ * R ^ 2 * F₀) = ε₀ * lam * (C_rhs * (R ^ 2 * F₀ / lam)) := by
        field_simp [hlam.ne']
      linarith
    have hs_ge : C_rhs * (R ^ 2 * F₀ / lam) ≤ s := by dsimp only [s]; linarith
    calc F₀ * (R_pd ^ 2 * ω₁ ^ (N : ℝ)⁻¹)
        ≤ ε₀ * lam * (C_rhs * (R ^ 2 * F₀ / lam)) := hnum.trans hstep
      _ ≤ ε₀ * lam * s := by gcongr
      _ = s * (ε₀ * lam) := by ring
  have hv_pt : ∃ z ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin N))), v z ≤ 1 := by
    refine ⟨y₀ - d, ?_, ?_⟩
    · rw [mem_ball] at hy₀_mem ⊢
      have hdist : dist (y₀ - d) c = dist y₀ x₀ := by
        simp only [dist_eq_norm, d]; abel_nf
      rw [hdist, Fintype.card_fin]
      nlinarith
    · have hadd : y₀ - d + d = y₀ := sub_add_cancel y₀ d
      dsimp only [v]; rw [hadd, inv_mul_le_iff₀ hs_pos]
      dsimp only [s]
      linarith [show 0 ≤ C_rhs * (R ^ 2 * F₀ / lam) by positivity]
  have hdecay := hPD (k := k) (m := m₀) (c := c) (R := R_pd) rfl
    (by simp [R_pd, Fintype.card_fin]) ha' hLam hv_cont hv_cd hv_nn hv_super hf'_lp hv_pt
  -- Compare `ball c R` with the dyadic cube `dyadicCube k m₀`.
  have hball_sub_cube : ball c R ⊆ WithLp.ofLp ⁻¹' dyadicCube k m₀ := by
    refine (ball_subset_ball (by linarith : R ≤ 2 ^ k / 2)).trans ?_
    intro z hz
    exact toLp_preimage_ball_subset_dyadicCube k m₀ hz
  have hvol_cube_le : volume (WithLp.ofLp ⁻¹' dyadicCube k m₀ : Set (EuclideanSpace ℝ (Fin N))) ≤
      ENNReal.ofReal C_cube * volume (ball c R) := by
    rw [(PiLp.volume_preserving_ofLp (Fin N)).measure_preimage
        (measurableSet_dyadicCube k m₀).nullMeasurableSet,
      volume_dyadicCube, Fintype.card_fin, Measure.addHaar_ball_of_pos volume c hR,
      finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)
        (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).ne,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le N),
      ← ENNReal.ofReal_mul hC_cube.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 ^ k) ^ N ≤ (8 * R) ^ N := pow_le_pow_left₀ h2k_pos.le h2k_lt.le N
    calc (2 ^ k) ^ N ≤ (8 * R) ^ N := hpow
      _ = C_cube * (R ^ N * ω₁) := by dsimp only [C_cube]; rw [mul_pow]; field_simp [hω₁_pos.ne']
  -- Layer-cake bound for `∫⁻ z in ball c R, ofReal ((v z) ^ p₀)`.
  have hvol_ball_eq : volume (ball c R) = volume (ball x₀ R) :=
    Measure.addHaar_ball_of_pos volume c hR |>.trans
      (Measure.addHaar_ball_of_pos volume x₀ hR).symm
  have hvol_lt_top : volume (ball c R) ≠ ⊤ := measure_ball_lt_top.ne
  have hvol_pos : 0 < (volume (ball x₀ R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  have hv_cont_R : ContinuousOn v (ball c R) :=
    hv_cont.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith)))
  have hlint_v : ∫⁻ z in ball c R, ENNReal.ofReal ((v z) ^ p₀) ≤
      ENNReal.ofReal C_int * volume (ball c R) := by
    have hnn_ae : 0 ≤ᵐ[volume.restrict (ball c R)] (fun z ↦ (v z) ^ p₀) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact Real.rpow_nonneg
        (hv_nn z (ball_subset_closedBall (ball_subset_ball (by nlinarith) hz))) _
    have hmble : AEMeasurable (fun z ↦ (v z) ^ p₀) (volume.restrict (ball c R)) :=
      ((Real.continuous_rpow_const hp₀_pos.le).comp_continuousOn hv_cont_R).aemeasurable
        measurableSet_ball
    rw [lintegral_eq_lintegral_meas_le (volume.restrict (ball c R)) hnn_ae hmble]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ t in Ioc (0 : ℝ) 1,
        (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀} ≤ volume (ball c R) := by
      calc ∫⁻ t in Ioc (0 : ℝ) 1, (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀}
          ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, volume (ball c R) :=
            setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
              rw [Measure.restrict_apply']
              · exact measure_mono Set.inter_subset_right
              · exact measurableSet_ball
        _ = volume (ball c R) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
        _ = volume (ball c R) := by simp [Real.volume_Ioc]
    have hpart2 : ∫⁻ t in Ioi (1 : ℝ),
        (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀} ≤
        ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) := by
      calc ∫⁻ t in Ioi (1 : ℝ), (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀}
          ≤ ∫⁻ t in Ioi (1 : ℝ),
              ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) *
                ENNReal.ofReal (t ^ (-2 : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have ht_pos : 0 < t := zero_lt_one.trans ht
            have hsub_set : {z | t ≤ (v z) ^ p₀} ∩ ball c R ⊆
                {z | t ^ (p₀⁻¹) ≤ v z} ∩ WithLp.ofLp ⁻¹' dyadicCube k m₀ := by
              rintro z ⟨hz1, hz2⟩
              refine ⟨?_, hball_sub_cube hz2⟩
              have hvz_nn : 0 ≤ v z :=
                hv_nn z (ball_subset_closedBall (ball_subset_ball (by nlinarith) hz2))
              have hpow := Real.rpow_le_rpow ht_pos.le hz1 (inv_pos.mpr hp₀_pos).le
              rwa [← Real.rpow_mul hvz_nn, mul_inv_cancel₀ hp₀_pos.ne', Real.rpow_one] at hpow
            rw [Measure.restrict_apply' measurableSet_ball]
            calc volume ({z | t ≤ (v z) ^ p₀} ∩ ball c R)
                ≤ volume ({z | t ^ (p₀⁻¹) ≤ v z} ∩ WithLp.ofLp ⁻¹' dyadicCube k m₀) :=
                  measure_mono hsub_set
              _ ≤ ENNReal.ofReal (C_pd * (t ^ (p₀⁻¹)) ^ (-ε)) *
                    volume (WithLp.ofLp ⁻¹' dyadicCube k m₀ : Set (EuclideanSpace ℝ (Fin N))) :=
                  hdecay (Real.rpow_pos_of_pos ht_pos _)
              _ ≤ ENNReal.ofReal (C_pd * (t ^ (p₀⁻¹)) ^ (-ε)) *
                    (ENNReal.ofReal C_cube * volume (ball c R)) := by gcongr
              _ ≤ ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) *
                    ENNReal.ofReal (t ^ (-2 : ℝ)) := by
                  have hexp_le : -(ε / p₀) ≤ -2 := by
                    have : 2 ≤ ε / p₀ := (le_div_iff₀ hp₀_pos).mpr hp₀_le_eps
                    linarith
                  have hrpow_le : (t ^ (p₀⁻¹)) ^ (-ε) ≤ t ^ (-2 : ℝ) := by
                    rw [← Real.rpow_mul ht_pos.le, show p₀⁻¹ * (-ε) = -(ε / p₀) by ring]
                    exact Real.rpow_le_rpow_of_exponent_le ht.le hexp_le
                  rw [mul_comm (ENNReal.ofReal (C_pd * C_cube)) _, mul_assoc,
                    ← ENNReal.ofReal_mul (by positivity), mul_comm (volume (ball c R)) _,
                    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                    show C_pd * (t ^ p₀⁻¹) ^ (-ε) * C_cube = C_pd * C_cube * (t ^ p₀⁻¹) ^ (-ε)
                      by ring]
                  gcongr
        _ = ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) *
              ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) := by
            rw [lintegral_Ioi_one_rpow_neg_two, mul_one]
    calc (∫⁻ t in Ioc (0 : ℝ) 1, (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀}) +
          ∫⁻ t in Ioi (1 : ℝ), (volume.restrict (ball c R)) {z | t ≤ (v z) ^ p₀}
        ≤ volume (ball c R) + ENNReal.ofReal (C_pd * C_cube) * volume (ball c R) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal C_int * volume (ball c R) := by
          dsimp only [C_int]
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  -- Convert back to the Bochner integral of `u ^ p₀` over `ball x₀ R`.
  have hu_cont_R : ContinuousOn (fun x ↦ (u x) ^ p₀) (closedBall x₀ R) :=
    (Real.continuous_rpow_const hp₀_pos.le).comp_continuousOn (hcont.mono hcball_sub)
  have hu_int : IntegrableOn (fun x ↦ (u x) ^ p₀) (ball x₀ R) volume :=
    (hu_cont_R.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hlint_u : ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ p₀) =
      ENNReal.ofReal (s ^ p₀) * ∫⁻ z in ball c R, ENNReal.ofReal ((v z) ^ p₀) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift_eq : ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ p₀) =
        ∫⁻ z in ball c R, ENNReal.ofReal ((u (z + d)) ^ p₀) := by
      have hpre : (fun z ↦ z + d) ⁻¹' ball x₀ R = ball c R := by
        ext z; simp only [mem_preimage, mem_ball, dist_eq_norm, d]; abel_nf
      have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin N))) d
      rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addRight d).measurableEmbedding]
    rw [hshift_eq]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have huz_nn : 0 ≤ u (z + d) :=
      hnn _ (hshift_cball z (ball_subset_closedBall (ball_subset_ball (by nlinarith) hz)))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
    congr 1
    dsimp only [v]
    rw [Real.mul_rpow (inv_pos.mpr hs_pos).le huz_nn, ← mul_assoc,
      Real.inv_rpow hs_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs_pos _).ne', one_mul]
  have hlint_bound : ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ p₀) ≤
      ENNReal.ofReal (C_int * s ^ p₀) * volume (ball x₀ R) := by
    rw [hlint_u, ← hvol_ball_eq, ENNReal.ofReal_mul hC_int.le, mul_comm (ENNReal.ofReal C_int) _,
      mul_assoc]
    gcongr
  have hu_nn_ae : 0 ≤ᵐ[volume.restrict (ball x₀ R)] (fun x ↦ (u x) ^ p₀) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact Real.rpow_nonneg (hnn x (hcball_sub (ball_subset_closedBall hx))) _
  rw [← ofReal_integral_eq_lintegral_ofReal hu_int hu_nn_ae,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := x₀) (r := R)).ne,
    ← ENNReal.ofReal_mul (by positivity)] at hlint_bound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_bound
  rwa [inv_mul_le_iff₀ hvol_pos, mul_comm]

end WeakHarnackBall

/-! ### 3. Second Difference Quotients and Limit Weak Harnack -/

section SecondDiffWeakHarnack

variable {N : ℕ}

/-- For a `C²` function `u` on `ℝ^N`, `fderiv ℝ (fderiv ℝ u) x v w = vᵀ (euclidHessian u x) w`. -/
theorem fderiv_fderiv_eq_dotProduct_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x)
    (v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ u) x v w = v.ofLp ⬝ᵥ (euclidHessian u x *ᵥ w.ofLp) := by
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hentry : ∀ i j : Fin N,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        euclidHessian u x i j := fun i j ↦ by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      hdiff_df.hasFDerivAt
    have heq := hclm.fderiv
    rw [euclidHessian_apply]
    change fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ u) x
        (EuclideanSpace.single i 1)
    rw [heq]; rfl
  have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ j : Fin N, w.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hentry]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of `A` equates the coordinate sum `∑ i j, A i j D²u(e_i, e_j)` with
`tr(A * euclidHessian u x)`. -/
theorem sum_mul_fderiv_fderiv_eq_trace_hessianMatrix {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (A * euclidHessian u x).trace := by
  have hH_symm := hessianMatrix_isHermitian_of_contDiffAt hu
  have hAt : ∀ i j, A i j = A j i := fun i j ↦ by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fderiv_eq_dotProduct_hessianMatrix hu]
  have hed : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (euclidHessian u x *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = euclidHessian u x i j := by
    simp [dotProduct, Matrix.mulVec]
  have hHij : euclidHessian u x i j = euclidHessian u x j i := by
    have := congrFun (congrFun hH_symm j) i
    simpa [Matrix.conjTranspose_apply] using this
  rw [hed, hHij]

/-- **Mean-value representation of centered second difference quotients**: for `u ∈ C²(ℝ^N)`,
`(u(x + h γ) - 2 u(x) + u(x - h γ)) / h² = γᵀ D²u(x + θ γ) γ` for some `θ ∈ (-h, h)`. -/
theorem secondDiff_eq_hessian_quad {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u)
    (x γ : EuclideanSpace ℝ (Fin N)) {h : ℝ} (hh : 0 < h) :
    ∃ θ ∈ Ioo (-h) h,
      (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 =
        γ.ofLp ⬝ᵥ (euclidHessian u (x + θ • γ) *ᵥ γ.ofLp) := by
  let ψ : ℝ → ℝ := fun t ↦ u (x + t • γ)
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • γ) γ
  let ψ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ u) (x + t • γ) γ γ
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • γ) γ t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const γ |>.const_add x
  have hψ1 : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦
    ((hu.differentiable two_ne_zero (x + t • γ)).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hψ2 : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hdiff_df : DifferentiableAt ℝ (fderiv ℝ u) (x + t • γ) :=
      ((hu.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hclm := (ContinuousLinearMap.apply ℝ ℝ γ).hasFDerivAt.comp (x + t • γ)
      hdiff_df.hasFDerivAt
    exact hclm.comp_hasDerivAt t (hline t)
  let η : ℝ → ℝ := fun t ↦ ψ t - ψ (t - h)
  have hη : ∀ t : ℝ, HasDerivAt η (ψ' t - ψ' (t - h)) t := fun t ↦
    (hψ1 t).sub (by
      simpa [Function.comp_def, mul_one] using
        (hψ1 (t - h)).comp t ((hasDerivAt_id t).sub_const h))
  obtain ⟨s, hs, hslope1⟩ := exists_hasDerivAt_eq_slope η (fun t ↦ ψ' t - ψ' (t - h)) hh
    (fun t _ ↦ (hη t).continuousAt.continuousWithinAt) (fun t _ ↦ hη t)
  have hsh : s - h < s := by linarith
  obtain ⟨θ, hθ, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hsh
    (fun t _ ↦ (hψ2 t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ2 t)
  refine ⟨θ, ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩, ?_⟩
  rw [← fderiv_fderiv_eq_dotProduct_hessianMatrix hu.contDiffAt γ γ]
  have hlhs : (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 =
      (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 := by
    simp only [ψ, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
  rw [hlhs]
  change (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 = ψ'' θ
  have h1 : ψ h - 2 * ψ 0 + ψ (-h) = η h - η 0 := by
    simp only [η, sub_self, zero_sub]; ring
  have h2 : η h - η 0 = h * (ψ' s - ψ' (s - h)) := by
    rw [sub_zero] at hslope1
    have := (eq_div_iff hh.ne').mp hslope1
    linarith
  have h3 : ψ' s - ψ' (s - h) = h * ψ'' θ := by
    have hsub : s - (s - h) = h := by ring
    rw [hsub] at hslope2
    have := (eq_div_iff hh.ne').mp hslope2
    linarith
  rw [h1, h2, h3]
  field_simp [hh.ne']

/-- **Limit Weak Harnack inequality for pure second directional derivatives**:
under the finite-difference subsolution bound `-K₀ ≤ tr(a(x) D²(Δ²_{h,γ} u)(x))`, letting
`h → 0⁺` yields the Weak Harnack estimate for `M_γ(32 √N R) - ∂_{γγ} u` using only `u ∈ C²(ℝ^N)`. -/
theorem weakHarnack_hessian_dir (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) :
    ∃ C_W p₀ : ℝ, 0 < C_W ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧
      ∀ ⦃lam Lam R K₀ : ℝ⦄ ⦃x₀ γ : EuclideanSpace ℝ (Fin N)⦄
        ⦃a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ⦄
        ⦃u : EuclideanSpace ℝ (Fin N) → ℝ⦄,
        0 < R → 0 ≤ K₀ → ‖γ‖ = 1 →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ κ * lam →
        ContDiff ℝ 2 u →
        (∀ h : ℝ, 0 < h → ∀ x ∈ ball x₀ (32 * √(N : ℝ) * R),
          -K₀ ≤ ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        let uγ : EuclideanSpace ℝ (Fin N) → ℝ :=
          fun y ↦ γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)
        let Mbig : ℝ := sSup (uγ '' closedBall x₀ (32 * √(N : ℝ) * R))
        let Msmall : ℝ := sSup (uγ '' closedBall x₀ R)
        (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀) ≤
          (C_W * (Mbig - Msmall + R ^ 2 * K₀ / lam)) ^ p₀ := by
  obtain ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_half, hWH⟩ := exists_weakHarnack_ball N hκ
  refine ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_half, ?_⟩
  intro lam Lam R K₀ x₀ γ a u hR hK₀ hγ ha hLam hu hsub
  set ρ : ℝ := 32 * √(N : ℝ)
  have hN_pos : 0 < N := NeZero.pos N
  have hsqN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN_pos)
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; nlinarith
  have hρR_pos : 0 < ρ * R := by positivity
  let uγ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)
  have huγ_cont : Continuous uγ := by
    have heq : uγ = fun y ↦ fderiv ℝ (fderiv ℝ u) y γ γ :=
      funext fun y ↦ (fderiv_fderiv_eq_dotProduct_hessianMatrix hu.contDiffAt γ γ).symm
    rw [heq]
    have hdf2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    exact (hdf2.clm_apply continuous_const).clm_apply continuous_const
  set Mbig : ℝ := sSup (uγ '' closedBall x₀ (ρ * R))
  set Msmall : ℝ := sSup (uγ '' closedBall x₀ R)
  have hbig_ne : (uγ '' closedBall x₀ (ρ * R)).Nonempty :=
    ⟨uγ x₀, x₀, mem_closedBall_self hρR_pos.le, rfl⟩
  have hbig_bdd : BddAbove (uγ '' closedBall x₀ (ρ * R)) :=
    ((isCompact_closedBall x₀ (ρ * R)).image huγ_cont).bddAbove
  have hsmall_ne : (uγ '' closedBall x₀ R).Nonempty :=
    ⟨uγ x₀, x₀, mem_closedBall_self hR.le, rfl⟩
  have hsmall_bdd : BddAbove (uγ '' closedBall x₀ R) :=
    ((isCompact_closedBall x₀ R).image huγ_cont).bddAbove
  have hbig_ge : ∀ y ∈ closedBall x₀ (ρ * R), uγ y ≤ Mbig := fun y hy ↦
    le_csSup hbig_bdd ⟨y, hy, rfl⟩
  -- For `n : ℕ`, let `h n = (n + 1)⁻¹`, `Mn = sup_{closedBall x₀ (ρR + h n)} uγ`.
  let hn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hhn_pos : ∀ n, 0 < hn n := fun n ↦ by positivity
  have hhn_le1 : ∀ n, hn n ≤ 1 := fun n ↦ by
    dsimp only [hn]; exact inv_le_one_of_one_le₀ (by linarith)
  have hhn_tend : Tendsto hn atTop (𝓝 0) := by
    simpa [hn, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let Mn : ℕ → ℝ := fun n ↦ sSup (uγ '' closedBall x₀ (ρ * R + hn n))
  let wn : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n y ↦ (u (y + hn n • γ) - 2 * u y + u (y - hn n • γ)) / (hn n) ^ 2
  have hMn_ge : ∀ n, ∀ y ∈ closedBall x₀ (ρ * R + hn n), uγ y ≤ Mn n := fun n y hy ↦
    le_csSup (((isCompact_closedBall x₀ (ρ * R + hn n)).image huγ_cont).bddAbove) ⟨y, hy, rfl⟩
  have hMn_tend : Tendsto Mn atTop (𝓝 Mbig) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc := (isCompact_closedBall x₀ (ρ * R + 1)).uniformContinuousOn_of_continuous
      huγ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhn_tend) (min δ 1) (lt_min hδ zero_lt_one)
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    have hhn_lt : hn n < δ := by
      have := hN₀ n hnN
      rw [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hMn_ge_big : Mbig ≤ Mn n := csSup_le_csSup
      (((isCompact_closedBall x₀ (ρ * R + hn n)).image huγ_cont).bddAbove) hbig_ne
      (image_mono (closedBall_subset_closedBall (by linarith [hhn_pos n])))
    have hMn_le_big : Mn n ≤ Mbig + ε / 2 := by
      refine csSup_le ⟨uγ x₀, x₀, mem_closedBall_self (by linarith [hhn_pos n]), rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      by_cases hz_in : z ∈ closedBall x₀ (ρ * R)
      · linarith [hbig_ge z hz_in]
      · have hdist_gt : ρ * R < ‖z - x₀‖ := by
          rw [mem_closedBall, dist_eq_norm, not_le] at hz_in
          exact hz_in
        have hnorm_pos : 0 < ‖z - x₀‖ := lt_trans hρR_pos hdist_gt
        have hdist_le : ‖z - x₀‖ ≤ ρ * R + hn n := by
          rwa [mem_closedBall, dist_eq_norm] at hz
        let z' : EuclideanSpace ℝ (Fin N) := x₀ + (ρ * R / ‖z - x₀‖) • (z - x₀)
        have hz'_mem : z' ∈ closedBall x₀ (ρ * R) := by
          rw [mem_closedBall, dist_eq_norm]
          have hsub : z' - x₀ = (ρ * R / ‖z - x₀‖) • (z - x₀) := by simp [z']
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hnorm_pos.ne']
        have hz_mem1 : z ∈ closedBall x₀ (ρ * R + 1) :=
          closedBall_subset_closedBall (by linarith [hhn_le1 n]) hz
        have hz'_mem1 : z' ∈ closedBall x₀ (ρ * R + 1) :=
          closedBall_subset_closedBall (by linarith) hz'_mem
        have hdist_zz' : dist z z' < δ := by
          rw [dist_eq_norm]
          have hsub : z - z' = (1 - ρ * R / ‖z - x₀‖) • (z - x₀) := by
            simp only [z', sub_smul, one_smul]
            abel
          have hcoeff_nn : 0 ≤ 1 - ρ * R / ‖z - x₀‖ := by
            rw [sub_nonneg, div_le_one hnorm_pos]
            exact hdist_gt.le
          rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul,
            div_mul_cancel₀ _ hnorm_pos.ne']
          linarith
        have huc_z := hδ_uc z hz_mem1 z' hz'_mem1 hdist_zz'
        rw [Real.dist_eq] at huc_z
        linarith [(abs_lt.mp huc_z).2, hbig_ge z' hz'_mem]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hMn_ge_big)]
    linarith
  have hwn_tend : ∀ y, Tendsto (fun n ↦ wn n y) atTop (𝓝 (uγ y)) := fun y ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp (huγ_cont.continuousAt (x := y)) ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhn_tend) δ hδ
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    obtain ⟨θ, hθ, hθeq⟩ := secondDiff_eq_hessian_quad hu y γ (hhn_pos n)
    rw [show wn n y = uγ (y + θ • γ) from hθeq]
    refine hδc ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
    have habs : |θ| < hn n := abs_lt.mpr hθ
    have h1 := hN₀ n hnN
    rw [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at h1
    linarith
  -- Step: for each `y ∈ ball x₀ R`, apply `hWH` to `Mn n - wn n` and pass to `n → ∞`.
  have hpoint : ∀ y ∈ ball x₀ R,
      (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀) ≤
        (C_W * (Mbig - uγ y + R ^ 2 * K₀ / lam)) ^ p₀ := by
    intro y hy
    have hstep : ∀ n : ℕ,
        (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mn n - wn n x) ^ p₀) ≤
          (C_W * ((Mn n - wn n y) + R ^ 2 * K₀ / lam)) ^ p₀ := fun n ↦ by
      have hwn_le : ∀ x ∈ closedBall x₀ (ρ * R), wn n x ≤ Mn n := fun x hx ↦ by
        obtain ⟨θ, hθ, hθeq⟩ := secondDiff_eq_hessian_quad hu x γ (hhn_pos n)
        rw [show wn n x = uγ (x + θ • γ) from hθeq]
        refine hMn_ge n (x + θ • γ) ?_
        rw [mem_closedBall] at hx ⊢
        calc dist (x + θ • γ) x₀ ≤ dist (x + θ • γ) x + dist x x₀ := dist_triangle _ _ _
          _ = |θ| + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
          _ ≤ hn n + ρ * R := by linarith [(abs_lt.mpr hθ).le]
          _ = ρ * R + hn n := add_comm _ _
      have hvn_cd : ContDiff ℝ 2 (fun x ↦ Mn n - wn n x) := by
        have h1 : ContDiff ℝ 2 (fun x ↦ u (x + hn n • γ)) :=
          hu.comp (contDiff_id.add contDiff_const)
        have h2 : ContDiff ℝ 2 (fun x ↦ u (x - hn n • γ)) :=
          hu.comp (contDiff_id.sub contDiff_const)
        exact contDiff_const.sub (((h1.sub (contDiff_const.mul hu)).add h2).div_const _)
      have hvn_super : ∀ x ∈ ball x₀ (ρ * R),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ (fun z ↦ Mn n - wn n z)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K₀ := fun x hx ↦ by
        have hderiv : fderiv ℝ (fderiv ℝ (fun z ↦ Mn n - wn n z)) x =
            -(fderiv ℝ (fderiv ℝ (wn n)) x) := by
          have heq : (fun z ↦ Mn n - wn n z) = (fun _ ↦ Mn n) + (-1 : ℝ) • wn n := by
            ext z; simp [sub_eq_add_neg]
          rw [heq]
          have hwn_cd : ContDiff ℝ 2 (wn n) := by
            have h1 : ContDiff ℝ 2 (fun z ↦ u (z + hn n • γ)) :=
              hu.comp (contDiff_id.add contDiff_const)
            have h2 : ContDiff ℝ 2 (fun z ↦ u (z - hn n • γ)) :=
              hu.comp (contDiff_id.sub contDiff_const)
            exact ((h1.sub (contDiff_const.mul hu)).add h2).div_const _
          have hd1 : fderiv ℝ ((fun _ ↦ Mn n) + (-1 : ℝ) • wn n) = (-1 : ℝ) • fderiv ℝ (wn n) := by
            ext z v
            rw [fderiv_add (differentiableAt_const _)
                ((hwn_cd.differentiable two_ne_zero z).const_smul _),
              fderiv_const_apply, zero_add, fderiv_const_smul (hwn_cd.differentiable two_ne_zero z)]
            rfl
          rw [hd1, fderiv_const_smul ((hwn_cd.contDiffAt.fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero), neg_one_smul]
        rw [hderiv]
        simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
        linarith [hsub (hn n) (hhn_pos n) x hx]
      exact hWH hR (sub_nonneg.mpr (hwn_le y (ball_subset_closedBall (ball_subset_ball
          (by nlinarith) hy)))) hK₀ (ha.mono_set (subset_univ _)) hLam
        hvn_cd.continuous.continuousOn hvn_cd.contDiffOn
        (fun x hx ↦ sub_nonneg.mpr (hwn_le x hx)) hvn_super ⟨y, hy, le_rfl⟩
    -- Pass to the limit `n → ∞` via dominated convergence on `ball x₀ R`.
    obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (ρ * R + 1)).exists_bound_of_continuousOn
      huγ_cont.continuousOn
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _)
      (hB x₀ (mem_closedBall_self (by linarith)))
    have hbound_dom : ∀ n, ∀ x ∈ ball x₀ R, ‖(Mn n - wn n x) ^ p₀‖ ≤ (2 * B) ^ p₀ := fun n x hx ↦ by
      have hx_big : x ∈ closedBall x₀ (ρ * R) :=
        ball_subset_closedBall (ball_subset_ball (by nlinarith) hx)
      obtain ⟨θ, hθ, hθeq⟩ := secondDiff_eq_hessian_quad hu x γ (hhn_pos n)
      have hθ_mem : x + θ • γ ∈ closedBall x₀ (ρ * R + 1) := by
        rw [mem_closedBall] at hx_big ⊢
        calc dist (x + θ • γ) x₀ ≤ dist (x + θ • γ) x + dist x x₀ := dist_triangle _ _ _
          _ = |θ| + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
          _ ≤ hn n + ρ * R := by linarith [(abs_lt.mpr hθ).le]
          _ ≤ ρ * R + 1 := by linarith [hhn_le1 n]
      have hwn_abs : |wn n x| ≤ B := by
        rw [show wn n x = uγ (x + θ • γ) from hθeq]
        simpa [Real.norm_eq_abs] using hB _ hθ_mem
      have hMn_le_B : Mn n ≤ B := csSup_le
        ⟨uγ x₀, x₀, mem_closedBall_self (by linarith [hhn_pos n]), rfl⟩ fun r hr ↦ by
          rcases hr with ⟨z, hz, rfl⟩
          have hz1 : z ∈ closedBall x₀ (ρ * R + 1) :=
            closedBall_subset_closedBall (by linarith [hhn_le1 n]) hz
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB z hz1)
      have hwn_le_Mn : wn n x ≤ Mn n := by
        rw [show wn n x = uγ (x + θ • γ) from hθeq]
        refine hMn_ge n _ ?_
        rw [mem_closedBall] at hx_big ⊢
        calc dist (x + θ • γ) x₀ ≤ dist (x + θ • γ) x + dist x x₀ := dist_triangle _ _ _
          _ = |θ| + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
          _ ≤ ρ * R + hn n := by linarith [(abs_lt.mpr hθ).le]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hwn_le_Mn) _)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr hwn_le_Mn)
        (by linarith [(abs_le.mp hwn_abs).1]) hp₀_pos.le
    have hlhs_tend : Tendsto (fun n ↦ (volume (ball x₀ R)).toReal⁻¹ *
        ∫ x in ball x₀ R, (Mn n - wn n x) ^ p₀) atTop
        (𝓝 ((volume (ball x₀ R)).toReal⁻¹ * ∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀)) := by
      refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ p₀) ?_
        (integrableOn_const measure_ball_lt_top.ne) ?_ ?_
      · intro n
        have hwn_cont : Continuous (wn n) := by
          have h1 : Continuous (fun x ↦ u (x + hn n • γ)) :=
            hu.continuous.comp (continuous_id.add continuous_const)
          have h2 : Continuous (fun x ↦ u (x - hn n • γ)) :=
            hu.continuous.comp (continuous_id.sub continuous_const)
          exact ((h1.sub (continuous_const.mul hu.continuous)).add h2).div_const _
        exact ((Real.continuous_rpow_const hp₀_pos.le).comp
          (continuous_const.sub hwn_cont)).aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hbound_dom n x hx
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x _
        exact (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp
          (hMn_tend.sub (hwn_tend x))
    have hrhs_tend : Tendsto (fun n ↦ (C_W * ((Mn n - wn n y) + R ^ 2 * K₀ / lam)) ^ p₀) atTop
        (𝓝 ((C_W * (Mbig - uγ y + R ^ 2 * K₀ / lam)) ^ p₀)) :=
      (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((hMn_tend.sub (hwn_tend y)).add tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep)
  -- Take `y ∈ ball x₀ R` approaching a maximizer of `uγ` on `closedBall x₀ R`.
  obtain ⟨yMax, hyMax_mem, hyMax_is⟩ :=
    (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩ huγ_cont.continuousOn
  have hMsmall_eq : Msmall = uγ yMax := le_antisymm
    (csSup_le hsmall_ne fun r ⟨z, hz, hr⟩ ↦ hr ▸ isMaxOn_iff.mp hyMax_is z hz)
    (le_csSup hsmall_bdd ⟨yMax, hyMax_mem, rfl⟩)
  let yn : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun n ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (yMax - x₀)
  have hyn_mem : ∀ n, yn n ∈ ball x₀ R := fun n ↦ by
    rw [mem_ball, dist_eq_norm]
    have hsub : yn n - x₀ = (1 - ((n : ℝ) + 2)⁻¹) • (yMax - x₀) := by simp [yn]
    have hcoeff_pos : 0 < 1 - ((n : ℝ) + 2)⁻¹ := by
      have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hcoeff_lt : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
    have hyMax_le : ‖yMax - x₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hyMax_mem
    nlinarith
  have hyn_tend : Tendsto yn atTop (𝓝 yMax) := by
    have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_div,
          show (1 : ℝ) + 1 = 2 by norm_num] using h.comp (tendsto_add_atTop_nat 1))
    have h1 := (tendsto_const_nhds (x := x₀)).add
      (hc.smul (tendsto_const_nhds (x := yMax - x₀)))
    simpa [yn] using h1
  have hrhs_tend : Tendsto (fun n ↦ (C_W * (Mbig - uγ (yn n) + R ^ 2 * K₀ / lam)) ^ p₀) atTop
      (𝓝 ((C_W * (Mbig - Msmall + R ^ 2 * K₀ / lam)) ^ p₀)) := by
    rw [hMsmall_eq]
    exact (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub
        (huγ_cont.continuousAt.tendsto.comp hyn_tend)).add tendsto_const_nhds))
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ hpoint (yn n) (hyn_mem n))

end SecondDiffWeakHarnack

end TauCeti.PDE
