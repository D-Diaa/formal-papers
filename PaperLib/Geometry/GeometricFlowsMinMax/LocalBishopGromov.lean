/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.GeometricFlowsMinMax.GeodesicInterpolation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Local-Ball Bishop–Gromov Radial Area and Volume Comparison

Establishes local-ball Bishop–Gromov radial area comparison, ball volume upper bounds, and
quantitative volume doubling on complete boundaryless smooth Riemannian manifolds `(M, g)` of
dimension `n ≥ 2` assuming a nonpositive Ricci lower bound `Ric ≥ -(n - 1) κ g` (`κ ≥ 0`) **only
on a geodesic ball** `Metric.ball p R₀` (`R₀ > 0`) rather than globally on `M`.

## Mathematical overview

1. **Local-ball Jacobi–Riccati comparison**: Along a unit-speed geodesic `γ(r) = exp_p(r v)` up to
   `t < R₀` before the cut time `cutTime I M p v`, choosing `r'₁ > t` with `dist p (γ r'₁) = r'₁`
   and setting `r' := (t + min r'₁ R₀) / 2` ensures `t < r' < R₀` and `dist p (γ s) = s ≤ r' < R₀`
   for all `s ∈ [0, r']`. Hence `γ([0, r']) ⊆ Metric.ball p R₀`, so the local Ricci lower bound
   applies at every point of `γ([0, r'])`.
2. **Volume ratio monotonicity and quantitative doubling**: Because `K ≤ 0`, the constant-curvature
   model radius satisfies `modelBallRadius K ρ = ρ` for all `ρ ≥ 0`, requiring zero global Myers
   cut-time input. Integrating the open-interval Gromov cross-product inequality over
   `Ioc 0 r × Ioo r R` ensures `y < R ≤ R₀` everywhere inside the integral even at `R = R₀`,
   yielding `Vol(B(p, R)) / V_K(R) ≤ Vol(B(p, r)) / V_K(r)` and explicit exponential-polynomial
   doubling for `0 < r ≤ R ≤ R₀`.

## Main declarations

- `TauCeti.Manifold.antitoneOn_radialAreaDensity_div_modelSine_pow_of_ball`
- `TauCeti.Manifold.radialAreaDensity_le_modelSine_pow_of_ball`
- `TauCeti.Manifold.riemannianVolume_ball_le_modelBallVolume_of_ball`
- `TauCeti.Manifold.riemannianVolume_ball_div_modelBallVolume_antitoneOn_of_ball`
- `TauCeti.Manifold.riemannianVolume_ball_doubling_of_ball`
- `TauCeti.Manifold.riemannianVolume_ball_doubling_neg_of_ball`
- `TauCeti.Manifold.localBishopGromov_euclideanSpace_witness`
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Model-Space Hyperbolic Volume Ratio Bounds -/

section ModelBounds

private theorem self_le_sinh_of_nonneg' {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t - t
  have hf_d : ∀ t, HasDerivAt f (Real.cosh t - 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf_d t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ by
      rw [(hf_d t).deriv]
      nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t, sq_nonneg (Real.sinh t)]
  have h0 : f 0 ≤ f x := hmono self_mem_Ici hx hx
  dsimp only [f] at h0; simp only [Real.sinh_zero, sub_zero] at h0; linarith

private theorem sinh_le_mul_exp' {x : ℝ} : Real.sinh x ≤ x * Real.exp x := by
  rw [Real.sinh_eq]
  have h2 := mul_le_mul_of_nonneg_right
    (show 1 - 2 * x ≤ Real.exp (-2 * x) by linarith [Real.add_one_le_exp (-2 * x)])
    (Real.exp_pos x).le
  rw [← Real.exp_add, show -2 * x + x = -x by ring] at h2; linarith

private theorem self_le_modelSine_neg' {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    r ≤ modelSine (-κ) r := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκpos
    rw [modelSine_of_neg (neg_lt_zero.mpr hκpos), neg_neg, le_div_iff₀ hsq, mul_comm]
    exact self_le_sinh_of_nonneg' (mul_nonneg hsq.le hr)

private theorem modelSine_neg_le_mul_exp' {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) :
    modelSine (-κ) r ≤ r * Real.exp (Real.sqrt κ * r) := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκpos
    rw [modelSine_of_neg (neg_lt_zero.mpr hκpos), neg_neg, div_le_iff₀ hsq]
    linarith [sinh_le_mul_exp' (x := Real.sqrt κ * r)]

private theorem modelBallVolume_neg_div_le' {n : ℕ} (hn : 1 ≤ n) {κ r R : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 < r) (hrR : r ≤ R) :
    modelBallVolume n (-κ) R / modelBallVolume n (-κ) r ≤
      (R / r) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have hK : -κ ≤ 0 := neg_nonpos.mpr hκ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
  have hpow_int : ∀ ρ : ℝ, 0 ≤ ρ →
      ∫ t in (0 : ℝ)..ρ, t ^ (n - 1) = ρ ^ n / (n : ℝ) := fun ρ _ ↦ by
    rw [integral_pow, hn1, zero_pow (by omega), sub_zero, hn_cast]
  have hlow : r ^ n / (n : ℝ) ≤ ∫ t in (0 : ℝ)..r, (modelSine (-κ) t) ^ (n - 1) := by
    rw [← hpow_int r hr.le]
    exact intervalIntegral.integral_mono_on hr.le
      ((continuous_pow (n - 1)).intervalIntegrable 0 r)
      (((continuous_modelSine (-κ)).pow (n - 1)).intervalIntegrable 0 r)
      fun t ht ↦ pow_le_pow_left₀ ht.1 (self_le_modelSine_neg' hκ ht.1) _
  have hup : ∫ t in (0 : ℝ)..R, (modelSine (-κ) t) ^ (n - 1) ≤
      (R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
    have hmul : ∫ t in (0 : ℝ)..R,
        t ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) =
        (R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
      rw [intervalIntegral.integral_mul_const, hpow_int R hR]
    rw [← hmul]
    refine intervalIntegral.integral_mono_on hR
      (((continuous_modelSine (-κ)).pow (n - 1)).intervalIntegrable 0 R)
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 R)
      fun t ht ↦ ?_
    have hle : modelSine (-κ) t ≤ t * Real.exp (Real.sqrt κ * R) :=
      (modelSine_neg_le_mul_exp' hκ t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg κ))) ht.1)
    calc (modelSine (-κ) t) ^ (n - 1)
        ≤ (t * Real.exp (Real.sqrt κ * R)) ^ (n - 1) :=
          pow_le_pow_left₀ (ht.1.trans (self_le_modelSine_neg' hκ ht.1)) hle _
      _ = t ^ (n - 1) * (Real.exp (Real.sqrt κ * R)) ^ (n - 1) := mul_pow _ _ _
      _ = t ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
          congr 1; rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hrn_pos : 0 < r ^ n / (n : ℝ) := div_pos (pow_pos hr n) (by exact_mod_cast hn)
  have hus_pos : 0 < unitSphereVolume n := unitSphereVolume_pos hn
  rw [modelBallVolume_def, modelBallVolume_def, modelBallRadius_of_nonpos hK hR,
    modelBallRadius_of_nonpos hK hr.le, mul_div_mul_left _ _ hus_pos.ne']
  calc (∫ t in (0 : ℝ)..R, (modelSine (-κ) t) ^ (n - 1)) /
        (∫ t in (0 : ℝ)..r, (modelSine (-κ) t) ^ (n - 1))
      ≤ ((R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)) /
          (r ^ n / (n : ℝ)) :=
        div_le_div₀ (mul_nonneg (div_nonneg (pow_nonneg hR n) (Nat.cast_nonneg n))
          (Real.exp_pos _).le) hup hrn_pos hlow
    _ = (R / r) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
        rw [div_pow]; field_simp [hn0, hr.ne']

end ModelBounds

/-! ### 2. Local-Ball Jacobi–Riccati Comparison and Bishop–Gromov Volume Doubling -/

section LocalBallBishopGromov

open scoped Matrix.Norms.Operator

private def matTraceCLM' {m : ℕ} : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap

private def matTransposeCLM' {m : ℕ} :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
     map_smul' := fun c M ↦ Matrix.transpose_smul c M } :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearMap

private theorem matrix_eq_sum_single' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.single, Matrix.sum_apply, ite_and]

private theorem hasDerivWithinAt_matrix' {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (B t i j) s t) :
    HasDerivWithinAt A (B t) s t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single' _, matrix_eq_sum_single' (B t)]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem hasDerivAt_matrix' {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t) : HasDerivAt A (B t) t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single' _, matrix_eq_sum_single' (B t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem continuousOn_matrix' {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun r ↦ A r i j) s) : ContinuousOn A s :=
  (LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin m → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ))).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)

private theorem matrix_inv_eq_ringInverse' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M.det
  · obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
    rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)
  · rw [Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mp h)]
    exact Matrix.nonsing_inv_apply_not_isUnit M h

private theorem trace_sq_ge_sq_trace_div' {m : ℕ} (hm : 1 ≤ m) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ = U) : (U.trace) ^ 2 / (m : ℝ) ≤ (U * U).trace := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htr : (U * U).trace = ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : U j i = U i j := congrFun (congrFun hU i) j
    rw [hji, sq]
  have hdiag : ∑ i : Fin m, (U i i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ (U i j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs : (∑ i : Fin m, U i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (U i i) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ U i i)
  rw [htr, div_le_iff₀ hm_pos, mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag hm_pos.le)

private theorem antitoneOn_det_div_modelSine_pow_of_matrix_jacobi' {m : ℕ} (hm : 1 ≤ m) {K T : ℝ}
    (hT : 0 < T) (hbound : 0 < K → T < Real.pi / Real.sqrt K)
    {A B R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (B t) (Icc 0 T) t)
    (hAd_o : ∀ t ∈ Ioc 0 T, HasDerivAt A (B t) t) (hBc : ContinuousOn B (Icc 0 T))
    (hBd : ∀ t ∈ Ioc 0 T, HasDerivAt B (-(R t * A t)) t)
    (hW : ∀ t ∈ Ioc 0 T, (A t)ᵀ * B t = (B t)ᵀ * A t)
    (hRtr : ∀ t ∈ Ioc 0 T, (m : ℝ) * K ≤ (R t).trace)
    (hA0 : A 0 = 0) (hB0 : B 0 = 1) (hdet : ∀ t ∈ Ioc 0 T, (A t).det ≠ 0) :
    AntitoneOn (fun t ↦ (A t).det / (modelSine K t) ^ m) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hAc : ContinuousOn A (Icc 0 T) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • A t) (𝓝[>] 0) (𝓝 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp (hAd 0 (left_mem_Icc.mpr hT.le))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun x hx ↦
        ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩))
    rw [hB0] at h1; exact h1.congr fun t ↦ by simp [slope_def_module, hA0]
  have hdet_pos : ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
    have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t).det) (𝓝[>] 0) (𝓝 1) := by
      rw [← Matrix.det_one (n := Fin m) (R := ℝ)]
      exact (Matrix.differentiable_det.continuous.tendsto 1).comp hslope
    obtain ⟨ε, hεpos, hεI⟩ := ((h1.eventually (Ioi_mem_nhds zero_lt_one)).and
      (Ioc_mem_nhdsGT hT)).exists
    have hAε : 0 < (A ε).det := by
      change 0 < (ε⁻¹ • A ε).det at hεpos; rw [Matrix.det_smul, Fintype.card_fin] at hεpos
      exact pos_of_mul_pos_right hεpos (pow_nonneg (inv_nonneg.mpr hεI.1.le) m)
    intro t ht; by_contra hle; push Not at hle
    have hu : uIcc t ε ⊆ Ioc 0 T := fun x hx ↦
      ⟨(lt_min ht.1 hεI.1).trans_le hx.1, hx.2.trans (max_le ht.2 hεI.2)⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc
      (Matrix.differentiable_det.continuous.comp_continuousOn
        (hAc.mono (hu.trans Ioc_subset_Icc_self)))
      (Icc_subset_uIcc ⟨(lt_of_le_of_ne hle (hdet t ht)).le, hAε.le⟩)
    exact hdet c (hu hc) hc0
  let U : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ B t * (A t)⁻¹
  have hUsymm : ∀ t ∈ Ioc 0 T, (U t)ᵀ = U t := fun t ht ↦ by
    have hinv : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht))
    have h1 := congrArg (fun M ↦ ((A t)⁻¹)ᵀ * M * (A t)⁻¹) (hW t ht)
    rw [← Matrix.mul_assoc ((A t)⁻¹)ᵀ,
      show ((A t)⁻¹)ᵀ * (A t)ᵀ = 1 by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one],
      Matrix.one_mul, Matrix.mul_assoc ((A t)⁻¹)ᵀ, Matrix.mul_assoc (B t)ᵀ, hinv,
      Matrix.mul_one] at h1
    rw [Matrix.transpose_mul]; exact h1.symm
  have hUd : ∀ t ∈ Ioc 0 T, HasDerivAt U (-R t - U t * U t) t := fun t ht ↦ by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr (hdet t ht))
    have hinv_d : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * B t * (A t)⁻¹) t := by
      simp_rw [matrix_inv_eq_ringInverse']
      refine ((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t
        (hAd_o t ht)).congr_deriv ?_
      change -((↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * B t * (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)) =
        -(Ring.inverse (A t)) * B t * Ring.inverse (A t)
      rw [← hu, Ring.inverse_unit, neg_mul, neg_mul]
    refine ((hBd t ht).mul hinv_d).congr_deriv ?_
    simp only [U, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)), Matrix.mul_one]; abel
  let h : ℝ → ℝ := fun t ↦ (U t).trace / (m : ℝ)
  have hh_d : ∀ r ∈ Ioc 0 T, HasDerivAt h (((-R r - U r * U r).trace) / (m : ℝ)) r := fun r hr ↦
    (matTraceCLM'.hasFDerivAt.comp_hasDerivAt r (hUd r hr)).div_const (m : ℝ)
  have hle_cot : ∀ t ∈ Ioc 0 T, h t ≤ modelCotangent K t := fun t ht ↦
    le_modelCotangent_of_riccati_le hbound
      (fun r hr ↦ by rw [(hh_d r hr).deriv]; exact hh_d r hr)
      (fun r hr ↦ by
        rw [(hh_d r hr).deriv]
        have htr : (-R r - U r * U r).trace = -(R r).trace - (U r * U r).trace := by
          simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have h1 := hRtr r hr; have h2 := trace_sq_ge_sq_trace_div' hm (hUsymm r hr)
        change ((-R r - U r * U r).trace) / (m : ℝ) ≤ -((U r).trace / (m : ℝ)) ^ 2 - K
        rw [htr, div_pow, div_le_iff₀ hm_pos]; field_simp [hm_pos.ne'] at h2 ⊢; nlinarith)
      (by
        have htU : Tendsto (fun r : ℝ ↦ r • U r) (𝓝[>] 0) (𝓝 1) := by
          have hB_t : Tendsto B (𝓝[>] 0) (𝓝 1) := by
            simpa [hB0] using (hBc 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
              (nhdsWithin_le_iff.mpr
                (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
          have hinv1 : ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) 1 := by
            simp_rw [show (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) = Ring.inverse from
              funext matrix_inv_eq_ringInverse']
            exact NormedRing.inverse_continuousAt (1 : (Matrix (Fin m) (Fin m) ℝ)ˣ)
          refine (by simpa [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) ℝ))]
            using hB_t.mul (hinv1.tendsto.comp hslope) :
            Tendsto (fun r : ℝ ↦ B r * (r⁻¹ • A r)⁻¹) (𝓝[>] 0) (𝓝 1)).congr' ?_
          filter_upwards [Ioc_mem_nhdsGT hT] with r hr
          simp [U, Matrix.inv_eq_right_inv (show (r⁻¹ • A r) * (r • (A r)⁻¹) = 1 by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet r hr))])]
        have hth : Tendsto (fun r : ℝ ↦ r * h r) (𝓝[>] 0) (𝓝 1) := by
          have htr := ((matTraceCLM'.continuous.tendsto 1).comp htU).div_const (m : ℝ)
          rw [show matTraceCLM' (1 : Matrix (Fin m) (Fin m) ℝ) / (m : ℝ) = 1 by
            simp [matTraceCLM', Matrix.trace, Matrix.diag, div_self hm_pos.ne']] at htr
          exact htr.congr fun r ↦ by
            simp [h, matTraceCLM', Matrix.trace, Matrix.diag, mul_div_assoc]
        simpa using (((((tendsto_modelSine_div_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow 2).mul
          (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)).mul
          (hth.sub ((tendsto_mul_modelCotangent_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          change (modelSine K r / r) ^ 2 * r * (r * h r - r * modelCotangent K r) =
            (modelSine K r) ^ 2 * (h r - modelCotangent K r)
          field_simp [hr.ne'])) t ht
  have hs_pos : ∀ t ∈ Ioc 0 T, 0 < modelSine K t := fun t ht ↦
    modelSine_pos ht.1 fun hK ↦ ht.2.trans_lt (hbound hK)
  let ψ : ℝ → ℝ := fun t ↦ (A t).det / (modelSine K t) ^ m
  have hψ_d : ∀ t ∈ Ioc 0 T, HasDerivAt ψ (((A t).det * ((m : ℝ) * h t) * (modelSine K t) ^ m -
        (A t).det * ((m : ℝ) * (modelSine K t) ^ (m - 1) * modelCosine K t)) /
        ((modelSine K t) ^ m) ^ 2) t := fun t ht ↦
    (((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr (hdet t ht))).comp_hasDerivAt t
      (hAd_o t ht)).congr_deriv (by
        change (A t).det * ((A t)⁻¹ * B t).trace = _
        rw [Matrix.trace_mul_comm (A t)⁻¹ (B t)]; dsimp only [h, U]
        rw [mul_div_cancel₀ _ hm_pos.ne'])).div
      ((hasDerivAt_modelSine K t).pow m) (pow_ne_zero m (hs_pos t ht).ne')
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_, hdet_pos⟩
  have htI : t ∈ Ioc 0 T := interior_subset ht
  rw [(hψ_d t htI).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hsm : (modelSine K t) ^ m = (modelSine K t) ^ (m - 1) * modelSine K t := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hsub : h t * modelSine K t - modelCosine K t ≤ 0 := by
    have hmul : h t * modelSine K t ≤ (modelCosine K t / modelSine K t) * modelSine K t :=
      mul_le_mul_of_nonneg_right (hle_cot t htI) (hs_pos t htI).le
    rw [div_mul_cancel₀ _ (hs_pos t htI).ne'] at hmul; linarith
  have hfac : (A t).det * ((m : ℝ) * h t) * (modelSine K t) ^ m -
      (A t).det * ((m : ℝ) * (modelSine K t) ^ (m - 1) * modelCosine K t) =
      (A t).det * (m : ℝ) * (modelSine K t) ^ (m - 1) *
        (h t * modelSine K t - modelCosine K t) := by rw [hsm]; ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hdet_pos t htI).le hm_pos.le) (pow_nonneg (hs_pos t htI).le _)) hsub

section CompleteRiemannian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private def expDerivLin' (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private def tangentCastEquiv' {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem tangentCastEquiv'_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tangentCastEquiv' (I := I) hq u = u := by subst hq; rfl

private theorem radialAreaDensity_eq_abs_det_frame' {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p)) (hbp_none : bp none = v)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • bp (some j)))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp none = 0) :
    radialAreaDensity I M p v r =
      |(Matrix.of fun i j : Fin m ↦
        (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp (some i)).det| := by
  subst hγ_def
  have hr'_nn : 0 ≤ r' := hr0.le.trans hrr'
  have hrI : r ∈ Icc 0 r' := ⟨hr0.le, hrr'⟩
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    expDerivLin' (I := I) p (r • v)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦
    (frameCoord hγ hr'_nn bFull (J j) r).ofLp (some i)
  have hTJ : ∀ l : Fin m, T (bp (some l)) = r⁻¹ • J l r := fun l ↦ by
    rw [hJ_def l r]
    change T (bp (some l)) = r⁻¹ • T (r • bp (some l))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hrv : ⟪T (bp none), T (bp none)⟫_ℝ = 1 := by
    rw [hbp_none]
    exact inner_mfderiv_riemannianExp_unit_radial (by rw [hexp_univ]; exact mem_univ _) hv
  have hgauss : ∀ j : Fin m, ⟪T (bp none), T (bp (some j))⟫_ℝ = 0 := fun j ↦ by
    rw [hbp_none, hTJ j, real_inner_smul_right, hJ_def j r]
    have h0 : ⟪bp none, bp (some j)⟫_ℝ = 0 := bp.orthonormal.2 (Option.some_ne_none j).symm
    rw [hbp_none] at h0
    have ha : ⟪T v, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
        (r • bp (some j))⟫_ℝ = 0 :=
      inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; exact mem_univ _) h0
    rw [ha, mul_zero]
  let G : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    Matrix.of fun k l ↦ match k, l with
      | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
      | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j
  have hG : Matrix.gram ℝ (fun k ↦ T (bp k)) = G := by
    ext k l; simp only [Matrix.gram_apply, G, Matrix.of_apply]
    cases k with
    | none => cases l with | none => exact hrv | some j => exact hgauss j
    | some i => cases l with
      | none => rw [real_inner_comm]; exact hgauss i
      | some j =>
        rw [hTJ i, hTJ j, real_inner_smul_left, real_inner_smul_right,
          ← inner_frameCoord hγ hr'_nn bFull (J i) (J j) hrI,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [hJ_orth i, hJ_orth j, star_trivial, mul_zero, zero_add,
          Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblock_det : G.det = (r⁻¹ ^ 2) ^ m * A.det ^ 2 := by
    let eOpt : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    rw [← Matrix.det_reindex_self eOpt.symm G, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eOpt,
      finSuccEquiv_zero, finSuccEquiv_succ, Fin.val_zero, pow_zero, one_mul, G,
      Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      Fin.succAbove_zero]
    have hsub : ((Matrix.of fun k l ↦ match k, l with
        | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
        | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j).submatrix
        (finSuccEquiv m) (finSuccEquiv m)).submatrix Fin.succ Fin.succ =
        (r⁻¹ ^ 2) • (Aᵀ * A) := by ext i j; simp [sq, mul_assoc]
    rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ fun k ↦ T (bp k)).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bp
  have hsq : (radialAreaDensity I M p v r) ^ 2 = (|A.det|) ^ 2 := by
    rw [radialAreaDensity_def, ← hm, mul_pow]
    change (r ^ m) ^ 2 * T.normDet ^ 2 = |A.det| ^ 2
    rw [hsq_T, hG, hblock_det, sq_abs, ← mul_assoc, ← pow_mul, mul_comm m 2, pow_mul,
      ← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_pow, one_mul]
  exact (sq_eq_sq₀ (radialAreaDensity_nonneg p v hr0.le) (abs_nonneg _)).mp hsq

private theorem curveVelocityWithin_riemannianExp_ray' (p : M) (v : TangentSpace I p)
    {r' : ℝ} (hr' : 0 < r') {r : ℝ} (hr : r ∈ Icc 0 r') :
    curveVelocityWithin I (fun x : ℝ ↦ riemannianExp I M p (x • v)) (Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      (by rw [hexp_univ]; exact univ_mem)).mdifferentiableAt (by simp)
  have hcomp := hexp_d.hasMFDerivAt.comp r hray
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin
    (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _
  rw [one_smul]

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem ricci_trace_le_frameCurvMat_trace_of_mem {m : ℕ}
    (hm : m = Module.finrank ℝ E - 1) (hdim : 2 ≤ Module.finrank ℝ E) {K r' r : ℝ}
    (hr' : 0 < r') (hr : r ∈ Icc 0 r') {S : Set M}
    (hRic : ∀ x ∈ S, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 r')) (hγr : γ r ∈ S)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (hb_none : bFull none = curveVelocityWithin I γ (Icc 0 r') 0) :
    (m : ℝ) * K ≤
      (Matrix.of fun i j : Fin m ↦
        frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace := by
  let b_r := bFull.map (geodesicParallelEquiv hγ hr'.le hr)
  have hbr_none : b_r none = curveVelocityWithin I γ (Icc 0 r') r := by
    simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hb_none]
    exact geodesicParallelSection_curveVelocityWithin hγ hr'.le hr
  have htr : (Matrix.of fun i j : Fin m ↦
      frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace =
      (leviCivitaConnection I M).ricciTensor (γ r) (curveVelocityWithin I γ (Icc 0 r') r)
        (curveVelocityWithin I γ (Icc 0 r') r) := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ r) b_r _ _,
      Fintype.sum_option, hbr_none, (leviCivitaConnection I M).curvatureTensor_self,
      LinearMap.zero_apply, inner_zero_right, zero_add, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.of_apply, frameCurvMat_apply, b_r,
      OrthonormalBasis.map_apply, geodesicParallelEquiv_apply]
    exact real_inner_comm _ _
  rw [htr]
  have hvel_norm : ‖curveVelocityWithin I γ (Icc 0 r') r‖ = 1 := by
    rw [← hbr_none]; exact b_r.orthonormal.1 none
  have hric_r := hRic (γ r) hγr (curveVelocityWithin I γ (Icc 0 r') r)
  rw [hvel_norm, one_pow, mul_one,
    show ((Module.finrank ℝ E : ℝ) - 1) = (m : ℝ) by
      rw [hm, Nat.cast_sub (by omega), Nat.cast_one]] at hric_r
  exact hric_r

private theorem frame_jacobi_det_ne_zero' {m : ℕ} {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r < r')
    (hmin : dist p (riemannianExp I M p (r' • v)) = r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (w : Fin m → TangentSpace I p) (hw_linind : LinearIndependent ℝ w)
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w j))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp none = 0) :
    (Matrix.of fun i j : Fin m ↦
      (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp (some i)).det ≠ 0 := by
  subst hγ_def; have hr'_pos : 0 < r' := hr0.trans hrr'; intro hdet0
  obtain ⟨c, hc_ne, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hsumJ : ∑ j : Fin m, c j • J j r = 0 := by
    have hcoord0 : ∀ k : Option (Fin m), (frameCoord hγ hr'_pos.le bFull
        (fun s ↦ ∑ j : Fin m, c j • J j s) r).ofLp k = 0 := fun k ↦ by
      simp only [frameCoord_apply, inner_sum, real_inner_smul_right]
      cases k with
      | none =>
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 := hJ_orth j; simp only [frameCoord_apply] at h0; rw [h0, mul_zero]
      | some i =>
        simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, frameCoord_apply, mul_comm] using
          congrFun hAc i
    rw [← sum_frameCoord hγ hr'_pos.le bFull (fun s ↦ ∑ j : Fin m, c j • J j s)
      ⟨hr0.le, hrr'.le⟩]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoord0 k, zero_smul]
  let w' : Fin m → TangentSpace 𝓘(ℝ, TangentSpace I p) (r • v) := w
  have hlin : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
      (∑ j : Fin m, (c j * r) • w' j) = 0 := by
    rw [map_sum]; convert hsumJ using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hJ_def j r, mul_smul, map_smul]; rfl
  have hker := (injective_iff_map_eq_zero _).mp
    (injective_mfderiv_riemannianExp_of_lt_minimizing hv hr0 hrr' hmin) _ hlin
  exact hc_ne (funext fun j ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hw_linind
    (fun j ↦ c j * r) hker j)).resolve_right hr0.ne')

/-- **Local-ball Bishop–Gromov radial area comparison**: on a complete boundaryless smooth
Riemannian manifold of dimension `n ≥ 2`, if `K ≤ 0` and `Ric ≥ (n - 1) K g` holds **only on**
`Metric.ball p R₀` (`R₀ > 0`), then `r ↦ 𝒜_p(v, r) / s_K(r)^(n - 1)` is nonincreasing on
`{r : ℝ | 0 < r ∧ r < R₀ ∧ ENNReal.ofReal r < cutTime I M p v}`. -/
theorem antitoneOn_radialAreaDensity_div_modelSine_pow_of_ball (hdim : 2 ≤ Module.finrank ℝ E)
    {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    AntitoneOn
      (fun r ↦ radialAreaDensity I M p v r / (modelSine K r) ^ (Module.finrank ℝ E - 1))
      {r : ℝ | 0 < r ∧ r < R₀ ∧ ENNReal.ofReal r < cutTime I M p v} := by
  intro s hs t ht hst
  obtain ⟨r'₁, htr'₁, hmin₁⟩ := exists_gt_dist_eq_of_lt_cutTime ht.1.le ht.2.2
  let r' : ℝ := (t + min r'₁ R₀) / 2
  have htr' : t < r' := by dsimp only [r']; linarith [lt_min htr'₁ ht.2.1]
  have hr'R₀ : r' < R₀ := by dsimp only [r']; linarith [min_le_right r'₁ R₀, ht.2.1]
  have hr'₁_pos : 0 < r'₁ := ht.1.trans htr'₁
  have hr'_le_₁ : r' ≤ r'₁ := by dsimp only [r']; linarith [min_le_left r'₁ R₀, htr'₁]
  have hr'_pos : 0 < r' := ht.1.trans htr'
  have hmin₁_norm : dist p (riemannianExp I M p (r'₁ • v)) = ‖r'₁ • v‖ := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr'₁_pos.le, hmin₁]
  have hmin : dist p (riemannianExp I M p (r' • v)) = r' := by
    have hsub := dist_riemannianExp_smul_eq_norm hmin₁_norm
      (t := r' / r'₁) ⟨div_nonneg hr'_pos.le hr'₁_pos.le, (div_le_one hr'₁_pos).mpr hr'_le_₁⟩
    rw [smul_smul, div_mul_cancel₀ r' hr'₁_pos.ne', norm_smul, hv, mul_one,
      Real.norm_of_nonneg hr'_pos.le] at hsub
    exact hsub
  have hbound : 0 < K → t < Real.pi / Real.sqrt K := fun hKp ↦ absurd hKp (not_lt.mpr hK)
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  let m : ℕ := Module.finrank ℝ E - 1; have hm : 1 ≤ m := by omega
  let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
  have hγ_ball : ∀ r ∈ Icc 0 r', γ r ∈ Metric.ball p R₀ := fun r hr ↦ by
    rw [Metric.mem_ball, dist_comm]
    have hmin_norm : dist p (riemannianExp I M p (r' • v)) = ‖r' • v‖ := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr'_pos.le, hmin]
    have hd := dist_riemannianExp_smul_eq_norm hmin_norm
      (t := r / r') ⟨div_nonneg hr.1 hr'_pos.le, (div_le_one hr'_pos).mpr hr.2⟩
    rw [smul_smul, div_mul_cancel₀ r hr'_pos.ne', norm_smul, hv, mul_one,
      Real.norm_of_nonneg hr.1] at hd
    exact hd.trans_lt (hr.2.trans_lt hr'R₀)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r') :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun r _ ↦ riemannianExp_smul p v r)).mono (uniqueDiffOn_Icc hr'_pos)
      (by rw [hgeo_univ]; exact subset_univ _)
  have hγ0 : γ 0 = p := by simp [γ]
  let e0 : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I p := tangentCastEquiv' hγ0
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r') 0
  have hv₀_eq : e0 v₀ = v := by
    have hv0' : v₀ = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) v :=
      curveVelocityWithin_riemannianExp_ray' p v hr'_pos (left_mem_Icc.mpr hr'_pos.le)
    rw [tangentCastEquiv'_eq hγ0 v₀, hv0', zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by rw [← e0.norm_map, hv₀_eq, hv]
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
      finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm)
    have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0); omega
  let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  let e_vec : Option (Fin m) → TangentSpace I (γ 0) := Option.elim' v₀ (fun i ↦ (bOrth i).1)
  have horth_e : Orthonormal ℝ e_vec := ⟨fun k ↦ by
    cases k with | none => exact hv₀_norm | some i => exact bOrth.orthonormal.1 i,
    fun k l hkl ↦ by
      cases k with
      | none => cases l with
        | none => exact absurd rfl hkl
        | some j => exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
      | some i => cases l with
        | none =>
          rw [real_inner_comm]
          exact (bOrth i).2 v₀ (Submodule.mem_span_singleton_self v₀)
        | some j => exact bOrth.orthonormal.2 (fun h ↦ hkl (congrArg some h))⟩
  let bFull_raw := basisOfLinearIndependentOfCardEqFinrank horth_e.linearIndependent (by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ 0)]; omega)
  let bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)) :=
    bFull_raw.toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth_e)
  have hbFull_eq : ∀ k, bFull k = e_vec k := fun k ↦ by
    rw [show bFull k = bFull_raw k from congrFun (Basis.coe_toOrthonormalBasis _ _) k]
    simp [bFull_raw]
  let w : Fin m → TangentSpace I p := fun j ↦ e0 (bOrth j).1
  have hvw : ∀ j, ⟪v, w j⟫_ℝ = 0 := fun j ↦ by
    rw [← hv₀_eq, e0.inner_map_map]; exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
  let J : Fin m → ∀ r, TangentSpace I (γ r) := fun j r ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w j)
  have hJ_univ : ∀ j, IsJacobiFieldOn I γ (J j) univ := fun j ↦ by
    have h := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v (w j)
    rwa [hgeo_univ] at h
  have hJ : ∀ j, IsJacobiFieldOn I γ (J j) (Icc 0 r') := fun j ↦
    (hJ_univ j).mono (uniqueDiffOn_Icc hr'_pos) (subset_univ _)
  have hJ_inf : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (J j r)) (Icc 0 r') := fun j ↦
    (((by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (contMDiff_mk_smul_normed v (w j))).contMDiffOn
  have hJ_orth : ∀ j, ∀ r ∈ Icc 0 r', (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp none = 0 :=
    fun j r hr ↦ by
      simp only [frameCoord_apply, hbFull_eq none, e_vec, Option.elim'_none]
      rw [geodesicParallelSection_curveVelocityWithin hγ hr'_pos.le hr,
        curveVelocityWithin_riemannianExp_ray' p v hr'_pos hr]
      exact inner_mfderiv_riemannianExp_radial_angular
        (by rw [hexp_univ]; exact mem_univ _) (hvw j)
  have hJ0 : ∀ j, J j 0 = 0 := fun j ↦ by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w j : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp (some i)
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦ Matrix.of fun i j ↦
    (frameCoord hγ hr'_pos.le bFull
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r')) r).ofLp (some i)
  let R : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ frameCurvMat hγ hr'_pos.le bFull r (some i) (some j)
  have hA0 : A 0 = 0 := by ext i j; simp [A, frameCoord_apply, hJ0 j]
  have hB0 : B 0 = 1 := by
    ext i j
    simp only [B, Matrix.of_apply, frameCoord_apply, geodesicParallelSection_apply_left]
    have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r') 0 =
        (bOrth j).1 := by
      have h1 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r') 0 = w j := by
        rw [(hJ_univ j).alongCurveWithin_subset
          (uniqueDiffOn_Icc hr'_pos 0 (left_mem_Icc.mpr hr'_pos.le)) (subset_univ _)
          (left_mem_Icc.mpr hr'_pos.le), ← hgeo_univ]
        exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v (w j)
      exact h1.trans (tangentCastEquiv'_eq hγ0 (bOrth j).1)
    rw [hDJ0, hbFull_eq (some i)]; simp only [e_vec, Option.elim'_some]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
        show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]; exact bOrth.orthonormal.2 hij
  have hAd_all : ∀ r ∈ Icc 0 r', HasDerivWithinAt A (B r) (Icc 0 r') r := fun r hr ↦
    hasDerivWithinAt_matrix' (A := A) (B := B) fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivWithinAt r
        (hasDerivWithinAt_frameCoord hr'_pos hγ bFull ((hJ_inf j).of_le (by simp)) hr)
  have hBd_all : ∀ r ∈ Ioo 0 r', HasDerivAt B (-(R r * A r)) r := fun r hr ↦
    hasDerivAt_matrix' (A := B) (B := fun s ↦ -(R s * A s)) fun i j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_frameCoord_jacobi hr'_pos (hJ j) bFull hr)).congr_deriv (by
          change -(euclideanMatCLM (frameCurvMat hγ hr'_pos.le bFull r)
            (frameCoord hγ hr'_pos.le bFull (J j) r)).ofLp (some i) = _
          rw [euclideanMatCLM_apply, Fintype.sum_option, hJ_orth j r (Ioo_subset_Icc_self hr),
            mul_zero, zero_add]
          simp only [Matrix.neg_apply, Matrix.mul_apply, R, A, Matrix.of_apply])
  have hW : ∀ r ∈ Ioc 0 t, (A r)ᵀ * B r = (B r)ᵀ * A r := fun r hr ↦ by
    let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ (A s)ᵀ * B s - (B s)ᵀ * A s
    have hdiff : ∀ x ∈ Ioo 0 r', HasDerivAt W 0 x := fun x hx ↦ by
      have hAx := (hAd_all x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hBx := hBd_all x hx
      refine (((matTransposeCLM'.hasFDerivAt.comp_hasDerivAt x hAx).mul hBx).sub
        ((matTransposeCLM'.hasFDerivAt.comp_hasDerivAt x hBx).mul hAx)).congr_deriv ?_
      have hRT : (R x)ᵀ = R x := by
        ext i j; simp only [Matrix.transpose_apply, R, Matrix.of_apply]
        exact congrFun (congrFun (frameCurvMat_transpose hγ hr'_pos.le bFull (t := x)) i) j
      change (B x)ᵀ * B x + (A x)ᵀ * (-(R x * A x)) -
        ((-(R x * A x))ᵀ * A x + (B x)ᵀ * B x) = 0
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hRT, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]; abel
    have hcont : ContinuousOn W (Icc 0 r') := by
      have hAc : ContinuousOn A (Icc 0 r') := fun x hx ↦ (hAd_all x hx).continuousWithinAt
      have hBc : ContinuousOn B (Icc 0 r') := continuousOn_matrix' fun i j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
          (continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin)
      exact ((matTransposeCLM'.continuous.comp_continuousOn hAc).mul hBc).sub
        ((matTransposeCLM'.continuous.comp_continuousOn hBc).mul hAc)
    have hW0 : W 0 = 0 := by simp [W, hA0]
    have hWeq : ∀ ε ∈ Ioo 0 r, W r = W ε := fun ε hε ↦
      constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hε.1.le (hr.2.trans htr'.le)))
        (fun x hx ↦ (hdiff x
          ⟨hε.1.trans_le hx.1, lt_trans hx.2 (hr.2.trans_lt htr')⟩).hasDerivWithinAt)
        r (right_mem_Icc.mpr hε.2.le)
    have htend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      simpa [hW0] using (hcont 0 (left_mem_Icc.mpr hr'_pos.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hr'_pos) Ioo_subset_Icc_self))
    have htendr : Tendsto W (𝓝[>] 0) (𝓝 (W r)) :=
      (tendsto_const_nhds (x := W r)).congr' <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT hr.1) fun ε hε ↦ hWeq ε hε
    exact sub_eq_zero.mp (tendsto_nhds_unique htendr htend0)
  have hBc_t : ContinuousOn B (Icc 0 t) := continuousOn_matrix' fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
      ((continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin).mono
        (Icc_subset_Icc le_rfl htr'.le))
  have hdet_ne : ∀ r ∈ Ioc 0 t, (A r).det ≠ 0 := fun r hr ↦
    frame_jacobi_det_ne_zero' hv hr.1 (hr.2.trans_lt htr') hmin rfl hγ bFull w
      ((horth_e.linearIndependent.comp some (Option.some_injective (Fin m))).map' e0.toLinearMap
        (LinearMap.ker_eq_bot.mpr e0.injective)) J (fun _ _ ↦ rfl)
      (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
  have hRtr : ∀ r ∈ Ioc 0 t, (m : ℝ) * K ≤ (R r).trace := fun r hr ↦
    ricci_trace_le_frameCurvMat_trace_of_mem rfl hdim hr'_pos ⟨hr.1.le, hr.2.trans htr'.le⟩ hRic
      hγ (hγ_ball r ⟨hr.1.le, hr.2.trans htr'.le⟩) bFull (hbFull_eq none)
  obtain ⟨hanti, hdet_pos⟩ := antitoneOn_det_div_modelSine_pow_of_matrix_jacobi' hm ht.1 hbound
    (fun r hr ↦ (hAd_all r ⟨hr.1, hr.2.trans htr'.le⟩).mono (Icc_subset_Icc le_rfl htr'.le))
    (fun r hr ↦ (hAd_all r ⟨hr.1.le, hr.2.trans htr'.le⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_lt htr')))
    hBc_t (fun r hr ↦ hBd_all r ⟨hr.1, hr.2.trans_lt htr'⟩) hW hRtr hA0 hB0 hdet_ne
  have harea : ∀ r ∈ Ioc 0 t, radialAreaDensity I M p v r = |(A r).det| := fun r hr ↦
    radialAreaDensity_eq_abs_det_frame' rfl hv hr.1 (hr.2.trans htr'.le) rfl hγ (bFull.map e0)
      (by simp [hbFull_eq none, e_vec, hv₀_eq]) bFull J
      (fun j s ↦ by simp [J, w, hbFull_eq (some j), e_vec])
      (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
  have hst_t : s ∈ Ioc 0 t := ⟨hs.1, hst⟩; have htt_t : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  dsimp only
  rw [harea s hst_t, harea t htt_t, abs_of_pos (hdet_pos s hst_t),
    abs_of_pos (hdet_pos t htt_t)]
  exact hanti hst_t htt_t hst

/-- **Local-ball Bishop–Gromov radial area upper bound**: for `K ≤ 0` and `Ric ≥ (n - 1) K g`
on `Metric.ball p R₀`, we have `𝒜_p(v, r) ≤ s_K(r)^(n - 1)` for all `0 < r < R₀` with
`ENNReal.ofReal r < cutTime I M p v`. -/
theorem radialAreaDensity_le_modelSine_pow_of_ball (hdim : 2 ≤ Module.finrank ℝ E)
    {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (hrR₀ : r < R₀)
    (hcut : ENNReal.ofReal r < cutTime I M p v) :
    radialAreaDensity I M p v r ≤ (modelSine K r) ^ (Module.finrank ℝ E - 1) := by
  have hs_pos : 0 < modelSine K r := modelSine_pos hr fun hKp ↦ absurd hKp (not_lt.mpr hK)
  have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow_of_ball hdim hK p hRic hv
  have hq0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  have h0 : LinearMap.normDet (expDerivLin' (I := I) p ((0 : ℝ) • v)) = 1 := by
    have h1 := mfderiv_riemannianExp_zero (I := I) (M := M) (p := p)
    have h2 : expDerivLin' (I := I) p ((0 : ℝ) • v) =
        (tangentCastEquiv' hq0.symm).toLinearIsometry.toLinearMap := by
      ext w
      have hw : expDerivLin' (I := I) p ((0 : ℝ) • v) w = w := by
        change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w = w
        rw [zero_smul]; exact congrArg (fun T ↦ T w) h1
      exact hw.trans (tangentCastEquiv'_eq hq0.symm w).symm
    rw [h2]; exact LinearIsometry.normDet_eq_one _
  have hlim : Tendsto
      (fun t : ℝ ↦ radialAreaDensity I M p v t / (modelSine K t) ^ (Module.finrank ℝ E - 1))
      (𝓝[>] 0) (𝓝 1) := by
    let e := tangentEquivEuclidean (I := I) p
    have hdet_t : Tendsto (fun t : ℝ ↦ LinearMap.normDet (expDerivLin' (I := I) p (t • v)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous
          (fun t : ℝ ↦ LinearMap.normDet (expDerivLin' (I := I) p (t • v))) := by
        have hc := (continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
          (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • e.symm v)
        exact hc.congr fun t ↦ by
          change LinearMap.normDet (expDerivLin' (I := I) p (e (t • e.symm v))) = _
          rw [map_smul, e.apply_symm_apply]
      simpa only [h0] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsin_t : Tendsto (fun t : ℝ ↦ (modelSine K t / t) ^ (Module.finrank ℝ E - 1))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_modelSine_div_zero K).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow (Module.finrank ℝ E - 1)
    have hdiv := hdet_t.div hsin_t one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    dsimp only [Pi.div_apply]
    rw [radialAreaDensity_def, div_pow, div_div_eq_mul_div, mul_comm]; rfl
  have hle1 : radialAreaDensity I M p v r / (modelSine K r) ^ (Module.finrank ℝ E - 1) ≤ 1 :=
    ge_of_tendsto hlim <| Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦
      hanti ⟨ht.1, ht.2.trans hrR₀, ((ENNReal.ofReal_lt_ofReal_iff hr).mpr ht.2).trans hcut⟩
        ⟨hr, hrR₀, hcut⟩ ht.2.le
  exact (div_le_one (pow_pos hs_pos _)).mp hle1

section WithMeasure

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem toSphere_univ_toReal' {n : ℕ} (hn : 1 ≤ n) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal =
      unitSphereVolume n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem integrableOn_cutRadialAreaDensity_of_ball (hdim : 2 ≤ Module.finrank ℝ E)
    {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
    {R : ℝ} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    IntegrableOn (fun r : ℝ ↦
      if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.1)
      then radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.1) r else 0)
      (Ioc 0 R) volume := by
  let e := tangentEquivEuclidean (I := I) p
  have hv : ‖e v.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
  have hmeas_c : MeasurableSet {r : ℝ | ENNReal.ofReal r < cutTime I M p (e v.1)} :=
    isOpen_lt ENNReal.continuous_ofReal continuous_const |>.measurableSet
  have hcont_A : Continuous (fun r : ℝ ↦ radialAreaDensity I M p (e v.1) r) := by
    have heq : (fun r : ℝ ↦ radialAreaDensity I M p (e v.1) r) = fun r ↦
        r ^ (Module.finrank ℝ E - 1) * LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e (r • v.1))).toLinearMap :=
      funext fun r ↦ by rw [radialAreaDensity_def, map_smul]
    rw [heq]
    exact (continuous_pow _).mul
      ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
        (continuous_id.smul continuous_const))
  have hae_ioo : ∀ᵐ r ∂(volume.restrict (Ioc 0 R)), r < R := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (show volume {r : ℝ | ¬r ≠ R} = 0 by simp)] with r hrne hrI
    exact lt_of_le_of_ne hrI.2 hrne
  refine Integrable.mono'
    ((((continuous_modelSine K).abs.pow
      (Module.finrank ℝ E - 1)).continuousOn.intervalIntegrable_of_Icc hR).1)
    (hcont_A.aestronglyMeasurable.indicator hmeas_c |>.congr (Eventually.of_forall fun r ↦ by
      simp [Set.indicator, e])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ioo] with r hr hr_lt
  split_ifs with hcut
  · rw [Real.norm_of_nonneg (radialAreaDensity_nonneg p (e v.1) hr.1.le)]
    exact (radialAreaDensity_le_modelSine_pow_of_ball hdim hK p hRic hv hr.1
      (hr_lt.trans_le hRR₀) hcut).trans
      (pow_le_pow_left₀ (modelSine_pos hr.1 fun hKp ↦ absurd hKp (not_lt.mpr hK)).le
        (le_abs_self _) _)
  · rw [norm_zero]; exact pow_nonneg (abs_nonneg _) _

private theorem riemannianVolume_ball_le_ofReal_modelBallVolume_of_ball
    (hdim : 2 ≤ Module.finrank ℝ E) {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {R : ℝ} (hRR₀ : R ≤ R₀) :
    TauCeti.riemannianVolume I M (Metric.ball p R) ≤
      ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) K R) := by
  let e := tangentEquivEuclidean (I := I) p
  have hrad_eq : modelBallRadius K R = max 0 R := by simp [modelBallRadius_def, hK.not_gt]
  have hrad_nn : 0 ≤ modelBallRadius K R := by rw [hrad_eq]; exact le_max_left _ _
  rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p R]
  refine (lintegral_mono fun v ↦ ?_).trans (by
    rw [lintegral_const, modelBallVolume_def,
      ENNReal.ofReal_mul (unitSphereVolume_pos (by omega)).le, mul_comm,
      ← toSphere_univ_toReal' (by omega), ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hv : ‖e v.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
  have hs_int : IntegrableOn (fun r : ℝ ↦ (modelSine K r) ^ (Module.finrank ℝ E - 1))
      (Ioc 0 (modelBallRadius K R)) volume :=
    ((continuous_pow _ |>.comp (continuous_modelSine K)).continuousOn.intervalIntegrable_of_Icc
      hrad_nn).1
  rw [intervalIntegral.integral_of_le hrad_nn, ofReal_integral_eq_lintegral_ofReal hs_int
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hr.1.le hr.2) _),
    ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun r ↦ ?_
  by_cases hr0 : 0 < r
  · by_cases hrR : r < R
    · simp only [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      split_ifs with hcut
      · have hrmod : r < modelBallRadius K R := by rw [hrad_eq]; exact lt_max_of_lt_right hrR
        rw [indicator_of_mem (show r ∈ Ioo 0 (modelBallRadius K R) from ⟨hr0, hrmod⟩)]
        exact ENNReal.ofReal_le_ofReal
          (radialAreaDensity_le_modelSine_pow_of_ball hdim hK p hRic hv hr0
            (hrR.trans_le hRR₀) hcut)
      · exact bot_le
    · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]; exact bot_le
  · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]; exact bot_le

/-- **Local-ball Bishop–Gromov volume upper bound**: if `K ≤ 0` and `Ric ≥ (n - 1) K g` on
`Metric.ball p R₀`, then `Vol(B(p, R)) ≤ V_K(R)` for all `0 ≤ R ≤ R₀`. -/
theorem riemannianVolume_ball_le_modelBallVolume_of_ball (hdim : 2 ≤ Module.finrank ℝ E)
    {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {R : ℝ} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      modelBallVolume (Module.finrank ℝ E) K R := by
  have hmb_nn : 0 ≤ modelBallVolume (Module.finrank ℝ E) K R := by
    rcases hR.eq_or_lt with rfl | hRpos
    · rw [modelBallVolume_def, modelBallRadius_of_nonpos hK le_rfl]; simp
    · exact (modelBallVolume_pos (by omega) hRpos).le
  exact ENNReal.toReal_le_of_le_ofReal hmb_nn
    (riemannianVolume_ball_le_ofReal_modelBallVolume_of_ball hdim hK p hRic hRR₀)

private theorem integral_mul_le_of_mul_le_Ioo {f g : ℝ → ℝ} {r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : r ≤ R) (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R)
    (hmono : ∀ x ∈ Ioc 0 r, ∀ y ∈ Ioo r R, f y * g x ≤ f x * g y) :
    (∫ y in (0 : ℝ)..R, f y) * (∫ x in (0 : ℝ)..r, g x) ≤
      (∫ x in (0 : ℝ)..r, f x) * (∫ y in (0 : ℝ)..R, g y) := by
  have hf1 := hf.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hr0 hrR))
  have hf2 := hf.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hr0 hrR))
  have hg1 := hg.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hr0 hrR))
  have hg2 := hg.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hr0 hrR))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hcross : (∫ y in r..R, f y) * (∫ x in (0 : ℝ)..r, g x) ≤
      (∫ x in (0 : ℝ)..r, f x) * (∫ y in r..R, g y) := by
    simp_rw [intervalIntegral.integral_of_le hrR, intervalIntegral.integral_of_le hr0,
      ← restrict_Ioo_eq_restrict_Ioc (a := r) (b := R)]
    have h1 : (∫ y in Ioo r R, f y) * (∫ x in Ioc (0 : ℝ) r, g x) =
        ∫ y in Ioo r R, ∫ x in Ioc (0 : ℝ) r, f y * g x := by
      simp_rw [integral_const_mul, integral_mul_const]
    have h2 : (∫ x in Ioc (0 : ℝ) r, f x) * (∫ y in Ioo r R, g y) =
        ∫ y in Ioo r R, ∫ x in Ioc (0 : ℝ) r, f x * g y := by
      simp_rw [integral_mul_const, integral_const_mul]
    rw [h1, h2]
    exact setIntegral_mono_on
      (by simp_rw [integral_const_mul]; exact (hf2.1.mono_set Ioo_subset_Ioc_self).mul_const _)
      (by simp_rw [integral_mul_const]; exact (hg2.1.mono_set Ioo_subset_Ioc_self).const_mul _)
      measurableSet_Ioo fun y hy ↦ setIntegral_mono_on
        (hg1.1.const_mul (f y)) (hf1.1.mul_const (g y)) measurableSet_Ioc
        fun x hx ↦ hmono x hx y hy
  linarith

/-- **Local-ball Bishop–Gromov volume comparison theorem**: on a complete boundaryless smooth
Riemannian manifold `(M, g)` of dimension `n ≥ 2`, if `K ≤ 0` and `Ric ≥ (n - 1) K g` on
`Metric.ball p R₀` (`R₀ > 0`), then `R ↦ Vol(B(p, R)) / V_K(R)` is nonincreasing on `(0, R₀]`. -/
theorem riemannianVolume_ball_div_modelBallVolume_antitoneOn_of_ball
    (hdim : 2 ≤ Module.finrank ℝ E) {K R₀ : ℝ} (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) :
    AntitoneOn (fun R ↦ (TauCeti.riemannianVolume I M).real (Metric.ball p R) /
      modelBallVolume (Module.finrank ℝ E) K R) (Ioc 0 R₀) := by
  intro r hr R hR hrR
  have hVr : 0 < modelBallVolume (Module.finrank ℝ E) K r :=
    modelBallVolume_pos (by omega) hr.1
  have hVR : 0 < modelBallVolume (Module.finrank ℝ E) K R :=
    modelBallVolume_pos (by omega) hR.1
  rw [div_le_div_iff₀ hVR hVr]
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set e := tangentEquivEuclidean (I := I) p
  let A_v : sphere (0 : F) 1 → ℝ → ℝ := fun v x ↦
    if ENNReal.ofReal x < cutTime I M p (e v.1) then radialAreaDensity I M p (e v.1) x else 0
  let s_pow : ℝ → ℝ := fun x ↦ (modelSine K x) ^ (Module.finrank ℝ E - 1)
  have hrad_eq_pos : ∀ ρ : ℝ, 0 < ρ → modelBallRadius K ρ = ρ := fun ρ hρ ↦
    modelBallRadius_of_nonpos hK hρ.le
  have hrad_r : 0 < modelBallRadius K r := by rw [hrad_eq_pos r hr.1]; exact hr.1
  have hrad_R : 0 < modelBallRadius K R := by rw [hrad_eq_pos R hR.1]; exact hR.1
  have hrad_le : modelBallRadius K r ≤ modelBallRadius K R := by
    rw [hrad_eq_pos r hr.1, hrad_eq_pos R hR.1]; exact hrR
  have hA_eq : ∀ (ρ : ℝ) (hρ : ρ ∈ Ioc 0 R₀) (v : sphere (0 : F) 1),
      ∫⁻ x in Ioo (0 : ℝ) ρ, (if ENNReal.ofReal x < cutTime I M p (e v.1)
          then ENNReal.ofReal (radialAreaDensity I M p (e v.1) x) else 0) ∂volume =
        ENNReal.ofReal (∫ x in (0 : ℝ)..(modelBallRadius K ρ), A_v v x) := fun ρ hρ v ↦ by
    rw [hrad_eq_pos ρ hρ.1, intervalIntegral.integral_of_le hρ.1.le,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_cutRadialAreaDensity_of_ball hdim hK p hRic v hρ.1.le hρ.2)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
          dsimp only [A_v]; split_ifs
          · exact radialAreaDensity_nonneg p (e v.1) hx.1.le
          · exact le_rfl),
      ← restrict_Ioo_eq_restrict_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    change (if ENNReal.ofReal x < cutTime I M p (e v.1)
        then ENNReal.ofReal (radialAreaDensity I M p (e v.1) x) else 0) =
      ENNReal.ofReal (if ENNReal.ofReal x < cutTime I M p (e v.1)
        then radialAreaDensity I M p (e v.1) x else 0)
    split_ifs <;> simp
  have hS_nn : ∀ ρ : ℝ, 0 < ρ →
      0 ≤ ∫ x in (0 : ℝ)..(modelBallRadius K ρ), s_pow x := fun ρ hρ ↦
    intervalIntegral.integral_nonneg (modelBallRadius_pos hρ).le fun x hx ↦
      pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hx.1 hx.2) _
  have hA_nn : ∀ (ρ : ℝ) (_ : 0 < ρ) (v : sphere (0 : F) 1),
      0 ≤ ∫ x in (0 : ℝ)..(modelBallRadius K ρ), A_v v x := fun ρ hρ v ↦
    intervalIntegral.integral_nonneg (modelBallRadius_pos hρ).le fun x hx ↦ by
      dsimp only [A_v]; split_ifs
      · exact radialAreaDensity_nonneg p (e v.1) hx.1
      · exact le_rfl
  have henn : TauCeti.riemannianVolume I M (Metric.ball p R) *
      ENNReal.ofReal (∫ x in (0 : ℝ)..(modelBallRadius K r), s_pow x) ≤
      TauCeti.riemannianVolume I M (Metric.ball p r) *
      ENNReal.ofReal (∫ y in (0 : ℝ)..(modelBallRadius K R), s_pow y) := by
    rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p R,
      riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p r]
    change (∫⁻ v, ∫⁻ r in Ioo 0 R, (if ENNReal.ofReal r < cutTime I M p (e v.1) then
        ENNReal.ofReal (radialAreaDensity I M p (e v.1) r) else 0) ∂volume ∂volume.toSphere) * _ ≤
      (∫⁻ v, ∫⁻ x in Ioo 0 r, (if ENNReal.ofReal x < cutTime I M p (e v.1) then
        ENNReal.ofReal (radialAreaDensity I M p (e v.1) x) else 0) ∂volume ∂volume.toSphere) * _
    simp_rw [hA_eq R hR, hA_eq r hr, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    rw [← ENNReal.ofReal_mul (hA_nn R hR.1 v), ← ENNReal.ofReal_mul (hA_nn r hr.1 v)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : ‖e v.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    refine integral_mul_le_of_mul_le_Ioo hrad_r.le hrad_le
      (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrad_R.le, hrad_eq_pos R hR.1]
          exact integrableOn_cutRadialAreaDensity_of_ball hdim hK p hRic v hR.1.le hR.2)
      (((continuous_modelSine K).pow _).continuousOn.intervalIntegrable_of_Icc hrad_R.le)
      fun x hx y hy ↦ ?_
    have hxy : x ≤ y := hx.2.trans hy.1.le
    have hyR₀ : y < R₀ := by
      have hyR : y < R := by simpa only [hrad_eq_pos R hR.1] using hy.2
      exact hyR.trans_le hR.2
    have hxR₀ : x < R₀ := hxy.trans_lt hyR₀
    dsimp only [A_v, s_pow]; split_ifs with hyc hxc
    · have hxs : 0 < modelSine K x := modelSine_pos hx.1 fun hKp ↦ absurd hKp (not_lt.mpr hK)
      have hys : 0 < modelSine K y :=
        modelSine_pos (hx.1.trans_le hxy) fun hKp ↦ absurd hKp (not_lt.mpr hK)
      exact (div_le_div_iff₀ (pow_pos hys _) (pow_pos hxs _)).mp
        (antitoneOn_radialAreaDensity_div_modelSine_pow_of_ball hdim hK p hRic hv
          ⟨hx.1, hxR₀, hxc⟩ ⟨hx.1.trans_le hxy, hyR₀, hyc⟩ hxy)
    · exact absurd ((ENNReal.ofReal_le_ofReal hxy).trans_lt hyc) hxc
    · rw [zero_mul]
      exact mul_nonneg (radialAreaDensity_nonneg p (e v.1) hx.1.le)
        (pow_nonneg (modelSine_nonneg_of_le_modelBallRadius (hx.1.le.trans hxy) hy.2.le) _)
    · simp only [zero_mul, le_refl]
  have hfin_r : TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (riemannianVolume_ball_le_ofReal_modelBallVolume_of_ball hdim hK p hRic hr.2)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_r ENNReal.ofReal_ne_top) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hS_nn r hr.1),
    ENNReal.toReal_ofReal (hS_nn R hR.1)] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal (unitSphereVolume_pos (by omega) :
    0 < unitSphereVolume (Module.finrank ℝ E)).le
  rw [Measure.real, Measure.real, modelBallVolume_def, modelBallVolume_def]
  dsimp only [s_pow] at hmul; linarith

/-- **Local-ball Bishop–Gromov doubling inequality**: for `K ≤ 0` and `Ric ≥ (n - 1) K g` on
`Metric.ball p R₀`, for all `0 < r ≤ R ≤ R₀`,
`Vol(B(p, R)) ≤ (V_K(R) / V_K(r)) · Vol(B(p, r))`. -/
theorem riemannianVolume_ball_doubling_of_ball (hdim : 2 ≤ Module.finrank ℝ E) {K R₀ : ℝ}
    (hK : K ≤ 0) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hRR₀ : R ≤ R₀) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      modelBallVolume (Module.finrank ℝ E) K R / modelBallVolume (Module.finrank ℝ E) K r *
        (TauCeti.riemannianVolume I M).real (Metric.ball p r) := by
  have hVR : 0 < modelBallVolume (Module.finrank ℝ E) K R :=
    modelBallVolume_pos (by omega) (hr.trans_le hrR)
  have h := riemannianVolume_ball_div_modelBallVolume_antitoneOn_of_ball hdim hK p hRic
    ⟨hr, hrR.trans hRR₀⟩ ⟨hr.trans_le hrR, hRR₀⟩ hrR
  rw [div_le_iff₀ hVR] at h; exact h.trans_eq (by ring)

/-- **Quantitative local-ball Bishop–Gromov volume doubling** under `Ric ≥ -(n - 1) κ g` (`κ ≥ 0`)
on `Metric.ball p R₀`: for all `0 < r ≤ R ≤ R₀`,
`Vol(B(p, R)) ≤ (R / r)^n * exp((n - 1) √κ R) * Vol(B(p, r))`. -/
theorem riemannianVolume_ball_doubling_neg_of_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ R₀ : ℝ}
    (hκ : 0 ≤ κ) (p : M)
    (hRic : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hRR₀ : R ≤ R₀) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      (R / r) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * R) *
        (TauCeti.riemannianVolume I M).real (Metric.ball p r) := by
  have hRic' : ∀ x ∈ Metric.ball p R₀, ∀ (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (-κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w := fun x hx w ↦ by
    have h := hRic x hx w; linarith
  have hdub := riemannianVolume_ball_doubling_of_ball hdim (neg_nonpos.mpr hκ) p hRic' hr hrR hRR₀
  have hmod := modelBallVolume_neg_div_le' (n := Module.finrank ℝ E) (by omega) hκ hr hrR
  exact hdub.trans (mul_le_mul_of_nonneg_right hmod measureReal_nonneg)

end WithMeasure

end CompleteRiemannian

end LocalBallBishopGromov

/-! ### 3. Non-Vacuity `[Nontrivial]` Witness on Euclidean Space -/

section NonVacuity

/-- Non-vacuity `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)`:
`riemannianVolume_ball_doubling_neg_of_ball` applies with `κ = 0`, `R₀ = 4`, `r = 1`, `R = 2`
and yields the sharp `8`-fold Euclidean ball volume bound on a nontrivial carrier. -/
theorem localBishopGromov_euclideanSpace_witness :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let _ : IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ∞)
    let μ := TauCeti.riemannianVolume 𝓘(ℝ, E3) E3
    Nontrivial E3 ∧
      0 < μ.real (Metric.ball (0 : E3) 1) ∧
      μ.real (Metric.ball (0 : E3) 2) ≤ 8 * μ.real (Metric.ball (0 : E3) 1) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let _ : IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ∞)
  dsimp only
  have hdim : 2 ≤ Module.finrank ℝ E3 := by simp [E3]
  have hRic : ∀ x ∈ Metric.ball (0 : E3) 4, ∀ (w : TangentSpace 𝓘(ℝ, E3) x),
      -(((Module.finrank ℝ E3 : ℝ) - 1) * (0 : ℝ)) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection 𝓘(ℝ, E3) E3).ricciTensor x w w := fun x _ w ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  refine ⟨inferInstance, ?_, ?_⟩
  · have hpos : 0 < TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 (Metric.ball (0 : E3) 1) :=
      Metric.measure_ball_pos _ (0 : E3) zero_lt_one
    have hlt : TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 (Metric.ball (0 : E3) 1) < ⊤ :=
      lt_of_le_of_lt
        (riemannianVolume_ball_le_ofReal_modelBallVolume_of_ball (I := 𝓘(ℝ, E3)) (M := E3)
          hdim (K := 0) (R₀ := 4) le_rfl (0 : E3)
          (fun x _ w ↦ by rw [ricciTensor_leviCivitaConnection_model_space x]; simp)
          (by norm_num : (1 : ℝ) ≤ 4))
        ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  · have hdub := riemannianVolume_ball_doubling_neg_of_ball (I := 𝓘(ℝ, E3)) (M := E3) hdim
      (κ := 0) (R₀ := 4) le_rfl (0 : E3) hRic (r := 1) (R := 2) zero_lt_one
      (by norm_num) (by norm_num)
    have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hfin] at hdub
    norm_num at hdub
    exact hdub

end NonVacuity

end TauCeti.Manifold
