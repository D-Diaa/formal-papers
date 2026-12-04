module

public import PaperLib.NumericalAnalysis.InverseProblem.SpectralFilterRegularization.SpectralFilterFamilies

import PaperLib.Analysis.InnerProductSpace.SingularSystem
import PaperLib.NumericalAnalysis.InverseProblem.Core.TikhonovMorozovLandweber
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Morozov Discrepancy Principle, Converse-Optimality, Saturation, and Minimax Lower Bounds

Extends `SpectralFilterFamilies` with posterior parameter choice, converse, saturation, and
information-theoretic optimality (Engl–Hanke–Neubauer 1996, Chapters 4–5), proved under standard
Lean axioms:

1. **Morozov discrepancy principle**: parameter existence for continuous filters and discrete TSVD,
   general spectral Hölder interpolation `norm_normalOpPow_le_interpolation_general` (`ν > 0`),
   and optimal rate `morozovDiscrepancy_spectralFilter_optimalRate` (`ν + 1/2 ≤ G.qual`).
2. **Converse-optimality, saturation, & minimax**: dyadic converse theorem
   `spectralFilter_converse_sourceCondition`, `m`-iterated Tikhonov saturation, minimax lower
   bound `minimax_holderSource_lowerBound`, and 2D `diagTwo 1 (1 / 2)` witnesses.
-/

universe u v w

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib.LinearAlgebra.CohnWeyrRegularization

open PaperLib.NumericalAnalysis.InverseRegularization

public section

private theorem rpow_ratio_mul_eq'' {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p * b = b ^ (1 - p) * a ^ p := by
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, mul_assoc,
    show b ^ (-p) * b = b ^ (1 - p) by
      nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_add hb, sub_eq_neg_add], mul_comm]

private theorem rpow_ratio_mul_rho'' {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (_hp : 0 < p) :
    (δ / ρ) ^ (2 * p / (2 * p + 1)) * ρ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq'' hδ hρ]; congr 2; field_simp; ring

private theorem rpow_inv_ratio_mul_delta'' {ρ δ p : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (_hp : 0 < p) :
    (ρ / δ) ^ (1 / (2 * p + 1)) * δ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq'' hρ hδ, mul_comm]; congr 2; field_simp; ring

/-! ### 4. Morozov Discrepancy Principle for Arbitrary Qualification -/

section MorozovPrinciple

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}

private theorem scalar_rpow_young_general (t s p q : ℝ) (ht : 0 ≤ t) (hs : 0 < s)
    (hp₀ : 0 < p) (hp₁ : p < 1) (_hq : 0 < q) :
    t ^ (p * q) ≤ p * s ^ (p - 1) * t ^ q + (1 - p) * s ^ p := by
  have hgm := @Real.geom_mean_le_arith_mean2_weighted p (1 - p) (s ^ (p - 1) * t ^ q) (s ^ p)
    hp₀.le (sub_pos.mpr hp₁).le (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg ht q))
    (Real.rpow_nonneg hs.le p) (add_sub_cancel p 1)
  have hlhs : (s ^ (p - 1) * t ^ q) ^ p * (s ^ p) ^ (1 - p) = t ^ (p * q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg ht q), ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul ht, mul_right_comm, ← Real.rpow_add hs,
      show (p - 1) * p + p * (1 - p) = 0 by ring, Real.rpow_zero, one_mul, mul_comm q p]
  linarith

/-- General spectral Hölder interpolation inequality for ALL `ν > 0`:
`‖normalOpPow T ν z‖ ≤ ‖T (normalOpPow T ν z)‖ ^ (2 * ν / (2 * ν + 1)) * ‖z‖ ^ (1 / (2 * ν + 1))`.
-/
theorem norm_normalOpPow_le_interpolation_general (T : H₁ →L[ℝ] H₂) {ν : ℝ}
    (hν : 0 < ν) (z : H₁) :
    ‖normalOpPow T ν z‖ ≤
      ‖T (normalOpPow T ν z)‖ ^ (2 * ν / (2 * ν + 1)) * ‖z‖ ^ (1 / (2 * ν + 1)) := by
  have hsaA := isSelfAdjoint_normalOp T
  set p : ℝ := (2 * ν) / (2 * ν + 1)
  have hp₀ : 0 < p := div_pos (by positivity) (by positivity)
  have hp₁ : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1mp : 1 - p = 1 / (2 * ν + 1) := by simp only [p]; field_simp; ring
  have hpq : p * (2 * ν + 1) = 2 * ν := by simp only [p]; field_simp
  have he_sq : ‖normalOpPow T ν z‖ ^ 2 = ⟪normalOpPow T (2 * ν) z, z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_normalOpPow T ν).adjoint_eq, ← mul_apply_eq_comp,
      normalOpPow_add T hν hν, two_mul]
  have hTe_sq : ‖T (normalOpPow T ν z)‖ ^ 2 = ⟪normalOpPow T (2 * ν + 1) z, z⟫_ℝ := by
    have hmul : normalOpPow T ν * (normalOp T * normalOpPow T ν) = normalOpPow T (2 * ν + 1) := by
      rw [← normalOpPow_one T, normalOpPow_add T one_pos hν, normalOpPow_add T hν (by positivity),
        show ν + (1 + ν) = 2 * ν + 1 by ring]
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
      ← normalOp_apply T, ← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_normalOpPow T ν).adjoint_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      mul_assoc, hmul]
  have hyoung : ∀ s : ℝ, 0 < s → ‖normalOpPow T ν z‖ ^ 2 ≤
      p * s ^ (p - 1) * ‖T (normalOpPow T ν z)‖ ^ 2 + (1 - p) * s ^ p * ‖z‖ ^ 2 := by
    intro s hs
    have hc2ν : ContinuousOn (fun t : ℝ ↦ t ^ (2 * ν)) (spectrum ℝ (normalOp T)) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hc2ν1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * ν + 1)) (spectrum ℝ (normalOp T)) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hle := cfc_mono (f := fun t : ℝ ↦ t ^ (2 * ν))
      (g := fun t : ℝ ↦ (1 - p) * s ^ p + (p * s ^ (p - 1)) * t ^ (2 * ν + 1))
      (fun t ht ↦ by
        have hsc := scalar_rpow_young_general t s p (2 * ν + 1)
          (spectrum_normalOp_nonneg T ht) hs hp₀ hp₁ (by positivity)
        rw [hpq] at hsc; linarith)
      hc2ν (continuousOn_const.add (continuousOn_const.mul hc2ν1))
    rw [← normalOpPow_eq_cfc, cfc_const_add ((1 - p) * s ^ p)
        (fun t : ℝ ↦ (p * s ^ (p - 1)) * t ^ (2 * ν + 1)) (normalOp T)
        (continuousOn_const.mul hc2ν1) hsaA,
      cfc_const_mul (p * s ^ (p - 1)) (fun t : ℝ ↦ t ^ (2 * ν + 1)) (normalOp T) hc2ν1,
      ← normalOpPow_eq_cfc] at hle
    have hnn := (ContinuousLinearMap.le_def.mp hle).2 z
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply,
      add_apply, smul_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self, inner_sub_left,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
    rw [← hTe_sq, ← he_sq] at hnn; linarith
  by_cases hz : z = 0
  · subst hz; rw [map_zero, norm_zero]; positivity
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hTe : T (normalOpPow T ν z) = 0
  · have hv0 : normalOpPow T ν z = 0 := by
      by_contra hne
      let s : ℝ := (‖normalOpPow T ν z‖ ^ 2 / (2 * ‖z‖ ^ 2)) ^ (1 / p)
      have hy := hyoung s (Real.rpow_pos_of_pos (by positivity) _)
      have hsp : s ^ p = ‖normalOpPow T ν z‖ ^ 2 / (2 * ‖z‖ ^ 2) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp₀.ne', Real.rpow_one]
      rw [hTe, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hsp] at hy
      have hhalf : (1 - p) * (‖normalOpPow T ν z‖ ^ 2 / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 ≤
          ‖normalOpPow T ν z‖ ^ 2 / 2 := by
        rw [mul_assoc (1 - p), show (‖normalOpPow T ν z‖ ^ 2 / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 =
          ‖normalOpPow T ν z‖ ^ 2 / 2 by field_simp [hz_pos.ne']]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
    rw [hv0, norm_zero]; positivity
  have hTe_pos : 0 < ‖T (normalOpPow T ν z)‖ := norm_pos_iff.mpr hTe
  let s : ℝ := ‖T (normalOpPow T ν z)‖ ^ 2 / ‖z‖ ^ 2
  have hs_pos : 0 < s := div_pos (sq_pos_of_pos hTe_pos) (sq_pos_of_pos hz_pos)
  have hy := hyoung s hs_pos
  have hsum : p * s ^ (p - 1) * ‖T (normalOpPow T ν z)‖ ^ 2 + (1 - p) * s ^ p * ‖z‖ ^ 2 =
      (‖T (normalOpPow T ν z)‖ ^ p * ‖z‖ ^ (1 - p)) ^ 2 := by
    have h1 : s ^ (p - 1) * ‖T (normalOpPow T ν z)‖ ^ 2 = s ^ p * ‖z‖ ^ 2 := by
      rw [show p - 1 = p + (-1) by ring, Real.rpow_add hs_pos, Real.rpow_neg_one]
      simp only [s]; field_simp
    rw [mul_assoc p, h1, show p * (s ^ p * ‖z‖ ^ 2) + (1 - p) * s ^ p * ‖z‖ ^ 2 =
        s ^ p * ‖z‖ ^ 2 by ring,
      rpow_ratio_mul_eq'' (sq_pos_of_pos hTe_pos) (sq_pos_of_pos hz_pos), mul_comm]
    simp only [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hTe_pos.le,
      ← Real.rpow_mul hz_pos.le, Real.mul_rpow (Real.rpow_nonneg hTe_pos.le _)
        (Real.rpow_nonneg hz_pos.le _)]
    congr 2 <;> ring
  rw [← h1mp]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hy.trans_eq hsum)

private theorem norm_apply_spectralFilter_sub_le (G : SpectralFilterFamily)
    (hG : G.resBound ≤ 1) (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (w : H₂) :
    ‖T (spectralFilterSolution G hS hα w) - w‖ ≤ ‖w‖ := by
  have hres := hS.norm_apply_sub_sq_eq (spectralFilterSolution G hS hα w) w
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hres
  have hcoord : ∀ i : ι, σ i * ⟪v i, spectralFilterSolution G hS hα w⟫_ℝ - ⟪u i, w⟫_ℝ =
      -(1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪u i, w⟫_ℝ := fun i ↦ by
    have hsum := hS.hasSum_spectralFilterOp (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
      (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
      (fun j ↦ spectralFilter_singular_bound G hS hα j) w
    have hv_eq := hasSum_inner_orthonormal hS.orthonormal_right (by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsum) i
    rw [spectralFilterSolution_def, spectralFilterRegOp_def, hv_eq]
    field_simp [hS.sigma_ne_zero i]; ring
  set K : Submodule ℝ H₂ := LinearMap.ker (T.adjoint : H₂ →ₗ[ℝ] H₁)
  have hw_orth : ‖w‖ ^ 2 = (∑' i, ⟪u i, w⟫_ℝ ^ 2) + ‖(K.starProjection w : H₂)‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection w K, add_comm,
      tsum_sq_eq_norm_sq_of_hasSum_orthonormal hS.orthonormal_left
        (hS.adjoint.hasSum_starProjection_ker_orthogonal w)]
  have hsum_res := hS.summable_norm_sq_residual (spectralFilterSolution G hS hα w) w
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum_res
  have hterm : ∀ i : ι, ‖σ i * ⟪v i, spectralFilterSolution G hS hα w⟫_ℝ - ⟪u i, w⟫_ℝ‖ ^ 2 ≤
      ⟪u i, w⟫_ℝ ^ 2 := fun i ↦ by
    rw [hcoord i, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
    have h1 : (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((G.abs_residual_le hα (sq_nonneg (σ i))).trans hG)
        2).trans_eq (one_pow 2)
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have htsum_le := hsum_res.tsum_le_tsum hterm (summable_sq_inner hS.orthonormal_left w)
  have hsq : ‖T (spectralFilterSolution G hS hα w) - w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hres, hw_orth]; exact add_le_add htsum_le le_rfl
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem norm_apply_spectralFilter_exact_bias_le (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α ν ρ : ℝ}
    (hα : 0 < α) (hν₀ : 0 < ν) (hνq : ν + 1 / 2 ≤ G.qual)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w) :
    ‖T (spectralFilterSolution G hS hα (T x_exact) - x_exact)‖ ≤
      (G.qualConst ^ ((ν + 1 / 2) / G.qual) * G.resBound ^ (1 - (ν + 1 / 2) / G.qual)) *
        α ^ (ν + 1 / 2) * ρ := by
  subst hsrc
  let ν' : ℝ := ν + 1 / 2
  let Cq' : ℝ := G.qualConst ^ (ν' / G.qual) * G.resBound ^ (1 - ν' / G.qual)
  have h1mθ : 0 ≤ 1 - ν' / G.qual := sub_nonneg.mpr ((div_le_one G.qual_pos).mpr hνq)
  have hCq'_nn : 0 ≤ Cq' :=
    mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _) (Real.rpow_nonneg G.resBound_nonneg _)
  have hsum := hasSum_spectralFilter_bias G hS hα hν₀ w
  have hTsum : HasSum (fun i ↦
      (-(σ i * (σ i ^ 2) ^ ν * (1 - σ i ^ 2 * G.filter α (σ i ^ 2))) * ⟪v i, w⟫_ℝ) • u i)
      (T (spectralFilterSolution G hS hα (T (normalOpPow T ν w)) - normalOpPow T ν w)) := by
    have hm : HasSum (fun i ↦ T ((-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * (σ i ^ 2) ^ ν) *
        ⟪v i, w⟫_ℝ) • v i))
        (T (spectralFilterSolution G hS hα (T (normalOpPow T ν w)) - normalOpPow T ν w)) :=
      hsum.map T.toAddMonoidHom T.continuous
    have hfg : (fun i ↦ T ((-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * (σ i ^ 2) ^ ν) *
        ⟪v i, w⟫_ℝ) • v i)) = fun i ↦
        (-(σ i * (σ i ^ 2) ^ ν * (1 - σ i ^ 2 * G.filter α (σ i ^ 2))) * ⟪v i, w⟫_ℝ) • u i := by
      ext i; rw [map_smul, hS.map_right, RCLike.ofReal_real_eq_id, id_eq, smul_smul]; congr 1; ring
    rwa [hfg] at hm
  refine (norm_le_mul_of_hasSum_orthonormal hS.orthonormal_left (mul_nonneg hCq'_nn
    (Real.rpow_nonneg hα.le _)) ((norm_nonneg w).trans hw) (fun i ↦ ?_)
    (summable_sq_inner hS.orthonormal_right w)
    ((tsum_norm_sq_inner_right_le hS w).trans (pow_le_pow_left₀ (norm_nonneg w) hw 2))
    hTsum).trans_eq (by ring)
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hS.sigma_nonneg i),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  have hpow : σ i * (σ i ^ 2) ^ ν = (σ i ^ 2) ^ ν' := by
    nth_rw 1 [← Real.sqrt_sq (hS.sigma_nonneg i)]
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add (sq_pos_of_pos (hS.pos i))]; congr 1; dsimp only [ν']; ring
  rw [hpow]
  exact G.rpow_mul_abs_residual_le_of_le hα (sq_nonneg _) (by positivity) hνq

private theorem tendsto_exact_apply_res_zero (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) (x_exact : H₁) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then
        ‖T (spectralFilterSolution G hS h (T x_exact) - x_exact)‖ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum_x : Summable fun i ↦ σ i ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      (hS.hasSum_norm_sq_apply x_exact).summable
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun (α : ℝ) (i : ι) ↦
      σ i ^ 2 * (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2)
    (g := fun _ : ι ↦ (0 : ℝ)) (hsum_x.mul_left (G.resBound ^ 2)) (fun i ↦ by
      have hsq := (G.tendsto_residual_zero (sq_pos_of_pos (hS.pos i))).pow 2
      simpa [mul_assoc] using (hsq.const_mul (σ i ^ 2)).mul_const (⟪v i, x_exact⟫_ℝ ^ 2))
    (by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) i
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 ≤ G.resBound ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            (G.abs_residual_le hα (sq_nonneg _)) 2
        calc σ i ^ 2 * (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2
            ≤ σ i ^ 2 * G.resBound ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2 := by gcongr
          _ = G.resBound ^ 2 * (σ i ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2) := by ring)
  simp only [tsum_zero] at ht
  have hsqrt : Tendsto (fun α : ℝ ↦ Real.sqrt
      (∑' i, σ i ^ 2 * (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  have hP := hS.hasSum_starProjection_ker_orthogonal x_exact
  set P := (LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ.starProjection x_exact
  have hTP : T P = T x_exact := by
    have hsub_ker : x_exact - P ∈ LinearMap.ker (T : H₁ →ₗ[ℝ] H₂) := by
      rw [hS.mem_ker_iff]; intro i
      have hi := hasSum_inner_orthonormal hS.orthonormal_right hP i
      rw [inner_sub_right, hi, sub_self]
    have hT0 : T (x_exact - P) = 0 := LinearMap.mem_ker.mp hsub_ker
    rw [map_sub] at hT0; exact (sub_eq_zero.mp hT0).symm
  have hdiff_sum : HasSum (fun i ↦
      (-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ)) • v i)
      (spectralFilterSolution G hS hα (T x_exact) - P) := by
    have hsub := (hasSum_spectralFilterSolution_exact G hS hα x_exact).sub hP
    have hfg : (fun i ↦ ((σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) • v i -
        ⟪v i, x_exact⟫_ℝ • v i) =
        fun i ↦ (-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ)) • v i := by
      ext i; rw [← sub_smul]; congr 1; ring
    rwa [hfg] at hsub
  have happly := hS.hasSum_norm_sq_apply (spectralFilterSolution G hS hα (T x_exact) - P)
  have hTdiff : T (spectralFilterSolution G hS hα (T x_exact) - x_exact) =
      T (spectralFilterSolution G hS hα (T x_exact) - P) := by rw [map_sub, map_sub, hTP]
  rw [hTdiff, ← Real.sqrt_sq (norm_nonneg _), ← happly.tsum_eq]
  congr 1; congr 1 with i
  rw [hasSum_inner_orthonormal hS.orthonormal_right hdiff_sum i, Real.norm_eq_abs, sq_abs]
  ring

private theorem exists_small_morozov_param (G : SpectralFilterFamily) (hG : G.resBound ≤ 1)
    (hS : T.IsSingularSystem σ v u) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ∃ (α₁ : ℝ) (hα₁ : 0 < α₁), ‖T (spectralFilterSolution G hS hα₁ yδ) - yδ‖ ≤ τ * δ := by
  have hsmall : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (if h : 0 < α then ‖T (spectralFilterSolution G hS h (T x_exact) - x_exact)‖ else 0) ≤
        (τ - 1) * δ :=
    (tendsto_exact_apply_res_zero G hS x_exact) (Iic_mem_nhds (mul_pos (sub_pos.mpr hτ) hδ))
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨r, hr, hsmall_r⟩
  set α₁ : ℝ := r / 2
  have hα₁ : 0 < α₁ := by positivity
  have hlt : α₁ < r := half_lt_self hr
  have hres_α₁ : ‖T (spectralFilterSolution G hS hα₁ (T x_exact) - x_exact)‖ ≤ (τ - 1) * δ := by
    have h := hsmall_r ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα₁]; exact hlt,
      hα₁⟩
    change (if h : 0 < α₁ then ‖T (spectralFilterSolution G hS h (T x_exact) - x_exact)‖ else 0) ≤
      (τ - 1) * δ at h
    rwa [dite_eq_left_of_eq_true (eq_true hα₁)] at h
  refine ⟨α₁, hα₁, ?_⟩
  have hsplit : T (spectralFilterSolution G hS hα₁ yδ) - yδ =
      T (spectralFilterSolution G hS hα₁ (T x_exact) - x_exact) +
        (T (spectralFilterSolution G hS hα₁ (yδ - T x_exact)) - (yδ - T x_exact)) := by
    have hsol : spectralFilterSolution G hS hα₁ yδ =
        spectralFilterSolution G hS hα₁ (T x_exact) +
          spectralFilterSolution G hS hα₁ (yδ - T x_exact) := by
      simp only [spectralFilterSolution_def, ← map_add, add_sub_cancel]
    rw [hsol, map_add, map_sub]; abel
  have hnoise := (norm_apply_spectralFilter_sub_le G hG hS hα₁ (yδ - T x_exact)).trans hyδ
  exact (hsplit ▸ norm_add_le _ _).trans ((add_le_add hres_α₁ hnoise).trans_eq (by ring))

private theorem norm_apply_spectralFilter_large_le (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    ‖T (spectralFilterSolution G hS hα y)‖ ≤ (‖T‖ ^ 2 * G.stabConst / α) * ‖y‖ := by
  have hR := hS.hasSum_spectralFilterOp (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
    (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
    (fun i ↦ spectralFilter_singular_bound G hS hα i) y
  have hTR : HasSum (fun i ↦ ((σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪u i, y⟫_ℝ) • u i)
      (T (spectralFilterSolution G hS hα y)) := by
    have hm := hR.map T.toAddMonoidHom T.continuous
    have hfg : (fun i ↦ T ((((σ i ^ 2 * G.filter α (σ i ^ 2)) / σ i : ℝ) * ⟪u i, y⟫_ℝ) • v i)) =
        fun i ↦ ((σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪u i, y⟫_ℝ) • u i := by
      ext i; rw [map_smul, hS.map_right, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
      congr 1; field_simp [hS.sigma_ne_zero i]
    rwa [spectralFilterSolution_def, spectralFilterRegOp_def, ← hfg]
  exact norm_le_mul_of_hasSum_orthonormal hS.orthonormal_left
    (div_nonneg (mul_nonneg (sq_nonneg _) G.stabConst_nonneg) hα.le) (norm_nonneg y)
    (fun i ↦ by
      calc |σ i ^ 2 * G.filter α (σ i ^ 2)|
          = σ i ^ 2 * |G.filter α (σ i ^ 2)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖T‖ ^ 2 * (G.stabConst / α) := mul_le_mul
            (pow_le_pow_left₀ (hS.sigma_nonneg i) (hS.sigma_le_opNorm i) 2)
            (G.abs_filter_le hα (sq_nonneg _)) (abs_nonneg _) (sq_nonneg _)
        _ = ‖T‖ ^ 2 * G.stabConst / α := by ring)
    (summable_sq_inner hS.orthonormal_left y)
    (by simpa using tsum_norm_sq_inner_right_le hS.adjoint y) hTR

/-- Existence of a Morozov discrepancy parameter `α > 0` solving
`‖T (spectralFilterSolution G hS hα yδ) - yδ‖ = τ * δ` for any continuous spectral filter
with `G.resBound ≤ 1` whenever `τ > 1`, `δ > 0`, `‖yδ - T x_exact‖ ≤ δ`, and `τ * δ < ‖yδ‖`. -/
theorem exists_morozov_param_of_continuousFilter (G : SpectralFilterFamily)
    (hG : G.resBound ≤ 1)
    (hcont_α : ∀ lam : ℝ, 0 ≤ lam → ContinuousOn (fun α ↦ G.filter α lam) (Set.Ioi 0))
    (hS : T.IsSingularSystem σ v u) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) (hnorm : τ * δ < ‖yδ‖) :
    ∃ (α : ℝ) (hα : 0 < α), ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ = τ * δ := by
  let ψ : ℝ → H₁ := fun α ↦ if h : 0 < α then spectralFilterSolution G hS h yδ else 0
  let φ : ℝ → ℝ := fun α ↦ ‖T (ψ α) - yδ‖
  rcases exists_small_morozov_param G hG hS hτ hδ hyδ with ⟨α₁, hα₁_pos, hφ₁'⟩
  have hφ₁ : φ α₁ ≤ τ * δ := by
    dsimp only [φ, ψ]; rwa [dite_eq_left_of_eq_true (eq_true hα₁_pos)]
  let η : ℝ := ‖yδ‖ - τ * δ
  have hη_pos : 0 < η := sub_pos.mpr hnorm
  let α₂ : ℝ := max α₁ ((‖T‖ ^ 2 * G.stabConst * ‖yδ‖) / η)
  have hα₁₂ : α₁ ≤ α₂ := le_max_left _ _
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le hα₁_pos hα₁₂
  have hφ₂ : τ * δ ≤ φ α₂ := by
    dsimp only [φ, ψ]; rw [dite_eq_left_of_eq_true (eq_true hα₂_pos)]
    have hT2 : ‖T (spectralFilterSolution G hS hα₂_pos yδ)‖ ≤ η := by
      refine (norm_apply_spectralFilter_large_le G hS hα₂_pos yδ).trans ?_
      rw [show (‖T‖ ^ 2 * G.stabConst / α₂) * ‖yδ‖ = (‖T‖ ^ 2 * G.stabConst * ‖yδ‖) / α₂ by
        ring, div_le_iff₀ hα₂_pos]
      exact (div_le_iff₀ hη_pos).mp (le_max_right α₁ _) |>.trans_eq (mul_comm _ _)
    linarith [norm_sub_norm_le yδ (T (spectralFilterSolution G hS hα₂_pos yδ)),
      norm_sub_rev (T (spectralFilterSolution G hS hα₂_pos yδ)) yδ]
  have hcont_ψ : ContinuousOn ψ (Set.Icc α₁ α₂) := by
    intro α₀ hα₀
    have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hα₁_pos hα₀.1
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsum_u := summable_sq_inner hS.orthonormal_left yδ
    let B : ℝ := 4 * (G.stabConst * G.filtBound) / α₁
    have hdom : Tendsto (fun α : ℝ ↦ ∑' i,
        σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2 * ⟪u i, yδ⟫_ℝ ^ 2)
        (𝓝[Set.Icc α₁ α₂] α₀) (𝓝 0) := by
      have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[Set.Icc α₁ α₂] α₀)
        (f := fun (α : ℝ) (i : ι) ↦
          σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2 * ⟪u i, yδ⟫_ℝ ^ 2)
        (g := fun _ : ι ↦ (0 : ℝ)) (hsum_u.mul_left B) (fun i ↦ by
          have hc_i : Tendsto (fun α ↦ G.filter α (σ i ^ 2)) (𝓝[Set.Icc α₁ α₂] α₀)
              (𝓝 (G.filter α₀ (σ i ^ 2))) :=
            ((hcont_α (σ i ^ 2) (sq_nonneg _)).continuousWithinAt hα₀_pos).mono
              fun α hα ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hα₁_pos (Set.mem_Icc.mp hα).1)
          have hsub0 : Tendsto (fun α ↦ G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2))
              (𝓝[Set.Icc α₁ α₂] α₀) (𝓝 0) := by
            convert hc_i.sub (tendsto_const_nhds (x := G.filter α₀ (σ i ^ 2))) using 1
            rw [sub_self]
          simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
            ((hsub0.pow 2).const_mul (σ i ^ 2)).mul_const (⟪u i, yδ⟫_ℝ ^ 2))
        (by
          filter_upwards [self_mem_nhdsWithin] with α (hα : α ∈ Set.Icc α₁ α₂) i
          rw [Real.norm_of_nonneg (by positivity)]
          have hbd (β : ℝ) (hβ : α₁ ≤ β) : σ i * |G.filter β (σ i ^ 2)| ≤
              Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α₁ := by
            have hb := G.sqrt_mul_abs_filter_le (lt_of_lt_of_le hα₁_pos hβ) (sq_nonneg (σ i))
            rw [Real.sqrt_sq (hS.sigma_nonneg i)] at hb
            exact hb.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
              (Real.sqrt_pos.mpr hα₁_pos) (Real.sqrt_le_sqrt hβ))
          have hdiff_bd : σ i * |G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)| ≤
              2 * (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α₁) := by
            calc σ i * |G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)|
                ≤ σ i * |G.filter α (σ i ^ 2)| + σ i * |G.filter α₀ (σ i ^ 2)| := by
                  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hS.sigma_nonneg i)
              _ ≤ 2 * (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α₁) := by
                  linarith [hbd α hα.1, hbd α₀ hα₀.1]
          have hB_eq : (2 * (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α₁)) ^ 2 = B := by
            rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg G.stabConst_nonneg G.filtBound_nonneg),
              Real.sq_sqrt hα₁_pos.le]; dsimp only [B]; ring
          have hsq_bd : σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2 ≤ B := by
            calc σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2
                = (σ i * |G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)|) ^ 2 := by
                  rw [mul_pow, sq_abs]
              _ ≤ (2 * (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α₁)) ^ 2 :=
                  pow_le_pow_left₀ (mul_nonneg (hS.sigma_nonneg i) (abs_nonneg _)) hdiff_bd 2
              _ = B := hB_eq
          exact mul_le_mul_of_nonneg_right hsq_bd (sq_nonneg _))
      simpa only [tsum_zero] using ht
    have hlim_sqrt : Tendsto (fun α : ℝ ↦ Real.sqrt (∑' i,
        σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2 * ⟪u i, yδ⟫_ℝ ^ 2))
        (𝓝[Set.Icc α₁ α₂] α₀) (𝓝 0) := by
      simpa only [Function.comp_def,
        Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdom
    refine hlim_sqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ∈ Set.Icc α₁ α₂)
    have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos hα.1
    dsimp only [ψ]
    rw [dite_eq_left_of_eq_true (eq_true hα_pos), dite_eq_left_of_eq_true (eq_true hα₀_pos)]
    have hsub : HasSum (fun i ↦ (σ i * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) *
        ⟪u i, yδ⟫_ℝ) • v i)
        (spectralFilterSolution G hS hα_pos yδ - spectralFilterSolution G hS hα₀_pos yδ) := by
      have hfg : (fun i ↦ (σ i * G.filter α (σ i ^ 2) * ⟪u i, yδ⟫_ℝ) • v i -
          (σ i * G.filter α₀ (σ i ^ 2) * ⟪u i, yδ⟫_ℝ) • v i) =
          fun i ↦ (σ i * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) * ⟪u i, yδ⟫_ℝ) • v i := by
        ext i; rw [← sub_smul]; congr 1; ring
      simpa only [hfg] using
        (hasSum_spectralFilter_coord G hS hα_pos yδ).sub
          (hasSum_spectralFilter_coord G hS hα₀_pos yδ)
    have hsq_eq : ∑' i, σ i ^ 2 * (G.filter α (σ i ^ 2) - G.filter α₀ (σ i ^ 2)) ^ 2 *
        ⟪u i, yδ⟫_ℝ ^ 2 = ∑' j, (σ j * (G.filter α (σ j ^ 2) - G.filter α₀ (σ j ^ 2)) *
        ⟪u j, yδ⟫_ℝ) ^ 2 := by congr 1 with i; ring
    rw [hsq_eq, ← tsum_sq_eq_norm_sq_of_hasSum_orthonormal hS.orthonormal_right hsub,
      Real.sqrt_sq (norm_nonneg _)]
  have hcont_φ : ContinuousOn φ (Set.Icc α₁ α₂) :=
    ((T.continuous.continuousOn.comp hcont_ψ (Set.mapsTo_univ _ _)).sub continuousOn_const).norm
  rcases intermediate_value_Icc hα₁₂ hcont_φ ⟨hφ₁, hφ₂⟩ with ⟨α, hα_mem, hα_eq⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos hα_mem.1
  exact ⟨α, hα_pos, by simpa only [φ, ψ, dite_eq_left_of_eq_true (eq_true hα_pos)] using hα_eq⟩

/-- Lower bound on the Morozov discrepancy parameter for general qualification-`G.qual` spectral
filters (`0 < ν`, `ν + 1/2 ≤ G.qual`, `G.resBound ≤ 1`). -/
theorem morozov_param_lower_bound_spectralFilter (G : SpectralFilterFamily)
    (hG : G.resBound ≤ 1) (hS : T.IsSingularSystem σ v u) {ν τ ρ δ α : ℝ}
    (hν₀ : 0 < ν) (hνq : ν + 1 / 2 ≤ G.qual) (hτ : 1 < τ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hα : 0 < α) {w x_exact : H₁} (hw : ‖w‖ ≤ ρ)
    (hsrc : x_exact = normalOpPow T ν w) {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor : τ * δ ≤ ‖T (spectralFilterSolution G hS hα yδ) - yδ‖) :
    ((τ - 1) * δ /
      ((G.qualConst ^ ((ν + 1 / 2) / G.qual) * G.resBound ^ (1 - (ν + 1 / 2) / G.qual)) *
        ρ)) ^ (2 / (2 * ν + 1)) ≤ α := by
  set Cq' : ℝ := G.qualConst ^ ((ν + 1 / 2) / G.qual) * G.resBound ^ (1 - (ν + 1 / 2) / G.qual)
  set u_err : H₂ := yδ - T x_exact
  have hsplit : T (spectralFilterSolution G hS hα yδ) - yδ =
      T (spectralFilterSolution G hS hα (T x_exact) - x_exact) +
        (T (spectralFilterSolution G hS hα u_err) - u_err) := by
    have hsol : spectralFilterSolution G hS hα yδ =
        spectralFilterSolution G hS hα (T x_exact) + spectralFilterSolution G hS hα u_err := by
      simp only [spectralFilterSolution_def, u_err, ← map_add, add_sub_cancel]
    rw [hsol, map_add, map_sub]; simp only [u_err]; abel
  have htri : τ * δ ≤ Cq' * α ^ (ν + 1 / 2) * ρ + δ :=
    hmor.trans ((hsplit ▸ norm_add_le _ _).trans (add_le_add
      (norm_apply_spectralFilter_exact_bias_le G hS hα hν₀ hνq hw hsrc)
      ((norm_apply_spectralFilter_sub_le G hG hS hα u_err).trans hyδ)))
  have hCq'_nn : 0 ≤ Cq' :=
    mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _) (Real.rpow_nonneg G.resBound_nonneg _)
  have hCq'_pos : 0 < Cq' := by
    rcases eq_or_lt_of_le hCq'_nn with h0 | hpos
    · rw [← h0, zero_mul, zero_mul, zero_add] at htri; linarith [mul_pos (sub_pos.mpr hτ) hδ]
    · exact hpos
  have hdiv : (τ - 1) * δ / (Cq' * ρ) ≤ α ^ ((2 * ν + 1) / 2) := by
    rw [show (2 * ν + 1) / 2 = ν + 1 / 2 by ring, div_le_iff₀ (mul_pos hCq'_pos hρ)]; linarith
  refine (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hα.le, show ((2 * ν + 1) / 2) * (2 / (2 * ν + 1)) = 1 by field_simp,
    Real.rpow_one]

private theorem morozov_rate_from_bounds (G : SpectralFilterFamily)
    (hG : G.resBound ≤ 1) (hS : T.IsSingularSystem σ v u) {ν τ ρ δ α γ : ℝ}
    (hν₀ : 0 < ν) (hτ : 1 < τ) (hρ : 0 < ρ) (hδ : 0 < δ) (hα : 0 < α) (hγ : 0 < γ)
    {C_lo : ℝ} (hC_lo : 0 < C_lo)
    (hα_lo : ((τ - 1) * δ / (C_lo * ρ)) ^ (2 / (2 * ν + 1)) ≤ γ * α)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor_le : ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ ≤ τ * δ) :
    ‖spectralFilterSolution G hS hα yδ - x_exact‖ ≤
      ((τ + 1) ^ (2 * ν / (2 * ν + 1)) +
          Real.sqrt (G.stabConst * G.filtBound) *
            Real.sqrt γ * (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1))) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  set u_err : H₂ := yδ - T x_exact
  set e₀ : H₁ := spectralFilterSolution G hS hα (T x_exact) - x_exact
  have hdecomp : ‖spectralFilterSolution G hS hα yδ - x_exact‖ ≤
      ‖e₀‖ + ‖spectralFilterRegOp G hS hα u_err‖ := by
    have hsplit : spectralFilterSolution G hS hα yδ - x_exact =
        e₀ + spectralFilterRegOp G hS hα u_err := by
      simp only [e₀, u_err, spectralFilterSolution_def, map_sub]; abel
    exact hsplit ▸ norm_add_le _ _
  have hbias : ‖e₀‖ ≤ (τ + 1) ^ (2 * ν / (2 * ν + 1)) *
      ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
    let coeff : ι → ℝ := fun i ↦ -(1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, w⟫_ℝ
    have hc_le : ∀ i : ι, coeff i ^ 2 ≤ ⟪v i, w⟫_ℝ ^ 2 := fun i ↦ by
      have h1 : (1 - σ i ^ 2 * G.filter α (σ i ^ 2)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) ((G.abs_residual_le hα (sq_nonneg (σ i))).trans hG)
          2).trans_eq (one_pow 2)
      dsimp only [coeff]; rw [mul_pow, neg_sq]; exact mul_le_of_le_one_left (sq_nonneg _) h1
    have hsum_c : Summable fun i ↦ ‖coeff i‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
        simpa only [Real.norm_eq_abs, sq_abs] using hc_le i)
        (by simpa only [Real.norm_eq_abs, sq_abs] using summable_sq_inner hS.orthonormal_right w)
    have hmem2 : Memℓp coeff 2 := by
      rw [memℓp_gen_iff (ENNReal.toReal_pos (by norm_num) (by norm_num))]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using hsum_c
    let z : H₁ := hS.orthonormal_right.orthogonalFamily.linearIsometry ⟨coeff, hmem2⟩
    have hz_sum : HasSum (fun i ↦ coeff i • v i) z := by
      rw [show z = ∑' i, coeff i • v i from
        hS.orthonormal_right.orthogonalFamily.linearIsometry_apply ⟨coeff, hmem2⟩]
      exact (hS.orthonormal_right.orthogonalFamily.summable_of_lp ⟨coeff, hmem2⟩).hasSum
    have hz_norm : ‖z‖ ≤ ρ := norm_le_mul_of_hasSum_orthonormal hS.orthonormal_right zero_le_one
      ((norm_nonneg w).trans hw) (fun i ↦ by
        rw [abs_neg]; exact (G.abs_residual_le hα (sq_nonneg (σ i))).trans hG)
      (summable_sq_inner hS.orthonormal_right w)
      ((tsum_norm_sq_inner_right_le hS w).trans (pow_le_pow_left₀ (norm_nonneg w) hw 2))
      (by simpa only [coeff] using hz_sum) |>.trans_eq (one_mul ρ)
    have he₀_eq : e₀ = normalOpPow T ν z := by
      have hmap : HasSum (fun i ↦ normalOpPow T ν (coeff i • v i)) (normalOpPow T ν z) :=
        hz_sum.map (normalOpPow T ν).toAddMonoidHom (normalOpPow T ν).continuous
      have hfg : (fun i ↦ normalOpPow T ν (coeff i • v i)) =
          fun i ↦ (-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * (σ i ^ 2) ^ ν) * ⟪v i, w⟫_ℝ) •
            v i := by
        ext i; rw [map_smul, normalOpPow_right hS hν₀ i,
          smul_smul]; congr 1; dsimp only [coeff]; ring
      rw [hfg] at hmap
      exact (hsrc ▸ hasSum_spectralFilter_bias G hS hα hν₀ w).unique hmap
    have hTe₀ : ‖T e₀‖ ≤ (τ + 1) * δ := by
      have hTe_eq : T e₀ = (T (spectralFilterSolution G hS hα yδ) - yδ) -
          (T (spectralFilterSolution G hS hα u_err) - u_err) := by
        have hsol : spectralFilterSolution G hS hα yδ =
            spectralFilterSolution G hS hα (T x_exact) + spectralFilterSolution G hS hα u_err := by
          simp only [spectralFilterSolution_def, u_err, ← map_add, add_sub_cancel]
        rw [hsol, map_add]; simp only [e₀, u_err, map_sub]; abel
      exact (hTe_eq ▸ norm_sub_le _ _).trans (add_le_add hmor_le
        ((norm_apply_spectralFilter_sub_le G hG hS hα u_err).trans hyδ) |>.trans_eq (by ring))
    have hinterp := norm_normalOpPow_le_interpolation_general T hν₀ z
    rw [← he₀_eq] at hinterp
    calc ‖e₀‖ ≤ ‖T e₀‖ ^ (2 * ν / (2 * ν + 1)) * ‖z‖ ^ (1 / (2 * ν + 1)) := hinterp
      _ ≤ ((τ + 1) * δ) ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg _) hTe₀ (by positivity))
          (Real.rpow_le_rpow (norm_nonneg _) hz_norm (by positivity)) (by positivity)
            (by positivity)
      _ = (τ + 1) ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
          rw [Real.mul_rpow (by positivity) hδ.le]; ring
  have hsqrt_lo : ((τ - 1) * δ / (C_lo * ρ)) ^ (1 / (2 * ν + 1)) ≤ Real.sqrt γ * Real.sqrt α := by
    refine (Real.sqrt_le_sqrt hα_lo).trans_eq' ?_ |>.trans_eq (Real.sqrt_mul hγ.le α)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring]
  have hinv_α : (Real.sqrt α)⁻¹ ≤
      Real.sqrt γ * (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1)) * (ρ / δ) ^ (1 / (2 * ν + 1)) := by
    have hdiv_pos : 0 < ((τ - 1) * δ / (C_lo * ρ)) ^ (1 / (2 * ν + 1)) := by positivity
    have h1 : (Real.sqrt α)⁻¹ ≤
        Real.sqrt γ * (((τ - 1) * δ / (C_lo * ρ)) ^ (1 / (2 * ν + 1)))⁻¹ := by
      have hi := mul_le_mul_of_nonneg_left (inv_anti₀ hdiv_pos hsqrt_lo) (Real.sqrt_nonneg γ)
      rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ).ne', one_mul] at hi
    refine h1.trans_eq ?_
    rw [← Real.inv_rpow (by positivity), inv_div,
      show C_lo * ρ / ((τ - 1) * δ) = (C_lo / (τ - 1)) * (ρ / δ) by
        field_simp [sub_ne_zero.mpr hτ.ne', hδ.ne'],
      Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hnoise : ‖spectralFilterRegOp G hS hα u_err‖ ≤
      Real.sqrt (G.stabConst * G.filtBound) * Real.sqrt γ * (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1)) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
    calc ‖spectralFilterRegOp G hS hα u_err‖
        ≤ (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) * δ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (spectralFilter_opNorm_le G hS hα) hyδ (norm_nonneg _) (by positivity))
      _ = Real.sqrt (G.stabConst * G.filtBound) * (Real.sqrt α)⁻¹ * δ := by ring
      _ ≤ Real.sqrt (G.stabConst * G.filtBound) *
            (Real.sqrt γ * (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1)) * (ρ / δ) ^ (1 / (2 * ν + 1))) *
            δ := by gcongr
      _ = Real.sqrt (G.stabConst * G.filtBound) * Real.sqrt γ *
            (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1)) * ((ρ / δ) ^ (1 / (2 * ν + 1)) * δ) := by ring
      _ = Real.sqrt (G.stabConst * G.filtBound) * Real.sqrt γ *
            (C_lo / (τ - 1)) ^ (1 / (2 * ν + 1)) *
            ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
          rw [rpow_inv_ratio_mul_delta'' hρ hδ hν₀]; ring
  linarith

/-- Optimal Hölder convergence rate for Morozov discrepancy parameter choice with general
qualification-`G.qual` spectral filters (`0 < ν`, `ν + 1/2 ≤ G.qual`, `G.resBound ≤ 1`). -/
theorem morozovDiscrepancy_spectralFilter_optimalRate (G : SpectralFilterFamily)
    (hG : G.resBound ≤ 1) (hS : T.IsSingularSystem σ v u) {ν τ ρ δ α : ℝ}
    (hν₀ : 0 < ν) (hνq : ν + 1 / 2 ≤ G.qual) (hτ : 1 < τ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hα : 0 < α) {w x_exact : H₁} (hw : ‖w‖ ≤ ρ)
    (hsrc : x_exact = normalOpPow T ν w) {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor : ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ = τ * δ) :
    ((τ - 1) * δ /
      ((G.qualConst ^ ((ν + 1 / 2) / G.qual) * G.resBound ^ (1 - (ν + 1 / 2) / G.qual)) *
        ρ)) ^ (2 / (2 * ν + 1)) ≤ α ∧
    ‖spectralFilterSolution G hS hα yδ - x_exact‖ ≤
      ((τ + 1) ^ (2 * ν / (2 * ν + 1)) +
          Real.sqrt (G.stabConst * G.filtBound) *
            ((G.qualConst ^ ((ν + 1 / 2) / G.qual) *
              G.resBound ^ (1 - (ν + 1 / 2) / G.qual)) / (τ - 1)) ^ (1 / (2 * ν + 1))) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  let Cq' : ℝ := G.qualConst ^ ((ν + 1 / 2) / G.qual) * G.resBound ^ (1 - (ν + 1 / 2) / G.qual)
  have hlo := morozov_param_lower_bound_spectralFilter G hG hS hν₀ hνq hτ hρ hδ hα hw hsrc hyδ
    hmor.ge
  have hCq'_pos : 0 < Cq' := by
    by_contra hle; have h0 : Cq' = 0 := le_antisymm (not_lt.mp hle)
      (mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _) (Real.rpow_nonneg G.resBound_nonneg _))
    have htri := norm_apply_spectralFilter_exact_bias_le G hS hα hν₀ hνq hw hsrc
    change ‖T (spectralFilterSolution G hS hα (T x_exact) - x_exact)‖ ≤
      Cq' * α ^ (ν + 1 / 2) * ρ at htri
    rw [h0, zero_mul, zero_mul] at htri
    have hsp : T (spectralFilterSolution G hS hα yδ) - yδ =
        T (spectralFilterSolution G hS hα (T x_exact) - x_exact) +
          (T (spectralFilterSolution G hS hα (yδ - T x_exact)) - (yδ - T x_exact)) := by
      have hsol : spectralFilterSolution G hS hα yδ =
          spectralFilterSolution G hS hα (T x_exact) +
            spectralFilterSolution G hS hα (yδ - T x_exact) := by
        simp only [spectralFilterSolution_def, ← map_add, add_sub_cancel]
      rw [hsol, map_add, map_sub]; abel
    have hbad := hmor.symm.le.trans ((hsp ▸ norm_add_le _ _).trans
      (add_le_add htri ((norm_apply_spectralFilter_sub_le G hG hS hα _).trans hyδ)))
    linarith [mul_pos (sub_pos.mpr hτ) hδ]
  have hlo' : ((τ - 1) * δ / (Cq' * ρ)) ^ (2 / (2 * ν + 1)) ≤ 1 * α := (one_mul α).symm ▸ hlo
  have hrate := morozov_rate_from_bounds G hG hS hν₀ hτ hρ hδ hα (γ := 1) zero_lt_one hCq'_pos
    hlo' hw hsrc hyδ hmor.le
  exact ⟨hlo, by simpa only [Real.sqrt_one, mul_one] using hrate⟩

/-- Existence of a discrete Morozov discrepancy cutoff parameter `α > 0` for Truncated SVD
such that `‖T (x_α^δ) - yδ‖ ≤ τ * δ` and `τ * δ < ‖T (x_β^δ) - yδ‖` for every `β > α`. -/
theorem exists_truncatedSvd_morozov_param (ν₀ : ℝ) (hν₀ : 0 < ν₀)
    (hS : T.IsSingularSystem σ v u) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) (hnorm : τ * δ < ‖yδ‖) :
    ∃ (α : ℝ) (hα : 0 < α),
      ‖T (spectralFilterSolution (truncatedSvdFilterFamily ν₀ hν₀) hS hα yδ) - yδ‖ ≤ τ * δ ∧
      ∀ (β : ℝ) (hβ : α < β), τ * δ < ‖T (spectralFilterSolution
        (truncatedSvdFilterFamily ν₀ hν₀) hS (hα.trans hβ) yδ) - yδ‖ := by
  let G := truncatedSvdFilterFamily ν₀ hν₀
  let S : Set ℝ := {α : ℝ | ∃ hα : 0 < α, ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ ≤ τ * δ}
  have hS_ne : S.Nonempty := by
    obtain ⟨α₁, hα₁, hle⟩ := exists_small_morozov_param G
      (truncatedSvdFilterFamily_resBound ν₀ hν₀).le hS hτ hδ hyδ
    exact ⟨α₁, ⟨hα₁, hle⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖T‖ ^ 2, fun α ⟨hα, hle⟩ ↦ ?_⟩; by_contra hgt
    have hlt : ‖T‖ ^ 2 < α := not_le.mp hgt
    have hzero : spectralFilterSolution G hS hα yδ = 0 := by
      rw [spectralFilterSolution_apply]
      have hterm : (fun i : ι ↦ (σ i * G.filter α (σ i ^ 2) * ⟪u i, yδ⟫_ℝ) • v i) = fun _ ↦ 0 := by
        ext i; simp [G, truncatedSvdFilter_of_lt ((pow_le_pow_left₀ (hS.sigma_nonneg i)
          (hS.sigma_le_opNorm i) 2).trans_lt hlt)]
      rw [hterm, tsum_zero]
    rw [hzero, map_zero, zero_sub, norm_neg] at hle; linarith
  set αs : ℝ := sSup S
  obtain ⟨α₁, hα₁, hle₁⟩ := hS_ne
  have hαs_pos : 0 < αs := lt_of_lt_of_le hα₁ (le_csSup hS_bdd ⟨hα₁, hle₁⟩)
  have hαs_mem : ‖T (spectralFilterSolution G hS hαs_pos yδ) - yδ‖ ≤ τ * δ := by
    by_cases hmem : αs ∈ S
    · rcases hmem with ⟨hαs', hle⟩; exact hle
    · let D : ℝ → ℝ := fun α ↦ (∑' i, (if σ i ^ 2 < α then ⟪u i, yδ⟫_ℝ ^ 2 else 0)) +
          ‖((LinearMap.ker (T.adjoint : H₂ →ₗ[ℝ] H₁)).starProjection yδ : H₂)‖ ^ 2
      have hD_eq : ∀ {α : ℝ} (hα : 0 < α),
          ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ ^ 2 = D α := fun {α} hα ↦ by
        have hres := hS.norm_apply_sub_sq_eq (spectralFilterSolution G hS hα yδ) yδ
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hres
        rw [hres]; congr 1; congr 1 with i
        have hv_eq := hasSum_inner_orthonormal hS.orthonormal_right
          (hasSum_spectralFilter_coord G hS hα yδ) i
        rw [hv_eq, show σ i * (σ i * G.filter α (σ i ^ 2) * ⟪u i, yδ⟫_ℝ) - ⟪u i, yδ⟫_ℝ =
            -(1 - σ i ^ 2 * truncatedSvdFilter α (σ i ^ 2)) * ⟪u i, yδ⟫_ℝ by
            rw [show G.filter =
              truncatedSvdFilter from truncatedSvdFilterFamily_filter ν₀ hν₀]; ring]
        by_cases hlt : σ i ^ 2 < α
        · simp [hlt, Real.norm_eq_abs, sq_abs]
        · have hle := not_lt.mp hlt
          simp [truncatedSvdFilter_of_le hle, hlt, mul_inv_cancel₀ (lt_of_lt_of_le hα hle).ne']
      have hD_lim : Tendsto D (𝓝[<] αs) (𝓝 (D αs)) := by
        have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] αs)
          (f := fun α i ↦ if σ i ^ 2 < α then ⟪u i, yδ⟫_ℝ ^ 2 else 0)
          (g := fun i ↦ if σ i ^ 2 < αs then ⟪u i, yδ⟫_ℝ ^ 2 else 0)
          (summable_sq_inner hS.orthonormal_left yδ) (fun i ↦ by
            by_cases hlt : σ i ^ 2 < αs
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Ioo_mem_nhdsLT hlt] with α hα
              exact (ite_eq_left_iff.mpr fun h ↦ absurd hα.1 h).symm
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with α (hα : α < αs)
              exact (ite_eq_right_iff.mpr fun h ↦
                absurd h (not_lt.mpr (hα.le.trans (not_lt.mp hlt)))).symm)
          (by filter_upwards with α i; split_ifs <;> simp [sq_nonneg])
        exact ht.add tendsto_const_nhds
      have hfreq : ∃ᶠ α in 𝓝[<] αs, D α ≤ (τ * δ) ^ 2 := by
        rw [Filter.frequently_iff]; intro U hU
        rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hεU⟩
        obtain ⟨α, hα_mem, haα⟩ := exists_lt_of_lt_csSup
          (⟨α₁, ⟨hα₁, hle₁⟩⟩ : S.Nonempty) (sub_lt_self αs hε)
        rcases hα_mem with ⟨hα, hle⟩
        have hlt : α < αs := lt_of_le_of_ne (le_csSup hS_bdd ⟨hα, hle⟩) fun heq ↦
          hmem (heq ▸ ⟨hα, hle⟩)
        refine ⟨α, hεU ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;>
          linarith, hlt⟩, ?_⟩
        rw [← hD_eq hα]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hD_le : D αs ≤ (τ * δ) ^ 2 :=
        isClosed_Iic.mem_of_frequently_of_tendsto hfreq hD_lim
      rw [← hD_eq hαs_pos] at hD_le
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hD_le
  refine ⟨αs, hαs_pos, hαs_mem, fun β hβ ↦ ?_⟩
  by_contra hle
  exact absurd (le_csSup hS_bdd ⟨hαs_pos.trans hβ, not_lt.mp hle⟩) (not_le_of_gt hβ)

/-- Optimal Hölder convergence rate for discrete Truncated SVD discrepancy stopping for ALL `ν > 0`:
if `‖T x_α^δ - yδ‖ ≤ τ * δ` and `τ * δ ≤ ‖T x_{γ α}^δ - yδ‖` (`γ ≥ 1`), then
`((τ - 1) δ / ρ)^{2/(2ν+1)} ≤ γ α` and `‖x_α^δ - x†‖ ≤ C ρ^{1/(2ν+1)} δ^{2ν/(2ν+1)}`. -/
theorem truncatedSvd_morozovDiscrepancy_optimalRate
    (hS : T.IsSingularSystem σ v u) {ν τ ρ δ α γ : ℝ}
    (hν₀ : 0 < ν) (hτ : 1 < τ) (hρ : 0 < ρ) (hδ : 0 < δ) (hα : 0 < α) (hγ : 1 ≤ γ)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor_le : ‖T (spectralFilterSolution (truncatedSvdFilterFamily (ν + 1 / 2) (by positivity))
        hS hα yδ) - yδ‖ ≤ τ * δ)
    (hmor_ge : τ * δ ≤ ‖T (spectralFilterSolution (truncatedSvdFilterFamily (ν + 1 / 2)
        (by positivity)) hS (mul_pos (by positivity : 0 < γ) hα) yδ) - yδ‖) :
    ((τ - 1) * δ / ρ) ^ (2 / (2 * ν + 1)) ≤ γ * α ∧
    ‖spectralFilterSolution (truncatedSvdFilterFamily (ν + 1 / 2) (by positivity)) hS hα yδ -
        x_exact‖ ≤
      ((τ + 1) ^ (2 * ν / (2 * ν + 1)) + Real.sqrt γ / (τ - 1) ^ (1 / (2 * ν + 1))) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  let G := truncatedSvdFilterFamily (ν + 1 / 2) (by positivity)
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hlo := morozov_param_lower_bound_spectralFilter G
    (truncatedSvdFilterFamily_resBound _ _).le hS hν₀
    (truncatedSvdFilterFamily_qual _ _).ge hτ hρ hδ
    (mul_pos hγ_pos hα) hw hsrc hyδ hmor_ge
  simp only [G, truncatedSvdFilterFamily_qualConst, truncatedSvdFilterFamily_resBound,
    Real.one_rpow, mul_one, one_mul] at hlo
  refine ⟨hlo, ?_⟩
  have hrate := morozov_rate_from_bounds G (truncatedSvdFilterFamily_resBound _ _).le hS
    hν₀ hτ hρ hδ hα hγ_pos zero_lt_one
    (by simpa only [one_mul] using hlo) hw hsrc hyδ hmor_le
  simp only [G, truncatedSvdFilterFamily_stabConst, truncatedSvdFilterFamily_filtBound,
    mul_one, Real.sqrt_one, one_mul] at hrate
  rw [one_div (τ - 1), Real.inv_rpow (sub_pos.mpr hτ).le, ← div_eq_mul_inv] at hrate
  exact hrate

end MorozovPrinciple

/-! ### 5. Converse-Optimality, Saturation, Minimax Lower Bound, and 2D Witnesses -/

section ConverseAndSaturation

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}

/-- Residual lower bound for Truncated SVD on `0 ≤ λ < α`. -/
theorem truncatedSvdFilter_residual_ge_of_lt {α lam : ℝ} (h : lam < α) :
    1 ≤ |1 - lam * truncatedSvdFilter α lam| := by
  rw [truncatedSvdFilter_of_lt h, mul_zero, sub_zero, abs_one]

/-- Residual lower bound `e⁻¹ ≤ |1 - λ g_α(λ)|` for Showalter on `0 ≤ λ ≤ α`. -/
theorem showalterFilter_residual_ge_of_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hle : lam ≤ α) : Real.exp (-1) ≤ |1 - lam * showalterFilter α lam| := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [zero_mul, sub_zero, abs_one, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  · rw [showalterFilter_of_ne_zero α hlam_pos.ne', mul_div_cancel₀ _ hlam_pos.ne',
      sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff]; exact (div_le_one hα).mpr hle)

/-- Residual lower bound `(1/2)^m ≤ |1 - λ g_{m,α}(λ)|` for `m`-Iterated Tikhonov on `0 ≤ λ ≤ α`.
-/
theorem iteratedTikhonovFilter_residual_ge_of_le (m : ℕ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) (hle : lam ≤ α) :
    (1 / 2 : ℝ) ^ m ≤ |1 - lam * iteratedTikhonovFilter m α lam| := by
  rw [iteratedTikhonovFilter_residual m (by linarith),
    abs_of_nonneg (pow_nonneg (div_nonneg hα.le (by linarith)) m)]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [one_div, inv_eq_one_div, div_le_div_iff₀ zero_lt_two (by linarith)]; linarith

/-- Converse source-condition theorem: if `G` satisfies the lower residual bound
`c₀ ≤ |1 - λ g_α(λ)|` on `0 ≤ λ < α` (`c₀ > 0`) and `x_exact ∈ (ker T)ᗮ` achieves
`‖R_α(T x_exact) - x_exact‖ ≤ C α^μ` as `α → 0⁺`, then `x_exact = normalOpPow T ν w`
for EVERY `0 < ν < μ`. -/
theorem spectralFilter_converse_sourceCondition (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ {α lam : ℝ}, 0 < α → 0 ≤ lam → lam < α → c₀ ≤ |1 - lam * G.filter α lam|)
    {x_exact : H₁} (hx : x_exact ∈ (LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ)
    {C μ : ℝ} (_hC : 0 ≤ C) (_hμ : 0 < μ)
    (hrate : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ (hα : 0 < α),
      ‖spectralFilterSolution G hS hα (T x_exact) - x_exact‖ ≤ C * α ^ μ)
    {ν : ℝ} (hν₀ : 0 < ν) (hνμ : ν < μ) :
    ∃ w : H₁, x_exact = normalOpPow T ν w := by
  classical
  rcases Metric.mem_nhdsWithin_iff.mp hrate with ⟨r, hr, hr_rate⟩
  set α₁ : ℝ := r / 2
  have hα₁ : 0 < α₁ := by positivity
  have hα₁_lt : α₁ < r := half_lt_self hr
  let α_seq : ℕ → ℝ := fun k ↦ α₁ * (1 / 2 : ℝ) ^ k
  have hα_pos : ∀ k : ℕ, 0 < α_seq k := fun k ↦ by dsimp only [α_seq]; positivity
  have hα_rate : ∀ k : ℕ,
      ‖spectralFilterSolution G hS (hα_pos k) (T x_exact) - x_exact‖ ≤ C * (α_seq k) ^ μ := by
    intro k
    have hle : α_seq k ≤ α₁ :=
      mul_le_of_le_one_right hα₁.le (pow_le_one₀ (by positivity) (by norm_num))
    exact hr_rate ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hα_pos k)]; linarith,
      hα_pos k⟩ (hα_pos k)
  let c : ι → ℝ := fun i ↦ (σ i ^ 2) ^ (-ν) * ⟪v i, x_exact⟫_ℝ
  have hhasSum_err : ∀ k : ℕ, HasSum (fun i ↦
      (-((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ)) • v i)
      (spectralFilterSolution G hS (hα_pos k) (T x_exact) - x_exact) := fun k ↦ by
    have hsub := (hasSum_spectralFilterSolution_exact G hS (hα_pos k) x_exact).sub
      (hS.hasSum_of_mem_ker_orthogonal hx)
    have hfg : (fun i ↦ ((σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) • v i -
          ⟪v i, x_exact⟫_ℝ • v i) =
        fun i ↦ (-((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ)) • v i := by
      ext i; rw [← sub_smul]; congr 1; ring
    rwa [hfg] at hsub
  have hshell_bound : ∀ k : ℕ, ∀ s : Finset ι,
      (∀ i ∈ s, α_seq k / 2 ≤ σ i ^ 2 ∧ σ i ^ 2 < α_seq k) →
      ∑ i ∈ s, c i ^ 2 ≤ (2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν)) *
        ((1 / 2 : ℝ) ^ (2 * (μ - ν))) ^ k := by
    intro k s hs
    have hcoeff_bd : ∀ i ∈ s, ((σ i ^ 2) ^ (-ν)) ^ 2 ≤
        (2 ^ ν * (α_seq k) ^ (-ν) / c₀) ^ 2 * (1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) ^ 2 := by
      intro i hi
      have hlo := (hs i hi).1
      have hhi := (hs i hi).2
      have hrpow_le : (σ i ^ 2) ^ (-ν) ≤ (α_seq k / 2) ^ (-ν) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      have hrpow_eq : (α_seq k / 2) ^ (-ν) = 2 ^ ν * (α_seq k) ^ (-ν) := by
        rw [div_eq_mul_inv, Real.mul_rpow (hα_pos k).le (by positivity), ← Real.rpow_neg_one,
          ← Real.rpow_mul zero_le_two, neg_one_mul, neg_neg, mul_comm]
      have hres_ge : 1 ≤ |1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)| / c₀ :=
        (one_le_div hc₀).mpr (hlow (hα_pos k) (sq_nonneg _) hhi)
      have hprod : (σ i ^ 2) ^ (-ν) ≤
          (2 ^ ν * (α_seq k) ^ (-ν) / c₀) * |1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)| := by
        calc (σ i ^ 2) ^ (-ν) ≤ 2 ^ ν * (α_seq k) ^ (-ν) * 1 := by linarith
          _ ≤ (2 ^ ν * (α_seq k) ^ (-ν)) *
                (|1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)| / c₀) :=
              mul_le_mul_of_nonneg_left hres_ge (by positivity)
          _ = (2 ^ ν * (α_seq k) ^ (-ν) / c₀) *
                |1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)| := by ring
      simpa only [mul_pow, sq_abs] using
        pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) hprod 2
    have hsum_err : ∑ i ∈ s, ((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) *
        ⟪v i, x_exact⟫_ℝ) ^ 2 ≤ (C * (α_seq k) ^ μ) ^ 2 := by
      have hparseval :=
        tsum_sq_eq_norm_sq_of_hasSum_orthonormal hS.orthonormal_right (hhasSum_err k)
      have hterm_summable : Summable fun i ↦
          ((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) ^ 2 := by
        refine ((summable_sq_inner hS.orthonormal_right x_exact).mul_left
          (G.resBound ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
        rw [mul_pow]
        have h1 : (1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) ^ 2 ≤ G.resBound ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            (G.abs_residual_le (hα_pos k) (sq_nonneg _)) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hs_le := hterm_summable.sum_le_tsum (s := s) (fun _ _ ↦ sq_nonneg _)
      have htsum_eq : (∑' i, ((1 -
        σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) ^ 2) =
          ‖spectralFilterSolution G hS (hα_pos k) (T x_exact) - x_exact‖ ^ 2 := by
        rw [hparseval]; congr 1 with i; ring
      rw [htsum_eq] at hs_le
      exact hs_le.trans (pow_le_pow_left₀ (norm_nonneg _) (hα_rate k) 2)
    calc ∑ i ∈ s, c i ^ 2
        = ∑ i ∈ s, ((σ i ^ 2) ^ (-ν)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
      _ ≤ ∑ i ∈ s, (2 ^ ν * (α_seq k) ^ (-ν) / c₀) ^ 2 *
            ((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_pow (1 - _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcoeff_bd i hi) (sq_nonneg _)
      _ = (2 ^ ν * (α_seq k) ^ (-ν) / c₀) ^ 2 *
            ∑ i ∈ s, ((1 - σ i ^ 2 * G.filter (α_seq k) (σ i ^ 2)) * ⟪v i, x_exact⟫_ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 ^ ν * (α_seq k) ^ (-ν) / c₀) ^ 2 * (C * (α_seq k) ^ μ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_err (sq_nonneg _)
      _ = (2 ^ ν * C / c₀) ^ 2 * ((α_seq k) ^ (-ν) * (α_seq k) ^ μ) ^ 2 := by ring
      _ = (2 ^ ν * C / c₀) ^ 2 * ((α_seq k) ^ (μ - ν)) ^ 2 := by
          rw [← Real.rpow_add (hα_pos k), neg_add_eq_sub]
      _ = (2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν)) * ((1 / 2 : ℝ) ^ (2 * (μ - ν))) ^ k := by
          dsimp only [α_seq]
          rw [← Real.rpow_two ((α₁ * (1 / 2 : ℝ) ^ k) ^ (μ - ν)), ← Real.rpow_mul (by positivity),
            mul_comm (μ - ν) 2, Real.mul_rpow hα₁.le (by positivity),
            ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (2 * (μ - ν))) k,
            ← Real.rpow_mul (by positivity), mul_assoc]
          congr 2; ring
  set q : ℝ := (1 / 2 : ℝ) ^ (2 * (μ - ν))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set B_low : ℝ := (2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν)) / (1 - q)
  set B_top : ℝ := α₁ ^ (-2 * ν) * ‖x_exact‖ ^ 2
  have hc_sum : Summable fun i ↦ c i ^ 2 := by
    refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := B_top + B_low) fun s ↦ ?_
    let sTop := s.filter fun i ↦ α₁ ≤ σ i ^ 2
    let sLow := s.filter fun i ↦ σ i ^ 2 < α₁
    have hs_split : ∑ i ∈ s, c i ^ 2 = (∑ i ∈ sTop, c i ^ 2) + ∑ i ∈ sLow, c i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ α₁ ≤ σ i ^ 2)]
      simp only [sTop, sLow, not_le]
    have hsTop_le : ∑ i ∈ sTop, c i ^ 2 ≤ B_top := by
      calc ∑ i ∈ sTop, c i ^ 2
          = ∑ i ∈ sTop, ((σ i ^ 2) ^ (-ν)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
        _ ≤ ∑ i ∈ sTop, (α₁ ^ (-ν)) ^ 2 * ⟪v i, x_exact⟫_ℝ ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _)
              (Real.rpow_le_rpow_of_nonpos hα₁ (Finset.mem_filter.mp hi).2 (by linarith)) 2
        _ = α₁ ^ (-2 * ν) * ∑ i ∈ sTop, ⟪v i, x_exact⟫_ℝ ^ 2 := by
            rw [← Finset.mul_sum, ← Real.rpow_two (α₁ ^ (-ν)), ← Real.rpow_mul hα₁.le]; ring_nf
        _ ≤ B_top := mul_le_mul_of_nonneg_left
            (((summable_sq_inner hS.orthonormal_right x_exact).sum_le_tsum (s := sTop)
              (fun _ _ ↦ sq_nonneg _)).trans (tsum_norm_sq_inner_right_le hS x_exact))
            (Real.rpow_nonneg hα₁.le _)
    have hsLow_le : ∑ i ∈ sLow, c i ^ 2 ≤ B_low := by
      by_cases hne : sLow.Nonempty
      · set mσ : ℝ := sLow.inf' hne (fun i ↦ σ i ^ 2)
        have hmσ_pos : 0 < mσ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ sq_pos_of_pos (hS.pos i)
        obtain ⟨K, hK⟩ :=
          exists_pow_lt_of_lt_one (div_pos hmσ_pos hα₁) (by norm_num : (1 / 2 : ℝ) < 1)
        have hK_lt : ∀ i ∈ sLow, α_seq K < σ i ^ 2 := fun i hi ↦ by
          have h1 : α_seq K < mσ := by dsimp only [α_seq]; rwa [← lt_div_iff₀' hα₁]
          exact h1.trans_le (Finset.inf'_le _ hi)
        let shell : ℕ → Finset ι :=
          fun k ↦ sLow.filter fun i ↦ α_seq k / 2 ≤ σ i ^ 2 ∧ σ i ^ 2 < α_seq k
        have hsLow_sub : sLow ⊆ (Finset.range K).biUnion shell := fun i hi ↦ by
          have hi_lt : σ i ^ 2 < α_seq 0 := by simpa [α_seq] using (Finset.mem_filter.mp hi).2
          let S_i := (Finset.range K).filter fun k ↦ σ i ^ 2 < α_seq k
          have hK_pos : 0 < K := by
            rcases Nat.eq_zero_or_pos K with rfl | hKp
            · have := hK_lt i hi; simp [α_seq] at this; linarith
            · exact hKp
          have hSi_ne : S_i.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, hi_lt⟩⟩
          set k := S_i.max' hSi_ne
          have hk_mem := Finset.mem_filter.mp (S_i.max'_mem hSi_ne)
          refine Finset.mem_biUnion.mpr ⟨k, hk_mem.1, Finset.mem_filter.mpr ⟨hi, ?_, hk_mem.2⟩⟩
          have hk_half : α_seq k / 2 = α_seq (k + 1) := by dsimp only [α_seq]; rw [pow_succ]; ring
          rw [hk_half]
          by_cases hk1 : k + 1 < K
          · by_contra hgt
            have hk1_mem : k + 1 ∈ S_i :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, not_le.mp hgt⟩
            exact absurd (S_i.le_max' (k + 1) hk1_mem) (Nat.not_succ_le_self k)
          · have hk1_eq : k + 1 = K := le_antisymm (Finset.mem_range.mp hk_mem.1) (not_lt.mp hk1)
            rw [hk1_eq]; exact (hK_lt i hi).le
        have hbi_le : ∀ t : Finset ℕ,
            ∑ i ∈ t.biUnion shell, c i ^ 2 ≤ ∑ k ∈ t, ∑ i ∈ shell k, c i ^ 2 := fun t ↦ by
          induction t using Finset.induction with
          | empty => simp
          | insert k t hkt ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hkt]
              have hui := Finset.sum_union_inter (s₁ := shell k) (s₂ := t.biUnion shell)
                (f := fun i ↦ c i ^ 2)
              have hinter : 0 ≤ ∑ i ∈ shell k ∩ t.biUnion shell, c i ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              linarith
        have hsum_shells : ∑ i ∈ sLow, c i ^ 2 ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, c i ^ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsLow_sub fun _ _ _ ↦ sq_nonneg _).trans
            (hbi_le (Finset.range K))
        have hsum_bd : ∑ k ∈ Finset.range K, ∑ i ∈ shell k, c i ^ 2 ≤
            ∑ k ∈ Finset.range K, (2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν)) * q ^ k :=
          Finset.sum_le_sum fun k _ ↦
            hshell_bound k (shell k) fun _ hi ↦ (Finset.mem_filter.mp hi).2
        have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
          rw [geom_sum_eq hq1.ne, show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
            field_simp [sub_ne_zero.mpr hq1.ne, sub_ne_zero.mpr hq1.ne']; ring]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 K)) (sub_pos.mpr hq1).le
        calc ∑ i ∈ sLow, c i ^ 2
            ≤ ((2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν))) * ∑ k ∈ Finset.range K, q ^ k := by
              rw [Finset.mul_sum]; exact hsum_shells.trans hsum_bd
          _ ≤ ((2 ^ ν * C / c₀) ^ 2 * α₁ ^ (2 * (μ - ν))) * (1 / (1 - q)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = B_low := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact div_nonneg (by positivity) (sub_pos.mpr hq1).le
    linarith
  have hmem2 : Memℓp c 2 := by
    rw [memℓp_gen_iff (ENNReal.toReal_pos (by norm_num) (by norm_num))]
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using hc_sum
  let w : H₁ := hS.orthonormal_right.orthogonalFamily.linearIsometry ⟨c, hmem2⟩
  refine ⟨w, ?_⟩
  have hw_sum : HasSum (fun i ↦ c i • v i) w := by
    rw [show w = ∑' i, c i • v i from
      hS.orthonormal_right.orthogonalFamily.linearIsometry_apply ⟨c, hmem2⟩]
    exact (hS.orthonormal_right.orthogonalFamily.summable_of_lp ⟨c, hmem2⟩).hasSum
  have hmap : HasSum (fun i ↦ normalOpPow T ν (c i • v i)) (normalOpPow T ν w) :=
    hw_sum.map (normalOpPow T ν).toAddMonoidHom (normalOpPow T ν).continuous
  have hfg : (fun i ↦ normalOpPow T ν (c i • v i)) = fun i ↦ ⟪v i, x_exact⟫_ℝ • v i := by
    ext i; rw [map_smul, normalOpPow_right hS hν₀ i, smul_smul]; dsimp only [c]
    rw [mul_right_comm, ← Real.rpow_add (sq_pos_of_pos (hS.pos i)), neg_add_cancel, Real.rpow_zero,
      one_mul]
  rw [hfg] at hmap
  exact (hS.hasSum_of_mem_ker_orthogonal hx).unique hmap

end ConverseAndSaturation

section SaturationAndMinimax

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Order-`m` iterated Tikhonov bias lower bound `(‖x‖ / (‖T‖^2 + α)^m) α^m ≤ ‖x_{m,α} - x‖`. -/
theorem iteratedTikhonov_exact_sub_norm_ge (T : H₁ →L[ℝ] H₂) (x_exact : H₁) {α : ℝ} (hα : 0 < α)
    (m : ℕ) :
    (‖x_exact‖ / (‖T‖ ^ 2 + α) ^ m) * α ^ m ≤
      ‖iteratedTikhonov T α (T x_exact) m - x_exact‖ := by
  have hsa := isSelfAdjoint_normalOp T
  have hc_m : ContinuousOn (iteratedTikhonovFilter m α) (spectrum ℝ (normalOp T)) :=
    (continuousOn_iteratedTikhonovFilter_left m hα).mono fun t ht ↦ spectrum_normalOp_nonneg T ht
  have hc_res : ContinuousOn (fun t : ℝ ↦ (α / (t + α)) ^ m) (spectrum ℝ (normalOp T)) :=
    (ContinuousOn.div₀ continuousOn_const (by fun_prop) fun t ht ↦ by
      linarith [spectrum_normalOp_nonneg T ht]).pow m
  have hsub : iteratedTikhonov T α (T x_exact) m - x_exact =
      -cfc (fun t : ℝ ↦ (α / (t + α)) ^ m) (normalOp T) x_exact := by
    have h1 : x_exact = cfc (fun _ : ℝ ↦ (1 : ℝ)) (normalOp T) x_exact := by
      rw [cfc_const_one ℝ (normalOp T) hsa, one_apply_eq_self]
    rw [iteratedTikhonov_eq_cfc T hα (T x_exact) m, ← normalOp_apply T x_exact,
      ← mul_apply_eq_comp, show cfc (iteratedTikhonovFilter m α) (normalOp T) * normalOp T =
        cfc (fun t : ℝ ↦ t * iteratedTikhonovFilter m α t) (normalOp T) by
        nth_rw 2 [← cfc_id' ℝ (normalOp T) hsa]
        rw [← cfc_mul (iteratedTikhonovFilter m α) (fun t : ℝ ↦ t) (normalOp T) hc_m (by fun_prop)]
        exact cfc_congr fun t _ ↦ mul_comm _ _]
    conv_lhs => arg 2; rw [h1]
    rw [← sub_apply, ← cfc_sub (fun t : ℝ ↦ t * iteratedTikhonovFilter m α t)
        (fun _ : ℝ ↦ (1 : ℝ)) (normalOp T) (continuousOn_id.mul hc_m) continuousOn_const,
      ← neg_apply, ← cfc_neg]
    congr 1; refine cfc_congr fun t ht ↦ ?_
    rw [← neg_sub (1 : ℝ),
      iteratedTikhonovFilter_residual m (by linarith [spectrum_normalOp_nonneg T ht])]
  set c : ℝ := (α / (‖T‖ ^ 2 + α)) ^ m
  have hc_nn : 0 ≤ c := pow_nonneg (div_nonneg hα.le (by positivity)) m
  have hmono : c ^ 2 • (1 : H₁ →L[ℝ] H₁) ≤
      cfc (fun t : ℝ ↦ ((α / (t + α)) ^ m) ^ 2) (normalOp T) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const (c ^ 2) (normalOp T) hsa]
    refine cfc_mono (fun t ht ↦ ?_) continuousOn_const (hc_res.pow 2)
    refine pow_le_pow_left₀ hc_nn ?_ 2
    exact pow_le_pow_left₀ (div_nonneg hα.le (by positivity))
      (div_le_div_of_nonneg_left hα.le (by linarith [spectrum_normalOp_nonneg T ht])
        (by linarith [spectrum_normalOp_le T ht])) m
  have hsq_eq : ‖cfc (fun t : ℝ ↦ (α / (t + α)) ^ m) (normalOp T) x_exact‖ ^ 2 =
      ⟪x_exact, cfc (fun t : ℝ ↦ ((α / (t + α)) ^ m) ^ 2) (normalOp T) x_exact⟫_ℝ := by
    let B : H₁ →L[ℝ] H₁ := cfc (fun t : ℝ ↦ (α / (t + α)) ^ m) (normalOp T)
    change ‖B x_exact‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      (cfc_predicate (fun t : ℝ ↦ (α / (t + α)) ^ m) (normalOp T)).adjoint_eq,
      ← mul_apply_eq_comp, ← cfc_mul _ _ (normalOp T) hc_res hc_res,
      show (fun t : ℝ ↦ (α / (t + α)) ^ m * (α / (t + α)) ^ m) =
        fun t ↦ ((α / (t + α)) ^ m) ^ 2 from funext fun t ↦ (sq _).symm]
  have hnn := (ContinuousLinearMap.le_def.mp hmono).2 x_exact
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
  have hsq : (c * ‖x_exact‖) ^ 2 ≤
      ‖cfc (fun t : ℝ ↦ (α / (t + α)) ^ m) (normalOp T) x_exact‖ ^ 2 := by
    rw [hsq_eq, mul_pow, real_inner_comm]; linarith
  have hle_c := (sq_le_sq₀ (mul_nonneg hc_nn (norm_nonneg _)) (norm_nonneg _)).mp hsq
  rw [hsub, norm_neg]
  exact hle_c.trans_eq' (by dsimp only [c]; rw [div_pow]; ring)

/-- Saturation of order-`m` iterated Tikhonov: `‖x_{m,α}(T x) - x‖ = o(α^m)` implies `x = 0`. -/
theorem eq_zero_of_iteratedTikhonov_exact_sub_littleO (T : H₁ →L[ℝ] H₂) (x_exact : H₁) (m : ℕ)
    (h : Tendsto (fun α : ℝ ↦ ‖iteratedTikhonov T α (T x_exact) m - x_exact‖ / α ^ m)
      (𝓝[>] 0) (𝓝 0)) :
    x_exact = 0 := by
  have hle : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ‖x_exact‖ / (‖T‖ ^ 2 + 1) ^ m ≤
        ‖iteratedTikhonov T α (T x_exact) m - x_exact‖ / α ^ m := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
      with α (hα1 : α < 1) (hα0 : 0 < α)
    have hdiv : ‖x_exact‖ / (‖T‖ ^ 2 + α) ^ m ≤
        ‖iteratedTikhonov T α (T x_exact) m - x_exact‖ / α ^ m :=
      (le_div_iff₀ (pow_pos hα0 m)).mpr (iteratedTikhonov_exact_sub_norm_ge T x_exact hα0 m)
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (by positivity) m)
      (pow_le_pow_left₀ (by positivity) (by linarith) m)).trans hdiv
  have hnorm0 : ‖x_exact‖ / (‖T‖ ^ 2 + 1) ^ m ≤ 0 := ge_of_tendsto h hle
  have hnx : ‖x_exact‖ ≤ 0 :=
    ((div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < ‖T‖ ^ 2 + 1) m)).mp hnorm0).trans_eq
      (zero_mul _)
  exact norm_eq_zero.mp (le_antisymm hnx (norm_nonneg _))

/-- If `‖iteratedTikhonov T α (T x_exact) m - P_{(ker T)ᗮ} x_exact‖ = o(α^m)`, then
`x_exact ∈ ker T`. -/
theorem mem_ker_of_iteratedTikhonov_starProjection_littleO (T : H₁ →L[ℝ] H₂) (x_exact : H₁) (m : ℕ)
    (h : Tendsto (fun α : ℝ ↦
        ‖iteratedTikhonov T α (T x_exact) m -
          ((LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ.starProjection x_exact : H₁)‖ / α ^ m)
      (𝓝[>] 0) (𝓝 0)) :
    x_exact ∈ LinearMap.ker (T : H₁ →ₗ[ℝ] H₂) := by
  set K : Submodule ℝ H₁ := LinearMap.ker (T : H₁ →ₗ[ℝ] H₂)
  set P : H₁ := Kᗮ.starProjection x_exact
  have hTP : T P = T x_exact := by
    have hTx := congrArg T (K.starProjection_add_starProjection_orthogonal x_exact)
    have hK0 : T (K.starProjection x_exact) = 0 :=
      LinearMap.mem_ker.mp (K.starProjection_apply_mem x_exact)
    rw [map_add, hK0, zero_add] at hTx; exact hTx
  have hP0 : P = 0 :=
    eq_zero_of_iteratedTikhonov_exact_sub_littleO T P m (by simpa only [hTP] using h)
  have hadd := K.starProjection_add_starProjection_orthogonal x_exact
  rw [show Kᗮ.starProjection x_exact = (0 : H₁) from hP0, add_zero] at hadd
  rw [← hadd]; exact K.starProjection_apply_mem x_exact

/-- Information-theoretic minimax lower bound for ANY reconstruction map `R : H₂ → H₁` under the
Hölder source set `{x = normalOpPow T ν w | ‖w‖ ≤ ρ}` (`ν > 0`). -/
theorem minimax_holderSource_lowerBound (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) {ν ρ δ lam c : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hlam_lo : c * (δ / ρ) ^ (2 / (2 * ν + 1)) ≤ lam)
    (hlam_hi : lam ≤ (δ / ρ) ^ (2 / (2 * ν + 1)))
    {v : H₁} (hv_norm : ‖v‖ = 1) (hv_eig : normalOp T v = lam • v) :
    ∃ w x_exact : H₁, ∃ yδ : H₂,
      ‖w‖ ≤ ρ ∧ x_exact = normalOpPow T ν w ∧ ‖yδ - T x_exact‖ ≤ δ ∧
        c ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) ≤ ‖R yδ - x_exact‖ := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hlam0 : 0 ≤ lam := (mul_nonneg hc (by positivity)).trans hlam_lo
  have hpow_v : normalOpPow T ν v = (lam ^ ν) • v := by
    rw [normalOpPow_eq_cfc]
    exact cfc_apply_of_eigenvector (isSelfAdjoint_normalOp T)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le) hv_ne hv_eig
  let w₁ : H₁ := ρ • v; let w₂ : H₁ := (-ρ) • v
  let x₁ : H₁ := normalOpPow T ν w₁; let x₂ : H₁ := normalOpPow T ν w₂
  have hx1_eq : x₁ = (ρ * lam ^ ν) • v := by simp only [x₁, w₁, map_smul, hpow_v, smul_smul]
  have hx2_eq : x₂ = -(ρ * lam ^ ν) • v := by
    simp only [x₂, w₂, map_smul, hpow_v, smul_smul, neg_mul]
  have hTx_le : ∀ z : H₁, z = x₁ ∨ z = x₂ → ‖(0 : H₂) - T z‖ ≤ δ := fun z hz ↦ by
    have hTz_sq : ‖T z‖ ^ 2 = (ρ * lam ^ ν) ^ 2 * lam := by
      have hz_pm : ∃ s : ℝ, |s| = 1 ∧ z = (s * (ρ * lam ^ ν)) • v := by
        rcases hz with rfl | rfl
        · exact ⟨1, abs_one, by rw [one_mul, hx1_eq]⟩
        · exact ⟨-1, abs_neg 1 |>.trans abs_one, by rw [neg_one_mul, hx2_eq]⟩
      rcases hz_pm with ⟨s, hs1, rfl⟩
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
        ← normalOp_apply T, map_smul, hv_eig, smul_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      have hs2 : s * s = 1 := by rw [← sq, ← sq_abs, hs1, one_pow]
      calc s * (ρ * lam ^ ν) * lam * (s * (ρ * lam ^ ν))
          = (s * s) * ((ρ * lam ^ ν) ^ 2 * lam) := by ring
        _ = (ρ * lam ^ ν) ^ 2 * lam := by rw [hs2, one_mul]
    have hlam_pow : (lam ^ ν) ^ 2 * lam ≤ (δ / ρ) ^ 2 := by
      have h1 : (lam ^ ν) ^ 2 * lam = lam ^ (2 * ν + 1) := by
        rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
        · rw [Real.zero_rpow hν.ne', zero_pow two_ne_zero, zero_mul, Real.zero_rpow (by positivity)]
        · nth_rw 1 [← Real.rpow_two (lam ^ ν)]; nth_rw 2 [← Real.rpow_one lam]
          rw [← Real.rpow_mul hlam0, mul_comm ν 2, ← Real.rpow_add hlam_pos]
      rw [h1]; refine (Real.rpow_le_rpow hlam0 hlam_hi (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul (div_pos hδ hρ).le,
        show (2 / (2 * ν + 1)) * (2 * ν + 1) = (2 : ℝ) by field_simp, Real.rpow_two]
    have hsq : ‖(0 : H₂) - T z‖ ^ 2 ≤ δ ^ 2 := by
      rw [zero_sub, norm_neg, hTz_sq]
      calc (ρ * lam ^ ν) ^ 2 * lam = ρ ^ 2 * ((lam ^ ν) ^ 2 * lam) := by ring
        _ ≤ ρ ^ 2 * (δ / ρ) ^ 2 := by gcongr
        _ = δ ^ 2 := by field_simp [hρ.ne']
    exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp hsq
  have hlower : c ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) ≤ ρ * lam ^ ν := by
    have h1 : c ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1)) ≤ lam ^ ν := by
      have := Real.rpow_le_rpow (mul_nonneg hc (by positivity)) hlam_lo hν.le
      rwa [Real.mul_rpow hc (by positivity), ← Real.rpow_mul (by positivity),
        show (2 / (2 * ν + 1)) * ν = 2 * ν / (2 * ν + 1) by ring] at this
    calc c ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1))
        = c ^ ν * ((δ / ρ) ^ (2 * ν / (2 * ν + 1)) * ρ) := by
          rw [rpow_ratio_mul_rho'' hδ hρ hν]; ring
      _ = ρ * (c ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1))) := by ring
      _ ≤ ρ * lam ^ ν := mul_le_mul_of_nonneg_left h1 hρ.le
  have hgap : 2 * (ρ * lam ^ ν) ≤ ‖R 0 - x₁‖ + ‖R 0 - x₂‖ := by
    have hdiff : x₁ - x₂ = (2 * (ρ * lam ^ ν)) • v := by
      rw [hx1_eq, hx2_eq, ← sub_smul]; congr 1; ring
    have hnorm_diff : ‖x₁ - x₂‖ = 2 * (ρ * lam ^ ν) := by
      rw [hdiff, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have htri : ‖x₁ - x₂‖ ≤ ‖R 0 - x₂‖ + ‖R 0 - x₁‖ := by
      simpa only [sub_sub_sub_cancel_left] using norm_sub_le (R 0 - x₂) (R 0 - x₁)
    linarith
  by_cases h1 : ρ * lam ^ ν ≤ ‖R 0 - x₁‖
  · exact ⟨w₁, x₁, 0, by simp [w₁, norm_smul, hv_norm, abs_of_pos hρ], rfl,
      hTx_le x₁ (Or.inl rfl), hlower.trans h1⟩
  · exact ⟨w₂, x₂, 0, by simp [w₂, norm_smul, hv_norm, abs_of_pos hρ], rfl,
      hTx_le x₂ (Or.inr rfl), hlower.trans (by linarith [not_le.mp h1])⟩

end SaturationAndMinimax

section TwoDimWitnesses

/-- Canonical singular system for the 2D diagonal operator `diagTwo a b` (`0 < a, b`) along
`EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem isSingularSystem_diagTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagTwo a b).IsSingularSystem (fun i : Fin 2 ↦ if i = 0 then a else b)
      (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  rw [ContinuousLinearMap.isSingularSystem_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨ha, hb⟩, e.orthonormal, e.orthonormal, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
          simp [diagTwo_apply_zero, diagTwo_apply_one, EuclideanSpace.basisFun_apply]
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · rw [adjoint_diagTwo]; ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
          simp [diagTwo_apply_zero, diagTwo_apply_one, EuclideanSpace.basisFun_apply]
  · intro x
    convert hasSum_fintype (fun i : Fin 2 ↦ (σ i * ⟪e i, x⟫_ℝ) • e i) using 1
    ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · dsimp only [e, σ]; simp_rw [Fin.sum_univ_two, EuclideanSpace.basisFun_inner]
      simp [diagTwo_apply_zero, EuclideanSpace.basisFun_apply]
    · dsimp only [e, σ]; simp_rw [Fin.sum_univ_two, EuclideanSpace.basisFun_inner]
      simp [diagTwo_apply_one, EuclideanSpace.basisFun_apply]

private theorem witness_diagTwo_setup :
    let T := diagTwo 1 (1 / 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let δ : ℝ := 1 / 10
    let x_exact := normalOpPow T (3 / 2) (e 0)
    let yδ := T x_exact + δ • e 1
    T x_exact = e 0 ∧ ‖yδ - T x_exact‖ ≤ δ ∧ (2 : ℝ) * δ < ‖yδ‖ := by
  intro T e δ x_exact yδ
  have hx : x_exact = e 0 := by
    dsimp only [x_exact, T]; rw [normalOpPow_diagTwo, one_pow, Real.one_rpow]
    ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [diagTwo_apply_zero, diagTwo_apply_one, e, EuclideanSpace.basisFun_apply]
  have hTx : T x_exact = e 0 := by
    rw [hx]; dsimp only [T]
    ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [diagTwo_apply_zero, diagTwo_apply_one, e, EuclideanSpace.basisFun_apply]
  have hyδ : ‖yδ - T x_exact‖ ≤ δ := by
    dsimp only [yδ]
    rw [add_sub_cancel_left, norm_smul, e.orthonormal.norm_eq_one 1, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have hnorm : (2 : ℝ) * δ < ‖yδ‖ := by
    have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 0, one_pow]
    have hi : ⟪e 0, yδ⟫_ℝ = 1 := by
      dsimp only [yδ]; rw [hTx, inner_add_right, h00, inner_smul_right,
        e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]
    have hge1 : 1 ≤ ‖yδ‖ := hi.symm.le.trans
      ((real_inner_le_norm _ _).trans_eq (by rw [e.orthonormal.norm_eq_one 0, one_mul]))
    exact (by dsimp only [δ]; norm_num : (2 : ℝ) * δ < 1).trans_le hge1
  exact ⟨hTx, hyδ, hnorm⟩

/-- 2D super-saturation witness on `diagTwo 1 (1 / 2)` for `ν = 2`: Truncated SVD, Showalter,
and 2-iterated Tikhonov all achieve `O(δ ^ (4 / 5))`, strictly beating Tikhonov's `ν = 1`
saturation ceiling `O(δ ^ (2 / 3))`. -/
private theorem witness_tsvd_showalter_iteratedTikhonov_superSaturation_2d :
    let T := diagTwo 1 (1 / 2)
    let hS := isSingularSystem_diagTwo zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    ∃ w x_exact : EuclideanSpace ℝ (Fin 2),
      ‖T‖ = 1 ∧ ‖w‖ ≤ 1 ∧ x_exact = normalOpPow T 2 w ∧ x_exact ≠ 0 ∧
      ∀ {δ : ℝ} (hδ : 0 < δ) {yδ : EuclideanSpace ℝ (Fin 2)}, ‖yδ - T x_exact‖ ≤ δ →
        let α := δ ^ (2 / 5 : ℝ)
        have hα : 0 < α := Real.rpow_pos_of_pos hδ _
        ‖spectralFilterSolution (truncatedSvdFilterFamily 2 (by norm_num)) hS hα yδ - x_exact‖ ≤
          2 * δ ^ (4 / 5 : ℝ) ∧
        ‖spectralFilterSolution (showalterFilterFamily 2 (by norm_num)) hS hα yδ - x_exact‖ ≤
          ((2 / Real.exp 1) ^ 2 + 1) * δ ^ (4 / 5 : ℝ) ∧
        ‖iteratedTikhonov T α yδ 2 - x_exact‖ ≤ (1 + Real.sqrt 2) * δ ^ (4 / 5 : ℝ) := by
  intro T hS
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨e 1, normalOpPow T 2 (e 1), opNorm_diagTwo_one_half,
    (e.orthonormal.norm_eq_one 1).le, rfl, ?_, fun {δ} hδ {yδ} hyδ ↦ ?_⟩
  · intro h0
    have h16 : (normalOpPow T 2 (e 1)).ofLp 1 = 1 / 16 := by
      rw [show T = diagTwo 1 (1 / 2) from rfl, normalOpPow_diagTwo, diagTwo_apply_one]
      simp [e, EuclideanSpace.basisFun_apply]; norm_num
    rw [h0] at h16; norm_num at h16
  · have hα_eq : (δ ^ (2 / 5 : ℝ)) = (δ / 1) ^ (2 / (2 * (2 : ℝ) + 1)) := by norm_num
    have hw : ‖e 1‖ ≤ (1 : ℝ) := (e.orthonormal.norm_eq_one 1).le
    have htsvd := spectralFilter_holderSource_optimalRate (truncatedSvdFilterFamily 2 (by norm_num))
      hS (ν := 2) (ρ := 1) (δ := δ) (by norm_num) (truncatedSvdFilterFamily_qual 2 (by norm_num)).ge
      one_pos hδ hα_eq hw rfl hyδ
    have hshow := spectralFilter_holderSource_optimalRate (showalterFilterFamily 2 (by norm_num))
      hS (ν := 2) (ρ := 1) (δ := δ) (by norm_num) (showalterFilterFamily_qual 2 (by norm_num)).ge
      one_pos hδ hα_eq hw rfl hyδ
    have hit := spectralFilter_holderSource_optimalRate
      (iteratedTikhonovFilterFamily 2 (by norm_num)) hS (ν := 2) (ρ := 1) (δ := δ) (by norm_num)
      (by simp only [iteratedTikhonovFilterFamily_qual]; norm_num) one_pos hδ hα_eq hw rfl hyδ
    have halpha : 0 < δ ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hδ _
    dsimp only; rw [iteratedTikhonov_eq_spectralFilterSolution hS halpha yδ (by norm_num : 1 ≤ 2)]
    refine ⟨?_, ?_, ?_⟩
    · convert htsvd using 2
      · simp only [truncatedSvdFilterFamily_qualConst, truncatedSvdFilterFamily_qual,
          truncatedSvdFilterFamily_resBound, truncatedSvdFilterFamily_stabConst,
          truncatedSvdFilterFamily_filtBound]; norm_num
      · congr 1; norm_num
    · convert hshow using 2
      · simp only [showalterFilterFamily_qualConst, showalterFilterFamily_qual,
          showalterFilterFamily_resBound, showalterFilterFamily_stabConst,
          showalterFilterFamily_filtBound]; norm_num
      · congr 1; norm_num
    · convert hit using 2
      · simp only [iteratedTikhonovFilterFamily_qualConst, iteratedTikhonovFilterFamily_qual,
          iteratedTikhonovFilterFamily_resBound, iteratedTikhonovFilterFamily_stabConst,
          iteratedTikhonovFilterFamily_filtBound]; norm_num
      · congr 1; norm_num

/-- 2D Showalter Morozov discrepancy and gradient-flow ODE witness on `diagTwo 1 (1 / 2)` for
`ν = 3 / 2`, achieving `O(δ ^ (3 / 4))` and solving the gradient-flow ODE at `t = α⁻¹`. -/
private theorem witness_showalter_morozov_and_ode_2d :
    let T := diagTwo 1 (1 / 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let G := showalterFilterFamily 2 (by norm_num)
    let hS := isSingularSystem_diagTwo zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    let δ : ℝ := 1 / 10
    let τ : ℝ := 2
    let x_exact := normalOpPow T (3 / 2) (e 0)
    let yδ := T x_exact + δ • e 1
    ∃ (α : ℝ) (hα : 0 < α),
      ‖T (spectralFilterSolution G hS hα yδ) - yδ‖ = τ * δ ∧
      showalterFlow T yδ α⁻¹ = spectralFilterSolution G hS hα yδ ∧
      HasDerivAt (showalterFlow T yδ) (T.adjoint (yδ - T (showalterFlow T yδ α⁻¹))) α⁻¹ ∧
      ((τ - 1) * δ / (2 / Real.exp 1) ^ 2) ^ (1 / 2 : ℝ) ≤ α ∧
      ‖spectralFilterSolution G hS hα yδ - x_exact‖ ≤
        (3 ^ (3 / 4 : ℝ) + ((2 / Real.exp 1) ^ 2) ^ (1 / 4 : ℝ)) * (1 / 10 : ℝ) ^ (3 / 4 : ℝ) := by
  intro T e G hS δ τ x_exact yδ
  obtain ⟨_, hyδ, hnorm⟩ := witness_diagTwo_setup
  rcases exists_morozov_param_of_continuousFilter G (showalterFilterFamily_resBound 2 _).le
      (fun lam _ ↦ by
        simp only [G, showalterFilterFamily_filter]; exact continuousOn_showalterFilter_right lam)
      hS (by norm_num : 1 < τ) (by norm_num : 0 < δ) hyδ hnorm with ⟨α, hα, hmor⟩
  have hrate := morozovDiscrepancy_spectralFilter_optimalRate G
    (showalterFilterFamily_resBound 2 _).le hS (ν := 3 / 2) (by norm_num)
    (by simp only [G, showalterFilterFamily_qual]; norm_num) (by norm_num : 1 < τ) one_pos
    (by norm_num : 0 < δ) hα (e.orthonormal.norm_eq_one 0).le rfl hyδ hmor
  refine ⟨α, hα, hmor, showalterFlow_inv_eq_spectralFilterSolution hS yδ hα 2 (by norm_num),
    hasDerivAt_showalterFlow_inv T yδ hα, ?_, ?_⟩
  · convert hrate.1 using 1; simp only [G, showalterFilterFamily_qual,
      showalterFilterFamily_qualConst, showalterFilterFamily_resBound]; norm_num
  · convert hrate.2 using 2
    · simp only [G, showalterFilterFamily_qual, showalterFilterFamily_qualConst,
        showalterFilterFamily_resBound, showalterFilterFamily_stabConst,
        showalterFilterFamily_filtBound, τ]; norm_num
    · dsimp only [δ]; congr 1; norm_num

/-- 2D 2-iterated Tikhonov Morozov discrepancy witness on `diagTwo 1 (1 / 2)` for `ν = 3 / 2`,
overcoming Tikhonov's `ν = 1 / 2` Morozov saturation ceiling to achieve `O(δ ^ (3 / 4))`. -/
private theorem witness_iteratedTikhonov2_morozov_2d :
    let T := diagTwo 1 (1 / 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let δ : ℝ := 1 / 10
    let τ : ℝ := 2
    let x_exact := normalOpPow T (3 / 2) (e 0)
    let yδ := T x_exact + δ • e 1
    ∃ α : ℝ, 0 < α ∧
      ‖T (iteratedTikhonov T α yδ 2) - yδ‖ = τ * δ ∧
      ((τ - 1) * δ) ^ (1 / 2 : ℝ) ≤ α ∧
      ‖iteratedTikhonov T α yδ 2 - x_exact‖ ≤
        (3 ^ (3 / 4 : ℝ) + Real.sqrt 2) * (1 / 10 : ℝ) ^ (3 / 4 : ℝ) := by
  intro T e δ τ x_exact yδ
  let G := iteratedTikhonovFilterFamily 2 (by norm_num)
  let hS := isSingularSystem_diagTwo zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨_, hyδ, hnorm⟩ := witness_diagTwo_setup
  rcases exists_morozov_param_of_continuousFilter G (iteratedTikhonovFilterFamily_resBound 2 _).le
      (fun lam hlam ↦ by
        simp only [G, iteratedTikhonovFilterFamily_filter]
        exact continuousOn_iteratedTikhonovFilter_right 2 hlam)
      hS (by norm_num : 1 < τ) (by norm_num : 0 < δ) hyδ hnorm with ⟨α, hα, hmor⟩
  have hrate := morozovDiscrepancy_spectralFilter_optimalRate G
    (iteratedTikhonovFilterFamily_resBound 2 _).le hS (ν := 3 / 2) (by norm_num)
    (by simp only [G, iteratedTikhonovFilterFamily_qual]; norm_num) (by norm_num : 1 < τ) one_pos
    (by norm_num : 0 < δ) hα (e.orthonormal.norm_eq_one 0).le rfl hyδ hmor
  rw [← iteratedTikhonov_eq_spectralFilterSolution hS hα yδ (by norm_num : 1 ≤ 2)] at hmor
  refine ⟨α, hα, hmor, ?_, ?_⟩
  · convert hrate.1 using 1; simp only [G, iteratedTikhonovFilterFamily_qual,
      iteratedTikhonovFilterFamily_qualConst, iteratedTikhonovFilterFamily_resBound]; norm_num
  · rw [iteratedTikhonov_eq_spectralFilterSolution hS hα yδ (by norm_num : 1 ≤ 2)]
    convert hrate.2 using 2
    · simp only [G, iteratedTikhonovFilterFamily_qual, iteratedTikhonovFilterFamily_qualConst,
        iteratedTikhonovFilterFamily_resBound, iteratedTikhonovFilterFamily_stabConst,
        iteratedTikhonovFilterFamily_filtBound, τ]; norm_num
    · dsimp only [δ]; congr 1; norm_num

end TwoDimWitnesses

end

end PaperLib.LinearAlgebra.CohnWeyrRegularization
