module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.VerticalODE

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.TietzeExtension

/-!
# Caffarelli–Silvestre Weighted Boundary Minimum and Comparison Principles

Proof (under standard Lean axioms) of the Fabes–Kenig–Serapioni weighted boundary minimum principle
and comparison principle for Neumann-tested distributional supersolutions of the
Caffarelli–Silvestre degenerate elliptic extension operator `L_a u = div (|x_{N+1}|^a ∇ u)`
(`-1 < a < 1`, arbitrary horizontal dimension `N : ℕ`).

## Main results

- **Weighted boundary minimum & comparison principles**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weighted_min_principle`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_on_of_isDistributionalLaHarmonic_of_supersol`.
- **Non-vacuity & sharpness witnesses**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isDistributionalLaSupersol_one_sub_norm_sq_ball`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weighted_min_principle_unbounded_counterexample`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.weighted_min_principle_no_bdry_counterexample`.

## References

- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations 7 (1982), no. 1, 77–116,
  `doi:10.1080/03605308208820218`.
- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- M. H. Protter and H. F. Weinberger, *Maximum Principles in Differential Equations*,
  Springer, New York, 1984, `doi:10.1007/978-1-4612-5282-5`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics 136, American Mathematical Society, 2012,
  `doi:10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_apply partialDeriv_zero partialDeriv_const
  partialDeriv_add partialDeriv_sub partialDeriv_neg partialDeriv_const_smul partialDeriv_fun_mul
  partialDeriv_sum partialDeriv_congr_nhds partialDeriv_clm)
open scoped _root_.ContDiff Convolution Topology

/-! ### Multi-D Weighted Boundary Minimum Principle and Comparison Principle -/

section WeightedMinPrinciple

private lemma caffarelliSilvestreOp_congr_nhds {N : ℕ} {a : ℝ}
    {f g : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (h : f =ᶠ[𝓝 x] g) :
    caffarelliSilvestreOp a f x = caffarelliSilvestreOp a g x := by
  have hhl : horizontalLaplacian f x = horizontalLaplacian g x :=
    Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_nhds i.castSucc
      (h.eventually_nhds.mono fun _ hy ↦ partialDeriv_congr_nhds i.castSucc hy)
  have hflux : weightedVerticalFlux a f =ᶠ[𝓝 x] weightedVerticalFlux a g :=
    h.eventually_nhds.mono fun y hy ↦ by
      simp [weightedVerticalFlux_def, partialDeriv_congr_nhds (Fin.last N) hy]
  have hvdiv : weightedVerticalDiv a f x = weightedVerticalDiv a g x :=
    partialDeriv_congr_nhds (Fin.last N) hflux
  simp [caffarelliSilvestreOp_def, hhl, hvdiv]

private lemma caffarelliSilvestreOp_eq_zero_of_notMem_tsupport {N : ℕ} {a : ℝ}
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∉ tsupport φ) : caffarelliSilvestreOp a φ x = 0 := by
  rw [caffarelliSilvestreOp_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hx),
    caffarelliSilvestreOp_zero]

private lemma caffarelliSilvestreOp_affine_norm_sub_thinEmbed_sq {N : ℕ} {a : ℝ}
    (d c : ℝ) (z' : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a (fun y ↦ d + c * ‖y - thinEmbed z'‖ ^ 2) x =
      c * (2 * (N : ℝ) + 2 * (1 + a)) * |verticalCoord x| ^ a := by
  let q : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ d + c * ‖y - thinEmbed z'‖ ^ 2
  have hq_eq : q = fun y ↦ d + c * ∑ j : Fin (N + 1), (y j - (thinEmbed z') j) ^ 2 :=
    funext fun y ↦ by
      dsimp [q]; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
  have hcoord_cd : ∀ j : Fin (N + 1),
      ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y j - (thinEmbed z') j) ^ 2) :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).pow 2
  have hsum_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦
      ∑ j : Fin (N + 1), (y j - (thinEmbed z') j) ^ 2) := ContDiff.sum fun j _ ↦ hcoord_cd j
  have hq_cd : ContDiff ℝ ∞ q := hq_eq ▸ contDiff_const.add (contDiff_const.mul hsum_cd)
  have hpd1 : ∀ k : Fin (N + 1), partialDeriv k q = fun y ↦ 2 * c * (y k - (thinEmbed z') k) :=
    fun k ↦ funext fun y ↦ by
      rw [hq_eq, partialDeriv_add k (differentiableAt_const d)
        ((hsum_cd.differentiable (by simp) y).const_mul c), partialDeriv_const, zero_add]
      have hsm : (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦
          c * ∑ j : Fin (N + 1), (y j - (thinEmbed z') j) ^ 2) =
          fun y ↦ c • ∑ j : Fin (N + 1), (y j - (thinEmbed z') j) ^ 2 := rfl
      rw [hsm, partialDeriv_const_smul k c (hsum_cd.differentiable (by simp) y),
        partialDeriv_sum _ k fun j _ ↦ (hcoord_cd j).differentiable (by simp) y]
      have ht : ∀ j : Fin (N + 1),
          partialDeriv k (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ (w j - (thinEmbed z') j) ^ 2) y =
            if k = j then 2 * (y j - (thinEmbed z') j) else 0 := fun j ↦ by
        have hlin : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦
            w j - (thinEmbed z') j) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.sub (differentiableAt_const _)
        have hpd_lin : partialDeriv k (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦
            w j - (thinEmbed z') j) y = if k = j then 1 else 0 := by
          change partialDeriv k (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) w - (thinEmbed z') j) y =
            _
          rw [partialDeriv_sub k (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
            (differentiableAt_const _), partialDeriv_const, sub_zero,
            partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j)]
          change (EuclideanSpace.single k (1 : ℝ)) j = _
          rw [PiLp.single_apply]; simp only [eq_comm]
        simp_rw [sq]; rw [partialDeriv_fun_mul k hlin hlin, hpd_lin]
        split_ifs <;> ring
      simp [ht, smul_eq_mul]; ring
  have hpd2 : ∀ (k : Fin (N + 1)) (y : EuclideanSpace ℝ (Fin (N + 1))),
      partialDeriv k (partialDeriv k q) y = 2 * c := fun k y ↦ by
    rw [hpd1 k]
    have hlin : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦
        w k - (thinEmbed z') k) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.sub (differentiableAt_const _)
    have hsm : (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ 2 * c * (w k - (thinEmbed z') k)) =
        fun w ↦ (2 * c) • (w k - (thinEmbed z') k) := rfl
    rw [hsm, partialDeriv_const_smul k (2 * c) hlin]
    change (2 * c) •
      partialDeriv k (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) w - (thinEmbed z') k) y = 2 * c
    rw [partialDeriv_sub k (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
        (differentiableAt_const _),
      partialDeriv_const, sub_zero, partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) k)]
    change (2 * c) * (EuclideanSpace.single k (1 : ℝ)) k = 2 * c; simp
  have hlast_z : (thinEmbed z') (Fin.last N) = 0 := verticalCoord_thinEmbed z'
  change caffarelliSilvestreOp a q x = _
  rw [caffarelliSilvestreOp_def,
    weightedVerticalDiv_eq_of_verticalCoord_ne_zero (hq_cd.contDiffAt.of_le (by simp)) hx,
    horizontalLaplacian_def]
  simp only [hpd2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hpd1 (Fin.last N)]; simp only [hlast_z, sub_zero]
  change |verticalCoord x| ^ a * (↑N * (2 * c)) +
    |verticalCoord x| ^ a * (2 * c + a / verticalCoord x * (2 * c * verticalCoord x)) = _
  field_simp [hx]

private lemma deriv2_nonneg_of_local_min {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ s, |s| < δ → f 0 ≤ f s) : 0 ≤ deriv (deriv f) 0 := by
  have hdf_cd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hdiv_tend : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hdf0_ge : 0 ≤ deriv f 0 := by
    have h0 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdiv_tend,
        Eventually.of_forall fun n ↦ (div_pos hδ (by positivity)).ne'⟩
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hf.differentiable (by simp) 0).hasDerivAt).comp h0
    refine ge_of_tendsto hsl (Eventually.of_forall fun n ↦ ?_)
    dsimp [Function.comp_def]; rw [slope_def_field, sub_zero]
    have hh_pos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity)
    have hh_lt : δ / ((n : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_nonneg (sub_nonneg.mpr (hmin _ (by simpa [abs_of_pos hh_pos] using hh_lt))) hh_pos.le
  have hdf0_le : deriv f 0 ≤ 0 := by
    have h0 : Tendsto (fun n : ℕ ↦ -(δ / ((n : ℝ) + 2))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hdiv_tend.neg,
        Eventually.of_forall fun n ↦ neg_ne_zero.mpr (div_pos hδ (by positivity)).ne'⟩
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hf.differentiable (by simp) 0).hasDerivAt).comp h0
    refine le_of_tendsto hsl (Eventually.of_forall fun n ↦ ?_)
    dsimp [Function.comp_def]; rw [slope_def_field, sub_zero]
    have hh_pos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity)
    have hh_lt : δ / ((n : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hmin _ (by simpa [abs_neg, abs_of_pos hh_pos] using hh_lt)))
      (neg_nonpos.mpr hh_pos.le)
  have hdf0 : deriv f 0 = 0 := le_antisymm hdf0_le hdf0_ge
  by_contra hneg; push Not at hneg
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope (deriv f) 0 s < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp (hdf_cd.differentiable (by simp) 0).hasDerivAt).eventually
      (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let s₁ : ℝ := min (δ / 2) (r / 2)
  have hs₁_pos : 0 < s₁ := lt_min (half_pos hδ) (half_pos hr_pos)
  have hanti : StrictAntiOn f (Icc 0 s₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 s₁) hf.continuous.continuousOn fun u hu ↦ by
      rw [interior_Icc] at hu
      have hdist : dist u 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact hu.2.trans_le ((min_le_right _ _).trans (half_lt_self hr_pos).le)
      have hsl := hr hdist hu.1.ne'
      rw [slope_def_field, hdf0, sub_zero, sub_zero, div_neg_iff] at hsl
      rcases hsl with ⟨_, h⟩ | ⟨h, _⟩
      · linarith [hu.1]
      · exact h
  exact not_lt_of_ge (hmin s₁ (by
      rw [abs_of_pos hs₁_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
    (hanti ⟨le_rfl, hs₁_pos.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hs₁_pos)

private def horizProjCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
    (splitVecCLE (N := N)).symm.toContinuousLinearMap

private lemma partialDeriv_comp_horizontalProj {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hg : DifferentiableAt ℝ g (horizontalProj x)) :
    (∀ i : Fin N, partialDeriv i.castSucc (fun z ↦ g (horizontalProj z)) x =
      partialDeriv i g (horizontalProj x)) ∧
    partialDeriv (Fin.last N) (fun z ↦ g (horizontalProj z)) x = 0 := by
  have hfd : HasFDerivAt (fun z ↦ g (horizontalProj z))
      (fderiv ℝ g (horizontalProj x) ∘L horizProjCLM N) x :=
    hg.hasFDerivAt.comp x (horizProjCLM N).hasFDerivAt
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [partialDeriv_apply, hfd.fderiv, partialDeriv_apply]
    change fderiv ℝ g (horizontalProj x) (horizontalProj (EuclideanSpace.single i.castSucc 1)) = _
    congr 1; ext m; simp [PiLp.single_apply, Fin.castSucc_inj]
  · rw [partialDeriv_apply, hfd.fderiv]
    change fderiv ℝ g (horizontalProj x) (horizontalProj (EuclideanSpace.single (Fin.last N) 1)) = 0
    have h0 : horizontalProj (EuclideanSpace.single (Fin.last N) (1 : ℝ)) = 0 := by
      ext m; simp [Fin.castSucc_ne_last]
    rw [h0, map_zero]

private lemma hasCompactSupport_partialDeriv_of_compact {N : ℕ} (i : Fin N)
    {k : EuclideanSpace ℝ (Fin N) → ℝ} (hk_c : HasCompactSupport k) :
    HasCompactSupport (partialDeriv i k) :=
  HasCompactSupport.of_support_subset_isCompact hk_c.isCompact fun y hy ↦ by
    rw [Function.mem_support] at hy; by_contra hnot
    exact hy (by
      rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hnot), partialDeriv_zero])


private lemma partialDeriv_convolution_left {N : ℕ} (i : Fin N)
    {k g : EuclideanSpace ℝ (Fin N) → ℝ} (hk_c : HasCompactSupport k) (hk_cd : ContDiff ℝ ∞ k)
    (hg_cont : Continuous g) (x' : EuclideanSpace ℝ (Fin N)) :
    partialDeriv i (k ⋆[lsmul ℝ ℝ, volume] g) x' =
      ((partialDeriv i k) ⋆[lsmul ℝ ℝ, volume] g) x' := by
  have hfd := hk_c.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hk_cd.of_le (by simp))
    (hg_cont.locallyIntegrable (μ := volume)) x'
  rw [partialDeriv_apply, hfd.fderiv]
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  change ev (∫ z', (lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N)) (fderiv ℝ k z') (g (x' - z'))) =
    _
  have hpre_eq : (fun z' ↦
      (lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N)) (fderiv ℝ k z') (g (x' - z'))) =
      fun z' ↦ g (x' - z') • fderiv ℝ k z' :=
    funext fun z' ↦ by ext v; simp [mul_comm]
  have hint : Integrable (fun z' ↦
      (lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N)) (fderiv ℝ k z') (g (x' - z'))) volume := by
    rw [hpre_eq]
    refine Continuous.integrable_of_hasCompactSupport
      ((hg_cont.comp (continuous_const.sub continuous_id)).smul
        (hk_cd.continuous_fderiv (by simp)))
      (HasCompactSupport.of_support_subset_isCompact hk_c.isCompact fun z' hz' ↦ ?_)
    rw [Function.mem_support] at hz'
    by_contra hnot
    exact hz' (by rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; simp)
  rw [← ev.integral_comp_comm hint]
  simp only [ev, ContinuousLinearMap.apply_apply, precompL_apply, lsmul_apply,
    convolution_def, partialDeriv_apply, smul_eq_mul]

private lemma continuous_horizConv {N : ℕ} {k : EuclideanSpace ℝ (Fin N) → ℝ}
    {F : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hk_cont : Continuous k) (hk_c : HasCompactSupport k)
    (hF_cont : Continuous F) (hF_c : HasCompactSupport F) :
    Continuous fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (k ⋆[lsmul ℝ ℝ, volume] fun z' ↦ F (splitVec z' (verticalCoord x))) (horizontalProj x) := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (k ⋆[lsmul ℝ ℝ, volume] fun z' ↦ F (splitVec z' (verticalCoord x))) (horizontalProj x)) =
      fun x ↦ ∫ z', k z' * F (x - thinEmbed z') := funext fun x ↦ by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
    have hsub : splitVec (horizontalProj x - z') (verticalCoord x) = x - thinEmbed z' := by
      ext j; exact Fin.lastCases (by simp [verticalCoord_def, thinEmbed_def])
        (fun m ↦ by simp [thinEmbed_def]) j
    dsimp only; rw [hsub]
  rw [hrew]
  obtain ⟨M_F, hM_F⟩ := hF_c.exists_bound_of_continuous hF_cont
  exact MeasureTheory.continuous_of_dominated
    (fun x ↦ (hk_cont.mul (hF_cont.comp (continuous_const.sub continuous_thinEmbed))
      ).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun z' ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM_F _).trans (le_max_left M_F 0)) (abs_nonneg _))
    ((hk_cont.integrable_of_hasCompactSupport hk_c).norm.mul_const (max M_F 0))
    (Eventually.of_forall fun z' ↦
      continuous_const.mul (hF_cont.comp (continuous_id.sub continuous_const)))

private lemma false_of_min_of_weighted_supersol_strict {a t₁ r₁ B : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) (hr₁_pos : 0 < r₁) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∀ t, ‖g t‖ ≤ B)
    (hg_t₁ : g t₁ = 0) (hg_nn : ∀ t ∈ Icc (t₁ - r₁) (t₁ + r₁), 0 ≤ g t)
    (hg_strict : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r₁ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      tsupport χ ⊆ Ioo (t₁ - ρ) (t₁ + ρ) → deriv χ 0 = 0 → (∀ t, 0 ≤ χ t) →
      (∃ t₀, 0 < χ t₀) →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t < 0) : False := by
  by_cases ht₁_zero : t₁ = 0
  · subst ht₁_zero
    let g_ev : ℝ → ℝ := fun t ↦ (g t + g (-t)) / 2
    have hg_ev_cont : ContinuousOn g_ev (Icc (-r₁) r₁) :=
      ((hg_cont.add (hg_cont.comp continuous_neg)).div_const 2).continuousOn
    have hg_ev_even : ∀ t, g_ev (-t) = g_ev t := fun t ↦ by dsimp [g_ev]; rw [neg_neg]; ring
    have hg_ev_0 : g_ev 0 = 0 := by dsimp [g_ev]; rw [neg_zero, hg_t₁]; norm_num
    have hg_ev_nn : ∀ t ∈ Icc (-r₁) r₁, 0 ≤ g_ev t := fun t ht ↦ by
      dsimp [g_ev]
      have h1 := hg_nn t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := hg_nn (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith
    refine false_of_even_min_zero_of_weighted_supersol_strict ha_lt hr₁_pos hg_ev_cont
      hg_ev_even hg_ev_0 hg_ev_nn fun χ hχ_cd hχ_supp hdχ0 hχ_nn ⟨t₀, ht₀⟩ ↦ ?_
    let χ_rev : ℝ → ℝ := fun t ↦ χ (-t)
    have hχ_rev_cd : ContDiff ℝ ∞ χ_rev := hχ_cd.comp contDiff_neg
    have hχ_rev_supp : tsupport χ_rev ⊆ Ioo (0 - r₁) (0 + r₁) := by
      change tsupport (χ ∘ Homeomorph.neg ℝ) ⊆ _
      rw [tsupport_comp_eq_preimage χ (Homeomorph.neg ℝ)]; intro t ht
      have h : -t ∈ Ioo (-r₁) r₁ := hχ_supp ht
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    have hdχ_rev0 : deriv χ_rev 0 = 0 := by
      have hd := deriv_comp_neg χ 0; simp only [neg_zero] at hd
      change deriv (fun x ↦ χ (-x)) 0 = 0; rw [hd, hdχ0, neg_zero]
    have h1 := hg_strict hr₁_pos le_rfl χ hχ_cd
      (by rwa [zero_sub, zero_add]) hdχ0 hχ_nn ⟨t₀, ht₀⟩
    have h2 := hg_strict hr₁_pos le_rfl χ_rev hχ_rev_cd hχ_rev_supp hdχ_rev0
      (fun t ↦ hχ_nn (-t)) ⟨-t₀, by dsimp [χ_rev]; rwa [neg_neg]⟩
    let F_χ : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
    let F_rev : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ_rev s
    have hflux_eq : ∀ t, deriv F_χ t = deriv F_rev (-t) := fun t ↦ by
      have hf1 : F_rev = -(fun s ↦ F_χ (-s)) := funext fun s ↦ by
        dsimp [F_rev, F_χ, χ_rev]; rw [deriv_comp_neg]; simp
      have hf2 := congr_arg (fun f ↦ deriv f (-t)) hf1
      rw [deriv.neg, deriv_comp_neg (f := F_χ), neg_neg, neg_neg] at hf2
      exact hf2.symm
    have hint_rev : (∫ t, g (-t) * deriv F_χ t) = ∫ u, g u * deriv F_rev u := by
      have hc1 : (fun t ↦ g (-t) * deriv F_χ t) = fun t ↦ g (-t) * deriv F_rev (-t) :=
        funext fun t ↦ by rw [hflux_eq t]
      rw [hc1, integral_neg_eq_self (fun u ↦ g u * deriv F_rev u) volume]
    have hχ_c : HasCompactSupport χ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ)
        (hχ_supp.trans Ioo_subset_Icc_self)
    obtain ⟨hdF_int, _⟩ := integral_weightedVerticalDiv_1d_zero ha_gt hχ_cd hχ_c hdχ0
    have hi_g1 : Integrable (fun t ↦ g t * deriv F_χ t) volume :=
      Integrable.bdd_mul (c := B) hdF_int hg_cont.aestronglyMeasurable
        (Eventually.of_forall hg_bdd)
    have hi_g2 : Integrable (fun t ↦ g (-t) * deriv F_χ t) volume :=
      Integrable.bdd_mul (c := B) hdF_int
        (hg_cont.comp continuous_neg).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ hg_bdd (-t))
    have hsplit_ev : (∫ t, g_ev t * deriv F_χ t) =
        ((∫ t, g t * deriv F_χ t) + ∫ t, g (-t) * deriv F_χ t) / 2 := by
      have hc2 : (fun t ↦ g_ev t * deriv F_χ t) =
          fun t ↦ (g t * deriv F_χ t + g (-t) * deriv F_χ t) / 2 :=
        funext fun t ↦ by dsimp [g_ev]; ring
      rw [hc2, integral_div, integral_add hi_g1 hi_g2]
    change ∫ t, g_ev t * deriv F_χ t < 0
    rw [hsplit_ev, hint_rev]; linarith
  · let ρ : ℝ := min r₁ (|t₁| / 2)
    have hρ_pos : 0 < ρ := lt_min hr₁_pos (half_pos (abs_pos.mpr ht₁_zero))
    have hρ_lt : ρ < |t₁| :=
      (min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr ht₁_zero))
    have hρ_le : ρ ≤ r₁ := min_le_left _ _
    exact false_of_ne_zero_min_of_weighted_supersol_strict ha_lt hρ_pos hρ_lt
      hg_cont.continuousOn hg_t₁
      (fun t ht ↦ hg_nn t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hg_strict hρ_pos hρ_le)

/-- **Weighted boundary minimum principle for `L_a`** (`-1 < a < 1`, Fabes–Kenig–Serapioni):
every continuous Neumann-tested distributional `L_a`-supersolution `u` on a bounded open set
`U ⊆ ℝ^{N+1}` satisfying `M ≤ u` on `frontier U` satisfies `M ≤ u` throughout `U`. -/
theorem weighted_min_principle {N : ℕ} {a M : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu_cont : ContinuousOn u (closure U))
    (hu_super : IsNeumannDistributionalLaSupersol a U u)
    (hbdry : ∀ y ∈ frontier U, M ≤ u y)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ U) :
    M ≤ u x := by
  have ha1 : 0 < 1 + a := by linarith
  have hU_ne : U.Nonempty := ⟨x, hx⟩
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    hU_bdd.isCompact_closure.exists_isMinOn hU_ne.closure hu_cont
  by_contra hlt_M; push Not at hlt_M
  have hx_min_lt : u x_min < M := (hx_min (subset_closure hx)).trans_lt hlt_M
  obtain ⟨R_U, hR_U⟩ :=
    hU_bdd.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let gap : ℝ := M - u x_min
  have hgap : 0 < gap := sub_pos.mpr hx_min_lt
  let η : ℝ := gap / (4 * (max R_U 0 ^ 2 + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη_bound : ∀ y ∈ closure U, η * ‖y‖ ^ 2 ≤ gap / 4 := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ max R_U 0 := (mem_closedBall_zero_iff.mp (hR_U hy)).trans (le_max_left _ _)
    have hsq : ‖y‖ ^ 2 ≤ max R_U 0 ^ 2 + 1 := by
      have := sq_le_sq' (by linarith [norm_nonneg y, le_max_right R_U 0]) hy_norm
      linarith
    dsimp [η]
    calc gap / (4 * (max R_U 0 ^ 2 + 1)) * ‖y‖ ^ 2
        ≤ gap / (4 * (max R_U 0 ^ 2 + 1)) * (max R_U 0 ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = gap / 4 := by field_simp
  obtain ⟨u_map, hu_map_eq⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure U).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu_cont⟩
  have hu_map : ∀ y ∈ closure U, u_map y = u y := fun y hy ↦
    congr_arg (fun f : C(closure U, ℝ) ↦ f ⟨y, hy⟩) hu_map_eq
  let v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ u_map y - η * ‖y‖ ^ 2
  have hv_cont : Continuous v := u_map.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  let W : Set (EuclideanSpace ℝ (Fin (N + 1))) := closure U ∩ {y | v y ≤ u x_min + gap / 2}
  have hW_comp : IsCompact W :=
    hU_bdd.isCompact_closure.inter_right (isClosed_le hv_cont continuous_const)
  have hx_min_W : x_min ∈ W := ⟨hx_min_mem, by
    dsimp [W, v]; rw [hu_map x_min hx_min_mem]
    have : 0 ≤ η * ‖x_min‖ ^ 2 := by positivity
    linarith⟩
  have hW_sub : W ⊆ U := fun y ⟨hy_cl, hy_le⟩ ↦ by
    by_contra hnot
    have hfr : y ∈ frontier U := by rw [hU_open.frontier_eq]; exact ⟨hy_cl, hnot⟩
    have h1 := hbdry y hfr
    have h2 := hη_bound y hy_cl
    dsimp [v] at hy_le; rw [hu_map y hy_cl] at hy_le; dsimp [gap] at hy_le h2
    linarith
  obtain ⟨ε_tube, hε_tube_pos, hW_tube⟩ :
      ∃ ε_tube > 0, ∀ w ∈ W, closedBall w ε_tube ⊆ U := by
    have hrad : ∀ w : W, ∃ r > 0, ball (w : EuclideanSpace ℝ (Fin (N + 1))) r ⊆ U :=
      fun w ↦ Metric.isOpen_iff.mp hU_open w.1 (hW_sub w.2)
    choose r hr_pos hr_sub using hrad
    obtain ⟨s, hs_cov⟩ := hW_comp.elim_finite_subcover
      (fun w : W ↦ ball (w : EuclideanSpace ℝ (Fin (N + 1))) (r w / 3))
      (fun _ ↦ isOpen_ball)
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by linarith [hr_pos ⟨y, hy⟩])⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := mem_iUnion₂.mp (hs_cov hx_min_W)
      exact ⟨w₀, hw₀.1⟩
    refine ⟨s.inf' hs_ne fun w ↦ r w / 3, (Finset.lt_inf'_iff hs_ne).mpr fun w _ ↦
      by linarith [hr_pos w], fun y hy z hz ↦ ?_⟩
    obtain ⟨w₀, hw₀_s, hw₀_y⟩ := mem_iUnion₂.mp (hs_cov hy)
    refine hr_sub w₀ (mem_ball.mpr ?_)
    have hle : s.inf' hs_ne (fun w ↦ r w / 3) ≤ r w₀ / 3 := Finset.inf'_le _ hw₀_s
    calc dist z w₀.1 ≤ dist z y + dist y w₀.1 := dist_triangle _ _ _
      _ < r w₀ := by linarith [mem_closedBall.mp hz, mem_ball.mp hw₀_y, hr_pos w₀]
  let R_big : ℝ := max R_U 0 + ε_tube + 1
  let χ_big : ContDiffBump (0 : EuclideanSpace ℝ (Fin (N + 1))) :=
    ⟨R_big, R_big + 1, by dsimp [R_big]; positivity, by linarith⟩
  let v_c : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ χ_big y * v y
  have hv_c_cont : Continuous v_c := (χ_big.contDiff (n := (0 : ℕ∞))).continuous.mul hv_cont
  have hv_c_supp : HasCompactSupport v_c := χ_big.hasCompactSupport.mul_right
  have hv_c_eq : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R_big, v_c y = v y :=
    fun y hy ↦ by dsimp [v_c]; rw [χ_big.one_of_mem_closedBall hy, one_mul]
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hv_c_supp.uniformContinuous_of_continuous hv_c_cont) (gap / 8) (by positivity)
  let ε : ℝ := min (δ_uc / 2) (ε_tube / 3)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_uc_pos) (by positivity)
  have hε_lt_uc : ε < δ_uc := (min_le_left _ _).trans_lt (half_lt_self hδ_uc_pos)
  have hε_lt_tube : ε < ε_tube / 2 := (min_le_right _ _).trans_lt (by linarith)
  let b_ε : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let ρ_ε : EuclideanSpace ℝ (Fin N) → ℝ := b_ε.normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ_ε := b_ε.contDiff_normed
  have hρ_c : HasCompactSupport ρ_ε := b_ε.hasCompactSupport_normed
  let v_ε : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦
    (ρ_ε ⋆[lsmul ℝ ℝ, volume] fun z' ↦ v_c (splitVec z' (verticalCoord y))) (horizontalProj y)
  have hv_ε_cont : Continuous v_ε :=
    continuous_horizConv hρ_cd.continuous hρ_c hv_c_cont hv_c_supp
  have hv_ε_approx : ∀ y ∈ closure U, |v_ε y - v y| ≤ gap / 8 := fun y hy ↦ by
    have hy_big : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R_big :=
      mem_closedBall_zero_iff.mpr (by
        have := (mem_closedBall_zero_iff.mp (hR_U hy)).trans (le_max_left R_U 0)
        dsimp [R_big]; linarith)
    rw [← hv_c_eq y hy_big]
    have hconv := b_ε.dist_normed_convolution_le (μ := volume)
      (g := fun z' ↦ v_c (splitVec z' (verticalCoord y)))
      (x₀ := horizontalProj y) (ε := gap / 8)
      (hv_c_cont.comp (continuous_splitVec.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      fun z' hz' ↦ by
        rw [splitVec_horizontalProj_verticalCoord]
        refine (hδ_uc ?_).le
        have hd : dist (splitVec z' (verticalCoord y)) y = dist z' (horizontalProj y) := by
          rw [dist_eq_norm, dist_eq_norm]
          have h1 : splitVec z' (verticalCoord y) - y = splitVec (z' - horizontalProj y) 0 := by
            rw [← splitVec_horizontalProj_verticalCoord y, ← splitVec_sub]; simp
          rw [h1]; have hsq := norm_splitVec_sq (z' - horizontalProj y) 0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        rw [hd]; exact (mem_ball.mp hz').trans hε_lt_uc
    simpa [v_ε, ρ_ε, Real.dist_eq, splitVec_horizontalProj_verticalCoord] using hconv
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
    hU_bdd.isCompact_closure.exists_isMinOn hU_ne.closure hv_ε_cont.continuousOn
  have hx₁_W : x₁ ∈ W := by
    refine ⟨hx₁_mem, ?_⟩
    change v x₁ ≤ u x_min + gap / 2
    have h1 : v_ε x₁ ≤ v_ε x_min := hx₁_min hx_min_mem
    have h2 := (abs_sub_le_iff.mp (hv_ε_approx x_min hx_min_mem)).1
    have h3 := (abs_sub_le_iff.mp (hv_ε_approx x₁ hx₁_mem)).2
    have h4 : v x_min ≤ u x_min := by
      dsimp [v]; rw [hu_map x_min hx_min_mem]; linarith [show 0 ≤ η * ‖x_min‖ ^ 2 by positivity]
    linarith [hgap]
  have hx₁_tube : closedBall x₁ ε_tube ⊆ U := hW_tube x₁ hx₁_W
  have hv_ε_slice_cd : ∀ t, ContDiff ℝ ∞ (fun y' ↦ v_ε (splitVec y' t)) := fun t ↦ by
    simp only [v_ε, horizontalProj_splitVec, verticalCoord_splitVec]
    exact contDiff_infty.mpr fun n ↦
      hρ_c.contDiff_convolution_left (lsmul ℝ ℝ) (hρ_cd.of_le (by simp))
        (hv_c_cont.comp (continuous_splitVec.comp
          (continuous_id.prodMk continuous_const))).locallyIntegrable
  let H_lap : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦
    ∑ i : Fin N, partialDeriv i (partialDeriv i (fun w' ↦ v_ε (splitVec w' (verticalCoord y))))
      (horizontalProj y)
  have hH_lap_eq : H_lap = fun y ↦ ∑ i : Fin N,
      ((partialDeriv i (partialDeriv i ρ_ε)) ⋆[lsmul ℝ ℝ, volume]
        fun z' ↦ v_c (splitVec z' (verticalCoord y))) (horizontalProj y) := funext fun y ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hslice_cont : Continuous fun z' ↦ v_c (splitVec z' (verticalCoord y)) :=
      hv_c_cont.comp (continuous_splitVec.comp (continuous_id.prodMk continuous_const))
    have h1 : partialDeriv i (fun w' ↦ v_ε (splitVec w' (verticalCoord y))) =
        (partialDeriv i ρ_ε) ⋆[lsmul ℝ ℝ, volume] fun z' ↦ v_c (splitVec z' (verticalCoord y)) :=
      funext fun w' ↦ by
        simp only [v_ε, horizontalProj_splitVec, verticalCoord_splitVec]
        exact partialDeriv_convolution_left i hρ_c hρ_cd hslice_cont w'
    rw [h1]
    exact partialDeriv_convolution_left i (hasCompactSupport_partialDeriv_of_compact i hρ_c)
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (m := ∞) (by simp) i)
      hslice_cont (horizontalProj y)
  have hH_lap_cont : Continuous H_lap := by
    rw [hH_lap_eq]
    have hterm_cont : ∀ i : Fin N, Continuous fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ((partialDeriv i (partialDeriv i ρ_ε)) ⋆[lsmul ℝ ℝ, volume]
          fun z' ↦ v_c (splitVec z' (verticalCoord y))) (horizontalProj y) := fun i ↦
      continuous_horizConv
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (m := ∞) (by simp) i)
          (m := ∞) (by simp) i).continuous)
        (hasCompactSupport_partialDeriv_of_compact i
          (hasCompactSupport_partialDeriv_of_compact i hρ_c))
        hv_c_cont hv_c_supp
    exact Finset.induction_on (s := (Finset.univ : Finset (Fin N)))
      (motive := fun s ↦ Continuous fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ∑ i ∈ s, ((partialDeriv i (partialDeriv i ρ_ε)) ⋆[lsmul ℝ ℝ, volume]
          fun z' ↦ v_c (splitVec z' (verticalCoord y))) (horizontalProj y))
      (by simpa using continuous_const)
      fun i s hi ih ↦ by
        simp only [Finset.sum_insert hi]
        exact (hterm_cont i).fun_add ih
  let x₁' : EuclideanSpace ℝ (Fin N) := horizontalProj x₁
  let t₁ : ℝ := verticalCoord x₁
  have hH_lap_x₁ : 0 ≤ H_lap x₁ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun w' ↦ v_ε (splitVec w' t₁)
    have hg₁_cd : ContDiff ℝ ∞ g₁ := hv_ε_slice_cd t₁
    let f_i : ℝ → ℝ := fun s ↦ g₁ (x₁' + s • EuclideanSpace.single i 1)
    have hline_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ x₁' + s • EuclideanSpace.single i (1 : ℝ)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hf_i_cd : ContDiff ℝ 2 f_i := (hg₁_cd.comp hline_cd).of_le (by simp)
    have hline_der : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ x₁' + τ • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) s := fun s ↦ by
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add x₁'
    have hdf1 : deriv f_i = fun s ↦ partialDeriv i g₁ (x₁' + s • EuclideanSpace.single i 1) :=
      funext fun s ↦ ((hg₁_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (hline_der s)).deriv
    have hdf2 : deriv (deriv f_i) 0 = partialDeriv i (partialDeriv i g₁) x₁' := by
      rw [hdf1]
      have hd := (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hg₁_cd (m := ∞)
        (by simp) i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
        (hline_der 0)).deriv
      rw [zero_smul, add_zero] at hd
      rw [partialDeriv_apply]; exact hd
    rw [← hdf2]
    refine deriv2_nonneg_of_local_min hf_i_cd hε_tube_pos fun s hs ↦ ?_
    have hmem : splitVec (x₁' + s • EuclideanSpace.single i 1) t₁ ∈ closedBall x₁ ε_tube := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : splitVec (x₁' + s • EuclideanSpace.single i 1) t₁ - x₁ =
          splitVec (s • EuclideanSpace.single i 1) 0 := by
        rw [← splitVec_horizontalProj_verticalCoord x₁, ← splitVec_sub]; simp [x₁', t₁]
      rw [hsub]
      have hsq := norm_splitVec_sq (s • EuclideanSpace.single i (1 : ℝ)) 0
      simp only [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
      have hnorm : ‖splitVec (s • EuclideanSpace.single i (1 : ℝ)) 0‖ = |s| :=
        (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      linarith
    have hx₁_eq : f_i 0 = v_ε x₁ := by
      dsimp [f_i, g₁]; simp [x₁', t₁, splitVec_horizontalProj_verticalCoord]
    rw [hx₁_eq]
    exact hx₁_min (subset_closure (hx₁_tube hmem))
  let c_strict : ℝ := η * (2 * (N : ℝ) + 2 * (1 + a))
  have hc_strict : 0 < c_strict := mul_pos hη (by positivity)
  obtain ⟨δ_hl, hδ_hl_pos, hδ_hl⟩ :=
    Metric.continuousAt_iff.mp (hH_lap_cont.continuousAt (x := x₁)) (c_strict / 2) (by positivity)
  let r₁ : ℝ := min (ε_tube / 4) (δ_hl / 3)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  let g : ℝ → ℝ := fun t ↦ v_ε (splitVec x₁' t) - v_ε x₁
  have hg_cont : Continuous g :=
    (hv_ε_cont.comp (continuous_splitVec.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const
  have hg_t₁ : g t₁ = 0 := by
    dsimp [g, x₁', t₁]; rw [splitVec_horizontalProj_verticalCoord, sub_self]
  have hg_nn : ∀ t ∈ Icc (t₁ - r₁) (t₁ + r₁), 0 ≤ g t := fun t ht ↦ by
    have hmem : splitVec x₁' t ∈ closedBall x₁ ε_tube := by
      rw [mem_closedBall, dist_eq_norm, show splitVec x₁' t - x₁ = splitVec 0 (t - t₁) by
        rw [← splitVec_horizontalProj_verticalCoord x₁, ← splitVec_sub]; simp [x₁', t₁]]
      have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) (t - t₁)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        ← sq_abs (t - t₁)] at hsq
      rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq, abs_le]
      have : r₁ ≤ ε_tube / 4 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact sub_nonneg.mpr (hx₁_min (subset_closure (hx₁_tube hmem)))
  obtain ⟨M_vc, hM_vc⟩ := hv_c_supp.exists_bound_of_continuous hv_c_cont
  let C_vε : ℝ := max M_vc 0
  have hC_vc : ∀ y, ‖v_c y‖ ≤ C_vε := fun y ↦ (hM_vc y).trans (le_max_left _ _)
  have hC_vε : ∀ y, ‖v_ε y‖ ≤ C_vε := fun y ↦ by
    simp only [v_ε, convolution_def, lsmul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |∫ z', ρ_ε z' * v_c (splitVec (horizontalProj y - z') (verticalCoord y))|
        ≤ ∫ z', ‖ρ_ε z' * v_c (splitVec (horizontalProj y - z') (verticalCoord y))‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun z' ↦ ρ_ε z' * v_c (splitVec (horizontalProj y - z') (verticalCoord y)))
      _ ≤ ∫ z', ρ_ε z' * C_vε := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_c).mul_const _)
          (Eventually.of_forall fun z' ↦ by
            dsimp only
            rw [norm_mul, Real.norm_eq_abs (ρ_ε z'), abs_of_nonneg (b_ε.nonneg_normed z')]
            exact mul_le_mul_of_nonneg_left (hC_vc _) (b_ε.nonneg_normed z'))
      _ = C_vε := by rw [integral_mul_const, b_ε.integral_normed, one_mul]
  let κ : EuclideanSpace ℝ (Fin N) → ℝ := fun y' ↦ ρ_ε (x₁' - y')
  have hκ_cd : ContDiff ℝ ∞ κ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hκ_supp : tsupport κ ⊆ closedBall x₁' ε := closure_minimal (fun y' hy' ↦ by
    have hm := subset_tsupport ρ_ε (Function.mem_support.mp hy')
    rw [b_ε.tsupport_normed_eq, mem_closedBall_zero_iff] at hm
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hm) isClosed_closedBall
  have hκ_c : HasCompactSupport κ :=
    (isCompact_closedBall x₁' ε).of_isClosed_subset (isClosed_tsupport κ) hκ_supp
  have hκ_int1 : ∫ y', κ y' = 1 := by
    dsimp [κ]; rw [integral_sub_left_eq_self ρ_ε volume x₁', b_ε.integral_normed]
  have hpd_κ : ∀ (i : Fin N) (y' : EuclideanSpace ℝ (Fin N)),
      partialDeriv i (partialDeriv i κ) y' = partialDeriv i (partialDeriv i ρ_ε) (x₁' - y') :=
    fun i y' ↦ by
      have hsub_fd : ∀ w' : EuclideanSpace ℝ (Fin N),
          HasFDerivAt (fun z' ↦ x₁' - z')
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) w' := fun w' ↦ by
        rw [← zero_sub (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))]
        exact (hasFDerivAt_const x₁' w').sub (hasFDerivAt_id w')
      have h1 : partialDeriv i κ = fun w' ↦ -partialDeriv i ρ_ε (x₁' - w') := funext fun w' ↦ by
        have hfd := (hρ_cd.differentiable (by simp) _).hasFDerivAt.comp w' (hsub_fd w')
        rw [partialDeriv_apply]
        change (fderiv ℝ (ρ_ε ∘ fun z' ↦ x₁' - z') w') (EuclideanSpace.single i 1) = _
        rw [hfd.fderiv]; simp [partialDeriv_apply]
      rw [h1, partialDeriv_neg]
      have hfd := ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (m := ∞)
        (by simp) i).differentiable (by simp) _).hasFDerivAt.comp y' (hsub_fd y')
      rw [partialDeriv_apply]
      change -((fderiv ℝ (partialDeriv i ρ_ε ∘ fun z' ↦ x₁' - z') y')
        (EuclideanSpace.single i 1)) = _
      rw [hfd.fderiv]; simp [partialDeriv_apply]
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  have hae_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin N) × ℝ ∂volume.prod volume, p.2 ≠ 0 := by
    change ({p : EuclideanSpace ℝ (Fin N) × ℝ | p.2 = 0})ᶜ ∈ ae (volume.prod volume)
    rw [compl_mem_ae_iff, show {p : EuclideanSpace ℝ (Fin N) × ℝ | p.2 = 0} =
      Set.univ ×ˢ ({0} : Set ℝ) by ext ⟨_, _⟩; simp, Measure.prod_prod]; simp
  have h0_null : volume (thinHyperplane N) = 0 := by
    rw [← measurePreserving_splitVec.measure_preimage
      isClosed_thinHyperplane.measurableSet.nullMeasurableSet,
      show (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' thinHyperplane N =
        Set.univ ×ˢ ({0} : Set ℝ) by ext ⟨_, _⟩; simp, Measure.prod_prod]; simp
  have hg_strict : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r₁ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      tsupport χ ⊆ Ioo (t₁ - ρ) (t₁ + ρ) → deriv χ 0 = 0 → (∀ t, 0 ≤ χ t) →
      (∃ t₀, 0 < χ t₀) →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t < 0 := by
    intro ρ hρ hρ_le χ hχ_cd hχ_supp hdχ0 hχ_nn ⟨t₀, ht₀⟩
    have hχ_c : HasCompactSupport χ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (hχ_supp.trans Ioo_subset_Icc_self)
    let F_χ : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
    obtain ⟨hdF_int, hdF_int0⟩ := integral_weightedVerticalDiv_1d_zero ha_gt hχ_cd hχ_c hdχ0
    have hrew_g : (∫ t, g t * deriv F_χ t) = ∫ t, v_ε (splitVec x₁' t) * deriv F_χ t := by
      have hi1 : Integrable (fun t ↦ v_ε (splitVec x₁' t) * deriv F_χ t) volume :=
        Integrable.bdd_mul (c := C_vε) hdF_int
          (hv_ε_cont.comp (continuous_splitVec.comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ hC_vε _)
      rw [show (fun t ↦ g t * deriv F_χ t) =
          fun t ↦ v_ε (splitVec x₁' t) * deriv F_χ t - v_ε x₁ * deriv F_χ t from
          funext fun t ↦ by dsimp [g]; ring,
        integral_sub hi1 (hdF_int.const_mul _), integral_const_mul, hdF_int0, mul_zero, sub_zero]
    let R_χ : ℝ := |t₁| + ρ + 1
    have hR_χ_pos : 0 < R_χ := by dsimp [R_χ]; positivity
    have hχ_Ioo : tsupport χ ⊆ Ioo (-R_χ) R_χ := fun t ht ↦ by
      have h := hχ_supp ht
      exact ⟨by dsimp [R_χ]; linarith [neg_abs_le t₁, h.1],
             by dsimp [R_χ]; linarith [le_abs_self t₁, h.2]⟩
    have hwt_int : Integrable (fun t : ℝ ↦ |t| ^ a * χ t) volume := by
      have hint_pos : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a * χ t) volume 0 R_χ := by
        have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ a * χ t) volume 0 R_χ :=
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R_χ) ha_gt).mul_continuousOn
            hχ_cd.continuous.continuousOn
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_χ_pos.le] at h1 ⊢
        exact h1.congr_fun (fun t ht ↦ by simp [abs_of_pos ht.1]) measurableSet_Ioc
      have hint_neg : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a * χ t) volume (-R_χ) 0 := by
        have h2 := (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R_χ)
          ha_gt).mul_continuousOn
          (hχ_cd.continuous.comp continuous_neg).continuousOn).comp_mul_left (c := (-1 : ℝ))).symm
        rw [zero_div, div_neg, div_one] at h2
        exact h2.congr fun t ht ↦ by
          rw [uIoc_of_le (by linarith)] at ht; dsimp; rw [neg_one_mul, neg_neg, abs_of_nonpos ht.2]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (hint_neg.trans hint_pos)).integrable_of_ae_notMem_eq_zero
        (Eventually.of_forall fun t ht ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := χ) fun hm ↦
            ht ⟨(hχ_Ioo hm).1, (hχ_Ioo hm).2.le⟩])
    have hwt_pos : 0 < ∫ t : ℝ, |t| ^ a * χ t := by
      obtain ⟨t_p, ht_p_ne, ht_p_pos⟩ : ∃ t_p : ℝ, t_p ≠ 0 ∧ 0 < χ t_p := by
        by_cases h0 : t₀ = 0
        · subst h0
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
            (hχ_cd.continuous.continuousAt (x := 0)) (χ 0 / 2) (by linarith)
          refine ⟨δ₀ / 2, (half_pos hδ₀_pos).ne', ?_⟩
          have hd := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]; linarith)
          rw [Real.dist_eq, abs_lt] at hd; linarith
        · exact ⟨t₀, h0, ht₀⟩
      have hfn_pos : 0 < |t_p| ^ a * χ t_p :=
        mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht_p_ne) a) ht_p_pos
      have hfn_cont : ContinuousAt (fun t : ℝ ↦ |t| ^ a * χ t) t_p :=
        ((Real.continuousAt_rpow_const _ _ (Or.inl (abs_ne_zero.mpr ht_p_ne))).comp
          continuous_abs.continuousAt).mul hχ_cd.continuous.continuousAt
      obtain ⟨δ_p, hδ_p_pos, hδ_p⟩ :=
        Metric.continuousAt_iff.mp hfn_cont (|t_p| ^ a * χ t_p / 2) (by linarith)
      rw [integral_pos_iff_support_of_nonneg
        (fun t ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg t) a) (hχ_nn t)) hwt_int]
      refine lt_of_lt_of_le (by simp [Real.volume_Ioo, hδ_p_pos] :
        (0 : ENNReal) < volume (Ioo (t_p - δ_p / 2) (t_p + δ_p / 2))) (measure_mono fun t ht ↦ ?_)
      rw [Function.mem_support]
      have hd := hδ_p (x := t)
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [Real.dist_eq, abs_lt] at hd; linarith
    let Φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ κ (horizontalProj y) * χ (verticalCoord y)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (hκ_cd.comp (horizProjCLM N).contDiff).mul
        (hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff)
    have hΦ_ball : tsupport Φ ⊆ ball x₁ ε_tube := by
      refine (closure_minimal (t := closedBall x₁ (3 * ε_tube / 4)) (fun y hy ↦ ?_)
        isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
      rw [Function.mem_support] at hy
      have hy' : horizontalProj y ∈ closedBall x₁' ε :=
        hκ_supp (subset_tsupport κ fun h0 ↦ hy (by simp [Φ, h0]))
      have ht : verticalCoord y ∈ Ioo (t₁ - ρ) (t₁ + ρ) :=
        hχ_supp (subset_tsupport χ fun h0 ↦ hy (by simp [Φ, h0]))
      have hyx₁ : y - x₁ = splitVec (horizontalProj y - x₁') (verticalCoord y - t₁) := by
        conv_lhs =>
          rw [← splitVec_horizontalProj_verticalCoord y,
            ← splitVec_horizontalProj_verticalCoord x₁, ← splitVec_sub]
      rw [mem_closedBall, dist_eq_norm, hyx₁]
      have hsq := norm_splitVec_sq (horizontalProj y - x₁') (verticalCoord y - t₁)
      have h1 : ‖horizontalProj y - x₁'‖ ≤ ε_tube / 2 := by
        have := mem_closedBall.mp hy'; rw [dist_eq_norm] at this; linarith [hε_lt_tube]
      have h2 : |verticalCoord y - t₁| ≤ ε_tube / 4 := by
        have : r₁ ≤ ε_tube / 4 := min_le_left _ _
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h3 : (verticalCoord y - t₁) ^ 2 ≤ (ε_tube / 4) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (verticalCoord y - t₁)]) h2
      have h4 := sq_le_sq' (by linarith [norm_nonneg (horizontalProj y - x₁')]) h1
      nlinarith [norm_nonneg (splitVec (horizontalProj y - x₁') (verticalCoord y - t₁))]
    have hΦ_c : HasCompactSupport Φ :=
      (isCompact_closedBall x₁ ε_tube).of_isClosed_subset (isClosed_tsupport Φ)
        (hΦ_ball.trans ball_subset_closedBall)
    have hpd_vert_χ : ∀ z : EuclideanSpace ℝ (Fin (N + 1)),
        partialDeriv (Fin.last N) (fun w ↦ χ (verticalCoord w)) z = deriv χ (verticalCoord z) :=
      fun _ ↦ partialDeriv_last_comp_verticalCoord (hχ_cd.differentiable (by simp) _)
    have hΦ_test_U : IsVerticallyNeumannTestFun U Φ :=
      ⟨hΦ_cd, hΦ_c, hΦ_ball.trans (ball_subset_closedBall.trans hx₁_tube), fun x' ↦ by
        have hd_κ : DifferentiableAt ℝ (fun w ↦ κ (horizontalProj w)) (thinEmbed x') :=
          (hκ_cd.comp (horizProjCLM N).contDiff).differentiable (by simp) (thinEmbed x')
        have hd_χ : DifferentiableAt ℝ (fun w ↦ χ (verticalCoord w)) (thinEmbed x') :=
          (hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff).differentiable
            (by simp) (thinEmbed x')
        change partialDeriv (Fin.last N) (fun w ↦ κ (horizontalProj w) * χ (verticalCoord w))
          (thinEmbed x') = 0
        rw [partialDeriv_fun_mul (Fin.last N) hd_κ hd_χ,
          (partialDeriv_comp_horizontalProj (hκ_cd.differentiable (by simp) _)).2,
          hpd_vert_χ, verticalCoord_thinEmbed, hdχ0, mul_zero, zero_mul, add_zero]⟩
    obtain ⟨hi_uΦ, hle_uΦ⟩ :=
      hu_super Φ hΦ_test_U fun _ ↦ mul_nonneg (b_ε.nonneg_normed _) (hχ_nn _)
    let q₀ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ 0 + 1 * ‖y - thinEmbed 0‖ ^ 2
    have hq₀_eq : ∀ y, q₀ y = ‖y‖ ^ 2 := fun y ↦ by simp [q₀]
    have hq₀_cd : ContDiff ℝ 2 q₀ := contDiff_const.add
      (contDiff_const.mul ((((contDiff_norm_sq ℝ :
        ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖y‖ ^ 2).comp
        (contDiff_id.sub contDiff_const))).of_le (by norm_num)))
    have hq₀_ev : IsVerticallyEven q₀ := fun y ↦ by simp [hq₀_eq, norm_reflectVertical]
    obtain ⟨hi_qL, _, heq_q⟩ :=
      integral_mul_caffarelliSilvestreOp_eq ha_gt hq₀_cd hq₀_ev (hΦ_test_U.mono (subset_univ _))
    have hq_ae : (fun y ↦ caffarelliSilvestreOp a q₀ y * Φ y) =ᵐ[volume]
        fun y ↦ (2 * (N : ℝ) + 2 * (1 + a)) * (|verticalCoord y| ^ a * Φ y) := by
      filter_upwards [compl_mem_ae_iff.mpr h0_null] with y hy
      rw [mem_compl_iff, mem_thinHyperplane_iff] at hy
      dsimp [q₀]; rw [caffarelliSilvestreOp_affine_norm_sub_thinEmbed_sq 0 1 0 hy]; ring
    have hrhs_wt : (∫ y, |verticalCoord y| ^ a * Φ y) = ∫ t, |t| ^ a * χ t := by
      rw [← measurePreserving_splitVec.integral_comp hms]
      have h1 : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          |verticalCoord (splitVec p.1 p.2)| ^ a * Φ (splitVec p.1 p.2)) =
          fun p ↦ κ p.1 * (|p.2| ^ a * χ p.2) := funext fun ⟨_, _⟩ ↦ by simp [Φ]; ring
      change ∫ p : EuclideanSpace ℝ (Fin N) × ℝ,
        |verticalCoord (splitVec p.1 p.2)| ^ a * Φ (splitVec p.1 p.2) ∂volume.prod volume = _
      rw [h1, integral_prod_mul κ (fun t ↦ |t| ^ a * χ t), hκ_int1, one_mul]
    have hint_q_val : (∫ y, ‖y‖ ^ 2 * caffarelliSilvestreOp a Φ y) =
        (2 * (N : ℝ) + 2 * (1 + a)) * ∫ t, |t| ^ a * χ t := by
      calc ∫ y, ‖y‖ ^ 2 * caffarelliSilvestreOp a Φ y
          = ∫ y, q₀ y * caffarelliSilvestreOp a Φ y := by simp_rw [hq₀_eq]
        _ = ∫ y, caffarelliSilvestreOp a q₀ y * Φ y := heq_q
        _ = ∫ y, (2 * (N : ℝ) + 2 * (1 + a)) * (|verticalCoord y| ^ a * Φ y) :=
            integral_congr_ae hq_ae
        _ = (2 * (N : ℝ) + 2 * (1 + a)) * ∫ t, |t| ^ a * χ t := by
            rw [integral_const_mul, hrhs_wt]
    have hvc_La : ∀ y, v_c y * caffarelliSilvestreOp a Φ y =
        u y * caffarelliSilvestreOp a Φ y -
          η * (‖y‖ ^ 2 * caffarelliSilvestreOp a Φ y) := fun y ↦ by
      by_cases hy : y ∈ tsupport Φ
      · have hyU : y ∈ U := hx₁_tube (ball_subset_closedBall (hΦ_ball hy))
        have hy_cl : y ∈ closure U := subset_closure hyU
        have hy_big : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R_big :=
          mem_closedBall_zero_iff.mpr (by
            have := (mem_closedBall_zero_iff.mp (hR_U hy_cl)).trans (le_max_left R_U 0)
            dsimp [R_big]; linarith)
        rw [hv_c_eq y hy_big]; dsimp [v]; rw [hu_map y hy_cl]; ring
      · simp [caffarelliSilvestreOp_eq_zero_of_notMem_tsupport hy]
    have hi_qL' : Integrable (fun y ↦ ‖y‖ ^ 2 * caffarelliSilvestreOp a Φ y) volume := by
      simpa [hq₀_eq] using hi_qL
    have hi_vcΦ : Integrable (fun y ↦ v_c y * caffarelliSilvestreOp a Φ y) volume :=
      (hi_uΦ.sub (hi_qL'.const_mul η)).congr (Eventually.of_forall fun y ↦ (hvc_La y).symm)
    have hle_vcΦ : (∫ y, v_c y * caffarelliSilvestreOp a Φ y) ≤
        -c_strict * ∫ t, |t| ^ a * χ t := by
      rw [integral_congr_ae (Eventually.of_forall hvc_La),
        integral_sub hi_uΦ (hi_qL'.const_mul η), integral_const_mul, hint_q_val]
      dsimp [c_strict]; linarith
    have hLa_Φ : ∀ y' t, t ≠ 0 → caffarelliSilvestreOp a Φ (splitVec y' t) =
        (|t| ^ a * χ t) * (∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - y')) +
          κ y' * deriv F_χ t := fun y' t ht_ne ↦ by
      have hhl : horizontalLaplacian Φ (splitVec y' t) =
          (∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - y')) * χ t := by
        rw [horizontalLaplacian_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hχ_pd0 : ∀ z, partialDeriv i.castSucc (fun w ↦ χ (verticalCoord w)) z = 0 := fun z ↦ by
          have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ χ (verticalCoord w))
              (deriv χ (verticalCoord z) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)) z :=
            (hχ_cd.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
              (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt
          rw [partialDeriv_apply, hfd.fderiv]
          change _ * (EuclideanSpace.single i.castSucc (1 : ℝ)) (Fin.last N) = 0
          simp [Fin.castSucc_ne_last]
        have hp1 : partialDeriv i.castSucc Φ =
            fun z ↦ partialDeriv i κ (horizontalProj z) * χ (verticalCoord z) := funext fun z ↦ by
          have hd_κ : DifferentiableAt ℝ (fun w ↦ κ (horizontalProj w)) z :=
            (hκ_cd.comp (horizProjCLM N).contDiff).differentiable (by simp) z
          have hd_χ : DifferentiableAt ℝ (fun w ↦ χ (verticalCoord w)) z :=
            (hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff).differentiable
              (by simp) z
          change partialDeriv i.castSucc (fun w ↦ κ (horizontalProj w) * χ (verticalCoord w)) z = _
          rw [partialDeriv_fun_mul i.castSucc hd_κ hd_χ,
            hχ_pd0, mul_zero, add_zero,
            (partialDeriv_comp_horizontalProj (hκ_cd.differentiable (by simp) _)).1 i]
        have hd_pdκ : DifferentiableAt ℝ (fun z ↦ partialDeriv i κ (horizontalProj z))
            (splitVec y' t) :=
          (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hκ_cd (m := ∞) (by simp) i).comp
            (horizProjCLM N).contDiff).differentiable (by simp) (splitVec y' t))
        have hd_χ : DifferentiableAt ℝ (fun z ↦ χ (verticalCoord z)) (splitVec y' t) :=
          (hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff).differentiable
            (by simp) (splitVec y' t)
        rw [hp1, partialDeriv_fun_mul i.castSucc hd_pdκ hd_χ,
          hχ_pd0, mul_zero, add_zero,
          (partialDeriv_comp_horizontalProj
            ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hκ_cd (m := ∞)
              (by simp) i).differentiable (by simp) _)).1 i,
          horizontalProj_splitVec, verticalCoord_splitVec, hpd_κ]
      have hv : weightedVerticalDiv a Φ (splitVec y' t) = κ y' * deriv F_χ t := by
        have hfl : weightedVerticalFlux a Φ =
            fun w ↦ κ (horizontalProj w) * F_χ (verticalCoord w) := funext fun w ↦ by
          have hd_κ : DifferentiableAt ℝ (fun z ↦ κ (horizontalProj z)) w :=
            (hκ_cd.comp (horizProjCLM N).contDiff).differentiable (by simp) w
          have hd_χ : DifferentiableAt ℝ (fun z ↦ χ (verticalCoord z)) w :=
            (hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff).differentiable
              (by simp) w
          rw [weightedVerticalFlux_def]
          change |verticalCoord w| ^ a *
            partialDeriv (Fin.last N) (fun z ↦ κ (horizontalProj z) * χ (verticalCoord z)) w = _
          rw [partialDeriv_fun_mul (Fin.last N) hd_κ hd_χ,
            (partialDeriv_comp_horizontalProj (hκ_cd.differentiable (by simp) _)).2,
            hpd_vert_χ, zero_mul, zero_add]
          dsimp [F_χ]; ring
        have hdF_t : DifferentiableAt ℝ F_χ (verticalCoord (splitVec y' t)) := by
          rw [verticalCoord_splitVec]; exact differentiableAt_weightedFlux_1d hχ_cd ht_ne
        have hd_κ : DifferentiableAt ℝ (fun w ↦ κ (horizontalProj w)) (splitVec y' t) :=
          (hκ_cd.comp (horizProjCLM N).contDiff).differentiable (by simp) (splitVec y' t)
        have hd_F : DifferentiableAt ℝ (fun w ↦ F_χ (verticalCoord w)) (splitVec y' t) :=
          (hdF_t.hasDerivAt.comp_hasFDerivAt (splitVec y' t)
            (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt).differentiableAt
        rw [weightedVerticalDiv_def, hfl, partialDeriv_fun_mul (Fin.last N) hd_κ hd_F,
          (partialDeriv_comp_horizontalProj (hκ_cd.differentiable (by simp) _)).2,
          partialDeriv_last_comp_verticalCoord hdF_t,
          horizontalProj_splitVec, verticalCoord_splitVec, zero_mul, zero_add]
      rw [caffarelliSilvestreOp_def, verticalCoord_splitVec, hhl, hv]; ring
    have hi_part2 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        v_c (splitVec p.1 p.2) * (κ p.1 * deriv F_χ p.2)) (volume.prod volume) := by
      refine (((hκ_cd.continuous.integrable_of_hasCompactSupport hκ_c).norm.const_mul
        C_vε).mul_prod hdF_int.norm).mono'
        (((hv_c_cont.comp continuous_splitVec).aestronglyMeasurable).mul
          ((hκ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
            (hdF_int.aestronglyMeasurable.comp_snd)))
        (Eventually.of_forall fun ⟨y', t⟩ ↦
          calc ‖v_c (splitVec y' t) * (κ y' * deriv F_χ t)‖
              = ‖v_c (splitVec y' t)‖ * (‖κ y'‖ * ‖deriv F_χ t‖) := by
                rw [norm_mul (v_c _), norm_mul (κ _)]
            _ = (‖v_c (splitVec y' t)‖ * ‖κ y'‖) * ‖deriv F_χ t‖ := (mul_assoc _ _ _).symm
            _ ≤ (C_vε * ‖κ y'‖) * ‖deriv F_χ t‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hC_vc _) (norm_nonneg _)) (norm_nonneg _))
    have hi_vcΦ_prod := (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_vcΦ
    have hi_part1 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        v_c (splitVec p.1 p.2) * ((|p.2| ^ a * χ p.2) *
          ∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - p.1)))
        (volume.prod volume) :=
      (hi_vcΦ_prod.sub hi_part2).congr (hae_prod.mono fun ⟨y', t⟩ ht ↦ by
        dsimp [Function.comp_def]; rw [hLa_Φ y' t ht]; ring)
    have hinner_H : ∀ t : ℝ,
        (∫ y', v_c (splitVec y' t) * ((|t| ^ a * χ t) *
          ∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - y'))) =
        (|t| ^ a * χ t) * H_lap (splitVec x₁' t) := fun t ↦ by
      rw [show (∫ y', v_c (splitVec y' t) * ((|t| ^ a * χ t) *
            ∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - y'))) =
          (|t| ^ a * χ t) * ∫ y', ∑ i : Fin N,
            partialDeriv i (partialDeriv i ρ_ε) (x₁' - y') * v_c (splitVec y' t) by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y' ↦ by
          simp only [Finset.mul_sum]; congr 1; ext i; ring)]
      congr 1
      rw [integral_finsetSum Finset.univ (f := fun i y' ↦
          partialDeriv i (partialDeriv i ρ_ε) (x₁' - y') * v_c (splitVec y' t)) fun i _ ↦
        (((PaperLib.Analysis.PDE.ContDiff.partialDeriv
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (m := ∞) (by simp) i)
          (m := ∞) (by simp) i).continuous.comp (continuous_const.sub continuous_id)).mul
          (hv_c_cont.comp (continuous_splitVec.comp
            (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
          ((hasCompactSupport_partialDeriv_of_compact i
            (hasCompactSupport_partialDeriv_of_compact i hρ_c)).comp_homeomorph
            (Homeomorph.subLeft x₁')).mul_right,
        hH_lap_eq]
      simp only [horizontalProj_splitVec, verticalCoord_splitVec, convolution_def, lsmul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      rw [← integral_sub_left_eq_self (fun z' ↦
        partialDeriv i (partialDeriv i ρ_ε) z' * v_c (splitVec (x₁' - z') t)) volume x₁']
      exact integral_congr_ae (Eventually.of_forall fun y' ↦ by dsimp only; rw [sub_sub_cancel])
    have hlhs_split : (∫ y, v_c y * caffarelliSilvestreOp a Φ y) =
        (∫ t, (|t| ^ a * χ t) * H_lap (splitVec x₁' t)) +
          ∫ t, v_ε (splitVec x₁' t) * deriv F_χ t := by
      have hae_eq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          v_c (splitVec p.1 p.2) * caffarelliSilvestreOp a Φ (splitVec p.1 p.2))
          =ᵐ[volume.prod volume]
          fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
            v_c (splitVec p.1 p.2) * ((|p.2| ^ a * χ p.2) *
              ∑ i : Fin N, partialDeriv i (partialDeriv i ρ_ε) (x₁' - p.1)) +
            v_c (splitVec p.1 p.2) * (κ p.1 * deriv F_χ p.2) :=
        hae_prod.mono fun ⟨y', t⟩ ht ↦ by dsimp only; rw [hLa_Φ y' t ht]; ring
      rw [← measurePreserving_splitVec.integral_comp hms]
      change ∫ p : EuclideanSpace ℝ (Fin N) × ℝ,
        v_c (splitVec p.1 p.2) * caffarelliSilvestreOp a Φ (splitVec p.1 p.2)
          ∂volume.prod volume = _
      rw [integral_congr_ae hae_eq, integral_add hi_part1 hi_part2]
      congr 1
      · rw [integral_prod_symm _ hi_part1]
        exact integral_congr_ae (Eventually.of_forall hinner_H)
      · rw [integral_prod_symm _ hi_part2]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [v_ε, horizontalProj_splitVec, verticalCoord_splitVec, convolution_def,
          lsmul_apply, smul_eq_mul, κ]
        symm; rw [← integral_mul_const, ← integral_sub_left_eq_self (fun z' ↦
          ρ_ε z' * v_c (splitVec (x₁' - z') t) * deriv F_χ t) volume x₁']
        exact integral_congr_ae (Eventually.of_forall fun y' ↦ by
          dsimp only; rw [sub_sub_cancel]; ring)
    have hint_H : Integrable (fun t ↦ (|t| ^ a * χ t) * H_lap (splitVec x₁' t)) volume :=
      hi_part1.swap.integral_prod_left.congr (Eventually.of_forall fun t ↦ by
        simpa only [Function.comp_def, Prod.swap] using hinner_H t)
    have hhoriz_ge : -(c_strict / 2) * (∫ t, |t| ^ a * χ t) ≤
        ∫ t, (|t| ^ a * χ t) * H_lap (splitVec x₁' t) := by
      rw [← integral_const_mul]
      refine integral_mono (hwt_int.const_mul _) hint_H fun t ↦ ?_
      by_cases ht_supp : t ∈ tsupport χ
      · rw [mul_comm (-(c_strict / 2))]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) a) (hχ_nn t))
        have hdist : dist (splitVec x₁' t) x₁ < δ_hl := by
          rw [dist_eq_norm, show splitVec x₁' t - x₁ = splitVec 0 (t - t₁) by
            rw [← splitVec_horizontalProj_verticalCoord x₁, ← splitVec_sub]; simp [x₁', t₁]]
          have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) (t - t₁)
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add, ← sq_abs (t - t₁)] at hsq
          rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq, abs_lt]
          have ht_lt := hχ_supp ht_supp
          have : r₁ ≤ δ_hl / 3 := min_le_right _ _
          exact ⟨by linarith [ht_lt.1, hδ_hl_pos], by linarith [ht_lt.2, hδ_hl_pos]⟩
        have hd_hl := hδ_hl hdist
        rw [Real.dist_eq, abs_lt] at hd_hl; linarith [hH_lap_x₁]
      · simp [image_eq_zero_of_notMem_tsupport ht_supp]
    have hprod_pos : 0 < c_strict * ∫ t, |t| ^ a * χ t := mul_pos hc_strict hwt_pos
    have hhalf_eq : -(c_strict / 2) * (∫ t, |t| ^ a * χ t) =
        -(c_strict * ∫ t, |t| ^ a * χ t) / 2 := by ring
    rw [hlhs_split, ← hrew_g] at hle_vcΦ
    rw [hhalf_eq] at hhoriz_ge
    linarith only [hle_vcΦ, hhoriz_ge, hprod_pos]
  exact false_of_min_of_weighted_supersol_strict (B := C_vε + ‖v_ε x₁‖) ha_gt ha_lt hr₁_pos
    hg_cont (fun t ↦ (norm_sub_le (v_ε (splitVec x₁' t)) (v_ε x₁)).trans
      (by linarith [hC_vε (splitVec x₁' t)]))
    hg_t₁ hg_nn hg_strict

/-- **Weighted comparison principle for `L_a`** (`-1 < a < 1`): if `u₁` is Neumann-tested
distributionally `L_a`-harmonic and `u₂` is a Neumann-tested distributional `L_a`-supersolution
on a bounded open set `U ⊆ ℝ^{N+1}`, both continuous on `closure U` with `u₁ ≤ u₂` on
`frontier U`, then `u₁ ≤ u₂` on `U`. -/
theorem le_on_of_isDistributionalLaHarmonic_of_supersol {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closure U))
    (hu₂_cont : ContinuousOn u₂ (closure U))
    (hu₁_harm : IsNeumannDistributionalLaHarmonic a U u₁)
    (hu₂_super : IsNeumannDistributionalLaSupersol a U u₂)
    (hbdry : ∀ y ∈ frontier U, u₁ y ≤ u₂ y)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ U) :
    u₁ x ≤ u₂ x := by
  have h := weighted_min_principle (M := 0) ha_gt ha_lt hU_open hU_bdd
    (hu₂_cont.sub hu₁_cont) (hu₂_super.add hu₁_harm.neg.isNeumannDistributionalLaSupersol)
    (fun y hy ↦ sub_nonneg.mpr (hbdry y hy)) hx
  dsimp at h; linarith

end WeightedMinPrinciple

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete radial supersolution witness on the unit ball**: `u(x) = 1 - ‖x‖²` is continuous on
`closure (ball 0 1)`, is a Neumann-tested distributional `L_a`-supersolution on `ball 0 1`
(`-1 < a < 1`), vanishes on `frontier (ball 0 1)`, and is strictly positive on `ball 0 1`. -/
theorem isDistributionalLaSupersol_one_sub_norm_sq_ball {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) :
    let U := Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1
    let u := fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ 1 - ‖x‖ ^ 2
    ContinuousOn u (closure U) ∧ IsNeumannDistributionalLaSupersol a U u ∧
      (∀ y ∈ frontier U, 0 ≤ u y) ∧ (∀ x ∈ U, 0 < u x) := by
  intro U u
  have hu_eq : u = fun y ↦ 1 + (-1 : ℝ) * ‖y - thinEmbed 0‖ ^ 2 :=
    funext fun y ↦ by dsimp [u]; simp; ring
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.sub ((contDiff_norm_sq ℝ :
      ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖x‖ ^ 2).of_le (by norm_num))
  have hu_even : IsVerticallyEven u := fun x ↦ by simp [u]
  have hu_super_univ : IsNeumannDistributionalLaSupersol a Set.univ u :=
    isNeumannDistributionalLaSupersol_of_contDiff_of_even ha_gt hu_cd hu_even fun x hx ↦ by
      rw [hu_eq, caffarelliSilvestreOp_affine_norm_sub_thinEmbed_sq 1 (-1) 0 hx]
      have ha1 : 0 < 1 + a := by linarith
      have hpos : 0 ≤ (2 * (N : ℝ) + 2 * (1 + a)) * |verticalCoord x| ^ a :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) a)
      linarith
  refine ⟨hu_cd.continuous.continuousOn, hu_super_univ.mono (subset_univ _), fun y hy ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (N + 1))) one_ne_zero, mem_sphere_zero_iff_norm]
      at hy
    simp [u, hy]
  · let r : ℝ := (1 + ‖x‖) / 2
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg x]
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r :=
      mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
    have hle := weighted_min_principle (M := 1 - r ^ 2) ha_gt ha_lt isOpen_ball
      isBounded_ball hu_cd.continuous.continuousOn
      (hu_super_univ.mono (subset_univ _)) (fun y hy ↦ by
        rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (N + 1))) hr_pos.ne',
          mem_sphere_zero_iff_norm] at hy
        simp [u, hy]) hx_ball
    have hr2 : r ^ 2 < 1 := by nlinarith
    linarith

/-- **Sharpness counterexample (unbounded domain)**: on `U = Set.univ`, the continuous
Neumann-tested distributional `L_a`-supersolution `u(x) = -(1 - a) x_{N+1}²` satisfies the
boundary inequality vacuously (`frontier Set.univ = ∅`) yet takes strictly negative values. -/
theorem weighted_min_principle_unbounded_counterexample {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) :
    ∃ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      Continuous u ∧ IsNeumannDistributionalLaSupersol a Set.univ u ∧
      (∀ y ∈ frontier (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))), 0 ≤ u y) ∧
      ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))), u x < 0 := by
  refine ⟨(1 - a) • fun x ↦ -(verticalCoord x) ^ 2,
    continuous_const.smul (continuous_verticalCoord.pow 2).neg,
    (isNeumannDistributionalLaSupersol_neg_verticalCoord_sq ha_gt).2.smul (by linarith),
    by simp [frontier_univ], splitVec 0 1, mem_univ _, ?_⟩
  simp [smul_eq_mul]; linarith

/-- **Sharpness counterexample (omitted boundary lower bound)**: on `U = ball 0 1`, the constant
Neumann-tested distributional `L_a`-supersolution `u(x) = -(1 - a)` satisfies all domain and
regularity hypotheses of `weighted_min_principle` except the boundary lower bound `0 ≤ u` on
`frontier U`, and fails `0 ≤ u` on `U`. -/
theorem weighted_min_principle_no_bdry_counterexample {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ),
      IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ ContinuousOn u (closure U) ∧
      IsNeumannDistributionalLaSupersol a U u ∧ ∃ x ∈ U, u x < 0 := by
  refine ⟨ball 0 1, fun _ ↦ -(1 - a), isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    isBounded_ball, continuousOn_const,
    (isNeumannDistributionalLaHarmonic_const ha_gt (ball 0 1)
      (-(1 - a))).isNeumannDistributionalLaSupersol,
    0, mem_ball_self zero_lt_one, by linarith⟩

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
