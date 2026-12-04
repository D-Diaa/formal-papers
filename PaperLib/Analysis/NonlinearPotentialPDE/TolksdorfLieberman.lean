/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevCompactness
import PaperLib.Analysis.NonlinearPotentialPDE.NeumannRegularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lindqvist Variational Eigenpairs and Tolksdorf--Lieberman Regularity for the Neumann `p`-Laplacian

This module establishes the two canonical analytic pillars for the quasilinear Neumann `p`-Laplace
eigenvalue problem on compact connected smooth Riemannian manifolds with (possibly empty) smooth
boundary, together with their consequences. The Lindqvist variational eigenpair theorem
(`lindqvist_firstNeumannPLaplaceEigenpair`) and its direct consequences are proved unconditionally
under standard Lean axioms via the direct method of the calculus of variations on `W^{1,p}(M)` and
Rellich--Kondrachov compactness. standard Lean axioms 1D base-case witnesses and
hypothesis-sharpness
counterexamples for both pillars live in the companion module under standard Lean axioms
`PaperLib.Analysis.NonlinearPotentialPDE.FlatIntervalNeumann`.

## Main declarations

* Proved variational theorem: `lindqvist_firstNeumannPLaplaceEigenpair`, together with its
  corollaries under standard Lean axioms `firstNeumannPLaplaceEigenvalue_pos`,
  `exists_firstNeumannPLaplaceEigenfunction`, and
  `pPoincare_of_integral_signedPower_eq_zero`.
* Canonical `megatheorem`: `tolksdorfLieberman_neumannPLaplaceRegularity`.
* Standard `@[megatheorem_corollary]`s:
  `contMDiff_one_of_isWeakNeumannPLaplaceEigenfunction`,
  `holder_grad_of_isWeakNeumannPLaplaceEigenfunction`,
  `neumann_boundary_of_isWeakNeumannPLaplaceEigenfunction`,
  `contMDiffAt_two_and_pLaplaceBeltrami_eq_of_mgradient_ne_zero`,
  `contMDiffAt_three_of_mgradient_ne_zero`,
  `integral_comp_eq_of_isWeakNeumannPLaplaceEigenfunction`,
  `exists_rescaled_firstNeumannPLaplaceEigenfunction`.

## References

* P. Tolksdorf, *J. Differential Equations* 51 (1984), 126--150.
* G. M. Lieberman, *Nonlinear Anal.* 12 (1988), 1203--1219.
* P. Lindqvist, *Proc. Amer. Math. Soc.* 109 (1990), 157--164.
* T. Lê, *Proc. Roy. Soc. Edinburgh Sect. A* 136 (2006), 1143--1168.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### 0. Scalar Elementary Inequalities -/

section ScalarHelpers

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left a b)
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) h1 hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two hm
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two p)

private lemma abs_signedPower_le_rpow_add_one {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |signedPower p s| ≤ |s| ^ p + 1 := by
  rw [abs_signedPower hp]
  simpa only [mul_one, Real.one_rpow] using
    rpow_sub_one_mul_le_rpow_add_rpow hp (abs_nonneg s) zero_le_one

private lemma signedPower_sub_le {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (s : ℝ) :
    signedPower p (s - R) ≤ -(R / 2) ^ (p - 1) + (4 / R) * |s| ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases le_or_gt s (R / 2) with hs | hs
  · have hneg : s - R < 0 := by linarith
    have hpow : (R / 2) ^ (p - 1) ≤ (-(s - R)) ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hp1.le
    rw [signedPower_of_neg p hneg]
    have hnn : 0 ≤ (4 / R) * |s| ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg s) p)
    linarith
  · have hs_pos : 0 < s := (half_pos hR).trans hs
    have hsp_le : signedPower p (s - R) ≤ s ^ (p - 1) := by
      rcases le_or_gt s R with hle | hgt
      · have hnp : signedPower p (s - R) ≤ 0 := by
          by_contra hlt
          push Not at hlt
          have h0 : 0 ≤ s - R := (signedPower_nonneg_iff p (s - R)).mp hlt.le
          have h0' : s - R = 0 := le_antisymm (sub_nonpos.mpr hle) h0
          rw [h0', signedPower_zero] at hlt
          exact lt_irrefl 0 hlt
        exact hnp.trans (Real.rpow_nonneg hs_pos.le _)
      · rw [signedPower_of_nonneg hp (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hp1.le
    have hR2_le : (R / 2) ^ (p - 1) ≤ s ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hs.le hp1.le
    have hsp_eq : s ^ p = s ^ (p - 1) * s := by
      rw [← Real.rpow_add_one hs_pos.ne' (p - 1)]; congr 1; ring
    have h4R : (2 : ℝ) ≤ (4 / R) * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]; linarith
    have hmul : 2 * s ^ (p - 1) ≤ (4 / R) * |s| ^ p := by
      rw [abs_of_pos hs_pos, hsp_eq, ← mul_assoc]
      calc 2 * s ^ (p - 1) ≤ (4 / R) * s * s ^ (p - 1) :=
            mul_le_mul_of_nonneg_right h4R (Real.rpow_nonneg hs_pos.le _)
        _ = (4 / R) * s ^ (p - 1) * s := by ring
    linarith

private lemma rpow_div_add_signedPower_mul_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    |a| ^ p / p + signedPower p a * (b - a) ≤ |b| ^ p / p := by
  have h := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le (E := ℝ) hp a b
  simpa only [Real.norm_eq_abs, Real.inner_apply, TauCeti.PDE.pLaplaceVec_def, smul_eq_mul,
    ← signedPower_def] using h

end ScalarHelpers

/-! ### 1. Canonical Pillars: Proved Lindqvist Eigenpair and Tolksdorf--Lieberman Regularity -/

section Megatheorems

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Every smooth Riemannian metric on the tangent bundle of `M` is in particular continuous. -/
local instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

omit [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma exists_nonconstant_contMDiff_one [T2Space M] [ConnectedSpace M] :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f ∧ ∃ x y : M, f x ≠ f y := by
  let c : M := Classical.arbitrary M
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set y₀ := φ c
  obtain ⟨R, hR, hball_sub⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) c)
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let b : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr, by linarith⟩
  let f : M → ℝ := φ.source.indicator fun x ↦ b (φ x)
  have hf_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f := by
    intro x
    by_cases hx : x ∈ φ.source
    · have hev : f =ᶠ[𝓝 x] fun z ↦ b (φ z) := by
        filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx] with z hz
        exact Set.indicator_of_mem hz _
      have hφ : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 φ x :=
        (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := (∞ : WithTop ℕ∞))
          (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])).of_le (by simp)
      exact (((b.contDiff (n := 1)).contMDiff.contMDiffAt).comp x hφ).congr_of_eventuallyEq hev
    · let K₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        Metric.closedBall y₀ r ∩ range (𝓡∂ (n + 1))
      have hK₀_sub : K₀ ⊆ φ.target :=
        (inter_subset_inter_left _ (Metric.closedBall_subset_ball hrR)).trans hball_sub
      have hrange_closed : IsClosed (range (𝓡∂ (n + 1))) := by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
      have hK_cpt : IsCompact (φ.symm '' K₀) :=
        ((isCompact_closedBall y₀ r).inter_right hrange_closed).image_of_continuousOn
          ((continuousOn_extChartAt_symm c).mono hK₀_sub)
      have hx_notK : x ∉ φ.symm '' K₀ := by
        rintro ⟨y, hy, rfl⟩
        exact hx (φ.map_target (hK₀_sub hy))
      have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hx_notK] with z hz
        by_cases hzs : z ∈ φ.source
        · dsimp only [f]
          rw [Set.indicator_of_mem hzs]
          have hnot : φ z ∉ Metric.closedBall y₀ r := fun hcb ↦ by
            have hmem : φ z ∈ K₀ :=
              ⟨hcb, extChartAt_target_subset_range c (φ.map_source hzs)⟩
            exact hz ⟨φ z, hmem, φ.left_inv hzs⟩
          have hgt : r < dist (φ z) y₀ :=
            not_le.mp (by simpa [Metric.mem_closedBall] using hnot)
          exact b.zero_of_le_dist hgt.le
        · exact Set.indicator_of_notMem hzs _
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let y₁ : EuclideanSpace ℝ (Fin (n + 1)) :=
    y₀ + r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hdist : dist y₁ y₀ = r := by
    rw [dist_eq_norm]
    have hsub : y₁ - y₀ = r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
      simp [y₁]
    have hsingle : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, hsingle, mul_one]
  have hy₁_range : y₁ ∈ range (𝓡∂ (n + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    have hy0_nn : 0 ≤ y₀ 0 := by
      have hm : y₀ ∈ range (𝓡∂ (n + 1)) :=
        extChartAt_target_subset_range c (mem_extChartAt_target c)
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    have hy10 : y₁ 0 = y₀ 0 + r := by simp [y₁]
    change 0 ≤ y₁ 0
    linarith
  have hy₁_target : y₁ ∈ φ.target :=
    hball_sub ⟨Metric.mem_ball.mpr (by rw [hdist]; exact hrR), hy₁_range⟩
  have hfc : f c = 1 := by
    dsimp only [f]
    rw [Set.indicator_of_mem (mem_extChartAt_source c)]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hfx₁ : f (φ.symm y₁) = 0 := by
    dsimp only [f]
    rw [Set.indicator_of_mem (φ.map_target hy₁_target), φ.right_inv hy₁_target]
    exact b.zero_of_le_dist (by simp [b, hdist])
  exact ⟨f, hf_c1, c, φ.symm y₁, by rw [hfc, hfx₁]; norm_num⟩

private lemma exists_integral_signedPower_sub_eq_zero [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∃ c : ℝ,
      (∫ x, signedPower p (u x - c) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0 := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hu_pow : Integrable (fun x ↦ |u x| ^ p) dV := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hvol_pos : 0 < dV.real univ := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos dV univ_nonempty).ne' (measure_ne_top dV univ)
  let F : ℝ → ℝ := fun c ↦ ∫ x, signedPower p (u x - c) ∂dV
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro c₀
    let bound : M → ℝ := fun x ↦ (2 : ℝ) ^ p * (|u x| ^ p + (|c₀| + 1) ^ p) + 1
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun c ↦ (continuous_signedPower hp).comp_aestronglyMeasurable
        (hu.aestronglyMeasurable.sub aestronglyMeasurable_const)) ?_
      (((hu_pow.add (integrable_const _)).const_mul _).add (integrable_const _))
      (Eventually.of_forall fun x ↦
        ((continuous_signedPower hp).comp
          (continuous_const.sub continuous_id)).continuousAt.tendsto)
    filter_upwards [Metric.closedBall_mem_nhds c₀ zero_lt_one] with c hc
    refine Eventually.of_forall fun x ↦ ?_
    have hc_le : |c| ≤ |c₀| + 1 := by
      have hdist : |c - c₀| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hc
      linarith [abs_sub_abs_le_abs_sub c c₀]
    have hsub_le : |u x - c| ≤ |u x| + (|c₀| + 1) := (abs_sub (u x) c).trans (by linarith)
    rw [Real.norm_eq_abs]
    calc |signedPower p (u x - c)| ≤ |u x - c| ^ p + 1 := abs_signedPower_le_rpow_add_one hp _
      _ ≤ (|u x| + (|c₀| + 1)) ^ p + 1 := by
          gcongr
      _ ≤ bound x := by
          have h2 := add_rpow_le_two_rpow_mul hp0.le (abs_nonneg (u x))
            (by positivity : 0 ≤ |c₀| + 1)
          linarith
  let R : ℝ := max 2 (4 * (∫ x, |u x| ^ p ∂dV) / dV.real univ + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_big : 4 * (∫ x, |u x| ^ p ∂dV) / dV.real univ + 1 ≤ R := le_max_right _ _
  have hneg_of_abs : ∀ {v : M → ℝ}, AEStronglyMeasurable v dV → (∀ x, |v x| = |u x|) →
      ∫ x, signedPower p (v x - R) ∂dV < 0 := fun {v} hv_meas hv_abs ↦ by
    have hv_int : Integrable (fun x ↦ signedPower p (v x - R)) dV := by
      have hdom : Integrable (fun x ↦ (2 : ℝ) ^ p * (|u x| ^ p + R ^ p) + 1) dV :=
        (((hu_pow.add (integrable_const _)).const_mul _).add (integrable_const _))
      refine hdom.mono'
        ((continuous_signedPower hp).comp_aestronglyMeasurable
          (hv_meas.sub aestronglyMeasurable_const))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hsub : |v x - R| ≤ |u x| + R := by
        simpa [hv_abs x, abs_of_pos hR_pos] using abs_sub (v x) R
      calc |signedPower p (v x - R)| ≤ |v x - R| ^ p + 1 := abs_signedPower_le_rpow_add_one hp _
        _ ≤ (|u x| + R) ^ p + 1 := by gcongr
        _ ≤ (2 : ℝ) ^ p * (|u x| ^ p + R ^ p) + 1 := by
            linarith [add_rpow_le_two_rpow_mul hp0.le (abs_nonneg (u x)) hR_pos.le]
    have hupper_int : Integrable (fun x ↦ -(R / 2) ^ (p - 1) + (4 / R) * |u x| ^ p) dV :=
      (integrable_const _).add (hu_pow.const_mul _)
    have hle : ∫ x, signedPower p (v x - R) ∂dV ≤
        ∫ x, (-(R / 2) ^ (p - 1) + (4 / R) * |u x| ^ p) ∂dV :=
      integral_mono hv_int hupper_int fun x ↦ by
        simpa only [hv_abs x] using signedPower_sub_le hp hR_pos (v x)
    have hcalc : ∫ x, (-(R / 2) ^ (p - 1) + (4 / R) * |u x| ^ p) ∂dV =
        -(R / 2) ^ (p - 1) * dV.real univ + (4 / R) * ∫ x, |u x| ^ p ∂dV := by
      rw [integral_add (integrable_const _) (hu_pow.const_mul _), integral_const, smul_eq_mul,
        integral_const_mul, mul_comm (dV.real univ)]
    have h1_le : (1 : ℝ) ≤ (R / 2) ^ (p - 1) := Real.one_le_rpow (by linarith) hp1.le
    have hterm1 : -(R / 2) ^ (p - 1) * dV.real univ ≤ -dV.real univ := by nlinarith
    have hterm2 : (4 / R) * ∫ x, |u x| ^ p ∂dV < dV.real univ := by
      have hlt : 4 * (∫ x, |u x| ^ p ∂dV) / dV.real univ < R := by linarith
      have hmul : 4 * ∫ x, |u x| ^ p ∂dV < R * dV.real univ := (div_lt_iff₀ hvol_pos).mp hlt
      rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
      linarith
    linarith
  have hFR : F R < 0 := hneg_of_abs hu.aestronglyMeasurable (fun _ ↦ rfl)
  have hFnegR : 0 < F (-R) := by
    have hlt := hneg_of_abs hu.aestronglyMeasurable.neg (fun x ↦ abs_neg (u x))
    have heq : (fun x ↦ signedPower p (-u x - R)) = fun x ↦ -signedPower p (u x - (-R)) := by
      ext x
      have : -u x - R = -(u x - (-R)) := by ring
      rw [this, signedPower_neg]
    change ∫ x, signedPower p (-u x - R) ∂dV < 0 at hlt
    rw [heq, integral_neg] at hlt
    exact neg_lt_zero.mp hlt
  obtain ⟨c, -, hc⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ R) hF_cont.continuousOn ⟨hFR.le, hFnegR.le⟩
  exact ⟨c, hc⟩

private lemma nonempty_neumannZeroMeanCone [T2Space M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) :
    (neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p).Nonempty := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨f, hf_c1, x₁, x₂, hne⟩ := exists_nonconstant_contMDiff_one (n := n) (M := M)
  have hf_lp : MemLp f (ENNReal.ofReal p) dV :=
    hf_c1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  obtain ⟨c, hc⟩ := exists_integral_signedPower_sub_eq_zero hp hf_lp
  let u : M → ℝ := fun x ↦ f x - c
  have hu_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := hf_c1.sub contMDiff_const
  have hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u (mgradient (𝓡∂ (n + 1)) u) :=
    hasWeakMGradientLp_of_contMDiff hp0 hu_c1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, u x₀ ≠ 0 := by
    by_cases h1 : u x₁ = 0
    · exact ⟨x₂, fun h2 ↦ hne (by dsimp only [u] at h1 h2; linarith)⟩
    · exact ⟨x₁, h1⟩
  have hu_pos : 0 < ∫ x, |u x| ^ p ∂dV := by
    by_contra! hle
    have h0 := le_antisymm hle (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p) (hg.integrable_abs_rpow hp0)).mp h0
    have hmeas_pos := (isOpen_ne.preimage hu_c1.continuous).measure_pos dV ⟨x₀, hx₀⟩
    refine hmeas_pos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
    intro y hy hpow
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hy) p).ne' hpow
  exact ⟨u, (mem_neumannZeroMeanCone_iff _ _ _).mpr
    ⟨⟨mgradient (𝓡∂ (n + 1)) u, hg⟩, hu_pos, hg.integrable_signedPower hp, hc⟩⟩

private lemma pPoincare_of_hasWeakMGradientLp_zero_mean {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hmean : (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0) :
    firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p *
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ≤
      ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hu_nn : 0 ≤ ∫ x, |u x| ^ p ∂dV :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rcases eq_or_lt_of_le hu_nn with hu0 | hupos
  · rw [← hu0, mul_zero]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  · have hcone : u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p :=
      (mem_neumannZeroMeanCone_iff _ _ _).mpr
        ⟨⟨g, hg⟩, hupos, hg.integrable_signedPower hp, hmean⟩
    have hle := firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf hcone hg
    rw [pRayleighQuotientOf_def, le_div_iff₀ hupos] at hle
    exact hle

private lemma tendsto_integral_abs_rpow_of_tendsto_Lp {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {u : M → ℝ}
    (huSeq : ∀ k,
      MemLp (uSeq k) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hu : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv : Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, |uSeq k x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
      atTop (𝓝 (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
  let _ := fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpow : ∀ {v : M → ℝ} (hv : MemLp v pE dV),
      ∫ x, |v x| ^ p ∂dV = ‖hv.toLp v‖ ^ p := fun hv ↦ by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (hv.toLp _)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs]
  let U : ℕ → Lp ℝ pE dV := fun k ↦ (huSeq k).toLp (uSeq k)
  let U₀ : Lp ℝ pE dV := hu.toLp u
  have hdiff_pow (k : ℕ) : ‖U k - U₀‖ ^ p = ∫ x, |uSeq k x - u x| ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (U k - U₀)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U k) U₀, (huSeq k).coeFn_toLp, hu.coeFn_toLp] with x hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
  have hU_tend : Tendsto U atTop (𝓝 U₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by positivity))
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    refine ((h0 ▸ hcont.tendsto).comp hconv).congr fun k ↦ ?_
    simp only [Function.comp_apply, ← hdiff_pow k, one_div]
    exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
  have hlim : Tendsto (fun k ↦ ‖U k‖ ^ p) atTop (𝓝 (‖U₀‖ ^ p)) :=
    (hU_tend.norm).rpow_const (Or.inr hp0.le)
  rw [hpow hu]
  exact hlim.congr fun k ↦ (hpow (huSeq k)).symm

private lemma integral_signedPower_eq_zero_of_tendsto_Lp {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {u : M → ℝ}
    (huSeq : ∀ k,
      MemLp (uSeq k) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hu : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hmean : ∀ k,
      (∫ x, signedPower p (uSeq k x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0)
    (hconv : Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0 := by
  let _ := fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hex (j N : ℕ) :
      ∃ k, N < k ∧ ∫ x, |uSeq k x - u x| ^ p ∂dV < ((1 / 2 : ℝ) ^ j) ^ p := by
    obtain ⟨M₀, hM₀⟩ :=
      Metric.tendsto_atTop.mp hconv (((1 / 2 : ℝ) ^ j) ^ p) (by positivity)
    refine ⟨max M₀ (N + 1), by omega, ?_⟩
    have hdist := hM₀ (max M₀ (N + 1)) (le_max_left _ _)
    have hnn : 0 ≤ ∫ x, |uSeq (max M₀ (N + 1)) x - u x| ^ p ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hdist
  let ψ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hex 0 0)) fun j prev ↦ Classical.choose (hex (j + 1) prev)
  have hψ_bound (j : ℕ) : ∫ x, |uSeq (ψ j) x - u x| ^ p ∂dV < ((1 / 2 : ℝ) ^ j) ^ p := by
    cases j with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ j => exact (Classical.choose_spec (hex (j + 1) (ψ j))).2
  have hdiff_eLp (j : ℕ) :
      eLpNorm (fun x ↦ |uSeq (ψ j) x - u x|) pE dV ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    have hmeas_j : AEStronglyMeasurable (fun x ↦ |uSeq (ψ j) x - u x|) dV := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((huSeq (ψ j)).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hmeas_j, hpE_toReal]
    have hint : Integrable (fun x ↦ |uSeq (ψ j) x - u x| ^ p) dV := by
      simpa only [hpE_toReal, Real.norm_eq_abs, Pi.sub_apply] using
        ((huSeq (ψ j)).sub hu).integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
    have hlint : ∫⁻ x, ‖|uSeq (ψ j) x - u x|‖ₑ ^ p ∂dV =
        ENNReal.ofReal (∫ x, |uSeq (ψ j) x - u x| ^ p ∂dV) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hlint]
    calc (ENNReal.ofReal (∫ x, |uSeq (ψ j) x - u x| ^ p ∂dV)) ^ (1 / p)
        ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hψ_bound j).le) (by positivity)
      _ = ENNReal.ofReal ((((1 / 2 : ℝ) ^ j) ^ p) ^ (1 / p)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          rw [one_div p, Real.rpow_rpow_inv (by positivity) hp0.ne']
  let S_N : ℕ → M → ℝ := fun N x ↦ ∑ j ∈ Finset.range N, |uSeq (ψ j) x - u x|
  have hSN_meas (N : ℕ) : AEStronglyMeasurable (S_N N) dV := by
    induction N with
    | zero => simpa [S_N] using aestronglyMeasurable_const
    | succ N ih =>
        have hstep : S_N (N + 1) = fun x ↦ S_N N x + |uSeq (ψ N) x - u x| := by
          ext x; exact Finset.sum_range_succ _ N
        rw [hstep]
        exact ih.add (((huSeq (ψ N)).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm)
  have hSN_eLp (N : ℕ) : eLpNorm (S_N N) pE dV ≤ ENNReal.ofReal 2 := by
    have hsum_le :
        eLpNorm (S_N N) pE dV ≤ ENNReal.ofReal (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) := by
      induction N with
      | zero => simp [S_N]
      | succ N ih =>
          have hstep : S_N (N + 1) = S_N N + fun x ↦ |uSeq (ψ N) x - u x| := by
            ext x; exact Finset.sum_range_succ _ N
          rw [hstep, Finset.sum_range_succ,
            ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
          exact (eLpNorm_add_le Fact.out).trans (add_le_add ih (hdiff_eLp N))
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have hgeo : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  let S : M → ℝ≥0∞ := fun x ↦ ∑' j : ℕ, ‖uSeq (ψ j) x - u x‖ₑ
  have hSN_lint (N : ℕ) :
      ∫⁻ x, (∑ j ∈ Finset.range N, ‖uSeq (ψ j) x - u x‖ₑ) ^ p ∂dV ≤
        (ENNReal.ofReal 2) ^ p := by
    have heq : ∀ x,
        ∑ j ∈ Finset.range N, ‖uSeq (ψ j) x - u x‖ₑ = ‖S_N N x‖ₑ := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact Finset.sum_congr rfl fun j _ ↦ Real.eNorm_eq_ofReal_abs _
    simp_rw [heq]
    have h1 := hSN_eLp N
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top (hSN_meas N),
      hpE_toReal] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hS_aem : AEMeasurable S dV := by
    refine AEMeasurable.tsum fun j ↦ ?_
    exact ((huSeq (ψ j)).aestronglyMeasurable.sub hu.aestronglyMeasurable).eNorm
  have hS_lint : ∫⁻ x, (S x) ^ p ∂dV ≤ (ENNReal.ofReal 2) ^ p := by
    have hsup : ∀ x,
        (S x) ^ p = ⨆ N : ℕ, (∑ j ∈ Finset.range N, ‖uSeq (ψ j) x - u x‖ₑ) ^ p :=
      fun x ↦ by
        simp only [S, ENNReal.tsum_eq_iSup_nat]
        exact ENNReal.iSup_rpow_of_pos hp0 _
    simp_rw [hsup]
    rw [lintegral_iSup'
      (f := fun N x ↦ (∑ j ∈ Finset.range N, ‖uSeq (ψ j) x - u x‖ₑ) ^ p)
      (fun N ↦ ((Finset.range N).aemeasurable_fun_sum fun j _ ↦
        ((huSeq (ψ j)).aestronglyMeasurable.sub hu.aestronglyMeasurable).eNorm).pow_const p)
      (Eventually.of_forall fun x N M hNM ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hNM)) hp0.le)]
    exact iSup_le hSN_lint
  have hS_lint_ne_top : ∫⁻ x, (S x) ^ p ∂dV ≠ ⊤ :=
    (hS_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)).ne
  have hSp_ae_lt : ∀ᵐ x ∂dV, (S x) ^ p < ⊤ :=
    ae_lt_top' (hS_aem.pow_const p) hS_lint_ne_top
  have hS_ae_lt : ∀ᵐ x ∂dV, S x < ⊤ := by
    filter_upwards [hSp_ae_lt] with x hx
    by_contra htop
    have hs : S x = ⊤ := top_unique (not_lt.mp htop)
    rw [hs, ENNReal.top_rpow_of_pos hp0] at hx
    exact lt_irrefl ⊤ hx
  have hS_pow_int : Integrable (fun x ↦ (S x).toReal ^ p) dV := by
    have heq : (fun x ↦ (S x).toReal ^ p) = fun x ↦ ((S x) ^ p).toReal :=
      funext fun x ↦ ENNReal.toReal_rpow (S x) p
    rw [heq]
    exact integrable_toReal_of_lintegral_ne_top (hS_aem.pow_const p) hS_lint_ne_top
  have hu_pow : Integrable (fun x ↦ |u x| ^ p) dV := by
    simpa only [hpE_toReal, Real.norm_eq_abs] using
      hu.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
  let bound : M → ℝ := fun x ↦ (2 : ℝ) ^ p * (|u x| ^ p + (S x).toReal ^ p) + 1
  have hdom : Integrable bound dV :=
    (((hu_pow.add hS_pow_int).const_mul _).add (integrable_const _))
  have htend : Tendsto (fun j ↦ ∫ x, signedPower p (uSeq (ψ j) x) ∂dV) atTop
      (𝓝 (∫ x, signedPower p (u x) ∂dV)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun j ↦ (continuous_signedPower hp).comp_aestronglyMeasurable
        (huSeq (ψ j)).aestronglyMeasurable) hdom ?_ ?_
    · intro j
      filter_upwards [hS_ae_lt] with x hx
      have hdiff_le : |uSeq (ψ j) x - u x| ≤ (S x).toReal := by
        have hle : ‖uSeq (ψ j) x - u x‖ₑ ≤ S x :=
          le_tsum (f := fun k ↦ ‖uSeq (ψ k) x - u x‖ₑ) j
        have h1 := ENNReal.toReal_mono hx.ne hle
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      have habs_le : |uSeq (ψ j) x| ≤ |u x| + (S x).toReal := by
        linarith [abs_sub_abs_le_abs_sub (uSeq (ψ j) x) (u x)]
      rw [Real.norm_eq_abs]
      calc |signedPower p (uSeq (ψ j) x)| ≤ |uSeq (ψ j) x| ^ p + 1 :=
            abs_signedPower_le_rpow_add_one hp _
        _ ≤ (|u x| + (S x).toReal) ^ p + 1 := by gcongr
        _ ≤ bound x :=
            add_le_add (add_rpow_le_two_rpow_mul hp0.le (abs_nonneg (u x))
              (ENNReal.toReal_nonneg (a := S x))) le_rfl
    · filter_upwards [hS_ae_lt] with x hx
      have ht_enorm : Tendsto (fun j ↦ ‖uSeq (ψ j) x - u x‖ₑ) atTop (𝓝 0) :=
        ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
      have ht_norm : Tendsto (fun j ↦ ‖uSeq (ψ j) x - u x‖) atTop (𝓝 0) := by
        have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_enorm
        simp only [ENNReal.toReal_zero] at h1
        refine h1.congr fun j ↦ ?_
        simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
      exact ((continuous_signedPower hp).continuousAt.tendsto).comp
        (tendsto_iff_norm_sub_tendsto_zero.mpr ht_norm)
  have hzero : Tendsto (fun j ↦ ∫ x, signedPower p (uSeq (ψ j) x) ∂dV) atTop (𝓝 0) := by
    simp_rw [hmean]; exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hzero

private lemma exists_minimizer_and_pos [T2Space M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) :
    0 < firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p ∧
      ∃ (u : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
        u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p ∧
        HasWeakMGradientLp (𝓡∂ (n + 1)) p u g ∧
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 1 ∧
        (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) =
          firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p ∧
        pRayleighQuotientOf (𝓡∂ (n + 1)) p u g =
          firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set lam := firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p
  have hp0 : 0 < p := zero_lt_one.trans hp
  let S : Set ℝ := {r : ℝ | ∃ v ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p,
    ∃ gv : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
      HasWeakMGradientLp (𝓡∂ (n + 1)) p v gv ∧
      r = pRayleighQuotientOf (𝓡∂ (n + 1)) p v gv}
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := nonempty_neumannZeroMeanCone (n := n) (M := M) hp
    obtain ⟨g₀, hg₀⟩ := ((mem_neumannZeroMeanCone_iff _ _ _).mp hv₀).1
    exact ⟨pRayleighQuotientOf (𝓡∂ (n + 1)) p v₀ g₀, v₀, hv₀, g₀, hg₀, rfl⟩
  have hlam_eq : lam = sInf S := firstNeumannPLaplaceEigenvalue_def (M := M) (𝓡∂ (n + 1)) p
  have hmin (k : ℕ) : ∃ v ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p,
      ∃ gv : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
        HasWeakMGradientLp (𝓡∂ (n + 1)) p v gv ∧
        pRayleighQuotientOf (𝓡∂ (n + 1)) p v gv < lam + 1 / ((k : ℝ) + 1) := by
    have hlt : sInf S < lam + 1 / ((k : ℝ) + 1) := by
      rw [← hlam_eq]
      exact lt_add_of_pos_right lam (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    obtain ⟨r, ⟨v, hv, gv, hgv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨v, hv, gv, hgv, hr⟩
  choose vSeq hvCone gvSeq hgv hgv_lt using hmin
  let α : ℕ → ℝ := fun k ↦ (∫ x, |vSeq k x| ^ p ∂dV) ^ (-(1 / p))
  have hα_pos (k : ℕ) : 0 < α k :=
    Real.rpow_pos_of_pos ((mem_neumannZeroMeanCone_iff _ _ _).mp (hvCone k)).2.1 _
  have hα_pow (k : ℕ) : (α k) ^ p = (∫ x, |vSeq k x| ^ p ∂dV)⁻¹ := by
    have hpos : 0 < ∫ x, |vSeq k x| ^ p ∂dV :=
      ((mem_neumannZeroMeanCone_iff _ _ _).mp (hvCone k)).2.1
    dsimp only [α]
    rw [← Real.rpow_mul hpos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
  let uSeq : ℕ → M → ℝ := fun k ↦ α k • vSeq k
  let gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x := fun k ↦ α k • gvSeq k
  have hW (k : ℕ) : HasWeakMGradientLp (𝓡∂ (n + 1)) p (uSeq k) (gSeq k) :=
    (hgv k).smul (α k)
  have hu_one (k : ℕ) : ∫ x, |uSeq k x| ^ p ∂dV = 1 := by
    have hpos : 0 < ∫ x, |vSeq k x| ^ p ∂dV :=
      ((mem_neumannZeroMeanCone_iff _ _ _).mp (hvCone k)).2.1
    have hsc : (fun x ↦ |uSeq k x| ^ p) = fun x ↦ (α k) ^ p * |vSeq k x| ^ p := by
      ext x
      simp only [uSeq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hα_pos k)]
      exact Real.mul_rpow (hα_pos k).le (abs_nonneg _)
    rw [hsc, integral_const_mul, hα_pow k, inv_mul_cancel₀ hpos.ne']
  have hu_mean (k : ℕ) : ∫ x, signedPower p (uSeq k x) ∂dV = 0 := by
    have hsc : (fun x ↦ signedPower p (uSeq k x)) =
        fun x ↦ signedPower p (α k) * signedPower p (vSeq k x) := by
      ext x; simp only [uSeq, Pi.smul_apply, smul_eq_mul, signedPower_mul]
    rw [hsc, integral_const_mul,
      ((mem_neumannZeroMeanCone_iff _ _ _).mp (hvCone k)).2.2.2, mul_zero]
  have hg_eq (k : ℕ) :
      ∫ x, ‖gSeq k x‖ ^ p ∂dV =
        pRayleighQuotientOf (𝓡∂ (n + 1)) p (vSeq k) (gvSeq k) := by
    have hsc : (fun x ↦ ‖gSeq k x‖ ^ p) = fun x ↦ (α k) ^ p * ‖gvSeq k x‖ ^ p := by
      ext x
      simp only [gSeq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hα_pos k).le]
      exact Real.mul_rpow (hα_pos k).le (norm_nonneg _)
    rw [hsc, integral_const_mul, hα_pow k, pRayleighQuotientOf_def, inv_mul_eq_div]
  have hg_ge (k : ℕ) : lam ≤ ∫ x, ‖gSeq k x‖ ^ p ∂dV := by
    rw [hg_eq k]
    exact firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf (hvCone k) (hgv k)
  have hg_le (k : ℕ) : ∫ x, ‖gSeq k x‖ ^ p ∂dV ≤ lam + 1 / ((k : ℝ) + 1) := by
    rw [hg_eq k]; exact (hgv_lt k).le
  have hL : Tendsto (fun k ↦ ∫ x, ‖gSeq k x‖ ^ p ∂dV) atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hg_ge hg_le
    simpa only [add_zero] using
      (tendsto_const_nhds (x := lam)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hbdd_u (k : ℕ) : ∫ x, |uSeq k x| ^ p ∂dV ≤ max 1 (lam + 1) :=
    (hu_one k).le.trans (le_max_left _ _)
  have hbdd_g (k : ℕ) : ∫ x, ‖gSeq k x‖ ^ p ∂dV ≤ max 1 (lam + 1) := by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ((hg_le k).trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨u, g, φ, _, hg, hconv, hlsc⟩ :=
    exists_subseq_strongLp_and_energy_lsc_of_hasWeakMGradientLp hp hW hbdd_u hbdd_g hL
  have hu_int_one : ∫ x, |u x| ^ p ∂dV = 1 := by
    have ht1 := tendsto_integral_abs_rpow_of_tendsto_Lp hp
      (fun k ↦ ((hasWeakMGradientLp_iff _ _ _ _).mp (hW (φ k))).1)
      ((hasWeakMGradientLp_iff _ _ _ _).mp hg).1 hconv
    have ht2 : Tendsto (fun k ↦ ∫ x, |uSeq (φ k) x| ^ p ∂dV) atTop (𝓝 1) := by
      simp_rw [hu_one]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hu_int_mean : ∫ x, signedPower p (u x) ∂dV = 0 :=
    integral_signedPower_eq_zero_of_tendsto_Lp hp
      (fun k ↦ ((hasWeakMGradientLp_iff _ _ _ _).mp (hW (φ k))).1)
      ((hasWeakMGradientLp_iff _ _ _ _).mp hg).1
      (fun k ↦ hu_mean (φ k)) hconv
  have hu_cone : u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p :=
    (mem_neumannZeroMeanCone_iff _ _ _).mpr
      ⟨⟨g, hg⟩, by rw [hu_int_one]; exact zero_lt_one,
        hg.integrable_signedPower hp, hu_int_mean⟩
  have hlam_le : lam ≤ ∫ x, ‖g x‖ ^ p ∂dV := by
    have h := firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf hu_cone hg
    rwa [pRayleighQuotientOf_def, hu_int_one, div_one] at h
  have hg_lam : ∫ x, ‖g x‖ ^ p ∂dV = lam := le_antisymm hlsc hlam_le
  have hray : pRayleighQuotientOf (𝓡∂ (n + 1)) p u g = lam := by
    rw [pRayleighQuotientOf_def, hg_lam, hu_int_one, div_one]
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le (firstNeumannPLaplaceEigenvalue_nonneg (M := M) (𝓡∂ (n + 1)) p) with
      hlam0 | hpos
    · exfalso
      have hzero : ∫ x, ‖g x‖ ^ p ∂dV = 0 := hg_lam.trans hlam0.symm
      obtain ⟨a, ha⟩ := exists_ae_eq_const_of_hasWeakMGradientLp_zero_energy hp hg hzero
      have hvol_pos : 0 < dV.real univ := by
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (isOpen_univ.measure_pos dV univ_nonempty).ne'
          (measure_ne_top dV univ)
      have ha_sp : dV.real univ * signedPower p a = 0 := by
        calc dV.real univ * signedPower p a = ∫ _x, signedPower p a ∂dV := by
              rw [integral_const, smul_eq_mul]
          _ = ∫ x, signedPower p (u x) ∂dV :=
              integral_congr_ae (ha.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
          _ = 0 := hu_int_mean
      have ha0 : a = 0 :=
        (signedPower_eq_zero_iff p a).mp ((mul_eq_zero.mp ha_sp).resolve_left hvol_pos.ne')
      have h10 : (1 : ℝ) = 0 := by
        calc (1 : ℝ) = ∫ x, |u x| ^ p ∂dV := hu_int_one.symm
          _ = ∫ _x, |(0 : ℝ)| ^ p ∂dV :=
              integral_congr_ae (ha.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, ha0])
          _ = 0 := by simp [Real.zero_rpow hp0.ne']
      exact one_ne_zero h10
    · exact hpos
  exact ⟨hlam_pos, u, g, hu_cone, hg, hu_int_one, hg_lam, hray⟩

private lemma isWeakNeumannPLaplaceEigenpair_of_minimizer [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hmean : (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0)
    (henergy : (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) =
      firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p *
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) :
    IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p
      (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) u g := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set lam := firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlam_nn : 0 ≤ lam := firstNeumannPLaplaceEigenvalue_nonneg (M := M) (𝓡∂ (n + 1)) p
  have hineq : ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientLp (𝓡∂ (n + 1)) p φ gφ →
      Integrable (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x)) dV ∧
      Integrable (fun x ↦ signedPower p (u x) * φ x) dV ∧
      lam * ∫ x, signedPower p (u x) * φ x ∂dV ≤
        ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x) ∂dV := fun φ gφ hφ ↦ by
    have hint1 : Integrable (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x)) dV := by
      simpa only [zero_smul, add_zero] using integrable_inner_pLaplaceVec_add_smul hp hg hφ 0
    have hint2 : Integrable (fun x ↦ signedPower p (u x) * φ x) dV := by
      refine ((hg.integrable_abs_rpow hp0).add (hφ.integrable_abs_rpow hp0)).mono'
        (((continuous_signedPower hp).comp_aestronglyMeasurable
            ((hasWeakMGradientLp_iff _ _ _ _).mp hg).1.aestronglyMeasurable).mul
          ((hasWeakMGradientLp_iff _ _ _ _).mp hφ).1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_signedPower hp]
      exact rpow_sub_one_mul_le_rpow_add_rpow hp (abs_nonneg _) (abs_nonneg _)
    have hstep (t : ℝ) (ht : 0 < t) :
        lam * ∫ x, signedPower p (u x) * φ x ∂dV ≤
          ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x) ∂dV := by
      have hpert0 : HasWeakMGradientLp (𝓡∂ (n + 1)) p (u + t • φ) (g + t • gφ) :=
        hg.add hp (hφ.smul t)
      obtain ⟨c, hc⟩ := exists_integral_signedPower_sub_eq_zero hp
        ((hasWeakMGradientLp_iff _ _ _ _).mp hpert0).1
      have hpert :
          HasWeakMGradientLp (𝓡∂ (n + 1)) p
            (fun x ↦ u x + t * φ x - c) (g + t • gφ) := by
        have heq : (u + t • φ - fun _ : M ↦ c) = fun x ↦ u x + t * φ x - c := by
          ext x; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simpa only [heq, sub_zero] using hpert0.sub hp (hasWeakMGradientLp_const hp0 c)
      have hpoinc : lam * ∫ x, |u x + t * φ x - c| ^ p ∂dV ≤
          ∫ x, ‖g x + t • gφ x‖ ^ p ∂dV := by
        simpa only [Pi.add_apply, Pi.smul_apply] using
          pPoincare_of_hasWeakMGradientLp_zero_mean hp hpert hc
      have hsub_u : (∫ x, |u x| ^ p ∂dV) / p + t * ∫ x, signedPower p (u x) * φ x ∂dV ≤
          (∫ x, |u x + t * φ x - c| ^ p ∂dV) / p := by
        have hsub_int : Integrable
            (fun x ↦ t * (signedPower p (u x) * φ x) - c * signedPower p (u x)) dV :=
          (hint2.const_mul t).sub ((hg.integrable_signedPower hp).const_mul c)
        have hint_lhs : Integrable (fun x ↦ |u x| ^ p / p +
            (t * (signedPower p (u x) * φ x) - c * signedPower p (u x))) dV :=
          ((hg.integrable_abs_rpow hp0).div_const p).add hsub_int
        have hmono :=
          integral_mono hint_lhs ((hpert.integrable_abs_rpow hp0).div_const p) fun x ↦ by
            have h := rpow_div_add_signedPower_mul_le hp (u x) (u x + t * φ x - c)
            have halg : signedPower p (u x) * (u x + t * φ x - c - u x) =
                t * (signedPower p (u x) * φ x) - c * signedPower p (u x) := by ring
            rwa [halg] at h
        rw [integral_add ((hg.integrable_abs_rpow hp0).div_const p) hsub_int,
          integral_sub (hint2.const_mul t) ((hg.integrable_signedPower hp).const_mul c),
          integral_div, integral_div, integral_const_mul, integral_const_mul, hmean, mul_zero,
          sub_zero] at hmono
        exact hmono
      have hsub_g : (∫ x, ‖g x + t • gφ x‖ ^ p ∂dV) / p ≤
          (∫ x, ‖g x‖ ^ p ∂dV) / p +
            t * ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x) ∂dV := by
        have hg_add_int : Integrable (fun x ↦ ‖g x + t • gφ x‖ ^ p) dV := by
          simpa only [Pi.add_apply, Pi.smul_apply] using hpert.integrable_norm_rpow hp0
        have hint_p := integrable_inner_pLaplaceVec_add_smul hp hg hφ t
        have hint_lhs : Integrable (fun x ↦ ‖g x + t • gφ x‖ ^ p / p -
            t * inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x)) dV :=
          (hg_add_int.div_const p).sub (hint_p.const_mul t)
        have hmono :=
          integral_mono hint_lhs ((hg.integrable_norm_rpow hp0).div_const p) fun x ↦ by
            have h := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hp (g x + t • gφ x) (g x)
            have hdiff : g x - (g x + t • gφ x) = -(t • gφ x) := by abel
            rw [hdiff, inner_neg_right, real_inner_smul_right, ← sub_eq_add_neg] at h
            exact h
        rw [integral_sub (hg_add_int.div_const p) (hint_p.const_mul t), integral_div, integral_div,
          integral_const_mul] at hmono
        linarith
      have hcomb : lam * ((∫ x, |u x| ^ p ∂dV) / p) +
          t * (lam * ∫ x, signedPower p (u x) * φ x ∂dV) ≤
          (∫ x, ‖g x‖ ^ p ∂dV) / p +
            t * ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x) ∂dV := by
        have h1 := mul_le_mul_of_nonneg_left hsub_u hlam_nn
        have h2 : lam * ((∫ x, |u x + t * φ x - c| ^ p ∂dV) / p) ≤
            (∫ x, ‖g x + t • gφ x‖ ^ p ∂dV) / p := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hpoinc hp0.le
        linarith
      have hcancel : lam * ((∫ x, |u x| ^ p ∂dV) / p) = (∫ x, ‖g x‖ ^ p ∂dV) / p := by
        rw [henergy, mul_div_assoc]
      rw [hcancel] at hcomb
      exact le_of_mul_le_mul_left (by linarith) ht
    let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have htSeq_pos (k : ℕ) : 0 < tSeq k := by positivity
    have htSeq_le1 (k : ℕ) : tSeq k ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    let bound : M → ℝ :=
      fun x ↦ (2 : ℝ) ^ p * (‖g x‖ ^ p + ‖gφ x‖ ^ p) + ‖gφ x‖ ^ p
    have hdom : Integrable bound dV :=
      (((hg.integrable_norm_rpow hp0).add (hφ.integrable_norm_rpow hp0)).const_mul _).add
        (hφ.integrable_norm_rpow hp0)
    have htend : Tendsto
        (fun k ↦ ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + tSeq k • gφ x))
          (gφ x) ∂dV)
        atTop (𝓝 (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x) ∂dV)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
        (fun k ↦ (integrable_inner_pLaplaceVec_add_smul hp hg hφ (tSeq k)).aestronglyMeasurable)
        hdom ?_ ?_
      · intro k
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs]
        have hn : ‖g x + tSeq k • gφ x‖ ≤ ‖g x‖ + ‖gφ x‖ := by
          calc ‖g x + tSeq k • gφ x‖
              ≤ ‖g x‖ + ‖tSeq k • gφ x‖ := norm_add_le _ _
            _ = ‖g x‖ + tSeq k * ‖gφ x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (htSeq_pos k).le]
            _ ≤ ‖g x‖ + 1 * ‖gφ x‖ := by
                gcongr; exact htSeq_le1 k
            _ = ‖g x‖ + ‖gφ x‖ := by rw [one_mul]
        calc |inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + tSeq k • gφ x)) (gφ x)|
            ≤ ‖g x + tSeq k • gφ x‖ ^ (p - 1) * ‖gφ x‖ :=
              TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _
          _ ≤ (‖g x‖ + ‖gφ x‖) ^ (p - 1) * ‖gφ x‖ := by
              gcongr
          _ ≤ (‖g x‖ + ‖gφ x‖) ^ p + ‖gφ x‖ ^ p :=
              rpow_sub_one_mul_le_rpow_add_rpow hp (add_nonneg (norm_nonneg _) (norm_nonneg _))
                (norm_nonneg _)
          _ ≤ bound x := by
              linarith [add_rpow_le_two_rpow_mul hp0.le (norm_nonneg (g x)) (norm_nonneg (gφ x))]
      · refine Eventually.of_forall fun x ↦ ?_
        have hts : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hvec : Tendsto (fun k ↦ g x + tSeq k • gφ x) atTop (𝓝 (g x)) := by
          simpa only [zero_smul, add_zero] using
            (tendsto_const_nhds (x := g x)).add (hts.smul (tendsto_const_nhds (x := gφ x)))
        exact (((TauCeti.PDE.continuous_pLaplaceVec hp).continuousAt.tendsto).comp hvec).inner
          tendsto_const_nhds
    exact ⟨hint1, hint2, ge_of_tendsto' htend fun k ↦ hstep (tSeq k) (htSeq_pos k)⟩
  rw [isWeakNeumannPLaplaceEigenpair_iff]
  refine ⟨hg, fun φ gφ hφ ↦ ?_⟩
  obtain ⟨hint1, hint2, hle⟩ := hineq φ gφ hφ
  obtain ⟨-, -, hge⟩ := hineq (-φ) (-gφ) hφ.neg
  have hge' : ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x) ∂dV ≤
      lam * ∫ x, signedPower p (u x) * φ x ∂dV := by
    have h1 : (fun x ↦ signedPower p (u x) * (-φ) x) =
        fun x ↦ -(signedPower p (u x) * φ x) := by ext x; simp [mul_neg]
    have h2 : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) ((-gφ) x)) =
        fun x ↦ -inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x) := by
      ext x; simp [inner_neg_right]
    rw [h1, h2, integral_neg, integral_neg, mul_neg] at hge
    linarith
  exact ⟨hint1, hint2, le_antisymm hge' hle⟩

/-- **Lindqvist--Lê Variational First Neumann `p`-Laplace Eigenpair Theorem**:
on a compact connected smooth Riemannian `(n + 1)`-manifold `M` with (possibly empty) smooth
boundary and `1 < p`: (1) `0 < λ_{1,p}(M)`, (2) existence of a variational minimizer
`u ∈ neumannZeroMeanCone` solving the weak eigenproblem and attaining `λ_{1,p}(M)`, and
(3) the sharp Neumann `p`-Poincaré inequality for all `W^{1,p}` pairs with `∫ Φ_p(u) = 0`.
Refs: P. Lindqvist, *Proc. AMS* 109 (1990), 157--164; T. Lê, *Proc. RSE A* 136 (2006),
1143--1168. -/
theorem lindqvist_firstNeumannPLaplaceEigenpair [T2Space M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) :
    0 < firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p ∧
      (∃ u : M → ℝ,
        u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p ∧
        IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p
          (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) u ∧
        ∃ g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
          HasWeakMGradientLp (𝓡∂ (n + 1)) p u g ∧
          pRayleighQuotientOf (𝓡∂ (n + 1)) p u g =
            firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) ∧
      (∀ (u : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
        HasWeakMGradientLp (𝓡∂ (n + 1)) p u g →
        (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0 →
        firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p *
            (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ≤
          ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
  obtain ⟨hpos, u, g, hcone, hg, hu_one, hg_lam, hray⟩ :=
    exists_minimizer_and_pos (n := n) (M := M) hp
  have henergy : (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) =
      firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p *
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
    rw [hu_one, mul_one, hg_lam]
  have heig : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p
      (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) u :=
    (isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr
      ⟨g, isWeakNeumannPLaplaceEigenpair_of_minimizer hp hg
        ((mem_neumannZeroMeanCone_iff _ _ _).mp hcone).2.2.2 henergy⟩
  exact ⟨hpos, ⟨u, hcone, heig, g, hg, hray⟩, fun v gv hgv hmean ↦
    pPoincare_of_hasWeakMGradientLp_zero_mean hp hgv hmean⟩

/-- **Tolksdorf--Lieberman Regularity for Weak Neumann `p`-Laplace Eigenfunctions** (`megatheorem`):
on a compact connected smooth Riemannian `(n + 1)`-manifold `M` with smooth boundary, every weak
Neumann `p`-Laplace eigenfunction (`1 < p`) has an a.e.-equal `C^{1,α}` representative `v =ᵐ u`
satisfying the homogeneous Neumann boundary condition, `C^2` regularity and the classical PDE
away from critical points, and `C^3` regularity at interior non-critical points where `v ≠ 0` or
`2 ≤ p`. Refs: P. Tolksdorf, *JDE* 51 (1984), 126--150; G. M. Lieberman, *NA* 12 (1988),
1203--1219. -/
theorem tolksdorfLieberman_neumannPLaplaceRegularity [T2Space M] [ConnectedSpace M]
    {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) :
    ∃ v : M → ℝ,
      v =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ x y : M,
          |v x - v y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α ∧
          |‖mgradient (𝓡∂ (n + 1)) v x‖ - ‖mgradient (𝓡∂ (n + 1)) v y‖| ≤
            C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (unitOutwardNormal hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x ∧
        pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x)) ∧
      (∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        (v x ≠ 0 ∨ 2 ≤ p) → ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 v x) :=
  tolksdorfLieberman_neumannPLaplaceRegularity_aux hp hu

/-! ### 2. Consequences of Lindqvist and Tolksdorf--Lieberman -/

private lemma eq_of_ae_eq_continuous {u v : M → ℝ}
    (hae : v =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u)
    (hv : Continuous v) (hu : Continuous u) : v = u :=
  (Continuous.ae_eq_iff_eq (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) hv hu).mp hae

variable [T2Space M] [ConnectedSpace M]

/-- Strict positivity of `firstNeumannPLaplaceEigenvalue` for `1 < p`. -/
theorem firstNeumannPLaplaceEigenvalue_pos {p : ℝ} (hp : 1 < p) :
    0 < firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p :=
  (lindqvist_firstNeumannPLaplaceEigenpair (n := n) (M := M) hp).1

/-- Existence of a variational first positive Neumann `p`-Laplace eigenfunction (`1 < p`). -/
theorem exists_firstNeumannPLaplaceEigenfunction {p : ℝ} (hp : 1 < p) :
    ∃ u : M → ℝ,
      u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p ∧
      IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p
        (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) u ∧
      ∃ g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
        HasWeakMGradientLp (𝓡∂ (n + 1)) p u g ∧
        pRayleighQuotientOf (𝓡∂ (n + 1)) p u g =
          firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p :=
  (lindqvist_firstNeumannPLaplaceEigenpair (n := n) (M := M) hp).2.1

/-- Sharp Neumann `p`-Poincaré inequality (`1 < p`) for `W^{1,p}` pairs with `∫ Φ_p(u) = 0`. -/
theorem pPoincare_of_integral_signedPower_eq_zero {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hmean : (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) = 0) :
    firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p *
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ≤
      ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (lindqvist_firstNeumannPLaplaceEigenpair (n := n) (M := M) hp).2.2 u g hg hmean

/-- Every continuous weak Neumann `p`-Laplace eigenfunction (`1 < p`) is `C^1`. -/
theorem contMDiff_one_of_isWeakNeumannPLaplaceEigenfunction {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) (hcont : Continuous u) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := by
  obtain ⟨v, hae, hc1, -⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  exact eq_of_ae_eq_continuous hae hc1.continuous hcont ▸ hc1

/-- Every continuous weak Neumann `p`-Laplace eigenfunction (`1 < p`) is globally `C^{1,α}`. -/
theorem holder_grad_of_isWeakNeumannPLaplaceEigenfunction {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) (hcont : Continuous u) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : M,
        |u x - u y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α ∧
        |‖mgradient (𝓡∂ (n + 1)) u x‖ - ‖mgradient (𝓡∂ (n + 1)) u y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  obtain ⟨v, hae, hc1, _, hhold, -⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  exact eq_of_ae_eq_continuous hae hc1.continuous hcont ▸ hhold

/-- Every continuous weak Neumann `p`-Laplace eigenfunction satisfies the Neumann boundary
condition. -/
theorem neumann_boundary_of_isWeakNeumannPLaplaceEigenfunction {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) (hcont : Continuous u)
    (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) = 0 := by
  obtain ⟨v, hae, hc1, _, _, hbc, -⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  exact eq_of_ae_eq_continuous hae hc1.continuous hcont ▸ hbc x hx

/-- Away from critical points, every continuous weak eigenfunction is `C^2` and solves the PDE. -/
theorem contMDiffAt_two_and_pLaplaceBeltrami_eq_of_mgradient_ne_zero {p lam : ℝ} (hp : 1 < p)
    {u : M → ℝ} (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u)
    (hcont : Continuous u) {x : M} (hgrad : mgradient (𝓡∂ (n + 1)) u x ≠ 0) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u x ∧
      pLaplaceBeltrami (𝓡∂ (n + 1)) p u x = -lam * signedPower p (u x) := by
  obtain ⟨v, hae, hc1, _, _, _, hc2, -⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  rcases eq_of_ae_eq_continuous hae hc1.continuous hcont with rfl; exact hc2 x hgrad

/-- At interior non-critical points where `u x ≠ 0` or `2 ≤ p`, weak eigenfunctions are `C^3`. -/
theorem contMDiffAt_three_of_mgradient_ne_zero {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) (hcont : Continuous u)
    {x : M} (hint : x ∉ (𝓡∂ (n + 1)).boundary M) (hgrad : mgradient (𝓡∂ (n + 1)) u x ≠ 0)
    (hreg : u x ≠ 0 ∨ 2 ≤ p) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 u x := by
  obtain ⟨v, hae, hc1, _, _, _, _, hc3⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  rcases eq_of_ae_eq_continuous hae hc1.continuous hcont with rfl; exact hc3 x hint hgrad hreg

/-- Nonlinear `C^1` composition test identity for continuous weak Neumann `p`-Laplace
eigenfunctions (`1 < p`). -/
theorem integral_comp_eq_of_isWeakNeumannPLaplaceEigenfunction {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) (hcont : Continuous u)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) :
    (∫ x, deriv Ψ (u x) * ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) =
      lam * ∫ x, signedPower p (u x) * Ψ (u x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  obtain ⟨v, hae, hc1, heig, -⟩ := tolksdorfLieberman_neumannPLaplaceRegularity hp hu
  rcases eq_of_ae_eq_continuous hae hc1.continuous hcont with rfl
  exact integral_comp_eq_of_contMDiff_eigenfunction hp hc1 heig hΨ

/-- **Normalized first Neumann `p`-Laplace eigenfunction**: existence of a `C^1` first eigenfunction
with Neumann BC, attaining `λ_{1,p}(M) > 0`, normalized so `min u = -1 < 0 < max u ≤ 1`. -/
@[megatheorem_corollary]
theorem exists_rescaled_firstNeumannPLaplaceEigenfunction {p : ℝ} (hp : 1 < p) :
    ∃ (u : M → ℝ) (x_min x_max : M),
      0 < firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p ∧
      u ∈ neumannZeroMeanCone (M := M) (𝓡∂ (n + 1)) p ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p
        (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p) u (mgradient (𝓡∂ (n + 1)) u) ∧
      pRayleighQuotient (𝓡∂ (n + 1)) p u =
        firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) = 0) ∧
      IsMinOn u univ x_min ∧ u x_min = -1 ∧
      IsMaxOn u univ x_max ∧ 0 < u x_max ∧ u x_max ≤ 1 ∧
      ∀ x : M, |u x| ≤ 1 := by
  set lam := firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ (n + 1)) p
  have hlam : 0 < lam := firstNeumannPLaplaceEigenvalue_pos (n := n) (M := M) hp
  obtain ⟨u₀, hu₀_cone, hu₀_eig, -⟩ :=
    exists_firstNeumannPLaplaceEigenfunction (n := n) (M := M) hp
  obtain ⟨v, hae, hc1, heig_v, _, hbc_v, -⟩ :=
    tolksdorfLieberman_neumannPLaplaceRegularity hp hu₀_eig
  have hv_pos : 0 < ∫ x, |v x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    rw [integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])]
    exact ((mem_neumannZeroMeanCone_iff _ _ _).mp hu₀_cone).2.1
  have hv_ne : ∃ x : M, v x ≠ 0 := by
    by_contra! hzero
    linarith [show ∫ x, |v x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 by
      simp [hzero, Real.zero_rpow (zero_lt_one.trans hp).ne']]
  obtain ⟨c, x_min, x_max, hc_ne, _, hmin, hmin_val, hmax, hmax_pos, hmax_le, habs⟩ :=
    ((isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr ⟨_, heig_v⟩).exists_rescaled
      hp hlam.ne' hc1.continuous hv_ne
  have hu_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (c • v) := (contMDiff_const (c := c)).mul hc1
  have hu_eigpair :
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam (c • v) (mgradient (𝓡∂ (n + 1)) (c • v)) :=
    by simpa only [mgradient_smul] using heig_v.smul hp c
  have hu_pos : 0 < ∫ x, |(c • v) x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    rw [show (fun x ↦ |(c • v) x| ^ p) = fun x ↦ |c| ^ p * |v x| ^ p from funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _), integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) p) hv_pos
  exact ⟨c • v, x_min, x_max, hlam,
    ((isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr ⟨_, hu_eigpair⟩).mem_neumannZeroMeanCone
      hp hlam.ne' hu_pos, hu_eigpair,
    pRayleighQuotient_eq_of_contMDiff hp hu_c1 hu_eigpair ⟨x_min, by rw [hmin_val]; norm_num⟩,
    hu_c1, fun x hx ↦ by rw [mgradient_smul, Pi.smul_apply, real_inner_smul_left, hbc_v x hx,
      mul_zero], hmin, hmin_val, hmax, hmax_pos, hmax_le, habs⟩

end Megatheorems

end TauCeti.Manifold

end
