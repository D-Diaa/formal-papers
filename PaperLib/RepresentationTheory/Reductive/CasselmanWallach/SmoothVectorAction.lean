/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.CasselmanWallach
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.LieChart
public import TauCeti.Geometry.Lie.Exponential.Basic

import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.OneDim
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Smooth-Vector Integrated Actions, Lie Derivatives, and One-Parameter Factorizations

This foundation module develops the Banach-space smooth-vector calculus used by the
Dixmier–Malliavin factorization theorem and Casselman–Wallach globalization on real Lie groups,
proved unconditionally under standard Lean axioms:

1. **Haar-integrated action and Gårding smoothness**: `smoothIntegratedApply`, linearity,
   left-translation equivariance, convolution multiplicativity (`smoothIntegratedApply_haarConv`),
   Gårding smoothness (`isLieSmoothVector_smoothIntegratedApply`), and the submodules
   `gardingSubmodule` and `smoothCcActionSubmodule`.
2. **Derived Lie action and one-parameter vector convolution**: `smoothLieDeriv`, stability of
   Lie smooth vectors (`isLieSmoothVector_smoothLieDeriv`), iterated one-parameter derivatives
   (`iteratedDeriv_orbit_lieExp`), and the Carleman–Mandelbrojt vector-valued factorization along
   finite families of left-invariant derivations (`exists_vecConvExpFin_factorization` and
   `dual_apply_vecConvExpFin`).
3. **Euclidean chart transport**: `chartedSpaceOfCLE` and `hasSmoothRealLieStructure_of_CLE`
   transporting any finite-dimensional real Lie group to a `HasSmoothRealLieStructure d G`.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, MR517765, Zbl 0394.43004.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566.
-/

public section

open Filter Manifold MeasureTheory Set TopologicalGroup Topology
open scoped BigOperators CompactlySupported ContDiff NNReal Pointwise

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

universe u v

/-! ### 1. Integrated Action of $C_c(G, \mathbb{C})$ and Gårding Smoothness -/

section IntegratedAction

variable {d : ℕ} {G : Type u} {V : Type v}
  [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Haar-integrated action $\pi_\mu(f) v = \int_G f(g)\,\pi(g)v\,d\mu(g)$ of a compactly
supported continuous test function $f \in C_c(G, \mathbb{C})$ on a representation
$\pi : \mathrm{ContRepresentation}\ \mathbb{C}\ G\ V$. -/
@[expose] noncomputable def smoothIntegratedApply (π : ContRepresentation ℂ G V) (μ : Measure G)
    (f : C_c(G, ℂ)) (v : V) : V :=
  ∫ g : G, f g • π g v ∂μ

/-- Definitional formula for `smoothIntegratedApply`. -/
theorem smoothIntegratedApply_def (π : ContRepresentation ℂ G V) (μ : Measure G)
    (f : C_c(G, ℂ)) (v : V) :
    smoothIntegratedApply π μ f v = ∫ g : G, f g • π g v ∂μ :=
  rfl

/-- Integrability of the vector-valued integrand `g ↦ f g • π g v` for a jointly continuous
representation and a compactly supported continuous function `f`. -/
theorem integrable_smoothIntegratedApply [OpensMeasurableSpace G]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) (v : V) :
    Integrable (fun g : G ↦ f g • π g v) μ :=
  (f.continuous.smul (hπ.continuous_apply v)).integrable_of_hasCompactSupport
    f.hasCompactSupport.smul_right

/-- Zero test function acts by zero. -/
@[simp]
theorem smoothIntegratedApply_zero_fun (π : ContRepresentation ℂ G V) (μ : Measure G) (v : V) :
    smoothIntegratedApply π μ 0 v = 0 := by
  simp [smoothIntegratedApply]

/-- Integrated action on the zero vector vanishes. -/
@[simp]
theorem smoothIntegratedApply_zero_vec (π : ContRepresentation ℂ G V) (μ : Measure G)
    (f : C_c(G, ℂ)) :
    smoothIntegratedApply π μ f 0 = 0 := by
  simp [smoothIntegratedApply]

/-- Additivity of `smoothIntegratedApply` in the test function. -/
theorem smoothIntegratedApply_add_fun [OpensMeasurableSpace G] {π : ContRepresentation ℂ G V}
    (hπ : π.IsJointlyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f₁ f₂ : C_c(G, ℂ)) (v : V) :
    smoothIntegratedApply π μ (f₁ + f₂) v =
      smoothIntegratedApply π μ f₁ v + smoothIntegratedApply π μ f₂ v := by
  simp only [smoothIntegratedApply, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_smul]
  exact integral_add (integrable_smoothIntegratedApply hπ μ f₁ v)
    (integrable_smoothIntegratedApply hπ μ f₂ v)

/-- Scalar homogeneity of `smoothIntegratedApply` in the test function. -/
theorem smoothIntegratedApply_smul_fun (π : ContRepresentation ℂ G V) (μ : Measure G)
    (c : ℂ) (f : C_c(G, ℂ)) (v : V) :
    smoothIntegratedApply π μ (c • f) v = c • smoothIntegratedApply π μ f v := by
  simp only [smoothIntegratedApply, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_smul]
  exact integral_smul c (fun g ↦ f g • π g v)

/-- Additivity of `smoothIntegratedApply` in the vector argument. -/
theorem smoothIntegratedApply_add_vec [OpensMeasurableSpace G] {π : ContRepresentation ℂ G V}
    (hπ : π.IsJointlyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(G, ℂ)) (v₁ v₂ : V) :
    smoothIntegratedApply π μ f (v₁ + v₂) =
      smoothIntegratedApply π μ f v₁ + smoothIntegratedApply π μ f v₂ := by
  simp only [smoothIntegratedApply, map_add, smul_add]
  exact integral_add (integrable_smoothIntegratedApply hπ μ f v₁)
    (integrable_smoothIntegratedApply hπ μ f v₂)

/-- Scalar homogeneity of `smoothIntegratedApply` in the vector argument. -/
theorem smoothIntegratedApply_smul_vec (π : ContRepresentation ℂ G V) (μ : Measure G)
    (f : C_c(G, ℂ)) (c : ℂ) (v : V) :
    smoothIntegratedApply π μ f (c • v) = c • smoothIntegratedApply π μ f v := by
  simp only [smoothIntegratedApply, map_smul, smul_comm (f _) c]
  exact integral_smul c (fun g ↦ f g • π g v)

/-- Finite-sum linearity of `smoothIntegratedApply` in the test function. -/
theorem smoothIntegratedApply_finset_sum_fun {ι : Type*} [OpensMeasurableSpace G]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (s : Finset ι) (f : ι → C_c(G, ℂ)) (v : V) :
    smoothIntegratedApply π μ (∑ i ∈ s, f i) v =
      ∑ i ∈ s, smoothIntegratedApply π μ (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, smoothIntegratedApply_add_fun hπ μ, ih, Finset.sum_insert ha]

/-- Left-translation equivariance of `smoothIntegratedApply` for any left-invariant measure. -/
theorem smoothIntegratedApply_apply_left [OpensMeasurableSpace G]
    [MeasurableMul G] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsJointlyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (f : C_c(G, ℂ)) (g : G) (v : V) :
    π g (smoothIntegratedApply π μ f v) = ∫ y : G, f (g⁻¹ * y) • π y v ∂μ := by
  rw [smoothIntegratedApply,
    ← (π g).integral_comp_comm (integrable_smoothIntegratedApply hπ μ f v)]
  have hrew : (fun y : G ↦ π g (f y • π y v)) = fun y : G ↦ f y • π (g * y) v := by
    ext y
    rw [map_smul, map_mul]
    rfl
  rw [hrew, ← integral_mul_left_eq_self (fun y : G ↦ f (g⁻¹ * y) • π y v) g]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [inv_mul_cancel_left]

/-- Convolution multiplicativity $\pi_\mu(f_1 \star_\mu f_2) v = \pi_\mu(f_1)(\pi_\mu(f_2) v)$
for any jointly continuous Banach representation and left-invariant measure. -/
theorem smoothIntegratedApply_haarConv [IsTopologicalGroup G] [OpensMeasurableSpace G]
    [MeasurableMul G] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsJointlyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (f₁ f₂ : C_c(G, ℂ)) (v : V) :
    smoothIntegratedApply π μ (MeasureTheory.haarConv μ f₁ f₂) v =
      smoothIntegratedApply π μ f₁ (smoothIntegratedApply π μ f₂ v) := by
  let F : G → G → V := fun y t ↦ (f₁ t * f₂ (t⁻¹ * y)) • π y v
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous fun p : G × G ↦ (f₁ p.2 * f₂ (p.2⁻¹ * p.1)) • π p.1 v
    exact ((f₁.continuous.comp continuous_snd).mul
      (f₂.continuous.comp ((continuous_inv.comp continuous_snd).mul continuous_fst))).smul
        ((hπ.continuous_apply v).comp continuous_fst)
  have hF_supp : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((f₁.hasCompactSupport.mul f₂.hasCompactSupport).prod f₁.hasCompactSupport) fun p hp ↦ ?_
    have hf1 : p.2 ∈ tsupport f₁ :=
      subset_tsupport f₁ fun h0 ↦ hp (by simp [Function.uncurry, F, h0])
    have hf2 : p.2⁻¹ * p.1 ∈ tsupport f₂ :=
      subset_tsupport f₂ fun h0 ↦ hp (by simp [Function.uncurry, F, h0])
    exact ⟨⟨p.2, hf1, p.2⁻¹ * p.1, hf2, mul_inv_cancel_left p.2 p.1⟩, hf1⟩
  calc smoothIntegratedApply π μ (MeasureTheory.haarConv μ f₁ f₂) v
      = ∫ y : G, ∫ t : G, F y t ∂μ ∂μ := by
          rw [smoothIntegratedApply]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          change (MeasureTheory.haarConv μ f₁ f₂ y) • π y v = ∫ t : G, F y t ∂μ
          rw [MeasureTheory.haarConv_apply]
          have hint_t : Integrable (fun t : G ↦ f₁ t * f₂ (t⁻¹ * y)) μ :=
            (f₁.continuous.mul
              (f₂.continuous.comp (continuous_inv.mul continuous_const))
              |>.integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right)
          have hsm := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
            (π y v)).integral_comp_comm hint_t
          simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
            hsm.symm
    _ = ∫ t : G, ∫ y : G, F y t ∂μ ∂μ :=
          MeasureTheory.integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
    _ = smoothIntegratedApply π μ f₁ (smoothIntegratedApply π μ f₂ v) := by
          rw [smoothIntegratedApply]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          change (∫ y : G, (f₁ t * f₂ (t⁻¹ * y)) • π y v ∂μ) =
            f₁ t • π t (smoothIntegratedApply π μ f₂ v)
          rw [smoothIntegratedApply_apply_left hπ μ f₂ t v, ← integral_smul (f₁ t)]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [mul_smul]

/-- **Gårding Smoothness Theorem**: on any $d$-dimensional Hausdorff smooth real Lie group $G$
with Borel left Haar measure $\mu$ and any jointly continuous complex Banach representation $\pi$,
for every $f \in C_c^\infty(G, \mathbb{C})$ and every $v \in V$, the integrated vector
$\pi_\mu(f) v$ is a Lie smooth vector (`IsLieSmoothVector (𝓡 d) π`). -/
theorem isLieSmoothVector_smoothIntegratedApply [T2Space G] [BorelSpace G] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    (μ : Measure G) [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) (v : V) :
    let _ := cs
    PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π
      (smoothIntegratedApply π μ hf.toCc v) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
  intro g₀
  let E := EuclideanSpace ℝ (Fin d)
  let e := chartAt E g₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (mem_chart_target E g₀))
  let U : Set E := Metric.ball (e g₀) (r / 2)
  let B : Set E := Metric.closedBall (e g₀) (r / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hB_sub : B ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hKg_comp : IsCompact (e.symm '' B) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hB_sub)
  let K : Set G := (e.symm '' B) * tsupport f
  have hK_comp : IsCompact K := hKg_comp.mul hf.2
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let ν : Measure K := μ.comap (Subtype.val : K → G)
  have _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦
        hK_comp.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
          hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact hK_comp.measure_lt_top
  let hK_map : K → E → V := fun y u ↦ f ((e.symm u)⁻¹ * y.1) • π y.1 v
  have hscalar_contDiffOn : ∀ y : K, ContDiffOn ℝ ∞ (fun u : E ↦ f ((e.symm u)⁻¹ * y.1)) U := by
    intro y
    have he_symm : ContMDiffOn 𝓘(ℝ, E) (𝓡 d) ∞ e.symm U :=
      (contMDiffOn_chart_symm (I := 𝓡 d) (x := g₀)).mono
        (Metric.ball_subset_closedBall.trans hB_sub)
    exact contMDiffOn_iff_contDiffOn.mp
      (hf.1.comp_contMDiffOn (he_symm.inv.mul contMDiffOn_const))
  have hf_jets : ∀ k : ℕ, ContinuousOn
      (fun p : K × E ↦ iteratedFDeriv ℝ k (fun u : E ↦ f ((e.symm u)⁻¹ * p.1.1)) p.2)
      (Set.univ ×ˢ U) := by
    intro k p₀ hp₀
    let eY := chartAt E p₀.1.1
    let WY : Set K := (Subtype.val : K → G) ⁻¹' eY.source
    have hWY_open : IsOpen WY := eY.open_source.preimage continuous_subtype_val
    have hp₀_WY : p₀.1 ∈ WY := mem_chart_source E p₀.1.1
    let F_loc : E × E → ℂ := fun q ↦ f ((e.symm q.1)⁻¹ * eY.symm q.2)
    have hF_loc : ContDiffOn ℝ ∞ F_loc (U ×ˢ eY.target) := by
      have h1 : ContMDiffOn 𝓘(ℝ, E × E) (𝓡 d) ∞ (fun q : E × E ↦ e.symm q.1)
          (U ×ˢ eY.target) :=
        ((contMDiffOn_chart_symm (I := 𝓡 d) (x := g₀)).mono
          (Metric.ball_subset_closedBall.trans hB_sub)).comp
          contDiff_fst.contMDiff.contMDiffOn fun _ hq ↦ hq.1
      have h2 : ContMDiffOn 𝓘(ℝ, E × E) (𝓡 d) ∞ (fun q : E × E ↦ eY.symm q.2)
          (U ×ˢ eY.target) :=
        (contMDiffOn_chart_symm (I := 𝓡 d) (x := p₀.1.1)).comp
          contDiff_snd.contMDiff.contMDiffOn fun _ hq ↦ hq.2
      exact contMDiffOn_iff_contDiffOn.mp (hf.1.comp_contMDiffOn (h1.inv.mul h2))
    have hpart := hF_loc.continuousOn_iteratedFDeriv_partial (hU_open.prod eY.open_target)
      (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let ψ : K × E → E × E := fun p ↦ (p.2, eY p.1.1)
    have hψ_cont : ContinuousOn ψ (WY ×ˢ U) :=
      continuousOn_snd.prodMk
        ((eY.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy ↦ hy).comp
          continuousOn_fst fun _ hp ↦ hp.1)
    have hcont_WY : ContinuousOn
        (fun p : K × E ↦ iteratedFDeriv ℝ k (fun u : E ↦ F_loc (u, eY p.1.1)) p.2)
        (WY ×ˢ U) :=
      hpart.comp hψ_cont fun _ hp ↦ ⟨hp.2, eY.map_source hp.1⟩
    have hev : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun u : E ↦ f ((e.symm u)⁻¹ * p.1.1)) p.2) =ᶠ[
        𝓝 p₀] fun p : K × E ↦ iteratedFDeriv ℝ k (fun u : E ↦ F_loc (u, eY p.1.1)) p.2 := by
      filter_upwards [(hWY_open.prod hU_open).mem_nhds ⟨hp₀_WY, hp₀.2⟩] with p hp
      have hy_eq : eY.symm (eY p.1.1) = p.1.1 := eY.left_inv hp.1
      simp [F_loc, hy_eq]
    have hnhds : WY ×ˢ U ∈ 𝓝 p₀ := (hWY_open.prod hU_open).mem_nhds ⟨hp₀_WY, hp₀.2⟩
    exact ((hcont_WY.continuousAt hnhds).congr_of_eventuallyEq hev).continuousWithinAt
  have hvec_jets : ∀ k : ℕ, ContinuousOn
      (fun p : K × E ↦ iteratedFDeriv ℝ k (hK_map p.1) p.2) (Set.univ ×ˢ U) := by
    intro k
    let smulC : V →L[ℝ] (ℂ →L[ℝ] V) :=
      LinearMap.mkContinuous
        { toFun := fun w ↦
            LinearMap.mkContinuous
              { toFun := fun c : ℂ ↦ c • w
                map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ w
                map_smul' := fun r c ↦ by
                  change (r • c) • w = r • (c • w)
                  rw [smul_assoc] }
              ‖w‖ fun c ↦ by simp [norm_smul, mul_comm]
          map_add' := fun w₁ w₂ ↦ by ext c; simp [smul_add]
          map_smul' := fun r w ↦ by
            ext c
            change c • (r • w) = r • (c • w)
            rw [smul_comm] }
        1 fun w ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun c ↦ ?_
          change ‖c • w‖ ≤ ‖w‖ * ‖c‖
          rw [norm_smul, mul_comm]
    let C : (ℂ →L[ℝ] V) →L[ℝ] (E [×k]→L[ℝ] ℂ) →L[ℝ] (E [×k]→L[ℝ] V) :=
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℂ V
    have hsmul_cont : Continuous (fun q : (E [×k]→L[ℝ] ℂ) × V ↦ C (smulC q.2) q.1) :=
      (C.continuous.comp (smulC.continuous.comp continuous_snd)).clm_apply continuous_fst
    have heq_jets : ∀ p ∈ (Set.univ : Set K) ×ˢ U,
        iteratedFDeriv ℝ k (hK_map p.1) p.2 =
          C (smulC (π p.1.1 v))
            (iteratedFDeriv ℝ k (fun u : E ↦ f ((e.symm u)⁻¹ * p.1.1)) p.2) := by
      intro p hp
      have hcomp : hK_map p.1 = smulC (π p.1.1 v) ∘ fun u : E ↦ f ((e.symm u)⁻¹ * p.1.1) := rfl
      rw [hcomp]
      exact (smulC (π p.1.1 v)).iteratedFDeriv_comp_left
        ((hscalar_contDiffOn p.1 p.2 hp.2).contDiffAt (hU_open.mem_nhds hp.2))
        (WithTop.coe_le_coe.mpr le_top)
    have hpair : ContinuousOn
        (fun p : K × E ↦
          (iteratedFDeriv ℝ k (fun u : E ↦ f ((e.symm u)⁻¹ * p.1.1)) p.2, π p.1.1 v))
        (Set.univ ×ˢ U) :=
      (hf_jets k).prodMk (((hπ.continuous_apply v).comp continuous_subtype_val).comp
        continuous_fst).continuousOn
    exact (hsmul_cont.comp_continuousOn hpair).congr heq_jets
  have hK_cd : ∀ y : K, ContDiffOn ℝ ∞ (hK_map y) U := fun y ↦
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (π y.1 v)).restrictScalars
      ℝ).contDiff.comp_contDiffOn (hscalar_contDiffOn y)
  have hint_cd : ContDiffOn ℝ ∞ (fun u : E ↦ ∫ y : K, hK_map y u ∂ν) U :=
    TauCeti.contDiffOn_integral_of_continuous_jets hU_open hK_cd hvec_jets
  have hmatch : ∀ u ∈ U,
      π (e.symm u) (smoothIntegratedApply π μ hf.toCc v) = ∫ y : K, hK_map y u ∂ν := by
    intro u hu
    rw [smoothIntegratedApply_apply_left hπ μ hf.toCc (e.symm u) v]
    have huB : u ∈ B := Metric.ball_subset_closedBall hu
    have hzero_out : ∀ y : G, y ∉ K → hf.toCc ((e.symm u)⁻¹ * y) • π y v = 0 := by
      intro y hy
      have hnot : (e.symm u)⁻¹ * y ∉ tsupport f := fun hmem ↦
        hy ⟨e.symm u, ⟨u, huB, rfl⟩, (e.symm u)⁻¹ * y, hmem, mul_inv_cancel_left _ y⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    exact (MeasureTheory.integral_subtype_comap hK_comp.isClosed.measurableSet
      (fun y : G ↦ f ((e.symm u)⁻¹ * y) • π y v)).symm
  have hcdAt : ContDiffAt ℝ ∞
      (fun u : E ↦ π (e.symm u) (smoothIntegratedApply π μ hf.toCc v)) (e g₀) :=
    (hint_cd.congr hmatch).contDiffAt (hU_open.mem_nhds (Metric.mem_ball_self (half_pos hr)))
  rw [contMDiffAt_iff]
  refine ⟨(hπ.continuous_apply _).continuousAt, ?_⟩
  have hcomp_eq :
      (extChartAt 𝓘(ℝ, V) (π g₀ (smoothIntegratedApply π μ hf.toCc v)) ∘
        (fun g : G ↦ π g (smoothIntegratedApply π μ hf.toCc v)) ∘
        (extChartAt (𝓡 d) g₀).symm) =
      fun u : E ↦ π (e.symm u) (smoothIntegratedApply π μ hf.toCc v) := by
    ext u
    simp [extChartAt, e]
  rw [hcomp_eq]
  change ContDiffWithinAt ℝ ∞
    (fun u : E ↦ π (e.symm u) (smoothIntegratedApply π μ hf.toCc v)) (Set.range id) (e g₀)
  exact hcdAt.contDiffWithinAt

/-- The **Gårding submodule** $\mathcal{G}(\pi) = \mathrm{span}_{\mathbb{C}}\{\pi_\mu(f) v :
f \in C_c^\infty(G, \mathbb{C}),\; v \in V\}$. -/
@[expose] noncomputable def gardingSubmodule (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (π : ContRepresentation ℂ G V) (μ : Measure G) : Submodule ℂ V :=
  Submodule.span ℂ
    {w : V | ∃ (f : G → ℂ) (hf : IsSmoothCompactlySupported cs f) (v : V),
      w = smoothIntegratedApply π μ hf.toCc v}

/-- The **smooth-vector integrated action submodule**
$C_c^\infty(G) \cdot V^\infty = \mathrm{span}_{\mathbb{C}}\{\pi_\mu(f) w :
f \in C_c^\infty(G, \mathbb{C}),\; w \in V^\infty\}$. -/
@[expose] noncomputable def smoothCcActionSubmodule
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (π : ContRepresentation ℂ G V) (μ : Measure G) : Submodule ℂ V :=
  let _ := cs
  Submodule.span ℂ
    {w : V | ∃ (f : G → ℂ) (hf : IsSmoothCompactlySupported cs f) (v : V),
      PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v ∧
      w = smoothIntegratedApply π μ hf.toCc v}

/-- Always $C_c^\infty(G) \cdot V^\infty \le \mathcal{G}(\pi)$. -/
theorem smoothCcActionSubmodule_le_gardingSubmodule
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (π : ContRepresentation ℂ G V) (μ : Measure G) :
    smoothCcActionSubmodule cs π μ ≤ gardingSubmodule cs π μ :=
  Submodule.span_mono fun _ ⟨f, hf, v, _, hw⟩ ↦ ⟨f, hf, v, hw⟩

/-- Gårding inclusion: $\mathcal{G}(\pi) \le V^\infty$. -/
theorem gardingSubmodule_le_lieSmoothVectorsSubmodule [T2Space G] [BorelSpace G] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    (μ : Measure G) [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) :
    let _ := cs
    gardingSubmodule cs π μ ≤
      PaperLib.ContRepresentation.lieSmoothVectorsSubmodule (𝓡 d) π := by
  let _ := cs
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, v, rfl⟩
  exact (PaperLib.ContRepresentation.mem_lieSmoothVectorsSubmodule (𝓡 d) π).mpr
    (isLieSmoothVector_smoothIntegratedApply hG μ hπ hf v)

end IntegratedAction

/-! ### 2. Derived Lie Action and One-Parameter Vector Factorization -/

section VectorFactorization

variable {d : ℕ} {G : Type u} {V : Type v}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Directional Lie derivative $d\pi(X) v = \left.\frac{d}{dt}\right|_{t=0} \pi(\exp(t X)) v$
along a left-invariant derivation $X$. -/
@[expose] noncomputable def smoothLieDeriv {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    (π : ContRepresentation ℂ G V) (v : V) : V :=
  let _ := cs
  deriv (fun t : ℝ ↦ π (lieExp (t • X)) v) 0

/-- Smoothness of the one-parameter orbit `t ↦ π (g * lieExp (t • X)) v` for a Lie smooth
vector `v`. -/
theorem contDiff_orbit_lieExp [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (X : LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) (g : G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ π (g * lieExp (t • X)) v) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hsm : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ (fun x : G ↦ π x v) :=
    (PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex (𝓡 d) π v).mp hv
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ (fun t : ℝ ↦ t • X) :=
    (contDiff_id.smul contDiff_const).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ ↦ g * lieExp (t • X)) :=
    contMDiff_const.mul ((contMDiff_lieExp (I := 𝓡 d) (G := G)).comp h1)
  exact contMDiff_iff_contDiff.mp (hsm.comp h2)

/-- Applying `π g` to `smoothLieDeriv X π v` differentiates `t ↦ π (g * lieExp (t • X)) v`
at `t = 0`. -/
theorem apply_smoothLieDeriv [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (X : LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) (g : G) :
    π g (smoothLieDeriv X π v) = deriv (fun t : ℝ ↦ π (g * lieExp (t • X)) v) 0 := by
  have hcd := contDiff_orbit_lieExp X hv 1
  simp only [one_mul] at hcd
  have hdiff : HasDerivAt (fun t : ℝ ↦ π (lieExp (t • X)) v) (smoothLieDeriv X π v) 0 :=
    (hcd.differentiable (by simp) 0).hasDerivAt
  have hcomp := ((π g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiff
  have heq : (((π g).restrictScalars ℝ : V → V) ∘ fun t : ℝ ↦ π (lieExp (t • X)) v) =
      fun t : ℝ ↦ π (g * lieExp (t • X)) v := by
    ext t
    change π g (π (lieExp (t • X)) v) = π (g * lieExp (t • X)) v
    rw [map_mul]
    rfl
  rw [heq] at hcomp
  exact hcomp.deriv.symm

/-- The derived Lie operator preserves Lie smooth vectors (`v ∈ V^∞ → dπ(X) v ∈ V^∞`). -/
theorem isLieSmoothVector_smoothLieDeriv {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    let _ := cs
    PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (smoothLieDeriv X π v) := by
  let _ := cs
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex] at hv ⊢
  let E := EuclideanSpace ℝ (Fin d)
  intro g₀
  let e := chartAt E g₀
  let F : ℝ × E → V := fun p ↦ π (e.symm p.2 * lieExp (p.1 • X)) v
  have hF_cd : ContDiffOn ℝ ∞ F (Set.univ ×ˢ e.target) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × E) (𝓡 d) ∞ (fun p : ℝ × E ↦ lieExp (p.1 • X)) :=
      (contMDiff_lieExp (I := 𝓡 d) (G := G)).comp (contDiff_fst.smul contDiff_const).contMDiff
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓡 d) ∞ (fun p : ℝ × E ↦ e.symm p.2)
        (Set.univ ×ˢ e.target) :=
      (contMDiffOn_chart_symm (I := 𝓡 d) (x := g₀)).comp contDiff_snd.contMDiff.contMDiffOn
        fun _ hp ↦ hp.2
    exact contMDiffOn_iff_contDiffOn.mp
      ((hv.contMDiffOn (s := Set.univ)).comp (h2.mul h1.contMDiffOn) fun _ _ ↦ Set.mem_univ _)
  have hopen : IsOpen (Set.univ ×ˢ e.target : Set (ℝ × E)) := isOpen_univ.prod e.open_target
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) (Set.univ ×ˢ e.target) :=
    hF_cd.fderiv_of_isOpen hopen (by simp)
  let w : E → V := fun u ↦ fderiv ℝ F (0, u) ((1 : ℝ), (0 : E))
  have hw_cd : ContDiffOn ℝ ∞ w e.target :=
    ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : E))).contDiff.contDiffOn).comp
      (hfd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hu ↦ ⟨Set.mem_univ 0, hu⟩)
      fun _ _ ↦ Set.mem_univ _
  have hw_eq : ∀ u ∈ e.target, π (e.symm u) (smoothLieDeriv X π v) = w u := by
    intro u hu
    rw [apply_smoothLieDeriv X
      ((PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex (𝓡 d) π v).mpr hv)]
    have hdiff : DifferentiableAt ℝ F (0, u) :=
      (hF_cd.contDiffAt (hopen.mem_nhds ⟨Set.mem_univ 0, hu⟩)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ (t, u)) ((1 : ℝ), (0 : E)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
  have hmd_on : ContMDiffOn (𝓡 d) 𝓘(ℝ, V) ∞ (w ∘ e) e.source :=
    (contMDiffOn_iff_contDiffOn.mpr hw_cd).comp (contMDiffOn_chart (I := 𝓡 d) (x := g₀))
      fun _ hx ↦ e.map_source hx
  have hev : (fun g : G ↦ π g (smoothLieDeriv X π v)) =ᶠ[𝓝 g₀] w ∘ e :=
    Filter.eventually_of_mem (e.open_source.mem_nhds (mem_chart_source E g₀)) fun g hg ↦ by
      change π g (smoothLieDeriv X π v) = w (e g)
      rw [← hw_eq (e g) (e.map_source hg), e.left_inv hg]
  exact (hmd_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E g₀))).congr_of_eventuallyEq
    hev

/-- Iterated `smoothLieDeriv` preserves Lie smooth vectors. -/
theorem isLieSmoothVector_iter_smoothLieDeriv [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (X : LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) (n : ℕ) :
    PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π ((smoothLieDeriv X π)^[n] v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isLieSmoothVector_smoothLieDeriv X ih

/-- Iterated one-parameter derivative identity:
$\frac{d^n}{dt^n} \pi(\exp(t X)) v = \pi(\exp(t X)) (d\pi(X)^n v)$. -/
theorem iteratedDeriv_orbit_lieExp [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (X : LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ π (lieExp (s • X)) v) t =
      π (lieExp (t • X)) ((smoothLieDeriv X π)^[n] v) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv n (fun s : ℝ ↦ π (lieExp (s • X)) v) =
        fun s : ℝ ↦ π (lieExp (s • X)) ((smoothLieDeriv X π)^[n] v) := funext ih
    rw [hfun]
    have hshift : (fun s : ℝ ↦ π (lieExp (s • X)) ((smoothLieDeriv X π)^[n] v)) =
        fun s : ℝ ↦ π (lieExp (t • X) * lieExp ((s - t) • X)) ((smoothLieDeriv X π)^[n] v) := by
      ext s; rw [← lieExp_add_smul]; congr 2; ring_nf
    rw [hshift, apply_smoothLieDeriv X (isLieSmoothVector_iter_smoothLieDeriv X hv n)]
    simpa using deriv_comp_sub_const
      (fun h : ℝ ↦ π (lieExp (t • X) * lieExp (h • X)) ((smoothLieDeriv X π)^[n] v)) t t

/-- Vector-valued convolution along the one-parameter subgroup `t ↦ lieExp (t • X)`. -/
@[expose] noncomputable def vecConvExp [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (π : ContRepresentation ℂ G V)
    (X : LeftInvariantDerivation (𝓡 d) G) (ψ : ℝ → ℂ) (v : V) : V :=
  ∫ t : ℝ, ψ t • π (lieExp (t • X)) v

/-- Iterated vector-valued one-parameter convolution along a finite list of derivations. -/
@[expose] noncomputable def vecConvExpFin [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (π : ContRepresentation ℂ G V) :
    ∀ {n : ℕ}, (Fin n → LeftInvariantDerivation (𝓡 d) G) → (Fin n → ℝ → ℂ) → V → V
  | 0, _, _, v => v
  | _ + 1, X, ψ, v =>
      vecConvExp π (X 0) (ψ 0) (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) v)

/-- One-parameter vector convolution with a compactly supported continuous kernel preserves
Lie smooth vectors. -/
theorem isLieSmoothVector_vecConvExp [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {π : ContRepresentation ℂ G V}
    (X : LeftInvariantDerivation (𝓡 d) G) {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    {r : ℝ} (hψ_supp : tsupport ψ ⊆ Set.Icc (-r) r) {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (vecConvExp π X ψ v) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex] at hv ⊢
  let E := EuclideanSpace ℝ (Fin d)
  let I : Set ℝ := Set.Icc (-r) r
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure I := volume.comap (Subtype.val : I → ℝ)
  have _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦
        isClosed_Icc.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hψ_int : Integrable (fun t : ℝ ↦ ψ t • π (lieExp (t • X)) v) volume :=
    (hψ_cont.smul (hv.continuous.comp ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
      (continuous_id.smul continuous_const)))).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport ψ).trans hψ_supp)).smul_right)
  have h_apply : ∀ g : G, π g (vecConvExp π X ψ v) =
      ∫ t : I, ψ t.1 • π (g * lieExp (t.1 • X)) v ∂ν := by
    intro g
    rw [vecConvExp, ← (π g).integral_comp_comm hψ_int]
    have hrew : (fun t : ℝ ↦ π g (ψ t • π (lieExp (t • X)) v)) =
        fun t : ℝ ↦ ψ t • π (g * lieExp (t • X)) v := by
      ext t; rw [map_smul, map_mul]; rfl
    rw [hrew, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I) fun t ht ↦ by
      have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hψ_supp hmem)
      simp [h0]]
    exact (MeasureTheory.integral_subtype_comap measurableSet_Icc _).symm
  intro g₀
  let e := chartAt E g₀
  let F : E × ℝ → V := fun p ↦ π (e.symm p.1 * lieExp (p.2 • X)) v
  have hF_cd : ContDiffOn ℝ ∞ F (e.target ×ˢ Set.univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓡 d) ∞ (fun p : E × ℝ ↦ e.symm p.1)
        (e.target ×ˢ Set.univ) :=
      (contMDiffOn_chart_symm (I := 𝓡 d) (x := g₀)).comp contDiff_fst.contMDiff.contMDiffOn
        fun _ hp ↦ hp.1
    have h2 : ContMDiff 𝓘(ℝ, E × ℝ) (𝓡 d) ∞ (fun p : E × ℝ ↦ lieExp (p.2 • X)) :=
      (contMDiff_lieExp (I := 𝓡 d) (G := G)).comp (contDiff_snd.smul contDiff_const).contMDiff
    exact contMDiffOn_iff_contDiffOn.mp
      ((hv.contMDiffOn (s := Set.univ)).comp (h1.mul h2.contMDiffOn) fun _ _ ↦ Set.mem_univ _)
  have hre_cd : ContDiffOn ℝ ∞ (fun u : E ↦ ∫ t : I, (ψ t.1).re • F (u, t.1) ∂ν) e.target :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := ν)
      (g := fun t : I ↦ (ψ t.1).re) (ι := Subtype.val)
      (Complex.continuous_re.comp (hψ_cont.comp continuous_subtype_val)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      continuous_subtype_val (e.open_target.prod isOpen_univ) hF_cd fun _ hu _ ↦ ⟨hu, trivial⟩
  have him_cd : ContDiffOn ℝ ∞ (fun u : E ↦ ∫ t : I, (ψ t.1).im • F (u, t.1) ∂ν) e.target :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := ν)
      (g := fun t : I ↦ (ψ t.1).im) (ι := Subtype.val)
      (Complex.continuous_im.comp (hψ_cont.comp continuous_subtype_val)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      continuous_subtype_val (e.open_target.prod isOpen_univ) hF_cd fun _ hu _ ↦ ⟨hu, trivial⟩
  have hcomb : ContDiffOn ℝ ∞ (fun u : E ↦ ∫ t : I, ψ t.1 • F (u, t.1) ∂ν) e.target := by
    have hadd_cd : ContDiffOn ℝ ∞
        (fun u : E ↦ (∫ t : I, (ψ t.1).re • F (u, t.1) ∂ν) +
          Complex.I • (∫ t : I, (ψ t.1).im • F (u, t.1) ∂ν)) e.target :=
      hre_cd.add (((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars
        ℝ).contDiff.comp_contDiffOn him_cd)
    refine hadd_cd.congr fun u hu ↦ ?_
    have hF_cont_u : Continuous (fun t : I ↦ F (u, t.1)) :=
      continuousOn_univ.mp <|
        hF_cd.continuousOn.comp (continuous_const.prodMk continuous_subtype_val).continuousOn
          fun _ _ ↦ ⟨hu, trivial⟩
    have hint_re : Integrable (fun t : I ↦ (ψ t.1).re • F (u, t.1)) ν :=
      ((Complex.continuous_re.comp
        (hψ_cont.comp continuous_subtype_val)).smul hF_cont_u).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_im : Integrable (fun t : I ↦ (ψ t.1).im • F (u, t.1)) ν :=
      ((Complex.continuous_im.comp
        (hψ_cont.comp continuous_subtype_val)).smul hF_cont_u).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_I : Integrable (fun t : I ↦ Complex.I • ((ψ t.1).im • F (u, t.1))) ν :=
      hint_im.smul Complex.I
    rw [← integral_smul Complex.I, ← integral_add hint_re hint_I]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hsplit : ψ t.1 = ((ψ t.1).re : ℂ) + Complex.I * ((ψ t.1).im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im (ψ t.1)).symm
    dsimp only
    conv_lhs => rw [hsplit]
    rw [add_smul, mul_smul]
    rfl
  have hmd_on : ContMDiffOn (𝓡 d) 𝓘(ℝ, V) ∞
      (fun g : G ↦ ∫ t : I, ψ t.1 • F (e g, t.1) ∂ν) e.source :=
    (contMDiffOn_iff_contDiffOn.mpr hcomb).comp (contMDiffOn_chart (I := 𝓡 d) (x := g₀))
      fun _ hg ↦ e.map_source hg
  have hev : (fun g : G ↦ π g (vecConvExp π X ψ v)) =ᶠ[𝓝 g₀]
      fun g : G ↦ ∫ t : I, ψ t.1 • F (e g, t.1) ∂ν :=
    Filter.eventually_of_mem (e.open_source.mem_nhds (mem_chart_source E g₀)) fun g hg ↦ by
      change π g (vecConvExp π X ψ v) = _
      rw [h_apply g]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [F, e.left_inv hg]
  exact (hmd_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E g₀))).congr_of_eventuallyEq
    hev

private lemma exists_vecConvExp_factorization_oneDim [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {π : ContRepresentation ℂ G V}
    (X : LeftInvariantDerivation (𝓡 d) G) {ε : ℝ} (hε : 0 < ε) {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    ∃ (ψ₀ ψ₁ : ℝ → ℂ) (w₀ : V),
      ContDiff ℝ ∞ ψ₀ ∧ ContDiff ℝ ∞ ψ₁ ∧
      tsupport ψ₀ ⊆ Set.Icc (-ε) ε ∧ tsupport ψ₁ ⊆ Set.Icc (-ε) ε ∧
      PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π w₀ ∧
      v = vecConvExp π X ψ₀ w₀ + vecConvExp π X ψ₁ v := by
  classical
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hsub_t : Set.Icc (-(2 * ε)) (2 * ε) ⊆ Set.Ioo (-(3 * ε)) (3 * ε) := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub_t
  let curve : ℝ → V := fun t ↦ (χ t : ℂ) • π (lieExp (t • X)) v
  have hcurve_cd : ContDiff ℝ ∞ curve :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).smul
      (by simpa using contDiff_orbit_lieExp X hv 1)
  have hcurve_supp : HasCompactSupport curve :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport χ).trans (hχ_tsupp.trans Set.Ioo_subset_Icc_self))).comp_left
        Complex.ofReal_zero |>.smul_right
  have hcurve_bdd : ∀ k : ℕ, ∃ B : ℝ, ∀ t : ℝ, ‖iteratedDeriv (2 * k) curve t‖ ≤ B := fun k ↦ by
    have hstep : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m curve) := fun m ↦ by
      induction m with
      | zero => simpa using hcurve_supp
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact (hcurve_cd.continuous_iteratedDeriv (2 * k)
      (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support (hstep (2 * k))
  let E := EuclideanSpace ℝ (Fin d)
  let e := chartAt E (1 : G)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (mem_chart_target E (1 : G)))
  have hsub_G : Metric.closedBall (e 1) (δ / 3) ⊆ Metric.ball (e 1) (δ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χG, hχG_cd, _, hχG_one, _, hχG_tsupp⟩ :=
    (isCompact_closedBall (e 1) (δ / 3)).exists_contDiff_cutoff Metric.isOpen_ball hsub_G
  have hχG_in_target : tsupport χG ⊆ e.target :=
    hχG_tsupp.trans ((Metric.ball_subset_ball (by linarith)).trans hδ_ball)
  let vk : ℕ → V := fun k ↦ (smoothLieDeriv X π)^[2 * k] v
  have hvk_sm : ∀ k, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (vk k) :=
    fun k ↦ isLieSmoothVector_iter_smoothLieDeriv X hv (2 * k)
  let fk : ℕ → E → V := fun k u ↦ if u ∈ e.target then (χG u : ℂ) • π (e.symm u) (vk k) else 0
  have hfk_cd : ∀ k, ContDiff ℝ ∞ (fk k) := fun k ↦ by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ e.target
    · have hsm_k : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ (fun g : G ↦ π g (vk k)) :=
        (PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex (𝓡 d) π _).mp
          (hvk_sm k)
      have hloc : ContDiffOn ℝ ∞ (fun z : E ↦ (χG z : ℂ) • π (e.symm z) (vk k)) e.target :=
        (Complex.ofRealCLM.contDiff.comp hχG_cd).contDiffOn.smul
          (contMDiffOn_iff_contDiffOn.mp
            (hsm_k.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 d) (x := (1 : G)))))
      have hev : fk k =ᶠ[𝓝 u] fun z : E ↦ (χG z : ℂ) • π (e.symm z) (vk k) :=
        Filter.eventually_of_mem (e.open_target.mem_nhds hu) fun z hz ↦ by
          change (if z ∈ e.target then (χG z : ℂ) • π (e.symm z) (vk k) else 0) = _
          simp [hz]
      exact (hloc.contDiffAt (e.open_target.mem_nhds hu)).congr_of_eventuallyEq hev
    · have hnot : u ∉ tsupport χG := fun hmem ↦ hu (hχG_in_target hmem)
      have hev : fk k =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport χG).isOpen_compl.mem_nhds hnot) fun z hz ↦ by
          change (if z ∈ e.target then (χG z : ℂ) • π (e.symm z) (vk k) else 0) = 0
          split_ifs
          · simp [image_eq_zero_of_notMem_tsupport hz]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hfk_supp : ∀ k, HasCompactSupport (fk k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (e 1) (δ / 2)) fun u hu ↦ by
      by_contra hnot
      have hnot_t : u ∉ tsupport χG := fun hm ↦ hnot (Metric.ball_subset_closedBall (hχG_tsupp hm))
      apply hu
      change (if u ∈ e.target then (χG u : ℂ) • π (e.symm u) (vk k) else 0) = 0
      split_ifs
      · simp [image_eq_zero_of_notMem_tsupport hnot_t]
      · rfl
  have hfk_bdd : ∀ k j : ℕ, ∃ B : ℝ, ∀ u : E, ‖iteratedFDeriv ℝ j (fk k) u‖ ≤ B := fun k j ↦
    ((hfk_cd k).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support
        ((hfk_supp k).iteratedFDeriv j)
  have hvk_orb_bdd : ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-ε) ε,
      ‖π (lieExp (t • X)) (vk k)‖ ≤ B := fun k ↦ by
    have hcont := (contDiff_orbit_lieExp X (hvk_sm k) 1).continuous
    simpa only [one_mul] using isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let B_cur : ℕ → ℝ := fun k ↦ max 1 (Classical.choose (hcurve_bdd k))
  let B_jet : ℕ → ℝ := fun k ↦
    Finset.sup' (Finset.range (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      fun j ↦ max 1 (Classical.choose (hfk_bdd k j))
  let B_orb : ℕ → ℝ := fun k ↦ max 1 (Classical.choose (hvk_orb_bdd k))
  let M : ℕ → ℝ := fun k ↦ max (B_cur k) (max (B_jet k) (B_orb k))
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨c, ψ₀, ψ₁, hc_nn, _, hcM, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp, h1D⟩ :=
    exists_dixmierMalliavin_oneDim hε M hM1
  have hc_sum : ∀ (B : ℕ → ℝ), (∀ k, B k ≤ M k) →
      Summable fun k : ℕ ↦ c k * max (B k) 0 := fun B hBM ↦ by
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 : ℝ)).of_nonneg_of_le (fun k ↦ mul_nonneg (hc_nn _) (le_max_right _ _)) fun k ↦ ?_
    have hM_nn : 0 ≤ M (k + 1) := zero_le_one.trans (hM1 _)
    have h1 : max (B (k + 1)) 0 ≤ M (k + 1) := max_le (hBM _) hM_nn
    calc c (k + 1) * max (B (k + 1)) 0
        ≤ c (k + 1) * M (k + 1) := mul_le_mul_of_nonneg_left h1 (hc_nn _)
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := hcM (k + 1) (Nat.succ_pos k)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ']
  let term : ℕ → V := fun k ↦ ((c k : ℂ) * (-1 : ℂ) ^ k) • vk k
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded (g := fun k ↦ c k * max (B_orb k) 0)
      (hc_sum B_orb fun k ↦ le_trans (le_max_right _ _) (le_max_right _ _)) fun k ↦ ?_
    dsimp only [term]
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn k),
      norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have h0mem : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
    have hvk_le : ‖vk k‖ ≤ max (B_orb k) 0 := by
      have hle := Classical.choose_spec (hvk_orb_bdd k) 0 h0mem
      simp only [zero_smul, lieExp_zero, map_one, one_apply_eq_self] at hle
      exact le_trans (hle.trans (le_max_right _ _)) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left hvk_le (hc_nn k)
  let w₀ : V := ∑' k : ℕ, term k
  have hw₀_sm : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π w₀ := by
    have hseries_cd : ContDiff ℝ ∞
        (fun u : E ↦ ∑' k : ℕ, ((c k : ℂ) * (-1 : ℂ) ^ k) • fk k u) := by
      refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞))
        (v := fun _ k ↦ (1 / 2 : ℝ) ^ k)
        (fun k ↦ contDiff_const.smul (hfk_cd k))
        (fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun j _ ↦ ?_
      rw [Filter.eventually_cofinite]
      refine (Set.finite_lt_nat (max j 1)).subset fun k hk ↦ ?_
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hk
      obtain ⟨u, hu⟩ := hk
      by_contra hge
      simp only [Set.mem_ofPred_eq, not_lt, max_le_iff] at hge
      have hle : ‖iteratedFDeriv ℝ j (fun z : E ↦ ((c k : ℂ) * (-1 : ℂ) ^ k) • fk k z) u‖ ≤
          (1 / 2 : ℝ) ^ k := by
        have hsm_fd : iteratedFDeriv ℝ j (fun z : E ↦ ((c k : ℂ) * (-1 : ℂ) ^ k) • fk k z) u =
            ((c k : ℂ) * (-1 : ℂ) ^ k) • iteratedFDeriv ℝ j (fk k) u := by
          have h1 := (((c k : ℂ) * (-1 : ℂ) ^ k) • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
            |>.iteratedFDeriv_comp_left (i := j) (x := u) (hfk_cd k).contDiffAt
              (WithTop.coe_le_coe.mpr le_top)
          rw [show (fun z : E ↦ ((c k : ℂ) * (-1 : ℂ) ^ k) • fk k z) =
            ((((c k : ℂ) * (-1 : ℂ) ^ k) • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) ∘
              fk k from rfl, h1]
          ext w
          simp
        rw [hsm_fd, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hc_nn k), norm_pow, norm_neg, norm_one, one_pow, mul_one]
        have hjk : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hge.1)
        have hfj : ‖iteratedFDeriv ℝ j (fk k) u‖ ≤ B_jet k :=
          (Classical.choose_spec (hfk_bdd k j) u).trans
            ((le_max_right _ _).trans
              (Finset.le_sup' (f := fun i ↦ max 1 (Classical.choose (hfk_bdd k i))) hjk))
        have hBM : B_jet k ≤ M k := le_trans (le_max_left _ _) (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_left (hfj.trans hBM) (hc_nn k)).trans (hcM k hge.2)
      exact not_lt_of_ge hle hu
    have hmd_one : ContMDiffAt (𝓡 d) 𝓘(ℝ, V) ∞ (fun g : G ↦ π g w₀) 1 := by
      have hev_u : (fun u : E ↦ π (e.symm u) w₀) =ᶠ[𝓝 (e 1)]
          fun u : E ↦ ∑' k : ℕ, ((c k : ℂ) * (-1 : ℂ) ^ k) • fk k u := by
        have hmem_nhds : interior (χG ⁻¹' {1}) ∩ e.target ∈ 𝓝 (e 1) :=
          Filter.inter_mem
            (isOpen_interior.mem_nhds (hχG_one (Metric.mem_closedBall_self (by positivity))))
            (e.open_target.mem_nhds (mem_chart_target E (1 : G)))
        filter_upwards [hmem_nhds] with u hu
        have hχ1 : χG u = 1 :=
          Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hu.1))
        have hmap :=
          (hterm_sum.hasSum.map (π (e.symm u)).toLinearMap (π (e.symm u)).continuous).tsum_eq
        change (π (e.symm u)).toLinearMap (∑' k : ℕ, term k) = _
        rw [← hmap]
        refine tsum_congr fun k ↦ ?_
        simp [term, fk, hu.2, hχ1]
      have hcd_one : ContDiffAt ℝ ∞ (fun u : E ↦ π (e.symm u) w₀) (e 1) :=
        hseries_cd.contDiffAt.congr_of_eventuallyEq hev_u
      have hchart_at : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ e (1 : G) :=
        (contMDiffOn_chart (I := 𝓡 d) (x := (1 : G))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source E (1 : G)))
      have hmd_chart : ContMDiffAt (𝓡 d) 𝓘(ℝ, V) ∞ ((fun u : E ↦ π (e.symm u) w₀) ∘ e) 1 :=
        hcd_one.contMDiffAt.comp 1 hchart_at
      refine hmd_chart.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds (mem_chart_source E (1 : G))] with g hg
      simp [e.left_inv hg]
    rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
    intro g₀
    have hleft : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun g : G ↦ g₀⁻¹ * g) g₀ :=
      (contMDiff_const.mul contMDiff_id).contMDiffAt
    have hcomp := (((π g₀).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp 1 hmd_one)
    rw [← inv_mul_cancel g₀] at hcomp
    refine (hcomp.comp g₀ hleft).congr_of_eventuallyEq (.of_forall fun g ↦ ?_)
    change π g w₀ = π g₀ (π (g₀⁻¹ * g) w₀)
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel_left]
  refine ⟨ψ₀, ψ₁, w₀, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp, hw₀_sm, ?_⟩
  let rhs : V := vecConvExp π X ψ₀ w₀ + vecConvExp π X ψ₁ v
  by_contra hne
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' (𝕜 := ℂ) (v - rhs)
  have hφ_zero : φ (v - rhs) = 0 := by
    rw [map_sub, sub_eq_zero]
    let uφ : ℝ → ℂ := fun t ↦ φ (curve t)
    have huφ_cd : ContDiff ℝ ∞ uφ := (φ.restrictScalars ℝ).contDiff.comp hcurve_cd
    have hcomp_d : ∀ k t, iteratedDeriv (2 * k) uφ t = φ (iteratedDeriv (2 * k) curve t) := by
      intro k t
      have hfd := (φ.restrictScalars ℝ).iteratedFDeriv_comp_left (i := 2 * k) (x := t)
        (hcurve_cd.contDiffAt (x := t)) (WithTop.coe_le_coe.mpr le_top)
      have hev := congrArg (fun M : ℝ [×2 * k]→L[ℝ] ℂ ↦ M fun _ ↦ (1 : ℝ)) hfd
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      exact hev
    have huφ_bd : ∀ k t, ‖iteratedDeriv (2 * k) uφ t‖ ≤ M k := fun k t ↦ by
      rw [hcomp_d k t]
      calc ‖φ (iteratedDeriv (2 * k) curve t)‖
          ≤ ‖φ‖ * ‖iteratedDeriv (2 * k) curve t‖ := φ.le_opNorm _
        _ ≤ 1 * B_cur k := mul_le_mul hφ_norm
            ((Classical.choose_spec (hcurve_bdd k) t).trans (le_max_right _ _))
            (norm_nonneg _) zero_le_one
        _ = B_cur k := one_mul _
        _ ≤ M k := le_max_left _ _
    have hrep := h1D uφ huφ_cd huφ_bd
    have hu0 : uφ 0 = φ v := by
      have h0mem : (0 : ℝ) ∈ χ ⁻¹' {1} :=
        interior_subset (hχ_one ⟨by linarith, by linarith⟩)
      simp [uφ, curve, Set.mem_singleton_iff.mp h0mem]
    rw [hu0] at hrep
    have hint₀ : Integrable (fun t : ℝ ↦ ψ₀ t • π (lieExp (t • X)) w₀) volume :=
      (hψ₀_cd.continuous.smul
        (by simpa using (contDiff_orbit_lieExp X hw₀_sm 1).continuous)
        |>.integrable_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            ((subset_tsupport ψ₀).trans hψ₀_supp)).smul_right))
    have hint₁ : Integrable (fun t : ℝ ↦ ψ₁ t • π (lieExp (t • X)) v) volume :=
      (hψ₁_cd.continuous.smul
        (by simpa using (contDiff_orbit_lieExp X hv 1).continuous)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport ψ₁).trans hψ₁_supp)).smul_right)
    have hI0 :
        (∫ t : ℝ, ψ₀ t * ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) uφ t) =
          φ (vecConvExp π X ψ₀ w₀) := by
      rw [vecConvExp, ← φ.integral_comp_comm hint₀]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      change ψ₀ t * _ = φ (ψ₀ t • π (lieExp (t • X)) w₀)
      by_cases ht : t ∈ Set.Icc (-ε) ε
      · have ht_int : t ∈ interior (χ ⁻¹' {1}) := hχ_one ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hev_c : curve =ᶠ[𝓝 t] fun s : ℝ ↦ π (lieExp (s • X)) v :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds ht_int) fun s hs ↦ by
            simp [curve, Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hs))]
        have hmap_w : φ (π (lieExp (t • X)) w₀) =
            ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) uφ t := by
          let L : V →L[ℂ] ℂ := φ.comp (π (lieExp (t • X)))
          have hts := (hterm_sum.hasSum.map L.toLinearMap L.continuous).tsum_eq
          change L.toLinearMap (∑' k : ℕ, term k) = _
          rw [← hts]
          refine tsum_congr fun k ↦ ?_
          rw [hcomp_d k t, hev_c.iteratedDeriv_eq (2 * k),
            iteratedDeriv_orbit_lieExp X hv (2 * k) t]
          simp [L, term, vk]
        rw [map_smul, smul_eq_mul, hmap_w]
      · have h0 : ψ₀ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ₀_supp hm)
        simp [h0]
    have hI1 : (∫ t : ℝ, ψ₁ t * uφ t) = φ (vecConvExp π X ψ₁ v) := by
      rw [vecConvExp, ← φ.integral_comp_comm hint₁]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      change ψ₁ t * uφ t = φ (ψ₁ t • π (lieExp (t • X)) v)
      by_cases ht : t ∈ Set.Icc (-ε) ε
      · have hχ1 : χ t = 1 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp
          (interior_subset (hχ_one ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
        simp [uφ, curve, hχ1]
      · have h0 : ψ₁ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ₁_supp hm)
        simp [h0]
    rw [hrep, hI0, hI1, map_add]
  rw [hφ_zero] at hφ_eq
  have hnorm0 : ‖v - rhs‖ = 0 := Complex.ofReal_eq_zero.mp hφ_eq.symm
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))

/-- Iterated vector-valued one-parameter factorization along an arbitrary finite list of
left-invariant derivations. -/
theorem exists_vecConvExpFin_factorization [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {π : ContRepresentation ℂ G V} {r : ℝ} (hr : 0 < r) :
    ∀ {n : ℕ} (X : Fin n → LeftInvariantDerivation (𝓡 d) G) {v : V},
      PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v →
      ∃ (m : ℕ) (ψ : Fin m → Fin n → ℝ → ℂ) (w : Fin m → V),
        (∀ i j, ContDiff ℝ ∞ (ψ i j)) ∧
        (∀ i j, tsupport (ψ i j) ⊆ Set.Icc (-r) r) ∧
        (∀ i, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (w i)) ∧
        v = ∑ i : Fin m, vecConvExpFin π X (ψ i) (w i)
  | 0, _, v, hv =>
      ⟨1, fun _ ↦ Fin.elim0, fun _ ↦ v, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
        fun _ ↦ hv, by simp [vecConvExpFin]⟩
  | n + 1, X, v, hv => by
      obtain ⟨ψ₀, ψ₁, w₀, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp, hw₀_sm, hv_eq⟩ :=
        exists_vecConvExp_factorization_oneDim (X 0) hr hv
      obtain ⟨mA, ψA, wA, hψA_cd, hψA_supp, hwA_sm, hw₀_eq⟩ :=
        exists_vecConvExpFin_factorization hr (X ∘ Fin.succ) hw₀_sm
      obtain ⟨mB, ψB, wB, hψB_cd, hψB_supp, hwB_sm, hv_eq2⟩ :=
        exists_vecConvExpFin_factorization hr (X ∘ Fin.succ) hv
      refine ⟨mA + mB,
        Fin.addCases (fun i ↦ Fin.cons ψ₀ (ψA i)) (fun i ↦ Fin.cons ψ₁ (ψB i)),
        Fin.addCases wA wB,
        fun i ↦ Fin.addCases
          (motive := fun k ↦ ∀ j, ContDiff ℝ ∞
            (Fin.addCases (fun i ↦ Fin.cons ψ₀ (ψA i)) (fun i ↦ Fin.cons ψ₁ (ψB i)) k j))
          (fun a j ↦ by
            simp only [Fin.addCases_left]
            exact Fin.cases hψ₀_cd (fun j' ↦ hψA_cd a j') j)
          (fun b j ↦ by
            simp only [Fin.addCases_right]
            exact Fin.cases hψ₁_cd (fun j' ↦ hψB_cd b j') j) i,
        fun i ↦ Fin.addCases
          (motive := fun k ↦ ∀ j, tsupport
            (Fin.addCases (fun i ↦ Fin.cons ψ₀ (ψA i)) (fun i ↦ Fin.cons ψ₁ (ψB i)) k j) ⊆
              Set.Icc (-r) r)
          (fun a j ↦ by
            simp only [Fin.addCases_left]
            exact Fin.cases hψ₀_supp (fun j' ↦ hψA_supp a j') j)
          (fun b j ↦ by
            simp only [Fin.addCases_right]
            exact Fin.cases hψ₁_supp (fun j' ↦ hψB_supp b j') j) i,
        fun i ↦ Fin.addCases
          (motive := fun k ↦ PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π
            (Fin.addCases wA wB k))
          (fun a ↦ by simpa using hwA_sm a) (fun b ↦ by simpa using hwB_sm b) i, ?_⟩
      have hvc_sum : ∀ {k : ℕ} (ψk : ℝ → ℂ), ContDiff ℝ ∞ ψk → tsupport ψk ⊆ Set.Icc (-r) r →
          ∀ (u : Fin k → V),
            (∀ i, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (u i)) →
            vecConvExp π (X 0) ψk (∑ i : Fin k, u i) =
              ∑ i : Fin k, vecConvExp π (X 0) ψk (u i) := by
        intro k ψk hψk_cd hψk_supp u hu
        have hint : ∀ i : Fin k,
            Integrable (fun t : ℝ ↦ ψk t • π (lieExp (t • X 0)) (u i)) volume := fun i ↦
          (hψk_cd.continuous.smul
            (by simpa using (contDiff_orbit_lieExp (X 0) (hu i) 1).continuous)
            |>.integrable_of_hasCompactSupport
              ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
                ((subset_tsupport ψk).trans hψk_supp)).smul_right))
        simp only [vecConvExp, map_sum, Finset.smul_sum]
        exact integral_finsetSum Finset.univ fun i _ ↦ hint i
      have hsm_fin : ∀ (m : ℕ) (ψ : Fin m → Fin n → ℝ → ℂ) (w : Fin m → V),
          (∀ i j, ContDiff ℝ ∞ (ψ i j)) → (∀ i j, tsupport (ψ i j) ⊆ Set.Icc (-r) r) →
          (∀ i, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (w i)) →
          ∀ i, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π
            (vecConvExpFin π (X ∘ Fin.succ) (ψ i) (w i)) := by
        intro m ψ w hcd hsp hsm i
        have hstep : ∀ {k : ℕ} (Y : Fin k → LeftInvariantDerivation (𝓡 d) G)
            (φ : Fin k → ℝ → ℂ) (u : V),
            (∀ j, ContDiff ℝ ∞ (φ j)) → (∀ j, tsupport (φ j) ⊆ Set.Icc (-r) r) →
            PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π u →
            PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (vecConvExpFin π Y φ u) := by
          intro k
          induction k with
          | zero => intro _ _ u _ _ hu; exact hu
          | succ k ihk =>
            intro Y φ u hφ_cd hφ_sp hu
            exact isLieSmoothVector_vecConvExp (Y 0) (hφ_cd 0).continuous (hφ_sp 0)
              (ihk (Y ∘ Fin.succ) (φ ∘ Fin.succ) u (fun j ↦ hφ_cd j.succ) (fun j ↦ hφ_sp j.succ) hu)
        exact hstep (X ∘ Fin.succ) (ψ i) (w i) (hcd i) (hsp i) (hsm i)
      rw [hv_eq, hw₀_eq, hvc_sum ψ₀ hψ₀_cd hψ₀_supp _ (hsm_fin mA ψA wA hψA_cd hψA_supp hwA_sm)]
      conv_lhs => arg 2; rw [hv_eq2]
      rw [hvc_sum ψ₁ hψ₁_cd hψ₁_supp _ (hsm_fin mB ψB wB hψB_cd hψB_supp hwB_sm), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.addCases_left, vecConvExpFin, Fin.cons_zero]
        rw [show (Fin.cons ψ₀ (ψA i) : Fin (n + 1) → ℝ → ℂ) ∘ Fin.succ = ψA i by ext j t; simp]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.addCases_right, vecConvExpFin, Fin.cons_zero]
        rw [show (Fin.cons ψ₁ (ψB i) : Fin (n + 1) → ℝ → ℂ) ∘ Fin.succ = ψB i by ext j t; simp]

/-- Pairing `vecConvExpFin` with a continuous linear functional reduces it to scalar `convExpFin`.
-/
theorem dual_apply_vecConvExpFin [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {π : ContRepresentation ℂ G V} {r : ℝ}
    (φ : StrongDual ℂ V) :
    ∀ {n : ℕ} (X : Fin n → LeftInvariantDerivation (𝓡 d) G) (ψ : Fin n → ℝ → ℂ)
      (_ : ∀ j, ContDiff ℝ ∞ (ψ j)) (_ : ∀ j, tsupport (ψ j) ⊆ Set.Icc (-r) r)
      {w : V} (_ : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π w) (x : G),
      φ (π x⁻¹ (vecConvExpFin π X ψ w)) =
        convExpFin X ψ (fun g : G ↦ φ (π g⁻¹ w)) x
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, X, ψ, hψ_cd, hψ_supp, w, hw, x => by
      have hw' : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π
          (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w) := by
        have hstep : ∀ {k : ℕ} (Y : Fin k → LeftInvariantDerivation (𝓡 d) G)
            (α : Fin k → ℝ → ℂ) (u : V),
            (∀ j, ContDiff ℝ ∞ (α j)) → (∀ j, tsupport (α j) ⊆ Set.Icc (-r) r) →
            PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π u →
            PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (vecConvExpFin π Y α u) := by
          intro k
          induction k with
          | zero => intro _ _ u _ _ hu; exact hu
          | succ k ihk =>
            intro Y α u hα_cd hα_sp hu
            exact isLieSmoothVector_vecConvExp (Y 0) (hα_cd 0).continuous (hα_sp 0)
              (ihk (Y ∘ Fin.succ) (α ∘ Fin.succ) u (fun j ↦ hα_cd j.succ) (fun j ↦ hα_sp j.succ) hu)
        exact hstep (X ∘ Fin.succ) (ψ ∘ Fin.succ) w (fun j ↦ hψ_cd j.succ)
          (fun j ↦ hψ_supp j.succ) hw
      have hint : Integrable (fun t : ℝ ↦
          ψ 0 t • π (lieExp (t • X 0)) (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w)) volume :=
        ((hψ_cd 0).continuous.smul
          (by simpa using (contDiff_orbit_lieExp (X 0) hw' 1).continuous)
          |>.integrable_of_hasCompactSupport
            ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
              ((subset_tsupport (ψ 0)).trans (hψ_supp 0))).smul_right))
      let L : V →L[ℂ] ℂ := φ.comp (π x⁻¹)
      change L (vecConvExp π (X 0) (ψ 0) (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w)) = _
      rw [vecConvExp, ← L.integral_comp_comm hint, convExpFin_succ]
      change (∫ t : ℝ, L (ψ 0 t •
          π (lieExp (t • X 0)) (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w))) =
        ∫ t : ℝ, ψ 0 t * convExpFin (X ∘ Fin.succ) (ψ ∘ Fin.succ)
          (fun g : G ↦ φ (π g⁻¹ w)) (lieExp (-t • X 0) * x)
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [L, map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul]
      congr 1
      have hmul : π x⁻¹ (π (lieExp (t • X 0)) (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w)) =
          π (lieExp (-t • X 0) * x)⁻¹ (vecConvExpFin π (X ∘ Fin.succ) (ψ ∘ Fin.succ) w) := by
        rw [mul_inv_rev, neg_smul, lieExp_neg, inv_inv, map_mul]
        rfl
      rw [hmul]
      exact dual_apply_vecConvExpFin φ (X ∘ Fin.succ) (ψ ∘ Fin.succ)
        (fun j ↦ hψ_cd j.succ) (fun j ↦ hψ_supp j.succ) hw (lieExp (-t • X 0) * x)

end VectorFactorization

/-! ### 3. Euclidean Chart Transport for Real Lie Groups -/

section ChartTransport

/-- Transport a `ChartedSpace E G` structure along a continuous linear equivalence
`e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
@[expose, instance_reducible] noncomputable def chartedSpaceOfCLE {d : ℕ} {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) : ChartedSpace (EuclideanSpace ℝ (Fin d)) G :=
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) E :=
    e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp (EuclideanSpace ℝ (Fin d)) E G

/-- Transporting a `LieGroup 𝓘(ℝ, E) ∞ G` structure along a continuous linear equivalence
`e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` produces `HasSmoothRealLieStructure d G`. -/
theorem hasSmoothRealLieStructure_of_CLE {d : ℕ} {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G]
    [csE : ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasSmoothRealLieStructure d G (chartedSpaceOfCLE e) := by
  let Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 d⟯ EuclideanSpace ℝ (Fin d) := e.toDiffeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) E :=
    e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := chartedSpaceOfCLE (G := G) e
  have hman : IsManifold (𝓡 d) ∞ G := Diffeomorph.isManifold_chartedSpaceComp Φ G
  have hid_to : ContMDiff 𝓘(ℝ, E) (𝓡 d) ∞ (id : G → G) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have hev : (extChartAt (𝓡 d) x ∘ (id : G → G) ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[
        𝓝 (chartAt E x x)] e := by
      filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with u hu
      simp [extChartAt, chartAt_comp,
        OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq, (chartAt E x).right_inv hu]
    exact (e.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hid_from : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ (id : G → G) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have hev : (extChartAt 𝓘(ℝ, E) x ∘ (id : G → G) ∘ (extChartAt (𝓡 d) x).symm) =ᶠ[
        𝓝 (e (chartAt E x x))] e.symm := by
      have hopen : IsOpen (e.symm ⁻¹' (chartAt E x).target) :=
        (chartAt E x).open_target.preimage e.symm.continuous
      filter_upwards [hopen.mem_nhds (by simp [mem_chart_target E x])] with u hu
      have hu' : e.symm u ∈ (chartAt E x).target := hu
      simp [extChartAt, chartAt_comp,
        OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq, (chartAt E x).right_inv hu']
    have hpt : extChartAt (𝓡 d) x x = e (chartAt E x x) := by
      simp [extChartAt, chartAt_comp,
        OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
    rw [hpt]
    exact (e.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  refine { hman with
    contMDiff_mul := ?_,
    contMDiff_inv := ?_ }
  · exact hid_to.comp ((contMDiff_mul 𝓘(ℝ, E) ∞).comp (hid_from.prodMap hid_from))
  · exact hid_to.comp ((contMDiff_inv 𝓘(ℝ, E) ∞).comp hid_from)

end ChartTransport

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
