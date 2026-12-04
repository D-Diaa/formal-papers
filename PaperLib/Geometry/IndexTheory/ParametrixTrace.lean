/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.GlobalParametrix

/-!
# Rank-1 Parseval Trace Formula and Odd-Parity Expansion

Computes the spectral trace of the global parameter-dependent parametrix `globalParamSec` via a
rank-1 Parseval identity in frequency space and establishes its `μ`-asymptotic expansion with
vanishing odd-index coefficients.

## Main declarations

- `TauCeti.hasSum_inner_chartParamSec`: exact spectral trace of a single chart parametrix
  `chartParamSec i` as a `(y, ξ)` integral of the matrix trace of `paramSym`.
- `TauCeti.exists_globalParamSec_trace_asymptotic`: global trace expansion
  `μ^{2dN} Tr(P(μ)) = ∑_{l=0}^n μ^{n - l} a_l + O(μ⁻¹)` with `a_l = 0` whenever `Odd l`.
-/

public section

open scoped Manifold ContDiff RealInnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Filter Topology Real Bundle

noncomputable section

namespace TauCeti

open PaperLib PaperLib.Geometry.IndexTheory

private theorem fourierChar_contDiff {n : ℕ} (ζ : CoordinateSpace n) :
    ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (𝐞 ⟪ζ, y⟫ : ℂ)) := by
  have heq : (fun y : CoordinateSpace n ↦ (𝐞 ⟪ζ, y⟫ : ℂ)) =
      fun y ↦ Complex.exp (((2 * π * ⟪ζ, y⟫ : ℝ) : ℂ) * Complex.I) :=
    funext fun y ↦ by rw [Real.fourierChar_apply]
  rw [heq]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ ζ).contDiff)).mul
      contDiff_const)

private theorem sum_inner_single_smul {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) :
    ∑ c : Fin r, inner ℂ (EuclideanSpace.single c (1 : ℂ)) v •
      EuclideanSpace.single c (1 : ℂ) = v := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [EuclideanSpace.inner_single_left]
  simp

private theorem tsum_norm_inner_mul_inner_le {κ : Type*} {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (b : HilbertBasis κ ℂ H') (x y : H') :
    Summable (fun k : κ ↦ ‖inner ℂ x (b k) * inner ℂ (b k) y‖) ∧
      ∑' k : κ, ‖inner ℂ x (b k) * inner ℂ (b k) y‖ ≤ ‖x‖ * ‖y‖ := by
  have hfin : ∀ S : Finset κ,
      ∑ k ∈ S, ‖inner ℂ x (b k) * inner ℂ (b k) y‖ ≤ ‖x‖ * ‖y‖ := fun S ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ ‖inner ℂ x (b k)‖)
      (fun k ↦ ‖inner ℂ (b k) y‖)
    have hsum_x : ∑ k ∈ S, ‖inner ℂ x (b k)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 := b.orthonormal.sum_inner_products_le (s := S) x
      simpa only [norm_inner_symm] using h1
    have hsum_y : ∑ k ∈ S, ‖inner ℂ (b k) y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      b.orthonormal.sum_inner_products_le (s := S) y
    have hsq : (∑ k ∈ S, ‖inner ℂ x (b k)‖ * ‖inner ℂ (b k) y‖) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      calc (∑ k ∈ S, ‖inner ℂ x (b k)‖ * ‖inner ℂ (b k) y‖) ^ 2
          ≤ (∑ k ∈ S, ‖inner ℂ x (b k)‖ ^ 2) * (∑ k ∈ S, ‖inner ℂ (b k) y‖ ^ 2) := hcs
        _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul hsum_x hsum_y (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (‖x‖ * ‖y‖) ^ 2 := (mul_pow _ _ 2).symm
    have hle : ∑ k ∈ S, ‖inner ℂ x (b k)‖ * ‖inner ℂ (b k) y‖ ≤ ‖x‖ * ‖y‖ := by
      have hnn1 : 0 ≤ ∑ k ∈ S, ‖inner ℂ x (b k)‖ * ‖inner ℂ (b k) y‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    simpa only [norm_mul] using hle
  have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private theorem inner_gramMatrixInvC_gramMatrixC {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ} {A : BallAtlas I M n}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {rV : ℕ}
    (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    {z : CoordinateSpace n} (hz : z ∈ Metric.ball 0 5)
    (v w : EuclideanSpace ℂ (Fin rV)) :
    inner ℂ (FrmV.gramMatrixInvC i z v) (FrmV.gramMatrixC i z w) = inner ℂ v w := by
  rw [← ContinuousLinearMap.adjoint_inner_left, FrmV.gramMatrixC_adjoint]
  have hcomp := congrArg (fun L : _ →L[ℂ] _ ↦ L v) (FrmV.gramMatrixC_comp_inv i hz)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun u ↦ inner ℂ u w) hcomp

section ParametrixTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I] {rW : ℕ}

private theorem integral_chartParam_trace_eq_sum (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) (hN : n < (d + d) * N)
    {μ : ℝ} (hμ : 1 ≤ μ) :
    ∑ c : Fin rV, ∫ ζ : CoordinateSpace n,
        ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            ((paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (y, (2 * π) • ζ)
              (EuclideanSpace.single c (1 : ℂ))) =
      ((2 * π) ^ n : ℝ)⁻¹ •
        ∑ l ∈ Finset.range (K + 1),
          ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
            ∫ ξ, ∑ c : Fin rV,
              inner ℂ (EuclideanSpace.single c (1 : ℂ))
                (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ))) := by
  set a := paramSymbolCutoff FrmV FrmW hD i N K hμ
  set B35 : Set (CoordinateSpace n) := Metric.closedBall 0 (35 / 10)
  set B2 : Set (CoordinateSpace n) := Metric.closedBall 0 2
  have hB2_fin : volume B2 < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨Ca, _, hCa⟩ := a.exists_bound_coefficient B35 (isCompact_closedBall _ _)
  have hbase_int : Integrable (fun ξ : CoordinateSpace n ↦
      (1 + ‖ξ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2)) := by
    have h := integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure (CoordinateSpace n))) (r := (((d + d) * N : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hN)
    simpa only [neg_div] using h
  have hcomp_c : ∀ c : Fin rV,
      ∫ ζ : CoordinateSpace n, ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) =
        ((2 * π) ^ n : ℝ)⁻¹ • ∫ ξ : CoordinateSpace n, ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ))) := fun c ↦ by
    have hc := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n)))
      (f := fun ξ : CoordinateSpace n ↦ ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
        inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ)))) (2 * π)
    rwa [finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos two_pi_pos n))] at hc
  simp_rw [hcomp_c, ← Finset.smul_sum]
  congr 1
  have hK2 : IsCompact B2 := isCompact_closedBall _ _
  obtain ⟨Mth, hMth⟩ := hK2.exists_bound_of_continuousOn
    (((A.contDiff_thetaLoc i).pow 2).continuous.norm.continuousOn)
  have hfub_rhs : ∀ c : Fin rV,
      Integrable (Function.uncurry fun ξ y : CoordinateSpace n ↦
        ((A.thetaLoc i y) ^ 2 : ℝ) • inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ))))
        (volume.prod volume) := fun c ↦ by
    have hcont_p : Continuous (Function.uncurry fun ξ y : CoordinateSpace n ↦
        ((A.thetaLoc i y) ^ 2 : ℝ) • inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ)))) :=
      (((A.contDiff_thetaLoc i).pow 2).continuous.comp continuous_snd).smul
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ _
          (EuclideanSpace.single c (1 : ℂ))).continuous.comp
          (a.contDiff_coefficient.continuous.comp (continuous_snd.prodMk continuous_fst))))
    have hdom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (max Mth 0 * Ca * (1 + ‖p.1‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2)) *
          (B2.indicator (fun _ ↦ (1 : ℝ)) p.2)) (volume.prod volume) :=
      (hbase_int.const_mul (max Mth 0 * Ca)).mul_prod
        ((integrableOn_const hB2_fin.ne).integrable_indicator
          Metric.isClosed_closedBall.measurableSet)
    refine hdom.mono' hcont_p.aestronglyMeasurable (ae_of_all _ fun ⟨ξ, y⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hy : y ∈ B2
    · rw [Set.indicator_of_mem hy, mul_one, norm_smul]
      have h1 : ‖(A.thetaLoc i y) ^ 2‖ ≤ max Mth 0 := by
        have := hMth y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)
      have h2 : ‖inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ)))‖ ≤
          Ca * (1 + ‖ξ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2) :=
        (norm_inner_le_norm _ _).trans (by
          rw [EuclideanSpace.orthonormal_single.1 c, one_mul]
          exact ((a.coefficient (y, ξ)).le_opNorm _).trans (by
            rw [EuclideanSpace.orthonormal_single.1 c, mul_one]
            exact hCa y (Metric.closedBall_subset_closedBall (by norm_num) hy) ξ))
      calc ‖(A.thetaLoc i y) ^ 2‖ * ‖inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ)))‖
          ≤ max Mth 0 * (Ca * (1 + ‖ξ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have h0 : A.thetaLoc i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_thetaLoc_subset i h)
      simp [h0]
  have hswap : ∀ c : Fin rV,
      ∫ ξ : CoordinateSpace n, ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ))) =
        ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          ∫ ξ, inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ))) := fun c ↦ by
    rw [MeasureTheory.integral_integral_swap (hfub_rhs c)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_smul _ _)
  simp_rw [hswap]
  have hbound_l : ∀ l : ℕ, ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ y ∈ B2, ∀ ξ : CoordinateSpace n,
        ‖paramSym FrmV FrmW D i N l (y, ξ, μ)‖ ≤
          Cl * (‖ξ‖ + μ) ^ (-(((d + d) * N + l : ℕ) : ℤ)) := fun l ↦ by
    obtain ⟨Cl, hCl0, hCl⟩ := exists_uniform_bound_cutoff_paramHomog Metric.isOpen_ball
      (bumpThree n) (bumpThree n).contDiff (bumpThree n).hasCompactSupport
      (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
          exact Metric.closedBall_subset_ball (by norm_num))
      (isParamHomog_paramSym FrmV FrmW hD i N l) [] []
    refine ⟨Cl, hCl0, fun y hy ξ ↦ ?_⟩
    have h1 := hCl hμ y ξ
    have hb1 : bumpThree n y = 1 := (bumpThree n).one_of_mem_closedBall (by
      rw [bumpThree_rIn]; exact Metric.closedBall_subset_closedBall (by norm_num) hy)
    simpa only [mixedDeriv_nil_nil, hb1, one_smul, List.length_nil, Nat.cast_zero, sub_zero]
      using h1
  have hint_lc_ξ : ∀ (l : ℕ) (c : Fin rV) (y : CoordinateSpace n), y ∈ B2 →
      Integrable (fun ξ : CoordinateSpace n ↦
        inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) := by
    intro l c y hy
    obtain ⟨Cl, _, hCl⟩ := hbound_l l
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
    have hcont : Continuous (fun ξ : CoordinateSpace n ↦
        inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) := by
      refine continuous_const.inner ((ContinuousLinearMap.apply ℂ _
        (EuclideanSpace.single c (1 : ℂ))).continuous.comp ?_)
      refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
      have hcd := (isParamHomog_paramSym FrmV FrmW hD i N l).1 y
        (Metric.closedBall_subset_ball (by norm_num) hy) ξ μ hμ_pos.le (Or.inr hμ_pos)
      have hmap : ContinuousAt (fun ξ' : CoordinateSpace n ↦ (y, ξ', μ)) ξ :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      exact ContinuousAt.comp (g := paramSym FrmV FrmW D i N l) hcd.continuousAt hmap
    have hdom :=
      (integrable_norm_add_zpow (n := n) (p := (d + d) * N + l) (by omega) hμ_pos).const_mul Cl
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [EuclideanSpace.orthonormal_single.1 c, one_mul]
    exact ((paramSym FrmV FrmW D i N l (y, ξ, μ)).le_opNorm _).trans (by
      rw [EuclideanSpace.orthonormal_single.1 c, mul_one]; exact hCl y hy ξ)
  have hint_l_y : ∀ (l : ℕ) (c : Fin rV), Integrable (fun y : CoordinateSpace n ↦
      ((A.thetaLoc i y) ^ 2 : ℝ) • ∫ ξ : CoordinateSpace n,
        inner ℂ (EuclideanSpace.single c (1 : ℂ))
          (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) := by
    intro l c
    obtain ⟨Cl, hCl0, hCl⟩ := hbound_l l
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
    have hcont_y : Continuous (fun y : CoordinateSpace n ↦
        ((A.thetaLoc i y) ^ 2 : ℝ) • ∫ ξ : CoordinateSpace n,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) := by
      refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
      by_cases hy₀ : y₀ ∈ Metric.ball (0 : CoordinateSpace n) (25 / 10)
      · have hdom : Integrable (fun ξ : CoordinateSpace n ↦
            Cl * (‖ξ‖ + μ) ^ (-(((d + d) * N + l : ℕ) : ℤ))) :=
          (integrable_norm_add_zpow (n := n) (p := (d + d) * N + l) (by omega) hμ_pos).const_mul Cl
        have hint_cont : ContinuousAt (fun y : CoordinateSpace n ↦
            ∫ ξ : CoordinateSpace n, ((A.thetaLoc i y) ^ 2 : ℝ) •
              inner ℂ (EuclideanSpace.single c (1 : ℂ))
                (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) y₀ := by
          refine continuousAt_of_dominated (bound := fun ξ ↦
            max Mth 0 * (Cl * (‖ξ‖ + μ) ^ (-(((d + d) * N + l : ℕ) : ℤ)))) ?_ ?_
            (hdom.const_mul _) ?_
          · filter_upwards [Metric.isOpen_ball.mem_nhds hy₀] with y _
            by_cases hy2 : y ∈ B2
            · exact ((hint_lc_ξ l c y hy2).smul ((A.thetaLoc i y) ^ 2 : ℝ)).aestronglyMeasurable
            · have h0 : A.thetaLoc i y = 0 :=
                image_eq_zero_of_notMem_tsupport fun h ↦ hy2 (A.tsupport_thetaLoc_subset i h)
              simp only [h0, zero_pow two_ne_zero, zero_smul]
              exact aestronglyMeasurable_const
          · filter_upwards [Metric.isOpen_ball.mem_nhds hy₀] with y _
            refine ae_of_all _ fun ξ ↦ ?_
            by_cases hy2 : y ∈ B2
            · rw [norm_smul]
              have h1 : ‖(A.thetaLoc i y) ^ 2‖ ≤ max Mth 0 := by
                have := hMth y hy2; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
                exact this.trans (le_max_left _ _)
              have h2 : ‖inner ℂ (EuclideanSpace.single c (1 : ℂ))
                  (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))‖ ≤
                  Cl * (‖ξ‖ + μ) ^ (-(((d + d) * N + l : ℕ) : ℤ)) :=
                (norm_inner_le_norm _ _).trans (by
                  rw [EuclideanSpace.orthonormal_single.1 c, one_mul]
                  exact ((paramSym FrmV FrmW D i N l (y, ξ, μ)).le_opNorm _).trans (by
                    rw [EuclideanSpace.orthonormal_single.1 c, mul_one]; exact hCl y hy2 ξ))
              exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
            · have h0 : A.thetaLoc i y = 0 :=
                image_eq_zero_of_notMem_tsupport fun h ↦ hy2 (A.tsupport_thetaLoc_subset i h)
              simp only [h0, zero_pow two_ne_zero, zero_smul, norm_zero]
              exact mul_nonneg (le_max_right _ _) (mul_nonneg hCl0 (by positivity))
          · refine ae_of_all _ fun ξ ↦ ?_
            have hcd := (isParamHomog_paramSym FrmV FrmW hD i N l).1 y₀
              (Metric.ball_subset_ball (by norm_num) hy₀) ξ μ hμ_pos.le (Or.inr hμ_pos)
            have hmap : ContinuousAt (fun y : CoordinateSpace n ↦ (y, ξ, μ)) y₀ :=
              continuousAt_id.prodMk continuousAt_const
            have hval : ContinuousAt (fun y ↦ paramSym FrmV FrmW D i N l (y, ξ, μ)
                (EuclideanSpace.single c (1 : ℂ))) y₀ :=
              (ContinuousLinearMap.apply ℂ _ _).continuous.continuousAt.comp
                (ContinuousAt.comp (g := paramSym FrmV FrmW D i N l)
                  hcd.continuousAt hmap)
            exact (((A.contDiff_thetaLoc i).pow 2).continuous.continuousAt).smul
              (continuousAt_const.inner hval)
        exact hint_cont.congr (Filter.Eventually.of_forall fun y ↦ integral_smul _ _)
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        have hnot : y₀ ∉ tsupport (A.thetaLoc i) := fun h ↦
          hy₀ (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with y hy
        simp [hy]
    have hcs_y : HasCompactSupport (fun y : CoordinateSpace n ↦
        ((A.thetaLoc i y) ^ 2 : ℝ) • ∫ ξ : CoordinateSpace n,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) :=
      hK2.of_isClosed_subset isClosed_closure
        (closure_minimal (fun y hy ↦ by
          by_contra hnot; apply hy
          have h0 : A.thetaLoc i y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hnot (A.tsupport_thetaLoc_subset i h)
          simp [h0]) Metric.isClosed_closedBall)
    exact hcont_y.integrable_of_hasCompactSupport hcs_y
  have hstep_c : ∀ c : Fin rV,
      ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          ∫ ξ, inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, ξ) (EuclideanSpace.single c (1 : ℂ))) =
        ∑ l ∈ Finset.range (K + 1), ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          ∫ ξ, inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ))) := fun c ↦ by
    rw [← integral_finsetSum _ fun l _ ↦ hint_l_y l c]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ B2
    · rw [← Finset.smul_sum, ← integral_finsetSum _ fun l _ ↦ hint_lc_ξ l c y hy]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [a]
      have hb1 : bumpThree n y = 1 := (bumpThree n).one_of_mem_closedBall (by
        rw [bumpThree_rIn]; exact Metric.closedBall_subset_closedBall (by norm_num) hy)
      rw [coefficient_paramSymbolCutoff, hb1, one_smul, FunLike.coe_sum,
        Finset.sum_apply, inner_sum]
    · have h0 : A.thetaLoc i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_thetaLoc_subset i h)
      simp [h0]
  simp_rw [hstep_c]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← integral_finsetSum _ fun c _ ↦ hint_l_y l c]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ B2
  · rw [← Finset.smul_sum, ← integral_finsetSum _ fun c _ ↦ hint_lc_ξ l c y hy]
  · have h0 : A.thetaLoc i y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_thetaLoc_subset i h)
    simp [h0]

/-- **Rank-1 Parseval trace formula** for a single chart parametrix `chartParamSec i`. -/
theorem hasSum_inner_chartParamSec (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) (hN : n < (d + d) * N)
    {μ : ℝ} (hμ : 1 ≤ μ)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (he : ∀ k, toBundleL2 FrmV (e k) = b k) :
    HasSum
      (fun k : κ ↦ inner ℂ (b k) (toBundleL2 FrmV (chartParamSec FrmV FrmW hD i N K hμ (e k))))
      (((2 * π) ^ n : ℝ)⁻¹ •
        ∑ l ∈ Finset.range (K + 1),
          ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
            ∫ ξ, ∑ c : Fin rV,
              inner ℂ (EuclideanSpace.single c (1 : ℂ))
                (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) := by
  set a := paramSymbolCutoff FrmV FrmW hD i N K hμ
  set B35 : Set (CoordinateSpace n) := Metric.closedBall 0 (35 / 10)
  set B2 : Set (CoordinateSpace n) := Metric.closedBall 0 2
  have hB35_fin : volume B35 < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hB2_fin : volume B2 < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  -- Construct the rank-1 test sections `phi1 ζ c` and `phi2 ζ c`.
  have hphi1_cd : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦
        𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) := by
    intro ζ c
    have hco : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ a.coefficient (y, (2 * π) • ζ)) :=
      a.contDiff_coefficient.comp (contDiff_id.prodMk contDiff_const)
    have hev : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦
        a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) :=
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin rV))
        (EuclideanSpace.single c (1 : ℂ))).restrictScalars ℝ).contDiff.comp hco
    have heq : (fun y : CoordinateSpace n ↦
        𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) =
        fun y ↦ (𝐞 ⟪ζ, y⟫ : ℂ) •
          a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ)) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (fourierChar_contDiff ζ).smul hev
  have hphi1_supp : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      tsupport (fun y : CoordinateSpace n ↦
        𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) ⊆ B35 :=
    fun ζ c ↦ by
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      by_contra hnot
      apply hy
      simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hnot]
  have hphi1_cs : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      HasCompactSupport (fun y : CoordinateSpace n ↦
        𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) := fun ζ c ↦
    (isCompact_closedBall (0 : CoordinateSpace n) (35 / 10)).of_isClosed_subset isClosed_closure
      (hphi1_supp ζ c)
  let phi1 : CoordinateSpace n → Fin rV → ComplexSection I F V := fun ζ c ↦
    FrmV.complexSectionOfLocal i
      (fun y ↦ 𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ)))
      (hphi1_cd ζ c) (hphi1_cs ζ c)
      ((hphi1_supp ζ c).trans (Metric.closedBall_subset_ball (by norm_num)))
  have hphi2_cd : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦
        (A.thetaLoc i z) ^ 2 • 𝐞 ⟪z, ζ⟫ •
          FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ))) := by
    intro ζ c
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
    · have h1 : ContDiffAt ℝ ∞ (fun z ↦ (A.thetaLoc i z) ^ 2) z :=
        ((A.contDiff_thetaLoc i).pow 2).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z : CoordinateSpace n ↦ (𝐞 ⟪z, ζ⟫ : ℂ)) z := by
        have heq : (fun z : CoordinateSpace n ↦ (𝐞 ⟪z, ζ⟫ : ℂ)) =
            fun z ↦ (𝐞 ⟪ζ, z⟫ : ℂ) := funext fun z ↦ by rw [real_inner_comm]
        rw [heq]; exact (fourierChar_contDiff ζ).contDiffAt
      have h3 : ContDiffAt ℝ ∞ (fun z ↦ FrmV.gramMatrixInvC i z
          (EuclideanSpace.single c (1 : ℂ))) z :=
        (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin rV))
          (EuclideanSpace.single c (1 : ℂ))).restrictScalars ℝ).contDiff.contDiffAt.comp z
            ((FrmV.contDiffOn_gramMatrixInvC i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)))
      exact h1.smul (h2.smul h3)
    · refine contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin rV))) |>.congr_of_eventuallyEq ?_
      have hnot : z ∉ tsupport (A.thetaLoc i) := fun h ↦
        hz (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
      simp [hw]
  have hphi2_supp : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      tsupport (fun z : CoordinateSpace n ↦
        (A.thetaLoc i z) ^ 2 • 𝐞 ⟪z, ζ⟫ •
          FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ))) ⊆ B2 := fun ζ c ↦ by
    refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    apply hz
    have h0 : A.thetaLoc i z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (A.tsupport_thetaLoc_subset i h)
    simp [h0]
  have hphi2_cs : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      HasCompactSupport (fun z : CoordinateSpace n ↦
        (A.thetaLoc i z) ^ 2 • 𝐞 ⟪z, ζ⟫ •
          FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ))) := fun ζ c ↦
    (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
      (hphi2_supp ζ c)
  let phi2 : CoordinateSpace n → Fin rV → ComplexSection I F V := fun ζ c ↦
    FrmV.complexSectionOfLocal i
      (fun z ↦ (A.thetaLoc i z) ^ 2 • 𝐞 ⟪z, ζ⟫ •
        FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ)))
      (hphi2_cd ζ c) (hphi2_cs ζ c)
      ((hphi2_supp ζ c).trans (Metric.closedBall_subset_ball (by norm_num)))
  -- Compute `⟪phi2 ζ c, b k⟫`, `⟪b k, phi1 ζ c⟫`, and `⟪phi2 ζ c, phi1 ζ c⟫`.
  have hinner2 : ∀ (ζ : CoordinateSpace n) (c : Fin rV) (k : κ),
      inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) =
        inner ℂ (EuclideanSpace.single c (1 : ℂ)) (𝓕 (chartInputSchwartz FrmV i (e k)) ζ) := by
    intro ζ c k
    rw [← he k, inner_toBundleL2_eq_complexInner, FrmV.complexInner_complexSectionOfLocal,
      SchwartzMap.fourier_coe, Real.fourier_eq']
    have hint_u : Integrable (fun z : CoordinateSpace n ↦
        Complex.exp (↑(-2 * π * ⟪z, ζ⟫) * Complex.I) • chartInputSchwartz FrmV i (e k) z) := by
      have h1 := (Real.fourierIntegral_convergent_iff ζ).2
        ((contDiff_chartInput FrmV i (e k)).continuous.integrable_of_hasCompactSupport
          (μ := (volume : Measure (CoordinateSpace n)))
          (hasCompactSupport_chartInput FrmV i (e k)))
      refine h1.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, chartInputSchwartz_apply]
      congr 2; push_cast; ring
    rw [← innerSL_apply_apply (𝕜 := ℂ), ← ContinuousLinearMap.integral_comp_comm _ hint_u]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, chartInputSchwartz_apply, chartInput_eq_sq_smul]
    by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
    · rw [← Complex.coe_smul, inner_smul_left, Circle.smul_def, inner_smul_left,
        inner_gramMatrixInvC_gramMatrixC FrmV i hz, inner_smul_right,
        ← Complex.coe_smul, inner_smul_right]
      simp only [Complex.conj_ofReal, Real.fourierChar_apply, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (((2 * π * ⟪z, ζ⟫ : ℝ) : ℂ) * Complex.I) =
          ((-2 * π * ⟪z, ζ⟫ : ℝ) : ℂ) * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj]; ring
    · have h0 : A.thetaLoc i z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
      simp [h0]
  have hinner1 : ∀ (ζ : CoordinateSpace n) (c : Fin rV) (k : κ),
      inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c)) =
        ∫ y, inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
          (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) := by
    intro ζ c k
    rw [← inner_conj_symm, ← he k, inner_toBundleL2_eq_complexInner,
      FrmV.complexInner_complexSectionOfLocal, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ inner_conj_symm _ _)
  have hinner12 : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (toBundleL2 FrmV (phi1 ζ c)) =
        ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))) := by
    intro ζ c
    rw [inner_toBundleL2_eq_complexInner, FrmV.complexInner_complexSectionOfLocal]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [phi1]
    rw [FrmV.localComplex_complexSectionOfLocal_self]
    by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
    · rw [← Complex.coe_smul, inner_smul_left, Circle.smul_def, inner_smul_left, Circle.smul_def,
        ContinuousLinearMap.map_smul, inner_smul_right,
        inner_gramMatrixInvC_gramMatrixC FrmV i hy]
      have hphase : starRingEnd ℂ (𝐞 ⟪y, ζ⟫ : ℂ) * (𝐞 ⟪ζ, y⟫ : ℂ) = 1 := by
        rw [real_inner_comm y ζ, Real.fourierChar_apply, ← Complex.exp_conj, ← Complex.exp_add]
        have hsum0 : starRingEnd ℂ (((2 * π * ⟪y, ζ⟫ : ℝ) : ℂ) * Complex.I) +
            ((2 * π * ⟪y, ζ⟫ : ℝ) : ℂ) * Complex.I = 0 := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [hsum0, Complex.exp_zero]
      rw [Complex.real_smul, Complex.conj_ofReal]
      calc (((A.thetaLoc i y) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (𝐞 ⟪y, ζ⟫ : ℂ) *
              ((𝐞 ⟪ζ, y⟫ : ℂ) * inner ℂ (EuclideanSpace.single c (1 : ℂ))
                (a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ)))))
          = (((A.thetaLoc i y) ^ 2 : ℝ) : ℂ) *
              ((starRingEnd ℂ (𝐞 ⟪y, ζ⟫ : ℂ) * (𝐞 ⟪ζ, y⟫ : ℂ)) *
                inner ℂ (EuclideanSpace.single c (1 : ℂ))
                  (a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ)))) := by ring
        _ = _ := by rw [hphase, one_mul]
    · have h0 : A.thetaLoc i y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hy (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
      simp [h0]
  -- Continuity of `ζ ↦ ⟪phi2 ζ c, b k⟫ * ⟪b k, phi1 ζ c⟫`.
  have hF_cont : ∀ (c : Fin rV) (k : κ), Continuous (fun ζ : CoordinateSpace n ↦
      inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
        inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))) := fun c k ↦ by
    have h1 : Continuous (fun ζ : CoordinateSpace n ↦
        inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k)) := by
      simp_rw [hinner2 _ c k]
      exact continuous_const.inner (𝓕 (chartInputSchwartz FrmV i (e k))).continuous
    have h2 : Continuous (fun ζ : CoordinateSpace n ↦
        inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))) := by
      simp_rw [hinner1 _ c k]
      refine continuous_iff_continuousAt.2 fun ζ₀ ↦ ?_
      have hcont_xy : Continuous (fun p : CoordinateSpace n × CoordinateSpace n ↦
          inner ℂ (FrmV.gramMatrixC i p.2 (FrmV.localComplex (e k) i p.2))
            (𝐞 ⟪p.1, p.2⟫ • a.coefficient (p.2, (2 * π) • p.1)
              (EuclideanSpace.single c (1 : ℂ)))) := by
        refine continuous_iff_continuousAt.2 fun ⟨ζ, y⟩ ↦ ?_
        by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
        · have hleft : ContinuousAt (fun p : CoordinateSpace n × CoordinateSpace n ↦
              FrmV.gramMatrixC i p.2 (FrmV.localComplex (e k) i p.2)) (ζ, y) :=
            (((FrmV.contDiffOn_gramMatrixC i).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd).clm_apply
              (((contDiffOn_localComplex FrmV (e k) i).contDiffAt
                (Metric.isOpen_ball.mem_nhds hy)).continuousAt.comp continuousAt_snd)
          have hphase : ContinuousAt (fun p : CoordinateSpace n × CoordinateSpace n ↦
              (𝐞 ⟪p.1, p.2⟫ : ℂ)) (ζ, y) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_fst.inner continuous_snd))).mul
                continuous_const)).continuousAt.congr
              (Filter.Eventually.of_forall fun p ↦ (Real.fourierChar_apply _).symm)
          have ha_c : ContinuousAt (fun p : CoordinateSpace n × CoordinateSpace n ↦
              a.coefficient (p.2, (2 * π) • p.1) (EuclideanSpace.single c (1 : ℂ))) (ζ, y) :=
            ((ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single c (1 : ℂ))).continuous.comp
              (a.contDiff_coefficient.continuous.comp
                (continuous_snd.prodMk (continuous_fst.const_smul (2 * π))))).continuousAt
          exact hleft.inner (hphase.smul ha_c)
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          have hy' : y ∈ B35ᶜ := fun h ↦ hy (Metric.closedBall_subset_ball (by norm_num) h)
          filter_upwards [(isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl).mem_nhds
            ⟨trivial, hy'⟩] with p hp
          simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hp.2]
      have hK1 : IsCompact (Metric.closedBall ζ₀ 1 ×ˢ B35) :=
        (isCompact_closedBall ζ₀ 1).prod (isCompact_closedBall _ _)
      obtain ⟨M, hM⟩ := hK1.exists_bound_of_continuousOn hcont_xy.continuousOn
      have hdom : Integrable (B35.indicator fun _ : CoordinateSpace n ↦ max M 0) :=
        (integrableOn_const hB35_fin.ne).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      refine continuousAt_of_dominated
        (bound := B35.indicator fun _ : CoordinateSpace n ↦ max M 0) ?_ ?_ hdom ?_
      · exact Filter.Eventually.of_forall fun ζ ↦
          (hcont_xy.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds ζ₀ zero_lt_one] with ζ hζ
        refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ B35
        · rw [Set.indicator_of_mem hy]; exact (hM (ζ, y) ⟨hζ, hy⟩).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hy]
          simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hy]
      · exact ae_of_all _ fun y ↦
          (hcont_xy.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact h1.mul h2
  -- Bounds on `‖phi1 ζ c‖` and `‖phi2 ζ c‖` for dominated convergence in `ζ`.
  obtain ⟨CL2, hCL2_nn, hCL2⟩ := norm_toBundleL2_complexSectionOfLocal_le FrmV i
  obtain ⟨Ca, hCa_nn, hCa⟩ := a.exists_bound_coefficient B35 (isCompact_closedBall _ _)
  have hbase_int : Integrable (fun ξ : CoordinateSpace n ↦
      (1 + ‖ξ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2)) := by
    have h := integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure (CoordinateSpace n))) (r := (((d + d) * N : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hN)
    simpa only [neg_div] using h
  have hphi1_norm : ∀ (ζ : CoordinateSpace n) (c : Fin rV),
      ‖toBundleL2 FrmV (phi1 ζ c)‖ ≤
        Real.sqrt (CL2 * (volume B35).toReal) * Ca *
          (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2) := fun ζ c ↦ by
    have hsq := hCL2 _ (hphi1_cd ζ c) (hphi1_cs ζ c) (hphi1_supp ζ c)
    have hint_u : IntegrableOn (fun y ↦ ‖𝐞 ⟪ζ, y⟫ •
        a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))‖ ^ 2) B35 :=
      ((hphi1_cd ζ c).continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    set Mζ : ℝ := Ca * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2)
    have hMζ_nn : 0 ≤ Mζ := mul_nonneg hCa_nn (by positivity)
    have hpt : ∀ y ∈ B35, ‖𝐞 ⟪ζ, y⟫ •
        a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))‖ ^ 2 ≤ Mζ ^ 2 := by
      intro y hy
      rw [Circle.norm_smul]
      have h1 : ‖a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))‖ ≤ Mζ :=
        ((a.coefficient (y, (2 * π) • ζ)).le_opNorm _).trans (by
          rw [EuclideanSpace.orthonormal_single.1 c, mul_one]
          exact hCa y hy ((2 * π) • ζ))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hint_le : ∫ y in B35, ‖𝐞 ⟪ζ, y⟫ •
          a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))‖ ^ 2 ≤
        (volume B35).toReal * Mζ ^ 2 := by
      calc ∫ y in B35, ‖𝐞 ⟪ζ, y⟫ •
              a.coefficient (y, (2 * π) • ζ) (EuclideanSpace.single c (1 : ℂ))‖ ^ 2
          ≤ ∫ _y in B35, Mζ ^ 2 :=
            setIntegral_mono_on hint_u (integrableOn_const hB35_fin.ne)
              Metric.isClosed_closedBall.measurableSet hpt
        _ = (volume B35).toReal * Mζ ^ 2 := by simp [Measure.real]
    have hsq2 : ‖toBundleL2 FrmV (phi1 ζ c)‖ ^ 2 ≤
        (Real.sqrt (CL2 * (volume B35).toReal) * Mζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hCL2_nn ENNReal.toReal_nonneg), mul_assoc]
      exact hsq.trans (mul_le_mul_of_nonneg_left hint_le hCL2_nn)
    have hnn : 0 ≤ Real.sqrt (CL2 * (volume B35).toReal) * Mζ :=
      mul_nonneg (Real.sqrt_nonneg _) hMζ_nn
    have hfin := Real.sqrt_le_sqrt hsq2
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] at hfin
    simpa only [Mζ, mul_assoc] using hfin
  have hphi2_norm : ∀ c : Fin rV, ∃ C2 : ℝ, 0 ≤ C2 ∧
      ∀ ζ : CoordinateSpace n, ‖toBundleL2 FrmV (phi2 ζ c)‖ ≤ C2 := fun c ↦ by
    set I2 := ∫ z in B35,
      ‖(A.thetaLoc i z) ^ 2 • FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ))‖ ^ 2
    refine ⟨Real.sqrt (CL2 * I2), Real.sqrt_nonneg _, fun ζ ↦ ?_⟩
    have hsq := hCL2 _ (hphi2_cd ζ c) (hphi2_cs ζ c)
      ((hphi2_supp ζ c).trans (Metric.closedBall_subset_closedBall (by norm_num)))
    have heq_int : ∫ z in B35, ‖(A.thetaLoc i z) ^ 2 • 𝐞 ⟪z, ζ⟫ •
        FrmV.gramMatrixInvC i z (EuclideanSpace.single c (1 : ℂ))‖ ^ 2 = I2 := by
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z _ ↦ ?_
      rw [norm_smul, Circle.norm_smul, ← norm_smul]
    rw [heq_int] at hsq
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  -- Apply dominated convergence for series (`hasSum_integral_of_dominated_convergence`).
  have hhasSum_c : ∀ c : Fin rV,
      HasSum
        (fun k : κ ↦ ∫ ζ : CoordinateSpace n,
          inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) * inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c)))
        (∫ ζ : CoordinateSpace n,
          inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (toBundleL2 FrmV (phi1 ζ c))) := fun c ↦ by
    obtain ⟨C2, hC2_nn, hC2⟩ := hphi2_norm c
    have hint_dom : Integrable (fun ζ : CoordinateSpace n ↦
        C2 * (Real.sqrt (CL2 * (volume B35).toReal) * Ca *
          (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2))) :=
      ((hbase_int.comp_smul two_pi_pos.ne').const_mul
        (Real.sqrt (CL2 * (volume B35).toReal) * Ca)).const_mul C2
    have htsum_m : Measurable (fun ζ : CoordinateSpace n ↦
        ∑' k : κ, ENNReal.ofReal ‖inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
          inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))‖) := by
      simp_rw [tsum_eq_iSup_sum]
      exact .iSup fun s ↦ s.measurable_fun_sum fun k _ ↦
        (hF_cont c k).norm.measurable.ennreal_ofReal
    have hmeas_sum : AEStronglyMeasurable (fun ζ : CoordinateSpace n ↦
        ∑' k : κ, ‖inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
          inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))‖) volume :=
      (Measurable.ennreal_toReal htsum_m).aestronglyMeasurable.congr (ae_of_all _ fun ζ ↦ by
        dsimp only
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
          (tsum_norm_inner_mul_inner_le b _ _).1,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)])
    refine hasSum_integral_of_dominated_convergence
      (bound := fun k ζ ↦ ‖inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
        inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))‖)
      (fun k ↦ (hF_cont c k).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
      (ae_of_all _ fun ζ ↦ (tsum_norm_inner_mul_inner_le b _ _).1)
      (hint_dom.mono' hmeas_sum (ae_of_all _ fun ζ ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
        exact (tsum_norm_inner_mul_inner_le b _ _).2.trans
          (mul_le_mul (hC2 ζ) (hphi1_norm ζ c) (norm_nonneg _) hC2_nn)))
      (ae_of_all _ fun ζ ↦ b.hasSum_inner_mul_inner _ _)
  have hsum_all := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ (Finset.univ : Finset (Fin rV))) ↦
    hhasSum_c c
  -- Identify LHS term for each `k : κ`.
  have hlhs_k : ∀ k : κ,
      ∑ c : Fin rV, ∫ ζ : CoordinateSpace n,
          inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) * inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c)) =
        inner ℂ (b k) (toBundleL2 FrmV (chartParamSec FrmV FrmW hD i N K hμ (e k))) := fun k ↦ by
    set uk := chartInputSchwartz FrmV i (e k)
    have hint_c : ∀ c : Fin rV, Integrable (fun ζ : CoordinateSpace n ↦
        inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
          inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c))) := fun c ↦ by
      obtain ⟨C2, hC2_nn, hC2⟩ := hphi2_norm c
      have hdom : Integrable (fun ζ : CoordinateSpace n ↦
          C2 * (Real.sqrt (CL2 * (volume B35).toReal) * Ca *
            (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2))) :=
        ((hbase_int.comp_smul two_pi_pos.ne').const_mul _).const_mul _
      refine hdom.mono' (hF_cont c k).aestronglyMeasurable (ae_of_all _ fun ζ ↦ ?_)
      rw [norm_mul]
      exact (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (by
          rw [b.orthonormal.1 k, mul_one, one_mul]
          exact mul_le_mul (hC2 ζ) (hphi1_norm ζ c) (norm_nonneg _) hC2_nn)
    rw [← integral_finsetSum _ fun c _ ↦ hint_c c]
    have hsum_in : ∀ ζ : CoordinateSpace n,
        ∑ c : Fin rV, inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
            inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c)) =
          ∫ y, inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
            (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ)) := fun ζ ↦ by
      have hint_y : ∀ c : Fin rV, Integrable (fun y : CoordinateSpace n ↦
          inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
            (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ)
              (inner ℂ (EuclideanSpace.single c (1 : ℂ)) (𝓕 uk ζ) •
                EuclideanSpace.single c (1 : ℂ)))) := fun c ↦ by
        have hcont : Continuous (fun y : CoordinateSpace n ↦
            inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
              (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ)
                (inner ℂ (EuclideanSpace.single c (1 : ℂ)) (𝓕 uk ζ) •
                  EuclideanSpace.single c (1 : ℂ)))) := by
          refine continuous_iff_continuousAt.2 fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
          · exact (((FrmV.contDiffOn_gramMatrixC i).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds hy)).clm_apply
                ((contDiffOn_localComplex FrmV (e k) i).contDiffAt
                  (Metric.isOpen_ball.mem_nhds hy)).continuousAt).inner
              ((fourierChar_contDiff ζ).continuous.continuousAt.smul
                ((ContinuousLinearMap.apply ℂ _ _).continuous.comp
                  (a.contDiff_coefficient.continuous.comp
                    (continuous_id.prodMk continuous_const))).continuousAt)
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            have hy' : y ∈ B35ᶜ := fun h ↦ hy (Metric.closedBall_subset_ball (by norm_num) h)
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with w hw
            simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hw]
        have hcs : HasCompactSupport (fun y : CoordinateSpace n ↦
            inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
              (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ)
                (inner ℂ (EuclideanSpace.single c (1 : ℂ)) (𝓕 uk ζ) •
                  EuclideanSpace.single c (1 : ℂ)))) :=
          (isCompact_closedBall (0 : CoordinateSpace n) (35 / 10)).of_isClosed_subset
            isClosed_closure (closure_minimal (fun y hy ↦ by
              by_contra hnot; apply hy
              simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hnot])
              Metric.isClosed_closedBall)
        exact hcont.integrable_of_hasCompactSupport hcs
      have hrew : ∀ c : Fin rV,
          inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (b k) *
              inner ℂ (b k) (toBundleL2 FrmV (phi1 ζ c)) =
            ∫ y, inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
              (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ)
                (inner ℂ (EuclideanSpace.single c (1 : ℂ)) (𝓕 uk ζ) •
                  EuclideanSpace.single c (1 : ℂ))) := fun c ↦ by
        rw [hinner2, hinner1, ← smul_eq_mul, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [uk]
        rw [map_smul, smul_comm (𝐞 ⟪ζ, y⟫), inner_smul_right, smul_eq_mul]
      simp_rw [hrew, ← integral_finsetSum _ fun c _ ↦ hint_y c]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← inner_sum, ← Finset.smul_sum, ← map_sum, sum_inner_single_smul]
    simp_rw [hsum_in]
    have hfub : Integrable (Function.uncurry fun ζ y : CoordinateSpace n ↦
        inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
          (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ))) (volume.prod volume) := by
      have hcont_p : Continuous (Function.uncurry fun ζ y : CoordinateSpace n ↦
          inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
            (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ))) := by
        refine continuous_iff_continuousAt.2 fun ⟨ζ, y⟩ ↦ ?_
        by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
        · have ha_at : ContinuousAt (fun p : CoordinateSpace n × CoordinateSpace n ↦
              a.coefficient (p.2, (2 * π) • p.1)) (ζ, y) :=
            (a.contDiff_coefficient.continuous.comp
              (continuous_snd.prodMk (continuous_fst.const_smul (2 * π)))).continuousAt
          exact (((FrmV.contDiffOn_gramMatrixC i).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd |>.clm_apply
              (((contDiffOn_localComplex FrmV (e k) i).contDiffAt
                (Metric.isOpen_ball.mem_nhds hy)).continuousAt.comp continuousAt_snd)).inner
            (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_fst.inner continuous_snd))).mul
                continuous_const)).continuousAt.congr
              (Filter.Eventually.of_forall fun p ↦ (Real.fourierChar_apply _).symm)).smul
              (ha_at.clm_apply ((𝓕 uk).continuous.comp continuous_fst).continuousAt))
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          have hy' : y ∈ B35ᶜ := fun h ↦ hy (Metric.closedBall_subset_ball (by norm_num) h)
          filter_upwards [(isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl).mem_nhds
            ⟨trivial, hy'⟩] with p hp
          simp [Function.uncurry, a,
            paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hp.2]
      have hK35 : IsCompact B35 := isCompact_closedBall _ _
      obtain ⟨Mek, hMek⟩ := hK35.exists_bound_of_continuousOn
        ((((FrmV.contDiffOn_gramMatrixC i).continuousOn.mono
          (Metric.closedBall_subset_ball (by norm_num))).clm_apply
          ((contDiffOn_localComplex FrmV (e k) i).continuousOn.mono
            (Metric.closedBall_subset_ball (by norm_num)))).norm)
      have hint_dom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
          (max Mek 0 * Ca * ‖𝓕 uk p.1‖) * (B35.indicator (fun _ ↦ (1 : ℝ)) p.2))
          (volume.prod volume) :=
        (((𝓕 uk).integrable.norm.const_mul (max Mek 0 * Ca)).mul_prod
          ((integrableOn_const hB35_fin.ne).integrable_indicator
            Metric.isClosed_closedBall.measurableSet))
      refine hint_dom.mono' hcont_p.aestronglyMeasurable (ae_of_all _ fun ⟨ζ, y⟩ ↦ ?_)
      dsimp only [Function.uncurry]
      by_cases hy : y ∈ B35
      · rw [Set.indicator_of_mem hy, mul_one]
        have h1 : ‖FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y)‖ ≤ max Mek 0 := by
          have := hMek y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        have h2 : ‖a.coefficient (y, (2 * π) • ζ)‖ ≤ Ca := by
          have hca := hCa y hy ((2 * π) • ζ)
          have hle1 : (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (-(((d + d) * N : ℕ) : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖(2 * π) • ζ‖])
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by norm_num))
          nlinarith
        calc ‖inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
                (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ))‖
            ≤ ‖FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y)‖ *
                ‖𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ)‖ := norm_inner_le_norm _ _
          _ ≤ max Mek 0 * (Ca * ‖𝓕 uk ζ‖) := by
              rw [Circle.norm_smul]
              exact mul_le_mul h1 (((a.coefficient (y, (2 * π) • ζ)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _)
          _ = max Mek 0 * Ca * ‖𝓕 uk ζ‖ := by ring
      · rw [Set.indicator_of_notMem hy, mul_zero]
        simp [a, paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hy]
    rw [MeasureTheory.integral_integral_swap hfub]
    have hpull : ∀ y : CoordinateSpace n,
        ∫ ζ, inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
            (𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ)) =
          inner ℂ (FrmV.gramMatrixC i y (FrmV.localComplex (e k) i y))
            (chartParamLocal FrmV FrmW hD i N K hμ (e k) y) := fun y ↦ by
      obtain ⟨Cy, _, hCy⟩ := a.exists_bound_coefficient {y} isCompact_singleton
      have hint_q : Integrable (fun ζ : CoordinateSpace n ↦
          𝐞 ⟪ζ, y⟫ • a.coefficient (y, (2 * π) • ζ) (𝓕 uk ζ)) :=
        integrable_quantizeSchwartzValue_integrand
          (a.contDiff_coefficient.continuous.comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (hCy y rfl) (𝓕 uk)
      rw [chartParamLocal_def, quantizeSchwartzValue_def, ← innerSL_apply_apply (𝕜 := ℂ),
        ← ContinuousLinearMap.integral_comp_comm _ hint_q]
      rfl
    simp_rw [hpull]
    rw [← inner_conj_symm, ← he k, chartParamSec_def, inner_toBundleL2_eq_complexInner,
      FrmV.complexInner_complexSectionOfLocal, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (inner_conj_symm _ _).symm)
  have hrhs : ∑ c : Fin rV, ∫ ζ : CoordinateSpace n,
        inner ℂ (toBundleL2 FrmV (phi2 ζ c)) (toBundleL2 FrmV (phi1 ζ c)) =
      ((2 * π) ^ n : ℝ)⁻¹ •
        ∑ l ∈ Finset.range (K + 1),
          ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
            ∫ ξ, ∑ c : Fin rV,
              inner ℂ (EuclideanSpace.single c (1 : ℂ))
                (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ))) := by
    simp_rw [hinner12]
    exact integral_chartParam_trace_eq_sum FrmV FrmW hD i N K hN hμ
  simpa only [hlhs_k, hrhs] using hsum_all

/-- **Global parametrix trace asymptotic expansion**:
`μ^{2dN} Tr(P(μ)) = ∑_{l=0}^n μ^{n - l} a_l + O(μ⁻¹)` with `a_l = 0` for all `Odd l`. -/
theorem exists_globalParamSec_trace_asymptotic (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) (hN : n < (d + d) * N) (hK : n ≤ K)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (he : ∀ k, toBundleL2 FrmV (e k) = b k) :
    ∃ (a : Fin (n + 1) → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ l : Fin (n + 1), Odd l.1 → a l = 0) ∧
      ∀ {μ : ℝ} (hμ : 1 ≤ μ),
        Summable (fun k : κ ↦
          inner ℂ (b k) (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k)))) ∧
        ‖(((μ ^ ((d + d) * N) : ℝ) : ℂ) *
            ∑' k : κ, inner ℂ (b k) (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k)))) -
          ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ ≤ C * μ⁻¹ := by
  let coeff : Fin A.card → ℕ → ℂ := fun i l ↦
    ((2 * π) ^ n : ℝ)⁻¹ •
      ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
        ∫ η : CoordinateSpace n, ∑ c : Fin rV,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ)))
  have hcoeff_odd : ∀ (i : Fin A.card) (l : ℕ), Odd l → coeff i l = 0 := fun i l hl ↦ by
    dsimp only [coeff]
    suffices h0 : ∀ y : CoordinateSpace n,
        ((A.thetaLoc i y) ^ 2 : ℝ) • ∫ η : CoordinateSpace n, ∑ c : Fin rV,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ))) = 0 by
      simp only [h0, integral_zero, smul_zero]
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) 2
    · have hneg : ∫ η : CoordinateSpace n, ∑ c : Fin rV,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ))) = 0 := by
        set Iη := ∫ η : CoordinateSpace n, ∑ c : Fin rV,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ)))
        have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n)))
          (f := fun η : CoordinateSpace n ↦ ∑ c : Fin rV,
            inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ)))) (-1 : ℝ)
        rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
          one_smul] at hcomp
        have heq_neg : ∫ η : CoordinateSpace n, ∑ c : Fin rV,
            inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (paramSym FrmV FrmW D i N l (y, (-1 : ℝ) • η, 1)
                (EuclideanSpace.single c (1 : ℂ))) = -Iη := by
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
          dsimp only
          rw [neg_one_smul, paramSym_neg FrmV FrmW D i N l y η 1,
            hl.neg_one_pow, neg_one_smul]
          simp [Finset.sum_neg_distrib]
        have hI : -Iη = Iη := heq_neg.symm.trans hcomp
        have h2 : (2 : ℂ) * Iη = 0 := by linear_combination -hI
        exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
      rw [hneg, smul_zero]
    · have h0 : A.thetaLoc i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_thetaLoc_subset i h)
      simp [h0]
  have hscale : ∀ (i : Fin A.card) (l : ℕ) {μ : ℝ} (hμ : 1 ≤ μ),
      (((2 * π) ^ n : ℝ)⁻¹ •
        ∫ y, ((A.thetaLoc i y) ^ 2 : ℝ) •
          ∫ ξ, ∑ c : Fin rV,
            inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) =
      (μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • coeff i l := by
    intro i l μ hμ
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
    dsimp only [coeff]
    rw [smul_comm _ (((2 * π) ^ n : ℝ)⁻¹)]
    congr 1
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) 2
    · rw [smul_comm _ ((A.thetaLoc i y) ^ 2 : ℝ)]
      congr 1
      have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n)))
        (f := fun ξ : CoordinateSpace n ↦ ∑ c : Fin rV,
          inner ℂ (EuclideanSpace.single c (1 : ℂ))
            (paramSym FrmV FrmW D i N l (y, ξ, μ) (EuclideanSpace.single c (1 : ℂ)))) μ
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hμ_pos n))] at hcomp
      have hlhs : ∫ η : CoordinateSpace n, ∑ c : Fin rV,
            inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (paramSym FrmV FrmW D i N l (y, μ • η, μ) (EuclideanSpace.single c (1 : ℂ))) =
          (μ ^ (-(((d + d) * N + l : ℕ) : ℤ)) : ℝ) • ∫ η : CoordinateSpace n, ∑ c : Fin rV,
            inner ℂ (EuclideanSpace.single c (1 : ℂ))
              (paramSym FrmV FrmW D i N l (y, η, 1) (EuclideanSpace.single c (1 : ℂ))) := by
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        dsimp only
        have hhom := (isParamHomog_paramSym FrmV FrmW hD i N l).2 y
          (Metric.closedBall_subset_ball (by norm_num) hy) η 1 μ zero_le_one (Or.inr zero_lt_one)
          hμ_pos
        rw [mul_one] at hhom
        rw [hhom, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_apply, ← Complex.coe_smul, inner_smul_right, ← Complex.real_smul]
      rw [hlhs] at hcomp
      have hmul := congrArg (fun z : ℂ ↦ (μ ^ n : ℝ) • z) hcomp.symm
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hμ_pos.ne'), one_smul] at hmul
      rw [hmul, smul_smul, ← zpow_natCast μ n, ← zpow_add₀ hμ_pos.ne', sub_eq_add_neg]
    · have h0 : A.thetaLoc i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_thetaLoc_subset i h)
      simp [h0]
  let a : Fin (n + 1) → ℂ := fun l ↦ ∑ i : Fin A.card, coeff i l.1
  set Ctail : ℝ := ∑ l ∈ Finset.Ico (n + 1) (K + 1), ‖∑ i : Fin A.card, coeff i l‖
  refine ⟨a, Ctail, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun l hl ↦ Finset.sum_eq_zero fun i _ ↦ hcoeff_odd i l.1 hl, fun {μ} hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hhasSum_i : ∀ i : Fin A.card,
      HasSum (fun k : κ ↦
        inner ℂ (b k) (toBundleL2 FrmV (chartParamSec FrmV FrmW hD i N K hμ (e k))))
        (∑ l ∈ Finset.range (K + 1),
          (μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • coeff i l) := fun i ↦ by
    have h := hasSum_inner_chartParamSec FrmV FrmW hD i N K hN hμ b e he
    rw [Finset.smul_sum] at h
    simpa only [hscale i _ hμ] using h
  have hhasSum_glob : HasSum (fun k : κ ↦
        inner ℂ (b k) (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))))
      (∑ l ∈ Finset.range (K + 1),
        (μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • ∑ i : Fin A.card, coeff i l) := by
    have hsum := hasSum_sum (s := Finset.univ)
      fun i (_ : i ∈ (Finset.univ : Finset (Fin A.card))) ↦ hhasSum_i i
    have hlhs_eq : ∀ k : κ,
        ∑ i : Fin A.card, inner ℂ (b k)
            (toBundleL2 FrmV (chartParamSec FrmV FrmW hD i N K hμ (e k))) =
          inner ℂ (b k) (toBundleL2 FrmV (globalParamSec FrmV FrmW hD N K hμ (e k))) := fun k ↦ by
      rw [globalParamSec_def, map_sum, inner_sum]
    have hrhs_eq : ∑ i : Fin A.card, ∑ l ∈ Finset.range (K + 1),
          (μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • coeff i l =
        ∑ l ∈ Finset.range (K + 1),
          (μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • ∑ i : Fin A.card, coeff i l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.smul_sum).symm
    simpa only [hlhs_eq, hrhs_eq] using hsum
  refine ⟨hhasSum_glob.summable, ?_⟩
  rw [hhasSum_glob.tsum_eq, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (K + 1),
      (((μ ^ ((d + d) * N) : ℝ) : ℂ) *
        ((μ ^ ((n : ℤ) - (((d + d) * N + l : ℕ) : ℤ)) : ℝ) • ∑ i : Fin A.card, coeff i l)) =
      ((μ ^ ((n : ℤ) - (l : ℤ)) : ℝ) : ℂ) * ∑ i : Fin A.card, coeff i l := fun l _ ↦ by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_natCast μ ((d + d) * N),
      ← zpow_add₀ hμ_pos.ne']
    congr 3; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit_range : Finset.range (K + 1) =
      Finset.range (n + 1) ∪ Finset.Ico (n + 1) (K + 1) := by
    ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (K + 1)) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit_range, Finset.sum_union hdisj]
  have hhead : ∑ l ∈ Finset.range (n + 1),
        ((μ ^ ((n : ℤ) - (l : ℤ)) : ℝ) : ℂ) * ∑ i : Fin A.card, coeff i l =
      ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hle : l.1 ≤ n := Nat.lt_succ_iff.1 l.2
    have hexp : (n : ℤ) - (l.1 : ℤ) = ((n - l.1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hhead, add_sub_cancel_left]
  calc ‖∑ l ∈ Finset.Ico (n + 1) (K + 1),
          ((μ ^ ((n : ℤ) - (l : ℤ)) : ℝ) : ℂ) * ∑ i : Fin A.card, coeff i l‖
      ≤ ∑ l ∈ Finset.Ico (n + 1) (K + 1),
          ‖((μ ^ ((n : ℤ) - (l : ℤ)) : ℝ) : ℂ) * ∑ i : Fin A.card, coeff i l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.Ico (n + 1) (K + 1), μ⁻¹ * ‖∑ i : Fin A.card, coeff i l‖ := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hμ_pos.le _)]
        have hle : μ ^ ((n : ℤ) - (l : ℤ)) ≤ μ ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ hμ (by omega)
        rw [zpow_neg_one] at hle
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = Ctail * μ⁻¹ := by rw [← Finset.mul_sum, mul_comm]

end ParametrixTrace

end TauCeti
