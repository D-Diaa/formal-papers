/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DiskUniformization.Defs

import PaperLib.Analysis.Complex.KelloggWarschawski.Interior
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Kellogg–Warschawski Smooth Boundary Regularity for Open-Embedded Disks

Given a smooth (`C^∞`) real open embedding `W : ℂ → ℂ` with everywhere injective real Fréchet
derivative `fderiv ℝ W w`, the image `D = W '' Metric.ball (0 : ℂ) 1` is a `C^{k, 1/2}`-smooth
planar Jordan domain for every `k ≥ 1`, bounded by `Γ_D = W '' Metric.sphere (0 : ℂ) 1`. Combining
Carathéodory's boundary extension (`TauCeti.IsJordanCurve.exists_homeomorph_closedBall_filledHull`),
the higher-order interior Kellogg–Warschawski theorem (`Complex.kelloggWarschawski_interior`),
radial-limit boundary differentiation on `Metric.closedBall (0 : ℂ) 1`, and arbitrary-order
Hestenes half-plane reflection for the inverse function theorem on `𝓡∂ 2`, we prove under standard
Lean axioms that `W⁻¹ ∘ f` lifts to a global `C^∞` self-diffeomorphism `Φ` of
`Metric.closedBall (0 : ℂ) 1` up to the boundary intertwining `fderiv ℝ W` with complex
multiplication by the nonvanishing boundary-smooth derivative `F₁`.

## Main declarations

* `Manifold.diffeomorphOfHomeomorphClosedBall`: promotes a smooth (`C^∞`) self-homeomorphism of
  `Metric.closedBall (0 : ℂ) 1` with everywhere injective manifold differential to a global `C^∞`
  diffeomorphism up to the boundary.
* `Manifold.exists_smooth_riemannMap_of_openEmbedding`: smooth (`C^∞`) closed-disk uniformization
  pullback `W (Φ z) = f z` and tangent-space derivative intertwining for any smooth open embedding
  `W : ℂ → ℂ` with everywhere injective differential.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Real

namespace Manifold

/-! ### 1. Arbitrary-order Hestenes reflection and smooth inverse on `closedBall (0 : ℂ) 1` -/

section HestenesInverse

private def scaleFirstCoord (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1 : ℝ))

@[simp]
private lemma scaleFirstCoord_apply_zero (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    scaleFirstCoord a y 0 = a * y 0 := by
  simp [scaleFirstCoord]

@[simp]
private lemma scaleFirstCoord_apply_one (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    scaleFirstCoord a y 1 = y 1 := by
  simp [scaleFirstCoord]

private lemma scaleFirstCoord_one (y : EuclideanSpace ℝ (Fin 2)) :
    scaleFirstCoord 1 y = y := by
  ext i
  fin_cases i <;> simp

private lemma scaleFirstCoord_of_apply_zero_eq_zero (a : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y 0 = 0) : scaleFirstCoord a y = y := by
  ext i
  fin_cases i <;> simp [hy]

private lemma scaleFirstCoord_decomp (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    scaleFirstCoord a y =
      a • (y 0 • EuclideanSpace.single 0 (1 : ℝ)) +
        y 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private def lagrangeNode (m : ℕ) (i : Fin (m + 1)) : ℝ := -((i.val : ℝ) + 1)

private lemma lagrangeNode_neg (m : ℕ) (i : Fin (m + 1)) : lagrangeNode m i < 0 := by
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  rw [lagrangeNode]
  linarith

private lemma lagrangeNode_injOn (m : ℕ) :
    Set.InjOn (lagrangeNode m) (Finset.univ : Finset (Fin (m + 1))) := fun i _ j _ hij ↦ by
  simp only [lagrangeNode, neg_inj, add_left_inj, Nat.cast_inj] at hij
  exact Fin.ext hij

private def lagrangeWeight (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (lagrangeNode m) i).eval 1

private lemma lagrangeWeight_vandermonde (m : ℕ) {d : ℕ} (hd : d ≤ m) :
    ∑ i : Fin (m + 1), lagrangeWeight m i * (lagrangeNode m i) ^ d = 1 := by
  let P : Polynomial ℝ := Polynomial.X ^ d
  have hdeg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hd
  have heq := congrArg (Polynomial.eval (1 : ℝ))
    (Lagrange.eq_interpolate (s := Finset.univ) (lagrangeNode_injOn m) hdeg)
  simp only [P, Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at heq
  simpa only [lagrangeWeight, mul_comm] using heq.symm

private lemma multilinear_scaleFirstCoord_vandermonde {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) : ∀ (k r : ℕ), k + r ≤ m →
      ∀ (M : EuclideanSpace ℝ (Fin 2) [×k]→L[ℝ] F) (w : Fin k → EuclideanSpace ℝ (Fin 2)),
        ∑ i : Fin (m + 1), (lagrangeWeight m i * (lagrangeNode m i) ^ r) •
          M (fun j ↦ scaleFirstCoord (lagrangeNode m i) (w j)) = M w
  | 0, r, hr, M, w => by
      have hc : ∀ b : ℝ, M (fun j ↦ scaleFirstCoord b (w j)) = M w := fun b ↦
        congrArg M (Subsingleton.elim _ _)
      simp_rw [hc, ← Finset.sum_smul]
      rw [lagrangeWeight_vandermonde m (by omega), one_smul]
  | k + 1, r, hkr, M, w => by
      let u₀ : EuclideanSpace ℝ (Fin 2) := w 0 0 • EuclideanSpace.single 0 (1 : ℝ)
      let u₁ : EuclideanSpace ℝ (Fin 2) := w 0 1 • EuclideanSpace.single 1 (1 : ℝ)
      have hterm : ∀ b : ℝ, M (fun j ↦ scaleFirstCoord b (w j)) =
          b • (M.curryLeft u₀) (fun j ↦ scaleFirstCoord b (Fin.tail w j)) +
            (M.curryLeft u₁) (fun j ↦ scaleFirstCoord b (Fin.tail w j)) := fun b ↦ by
        rw [show (fun j : Fin (k + 1) ↦ scaleFirstCoord b (w j)) =
          Fin.cons (b • u₀ + u₁) (fun j ↦ scaleFirstCoord b (Fin.tail w j)) from
          funext (Fin.cases (scaleFirstCoord_decomp b (w 0)) (fun _ ↦ rfl)),
          ← M.curryLeft_apply, map_add, map_smul, add_apply, smul_apply]
      have hsum : (∑ i : Fin (m + 1), (lagrangeWeight m i * (lagrangeNode m i) ^ r) •
            M (fun j ↦ scaleFirstCoord (lagrangeNode m i) (w j))) =
          (∑ i : Fin (m + 1), (lagrangeWeight m i * (lagrangeNode m i) ^ (r + 1)) •
            (M.curryLeft u₀) (fun j ↦ scaleFirstCoord (lagrangeNode m i) (Fin.tail w j))) +
          (∑ i : Fin (m + 1), (lagrangeWeight m i * (lagrangeNode m i) ^ r) •
            (M.curryLeft u₁) (fun j ↦ scaleFirstCoord (lagrangeNode m i) (Fin.tail w j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm, smul_add, smul_smul, pow_succ, ← mul_assoc]
      rw [hsum, multilinear_scaleFirstCoord_vandermonde m k (r + 1) (by omega) (M.curryLeft u₀)
        (Fin.tail w), multilinear_scaleFirstCoord_vandermonde m k r (by omega) (M.curryLeft u₁)
        (Fin.tail w), ← add_apply, ← map_add, M.curryLeft_apply,
        show u₀ + u₁ = w 0 by
          simpa [scaleFirstCoord_one, one_smul] using (scaleFirstCoord_decomp 1 (w 0)).symm,
        Fin.cons_self_tail]

private def hestenesExtendN {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) (y : EuclideanSpace ℝ (Fin 2)) : F :=
  if 0 ≤ y 0 then f y
  else ∑ i : Fin (m + 1), lagrangeWeight m i • f (scaleFirstCoord (lagrangeNode m i) y)

private lemma hestenesExtendN_eq_of_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) :
    hestenesExtendN m f y = f y := by
  simp [hestenesExtendN, hy]

private lemma contDiff_hestenesExtendN {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiffOn ℝ m f {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}) :
    ContDiff ℝ m (hestenesExtendN m f) := by
  classical
  set S_pos : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0}
  set S_neg : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ≤ 0}
  have hS_eq : range (𝓡∂ 2) = S_pos := range_modelWithCornersEuclideanHalfSpace 2
  have huniq : UniqueDiffOn ℝ S_pos := by rw [← hS_eq]; exact (𝓡∂ 2).uniqueDiffOn
  let p := ftaylorSeriesWithin ℝ f S_pos
  have hp : HasFTaylorSeriesUpToOn (m : ℕ∞) f p S_pos := hf.ftaylorSeriesWithin huniq
  have hmaps : ∀ i : Fin (m + 1), MapsTo (scaleFirstCoord (lagrangeNode m i)) S_neg S_pos :=
    fun i y (hy : y 0 ≤ 0) ↦ by
      change 0 ≤ scaleFirstCoord (lagrangeNode m i) y 0
      rw [scaleFirstCoord_apply_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (lagrangeNode_neg m i).le hy
  let q : EuclideanSpace ℝ (Fin 2) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) F :=
    fun y k ↦ ∑ i : Fin (m + 1), lagrangeWeight m i •
      (p (scaleFirstCoord (lagrangeNode m i) y) k).compContinuousLinearMap
        (fun _ ↦ scaleFirstCoord (lagrangeNode m i))
  have hq : HasFTaylorSeriesUpToOn (m : ℕ∞)
      (fun y ↦ ∑ i : Fin (m + 1), lagrangeWeight m i • f (scaleFirstCoord (lagrangeNode m i) y))
      q S_neg := HasFTaylorSeriesUpToOn.sum (u := Finset.univ) fun i _ ↦
    ((hp.compContinuousLinearMap (scaleFirstCoord (lagrangeNode m i))).mono
      (hmaps i)).const_smul (lagrangeWeight m i)
  rw [show hestenesExtendN m f = Set.piecewise S_pos f
    (fun y ↦ ∑ i : Fin (m + 1), lagrangeWeight m i • f (scaleFirstCoord (lagrangeNode m i) y)) by
    ext y; simp [hestenesExtendN, Set.piecewise, S_pos]]
  refine hp.contDiff_piecewise (k := (m : ℕ∞)) hq
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
    (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
    (Set.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_total 0 (y 0)⟩) fun y hy k hk ↦ ?_
  have hy0 : y 0 = 0 := le_antisymm hy.2 hy.1
  have hkm : k ≤ m := by exact_mod_cast hk
  ext w
  simp only [q, sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    scaleFirstCoord_of_apply_zero_eq_zero _ hy0]
  simpa only [pow_zero, mul_one] using
    (multilinear_scaleFirstCoord_vandermonde m k 0 (by omega) (p y k) w).symm

private theorem contMDiff_symm_of_homeomorphClosedBall
    (eΦ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eΦ)
    (hinj : ∀ z : Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) eΦ z)) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eΦ.symm := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  rw [contMDiff_infty]
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact contMDiff_zero_iff.mpr eΦ.symm.continuous
  intro w₀
  have htarget_all : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (extChartAt (𝓡∂ 2) x).target = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} := fun x ↦ by
    obtain ⟨φ, -, hchart⟩ := exists_chartAt_closedBall_eq (n := 2) x
    rw [extChartAt, OpenPartialHomeomorph.extend_target, hchart, closedBallChart_target,
      preimage_univ, univ_inter, range_modelWithCornersEuclideanHalfSpace]
  let z₀ : Metric.closedBall (0 : ℂ) 1 := eΦ.symm w₀
  have hz₀ : eΦ z₀ = w₀ := eΦ.apply_symm_apply w₀
  set S_pos : Set (EuclideanSpace ℝ (Fin 2)) := {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
  have hrange : range (𝓡∂ 2) = S_pos := range_modelWithCornersEuclideanHalfSpace 2
  have huniq : UniqueDiffOn ℝ S_pos := by rw [← hrange]; exact (𝓡∂ 2).uniqueDiffOn
  have htarget_src : (extChartAt (𝓡∂ 2) z₀).target = S_pos := htarget_all z₀
  have htarget_tgt : (extChartAt (𝓡∂ 2) w₀).target = S_pos := htarget_all w₀
  set u₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) z₀ z₀
  have hu₀_pos : u₀ ∈ S_pos := by rw [← htarget_src]; exact mem_extChartAt_target z₀
  set W_sub : Set S_pos :=
    (fun y : S_pos ↦ eΦ ((extChartAt (𝓡∂ 2) z₀).symm y.val)) ⁻¹' (extChartAt (𝓡∂ 2) w₀).source
  have hW_sub_open : IsOpen W_sub := by
    have hcs : ContinuousOn (extChartAt (𝓡∂ 2) z₀).symm S_pos := by
      rw [← htarget_src]; exact continuousOn_extChartAt_symm z₀
    exact (isOpen_extChartAt_source w₀).preimage
      (eΦ.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hcs))
  have hu₀_W : (⟨u₀, hu₀_pos⟩ : S_pos) ∈ W_sub := by
    change eΦ ((extChartAt (𝓡∂ 2) z₀).symm (extChartAt (𝓡∂ 2) z₀ z₀)) ∈
      (extChartAt (𝓡∂ 2) w₀).source
    rw [(extChartAt (𝓡∂ 2) z₀).left_inv (mem_extChartAt_source z₀), hz₀]
    exact mem_extChartAt_source w₀
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hW_sub_open
  have hu₀_U₀ : u₀ ∈ U₀ := by
    have hmem : (⟨u₀, hu₀_pos⟩ : S_pos) ∈ Subtype.val ⁻¹' U₀ := by rw [hU₀_eq]; exact hu₀_W
    exact hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₀_open u₀ hu₀_U₀
  let χ : ContDiffBump u₀ := ⟨r / 3, r / 2, by linarith, by linarith⟩
  have hχ_supp : tsupport χ ⊆ U₀ := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hr_sub
  let F_raw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ extChartAt (𝓡∂ 2) w₀ (eΦ ((extChartAt (𝓡∂ 2) z₀).symm y))
  let h_cut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ χ y • F_raw y
  have hF_raw_cd : ContDiffOn ℝ ∞ F_raw (S_pos ∩ U₀) := by
    refine ((contMDiffOn_iff.mp (hΦ.contMDiffOn (s := univ))).2 z₀ w₀).mono
      fun y ⟨hy_pos, hy_U₀⟩ ↦ ⟨by rwa [htarget_src], trivial, ?_⟩
    have hw : (⟨y, hy_pos⟩ : S_pos) ∈ W_sub := by rw [← hU₀_eq]; exact hy_U₀
    exact hw
  have hh_cut_cd : ContDiffOn ℝ ∞ h_cut S_pos := fun y hy_pos ↦ by
    by_cases hy_U₀ : y ∈ U₀
    · exact χ.contDiff.contDiffWithinAt.smul
        ((contDiffWithinAt_inter (hU₀_open.mem_nhds hy_U₀)).mp (hF_raw_cd y ⟨hy_pos, hy_U₀⟩))
    · have hev : h_cut =ᶠ[𝓝 y] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          (fun h ↦ hy_U₀ (hχ_supp h))] with z hz
        simp [h_cut, image_eq_zero_of_notMem_tsupport hz]
      exact ((contDiffAt_const
        (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq hev).contDiffWithinAt
  let F_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := hestenesExtendN m h_cut
  have hF_ext_cd : ContDiff ℝ m F_ext := contDiff_hestenesExtendN m (hh_cut_cd.of_le (by simp))
  have hball_one : ∀ y ∈ Metric.ball u₀ (r / 3), χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hev_F : F_ext =ᶠ[𝓝[S_pos] u₀] F_raw := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by linarith : 0 < r / 3))), self_mem_nhdsWithin] with y hy_b hy_p
    change hestenesExtendN m h_cut y = F_raw y
    rw [hestenesExtendN_eq_of_nonneg m h_cut hy_p]
    simp [h_cut, hball_one y hy_b]
  have hF_diff : DifferentiableAt ℝ F_ext u₀ :=
    (hF_ext_cd.differentiable (by exact_mod_cast hm_pos.ne' : (m : ℕ∞ω) ≠ 0)) u₀
  have hfderiv_eq : fderiv ℝ F_ext u₀ = fderivWithin ℝ F_raw S_pos u₀ := by
    rw [← hF_diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq u₀ hu₀_pos)]
    exact hev_F.fderivWithin_eq (by
      change hestenesExtendN m h_cut u₀ = F_raw u₀
      rw [hestenesExtendN_eq_of_nonneg m h_cut hu₀_pos]
      simp [h_cut, hball_one u₀ (Metric.mem_ball_self (by linarith))])
  have hF_inj : Function.Injective (fderiv ℝ F_ext u₀) := by
    rw [hfderiv_eq, ← hrange]
    have hmd := (hΦ.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := z₀)).mfderiv
    have hwr : writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z₀ eΦ = F_raw :=
      funext fun y ↦ by simp only [writtenInExtChartAt, Function.comp_apply, hz₀, F_raw]
    intro a b hab
    apply hinj z₀
    rw [hmd, hwr]
    exact hab
  let L_clm : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ F_ext u₀).toLinearMap
      ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hu₀_Θ, -, hΘ_symm⟩ :=
    ContDiffOn.exists_openPartialHomeomorph (𝕂 := ℝ) (n := (m : ℕ∞))
      (hF_ext_cd.contDiffOn (s := univ)) isOpen_univ (mem_univ u₀) (by exact_mod_cast hm_pos)
      (ContinuousLinearMap.ext fun _ ↦ rfl :
        (L_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = fderiv ℝ F_ext u₀)
  set v₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) w₀ w₀
  have hΘu₀ : Θ u₀ = v₀ := by
    rw [hΘ]
    change hestenesExtendN m h_cut u₀ = v₀
    rw [hestenesExtendN_eq_of_nonneg m h_cut hu₀_pos]
    simp only [h_cut, hball_one u₀ (Metric.mem_ball_self (by linarith)), one_smul, F_raw, u₀,
      (extChartAt (𝓡∂ 2) z₀).left_inv (mem_extChartAt_source z₀), hz₀, v₀]
  have hv₀_Θ : v₀ ∈ Θ.target := by rw [← hΘu₀]; exact Θ.map_source hu₀_Θ
  rw [contMDiffAt_iff]
  refine ⟨eΦ.symm.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ m
    (extChartAt (𝓡∂ 2) z₀ ∘ eΦ.symm ∘ (extChartAt (𝓡∂ 2) w₀).symm) (range (𝓡∂ 2)) v₀
  refine (((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hv₀_Θ)).contDiffWithinAt).mono
    (subset_univ _)).congr_of_eventuallyEq ?_ ?_
  · have hcs_tgt : ContinuousWithinAt (extChartAt (𝓡∂ 2) w₀).symm S_pos v₀ := by
      rw [← htarget_tgt]; exact continuousOn_extChartAt_symm w₀ v₀ (mem_extChartAt_target w₀)
    have hcont_inv : ContinuousWithinAt
        (fun v ↦ eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v)) S_pos v₀ :=
      eΦ.symm.continuous.continuousAt.comp_continuousWithinAt hcs_tgt
    have hv₀_eval : eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v₀) = z₀ := by
      simp only [v₀, (extChartAt (𝓡∂ 2) w₀).left_inv (mem_extChartAt_source w₀), z₀]
    have hnhds_src : (extChartAt (𝓡∂ 2) z₀).source ∈
        𝓝 (eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v₀)) := by
      rw [hv₀_eval]; exact (isOpen_extChartAt_source z₀).mem_nhds (mem_extChartAt_source z₀)
    have hca_src : ContinuousAt (extChartAt (𝓡∂ 2) z₀)
        (eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v₀)) := by
      rw [hv₀_eval]; exact continuousAt_extChartAt z₀
    have hcont_u : ContinuousWithinAt
        (fun v ↦ extChartAt (𝓡∂ 2) z₀ (eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v))) S_pos v₀ :=
      ContinuousAt.comp_continuousWithinAt
        (f := fun v ↦ eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v)) hca_src hcont_inv
    have hev_u : ∀ᶠ v in 𝓝[S_pos] v₀,
        extChartAt (𝓡∂ 2) z₀ (eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v)) ∈
          Metric.ball u₀ (r / 3) ∩ Θ.source :=
      hcont_u.eventually ((Metric.isOpen_ball.inter Θ.open_source).mem_nhds (by
        change extChartAt (𝓡∂ 2) z₀ (eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v₀)) ∈ _
        rw [hv₀_eval]; exact ⟨Metric.mem_ball_self (by linarith), hu₀_Θ⟩))
    rw [hrange]
    filter_upwards [self_mem_nhdsWithin, hcont_inv.eventually hnhds_src, hev_u]
      with v hv_pos hv_src ⟨hv_ball, hv_Θ⟩
    set q := eΦ.symm ((extChartAt (𝓡∂ 2) w₀).symm v)
    set u := extChartAt (𝓡∂ 2) z₀ q
    have hu_pos : u ∈ S_pos := by rw [← htarget_src]; exact (extChartAt (𝓡∂ 2) z₀).map_source hv_src
    have hv_tgt : v ∈ (extChartAt (𝓡∂ 2) w₀).target := by rwa [htarget_tgt]
    have hΘu : Θ u = v := by
      rw [hΘ]
      change hestenesExtendN m h_cut u = v
      rw [hestenesExtendN_eq_of_nonneg m h_cut hu_pos]
      simp only [h_cut, hball_one u hv_ball, one_smul, F_raw, u,
        (extChartAt (𝓡∂ 2) z₀).left_inv hv_src, q,
        eΦ.apply_symm_apply, (extChartAt (𝓡∂ 2) w₀).right_inv hv_tgt]
    have hsymm := Θ.left_inv hv_Θ
    rw [hΘu] at hsymm
    exact hsymm.symm
  · have hsymm := Θ.left_inv hu₀_Θ
    rw [hΘu₀] at hsymm
    simp only [Function.comp_apply, v₀,
      (extChartAt (𝓡∂ 2) w₀).left_inv (mem_extChartAt_source w₀), hsymm.symm, u₀, z₀]

/-- Promotes a smooth (`C^∞`) self-homeomorphism of `Metric.closedBall (0 : ℂ) 1` with everywhere
injective manifold differential to a `C^∞` self-diffeomorphism up to the boundary via
arbitrary-order Hestenes reflection and the inverse function theorem. -/
def diffeomorphOfHomeomorphClosedBall
    (eΦ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eΦ)
    (hinj : ∀ z : Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) eΦ z)) :
    Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1 :=
  ⟨eΦ.toEquiv, hΦ, contMDiff_symm_of_homeomorphClosedBall eΦ hΦ hinj⟩

/-- Underlying equivalence of `diffeomorphOfHomeomorphClosedBall`. -/
lemma diffeomorphOfHomeomorphClosedBall_def
    (eΦ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eΦ)
    (hinj : ∀ z : Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) eΦ z)) :
    (diffeomorphOfHomeomorphClosedBall eΦ hΦ hinj).toEquiv = eΦ.toEquiv := by
  rfl

/-- Coercion of `diffeomorphOfHomeomorphClosedBall` to a function coincides with `eΦ`. -/
@[simp, grind =]
lemma coe_diffeomorphOfHomeomorphClosedBall
    (eΦ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eΦ)
    (hinj : ∀ z : Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) eΦ z)) :
    ⇑(diffeomorphOfHomeomorphClosedBall eΦ hΦ hinj) = ⇑eΦ := by
  rfl

end HestenesInverse

/-! ### 2. Smooth Jordan domain geometry of `W '' ball (0 : ℂ) 1` -/

section SmoothJordanImage

private lemma periodic_iteratedDeriv_bdry {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T)
    (m : ℕ) : Function.Periodic (iteratedDeriv m f) T := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : (fun t ↦ iteratedDeriv m f (t + T)) = iteratedDeriv m f := funext ih
    simpa [hfun] using (deriv_comp_add_const (iteratedDeriv m f) T x).symm

private lemma periodic_bounded_bdry {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hf : Function.Periodic f T)
    (hc : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  let q : ℤ := ⌊t / T⌋
  have ht0 : 0 ≤ t - q * T := by
    have := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    linarith
  have ht1 : t - q * T ≤ T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    linarith
  have hper : f t = f (t - q * T) := by
    simpa [sub_eq_add_neg, mul_comm] using (hf.int_mul (-q) t).symm
  rw [hper]
  exact (hM _ ⟨ht0, ht1⟩).trans (le_max_left _ _)

private lemma global_holder_half_of_periodic_contDiff {γ : ℝ → ℂ}
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ ∞ γ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ (1 / 2 : ℝ) := by
  have hcdk : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) γ := hcd.of_le (by simp)
  have h1 : ContDiff ℝ 1 (iteratedDeriv k γ) := by
    rw [contDiff_nat_iff_iteratedDeriv] at hcdk
    exact contDiff_one_iff_deriv.mpr ⟨hcdk.2 k (by omega), by
      rw [← iteratedDeriv_succ]; exact hcdk.1 (k + 1) le_rfl⟩
  have hper_k := periodic_iteratedDeriv_bdry hper k
  have hper_d : Function.Periodic (deriv (iteratedDeriv k γ)) (2 * Real.pi) := by
    simpa [iteratedDeriv_succ] using periodic_iteratedDeriv_bdry hper (k + 1)
  obtain ⟨L, hL0, hL⟩ :=
    periodic_bounded_bdry Real.two_pi_pos hper_d (contDiff_one_iff_deriv.mp h1).2
  obtain ⟨M, hM0, hM⟩ := periodic_bounded_bdry Real.two_pi_pos hper_k h1.continuous
  have hlip : ∀ s t : ℝ, ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ L * |s - t| := fun s t ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (contDiff_one_iff_deriv.mp h1).1 x) (fun x _ ↦ hL x)
      convex_univ (mem_univ t) (mem_univ s)
  refine ⟨max L (2 * M), by positivity, fun s t ↦ ?_⟩
  by_cases hle1 : |s - t| ≤ 1
  · rcases eq_or_ne |s - t| 0 with h0 | h0
    · rw [abs_eq_zero, sub_eq_zero] at h0
      subst h0
      rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpos : 0 < |s - t| := lt_of_le_of_ne (abs_nonneg _) h0.symm
      have hrp : |s - t| ≤ |s - t| ^ (1 / 2 : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      calc ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ L * |s - t| := hlip s t
        _ ≤ max L (2 * M) * |s - t| ^ (1 / 2 : ℝ) :=
            mul_le_mul (le_max_left _ _) hrp hpos.le (by positivity)
  · push Not at hle1
    have hrp : (1 : ℝ) ≤ |s - t| ^ (1 / 2 : ℝ) := Real.one_le_rpow hle1.le (by norm_num)
    calc ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖
        ≤ ‖iteratedDeriv k γ s‖ + ‖iteratedDeriv k γ t‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM s, hM t]
      _ = (2 * M) * 1 := (mul_one _).symm
      _ ≤ max L (2 * M) * |s - t| ^ (1 / 2 : ℝ) :=
          mul_le_mul (le_max_right _ _) hrp zero_le_one (by positivity)

private theorem openEmbedding_ball_jordan_geometry
    {W : ℂ → ℂ} (hW_cd : ContDiff ℝ ∞ W) (hW_open : Topology.IsOpenEmbedding W)
    (hW_inj : ∀ w : ℂ, Function.Injective (fderiv ℝ W w)) :
    let D := W '' Metric.ball (0 : ℂ) 1
    let Γ := W '' Metric.sphere (0 : ℂ) 1
    IsJordanCurve Γ ∧
      D = filledHull Γ \ Γ ∧
      filledHull Γ = W '' Metric.closedBall (0 : ℂ) 1 ∧
      ∀ k : ℕ, Complex.IsCkHolderJordanDomain k (1 / 2) D := by
  intro D Γ
  have hW_cont : Continuous W := hW_cd.continuous
  have hΓ : IsJordanCurve Γ :=
    (isJordanCurve_sphere (0 : ℂ) one_pos).image hW_cont.continuousOn hW_open.injective.injOn
  have hD_open : IsOpen D := hW_open.isOpenMap _ Metric.isOpen_ball
  have hD_conn : IsConnected D :=
    (isJordanDomain_ball 0 one_pos).isConnected.image W hW_cont.continuousOn
  have hcl_compact : IsCompact (W '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image hW_cont
  have hD_bdd : Bornology.IsBounded D :=
    hcl_compact.isBounded.subset (Set.image_mono Metric.ball_subset_closedBall)
  have hcl_D : closure D = W '' Metric.closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm
    · exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcl_compact.isClosed
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact image_closure_subset_closure_image hW_cont
  have hfr_D : frontier D = Γ := by
    have hdiff : Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) 1 = Metric.sphere (0 : ℂ) 1 := by
      ext z
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, mem_sphere]
      exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hD_open.frontier_eq, hcl_D, ← image_sdiff hW_open.injective, hdiff]
  have hfr_J : IsJordanCurve (frontier D) := hfr_D ▸ hΓ
  have hD_fh : D = filledHull Γ \ Γ := by
    have h1 := hfr_J.eq_filledHull_sdiff_of_isOpen_of_isBounded hD_open hD_bdd
    rwa [hfr_D] at h1
  have hfh_eq : filledHull Γ = W '' Metric.closedBall (0 : ℂ) 1 := by
    rw [← hΓ.closure_filledHull_sdiff, ← hD_fh, hcl_D]
  have hD_J : IsJordanDomain D := ⟨hD_open, hD_conn, hD_bdd, hfr_J⟩
  refine ⟨hΓ, hD_fh, hfh_eq, fun k ↦ ?_⟩
  let γ₀ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  let γ : ℝ → ℂ := fun t ↦ W (γ₀ t)
  have hper₀ : Function.Periodic γ₀ (2 * Real.pi) := fun t ↦ by
    simp only [γ₀, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ congrArg W (hper₀ t)
  have hcd_inf : ContDiff ℝ ∞ γ :=
    hW_cd.comp (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  refine ⟨hD_J, γ, hper, hcd_inf.of_le (by simp), fun t ↦ ?_,
    global_holder_half_of_periodic_contDiff hper hcd_inf k, ?_, ?_⟩
  · have hd₀ : HasDerivAt γ₀ (Complex.I * γ₀ t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul Complex.I
      simpa [γ₀, mul_comm] using h1.cexp
    have hdW : HasFDerivAt W (fderiv ℝ W (γ₀ t)) (γ₀ t) :=
      ((hW_cd.differentiable (by simp)) (γ₀ t)).hasFDerivAt
    change deriv (W ∘ γ₀) t ≠ 0
    rw [(hdW.comp_hasDerivAt t hd₀).deriv]
    intro h0
    have hne : Complex.I * γ₀ t ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    exact hne (hW_inj (γ₀ t) (h0.trans (map_zero _).symm))
  · intro s hs t ht heq
    have heq₀ : γ₀ s = γ₀ t := hW_open.injective heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq₀
    have him : s = t + m * (2 * Real.pi) := by
      have h := congrArg Complex.im hm
      have h1 : (Complex.I * (s : ℂ)).im = s := by simp
      have h2 : (Complex.I * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I)).im =
          t + (m : ℝ) * (2 * Real.pi) := by
        rw [show Complex.I * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) =
            (((t + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
        simp
      rwa [h1, h2] at h
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hs.2, ht.1]
      have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hs.1, ht.2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    subst hm0
    simpa using him
  · have hr₀ : Set.range γ₀ = Metric.sphere (0 : ℂ) 1 := by
      ext z
      simp only [Set.mem_range, mem_sphere_zero_iff_norm, γ₀]
      refine ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, mul_comm, Complex.norm_exp_ofReal_mul_I], fun hz ↦ ?_⟩
      refine ⟨Complex.arg z, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul, mul_comm] at h
    rw [hfr_D, show Set.range γ = W '' Set.range γ₀ from Set.range_comp W γ₀, hr₀]

end SmoothJordanImage

/-! ### 3. Radial-limit boundary derivatives and `ContDiffOn ℂ ∞` on `closedBall (0 : ℂ) 1` -/

section RadialLimitSmoothness

private lemma hasDerivWithinAt_closedBall_of_deriv_ball
    {g G : ℂ → ℂ} (hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, G w = deriv g w) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      HasDerivWithinAt g (G z) (Metric.closedBall (0 : ℂ) 1) z := by
  intro z hz
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hG_cont z hz) c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ_pos), self_mem_nhdsWithin]
    with w hw_ball hw_cb
  have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_cb
  have hwz_lt : ‖w - z‖ < δ := by simpa [dist_eq_norm] using hw_ball
  let h : ℂ → ℂ := fun u ↦ g u - G z * u
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) :=
    hg_cont.sub (continuousOn_const.mul continuousOn_id)
  have hgoal_eq : g w - g z - (w - z) • G z = h w - h z := by
    simp only [h, smul_eq_mul]
    ring
  rw [hgoal_eq]
  set r₀ : ℝ := max 0 (1 - (δ - ‖w - z‖))
  have hr₀_lt : r₀ < 1 := max_lt zero_lt_one (by linarith)
  have hbound_r : ∀ r ∈ Ioo r₀ 1, ‖h ((r : ℂ) * w) - h ((r : ℂ) * z)‖ ≤ c * ‖w - z‖ := by
    intro r ⟨hr_lo, hr_hi⟩
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
    have hr_sub : 1 - r < δ - ‖w - z‖ := by
      have : 1 - (δ - ‖w - z‖) < r := lt_of_le_of_lt (le_max_right _ _) hr_lo
      linarith
    set u₀ : ℂ := (r : ℂ) * z
    set u₁ : ℂ := (r : ℂ) * w
    have hu₀_U : u₀ ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z δ := by
      refine ⟨mem_ball_zero_iff.mpr ?_, Metric.mem_ball.mpr ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        nlinarith [norm_nonneg z]
      · rw [dist_eq_norm, show (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        nlinarith [norm_nonneg z, norm_nonneg (w - z)]
    have hu₁_U : u₁ ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z δ := by
      refine ⟨mem_ball_zero_iff.mpr ?_, Metric.mem_ball.mpr ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        nlinarith [norm_nonneg w]
      · rw [dist_eq_norm,
          show (r : ℂ) * w - z = (r : ℂ) * (w - z) + ((r - 1 : ℝ) : ℂ) * z by push_cast; ring]
        calc ‖(r : ℂ) * (w - z) + ((r - 1 : ℝ) : ℂ) * z‖
            ≤ ‖(r : ℂ) * (w - z)‖ + ‖((r - 1 : ℝ) : ℂ) * z‖ := norm_add_le _ _
          _ = r * ‖w - z‖ + (1 - r) * ‖z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs, abs_of_neg (by linarith)]
              ring
          _ ≤ 1 * ‖w - z‖ + (1 - r) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_right hr_hi.le (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hz_norm (by linarith))
          _ < δ := by linarith
    have hU_conv : Convex ℝ (Metric.ball (0 : ℂ) 1 ∩ Metric.ball z δ) :=
      (convex_ball (0 : ℂ) 1).inter (convex_ball z δ)
    let ψ : ℝ → ℂ := fun t ↦ u₀ + (t : ℂ) * (u₁ - u₀)
    have hψ_mem : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z δ := by
      intro t ht
      have hψ_eq : ψ t = (1 - t) • u₀ + t • u₁ := by
        simp only [ψ, Complex.real_smul]
        push_cast
        ring
      rw [hψ_eq]
      exact hU_conv hu₀_U hu₁_U (by linarith [ht.2]) ht.1 (by ring)
    have hderiv_seg : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (h ∘ ψ) ((u₁ - u₀) * (G (ψ t) - G z)) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hp := hψ_mem t ht
      have hdg : HasDerivAt g (G (ψ t)) (ψ t) := by
        rw [hG_eq (ψ t) hp.1]
        exact (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hp.1)).hasDerivAt
      have hdh1 : HasDerivAt (fun u : ℂ ↦ G z * u) (G z * 1) (ψ t) :=
        (hasDerivAt_id (ψ t)).const_mul (G z)
      rw [mul_one] at hdh1
      have hdh : HasDerivAt h (G (ψ t) - G z) (ψ t) := hdg.sub hdh1
      have hdψ : HasDerivAt ψ (u₁ - u₀) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (u₁ - u₀)) (1 * (u₁ - u₀)) t :=
          (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const (u₁ - u₀)
        simpa [ψ] using h1.const_add u₀
      have hc' : HasDerivAt (h ∘ ψ) ((u₁ - u₀) * (G (ψ t) - G z)) t := by
        simpa [Complex.real_smul] using hdh.scomp t hdψ
      exact hc'.hasDerivWithinAt
    have hnorm_seg : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(u₁ - u₀) * (G (ψ t) - G z)‖ ≤ ‖u₁ - u₀‖ * c := by
      intro t ht
      have hp := hψ_mem t ht
      have hG_le : ‖G (ψ t) - G z‖ ≤ c := by
        have hlt := hδ (Metric.ball_subset_closedBall hp.1) hp.2
        simpa [dist_eq_norm] using hlt.le
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hG_le (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hderiv_seg t ht)
      (fun t ht ↦ hnorm_seg t ht)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hψ0 : (h ∘ ψ) 0 = h u₀ := by simp [ψ]
    have hψ1 : (h ∘ ψ) 1 = h u₁ := by simp [ψ]
    have hu_diff : ‖u₁ - u₀‖ ≤ ‖w - z‖ := by
      rw [show u₁ - u₀ = (r : ℂ) * (w - z) by simp [u₀, u₁]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hr_hi.le
    rw [hψ1, hψ0] at hmvt
    have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
    rw [h10, mul_one] at hmvt
    calc ‖h u₁ - h u₀‖ ≤ ‖u₁ - u₀‖ * c := hmvt
      _ = c * ‖u₁ - u₀‖ := mul_comm _ _
      _ ≤ c * ‖w - z‖ := mul_le_mul_of_nonneg_left hu_diff hc.le
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    refine ⟨1 - ε / 2, by simp; linarith, ?_⟩
    rw [Real.dist_eq, show 1 - (1 - ε / 2) = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have htend_pt : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Tendsto (fun r : ℝ ↦ h ((r : ℂ) * u)) (𝓝[<] (1 : ℝ)) (𝓝 (h u)) := by
    intro u hu
    have hmul_cont : Continuous (fun r : ℝ ↦ (r : ℂ) * u) :=
      Complex.continuous_ofReal.mul continuous_const
    have hmul_lim : Tendsto (fun r : ℝ ↦ (r : ℂ) * u) (𝓝[<] (1 : ℝ)) (𝓝 u) := by
      simpa using (hmul_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have hev_cb : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * u ∈ Metric.closedBall (0 : ℂ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2, norm_nonneg u, mem_closedBall_zero_iff.mp hu]
    exact (hh_cont u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hmul_lim, hev_cb⟩)
  have htend_norm : Tendsto (fun r : ℝ ↦ ‖h ((r : ℂ) * w) - h ((r : ℂ) * z)‖)
      (𝓝[<] (1 : ℝ)) (𝓝 ‖h w - h z‖) :=
    ((htend_pt w hw_cb).sub (htend_pt z hz)).norm
  exact le_of_tendsto htend_norm
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀_lt) fun r hr ↦ hbound_r r hr)

private theorem contDiffOn_infty_closedBall_of_kelloggWarschawski
    {D : Set ℂ} {f : ℂ → ℂ}
    (hD : ∀ k : ℕ, Complex.IsCkHolderJordanDomain k (1 / 2) D)
    (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfbij : BijOn f (Metric.ball (0 : ℂ) 1) D)
    (hf_inj : InjOn f (Metric.closedBall (0 : ℂ) 1)) :
    ∃ F₁ : ℂ → ℂ,
      ContDiffOn ℂ ∞ f (Metric.closedBall (0 : ℂ) 1) ∧
      ContDiffOn ℂ ∞ F₁ (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        HasDerivWithinAt f (F₁ z) (Metric.closedBall (0 : ℂ) 1) z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, F₁ z ≠ 0) := by
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨-, -, hF₁_ex⟩ :=
    Complex.kelloggWarschawski_interior (le_refl 1) hhalf0 hhalf1 (hD 1) hfc hfd hfbij hf_inj
  rcases hF₁_ex with ⟨F₁, hF₁_cont, hF₁_eq, c, hc_pos, _, _, hF₁_bnds⟩
  have hF₁_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, F₁ z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hF₁_bnds z hz).1)
  have hex_higher : ∀ j : ℕ, ∃ Fj : ℂ → ℂ,
      ContinuousOn Fj (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Fj z = iteratedDeriv (j + 2) f z := fun j ↦
    (Complex.kelloggWarschawski_interior (by omega : 1 ≤ j + 2) hhalf0 hhalf1 (hD (j + 2))
      hfc hfd hfbij hf_inj).2.1 (j + 2) le_rfl
  choose F_hi hF_hi_cont hF_hi_eq using hex_higher
  let F_seq : ℕ → ℂ → ℂ
    | 0 => f
    | 1 => F₁
    | j + 2 => F_hi j
  have hseq_cont : ∀ j : ℕ, ContinuousOn (F_seq j) (Metric.closedBall (0 : ℂ) 1)
    | 0 => hfc
    | 1 => hF₁_cont
    | j + 2 => hF_hi_cont j
  have hseq_eq : ∀ (j : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      F_seq j z = iteratedDeriv j f z
    | 0, z, _ => by simp [F_seq, iteratedDeriv_zero]
    | 1, z, hz => by simpa [F_seq, iteratedDeriv_one] using hF₁_eq z hz
    | j + 2, z, hz => hF_hi_eq j z hz
  have hf_ana : ContDiffOn ℂ ∞ f (Metric.ball (0 : ℂ) 1) :=
    (hfd.analyticOnNhd Metric.isOpen_ball).contDiffOn Metric.isOpen_ball.uniqueDiffOn
  have hseq_diff_ball : ∀ j : ℕ, DifferentiableOn ℂ (F_seq j) (Metric.ball (0 : ℂ) 1) := by
    intro j z hz
    have hd_iter : DifferentiableAt ℂ (iteratedDeriv j f) z := by
      have heq_open : EqOn (iteratedDerivWithin j f (Metric.ball (0 : ℂ) 1))
          (iteratedDeriv j f) (Metric.ball (0 : ℂ) 1) :=
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball
      have hd_w : DifferentiableWithinAt ℂ
          (iteratedDerivWithin j f (Metric.ball (0 : ℂ) 1)) (Metric.ball (0 : ℂ) 1) z :=
        hf_ana.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top j)
          Metric.isOpen_ball.uniqueDiffOn z hz
      exact (hd_w.congr heq_open.symm (heq_open hz).symm).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
    have hev : F_seq j =ᶠ[𝓝 z] iteratedDeriv j f :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hseq_eq j w hw
    exact (hd_iter.congr_of_eventuallyEq hev).differentiableWithinAt
  have hseq_deriv_ball : ∀ (j : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) 1 →
      F_seq (j + 1) w = deriv (F_seq j) w := by
    intro j w hw
    have hev : F_seq j =ᶠ[𝓝 w] iteratedDeriv j f :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦ hseq_eq j u hu
    rw [hseq_eq (j + 1) w hw, iteratedDeriv_succ, hev.deriv_eq]
  have hseq_hdw : ∀ (j : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 →
      HasDerivWithinAt (F_seq j) (F_seq (j + 1) z) (Metric.closedBall (0 : ℂ) 1) z :=
    fun j ↦ hasDerivWithinAt_closedBall_of_deriv_ball (hseq_cont j) (hseq_diff_ball j)
      (hseq_cont (j + 1)) (hseq_deriv_ball j)
  have huniq : UniqueDiffOn ℂ (Metric.closedBall (0 : ℂ) 1) := by
    have huniq_R : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) :=
      uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
        (by rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact Metric.nonempty_ball.mpr one_pos)
    exact huniq_R.mono_field
  have hiter_eq : ∀ (j m : ℕ), EqOn (iteratedDerivWithin m (F_seq j) (Metric.closedBall (0 : ℂ) 1))
      (F_seq (j + m)) (Metric.closedBall (0 : ℂ) 1) := by
    intro j m
    induction m with
    | zero =>
      intro z _
      simp [iteratedDerivWithin_zero]
    | succ m ih =>
      intro z hz
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hz),
        (hseq_hdw (j + m) z hz).derivWithin (huniq z hz), Nat.add_assoc]
  have hseq_cd : ∀ j : ℕ, ContDiffOn ℂ ∞ (F_seq j) (Metric.closedBall (0 : ℂ) 1) := by
    intro j
    refine contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ ↦ ?_
    have hdiff_jm : DifferentiableOn ℂ (F_seq (j + m)) (Metric.closedBall (0 : ℂ) 1) :=
      fun z hz ↦ (hseq_hdw (j + m) z hz).differentiableWithinAt
    exact hdiff_jm.congr (fun z hz ↦ hiter_eq j m hz)
  exact ⟨F₁, hseq_cd 0, hseq_cd 1, hseq_hdw 0, hF₁_ne⟩

end RadialLimitSmoothness

/-! ### 4. Main boundary regularity theorem -/

private lemma mvfderiv_comp_subtypeVal_closedBall_of_hasDerivWithinAt
    {f F₁ : ℂ → ℂ}
    (hf_mdiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.closedBall (0 : ℂ) 1 ↦ f z.val))
    (hf_hdw : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      HasDerivWithinAt f (F₁ z) (Metric.closedBall (0 : ℂ) 1) z)
    (z : Metric.closedBall (0 : ℂ) 1) (v : TangentSpace (𝓡∂ 2) z) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    mvfderiv (𝓡∂ 2) (f ∘ (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ)) z v =
      F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let ι : Metric.closedBall (0 : ℂ) 1 → ℂ := Subtype.val
  have hd_fι : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (f ∘ ι) z := hf_mdiff.mdifferentiableAt (by simp)
  have hd_ι_z : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι z :=
    (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiable one_ne_zero z
  set u := extChartAt (𝓡∂ 2) z z
  have hu_range : u ∈ range (𝓡∂ 2) := extChartAt_target_subset_range z (mem_extChartAt_target z)
  let κ : EuclideanSpace ℝ (Fin 2) → ℂ := ι ∘ (extChartAt (𝓡∂ 2) z).symm
  have hκ_u : κ u = z.val := by
    change ι ((extChartAt (𝓡∂ 2) z).symm (extChartAt (𝓡∂ 2) z z)) = z.val
    rw [(extChartAt (𝓡∂ 2) z).left_inv (mem_extChartAt_source z)]
  have hκ_maps : MapsTo κ (range (𝓡∂ 2)) (Metric.closedBall (0 : ℂ) 1) :=
    fun y _ ↦ ((extChartAt (𝓡∂ 2) z).symm y).2
  have hκ_diff : DifferentiableWithinAt ℝ κ (range (𝓡∂ 2)) u := by
    have hw := hd_ι_z.differentiableWithinAt_writtenInExtChartAt
    simpa [writtenInExtChartAt, κ, u] using hw
  let L_F₁ : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.id ℂ ℂ).smulRight (F₁ z.val)).restrictScalars ℝ
  have hf_fdw : HasFDerivWithinAt f L_F₁ (Metric.closedBall (0 : ℂ) 1) (κ u) := by
    rw [hκ_u]
    exact (hf_hdw z.val z.2).hasFDerivWithinAt.restrictScalars ℝ
  have hfκ_fdw : HasFDerivWithinAt (f ∘ κ)
      (L_F₁.comp (fderivWithin ℝ κ (range (𝓡∂ 2)) u)) (range (𝓡∂ 2)) u :=
    hf_fdw.comp u hκ_diff.hasFDerivWithinAt hκ_maps
  have hfw_eq : fderivWithin ℝ (f ∘ κ) (range (𝓡∂ 2)) u =
      L_F₁.comp (fderivWithin ℝ κ (range (𝓡∂ 2)) u) :=
    hfκ_fdw.fderivWithin ((𝓡∂ 2).uniqueDiffOn u hu_range)
  have hm1 := hd_fι.mvfderiv
  have hm2 := hd_ι_z.mvfderiv
  have hwr1 : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) z (f ∘ ι) = f ∘ κ := by
    ext y
    simp [writtenInExtChartAt, κ]
  have hwr2 : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) z ι = κ := by
    ext y
    simp [writtenInExtChartAt, κ]
  rw [hwr1] at hm1
  rw [hwr2] at hm2
  let vE : EuclideanSpace ℝ (Fin 2) := v
  have hv1 : mvfderiv (𝓡∂ 2) (f ∘ ι) z v = fderivWithin ℝ (f ∘ κ) (range (𝓡∂ 2)) u vE :=
    DFunLike.congr_fun hm1 v
  have hv2 : mvfderiv (𝓡∂ 2) ι z v = fderivWithin ℝ κ (range (𝓡∂ 2)) u vE :=
    DFunLike.congr_fun hm2 v
  have hfw_v : fderivWithin ℝ (f ∘ κ) (range (𝓡∂ 2)) u vE =
      L_F₁ (fderivWithin ℝ κ (range (𝓡∂ 2)) u vE) :=
    DFunLike.congr_fun hfw_eq vE
  have he_z : subtypeValClosedBallTangentEquiv (n := 2) z v = mvfderiv (𝓡∂ 2) ι z v := by
    have h := ContinuousLinearMap.ext_iff.mp
      (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) z) v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ← mvfderiv_apply_eq_mfderiv_apply] at h
    exact h
  rw [hv1, hfw_v, ← hv2, ← he_z]
  change (subtypeValClosedBallTangentEquiv (n := 2) z v) * F₁ z.val =
    F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v
  exact mul_comm _ _

/-- **Kellogg–Warschawski Smooth Boundary Regularity for Open-Embedded Disks.**
Let `W : ℂ → ℂ` be a `C^∞` real open embedding whose Fréchet derivative `fderiv ℝ W w` is injective
at every `w : ℂ`. Under standard Lean axioms, there exist maps `f, F₁ : ℂ → ℂ` and a global
`C^∞` self-diffeomorphism `Φ` of `Metric.closedBall (0 : ℂ) 1` up to the unit-circle boundary such
that `z ↦ F₁ z.val` is smooth up to the boundary, nonvanishing everywhere on
`Metric.closedBall (0 : ℂ) 1`, satisfies `W (Φ z).val = f z.val`, and intertwines `fderiv ℝ W` and
`mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ` with complex multiplication by `F₁ z.val`. -/
theorem exists_smooth_riemannMap_of_openEmbedding
    {W : ℂ → ℂ} (hW_cd : ContDiff ℝ ∞ W) (hW_open : Topology.IsOpenEmbedding W)
    (hW_inj : ∀ w : ℂ, Function.Injective (fderiv ℝ W w)) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    ∃ (f F₁ : ℂ → ℂ)
      (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.closedBall (0 : ℂ) 1 ↦ F₁ z.val) ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F₁ z.val ≠ 0) ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, W (Φ z).val = f z.val) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : TangentSpace (𝓡∂ 2) z),
        fderiv ℝ W (Φ z).val
            (subtypeValClosedBallTangentEquiv (n := 2) (Φ z)
              (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ z v)) =
          F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  set D : Set ℂ := W '' Metric.ball (0 : ℂ) 1
  set Γ : Set ℂ := W '' Metric.sphere (0 : ℂ) 1
  obtain ⟨hΓ, hD_fh, hfh_eq, hD_ck⟩ := openEmbedding_ball_jordan_geometry hW_cd hW_open hW_inj
  have hp_in : W 0 ∈ filledHull Γ \ Γ := by
    rw [← hD_fh]
    exact ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨f, hfc, hfd, hfbij_fh, -, -, e_f, he_f⟩ :=
    hΓ.exists_homeomorph_closedBall_filledHull hp_in
  have hfbij : BijOn f (Metric.ball (0 : ℂ) 1) D := by
    change BijOn f (Metric.ball (0 : ℂ) 1) (W '' Metric.ball (0 : ℂ) 1)
    rwa [hD_fh]
  have hf_inj : InjOn f (Metric.closedBall (0 : ℂ) 1) := fun x hx y hy hxy ↦
    congrArg Subtype.val
      (e_f.injective (Subtype.ext ((he_f ⟨x, hx⟩).trans (hxy.trans (he_f ⟨y, hy⟩).symm))))
  obtain ⟨F₁, hf_cd_C, hF₁_cd_C, hf_hdw, hF₁_ne⟩ :=
    contDiffOn_infty_closedBall_of_kelloggWarschawski hD_ck hfc hfd hfbij hf_inj
  have hf_mdiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.closedBall (0 : ℂ) 1 ↦ f z.val) :=
    fun z ↦ contMDiffWithinAt_univ.mp
      (((ContDiffOn.restrict_scalars ℝ hf_cd_C) z.val z.2).comp_contMDiffWithinAt
        ((contMDiff_subtypeVal_closedBall (n := 2) (k := ∞) z).contMDiffWithinAt)
        (fun w _ ↦ w.2))
  have hF₁_mdiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.closedBall (0 : ℂ) 1 ↦ F₁ z.val) :=
    fun z ↦ contMDiffWithinAt_univ.mp
      (((ContDiffOn.restrict_scalars ℝ hF₁_cd_C) z.val z.2).comp_contMDiffWithinAt
        ((contMDiff_subtypeVal_closedBall (n := 2) (k := ∞) z).contMDiffWithinAt)
        (fun w _ ↦ w.2))
  have hW_maps : MapsTo W (Metric.closedBall (0 : ℂ) 1) (filledHull Γ) := fun w hw ↦ by
    rw [hfh_eq]
    exact ⟨w, hw, rfl⟩
  have hW_bij : BijOn W (Metric.closedBall (0 : ℂ) 1) (filledHull Γ) :=
    ⟨hW_maps, hW_open.injective.injOn, fun y hy ↦ by rw [hfh_eq] at hy; exact hy⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let e_W : Metric.closedBall (0 : ℂ) 1 ≃ₜ filledHull Γ :=
    Continuous.homeoOfEquivCompactToT2 (f := hW_bij.equiv W)
      (hW_cd.continuous.continuousOn.mapsToRestrict hW_maps)
  let e_Φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 := e_f.trans e_W.symm
  have hW_eΦ : ∀ z : Metric.closedBall (0 : ℂ) 1, W (e_Φ z).val = f z.val := fun z ↦ by
    change (e_W (e_W.symm (e_f z)) : ℂ) = f z.val
    rw [e_W.apply_symm_apply, he_f]
  have heΦ_val_cd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ e_Φ) := by
    intro z₀
    set w₀ : ℂ := (e_Φ z₀).val
    let L_W : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ W w₀).toLinearMap
        ⟨hW_inj w₀, LinearMap.injective_iff_surjective.mp (hW_inj w₀)⟩).toContinuousLinearEquiv
    obtain ⟨Θ, hΘ, hw₀_Θ, -, hΘ_symm⟩ :=
      ContDiffOn.exists_openPartialHomeomorph (𝕂 := ℝ) (n := ∞)
        (hW_cd.contDiffOn (s := univ)) isOpen_univ (mem_univ w₀) (by simp)
        (ContinuousLinearMap.ext fun _ ↦ rfl : (L_W : ℂ →L[ℝ] ℂ) = fderiv ℝ W w₀)
    have hΘw₀ : Θ w₀ = f z₀.val := by rw [hΘ]; exact hW_eΦ z₀
    have hfz₀_tgt : f z₀.val ∈ Θ.target := by rw [← hΘw₀]; exact Θ.map_source hw₀_Θ
    have hcomp_cd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
        (fun z : Metric.closedBall (0 : ℂ) 1 ↦ Θ.symm (f z.val)) z₀ :=
      ContDiffAt.comp_contMDiffAt (f := fun z : Metric.closedBall (0 : ℂ) 1 ↦ f z.val)
        (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hfz₀_tgt)) (hf_mdiff z₀)
    refine hcomp_cd.congr_of_eventuallyEq ?_
    have hev_src : ∀ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝 z₀, (e_Φ z).val ∈ Θ.source :=
      (continuous_subtype_val.comp e_Φ.continuous).continuousAt.eventually
        (Θ.open_source.mem_nhds hw₀_Θ)
    filter_upwards [hev_src] with z hz_src
    have hleft := Θ.left_inv hz_src
    rw [hΘ, hW_eΦ z] at hleft
    exact hleft.symm
  have heΦ_cd : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e_Φ :=
    (contMDiff_iff_comp_subtypeVal_closedBall (n := 2)).mpr heΦ_val_cd
  have hintertwine : ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : TangentSpace (𝓡∂ 2) z),
      fderiv ℝ W (e_Φ z).val
          (subtypeValClosedBallTangentEquiv (n := 2) (e_Φ z)
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) e_Φ z v)) =
        F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v := by
    intro z v
    let ι : Metric.closedBall (0 : ℂ) 1 → ℂ := Subtype.val
    have hcomm : W ∘ (ι ∘ e_Φ) = f ∘ ι := funext hW_eΦ
    have hd_eΦ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e_Φ z := heΦ_cd.mdifferentiableAt (by simp)
    have hd_ι_eΦ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (e_Φ z) :=
      (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiable one_ne_zero (e_Φ z)
    have hd_val_eΦ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (ι ∘ e_Φ) z := hd_ι_eΦ.comp z hd_eΦ
    have hd_W : DifferentiableAt ℝ W ((ι ∘ e_Φ) z) := (hW_cd.differentiable (by simp)) _
    have hlhs : mvfderiv (𝓡∂ 2) (W ∘ (ι ∘ e_Φ)) z v =
        fderiv ℝ W (e_Φ z).val
          (subtypeValClosedBallTangentEquiv (n := 2) (e_Φ z)
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) e_Φ z v)) := by
      rw [mvfderiv_comp_apply_of_differentiableAt hd_W hd_val_eΦ v,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply z hd_ι_eΦ hd_eΦ v]
      have he := ContinuousLinearMap.ext_iff.mp
        (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) (e_Φ z))
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) e_Φ z v)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
        NormedSpace.fromTangentSpace_apply] at he
      rw [← he]
      rfl
    rw [← hlhs, hcomm,
      mvfderiv_comp_subtypeVal_closedBall_of_hasDerivWithinAt hf_mdiff hf_hdw z v]
  have heΦ_inj : ∀ z : Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e_Φ z) := by
    intro z v₁ v₂ hv
    have h1 := hintertwine z v₁
    have h2 := hintertwine z v₂
    rw [hv] at h1
    have hmul : F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v₁ =
        F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v₂ := h1.symm.trans h2
    exact (subtypeValClosedBallTangentEquiv (n := 2) z).injective
      (mul_left_cancel₀ (hF₁_ne z.val z.2) hmul)
  let Φ := diffeomorphOfHomeomorphClosedBall e_Φ heΦ_cd heΦ_inj
  exact ⟨f, F₁, Φ, hF₁_mdiff, fun z ↦ hF₁_ne z.val z.2, fun z ↦ hW_eΦ z,
    fun z v ↦ hintertwine z v⟩

end Manifold
