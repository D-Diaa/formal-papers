/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.RiemannianSurface
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

import PaperLib.Geometry.SymplecticFloer.CurveRegularity
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.Analysis.Complex.Beltrami.Holder
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Isothermal Riemann Surface Structure on an Oriented Almost Complex Surface

In real dimension two, solving the planar Beltrami equation on rescaled coordinate charts
(`TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv`) and bootstrapping `C¹` local inverses
to `C^∞` via elliptic regularity (`TauCeti.contDiffOn_of_contDiffOn_one_jHolomorphic`) produces
smooth orientation-preserving isothermal discs (`TauCeti.exists_isothermalDisc`) around every point
of a boundaryless smooth surface `(M, J)`. Gluing these discs promotes `(M, J)` to a complex
analytic Riemann surface (`TauCeti.IsothermalRiemannSurface`) whose identity map to `M` is a real
`C^∞` `(TauCeti.riemannSurfaceJ, J)`-pseudoholomorphic diffeomorphism.

## Main declarations

* `TauCeti.riemannSurfaceJ`, `TauCeti.isPseudoholomorphicAt_riemannSurfaceJ_iff`,
  `TauCeti.isPseudoholomorphic_riemannSurfaceJ_iff`: canonical smooth almost complex structure
  `v ↦ I • v` on a Riemann surface modelled on `𝓘(ℂ)` and equivalence between
  `riemannSurfaceJ`-pseudoholomorphicity and `𝓘(ℂ)`-holomorphicity.
* `TauCeti.exists_isothermalDisc`: existence of smooth orientation-preserving
  `(riemannSurfaceJ ℂ, J)`-pseudoholomorphic open-disc embeddings centered at any point of `(M, J)`.
* `TauCeti.IsothermalRiemannSurface`,
  `TauCeti.IsothermalRiemannSurface.instChartedSpaceComplex`,
  `TauCeti.IsothermalRiemannSurface.instIsManifoldComplexOmega`,
  `TauCeti.IsothermalRiemannSurface.toPointHomeomorph`,
  `TauCeti.IsothermalRiemannSurface.toPointDiffeomorph`,
  `TauCeti.IsothermalRiemannSurface.isPseudoholomorphic_toPointDiffeomorph`:
  complex-analytic Riemann surface atlas glued from isothermal discs on `(M, J)` and its canonical
  real `C^∞` pseudoholomorphic diffeomorphism to `M`.
* `TauCeti.IsothermalRiemannSurface.conformal_of_holomorphic_localDiffeomorph`: any holomorphic
  local biholomorphism from an open subset `U ⊆ ℂ` into the isothermal Riemann surface of an
  oriented smooth Riemannian surface `(M, g, o)` induces a smooth orientation-preserving conformal
  local diffeomorphism into `M`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Van Nostrand, 1966, Chapter V.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Appendix C.6.
-/

public section

noncomputable section

open Bundle Complex Filter Function Metric Module Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold NNReal Topology

namespace TauCeti

/-! ### 1. Almost Complex Structure of a Riemann Surface -/

/-- Canonical smooth almost complex structure `v ↦ I • v` on a Riemann surface `S` modelled on
`𝓘(ℂ)`. -/
def riemannSurfaceJ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] :
    SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) S :=
  SmoothAlmostComplexStructure.ofTangentCoordChangeISMul 𝓘(ℝ, ℂ) S
    fun h v ↦ tangentCoordChange_smul ℝ (𝕜' := ℂ) h _ v

@[simp, grind =]
theorem riemannSurfaceJ_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (x : S) (v : ℂ) :
    riemannSurfaceJ S x v = Complex.I • v :=
  SmoothAlmostComplexStructure.ofTangentCoordChangeISMul_apply
    (fun h v ↦ tangentCoordChange_smul ℝ (𝕜' := ℂ) h _ v) x v

/-- Pointwise equivalence between `riemannSurfaceJ`-pseudoholomorphicity and `𝓘(ℂ)`-holomorphicity
for maps between Riemann surfaces modelled on `𝓘(ℂ)`. -/
theorem isPseudoholomorphicAt_riemannSurfaceJ_iff
    {S N : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) ∞ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N] {f : S → N} {x : S} :
    IsPseudoholomorphicAt (riemannSurfaceJ S) (riemannSurfaceJ N) f x ↔
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [← isPseudoholomorphicWithinAt_univ, isPseudoholomorphicWithinAt_iff_isComplexLinearMap,
    ← mdifferentiableWithinAt_univ]
  refine ⟨fun ⟨u, hu, hJ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hJ' (w : TangentSpace 𝓘(ℝ, ℂ) x) :
        u (riemannSurfaceJ S x w) = riemannSurfaceJ N (f x) (u w) := by
      have hw := (isComplexLinearMap_iff_apply _ _ _).mp hJ w
      rwa [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hw
    let u₀ : ℂ →L[ℝ] ℂ := u
    have hI (w : ℂ) : u₀ (Complex.I • w) = Complex.I • u₀ w := by
      have hw := hJ' w
      rwa [riemannSurfaceJ_apply x w, riemannSurfaceJ_apply (f x) (u w)] at hw
    exact (hu.of_restrictScalars ℝ (f' := u₀.complexOfMapISmul hI)
      (by ext w; exact congrFun (u₀.coe_complexOfMapISmul hI) w)).mdifferentiableWithinAt
  · let u : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (f x) :=
      (mfderivWithin 𝓘(ℂ) 𝓘(ℂ) f univ x).restrictScalars ℝ
    refine ⟨u, h.hasMFDerivWithinAt.restrictScalars ℝ rfl,
      (isComplexLinearMap_iff_apply _ _ _).mpr fun w ↦ ?_⟩
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact (congrArg u (riemannSurfaceJ_apply x w)).trans
      (((mfderivWithin 𝓘(ℂ) 𝓘(ℂ) f univ x).map_smul Complex.I w).trans
        (riemannSurfaceJ_apply (f x) (u w)).symm)

/-- Global equivalence between `riemannSurfaceJ`-pseudoholomorphicity and `𝓘(ℂ)`-holomorphicity for
maps between Riemann surfaces modelled on `𝓘(ℂ)`. -/
theorem isPseudoholomorphic_riemannSurfaceJ_iff
    {S N : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) ∞ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N] {f : S → N} :
    IsPseudoholomorphic (riemannSurfaceJ S) (riemannSurfaceJ N) f ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  isPseudoholomorphic_iff.trans (forall_congr' fun _ ↦ isPseudoholomorphicAt_riemannSurfaceJ_iff)

/-! ### 2. Smooth Isothermal Discs via the Planar Beltrami Equation -/

section IsothermalDiscs

private theorem clm_complex_decomp (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = ((2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I)) * v +
      ((2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)) * conj v := by
  rcases v with ⟨a, b⟩
  have hv : (⟨a, b⟩ : ℂ) = a • (1 : ℂ) + b • Complex.I := by apply Complex.ext <;> simp
  have hv' : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hconj : conj (⟨a, b⟩ : ℂ) = (a : ℂ) - (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, hconj, hv']
  simp only [Complex.real_smul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem fderiv_eq_mul_beltrami_linearMap {ψ : ℂ → ℂ} {z μ : ℂ}
    (hbel : conjWirtingerDeriv ψ z 1 = μ * wirtingerDeriv ψ z 1) (v : ℂ) :
    fderiv ℝ ψ z v = wirtingerDeriv ψ z 1 * Beltrami.linearMap μ v := by
  have h1 : wirtingerDeriv ψ z 1 =
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 - Complex.I * fderiv ℝ ψ z Complex.I) := by
    simp [wirtingerDeriv_apply]
  have h2 : conjWirtingerDeriv ψ z 1 =
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) := by
    simp [conjWirtingerDeriv_apply]
  have hd := clm_complex_decomp (fderiv ℝ ψ z) v
  rw [← h1, ← h2, hbel] at hd
  rw [hd, Beltrami.linearMap_apply]
  ring

private theorem exists_rescaled_cutoff_holder_norm_lt {μ₀ : ℂ → ℂ} {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hμ₀0 : μ₀ 0 = 0)
    (hμ₀c : ContDiffOn ℝ ∞ μ₀ (ball (0 : ℂ) r₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r₀ / 2 ∧
      ∃ μ : HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ,
        μ ∈ supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) ∧
        ‖μ‖ < δ ∧
        ∀ z ∈ ball (0 : ℂ) (1 / 2), μ z = μ₀ (ε • z) := by
  have hsub : closedBall (0 : ℂ) (r₀ / 2) ⊆ ball (0 : ℂ) r₀ :=
    closedBall_subset_ball (by linarith)
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) (r₀ / 2), DifferentiableAt ℝ μ₀ z := fun z hz ↦
    (hμ₀c.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt (by simp)
  have hfcont : ContinuousOn (fderiv ℝ μ₀) (closedBall (0 : ℂ) (r₀ / 2)) :=
    (hμ₀c.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub
  obtain ⟨L₀, hL₀⟩ :=
    (isCompact_closedBall (0 : ℂ) (r₀ / 2)).exists_bound_of_continuousOn hfcont
  set L : ℝ := max L₀ 1
  have hLpos : 0 < L := by positivity
  have hL_lip : LipschitzOnWith (Real.toNNReal L) μ₀ (closedBall (0 : ℂ) (r₀ / 2)) :=
    (convex_closedBall (0 : ℂ) (r₀ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      hdiff fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLpos.le]
        exact (hL₀ z hz).trans (le_max_left _ _)
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχcont : ContinuousOn (fderiv ℝ χ) (closedBall (0 : ℂ) 2) :=
    ((χ.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hχcont
  set K : ℝ := max K₀ 1
  have hKpos : 0 < K := by positivity
  have hχ_lip : ∀ x y : ℂ, ‖χ x - χ y‖ ≤ K * ‖x - y‖ := by
    have hK_on : LipschitzOnWith (Real.toNNReal K) χ (closedBall (0 : ℂ) 2) :=
      (convex_closedBall (0 : ℂ) 2).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ (χ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero z)
        fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hKpos.le]
          exact (hK₀ z hz).trans (le_max_left _ _)
    intro x y
    by_cases hx : x ∈ closedBall (0 : ℂ) 2
    · by_cases hy : y ∈ closedBall (0 : ℂ) 2
      · simpa [dist_eq_norm, Real.coe_toNNReal _ hKpos.le] using hK_on.dist_le_mul x hx y hy
      · have hχy : χ y = 0 := χ.zero_of_le_dist (by
          simp only [mem_closedBall, dist_zero_right, not_le] at hy
          rw [dist_zero_right]; change (1 : ℝ) ≤ ‖y‖; linarith)
        by_cases hx1 : x ∈ closedBall (0 : ℂ) 1
        · have hdist : 1 ≤ ‖x - y‖ := by
            simp only [mem_closedBall, dist_zero_right, not_le] at hy hx1
            have := norm_sub_norm_le y x
            rw [norm_sub_rev] at this
            linarith
          rw [hχy, sub_zero, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
          calc χ x ≤ 1 := χ.le_one
            _ ≤ K * 1 := by nlinarith [le_max_right K₀ 1]
            _ ≤ K * ‖x - y‖ := by gcongr
        · have hχx : χ x = 0 := χ.zero_of_le_dist (by
            simp only [mem_closedBall, dist_zero_right, not_le] at hx1
            rw [dist_zero_right]; change (1 : ℝ) ≤ ‖x‖; linarith)
          rw [hχx, hχy, sub_self, norm_zero]
          positivity
    · have hχx : χ x = 0 := χ.zero_of_le_dist (by
        simp only [mem_closedBall, dist_zero_right, not_le] at hx
        rw [dist_zero_right]; change (1 : ℝ) ≤ ‖x‖; linarith)
      by_cases hy1 : y ∈ closedBall (0 : ℂ) 1
      · have hdist : 1 ≤ ‖x - y‖ := by
          simp only [mem_closedBall, dist_zero_right, not_le] at hx hy1
          have := norm_sub_norm_le x y
          linarith
        rw [hχx, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        calc χ y ≤ 1 := χ.le_one
          _ ≤ K * 1 := by nlinarith [le_max_right K₀ 1]
          _ ≤ K * ‖x - y‖ := by gcongr
      · have hχy : χ y = 0 := χ.zero_of_le_dist (by
          simp only [mem_closedBall, dist_zero_right, not_le] at hy1
          rw [dist_zero_right]; change (1 : ℝ) ≤ ‖y‖; linarith)
        rw [hχx, hχy, sub_self, norm_zero]
        positivity
  set C₀ : ℝ := L * (3 + K)
  have hC₀pos : 0 < C₀ := by positivity
  set ε : ℝ := min (r₀ / 4) (δ / (2 * C₀))
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεlt : ε < r₀ / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hεC : C₀ * ε < δ := by
    have hle : ε ≤ δ / (2 * C₀) := min_le_right _ _
    have : C₀ * ε ≤ δ / 2 := by
      calc C₀ * ε ≤ C₀ * (δ / (2 * C₀)) := by gcongr
        _ = δ / 2 := by field_simp
    linarith
  let f : ℂ → ℂ := fun z ↦ (χ z : ℂ) * μ₀ (ε • z)
  have hsupp : ∀ z ∉ closedBall (0 : ℂ) 1, f z = 0 := fun z hz ↦ by
    have hχz : χ z = 0 := χ.zero_of_le_dist (by
      simp only [mem_closedBall, dist_zero_right, not_le] at hz
      rw [dist_zero_right]; change (1 : ℝ) ≤ ‖z‖; exact hz.le)
    simp [f, hχz]
  have hmem_ball : ∀ z ∈ closedBall (0 : ℂ) 1,
      ε • z ∈ closedBall (0 : ℂ) (r₀ / 2) := fun z hz ↦ by
    simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hεpos] at hz ⊢
    nlinarith
  have hμ_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖μ₀ (ε • z)‖ ≤ L * ε := fun z hz ↦ by
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := mem_closedBall_self (by linarith)
    have hd := hL_lip.dist_le_mul (ε • z) (hmem_ball z hz) 0 h0
    rw [hμ₀0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hLpos.le,
      norm_smul, Real.norm_eq_abs, abs_of_pos hεpos] at hd
    simp only [mem_closedBall, dist_zero_right] at hz
    nlinarith [mul_nonneg hLpos.le hεpos.le]
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ L * ε := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · calc ‖f z‖ = |χ z| * ‖μ₀ (ε • z)‖ := by simp [f]
        _ ≤ 1 * (L * ε) := by
          rw [abs_of_nonneg χ.nonneg]
          exact mul_le_mul χ.le_one (hμ_le z hz) (norm_nonneg _) zero_le_one
        _ = L * ε := one_mul _
    · rw [hsupp z hz, norm_zero]
      positivity
  have hdist_holder : ∀ x y : ℂ,
      dist (f x) (f y) ≤ (2 + K) * L * ε * dist x y ^ (1 / 2 : ℝ) := fun x y ↦ by
    by_cases hxy : 1 ≤ dist x y
    · have hpow : (1 : ℝ) ≤ dist x y ^ (1 / 2 : ℝ) := Real.one_le_rpow hxy (by norm_num)
      calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := by
            rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ L * ε + L * ε := add_le_add (hbound x) (hbound y)
        _ = 2 * L * ε * 1 := by ring
        _ ≤ (2 + K) * L * ε * dist x y ^ (1 / 2 : ℝ) := by
            have h1 : 0 ≤ L * ε := mul_nonneg hLpos.le hεpos.le
            have h2 : 0 ≤ K * (L * ε) := mul_nonneg hKpos.le h1
            nlinarith
    · push Not at hxy
      have hpow : dist x y ≤ dist x y ^ (1 / 2 : ℝ) := by
        have h1 : (dist x y ^ (1 / 2 : ℝ)) ^ 2 = dist x y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]; norm_num
        have h0 : 0 ≤ dist x y ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
        have hle1 : dist x y ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one dist_nonneg hxy.le (by norm_num)
        nlinarith
      have hlip_xy : dist (f x) (f y) ≤ (1 + K) * L * ε * dist x y := by
        by_cases hx : x ∈ closedBall (0 : ℂ) 1
        · by_cases hy : y ∈ closedBall (0 : ℂ) 1
          · have hμd : ‖μ₀ (ε • x) - μ₀ (ε • y)‖ ≤ L * ε * dist x y := by
              have hd := hL_lip.dist_le_mul (ε • x) (hmem_ball x hx) (ε • y) (hmem_ball y hy)
              simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
                abs_of_pos hεpos, Real.coe_toNNReal _ hLpos.le] at hd
              rw [dist_eq_norm]
              linarith
            have hsplit : f x - f y = (χ x : ℂ) * (μ₀ (ε • x) - μ₀ (ε • y)) +
                ((χ x - χ y : ℝ) : ℂ) * μ₀ (ε • y) := by simp [f]; ring
            rw [dist_eq_norm, hsplit]
            calc ‖(χ x : ℂ) * (μ₀ (ε • x) - μ₀ (ε • y)) +
                    ((χ x - χ y : ℝ) : ℂ) * μ₀ (ε • y)‖
                ≤ ‖(χ x : ℂ) * (μ₀ (ε • x) - μ₀ (ε • y))‖ +
                    ‖((χ x - χ y : ℝ) : ℂ) * μ₀ (ε • y)‖ := norm_add_le _ _
              _ = |χ x| * ‖μ₀ (ε • x) - μ₀ (ε • y)‖ +
                    ‖χ x - χ y‖ * ‖μ₀ (ε • y)‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 1 * (L * ε * dist x y) + (K * dist x y) * (L * ε) := by
                  rw [abs_of_nonneg χ.nonneg]
                  gcongr
                  · exact χ.le_one
                  · simpa [dist_eq_norm] using hχ_lip x y
                  · exact hμ_le y hy
              _ = (1 + K) * L * ε * dist x y := by ring
          · have hfy : f y = 0 := hsupp y hy
            have hχy : χ y = 0 := χ.zero_of_le_dist (by
              simp only [mem_closedBall, dist_zero_right, not_le] at hy
              rw [dist_zero_right]; change (1 : ℝ) ≤ ‖y‖; exact hy.le)
            rw [dist_eq_norm, hfy, sub_zero]
            calc ‖f x‖ = ‖χ x - χ y‖ * ‖μ₀ (ε • x)‖ := by simp [f, hχy]
              _ ≤ (K * dist x y) * (L * ε) := by
                  gcongr
                  · simpa [dist_eq_norm] using hχ_lip x y
                  · exact hμ_le x hx
              _ ≤ (1 + K) * L * ε * dist x y := by
                  nlinarith [mul_nonneg hLpos.le hεpos.le, dist_nonneg (x := x) (y := y)]
        · by_cases hy : y ∈ closedBall (0 : ℂ) 1
          · have hfx : f x = 0 := hsupp x hx
            have hχx : χ x = 0 := χ.zero_of_le_dist (by
              simp only [mem_closedBall, dist_zero_right, not_le] at hx
              rw [dist_zero_right]; change (1 : ℝ) ≤ ‖x‖; exact hx.le)
            rw [dist_eq_norm, hfx, zero_sub, norm_neg]
            calc ‖f y‖ = ‖χ x - χ y‖ * ‖μ₀ (ε • y)‖ := by simp [f, hχx]
              _ ≤ (K * dist x y) * (L * ε) := by
                  gcongr
                  · simpa [dist_eq_norm] using hχ_lip x y
                  · exact hμ_le y hy
              _ ≤ (1 + K) * L * ε * dist x y := by
                  nlinarith [mul_nonneg hLpos.le hεpos.le, dist_nonneg (x := x) (y := y)]
          · rw [hsupp x hx, hsupp y hy, dist_self]
            positivity
      calc dist (f x) (f y) ≤ (1 + K) * L * ε * dist x y := hlip_xy
        _ ≤ (2 + K) * L * ε * dist x y ^ (1 / 2 : ℝ) := by
            have h1 : (1 + K) * L * ε ≤ (2 + K) * L * ε := by
              nlinarith [mul_nonneg hLpos.le hεpos.le]
            exact mul_le_mul h1 hpow dist_nonneg (by positivity)
  have hholder : HolderWith (Real.toNNReal ((2 + K) * L * ε)) (1 / 2 : ℝ≥0) f := by
    intro x y
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [edist_dist, edist_dist, hhalf,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hdist_holder x y)
  let μ_bcf : BoundedContinuousFunction ℂ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (hholder.continuous (by norm_num)) (L * ε) hbound
  let μ : HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ :=
    HolderSpace.ofBoundedContinuousFunction μ_bcf hholder.memHolder
  have hμ_apply : ∀ z : ℂ, μ z = f z := fun z ↦
    (HolderSpace.ofBoundedContinuousFunction_apply _ _ z).trans (by simp [μ_bcf])
  have hholder_μ : HolderWith (Real.toNNReal ((2 + K) * L * ε)) (1 / 2 : ℝ≥0)
      (fun z ↦ μ z) := fun x y ↦ by
    dsimp only
    rw [hμ_apply, hμ_apply]; exact hholder x y
  refine ⟨ε, hεpos, hεlt, μ, ?_, ?_, fun z hz ↦ ?_⟩
  · exact mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      rw [hμ_apply]; exact hsupp z hz
  · have hnorm : ‖μ‖ ≤ L * ε + (2 + K) * L * ε := by
      have h1 := HolderSpace.norm_le_of_norm_le_of_holderWith (f := μ) (M := L * ε)
        (K := Real.toNNReal ((2 + K) * L * ε)) (by positivity)
        (fun z ↦ by rw [hμ_apply]; exact hbound z) hholder_μ
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact h1
    have hsum : L * ε + (2 + K) * L * ε = C₀ * ε := by simp [C₀]; ring
    linarith
  · have hχz : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    rw [hμ_apply]; simp [f, hχz]

/-- **Existence of smooth isothermal discs**: near any point `c₀` of a boundaryless smooth surface
`M` equipped with a smooth almost complex structure `J`, there exist `r > 0` and a smooth map
`φ : ℂ → M` with `φ 0 = c₀` whose restriction to `ball (0 : ℂ) r` is an open embedding with
invertible real differential and `(riemannSurfaceJ ℂ, J)`-pseudoholomorphic derivative at every
point of `ball (0 : ℂ) r`. -/
theorem exists_isothermalDisc {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (J : SmoothAlmostComplexStructure I M) (hE : finrank ℝ E = 2) (c₀ : M) :
    ∃ (r : ℝ) (φ : ℂ → M), 0 < r ∧ φ 0 = c₀ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r) ∧
      IsOpenEmbedding (fun z : ball (0 : ℂ) r ↦ φ z.1) ∧
      (∀ z ∈ ball (0 : ℂ) r, IsPseudoholomorphicAt (riemannSurfaceJ ℂ) J φ z) ∧
      ∀ z ∈ ball (0 : ℂ) r, (mfderiv 𝓘(ℝ, ℂ) I φ z).IsInvertible := by
  classical
  have hfinT : finrank ℝ (TangentSpace I c₀) = 2 := by simpa using hE
  have : Nontrivial (TangentSpace I c₀) := Module.nontrivial_of_finrank_eq_succ hfinT
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I c₀)
  let b₀ : Basis (Fin 2) ℝ (TangentSpace I c₀) :=
    basisOfLinearIndependentOfCardEqFinrank
      ((J.almostComplexStructureAt c₀).linearIndependent_pair hv₀) (by simp [hfinT])
  have hb₀ : ⇑b₀ = ![v₀, J c₀ v₀] := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    ext i; fin_cases i <;> simp
  let T₀T : ℂ ≃L[ℝ] TangentSpace I c₀ :=
    (Complex.basisOneI.equiv b₀ (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  have hT₀1 : T₀T 1 = v₀ := by
    have h1 : (1 : ℂ) = Complex.basisOneI 0 := by simp [Complex.basisOneI]
    rw [h1]
    change (Complex.basisOneI.equiv b₀ (Equiv.refl (Fin 2))) (Complex.basisOneI 0) = v₀
    rw [Basis.equiv_apply, Equiv.refl_apply, hb₀]; rfl
  have hT₀I : T₀T Complex.I = J c₀ v₀ := by
    have hI : Complex.I = Complex.basisOneI 1 := by simp [Complex.basisOneI]
    rw [hI]
    change (Complex.basisOneI.equiv b₀ (Equiv.refl (Fin 2))) (Complex.basisOneI 1) = J c₀ v₀
    rw [Basis.equiv_apply, Equiv.refl_apply, hb₀]; rfl
  have hT₀_intertwine (w : ℂ) : T₀T (Complex.I * w) = J c₀ (T₀T w) := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    have hI : Complex.I * ((w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I) =
        (-w.im : ℝ) • (1 : ℂ) + (w.re : ℝ) • Complex.I := by apply Complex.ext <;> simp
    rw [hI, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hT₀1, hT₀I]
    change _ = J.toEndomorphism c₀ (_ + _)
    rw [map_add, map_smul, map_smul]
    change _ = _ + _ • J c₀ (J c₀ v₀)
    rw [J.apply_apply, smul_neg, neg_smul, add_comm]
  let T₀ : ℂ ≃L[ℝ] E := T₀T
  let e₀ := extChartPartialDiffeomorph I ∞ c₀
  have hc₀_mem : c₀ ∈ e₀.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ c₀).2 BoundarylessManifold.isInteriorPoint
  have h0_mem : extChartAt I c₀ c₀ ∈ e₀.target := by
    simpa [e₀, coe_extChartPartialDiffeomorph] using e₀.map_source hc₀_mem
  let q : ℂ → E := fun z ↦ extChartAt I c₀ c₀ + T₀ z
  have hq0 : q 0 = extChartAt I c₀ c₀ := by simp [q]
  have hq_cont : Continuous q := continuous_const.add T₀.continuous
  have hq_open : IsOpen (q ⁻¹' e₀.target) := e₀.open_target.preimage hq_cont
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp hq_open 0 (by simpa [hq0] using h0_mem)
  let A : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    T₀.symm.toContinuousLinearMap.comp
      ((J.inChart c₀ (q z)).comp T₀.toContinuousLinearMap)
  have hA_smooth : ContDiffOn ℝ ∞ A (ball (0 : ℂ) r₁) := by
    have hq_smooth : ContDiffOn ℝ ∞ q (ball (0 : ℂ) r₁) :=
      contDiffOn_const.add T₀.toContinuousLinearMap.contDiff.contDiffOn
    have hmaps : MapsTo q (ball (0 : ℂ) r₁) (extChartAt I c₀).target := fun z hz ↦
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) (hr₁_sub hz)
    have hcomp : ContDiffOn ℝ ∞ (fun z ↦ J.inChart c₀ (q z)) (ball (0 : ℂ) r₁) :=
      (J.contDiffOn_inChart c₀).comp hq_smooth hmaps
    have hL : ContDiff ℝ ∞ (fun M : E →L[ℝ] E ↦
        T₀.symm.toContinuousLinearMap.comp (M.comp T₀.toContinuousLinearMap)) :=
      ((ContinuousLinearMap.compL ℝ ℂ E ℂ T₀.symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ ℂ E E).flip T₀.toContinuousLinearMap)).contDiff
    exact hL.comp_contDiffOn hcomp
  have hA_sq : ∀ z ∈ ball (0 : ℂ) r₁, ∀ w : ℂ, A z (A z w) = -w := fun z hz w ↦ by
    have hqt : q z ∈ (extChartAt I c₀).target :=
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) (hr₁_sub hz)
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [J.inChart_inChart c₀ hqt, map_neg, ContinuousLinearEquiv.symm_apply_apply]
  have hA0 : A 0 =
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap.toContinuousLinearMap := by
    ext w
    simp only [A, hq0, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      J.inChart_extChartAt_self c₀, LinearMap.coe_toContinuousLinearMap',
      AlmostComplexStructure.ofComplexModule_apply]
    exact T₀T.symm_apply_eq.mpr (hT₀_intertwine w).symm
  have hA1_im : ContinuousAt (fun z ↦ (A z 1).im) 0 :=
    Complex.continuous_im.continuousAt.comp
      (((hA_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))).continuousAt).clm_apply
        continuousAt_const)
  have hA1_0 : (A 0 1).im = 1 := by simp [hA0, AlmostComplexStructure.ofComplexModule_apply]
  obtain ⟨r₀, hr₀, hr₀_im⟩ := Metric.eventually_nhds_iff.mp
    (hA1_im.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < (A 0 1).im)))
  set r₂ : ℝ := min r₁ r₀
  have hr₂ : 0 < r₂ := lt_min hr₁ hr₀
  let Jloc (z : ℂ) : AlmostComplexStructure ℂ :=
    if hz : z ∈ ball (0 : ℂ) r₂ then
      { toLinearMap := (A z).toLinearMap
        square_neg := by ext w; exact hA_sq z ((ball_subset_ball (min_le_left _ _)) hz) w }
    else AlmostComplexStructure.ofComplexModule ℂ
  have hJloc_apply : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) r₂ → ∀ w : ℂ, Jloc z w = A z w := by
    intro z hz w; dsimp only [Jloc]; rw [dite_eq_left hz]; rfl
  have hJloc_tame : ∀ z, stdComplexSymplecticForm.Tames (Jloc z) := fun z ↦ by
    dsimp only [Jloc]
    split_ifs with hz
    · rw [stdComplexSymplecticForm_tames_iff_im_pos]
      exact hr₀_im (by simpa [dist_zero_right] using (ball_subset_ball (min_le_right _ _)) hz)
    · exact stdComplexSymplecticForm_tames
  let μ₀ : ℂ → ℂ := fun z ↦ (Beltrami.coefficientEquiv ⟨Jloc z, hJloc_tame z⟩).val
  have hμ₀0 : μ₀ 0 = 0 := by
    have h0 : Jloc 0 = AlmostComplexStructure.ofComplexModule ℂ := by
      apply AlmostComplexStructure.ext; intro w
      rw [hJloc_apply (mem_ball_self hr₂), hA0]; rfl
    simp [μ₀, h0]
  have hμ₀_smooth : ContDiffOn ℝ ∞ μ₀ (ball (0 : ℂ) r₂) := by
    intro z hz
    have heq : (fun y ↦ LinearMap.toContinuousLinearMap (Jloc y).toLinearMap) =ᶠ[𝓝 z] A := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      ext w; exact hJloc_apply hy w
    have hJs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun y ↦ LinearMap.toContinuousLinearMap (Jloc y).toLinearMap) z :=
      ((hA_smooth.mono (ball_subset_ball (min_le_left _ _))).contDiffAt
        (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq heq |>.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp
      (Beltrami.contMDiffAt_coefficient hJloc_tame hJs)).contDiffWithinAt
  obtain ⟨δ, hδ, _, hbel_sol⟩ :=
    exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv (α := 1 / 2) (by norm_num) (by norm_num)
      (0 : ℂ) zero_le_one
  obtain ⟨ε, hεpos, _, μ, hμ_mem, hμ_lt, hμ_eq⟩ :=
    exists_rescaled_cutoff_holder_norm_lt hr₂ hδ hμ₀0 hμ₀_smooth
  obtain ⟨hsrc, _, _, hψ_c1, _, hψ_bel, _, _, hψ_inv⟩ := hbel_sol μ hμ_mem hμ_lt
  set ψ : ℂ → ℂ := fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • hsrc z
  obtain ⟨L₀, hL₀⟩ := hψ_inv 0 (mem_closedBall_self zero_le_one)
  have hψ_open : ContDiffOn ℝ 1 ψ (ball (0 : ℂ) (1 / 2)) :=
    hψ_c1.mono (ball_subset_ball (by norm_num))
  obtain ⟨Θ, hΘ_eq, h0_src, hΘ_sub, hΘ_symm_c1⟩ :=
    ContDiffOn.exists_openPartialHomeomorph hψ_open isOpen_ball (mem_ball_self (by norm_num))
      le_rfl (e := L₀) hL₀.hasFDerivAt.fderiv.symm
  have hψ0_tgt : ψ 0 ∈ Θ.target := by rw [← hΘ_eq]; exact Θ.map_source h0_src
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp Θ.open_target (ψ 0) hψ0_tgt
  let h : ℂ → ℂ := fun w ↦ ε • Θ.symm (ψ 0 + w)
  have hh0 : h 0 = 0 := by simp only [h, add_zero, ← hΘ_eq, Θ.left_inv h0_src, smul_zero]
  have hh_maps : MapsTo h (ball (0 : ℂ) r) (ball (0 : ℂ) r₂) := fun w hw ↦ by
    have hw' : ψ 0 + w ∈ Θ.target := hr_sub (by simpa [mem_ball, dist_eq_norm] using hw)
    have hΘw : Θ.symm (ψ 0 + w) ∈ ball (0 : ℂ) (1 / 2) := hΘ_sub (Θ.map_target hw')
    simp only [h, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hεpos] at hΘw ⊢
    nlinarith
  have hh_c1 : ContDiffOn ℝ 1 h (ball (0 : ℂ) r) := by
    have hshift : ContDiffOn ℝ 1 (fun w : ℂ ↦ ψ 0 + w) (ball (0 : ℂ) r) :=
      contDiffOn_const.add contDiffOn_id
    have hsh_maps : MapsTo (fun w : ℂ ↦ ψ 0 + w) (ball (0 : ℂ) r) Θ.target := fun w hw ↦
      hr_sub (by simpa [mem_ball, dist_eq_norm] using hw)
    exact (hΘ_symm_c1.comp hshift hsh_maps).const_smul ε
  have hh_hol : ∀ w ∈ ball (0 : ℂ) r,
      fderiv ℝ h w Complex.I = A (h w) (fderiv ℝ h w 1) := by
    intro w hw
    have hw' : ψ 0 + w ∈ Θ.target := hr_sub (by simpa [mem_ball, dist_eq_norm] using hw)
    set z := Θ.symm (ψ 0 + w)
    have hz_b : z ∈ ball (0 : ℂ) (1 / 2) := hΘ_sub (Θ.map_target hw')
    have hz_b2 : z ∈ ball (0 : ℂ) (1 + 1) := ball_subset_ball (by norm_num) hz_b
    have hψd : DifferentiableAt ℝ ψ z :=
      (hψ_c1.contDiffAt (isOpen_ball.mem_nhds hz_b2)).differentiableAt one_ne_zero
    have hΘsd : DifferentiableAt ℝ Θ.symm (ψ 0 + w) :=
      (hΘ_symm_c1.contDiffAt (Θ.open_target.mem_nhds hw')).differentiableAt one_ne_zero
    have hcomp_id : fderiv ℝ ψ z ∘L fderiv ℝ Θ.symm (ψ 0 + w) =
        ContinuousLinearMap.id ℝ ℂ := by
      have hid : id =ᶠ[𝓝 (ψ 0 + w)] ψ ∘ Θ.symm :=
        eventually_of_mem (Θ.open_target.mem_nhds hw') fun y hy ↦ by
          simp [← hΘ_eq, Θ.right_inv hy]
      exact ((hψd.hasFDerivAt.comp (ψ 0 + w) hΘsd.hasFDerivAt).congr_of_eventuallyEq hid).unique
        (hasFDerivAt_id (ψ 0 + w))
    have hψ_intertwine : ∀ u : ℂ,
        fderiv ℝ ψ z (A (ε • z) u) = Complex.I * fderiv ℝ ψ z u := by
      intro u
      have hbelz : conjWirtingerDeriv ψ z 1 = μ₀ (ε • z) * wirtingerDeriv ψ z 1 := by
        rw [← hμ_eq z hz_b]; exact hψ_bel z hz_b2
      rw [fderiv_eq_mul_beltrami_linearMap hbelz, fderiv_eq_mul_beltrami_linearMap hbelz,
        ← hJloc_apply (hh_maps hw) u]
      have hint := Beltrami.linearMap_intertwines (Jloc (ε • z)) (hJloc_tame (ε • z)) u
      change wirtingerDeriv ψ z 1 * Beltrami.linearMap (μ₀ (ε • z)) (Jloc (ε • z) u) = _
      have hμ_def : μ₀ (ε • z) =
          (Beltrami.coefficientEquiv ⟨Jloc (ε • z), hJloc_tame (ε • z)⟩).val := rfl
      rw [hμ_def, hint]; ring
    obtain ⟨Lz, hLz⟩ := hψ_inv z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz_b))
    have hψ_inj : Function.Injective (fderiv ℝ ψ z) := by
      rw [hLz.hasFDerivAt.fderiv]; exact Lz.injective
    have hΘs_I : fderiv ℝ Θ.symm (ψ 0 + w) Complex.I =
        A (ε • z) (fderiv ℝ Θ.symm (ψ 0 + w) 1) := by
      apply hψ_inj
      rw [hψ_intertwine]
      have h1 := DFunLike.congr_fun hcomp_id (1 : ℂ)
      have hI := DFunLike.congr_fun hcomp_id Complex.I
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hI
      rw [h1, hI, mul_one]
    have hhd : fderiv ℝ h w = ε • fderiv ℝ Θ.symm (ψ 0 + w) := by
      have h1 : HasFDerivAt (fun u : ℂ ↦ ψ 0 + u) (ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_add (ψ 0)
      have h2 : HasFDerivAt (fun u : ℂ ↦ Θ.symm (ψ 0 + u)) (fderiv ℝ Θ.symm (ψ 0 + w)) w := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          hΘsd.hasFDerivAt.comp w h1
      exact (h2.const_smul ε).fderiv
    rw [hhd]; simp only [smul_apply, map_smul, hΘs_I, h, z]
  have hh_smooth : ContDiffOn ℝ ∞ h (ball (0 : ℂ) r) :=
    contDiffOn_of_contDiffOn_one_jHolomorphic isOpen_ball isOpen_ball
      (hA_smooth.mono (ball_subset_ball (min_le_left _ _)))
      (fun z hz v ↦ hA_sq z ((ball_subset_ball (min_le_left _ _)) hz) v)
      hh_c1 hh_maps hh_hol
  let φ : ℂ → M := fun w ↦ e₀.symm (q (h w))
  have hqh_maps : MapsTo (fun w ↦ q (h w)) (ball (0 : ℂ) r) e₀.target := fun w hw ↦
    hr₁_sub ((ball_subset_ball (min_le_left _ _)) (hh_maps hw))
  have hφ0 : φ 0 = c₀ := by
    simp only [φ, hh0, hq0, ← coe_extChartPartialDiffeomorph I ∞ c₀]
    exact e₀.left_inv hc₀_mem
  have hφ_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r) := by
    have hqh : ContDiffOn ℝ ∞ (fun w ↦ q (h w)) (ball (0 : ℂ) r) :=
      contDiffOn_const.add (T₀.toContinuousLinearMap.contDiff.comp_contDiffOn hh_smooth)
    exact e₀.contMDiffOn_invFun.comp hqh.contMDiffOn hqh_maps
  have hφ_openEmb : IsOpenEmbedding (fun w : ball (0 : ℂ) r ↦ φ w.1) := by
    have hshift_maps : MapsTo (fun w : ℂ ↦ ψ 0 + w) (ball (0 : ℂ) r) Θ.target := fun w hw ↦
      hr_sub (by simpa [mem_ball, dist_eq_norm] using hw)
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      hφ_smooth.continuousOn.domRestrict ?_ ?_
    · intro w₁ w₂ hEq
      have h1 : q (h w₁.1) = q (h w₂.1) :=
        e₀.toOpenPartialHomeomorph.symm.injOn (hqh_maps w₁.2) (hqh_maps w₂.2) hEq
      have h2 : h w₁.1 = h w₂.1 := T₀.injective (add_left_cancel h1)
      have h3 : Θ.symm (ψ 0 + w₁.1) = Θ.symm (ψ 0 + w₂.1) := smul_right_injective ℂ hεpos.ne' h2
      have h4 : ψ 0 + w₁.1 = ψ 0 + w₂.1 :=
        Θ.symm.injOn (hshift_maps w₁.2) (hshift_maps w₂.2) h3
      exact Subtype.ext (add_left_cancel h4)
    · intro V hV
      have hV1 : IsOpen (((↑) : ball (0 : ℂ) r → ℂ) '' V) :=
        isOpen_ball.isOpenMap_subtype_val V hV
      have hV1_sub : ((↑) : ball (0 : ℂ) r → ℂ) '' V ⊆ ball (0 : ℂ) r := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hV2 : IsOpen ((fun w : ℂ ↦ ψ 0 + w) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V)) :=
        (Homeomorph.addLeft (ψ 0)).isOpenMap _ hV1
      have hV2_sub : (fun w : ℂ ↦ ψ 0 + w) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V) ⊆ Θ.target :=
        (image_mono hV1_sub).trans hshift_maps.image_subset
      have hV3 : IsOpen (Θ.symm '' ((fun w : ℂ ↦ ψ 0 + w) ''
          (((↑) : ball (0 : ℂ) r → ℂ) '' V))) :=
        Θ.symm.isOpen_image_of_subset_source hV2 hV2_sub
      have hV4 : IsOpen ((fun z : ℂ ↦ q (ε • z)) '' (Θ.symm '' ((fun w : ℂ ↦ ψ 0 + w) ''
          (((↑) : ball (0 : ℂ) r → ℂ) '' V)))) :=
        (((Homeomorph.addLeft (extChartAt I c₀ c₀)).isOpenMap.comp
          T₀.toHomeomorph.isOpenMap).comp (Homeomorph.smulOfNeZero ε hεpos.ne').isOpenMap) _ hV3
      have hV4_eq : (fun z : ℂ ↦ q (ε • z)) '' (Θ.symm '' ((fun w : ℂ ↦ ψ 0 + w) ''
          (((↑) : ball (0 : ℂ) r → ℂ) '' V))) = (fun w : ℂ ↦ q (h w)) ''
          (((↑) : ball (0 : ℂ) r → ℂ) '' V) := by
        rw [← Set.image_comp, ← Set.image_comp]; rfl
      rw [hV4_eq] at hV4
      have hV4_sub : (fun w : ℂ ↦ q (h w)) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V) ⊆ e₀.target :=
        (image_mono hV1_sub).trans hqh_maps.image_subset
      have hV5 := e₀.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source hV4 hV4_sub
      have hV5_eq : e₀.toOpenPartialHomeomorph.symm ''
          ((fun w : ℂ ↦ q (h w)) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V)) =
          (fun w : ball (0 : ℂ) r ↦ φ w.1) '' V := by
        rw [← Set.image_comp, ← Set.image_comp]; rfl
      rwa [hV5_eq] at hV5
  have hφ_hol_and_inv : ∀ w ∈ ball (0 : ℂ) r,
      IsPseudoholomorphicAt (riemannSurfaceJ ℂ) J φ w ∧
      (mfderiv 𝓘(ℝ, ℂ) I φ w).IsInvertible := by
    intro w hw
    have hw' : ψ 0 + w ∈ Θ.target := hr_sub (by simpa [mem_ball, dist_eq_norm] using hw)
    have hqh_w : q (h w) ∈ e₀.target := hqh_maps hw
    have hqh_ext : q (h w) ∈ (extChartAt I c₀).target :=
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) hqh_w
    have hhd : DifferentiableAt ℝ h w :=
      (hh_smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have hqhd : HasFDerivAt (fun u ↦ q (h u))
        (T₀.toContinuousLinearMap.comp (fderiv ℝ h w)) w :=
      (T₀.hasFDerivAt.const_add (extChartAt I c₀ c₀)).comp w hhd.hasFDerivAt
    have hes_d : MDifferentiableAt 𝓘(ℝ, E) I e₀.symm (q (h w)) :=
      (e₀.contMDiffOn_invFun.contMDiffAt
        (e₀.open_target.mem_nhds hqh_w)).mdifferentiableAt (by simp)
    have hφd : HasMFDerivAt 𝓘(ℝ, ℂ) I φ w
        ((mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))).comp
          (T₀.toContinuousLinearMap.comp (fderiv ℝ h w))) :=
      hes_d.hasMFDerivAt.comp w hqhd.hasMFDerivAt
    have he_fun : (e₀ : M → E) = extChartAt I c₀ := coe_extChartPartialDiffeomorph I ∞ c₀
    have he_left (v : TangentSpace I (φ w)) :
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))
          (mfderiv I 𝓘(ℝ, E) (extChartAt I c₀) (φ w) v) = v := by
      rw [← he_fun]
      have h1 := e₀.mfderiv_symm_apply_mfderiv_apply (by simp) (e₀.map_target hqh_w) v
      rwa [e₀.right_inv hqh_w] at h1
    have hj_inChart : ∀ v : E,
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (J.inChart c₀ (q (h w)) v) =
          J (φ w) (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) v) := by
      intro v
      have h1 := J.inChart_apply_eq_mfderiv c₀ hqh_ext v
      have hsymm_eq : e₀.symm =ᶠ[𝓝 (q (h w))] (extChartAt I c₀).symm :=
        eventually_of_mem (e₀.open_target.mem_nhds hqh_w) fun y _ ↦
          extChartPartialDiffeomorph_symm_apply I ∞ c₀ y
      have hφ_eq : φ w = (extChartAt I c₀).symm (q (h w)) :=
        extChartPartialDiffeomorph_symm_apply I ∞ c₀ (q (h w))
      have hmf_s : mfderivWithin 𝓘(ℝ, E) I (extChartAt I c₀).symm (Set.range I) (q (h w)) =
          mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) := by
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (Set.range I) (q (h w)) :=
          (isOpen_interior.uniqueMDiffOn _ (mem_interior.mpr ⟨e₀.target, fun y hy ↦
            (extChartAt_target I c₀ ▸ (extChartPartialDiffeomorph_target I ∞ c₀ ▸
              interior_subset) hy).2, e₀.open_target, hqh_w⟩)).mono interior_subset
        rw [mfderivWithin_eq_mfderiv hu (hes_d.congr_of_eventuallyEq hsymm_eq.symm)]
        exact hsymm_eq.symm.mfderiv_eq
      rw [h1, hmf_s, ← hφ_eq]
      exact he_left _
    have hcomm_1 : mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I =
        J (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ)) := by
      rw [hφd.mfderiv]
      change mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w Complex.I)) =
        J (φ w) (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w 1)))
      rw [hh_hol w hw]
      have hTA : T₀ (A (h w) (fderiv ℝ h w 1)) =
          J.inChart c₀ (q (h w)) (T₀ (fderiv ℝ h w 1)) := by simp [A]
      rw [hTA]
      exact hj_inChart _
    have hcomm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) I φ w (Complex.I * v) =
        J (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w v) := by
      intro v
      let e1 : TangentSpace 𝓘(ℝ, ℂ) w := (1 : ℂ)
      let eI : TangentSpace 𝓘(ℝ, ℂ) w := Complex.I
      have hv : (v : TangentSpace 𝓘(ℝ, ℂ) w) = v.re • e1 + v.im • eI := by
        change v = v.re • (1 : ℂ) + v.im • Complex.I
        apply Complex.ext <;> simp
      have hIv : ((Complex.I * v : ℂ) : TangentSpace 𝓘(ℝ, ℂ) w) =
          (-v.im : ℝ) • e1 + (v.re : ℝ) • eI := by
        change Complex.I * v = (-v.im : ℝ) • (1 : ℂ) + (v.re : ℝ) • Complex.I
        apply Complex.ext <;> simp
      rw [hIv]
      conv_rhs => rw [hv]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change (-v.im) • mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ) +
        v.re • mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I =
        J.toEndomorphism (φ w) (v.re • mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ) +
          v.im • mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I)
      rw [hcomm_1, map_add, map_smul, map_smul]
      change _ = _ + v.im • J (φ w) (J (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ)))
      rw [J.apply_apply, smul_neg, neg_smul, add_comm]
    have hΘ_inv : (fderiv ℝ Θ.symm (ψ 0 + w)).IsInvertible := by
      set z := Θ.symm (ψ 0 + w)
      obtain ⟨Lz, hLz⟩ := hψ_inv z
        (ball_subset_closedBall (ball_subset_ball (by norm_num) (hΘ_sub (Θ.map_target hw'))))
      refine ⟨Lz.symm, ?_⟩
      have hΘsd : DifferentiableAt ℝ Θ.symm (ψ 0 + w) :=
        (hΘ_symm_c1.contDiffAt (Θ.open_target.mem_nhds hw')).differentiableAt one_ne_zero
      have hψd : DifferentiableAt ℝ ψ z := hLz.hasFDerivAt.differentiableAt
      have hid : id =ᶠ[𝓝 (ψ 0 + w)] ψ ∘ Θ.symm :=
        eventually_of_mem (Θ.open_target.mem_nhds hw') fun y hy ↦ by
          simp [← hΘ_eq, Θ.right_inv hy]
      have hcomp := ((hψd.hasFDerivAt.comp (ψ 0 + w) hΘsd.hasFDerivAt).congr_of_eventuallyEq
        hid).unique (hasFDerivAt_id (ψ 0 + w))
      rw [hLz.hasFDerivAt.fderiv] at hcomp
      ext u
      have := DFunLike.congr_fun hcomp u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe] at this
      exact Lz.symm_apply_eq.mpr this.symm
    obtain ⟨LΘ, hLΘ⟩ := hΘ_inv
    have hh_inv : (fderiv ℝ h w).IsInvertible := by
      let Sε : ℂ ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.equivOfInverse
          (ε • ContinuousLinearMap.id ℝ ℂ) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)
          (fun u ↦ by
            simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
              inv_mul_cancel₀ hεpos.ne', one_smul])
          (fun u ↦ by
            simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
              mul_inv_cancel₀ hεpos.ne', one_smul])
      refine ⟨LΘ.trans Sε, ?_⟩
      have hhd_eq : fderiv ℝ h w = ε • fderiv ℝ Θ.symm (ψ 0 + w) := by
        have h1 : HasFDerivAt (fun u : ℂ ↦ ψ 0 + u) (ContinuousLinearMap.id ℝ ℂ) w :=
          (hasFDerivAt_id w).const_add (ψ 0)
        have hΘsd : DifferentiableAt ℝ Θ.symm (ψ 0 + w) :=
          (hΘ_symm_c1.contDiffAt (Θ.open_target.mem_nhds hw')).differentiableAt one_ne_zero
        have h2 : HasFDerivAt (fun u : ℂ ↦ Θ.symm (ψ 0 + u))
            (fderiv ℝ Θ.symm (ψ 0 + w)) w := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            hΘsd.hasFDerivAt.comp w h1
        exact (h2.const_smul ε).fderiv
      rw [hhd_eq, ← hLΘ]
      ext u; simp [Sε]
    let Les : E ≃L[ℝ] TangentSpace I (φ w) :=
      ContinuousLinearEquiv.equivOfInverse
        (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))) (mfderiv I 𝓘(ℝ, E) e₀ (φ w))
        (fun v ↦ e₀.mfderiv_apply_mfderiv_symm_apply (by simp) hqh_w v)
        (fun v ↦ by
          have h1 := e₀.mfderiv_symm_apply_mfderiv_apply (by simp) (e₀.map_target hqh_w) v
          rwa [e₀.right_inv hqh_w] at h1)
    obtain ⟨Lh, hLh⟩ := hh_inv
    refine ⟨isPseudoholomorphicAt_of_hasMFDerivAt hφd fun v ↦ ?_, ?_⟩
    · let vc : ℂ := v
      rw [← hφd.mfderiv]
      change mfderiv 𝓘(ℝ, ℂ) I φ w (riemannSurfaceJ ℂ w vc) =
        J (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w vc)
      rw [riemannSurfaceJ_apply, smul_eq_mul]
      exact hcomm vc
    · refine ⟨(Lh.trans T₀).trans Les, ?_⟩
      ext u
      let uc : ℂ := u
      rw [hφd.mfderiv]
      change Les (T₀ (Lh uc)) =
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w uc))
      rw [← DFunLike.congr_fun hLh uc]
      rfl
  exact ⟨r, φ, hr, hφ0, hφ_smooth, hφ_openEmb,
    fun w hw ↦ (hφ_hol_and_inv w hw).1, fun w hw ↦ (hφ_hol_and_inv w hw).2⟩

end IsothermalDiscs

/-! ### 3. Glued Complex-Analytic Riemann Surface Structure -/

section IsothermalRiemannSurface

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Underlying type of a boundaryless smooth two-dimensional almost complex manifold `(M, J)`,
equipped with the complex-analytic Riemann surface atlas glued from local isothermal discs. -/
@[ext]
structure IsothermalRiemannSurface
    (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E = 2) where
  /-- Wrap a point of `M` in `IsothermalRiemannSurface J hE`. -/
  ofPoint ::
  /-- Underlying point in `M`. -/
  toPoint : M

namespace IsothermalRiemannSurface

section PointEquiv

variable (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E = 2)

@[simp]
theorem toPoint_ofPoint (x : M) : (ofPoint (J := J) (hE := hE) x).toPoint = x := by rfl

@[simp]
theorem ofPoint_toPoint (p : IsothermalRiemannSurface J hE) : ofPoint p.toPoint = p := by rfl

/-- Underlying equivalence `IsothermalRiemannSurface J hE ≃ M`. -/
def toPointEquiv : IsothermalRiemannSurface J hE ≃ M :=
  ⟨toPoint, ofPoint, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem toPointEquiv_apply (p : IsothermalRiemannSurface J hE) :
    toPointEquiv J hE p = p.toPoint := by rfl

@[simp, grind =]
theorem toPointEquiv_symm_apply (x : M) : (toPointEquiv J hE).symm x = ofPoint x := by rfl

/-- Topology on `IsothermalRiemannSurface J hE` induced by
`toPoint : IsothermalRiemannSurface J hE → M`. -/
instance instTopologicalSpace : TopologicalSpace (IsothermalRiemannSurface J hE) :=
  TopologicalSpace.induced toPoint ‹TopologicalSpace M›

/-- Canonical homeomorphism `IsothermalRiemannSurface J hE ≃ₜ M`. -/
def toPointHomeomorph : IsothermalRiemannSurface J hE ≃ₜ M :=
  ⟨toPointEquiv J hE, continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

@[simp, grind =]
theorem coe_toPointHomeomorph : ⇑(toPointHomeomorph J hE) = toPoint := by rfl

@[simp, grind =]
theorem coe_toPointHomeomorph_symm : ⇑(toPointHomeomorph J hE).symm = ofPoint := by rfl

/-- Hausdorff separation on `IsothermalRiemannSurface J hE` inherited from `M`. -/
instance instT2Space [T2Space M] : T2Space (IsothermalRiemannSurface J hE) :=
  (toPointHomeomorph J hE).symm.t2Space

/-- Compactness of `IsothermalRiemannSurface J hE` inherited from `M`. -/
instance instCompactSpace [CompactSpace M] : CompactSpace (IsothermalRiemannSurface J hE) :=
  (toPointHomeomorph J hE).symm.compactSpace

/-- Connectedness of `IsothermalRiemannSurface J hE` inherited from `M`. -/
instance instConnectedSpace [ConnectedSpace M] :
    ConnectedSpace (IsothermalRiemannSurface J hE) where
  isPreconnected_univ := by
    rw [← (toPointHomeomorph J hE).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (toPointHomeomorph J hE).symm.continuous.continuousOn
  toNonempty := (toPointEquiv J hE).nonempty_congr.mpr inferInstance

/-- Nontriviality of `IsothermalRiemannSurface J hE` inherited from `M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (IsothermalRiemannSurface J hE) :=
  (toPointEquiv J hE).nontrivial

end PointEquiv

variable [BoundarylessManifold I M]
  (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E = 2)

private def chartRadius (x : M) : ℝ :=
  (exists_isothermalDisc J hE x).choose

private def chartMap (x : M) : ℂ → M :=
  (exists_isothermalDisc J hE x).choose_spec.choose

private lemma chartMap_spec (x : M) :
    0 < chartRadius J hE x ∧ chartMap J hE x 0 = x ∧
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (chartMap J hE x) (ball (0 : ℂ) (chartRadius J hE x)) ∧
    IsOpenEmbedding (fun z : ball (0 : ℂ) (chartRadius J hE x) ↦ chartMap J hE x z.1) ∧
    (∀ z ∈ ball (0 : ℂ) (chartRadius J hE x),
      IsPseudoholomorphicAt (riemannSurfaceJ ℂ) J (chartMap J hE x) z) ∧
    ∀ z ∈ ball (0 : ℂ) (chartRadius J hE x),
      (mfderiv 𝓘(ℝ, ℂ) I (chartMap J hE x) z).IsInvertible :=
  (exists_isothermalDisc J hE x).choose_spec.choose_spec

private def discOpens (x : M) : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) (chartRadius J hE x), isOpen_ball⟩

private def pieceMap (x : M) (z : discOpens J hE x) : IsothermalRiemannSurface J hE :=
  ofPoint (chartMap J hE x z.1)

private lemma isOpenEmbedding_pieceMap (x : M) : IsOpenEmbedding (pieceMap J hE x) :=
  (toPointHomeomorph J hE).symm.isOpenEmbedding.comp (chartMap_spec J hE x).2.2.2.1

private lemma cover_pieceMap (p : IsothermalRiemannSurface J hE) :
    ∃ (x : M) (z : discOpens J hE x), pieceMap J hE x z = p :=
  ⟨p.toPoint, ⟨0, mem_ball_self (chartMap_spec J hE p.toPoint).1⟩,
    IsothermalRiemannSurface.ext (chartMap_spec J hE p.toPoint).2.1⟩

private lemma contMDiff_toPoint_comp_pieceMap (x : M) :
    ContMDiff 𝓘(ℝ, ℂ) I ∞ (toPoint ∘ pieceMap J hE x) := fun z ↦
  ((chartMap_spec J hE x).2.2.1.contMDiffAt (isOpen_ball.mem_nhds z.2)).comp z
    (contMDiff_subtype_val z)

private lemma isPseudoholomorphicAt_toPoint_comp_pieceMap (x : M) (z : discOpens J hE x) :
    IsPseudoholomorphicAt (riemannSurfaceJ (discOpens J hE x)) J
      (toPoint ∘ pieceMap J hE x) z := by
  have hsub : IsPseudoholomorphicAt (riemannSurfaceJ (discOpens J hE x)) (riemannSurfaceJ ℂ)
      (Subtype.val : discOpens J hE x → ℂ) z :=
    isPseudoholomorphicAt_riemannSurfaceJ_iff.mpr
      ((contMDiff_subtype_val (I := 𝓘(ℂ)) (U := discOpens J hE x)).mdifferentiable one_ne_zero z)
  exact ((chartMap_spec J hE x).2.2.2.2.1 z.1 z.2).comp hsub

private lemma isLocalDiffeomorph_toPoint_comp_pieceMap (x : M) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ (toPoint ∘ pieceMap J hE x) := by
  have : BoundarylessManifold 𝓘(ℝ, ℂ) (discOpens J hE x) := inferInstance
  refine isLocalDiffeomorph_of_mfderiv_eq (contMDiff_toPoint_comp_pieceMap J hE x)
    (by simp) fun z ↦ ?_
  let e₁ : TangentSpace 𝓘(ℝ, ℂ) z ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.1 :=
    (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) z).mfderivToContinuousLinearEquiv
      (by simp)
  have he₁ : (e₁ : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.1) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : discOpens J hE x → ℂ) z :=
    (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) z).mfderivToContinuousLinearEquiv_coe
      (by simp)
  obtain ⟨e₂, he₂⟩ := (chartMap_spec J hE x).2.2.2.2.2 z.1 z.2
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) I (chartMap J hE x) z.1 :=
    ((chartMap_spec J hE x).2.2.1.contMDiffAt (isOpen_ball.mem_nhds z.2)).mdifferentiableAt
      (by simp)
  have hsd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : discOpens J hE x → ℂ) z :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) z).mdifferentiableAt (by simp)
  refine ⟨e₁.trans e₂, ?_⟩
  change (e₁.trans e₂ : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (chartMap J hE x z.1)) =
    mfderiv 𝓘(ℝ, ℂ) I ((chartMap J hE x) ∘ Subtype.val) z
  rw [mfderiv_comp z hφd hsd, ← he₁, ← he₂]
  exact ContinuousLinearEquiv.comp_coe e₁ e₂

private lemma holomorphic_overlap_deck (x y : M) (u : discOpens J hE x) (v : discOpens J hE y)
    (huv : pieceMap J hE x u = pieceMap J hE y v) :
    ∃ T : discOpens J hE x → discOpens J hE y,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T u ∧ pieceMap J hE y ∘ T =ᶠ[𝓝 u] pieceMap J hE x := by
  let fx : discOpens J hE x → M := toPoint ∘ pieceMap J hE x
  let fy : discOpens J hE y → M := toPoint ∘ pieceMap J hE y
  have hfuv : fx u = fy v := congrArg toPoint huv
  have hloc_v : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ fy v :=
    isLocalDiffeomorph_toPoint_comp_pieceMap J hE y v
  let T : discOpens J hE x → discOpens J hE y := hloc_v.localInverse ∘ fx
  have hfx_smooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ fx := contMDiff_toPoint_comp_pieceMap J hE x
  have hfeq : fy ∘ T =ᶠ[𝓝 u] fx :=
    (hfuv ▸ hloc_v.localInverse_eventuallyEq_right).comp_tendsto hfx_smooth.continuous.continuousAt
  have hpeq : pieceMap J hE y ∘ T =ᶠ[𝓝 u] pieceMap J hE x :=
    hfeq.mono fun _ hz ↦ IsothermalRiemannSurface.ext hz
  let W₁ : Set (discOpens J hE x) := fx ⁻¹' hloc_v.localInverse.source
  have hW₁_open : IsOpen W₁ := hloc_v.localInverse.open_source.preimage hfx_smooth.continuous
  have huW₁ : u ∈ W₁ := by
    change fx u ∈ hloc_v.localInverse.source
    rw [hfuv]
    exact hloc_v.localInverse_mem_source
  have hT_smooth_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T W₁ := fun z hz ↦
    ((hloc_v.contMDiffOn_localInverse.contMDiffAt
      (hloc_v.localInverse.open_source.mem_nhds hz)).comp z (hfx_smooth z)).contMDiffWithinAt
  have hfeq_on : ∀ z ∈ W₁, fy (T z) = fx z := fun _ hz ↦ hloc_v.localInverse_right_inv hz
  have hT_holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T W₁ := fun z hz ↦ by
    refine MDifferentiableAt.mdifferentiableWithinAt
      (isPseudoholomorphicAt_riemannSurfaceJ_iff.mp ?_)
    have hcomp_eq : fy ∘ T =ᶠ[𝓝 z] fx :=
      Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hz) hfeq_on
    have hcomp_ph : IsPseudoholomorphicAt (riemannSurfaceJ (discOpens J hE x)) J (fy ∘ T) z := by
      obtain ⟨f', hf', hlin⟩ := isPseudoholomorphicAt_iff_isComplexLinearMap.mp
        (isPseudoholomorphicAt_toPoint_comp_pieceMap J hE x z)
      exact isPseudoholomorphicAt_iff_isComplexLinearMap.mpr
        ⟨f', hf'.congr_of_eventuallyEq hcomp_eq, by rwa [Function.comp_apply, hfeq_on z hz]⟩
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I fy (T z)) :=
      ((isLocalDiffeomorph_toPoint_comp_pieceMap J hE y (T z)).mfderivToContinuousLinearEquiv
        (by simp)).injective
    have hT_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T z :=
      (hT_smooth_on.contMDiffAt (hW₁_open.mem_nhds hz)).mdifferentiableAt (by simp)
    exact hcomp_ph.of_comp (isPseudoholomorphicAt_toPoint_comp_pieceMap J hE y (T z)) hinj hT_mdiff
  exact ⟨T, (hT_holo.contMDiffOn (n := ω) hW₁_open).contMDiffAt (hW₁_open.mem_nhds huW₁), hpeq⟩

/-- Complex chart atlas on `IsothermalRiemannSurface J hE` glued from isothermal discs. -/
@[instance_reducible]
def instChartedSpaceComplex : ChartedSpace ℂ (IsothermalRiemannSurface J hE) :=
  chartedSpaceOfIsOpenEmbedding (H := ℂ)
    (isOpenEmbedding_pieceMap J hE) (cover_pieceMap J hE)

attribute [instance] instChartedSpaceComplex

/-- `IsothermalRiemannSurface J hE` is a complex-analytic (`C^ω` over `ℂ`) Riemann surface. -/
instance instIsManifoldComplexOmega : IsManifold 𝓘(ℂ) ω (IsothermalRiemannSurface J hE) :=
  isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
    (isOpenEmbedding_pieceMap J hE) (cover_pieceMap J hE) (holomorphic_overlap_deck J hE)

instance instIsManifoldComplexTop : IsManifold 𝓘(ℂ) ∞ (IsothermalRiemannSurface J hE) :=
  IsManifold.of_ne_zero ∞ (m := ω) (by simp) inferInstance

instance instIsManifoldRealTop : IsManifold 𝓘(ℝ, ℂ) ∞ (IsothermalRiemannSurface J hE) :=
  IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by simp) inferInstance

private lemma isLocalDiffeomorph_pieceMap_complex (x : M) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (pieceMap J hE x) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
    (isOpenEmbedding_pieceMap J hE) (cover_pieceMap J hE) (holomorphic_overlap_deck J hE) x

private lemma isLocalDiffeomorph_pieceMap_real (x : M) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pieceMap J hE x) := fun z ↦ by
  have : Nonempty (discOpens J hE x) := ⟨z⟩
  let Φc : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) (discOpens J hE x) (IsothermalRiemannSurface J hE) ω :=
    partialDiffeomorphOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
      (isOpenEmbedding_pieceMap J hE) (cover_pieceMap J hE) (holomorphic_overlap_deck J hE) x
  let Φr : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (discOpens J hE x) (IsothermalRiemannSurface J hE) ∞ :=
    { toPartialEquiv := Φc.toPartialEquiv
      open_source := Φc.open_source
      open_target := Φc.open_target
      contMDiffOn_toFun := by simpa using (Φc.contMDiffOn_toFun.restrictScalars ℝ).of_le le_top
      contMDiffOn_invFun := by simpa using (Φc.contMDiffOn_invFun.restrictScalars ℝ).of_le le_top }
  have hmem : z ∈ Φr.source := by
    change z ∈ Φc.source
    simp [Φc]
  have heq : EqOn (pieceMap J hE x) Φr Φr.source := fun w _ ↦ by
    change pieceMap J hE x w = Φc w
    simp [Φc]
  exact isLocalDiffeomorphAt_of_eqOn (Φ := Φr) hmem heq

private lemma isLocalDiffeomorph_toPoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ (toPoint : IsothermalRiemannSurface J hE → M) :=
  (isLocalDiffeomorph_iff_forall_comp (cover_pieceMap J hE)
    (isLocalDiffeomorph_pieceMap_real J hE)).mpr (isLocalDiffeomorph_toPoint_comp_pieceMap J hE)

/-- The underlying identity map `IsothermalRiemannSurface J hE → M` is a real `C^∞` diffeomorphism
from the isothermal Riemann surface to `M`. -/
def toPointDiffeomorph : IsothermalRiemannSurface J hE ≃ₘ^∞⟮𝓘(ℝ, ℂ), I⟯ M :=
  (isLocalDiffeomorph_toPoint J hE).diffeomorphOfBijective (toPointEquiv J hE).bijective

@[simp, grind =]
theorem coe_toPointDiffeomorph : ⇑(toPointDiffeomorph J hE) = toPoint :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

@[simp, grind =]
theorem toPointDiffeomorph_apply (p : IsothermalRiemannSurface J hE) :
    toPointDiffeomorph J hE p = p.toPoint := by rw [coe_toPointDiffeomorph]

@[simp, grind =]
theorem toPointDiffeomorph_symm_apply (x : M) :
    (toPointDiffeomorph J hE).symm x = ofPoint x := by
  apply (toPointDiffeomorph J hE).injective
  change toPointDiffeomorph J hE ((toPointDiffeomorph J hE).symm x) =
    toPointDiffeomorph J hE (ofPoint x)
  rw [(toPointDiffeomorph J hE).apply_symm_apply, toPointDiffeomorph_apply, toPoint_ofPoint]

/-- `toPointDiffeomorph` intertwines multiplication by `I` on `IsothermalRiemannSurface J hE` with
`J` on `M`. -/
theorem isPseudoholomorphic_toPointDiffeomorph :
    IsPseudoholomorphic (riemannSurfaceJ (IsothermalRiemannSurface J hE)) J
      (toPointDiffeomorph J hE) := by
  rw [coe_toPointDiffeomorph, isPseudoholomorphic_iff]
  intro p
  obtain ⟨x, z, rfl⟩ := cover_pieceMap J hE p
  have hcomp_ph := isPseudoholomorphicAt_toPoint_comp_pieceMap J hE x z
  have hpiece_ph : IsPseudoholomorphicAt (riemannSurfaceJ (discOpens J hE x))
      (riemannSurfaceJ (IsothermalRiemannSurface J hE)) (pieceMap J hE x) z :=
    isPseudoholomorphicAt_riemannSurfaceJ_iff.mpr
      ((isLocalDiffeomorph_pieceMap_complex J hE x z).mdifferentiableAt (by simp))
  have hpiece_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pieceMap J hE x) z) :=
    ((isLocalDiffeomorph_pieceMap_real J hE x z).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  have hto_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) I toPoint (pieceMap J hE x z) :=
    (isLocalDiffeomorph_toPoint J hE (pieceMap J hE x z)).mdifferentiableAt (by simp)
  refine isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hto_mdiff, fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hpiece_surj v
  have hchain (w : TangentSpace 𝓘(ℝ, ℂ) z) :
      mfderiv 𝓘(ℝ, ℂ) I (toPoint ∘ pieceMap J hE x) z w =
        mfderiv 𝓘(ℝ, ℂ) I toPoint (pieceMap J hE x z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pieceMap J hE x) z w) := by
    rw [mfderiv_comp z hto_mdiff hpiece_ph.mdifferentiableAt, ContinuousLinearMap.comp_apply]
  have hcomm := hcomp_ph.mfderiv_apply_commute u
  rw [Function.comp_apply] at hcomm
  rw [← hpiece_ph.mfderiv_apply_commute u, ← hchain, hcomm, hchain]

/-- **Conformal local diffeomorphism from a holomorphic local biholomorphism**: for the canonical
`+π/2`-rotation almost complex structure `o.almostComplexStructure` of an oriented smooth
Riemannian surface `(M, g, o)`, composing any holomorphic local biholomorphism `Ψ : U → M_J` from an
open subset `U ⊆ ℂ` with `toPointDiffeomorph` yields a real `C^∞` local diffeomorphism whose
differential at every `z ∈ U` sends `1` and `I` to nonzero orthogonal tangent vectors of equal
Riemannian norm. -/
theorem conformal_of_holomorphic_localDiffeomorph [FiniteDimensional ℝ E]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (o : Manifold.Orientation I M (Fin 2)) (hE : Module.finrank ℝ E = 2)
    (U : TopologicalSpace.Opens ℂ)
    {Ψ : U → IsothermalRiemannSurface o.almostComplexStructure hE}
    (hΨ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ Ψ) :
    let φ : U → M := toPointDiffeomorph o.almostComplexStructure hE ∘ Ψ
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ φ ∧
      ∀ z : U,
        mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ) ≠ 0 ∧
        mfderiv 𝓘(ℝ, ℂ) I φ z Complex.I =
          o.almostComplexStructure (φ z) (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ)) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ)) =
          inner ℝ (mfderiv 𝓘(ℝ, ℂ) I φ z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I φ z Complex.I) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I φ z Complex.I) = 0 := by
  intro φ
  have hΨ_real : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ := fun z ↦ (hΨ z).restrictScalars ℝ
  have hφ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ φ := fun z ↦
    (hΨ_real z).comp I M ((toPointDiffeomorph o.almostComplexStructure hE).isLocalDiffeomorph (Ψ z))
  have hΨ_ph : IsPseudoholomorphic (riemannSurfaceJ U)
      (riemannSurfaceJ (IsothermalRiemannSurface o.almostComplexStructure hE)) Ψ :=
    isPseudoholomorphic_riemannSurfaceJ_iff.mpr (hΨ.contMDiff.mdifferentiable (by simp))
  have hφ_ph : IsPseudoholomorphic (riemannSurfaceJ U) o.almostComplexStructure φ :=
    (isPseudoholomorphic_toPointDiffeomorph o.almostComplexStructure hE).comp hΨ_ph
  refine ⟨hφ_loc, fun z ↦ ?_⟩
  have h1_ne : mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ) ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℂ)) (((hφ_loc z).mfderivToContinuousLinearEquiv (by simp)).injective
      (h0.trans (map_zero _).symm))
  have hI_eq : mfderiv 𝓘(ℝ, ℂ) I φ z Complex.I =
      o.almostComplexStructure (φ z) (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ)) := by
    let e1 : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)
    have hcomm := (hφ_ph.isPseudoholomorphicAt z).mfderiv_apply_commute e1
    have hJ1 : riemannSurfaceJ U z e1 = Complex.I :=
      (riemannSurfaceJ_apply z (1 : ℂ)).trans (mul_one Complex.I)
    rw [hJ1] at hcomm
    exact hcomm
  refine ⟨h1_ne, hI_eq, ?_, ?_⟩
  · rw [hI_eq, o.almostComplexStructure_inner]
  · rw [hI_eq, real_inner_comm, o.almostComplexStructure_inner_self]

end IsothermalRiemannSurface

end IsothermalRiemannSurface

end TauCeti
