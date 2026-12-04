module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.SimplicialLagrangeInterp

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Simplicial Lagrange Approximation and Conforming Galerkin Poisson Error Bounds

Develops global `L^2(Ω)` and `H^1(Ω)` interpolation error estimates and conforming degree-`k`
(`1 ≤ k`) Galerkin finite element error analysis for the planar Dirichlet Poisson problem on
`Vec2 = EuclideanSpace ℝ (Fin 2)`:

1. **Global simplicial Lagrange interpolation error bounds**: domain-independent `L^2(Ω)` and
   `H^1(Ω)` seminorm approximation bounds `exists_global_lagrangeInterp_approx_bound` on
   `σ`-shape-regular conforming triangulations of bounded Lipschitz regular-open planar domains.
2. **Conforming Galerkin Poisson well-posedness and optimal error estimates**: discrete Galerkin
   formulation `IsConformingPoissonSol` on `conformingLagrangeZeroSpace`, Lax–Milgram existence and
   uniqueness `existsUnique_isConformingPoissonSol`, Céa's `H^1` seminorm and full `W^{1, 2}(Ω)`
   error estimates `exists_conforming_poisson_h1_seminorm_error_bound` and
   `exists_conforming_poisson_h1_error_bound`, and the Aubin–Nitsche `L^2(Ω)` duality estimate
   `exists_conforming_poisson_l2_error_bound` under `H^2` elliptic regularity.

## Main declarations

* `FiniteElement.SimplicialSobolev.exists_global_lagrangeInterp_approx_bound`,
  `FiniteElement.SimplicialSobolev.IsConformingPoissonSol`,
  `FiniteElement.SimplicialSobolev.isConformingPoissonSol_def`,
  `FiniteElement.SimplicialSobolev.isConformingPoissonSol_iff`,
  `FiniteElement.SimplicialSobolev.HasPoissonH2Regularity`,
  `FiniteElement.SimplicialSobolev.hasPoissonH2Regularity_def`,
  `FiniteElement.SimplicialSobolev.hasPoissonH2Regularity_iff`,
  `FiniteElement.SimplicialSobolev.existsUnique_isConformingPoissonSol`,
  `FiniteElement.SimplicialSobolev.exists_conforming_poisson_h1_seminorm_error_bound`,
  `FiniteElement.SimplicialSobolev.exists_conforming_poisson_h1_error_bound`,
  `FiniteElement.SimplicialSobolev.exists_conforming_poisson_l2_error_bound`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

section GlobalApproxAndPoissonError

private lemma integrable_norm_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure Vec2}
    (f : Lp E 2 μ) : Integrable (fun x ↦ ‖(f : Vec2 → E) x‖ ^ 2) μ := by
  simpa using (Lp.memLp f).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top

private lemma norm_l2_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Vec2} (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : Vec2 → E) x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private lemma triangle_lagrange_l2_sq_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (u : TauCeti.Wkp volume Omega 2 m)
    (Ih : conformingLagrangeSpace Omega mesh k)
    (hbp : brokenPolyAt ⟨TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2),
      mem_conformingLagrangeSpace_iff.mp Ih.2⟩ hT =
      triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u)) :
    ∫ x in openTriangle T,
        ‖(TauCeti.Wkp.value m u - TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2)) x‖ ^ 2 =
      sobolevSeminorm (openTriangleOpens T) 0 m (Nat.zero_le m)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u))) ^
          2 := by
  let uT := TauCeti.Wkp.restrictL (hsub T hT) m u
  let pT := polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
    (triangleLagrangeInterpWkp k hk T hm uT)
  rw [sobolevSeminorm_zero_order (openTriangleOpens T) m (Nat.zero_le m) (uT - pT), norm_l2_sq]
  refine integral_congr_ae ?_
  have hsub_val : TauCeti.Wkp.value m (uT - pT) =
      TauCeti.Wkp.value m uT - TauCeti.Wkp.value m pT := by
    rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
  have h1 := ae_restrict_of_ae_restrict_of_subset (hsub T hT)
    (Lp.coeFn_sub (TauCeti.Wkp.value m u) (TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2)))
  have h2 := Lp.coeFn_sub (TauCeti.Wkp.value m uT) (TauCeti.Wkp.value m pT)
  have h3 := TauCeti.Wkp.value_restrictL_ae (hsub T hT) m u
  have h4 := brokenPolyAt_ae (fun _ hT' ↦ hsub _ hT')
    ⟨TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2),
      mem_conformingLagrangeSpace_iff.mp Ih.2⟩ hT
  have h5 := value_polyFunToWkpLM_ae (openTriangleOpens T) (isBounded_openTriangle T) m k
    (triangleLagrangeInterpWkp k hk T hm uT)
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, Pi.sub_apply, hsub_val, hx2, Pi.sub_apply, hx3, hx4, hbp, hx5]

private lemma triangle_lagrange_h1_sq_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (u : TauCeti.Wkp volume Omega 2 m)
    (Ih : conformingLagrangeSpace Omega mesh k)
    (hbp : brokenPolyAt ⟨TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2),
      mem_conformingLagrangeSpace_iff.mp Ih.2⟩ hT =
      triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u)) :
    ∫ x in openTriangle T,
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) -
          TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)) x‖ ^ 2 =
      sobolevSeminorm (openTriangleOpens T) 1 m (by omega)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u))) ^
          2 := by
  let uT := TauCeti.Wkp.restrictL (hsub T hT) m u
  let pT := polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
    (triangleLagrangeInterpWkp k hk T hm uT)
  have hlo (U : Opens Vec2) (w : TauCeti.Wkp volume U 2 m) :
      TauCeti.Wkp.lowerOrder 1 (lowerOrderN U (by omega : 2 ≤ m) w) =
        lowerOrderN U (by omega) w :=
    TauCeti.Wkp.ext 1 (by
      rw [← TauCeti.Wkp.value_succ 1 (lowerOrderN U (by omega : 2 ≤ m) w),
        value_lowerOrderN, value_lowerOrderN])
  rw [sobolevSeminorm_succ_order (openTriangleOpens T) 0 m (by omega) (uT - pT), norm_l2_sq]
  refine integral_congr_ae ?_
  have hgrad_u : (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) : Vec2 → Vec2) =ᵐ[
        volume.restrict (openTriangle T)]
      fun x : Vec2 ↦ TauCeti.Wkp.iteratedGradient 0
        (lowerOrderN (openTriangleOpens T) (by omega) uT) x := by
    have hw_eq : TauCeti.W1p.restrictL (hsub T hT)
        (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) =
        TauCeti.Wkp.firstOrder 1 (lowerOrderN (openTriangleOpens T) (by omega) uT) := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      filter_upwards [TauCeti.W1p.value_restrictL_ae (hsub T hT)
          (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)),
        TauCeti.Wkp.value_restrictL_ae (hsub T hT) m u] with x hx1 hx2
      rw [hx1, TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_firstOrder,
        value_lowerOrderN, value_lowerOrderN, hx2]
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (hsub T hT)
        (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u))] with x hx
    rw [← hx, hw_eq, TauCeti.Wkp.gradient_firstOrder_one, hlo]
  have hgrad_pT : (TauCeti.Wkp.iteratedGradient 0
      (lowerOrderN (openTriangleOpens T) (by omega) pT) : Vec2 → Vec2) =ᵐ[
        volume.restrict (openTriangle T)]
      fun x : Vec2 ↦ ∇ (triangleLagrangeInterpWkp k hk T hm uT : Vec2 → ℝ) x := by
    have hw_p2 := TauCeti.W1p.hasWeakFDerivOn
      (TauCeti.Wkp.firstOrder 1 (lowerOrderN (openTriangleOpens T) (by omega) pT))
    rw [TauCeti.Wkp.value_firstOrder, value_lowerOrderN, TauCeti.Wkp.gradient_firstOrder_one,
      hlo] at hw_p2
    have hpv := value_polyFunToWkpLM_ae (openTriangleOpens T) (isBounded_openTriangle T) m k
      (triangleLagrangeInterpWkp k hk T hm uT)
    filter_upwards [(hw_p2.congr_ae hpv).ae_eq (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((contDiff_of_mem_polyFunSubmodule
        (triangleLagrangeInterpWkp k hk T hm uT).2).of_le (by simp)).contDiffOn)] with x hx
    exact (InnerProductSpace.toDual ℝ Vec2).injective (ContinuousLinearMap.ext fun w ↦ by
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
        using DFunLike.congr_fun hx w)
  have h1 := ae_restrict_of_ae_restrict_of_subset (hsub T hT)
    (Lp.coeFn_sub
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)))
      (TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)))
  have h2 := Lp.coeFn_sub
    (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openTriangleOpens T) (by omega) uT))
    (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openTriangleOpens T) (by omega) pT))
  have hsub_ig : TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openTriangleOpens T) (by omega)
      (uT - pT)) =
      TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openTriangleOpens T) (by omega) uT) -
      TauCeti.Wkp.iteratedGradient 0 (lowerOrderN (openTriangleOpens T) (by omega) pT) := by
    rw [lowerOrderN_sub, ← TauCeti.Wkp.iteratedGradientL_apply, map_sub,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  filter_upwards [h1, h2, hgrad_u, gradient_ae_eq_of_mem_conformingLagrangeSpace hconf hreg Ih.2 hT,
    hgrad_pT] with x hs1 hs2 hgu hgi hgp
  rw [hs1, Pi.sub_apply, hgu, hgi, hbp, hsub_ig, hs2, Pi.sub_apply, hgp]

private lemma global_lagrange_l2_bound_aux {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {C₀ : ℝ}
    (hC₀ : 0 < C₀) {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hne : mesh.Nonempty)
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    (u : TauCeti.Wkp volume Omega 2 m) (Ih : conformingLagrangeSpace Omega mesh k)
    (hbp : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      brokenPolyAt ⟨TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2),
        mem_conformingLagrangeSpace_iff.mp Ih.2⟩ hT =
      triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u))
    (hrest_sq : sobolevSeminorm Omega m m le_rfl u ^ 2 =
      ∑ T ∈ mesh.attach, sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
        (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u) ^ 2)
    (hloc : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      sobolevSeminorm (openTriangleOpens T) 0 m (Nat.zero_le m)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm
              (TauCeti.Wkp.restrictL (hsub T hT) m u))) ≤
        C₀ * triangleDiam T ^ m *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T hT) m u)) :
    ‖TauCeti.Wkp.value m u - TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2)‖ ≤
      C₀ * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg hC₀.le (pow_nonneg (meshSize_pos hne).le _))
    (sobolevSeminorm_nonneg Omega m m le_rfl u))).mp ?_
  rw [norm_l2_sq (TauCeti.Wkp.value m u - TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2)),
    setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq _), ← Finset.sum_attach]
  have hsum0 : (C₀ * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u) ^ 2 =
      ∑ T ∈ mesh.attach,
        (C₀ * meshSize mesh hne ^ m * sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
          (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u)) ^ 2 := by
    rw [mul_pow, hrest_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ (mul_pow _ _ 2).symm
  rw [hsum0]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  rw [triangle_lagrange_l2_sq_eq hk hm hsub T.2 u Ih (hbp T.1 T.2)]
  refine pow_le_pow_left₀ (sobolevSeminorm_nonneg _ 0 m _ _) ?_ 2
  exact (hloc T.1 T.2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (triangleDiam_pos T.1).le
      (triangleDiam_le_meshSize hne T.2) _) hC₀.le)
    (sobolevSeminorm_nonneg _ m m le_rfl _))

private lemma global_lagrange_h1_bound_aux {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {C₁ : ℝ}
    (hC₁ : 0 < C₁) {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hne : mesh.Nonempty)
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    (u : TauCeti.Wkp volume Omega 2 m) (Ih : conformingLagrangeSpace Omega mesh k)
    (hbp : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      brokenPolyAt ⟨TauCeti.W1p.value (Ih : TauCeti.W1p volume Omega 2),
        mem_conformingLagrangeSpace_iff.mp Ih.2⟩ hT =
      triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u))
    (hrest_sq : sobolevSeminorm Omega m m le_rfl u ^ 2 =
      ∑ T ∈ mesh.attach, sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
        (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u) ^ 2)
    (hloc : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      sobolevSeminorm (openTriangleOpens T) 1 m (by omega)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm
              (TauCeti.Wkp.restrictL (hsub T hT) m u))) ≤
        C₁ * triangleDiam T ^ (m - 1) *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T hT) m u)) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) -
        TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)‖ ≤
      C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg hC₁.le (pow_nonneg (meshSize_pos hne).le _))
    (sobolevSeminorm_nonneg Omega m m le_rfl u))).mp ?_
  rw [norm_l2_sq
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) -
        TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)),
    setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq _), ← Finset.sum_attach]
  have hsum1 : (C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u) ^ 2 =
      ∑ T ∈ mesh.attach,
        (C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
          (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u)) ^ 2 := by
    rw [mul_pow, hrest_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ (mul_pow _ _ 2).symm
  rw [hsum1]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  rw [triangle_lagrange_h1_sq_eq hk hm hconf hreg hsub T.2 u Ih (hbp T.1 T.2)]
  refine pow_le_pow_left₀ (sobolevSeminorm_nonneg _ 1 m _ _) ?_ 2
  exact (hloc T.1 T.2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (triangleDiam_pos T.1).le
      (triangleDiam_le_meshSize hne T.2) _) hC₁.le)
    (sobolevSeminorm_nonneg _ m m le_rfl _))

/-- **Global simplicial Lagrange interpolation error bounds**: for `1 ≤ k`, `2 ≤ m ≤ k + 1`,
and `σ > 0`, there exist constants `C₀ > 0` and `C₁ > 0` depending only on `k`, `m`, and `σ` such
that for every `σ`-shape-regular conforming triangulation `mesh` (`hne : mesh.Nonempty`) of a
bounded Lipschitz regular-open planar domain `Omega` and every `u ∈ W^{m, 2}(Ω)`,
`‖u - I_h^k u‖_{L^2(Ω)} ≤ C₀ * h^m * |u|_{W^{m, 2}(Ω)}` and
`‖∇(u - I_h^k u)‖_{L^2(Ω)} ≤ C₁ * h^{m - 1} * |u|_{W^{m, 2}(Ω)}`. -/
theorem exists_global_lagrangeInterp_approx_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ k + 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
        (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
        (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
        (hOb : IsBounded (Omega : Set Vec2)) (hne : mesh.Nonempty),
        IsShapeRegularMesh σ mesh →
        ∀ (u : TauCeti.Wkp volume Omega 2 m),
        let Ih : TauCeti.W1p volume Omega 2 :=
          globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u
        ‖TauCeti.Wkp.value m u - TauCeti.W1p.value Ih‖ ≤
            C₀ * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u ∧
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u)) -
              TauCeti.W1p.gradient Ih‖ ≤
            C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u := by
  obtain ⟨C₀, hC₀, hloc0⟩ :=
    exists_local_lagrangeInterp_approx_bound k m 0 hk hm hmk (Nat.zero_le m) hσ
  obtain ⟨C₁, hC₁, hloc1⟩ := exists_local_lagrangeInterp_approx_bound k m 1 hk hm hmk (by omega) hσ
  refine ⟨C₀, hC₀, C₁, hC₁, fun {Omega mesh} hconf hreg hLip hOb hne hmesh u ↦ ?_⟩
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hrest_sq : sobolevSeminorm Omega m m le_rfl u ^ 2 =
      ∑ T ∈ mesh.attach, sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
        (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [sobolevSeminorm_succ_order, lowerOrderN_self,
      ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient j u),
      setIntegral_openTriangle_sum_eq hconf hreg
        (integrable_norm_sq (TauCeti.Wkp.iteratedGradient j u)), ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
        (by rw [one_smul]; exact Measure.restrict_mono (hsub T.1 T.2) le_rfl)
        (TauCeti.Wkp.iteratedGradient j u)] with x hx
    rw [TauCeti.Wkp.iteratedGradient_restrictL, hx]
  have hbp : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      brokenPolyAt ⟨TauCeti.W1p.value
        (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u : TauCeti.W1p volume Omega 2),
        mem_conformingLagrangeSpace_iff.mp
          (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).2⟩ hT =
      triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL (hsub T hT) m u) :=
    fun T hT ↦ brokenPolyAt_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u hT
  have hloc0' : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      sobolevSeminorm (openTriangleOpens T) 0 m (Nat.zero_le m)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm
              (TauCeti.Wkp.restrictL (hsub T hT) m u))) ≤
        C₀ * triangleDiam T ^ m *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T hT) m u) := fun T hT ↦ by
    have h0 := hloc0 T ((isShapeRegularMesh_iff σ mesh).mp hmesh T hT)
      (TauCeti.Wkp.restrictL (hsub T hT) m u)
    simpa only [Nat.sub_zero] using h0
  have hloc1' : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      sobolevSeminorm (openTriangleOpens T) 1 m (by omega)
        (TauCeti.Wkp.restrictL (hsub T hT) m u -
          polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm
              (TauCeti.Wkp.restrictL (hsub T hT) m u))) ≤
        C₁ * triangleDiam T ^ (m - 1) *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T hT) m u) := fun T hT ↦
    hloc1 T ((isShapeRegularMesh_iff σ mesh).mp hmesh T hT)
      (TauCeti.Wkp.restrictL (hsub T hT) m u)
  exact ⟨global_lagrange_l2_bound_aux hk hm hC₀ hconf hreg hne hsub u _ hbp hrest_sq hloc0',
    global_lagrange_h1_bound_aux hk hm hC₁ hconf hreg hne hsub u _ hbp hrest_sq hloc1'⟩

/-- Discrete conforming degree-`k` Galerkin Poisson problem on `conformingLagrangeZeroSpace`:
`u_h ∈ V_{h, 0}^k` and `∫_Ω ⟪∇u_h, ∇v_h⟫ = ∫_Ω f v_h` for all `v_h ∈ V_{h, 0}^k`. -/
def IsConformingPoissonSol (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (u_h : TauCeti.W1p0 volume Omega 2) : Prop :=
  u_h ∈ conformingLagrangeZeroSpace Omega mesh k ∧
    ∀ v_h ∈ conformingLagrangeZeroSpace Omega mesh k,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v_h : TauCeti.W1p volume Omega 2) x⟫_ℝ =
        ∫ x in (Omega : Set Vec2),
          (f : Vec2 → ℝ) x * TauCeti.W1p.value (v_h : TauCeti.W1p volume Omega 2) x

theorem isConformingPoissonSol_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (u_h : TauCeti.W1p0 volume Omega 2) :
    IsConformingPoissonSol Omega mesh k f u_h =
      (u_h ∈ conformingLagrangeZeroSpace Omega mesh k ∧
        ∀ v_h ∈ conformingLagrangeZeroSpace Omega mesh k,
          ∫ x in (Omega : Set Vec2),
              ⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2) x,
                TauCeti.W1p.gradient (v_h : TauCeti.W1p volume Omega 2) x⟫_ℝ =
            ∫ x in (Omega : Set Vec2),
              (f : Vec2 → ℝ) x * TauCeti.W1p.value (v_h : TauCeti.W1p volume Omega 2) x) := by
  simp [IsConformingPoissonSol]

@[simp]
theorem isConformingPoissonSol_iff {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))} {u_h : TauCeti.W1p0 volume Omega 2} :
    IsConformingPoissonSol Omega mesh k f u_h ↔
      u_h ∈ conformingLagrangeZeroSpace Omega mesh k ∧
        ∀ v_h ∈ conformingLagrangeZeroSpace Omega mesh k,
          ∫ x in (Omega : Set Vec2),
              ⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2) x,
                TauCeti.W1p.gradient (v_h : TauCeti.W1p volume Omega 2) x⟫_ℝ =
            ∫ x in (Omega : Set Vec2),
              (f : Vec2 → ℝ) x * TauCeti.W1p.value (v_h : TauCeti.W1p volume Omega 2) x := by rfl

private def conformingZeroW1pSubmodule (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    Submodule ℝ (TauCeti.W1p volume Omega 2) :=
  conformingLagrangeSpace Omega mesh k ⊓ (TauCeti.w1p0Submodule volume Omega 2).toSubmodule

private lemma w1p_value_add {Omega : Opens Vec2} (u v : TauCeti.W1p volume Omega 2) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1p_value_smul {Omega : Opens Vec2} (c : ℝ) (u : TauCeti.W1p volume Omega 2) :
    TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]

private def zeroW1pToBP (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : conformingZeroW1pSubmodule Omega mesh k →ₗ[ℝ] brokenPolySpace Omega mesh k where
  toFun w := ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2.1⟩
  map_add' w₁ w₂ := Subtype.ext (w1p_value_add w₁.1 w₂.1)
  map_smul' c w := Subtype.ext (w1p_value_smul c w.1)

private lemma zeroW1pToBP_injective (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    Function.Injective (zeroW1pToBP Omega mesh k) := fun w₁ w₂ h ↦ by
  have hv12 : TauCeti.W1p.value w₁.1 = TauCeti.W1p.value w₂.1 :=
    congrArg (fun z : brokenPolySpace Omega mesh k ↦
      (z : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))) h
  exact Subtype.ext (TauCeti.W1p.ext_value hv12)

private def gramDualMap {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : V →ₗ[ℝ] E) :
    V →ₗ[ℝ] Module.Dual ℝ V where
  toFun u := (innerSL ℝ (G u)).toLinearMap.comp G
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      map_add, add_apply, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      map_smul, smul_apply, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]

private lemma gramDualMap_apply {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : V →ₗ[ℝ] E) (u v : V) :
    gramDualMap G u v = ⟪G u, G v⟫_ℝ := rfl

private lemma gramDualMap_bijective {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : V →ₗ[ℝ] E) (hG : Function.Injective G) : Function.Bijective (gramDualMap G) := by
  have hA : Function.Injective (gramDualMap G) := fun u₁ u₂ h ↦ by
    have h12 := congrArg (fun φ : Module.Dual ℝ V ↦ φ (u₁ - u₂)) h
    have hsub : gramDualMap G u₁ (u₁ - u₂) - gramDualMap G u₂ (u₁ - u₂) = 0 := sub_eq_zero.mpr h12
    rw [gramDualMap_apply, gramDualMap_apply, ← inner_sub_left, ← map_sub,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hsub
    exact sub_eq_zero.mp (hG (hsub.trans (map_zero G).symm))
  exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hA⟩

private lemma zeroSub_eq_zero_of_grad_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {R : ℝ}
    (hR : (Omega : Set Vec2) ⊆ Metric.ball 0 R)
    (w : conformingZeroW1pSubmodule Omega mesh k) (hw : TauCeti.W1p.gradient w.1 = 0) :
    w = 0 := by
  have hw0 : w.1 ∈ TauCeti.w1p0Submodule volume Omega 2 := w.2.2
  have hv0 : ‖TauCeti.W1p.value w.1‖ = 0 := by
    have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR hw0
    rw [hw, norm_zero, mul_zero] at hp
    exact le_antisymm hp (norm_nonneg _)
  have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact Subtype.ext ((TauCeti.W1p.ext_value ((norm_eq_zero.mp hv0).trans hval0.symm)).trans
    Submodule.coe_zero.symm)

private lemma existsUnique_gram_dual {V E₁ E₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (G : V →ₗ[ℝ] E₁) (hG : Function.Injective G) (F : V →ₗ[ℝ] E₂) (f : E₂) :
    ∃! u : V, ∀ v : V, ⟪G u, G v⟫_ℝ = ⟪f, F v⟫_ℝ := by
  obtain ⟨u, hu, hu_uniq⟩ :=
    (gramDualMap_bijective G hG).existsUnique ((innerSL ℝ f).toLinearMap.comp F)
  refine ⟨u, fun v ↦ congrArg (fun φ : Module.Dual ℝ V ↦ φ v) hu, fun u' hu' ↦ ?_⟩
  exact hu_uniq u' (LinearMap.ext fun v ↦ hu' v)

private lemma w1p_grad_inner_eq {Omega : Opens Vec2} (u v : TauCeti.W1p volume Omega 2) :
    ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ =
      ∫ x in (Omega : Set Vec2), ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ :=
  L2.inner_def _ _

private lemma w1p_val_inner_eq {Omega : Opens Vec2}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) (v : TauCeti.W1p volume Omega 2) :
    ⟪f, TauCeti.W1p.value v⟫_ℝ =
      ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma existsUnique_gram_dual_w1p {Omega : Opens Vec2}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (toW1p : V → TauCeti.W1p volume Omega 2)
    (G : V →ₗ[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (hG : Function.Injective G)
    (F : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hG_eq : ∀ w : V, G w = TauCeti.W1p.gradient (toW1p w))
    (hF_eq : ∀ w : V, F w = TauCeti.W1p.value (toW1p w))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ∃! u : V, ∀ v : V,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (toW1p u) x, TauCeti.W1p.gradient (toW1p v) x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value (toW1p v) x := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_gram_dual G hG F f
  have heq (w z : V) : (⟪G w, G z⟫_ℝ = ⟪f, F z⟫_ℝ) ↔
      (∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (toW1p w) x, TauCeti.W1p.gradient (toW1p z) x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value (toW1p z) x) := by
    rw [hG_eq w, hG_eq z, hF_eq z, w1p_grad_inner_eq, w1p_val_inner_eq]
  exact ⟨u, fun v ↦ (heq u v).mp (hu v), fun u' hu' ↦ hu_uniq u' fun v ↦ (heq u' v).mpr (hu' v)⟩

/-- **Discrete Lax–Milgram well-posedness**: on any bounded regular-open planar domain equipped
with a conforming triangulation, for every `f ∈ L^2(Ω)` there exists a unique conforming Galerkin
solution `u_h ∈ conformingLagrangeZeroSpace Omega mesh k`. -/
theorem existsUnique_isConformingPoissonSol {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2)) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ∃! u_h : TauCeti.W1p0 volume Omega 2, IsConformingPoissonSol Omega mesh k f u_h := by
  have hfd_bp := finiteDimensional_brokenPolySpace hconf hreg k
  have : FiniteDimensional ℝ (conformingZeroW1pSubmodule Omega mesh k) :=
    FiniteDimensional.of_injective (zeroW1pToBP Omega mesh k)
      (zeroW1pToBP_injective Omega mesh k)
  obtain ⟨R, hR⟩ := hOb.subset_ball (0 : Vec2)
  let V := conformingZeroW1pSubmodule Omega mesh k
  let G : V →ₗ[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
    TauCeti.W1p.gradientL.toLinearMap.comp V.subtype
  let F : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) :=
    TauCeti.W1p.valueL.toLinearMap.comp V.subtype
  have hG_inj : Function.Injective G := fun u₁ u₂ h ↦ by
    have hg0 : TauCeti.W1p.gradient (u₁ - u₂).1 = 0 := by
      rw [← TauCeti.W1p.gradientL_apply]; exact (map_sub G u₁ u₂).trans (sub_eq_zero.mpr h)
    exact sub_eq_zero.mp (zeroSub_eq_zero_of_grad_eq_zero hR (u₁ - u₂) hg0)
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_gram_dual_w1p (fun w : V ↦ w.1) G hG_inj F
    (fun w ↦ TauCeti.W1p.gradientL_apply w.1) (fun w ↦ TauCeti.W1p.valueL_apply w.1) f
  refine ⟨⟨u.1, u.2.2⟩, ⟨mem_conformingLagrangeZeroSpace_iff.mpr u.2.1, fun vh hvh ↦ ?_⟩,
    fun u' ⟨hu'm, hu'eq⟩ ↦ ?_⟩
  · exact hu ⟨vh.1, mem_conformingLagrangeZeroSpace_iff.mp hvh, vh.2⟩
  · let z' : V := ⟨u'.1, mem_conformingLagrangeZeroSpace_iff.mp hu'm, u'.2⟩
    exact Subtype.ext (congrArg (fun w : V ↦ w.1)
      (hu_uniq z' fun z ↦ hu'eq ⟨z.1, z.2.2⟩ (mem_conformingLagrangeZeroSpace_iff.mpr z.2.1)))

private lemma isCompact_segment' (a b : Vec2) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma eqOn_zero_of_segment_integral_sq_eq_zero {a b : Vec2} (hab : a ≠ b)
    {g : Vec2 → ℝ} (hg_cont : ContinuousOn g (segment ℝ a b))
    (hint : ∫ y in segment ℝ a b, g y * g y ∂(μHE[1] : Measure Vec2) = 0) :
    Set.EqOn g 0 (segment ℝ a b) := by
  rw [setIntegral_segment_euclideanHausdorffMeasure_one _ _ hab] at hint
  have hint0 : ∫ t in (0 : ℝ)..1, g ((1 - t) • a + t • b) * g ((1 - t) • a + t • b) = 0 :=
    (smul_eq_zero.mp hint).resolve_left (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hcomp : ContinuousOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Icc 0 1) :=
    hg_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn fun t ht ↦ by
        rw [segment_eq_image]; exact ⟨t, ht, rfl⟩
  intro x hx; rw [segment_eq_image] at hx; obtain ⟨t, ht, rfl⟩ := hx; by_contra hne
  exact (intervalIntegral.integral_pos zero_lt_one (hcomp.mul hcomp)
    (fun s _ ↦ mul_self_nonneg _) ⟨t, ht, mul_self_pos.mpr hne⟩).ne' hint0

private lemma eqOn_zero_triangleEdge_of_mem_w1p0 {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {v0 : TauCeti.W1p volume Omega 2} (hv0 : v0 ∈ TauCeti.w1p0Submodule volume Omega 2)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) {i : Fin 3} (hi : triangleEdge T i = e)
    {g : Vec2 → ℝ} (hg_cont : ContinuousOn g T.closedInterior)
    (hg_ae : (TauCeti.W1p.value v0 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] g) :
    Set.EqOn g 0 e := by
  let U_T := TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)
  have hU_eq : (U_T : Set Vec2) = openTriangle T := (openTriangle_eq_openPolyhedron T).symm
  have hsub : U_T ≤ Omega :=
    show (U_T : Set Vec2) ⊆ _ from hU_eq ▸ openTriangle_subset_of_isConformingTriangulation2D
      hconf hreg hT
  have hbdd : IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) :=
    (openTriangle_eq_openPolyhedron T) ▸ isBounded_openTriangle T
  have hfacet_eq : TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i = e :=
    (polyhedronFacet_triangle_eq_triangleEdge T i).trans hi
  let tr : TauCeti.W1p volume Omega 2 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)) :=
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) hbdd i).comp (TauCeti.W1p.restrictL hsub)
  have hab : T.points (i + 1) ≠ T.points (i + 2) :=
    T.independent.injective.ne (by fin_cases i <;> decide)
  have hker : v0 ∈ {v : TauCeti.W1p volume Omega 2 | tr v = 0} := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq tr.continuous continuous_const)
      (fun φ ↦ Lp.ext ?_) hv0
    have htr_φ := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp) hbdd i
      φ.continuous.continuousOn (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
        (Omega := Omega) (p := 2) hsub φ)
    have hmeas_f : MeasurableSet (TauCeti.polyhedronFacet (triangleNormal T)
        (triangleOffset T) i) :=
      hfacet_eq ▸ hi ▸ triangleEdge_def T i ▸ (isCompact_segment' _ _).isClosed.measurableSet
    filter_upwards [htr_φ, Lp.coeFn_zero ℝ 2 _, ae_restrict_mem hmeas_f] with y hy hy0 hyf
    dsimp only [tr]; rw [ContinuousLinearMap.comp_apply, hy, hy0]
    have hy_fr := (mem_boundaryEdges_iff.mp he).2 (hfacet_eq ▸ hyf)
    rw [frontier, Omega.isOpen.interior_eq] at hy_fr
    exact by_contra fun hne ↦ hy_fr.2 (φ.tsupport_subset (subset_tsupport _ hne))
  have htr0 : (tr v0 : Vec2 → ℝ) =ᵐ[(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)] 0 := by
    rw [show tr v0 = 0 from hker]; exact Lp.coeFn_zero ℝ 2 _
  have hcl_eq : closure (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) =
      T.closedInterior := (openTriangle_eq_openPolyhedron T) ▸ closure_openTriangle T
  have hval_v0 : TauCeti.W1p.value (TauCeti.W1p.restrictL hsub v0) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))] g :=
    (TauCeti.W1p.value_restrictL_ae hsub v0).trans (hU_eq ▸ hg_ae)
  have hae_g0 : g =ᵐ[(μHE[1] : Measure Vec2).restrict e] 0 := by
    have hae' : g =ᵐ[(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)] 0 :=
      (TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
        hbdd i (hcl_eq ▸ hg_cont) hval_v0).symm.trans htr0
    rwa [show finrank ℝ Vec2 - 1 = 1 by simp, hfacet_eq] at hae'
  have hedge_sub : triangleEdge T i ⊆ T.closedInterior := by
    have hne_p : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
      openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
    rw [← polyhedronFacet_triangle_eq_triangleEdge,
      TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne_p i, closedInterior_eq_closedPolyhedron]
    exact inter_subset_left
  rw [← hi, triangleEdge_def] at hae_g0 ⊢
  refine eqOn_zero_of_segment_integral_sq_eq_zero hab
    (hg_cont.mono (by rw [← triangleEdge_def]; exact hedge_sub))
    (setIntegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [(ae_restrict_iff' (isCompact_segment' _ _).isClosed.measurableSet).mp hae_g0]
    with y hy hy_seg; rw [hy hy_seg, Pi.zero_apply, zero_mul]

private lemma globalLagrangeInterpW1p_mem_w1p0Submodule (k : ℕ) (hk : 1 ≤ k)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m)
    (u : TauCeti.Wkp volume Omega 2 m)
    (hu0 : TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega hm u) ∈
      TauCeti.w1p0Submodule volume Omega 2) :
    (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u : TauCeti.W1p volume Omega 2) ∈
      TauCeti.w1p0Submodule volume Omega 2 := by
  classical
  have hfr : Set.EqOn (morreyExtFun hLip hOb hm u) 0 (frontier (Omega : Set Vec2)) := by
    rw [frontier_eq_biUnion_boundaryEdges hconf hreg]
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨T, hT, i, hi⟩ := mem_meshEdges_iff.mp (boundaryEdges_subset_meshEdges he)
    have hcl_sub : T.closedInterior ⊆ closure (Omega : Set Vec2) :=
      hconf.1 ▸ subset_biUnion_of_mem hT
    have hg_cont : ContinuousOn (morreyExtFun hLip hOb hm u) T.closedInterior := by
      rw [continuousOn_iff_continuous_domRestrict]
      let ι : T.closedInterior → closure (Omega : Set Vec2) := fun y ↦ ⟨y.1, hcl_sub y.2⟩
      have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
      rw [show T.closedInterior.domRestrict (morreyExtFun hLip hOb hm u) =
          (morreyContinuousL hLip hOb (lowerOrderN Omega hm u)).comp ⟨ι, hι⟩ from by
        ext y; simp [morreyExtFun_def, hcl_sub y.2, ι]]
      exact (morreyContinuousL hLip hOb _).continuous.comp hι
    have hg_ae : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega hm u)) =ᵐ[
        volume.restrict (openTriangle T)] morreyExtFun hLip hOb hm u := by
      have hsub := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
      rw [TauCeti.Wkp.value_firstOrder]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (morreyContinuousL_apply_ae_restrict hLip hOb (lowerOrderN Omega hm u)),
        ae_restrict_mem (isOpen_openTriangle T).measurableSet] with y hy hym
      rw [morreyExtFun_def]; dsimp only
      rw [dite_eq_left (subset_closure (hsub hym)), hy (hsub hym)]
    exact eqOn_zero_triangleEdge_of_mem_w1p0 hconf hreg hu0 he hT hi hg_cont hg_ae hxe
  refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hOb
    (continuousOn_globalLagrangeInterp k hk hconf (morreyExtFun hLip hOb hm u))
    (globalLagrangeInterp_eq_zero_on_frontier k hk hconf hreg hfr) ?_
  rw [value_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u]
  exact globalLagrangeInterpLp_ae_eq k hk hconf _

private lemma galerkin_orthogonality {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    {u : TauCeti.W1p0 volume Omega 2}
    (hu_sol : ∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x)
    {u_h : TauCeti.W1p0 volume Omega 2}
    (huh_sol : IsConformingPoissonSol Omega mesh k f u_h)
    {v_h : TauCeti.W1p0 volume Omega 2} (hv_h : v_h ∈ conformingLagrangeZeroSpace Omega mesh k) :
    ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
        (u_h : TauCeti.W1p volume Omega 2)),
      TauCeti.W1p.gradient (v_h : TauCeti.W1p volume Omega 2)⟫_ℝ = 0 := by
  rw [TauCeti.W1p.gradient_sub, inner_sub_left, L2.inner_def, L2.inner_def,
    hu_sol (v_h : TauCeti.W1p volume Omega 2) v_h.2, huh_sol.2 v_h hv_h, sub_self]

private lemma galerkin_orthogonality_w1p {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    {u : TauCeti.W1p0 volume Omega 2}
    (hu_sol : ∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x)
    {u_h : TauCeti.W1p0 volume Omega 2}
    (huh_sol : IsConformingPoissonSol Omega mesh k f u_h)
    (v : conformingLagrangeSpace Omega mesh k)
    (hv0 : (v : TauCeti.W1p volume Omega 2) ∈ TauCeti.w1p0Submodule volume Omega 2) :
    ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
        (u_h : TauCeti.W1p volume Omega 2)),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)⟫_ℝ = 0 :=
  galerkin_orthogonality hu_sol huh_sol (v_h := ⟨(v : TauCeti.W1p volume Omega 2), hv0⟩)
    (mem_conformingLagrangeZeroSpace_iff.mpr v.2)

private lemma cea_h1_aux {Omega : Opens Vec2}
    {ge gi : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))}
    (horth : ⟪ge, gi - ge⟫_ℝ = 0) : ‖ge‖ ≤ ‖gi‖ := by
  have hsq : ‖ge‖ ^ 2 = ⟪ge, gi⟫_ℝ := by
    rw [inner_sub_right] at horth
    rw [← real_inner_self_eq_norm_sq]; linarith
  by_cases hz : ‖ge‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hpos : 0 < ‖ge‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact le_of_mul_le_mul_left (by
      calc ‖ge‖ * ‖ge‖ = ‖ge‖ ^ 2 := (sq _).symm
        _ = ⟪ge, gi⟫_ℝ := hsq
        _ ≤ ‖ge‖ * ‖gi‖ := real_inner_le_norm ge gi) hpos

private lemma poincare_h1_aux {Omega : Opens Vec2} {R : ℝ}
    (hR : (Omega : Set Vec2) ⊆ Metric.ball 0 R)
    {err : TauCeti.W1p volume Omega 2} (herr_mem : err ∈ TauCeti.w1p0Submodule volume Omega 2)
    {bound : ℝ} (hgrad : ‖TauCeti.W1p.gradient err‖ ≤ bound) :
    ‖err‖ ≤ Real.sqrt ((2 * R) ^ 2 + 1) * bound := by
  have hvp : ‖TauCeti.W1p.value err‖ ≤ (2 * R) * ‖TauCeti.W1p.gradient err‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR herr_mem
  have hnsq : ‖err‖ ^ 2 ≤ (Real.sqrt ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient err‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq err, mul_pow,
      Real.sq_sqrt (by positivity), add_mul, one_mul]
    exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hvp 2).trans_eq (mul_pow _ _ 2)) le_rfl
  have hle_err : ‖err‖ ≤ Real.sqrt ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient err‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hnsq
  exact hle_err.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))

private lemma aubin_nitsche_aux {Omega : Opens Vec2} {m : ℕ} (hm : 2 ≤ m)
    {C₁ C₁_2 C_reg h s_u : ℝ} (hC₁ : 0 < C₁) (hC₁_2 : 0 < C₁_2) (hC_reg : 0 ≤ C_reg)
    (hh : 0 ≤ h) (hs_u : 0 ≤ s_u)
    (v_err : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (g_φ g_Iφ g_err : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (hsol_test : ∫ x in (Omega : Set Vec2), ⟪g_φ x, g_err x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), (v_err : Vec2 → ℝ) x * (v_err : Vec2 → ℝ) x)
    (horth_φ : ⟪g_Iφ, g_err⟫_ℝ = 0)
    (hφ_err : ‖g_φ - g_Iφ‖ ≤ C₁_2 * h * (C_reg * ‖v_err‖))
    (hgrad_err : ‖g_err‖ ≤ C₁ * h ^ (m - 1) * s_u) :
    ‖v_err‖ ≤ C₁ * C₁_2 * C_reg * h ^ m * s_u := by
  have hg_sq : ‖v_err‖ ^ 2 = ⟪g_φ - g_Iφ, g_err⟫_ℝ := by
    rw [inner_sub_left, horth_φ, sub_zero, L2.inner_def, hsol_test, norm_l2_sq v_err]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs, sq]
  have hcs2 : ‖v_err‖ ^ 2 ≤ ‖g_φ - g_Iφ‖ * ‖g_err‖ := hg_sq ▸ real_inner_le_norm _ _
  have hm_pow : h * h ^ (m - 1) = h ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  by_cases hg0 : ‖v_err‖ = 0
  · rw [hg0]; positivity
  · have hgpos : 0 < ‖v_err‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    have hprod : ‖v_err‖ * ‖v_err‖ ≤ (C₁ * C₁_2 * C_reg * h ^ m * s_u) * ‖v_err‖ := by
      calc ‖v_err‖ * ‖v_err‖ = ‖v_err‖ ^ 2 := (sq _).symm
        _ ≤ (C₁_2 * h * (C_reg * ‖v_err‖)) * (C₁ * h ^ (m - 1) * s_u) :=
            hcs2.trans (mul_le_mul hφ_err hgrad_err (norm_nonneg _) (by positivity))
        _ = (C₁ * C₁_2 * C_reg * (h * h ^ (m - 1)) * s_u) * ‖v_err‖ := by ring
        _ = (C₁ * C₁_2 * C_reg * h ^ m * s_u) * ‖v_err‖ := by rw [hm_pow]
    exact le_of_mul_le_mul_right hprod hgpos

private lemma inner_sub_orth_step {Omega : Opens Vec2}
    (gu guh gIh : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (h1 : ⟪gu - guh, guh⟫_ℝ = 0) (h2 : ⟪gu - guh, gIh⟫_ℝ = 0) :
    ⟪gu - guh, (gu - gIh) - (gu - guh)⟫_ℝ = 0 := by
  rw [sub_sub_sub_cancel_left, inner_sub_right, h1, h2, sub_zero]

private lemma conforming_h1_seminorm_step {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    {u u_h : TauCeti.W1p0 volume Omega 2}
    (hu_sol : ∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x)
    (huh_sol : IsConformingPoissonSol Omega mesh k f u_h)
    (Ih : conformingLagrangeSpace Omega mesh k)
    (hIh_w0 : (Ih : TauCeti.W1p volume Omega 2) ∈ TauCeti.w1p0Submodule volume Omega 2)
    {bound : ℝ}
    (hi2 : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)‖ ≤ bound) :
    ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
        (u_h : TauCeti.W1p volume Omega 2))‖ ≤ bound := by
  have horth_uh : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2)⟫_ℝ = 0 := by
    rw [← TauCeti.W1p.gradient_sub]
    exact galerkin_orthogonality hu_sol huh_sol huh_sol.1
  have horth_Ih : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)⟫_ℝ = 0 := by
    rw [← TauCeti.W1p.gradient_sub]
    exact galerkin_orthogonality_w1p hu_sol huh_sol Ih hIh_w0
  rw [TauCeti.W1p.gradient_sub]
  exact (cea_h1_aux (inner_sub_orth_step
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2))
    (TauCeti.W1p.gradient (u_h : TauCeti.W1p volume Omega 2))
    (TauCeti.W1p.gradient (Ih : TauCeti.W1p volume Omega 2)) horth_uh horth_Ih)).trans hi2

/-- **Céa's `H^1` seminorm conforming Poisson error bound** (domain-independent constant):
`‖∇(u - u_h)‖_{L^2(Ω)} ≤ C * h^{m - 1} * |u₂|_{W^{m, 2}(Ω)}`. -/
theorem exists_conforming_poisson_h1_seminorm_error_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ k + 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)},
      IsConformingTriangulation2D (Omega : Set Vec2) mesh →
      IsRegularOpen (Omega : Set Vec2) → IsLipschitzPlanarDomain Omega →
      IsBounded (Omega : Set Vec2) → ∀ (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
        {u : TauCeti.W1p0 volume Omega 2},
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x) →
      ∀ {u_h : TauCeti.W1p0 volume Omega 2},
      IsConformingPoissonSol Omega mesh k f u_h →
      ∀ (u₂ : TauCeti.Wkp volume Omega 2 m),
      TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u₂) =
        (u : TauCeti.W1p volume Omega 2) →
      ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
          (u_h : TauCeti.W1p volume Omega 2))‖ ≤
        C * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u₂ := by
  obtain ⟨_, _, C₁, hC₁, hinterp⟩ := exists_global_lagrangeInterp_approx_bound k m hk hm hmk hσ
  refine ⟨C₁, hC₁, fun {Omega mesh} hconf hreg hLip hOb hne hmesh {f u} hu_sol {u_h} huh_sol
      u₂ hu₂ ↦ ?_⟩
  have hIh_w0 :
      (globalLagrangeInterpW1p k hk hconf hreg hLip hOb (by omega) u₂ :
        TauCeti.W1p volume Omega 2) ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    globalLagrangeInterpW1p_mem_w1p0Submodule k hk hconf hreg hLip hOb (by omega) u₂
      (by rw [hu₂]; exact u.2)
  have hi2 := (hinterp hconf hreg hLip hOb hne hmesh u₂).2
  rw [hu₂] at hi2
  exact conforming_h1_seminorm_step hu_sol huh_sol
    (globalLagrangeInterpW1p k hk hconf hreg hLip hOb (by omega) u₂) hIh_w0 hi2

/-- **Full `W^{1, 2}(Ω)` conforming Poisson error bound**: combining Céa's `H^1` seminorm estimate
with the Poincaré–Friedrichs inequality on `Omega` yields
`‖u - u_h‖_{W^{1, 2}(Ω)} ≤ C * h^{m - 1} * |u₂|_{W^{m, 2}(Ω)}`. -/
theorem exists_conforming_poisson_h1_error_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ k + 1) {σ : ℝ} (hσ : 0 < σ) {Omega : Opens Vec2}
    (hOb : IsBounded (Omega : Set Vec2)) :
    ∃ C > 0, ∀ {mesh : Finset (Affine.Triangle ℝ Vec2)},
      IsConformingTriangulation2D (Omega : Set Vec2) mesh →
      IsRegularOpen (Omega : Set Vec2) → IsLipschitzPlanarDomain Omega →
      ∀ (hne : mesh.Nonempty), IsShapeRegularMesh σ mesh →
      ∀ {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
        {u : TauCeti.W1p0 volume Omega 2},
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x) →
      ∀ {u_h : TauCeti.W1p0 volume Omega 2},
      IsConformingPoissonSol Omega mesh k f u_h →
      ∀ (u₂ : TauCeti.Wkp volume Omega 2 m),
      TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u₂) =
        (u : TauCeti.W1p volume Omega 2) →
      ‖(u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2)‖ ≤
        C * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u₂ := by
  obtain ⟨C₁, hC₁, hsem⟩ := exists_conforming_poisson_h1_seminorm_error_bound k m hk hm hmk hσ
  obtain ⟨R, hR⟩ := hOb.subset_ball (0 : Vec2)
  refine ⟨Real.sqrt ((2 * R) ^ 2 + 1) * C₁, mul_pos (Real.sqrt_pos.mpr (by positivity)) hC₁,
    fun {mesh} hconf hreg hLip hne hmesh {f u} hu_sol {u_h} huh_sol u₂ hu₂ ↦ ?_⟩
  have herr_mem : (u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2) ∈
      TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.w1p0Submodule volume Omega 2).sub_mem u.2 u_h.2
  exact (poincare_h1_aux hR herr_mem
    (hsem hconf hreg hLip hOb hne hmesh hu_sol huh_sol u₂ hu₂)).trans_eq (by ring)

private lemma conforming_l2_step {k m : ℕ} (hm : 2 ≤ m)
    {C₁ C₁_2 C_reg s_u : ℝ} (hC₁ : 0 < C₁) (hC₁_2 : 0 < C₁_2)
    (hC_reg : 0 < C_reg) (hs_u : 0 ≤ s_u)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} (hne : mesh.Nonempty)
    (err : TauCeti.W1p volume Omega 2) (herr_mem : err ∈ TauCeti.w1p0Submodule volume Omega 2)
    (φ : TauCeti.Wkp volume Omega 2 2) (Iφ : conformingLagrangeSpace Omega mesh k)
    (hφ_sol : ∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) x, TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), TauCeti.W1p.value err x * TauCeti.W1p.value v x)
    (horth_φ : ⟪TauCeti.W1p.gradient (Iφ : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient err⟫_ℝ = 0)
    (hφ_reg : sobolevSeminorm Omega 2 2 le_rfl φ ≤ C_reg * ‖TauCeti.W1p.value err‖)
    (hφ_interp : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) -
        TauCeti.W1p.gradient (Iφ : TauCeti.W1p volume Omega 2)‖ ≤
      C₁_2 * meshSize mesh hne ^ (2 - 1) * sobolevSeminorm Omega 2 2 le_rfl φ)
    (hgrad_err : ‖TauCeti.W1p.gradient err‖ ≤ C₁ * meshSize mesh hne ^ (m - 1) * s_u) :
    ‖TauCeti.W1p.value err‖ ≤ C₁ * C₁_2 * C_reg * meshSize mesh hne ^ m * s_u := by
  have hφ_bound :
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) -
          TauCeti.W1p.gradient (Iφ : TauCeti.W1p volume Omega 2)‖ ≤
        C₁_2 * meshSize mesh hne * (C_reg * ‖TauCeti.W1p.value err‖) := by
    calc _ ≤ C₁_2 * meshSize mesh hne ^ (2 - 1) * sobolevSeminorm Omega 2 2 le_rfl φ := hφ_interp
      _ = C₁_2 * meshSize mesh hne * sobolevSeminorm Omega 2 2 le_rfl φ := by norm_num
      _ ≤ C₁_2 * meshSize mesh hne * (C_reg * ‖TauCeti.W1p.value err‖) :=
          mul_le_mul_of_nonneg_left hφ_reg (mul_nonneg hC₁_2.le (meshSize_pos hne).le)
  exact aubin_nitsche_aux hm hC₁ hC₁_2 hC_reg.le (meshSize_pos hne).le hs_u
    (TauCeti.W1p.value err) (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ))
    (TauCeti.W1p.gradient (Iφ : TauCeti.W1p volume Omega 2)) (TauCeti.W1p.gradient err)
    (hφ_sol err herr_mem) horth_φ hφ_bound hgrad_err

/-- `H^2` elliptic regularity of the homogeneous Dirichlet Poisson problem on `Omega` with
constant `C_reg > 0`. -/
def HasPoissonH2Regularity (Omega : Opens Vec2) (C_reg : ℝ) : Prop :=
  ∀ g : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
    ∃ φ : TauCeti.Wkp volume Omega 2 2,
      TauCeti.Wkp.firstOrder 1 φ ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (g : Vec2 → ℝ) x * TauCeti.W1p.value v x) ∧
      sobolevSeminorm Omega 2 2 le_rfl φ ≤ C_reg * ‖g‖

theorem hasPoissonH2Regularity_def (Omega : Opens Vec2) (C_reg : ℝ) :
    HasPoissonH2Regularity Omega C_reg =
      (∀ g : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
        ∃ φ : TauCeti.Wkp volume Omega 2 2,
          TauCeti.Wkp.firstOrder 1 φ ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
          (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
            ∫ x in (Omega : Set Vec2),
                ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) x,
                  TauCeti.W1p.gradient v x⟫_ℝ =
              ∫ x in (Omega : Set Vec2), (g : Vec2 → ℝ) x * TauCeti.W1p.value v x) ∧
          sobolevSeminorm Omega 2 2 le_rfl φ ≤ C_reg * ‖g‖) := by rfl

@[simp]
theorem hasPoissonH2Regularity_iff {Omega : Opens Vec2} {C_reg : ℝ} :
    HasPoissonH2Regularity Omega C_reg ↔
      ∀ g : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
        ∃ φ : TauCeti.Wkp volume Omega 2 2,
          TauCeti.Wkp.firstOrder 1 φ ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
          (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
            ∫ x in (Omega : Set Vec2),
                ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) x,
                  TauCeti.W1p.gradient v x⟫_ℝ =
              ∫ x in (Omega : Set Vec2), (g : Vec2 → ℝ) x * TauCeti.W1p.value v x) ∧
          sobolevSeminorm Omega 2 2 le_rfl φ ≤ C_reg * ‖g‖ := by rfl

private lemma conforming_l2_domain_aux {k m : ℕ} (hm : 2 ≤ m)
    {C₁ C₁_2 C_reg : ℝ} (hC₁ : 0 < C₁) (hC₁_2 : 0 < C₁_2) (hC_reg : 0 < C_reg)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} (hne : mesh.Nonempty)
    (I_fn : TauCeti.Wkp volume Omega 2 2 → conformingLagrangeSpace Omega mesh k)
    (hI_w0 : ∀ φ : TauCeti.Wkp volume Omega 2 2,
      TauCeti.Wkp.firstOrder 1 φ ∈ TauCeti.w1p0Submodule volume Omega 2 →
      (I_fn φ : TauCeti.W1p volume Omega 2) ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hI_err : ∀ φ : TauCeti.Wkp volume Omega 2 2,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) -
          TauCeti.W1p.gradient (I_fn φ : TauCeti.W1p volume Omega 2)‖ ≤
        C₁_2 * meshSize mesh hne ^ (2 - 1) * sobolevSeminorm Omega 2 2 le_rfl φ)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    {u u_h : TauCeti.W1p0 volume Omega 2}
    (hu_sol : ∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
      ∫ x in (Omega : Set Vec2),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x)
    (huh_sol : IsConformingPoissonSol Omega mesh k f u_h)
    (u₂ : TauCeti.Wkp volume Omega 2 m)
    (hgrad_err : ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
        (u_h : TauCeti.W1p volume Omega 2))‖ ≤
      C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u₂)
    (hellip : HasPoissonH2Regularity Omega C_reg) :
    ‖TauCeti.W1p.value ((u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2))‖ ≤
      C₁ * C₁_2 * C_reg * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u₂ := by
  let err : TauCeti.W1p volume Omega 2 :=
    (u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2)
  have herr_mem : err ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.w1p0Submodule volume Omega 2).sub_mem u.2 u_h.2
  obtain ⟨φ, hφ0, hφ_sol, hφ_reg⟩ := (hasPoissonH2Regularity_iff.mp hellip) (TauCeti.W1p.value err)
  let Iφ := I_fn φ
  have horth_φ : ⟪TauCeti.W1p.gradient (Iφ : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient err⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact galerkin_orthogonality_w1p hu_sol huh_sol Iφ (hI_w0 φ hφ0)
  exact conforming_l2_step hm hC₁ hC₁_2 hC_reg (sobolevSeminorm_nonneg Omega m m le_rfl u₂) hne
    err herr_mem φ Iφ hφ_sol horth_φ hφ_reg (hI_err φ) hgrad_err

private lemma conforming_l2_err_combined {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {σ : ℝ}
    {C₁ C₁_2 : ℝ} (hC₁ : 0 < C₁) (hC₁_2 : 0 < C₁_2)
    (hsem : ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)},
      IsConformingTriangulation2D (Omega : Set Vec2) mesh →
      IsRegularOpen (Omega : Set Vec2) → IsLipschitzPlanarDomain Omega →
      IsBounded (Omega : Set Vec2) → ∀ (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
        {u : TauCeti.W1p0 volume Omega 2},
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x) →
      ∀ {u_h : TauCeti.W1p0 volume Omega 2},
      IsConformingPoissonSol Omega mesh k f u_h →
      ∀ (u₂ : TauCeti.Wkp volume Omega 2 m),
      TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u₂) =
        (u : TauCeti.W1p volume Omega 2) →
      ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Omega 2) -
          (u_h : TauCeti.W1p volume Omega 2))‖ ≤
        C₁ * meshSize mesh hne ^ (m - 1) * sobolevSeminorm Omega m m le_rfl u₂)
    (hinterp2 : ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
      (hOb : IsBounded (Omega : Set Vec2)) (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ (u : TauCeti.Wkp volume Omega 2 2),
      let Ih : TauCeti.W1p volume Omega 2 :=
        globalLagrangeInterpW1p k hk hconf hreg hLip hOb le_rfl u
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega le_rfl u)) -
          TauCeti.W1p.gradient Ih‖ ≤
        C₁_2 * meshSize mesh hne ^ (2 - 1) * sobolevSeminorm Omega 2 2 le_rfl u) :
    ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)},
      IsConformingTriangulation2D (Omega : Set Vec2) mesh →
      IsRegularOpen (Omega : Set Vec2) → IsLipschitzPlanarDomain Omega →
      IsBounded (Omega : Set Vec2) → ∀ (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ {C_reg : ℝ}, 0 < C_reg → HasPoissonH2Regularity Omega C_reg →
      ∀ {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
        {u : TauCeti.W1p0 volume Omega 2},
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x) →
      ∀ {u_h : TauCeti.W1p0 volume Omega 2},
      IsConformingPoissonSol Omega mesh k f u_h →
      ∀ (u₂ : TauCeti.Wkp volume Omega 2 m),
      TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u₂) =
        (u : TauCeti.W1p volume Omega 2) →
      ‖TauCeti.W1p.value ((u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2))‖ ≤
        C₁ * C₁_2 * C_reg * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u₂ := by
  intro Omega mesh hconf hreg hLip hOb hne hmesh C_reg hC_reg hellip f u hu_sol u_h huh_sol u₂
    hu₂
  have hI_w0 : ∀ φ : TauCeti.Wkp volume Omega 2 2,
      TauCeti.Wkp.firstOrder 1 φ ∈ TauCeti.w1p0Submodule volume Omega 2 →
      (globalLagrangeInterpW1p k hk hconf hreg hLip hOb le_rfl φ :
        TauCeti.W1p volume Omega 2) ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    fun φ hφ0 ↦ globalLagrangeInterpW1p_mem_w1p0Submodule k hk hconf hreg hLip hOb le_rfl φ
      (by rw [lowerOrderN_self]; exact hφ0)
  have hI_err : ∀ φ : TauCeti.Wkp volume Omega 2 2,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 φ) -
          TauCeti.W1p.gradient
            (globalLagrangeInterpW1p k hk hconf hreg hLip hOb le_rfl φ :
              TauCeti.W1p volume Omega 2)‖ ≤
        C₁_2 * meshSize mesh hne ^ (2 - 1) * sobolevSeminorm Omega 2 2 le_rfl φ := fun φ ↦ by
    have h2φ := hinterp2 hconf hreg hLip hOb hne hmesh φ
    rwa [lowerOrderN_self] at h2φ
  have hgrad_err := hsem hconf hreg hLip hOb hne hmesh hu_sol huh_sol u₂ hu₂
  exact conforming_l2_domain_aux hm hC₁ hC₁_2 hC_reg hne
    (fun φ ↦ globalLagrangeInterpW1p k hk hconf hreg hLip hOb le_rfl φ)
    hI_w0 hI_err hu_sol huh_sol u₂ hgrad_err hellip

/-- **Aubin–Nitsche `L^2` conforming Poisson error bound**: under `H^2` elliptic regularity of the
adjoint Dirichlet problem with constant `C_reg > 0`, the conforming degree-`k` Galerkin solution
satisfies `‖u - u_h‖_{L^2(Ω)} ≤ C * C_reg * h^m * |u₂|_{W^{m, 2}(Ω)}`. -/
theorem exists_conforming_poisson_l2_error_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ k + 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)},
      IsConformingTriangulation2D (Omega : Set Vec2) mesh →
      IsRegularOpen (Omega : Set Vec2) → IsLipschitzPlanarDomain Omega →
      IsBounded (Omega : Set Vec2) → ∀ (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ {C_reg : ℝ}, 0 < C_reg → HasPoissonH2Regularity Omega C_reg →
      ∀ {f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
        {u : TauCeti.W1p0 volume Omega 2},
      (∀ v ∈ TauCeti.w1p0Submodule volume Omega 2,
        ∫ x in (Omega : Set Vec2),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
              TauCeti.W1p.gradient v x⟫_ℝ =
          ∫ x in (Omega : Set Vec2), (f : Vec2 → ℝ) x * TauCeti.W1p.value v x) →
      ∀ {u_h : TauCeti.W1p0 volume Omega 2},
      IsConformingPoissonSol Omega mesh k f u_h →
      ∀ (u₂ : TauCeti.Wkp volume Omega 2 m),
      TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega (by omega) u₂) =
        (u : TauCeti.W1p volume Omega 2) →
      ‖TauCeti.W1p.value ((u : TauCeti.W1p volume Omega 2) - (u_h : TauCeti.W1p volume Omega 2))‖ ≤
        C * C_reg * meshSize mesh hne ^ m * sobolevSeminorm Omega m m le_rfl u₂ :=
  (exists_conforming_poisson_h1_seminorm_error_bound k m hk hm hmk hσ).elim fun C₁ h1 ↦
    (exists_global_lagrangeInterp_approx_bound k 2 hk le_rfl (by omega) hσ).elim fun _ h2a ↦
      h2a.2.elim fun C₁_2 h2 ↦
        ⟨C₁ * C₁_2, mul_pos h1.1 h2.1,
          fun {Omega mesh} hconf hreg hLip hOb hne hmesh {C_reg} hC_reg hellip {f u} hu_sol
            {u_h} huh_sol u₂ hu₂ ↦
            conforming_l2_err_combined hk hm h1.1 h2.1 h1.2
              (fun hconf hreg hLip hOb hne hmesh φ ↦ (h2.2 hconf hreg hLip hOb hne hmesh φ).2)
              hconf hreg hLip hOb hne hmesh hC_reg hellip hu_sol huh_sol u₂ hu₂⟩

end GlobalApproxAndPoissonError

end FiniteElement.SimplicialSobolev

end
