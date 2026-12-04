/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.CalabiCurvature

import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Calabi `C³` Bochner Differential Inequality

Building on `CalabiCurvature`, this file proves the Phong–Sesum–Sturm / Székelyhidi Calabi `C³`
Bochner differential inequality along the Bando–Mabuchi continuity path
`hτ.ricciForm = t • τ + (1 - t) • σ`:

* `inner_connDiff_self_le_mul_connDiffTauNormSq`: pointwise operator-norm bound
  `‖T(u, v)‖²_{g_τ} ≤ ‖u‖²_{g_τ} ‖v‖²_{g_τ} S`.
* `exists_calabi_bochner_lower_bound`: given two-sided metric bounds `c₁ g_σ ≤ g_τ ≤ C₂ g_σ`,
  there exists `C_boch ≥ 0` depending only on `(M, σ, c₁, C₂)` such that
  `-C_boch * (connDiffTauNormSq hσ hτ x + 1) ≤ kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) x`
  with ZERO `S^{3/2}` and ZERO full `R^τ` terms.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Set ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold BigOperators

namespace TauCeti
namespace BandoMabuchi

section CalabiBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def bochRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem bochCMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := bochRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let _ := bochRB hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem bochRB_inner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    (let _ := bochRB hσ; ⟪u, v⟫) = hσ.toContMDiffRiemannianMetric.inner x u v :=
  rfl

private def bochToKahlerLIE {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    let _ := bochRB hσ
    TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric
      hσ.toContMDiffRiemannianMetric x) :=
  let _ := bochRB hσ
  let x' : WithMetric hσ.toContMDiffRiemannianMetric :=
    WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  { toLinearEquiv := LinearEquiv.refl ℝ _
    norm_map' := fun v ↦ by
      let v' : TangentSpace 𝓘(ℝ, E) x' := v
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq v', ← real_inner_self_eq_norm_sq v]
        have hw := WithMetric.inner_def (g := hσ.toContMDiffRiemannianMetric) (x := x') v' v'
        rw [WithMetric.mfderiv_ofWithMetric_apply] at hw; exact hw
      change ‖v'‖ = ‖v‖; nlinarith [norm_nonneg v', norm_nonneg v] }

private theorem boch_norm_sq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (let _ := bochRB hσ; ‖v‖ ^ 2) = hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := bochRB hσ; exact (real_inner_self_eq_norm_sq v).symm

private def boch_J_isometry {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    let _ := bochRB hσ
    TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  let _ := bochRB hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  { toLinearEquiv :=
      { toFun := fun w ↦ J x w
        map_add' := (J.toEndomorphism x).map_add
        map_smul' := (J.toEndomorphism x).map_smul
        invFun := fun w ↦ -(J x w)
        left_inv := fun w ↦ by simp only [J.apply_apply, _root_.neg_neg]
        right_inv := fun w ↦ by
          change J.toEndomorphism x (-(J.toEndomorphism x w)) = w
          rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
    norm_map' := fun w ↦ by
      have hsq : ‖J x w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [boch_norm_sq hσ, boch_norm_sq hσ, kahlerMetric_inner_J_J hσ]
      change ‖J x w‖ = ‖w‖
      nlinarith [norm_nonneg (J x w), norm_nonneg w] }

private theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  nlinarith

private theorem kahlerInner_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := bochRB hσ; exact real_inner_self_nonneg (x := v)

private theorem kahlerInner_sq_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v ^ 2 ≤
      hσ.toContMDiffRiemannianMetric.inner x u u *
        hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := bochRB hσ
  change ⟪u, v⟫ ^ 2 ≤ ⟪u, u⟫ * ⟪v, v⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs]
  have h := abs_real_inner_le_norm u v
  nlinarith [abs_nonneg ⟪u, v⟫, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem mvfderiv_kahlerInner_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% V) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x w =
      hσ.toContMDiffRiemannianMetric.inner x (leviCivitaOfKahler hσ U x w) (V x) +
        hσ.toContMDiffRiemannianMetric.inner x (U x) (leviCivitaOfKahler hσ V x w) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := bochRB hσ; let _ := bochCMDRB hσ
  change _ = hσ.toContMDiffRiemannianMetric.inner x
      (leviCivitaConnection 𝓘(ℝ, E) M U x w) (V x) +
    hσ.toContMDiffRiemannianMetric.inner x (U x) (leviCivitaConnection 𝓘(ℝ, E) M V x w)
  simpa only [FiberBundle.extend_apply_self, bochRB_inner] using
    (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_inner_eq
      (FiberBundle.extend E w) hU hV

private theorem derivConnDiff_sum_dir [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) {ι : Type*} (s : Finset ι)
    (w : ι → TangentSpace 𝓘(ℝ, E) x) (u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x (∑ i ∈ s, w i) u v = ∑ i ∈ s, derivConnDiff hσ hτ x (w i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul] using derivConnDiff_smul_dir hσ hτ x 0 0 u v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, derivConnDiff_add_dir, ih]

/-- Covariant `∇^τ`-derivative of `y ↦ R^σ(W y, U y) (V y)` at a point `x` where `W, U, V` are
`∇^τ`-parallel: equals `∇^σ R^σ` plus four linear-in-`T` curvature contractions. -/
private theorem deriv_backgroundCurvature_parallel [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    {W U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W))
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V))
    (hpW : leviCivitaOfKahler hτ W x = 0) (hpU : leviCivitaOfKahler hτ U x = 0)
    (hpV : leviCivitaOfKahler hτ V x = 0) (dir : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : (leviCivitaOfKahler hσ).ContMDiffCovariantDerivative ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    let covσ := leviCivitaOfKahler hσ
    let T := connDiff hσ hτ x
    leviCivitaOfKahler hτ (fun y ↦ covσ.curvatureTensor y (W y) (U y) (V y)) x dir =
      covσ.derivCurvatureTensor covσ x dir (W x) (U x) (V x) +
        T (covσ.curvatureTensor x (W x) (U x) (V x)) dir -
        covσ.curvatureTensor x (T (W x) dir) (U x) (V x) -
        covσ.curvatureTensor x (W x) (T (U x) dir) (V x) -
        covσ.curvatureTensor x (W x) (U x) (T (V x) dir) := by
  intro _ _
  let covσ := leviCivitaOfKahler hσ
  let T := connDiff hσ hτ x
  have hfun : (fun y ↦ covσ.curvatureTensor y (W y) (U y) (V y)) =
      covσ.curvatureOperator W U V :=
    funext fun y ↦ covσ.curvatureTensor_apply y hW hU hV
  have hcurv_sm := covσ.contMDiff_curvatureOperator hW hU hV
  have hdiff := connDiff_apply_section hσ hτ (hcurv_sm.mdifferentiableAt (x := x) (by simp)) dir
  have hcovW : covσ W x dir = -T (W x) dir := by
    have h := connDiff_apply_section hσ hτ (hW.mdifferentiableAt (x := x) (by simp)) dir
    have hp : leviCivitaOfKahler hτ W x dir = 0 := by rw [hpW]; simp
    rw [hp, zero_sub] at h; exact neg_eq_iff_eq_neg.mp h.symm
  have hcovU : covσ U x dir = -T (U x) dir := by
    have h := connDiff_apply_section hσ hτ (hU.mdifferentiableAt (x := x) (by simp)) dir
    have hp : leviCivitaOfKahler hτ U x dir = 0 := by rw [hpU]; simp
    rw [hp, zero_sub] at h; exact neg_eq_iff_eq_neg.mp h.symm
  have hcovV : covσ V x dir = -T (V x) dir := by
    have h := connDiff_apply_section hσ hτ (hV.mdifferentiableAt (x := x) (by simp)) dir
    have hp : leviCivitaOfKahler hτ V x dir = 0 := by rw [hpV]; simp
    rw [hp, zero_sub] at h; exact neg_eq_iff_eq_neg.mp h.symm
  have hderiv := covσ.derivCurvatureTensor_apply covσ x dir hW hU hV
  rw [hcovW, hcovU, hcovV] at hderiv
  simp only [map_neg, LinearMap.neg_apply, sub_neg_eq_add] at hderiv
  dsimp only
  rw [hfun]
  have hstep : leviCivitaOfKahler hτ (covσ.curvatureOperator W U V) x dir =
      covσ (covσ.curvatureOperator W U V) x dir + T (covσ.curvatureOperator W U V x) dir := by
    rw [hdiff]; abel
  rw [hstep, ← covσ.curvatureTensor_apply x hW hU hV]
  have hcov_eq : covσ (covσ.curvatureOperator W U V) x dir =
      covσ.derivCurvatureTensor covσ x dir (W x) (U x) (V x) -
        covσ.curvatureTensor x (T (W x) dir) (U x) (V x) -
        covσ.curvatureTensor x (W x) (T (U x) dir) (V x) -
        covσ.curvatureTensor x (W x) (U x) (T (V x) dir) := by
    rw [hderiv]; abel
  rw [hcov_eq]; abel

/-- Step 3 of the Bochner divergence identity: antisymmetrize
`∑ k, g_τ(J (∇^τ_{e_k}(D(J F_k, F_a, F_c))), z)` using the Ricci identity for `∇^τ T`. -/
private theorem sum_inner_J_deriv_derivConnDiff_parallel [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) {d : ℕ}
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ := bochRB hτ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x))
    {F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y} {U : Set M} (hU : U ∈ 𝓝 x)
    (hF_sm : ∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i)))
    (hF_ortho : have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ
      ∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y))
    (hFx : ∀ i, F i x = b i)
    (hF_par : ∀ i, leviCivitaOfKahler hτ (F i) x = 0)
    (a c : Fin d) (z : TangentSpace 𝓘(ℝ, E) x) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let T := connDiff hσ hτ x
    let gτ := hτ.toContMDiffRiemannianMetric.inner x
    ∑ k : Fin d, gτ (J x (leviCivitaOfKahler hτ
        (fun y ↦ derivConnDiff hσ hτ y (J y (F k y)) (F a y) (F c y)) x (b k))) z =
      hτ.ricciTensor x (T (b a) (b c)) z -
        ∑ m, hτ.ricciTensor x (b a) (b m) * gτ (T (b m) (b c)) z -
        ∑ m, hτ.ricciTensor x (b c) (b m) * gτ (T (b a) (b m)) z := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := bochRB hτ; let _ := bochCMDRB hτ
  have : (leviCivitaOfKahler hτ).ContMDiffCovariantDerivative ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  let T := connDiff hσ hτ x
  let b' := b.map (bochToKahlerLIE hτ x)
  let bJ := b.map (boch_J_isometry hτ x)
  let JF (i : Fin d) : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (F i y)
  have hJF_sm (i : Fin d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (JF i)) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply (hF_sm i)
  have hF_par' (i : Fin d) : covτ (F i) x = 0 := hF_par i
  have hJF_par (i : Fin d) : covτ (JF i) x = 0 := by
    ext w
    change leviCivitaOfKahler hτ (fun y ↦ J y (F i y)) x w = 0
    rw [leviCivitaOfKahler_apply_J hτ ((hF_sm i).mdifferentiableAt (by simp)) w]
    have hp : leviCivitaOfKahler hτ (F i) x w = 0 := by rw [hF_par i]; simp
    rw [hp]; exact map_zero (J.toEndomorphism x)
  let Bil (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
    ∑ m : Fin d, ⟪w₂, b m⟫ •
      covτ (fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y)) x w₁
  have hBil_eq {W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W)) (hpW : covτ W x = 0)
      (w₁ : TangentSpace 𝓘(ℝ, E) x) :
      covτ (fun y ↦ derivConnDiff hσ hτ y (W y) (F a y) (F c y)) x w₁ = Bil w₁ (W x) := by
    have hEv : (fun y ↦ derivConnDiff hσ hτ y (W y) (F a y) (F c y)) =ᶠ[𝓝 x]
        ∑ m : Fin d, (fun y ↦ ⟪W y, F m y⟫) •
          fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y) := by
      filter_upwards [hU] with y hy
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin]
        have hbx : d = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
          simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b.toBasis).symm
        rw [hbx]
        exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x).trans
          (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byM := orthonormalBasisOfFrame (hF_ortho y hy) hcard
      have hbyM (m) : byM m = F m y := orthonormalBasisOfFrame_apply _ _ m
      have hW_repr : W y = ∑ m : Fin d, ⟪W y, F m y⟫ • F m y := by
        conv_lhs => rw [← byM.sum_repr' (W y)]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [hbyM m, real_inner_comm]
      have hrhs : (∑ m : Fin d, (fun z ↦ ⟪W z, F m z⟫) •
            fun z ↦ derivConnDiff hσ hτ z (F m z) (F a z) (F c z)) y =
          ∑ m : Fin d, ⟪W y, F m y⟫ • derivConnDiff hσ hτ y (F m y) (F a y) (F c y) := by
        simp only [Finset.sum_apply, Pi.smul_apply']
      change derivConnDiff hσ hτ y (W y) (F a y) (F c y) =
        (∑ m : Fin d, (fun z ↦ ⟪W z, F m z⟫) •
          fun z ↦ derivConnDiff hσ hτ z (F m z) (F a z) (F c z)) y
      rw [hrhs]
      conv_lhs => rw [hW_repr]
      rw [derivConnDiff_sum_dir]
      exact Finset.sum_congr rfl fun m _ ↦ derivConnDiff_smul_dir hσ hτ y _ _ _ _
    have hD_sm (m : Fin d) := contMDiff_derivConnDiff_apply hσ hτ (hF_sm m) (hF_sm a) (hF_sm c)
    have hcoeff_sm (m : Fin d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ ⟪W y, F m y⟫) :=
      contMDiff_kahlerInner hτ hW (hF_sm m)
    have hterm_sm (m : Fin d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% ((fun y ↦ ⟪W y, F m y⟫) •
          fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y))) :=
      (hcoeff_sm m).smul_section (hD_sm m)
    have hzero_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (0 : Π y : M, TangentSpace 𝓘(ℝ, E) y)) := by
      have h0 : (0 : Π y : M, TangentSpace 𝓘(ℝ, E) y) = (fun _ : M ↦ (0 : ℝ)) • W := by
        funext y; simp
      rw [h0]
      exact (contMDiff_const (n := ∞) (c := (0 : ℝ))).smul_section hW
    have hsum_sm_aux : ∀ s : Finset (Fin d), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (∑ m ∈ s, (fun y ↦ ⟪W y, F m y⟫) •
          fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y))) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using hzero_sm
      | insert m s hm ih =>
        rw [Finset.sum_insert hm]; exact (hterm_sm m).add_section ih
    rw [covτ.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((contMDiff_derivConnDiff_apply hσ hτ hW (hF_sm a) (hF_sm c)).mdifferentiableAt (by simp))
      ((hsum_sm_aux Finset.univ).mdifferentiableAt (by simp)) Filter.univ_mem hEv]
    have hcov_sum : ∀ s : Finset (Fin d),
        covτ (∑ m ∈ s, (fun y ↦ ⟪W y, F m y⟫) •
          fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y)) x w₁ =
        ∑ m ∈ s, covτ ((fun y ↦ ⟪W y, F m y⟫) •
          fun y ↦ derivConnDiff hσ hτ y (F m y) (F a y) (F c y)) x w₁ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change covτ (0 : Π y : M, TangentSpace 𝓘(ℝ, E) y) x w₁ = 0
        rw [covτ.isCovariantDerivativeOnUniv.zero]; simp
      | insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm,
          covτ.isCovariantDerivativeOnUniv.add ((hterm_sm m).mdifferentiableAt (by simp))
            ((hsum_sm_aux s).mdifferentiableAt (by simp)), add_apply, ih]
    rw [hcov_sum Finset.univ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hleib := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L w₁)
      (covτ.isCovariantDerivativeOnUniv.leibniz
        ((hD_sm m).mdifferentiableAt (x := x) (by simp))
        ((hcoeff_sm m).mdifferentiableAt (x := x) (by simp)))
    have hdc : mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪W y, F m y⟫) x w₁ = 0 := by
      have hmc := mvfderiv_kahlerInner_eq hτ (hW.mdifferentiableAt (by simp))
        ((hF_sm m).mdifferentiableAt (by simp)) w₁
      have hp1 : leviCivitaOfKahler hτ W x w₁ = 0 := by
        change covτ W x w₁ = 0; rw [hpW]; simp
      have hp2 : leviCivitaOfKahler hτ (F m) x w₁ = 0 := by rw [hF_par m]; simp
      change mvfderiv 𝓘(ℝ, E) (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (W y) (F m y))
        x w₁ = 0
      rw [hmc, hp1, hp2]
      change ⟪(0 : TangentSpace 𝓘(ℝ, E) x), F m x⟫ + ⟪W x, 0⟫ = 0
      simp only [inner_zero_left, inner_zero_right, add_zero]
    rw [hleib]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdc, zero_smul,
      add_zero, hFx m]
  let Q : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w₁ w₂ ↦ ⟪J x (Bil w₁ (J x w₂)), z⟫)
      (fun u₁ u₂ v ↦ by
        simp only [Bil, map_add, Finset.sum_add_distrib, smul_add, inner_add_left])
      (fun r u v ↦ by
        simp only [Bil, map_smul, smul_comm _ r, ← Finset.smul_sum, real_inner_smul_left,
          smul_eq_mul])
      (fun u v₁ v₂ ↦ by
        simp only [Bil, map_add, inner_add_left, add_smul, Finset.sum_add_distrib])
      (fun r u v ↦ by
        simp only [Bil, map_smul, real_inner_smul_left, mul_smul, ← Finset.smul_sum,
          smul_eq_mul])
  have hQswap : ∑ k : Fin d, ⟪J x (Bil (b k) (J x (b k))), z⟫ =
      -∑ k : Fin d, ⟪J x (Bil (J x (b k)) (b k)), z⟫ := by
    have heq := sum_bilin_orthonormalBasis_eq Q b bJ
    simp only [Q, LinearMap.mk₂_apply] at heq
    rw [heq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪J x (Bil (J x (b k)) (J x (J x (b k)))), z⟫ = -⟪J x (Bil (J x (b k)) (b k)), z⟫
    simp only [J.apply_apply, Bil, inner_neg_left, neg_smul, Finset.sum_neg_distrib, map_neg]
  have h2sum : 2 * ∑ k : Fin d,
      ⟪J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k)), z⟫ =
      ∑ k : Fin d, ⟪J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k) -
        covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (J x (b k))), z⟫ := by
    have hterm1 (k : Fin d) :
        covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k) =
          Bil (b k) (J x (b k)) := by
      rw [hBil_eq (hJF_sm k) (hJF_par k) (b k)]; simp only [JF, hFx k]
    have hterm2 (k : Fin d) :
        covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (J x (b k)) =
          Bil (J x (b k)) (b k) := by
      rw [hBil_eq (hF_sm k) (hF_par' k) (J x (b k)), hFx k]
    simp_rw [hterm1, hterm2, map_sub, inner_sub_left, Finset.sum_sub_distrib]
    linarith [hQswap]
  have hric_k (k : Fin d) :
      covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k) -
        covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (J x (b k)) =
      covτ.curvatureTensor x (b k) (J x (b k)) (T (b a) (b c)) -
        T (covτ.curvatureTensor x (b k) (J x (b k)) (b a)) (b c) -
        T (b a) (covτ.curvatureTensor x (b k) (J x (b k)) (b c)) := by
    have hc := deriv_derivConnDiff_comm_eq hσ hτ x (hF_sm k) (hJF_sm k) (hF_sm a) (hF_sm c)
      (hF_par k) (hJF_par k) (hF_par a) (hF_par c)
    dsimp only at hc
    change (leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x)
        (b k) - (leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y))
        x) (J x (b k)) =
      (leviCivitaOfKahler hτ).curvatureTensor x (b k) (J x (b k)) (T (b a) (b c)) -
        T ((leviCivitaOfKahler hτ).curvatureTensor x (b k) (J x (b k)) (b a)) (b c) -
        T (b a) ((leviCivitaOfKahler hτ).curvatureTensor x (b k) (J x (b k)) (b c))
    simpa only [JF, hFx k, hFx a, hFx c] using hc
  have hcurv1 : ∑ k : Fin d,
      ⟪J x (covτ.curvatureTensor x (b k) (J x (b k)) (T (b a) (b c))), z⟫ =
      2 * hτ.ricciTensor x (T (b a) (b c)) z := by
    have h := sum_inner_J_curvatureTensor_self_J hτ x b' (T (b a) (b c)) z
    dsimp only at h; exact h
  have hcurv2 : ∑ k : Fin d,
      ⟪J x (T (covτ.curvatureTensor x (b k) (J x (b k)) (b a)) (b c)), z⟫ =
      2 * ∑ m : Fin d, hτ.ricciTensor x (b a) (b m) * ⟪T (b m) (b c), z⟫ := by
    have hvec : ∑ k : Fin d, J x (covτ.curvatureTensor x (b k) (J x (b k)) (b a)) =
        ∑ m : Fin d, (2 * hτ.ricciTensor x (b a) (b m)) • b m := by
      conv_lhs => rw [← b.sum_repr' (∑ k : Fin d,
        J x (covτ.curvatureTensor x (b k) (J x (b k)) (b a)))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; rw [inner_sum]
      have h := sum_inner_J_curvatureTensor_self_J hτ x b' (b a) (b m)
      dsimp only at h
      rw [Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ (b m)]
      exact h
    have hlin : ∑ k : Fin d,
        ⟪J x (T (covτ.curvatureTensor x (b k) (J x (b k)) (b a)) (b c)), z⟫ =
        ⟪T (∑ k : Fin d, J x (covτ.curvatureTensor x (b k) (J x (b k)) (b a))) (b c), z⟫ := by
      rw [map_sum, sum_apply, sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [connDiff_apply_J_left hσ hτ]
    rw [hlin, hvec, map_sum, sum_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_apply, real_inner_smul_left]; ring
  have hcurv3 : ∑ k : Fin d,
      ⟪J x (T (b a) (covτ.curvatureTensor x (b k) (J x (b k)) (b c))), z⟫ =
      2 * ∑ m : Fin d, hτ.ricciTensor x (b c) (b m) * ⟪T (b a) (b m), z⟫ := by
    have hvec : ∑ k : Fin d, J x (covτ.curvatureTensor x (b k) (J x (b k)) (b c)) =
        ∑ m : Fin d, (2 * hτ.ricciTensor x (b c) (b m)) • b m := by
      conv_lhs => rw [← b.sum_repr' (∑ k : Fin d,
        J x (covτ.curvatureTensor x (b k) (J x (b k)) (b c)))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; rw [inner_sum]
      have h := sum_inner_J_curvatureTensor_self_J hτ x b' (b c) (b m)
      dsimp only at h
      rw [Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ (b m)]
      exact h
    have hlin : ∑ k : Fin d,
        ⟪J x (T (b a) (covτ.curvatureTensor x (b k) (J x (b k)) (b c))), z⟫ =
        ⟪T (b a) (∑ k : Fin d, J x (covτ.curvatureTensor x (b k) (J x (b k)) (b c))), z⟫ := by
      rw [map_sum, sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [connDiff_apply_J_right hσ hτ]
    rw [hlin, hvec, map_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, real_inner_smul_left]; ring
  simp_rw [hric_k, map_sub, inner_sub_left, Finset.sum_sub_distrib] at h2sum
  change ∑ k : Fin d,
      ⟪J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k)), z⟫ =
    hτ.ricciTensor x (T (b a) (b c)) z -
      ∑ m, hτ.ricciTensor x (b a) (b m) * ⟪T (b m) (b c), z⟫ -
      ∑ m, hτ.ricciTensor x (b c) (b m) * ⟪T (b a) (b m), z⟫
  linarith [h2sum, hcurv1, hcurv2, hcurv3]

/-- **Bochner divergence identity for `∇^τ T`** in a parallel `g_τ`-orthonormal frame `F` at `x`:
expresses `∑ k, g_τ(∇^τ_{e_k}(D(F_k, F_a, F_b)), z)` purely in terms of `Ric^τ`, `2 (1 - t) g_σ`,
`R^σ`, `∇^σ R^σ`, and `T` (ZERO full `R^τ` and ZERO cubic `T³` terms!). -/
private theorem sum_inner_deriv_derivConnDiff_parallel [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {t : ℝ}
    (hRic : hτ.ricciForm = t • τ + (1 - t) • σ) (x : M) {d : ℕ}
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ := bochRB hτ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x))
    {F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y} {U : Set M} (hU : U ∈ 𝓝 x)
    (hF_sm : ∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i)))
    (hF_ortho : have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ
      ∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y))
    (hFx : ∀ i, F i x = b i)
    (hF_par : ∀ i, leviCivitaOfKahler hτ (F i) x = 0)
    (a c : Fin d) (z : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : (leviCivitaOfKahler hσ).ContMDiffCovariantDerivative ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let covσ := leviCivitaOfKahler hσ
    let T := connDiff hσ hτ x
    let gτ := hτ.toContMDiffRiemannianMetric.inner x
    let Bσ (w u v : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
      covσ.derivCurvatureTensor covσ x w w u v +
        T (covσ.curvatureTensor x w u v) w -
        covσ.curvatureTensor x (T w w) u v -
        covσ.curvatureTensor x w (T u w) v -
        covσ.curvatureTensor x w u (T v w)
    ∑ k, gτ (leviCivitaOfKahler hτ
        (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k)) z =
      2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x z (T (b c) (b a)) -
      ∑ k, gτ (Bσ (b k) (b a) (b c) - J x (Bσ (b k) (J x (b a)) (b c))) z -
      hτ.ricciTensor x (T (b a) (b c)) z +
      ∑ m, hτ.ricciTensor x (b a) (b m) * gτ (T (b m) (b c)) z +
      ∑ m, hτ.ricciTensor x (b c) (b m) * gτ (T (b a) (b m)) z := by
  intro _ _
  let _ := bochRB hτ; let _ := bochCMDRB hτ
  have : (leviCivitaOfKahler hτ).ContMDiffCovariantDerivative ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  let covσ := leviCivitaOfKahler hσ
  let T := connDiff hσ hτ x
  let b' := b.map (bochToKahlerLIE hτ x)
  let JF (i : Fin d) : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (F i y)
  have hJF_sm (i : Fin d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (JF i)) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply (hF_sm i)
  have hF_par' (i : Fin d) : covτ (F i) x = 0 := hF_par i
  have hJF_par (i : Fin d) : covτ (JF i) x = 0 := by
    ext w
    change leviCivitaOfKahler hτ (fun y ↦ J y (F i y)) x w = 0
    rw [leviCivitaOfKahler_apply_J hτ ((hF_sm i).mdifferentiableAt (by simp)) w]
    have hp : leviCivitaOfKahler hτ (F i) x w = 0 := by rw [hF_par i]; simp
    rw [hp]; exact map_zero (J.toEndomorphism x)
  have hD2_split (k : Fin d) :
      covτ (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) x (b k) =
        covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k) +
          J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k)) := by
    have hfun : (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) =
        (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) +
          fun y ↦ J y (derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) := by
      funext y
      change (2 : ℝ) • ((1 / 2 : ℝ) • (derivConnDiff hσ hτ y (F k y) (F a y) (F c y) +
          J y (derivConnDiff hσ hτ y (J y (F k y)) (F a y) (F c y)))) =
        derivConnDiff hσ hτ y (F k y) (F a y) (F c y) +
          J y (derivConnDiff hσ hτ y (J y (F k y)) (F a y) (F c y))
      module
    have h1_sm := contMDiff_derivConnDiff_apply hσ hτ (hF_sm k) (hF_sm a) (hF_sm c)
    have h2_sm := contMDiff_derivConnDiff_apply hσ hτ (hJF_sm k) (hF_sm a) (hF_sm c)
    have hJ2_sm := J.toEndomorphism.contMDiff.clm_bundle_apply h2_sm
    rw [hfun, covτ.isCovariantDerivativeOnUniv.add (h1_sm.mdifferentiableAt (by simp))
      (hJ2_sm.mdifferentiableAt (by simp)), add_apply]
    congr 1
    exact leviCivitaOfKahler_apply_J hτ (h2_sm.mdifferentiableAt (by simp)) (b k)
  have hcomm_sum : ∑ k : Fin d,
      ⟪J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k)), z⟫ =
      hτ.ricciTensor x (T (b a) (b c)) z -
        ∑ m, hτ.ricciTensor x (b a) (b m) * ⟪T (b m) (b c), z⟫ -
        ∑ m, hτ.ricciTensor x (b c) (b m) * ⟪T (b a) (b m), z⟫ :=
    sum_inner_J_deriv_derivConnDiff_parallel hσ hτ x b hU hF_sm hF_ortho hFx hF_par a c z
  have hD2_rhs : ∑ k : Fin d,
      ⟪covτ (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) x (b k),
        z⟫ =
      2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x z (T (b c) (b a)) -
        ∑ k : Fin d, ⟪(covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
            T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
            covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
          J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
            T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
            covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))), z⟫ := by
    have hpt (k : Fin d) :
        covτ (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) x (b k) =
          (covτ.derivCurvatureTensor covτ x (b k) (b k) (b a) (b c) -
            J x (covτ.derivCurvatureTensor covτ x (b k) (b k) (J x (b a)) (b c))) -
          ((covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
              T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
              covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
              covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
              covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
            J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
              T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
              covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
              covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
              covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k)))) := by
      have hfun : (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) =
          ((fun y ↦ covτ.curvatureTensor y (F k y) (F a y) (F c y)) -
            fun y ↦ covσ.curvatureTensor y (F k y) (F a y) (F c y)) -
          fun y ↦ J.toEndomorphism y
            (((fun z ↦ covτ.curvatureTensor z (F k z) (JF a z) (F c z)) -
              fun z ↦ covσ.curvatureTensor z (F k z) (JF a z) (F c z)) y) := by
        funext y; simp only [Pi.sub_apply, JF]
        have hD2 := derivConnDiffPartTwo_eq_curvatureTensor_sub hσ hτ y (F k y) (F a y) (F c y)
        dsimp only at hD2
        change (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y) =
          ((leviCivitaOfKahler hτ).curvatureTensor y (F k y) (F a y) (F c y) -
            covσ.curvatureTensor y (F k y) (F a y) (F c y)) -
          J y ((leviCivitaOfKahler hτ).curvatureTensor y (F k y) (J y (F a y)) (F c y) -
            covσ.curvatureTensor y (F k y) (J y (F a y)) (F c y))
        rw [hD2]; module
      have hRτ1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (T% (fun y ↦ covτ.curvatureTensor y (F k y) (F a y) (F c y))) := by
        have h : (T% (fun y ↦ covτ.curvatureTensor y (F k y) (F a y) (F c y))) =
            T% (covτ.curvatureOperator (F k) (F a) (F c)) := by
          funext y; exact congrArg (TotalSpace.mk' E y)
            (covτ.curvatureTensor_apply y (hF_sm k) (hF_sm a) (hF_sm c))
        rw [h]; exact covτ.contMDiff_curvatureOperator (hF_sm k) (hF_sm a) (hF_sm c)
      have hRσ1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (T% (fun y ↦ covσ.curvatureTensor y (F k y) (F a y) (F c y))) := by
        have h : (T% (fun y ↦ covσ.curvatureTensor y (F k y) (F a y) (F c y))) =
            T% (covσ.curvatureOperator (F k) (F a) (F c)) := by
          funext y; exact congrArg (TotalSpace.mk' E y)
            (covσ.curvatureTensor_apply y (hF_sm k) (hF_sm a) (hF_sm c))
        rw [h]; exact covσ.contMDiff_curvatureOperator (hF_sm k) (hF_sm a) (hF_sm c)
      have hRτ2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (T% (fun y ↦ covτ.curvatureTensor y (F k y) (JF a y) (F c y))) := by
        have h : (T% (fun y ↦ covτ.curvatureTensor y (F k y) (JF a y) (F c y))) =
            T% (covτ.curvatureOperator (F k) (JF a) (F c)) := by
          funext y; exact congrArg (TotalSpace.mk' E y)
            (covτ.curvatureTensor_apply y (hF_sm k) (hJF_sm a) (hF_sm c))
        rw [h]; exact covτ.contMDiff_curvatureOperator (hF_sm k) (hJF_sm a) (hF_sm c)
      have hRσ2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (T% (fun y ↦ covσ.curvatureTensor y (F k y) (JF a y) (F c y))) := by
        have h : (T% (fun y ↦ covσ.curvatureTensor y (F k y) (JF a y) (F c y))) =
            T% (covσ.curvatureOperator (F k) (JF a) (F c)) := by
          funext y; exact congrArg (TotalSpace.mk' E y)
            (covσ.curvatureTensor_apply y (hF_sm k) (hJF_sm a) (hF_sm c))
        rw [h]; exact covσ.contMDiff_curvatureOperator (hF_sm k) (hJF_sm a) (hF_sm c)
      have hJsub : covτ (fun y ↦ J.toEndomorphism y
            (((fun z ↦ covτ.curvatureTensor z (F k z) (JF a z) (F c z)) -
              fun z ↦ covσ.curvatureTensor z (F k z) (JF a z) (F c z)) y)) x (b k) =
          J.toEndomorphism x (covτ ((fun z ↦ covτ.curvatureTensor z (F k z) (JF a z) (F c z)) -
              fun z ↦ covσ.curvatureTensor z (F k z) (JF a z) (F c z)) x (b k)) :=
        leviCivitaOfKahler_apply_J hτ ((hRτ2.sub_section hRσ2).mdifferentiableAt (by simp)) (b k)
      rw [hfun,
        covτ.isCovariantDerivativeOnUniv.sub
          ((hRτ1.sub_section hRσ1).mdifferentiableAt (by simp))
          ((J.toEndomorphism.contMDiff.clm_bundle_apply
            (hRτ2.sub_section hRσ2)).mdifferentiableAt (by simp)),
        sub_apply,
        covτ.isCovariantDerivativeOnUniv.sub (hRτ1.mdifferentiableAt (by simp))
          (hRσ1.mdifferentiableAt (by simp)),
        sub_apply, hJsub,
        covτ.isCovariantDerivativeOnUniv.sub (hRτ2.mdifferentiableAt (by simp))
          (hRσ2.mdifferentiableAt (by simp)),
        sub_apply]
      have hdτ1 : covτ (fun y ↦ covτ.curvatureTensor y (F k y) (F a y) (F c y)) x (b k) =
          covτ.derivCurvatureTensor covτ x (b k) (b k) (b a) (b c) := by
        have h1 := covτ.derivCurvatureTensor_apply covτ x (b k) (hF_sm k) (hF_sm a) (hF_sm c)
        have hpk : covτ (F k) x (b k) = 0 := by rw [hF_par' k]; simp
        have hpa : covτ (F a) x (b k) = 0 := by rw [hF_par' a]; simp
        have hpc : covτ (F c) x (b k) = 0 := by rw [hF_par' c]; simp
        rw [hpk, hpa, hpc, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
          LinearMap.zero_apply, map_zero, sub_zero, sub_zero, sub_zero, hFx k, hFx a, hFx c] at h1
        have heq : (fun y ↦ covτ.curvatureTensor y (F k y) (F a y) (F c y)) =
            covτ.curvatureOperator (F k) (F a) (F c) :=
          funext fun y ↦ covτ.curvatureTensor_apply y (hF_sm k) (hF_sm a) (hF_sm c)
        rw [heq, ← h1]
      have hdτ2 : covτ (fun y ↦ covτ.curvatureTensor y (F k y) (JF a y) (F c y)) x (b k) =
          covτ.derivCurvatureTensor covτ x (b k) (b k) (J x (b a)) (b c) := by
        have h1 := covτ.derivCurvatureTensor_apply covτ x (b k) (hF_sm k) (hJF_sm a) (hF_sm c)
        have hpk : covτ (F k) x (b k) = 0 := by rw [hF_par' k]; simp
        have hpa : covτ (JF a) x (b k) = 0 := by rw [hJF_par a]; simp
        have hpc : covτ (F c) x (b k) = 0 := by rw [hF_par' c]; simp
        rw [hpk, hpa, hpc, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
          LinearMap.zero_apply, map_zero, sub_zero, sub_zero, sub_zero, hFx k, hFx c] at h1
        simp only [JF, hFx a] at h1
        have heq : (fun y ↦ covτ.curvatureTensor y (F k y) (JF a y) (F c y)) =
            covτ.curvatureOperator (F k) (JF a) (F c) :=
          funext fun y ↦ covτ.curvatureTensor_apply y (hF_sm k) (hJF_sm a) (hF_sm c)
        rw [heq, ← h1]
      have hdσ1 : covτ (fun y ↦ covσ.curvatureTensor y (F k y) (F a y) (F c y)) x (b k) =
          covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
            T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
            covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (b a) (T (b c) (b k)) := by
        have h := deriv_backgroundCurvature_parallel hσ hτ x (hF_sm k) (hF_sm a) (hF_sm c)
          (hF_par k) (hF_par a) (hF_par c) (b k)
        dsimp only at h; simp only [hFx k, hFx a, hFx c] at h; exact h
      have hdσ2 : covτ (fun y ↦ covσ.curvatureTensor y (F k y) (JF a y) (F c y)) x (b k) =
          covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
            T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
            covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k)) := by
        have h := deriv_backgroundCurvature_parallel hσ hτ x (hF_sm k) (hJF_sm a) (hF_sm c)
          (hF_par k) (hJF_par a) (hF_par c) (b k)
        dsimp only at h; simp only [hFx k, hFx a, hFx c, JF] at h; exact h
      rw [hdτ1, hdτ2, hdσ1, hdσ2]
      change _ - _ - J.toEndomorphism x (_ - _) = _
      rw [map_sub]; abel
    have hsplit : ∑ k : Fin d,
        ⟪covτ (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) x (b k),
          z⟫ =
        (∑ k : Fin d, ⟪covτ.derivCurvatureTensor covτ x (b k) (b k) (b a) (b c) -
          J x (covτ.derivCurvatureTensor covτ x (b k) (b k) (J x (b a)) (b c)), z⟫) -
        (∑ k : Fin d, ⟪(covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
            T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
            covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
          J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
            T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
            covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))), z⟫) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k, inner_sub_left]
    rw [hsplit]
    congr 1
    have hsb := sum_inner_derivCurvatureTensor_continuity_eq hσ hτ hRic x b' (b a) (b c) z
    dsimp only at hsb
    exact hsb
  have hcomb : ∑ k : Fin d,
      ⟪covτ (fun y ↦ (2 : ℝ) • derivConnDiffPartTwo hσ hτ y (F k y) (F a y) (F c y)) x (b k),
        z⟫ =
      (∑ k : Fin d, ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k), z⟫) +
      (∑ k : Fin d,
        ⟪J x (covτ (fun y ↦ derivConnDiff hσ hτ y (JF k y) (F a y) (F c y)) x (b k)), z⟫) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hD2_split k, inner_add_left]
  dsimp only
  change ∑ k : Fin d, ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k), z⟫ =
    2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x z (T (b c) (b a)) -
    ∑ k, ⟪(covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
      T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
      covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
      covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
      covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
      J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
      T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
      covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
      covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
      covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))), z⟫ -
    hτ.ricciTensor x (T (b a) (b c)) z +
    ∑ m, hτ.ricciTensor x (b a) (b m) * ⟪T (b m) (b c), z⟫ +
    ∑ m, hτ.ricciTensor x (b c) (b m) * ⟪T (b a) (b m), z⟫
  linarith [hcomb, hcomm_sum, hD2_rhs]


/-- Pointwise operator-norm bound on `T = connDiff hσ hτ`:
`‖T(u, v)‖²_{g_τ} ≤ ‖u‖²_{g_τ} * ‖v‖²_{g_τ} * connDiffTauNormSq hσ hτ x`. -/
theorem inner_connDiff_self_le_mul_connDiffTauNormSq
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x u v) (connDiff hσ hτ x u v) ≤
      hτ.toContMDiffRiemannianMetric.inner x u u *
        hτ.toContMDiffRiemannianMetric.inner x v v * connDiffTauNormSq hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := bochRB hτ
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  let b' := b.map (bochToKahlerLIE hτ x)
  have hS : connDiffTauNormSq hσ hτ x =
      ∑ a, ∑ c, ‖connDiff hσ hτ x (b a) (b c)‖ ^ 2 := by
    rw [connDiffTauNormSq_eq_sum hσ hτ x b']
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    change hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x (b a) (b c))
        (connDiff hσ hτ x (b a) (b c)) = ‖connDiff hσ hτ x (b a) (b c)‖ ^ 2
    rw [← boch_norm_sq hτ]
  have hexp : connDiff hσ hτ x u v =
      ∑ a, ∑ c, (⟪b a, u⟫ * ⟪b c, v⟫) • connDiff hσ hτ x (b a) (b c) := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [map_sum, sum_apply, map_smul, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
  have hnorm : ‖connDiff hσ hτ x u v‖ ≤
      ∑ p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
          Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
        (|⟪b p.1, u⟫ * ⟪b p.2, v⟫|) * ‖connDiff hσ hτ x (b p.1) (b p.2)‖ := by
    rw [hexp, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
        Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ↦ |⟪b p.1, u⟫ * ⟪b p.2, v⟫|)
    (fun p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
        Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ↦ ‖connDiff hσ hτ x (b p.1) (b p.2)‖)
  have hparse (w : TangentSpace 𝓘(ℝ, E) x) : ∑ i, ⟪b i, w⟫ ^ 2 = ⟪w, w⟫ := by
    have hp := b.sum_sq_norm_inner_right w
    simp only [Real.norm_eq_abs, sq_abs] at hp; rw [hp, real_inner_self_eq_norm_sq]
  have hA : ∑ p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
        Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      |⟪b p.1, u⟫ * ⟪b p.2, v⟫| ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ := by
    simp only [sq_abs, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hparse]
  have hB : ∑ p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
        Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      ‖connDiff hσ hτ x (b p.1) (b p.2)‖ ^ 2 = connDiffTauNormSq hσ hτ x := by
    rw [hS, Fintype.sum_prod_type]
  rw [hA, hB] at hcs
  change ⟪connDiff hσ hτ x u v, connDiff hσ hτ x u v⟫ ≤
    ⟪u, u⟫ * ⟪v, v⟫ * connDiffTauNormSq hσ hτ x
  rw [real_inner_self_eq_norm_sq]
  have hsq : ‖connDiff hσ hτ x u v‖ ^ 2 ≤
      (∑ p : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) ×
          Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
        |⟪b p.1, u⟫ * ⟪b p.2, v⟫| * ‖connDiff hσ hτ x (b p.1) (b p.2)‖) ^ 2 := by
    have hnn := norm_nonneg (connDiff hσ hτ x u v)
    nlinarith
  exact hsq.trans hcs

/-- Express `Δ_{g_τ} S(x)` in a `∇^τ`-parallel orthonormal frame `F` at `x`. -/
private theorem laplace_connDiffTauNormSq_eq_parallel [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) {d : ℕ}
    (hd : d = Module.finrank ℝ E)
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ := bochRB hτ; OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x))
    {F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y} {U : Set M} (hU : U ∈ 𝓝 x)
    (hF_sm : ∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i)))
    (hF_ortho : have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ
      ∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y))
    (hFx : ∀ i, F i x = b i)
    (hF_par : ∀ i, leviCivitaOfKahler hτ (F i) x = 0) :
    kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) x =
      2 * ∑ k : Fin d, ∑ a : Fin d, ∑ c : Fin d,
          hτ.toContMDiffRiemannianMetric.inner x
            (derivConnDiff hσ hτ x (b k) (b a) (b c))
            (derivConnDiff hσ hτ x (b k) (b a) (b c)) +
        2 * ∑ a : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          hτ.toContMDiffRiemannianMetric.inner x
            (leviCivitaOfKahler hτ
              (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k))
            (connDiff hσ hτ x (b a) (b c)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := bochRB hτ; let _ := bochCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  let T := connDiff hσ hτ x
  have hS_sm := contMDiff_connDiffTauNormSq hσ hτ
  rw [kahlerLaplacian_eq_laplaceBeltrami_withMetric hτ ((hS_sm x).of_le (by simp)),
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) (connDiffTauNormSq hσ hτ) x b]
  have hH_k (k : Fin d) : Manifold.hessian 𝓘(ℝ, E) (connDiffTauNormSq hσ hτ) x (b k) (b k) =
      2 * ∑ a : Fin d, ∑ c : Fin d,
          ⟪derivConnDiff hσ hτ x (b k) (b a) (b c),
            derivConnDiff hσ hτ x (b k) (b a) (b c)⟫ +
        2 * ∑ a : Fin d, ∑ c : Fin d,
          ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k),
            T (b a) (b c)⟫ := by
    have hH := Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
      ((hS_sm.of_le (by simp)).contMDiffAt) (F k) (F k) ((hF_sm k).mdifferentiableAt (by simp))
    have hF_par' (i : Fin d) : covτ (F i) x = 0 := hF_par i
    have hpk : covτ (F k) x (b k) = 0 := by rw [hF_par' k]; simp
    rw [hFx k, hpk, map_zero, sub_zero] at hH
    have hEv : (fun y ↦ mvfderiv 𝓘(ℝ, E) (connDiffTauNormSq hσ hτ) y (F k y)) =ᶠ[𝓝 x]
        fun y ↦ 2 * ∑ a : Fin d, ∑ c : Fin d,
          ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
            connDiff hσ hτ y (F a y) (F c y)⟫ := by
      filter_upwards [hU] with y hy
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin, hd]; exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byM := orthonormalBasisOfFrame (hF_ortho y hy) hcard
      let by' := byM.map (bochToKahlerLIE hτ y)
      have hby' (a) : (by' a : TangentSpace 𝓘(ℝ, E) y) = F a y := by
        change byM a = F a y; exact orthonormalBasisOfFrame_apply _ _ a
      simpa only [hby', bochRB_inner] using mvfderiv_connDiffTauNormSq_eq hσ hτ y by' (F k y)
    rw [hH, hEv.mvfderiv_eq]
    have hD_sm (a c : Fin d) := contMDiff_derivConnDiff_apply hσ hτ (hF_sm k) (hF_sm a) (hF_sm c)
    have hT_sm (a c : Fin d) := contMDiff_connDiff_apply hσ hτ (hF_sm a) (hF_sm c)
    have hdiff_ac (a c : Fin d) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y ↦ ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
          connDiff hσ hτ y (F a y) (F c y)⟫) x :=
      (contMDiff_kahlerInner hτ (hD_sm a c) (hT_sm a c)).mdifferentiableAt (by simp)
    have hHsm := (HasMFDerivAt.sum (t := Finset.univ) fun a _ ↦
      HasMFDerivAt.sum (t := Finset.univ) fun c _ ↦ (hdiff_ac a c).hasMFDerivAt).const_smul
      (2 : ℝ)
    have hsum_f : (fun y ↦ 2 * ∑ a : Fin d, ∑ c : Fin d,
        ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
          connDiff hσ hτ y (F a y) (F c y)⟫) =
        (2 : ℝ) • ∑ a : Fin d, ∑ c : Fin d, fun y ↦
          ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
            connDiff hσ hτ y (F a y) (F c y)⟫ := by
      funext y; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hsum_f]
    have hmeq : mvfderiv 𝓘(ℝ, E) ((2 : ℝ) • ∑ a : Fin d, ∑ c : Fin d, fun y ↦
        ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
          connDiff hσ hτ y (F a y) (F c y)⟫) x =
        (2 : ℝ) • ∑ a : Fin d, ∑ c : Fin d, mvfderiv 𝓘(ℝ, E) (fun y ↦
          ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
            connDiff hσ hτ y (F a y) (F c y)⟫) x := hHsm.mfderiv
    rw [hmeq]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    have hpt (a c : Fin d) : mvfderiv 𝓘(ℝ, E)
        (fun y ↦ ⟪derivConnDiff hσ hτ y (F k y) (F a y) (F c y),
          connDiff hσ hτ y (F a y) (F c y)⟫) x (b k) =
        ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k),
          T (b a) (b c)⟫ +
        ⟪derivConnDiff hσ hτ x (b k) (b a) (b c),
          derivConnDiff hσ hτ x (b k) (b a) (b c)⟫ := by
      have hmc := mvfderiv_kahlerInner_eq hτ ((hD_sm a c).mdifferentiableAt (by simp))
        ((hT_sm a c).mdifferentiableAt (by simp)) (b k)
      have hDT := derivConnDiff_apply hσ hτ (hF_sm a) (hF_sm c) x (b k)
      have hpa : leviCivitaOfKahler hτ (F a) x (b k) = 0 := by rw [hF_par a]; simp
      have hpc : leviCivitaOfKahler hτ (F c) x (b k) = 0 := by rw [hF_par c]; simp
      rw [hpa, hpc, map_zero, zero_apply, map_zero, sub_zero, sub_zero, hFx a, hFx c] at hDT
      change mvfderiv 𝓘(ℝ, E) (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y
          (derivConnDiff hσ hτ y (F k y) (F a y) (F c y))
          (connDiff hσ hτ y (F a y) (F c y))) x (b k) = _
      rw [hmc, hFx k, hFx a, hFx c]
      change ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k),
          T (b a) (b c)⟫ +
        ⟪derivConnDiff hσ hτ x (b k) (b a) (b c),
          leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (F a y) (F c y)) x (b k)⟫ = _
      rw [← hDT]
    simp_rw [hpt, Finset.sum_add_distrib]; ring
  simp_rw [hH_k, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- **Calabi `C³` Bochner differential inequality along the continuity path** (Phong–Sesum–Sturm /
Székelyhidi Lemma 3.16 — ZERO `S^{3/2}` terms, ZERO full `R^τ` terms):
On a compact Hausdorff Kähler manifold `(M, σ)`, given metric equivalence bounds `0 < c₁ ≤ C₂`,
there exists `C_boch ≥ 0` depending ONLY on `(M, σ, c₁, C₂)` such that for ANY `t ∈ [-1, 1]` and
ANY Kähler form `τ` satisfying `c₁ g_σ ≤ g_τ ≤ C₂ g_σ` and `hτ.ricciForm = t • τ + (1 - t) • σ`,
`-C_boch * (connDiffTauNormSq hσ hτ x + 1) ≤ kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) x`
for every `x : M`. -/
theorem exists_calabi_bochner_lower_bound [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) :
    ∃ C_boch : ℝ, 0 ≤ C_boch ∧
      ∀ {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) {t : ℝ},
        |t| ≤ 1 → hτ.ricciForm = t • τ + (1 - t) • σ →
        (∀ (y : M) (v : TangentSpace 𝓘(ℝ, E) y),
          c₁ * hσ.toContMDiffRiemannianMetric.inner y v v ≤
            hτ.toContMDiffRiemannianMetric.inner y v v ∧
          hτ.toContMDiffRiemannianMetric.inner y v v ≤
            C₂ * hσ.toContMDiffRiemannianMetric.inner y v v) →
        ∀ x : M,
          -C_boch * (connDiffTauNormSq hσ hτ x + 1) ≤
            kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨M₀, M₁, hM₀, hM₁, hR₀, hR₁⟩ := exists_background_curvature_bounds hσ
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hc₁ hC₂
  let d : ℕ := Module.finrank ℝ E
  let Kσ : ℝ := Real.sqrt C₂ * M₁ / c₁ ^ 2 + 4 * Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁)
  let C_boch : ℝ :=
    2 * (d : ℝ) ^ 2 * (4 / c₁ + (2 * (d : ℝ) + 1) * (1 + 2 / c₁) + 2 * (d : ℝ) * Kσ)
  have hKσ_nn : 0 ≤ Kσ := by positivity
  have hCboch_nn : 0 ≤ C_boch := by positivity
  refine ⟨C_boch, hCboch_nn, fun {τ} hτ {t} ht hRic hmet x ↦ ?_⟩
  let _ := bochRB hτ; let _ := bochCMDRB hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  let covσ := leviCivitaOfKahler hσ
  have : covσ.ContMDiffCovariantDerivative ∞ := contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  let T := connDiff hσ hτ x
  let S : ℝ := connDiffTauNormSq hσ hτ x
  have hS_nn : 0 ≤ S := by
    let b0 := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    let b0' := b0.map (bochToKahlerLIE hτ x)
    rw [show S = connDiffTauNormSq hσ hτ x from rfl, connDiffTauNormSq_eq_sum hσ hτ x b0']
    exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦
      real_inner_self_nonneg (x := connDiff hσ hτ x (b0' a) (b0' c))
  have hsqrtS_le : Real.sqrt S ≤ S + 1 := by
    have h1 : 0 ≤ (Real.sqrt S - 1) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
    nlinarith
  have hd_eq : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = d :=
    TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x
  let b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr hd_eq)
  obtain ⟨F, U, hU, hF_sm, hF_ortho, hFx, hF_par⟩ := exists_kahler_parallel_orthonormalFrame hτ x b
  have hlap := laplace_connDiffTauNormSq_eq_parallel hσ hτ x rfl b hU hF_sm hF_ortho hFx hF_par
  have hgrad_nn : 0 ≤ 2 * ∑ k : Fin d, ∑ a : Fin d, ∑ c : Fin d,
      hτ.toContMDiffRiemannianMetric.inner x (derivConnDiff hσ hτ x (b k) (b a) (b c))
        (derivConnDiff hσ hτ x (b k) (b a) (b c)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ kahlerInner_self_nonneg hτ x _)
  have hnorm_σ_le (v : TangentSpace 𝓘(ℝ, E) x) :
      hσ.toContMDiffRiemannianMetric.inner x v v ≤ ‖v‖ ^ 2 / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm, boch_norm_sq hτ]; exact (hmet x v).1
  have hnorm_τ_le (v : TangentSpace 𝓘(ℝ, E) x) :
      ‖v‖ ^ 2 ≤ C₂ * hσ.toContMDiffRiemannianMetric.inner x v v := by
    rw [boch_norm_sq hτ]; exact (hmet x v).2
  have hσ_inner_le (u v : TangentSpace 𝓘(ℝ, E) x) :
      |hσ.toContMDiffRiemannianMetric.inner x u v| ≤ ‖u‖ * ‖v‖ / c₁ := by
    have hbound : |hσ.toContMDiffRiemannianMetric.inner x u v| ^ 2 ≤ (‖u‖ * ‖v‖ / c₁) ^ 2 := by
      rw [sq_abs]
      calc hσ.toContMDiffRiemannianMetric.inner x u v ^ 2
          ≤ hσ.toContMDiffRiemannianMetric.inner x u u *
              hσ.toContMDiffRiemannianMetric.inner x v v := kahlerInner_sq_le hσ x u v
        _ ≤ (‖u‖ ^ 2 / c₁) * (‖v‖ ^ 2 / c₁) := mul_le_mul (hnorm_σ_le u) (hnorm_σ_le v)
            (kahlerInner_self_nonneg hσ x v) (by positivity)
        _ = (‖u‖ * ‖v‖ / c₁) ^ 2 := by ring
    exact le_of_sq_le_sq_of_nonneg hbound (by positivity)
  have hRic_le (u v : TangentSpace 𝓘(ℝ, E) x) :
      |hτ.ricciTensor x u v| ≤ (1 + 2 / c₁) * (‖u‖ * ‖v‖) := by
    rw [ricciTensor_eq_of_continuity_ricciForm hσ hτ hRic x u v]
    have h1t : |1 - t| ≤ 2 := by rw [abs_le] at ht ⊢; constructor <;> linarith
    have hτcs : |hτ.toContMDiffRiemannianMetric.inner x u v| ≤ ‖u‖ * ‖v‖ :=
      abs_real_inner_le_norm u v
    calc |t * hτ.toContMDiffRiemannianMetric.inner x u v +
          (1 - t) * hσ.toContMDiffRiemannianMetric.inner x u v|
        ≤ |t| * |hτ.toContMDiffRiemannianMetric.inner x u v| +
          |1 - t| * |hσ.toContMDiffRiemannianMetric.inner x u v| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (‖u‖ * ‖v‖) + 2 * (‖u‖ * ‖v‖ / c₁) := by
            gcongr; exact hσ_inner_le u v
      _ = (1 + 2 / c₁) * (‖u‖ * ‖v‖) := by ring
  have hT_le (u v : TangentSpace 𝓘(ℝ, E) x) : ‖T u v‖ ≤ ‖u‖ * ‖v‖ * Real.sqrt S := by
    have hsq := inner_connDiff_self_le_mul_connDiffTauNormSq hσ hτ x u v
    rw [← boch_norm_sq hτ, ← boch_norm_sq hτ, ← boch_norm_sq hτ] at hsq
    have hrhs : (‖u‖ * ‖v‖ * Real.sqrt S) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 * S := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn]
    exact le_of_sq_le_sq_of_nonneg (hsq.trans_eq hrhs.symm) (by positivity)
  have hRσ_le (u v w : TangentSpace 𝓘(ℝ, E) x) :
      ‖covσ.curvatureTensor x u v w‖ ≤
        Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * (‖u‖ * ‖v‖ * ‖w‖) := by
    have hprod : hσ.toContMDiffRiemannianMetric.inner x u u *
        hσ.toContMDiffRiemannianMetric.inner x v v *
        hσ.toContMDiffRiemannianMetric.inner x w w ≤
        (‖u‖ ^ 2 / c₁) * (‖v‖ ^ 2 / c₁) * (‖w‖ ^ 2 / c₁) :=
      mul_le_mul (mul_le_mul (hnorm_σ_le u) (hnorm_σ_le v) (kahlerInner_self_nonneg hσ x v)
        (by positivity)) (hnorm_σ_le w) (kahlerInner_self_nonneg hσ x w) (by positivity)
    have hsq_le : ‖covσ.curvatureTensor x u v w‖ ^ 2 ≤
        (Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * (‖u‖ * ‖v‖ * ‖w‖)) ^ 2 := by
      calc ‖covσ.curvatureTensor x u v w‖ ^ 2
          ≤ C₂ * (M₀ ^ 2 * (hσ.toContMDiffRiemannianMetric.inner x u u *
              hσ.toContMDiffRiemannianMetric.inner x v v *
              hσ.toContMDiffRiemannianMetric.inner x w w)) :=
            (hnorm_τ_le _).trans (mul_le_mul_of_nonneg_left
              ((hR₀ x u v w).trans_eq (by ring)) hC₂_pos.le)
        _ ≤ C₂ * (M₀ ^ 2 * ((‖u‖ ^ 2 / c₁) * (‖v‖ ^ 2 / c₁) * (‖w‖ ^ 2 / c₁))) := by gcongr
        _ = (Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * (‖u‖ * ‖v‖ * ‖w‖)) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt hc₁.le, Real.sq_sqrt hC₂_pos.le]; ring
    exact le_of_sq_le_sq_of_nonneg hsq_le (by positivity)
  have hdRσ_le (p u v w : TangentSpace 𝓘(ℝ, E) x) :
      ‖covσ.derivCurvatureTensor covσ x p u v w‖ ≤
        Real.sqrt C₂ * M₁ / c₁ ^ 2 * (‖p‖ * ‖u‖ * ‖v‖ * ‖w‖) := by
    have hprod : hσ.toContMDiffRiemannianMetric.inner x p p *
        hσ.toContMDiffRiemannianMetric.inner x u u *
        hσ.toContMDiffRiemannianMetric.inner x v v *
        hσ.toContMDiffRiemannianMetric.inner x w w ≤
        (‖p‖ ^ 2 / c₁) * (‖u‖ ^ 2 / c₁) * (‖v‖ ^ 2 / c₁) * (‖w‖ ^ 2 / c₁) :=
      mul_le_mul (mul_le_mul (mul_le_mul (hnorm_σ_le p) (hnorm_σ_le u)
        (kahlerInner_self_nonneg hσ x u) (by positivity)) (hnorm_σ_le v)
        (kahlerInner_self_nonneg hσ x v) (by positivity)) (hnorm_σ_le w)
        (kahlerInner_self_nonneg hσ x w) (by positivity)
    have hsq_le : ‖covσ.derivCurvatureTensor covσ x p u v w‖ ^ 2 ≤
        (Real.sqrt C₂ * M₁ / c₁ ^ 2 * (‖p‖ * ‖u‖ * ‖v‖ * ‖w‖)) ^ 2 := by
      calc ‖covσ.derivCurvatureTensor covσ x p u v w‖ ^ 2
          ≤ C₂ * (M₁ ^ 2 * (hσ.toContMDiffRiemannianMetric.inner x p p *
              hσ.toContMDiffRiemannianMetric.inner x u u *
              hσ.toContMDiffRiemannianMetric.inner x v v *
              hσ.toContMDiffRiemannianMetric.inner x w w)) :=
            (hnorm_τ_le _).trans (mul_le_mul_of_nonneg_left
              ((hR₁ x p u v w).trans_eq (by ring)) hC₂_pos.le)
        _ ≤ C₂ * (M₁ ^ 2 *
              ((‖p‖ ^ 2 / c₁) * (‖u‖ ^ 2 / c₁) * (‖v‖ ^ 2 / c₁) * (‖w‖ ^ 2 / c₁))) := by
            gcongr
        _ = (Real.sqrt C₂ * M₁ / c₁ ^ 2 * (‖p‖ * ‖u‖ * ‖v‖ * ‖w‖)) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt hC₂_pos.le]; ring
    exact le_of_sq_le_sq_of_nonneg hsq_le (by positivity)
  have hBσ_le (w u v z : TangentSpace 𝓘(ℝ, E) x) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
      (hz : ‖z‖ ≤ Real.sqrt S) :
      |⟪covσ.derivCurvatureTensor covσ x w w u v +
          T (covσ.curvatureTensor x w u v) w -
          covσ.curvatureTensor x (T w w) u v -
          covσ.curvatureTensor x w (T u w) v -
          covσ.curvatureTensor x w u (T v w), z⟫| ≤ Kσ * (S + 1) := by
    have ht1 : ‖covσ.derivCurvatureTensor covσ x w w u v‖ ≤ Real.sqrt C₂ * M₁ / c₁ ^ 2 := by
      simpa only [hw, hu, hv, mul_one] using hdRσ_le w w u v
    have ht2 : ‖T (covσ.curvatureTensor x w u v) w‖ ≤
        Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * Real.sqrt S := by
      have h1 := hT_le (covσ.curvatureTensor x w u v) w
      have h2 := hRσ_le w u v
      simp only [hw, hu, hv, mul_one] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg S))
    have ht3 : ‖covσ.curvatureTensor x (T w w) u v‖ ≤
        Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * Real.sqrt S := by
      have h1 := hRσ_le (T w w) u v
      have h2 := hT_le w w
      simp only [hw, hu, hv, mul_one, one_mul] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have ht4 : ‖covσ.curvatureTensor x w (T u w) v‖ ≤
        Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * Real.sqrt S := by
      have h1 := hRσ_le w (T u w) v
      have h2 := hT_le u w
      simp only [hw, hu, hv, mul_one, one_mul] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have ht5 : ‖covσ.curvatureTensor x w u (T v w)‖ ≤
        Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * Real.sqrt S := by
      have h1 := hRσ_le w u (T v w)
      have h2 := hT_le v w
      simp only [hw, hu, hv, mul_one, one_mul] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hnorm_sum : ‖covσ.derivCurvatureTensor covσ x w w u v +
          T (covσ.curvatureTensor x w u v) w -
          covσ.curvatureTensor x (T w w) u v -
          covσ.curvatureTensor x w (T u w) v -
          covσ.curvatureTensor x w u (T v w)‖ ≤
        Real.sqrt C₂ * M₁ / c₁ ^ 2 +
          4 * (Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁)) * Real.sqrt S := by
      have hn1 := norm_sub_le (covσ.derivCurvatureTensor covσ x w w u v +
        T (covσ.curvatureTensor x w u v) w - covσ.curvatureTensor x (T w w) u v -
        covσ.curvatureTensor x w (T u w) v) (covσ.curvatureTensor x w u (T v w))
      have hn2 := norm_sub_le (covσ.derivCurvatureTensor covσ x w w u v +
        T (covσ.curvatureTensor x w u v) w - covσ.curvatureTensor x (T w w) u v)
        (covσ.curvatureTensor x w (T u w) v)
      have hn3 := norm_sub_le (covσ.derivCurvatureTensor covσ x w w u v +
        T (covσ.curvatureTensor x w u v) w) (covσ.curvatureTensor x (T w w) u v)
      have hn4 := norm_add_le (covσ.derivCurvatureTensor covσ x w w u v)
        (T (covσ.curvatureTensor x w u v) w)
      linarith
    have hcs := abs_real_inner_le_norm (covσ.derivCurvatureTensor covσ x w w u v +
        T (covσ.curvatureTensor x w u v) w - covσ.curvatureTensor x (T w w) u v -
        covσ.curvatureTensor x w (T u w) v - covσ.curvatureTensor x w u (T v w)) z
    have hS_sq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nn
    calc |⟪_, z⟫|
        ≤ ‖_‖ * ‖z‖ := hcs
      _ ≤ (Real.sqrt C₂ * M₁ / c₁ ^ 2 +
            4 * (Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁)) * Real.sqrt S) * Real.sqrt S :=
          mul_le_mul hnorm_sum hz (norm_nonneg z) (by positivity)
      _ = Real.sqrt C₂ * M₁ / c₁ ^ 2 * Real.sqrt S +
            4 * Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * S := by
          rw [add_mul, mul_assoc, hS_sq]; ring
      _ ≤ Real.sqrt C₂ * M₁ / c₁ ^ 2 * (S + 1) +
            4 * Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * (S + 1) := by
          have h1 : Real.sqrt C₂ * M₁ / c₁ ^ 2 * Real.sqrt S ≤
              Real.sqrt C₂ * M₁ / c₁ ^ 2 * (S + 1) :=
            mul_le_mul_of_nonneg_left hsqrtS_le (by positivity)
          have h2 : 4 * Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * S ≤
              4 * Real.sqrt C₂ * M₀ / (c₁ * Real.sqrt c₁) * (S + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = Kσ * (S + 1) := by simp only [Kσ]; ring
  -- Step 3: Bound each `(a, c)` block using `sum_inner_deriv_derivConnDiff_parallel`.
  have hblock (a c : Fin d) :
      -(4 / c₁ + (2 * (d : ℝ) + 1) * (1 + 2 / c₁) + 2 * (d : ℝ) * Kσ) * (S + 1) ≤
        ∑ k : Fin d, ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k),
          T (b a) (b c)⟫ := by
    have hpar_eq := sum_inner_deriv_derivConnDiff_parallel hσ hτ hRic x b hU hF_sm hF_ortho hFx
      hF_par a c (T (b a) (b c))
    dsimp only at hpar_eq
    change _ ≤ ∑ k : Fin d, hτ.toContMDiffRiemannianMetric.inner x
      (leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k))
      (T (b a) (b c))
    rw [hpar_eq]
    have hbn (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.1 i
    have hJbn (i : Fin d) : ‖J x (b i)‖ = 1 := by
      have := (boch_J_isometry hτ x).norm_map (b i); rwa [hbn i] at this
    have hz_le (i j : Fin d) : ‖T (b i) (b j)‖ ≤ Real.sqrt S := by
      simpa only [hbn i, hbn j, mul_one, one_mul] using hT_le (b i) (b j)
    have hS_sq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nn
    have h1t : |1 - t| ≤ 2 := by rw [abs_le] at ht ⊢; constructor <;> linarith
    have hI1 : |2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x (T (b a) (b c))
        (T (b c) (b a))| ≤ 4 / c₁ * (S + 1) := by
      have h1 := hσ_inner_le (T (b a) (b c)) (T (b c) (b a))
      have h2 : ‖T (b a) (b c)‖ * ‖T (b c) (b a)‖ / c₁ ≤ S / c₁ := by
        have hm := mul_le_mul (hz_le a c) (hz_le c a) (norm_nonneg _) (Real.sqrt_nonneg S)
        rw [hS_sq] at hm; exact div_le_div_of_nonneg_right hm hc₁.le
      calc |2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x (T (b a) (b c)) (T (b c) (b a))|
          = 2 * |1 - t| * |hσ.toContMDiffRiemannianMetric.inner x (T (b a) (b c))
              (T (b c) (b a))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * 2 * (S / c₁) := by gcongr; exact h1.trans h2
        _ ≤ 4 / c₁ * (S + 1) := by
            have : 0 ≤ 4 / c₁ := by positivity
            nlinarith [show 2 * 2 * (S / c₁) = 4 / c₁ * S by ring]
    have hI3 : |hτ.ricciTensor x (T (b a) (b c)) (T (b a) (b c))| ≤ (1 + 2 / c₁) * (S + 1) := by
      have h1 := hRic_le (T (b a) (b c)) (T (b a) (b c))
      have hm := mul_le_mul (hz_le a c) (hz_le a c) (norm_nonneg _) (Real.sqrt_nonneg S)
      rw [hS_sq] at hm
      have hnn : 0 ≤ 1 + 2 / c₁ := by positivity
      calc |hτ.ricciTensor x (T (b a) (b c)) (T (b a) (b c))|
          ≤ (1 + 2 / c₁) * (‖T (b a) (b c)‖ * ‖T (b a) (b c)‖) := h1
        _ ≤ (1 + 2 / c₁) * S := mul_le_mul_of_nonneg_left hm hnn
        _ ≤ (1 + 2 / c₁) * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hnn
    have hI4 : |∑ m : Fin d, hτ.ricciTensor x (b a) (b m) *
        hτ.toContMDiffRiemannianMetric.inner x (T (b m) (b c)) (T (b a) (b c))| ≤
        (d : ℝ) * (1 + 2 / c₁) * (S + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (m : Fin d) : |hτ.ricciTensor x (b a) (b m) *
          hτ.toContMDiffRiemannianMetric.inner x (T (b m) (b c)) (T (b a) (b c))| ≤
          (1 + 2 / c₁) * (S + 1) := by
        rw [abs_mul]
        have hr : |hτ.ricciTensor x (b a) (b m)| ≤ 1 + 2 / c₁ := by
          simpa only [hbn a, hbn m, mul_one] using hRic_le (b a) (b m)
        have hi : |hτ.toContMDiffRiemannianMetric.inner x (T (b m) (b c)) (T (b a) (b c))| ≤
            S + 1 := by
          have hcs := abs_real_inner_le_norm (T (b m) (b c)) (T (b a) (b c))
          have hm := mul_le_mul (hz_le m c) (hz_le a c) (norm_nonneg _) (Real.sqrt_nonneg S)
          rw [hS_sq] at hm; exact hcs.trans (hm.trans (by linarith))
        exact mul_le_mul hr hi (abs_nonneg _) (by positivity)
      calc ∑ m : Fin d, |hτ.ricciTensor x (b a) (b m) *
            hτ.toContMDiffRiemannianMetric.inner x (T (b m) (b c)) (T (b a) (b c))|
          ≤ ∑ _m : Fin d, (1 + 2 / c₁) * (S + 1) := Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (d : ℝ) * (1 + 2 / c₁) * (S + 1) := by simp [mul_assoc]
    have hI5 : |∑ m : Fin d, hτ.ricciTensor x (b c) (b m) *
        hτ.toContMDiffRiemannianMetric.inner x (T (b a) (b m)) (T (b a) (b c))| ≤
        (d : ℝ) * (1 + 2 / c₁) * (S + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (m : Fin d) : |hτ.ricciTensor x (b c) (b m) *
          hτ.toContMDiffRiemannianMetric.inner x (T (b a) (b m)) (T (b a) (b c))| ≤
          (1 + 2 / c₁) * (S + 1) := by
        rw [abs_mul]
        have hr : |hτ.ricciTensor x (b c) (b m)| ≤ 1 + 2 / c₁ := by
          simpa only [hbn c, hbn m, mul_one] using hRic_le (b c) (b m)
        have hi : |hτ.toContMDiffRiemannianMetric.inner x (T (b a) (b m)) (T (b a) (b c))| ≤
            S + 1 := by
          have hcs := abs_real_inner_le_norm (T (b a) (b m)) (T (b a) (b c))
          have hm := mul_le_mul (hz_le a m) (hz_le a c) (norm_nonneg _) (Real.sqrt_nonneg S)
          rw [hS_sq] at hm; exact hcs.trans (hm.trans (by linarith))
        exact mul_le_mul hr hi (abs_nonneg _) (by positivity)
      calc ∑ m : Fin d, |hτ.ricciTensor x (b c) (b m) *
            hτ.toContMDiffRiemannianMetric.inner x (T (b a) (b m)) (T (b a) (b c))|
          ≤ ∑ _m : Fin d, (1 + 2 / c₁) * (S + 1) := Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (d : ℝ) * (1 + 2 / c₁) * (S + 1) := by simp [mul_assoc]
    have hI2 : |∑ k : Fin d, hτ.toContMDiffRiemannianMetric.inner x
        ((covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
            T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
            covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
          J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
            T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
            covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))))
        (T (b a) (b c))| ≤ 2 * (d : ℝ) * Kσ * (S + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (k : Fin d) : |hτ.toContMDiffRiemannianMetric.inner x
          ((covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
              T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
              covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
              covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
              covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
            J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
              T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
              covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
              covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
              covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))))
          (T (b a) (b c))| ≤ 2 * Kσ * (S + 1) := by
        change |⟪_ - J x _, T (b a) (b c)⟫| ≤ _
        rw [inner_sub_left]
        have hJadj : ⟪J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
            T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
            covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
            covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
            covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))), T (b a) (b c)⟫ =
            -⟪covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
              T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
              covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
              covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
              covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k)),
              J x (T (b a) (b c))⟫ :=
          kahlerMetric_inner_J_left hτ x _ _
        have hJz : ‖J x (T (b a) (b c))‖ ≤ Real.sqrt S := by
          have h1 : ‖J x (T (b a) (b c))‖ = ‖T (b a) (b c)‖ :=
            (boch_J_isometry hτ x).norm_map (T (b a) (b c))
          rw [h1]; exact hz_le a c
        have hb1 := hBσ_le (b k) (b a) (b c) (T (b a) (b c)) (hbn k) (hbn a) (hbn c) (hz_le a c)
        have hb2 := hBσ_le (b k) (J x (b a)) (b c) (J x (T (b a) (b c)))
          (hbn k) (hJbn a) (hbn c) hJz
        rw [hJadj, sub_neg_eq_add]
        exact (abs_add_le _ _).trans (by linarith)
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      refine hsum_le.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hlo1 := neg_abs_le (2 * (1 - t) *
      hσ.toContMDiffRiemannianMetric.inner x (T (b a) (b c)) (T (b c) (b a)))
    have hhi2 := le_abs_self (∑ k : Fin d, hτ.toContMDiffRiemannianMetric.inner x
      ((covσ.derivCurvatureTensor covσ x (b k) (b k) (b a) (b c) +
          T (covσ.curvatureTensor x (b k) (b a) (b c)) (b k) -
          covσ.curvatureTensor x (T (b k) (b k)) (b a) (b c) -
          covσ.curvatureTensor x (b k) (T (b a) (b k)) (b c) -
          covσ.curvatureTensor x (b k) (b a) (T (b c) (b k))) -
        J x (covσ.derivCurvatureTensor covσ x (b k) (b k) (J x (b a)) (b c) +
          T (covσ.curvatureTensor x (b k) (J x (b a)) (b c)) (b k) -
          covσ.curvatureTensor x (T (b k) (b k)) (J x (b a)) (b c) -
          covσ.curvatureTensor x (b k) (T (J x (b a)) (b k)) (b c) -
          covσ.curvatureTensor x (b k) (J x (b a)) (T (b c) (b k))))
      (T (b a) (b c)))
    have hhi3 := le_abs_self (hτ.ricciTensor x (T (b a) (b c)) (T (b a) (b c)))
    have hlo4 := neg_abs_le (∑ m : Fin d, hτ.ricciTensor x (b a) (b m) *
      hτ.toContMDiffRiemannianMetric.inner x (T (b m) (b c)) (T (b a) (b c)))
    have hlo5 := neg_abs_le (∑ m : Fin d, hτ.ricciTensor x (b c) (b m) *
      hτ.toContMDiffRiemannianMetric.inner x (T (b a) (b m)) (T (b a) (b c)))
    linarith
  have hsum_lo : -C_boch * (S + 1) ≤ 2 * ∑ a : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      hτ.toContMDiffRiemannianMetric.inner x
        (leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k))
        (connDiff hσ hτ x (b a) (b c)) := by
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hblock a c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : 2 * ((d : ℝ) * ((d : ℝ) *
        (-(4 / c₁ + (2 * (d : ℝ) + 1) * (1 + 2 / c₁) + 2 * (d : ℝ) * Kσ) * (S + 1)))) =
        -C_boch * (S + 1) := by simp only [C_boch]; ring
    change _ ≤ 2 * ∑ a : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      ⟪covτ (fun y ↦ derivConnDiff hσ hτ y (F k y) (F a y) (F c y)) x (b k), T (b a) (b c)⟫
    linarith
  change -C_boch * (S + 1) ≤ kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) x
  linarith [hlap, hgrad_nn, hsum_lo]

end CalabiBochner

end BandoMabuchi
end TauCeti

end

