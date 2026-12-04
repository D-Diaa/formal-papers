/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerHessian
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Futaki's First Eigenvalue Estimate on Closed Kähler Manifolds

Futaki's sharp lower bound `2 * c ≤ μ` for nonzero-gradient (in particular, nonzero mean-zero)
smooth Laplace–Beltrami eigenfunctions `Δ_g f = -μ * f` on compact boundaryless Kähler manifolds
`(M, g, J)` satisfying `Ric_g(v, v) ≥ c * ‖v‖²`, proved from the Kähler Hessian decomposition
and Bochner divergence identities in `PaperLib.Geometry.Complex.KahlerHessian`, together with
sharp `[Nontrivial]` and hypothesis-sharpness witnesses on `OnePoint ℂ`.

## Main declarations

* `TauCeti.Manifold.futaki_eigenvalue_ge_two_mul_of_ricciTensor_ge`: Futaki's eigenvalue estimate
  `2 * c ≤ μ` for smooth eigenfunctions `Δ_g f = -μ * f` with `∃ x, mgradient I f x ≠ 0`.
* `TauCeti.Manifold.futaki_eigenvalue_ge_two_mul_of_integral_eq_zero`: mean-zero corollary on
  connected compact boundaryless Kähler manifolds.
* `TauCeti.Manifold.futaki_sharp_witness_onePoint`: `[Nontrivial]` sharp witness (`μ = 4 = 2 * 2`
  for `2π • OnePoint.fubiniStudyForm`) and gradient-nonvanishing sharpness witness (`f₀ = 0`).
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.Manifold

/-! ### Part 1: Futaki's first eigenvalue theorem -/

section FutakiEstimate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)

/-- **Futaki's First Eigenvalue Estimate**: on a compact boundaryless Kähler manifold `(M, g, J)`
with `Ric_g(v, v) ≥ c * ‖v‖²` everywhere, every smooth eigenfunction `f` satisfying
`laplaceBeltrami I f = -μ * f` with `∃ x, mgradient I f x ≠ 0` satisfies `2 * c ≤ μ`. -/
theorem futaki_eigenvalue_ge_two_mul_of_ricciTensor_ge {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {c μ : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      c * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (heig : ∀ x, laplaceBeltrami I f x = -μ * f x)
    (hgrad : ∃ x, mgradient I f x ≠ 0) :
    2 * c ≤ μ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  set ν := riemannianVolume I M
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hHX : CMDiff 1 (T% (fun x ↦ leviCivitaConnection I M (mgradient I f) x
      (mgradient I f x))) :=
    ((leviCivitaConnection I M).contMDiff_apply hG hG).of_le (by simp)
  have hboch_int := integral_divergence_eq_zero hHX (HasCompactSupport.of_compactSpace _)
  have hHposX : CMDiff 1 (T% (fun x ↦ kahlerHessianPos J f x (mgradient I f x))) :=
    (contMDiff_kahlerHessianPos_mgradient J hf).of_le (by simp)
  have hpos_int := integral_divergence_eq_zero hHposX (HasCompactSupport.of_compactSpace _)
  have hgrad_lap (x : M) : mgradient I (laplaceBeltrami I f) x = (-μ) • mgradient I f x := by
    have hfun : laplaceBeltrami I f = (-μ) • f := funext heig
    rw [hfun, mgradient_smul, Pi.smul_apply]
  have hN_cont : Continuous (fun x ↦ ‖mgradient I f x‖ ^ 2) :=
    continuous_norm_sq_mgradient (hf.of_le (by simp))
  have hN_int : Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2) ν :=
    hN_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiv1_int : Integrable
      (divergence I (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y))) ν :=
    integrable_divergence hHX (HasCompactSupport.of_compactSpace _)
  have hdiv2_int : Integrable
      (divergence I (fun y ↦ kahlerHessianPos J f y (mgradient I f y))) ν :=
    integrable_divergence hHposX (HasCompactSupport.of_compactSpace _)
  have hpt (x : M) :
      (c - μ / 2) * ‖mgradient I f x‖ ^ 2 ≤
        divergence I (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)) x -
          divergence I (fun y ↦ kahlerHessianPos J f y (mgradient I f y)) x := by
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    have hd1 := divergence_hessian_mgradient hf x
    have hd2 := divergence_kahlerHessianPos_mgradient hK hf x
    have hsplit := sq_hilbertSchmidtNorm_hessian_eq_add hK.isRiemannianHermitian f x
    dsimp only at hd1 hd2 hsplit
    have hneg_nn : 0 ≤ (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2 := sq_nonneg _
    have hric_x := hRic x (mgradient I f x)
    have hlap_x : ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ =
        -μ * ‖mgradient I f x‖ ^ 2 := by
      rw [hgrad_lap x, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hint := integral_mono (hN_int.const_mul (c - μ / 2)) (hdiv1_int.sub hdiv2_int) hpt
  rw [integral_const_mul, Pi.sub_def, integral_sub hdiv1_int hdiv2_int, hboch_int, hpos_int,
    sub_zero] at hint
  obtain ⟨x₀, hx₀⟩ := hgrad
  have hpos_norm : 0 < ∫ x, ‖mgradient I f x‖ ^ 2 ∂ν :=
    hN_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))
  by_contra hlt
  have hgt : 0 < c - μ / 2 := by linarith
  linarith [mul_pos hgt hpos_norm]

/-- Mean-zero corollary of Futaki's eigenvalue estimate on a connected compact boundaryless Kähler
manifold: if `f` is smooth with `Δ_g f = -μ * f`, `∃ x, f x ≠ 0`, and `∫ f dV = 0`, then
`2 * c ≤ μ`. -/
theorem futaki_eigenvalue_ge_two_mul_of_integral_eq_zero [PreconnectedSpace M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c μ : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      c * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (heig : ∀ x, laplaceBeltrami I f x = -μ * f x)
    (hne : ∃ x, f x ≠ 0) (hmean : ∫ x, f x ∂riemannianVolume I M = 0) :
    2 * c ≤ μ := by
  refine futaki_eigenvalue_ge_two_mul_of_ricciTensor_ge hK hRic hf heig ?_
  by_contra hgrad
  push Not at hgrad
  obtain ⟨x₀, hx₀⟩ := hne
  have hconst : ∀ x, f x = f x₀ := fun x ↦
    (hf.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
      (fun z ↦ mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp (hgrad z))) x x₀
  have : Nonempty M := ⟨x₀⟩
  have hvol_pos : 0 < (riemannianVolume I M).real Set.univ := by
    rw [← TauCeti.riemannianTotalVolume_def]
    exact TauCeti.riemannianTotalVolume_pos
  have hint_const : ∫ x, f x ∂riemannianVolume I M =
      (riemannianVolume I M).real Set.univ * f x₀ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, smul_eq_mul]
  rw [hmean] at hint_const
  rcases mul_eq_zero.mp hint_const.symm with hv | hf0
  · linarith
  · exact hx₀ hf0

end FutakiEstimate

/-! ### Part 2: Sharp Futaki witness and hypothesis-sharpness witness on `OnePoint ℂ` -/

section Witnesses

private theorem laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {Ψ : M → N} (hΨ : TauCeti.IsLocalRiemannianIsometry I J Ψ)
    {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ) ∞ φ) (x : M) :
    laplaceBeltrami I (φ ∘ Ψ) x = laplaceBeltrami J φ (Ψ x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : mgradient I (φ ∘ Ψ) = VectorField.mpullback I J Ψ (mgradient J φ) :=
    funext fun y ↦ ((hΨ.mpullback_apply_eq_iff _ _).2
      (hΨ.mfderiv_mgradient_comp (hφ.mdifferentiable (by simp) (Ψ y))).symm).symm
  obtain ⟨e, he⟩ := hΨ.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hG : MDiffAt (T% (mgradient J φ)) (Ψ x) :=
    (contMDiff_mgradient (n := 1) (hφ.of_le (by simp))).mdifferentiable one_ne_zero (Ψ x)
  rw [laplaceBeltrami_def, laplaceBeltrami_def, hgrad, divergence_eq_sum_inner I _ x b,
    divergence_eq_sum_inner J _ (Ψ x) (b.map e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, ← hΨ.mfderiv_leviCivitaConnection_mpullback hG,
    hΨ.inner_mfderiv]

private theorem height_sphere_laplaceBeltrami {E₃ : Type*} [NormedAddCommGroup E₃]
    [InnerProductSpace ℝ E₃] [Fact (Module.finrank ℝ E₃ = 2 + 1)]
    (v₀ : Metric.sphere (0 : E₃) 1) (p : Metric.sphere (0 : E₃) 1) :
    laplaceBeltrami (𝓡 2) (fun q : Metric.sphere (0 : E₃) 1 ↦ ⟪(v₀ : E₃), (q : E₃)⟫) p =
      -2 * ⟪(v₀ : E₃), (p : E₃)⟫ := by
  have : FiniteDimensional ℝ E₃ := .of_fact_finrank_eq_succ 2
  let h : Metric.sphere (0 : E₃) 1 → ℝ := fun q ↦ ⟪(v₀ : E₃), (q : E₃)⟫
  have hh_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h :=
    ((innerSL ℝ (v₀ : E₃)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hhess (u w : TangentSpace (𝓡 2) p) : hessian (𝓡 2) h p u w = (-h p) * ⟪u, w⟫ := by
    let Xh := mgradient (𝓡 2) h
    have hXh_diff : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% Xh) p :=
      (contMDiff_mgradient (n := 1) (hh_smooth.of_le (by simp)) p).mdifferentiableAt one_ne_zero
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ u
    have hUd : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% U) p :=
      (hU p).mdifferentiableAt (by simp)
    have hLC := isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)
      (M := Metric.sphere (0 : E₃) 1)
    rw [hessian_def, hLC.inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) TauCeti.inner_tangentSpace_sphere hUd hXh_diff]
    have heq : (fun q : Metric.sphere (0 : E₃) 1 ↦
        mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : E₃) 1 → E₃) q (Xh q)) =
        fun q : Metric.sphere (0 : E₃) 1 ↦ (v₀ : E₃) - ⟪(v₀ : E₃), (q : E₃)⟫ • (q : E₃) :=
      funext fun q ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (v₀ : E₃) q
    have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E₃) ((↑) : Metric.sphere (0 : E₃) 1 → E₃) p :=
      (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
    have hhp : MDifferentiableAt (𝓡 2) 𝓘(ℝ) h p := (hh_smooth p).mdifferentiableAt (by simp)
    have hhι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E₃)
        (fun q : Metric.sphere (0 : E₃) 1 ↦ ⟪(v₀ : E₃), (q : E₃)⟫ • (q : E₃)) p := hhp.smul hι
    rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const,
      mvfderiv_fun_smul hhp hι]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_neg_left, inner_add_left, real_inner_smul_left,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, ← TauCeti.inner_tangentSpace_sphere]
    change -(h p * ⟪U p, w⟫ + mvfderiv (𝓡 2) h p (U p) * 0) = (-h p) * ⟪U p, w⟫
    ring
  change laplaceBeltrami (𝓡 2) h p = -2 * h p
  rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner hhess, finrank_euclideanSpace_fin]
  push_cast; ring

private theorem laplaceBeltrami_withMetric_eq_two_mul_rescale
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y))
    {φ : OnePoint ℂ → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ) (x : WithMetric g) :
    laplaceBeltrami 𝓘(ℝ, ℂ) (φ ∘ WithMetric.ofWithMetric) x =
      2 * laplaceBeltrami 𝓘(ℝ, ℂ) (φ ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (g.rescale (fun _ ↦ (2 : ℝ)) contMDiff_const fun _ ↦ (by norm_num : (0 : ℝ) < 2))
          x.ofWithMetric) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  set g₂ := g.rescale (fun _ ↦ (2 : ℝ)) contMDiff_const fun _ ↦ htwo
  have hpull (g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y)) (q : WithMetric g') :
      laplaceBeltrami 𝓘(ℝ, ℂ) (φ ∘ WithMetric.ofWithMetric) q =
        (let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
          ⟨g'.toRiemannianMetric⟩;
         let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
          (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
          Bundle.instIsContMDiffRiemannianBundle g';
         laplaceBeltrami 𝓘(ℝ, ℂ) φ q.ofWithMetric) := by
    let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      ⟨g'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
        (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      Bundle.instIsContMDiffRiemannianBundle g'
    have hisom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (WithMetric.ofWithMetric : WithMetric g' → OnePoint ℂ) :=
      { contMDiff := WithMetric.contMDiff_ofWithMetric
        isInvertible_mfderiv := fun y ↦ by
          rw [← WithMetric.coe_diffeomorph (g := g') ∞]
          exact (WithMetric.diffeomorph g' ∞).isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
        inner_mfderiv := fun y a b ↦ by rw [WithMetric.inner_def]; rfl }
    exact laplaceBeltrami_comp_of_isLocalRiemannianIsometry hisom hφ q
  have hresc :
      (let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
        ⟨g₂.toRiemannianMetric⟩;
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
        (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
        Bundle.instIsContMDiffRiemannianBundle g₂;
       laplaceBeltrami 𝓘(ℝ, ℂ) φ x.ofWithMetric) =
      2⁻¹ * (let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
          ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
          (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
          Bundle.instIsContMDiffRiemannianBundle g;
        laplaceBeltrami 𝓘(ℝ, ℂ) φ x.ofWithMetric) := by
    let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
        (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    exact g.laplaceBeltrami_rescale_const (by simp) htwo (hφ.of_le (by simp)) x.ofWithMetric
  rw [hpull g x, hpull g₂ (WithMetric.toWithMetric g₂ x.ofWithMetric),
    WithMetric.ofWithMetric_toWithMetric, hresc]
  ring

/-- **Sharp Futaki witness and hypothesis-sharpness witness on `OnePoint ℂ`**:
Equipping `OnePoint ℂ` with the Kähler form `2π • OnePoint.fubiniStudyForm` produces a compact
boundaryless Kähler manifold `(M, g, J)` with `Ric_g = 2 g` (`c = 2`) and:
1. A smooth function `f : M → ℝ` with `∃ x, mgradient f x ≠ 0` and `Δ_g f = -4 * f`, sharply
   attaining Futaki's lower bound `μ = 4 = 2 * 2`.
2. A smooth function `f₀ : M → ℝ` (namely `f₀ = 0`, where `∃ x, mgradient f₀ x ≠ 0` fails)
   satisfying `Δ_g f₀ = -0 * f₀` with `0 < 2 * 2`, confirming non-triviality of the nonzero
   gradient hypothesis. -/
theorem futaki_sharp_witness_onePoint :
    let hσ := OnePoint.isKahler_fubiniStudyForm.smul_of_pos
      (by positivity : (0 : ℝ) < 2 * Real.pi)
    let g := hσ.toContMDiffRiemannianMetric
    let M := WithMetric g
    let _ : T2Space M := (WithMetric.homeomorph g).isEmbedding.t2Space
    let J := hσ.withMetricComplexStructure
    Nontrivial M ∧ CompactSpace M ∧ J.IsKahlerStructure ∧
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (2 : ℝ) * ‖v‖ ^ 2 ≤ (leviCivitaConnection 𝓘(ℝ, ℂ) M).ricciTensor x v v) ∧
      (∃ f : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f ∧
        (∃ x, mgradient 𝓘(ℝ, ℂ) f x ≠ 0) ∧
        ∀ x, laplaceBeltrami 𝓘(ℝ, ℂ) f x = -(2 * (2 : ℝ)) * f x) ∧
      (∃ f₀ : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f₀ ∧
        (∀ x, laplaceBeltrami 𝓘(ℝ, ℂ) f₀ x = -(0 : ℝ) * f₀ x) ∧
        ¬ (2 * (2 : ℝ) ≤ 0)) := by
  dsimp only
  set hσ := OnePoint.isKahler_fubiniStudyForm.smul_of_pos
    (by positivity : (0 : ℝ) < 2 * Real.pi)
  set g := hσ.toContMDiffRiemannianMetric
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t2Space
  have hnt : Nontrivial (WithMetric g) :=
    ⟨WithMetric.toWithMetric g (0 : ℂ), WithMetric.toWithMetric g (OnePoint.infty : OnePoint ℂ),
      fun h ↦ OnePoint.coe_ne_infty 0 ((WithMetric.toWithMetric_inj g).mp h)⟩
  -- Step 1: `Ric_g(v, v) = 2 * ‖v‖²` from `OnePoint.isKahlerEinstein_fubiniStudyForm`.
  have hKE : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 2 := by
    have h := (PaperLib.Geometry.Complex.isKahlerEinstein_smul_of_pos
      OnePoint.isKahler_fubiniStudyForm (c := 2 * Real.pi) (by positivity) (4 * Real.pi)).mpr
      PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_fubiniStudyForm
    rwa [show (2 * Real.pi)⁻¹ * (4 * Real.pi) = 2 by field_simp; ring] at h
  have hRic (x : WithMetric g) (u : TangentSpace 𝓘(ℝ, ℂ) x) :
      (2 : ℝ) * ‖u‖ ^ 2 ≤ (leviCivitaConnection 𝓘(ℝ, ℂ) (WithMetric g)).ricciTensor x u u := by
    let u₀ : TangentSpace 𝓘(ℝ, ℂ) x.ofWithMetric :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x u
    have h1 : (leviCivitaConnection 𝓘(ℝ, ℂ) (WithMetric g)).ricciTensor x u u =
        hσ.ricciTensor x.ofWithMetric u₀ u₀ := by
      rw [hσ.ricciTensor_eq_leviCivitaConnection]
      let _ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
        ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
          (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
        Bundle.instIsContMDiffRiemannianBundle g
      have hhisom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (WithMetric.ofWithMetric : WithMetric g → OnePoint ℂ) :=
        { contMDiff := WithMetric.contMDiff_ofWithMetric
          isInvertible_mfderiv := fun y ↦ by
            rw [← WithMetric.coe_diffeomorph (g := g) ∞]
            exact (WithMetric.diffeomorph g ∞).isLocalDiffeomorph.isInvertible_mfderiv
              (by simp) y
          inner_mfderiv := fun y a b ↦ by rw [WithMetric.inner_def]; rfl }
      exact (hhisom.ricciTensor_mfderiv x u u).symm
    rw [h1, (PaperLib.Geometry.Complex.isKahlerEinstein_iff_ricciTensor_eq hσ 2).mp hKE,
      ← real_inner_self_eq_norm_sq, WithMetric.inner_def]
  -- Step 2: Construct the round-sphere map `Ψ₀ : WithMetric g₂ → S²` with `g₂ = 2 • g`.
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v₀ : Metric.sphere (0 : E₃) 1 := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by
    rw [mem_sphere_zero_iff_norm]; exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0⟩
  let ι₀ := TauCeti.complexIsometryOrthogonalSpanSingleton (ne_zero_of_mem_unit_sphere v₀)
  let Φ := OnePoint.diffeomorphSphere v₀ ι₀
  let Φ_smooth : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Metric.sphere (0 : E₃) 1 :=
    { toEquiv := Φ.toEquiv
      contMDiff_toFun := Φ.contMDiff.of_le le_top
      contMDiff_invFun := Φ.symm.contMDiff.of_le le_top }
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  let g₂ := g.rescale (fun _ ↦ (2 : ℝ)) contMDiff_const fun _ ↦ htwo_pos
  let dΨ₀ : WithMetric g₂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Metric.sphere (0 : E₃) 1 :=
    (WithMetric.diffeomorph g₂ ∞).trans Φ_smooth
  let Ψ₀ : WithMetric g₂ → Metric.sphere (0 : E₃) 1 := Φ ∘ WithMetric.ofWithMetric
  have hΨ₀_eq : ⇑dΨ₀ = Ψ₀ := by
    funext y
    change ((WithMetric.diffeomorph g₂ ∞).trans Φ_smooth) y = Φ y.ofWithMetric
    rw [Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph]
    rfl
  have hΨ₀_isom : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) (𝓡 2) Ψ₀ :=
    { contMDiff := hΨ₀_eq ▸ dΨ₀.contMDiff
      isInvertible_mfderiv := fun x ↦ by
        rw [← hΨ₀_eq]
        exact dΨ₀.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x
      inner_mfderiv := fun x a b ↦ by
        have hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) Φ x.ofWithMetric :=
          ((Φ.contMDiff.of_le le_top : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ Φ).mdifferentiable
            (by simp) x.ofWithMetric)
        have hWd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x :=
          ((WithMetric.contMDiff_ofWithMetric : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
            (WithMetric.ofWithMetric : WithMetric g₂ → OnePoint ℂ)).mdifferentiable (by simp) x)
        have hcomp : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Ψ₀ x =
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ x.ofWithMetric).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x) :=
          mfderiv_comp x hΦd hWd
        let a₀ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x a
        let b₀ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x b
        let a' : ℂ := a₀
        let b' : ℂ := b₀
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x a = a₀ from rfl,
          show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x b = b₀ from rfl]
        change ⟪mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ x.ofWithMetric a',
            mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ x.ofWithMetric b'⟫ = _
        rw [OnePoint.inner_mfderiv_diffeomorphSphere v₀ ι₀ x.ofWithMetric a' b',
          WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner,
          show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x a = a₀ from rfl,
          show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x b = b₀ from rfl,
          SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothForm.eval₂_smul, smul_eq_mul,
          show SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x.ofWithMetric b₀ =
            (Complex.I * b' : TangentSpace 𝓘(ℝ, ℂ) x.ofWithMetric) from
              SmoothAlmostComplexStructure.ofComplexManifold_apply x.ofWithMetric b']
        change 4 * Real.pi *
            SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm x.ofWithMetric a' (Complex.I * b') =
          2 * (2 * Real.pi *
            SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm x.ofWithMetric a' (Complex.I * b'))
        ring }
  -- Step 3: Pull `h(p) = ⟪v₀, p⟫` on `S²` back to `WithMetric g`.
  let h : Metric.sphere (0 : E₃) 1 → ℝ := fun p ↦ ⟪(v₀ : E₃), (p : E₃)⟫
  have hh_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h :=
    ((innerSL ℝ (v₀ : E₃)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  let f₀_op : OnePoint ℂ → ℝ := h ∘ Φ
  have hf₀_op : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f₀_op := hh_smooth.comp Φ_smooth.contMDiff
  let f : WithMetric g → ℝ := f₀_op ∘ WithMetric.ofWithMetric
  have hf_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f := hf₀_op.comp WithMetric.contMDiff_ofWithMetric
  have hf_eig (x : WithMetric g) : laplaceBeltrami 𝓘(ℝ, ℂ) f x = -(2 * (2 : ℝ)) * f x := by
    rw [show f = f₀_op ∘ WithMetric.ofWithMetric from rfl,
      laplaceBeltrami_withMetric_eq_two_mul_rescale g hf₀_op x]
    have heq : (f₀_op ∘ WithMetric.ofWithMetric : WithMetric g₂ → ℝ) = h ∘ Ψ₀ := rfl
    rw [show WithMetric.toWithMetric
          (g.rescale (fun _ ↦ (2 : ℝ)) contMDiff_const fun _ ↦ (by norm_num : (0 : ℝ) < 2))
          x.ofWithMetric = WithMetric.toWithMetric g₂ x.ofWithMetric from rfl,
      heq, laplaceBeltrami_comp_of_isLocalRiemannianIsometry hΨ₀_isom hh_smooth,
      show Ψ₀ (WithMetric.toWithMetric g₂ x.ofWithMetric) = Φ x.ofWithMetric from rfl,
      height_sphere_laplaceBeltrami v₀ (Φ x.ofWithMetric)]
    change 2 * (-2 * f x) = -(2 * (2 : ℝ)) * f x
    ring
  have hf_grad : ∃ x, mgradient 𝓘(ℝ, ℂ) f x ≠ 0 := by
    let z₁ : OnePoint ℂ := (1 : ℂ)
    let x₁ := WithMetric.toWithMetric g z₁
    refine ⟨x₁, fun h0 ↦ ?_⟩
    have hmvf : mvfderiv 𝓘(ℝ, ℂ) f x₁ = 0 := mvfderiv_eq_zero_iff.mpr (mgradient_eq_zero_iff.mp h0)
    let y₁ := WithMetric.toWithMetric g₂ z₁
    have hmvf₂ : mvfderiv 𝓘(ℝ, ℂ) (h ∘ Ψ₀) y₁ = 0 := by
      ext v
      have h1 := WithMetric.mvfderiv_comp_ofWithMetric_apply f₀_op x₁
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric.toWithMetric g) z₁
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric y₁ v))
      rw [show f₀_op ∘ WithMetric.ofWithMetric = f from rfl, hmvf, zero_apply,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h1
      have h2 := WithMetric.mvfderiv_comp_ofWithMetric_apply f₀_op y₁ v
      exact h2.trans h1.symm
    have hg₂_zero : mgradient 𝓘(ℝ, ℂ) (h ∘ Ψ₀) y₁ = 0 :=
      mgradient_eq_zero_iff.mpr (mvfderiv_eq_zero_iff.mp hmvf₂)
    have hm_round := hΨ₀_isom.mfderiv_mgradient_comp (hh_smooth.mdifferentiable (by simp) (Ψ₀ y₁))
    rw [hg₂_zero, map_zero] at hm_round
    have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) (v₀ : E₃) (Φ z₁)
    change ‖mgradient (𝓡 2) h (Ψ₀ y₁)‖ ^ 2 = ‖(v₀ : E₃)‖ ^ 2 - ⟪(v₀ : E₃), (Φ z₁ : E₃)⟫ ^ 2 at hsq
    have hv₀_norm : ‖(v₀ : E₃)‖ = 1 := norm_eq_of_mem_sphere v₀
    have heq_zero : ⟪(v₀ : E₃), (Φ z₁ : E₃)⟫ = 0 := by
      rw [OnePoint.coe_diffeomorphSphere_coe]
      have horth : ⟪(v₀ : E₃), (ι₀ 1 : E₃)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ι₀ 1).2
      simp only [norm_one, one_pow, sub_self, zero_smul, add_zero, real_inner_smul_right, horth,
        mul_zero]
    rw [← hm_round, norm_zero, hv₀_norm, heq_zero] at hsq
    norm_num at hsq
  exact ⟨hnt, inferInstance, hσ.isKahlerStructure_withMetricComplexStructure, hRic,
    ⟨f, hf_smooth, hf_grad, hf_eig⟩,
    ⟨0, contMDiff_const, fun x ↦ by simp, by norm_num⟩⟩

end Witnesses

end TauCeti.Manifold
end
