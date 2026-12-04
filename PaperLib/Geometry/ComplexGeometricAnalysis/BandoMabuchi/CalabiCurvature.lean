/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ChernLuTrace
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Kähler Curvature Symmetries and Connection-Difference Calculus for the Calabi `C³` Estimate

Under standard Lean axioms, coordinate-free curvature and connection-difference identities used in
`CalabiBochner`:

1. **Kähler curvature `J`-symmetries and contractions**:
   - `curvatureTensor_apply_J_right`, `curvatureTensor_apply_J_J`, `curvatureTensor_apply_J_left`
   - `sum_inner_J_curvatureTensor_self_J`: `∑ k, g_τ(J (R^τ(e_k, J e_k) u), z) = 2 Ric^τ(u, z)`
   - `ricciTensor_eq_of_continuity_ricciForm`
2. **`(1,0)/(0,1)` decomposition of `∇^τ T`**:
   - `derivConnDiffPartOne` (`D₁`), `derivConnDiffPartTwo` (`D₂`)
   - `derivConnDiffPartTwo_eq_curvatureTensor_sub`:
     `D₂(w, u, v) = (1/2) (δR(w, u) v - J (δR(w, J u) v))` (ZERO `T * T` terms)
3. **Smoothness, first derivative, Ricci commutator, and contracted Bianchi cancellation**:
   - `contMDiff_connDiffTauNormSq`, `mvfderiv_connDiffTauNormSq_eq`
   - `deriv_derivConnDiff_comm_eq`
   - `derivRicciTensor_continuity_eq`, `sum_inner_derivCurvatureTensor_continuity_eq`
   - `exists_background_curvature_bounds`
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Set ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold BigOperators

namespace TauCeti
namespace BandoMabuchi

section CalabiCurvature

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

private theorem leviCivitaOfKahler_eq_lc {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := bochRB hσ; let _ := bochCMDRB hσ
    leviCivitaOfKahler hσ = leviCivitaConnection 𝓘(ℝ, E) M := rfl

/-- Smoothness of the `g_σ`-inner product of two smooth tangent vector fields. -/
theorem contMDiff_kahlerInner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have heq : (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) =
      fun y ↦ σ.eval₂ y (U y) (J y (V y)) :=
    funext fun y ↦ hσ.toContMDiffRiemannianMetric_inner y _ _
  rw [heq]; exact σ.contMDiff_apply hU (J.toEndomorphism.contMDiff.clm_bundle_apply hV)

/-- Basis-independence of the trace of a bilinear map over orthonormal bases. -/
theorem sum_bilin_orthonormalBasis_eq {W U ι₁ ι₂ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U] [Fintype ι₁] [Fintype ι₂]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] U) (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  have h1 : ∑ i, B (b₁ i) (b₁ i) =
      TensorProduct.lift B (InnerProductSpace.canonicalCovariantTensor W) := by
    rw [InnerProductSpace.canonicalCovariantTensor_eq_sum W b₁, map_sum]
    simp only [TensorProduct.lift.tmul]
  have h2 : ∑ j, B (b₂ j) (b₂ j) =
      TensorProduct.lift B (InnerProductSpace.canonicalCovariantTensor W) := by
    rw [InnerProductSpace.canonicalCovariantTensor_eq_sum W b₂, map_sum]
    simp only [TensorProduct.lift.tmul]
  exact h1.trans h2.symm

/-- Build an `OrthonormalBasis` from an orthonormal family whose cardinality equals `finrank`. -/
def orthonormalBasisOfFrame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} {v : Fin d → W} (hv : Orthonormal ℝ v)
    (hcard : Fintype.card (Fin d) = Module.finrank ℝ W) : OrthonormalBasis (Fin d) ℝ W :=
  (Module.Basis.mk hv.linearIndependent (by
    exact (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv.linearIndependent, hcard])).ge)).toOrthonormalBasis
    (by simpa only [Module.Basis.coe_mk] using hv)

@[simp]
theorem orthonormalBasisOfFrame_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} {v : Fin d → W} (hv : Orthonormal ℝ v)
    (hcard : Fintype.card (Fin d) = Module.finrank ℝ W) (i : Fin d) :
    orthonormalBasisOfFrame hv hcard i = v i := by
  simp [orthonormalBasisOfFrame]

private theorem kahlerInner_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := bochRB hσ; exact real_inner_self_nonneg (x := v)

private theorem kahlerInner_sub_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u₁ u₂ v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x (u₁ - u₂) v =
      hσ.toContMDiffRiemannianMetric.inner x u₁ v -
        hσ.toContMDiffRiemannianMetric.inner x u₂ v := by
  let _ := bochRB hσ; exact inner_sub_left u₁ u₂ v

private theorem kahlerInner_sub_right {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v₁ v₂ : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u (v₁ - v₂) =
      hσ.toContMDiffRiemannianMetric.inner x u v₁ -
        hσ.toContMDiffRiemannianMetric.inner x u v₂ := by
  let _ := bochRB hσ; exact inner_sub_right u v₁ v₂

private theorem kahlerInner_neg_right {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u (-v) =
      -hσ.toContMDiffRiemannianMetric.inner x u v := by
  let _ := bochRB hσ; exact inner_neg_right u v

private theorem mvfderiv_kahlerInner_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% V) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x w =
      hσ.toContMDiffRiemannianMetric.inner x (leviCivitaOfKahler hσ U x w) (V x) +
        hσ.toContMDiffRiemannianMetric.inner x (U x) (leviCivitaOfKahler hσ V x w) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hσ; let _ := bochCMDRB hσ
  rw [leviCivitaOfKahler_eq_lc hσ]
  simpa only [FiberBundle.extend_apply_self, bochRB_inner] using
    (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_inner_eq
      (FiberBundle.extend E w) hU hV

/-! ### Kähler Curvature `J`-Symmetries and Contractions -/

/-- The curvature tensor of a Kähler metric commutes with `J` in its third argument:
`R(u, v)(J w) = J(R(u, v) w)`. -/
theorem curvatureTensor_apply_J_right [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    (leviCivitaOfKahler hσ).curvatureTensor x u v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x
        ((leviCivitaOfKahler hσ).curvatureTensor x u v w) := by
  intro _ _; let _ := bochRB hσ; let _ := bochCMDRB hσ
  exact (isKahlerStructure_ofComplexManifold hσ).curvatureTensor_apply_right x u v w

/-- The curvature tensor of a Kähler metric is `J`-invariant in its first two arguments:
`R(J u, J v) w = R(u, v) w`. -/
theorem curvatureTensor_apply_J_J [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    (leviCivitaOfKahler hσ).curvatureTensor x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) w =
      (leviCivitaOfKahler hσ).curvatureTensor x u v w := by
  intro _ _; let _ := bochRB hσ; let _ := bochCMDRB hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hJ := isKahlerStructure_ofComplexManifold hσ
  refine ext_inner_right ℝ fun z ↦ ?_
  change ⟪(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x (J x u) (J x v) w, z⟫ =
    ⟪(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x u v w, z⟫
  rw [hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion,
    hJ.curvatureTensor_apply_right, hJ.isRiemannianHermitian,
    ← hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion]

/-- The curvature tensor of a Kähler metric satisfies `R(J u, v) w = -R(u, J v) w`. -/
theorem curvatureTensor_apply_J_left [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    (leviCivitaOfKahler hσ).curvatureTensor x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v w =
      -(leviCivitaOfKahler hσ).curvatureTensor x u
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) w := by
  intro _ _
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h := curvatureTensor_apply_J_J hσ x u (J x v) w
  dsimp only at h
  have hJJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
      (J.toEndomorphism x v) = -v := J.apply_apply x v
  rw [hJJ, map_neg, LinearMap.neg_apply] at h
  exact eq_neg_of_add_eq_zero_left (by rw [← h, add_neg_cancel])

/-- Contraction of `J ∘ R^τ(e_k, J e_k)` over a `g_τ`-orthonormal basis yields twice the Ricci
tensor: `∑ k, g_τ(J (R^τ(e_k, J e_k) u), z) = 2 * Ric^τ(u, z)`. -/
theorem sum_inner_J_curvatureTensor_self_J [T2Space M] {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahler E) {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (u z : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    ∑ k, hτ.toContMDiffRiemannianMetric.inner x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x
          ((leviCivitaOfKahler hτ).curvatureTensor x (b k)
            (SmoothAlmostComplexStructure.ofComplexManifold E M x (b k)) u)) z =
      2 * hτ.ricciTensor x u z := by
  intro _ _; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hJ := isKahlerStructure_ofComplexManifold hτ
  let bM : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    b.map (bochToKahlerLIE hτ x).symm
  let bJ : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    bM.map (boch_J_isometry hτ x)
  have hterm (k : ι) :
      ⟪J x (cov.curvatureTensor x (bM k) (J x (bM k)) u), z⟫ =
        ⟪bJ k, cov.curvatureTensor x (bJ k) u z⟫ +
          ⟪bM k, cov.curvatureTensor x (bM k) u z⟫ := by
    have hcyc : cov.curvatureTensor x (bM k) (J x (bM k)) u =
        -(cov.curvatureTensor x (J x (bM k)) u (bM k) +
          cov.curvatureTensor x u (bM k) (J x (bM k))) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using
        cov.curvatureTensor_cyclic_eq_zero hLC.torsion x (bM k) (J x (bM k)) u)
    have hJneg (a : TangentSpace 𝓘(ℝ, E) x) : J x (-a) = -(J x a) :=
      (J.toEndomorphism x).map_neg a
    have hJadd (a c : TangentSpace 𝓘(ℝ, E) x) : J x (a + c) = J x a + J x c :=
      (J.toEndomorphism x).map_add a c
    rw [hcyc, hJneg, hJadd, inner_neg_left, inner_add_left]
    have ht1 : -⟪J x (cov.curvatureTensor x (J x (bM k)) u (bM k)), z⟫ =
        ⟪bJ k, cov.curvatureTensor x (bJ k) u z⟫ := by
      rw [← hJ.curvatureTensor_apply_right, show J x (bM k) = bJ k from rfl,
        hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, _root_.neg_neg]
    have ht2 : -⟪J x (cov.curvatureTensor x u (bM k) (J x (bM k))), z⟫ =
        ⟪bM k, cov.curvatureTensor x (bM k) u z⟫ := by
      rw [hJ.curvatureTensor_apply_right, J.apply_apply, inner_neg_left, _root_.neg_neg,
        cov.curvatureTensor_antisymm x u (bM k), LinearMap.neg_apply, inner_neg_left,
        hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, _root_.neg_neg]
    linarith
  change ∑ k, ⟪J x (cov.curvatureTensor x (bM k) (J x (bM k)) u), z⟫ = 2 * hτ.ricciTensor x u z
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← cov.ricciTensor_eq_sum_inner x bJ u z, ← cov.ricciTensor_eq_sum_inner x bM u z,
    hτ.ricciTensor_eq_leviCivitaConnection x u z]
  ring

/-- Equivalence between `hτ.ricciForm = t • τ + (1 - t) • σ` and the pointwise Ricci tensor
identity `hτ.ricciTensor x u v = t * g_τ(u, v) + (1 - t) * g_σ(u, v)`. -/
theorem ricciTensor_eq_of_continuity_ricciForm [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {t : ℝ}
    (hRic : hτ.ricciForm = t • τ + (1 - t) • σ) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hτ.ricciTensor x u v =
      t * hτ.toContMDiffRiemannianMetric.inner x u v +
        (1 - t) * hσ.toContMDiffRiemannianMetric.inner x u v := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hev := congrArg (fun η : SmoothTwoForm 𝓘(ℝ, E) M ↦ η.eval₂ x (-(J x u)) v) hRic
  have hlhs : hτ.ricciForm.eval₂ x (-(J x u)) v = hτ.ricciTensor x u v := by
    rw [hτ.ricciForm_eval₂]
    have hJJ : J x (-(J x u)) = u := by
      change J.toEndomorphism x (-(J.toEndomorphism x u)) = u
      rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg]
    rw [hJJ]
  have hform {η : SmoothTwoForm 𝓘(ℝ, E) M} (hη : η.IsKahler E) :
      η.eval₂ x (-(J x u)) v = hη.toContMDiffRiemannianMetric.inner x u v := by
    have h1 := SmoothTwoForm.invariant_iff.mp hη.invariant x u (J x v)
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
    rw [SmoothBundleForm.eval₂_neg_left, h1, hη.toContMDiffRiemannianMetric_inner]
  have hrhs : (t • τ + (1 - t) • σ).eval₂ x (-(J x u)) v =
      t * hτ.toContMDiffRiemannianMetric.inner x u v +
        (1 - t) * hσ.toContMDiffRiemannianMetric.inner x u v := by
    rw [SmoothBundleForm.eval₂_apply]
    change ((t • τ.1 x + (1 - t) • σ.1 x) ![-(J x u), v]) = _
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ← SmoothBundleForm.eval₂_apply, hform hτ, hform hσ]
  rw [hlhs, hrhs] at hev
  exact hev

/-! ### Part 1: Symmetries and `(1,0)/(0,1)` Decomposition of `∇^τ T` -/

/-- `derivConnDiff hσ hτ` is symmetric in its last two arguments:
`(∇^τ_w T)(u, v) = (∇^τ_w T)(v, u)`. -/
theorem derivConnDiff_comm [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w u v = derivConnDiff hσ hτ x w v u := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  rw [derivConnDiff_apply hσ hτ hU hV, derivConnDiff_apply hσ hτ hV hU]
  have hfun : (fun y ↦ connDiff hσ hτ y (U y) (V y)) =
      fun y ↦ connDiff hσ hτ y (V y) (U y) := funext fun y ↦ connDiff_comm hσ hτ y _ _
  rw [hfun, connDiff_comm hσ hτ x _ (V x), connDiff_comm hσ hτ x (U x) _]
  abel

/-- `derivConnDiff hσ hτ` is `J`-linear in its second argument (`u`). -/
theorem derivConnDiff_apply_J_left [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (derivConnDiff hσ hτ x w u v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  have hJU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ J y (U y))) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply hU
  rw [derivConnDiff_apply hσ hτ hJU hV, derivConnDiff_apply hσ hτ hU hV]
  have hfun : (fun y ↦ connDiff hσ hτ y (J y (U y)) (V y)) =
      fun y ↦ J y (connDiff hσ hτ y (U y) (V y)) :=
    funext fun y ↦ connDiff_apply_J_left hσ hτ y (U y) (V y)
  have hT_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (T% (fun y ↦ connDiff hσ hτ y (U y) (V y))) x :=
    (contMDiff_connDiff_apply hσ hτ hU hV).mdifferentiableAt (by simp)
  have hU_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) x :=
    hU.mdifferentiableAt (by simp)
  rw [hfun, leviCivitaOfKahler_apply_J hτ hT_md w, leviCivitaOfKahler_apply_J hτ hU_md w,
    connDiff_apply_J_left hσ hτ x, connDiff_apply_J_left hσ hτ x]
  change J.toEndomorphism x _ - J.toEndomorphism x _ - J.toEndomorphism x _ =
    J.toEndomorphism x _
  rw [map_sub, map_sub]

/-- `derivConnDiff hσ hτ` is `J`-linear in its third argument (`v`). -/
theorem derivConnDiff_apply_J_right [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (derivConnDiff hσ hτ x w u v) := by
  rw [derivConnDiff_comm hσ hτ, derivConnDiff_apply_J_left hσ hτ, derivConnDiff_comm hσ hτ]

/-- Smoothness of `y ↦ derivConnDiff hσ hτ y (W y) (U y) (V y)` for smooth vector fields
`W, U, V`. -/
theorem contMDiff_derivConnDiff_apply [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {W U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W))
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (T% (fun y ↦ derivConnDiff hσ hτ y (W y) (U y) (V y))) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have _ : (leviCivitaOfKahler hτ).ContMDiffCovariantDerivative ∞ := by
    let _ := bochRB hτ; let _ := bochCMDRB hτ
    exact inferInstanceAs ((leviCivitaConnection 𝓘(ℝ, E) M).ContMDiffCovariantDerivative ∞)
  have heq : (T% (fun y ↦ derivConnDiff hσ hτ y (W y) (U y) (V y))) =
      T% (fun y ↦ (leviCivitaOfKahler hτ) (fun z ↦ connDiff hσ hτ z (U z) (V z)) y (W y) -
        connDiff hσ hτ y ((leviCivitaOfKahler hτ) U y (W y)) (V y) -
        connDiff hσ hτ y (U y) ((leviCivitaOfKahler hτ) V y (W y))) := by
    funext y; congr 1; exact derivConnDiff_apply hσ hτ hU hV y (W y)
  rw [heq]
  have hT := contMDiff_connDiff_apply hσ hτ hU hV
  have h1 := (leviCivitaOfKahler hτ).contMDiff_apply hW (hT.of_le (by simp))
  have h2 := contMDiff_connDiff_apply hσ hτ
    ((leviCivitaOfKahler hτ).contMDiff_apply hW (hU.of_le (by simp))) hV
  have h3 := contMDiff_connDiff_apply hσ hτ hU
    ((leviCivitaOfKahler hτ).contMDiff_apply hW (hV.of_le (by simp)))
  exact (h1.sub_section h2).sub_section h3

/-- The `(1,0)` part of `∇^τ T`, defined by
`D₁(w, u, v) = (1/2) ((∇^τ_w T)(u, v) - J ((∇^τ_{J w} T)(u, v)))`. -/
def derivConnDiffPartOne [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x :=
  (1 / 2 : ℝ) • (derivConnDiff hσ hτ x w u v -
    SmoothAlmostComplexStructure.ofComplexManifold E M x
      (derivConnDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x w) u v))

/-- The `(0,1)` part of `∇^τ T`, defined by
`D₂(w, u, v) = (1/2) ((∇^τ_w T)(u, v) + J ((∇^τ_{J w} T)(u, v)))`. -/
def derivConnDiffPartTwo [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x :=
  (1 / 2 : ℝ) • (derivConnDiff hσ hτ x w u v +
    SmoothAlmostComplexStructure.ofComplexManifold E M x
      (derivConnDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x w) u v))

@[simp]
theorem derivConnDiffPartOne_add_partTwo [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffPartOne hσ hτ x w u v + derivConnDiffPartTwo hσ hτ x w u v =
      derivConnDiff hσ hτ x w u v := by
  unfold derivConnDiffPartOne derivConnDiffPartTwo; module

theorem derivConnDiff_add_dir [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w₁ w₂ u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x (w₁ + w₂) u v =
      derivConnDiff hσ hτ x w₁ u v + derivConnDiff hσ hτ x w₂ u v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  rw [derivConnDiff_apply hσ hτ hU hV, derivConnDiff_apply hσ hτ hU hV,
    derivConnDiff_apply hσ hτ hU hV]
  simp only [map_add, add_apply]; abel

theorem derivConnDiff_smul_dir [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (r : ℝ) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x (r • w) u v = r • derivConnDiff hσ hτ x w u v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  rw [derivConnDiff_apply hσ hτ hU hV, derivConnDiff_apply hσ hτ hU hV]
  simp only [map_smul, smul_apply, smul_sub]

theorem derivConnDiff_neg_dir [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x (-w) u v = -derivConnDiff hσ hτ x w u v := by
  simpa only [neg_one_smul] using derivConnDiff_smul_dir hσ hτ x (-1 : ℝ) w u v

theorem derivConnDiff_add_left [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u₁ u₂ v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w (u₁ + u₂) v =
      derivConnDiff hσ hτ x w u₁ v + derivConnDiff hσ hτ x w u₂ v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨U₁, hU₁, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u₁
  obtain ⟨U₂, hU₂, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u₂
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  have hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (U₁ + U₂)) := hU₁.add_section hU₂
  rw [show U₁ x + U₂ x = (U₁ + U₂) x from rfl, derivConnDiff_apply hσ hτ hU hV,
    derivConnDiff_apply hσ hτ hU₁ hV, derivConnDiff_apply hσ hτ hU₂ hV]
  have hfun : (fun y ↦ connDiff hσ hτ y ((U₁ + U₂) y) (V y)) =
      (fun y ↦ connDiff hσ hτ y (U₁ y) (V y)) + fun y ↦ connDiff hσ hτ y (U₂ y) (V y) := by
    funext y; simp only [Pi.add_apply, map_add, add_apply]
  have h1 := contMDiff_connDiff_apply hσ hτ hU₁ hV
  have h2 := contMDiff_connDiff_apply hσ hτ hU₂ hV
  rw [hfun, (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.add
      (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
    (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.add
      (hU₁.mdifferentiableAt (by simp)) (hU₂.mdifferentiableAt (by simp))]
  simp only [Pi.add_apply, add_apply, map_add]; abel

theorem derivConnDiff_smul_left [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (r : ℝ) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w (r • u) v = r • derivConnDiff hσ hτ x w u v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  have hrU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% ((fun _ : M ↦ r) • U)) :=
    contMDiff_const.smul_section hU
  rw [show r • U x = ((fun _ : M ↦ r) • U) x from rfl, derivConnDiff_apply hσ hτ hrU hV,
    derivConnDiff_apply hσ hτ hU hV]
  have hfun : (fun y ↦ connDiff hσ hτ y (((fun _ : M ↦ r) • U) y) (V y)) =
      (fun _ : M ↦ r) • fun y ↦ connDiff hσ hτ y (U y) (V y) := by
    funext y; simp only [Pi.smul_apply', map_smul, smul_apply]
  have hrc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ r) x :=
    (contMDiff_const (n := ∞) (c := r)).mdifferentiableAt (by simp)
  have hT := contMDiff_connDiff_apply hσ hτ hU hV
  rw [hfun, (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.leibniz
      (hT.mdifferentiableAt (by simp)) hrc,
    (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.leibniz
      (hU.mdifferentiableAt (by simp)) hrc]
  simp only [mvfderiv_const, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    zero_apply, zero_smul, add_zero, Pi.smul_apply', map_smul, smul_sub]

theorem derivConnDiff_add_right [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v₁ v₂ : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w u (v₁ + v₂) =
      derivConnDiff hσ hτ x w u v₁ + derivConnDiff hσ hτ x w u v₂ := by
  rw [derivConnDiff_comm hσ hτ, derivConnDiff_add_left hσ hτ, derivConnDiff_comm hσ hτ,
    derivConnDiff_comm hσ hτ x w v₂ u]

theorem derivConnDiff_smul_right [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (r : ℝ) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w u (r • v) = r • derivConnDiff hσ hτ x w u v := by
  rw [derivConnDiff_comm hσ hτ, derivConnDiff_smul_left hσ hτ, derivConnDiff_comm hσ hτ]

theorem derivConnDiffPartOne_apply_J [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffPartOne hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x w) u v =
      SmoothAlmostComplexStructure.ofComplexManifold E M x
        (derivConnDiffPartOne hσ hτ x w u v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  unfold derivConnDiffPartOne
  have h1 : derivConnDiff hσ hτ x (J x (J x w)) u v = -derivConnDiff hσ hτ x w u v := by
    have hJJ : J x (J x w) = -w := J.apply_apply x w
    rw [hJJ, derivConnDiff_neg_dir]
  rw [h1]
  change (1 / 2 : ℝ) • (derivConnDiff hσ hτ x (J x w) u v -
      J.toEndomorphism x (-derivConnDiff hσ hτ x w u v)) =
    J.toEndomorphism x ((1 / 2 : ℝ) • (derivConnDiff hσ hτ x w u v -
      J.toEndomorphism x (derivConnDiff hσ hτ x (J x w) u v)))
  rw [map_neg, sub_neg_eq_add, map_smul, map_sub]; simp only [J.apply_apply]; module

theorem derivConnDiffPartTwo_apply_J [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffPartTwo hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x w) u v =
      -(SmoothAlmostComplexStructure.ofComplexManifold E M x
        (derivConnDiffPartTwo hσ hτ x w u v)) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  unfold derivConnDiffPartTwo
  have h1 : derivConnDiff hσ hτ x (J x (J x w)) u v = -derivConnDiff hσ hτ x w u v := by
    have hJJ : J x (J x w) = -w := J.apply_apply x w
    rw [hJJ, derivConnDiff_neg_dir]
  rw [h1]
  change (1 / 2 : ℝ) • (derivConnDiff hσ hτ x (J x w) u v +
      J.toEndomorphism x (-derivConnDiff hσ hτ x w u v)) =
    -(J.toEndomorphism x ((1 / 2 : ℝ) • (derivConnDiff hσ hτ x w u v +
      J.toEndomorphism x (derivConnDiff hσ hτ x (J x w) u v))))
  rw [map_neg, map_smul, map_add]; simp only [J.apply_apply]; module

theorem derivConnDiffPartTwo_comm [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffPartTwo hσ hτ x w u v = derivConnDiffPartTwo hσ hτ x w v u := by
  unfold derivConnDiffPartTwo
  rw [derivConnDiff_comm hσ hτ x w u v, derivConnDiff_comm hσ hτ x _ u v]

theorem derivConnDiffPartTwo_apply_J_left [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffPartTwo hσ hτ x w (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v =
      SmoothAlmostComplexStructure.ofComplexManifold E M x
        (derivConnDiffPartTwo hσ hτ x w u v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  unfold derivConnDiffPartTwo
  rw [derivConnDiff_apply_J_left hσ hτ, derivConnDiff_apply_J_left hσ hτ]
  change (1 / 2 : ℝ) • (J.toEndomorphism x _ + J.toEndomorphism x (J.toEndomorphism x _)) =
    J.toEndomorphism x ((1 / 2 : ℝ) • (_ + J.toEndomorphism x _))
  rw [map_smul, map_add]

/-- **Exact curvature-difference cancellation identity** (ZERO `T * T` terms):
`R^τ(w, u) v - R^σ(w, u) v = D₂(w, u, v) - D₂(u, w, v)`. -/
theorem curvatureTensor_sub_eq_derivConnDiffPartTwo_sub [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    (w u v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    (leviCivitaOfKahler hτ).curvatureTensor x w u v -
        (leviCivitaOfKahler hσ).curvatureTensor x w u v =
      derivConnDiffPartTwo hσ hτ x w u v - derivConnDiffPartTwo hσ hτ x u w v := by
  intro _ _ _
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := curvatureTensor_sub_eq_derivConnDiff hσ hτ x w u v
  have h2 := curvatureTensor_sub_eq_derivConnDiff hσ hτ x (J x w) (J x u) v
  have hJJτ := curvatureTensor_apply_J_J hτ x w u v
  have hJJσ := curvatureTensor_apply_J_J hσ x w u v
  dsimp only at h1 h2 hJJτ hJJσ
  rw [hJJτ, hJJσ] at h2
  have hD1 := derivConnDiff_apply_J_right hσ hτ x (J x w) v u
  have hD2 := derivConnDiff_apply_J_right hσ hτ x (J x u) v w
  have hT1 : connDiff hσ hτ x (connDiff hσ hτ x v (J x u)) (J x w) =
      -connDiff hσ hτ x (connDiff hσ hτ x v u) w := by
    rw [connDiff_apply_J_right hσ hτ x v u, connDiff_apply_J_J hσ hτ]
  have hT2 : connDiff hσ hτ x (connDiff hσ hτ x v (J x w)) (J x u) =
      -connDiff hσ hτ x (connDiff hσ hτ x v w) u := by
    rw [connDiff_apply_J_right hσ hτ x v w, connDiff_apply_J_J hσ hτ]
  rw [hD1, hD2, hT1, hT2] at h2
  unfold derivConnDiffPartTwo
  rw [derivConnDiff_comm hσ hτ x w u v, derivConnDiff_comm hσ hτ x (J x w) u v,
    derivConnDiff_comm hσ hτ x u w v, derivConnDiff_comm hσ hτ x (J x u) w v]
  have hsum : (2 : ℝ) • ((leviCivitaOfKahler hτ).curvatureTensor x w u v -
      (leviCivitaOfKahler hσ).curvatureTensor x w u v) =
      (derivConnDiff hσ hτ x w v u + J x (derivConnDiff hσ hτ x (J x w) v u)) -
      (derivConnDiff hσ hτ x u v w + J x (derivConnDiff hσ hτ x (J x u) v w)) := by
    calc (2 : ℝ) • ((leviCivitaOfKahler hτ).curvatureTensor x w u v -
            (leviCivitaOfKahler hσ).curvatureTensor x w u v)
        = ((leviCivitaOfKahler hτ).curvatureTensor x w u v -
            (leviCivitaOfKahler hσ).curvatureTensor x w u v) +
          ((leviCivitaOfKahler hτ).curvatureTensor x w u v -
            (leviCivitaOfKahler hσ).curvatureTensor x w u v) := by module
      _ = _ := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
          module
  have hhalf := congrArg ((1 / 2 : ℝ) • ·) hsum
  rw [smul_smul] at hhalf; norm_num at hhalf; rw [hhalf]; module

/-- **Exact formula for the `(0,1)` covariant derivative `D₂` of `T`** (ZERO `T * T` terms):
`D₂(w, u, v) = (1/2) (δR(w, u) v - J (δR(w, J u) v))` where `δR = R^τ - R^σ`. -/
theorem derivConnDiffPartTwo_eq_curvatureTensor_sub [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    (w u v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    derivConnDiffPartTwo hσ hτ x w u v =
      (1 / 2 : ℝ) •
        (((leviCivitaOfKahler hτ).curvatureTensor x w u v -
          (leviCivitaOfKahler hσ).curvatureTensor x w u v) -
        SmoothAlmostComplexStructure.ofComplexManifold E M x
          ((leviCivitaOfKahler hτ).curvatureTensor x w
            (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v -
          (leviCivitaOfKahler hσ).curvatureTensor x w
            (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v)) := by
  intro _ _ _
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := curvatureTensor_sub_eq_derivConnDiffPartTwo_sub hσ hτ x w u v
  have h2 := curvatureTensor_sub_eq_derivConnDiffPartTwo_sub hσ hτ x w (J x u) v
  rw [derivConnDiffPartTwo_apply_J_left hσ hτ, derivConnDiffPartTwo_apply_J hσ hτ,
    sub_neg_eq_add] at h2
  have h2J : J x ((leviCivitaOfKahler hτ).curvatureTensor x w (J x u) v -
      (leviCivitaOfKahler hσ).curvatureTensor x w (J x u) v) =
      -(derivConnDiffPartTwo hσ hτ x w u v + derivConnDiffPartTwo hσ hτ x u w v) := by
    rw [h2]
    change J.toEndomorphism x (J.toEndomorphism x _ + J.toEndomorphism x _) = _
    rw [map_add]; simp only [J.apply_apply]; module
  rw [h1, h2J]
  module

/-! ### Part 2: Smoothness, First Derivative, and Bochner Formula for `S = ‖T‖²_{g_τ}` -/

theorem exists_kahler_parallel_orthonormalFrame [T2Space M]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) (x : M) {d : ℕ}
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    ∃ (F : Fin d → Π y : M, TangentSpace 𝓘(ℝ, E) y) (U : Set M), U ∈ 𝓝 x ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i))) ∧
      (have : FiniteDimensional ℝ E := .trans ℝ ℂ E
       let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
         ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
       (∀ y ∈ U, Orthonormal ℝ (fun i ↦ F i y)) ∧ (∀ i, F i x = b i) ∧
       (∀ i, leviCivitaConnection 𝓘(ℝ, E) M (F i) x = 0)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ; let _ := bochCMDRB hτ
  obtain ⟨r, -, hnorm⟩ := Manifold.exists_isNormalDomain_ball (I := 𝓘(ℝ, E)) (M := M) x
  set W := Manifold.riemannianExp 𝓘(ℝ, E) M x '' Metric.ball 0 r
  have hW_nhds : W ∈ 𝓝 x := hnorm.isOpen_image.mem_nhds hnorm.self_mem_image
  obtain ⟨ρ, hρ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) hW_nhds).mem_iff.mp hW_nhds
  let Eframe (i : Fin d) := Manifold.normalOrthonormalFrame 𝓘(ℝ, E) M x (Metric.ball 0 r) b i
  let F (i : Fin d) : Π y : M, TangentSpace 𝓘(ℝ, E) y := (ρ : M → ℝ) • Eframe i
  have hF_sm (i : Fin d) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (F i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hnorm.isOpen_image hρ_supp
      (hnorm.contMDiffOn_normalOrthonormalFrame b i)
  refine ⟨F, {y | ρ y = 1} ∩ W, Filter.inter_mem ρ.eventuallyEq_one hW_nhds, hF_sm,
    fun y hy ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hEq : (fun i ↦ F i y) = fun i ↦ Eframe i y :=
      funext fun i ↦ by have hρy : ρ y = 1 := hy.1; simp only [F, Pi.smul_apply', hρy, one_smul]
    rw [hEq]; exact hnorm.orthonormal_normalOrthonormalFrame b hy.2
  · have hρx : ρ x = 1 := ρ.eventuallyEq_one.self_of_nhds
    simp only [F, Pi.smul_apply', hρx, one_smul, Eframe]
    exact hnorm.normalOrthonormalFrame_self b i
  · have hEq : F i =ᶠ[𝓝 x] Eframe i := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      simp only [F, Pi.smul_apply', hy, Pi.one_apply, one_smul]; rfl
    rw [(leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hF_sm i).mdifferentiableAt (by simp))
      (((hnorm.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt hW_nhds).mdifferentiableAt
        (by simp)) Filter.univ_mem hEq]
    exact hnorm.leviCivitaConnection_normalOrthonormalFrame_self b i

theorem kahlerLaplacian_eq_laplaceBeltrami_withMetric {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahler E) {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      let _ := Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    kahlerLaplacian hτ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hτ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  change Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x) =
    Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map (bochToKahlerLIE hτ x)),
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := WithMetric.hessian_comp_ofWithMetric (g := hτ.toContMDiffRiemannianMetric)
    (by simp : (1 : ℕ∞ω) ≤ ∞) hu (b i) (b i)
  rw [WithMetric.mfderiv_toWithMetric_apply] at h; exact h

/-- Smoothness (`C^∞`) of the squared `g_τ`-norm `S = connDiffTauNormSq hσ hτ`. -/
theorem contMDiff_connDiffTauNormSq [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (connDiffTauNormSq hσ hτ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ; let _ := bochCMDRB hτ
  intro x₀
  let d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x₀)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x₀)
  obtain ⟨F, U, hU, hF_sm, hF_ortho, -, -⟩ := exists_kahler_parallel_orthonormalFrame hτ x₀ b
  let gfun (y : M) : ℝ := ∑ a : Fin d, ∑ c : Fin d,
    hτ.toContMDiffRiemannianMetric.inner y (connDiff hσ hτ y (F a y) (F c y))
      (connDiff hσ hτ y (F a y) (F c y))
  have hg_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ gfun :=
    ContMDiff.sum fun a _ ↦ ContMDiff.sum fun c _ ↦
      contMDiff_kahlerInner hτ (contMDiff_connDiff_apply hσ hτ (hF_sm a) (hF_sm c))
        (contMDiff_connDiff_apply hσ hτ (hF_sm a) (hF_sm c))
  refine (hg_sm x₀).congr_of_eventuallyEq (Filter.mem_of_superset hU fun y hy ↦ ?_)
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
    rw [Fintype.card_fin]
    exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x₀).trans
      (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
  let byM := orthonormalBasisOfFrame (hF_ortho y hy) hcard
  let by' := byM.map (bochToKahlerLIE hτ y)
  have hby' (a) : (by' a : TangentSpace 𝓘(ℝ, E) y) = F a y := by
    change byM a = F a y; exact orthonormalBasisOfFrame_apply _ _ a
  change connDiffTauNormSq hσ hτ y = gfun y
  rw [connDiffTauNormSq_eq_sum hσ hτ y by']
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp only [hby']

/-- First derivative of `S = connDiffTauNormSq hσ hτ`: in any `g_τ`-orthonormal basis `b`,
`dS_x(w) = 2 ∑_{a, c} g_τ((∇^τ_w T)(b a, b c), T(b a, b c))`. -/
theorem mvfderiv_connDiffTauNormSq_eq [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (connDiffTauNormSq hσ hτ) x w =
      2 * ∑ a, ∑ c, hτ.toContMDiffRiemannianMetric.inner x
        (derivConnDiff hσ hτ x w (b a) (b c)) (connDiff hσ hτ x (b a) (b c)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let bM : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b.map (bochToKahlerLIE hτ x).symm
  let d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)
  let e₀ := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  obtain ⟨F, U, hU, hF_sm, hF_ortho, hFx, hF_par⟩ := exists_kahler_parallel_orthonormalFrame hτ x e₀
  have hEv : connDiffTauNormSq hσ hτ =ᶠ[𝓝 x] fun y ↦ ∑ a : Fin d, ∑ c : Fin d,
      ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫ := by
    filter_upwards [hU] with y hy
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
      rw [Fintype.card_fin]
      exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x).trans
        (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
    let byM := orthonormalBasisOfFrame (hF_ortho y hy) hcard
    let by' := byM.map (bochToKahlerLIE hτ y)
    have hby' (a) : (by' a : TangentSpace 𝓘(ℝ, E) y) = F a y := by
      change byM a = F a y; exact orthonormalBasisOfFrame_apply _ _ a
    rw [connDiffTauNormSq_eq_sum hσ hτ y by']
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      simp only [hby', bochRB_inner]
  have hT_sm (a c : Fin d) := contMDiff_connDiff_apply hσ hτ (hF_sm a) (hF_sm c)
  have hdiff_ac (a c : Fin d) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y ↦ ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) x :=
    (contMDiff_kahlerInner hτ (hT_sm a c) (hT_sm a c)).mdifferentiableAt (by simp)
  have hsum_f : (fun y ↦ ∑ a : Fin d, ∑ c : Fin d,
      ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) =
      ∑ a : Fin d, ∑ c : Fin d, fun y ↦
        ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫ := by
    funext y; simp only [Finset.sum_apply]
  have hHsm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (∑ a : Fin d, ∑ c : Fin d, fun y ↦
        ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) x
      (∑ a : Fin d, ∑ c : Fin d, mvfderiv 𝓘(ℝ, E) (fun y ↦
        ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) x) :=
    HasMFDerivAt.sum (t := Finset.univ) fun a _ ↦
      HasMFDerivAt.sum (t := Finset.univ) fun c _ ↦ (hdiff_ac a c).hasMFDerivAt
  have hmvf : mvfderiv 𝓘(ℝ, E) (connDiffTauNormSq hσ hτ) x w =
      ∑ a : Fin d, ∑ c : Fin d,
        2 * ⟪derivConnDiff hσ hτ x w (e₀ a) (e₀ c), connDiff hσ hτ x (e₀ a) (e₀ c)⟫ := by
    rw [hEv.mvfderiv_eq, hsum_f]
    have hmeq : mvfderiv 𝓘(ℝ, E) (∑ a : Fin d, ∑ c : Fin d, fun y ↦
        ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) x =
        ∑ a : Fin d, ∑ c : Fin d, mvfderiv 𝓘(ℝ, E) (fun y ↦
          ⟪connDiff hσ hτ y (F a y) (F c y), connDiff hσ hτ y (F a y) (F c y)⟫) x :=
      hHsm.mfderiv
    rw [hmeq]; simp only [sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hmc := mvfderiv_kahlerInner_eq hτ ((hT_sm a c).mdifferentiableAt (by simp))
      ((hT_sm a c).mdifferentiableAt (by simp)) w
    have hD := derivConnDiff_apply hσ hτ (hF_sm a) (hF_sm c) x w
    have hpa : leviCivitaOfKahler hτ (F a) x w = 0 := by
      change (leviCivitaConnection 𝓘(ℝ, E) M (F a) x) w = 0; rw [hF_par a]; simp
    have hpc : leviCivitaOfKahler hτ (F c) x w = 0 := by
      change (leviCivitaConnection 𝓘(ℝ, E) M (F c) x) w = 0; rw [hF_par c]; simp
    rw [hpa, hpc, map_zero, zero_apply, map_zero, sub_zero, sub_zero, hFx a, hFx c] at hD
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y
        (connDiff hσ hτ y (F a y) (F c y)) (connDiff hσ hτ y (F a y) (F c y))) x w = _
    rw [hmc, hFx a, hFx c]
    change ⟪leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (F a y) (F c y)) x w, _⟫ +
      ⟪_, leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (F a y) (F c y)) x w⟫ = _
    rw [← hD, real_inner_comm (connDiff hσ hτ x (e₀ a) (e₀ c))]; ring
  rw [hmvf]; simp_rw [← Finset.mul_sum]; congr 1
  let Q₁ (u v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
    ∑ c : Fin d, ⟪derivConnDiff hσ hτ x w u (e₀ c), connDiff hσ hτ x v (e₀ c)⟫
  have hB₁ : ∑ a : Fin d, Q₁ (e₀ a) (e₀ a) = ∑ a : ι, Q₁ (bM a) (bM a) := by
    let B₁ : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ Q₁
        (fun u₁ u₂ v ↦ by
          simp only [Q₁, derivConnDiff_add_left, inner_add_left, Finset.sum_add_distrib])
        (fun r u v ↦ by
          simp only [Q₁, derivConnDiff_smul_left, real_inner_smul_left, smul_eq_mul,
            Finset.mul_sum])
        (fun u v₁ v₂ ↦ by
          simp only [Q₁, map_add, add_apply, inner_add_right, Finset.sum_add_distrib])
        (fun r u v ↦ by
          simp only [Q₁, map_smul, smul_apply, real_inner_smul_right, smul_eq_mul, Finset.mul_sum])
    exact sum_bilin_orthonormalBasis_eq B₁ e₀ bM
  change ∑ a : Fin d, Q₁ (e₀ a) (e₀ a) = _
  rw [hB₁]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let B₂ : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪derivConnDiff hσ hτ x w (bM a) u, connDiff hσ hτ x (bM a) v⟫)
      (fun u₁ u₂ v ↦ by simp only [derivConnDiff_add_right, inner_add_left])
      (fun r u v ↦ by simp only [derivConnDiff_smul_right, real_inner_smul_left, smul_eq_mul])
      (fun u v₁ v₂ ↦ by simp only [map_add, inner_add_right])
      (fun r u v ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul])
  change ∑ c : Fin d, B₂ (e₀ c) (e₀ c) = ∑ c : ι, B₂ (bM c) (bM c)
  exact sum_bilin_orthonormalBasis_eq B₂ e₀ bM

/-- **Parallel-frame Ricci identity for `T`**: if smooth vector fields `Z, W, U, V` all have
vanishing `∇^τ`-covariant derivative at `x`, then
`∇^τ_{Z x}(D(W, U, V)) - ∇^τ_{W x}(D(Z, U, V)) = R^τ(Z x, W x)(T(U x, V x)) -
T(R^τ(Z x, W x)(U x), V x) - T(U x, R^τ(Z x, W x)(V x))`. -/
theorem deriv_derivConnDiff_comm_eq [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    {Z W U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Z))
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W))
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V))
    (hpZ : leviCivitaOfKahler hτ Z x = 0) (hpW : leviCivitaOfKahler hτ W x = 0)
    (hpU : leviCivitaOfKahler hτ U x = 0) (hpV : leviCivitaOfKahler hτ V x = 0) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (W y) (U y) (V y)) x (Z x) -
      leviCivitaOfKahler hτ (fun y ↦ derivConnDiff hσ hτ y (Z y) (U y) (V y)) x (W x) =
      (leviCivitaOfKahler hτ).curvatureTensor x (Z x) (W x) (connDiff hσ hτ x (U x) (V x)) -
        connDiff hσ hτ x ((leviCivitaOfKahler hτ).curvatureTensor x (Z x) (W x) (U x)) (V x) -
        connDiff hσ hτ x (U x) ((leviCivitaOfKahler hτ).curvatureTensor x (Z x) (W x) (V x)) := by
  intro _ _; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hT_sm := contMDiff_connDiff_apply hσ hτ hU hV
  have hstep {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% A))
      (hB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% B))
      (hpB : cov B x = 0) :
      cov (fun y ↦ derivConnDiff hσ hτ y (B y) (U y) (V y)) x (A x) =
        cov.secondCovariantDerivative cov (fun y ↦ connDiff hσ hτ y (U y) (V y)) x (A x) (B x) -
          connDiff hσ hτ x (cov.secondCovariantDerivative cov U x (A x) (B x)) (V x) -
          connDiff hσ hτ x (U x) (cov.secondCovariantDerivative cov V x (A x) (B x)) := by
    have hfun : (fun y ↦ derivConnDiff hσ hτ y (B y) (U y) (V y)) =
        (fun y ↦ cov (fun z ↦ connDiff hσ hτ z (U z) (V z)) y (B y)) -
          (fun y ↦ connDiff hσ hτ y (cov U y (B y)) (V y)) -
          (fun y ↦ connDiff hσ hτ y (U y) (cov V y (B y))) := by
      funext y; simp only [Pi.sub_apply]; exact derivConnDiff_apply hσ hτ hU hV y (B y)
    have h1_sm := cov.contMDiff_apply hB (hT_sm.of_le (by simp))
    have hBU_sm := cov.contMDiff_apply hB (hU.of_le (by simp))
    have hBV_sm := cov.contMDiff_apply hB (hV.of_le (by simp))
    have h2_sm := contMDiff_connDiff_apply hσ hτ hBU_sm hV
    have h3_sm := contMDiff_connDiff_apply hσ hτ hU hBV_sm
    rw [hfun,
      cov.isCovariantDerivativeOnUniv.sub ((h1_sm.sub_section h2_sm).mdifferentiableAt (by simp))
        (h3_sm.mdifferentiableAt (by simp)),
      cov.isCovariantDerivativeOnUniv.sub (h1_sm.mdifferentiableAt (by simp))
        (h2_sm.mdifferentiableAt (by simp))]
    simp only [sub_apply]
    have hD2 := derivConnDiff_apply hσ hτ hBU_sm hV x (A x)
    have hD3 := derivConnDiff_apply hσ hτ hU hBV_sm x (A x)
    have hBUx : leviCivitaOfKahler hτ U x (B x) = 0 := by rw [hpU]; simp
    have hBVx : leviCivitaOfKahler hτ V x (B x) = 0 := by rw [hpV]; simp
    have hAUx : leviCivitaOfKahler hτ U x (A x) = 0 := by rw [hpU]; simp
    have hAVx : leviCivitaOfKahler hτ V x (A x) = 0 := by rw [hpV]; simp
    have hABx : cov B x (A x) = 0 := by rw [hpB]; simp
    have hterm2 : cov (fun y ↦ connDiff hσ hτ y (cov U y (B y)) (V y)) x (A x) =
        connDiff hσ hτ x (cov (fun y ↦ cov U y (B y)) x (A x)) (V x) := by
      have hz : derivConnDiff hσ hτ x (A x) 0 (V x) = 0 := by
        simpa only [zero_smul] using derivConnDiff_smul_left hσ hτ x 0 (A x) 0 (V x)
      change derivConnDiff hσ hτ x (A x) (leviCivitaOfKahler hτ U x (B x)) (V x) =
        cov (fun y ↦ connDiff hσ hτ y (cov U y (B y)) (V y)) x (A x) -
          connDiff hσ hτ x (cov (fun y ↦ cov U y (B y)) x (A x)) (V x) -
          connDiff hσ hτ x (leviCivitaOfKahler hτ U x (B x)) (leviCivitaOfKahler hτ V x (A x))
        at hD2
      rw [hBUx, hAVx, hz, map_zero, sub_zero] at hD2
      exact eq_of_sub_eq_zero hD2.symm
    have hterm3 : cov (fun y ↦ connDiff hσ hτ y (U y) (cov V y (B y))) x (A x) =
        connDiff hσ hτ x (U x) (cov (fun y ↦ cov V y (B y)) x (A x)) := by
      have hz : derivConnDiff hσ hτ x (A x) (U x) 0 = 0 := by
        simpa only [zero_smul] using derivConnDiff_smul_right hσ hτ x 0 (A x) (U x) 0
      change derivConnDiff hσ hτ x (A x) (U x) (leviCivitaOfKahler hτ V x (B x)) =
        cov (fun y ↦ connDiff hσ hτ y (U y) (cov V y (B y))) x (A x) -
          connDiff hσ hτ x (leviCivitaOfKahler hτ U x (A x)) (leviCivitaOfKahler hτ V x (B x)) -
          connDiff hσ hτ x (U x) (cov (fun y ↦ cov V y (B y)) x (A x)) at hD3
      rw [hBVx, hAUx, hz, map_zero, sub_zero] at hD3
      exact eq_of_sub_eq_zero hD3.symm
    have hsecT := cov.secondCovariantDerivative_apply cov hT_sm x hB (A x)
    have hsecU := cov.secondCovariantDerivative_apply cov hU x hB (A x)
    have hsecV := cov.secondCovariantDerivative_apply cov hV x hB (A x)
    rw [hABx, map_zero, sub_zero] at hsecT hsecU hsecV
    rw [hterm2, hterm3, ← hsecT, ← hsecU, ← hsecV]
  change cov (fun y ↦ derivConnDiff hσ hτ y (W y) (U y) (V y)) x (Z x) -
      cov (fun y ↦ derivConnDiff hσ hτ y (Z y) (U y) (V y)) x (W x) =
    cov.curvatureTensor x (Z x) (W x) (connDiff hσ hτ x (U x) (V x)) -
      connDiff hσ hτ x (cov.curvatureTensor x (Z x) (W x) (U x)) (V x) -
      connDiff hσ hτ x (U x) (cov.curvatureTensor x (Z x) (W x) (V x))
  rw [hstep hZ hW hpW, hstep hW hZ hpZ]
  have htf : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).2 hLC.torsion
  have hrT := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov htf hT_sm x (Z x) (W x)
  have hrU := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov htf hU x (Z x) (W x)
  have hrV := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov htf hV x (Z x) (W x)
  rw [← hrT, ← hrU, ← hrV]
  simp only [map_sub, sub_apply]; abel

/-- Along the continuity path `Ric^τ = t • τ + (1 - t) • σ`, the covariant derivative of `Ric^τ`
is linear in `T`:
`(∇^τ_w Ric^τ)(u, v) = -(1 - t) (g_σ(T(w, u), v) + g_σ(u, T(w, v)))`. -/
theorem derivRicciTensor_continuity_eq [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {t : ℝ}
    (hRic : hτ.ricciForm = t • τ + (1 - t) • σ) (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    (leviCivitaConnection 𝓘(ℝ, E) M).derivRicciTensor x u v w =
      -(1 - t) * (hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w u) v +
        hσ.toContMDiffRiemannianMetric.inner x u (connDiff hσ hτ x w v)) := by
  intro _; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  have hU_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) x := hU.mdifferentiableAt (by simp)
  have hV_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% V) x := hV.mdifferentiableAt (by simp)
  dsimp only
  change covτ.derivRicciTensor x (U x) (V x) w = _
  rw [covτ.derivRicciTensor_apply hU_md hV_md w]
  have hfun : (fun y ↦ covτ.ricciTensor y (U y) (V y)) =
      (t • fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (U y) (V y)) +
        ((1 - t) • fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hτ.ricciTensor_eq_leviCivitaConnection y (U y) (V y)]
    exact ricciTensor_eq_of_continuity_ricciForm hσ hτ hRic y (U y) (V y)
  have hτ_inner_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x :=
    (contMDiff_kahlerInner hτ hU hV).mdifferentiableAt (by simp)
  have hσ_inner_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x :=
    (contMDiff_kahlerInner hσ hU hV).mdifferentiableAt (by simp)
  have hmvf : mvfderiv 𝓘(ℝ, E) (fun y ↦ covτ.ricciTensor y (U y) (V y)) x w =
      t * mvfderiv 𝓘(ℝ, E) (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x w +
        (1 - t) *
          mvfderiv 𝓘(ℝ, E) (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x w := by
    rw [hfun]
    have h1 : mvfderiv 𝓘(ℝ, E)
        ((t • fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (U y) (V y)) +
          ((1 - t) • fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y))) x =
        t • mvfderiv 𝓘(ℝ, E) (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x +
          (1 - t) • mvfderiv 𝓘(ℝ, E)
            (fun y ↦ hσ.toContMDiffRiemannianMetric.inner y (U y) (V y)) x :=
      ((hτ_inner_md.hasMFDerivAt.const_smul t).add
        (hσ_inner_md.hasMFDerivAt.const_smul (1 - t))).mfderiv
    rw [h1]; simp only [add_apply, smul_apply, smul_eq_mul]
  have hτ_mc := mvfderiv_kahlerInner_eq hτ hU_md hV_md w
  rw [leviCivitaOfKahler_eq_lc hτ] at hτ_mc
  have hσ_mc := mvfderiv_kahlerInner_eq hσ hU_md hV_md w
  have hU_diff : leviCivitaOfKahler hσ U x w = covτ U x w - connDiff hσ hτ x w (U x) := by
    have h := connDiff_apply_section hσ hτ hU_md w
    rw [connDiff_comm hσ hτ x (U x) w] at h
    exact eq_sub_of_add_eq (by
      change leviCivitaOfKahler hσ U x w + connDiff hσ hτ x w (U x) = leviCivitaOfKahler hτ U x w
      rw [h]; abel)
  have hV_diff : leviCivitaOfKahler hσ V x w = covτ V x w - connDiff hσ hτ x w (V x) := by
    have h := connDiff_apply_section hσ hτ hV_md w
    rw [connDiff_comm hσ hτ x (V x) w] at h
    exact eq_sub_of_add_eq (by
      change leviCivitaOfKahler hσ V x w + connDiff hσ hτ x w (V x) = leviCivitaOfKahler hτ V x w
      rw [h]; abel)
  have hRic1 := ricciTensor_eq_of_continuity_ricciForm hσ hτ hRic x (covτ U x w) (V x)
  have hRic2 := ricciTensor_eq_of_continuity_ricciForm hσ hτ hRic x (U x) (covτ V x w)
  rw [hτ.ricciTensor_eq_leviCivitaConnection] at hRic1 hRic2
  rw [hmvf, hτ_mc, hσ_mc, hU_diff, hV_diff, hRic1, hRic2,
    kahlerInner_sub_left hσ, kahlerInner_sub_right hσ]
  ring

/-! ### Part 3: Contracted Second Bianchi Cancellation, Background Bounds, and Bochner Inequality -/

/-- **Continuity-path contracted second Bianchi miracle**: along `Ric^τ = t • τ + (1 - t) • σ`,
all cubic `T * T * T` terms cancel identically, leaving only `2 (1 - t) g_σ(z, T(v, u))`:
`∑ k, g_τ((∇^τ_{e_k} R^τ)(e_k, u) v - J ((∇^τ_{e_k} R^τ)(e_k, J u) v), z) =
2 (1 - t) g_σ(z, T(v, u))`. -/
theorem sum_inner_derivCurvatureTensor_continuity_eq [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {t : ℝ}
    (hRic : hτ.ricciForm = t • τ + (1 - t) • σ) {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (u v z : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let covτ := leviCivitaConnection 𝓘(ℝ, E) M
    ∑ k, hτ.toContMDiffRiemannianMetric.inner x
        (covτ.derivCurvatureTensor covτ x (b k) (b k) u v -
          J x (covτ.derivCurvatureTensor covτ x (b k) (b k) (J x u) v)) z =
      2 * (1 - t) * hσ.toContMDiffRiemannianMetric.inner x z (connDiff hσ hτ x v u) := by
  intro _; let _ := bochRB hτ; let _ := bochCMDRB hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let covτ := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  let bM : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b.map (bochToKahlerLIE hτ x).symm
  have hdiv (a w : TangentSpace 𝓘(ℝ, E) x) :
      ∑ k, ⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) a v, w⟫ =
        covτ.derivRicciTensor x v a w - covτ.derivRicciTensor x w a v := by
    have hpt (k : ι) : ⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) a v, w⟫ =
        -⟪bM k, covτ.derivCurvatureTensor covτ x (bM k) v w a⟫ := by
      rw [hLC.isMetricCompatible.inner_derivCurvatureTensor_swap_pairs hLC.torsion,
        hLC.isMetricCompatible.inner_derivCurvatureTensor_eq_neg]
    simp_rw [hpt, Finset.sum_neg_distrib]
    rw [covτ.sum_inner_derivCurvatureTensor_eq_sub hLC.torsion x bM v w a]; ring
  have hsplit : ∑ k, hτ.toContMDiffRiemannianMetric.inner x
      (covτ.derivCurvatureTensor covτ x (b k) (b k) u v -
        J x (covτ.derivCurvatureTensor covτ x (b k) (b k) (J x u) v)) z =
      (∑ k, ⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) u v, z⟫) +
        (∑ k, ⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) (J x u) v, J x z⟫) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) u v -
      J x (covτ.derivCurvatureTensor covτ x (bM k) (bM k) (J x u) v), z⟫ = _
    rw [inner_sub_left]
    have hJadj : ⟪J x (covτ.derivCurvatureTensor covτ x (bM k) (bM k) (J x u) v), z⟫ =
        -⟪covτ.derivCurvatureTensor covτ x (bM k) (bM k) (J x u) v, J x z⟫ :=
      kahlerMetric_inner_J_left hτ x _ z
    rw [hJadj]; ring
  dsimp only
  change ∑ k, hτ.toContMDiffRiemannianMetric.inner x
      (covτ.derivCurvatureTensor covτ x (b k) (b k) u v -
        J x (covτ.derivCurvatureTensor covτ x (b k) (b k) (J x u) v)) z = _
  rw [hsplit, hdiv u z, hdiv (J x u) (J x z),
    derivRicciTensor_continuity_eq hσ hτ hRic x v u z,
    derivRicciTensor_continuity_eq hσ hτ hRic x z u v,
    derivRicciTensor_continuity_eq hσ hτ hRic x v (J x u) (J x z),
    derivRicciTensor_continuity_eq hσ hτ hRic x (J x z) (J x u) v]
  have hsym1 : connDiff hσ hτ x z v = connDiff hσ hτ x v z := connDiff_comm hσ hτ x z v
  have hJ1 : hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x (J x z) v) (J x u) =
      hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x v z) u := by
    rw [connDiff_apply_J_left hσ hτ, kahlerMetric_inner_J_J hσ, hsym1]
  have hJ2 : hσ.toContMDiffRiemannianMetric.inner x v (connDiff hσ hτ x (J x z) (J x u)) =
      -hσ.toContMDiffRiemannianMetric.inner x v (connDiff hσ hτ x z u) := by
    rw [connDiff_apply_J_J hσ hτ, kahlerInner_neg_right hσ]
  have hJ3 : hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x v (J x z)) (J x u) =
      hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x v z) u := by
    rw [connDiff_apply_J_right hσ hτ, kahlerMetric_inner_J_J hσ]
  have hJ4 : hσ.toContMDiffRiemannianMetric.inner x (J x z) (connDiff hσ hτ x v (J x u)) =
      hσ.toContMDiffRiemannianMetric.inner x z (connDiff hσ hτ x v u) := by
    rw [connDiff_apply_J_right hσ hτ, kahlerMetric_inner_J_J hσ]
  rw [hsym1, hJ1, hJ2, hJ3, hJ4]; ring

/-- **Uniform bounds on `R^σ` and `∇^σ R^σ`** on a compact Hausdorff Kähler manifold `(M, σ)`:
there exist `M₀ ≥ 0` and `M₁ ≥ 0` depending only on `(M, σ)` such that at every point `y : M`,
`‖R^σ(u, v) w‖_{g_σ} ≤ M₀ ‖u‖_{g_σ} ‖v‖_{g_σ} ‖w‖_{g_σ}` and
`‖(∇^σ_p R^σ)(u, v) w‖_{g_σ} ≤ M₁ ‖p‖_{g_σ} ‖u‖_{g_σ} ‖v‖_{g_σ} ‖w‖_{g_σ}`. -/
theorem exists_background_curvature_bounds [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ (y : M) (u v w : TangentSpace 𝓘(ℝ, E) y),
        hσ.toContMDiffRiemannianMetric.inner y
            ((leviCivitaOfKahler hσ).curvatureTensor y u v w)
            ((leviCivitaOfKahler hσ).curvatureTensor y u v w) ≤
          M₀ ^ 2 * hσ.toContMDiffRiemannianMetric.inner y u u *
            hσ.toContMDiffRiemannianMetric.inner y v v *
            hσ.toContMDiffRiemannianMetric.inner y w w) ∧
      (∀ (y : M) (p u v w : TangentSpace 𝓘(ℝ, E) y),
        let covσ := leviCivitaOfKahler hσ
        hσ.toContMDiffRiemannianMetric.inner y
            (covσ.derivCurvatureTensor covσ y p u v w)
            (covσ.derivCurvatureTensor covσ y p u v w) ≤
          M₁ ^ 2 * hσ.toContMDiffRiemannianMetric.inner y p p *
            hσ.toContMDiffRiemannianMetric.inner y u u *
            hσ.toContMDiffRiemannianMetric.inner y v v *
            hσ.toContMDiffRiemannianMetric.inner y w w) := by
  intro _ _
  let covσ := leviCivitaOfKahler hσ
  have hlocal : ∀ x₀ : M, ∃ (V : Set M) (m₀ m₁ : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 ≤ m₀ ∧ 0 ≤ m₁ ∧
      (∀ y ∈ V, ∀ u v w : TangentSpace 𝓘(ℝ, E) y,
        hσ.toContMDiffRiemannianMetric.inner y (covσ.curvatureTensor y u v w)
            (covσ.curvatureTensor y u v w) ≤
          m₀ ^ 2 * hσ.toContMDiffRiemannianMetric.inner y u u *
            hσ.toContMDiffRiemannianMetric.inner y v v *
            hσ.toContMDiffRiemannianMetric.inner y w w) ∧
      (∀ y ∈ V, ∀ p u v w : TangentSpace 𝓘(ℝ, E) y,
        hσ.toContMDiffRiemannianMetric.inner y (covσ.derivCurvatureTensor covσ y p u v w)
            (covσ.derivCurvatureTensor covσ y p u v w) ≤
          m₁ ^ 2 * hσ.toContMDiffRiemannianMetric.inner y p p *
            hσ.toContMDiffRiemannianMetric.inner y u u *
            hσ.toContMDiffRiemannianMetric.inner y v v *
            hσ.toContMDiffRiemannianMetric.inner y w w) := by
    intro x₀
    let _ := bochRB hσ; let _ := bochCMDRB hσ
    let d := Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x₀)
    let b₀ := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x₀)
    obtain ⟨F, U, hU, hF_sm, hF_ortho, -, -⟩ := exists_kahler_parallel_orthonormalFrame hσ x₀ b₀
    let Rop (i j k : Fin d) := covσ.curvatureOperator (F i) (F j) (F k)
    let dRop (q i j k : Fin d) (y : M) : TangentSpace 𝓘(ℝ, E) y :=
      covσ (Rop i j k) y (F q y) -
        covσ.curvatureOperator (fun z ↦ covσ (F i) z (F q z)) (F j) (F k) y -
        covσ.curvatureOperator (F i) (fun z ↦ covσ (F j) z (F q z)) (F k) y -
        covσ.curvatureOperator (F i) (F j) (fun z ↦ covσ (F k) z (F q z)) y
    have hRop_sm (i j k) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (Rop i j k)) :=
      covσ.contMDiff_curvatureOperator (hF_sm i) (hF_sm j) (hF_sm k)
    have hdRop_sm (q i j k) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (dRop q i j k)) := by
      have h1 := covσ.contMDiff_apply (hF_sm q) ((hRop_sm i j k).of_le (by simp))
      have h2 := covσ.contMDiff_curvatureOperator
        (covσ.contMDiff_apply (hF_sm q) ((hF_sm i).of_le (by simp))) (hF_sm j) (hF_sm k)
      have h3 := covσ.contMDiff_curvatureOperator
        (hF_sm i) (covσ.contMDiff_apply (hF_sm q) ((hF_sm j).of_le (by simp))) (hF_sm k)
      have h4 := covσ.contMDiff_curvatureOperator
        (hF_sm i) (hF_sm j) (covσ.contMDiff_apply (hF_sm q) ((hF_sm k).of_le (by simp)))
      exact ((h1.sub_section h2).sub_section h3).sub_section h4
    have hdRop_eq (q i j k) (y : M) :
        dRop q i j k y = covσ.derivCurvatureTensor covσ y (F q y) (F i y) (F j y) (F k y) := by
      rw [covσ.derivCurvatureTensor_apply covσ y (F q y) (hF_sm i) (hF_sm j) (hF_sm k)]
      simp only [dRop, Rop]
      rw [covσ.curvatureTensor_apply y (covσ.contMDiff_apply (hF_sm q) ((hF_sm i).of_le (by simp)))
          (hF_sm j) (hF_sm k),
        covσ.curvatureTensor_apply y (hF_sm i)
          (covσ.contMDiff_apply (hF_sm q) ((hF_sm j).of_le (by simp))) (hF_sm k),
        covσ.curvatureTensor_apply y (hF_sm i) (hF_sm j)
          (covσ.contMDiff_apply (hF_sm q) ((hF_sm k).of_le (by simp)))]
    let g₀ (y : M) : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ⟪Rop i j k y, Rop i j k y⟫
    let g₁ (y : M) : ℝ :=
      ∑ q : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ⟪dRop q i j k y, dRop q i j k y⟫
    have hg₀_cont : Continuous g₀ :=
      (ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ContMDiff.sum fun k _ ↦
        contMDiff_kahlerInner hσ (hRop_sm i j k) (hRop_sm i j k)).continuous
    have hg₁_cont : Continuous g₁ :=
      (ContMDiff.sum fun q _ ↦ ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦
        ContMDiff.sum fun k _ ↦
          contMDiff_kahlerInner hσ (hdRop_sm q i j k) (hdRop_sm q i j k)).continuous
    let V := interior U ∩ ({y | g₀ y < g₀ x₀ + 1} ∩ {y | g₁ y < g₁ x₀ + 1})
    have hV_open : IsOpen V :=
      isOpen_interior.inter ((isOpen_lt hg₀_cont continuous_const).inter
        (isOpen_lt hg₁_cont continuous_const))
    have hxV : x₀ ∈ V :=
      ⟨mem_interior_iff_mem_nhds.mpr hU, show g₀ x₀ < g₀ x₀ + 1 by linarith,
        show g₁ x₀ < g₁ x₀ + 1 by linarith⟩
    have hg₀_nn : 0 ≤ g₀ x₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    have hg₁_nn : 0 ≤ g₁ x₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    refine ⟨V, Real.sqrt (g₀ x₀ + 1), Real.sqrt (g₁ x₀ + 1), hV_open, hxV,
      Real.sqrt_nonneg _, Real.sqrt_nonneg _, fun y hy u v w ↦ ?_, fun y hy p u v w ↦ ?_⟩
    · have hyU : y ∈ U := interior_subset hy.1
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin]
        exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x₀).trans
          (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byM := orthonormalBasisOfFrame (hF_ortho y hyU) hcard
      have hby (i) : byM i = F i y := orthonormalBasisOfFrame_apply _ _ i
      have hparse (a : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, a⟫ ^ 2 = ⟪a, a⟫ := by
        have hp := byM.sum_sq_norm_inner_right a
        simp only [hby, Real.norm_eq_abs, sq_abs] at hp; rw [hp, real_inner_self_eq_norm_sq]
      have hrepr (a : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, a⟫ • F i y = a := by
        simpa only [hby] using byM.sum_repr' a
      have hexp (l : Fin d) : ⟪F l y, covσ.curvatureTensor y u v w⟫ =
          ∑ t : Fin d × Fin d × Fin d,
            (⟪F t.1 y, u⟫ * ⟪F t.2.1 y, v⟫ * ⟪F t.2.2 y, w⟫) *
              ⟪F l y, Rop t.1 t.2.1 t.2.2 y⟫ := by
        have h1 : ⟪F l y, covσ.curvatureTensor y u v w⟫ =
            ⟪F l y, covσ.curvatureTensor y (∑ i, ⟪F i y, u⟫ • F i y)
              (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, w⟫ • F k y)⟫ := by
          rw [hrepr u, hrepr v, hrepr w]
        rw [h1]
        have hkji : ⟪F l y, covσ.curvatureTensor y (∑ i, ⟪F i y, u⟫ • F i y)
              (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, w⟫ • F k y)⟫ =
            ∑ k, ∑ j, ∑ i, (⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, w⟫) *
              ⟪F l y, Rop i j k y⟫ := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, real_inner_smul_right, map_sum, LinearMap.sum_apply, inner_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, map_sum, LinearMap.sum_apply,
            LinearMap.sum_apply, inner_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_right,
            covσ.curvatureTensor_apply y (hF_sm i) (hF_sm j) (hF_sm k)]; ring
        rw [hkji, Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]; rfl
      have hsq_l (l : Fin d) : ⟪F l y, covσ.curvatureTensor y u v w⟫ ^ 2 ≤
          (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * ∑ i, ∑ j, ∑ k, ⟪F l y, Rop i j k y⟫ ^ 2 := by
        rw [hexp l]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun t : Fin d × Fin d × Fin d ↦ ⟪F t.1 y, u⟫ * ⟪F t.2.1 y, v⟫ * ⟪F t.2.2 y, w⟫)
          (fun t : Fin d × Fin d × Fin d ↦ ⟪F l y, Rop t.1 t.2.1 t.2.2 y⟫)
        have hA : ∑ t : Fin d × Fin d × Fin d,
            (⟪F t.1 y, u⟫ * ⟪F t.2.1 y, v⟫ * ⟪F t.2.2 y, w⟫) ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ := by
          simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hparse]
        have hB : ∑ t : Fin d × Fin d × Fin d, ⟪F l y, Rop t.1 t.2.1 t.2.2 y⟫ ^ 2 =
            ∑ i, ∑ j, ∑ k, ⟪F l y, Rop i j k y⟫ ^ 2 := by simp only [Fintype.sum_prod_type]
        rwa [hA, hB] at hcs
      change ⟪covσ.curvatureTensor y u v w, covσ.curvatureTensor y u v w⟫ ≤ _
      rw [← hparse (covσ.curvatureTensor y u v w), Real.sq_sqrt (by linarith)]
      have hsum_le : ∑ l, ⟪F l y, covσ.curvatureTensor y u v w⟫ ^ 2 ≤
          (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₀ y := by
        calc ∑ l, ⟪F l y, covσ.curvatureTensor y u v w⟫ ^ 2
            ≤ ∑ l, (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * ∑ i, ∑ j, ∑ k, ⟪F l y, Rop i j k y⟫ ^ 2 :=
              Finset.sum_le_sum fun l _ ↦ hsq_l l
          _ = (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * ∑ l, ∑ i, ∑ j, ∑ k, ⟪F l y, Rop i j k y⟫ ^ 2 := by
              rw [Finset.mul_sum]
          _ = (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₀ y := by
              congr 1; simp only [g₀]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ hparse _
      have huu : 0 ≤ ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ :=
        mul_nonneg (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg) real_inner_self_nonneg
      calc ∑ l, ⟪F l y, covσ.curvatureTensor y u v w⟫ ^ 2
          ≤ (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₀ y := hsum_le
        _ ≤ (⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * (g₀ x₀ + 1) := mul_le_mul_of_nonneg_left hy.2.1.le huu
        _ = (g₀ x₀ + 1) * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ := by ring
    · have hyU : y ∈ U := interior_subset hy.1
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        rw [Fintype.card_fin]
        exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x₀).trans
          (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) y).symm
      let byM := orthonormalBasisOfFrame (hF_ortho y hyU) hcard
      have hby (i) : byM i = F i y := orthonormalBasisOfFrame_apply _ _ i
      have hparse (a : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, a⟫ ^ 2 = ⟪a, a⟫ := by
        have hp := byM.sum_sq_norm_inner_right a
        simp only [hby, Real.norm_eq_abs, sq_abs] at hp; rw [hp, real_inner_self_eq_norm_sq]
      have hrepr (a : TangentSpace 𝓘(ℝ, E) y) : ∑ i : Fin d, ⟪F i y, a⟫ • F i y = a := by
        simpa only [hby] using byM.sum_repr' a
      have hexp (l : Fin d) : ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ =
          ∑ t : Fin d × Fin d × Fin d × Fin d,
            (⟪F t.1 y, p⟫ * ⟪F t.2.1 y, u⟫ * ⟪F t.2.2.1 y, v⟫ * ⟪F t.2.2.2 y, w⟫) *
              ⟪F l y, dRop t.1 t.2.1 t.2.2.1 t.2.2.2 y⟫ := by
        have h1 : ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ =
            ⟪F l y, covσ.derivCurvatureTensor covσ y
              (∑ q, ⟪F q y, p⟫ • F q y) (∑ i, ⟪F i y, u⟫ • F i y)
              (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, w⟫ • F k y)⟫ := by
          rw [hrepr p, hrepr u, hrepr v, hrepr w]
        rw [h1]
        have hkjqi : ⟪F l y, covσ.derivCurvatureTensor covσ y
              (∑ q, ⟪F q y, p⟫ • F q y) (∑ i, ⟪F i y, u⟫ • F i y)
              (∑ j, ⟪F j y, v⟫ • F j y) (∑ k, ⟪F k y, w⟫ • F k y)⟫ =
            ∑ k, ∑ j, ∑ i, ∑ q,
              (⟪F q y, p⟫ * ⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, w⟫) *
                ⟪F l y, dRop q i j k y⟫ := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, real_inner_smul_right, map_sum, LinearMap.sum_apply, inner_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, map_sum, LinearMap.sum_apply,
            LinearMap.sum_apply, inner_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_right,
            map_sum, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply, inner_sum,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            real_inner_smul_right, ← hdRop_eq q i j k y]; ring
        rw [hkjqi]
        have hq_out : ∑ k, ∑ j, ∑ i, ∑ q,
            (⟪F q y, p⟫ * ⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, w⟫) *
              ⟪F l y, dRop q i j k y⟫ =
            ∑ q, ∑ i, ∑ j, ∑ k,
              (⟪F q y, p⟫ * ⟪F i y, u⟫ * ⟪F j y, v⟫ * ⟪F k y, w⟫) *
                ⟪F l y, dRop q i j k y⟫ := by
          conv_lhs => arg 2; ext k; arg 2; ext j; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hq_out]; simp_rw [Fintype.sum_prod_type]; rfl
      have hsq_l (l : Fin d) : ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ ^ 2 ≤
          (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) *
            ∑ q, ∑ i, ∑ j, ∑ k, ⟪F l y, dRop q i j k y⟫ ^ 2 := by
        rw [hexp l]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun t : Fin d × Fin d × Fin d × Fin d ↦
            ⟪F t.1 y, p⟫ * ⟪F t.2.1 y, u⟫ * ⟪F t.2.2.1 y, v⟫ * ⟪F t.2.2.2 y, w⟫)
          (fun t : Fin d × Fin d × Fin d × Fin d ↦
            ⟪F l y, dRop t.1 t.2.1 t.2.2.1 t.2.2.2 y⟫)
        have hA : ∑ t : Fin d × Fin d × Fin d × Fin d,
            (⟪F t.1 y, p⟫ * ⟪F t.2.1 y, u⟫ * ⟪F t.2.2.1 y, v⟫ * ⟪F t.2.2.2 y, w⟫) ^ 2 =
            ⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ := by
          simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hparse]
        have hB : ∑ t : Fin d × Fin d × Fin d × Fin d,
            ⟪F l y, dRop t.1 t.2.1 t.2.2.1 t.2.2.2 y⟫ ^ 2 =
            ∑ q, ∑ i, ∑ j, ∑ k, ⟪F l y, dRop q i j k y⟫ ^ 2 := by
          simp only [Fintype.sum_prod_type]
        rwa [hA, hB] at hcs
      change ⟪covσ.derivCurvatureTensor covσ y p u v w,
        covσ.derivCurvatureTensor covσ y p u v w⟫ ≤ _
      rw [← hparse (covσ.derivCurvatureTensor covσ y p u v w), Real.sq_sqrt (by linarith)]
      have hsum_le : ∑ l, ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ ^ 2 ≤
          (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₁ y := by
        calc ∑ l, ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ ^ 2
            ≤ ∑ l, (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) *
                ∑ q, ∑ i, ∑ j, ∑ k, ⟪F l y, dRop q i j k y⟫ ^ 2 :=
              Finset.sum_le_sum fun l _ ↦ hsq_l l
          _ = (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) *
                ∑ l, ∑ q, ∑ i, ∑ j, ∑ k, ⟪F l y, dRop q i j k y⟫ ^ 2 := by rw [Finset.mul_sum]
          _ = (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₁ y := by
              congr 1; simp only [g₁]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ hparse _
      have hpp : 0 ≤ ⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ :=
        mul_nonneg (mul_nonneg (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)
          real_inner_self_nonneg) real_inner_self_nonneg
      calc ∑ l, ⟪F l y, covσ.derivCurvatureTensor covσ y p u v w⟫ ^ 2
          ≤ (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * g₁ y := hsum_le
        _ ≤ (⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫) * (g₁ x₀ + 1) :=
            mul_le_mul_of_nonneg_left hy.2.2.le hpp
        _ = (g₁ x₀ + 1) * ⟪p, p⟫ * ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ := by ring
  choose V m₀ m₁ hV_open hxV hm₀ hm₁ hB₀ hB₁ using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxV x⟩
  let M₀ : ℝ := s.fold max 0 m₀
  let M₁ : ℝ := s.fold max 0 m₁
  have hM₀_nn : 0 ≤ M₀ := (Finset.le_fold_max (b := 0) (f := m₀) (s := s) 0).2 (Or.inl le_rfl)
  have hM₁_nn : 0 ≤ M₁ := (Finset.le_fold_max (b := 0) (f := m₁) (s := s) 0).2 (Or.inl le_rfl)
  refine ⟨M₀, M₁, hM₀_nn, hM₁_nn, fun y u v w ↦ ?_, fun y p u v w ↦ ?_⟩
  · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    have hmi : m₀ i ≤ M₀ :=
      (Finset.le_fold_max (b := 0) (f := m₀) (s := s) (m₀ i)).2 (Or.inr ⟨i, hi, le_rfl⟩)
    have hsq : m₀ i ^ 2 ≤ M₀ ^ 2 := by nlinarith [hm₀ i]
    have hnn := mul_nonneg (mul_nonneg (kahlerInner_self_nonneg hσ y u)
      (kahlerInner_self_nonneg hσ y v)) (kahlerInner_self_nonneg hσ y w)
    exact (hB₀ i y hyi u v w).trans (by
      have := mul_le_mul_of_nonneg_right hsq hnn; linarith)
  · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    have hmi : m₁ i ≤ M₁ :=
      (Finset.le_fold_max (b := 0) (f := m₁) (s := s) (m₁ i)).2 (Or.inr ⟨i, hi, le_rfl⟩)
    have hsq : m₁ i ^ 2 ≤ M₁ ^ 2 := by nlinarith [hm₁ i]
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (kahlerInner_self_nonneg hσ y p)
      (kahlerInner_self_nonneg hσ y u)) (kahlerInner_self_nonneg hσ y v))
      (kahlerInner_self_nonneg hσ y w)
    exact (hB₁ i y hyi p u v w).trans (by
      have := mul_le_mul_of_nonneg_right hsq hnn; linarith)

end CalabiCurvature

end BandoMabuchi
end TauCeti

end
