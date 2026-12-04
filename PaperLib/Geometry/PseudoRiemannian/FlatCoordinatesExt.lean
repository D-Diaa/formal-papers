/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.ConformalFlatness
public import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Local Flat Coordinates for Flat Pseudo-Riemannian Metrics

Proves the Darboux--Cartan local flatness theorem for smooth pseudo-Riemannian metrics of arbitrary
signature `(p, q)` whose Levi-Civita curvature tensor vanishes on a neighborhood, under standard
Lean axioms: curvature naturality under local isometries, model-space integration via Frobenius +
Grönwall + inverse function theorem, manifold chart transfer, and general-signature `(p, q)`
pseudo-orthonormal frames and flat-coordinate balls.

## Main declarations

- `IsLocalIsometry.mfderiv_curvatureTensor`, `IsLocalIsometry.curvatureTensor_eq_zero_iff`,
  `curvatureTensor_restrictOpenTangentSpace_eq_zero_iff`,
  `curvatureTensor_constNondegenerateMetric_eq_zero`,
  `curvatureTensor_eq_zero_of_isLocalIsometry_constNondegenerateMetric`
- `exists_openPartialHomeomorph_isometry_model_space`
- `exists_diffeomorph_ball_constNondegenerateMetric_of_curvatureTensor_eq_zero`
- `signatureBilinCLM`, `signatureBilinCLM_apply`, `signatureBilinCLM_isSymm`,
  `signatureBilinCLM_nondegenerate`
- `exists_pseudoOrthonormalFrame`,
  `exists_diffeomorph_ball_signatureBilin_of_curvatureTensor_eq_zero`

All public declarations live in `namespace PaperLib.Geometry.PseudoRiemannian`.

## References

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018. `doi:10.1007/978-3-319-91755-9`.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. 1, John Wiley & Sons,
  1996. `isbn:978-0-471-15733-5`.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
  TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Geometry.PseudoRiemannian

/-! ### 1. Curvature Naturality under Local Isometries -/

section CurvatureIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Naturality of the Levi-Civita curvature tensor under local isometries**: for any local
isometry `f : M → N` between smooth nondegenerate metrics `g` and `g'`,
`df_x (R_g(u, v) w) = R_{g'}(df_x u, df_x v)(df_x w)`. -/
public theorem IsLocalIsometry.mfderiv_curvatureTensor
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) (u v w : TangentSpace I x) :
    mfderiv I J f x (g.leviCivitaConnection.curvatureTensor x u v w) =
      g'.leviCivitaConnection.curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w) := by
  let cov := g.leviCivitaConnection; let cov' := g'.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g'.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x u)
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x v)
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x w)
  have hmp {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :=
    hW.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp)
  have hinj {W : Π y : N, TangentSpace J y} {q} (hW : W (f x) = mfderiv I J f x q) :=
    (hf.isInvertible_mfderiv x).injective ((hf.mfderiv_apply_mpullback W x).trans hW)
  have hpull {W : Π y : N, TangentSpace J y} :
      (fun y ↦ cov (VectorField.mpullback I J f Z) y (VectorField.mpullback I J f W y)) =
        VectorField.mpullback I J f (fun y ↦ cov' Z y (W y)) := funext fun y ↦
    hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZ.mdifferentiable (by simp) _)
  have hsm {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :=
    (cov'.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp)
  have hbracket : mlieBracket I (VectorField.mpullback I J f X) (VectorField.mpullback I J f Y) x =
      VectorField.mpullback I J f (mlieBracket J X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (VectorField.mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [← hXu, ← hYv, ← hZw, cov'.curvatureTensor_apply (f x) hX hY hZ, ← hinj hXu, ← hinj hYv,
    ← hinj hZw, cov.curvatureTensor_apply x (hmp hX) (hmp hY) (hmp hZ), curvatureOperator_apply,
    curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsm hY (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsm hX (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZ.mdifferentiable (by simp) _),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

/-- A local isometry preserves vanishing of the Levi-Civita curvature tensor pointwise. -/
public theorem IsLocalIsometry.curvatureTensor_eq_zero_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) :
    g.leviCivitaConnection.curvatureTensor x = 0 ↔
      g'.leviCivitaConnection.curvatureTensor (f x) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u' v' w'; have hsurj := (hf.isInvertible_mfderiv x).bijective.2
    obtain ⟨u, rfl⟩ := hsurj u'; obtain ⟨v, rfl⟩ := hsurj v'; obtain ⟨w, rfl⟩ := hsurj w'
    rw [← IsLocalIsometry.mfderiv_curvatureTensor hf, h]; simp
  · ext u v w
    exact (hf.isInvertible_mfderiv x).injective <| by
      rw [IsLocalIsometry.mfderiv_curvatureTensor hf, h]; simp

/-- Vanishing of the Levi-Civita curvature tensor is preserved by restriction to an open subset. -/
public theorem curvatureTensor_restrictOpenTangentSpace_eq_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U) :
    (g.restrictOpenTangentSpace U).leviCivitaConnection.curvatureTensor x = 0 ↔
      g.leviCivitaConnection.curvatureTensor x = 0 :=
  IsLocalIsometry.curvatureTensor_eq_zero_iff (g.isLocalIsometry_subtype_val U) x

/-- A constant nondegenerate symmetric metric on a finite-dimensional real inner-product space
has identically vanishing Levi-Civita curvature tensor. -/
public theorem curvatureTensor_constNondegenerateMetric_eq_zero
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : G →L[ℝ] G →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) (y : G) :
    (constNondegenerateMetric B hsymm hnd).leviCivitaConnection.curvatureTensor y = 0 := by
  let g0 := constNondegenerateMetric B hsymm hnd
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, G) G
  have hlev {Y : Π z : G, TangentSpace 𝓘(ℝ, G) z} {z : G} (hY : MDiffAt (T% Y) z) (v) :=
    leviCivitaConnection_constNondegenerateMetric_apply B hsymm hnd hY v
  rw [← (g0.leviCivitaConnection.eq_curvatureTensor_iff y (cov0.curvatureTensor y)).2
      fun X Y Z hX hY hZ ↦ by
    have hfun {W : Π z : G, TangentSpace 𝓘(ℝ, G) z} :
        (fun z ↦ g0.leviCivitaConnection Z z (W z)) = fun z ↦ cov0 Z z (W z) :=
      funext fun z ↦ hlev (hZ.mdifferentiable (by simp) z) (W z)
    rw [cov0.curvatureTensor_apply y hX hY hZ, curvatureOperator_apply, curvatureOperator_apply,
      hfun, hfun, hlev ((cov0.contMDiff_apply hY (by simpa using hZ)).mdifferentiable (by simp) y),
      hlev ((cov0.contMDiff_apply hX (by simpa using hZ)).mdifferentiable (by simp) y),
      hlev (hZ.mdifferentiable (by simp) y)], curvatureTensor_leviCivitaConnection_model_space]

/-- If an open neighborhood `U` of `x` admits a local isometry into an open subset of a constant
pseudo-Euclidean space `(G, B)`, then the Levi-Civita curvature tensor of `g` vanishes at `x`. -/
public theorem curvatureTensor_eq_zero_of_isLocalIsometry_constNondegenerateMetric
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : G →L[ℝ] G →L[ℝ] ℝ} {hsymm : B.toBilinForm.IsSymm}
    {hnd : B.toBilinForm.Nondegenerate} {U : Opens M} {V : Opens G} {f : U → V}
    (hf : (g.restrictOpenTangentSpace U).IsLocalIsometry
      ((constNondegenerateMetric B hsymm hnd).restrictOpenTangentSpace V) f)
    {x : M} (hxU : x ∈ U) :
    g.leviCivitaConnection.curvatureTensor x = 0 :=
  (curvatureTensor_restrictOpenTangentSpace_eq_zero_iff g U ⟨x, hxU⟩).1 <|
    (IsLocalIsometry.curvatureTensor_eq_zero_iff
      (((constNondegenerateMetric B hsymm hnd).isLocalIsometry_subtype_val V).comp hf)
      ⟨x, hxU⟩).2
      (curvatureTensor_constNondegenerateMetric_eq_zero B hsymm hnd _)

end CurvatureIsometry

/-! ### 2. Coordinate and Model-Space Local Flat Coordinates -/

section ModelSpaceCoord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def flatCoordField (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (p : E × E × (E →L[ℝ] E)) : E →L[ℝ] E × (E →L[ℝ] E) :=
  p.2.2.prod (ContinuousLinearMap.compL ℝ E E E p.2.2 ∘L Γ p.1)

private lemma isFrobeniusIntegrableAt_flatCoordField
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {W : Set E} (hW : IsOpen W) (hΓW : ContDiffOn ℝ ∞ Γ W)
    (hcomm : ∀ z u v : E, Γ z u v = Γ z v u) {y : E} (hy : y ∈ W) (q : E × (E →L[ℝ] E))
    (hcurv : ∀ a c w : E, fderiv ℝ Γ y a c w - fderiv ℝ Γ y c a w +
        Γ y a (Γ y c w) - Γ y c (Γ y a w) = 0) :
    IsFrobeniusIntegrableAt (flatCoordField Γ) (y, q) := by
  let B := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E) ∘L flatCoordField Γ (y, q)
  obtain ⟨φ, hφ, hφy, hDφ, hD2φ⟩ := exists_contDiff_apply_eq_fderiv_eq_fderiv_fderiv_eq y q.1 q.2 B
    fun u v ↦ congrArg q.2 (hcomm y u v)
  refine isFrobeniusIntegrableAt_of_fderiv_apply_snd_comm (fun _ _ ↦ rfl)
    (fun p u v ↦ congrArg p.2.2 (hcomm p.1 u v)) (hφ.contDiffAt.of_le (by simp)) hφy hDφ
    (fun u v ↦ by simp [hD2φ, B]) fun u v w ↦ ?_
  have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) y := ((hφ.contDiffAt.of_le (by simp) :
    ContDiffAt ℝ 2 φ y).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hΓ_diff := (hΓW.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hderiv c d : fderiv ℝ (fun z ↦ (flatCoordField Γ (z, φ z, fderiv ℝ φ z) u).2 c) y d =
      q.2 (fderiv ℝ Γ y d c u) + q.2 (Γ y d (Γ y c u)) := by
    have hp := congrArg (fun L : E →L[ℝ] E ↦ L d) <| fderiv_clm_apply hDφ_diff
      ((hΓ_diff.clm_apply (differentiableAt_const c)).clm_apply (differentiableAt_const u))
    rw [show (fun z ↦ (flatCoordField Γ (z, φ z, fderiv ℝ φ z) u).2 c) =
        fun z ↦ fderiv ℝ φ z (Γ z c u) from funext fun z ↦ congrArg (fderiv ℝ φ z) (hcomm z u c),
      hp]; simp [hDφ, hD2φ y, fderiv_clm_apply_const_apply₂ hΓ_diff]; rfl
  rw [hderiv v w, hderiv w v, ← sub_eq_zero, ← map_add, ← map_add, ← map_sub,
    show fderiv ℝ Γ y w v u + Γ y w (Γ y v u) - (fderiv ℝ Γ y v w u + Γ y v (Γ y w u)) = 0 by
      rw [← hcurv w v u]; abel, map_zero]

end ModelSpaceCoord

section ModelSpaceFlatCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma metric_defect_eq_zero_along_ray
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set E} (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    (hsymm : ∀ y ∈ W, (G y).toBilinForm.IsSymm) (hnd : ∀ y ∈ W, (G y).toBilinForm.Nondegenerate)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L₀ : E ≃L[ℝ] F) {x₀ y : E} {δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ Metric.ball x₀ δ) (hballW : ∀ w ∈ Metric.ball x₀ δ, w ∈ W) {A : E → E →L[ℝ] E}
    (hA₀ : A x₀ = ContinuousLinearMap.id ℝ E) (hL₀ : ∀ u v : E, B (L₀ u) (L₀ v) = G x₀ u v)
    (hDA : ∀ w ∈ Metric.ball x₀ δ,
      HasFDerivAt A (ContinuousLinearMap.compL ℝ E E E (A w) ∘L christoffelSecondKind G w) w)
    (u v : E) : B (L₀ (A y u)) (L₀ (A y v)) = G y u v := by
  set Γ := christoffelSecondKind G; set z : E := y - x₀
  let b := finBasis ℝ E; let n := Module.finrank ℝ E
  have hΓW := contDiffOn_christoffelSecondKind (m := ∞) (n := ∞) hW hG (by simp) hnd
  have hseg t (ht : t ∈ Icc (0 : ℝ) 1) :=
    (convex_ball x₀ δ).add_smul_sub_mem (Metric.mem_ball_self hδ) hy ht
  let d (t : ℝ) (ij : Fin n × Fin n) : ℝ :=
    B (L₀ (A (x₀ + t • z) (b ij.1))) (L₀ (A (x₀ + t • z) (b ij.2))) -
      G (x₀ + t • z) (b ij.1) (b ij.2)
  let d' (t : ℝ) (ij : Fin n × Fin n) : ℝ :=
    ∑ k, b.repr (Γ (x₀ + t • z) z (b ij.1)) k * d t (k, ij.2) +
      ∑ k, b.repr (Γ (x₀ + t • z) z (b ij.2)) k * d t (ij.1, k)
  have hd_deriv t (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt d (d' t) t := by
    refine hasDerivAt_pi.2 fun ij ↦ ?_; have hbt := hballW _ (hseg t ht)
    have hray : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x₀
    have hAt w : HasDerivAt (fun s ↦ L₀ (A (x₀ + s • z) w))
        (L₀ (A (x₀ + t • z) (Γ (x₀ + t • z) z w))) t :=
      (L₀.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (((ContinuousLinearMap.apply ℝ E
        w).hasFDerivAt.comp_hasDerivAt t ((hDA _ (hseg t ht)).comp_hasDerivAt t
        hray)).congr_deriv rfl)).congr_deriv rfl
    have hGd := (hG.contDiffAt (hW.mem_nhds hbt)).differentiableAt (by simp)
    refine ((ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ ↦ hAt (b ij.1))
      (fun _ ↦ hAt (b ij.2))).sub ((((hGd.clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)).hasFDerivAt.comp_hasDerivAt t hray).congr_deriv
        (fderiv_clm_apply_const_apply₂ hGd _ _ z))).congr_deriv ?_
    rw [fderiv_apply_eq_christoffelSecondKind_add (eventually_of_mem (hW.mem_nhds hbt) hsymm)
      (hnd _ hbt) z (b ij.1) (b ij.2)]
    conv_lhs =>
      rw [← b.sum_repr (Γ (x₀ + t • z) z (b ij.1)), ← b.sum_repr (Γ (x₀ + t • z) z (b ij.2))]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp only [d', d, mul_sub, Finset.sum_sub_distrib]; ring
  let γ (t : ℝ) : ℝ := ∑ i, ∑ k, |b.repr (Γ (x₀ + t • z) z (b i)) k|
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn <| continuousOn_finsetSum _
    fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦ (continuousOn_pi.1
      (b.equivFunL.continuous.comp_continuousOn (((hΓW.continuousOn.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
        fun t ht ↦ hballW _ (hseg t ht)).clm_apply continuousOn_const).clm_apply
        continuousOn_const)) k).abs
  have hbound t (ht : t ∈ Ico (0 : ℝ) 1) : ‖d' t‖ ≤ (2 * max K 0) * ‖d t‖ := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun ij ↦ (abs_add_le _ _).trans ?_
    have hs i₀ (f : _ → _ × _) : |∑ k, b.repr (Γ (x₀ + t • z) z (b i₀)) k * d t (f k)| ≤
        max K 0 * ‖d t‖ := (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simp_rw [abs_mul]; refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (d t) (f k)) (abs_nonneg _)).trans ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun i ↦
        ∑ k, |b.repr (Γ (x₀ + t • z) z (b i)) k|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          abs_nonneg _) (Finset.mem_univ i₀)).trans <| (le_abs_self (γ t)).trans ((hK t
          (Ico_subset_Icc_self ht)).trans (le_max_left K 0))) (norm_nonneg _)
    linarith [hs ij.1 (fun k ↦ (k, ij.2)), hs ij.2 (fun k ↦ (ij.1, k))]
  have hd1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht ↦ (hd_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (funext fun ij ↦ by simp [d, hA₀, sub_eq_zero.2 (hL₀ _ _)]) hbound 1
    (right_mem_Icc.2 zero_le_one)
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    show ∀ i j, B (L₀ (A y (b i))) (L₀ (A y (b j))) = G y (b i) (b j) from fun i j ↦ by
      simpa [d, z, sub_eq_zero] using congrFun hd1 (i, j)]

private lemma exists_openPartialHomeomorph_isometry_coord
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set E} (hW : IsOpen W) {x₀ : E} (hx₀ : x₀ ∈ W)
    (hG : ContDiffOn ℝ ∞ G W) (hsymm : ∀ y ∈ W, (G y).toBilinForm.IsSymm)
    (hnd : ∀ y ∈ W, (G y).toBilinForm.Nondegenerate)
    (hcurv : ∀ᶠ y in 𝓝 x₀, ∀ a c w : E,
      fderiv ℝ (christoffelSecondKind G) y a c w - fderiv ℝ (christoffelSecondKind G) y c a w +
        christoffelSecondKind G y a (christoffelSecondKind G y c w) -
        christoffelSecondKind G y c (christoffelSecondKind G y a w) = 0)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L₀ : E ≃L[ℝ] F) (hL₀ : ∀ u v : E, B (L₀ u) (L₀ v) = G x₀ u v) :
    ∃ (Φ : OpenPartialHomeomorph E F) (r : ℝ),
      0 < r ∧ x₀ ∈ Φ.source ∧ Φ.source ⊆ W ∧ Φ x₀ = 0 ∧ Φ.target = Metric.ball (0 : F) r ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ y ∈ Φ.source, ∀ u v : E, B (fderiv ℝ Φ y u) (fderiv ℝ Φ y v) = G y u v := by
  let Γ₀ := christoffelSecondKind G
  let Γ : E → E →L[ℝ] E →L[ℝ] E := fun z ↦ (2⁻¹ : ℝ) • (Γ₀ z + (Γ₀ z).flip)
  have hΓ_eq z (hz : z ∈ W) : Γ z = Γ₀ z := by
    ext u v; have hc := christoffelSecondKind_comm (eventually_of_mem (hW.mem_nhds hz) hsymm) u v
    simp only [Γ, add_apply, smul_apply, ContinuousLinearMap.flip_apply, Γ₀, ← hc, ← two_smul ℝ]
    rw [smul_smul]; norm_num
  have hΓW := (contDiffOn_christoffelSecondKind (m := ∞) (n := ∞) hW hG (by simp) hnd).congr hΓ_eq
  have hfW : ContDiffOn ℝ ∞ (flatCoordField Γ) (W ×ˢ univ) := contDiffOn_clm_apply.2 fun _ ↦
    ((contDiff_snd.snd).contDiffOn.clm_apply contDiffOn_const).prodMk <| contDiffOn_clm_apply.2
      fun _ ↦ (contDiff_snd.snd).contDiffOn.clm_apply (((hΓW.comp contDiff_fst.contDiffOn
        (fun _ hp ↦ hp.1 : MapsTo Prod.fst (W ×ˢ univ) W)).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const)
  have hcurvΓ : ∀ᶠ y in 𝓝 x₀, y ∈ W ∧ ∀ a c w : E,
      fderiv ℝ Γ y a c w - fderiv ℝ Γ y c a w + Γ y a (Γ y c w) - Γ y c (Γ y a w) = 0 :=
    ((eventually_mem_set.2 (hW.mem_nhds hx₀)).and hcurv).mono fun y ⟨hyW, hyc⟩ ↦
      ⟨hyW, fun a c w ↦ by
        rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hW.mem_nhds hyW) hΓ_eq),
          hΓ_eq y hyW]
        exact hyc a c w⟩
  have hint : ∀ᶠ p in 𝓝 (x₀, (0, ContinuousLinearMap.id ℝ E)),
      IsFrobeniusIntegrableAt (flatCoordField Γ) p := by
    refine ((continuousAt_fst (p := (x₀, (0, ContinuousLinearMap.id ℝ E)))).tendsto.eventually
      hcurvΓ).mono fun p hp ↦ isFrobeniusIntegrableAt_flatCoordField hW hΓW
        (fun z u v ↦ by
          simp only [Γ, smul_apply, add_apply, ContinuousLinearMap.flip_apply]
          rw [add_comm]) hp.1 p.2 hp.2
  obtain ⟨s, Ufam, hUfam, hx₀Ufam, hssmooth, hs₀, -, hssol⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := ⊤) (hfW.of_le (by simp))
      (prod_mem_nhds (hW.mem_nhds hx₀) univ_mem) hint
  let σ : E → E × (E →L[ℝ] E) := fun y ↦ s (y, (0, ContinuousLinearMap.id ℝ E))
  let U : Set E := (fun y ↦ (y, (0, ContinuousLinearMap.id ℝ E))) ⁻¹' Ufam
  have hUopen : IsOpen U := hUfam.preimage (continuous_id.prodMk continuous_const)
  let Ψ : E → F := fun y ↦ L₀ (σ y).1; let A : E → E →L[ℝ] E := fun y ↦ (σ y).2
  have hA₀ : A x₀ = ContinuousLinearMap.id ℝ E := congrArg Prod.snd hs₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 (hUopen.mem_nhds hx₀Ufam)).and (eventually_mem_set.2 (hW.mem_nhds hx₀)))
  have hDA y (hy : y ∈ Metric.ball x₀ δ) :
      HasFDerivAt A (ContinuousLinearMap.compL ℝ E E E (A y) ∘L Γ₀ y) y := by
    convert (hssol (y, _) (hball y hy).1).snd using 1
    ext u v; change A y (Γ₀ y u v) = A y (Γ y u v); rw [hΓ_eq y (hball y hy).2]
  have hDΨ y (hy : y ∈ Metric.ball x₀ δ) : HasFDerivAt Ψ (L₀.toContinuousLinearMap ∘L A y) y :=
    L₀.toContinuousLinearMap.hasFDerivAt.comp y
      (by simpa [A, σ, flatCoordField] using (hssol (y, _) (hball y hy).1).fst)
  have hΨU : ContDiffOn ℝ ∞ Ψ U := L₀.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn
    ((hssmooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hy ↦ hy).of_le (by simp)))
  have hΨ₀ : Ψ x₀ = 0 := by change L₀ (s _).1 = 0; rw [hs₀]; simp
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU₁, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (hΨU.mono inter_subset_left) (hUopen.inter Metric.isOpen_ball)
    ⟨hx₀Ufam, Metric.mem_ball_self hδ⟩ (by simp)
    (by rw [(hDΨ x₀ (Metric.mem_ball_self hδ)).fderiv, hA₀, ContinuousLinearMap.comp_id])
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp Θ.open_target (0 : F)
    (by rw [← hΨ₀, ← hΘ]; exact Θ.map_source hx₀Θ)
  let Φ := (Θ.symm.restrOpen (Metric.ball (0 : F) r) Metric.isOpen_ball).symm
  have hΦ_sub : Φ.source ⊆ U ∩ Metric.ball x₀ δ := inter_subset_left.trans hΘU₁
  have hΦ_tgt : Φ.target = Metric.ball (0 : F) r := inter_eq_right.mpr hrball
  have hΦΨ : (Φ : E → F) = Ψ := hΘ
  refine ⟨Φ, r, hr, ⟨hx₀Θ, by change Θ x₀ ∈ Metric.ball 0 r; rw [hΘ, hΨ₀]; simp [hr]⟩,
    fun y hy ↦ (hball y (hΦ_sub hy).2).2, by rw [hΦΨ, hΨ₀], hΦ_tgt,
    hΦΨ ▸ (hΨU.mono (hΦ_sub.trans inter_subset_left)), hΘsymm.mono (hΦ_tgt ▸ hrball),
    fun y hy u v ↦ ?_⟩
  rw [hΦΨ, (hDΨ y (hΦ_sub hy).2).fderiv]
  exact metric_defect_eq_zero_along_ray hW hG hsymm hnd B L₀ hδ (hΦ_sub hy).2
    (fun w hw ↦ (hball w hw).2) hA₀ hL₀ hDA u v

private lemma curvature_coord_eq_zero_of_chart
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {y : M} (hy : y ∈ (extChartAt I x).source)
    (hflat : g.leviCivitaConnection.curvatureTensor y = 0) (a c w : E) :
    fderiv ℝ (christoffelSecondKind (g.chartMetric x)) (extChartAt I x y) a c w -
      fderiv ℝ (christoffelSecondKind (g.chartMetric x)) (extChartAt I x y) c a w +
      christoffelSecondKind (g.chartMetric x) (extChartAt I x y) a
        (christoffelSecondKind (g.chartMetric x) (extChartAt I x y) c w) -
      christoffelSecondKind (g.chartMetric x) (extChartAt I x y) c
        (christoffelSecondKind (g.chartMetric x) (extChartAt I x y) a w) = 0 := by
  let _ : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := extChartAt I x; let tr := trivializationAt E (TangentSpace I) x
  have hbase : y ∈ tr.baseSet := by simpa [tr] using hy
  let _ : ContMDiffCovariantDerivativeOn E ∞ g.leviCivitaConnection.toFun tr.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) g.leviCivitaConnection tr.open_baseSet
  let Γm := christoffelMap (finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := tr.baseSet))
  let Γc := christoffelSecondKind (g.chartMetric x)
  have hΓ_eq z (hz : z ∈ e.source) : Γm z = (Γc (e z)).flip := by
    ext v u; have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    exact hlc.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E) hz
      (by simp [I.range_eq_univ]) v u
  have hΓc_diff : DifferentiableAt ℝ Γc (e y) :=
    ((contDiffOn_christoffelSecondKind (m := ∞) (n := ∞) (isOpen_extChartAt_target x)
      (g.contDiffOn_chartMetric x) (by simp) fun _ hz ↦ g.nondegenerate_chartMetric hz).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (e.map_source hy))).differentiableAt (by simp)
  have hfd v p q : mvfderiv I Γm y (tr.symm y v) p q = fderiv ℝ Γc (e y) v q p := by
    have hev : (fun z ↦ Γm z p q) =ᶠ[𝓝 y] (fun z ↦ Γc z q p) ∘ e :=
      eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds hy) fun z hz ↦
        congrArg (fun L : E →L[ℝ] E →L[ℝ] E ↦ L p q) (hΓ_eq z hz)
    have hΓm_diff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γm y :=
      ((contMDiffOn_christoffelMap (n := ∞) (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := tr.baseSet))).contMDiffAt
          (tr.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
    have heval : mvfderiv I (fun z ↦ Γm z p q) y (tr.symm y v) =
        mvfderiv I Γm y (tr.symm y v) p q := by
      let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
      let evalpq : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
        (ContinuousLinearMap.apply ℝ E q).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) p)
      have hL : HasMFDerivAt I 𝓘(ℝ, E) (fun z ↦ Γm z p q) y
          (evalpq.comp (mfderiv I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γm y)) :=
        evalpq.hasMFDerivAt.comp y hΓm_diff.hasMFDerivAt
      rw [mvfderiv, mvfderiv, hL.mfderiv]; rfl
    have hφ : mvfderiv I e y (tr.symm y v) = v := by
      rw [mvfderiv_apply_eq_mfderiv_apply,
        ← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [e] using hy),
        ← tr.symmL_apply (R := ℝ) hbase]; exact tr.continuousLinearMapAt_symmL hbase v
    rw [← heval, hev.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt (I := I)
      ((hΓc_diff.clm_apply (differentiableAt_const q)).clm_apply (differentiableAt_const p))
      (mdifferentiableAt_extChartAt (I := I) (by simpa [e] using hy)) (tr.symm y v),
      hφ, fderiv_clm_apply_const_apply₂ hΓc_diff]
  have hcurv := g.leviCivitaConnection.curvatureTensor_symm_trivializationAt
    (finBasis ℝ E) x hy a c w
  rw [hflat] at hcurv
  have hcoord := congrArg (tr.continuousLinearMapAt ℝ y) (show tr.symmL ℝ y (mvfderiv I Γm y
      (tr.symm y a) w c - mvfderiv I Γm y (tr.symm y c) w a + Γm y (Γm y w c) a -
      Γm y (Γm y w a) c) = (0 : TangentSpace I y) by
    rw [tr.symmL_apply (R := ℝ) hbase]; exact hcurv.symm.trans (by simp))
  rw [tr.continuousLinearMapAt_symmL hbase, map_zero, hfd a w c, hfd c w a, hΓ_eq y hy] at hcoord
  simpa [e] using hcoord

/-- **Model-space local flat coordinates (Darboux--Cartan theorem)**: if the Levi-Civita curvature
tensor of a smooth nondegenerate metric `g` on `E` vanishes on a neighborhood of `x₀` and
`L₀ : E ≃L[ℝ] F` identifies `g x₀` with a constant continuous bilinear form `B` (automatically
symmetric and nondegenerate via `L₀`), then there exist a smooth open partial homeomorphism `Φ`
onto an open ball `Metric.ball 0 r` in `F` with `Φ x₀ = 0` and `B (DΦ_y u) (DΦ_y v) = g_y(u, v)`
on `Φ.source`. -/
public theorem exists_openPartialHomeomorph_isometry_model_space
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E))
    {B : F →L[ℝ] F →L[ℝ] ℝ}
    {x₀ : E} (hflat : ∀ᶠ y in 𝓝 x₀, g.leviCivitaConnection.curvatureTensor y = 0)
    (L₀ : E ≃L[ℝ] F) (hL₀ : ∀ u v : E, B (L₀ u) (L₀ v) = g x₀ u v) :
    ∃ (Φ : OpenPartialHomeomorph E F) (r : ℝ),
      0 < r ∧ x₀ ∈ Φ.source ∧ Φ x₀ = 0 ∧ Φ.target = Metric.ball (0 : F) r ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ y ∈ Φ.source, ∀ u v : E, B (fderiv ℝ Φ y u) (fderiv ℝ Φ y v) = g y u v := by
  have hcm_eq (z u v : E) : g.chartMetric x₀ z u v = g z u v := by
    have hsym (w : E) : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm z w = w := by
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ) (by simp),
        TangentBundle.symmL_model_space]; rfl
    exact (g.chartMetric_extChartAt_apply (by simp) u v).trans (by simp [hsym])
  have htgt : (extChartAt 𝓘(ℝ, E) x₀).target = univ := by simp
  obtain ⟨Φ, r, hr, hx₀Φ, -, hΦ0, hΦtgt, hΦsm, hΦsymm, hiso⟩ :=
    exists_openPartialHomeomorph_isometry_coord isOpen_univ (mem_univ x₀)
      (htgt ▸ g.contDiffOn_chartMetric x₀)
      (fun y _ ↦ ⟨fun u v ↦ (g.isSymm_chartMetric (htgt.symm ▸ mem_univ y)).eq u v⟩)
      (fun y _ ↦ g.nondegenerate_chartMetric (htgt.symm ▸ mem_univ y))
      (hflat.mono fun y hy a c w ↦ curvature_coord_eq_zero_of_chart g x₀ (by simp) hy a c w)
      B L₀ (fun u v ↦ (hL₀ u v).trans (hcm_eq x₀ u v).symm)
  exact ⟨Φ, r, hr, hx₀Φ, hΦ0, hΦtgt, hΦsm, hΦsymm,
    fun y hy u v ↦ (hiso y hy u v).trans (hcm_eq y u v)⟩

end ModelSpaceFlatCoordinates

/-! ### 3. Manifold-Level Local Flat Coordinates -/

section ManifoldFlatCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Manifold-level local flat coordinates theorem**: around any point `x` of a boundaryless
Hausdorff smooth manifold where the Levi-Civita curvature tensor of `g` vanishes on a
neighborhood, any linear isomorphism `L₀ : TangentSpace I x ≃L[ℝ] F` matching `g x` with a constant
symmetric nondegenerate bilinear form `B` extends to a local diffeomorphism `Φ` onto an open ball
`Metric.ball 0 r` in `F` which is a local isometry for the restricted metrics. -/
public theorem exists_diffeomorph_ball_constNondegenerateMetric_of_curvatureTensor_eq_zero
    [I.Boundaryless] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    {x : M} (hflat : ∀ᶠ y in 𝓝 x, g.leviCivitaConnection.curvatureTensor y = 0)
    (L₀ : TangentSpace I x ≃L[ℝ] F) (hL₀ : ∀ u v : TangentSpace I x, B (L₀ u) (L₀ v) = g x u v) :
    ∃ (U : Opens M) (hxU : x ∈ U) (r : ℝ),
      0 < r ∧
      ∃ Φ : U ≃ₘ⟮I, 𝓘(ℝ, F)⟯ (⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩ : Opens F),
        (Φ ⟨x, hxU⟩ : F) = 0 ∧
        (g.restrictOpenTangentSpace U).IsLocalIsometry
          ((constNondegenerateMetric B hsymm hnd).restrictOpenTangentSpace
            ⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩) Φ := by
  let e := extChartAt I x; let tr := trivializationAt E (TangentSpace I) x
  have hx_src : x ∈ e.source := mem_extChartAt_source x
  have hx_base : x ∈ tr.baseSet := by simp [tr]
  let L_chart : E ≃L[ℝ] F := (tr.continuousLinearEquivAt ℝ x hx_base).symm.trans L₀
  obtain ⟨Θ, r, hr, hexΘ, hΘsub, hΘ0, hΘtgt, hΘsm, hΘsymm, hΘiso⟩ :=
    exists_openPartialHomeomorph_isometry_coord (isOpen_extChartAt_target x) (e.map_source hx_src)
      (g.contDiffOn_chartMetric x) (fun _ hz ↦ ⟨fun u v ↦ (g.isSymm_chartMetric hz).eq u v⟩)
      (fun _ hz ↦ g.nondegenerate_chartMetric hz) (by
        have hc := (continuousOn_extChartAt_symm x).continuousAt
          ((isOpen_extChartAt_target x).mem_nhds (e.map_source hx_src))
        have hf' : ∀ᶠ y in 𝓝 (e.symm (e x)), y ∈ e.source ∧
            g.leviCivitaConnection.curvatureTensor y = 0 := by
          rw [e.left_inv hx_src]
          exact (eventually_mem_set.2 ((isOpen_extChartAt_source x).mem_nhds hx_src)).and hflat
        filter_upwards [hc.eventually hf', (isOpen_extChartAt_target x).mem_nhds
          (e.map_source hx_src)] with z ⟨hzs, hzf⟩ hzt a c w
        have h0 := curvature_coord_eq_zero_of_chart g x hzs hzf a c w
        change _ = 0 at h0; rwa [e.right_inv hzt] at h0) B L_chart fun u v ↦ by
      change B (L₀ ((tr.continuousLinearEquivAt ℝ x hx_base).symm u))
        (L₀ ((tr.continuousLinearEquivAt ℝ x hx_base).symm v)) = g.chartMetric x (e x) u v
      rw [hL₀, g.chartMetric_extChartAt_apply hx_src]
      simp only [Trivialization.continuousLinearEquivAt_symm_apply]; rfl
  let U : Opens M := ⟨e.source ∩ e ⁻¹' Θ.source, isOpen_extChartAt_preimage' x Θ.open_source⟩
  let Vball : Opens F := ⟨Metric.ball (0 : F) r, Metric.isOpen_ball⟩
  have hdΘ := contMDiffOn_iff_contDiffOn.2 hΘsm; have hdΘs := contMDiffOn_iff_contDiffOn.2 hΘsymm
  let Φ : U ≃ₘ⟮I, 𝓘(ℝ, F)⟯ Vball :=
    { toFun := fun y ↦ ⟨Θ (e y.1), by
        change Θ (e y.1) ∈ Metric.ball (0 : F) r; rw [← hΘtgt]; exact Θ.map_source y.2.2⟩
      invFun := fun w ↦ have hz := Θ.map_target (hΘtgt ▸ w.2)
        ⟨e.symm (Θ.symm w.1), e.map_target (hΘsub hz), by
          change e (e.symm (Θ.symm w.1)) ∈ Θ.source; rwa [e.right_inv (hΘsub hz)]⟩
      left_inv := fun y ↦ Subtype.ext <| by
        change e.symm (Θ.symm (Θ (e y.1))) = y.1; rw [Θ.left_inv y.2.2, e.left_inv y.2.1]
      right_inv := fun w ↦ Subtype.ext <| by
        have hw : w.1 ∈ Θ.target := hΘtgt ▸ w.2; change Θ (e (e.symm (Θ.symm w.1))) = w.1
        rw [e.right_inv (hΘsub (Θ.map_target hw)), Θ.right_inv hw]
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff Vball _).1 fun y ↦ by
        change ContMDiffAt I 𝓘(ℝ, F) ∞ (fun z : U ↦ Θ (e z.1)) y
        exact (hdΘ.contMDiffAt (Θ.open_source.mem_nhds y.2.2)).comp y
          (((contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).contMDiffAt
            ((chartAt H x).open_source.mem_nhds (by simpa [e, extChartAt_source] using y.2.1))).comp
            y (contMDiff_subtype_val y))
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 fun w ↦ by
        change ContMDiffAt 𝓘(ℝ, F) I ∞ (fun v : Vball ↦ e.symm (Θ.symm v.1)) w
        have hw : w.1 ∈ Θ.target := hΘtgt ▸ w.2
        exact ((contMDiffOn_extChartAt_symm (I := I) x).contMDiffAt ((isOpen_extChartAt_target
          x).mem_nhds (hΘsub (Θ.map_target hw)))).comp w
          ((hdΘs.contMDiffAt (Θ.open_target.mem_nhds hw)).comp w (contMDiff_subtype_val w)) }
  refine ⟨U, ⟨hx_src, hexΘ⟩, r, hr, Φ, hΘ0, Φ.contMDiff,
    fun y ↦ Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) y, fun y u v ↦ ?_⟩
  have hmf (q : TangentSpace I y) :
      tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (Φ y) (mfderiv I 𝓘(ℝ, F) Φ y q) =
        fderiv ℝ Θ (e y.1) (mvfderiv I e y.1 (tangentSpaceOpenEquiv (I := I) y q)) := by
    have hsub := (contMDiff_subtype_val (I := I) (U := U) (n := ∞) y).mdifferentiableAt (by simp)
    have he := mdifferentiableAt_extChartAt (I := I) (by simpa [e] using y.2.1)
    have h1 : mfderiv I 𝓘(ℝ, F) ((Subtype.val : Vball → F) ∘ Φ) y q =
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (Φ y) (mfderiv I 𝓘(ℝ, F) Φ y q) := by
      rw [mfderiv_comp y ((contMDiff_subtype_val (I := 𝓘(ℝ, F)) (U := Vball) (n := ∞)
        (Φ y)).mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, mfderiv_subtype_val]; rfl
    rw [← h1, show (Subtype.val : Vball → F) ∘ Φ = Θ ∘ e ∘ (Subtype.val : U → M) from rfl,
      mfderiv_comp y ((hdΘ.contMDiffAt (Θ.open_source.mem_nhds y.2.2)).mdifferentiableAt (by simp))
        (he.comp y hsub), ContinuousLinearMap.comp_apply, mfderiv_comp y he hsub,
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val, mfderiv_eq_fderiv]; rfl
  have htr (q : TangentSpace I y) : tr.symm y.1 (mvfderiv I e y.1
      (tangentSpaceOpenEquiv (I := I) y q)) = tangentSpaceOpenEquiv (I := I) y q := by
    have hb : y.1 ∈ tr.baseSet := by simpa [tr, e] using y.2.1
    rw [mvfderiv_apply_eq_mfderiv_apply, show (mfderiv I 𝓘(ℝ, E) e y.1 _ : E) =
      tr.continuousLinearMapAt ℝ y.1 _ from by dsimp only [e]; rw [
        TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [e] using y.2.1)]; rfl,
      ← tr.symmL_apply (R := ℝ) hb, tr.symmL_continuousLinearMapAt hb]
  rw [restrictOpenTangentSpace_apply, restrictOpenTangentSpace_apply]
  change B (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (Φ y) (mfderiv I 𝓘(ℝ, F) Φ y u))
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (Φ y) (mfderiv I 𝓘(ℝ, F) Φ y v)) =
    g y.1 (tangentSpaceOpenEquiv (I := I) y u) (tangentSpaceOpenEquiv (I := I) y v)
  rw [hmf u, hmf v, hΘiso (e y.1) y.2.2, g.chartMetric_extChartAt_apply y.2.1, htr u, htr v]

end ManifoldFlatCoordinates

/-! ### 4. General-Signature Pseudo-Orthonormal Frames and Flat Coordinates -/

section SignatureFlatCoordinates

/-- Standard signature-`(p, q)` symmetric nondegenerate continuous bilinear form on
`EuclideanSpace ℝ (Fin (p + q))`, with `+1` on the first `p` coordinates and `-1` on the last `q`
coordinates. -/
public def signatureBilinCLM (p q : ℕ) :
    EuclideanSpace ℝ (Fin (p + q)) →L[ℝ] EuclideanSpace ℝ (Fin (p + q)) →L[ℝ] ℝ :=
  ∑ i : Fin (p + q), (if i.val < p then (1 : ℝ) else -1) •
    ((EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i))

/-- Pointwise evaluation formula for `signatureBilinCLM p q`. -/
@[simp, grind =]
public theorem signatureBilinCLM_apply (p q : ℕ)
    (u v : EuclideanSpace ℝ (Fin (p + q))) :
    signatureBilinCLM p q u v =
      ∑ i : Fin (p + q), (if i.val < p then (1 : ℝ) else -1) * u i * v i := by
  simp only [signatureBilinCLM, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
    mul_assoc]

/-- The standard signature-`(p, q)` bilinear form `signatureBilinCLM p q` is symmetric. -/
public theorem signatureBilinCLM_isSymm (p q : ℕ) :
    (signatureBilinCLM p q).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, signatureBilinCLM_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring⟩

/-- The standard signature-`(p, q)` bilinear form `signatureBilinCLM p q` is nondegenerate. -/
public theorem signatureBilinCLM_nondegenerate (p q : ℕ) :
    (signatureBilinCLM p q).toBilinForm.Nondegenerate := by
  have hleft : ∀ u : EuclideanSpace ℝ (Fin (p + q)),
      (∀ v, (signatureBilinCLM p q).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    ext i
    have hi := hu (EuclideanSpace.basisFun (Fin (p + q)) ℝ i)
    simp only [ContinuousLinearMap.toBilinForm_apply, signatureBilinCLM_apply] at hi
    have hsum : (∑ j : Fin (p + q),
        (if j.val < p then (1 : ℝ) else -1) * u j *
          (EuclideanSpace.basisFun (Fin (p + q)) ℝ i) j) =
        (if i.val < p then (1 : ℝ) else -1) * u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [EuclideanSpace.basisFun_apply, hji]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem
    rw [hsum] at hi
    have hcoeff : (if i.val < p then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    exact (mul_eq_zero.mp hi).resolve_left hcoeff
  refine ⟨hleft, fun u hu ↦ hleft u fun v ↦ ?_⟩
  rw [(signatureBilinCLM_isSymm p q).eq]
  exact hu v

/-- **General-signature pseudo-orthonormal frame**: at any point `x` of a smooth manifold modeled
on `E` of dimension `p + q` where a nondegenerate metric `g` has signature `(p, q)`, there exists a
continuous linear equivalence `L₀ : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ (Fin (p + q))`
pulling `signatureBilinCLM p q` back to `g x`. -/
public theorem exists_pseudoOrthonormalFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (hdim : Module.finrank ℝ E = p + q) {x : M} (hx : g.signature x = (p, q)) :
    ∃ L₀ : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ (Fin (p + q)),
      ∀ u v : TangentSpace I x, signatureBilinCLM p q (L₀ u) (L₀ v) = g x u v := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = p + q :=
    (TauCeti.finrank_tangentSpace (I := I) (M := M) (x := x)).trans hdim
  let B := (g x).toBilinForm
  obtain ⟨b₀, hb₀⟩ := B.exists_orthogonal_basis ⟨fun u v ↦ g.apply_comm x u v⟩
  let b := b₀.reindex (finCongr hdimT)
  have hb : B.iIsOrtho b := LinearMap.BilinForm.iIsOrtho_def.2 fun i j hij ↦ by
    simp only [b, Basis.coe_reindex, Function.comp_apply]
    exact LinearMap.isOrthoᵢ_def.1 hb₀ _ _ fun h ↦ hij ((finCongr hdimT).symm.injective h)
  have hb_ne i : g x (b i) (b i) ≠ 0 := fun h0 ↦ b.ne_zero i <| (g.nondegenerate x).1 (b i) fun v ↦
    by rw [← b.sum_repr v, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
       rw [map_smul, smul_eq_mul]; by_cases h : i = j
       · subst h; rw [show B (b i) (b i) = g x (b i) (b i) from rfl, h0, mul_zero]
       · rw [LinearMap.BilinForm.iIsOrtho_def.1 hb i j h, mul_zero]
  have hsub (s : Finset (Fin (p + q))) : B.iIsOrtho (fun i : s ↦ b i.1) :=
    LinearMap.BilinForm.iIsOrtho_def.2 fun i j h ↦
      LinearMap.BilinForm.iIsOrtho_def.1 hb i.1 j.1 (Subtype.coe_ne_coe.2 h)
  let Sneg : Finset (Fin (p + q)) := Finset.univ.filter fun i ↦ g x (b i) (b i) < 0
  have hq_sig : sigNeg B.toQuadraticMap = q := by rw [← signature_snd g x, hx]
  have hp_sig : sigPos B.toQuadraticMap = p := by rw [← signature_fst g x, hx]
  have hneg_le : Sneg.card ≤ q :=
    calc Sneg.card = Fintype.card Sneg := (Fintype.card_coe _).symm
      _ ≤ sigNeg B.toQuadraticMap :=
        B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (hsub _) fun i ↦ (Finset.mem_filter.1 i.2).2
      _ = q := hq_sig
  have hpos_le : (Finset.univ \ Sneg).card ≤ p :=
    calc (Finset.univ \ Sneg).card = Fintype.card (Finset.univ \ Sneg : Finset (Fin (p + q))) :=
          (Fintype.card_coe _).symm
      _ ≤ sigPos B.toQuadraticMap :=
        B.card_le_sigPos_toQuadraticMap_of_iIsOrtho (hsub _) fun i ↦ lt_of_le_of_ne (not_lt.1
          fun h ↦ (Finset.mem_sdiff.1 i.2).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          (hb_ne i.1).symm
      _ = p := hp_sig
  have hcard_split := Finset.card_sdiff_add_card_inter Finset.univ Sneg
  simp only [Finset.univ_inter, Finset.card_fin] at hcard_split
  have hneg_eq : Sneg.card = q := by omega
  have hpos_eq : (Finset.univ \ Sneg).card = p := by omega
  have hpos_coe : Fintype.card (Finset.univ \ Sneg : Finset (Fin (p + q))) = p := by
    rw [Fintype.card_coe]; exact hpos_eq
  have hneg_coe : Fintype.card Sneg = q := by rw [Fintype.card_coe]; exact hneg_eq
  let ePos : Fin p ≃ (Finset.univ \ Sneg : Finset (Fin (p + q))) :=
    (Fintype.equivFinOfCardEq hpos_coe).symm
  let eNeg : Fin q ≃ Sneg :=
    (Fintype.equivFinOfCardEq hneg_coe).symm
  let idx (i : Fin (p + q)) : Fin (p + q) :=
    if hi : i.val < p then (ePos ⟨i.val, hi⟩).1 else (eNeg ⟨i.val - p, by omega⟩).1
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ h
    by_cases h1 : i₁.val < p <;> by_cases h2 : i₂.val < p
    · simp only [idx, h1, h2, ↓reduceDIte] at h
      have heq := ePos.injective (Subtype.ext h)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · simp only [idx, h1, h2, ↓reduceDIte] at h
      have hm1 : (ePos ⟨i₁.val, h1⟩).1 ∈ Finset.univ \ Sneg := (ePos _).2
      have hm2 : (eNeg ⟨i₂.val - p, by omega⟩).1 ∈ Sneg := (eNeg _).2
      exact absurd (h ▸ hm2) (Finset.mem_sdiff.1 hm1).2
    · simp only [idx, h1, h2, ↓reduceDIte] at h
      have hm1 : (eNeg ⟨i₁.val - p, by omega⟩).1 ∈ Sneg := (eNeg _).2
      have hm2 : (ePos ⟨i₂.val, h2⟩).1 ∈ Finset.univ \ Sneg := (ePos _).2
      exact absurd (h.symm ▸ hm1) (Finset.mem_sdiff.1 hm2).2
    · simp only [idx, h1, h2, ↓reduceDIte] at h
      have heq := eNeg.injective (Subtype.ext h)
      have hv : i₁.val - p = i₂.val - p := congrArg Fin.val heq
      exact Fin.ext (by omega)
  let σ : Fin (p + q) ≃ Fin (p + q) :=
    Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).2 ⟨hidx_inj, rfl⟩)
  have hσ_apply (i : Fin (p + q)) : σ i = idx i := rfl
  let ε : Fin (p + q) → ℝ := fun i ↦ if i.val < p then 1 else -1
  let c (i : Fin (p + q)) : ℝˣ :=
    Units.mk0 (Real.sqrt |g x (b (σ i)) (b (σ i))|)⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 (hb_ne (σ i)))))
  obtain ⟨b'', hortho⟩ : ∃ b'' : Module.Basis (Fin (p + q)) ℝ (TangentSpace I x),
      ∀ i j, g x (b'' i) (b'' j) = if i = j then ε i else 0 := by
    refine ⟨(b.reindex σ.symm).unitsSMul c, fun i j ↦ ?_⟩
    simp only [Basis.unitsSMul_apply, Units.smul_def, map_smul, smul_apply, smul_eq_mul,
      Basis.coe_reindex, Equiv.symm_symm, Function.comp_apply, c, Units.val_mk0]
    split_ifs with hij
    · subst hij; rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (abs_nonneg _)]
      by_cases hi : i.val < p
      · have hm : σ i ∈ Finset.univ \ Sneg := by
          rw [hσ_apply]; simp only [idx, hi, ↓reduceDIte]; exact (ePos ⟨i.val, hi⟩).2
        have hp : 0 < g x (b (σ i)) (b (σ i)) :=
          lt_of_le_of_ne (not_lt.1 fun h ↦
            (Finset.mem_sdiff.1 hm).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
            (hb_ne (σ i)).symm
        rw [abs_of_pos hp, inv_mul_cancel₀ hp.ne']
        simp [ε, hi]
      · have hm : σ i ∈ Sneg := by
          rw [hσ_apply]; simp only [idx, hi, ↓reduceDIte]; exact (eNeg ⟨i.val - p, by omega⟩).2
        have hn : g x (b (σ i)) (b (σ i)) < 0 := (Finset.mem_filter.1 hm).2
        rw [abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne]
        simp [ε, hi]
    · rw [show g x (b (σ i)) (b (σ j)) = 0 from
        LinearMap.BilinForm.iIsOrtho_def.1 hb _ _ fun h ↦ hij (σ.injective h), mul_zero,
        mul_zero]
  let eT := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x (by simp)
  let bE := b''.map eT.toLinearEquiv
  let L₀ : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ (Fin (p + q)) := eT.trans
    (bE.equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin (p + q)) ℝ).symm)
  refine ⟨L₀, fun u v ↦ ?_⟩
  have hsum (w : TangentSpace I x) : ∑ i, L₀ w i • b'' i = w := by
    have h1 i : L₀ w i = bE.repr (eT w) i := by simp [L₀, bE, Basis.equivFun_apply]
    simp_rw [h1]; apply eT.injective; rw [map_sum]
    simp_rw [map_smul, show ∀ i, eT (b'' i) = bE i from fun i ↦ (Basis.map_apply _ _ _).symm]
    exact bE.sum_repr (eT w)
  rw [signatureBilinCLM_apply]; conv_rhs => rw [← hsum u, ← hsum v]
  simp only [map_sum, map_smul, smul_apply, sum_apply, smul_eq_mul, hortho, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ε]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- **General-signature local flat coordinates theorem**: around any point `x` of a boundaryless
Hausdorff smooth manifold modeled on `E` of dimension `p + q` where a nondegenerate metric `g` has
signature `(p, q)` and vanishing Levi-Civita curvature tensor on a neighborhood of `x`, there
exist an open neighborhood `U` of `x`, `r > 0`, and a smooth diffeomorphism `Φ` onto
`Metric.ball 0 r` in `EuclideanSpace ℝ (Fin (p + q))` sending `x` to `0` which is a local isometry
from `g|_U` to `(constNondegenerateMetric (signatureBilinCLM p q) ...)|_{B(0, r)}`. -/
public theorem exists_diffeomorph_ball_signatureBilin_of_curvatureTensor_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (hdim : Module.finrank ℝ E = p + q) {x : M} (hx : g.signature x = (p, q))
    (hflat : ∀ᶠ y in 𝓝 x, g.leviCivitaConnection.curvatureTensor y = 0) :
    ∃ (U : Opens M) (hxU : x ∈ U) (r : ℝ), 0 < r ∧
      ∃ Φ : U ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + q)))⟯
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (p + q))) r, Metric.isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin (p + q)))),
        (Φ ⟨x, hxU⟩ : EuclideanSpace ℝ (Fin (p + q))) = 0 ∧
        (g.restrictOpenTangentSpace U).IsLocalIsometry
          ((constNondegenerateMetric (signatureBilinCLM p q)
            (signatureBilinCLM_isSymm p q)
            (signatureBilinCLM_nondegenerate p q)).restrictOpenTangentSpace
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (p + q))) r, Metric.isOpen_ball⟩) Φ := by
  obtain ⟨L₀, hL₀⟩ := exists_pseudoOrthonormalFrame g hdim hx
  exact exists_diffeomorph_ball_constNondegenerateMetric_of_curvatureTensor_eq_zero g
    (signatureBilinCLM_isSymm p q) (signatureBilinCLM_nondegenerate p q) hflat L₀ hL₀

end SignatureFlatCoordinates

end PaperLib.Geometry.PseudoRiemannian

end
