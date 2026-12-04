/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.PohozaevSchoen.Local
public import PaperLib.Geometry.Riemannian.BoundaryGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Boundary

import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Boundary Riemannian Divergence Theorem, Green Identities, and Pohozaev--Schoen Identity

Under standard Lean axioms, global integral theorems on `C²` Riemannian `(n + 1)`-manifolds with
boundary endowed with
a `C¹` metric, building on `PaperLib.Geometry.Riemannian.PohozaevSchoen.Local` (which
provides the canonical induced boundary surface measure `riemannianBoundaryVolume` and the local
half-space / partition-of-unity divergence machinery):

1. **Orientation-free Riemannian divergence theorem with boundary flux**: globalizes the local
   half-space identity via a `C¹` partition of unity to establish both the up-to-boundary
   `C⁰ ∩ C¹(interior)` and standard `C¹` divergence theorems, together with a nontrivial Euclidean
   half-space boundary-flux witness.
2. **Green's identities & Dirichlet boundary normal gradient**: Green's first and second identities
   in `C¹(M) ∩ C²(interior)` and `C²(M)` forms (plus compact-manifold specializations), together
   with normal alignment of `∇u` along Dirichlet boundaries.
3. **Pohozaev--Schoen identity**: applies the divergence theorem and the twice-contracted second
   Bianchi identity to `Ric˚(Y, ·)^♯` on compact smooth `(n + 1)`-manifolds with boundary
   (`2 ≤ n`), including the conformal Killing specialization.

## Main declarations

* `TauCeti.Manifold.integral_divergence_eq_boundary_of_continuous`,
  `TauCeti.Manifold.integral_divergence_eq_boundary_of_continuous_of_compactSpace`,
  `TauCeti.Manifold.integral_divergence_eq_boundary`,
  `TauCeti.Manifold.integral_divergence_eq_boundary_of_compactSpace`,
  `TauCeti.Manifold.exists_nonzero_boundary_flux_euclideanHalfSpace`
* `TauCeti.Manifold.integral_mul_laplaceBeltrami_add_inner_mgradient_of_contMDiffAt_interior`,
  `integral_mul_laplace_add_inner_mgradient_interior_of_compactSpace`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_add_inner_mgradient`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_add_inner_mgradient_of_compactSpace`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_sub_eq_boundary_of_contMDiffAt_interior`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_sub_eq_boundary_of_hasCompactSupport`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_sub_eq_boundary_of_compactSpace`
* `TauCeti.Manifold.mgradient_eq_inner_unitOutwardNormal_smul`,
  `TauCeti.Manifold.inner_mgradient_unitOutwardNormal_eq_neg_norm`,
  `TauCeti.Manifold.mgradient_eq_neg_norm_smul_unitOutwardNormal`,
  `TauCeti.Manifold.inner_mgradient_unitOutwardNormal_eq_norm`,
  `TauCeti.Manifold.mgradient_eq_norm_smul_unitOutwardNormal`
* `TauCeti.Manifold.pohozaev_schoen_identity`,
  `TauCeti.Manifold.pohozaev_schoen_identity_of_isConformalKillingFieldWith`
-/

public section

noncomputable section

universe u

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

section GlobalDivergenceTheorem

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

/-- **Up-to-boundary `C⁰ ∩ C¹(interior)` Riemannian divergence theorem with boundary flux**:
for any compactly supported continuous vector field `Y` on a `C²` manifold with boundary `M`
equipped with a `C¹` Riemannian metric, if `Y` is `C¹` at every interior point and `div Y` is
integrable against `dV_g`, then `∫_M div Y dV_g = ∫_∂M ⟪Y, ν⟫ dσ_g`. -/
theorem integral_divergence_eq_boundary_of_continuous
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hYc : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% Y))
    (hYint_d : ∀ x ∉ (𝓡∂ (n + 1)).boundary M,
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y) x)
    (hY_supp : HasCompactSupport (β := EuclideanSpace ℝ (Fin (n + 1))) Y)
    (hY_integrable : Integrable (divergence (𝓡∂ (n + 1)) Y)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M := by
  classical
  obtain ⟨ι, ρ, c, hρ_cd, hρ_sub, hρ_disj⟩ :=
    exists_contMDiff_one_partitionOfUnity_boundary (n := n) (M := M)
  have hfin := ρ.locallyFinite_tsupport.finite_nonempty_inter_compact hY_supp
  set s := hfin.toFinset
  let Yi (i : ι) (x : M) : TangentSpace (𝓡∂ (n + 1)) x := ρ i x • Y x
  have hYi_c (i : ι) : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% (Yi i)) :=
    ((hρ_cd i).of_le bot_le).smul_section hYc
  have hYi_int (i : ι) (x : M) (hx : x ∉ (𝓡∂ (n + 1)).boundary M) :
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (Yi i)) x :=
    ((hρ_cd i) x).smul_section (hYint_d x hx)
  have hYi_supp (i : ι) : IsCompact (tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) (Yi i)) :=
    hY_supp.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hae_compl : ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M,
      x ∉ (𝓡∂ (n + 1)).boundary M :=
    mem_ae_iff.mpr (by
      rw [show {x | (fun x ↦ x ∉ (𝓡∂ (n + 1)).boundary M) x}ᶜ = (𝓡∂ (n + 1)).boundary M by
        ext; simp]
      exact riemannianVolume_boundary_eq_zero (n := n) (M := M))
  have hYi_integrable (i : ι) :
      Integrable (divergence (𝓡∂ (n + 1)) (Yi i)) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    have hae : divergence (𝓡∂ (n + 1)) (Yi i) =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
        fun x ↦ ρ i x * divergence (𝓡∂ (n + 1)) Y x + mvfderiv (𝓡∂ (n + 1)) (ρ i) x (Y x) :=
      hae_compl.mono fun x hx ↦ divergence_smul_function (𝓡∂ (n + 1)) (ρ i) Y x
        (((hρ_cd i) x).mdifferentiableAt one_ne_zero) ((hYint_d x hx).mdifferentiableAt one_ne_zero)
    obtain ⟨B, hB⟩ := hY_supp.exists_bound_of_continuousOn (hρ_cd i).continuous.continuousOn
    have h1 : Integrable (fun x ↦ ρ i x * divergence (𝓡∂ (n + 1)) Y x)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      Integrable.mono' (hY_integrable.norm.const_mul (max B 0))
        ((hρ_cd i).continuous.aestronglyMeasurable.mul hY_integrable.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) Y
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left B 0)) (abs_nonneg _)
          · rw [TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1)) hx, mul_zero,
              norm_zero]
            positivity)
    have h2_cont : Continuous (fun x ↦ mvfderiv (𝓡∂ (n + 1)) (ρ i) x (Y x)) :=
      continuousOn_univ.mp
        ((hρ_cd i).contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
          (by simpa using hYc.contMDiffOn) (by simp)).continuousOn
    have h2 : Integrable (fun x ↦ mvfderiv (𝓡∂ (n + 1)) (ρ i) x (Y x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      h2_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hY_supp fun x hx ↦ by
          by_contra hnot
          have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by dsimp only; rw [hY0, map_zero]))
    exact (h1.add h2).congr hae.symm
  have hsum (x : M) : Y x = ∑ i ∈ s, Yi i x := by
    by_cases hx : Y x = 0
    · simp [Yi, hx]
    · have hs : ρ.finsupport x ⊆ s := fun i hi ↦
        hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i) (by
          simpa only [PartitionOfUnity.mem_finsupport, Function.mem_support] using hi),
          subset_tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) Y hx⟩
      rw [← Finset.sum_smul, ρ.sum_finsupport' (mem_univ x) hs, one_smul]
  have hae_div : divergence (𝓡∂ (n + 1)) Y =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
      fun x ↦ ∑ i ∈ s, divergence (𝓡∂ (n + 1)) (Yi i) x :=
    hae_compl.mono fun x hx ↦ by
      dsimp only
      rw [← divergence_finsetSum (𝓡∂ (n + 1)) s _ x fun i _ ↦
        ((hYi_int i x hx).mdifferentiableAt one_ne_zero)]
      exact congrArg (divergence (𝓡∂ (n + 1)) · x) (funext hsum)
  have hbd_int (i : ι) : Integrable
      (fun b : (𝓡∂ (n + 1)).boundary M ↦ inner ℝ (Yi i b.1) (unitOutwardNormal b.2))
      (riemannianBoundaryVolume n M) :=
    (continuous_inner_unitOutwardNormal (hYi_c i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (((𝓡∂ (n + 1)).isClosed_boundary
          one_ne_zero).isClosedEmbedding_subtypeVal.isCompact_preimage (hYi_supp i)) fun b hb ↦ by
        by_contra hnot
        have h0 : Yi i b.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hb (by dsimp only; rw [h0, inner_zero_left]))
  rw [integral_congr_ae hae_div, integral_finsetSum _ fun i _ ↦ hYi_integrable i]
  have hRHS : ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M =
      ∑ i ∈ s, ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Yi i b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M := by
    rw [← integral_finsetSum _ fun i _ ↦ hbd_int i]
    refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    dsimp only; rw [hsum b.1, sum_inner]
  rw [hRHS]
  refine Finset.sum_congr rfl fun i _ ↦ integral_divergence_eq_boundary_of_tsupport_subset (c i)
    (hYi_c i) (hYi_int i) (hYi_supp i) ((tsupport_smul_subset_left _ _).trans (hρ_sub i)) ?_
    (hYi_integrable i)
  by_cases hc : c i ∈ (𝓡∂ (n + 1)).boundary M
  · exact Or.inl hc
  · exact Or.inr ((hρ_disj i hc).mono_left (tsupport_smul_subset_left _ _))

/-- **Orientation-free Riemannian divergence theorem with boundary flux**: for any compactly
supported `C¹` vector field `Y` on a `C²` manifold with boundary `M` equipped with a `C¹`
Riemannian metric, `∫_M div Y dV_g = ∫_∂M ⟪Y, ν⟫ dσ_g`. -/
theorem integral_divergence_eq_boundary {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y))
    (hY_supp : HasCompactSupport (β := EuclideanSpace ℝ (Fin (n + 1))) Y) :
    ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M :=
  integral_divergence_eq_boundary_of_continuous (hY.of_le bot_le) (fun x _ ↦ hY x) hY_supp
    (TauCeti.Manifold.integrable_divergence hY hY_supp)

end GlobalDivergenceTheorem

section GlobalDivergenceCompact

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Compact-manifold specialization of `integral_divergence_eq_boundary_of_continuous`. -/
theorem integral_divergence_eq_boundary_of_continuous_of_compactSpace
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hYc : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% Y))
    (hYint_d : ∀ x ∉ (𝓡∂ (n + 1)).boundary M,
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y) x)
    (hY_integrable : Integrable (divergence (𝓡∂ (n + 1)) Y)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M :=
  integral_divergence_eq_boundary_of_continuous hYc hYint_d (HasCompactSupport.of_compactSpace _)
    hY_integrable

/-- Compact-manifold specialization of `integral_divergence_eq_boundary`. -/
theorem integral_divergence_eq_boundary_of_compactSpace
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y)) :
    ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M :=
  integral_divergence_eq_boundary hY (HasCompactSupport.of_compactSpace _)

end GlobalDivergenceCompact

section EuclideanHalfSpaceFluxWitness

/-- **Nontrivial boundary-flux witness**: on the flat Euclidean half-space
`WithMetric (euclideanHalfSpaceRiemannianMetric n)`, there exists a compactly supported `C¹`
vector field whose divergence integral (equivalently boundary flux) is strictly positive. -/
theorem exists_nonzero_boundary_flux_euclideanHalfSpace (n : ℕ) :
    let M := WithMetric (euclideanHalfSpaceRiemannianMetric n)
    let _ : SigmaCompactSpace (EuclideanHalfSpace (n + 1)) :=
      (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).isClosedEmbedding_subtypeVal
        |>.sigmaCompactSpace
    ∃ X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X) ∧
      HasCompactSupport (β := EuclideanSpace ℝ (Fin (n + 1))) X ∧
      ∫ x, divergence (𝓡∂ (n + 1)) X x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M ≠ 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let M := WithMetric (euclideanHalfSpaceRiemannianMetric n)
  let _ : T2Space (EuclideanHalfSpace (n + 1)) :=
    ({ toIsInducing := ⟨rfl⟩, injective := Subtype.val_injective } :
      Topology.IsEmbedding (fun x : EuclideanHalfSpace (n + 1) ↦ (x.1 : E))).t2Space
  let _ : T2Space M := (WithMetric.homeomorph (euclideanHalfSpaceRiemannianMetric n)).symm.t2Space
  let _ : SigmaCompactSpace (EuclideanHalfSpace (n + 1)) :=
    (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).isClosedEmbedding_subtypeVal
      |>.sigmaCompactSpace
  let _ : SigmaCompactSpace M :=
    (WithMetric.homeomorph
      (euclideanHalfSpaceRiemannianMetric n)).isClosedEmbedding.sigmaCompactSpace
  let x₀ : M := WithMetric.toWithMetric (euclideanHalfSpaceRiemannianMetric n) 0
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let e₀_sec : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := fun _ ↦ e₀
  let X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
    fun x ↦ -(φ ((𝓡∂ (n + 1)) x.ofWithMetric)) • e₀_sec x
  have hI_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ω
      (fun x : EuclideanHalfSpace (n + 1) ↦ (𝓡∂ (n + 1)) x) := fun x ↦ by
    rw [contMDiffAt_iff]
    refine ⟨(𝓡∂ (n + 1)).continuous.continuousAt,
      contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Function.comp_def, extChartAt_coe_symm, extChartAt_coe,
        modelWithCornersSelf_coe, id_eq, modelWithCornersEuclideanHalfSpace_toFun]
      exact (𝓡∂ (n + 1)).right_inv hz
    · simp only [Function.comp_def, extChartAt_coe_symm, extChartAt_coe,
        modelWithCornersSelf_coe, id_eq, modelWithCornersEuclideanHalfSpace_toFun]
      exact (𝓡∂ (n + 1)).right_inv (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hφ_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1
      (fun x : M ↦ -(φ ((𝓡∂ (n + 1)) x.ofWithMetric))) :=
    (((φ.contDiff.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      ((hI_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).comp WithMetric.contMDiff_ofWithMetric))).neg
  have he₀_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% e₀_sec) := by
    let t := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x₀
    let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    have hmem : ∀ y : M, y ∈ t.baseSet := fun y ↦ by
      change y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source
      rw [WithMetric.mem_chartAt_source_iff]; trivial
    have hframe : ∀ y : M, t.localFrame b 0 y = e₀_sec y := fun y ↦ by
      rw [t.localFrame_apply_of_mem_baseSet b (by simpa using hmem y),
        TauCeti.Manifold.basisAt_apply]
      have htr : t.continuousLinearMapAt ℝ y = ContinuousLinearMap.id ℝ E :=
        ContinuousLinearMap.ext fun u ↦ by
          rw [t.continuousLinearMapAt_apply_of_mem ℝ (by simpa using hmem y)]
          change tangentCoordChange (𝓡∂ (n + 1)) y x₀ y u = u; rw [tangentCoordChange_def]
          have heq : (extChartAt (𝓡∂ (n + 1)) x₀ ∘ (extChartAt (𝓡∂ (n + 1)) y).symm) =ᶠ[
              𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) y y)] id := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            rw [Function.comp_apply, WithMetric.extChartAt_symm_apply, WithMetric.extChartAt_apply,
              WithMetric.ofWithMetric_toWithMetric]
            exact (𝓡∂ (n + 1)).right_inv hz
          rw [((hasFDerivWithinAt_id _ _).congr_of_eventuallyEq heq
            (heq.self_of_nhdsWithin (extChartAt_target_subset_range y
              (mem_extChartAt_target y)))).fderivWithin
              ((𝓡∂ (n + 1)).uniqueDiffOn _ (extChartAt_target_subset_range y
                (mem_extChartAt_target y)))]
          rfl
      have hinv := t.continuousLinearMapAt_symmL (R := ℝ) (by simpa using hmem y) (b 0)
      rw [htr] at hinv
      exact hinv.trans (by
        ext i; simp [b, e₀, e₀_sec, EuclideanSpace.basisFun_apply, PiLp.single_apply])
    have heq : (T% e₀_sec) = T% (t.localFrame b 0) :=
      funext fun y ↦ Bundle.TotalSpace.ext rfl (heq_of_eq (hframe y).symm)
    rw [heq]
    exact fun y ↦ contMDiffAt_localFrame_of_mem (I := 𝓡∂ (n + 1)) 1 t b 0 (by simpa using hmem y)
  have hX_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X) :=
    hφ_cd.smul_section (V := TangentSpace (𝓡∂ (n + 1))) he₀_cd
  have hX_supp : HasCompactSupport (β := E) X := by
    have hclosed_emb : IsClosedEmbedding (fun x : EuclideanHalfSpace (n + 1) ↦ (𝓡∂ (n + 1)) x) :=
      (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).isClosedEmbedding_subtypeVal
    refine HasCompactSupport.intro ((hclosed_emb.isCompact_preimage
      (isCompact_closedBall (0 : E) 2)).image
      (WithMetric.homeomorph _).symm.continuous) fun x hx ↦ ?_
    have hnot : (𝓡∂ (n + 1)) x.ofWithMetric ∉ closedBall (0 : E) 2 := fun hm ↦
      hx ⟨x.ofWithMetric, hm, by simp [WithMetric.coe_homeomorph_symm]⟩
    have h0 : φ ((𝓡∂ (n + 1)) x.ofWithMetric) = 0 :=
      φ.zero_of_le_dist (by
        rw [dist_zero_right]
        exact (not_le.mp fun hle ↦ hnot (mem_closedBall_zero_iff.mpr hle)).le)
    change -(φ ((𝓡∂ (n + 1)) x.ofWithMetric)) • e₀_sec x = 0
    rw [h0, neg_zero, zero_smul]
  have hν_pos (p : (𝓡∂ (n + 1)).boundary M) :
      0 < inner ℝ (-(e₀_sec p.1)) (unitOutwardNormal p.2) := by
    let ν : TangentSpace (𝓡∂ (n + 1)) p.1 := unitOutwardNormal p.2
    let νE : E := ν
    have hν0 : νE 0 < 0 := by
      have hout := isOutwardPointing_unitOutwardNormal p.2
      rw [TauCeti.isOutwardPointing_iff, and_iff_right p.2, mfderiv_extChartAt_self] at hout
      exact hout
    let v_tanE : EuclideanSpace ℝ (Fin n) := TauCeti.euclideanHalfSpaceBoundaryProj n νE
    let v_tan : TangentSpace (𝓡 n) p := v_tanE
    have hν_eqE : νE = (νE 0) • e₀ + TauCeti.euclideanHalfSpaceBoundaryParam n v_tanE := by
      refine PiLp.ext fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hz : TauCeti.euclideanHalfSpaceBoundaryParam n v_tanE 0 = 0 :=
          TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero v_tanE
        have hs : e₀ 0 = 1 := by simp [e₀]
        change νE 0 = νE 0 * e₀ 0 + TauCeti.euclideanHalfSpaceBoundaryParam n v_tanE 0
        rw [hs, hz, mul_one, add_zero]
      · rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hz : TauCeti.euclideanHalfSpaceBoundaryParam n v_tanE j.succ = v_tanE j :=
          TauCeti.euclideanHalfSpaceBoundaryParam_apply_succ v_tanE j
        have hs : e₀ j.succ = 0 := by simp [e₀]
        have hp : v_tanE j = νE j.succ :=
          TauCeti.euclideanHalfSpaceBoundaryProj_apply νE j
        change νE j.succ = νE 0 * e₀ j.succ +
          TauCeti.euclideanHalfSpaceBoundaryParam n v_tanE j.succ
        rw [hs, hz, hp, mul_zero, zero_add]
    have hν_eq : ν = (νE 0) • e₀_sec p.1 +
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val p v_tan := by
      rw [DFunLike.congr_fun (TauCeti.mfderiv_subtypeVal_boundary p) v_tan]
      exact hν_eqE
    have h1 : inner ℝ ν ν = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_unitOutwardNormal, one_pow]
    conv_lhs at h1 => lhs; rw [hν_eq]
    rw [inner_add_left, real_inner_smul_left,
      show inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val p v_tan) ν =
          inner ℝ (unitOutwardNormal p.2) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val p v_tan) from
        real_inner_comm _ _,
      inner_unitOutwardNormal_boundaryTangent p.2 v_tan, add_zero] at h1
    have hmul : νE 0 * inner ℝ (e₀_sec p.1) ν = 1 := by
      simpa only [real_inner_comm] using h1
    have hneg_inner : inner ℝ (e₀_sec p.1) ν < 0 := by
      by_contra hge
      rw [not_lt] at hge
      have : νE 0 * inner ℝ (e₀_sec p.1) ν ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hν0.le hge
      linarith
    change 0 < inner ℝ (-(e₀_sec p.1)) ν
    rw [inner_neg_left]
    linarith
  have hx₀_bdy : x₀ ∈ (𝓡∂ (n + 1)).boundary M := by
    change (𝓡∂ (n + 1)).IsBoundaryPoint x₀
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isInteriorPoint_iff]
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    have h0 : extChartAt (𝓡∂ (n + 1)) x₀ x₀ = 0 := by rw [WithMetric.extChartAt_apply]; rfl
    have hneg : (-(ε / 2) • e₀) ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, h0, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hε)]
      simp [e₀]; linarith
    have hge : 0 ≤ (-(ε / 2) • e₀) 0 := by
      have hr := (extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x₀) hneg
      rwa [range_modelWithCornersEuclideanHalfSpace] at hr
    have hneg_val : (-(ε / 2) • e₀) 0 = -(ε / 2) := by
      change (-(ε / 2)) * e₀ 0 = -(ε / 2); simp [e₀]
    linarith
  have hflux_pos : 0 < ∫ p : (𝓡∂ (n + 1)).boundary M,
      inner ℝ (X p.1) (unitOutwardNormal p.2) ∂riemannianBoundaryVolume n M := by
    let f : (𝓡∂ (n + 1)).boundary M → ℝ := fun p ↦ inner ℝ (X p.1) (unitOutwardNormal p.2)
    have hf_cont := continuous_inner_unitOutwardNormal (hX_cd.of_le bot_le)
    have hf_eq (p : (𝓡∂ (n + 1)).boundary M) :
        f p = φ ((𝓡∂ (n + 1)) p.1.ofWithMetric) *
          inner ℝ (-(e₀_sec p.1)) (unitOutwardNormal p.2) := by
      change inner ℝ (-(φ ((𝓡∂ (n + 1)) p.1.ofWithMetric)) • e₀_sec p.1)
        (unitOutwardNormal p.2) = _
      rw [(neg_smul _ _).trans (smul_neg _ _).symm, real_inner_smul_left]
    have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ by
      rw [hf_eq p]; exact mul_nonneg φ.nonneg (hν_pos p).le
    have hf_supp : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact
        (((𝓡∂ (n + 1)).isClosed_boundary
          one_ne_zero).isClosedEmbedding_subtypeVal.isCompact_preimage hX_supp) fun p hp ↦ by
        by_contra hnot
        have h0 : X p.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hp (by rw [show f p = inner ℝ (X p.1) (unitOutwardNormal p.2) from rfl, h0,
          inner_zero_left])
    have hp₀ : 0 < f ⟨x₀, hx₀_bdy⟩ := by
      have hφ0 : φ ((𝓡∂ (n + 1)) x₀.ofWithMetric) = 1 := by
        rw [show (𝓡∂ (n + 1)) x₀.ofWithMetric = 0 from rfl]
        exact φ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
      rw [hf_eq ⟨x₀, hx₀_bdy⟩, hφ0, one_mul]
      exact hν_pos ⟨x₀, hx₀_bdy⟩
    exact hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_supp hf_nonneg
      (x := ⟨x₀, hx₀_bdy⟩) hp₀.ne'
  refine ⟨X, hX_cd, hX_supp, ?_⟩
  rw [integral_divergence_eq_boundary hX_cd hX_supp]
  exact hflux_pos.ne'

end EuclideanHalfSpaceFluxWitness

/-! ### 3. Green's Identities and Dirichlet Boundary Normal Gradient -/

section GreenIdentities

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

omit [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
private lemma contMDiff_mgradient_zero {f : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% (mgradient (𝓡∂ (n + 1)) f)) :=
  let _ : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  contMDiff_mgradient (I := 𝓡∂ (n + 1)) (n := 0) (by simpa only [zero_add] using hf)

omit [T2Space M] in
private lemma integrable_inner_mgradient {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v) :
    Integrable (fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  refine ((ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) (b := id) (contMDiff_mgradient_zero hu)
    (contMDiff_mgradient_zero hv)).continuous).integrable_of_hasCompactSupport ?_
  rcases hsupp with huc | hvc
  · exact (huc.mgradient (𝓡∂ (n + 1))).mono' fun x hx ↦ by
      by_contra hnot
      have h0 : mgradient (𝓡∂ (n + 1)) u x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by dsimp only; rw [h0, inner_zero_left])
  · exact (hvc.mgradient (𝓡∂ (n + 1))).mono' fun x hx ↦ by
      by_contra hnot
      have h0 : mgradient (𝓡∂ (n + 1)) v x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by dsimp only; rw [h0, inner_zero_right])

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma integrable_boundary_mul_inner_mgradient {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v) :
    Integrable (fun b : (𝓡∂ (n + 1)).boundary M ↦
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2))
      (riemannianBoundaryVolume n M) := by
  refine ((hu.continuous.comp continuous_subtype_val).mul
    (continuous_inner_unitOutwardNormal
      (contMDiff_mgradient_zero hv))).integrable_of_hasCompactSupport ?_
  rcases hsupp with huc | hvc
  · refine HasCompactSupport.of_support_subset_isCompact
      (((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).isClosedEmbedding_subtypeVal.isCompact_preimage
        huc) fun b hb ↦ ?_
    by_contra hnot
    have h0 : u b.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hb (by simp only [Pi.mul_apply, Function.comp_apply, h0, zero_mul])
  · refine HasCompactSupport.of_support_subset_isCompact
      (((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).isClosedEmbedding_subtypeVal.isCompact_preimage
        (hvc.mgradient (𝓡∂ (n + 1)))) fun b hb ↦ ?_
    by_contra hnot
    have h0 : mgradient (𝓡∂ (n + 1)) v b.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hb (by simp only [Pi.mul_apply, h0, inner_zero_left, mul_zero])

omit [T2Space M] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
private lemma continuous_laplaceBeltrami_two {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) : Continuous (laplaceBeltrami (𝓡∂ (n + 1)) u) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  have hgu := contMDiff_mgradient (I := 𝓡∂ (n + 1)) (n := 1)
    (by simpa only [one_add_one_eq_two] using hu)
  have hc := (contMDiff_divergence (I := 𝓡∂ (n + 1)) (n := 0) (m := 2) (k := 1) (by norm_num)
    (by norm_num) (by simpa using hgu)).continuous
  simpa only [show laplaceBeltrami (𝓡∂ (n + 1)) u = divergence (𝓡∂ (n + 1))
    (mgradient (𝓡∂ (n + 1)) u) from funext fun x ↦ laplaceBeltrami_def (𝓡∂ (n + 1)) u x] using hc

private lemma integral_mul_laplaceBeltrami_add_inner_mgradient_aux
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
    (hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hv2 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v)
    (h_int : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  let X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := fun x ↦ u x • mgradient (𝓡∂ (n + 1)) v x
  have hXc : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% X) :=
    (hu.of_le bot_le).smul_section (contMDiff_mgradient_zero hv1)
  have hgv1 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M,
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (mgradient (𝓡∂ (n + 1)) v)) x :=
    fun x hx ↦ contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hv2 x hx)
  have hXsupp : HasCompactSupport (β := EuclideanSpace ℝ (Fin (n + 1))) X := by
    rcases hsupp with huc | hvc
    · exact huc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    · exact (hvc.mgradient (𝓡∂ (n + 1))).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right _ _)
  have hinner_int := integrable_inner_mgradient hu hv1 hsupp
  have hae_compl : ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M,
      x ∉ (𝓡∂ (n + 1)).boundary M :=
    mem_ae_iff.mpr (by
      rw [show {x | (fun x ↦ x ∉ (𝓡∂ (n + 1)).boundary M) x}ᶜ = (𝓡∂ (n + 1)).boundary M by
        ext; simp]
      exact riemannianVolume_boundary_eq_zero (n := n) (M := M))
  have hae_div : divergence (𝓡∂ (n + 1)) X =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
      fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x) :=
    hae_compl.mono fun x hx ↦ by
      change divergence (𝓡∂ (n + 1)) (u • mgradient (𝓡∂ (n + 1)) v) x = _
      rw [divergence_smul_function (𝓡∂ (n + 1)) u (mgradient (𝓡∂ (n + 1)) v) x
        ((hu x).mdifferentiableAt one_ne_zero) ((hgv1 x hx).mdifferentiableAt one_ne_zero),
        ← laplaceBeltrami_def, ← inner_mgradient]
  have hdiv := integral_divergence_eq_boundary_of_continuous hXc
    (fun x hx ↦ (hu x).smul_section (hgv1 x hx)) hXsupp ((h_int.add hinner_int).congr hae_div.symm)
  rw [integral_congr_ae hae_div] at hdiv
  simpa only [X, real_inner_smul_left, smul_eq_mul] using hdiv

/-- **Green's first identity for `C¹(M) ∩ C²(interior)` functions**:
`∫_M (u Δv + ⟪∇u, ∇v⟫) dV_g = ∫_∂M u ⟪∇v, ν⟫ dσ_g`. -/
theorem integral_mul_laplaceBeltrami_add_inner_mgradient_of_contMDiffAt_interior
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (huc : HasCompactSupport u)
    (hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hv2 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x)
    (h_int : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_add_inner_mgradient_aux hu hv1 hv2 (Or.inl huc) h_int

/-- **Green's first identity**: for `C¹` `u` (with compact support) and `C²` `v`,
`∫_M (u Δv + ⟪∇u, ∇v⟫) dV_g = ∫_∂M u ⟪∇v, ν⟫ dσ_g`. -/
theorem integral_mul_laplaceBeltrami_add_inner_mgradient
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_add_inner_mgradient_of_contMDiffAt_interior
    hu huc (hv.of_le (by norm_num)) (fun x _ ↦ hv x)
    ((hu.continuous.mul (continuous_laplaceBeltrami_two hv)).integrable_of_hasCompactSupport
      huc.mul_right)

/-- **Green's second identity for `C¹(M) ∩ C²(interior)` functions**:
`∫_M (u Δv - v Δu) dV_g = ∫_∂M (u ⟪∇v, ν⟫ - v ⟪∇u, ν⟫) dσ_g`. -/
theorem integral_mul_laplaceBeltrami_sub_eq_boundary_of_contMDiffAt_interior
    {u v : M → ℝ} (hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
    (hu2 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u x)
    (huc : HasCompactSupport u)
    (hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hv2 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x)
    (h_int_uv : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (h_int_vu : Integrable (fun x ↦ v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x - v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        (u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2) -
          v b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2))
        ∂riemannianBoundaryVolume n M := by
  have hinner_int := integrable_inner_mgradient hu1 hv1 (Or.inl huc)
  have h1 := integral_mul_laplaceBeltrami_add_inner_mgradient_aux hu1 hv1 hv2 (Or.inl huc) h_int_uv
  have h2 := integral_mul_laplaceBeltrami_add_inner_mgradient_aux hv1 hu1 hu2 (Or.inr huc) h_int_vu
  have hb1 := integrable_boundary_mul_inner_mgradient hu1 hv1 (Or.inl huc)
  have hb2 := integrable_boundary_mul_inner_mgradient hv1 hu1 (Or.inr huc)
  have h2' : ∫ x, (v x * laplaceBeltrami (𝓡∂ (n + 1)) u x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        v b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M := by
    simpa only [real_inner_comm (mgradient (𝓡∂ (n + 1)) u _)] using h2
  have hadd1 : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
      inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := h_int_uv.add hinner_int
  have hadd2 : Integrable (fun x ↦ v x * laplaceBeltrami (𝓡∂ (n + 1)) u x +
      inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := h_int_vu.add hinner_int
  have hsub := congrArg₂ (· - ·) h1 h2'
  rw [← integral_sub hadd1 hadd2, ← integral_sub hb1 hb2] at hsub
  simpa only [add_sub_add_right_eq_sub] using hsub

/-- **Green's second identity**: for `C²` functions `u, v` with `u` compactly supported,
`∫_M (u Δv - v Δu) dV_g = ∫_∂M (u ⟪∇v, ν⟫ - v ⟪∇u, ν⟫) dσ_g`. -/
theorem integral_mul_laplaceBeltrami_sub_eq_boundary_of_hasCompactSupport
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x - v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        (u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2) -
          v b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2))
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_sub_eq_boundary_of_contMDiffAt_interior
    (hu.of_le (by norm_num)) (fun x _ ↦ hu x) huc (hv.of_le (by norm_num)) (fun x _ ↦ hv x)
    ((hu.continuous.mul (continuous_laplaceBeltrami_two hv)).integrable_of_hasCompactSupport
      huc.mul_right)
    ((hv.continuous.mul (continuous_laplaceBeltrami_two hu)).integrable_of_hasCompactSupport
      (huc.laplaceBeltrami (𝓡∂ (n + 1))).mul_left)

end GreenIdentities

section GreenIdentitiesCompact

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Compact-manifold specialization of
`integral_mul_laplaceBeltrami_add_inner_mgradient_of_contMDiffAt_interior`. -/
theorem integral_mul_laplace_add_inner_mgradient_interior_of_compactSpace
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
    (hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (hv2 : ∀ x ∉ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x)
    (h_int : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_add_inner_mgradient_of_contMDiffAt_interior
    hu (HasCompactSupport.of_compactSpace _) hv1 hv2 h_int

/-- Compact-manifold specialization of `integral_mul_laplaceBeltrami_add_inner_mgradient`. -/
theorem integral_mul_laplaceBeltrami_add_inner_mgradient_of_compactSpace
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
    (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_add_inner_mgradient hu (HasCompactSupport.of_compactSpace _) hv

/-- Compact-manifold specialization of
`integral_mul_laplaceBeltrami_sub_eq_boundary_of_hasCompactSupport`. -/
theorem integral_mul_laplaceBeltrami_sub_eq_boundary_of_compactSpace
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x - v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        (u b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v b.1) (unitOutwardNormal b.2) -
          v b.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2))
        ∂riemannianBoundaryVolume n M :=
  integral_mul_laplaceBeltrami_sub_eq_boundary_of_hasCompactSupport hu
    (HasCompactSupport.of_compactSpace _) hv

end GreenIdentitiesCompact

section DirichletNormalGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Dirichlet boundary gradient normal alignment**: if `u` is differentiable at a boundary point
`b` and constant on `∂M`, then `∇u(b)` is purely normal: `∇u(b) = ⟪∇u(b), ν⟫ ν`. -/
theorem mgradient_eq_inner_unitOutwardNormal_smul {u : M → ℝ} {c : ℝ}
    (b : (𝓡∂ (n + 1)).boundary M) (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1)
    (hconst : ∀ p : (𝓡∂ (n + 1)).boundary M, u p.1 = c) :
    mgradient (𝓡∂ (n + 1)) u b.1 =
      inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2) • unitOutwardNormal b.2 := by
  have : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary M
  have hmf0 : mfderiv (𝓡 n) 𝓘(ℝ) (u ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) b = 0 := by
    rw [show (u ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) = fun _ ↦ c from funext hconst]
    exact mfderiv_const
  have hinc_md : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) b :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) M).contMDiff
      |>.mdifferentiable one_ne_zero) b
  refine ext_inner_right ℝ fun v ↦ ?_
  let ν := unitOutwardNormal b.2; let vT := v - inner ℝ v ν • ν
  let vTE : EuclideanSpace ℝ (Fin (n + 1)) := vT
  have hvT_orth : inner ℝ vT ν = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitOutwardNormal, one_pow, mul_one, sub_self]
  have hvu : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) b
      (TauCeti.euclideanHalfSpaceBoundaryProj n vTE) = vT := by
    rw [TauCeti.mfderiv_subtypeVal_boundary (M := M) b]
    exact TauCeti.euclideanHalfSpaceBoundaryParam_proj (TauCeti.mem_euclideanHalfSpaceBoundary.mpr
      ((inner_unitOutwardNormal_eq_zero_iff_apply_zero b.2 vT).mp hvT_orth))
  have happ : (0 : ℝ) = mvfderiv (𝓡∂ (n + 1)) u b.1 vT := by
    have h0 : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val b
          (TauCeti.euclideanHalfSpaceBoundaryProj n vTE)) = 0 := by
      calc _ = (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1 ∘L
            mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val b)
              (TauCeti.euclideanHalfSpaceBoundaryProj n vTE) := rfl
        _ = mfderiv (𝓡 n) 𝓘(ℝ)
            (u ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) b
            (TauCeti.euclideanHalfSpaceBoundaryProj n vTE) := by rw [mfderiv_comp b hu hinc_md]
        _ = 0 := by rw [hmf0]; rfl
    rw [hvu] at h0; exact h0.symm
  rw [← inner_mgradient] at happ
  conv_lhs => rw [show v = vT + inner ℝ v ν • ν from by dsimp only [vT]; abel, inner_add_right,
    ← happ, zero_add]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ v, mul_comm]

/-- If `u` is constant (`u = c`) on `∂M` and `c ≤ u` on `M`, then `⟪∇u(b), ν⟫ = -‖∇u(b)‖`. -/
theorem inner_mgradient_unitOutwardNormal_eq_neg_norm {u : M → ℝ} {c : ℝ}
    (b : (𝓡∂ (n + 1)).boundary M) (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1)
    (hconst : ∀ p : (𝓡∂ (n + 1)).boundary M, u p.1 = c) (hle : ∀ x : M, c ≤ u x) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2) =
      -‖mgradient (𝓡∂ (n + 1)) u b.1‖ := by
  have hnonneg := mvfderiv_unitOutwardNormal_nonneg_of_isLocalMax b.2 hu.neg
    (Eventually.of_forall fun x ↦ by simp only [Pi.neg_apply, hconst b, neg_le_neg_iff, hle x])
  rw [← inner_mgradient, mgradient_neg, inner_neg_left] at hnonneg
  have hnorm : ‖mgradient (𝓡∂ (n + 1)) u b.1‖ =
      -inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2) := by
    conv_lhs => rw [mgradient_eq_inner_unitOutwardNormal_smul b hu hconst]
    rw [norm_smul, Real.norm_eq_abs, norm_unitOutwardNormal, mul_one, abs_of_nonpos (by linarith)]
  linarith

/-- If `u` is constant (`u = c`) on `∂M` and `c ≤ u` on `M`, then `∇u(b) = -‖∇u(b)‖ • ν`. -/
theorem mgradient_eq_neg_norm_smul_unitOutwardNormal {u : M → ℝ} {c : ℝ}
    (b : (𝓡∂ (n + 1)).boundary M) (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1)
    (hconst : ∀ p : (𝓡∂ (n + 1)).boundary M, u p.1 = c) (hle : ∀ x : M, c ≤ u x) :
    mgradient (𝓡∂ (n + 1)) u b.1 = -‖mgradient (𝓡∂ (n + 1)) u b.1‖ • unitOutwardNormal b.2 := by
  have h := mgradient_eq_inner_unitOutwardNormal_smul b hu hconst
  rwa [inner_mgradient_unitOutwardNormal_eq_neg_norm b hu hconst hle] at h

/-- If `u` is constant (`u = c`) on `∂M` and `u ≤ c` on `M`, then `⟪∇u(b), ν⟫ = ‖∇u(b)‖`. -/
theorem inner_mgradient_unitOutwardNormal_eq_norm {u : M → ℝ} {c : ℝ}
    (b : (𝓡∂ (n + 1)).boundary M) (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1)
    (hconst : ∀ p : (𝓡∂ (n + 1)).boundary M, u p.1 = c) (hle : ∀ x : M, u x ≤ c) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) u b.1) (unitOutwardNormal b.2) =
      ‖mgradient (𝓡∂ (n + 1)) u b.1‖ := by
  have hnonneg := mvfderiv_unitOutwardNormal_nonneg_of_isLocalMax b.2 hu
    (Eventually.of_forall fun x ↦ by rw [hconst b]; exact hle x)
  rw [← inner_mgradient] at hnonneg
  conv_rhs => rw [mgradient_eq_inner_unitOutwardNormal_smul b hu hconst]
  rw [norm_smul, Real.norm_eq_abs, norm_unitOutwardNormal, mul_one, abs_of_nonneg hnonneg]

/-- If `u` is constant (`u = c`) on `∂M` and `u ≤ c` on `M`, then `∇u(b) = ‖∇u(b)‖ • ν`. -/
theorem mgradient_eq_norm_smul_unitOutwardNormal {u : M → ℝ} {c : ℝ}
    (b : (𝓡∂ (n + 1)).boundary M) (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u b.1)
    (hconst : ∀ p : (𝓡∂ (n + 1)).boundary M, u p.1 = c) (hle : ∀ x : M, u x ≤ c) :
    mgradient (𝓡∂ (n + 1)) u b.1 = ‖mgradient (𝓡∂ (n + 1)) u b.1‖ • unitOutwardNormal b.2 := by
  have h := mgradient_eq_inner_unitOutwardNormal_smul b hu hconst
  rwa [inner_mgradient_unitOutwardNormal_eq_norm b hu hconst hle] at h

end DirichletNormalGradient

/-! ### 4. Pohozaev--Schoen Identity -/

section PohozaevSchoen

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma contMDiff_tracelessRicci_sharp
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (hY : CMDiff ∞ (T% Y)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) ∞ M)
    let cov := CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M
    CMDiff ∞ (T% (fun y : M ↦ Riemannian.Tensor.rieszDual (I := 𝓡∂ (n + 1)) y
      ((cov.tracelessRicciTensor y (Y y)).toContinuousLinearMap))) := fun a ↦ by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) ∞ M)
  let cov := CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M
  refine Riemannian.Tensor.contMDiffAt_rieszDual a (mem_chart_source _ a) fun j ↦ ?_
  have hj := contMDiffOn_chartLocalFrame (I := 𝓡∂ (n + 1)) (n := ∞) a j
  rw [TangentBundle.trivializationAt_baseSet] at hj
  have hj_at := hj.contMDiffAt ((chartAt (EuclideanHalfSpace (n + 1)) a).open_source.mem_nhds
    (mem_chart_source _ a))
  have hfun : (fun y ↦ ((cov.tracelessRicciTensor y (Y y)).toContinuousLinearMap)
      (chartLocalFrame (I := 𝓡∂ (n + 1)) a j y)) =
      fun y ↦ cov.ricciTensor y (Y y) (chartLocalFrame (I := 𝓡∂ (n + 1)) a j y) -
        (cov.scalarCurvature y / ((n : ℝ) + 1)) *
          inner ℝ (Y y) (chartLocalFrame (I := 𝓡∂ (n + 1)) a j y) := by
    ext y
    simp only [LinearMap.coe_toContinuousLinearMap', CovariantDerivative.tracelessRicciTensor_apply,
      TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  rw [hfun]
  exact (cov.contMDiffAt_ricciTensor_apply (hY a) hj_at).sub
    ((cov.contMDiff_scalarCurvature.contMDiffAt.div_const _).mul
      (ContMDiffAt.inner_bundle (IB := 𝓡∂ (n + 1)) (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) (b := id) (hY a) hj_at))

omit [MeasurableSpace M] [BorelSpace M] in
private lemma divergence_tracelessRicci_sharp
    [IsManifold (𝓡∂ (n + 1)) 2 M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsManifold (𝓡∂ (n + 1)) 1 M]
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    let cov := CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M
    let W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y := fun y ↦
      Riemannian.Tensor.rieszDual (I := 𝓡∂ (n + 1)) y
        ((cov.tracelessRicciTensor y (Y y)).toContinuousLinearMap)
    divergence (𝓡∂ (n + 1)) W x =
      ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) * mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x) +
        (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtInner
          (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ := by
  classical
  intro cov W
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) (𝓡∂ (n + 1))
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) (𝓡∂ (n + 1))
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) x)
  have hdim : (Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x) : ℝ) = (n : ℝ) + 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; push_cast; ring
  have hW_cm := contMDiff_tracelessRicci_sharp hY
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x))) :
      inner ℝ (cov W x (b i)) (b i) = cov.derivRicciTensor x (Y x) (b i) (b i) -
        (mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (b i) / ((n : ℝ) + 1)) *
          inner ℝ (Y x) (b i) + cov.tracelessRicciTensor x (cov Y x (b i)) (b i) := by
    obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq
      (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ (b i)
    have hWmd : MDiffAt (T% W) x := (hW_cm x).mdifferentiableAt (by simp)
    have hYmd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
    have hZmd : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
    have heq_fun : (fun y ↦ inner ℝ (W y) (Z y)) = fun y ↦
        cov.ricciTensor y (Y y) (Z y) -
          (cov.scalarCurvature y / ((n : ℝ) + 1)) * inner ℝ (Y y) (Z y) := by
      ext y
      rw [Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap',
        CovariantDerivative.tracelessRicciTensor_apply, TauCeti.finrank_tangentSpace,
        finrank_euclideanSpace_fin]
      push_cast; rfl
    have hLHS := hcov.mvfderiv_inner_eq (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) (b i))
      hWmd hZmd
    have hLY := hcov.mvfderiv_inner_eq (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) (b i))
      hYmd hZmd
    simp only [FiberBundle.extend_apply_self] at hLHS hLY
    have hR1 := cov.derivRicciTensor_apply hYmd hZmd (b i)
    have hscal_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
        (fun y ↦ cov.scalarCurvature y / ((n : ℝ) + 1)) x :=
      (cov.contMDiff_scalarCurvature.div_const _).mdifferentiableAt (by simp)
    have hR2 := DFunLike.congr_fun
      (mvfderiv_mul hscal_md (mdifferentiableAt_inner hYmd hZmd)) (b i)
    have hdiv_c : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ cov.scalarCurvature y / ((n : ℝ) + 1)) x (b i) =
        mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (b i) / ((n : ℝ) + 1) := by
      have hfn : (fun y ↦ cov.scalarCurvature y / ((n : ℝ) + 1)) =
          cov.scalarCurvature * fun _ ↦ ((n : ℝ) + 1)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
      have hm := DFunLike.congr_fun (mvfderiv_mul
        (cov.contMDiff_scalarCurvature.mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ((n : ℝ) + 1)⁻¹))) (b i)
      rw [hfn, hm, mvfderiv_const]
      simp only [smul_apply, smul_zero, zero_add]
      exact (smul_eq_mul _ _).trans ((mul_comm _ _).trans (div_eq_mul_inv _ _).symm)
    have hRHS := DFunLike.congr_fun
      (mvfderiv_sub (cov.mdifferentiableAt_ricciTensor_apply hYmd hZmd)
        (hscal_md.mul (mdifferentiableAt_inner hYmd hZmd))) (b i)
    rw [show (fun y ↦ cov.ricciTensor y (Y y) (Z y)) -
        (fun y ↦ cov.scalarCurvature y / ((n : ℝ) + 1)) * (fun y ↦ inner ℝ (Y y) (Z y)) =
        fun y ↦ inner ℝ (W y) (Z y) from heq_fun.symm,
      sub_apply, hLHS, hR2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hdiv_c, hLY] at hRHS
    have hRic : ((d% fun y ↦ cov.ricciTensor y (Y y) (Z y)) x) (b i) =
        cov.derivRicciTensor x (Y x) (Z x) (b i) +
          cov.ricciTensor x (cov Y x (b i)) (Z x) +
          cov.ricciTensor x (Y x) (cov Z x (b i)) := by linarith [hR1]
    rw [hRic, hZx] at hRHS
    have hWZ : inner ℝ (W x) (cov Z x (b i)) = cov.tracelessRicciTensor x (Y x) (cov Z x (b i)) :=
      Riemannian.Tensor.inner_rieszDual _ _
    rw [hWZ, CovariantDerivative.tracelessRicciTensor_apply, hdim] at hRHS
    rw [CovariantDerivative.tracelessRicciTensor_apply, hdim]; linarith
  have hsum1 : ∑ i, cov.derivRicciTensor x (Y x) (b i) (b i) =
      (1 / 2 : ℝ) * mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x) := by
    have h := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (Y x)
    have hcomm : ∀ i, cov.derivRicciTensor x (Y x) (b i) (b i) =
        cov.derivRicciTensor x (b i) (Y x) (b i) := fun i ↦ by rw [hcov.derivRicciTensor_comm ht x]
    simp_rw [hcomm]; linarith
  have hsum2 : ∑ i, (mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (b i) / ((n : ℝ) + 1)) *
        inner ℝ (Y x) (b i) =
      (1 / ((n : ℝ) + 1)) * mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x) := by
    have hrep : Y x = ∑ i, inner ℝ (Y x) (b i) • b i := by
      conv_lhs => rw [← b.sum_repr' (Y x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    have hmv : mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x) =
        ∑ i, inner ℝ (Y x) (b i) * mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (b i) := by
      conv_lhs => rw [hrep, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hmv, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum3 : ∑ i, cov.tracelessRicciTensor x (cov Y x (b i)) (b i) =
      (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtInner
        (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ := by
    rw [LinearMap.BilinForm.hilbertSchmidtInner_eq_sum _ _ b]
    have hsymm : ∀ u v, cov.tracelessRicciTensor x u v = cov.tracelessRicciTensor x v u :=
      fun u v ↦ by
        simp only [CovariantDerivative.tracelessRicciTensor_apply,
          CovariantDerivative.IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x u v,
          real_inner_comm u v]
    have hpart1 (i : Fin (Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x))) :
        ∑ j, cov.tracelessRicciTensor x (b i) (b j) * inner ℝ (cov Y x (b i)) (b j) =
          cov.tracelessRicciTensor x (cov Y x (b i)) (b i) := by
      have hrep : cov Y x (b i) = ∑ j, inner ℝ (cov Y x (b i)) (b j) • b j := by
        conv_lhs => rw [← b.sum_repr' (cov Y x (b i))]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
      have hs : cov.tracelessRicciTensor x (b i) (cov Y x (b i)) =
          ∑ j, inner ℝ (cov Y x (b i)) (b j) * cov.tracelessRicciTensor x (b i) (b j) := by
        conv_lhs => rw [hrep, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
      rw [← hsymm (b i), hs]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hpart2 (j : Fin (Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x))) :
        ∑ i, cov.tracelessRicciTensor x (b i) (b j) * inner ℝ (b i) (cov Y x (b j)) =
          cov.tracelessRicciTensor x (cov Y x (b j)) (b j) := by
      have hs : cov.tracelessRicciTensor x (cov Y x (b j)) (b j) =
          ∑ i, inner ℝ (b i) (cov Y x (b j)) * cov.tracelessRicciTensor x (b i) (b j) := by
        conv_lhs => rw [← b.sum_repr' (cov Y x (b j)), map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hdouble : ∑ i, ∑ j, cov.tracelessRicciTensor x (b i) (b j) *
          (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ (b i) (b j) =
        2 * ∑ i, cov.tracelessRicciTensor x (cov Y x (b i)) (b i) := by
      have hterm_ij (i j : Fin (Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x))) :
          cov.tracelessRicciTensor x (b i) (b j) *
            (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ (b i) (b j) =
          cov.tracelessRicciTensor x (b i) (b j) * inner ℝ (cov Y x (b i)) (b j) +
            cov.tracelessRicciTensor x (b i) (b j) * inner ℝ (b i) (cov Y x (b j)) := by
        change cov.tracelessRicciTensor x (b i) (b j) *
          lieDerivMetric (𝓡∂ (n + 1)) Y x (b i) (b j) = _
        rw [lieDerivMetric_apply, mul_add]
      simp_rw [hterm_ij, Finset.sum_add_distrib, hpart1]
      rw [Finset.sum_comm]; simp_rw [hpart2]; ring
    linarith
  rw [divergence_eq_sum_inner (𝓡∂ (n + 1)) W x b,
    Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum1, hsum2, hsum3]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- **Pohozaev--Schoen identity**: on a compact smooth `(n + 1)`-dimensional Riemannian manifold
with boundary (`2 ≤ n`, i.e., `dim M = n + 1 ≥ 3`), for every smooth vector field `Y`,
`∫_M Y(Scal) dV_g = -((n + 1) / (n - 1)) ∫_M ⟨Ric˚, 𝓛_Y g⟩ dV_g +`
`(2(n + 1) / (n - 1)) ∫_∂M Ric˚(Y, ν) dσ_g`. -/
theorem pohozaev_schoen_identity [CompactSpace M] (hn : 2 ≤ n)
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (hY : CMDiff ∞ (T% Y)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let cov := CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M
    let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
    ∫ x, mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      -((n + 1 : ℝ) / (n - 1 : ℝ)) *
          ∫ x, LinearMap.BilinForm.hilbertSchmidtInner
            (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂
            ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        (2 * (n + 1 : ℝ) / (n - 1 : ℝ)) *
          ∫ b : (𝓡∂ (n + 1)).boundary M,
            cov.tracelessRicciTensor b.1 (Y b.1) (unitOutwardNormal b.2)
            ∂riemannianBoundaryVolume n M := by
  classical
  intro _ _ cov _ _ _
  let W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y := fun y ↦
    Riemannian.Tensor.rieszDual (I := 𝓡∂ (n + 1)) y
      ((cov.tracelessRicciTensor y (Y y)).toContinuousLinearMap)
  have hW_cm := contMDiff_tracelessRicci_sharp hY
  have hdiv := integral_divergence_eq_boundary_of_compactSpace (hW_cm.of_le (by simp))
  have hdiv_pt := divergence_tracelessRicci_sharp hY
  have h1_cont : Continuous (fun x ↦ mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)) :=
    continuousOn_univ.mp
      (cov.contMDiff_scalarCurvature.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
        (by simpa using hY.contMDiffOn) (by simp)).continuousOn
  have h1_int : Integrable (fun x ↦ mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun x ↦ LinearMap.BilinForm.hilbertSchmidtInner
        (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    have hdiv_cont : Continuous (divergence (𝓡∂ (n + 1)) W) :=
      (contMDiff_divergence (I := 𝓡∂ (n + 1)) (n := 0) (m := 2) (k := 1) (by norm_num)
        (by norm_num) (by simpa using hW_cm.of_le (by simp))).continuous
    have heq : (fun x ↦ LinearMap.BilinForm.hilbertSchmidtInner
          (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂) =
        fun x ↦ 2 * (divergence (𝓡∂ (n + 1)) W x -
          ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) *
            mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)) := by
      ext x; rw [hdiv_pt x]; ring
    rw [heq]
    exact (continuous_const.mul (hdiv_cont.sub (continuous_const.mul h1_cont)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hdiv_pt] at hdiv
  rw [integral_add (h1_int.const_mul _) (h2_int.const_mul _), integral_const_mul,
    integral_const_mul] at hdiv
  have hb_eq : ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (W b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        cov.tracelessRicciTensor b.1 (Y b.1) (unitOutwardNormal b.2)
        ∂riemannianBoundaryVolume n M :=
    integral_congr_ae (Eventually.of_forall fun b ↦ Riemannian.Tensor.inner_rieszDual _ _)
  rw [hb_eq] at hdiv
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
  calc ∫ x, mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)
          ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
      = (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) *
          ∫ x, mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)
            ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by field_simp
    _ = (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) *
          ((∫ b : (𝓡∂ (n + 1)).boundary M,
              cov.tracelessRicciTensor b.1 (Y b.1) (unitOutwardNormal b.2)
              ∂riemannianBoundaryVolume n M) -
            (1 / 2 : ℝ) * ∫ x, LinearMap.BilinForm.hilbertSchmidtInner
              (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂
              ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by rw [← hdiv]; ring
    _ = -((n + 1 : ℝ) / (n - 1 : ℝ)) *
          ∫ x, LinearMap.BilinForm.hilbertSchmidtInner
            (cov.tracelessRicciTensor x) (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂
            ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        (2 * (n + 1 : ℝ) / (n - 1 : ℝ)) *
          ∫ b : (𝓡∂ (n + 1)).boundary M,
            cov.tracelessRicciTensor b.1 (Y b.1) (unitOutwardNormal b.2)
            ∂riemannianBoundaryVolume n M := by ring

/-- **Conformal Killing specialization of the Pohozaev--Schoen identity**: if `Y` is a conformal
Killing vector field on a compact smooth `(n + 1)`-dimensional Riemannian manifold with boundary
(`2 ≤ n`), then `∫_M Y(Scal) dV_g = (2(n + 1) / (n - 1)) ∫_∂M Ric˚(Y, ν) dσ_g`. -/
theorem pohozaev_schoen_identity_of_isConformalKillingFieldWith [CompactSpace M] (hn : 2 ≤ n)
    {σ : M → ℝ} {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : IsConformalKillingFieldWith (𝓡∂ (n + 1)) σ Y) :
    let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let cov := CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M
    let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
    ∫ x, mvfderiv (𝓡∂ (n + 1)) cov.scalarCurvature x (Y x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      (2 * (n + 1 : ℝ) / (n - 1 : ℝ)) *
        ∫ b : (𝓡∂ (n + 1)).boundary M,
          cov.tracelessRicciTensor b.1 (Y b.1) (unitOutwardNormal b.2)
          ∂riemannianBoundaryVolume n M := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨hY_cm, hY_lie⟩ := (isConformalKillingFieldWith_iff_lieDerivMetric_eq).mp hY
  have h0 : ∀ x : M, LinearMap.BilinForm.hilbertSchmidtInner
      ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).tracelessRicciTensor x)
      (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ = 0 := fun x ↦ by
    have hlie : (lieDerivMetric (𝓡∂ (n + 1)) Y x).toLinearMap₁₂ =
        (2 * σ x) • innerₗ (TangentSpace (𝓡∂ (n + 1)) x) := by
      ext u v
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.smul_apply, smul_eq_mul,
        innerₗ_apply_apply]
      exact hY_lie x u v
    rw [hlie, LinearMap.BilinForm.hilbertSchmidtInner_smul_right,
      LinearMap.BilinForm.hilbertSchmidtInner_innerₗ_right,
      CovariantDerivative.bilinFormTrace_tracelessRicciTensor, mul_zero]
  simpa only [h0, integral_zero, mul_zero, zero_add] using pohozaev_schoen_identity hn hY_cm

end PohozaevSchoen

end TauCeti.Manifold
