/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.EuclideanDifferential
public import PaperLib.Optimization.RiemannianGradient.EmbeddedNormalCone
public import PaperLib.Optimization.RiemannianGradient.EmbeddedRetraction
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curve Calculus on Embedded Submanifolds and Normal Subspaces

Differential and measure-theoretic calculus for curves on embedded submanifolds of real normed
and inner product spaces:

1. **Local submersion stability and equivalence**:
   `VariationalAnalysis.isSubmanifoldAround_of_surjective_fderivAt`
   propagates pointwise surjectivity of `fderiv ℝ Ψ xBar` for a $C^m$ (`1 ≤ m`) defining map `Ψ`
   to an open neighborhood of `xBar`, yielding `VariationalAnalysis.IsSubmanifoldAround m M xBar`.
   Together with `Manifold.IsEmbeddedSubmanifold.isSubmanifoldAround` and
   `VariationalAnalysis.IsSubmanifoldAround.isEmbeddedSubmanifold_of_forall`, this bridges the
   local-submersion predicate `VariationalAnalysis.IsSubmanifoldAround` and the slice-chart
   predicate `Manifold.IsEmbeddedSubmanifold`.
2. **Embedded normal subspace and curve velocities**: extending
   `Optimization.embeddedNormalSubspace` (imported from
   `PaperLib.Optimization.RiemannianGradient.EmbeddedNormalCone`), we prove
   orthogonal complementarity and projection decomposition in finite dimensions. We identify
   `Optimization.embeddedTangentSubspace` with `Manifold.euclideanTangentSubspace` on
   `EuclideanSpace ℝ (Fin n)` and with `ker (fderiv ℝ Ψ x)` in local submersion coordinates, and
   show that `Optimization.tangentVelocitySet M x` — the set of velocities `γ'(0)` of $C^1$ curves
   in `M` through `x` — coincides with `Optimization.embeddedTangentSubspace M x` for every
   $C^m$ (`1 ≤ m`) local submersion submanifold.
3. **Almost-everywhere differentiation on `[0, ∞)`**:
   `MeasureTheory.ae_hasDerivAt_of_eq_add_intervalIntegral_Ioi` and
   `MeasureTheory.ae_hasDerivAt_of_eq_add_intervalIntegral_Ici` derive `HasDerivAt x (y t) t`
   almost everywhere on `(0, ∞)` and `[0, ∞)` from an interval-integral representation
   `x t = x 0 + ∫ τ in 0..t, y τ`.
4. **Nontrivial planar witnesses**: concrete instantiations on the unit circle
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` at `(1, 0)` and on a non-affine
   interval-integral curve on `(0, ∞)`.

## Main declarations

* `VariationalAnalysis.isSubmanifoldAround_of_surjective_fderivAt`,
  `Manifold.IsEmbeddedSubmanifold.isSubmanifoldAround`,
  `VariationalAnalysis.IsSubmanifoldAround.isEmbeddedSubmanifold_of_forall`,
  `VariationalAnalysis.IsSubmanifoldAround.exists_isOpen_isEmbeddedSubmanifold`.
* `Optimization.embeddedTangentSubspace_sup_embeddedNormalSubspace`,
  `Optimization.disjoint_embeddedTangentSubspace_embeddedNormalSubspace`,
  `Optimization.starProjection_embeddedTangentSubspace_add_normal`.
* `Optimization.embeddedTangentSubspace_eq_euclideanTangentSubspace`,
  `Optimization.embeddedTangentSubspace_eq_ker_fderiv`.
* `Optimization.tangentVelocitySet`, `Optimization.tangentVelocitySet_def`,
  `Optimization.mem_tangentVelocitySet_iff`,
  `Optimization.tangentVelocitySet_eq_embeddedTangentSubspace`.
* `MeasureTheory.ae_hasDerivAt_of_eq_add_intervalIntegral_Ioi`,
  `MeasureTheory.ae_hasDerivAt_of_eq_add_intervalIntegral_Ici`.
* `Optimization.embeddedNormalSubspace_unitCircle_e0`,
  `Optimization.tangentVelocitySet_unitCircle_e0`,
  `Optimization.ae_hasDerivAt_quadratic_curve_Ioi`.
-/

public section

open Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Local Submersion Stability and Submanifold Equivalence -/

namespace VariationalAnalysis

/-- A $C^m$ (`1 ≤ m`) defining map `Ψ : E → EuclideanSpace ℝ (Fin k)` on an open set `V` cutting
out `M ∩ V = {z ∈ V | Ψ z = 0}` with surjective Fréchet derivative at a single point `xBar ∈ M ∩ V`
already satisfies `VariationalAnalysis.IsSubmanifoldAround m M xBar` after shrinking `V`. -/
theorem isSubmanifoldAround_of_surjective_fderivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m) {M V : Set E} {xBar : E}
    {Ψ : E → EuclideanSpace ℝ (Fin k)}
    (hV : IsOpen V) (hxV : xBar ∈ V) (hxM : xBar ∈ M) (hΨ : ContDiffOn ℝ m Ψ V)
    (hMV : M ∩ V = {z ∈ V | Ψ z = 0}) (hsurj : Function.Surjective (fderiv ℝ Ψ xBar)) :
    IsSubmanifoldAround m M xBar := by
  let F := EuclideanSpace ℝ (Fin k)
  let L : E →L[ℝ] F := fderiv ℝ Ψ xBar
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hcont_fd : ContinuousAt (fderiv ℝ Ψ) xBar :=
    ((hΨ.contDiffAt (hV.mem_nhds hxV)).of_le hm).continuousAt_fderiv one_ne_zero
  let T : E → (F →L[ℝ] F) := fun z ↦ (fderiv ℝ Ψ z).comp R
  have hcont_T : ContinuousAt T xBar :=
    ((ContinuousLinearMap.compL ℝ F E F).flip R).continuous.continuousAt.comp hcont_fd
  have hT_xBar : T xBar = (1 : F →L[ℝ] F) := hR
  have hT_nhds : T ⁻¹' {g : F →L[ℝ] F | IsUnit g} ∈ 𝓝 xBar :=
    hcont_T.preimage_mem_nhds (by rw [hT_xBar]; exact Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
    _root_.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hxV) hT_nhds)
  have hUV : U ⊆ V := hU_sub.trans inter_subset_left
  refine ⟨hxM, k, U, Ψ, hU_open, hxU, hΨ.mono hUV, ?_, fun z hz ↦ ?_⟩
  · ext z
    have hmem := Set.ext_iff.1 hMV z
    simp only [mem_inter_iff, mem_ofPred_eq] at hmem ⊢
    exact ⟨fun ⟨hzM, hzU⟩ ↦ ⟨hzU, (hmem.1 ⟨hzM, hUV hzU⟩).2⟩,
      fun ⟨hzU, hΨz⟩ ↦ ⟨(hmem.2 ⟨hUV hzU, hΨz⟩).1, hzU⟩⟩
  · obtain ⟨u, hu⟩ := (hU_sub hz).2
    intro y
    let uInv : F →L[ℝ] F := (u⁻¹ : (F →L[ℝ] F)ˣ)
    refine ⟨R (uInv y), ?_⟩
    have hcomp : ((fderiv ℝ Ψ z).comp R) (uInv y) = (u : F →L[ℝ] F) (uInv y) := by
      change T z (uInv y) = (u : F →L[ℝ] F) (uInv y)
      rw [hu]
    change ((fderiv ℝ Ψ z).comp R) (uInv y) = y
    rw [hcomp]
    have hmul : (u : F →L[ℝ] F) * uInv = 1 := u.mul_inv
    exact DFunLike.congr_fun hmul y

end VariationalAnalysis

namespace Manifold

/-- Every point `x ∈ M` of a `d`-dimensional `C^r` (`1 ≤ r`) embedded submanifold in a
normed space satisfies `VariationalAnalysis.IsSubmanifoldAround r M x`. -/
theorem IsEmbeddedSubmanifold.isSubmanifoldAround
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {x : E} (hx : x ∈ M) :
    VariationalAnalysis.IsSubmanifoldAround r M x := by
  obtain ⟨U, g, hU, hxU, hg, hMU, hsurj, -⟩ := hM.exists_local_submersion hr hx
  let k := Module.finrank ℝ E - d
  let eCod : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv
  let Ψ : E → EuclideanSpace ℝ (Fin k) := fun z ↦ eCod (g z)
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hg_cd : ContDiffOn ℝ r g U := contMDiffOn_iff_contDiffOn.1 hg
  have hΨ_cd : ContDiffOn ℝ r Ψ U := eCod.contDiff.comp_contDiffOn hg_cd
  have hMV : M ∩ U = {z ∈ U | Ψ z = 0} := by
    ext z
    have hz_eq : Ψ z = 0 ↔ g z = 0 := by
      change eCod (g z) = 0 ↔ g z = 0
      rw [← map_zero eCod, eCod.injective.eq_iff]
    simpa only [mem_inter_iff, mem_ofPred_eq, hz_eq] using Set.ext_iff.1 hMU z
  have hg_diff : DifferentiableAt ℝ g x :=
    (hg_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt hr0
  have hfd : fderiv ℝ Ψ x = (eCod : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp
      (fderiv ℝ g x) :=
    (eCod.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
  have hsurj_g : Function.Surjective (fderiv ℝ g x) := by
    rw [mfderiv_eq_fderiv] at hsurj
    intro y
    obtain ⟨u, hu⟩ := hsurj ((NormedSpace.fromTangentSpace (g x)).symm y)
    exact ⟨NormedSpace.fromTangentSpace x u,
      (NormedSpace.fromTangentSpace (g x)).symm.injective hu⟩
  have hsurj_Ψ : Function.Surjective (fderiv ℝ Ψ x) := by
    rw [hfd]
    exact eCod.surjective.comp hsurj_g
  exact VariationalAnalysis.isSubmanifoldAround_of_surjective_fderivAt hr hU hxU hx hΨ_cd hMV
    hsurj_Ψ

end Manifold

namespace VariationalAnalysis

/-- A subset `M` of a finite-dimensional real normed space cut out locally near every `y ∈ M` as
the zero locus of a $C^m$ (`1 ≤ m`) map into `EuclideanSpace ℝ (Fin (finrank ℝ E - d))` with
surjective Fréchet derivative at `y` is a `d`-dimensional $C^m$ embedded submanifold. -/
theorem IsSubmanifoldAround.isEmbeddedSubmanifold_of_forall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞ω} (hm : 1 ≤ m) {d : ℕ} {M : Set E} (hd : d ≤ Module.finrank ℝ E)
    (hM : ∀ y ∈ M, ∃ (V : Set E)
      (Ψ : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))),
      IsOpen V ∧ y ∈ V ∧ ContDiffOn ℝ m Ψ V ∧
        M ∩ V = {z ∈ V | Ψ z = 0} ∧ Function.Surjective (fderiv ℝ Ψ y)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) m d M := by
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := 𝓘(ℝ, E)) hm hd fun y hy ↦ ?_
  obtain ⟨V, Ψ, hV, hyV, hΨ, hMV, hsurj⟩ := hM y hy
  let k := Module.finrank ℝ E - d
  let eCod : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv
  let g : E → (Fin k → ℝ) := fun z ↦ eCod (Ψ z)
  have hm0 : m ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hm
  have hg_cd : ContDiffOn ℝ m g V := eCod.contDiff.comp_contDiffOn hΨ
  have hΨ_diff : DifferentiableAt ℝ Ψ y := (hΨ.contDiffAt (hV.mem_nhds hyV)).differentiableAt hm0
  have hfd : fderiv ℝ g y = (eCod : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ)).comp
      (fderiv ℝ Ψ y) :=
    (eCod.hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv
  refine ⟨V, g, hV, hyV, contMDiffOn_iff_contDiffOn.2 hg_cd, ?_, ?_⟩
  · ext z
    have hz_eq : g z = 0 ↔ Ψ z = 0 := by
      change eCod (Ψ z) = 0 ↔ Ψ z = 0
      rw [← map_zero eCod, eCod.injective.eq_iff]
    simpa only [mem_inter_iff, mem_ofPred_eq, hz_eq] using Set.ext_iff.1 hMV z
  · rw [mfderiv_eq_fderiv, hfd]
    exact (NormedSpace.fromTangentSpace (g y)).symm.surjective.comp
      (eCod.surjective.comp (hsurj.comp (NormedSpace.fromTangentSpace y).surjective))

/-- Near any point `x` where `IsSubmanifoldAround m M x` holds (`1 ≤ m`) in a finite-dimensional
space, there exists an open neighborhood `V` of `x` such that `M ∩ V` is an embedded $C^m$
submanifold. -/
theorem IsSubmanifoldAround.exists_isOpen_isEmbeddedSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞ω} (hm : 1 ≤ m) {M : Set E} {x : E} (hM : IsSubmanifoldAround m M x) :
    ∃ (d : ℕ) (V : Set E), IsOpen V ∧ x ∈ V ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) m d (M ∩ V) := by
  rcases hM with ⟨hxM, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
  have hle : k ≤ Module.finrank ℝ E := by
    have htop : LinearMap.range (fderiv ℝ Ψ x).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (hsurj x hxV)
    have hfr := LinearMap.finrank_range_le (fderiv ℝ Ψ x).toLinearMap
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
    exact hfr
  let d := Module.finrank ℝ E - k
  have hd : d ≤ Module.finrank ℝ E := Nat.sub_le _ _
  have hkd : Module.finrank ℝ E - d = k := by dsimp [d]; omega
  let eFin : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d)) :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d)))
      (by simp only [finrank_euclideanSpace_fin, hkd])).toContinuousLinearEquiv
  let Ψ' : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d)) := fun z ↦ eFin (Ψ z)
  have hm0 : m ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hm
  refine ⟨d, V, hV, hxV, IsSubmanifoldAround.isEmbeddedSubmanifold_of_forall hm hd fun y hy ↦ ?_⟩
  have hΨ'_cd : ContDiffOn ℝ m Ψ' V := eFin.contDiff.comp_contDiffOn hΨ
  have hΨ_diff : DifferentiableAt ℝ Ψ y := (hΨ.contDiffAt (hV.mem_nhds hy.2)).differentiableAt hm0
  have hfd : fderiv ℝ Ψ' y =
      (eFin : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))).comp
        (fderiv ℝ Ψ y) :=
    (eFin.hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv
  refine ⟨V, Ψ', hV, hy.2, hΨ'_cd, ?_, ?_⟩
  · ext z
    have hz_eq : Ψ' z = 0 ↔ Ψ z = 0 := by
      change eFin (Ψ z) = 0 ↔ Ψ z = 0
      rw [← map_zero eFin, eFin.injective.eq_iff]
    have hmem := Set.ext_iff.1 hMV z
    simp only [mem_inter_iff, mem_ofPred_eq, hz_eq] at hmem ⊢
    tauto
  · rw [hfd]
    exact eFin.surjective.comp (hsurj y hy.2)

end VariationalAnalysis

/-! ### 2. Embedded Normal Subspace, Tangent Space Equivalence, and Curve Velocities -/

namespace Optimization

section EmbeddedNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Optimization.embeddedTangentSubspace M x` and `Optimization.embeddedNormalSubspace M x` are
disjoint submodules of `E`. -/
theorem disjoint_embeddedTangentSubspace_embeddedNormalSubspace (M : Set E) (x : E) :
    Disjoint (embeddedTangentSubspace M x) (embeddedNormalSubspace M x) := by
  rw [embeddedNormalSubspace_def, disjoint_iff, Submodule.eq_bot_iff]
  intro v ⟨hvT, hvN⟩
  have hinner : ⟪v, v⟫_ℝ = 0 := (embeddedTangentSubspace M x).mem_orthogonal v |>.1 hvN v hvT
  exact inner_self_eq_zero.1 hinner

/-- In a finite-dimensional real inner product space, the embedded tangent and normal subspaces
span the full ambient space. -/
theorem embeddedTangentSubspace_sup_embeddedNormalSubspace [FiniteDimensional ℝ E]
    (M : Set E) (x : E) :
    embeddedTangentSubspace M x ⊔ embeddedNormalSubspace M x = ⊤ := by
  rw [embeddedNormalSubspace_def]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Orthogonal decomposition of every ambient vector `v : E` into its tangential and normal
projections onto `M` at `x` in a finite-dimensional real inner product space. -/
theorem starProjection_embeddedTangentSubspace_add_normal [FiniteDimensional ℝ E]
    (M : Set E) (x v : E) :
    (embeddedTangentSubspace M x).starProjection v +
      (embeddedNormalSubspace M x).starProjection v = v := by
  rw [embeddedNormalSubspace_def]
  exact (embeddedTangentSubspace M x).starProjection_add_starProjection_orthogonal v

end EmbeddedNormal

section TangentEquivalence

/-- On `EuclideanSpace ℝ (Fin n)`, `Optimization.embeddedTangentSubspace` coincides with
`Manifold.euclideanTangentSubspace`. -/
theorem embeddedTangentSubspace_eq_euclideanTangentSubspace {n : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    embeddedTangentSubspace M x = Manifold.euclideanTangentSubspace M x := by
  ext v
  rw [mem_embeddedTangentSubspace_iff]
  have hv :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) x).symm v =
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    NormedSpace.fromTangentSpace_symm_apply x v
  rw [hv]
  exact Manifold.mem_submanifoldTangentSubspace_iff_mem_euclideanTangentSubspace

/-- When `M` is locally cut out near `x ∈ M ∩ V` as the zero locus `{z ∈ V | Ψ z = 0}` of a $C^m$
(`1 ≤ m`) map `Ψ : E → G` into a finite-dimensional normed space with surjective Fréchet
derivative at `x`, `Optimization.embeddedTangentSubspace M x` equals `ker (fderiv ℝ Ψ x)`. -/
theorem embeddedTangentSubspace_eq_ker_fderiv
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {m : ℕ∞ω} (hm : 1 ≤ m) {M V : Set E} {x : E} {Ψ : E → G}
    (hV : IsOpen V) (hxV : x ∈ V) (hxM : x ∈ M)
    (hΨ : ContDiffOn ℝ m Ψ V) (hMV : M ∩ V = {z ∈ V | Ψ z = 0})
    (hsurj : Function.Surjective (fderiv ℝ Ψ x)) :
    embeddedTangentSubspace M x = LinearMap.ker (fderiv ℝ Ψ x).toLinearMap := by
  ext v
  have hsurj_mf : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) Ψ x) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (Ψ x)).symm.surjective.comp
      (hsurj.comp (NormedSpace.fromTangentSpace x).surjective)
  rw [mem_embeddedTangentSubspace_iff,
    Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (I := 𝓘(ℝ, E)) hm hV hxV hxM (contMDiffOn_iff_contDiffOn.2 hΨ) hMV hsurj_mf]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [map_eq_zero_iff _ (NormedSpace.fromTangentSpace (Ψ x)).symm.injective]

end TangentEquivalence

section CurveVelocities

/-- The **tangent velocity set** of `M ⊆ E` at `x : E`: the set of initial velocities `γ'(0)` of
$C^1$ curves `γ : (-ε, ε) → M` satisfying `γ 0 = x`. -/
def tangentVelocitySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (x : E) : Set E :=
  {v | ∃ γ : ℝ → E, ∃ ε : ℝ, 0 < ε ∧
    ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧ γ 0 = x ∧ HasDerivAt γ v 0}

/-- Definitional unfolding of `Optimization.tangentVelocitySet`. -/
theorem tangentVelocitySet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (x : E) :
    tangentVelocitySet M x =
      {v | ∃ γ : ℝ → E, ∃ ε : ℝ, 0 < ε ∧
        ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧
          (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧ γ 0 = x ∧ HasDerivAt γ v 0} := by
  rfl

/-- Membership characterization for `Optimization.tangentVelocitySet`. -/
@[simp, grind =]
theorem mem_tangentVelocitySet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {x v : E} :
    v ∈ tangentVelocitySet M x ↔
      ∃ γ : ℝ → E, ∃ ε : ℝ, 0 < ε ∧
        ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧
          (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧ γ 0 = x ∧ HasDerivAt γ v 0 := by
  rfl

/-- At every point `x` where `M` is an embedded $C^m$ (`1 ≤ m`) submanifold around `x` in a
finite-dimensional real inner product space, the tangent velocity set coincides with the embedded
tangent subspace: `Optimization.tangentVelocitySet M x = Optimization.embeddedTangentSubspace M x`.
-/
theorem tangentVelocitySet_eq_embeddedTangentSubspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞ω} (hm : 1 ≤ m) {M : Set E} {x : E}
    (hM : VariationalAnalysis.IsSubmanifoldAround m M x) :
    tangentVelocitySet M x = (embeddedTangentSubspace M x : Set E) := by
  refine Subset.antisymm ?_ ?_
  · rintro v hv
    rw [mem_tangentVelocitySet_iff] at hv
    rcases hv with ⟨γ, ε, hε, -, hγ_mem, hγ0, hγd⟩
    rcases hM with ⟨hxM, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
    have hker := embeddedTangentSubspace_eq_ker_fderiv hm hV hxV hxM hΨ hMV (hsurj x hxV)
    rw [SetLike.mem_coe, hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hm0 : m ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hm
    have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      ((hΨ.contDiffAt (hV.mem_nhds hxV)).differentiableAt hm0).hasFDerivAt
    have hcomp : HasDerivAt (Ψ ∘ γ) ((fderiv ℝ Ψ x) v) 0 := by
      have hfd' : HasFDerivAt Ψ (fderiv ℝ Ψ x) (γ 0) := by rwa [hγ0]
      exact hfd'.comp_hasDerivAt 0 hγd
    have hIoo : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
    have hV_nhds : γ ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hγd.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hV.mem_nhds hxV)
    have hev : (Ψ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : EuclideanSpace ℝ (Fin k)) := by
      filter_upwards [Filter.inter_mem hIoo hV_nhds] with t ⟨htIoo, htV⟩
      have htMV : γ t ∈ M ∩ V := ⟨hγ_mem t htIoo, htV⟩
      rw [hMV] at htMV
      exact htMV.2
    have hzero : HasDerivAt (Ψ ∘ γ) 0 0 := (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
    exact hcomp.unique hzero
  · intro v hv
    have hxM : x ∈ M := hM.mem
    obtain ⟨d, V, hV, hxV, hMV_emb⟩ := hM.exists_isOpen_isEmbeddedSubmanifold hm
    obtain ⟨e, hx_src, hslice, he, hesymm⟩ :=
      ((Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, E) m d (M ∩ V)).1 hMV_emb).2 x ⟨hxM, hxV⟩
    have hv_inter : v ∈ embeddedTangentSubspace (M ∩ V) x := by
      rwa [mem_embeddedTangentSubspace_iff,
        Manifold.submanifoldTangentSubspace_inter_isOpen hV hxV,
        ← mem_embeddedTangentSubspace_iff]
    have hv2 : (fderiv ℝ e x v).2 = 0 :=
      (mem_embeddedTangentSubspace_iff_ker_snd_fderiv (M := M ∩ V) hm hx_src ⟨hxM, hxV⟩ hslice
        he hesymm).1 hv_inter
    let F := Fin d → ℝ
    let G := Fin (Module.finrank ℝ E - d) → ℝ
    let u : F := (fderiv ℝ e x v).1
    let c : ℝ → F × G := fun t ↦ ((e x).1 + t • u, 0)
    let γ : ℝ → E := fun t ↦ e.symm (c t)
    have hc0 : c 0 = e x := by
      simpa only [c, zero_smul, add_zero] using hslice.mk_fst_zero_eq hx_src ⟨hxM, hxV⟩
    have hc_cont : Continuous c := by fun_prop
    have hc_nhds : c ⁻¹' e.target ∈ 𝓝 (0 : ℝ) := by
      refine hc_cont.continuousAt.preimage_mem_nhds ?_
      rw [hc0]
      exact e.open_target.mem_nhds (e.map_source hx_src)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hc_nhds
    have hIoo_sub : Set.Ioo (-ε) ε ⊆ c ⁻¹' e.target := by
      intro t ht
      exact hball (by simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using ht)
    rw [mem_tangentVelocitySet_iff]
    refine ⟨γ, ε, hε, ?_, ?_, ?_, ?_⟩
    · have hc_cd : ContDiff ℝ 1 c :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
      have hesymm_cd : ContDiffOn ℝ 1 e.symm e.target :=
        (contMDiffOn_iff_contDiffOn.1 hesymm).of_le hm
      exact hesymm_cd.comp hc_cd.contDiffOn hIoo_sub
    · intro t ht
      exact (hslice.symm_mk_zero_mem (hIoo_sub ht)).1
    · dsimp [γ]
      rw [hc0]
      exact e.left_inv hx_src
    · obtain ⟨-, hesd, hcomp1, -⟩ := Manifold.sliceChart_fderiv_inv hm hx_src he hesymm
      have hc_deriv : HasDerivAt c (u, (0 : G)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (e x).1 + t • u) u 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (e x).1
        exact h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : G))
      have hesd' : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (c 0) := by
        rw [hc0]
        exact hesd.hasFDerivAt
      have hγ_deriv : HasDerivAt γ ((fderiv ℝ e.symm (e x)) (u, 0)) 0 :=
        hesd'.comp_hasDerivAt 0 hc_deriv
      have huv : (u, (0 : G)) = fderiv ℝ e x v := Prod.ext rfl hv2.symm
      have heq : (fderiv ℝ e.symm (e x)) (u, 0) = v := by
        rw [huv]
        exact DFunLike.congr_fun hcomp1 v
      rwa [heq] at hγ_deriv

end CurveVelocities

end Optimization

/-! ### 3. Integral-Representation Differentiation on `[0, ∞)` -/

namespace MeasureTheory

/-- If `y : ℝ → E` is interval integrable on `[0, t]` for all `t ≥ 0` and
`x t = x 0 + ∫ τ in 0..t, y τ` for all `t ≥ 0` in a Banach space `E`, then `HasDerivAt x (y t) t`
holds for Lebesgue almost every `t ∈ (0, ∞)`. -/
theorem ae_hasDerivAt_of_eq_add_intervalIntegral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x y : ℝ → E}
    (hy : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable y volume 0 t)
    (hx : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ τ in (0 : ℝ)..t, y τ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), HasDerivAt x (y t) t := by
  have hUnion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) (n + 1 : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, by linarith⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hUnion, ae_restrict_iUnion_iff]
  intro n
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hae := (hy (n + 1 : ℝ) (by positivity)).ae_hasDerivAt_integral
  filter_upwards [hae] with t ht htIoo
  have htu : t ∈ Set.uIcc (0 : ℝ) (n + 1 : ℝ) := by
    rw [Set.uIcc_of_le (by positivity)]
    exact ⟨htIoo.1.le, htIoo.2.le⟩
  have h0u : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) (n + 1 : ℝ) := by
    rw [Set.uIcc_of_le (by positivity)]
    exact ⟨le_rfl, by positivity⟩
  have hint : HasDerivAt (fun s : ℝ ↦ x 0 + ∫ τ in (0 : ℝ)..s, y τ) (y t) t :=
    (ht htu 0 h0u).const_add (x 0)
  have heq : (fun s : ℝ ↦ x 0 + ∫ τ in (0 : ℝ)..s, y τ) =ᶠ[𝓝 t] x := by
    filter_upwards [isOpen_Ioi.mem_nhds htIoo.1] with s hs
    exact (hx s (le_of_lt hs)).symm
  exact hint.congr_of_eventuallyEq heq.symm

/-- If `y : ℝ → E` is interval integrable on `[0, t]` for all `t ≥ 0` and
`x t = x 0 + ∫ τ in 0..t, y τ` for all `t ≥ 0` in a Banach space `E`, then `HasDerivAt x (y t) t`
holds for Lebesgue almost every `t ∈ [0, ∞)`. -/
theorem ae_hasDerivAt_of_eq_add_intervalIntegral_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x y : ℝ → E}
    (hy : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable y volume 0 t)
    (hx : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ τ in (0 : ℝ)..t, y τ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), HasDerivAt x (y t) t := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  exact ae_hasDerivAt_of_eq_add_intervalIntegral_Ioi hy hx

end MeasureTheory

/-! ### 4. Nontrivial Planar Witnesses -/

namespace Optimization

section Witnesses

/-- Positive and negative witness on the unit circle `S = Metric.sphere (0 : ℝ²) 1` at `e₀`:
the tangent subspace is spanned by `e₁` and the embedded normal subspace is spanned by `e₀`, so
`e₀` lies in `embeddedNormalSubspace S e₀` whereas `e₁` does not. -/
theorem embeddedNormalSubspace_unitCircle_e0 :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₀ ∈ embeddedNormalSubspace S e₀ ∧
      e₁ ∉ embeddedNormalSubspace S e₀ ∧
      embeddedTangentSubspace S e₀ = Submodule.span ℝ {e₁} ∧
      embeddedNormalSubspace S e₀ = Submodule.span ℝ {e₀} := by
  intro S e₀ e₁
  have he₀ : e₀ ∈ S := by simp [S, e₀]
  have hmem_tan : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ embeddedTangentSubspace S e₀ ↔ v 0 = 0 := fun v ↦ by
    rw [embeddedTangentSubspace_unitSphere he₀ v]
    simp [e₀, EuclideanSpace.inner_single_left]
  have htan : embeddedTangentSubspace S e₀ = Submodule.span ℝ {e₁} := by
    ext v
    rw [hmem_tan v, Submodule.mem_span_singleton]
    constructor
    · intro hv0
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i <;> simp [e₁, hv0]
    · rintro ⟨c, rfl⟩
      simp [e₁]
  have hnorm : embeddedNormalSubspace S e₀ = Submodule.span ℝ {e₀} := by
    ext v
    rw [mem_embeddedNormalSubspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv1 : v 1 = 0 := by
        have h := hv e₁ ((hmem_tan e₁).2 (by simp [e₁]))
        simpa [e₁, EuclideanSpace.inner_single_left] using h
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [e₀, hv1]
    · rintro ⟨c, rfl⟩ u hu
      have hu0 : u 0 = 0 := (hmem_tan u).1 hu
      simp [e₀, real_inner_smul_right, EuclideanSpace.inner_single_right, hu0]
  have he₀_mem : e₀ ∈ embeddedNormalSubspace S e₀ := by
    rw [hnorm]
    exact Submodule.subset_span rfl
  have he₁_notMem : e₁ ∉ embeddedNormalSubspace S e₀ := by
    intro h
    have h0 := mem_embeddedNormalSubspace_iff.1 h e₁ ((hmem_tan e₁).2 (by simp [e₁]))
    simp [e₁] at h0
  exact ⟨he₀_mem, he₁_notMem, htan, hnorm⟩

/-- Concrete curve-velocity witness on the unit circle `S = Metric.sphere (0 : ℝ²) 1` at `e₀`:
`tangentVelocitySet S e₀` equals `embeddedTangentSubspace S e₀`, containing `e₁` and excluding
`e₀`. -/
theorem tangentVelocitySet_unitCircle_e0 :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    tangentVelocitySet S e₀ = (embeddedTangentSubspace S e₀ : Set _) ∧
      e₁ ∈ tangentVelocitySet S e₀ ∧ e₀ ∉ tangentVelocitySet S e₀ := by
  intro S e₀ e₁
  have he₀ : e₀ ∈ S := by simp [S, e₀]
  have hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤ 1 S := by
    have h := isEmbeddedSubmanifold_unitSphere (E := EuclideanSpace ℝ (Fin 2)) (by simp)
    simpa [finrank_euclideanSpace_fin] using h
  have hsub := hS.isSubmanifoldAround (by simp) he₀
  have hvel := tangentVelocitySet_eq_embeddedTangentSubspace (le_top : (1 : ℕ∞ω) ≤ ⊤) hsub
  refine ⟨hvel, ?_, ?_⟩
  · rw [hvel, SetLike.mem_coe, embeddedTangentSubspace_unitSphere he₀]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  · rw [hvel, SetLike.mem_coe, embeddedTangentSubspace_unitSphere he₀]
    simp [e₀]

/-- Concrete interval-integral differentiation witness on `(0, ∞)`: the quadratic curve
`x t = e₀ + (t ^ 2 / 2) • e₁` satisfies `x t = x 0 + ∫ τ in 0..t, τ • e₁`, and hence
`HasDerivAt x (t • e₁) t` almost everywhere on `Set.Ioi 0`. -/
theorem ae_hasDerivAt_quadratic_curve_Ioi :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + (t ^ 2 / 2) • e₁
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₁
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), HasDerivAt x (y t) t := by
  intro e₀ e₁ x y
  refine ae_hasDerivAt_of_eq_add_intervalIntegral_Ioi ?_ ?_
  · intro t _
    exact (continuous_id.smul continuous_const).intervalIntegrable 0 t
  · intro t _
    have hint : ∫ τ in (0 : ℝ)..t, y τ = (∫ τ in (0 : ℝ)..t, τ) • e₁ := by
      simpa only [y] using intervalIntegral.integral_smul_const (f := fun τ : ℝ ↦ τ) e₁
    rw [hint, integral_id, zero_pow two_ne_zero, sub_zero, show x 0 = e₀ by simp [x]]

end Witnesses

end Optimization

end
