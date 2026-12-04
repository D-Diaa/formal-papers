/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.RiemannianGradient.EmbeddedRetraction
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Embedded-Submanifold Normal Subspaces, Variational Normal Cones, and Projection Continuity

First-order variational geometry of a $C^r$ ($r \ge 1$) submanifold $\mathcal{M}$ embedded in a
real inner product space $E$:

1. **Embedded normal subspace and orthogonal projection API**:
   `Optimization.embeddedNormalSubspace M x` is the orthogonal complement
   $(\mathrm{T}_x\mathcal{M})^\perp \le E$ of `Optimization.embeddedTangentSubspace M x`.
   In finite dimensions, orthogonal projection onto $\mathrm{T}_x\mathcal{M}$ vanishes precisely
   on $\mathrm{N}_x\mathcal{M}$
   (`Optimization.embeddedTangentSubspace_starProjection_eq_zero_iff`), giving the primal
   first-order stationarity equivalence
   `(∃ n ∈ embeddedNormalSubspace M x, v + n = 0) ↔`
   `(embeddedTangentSubspace M x).starProjection v = 0`
   (`Optimization.exists_add_eq_zero_embeddedNormalSubspace_iff`) and the normal residual
   `v - (embeddedTangentSubspace M x).starProjection v ∈ embeddedNormalSubspace M x`
   (`Optimization.sub_starProjection_mem_embeddedNormalSubspace`).
2. **Variational normal cone identification and Clarke/Mordukhovich normality**:
   for any $C^r$ ($1 \le r$) embedded submanifold $\mathcal{M} \subseteq E$ of a finite-dimensional
   real inner product space $E$ and every $x \in \mathcal{M}$, both the primal Fréchet normal cone
   and the primal limiting (Mordukhovich) normal cone coincide with the linear normal subspace
   $\mathrm{N}_x\mathcal{M}$
   (`Optimization.innerFrechetNormalCone_eq_embeddedNormalSubspace`,
   `Optimization.innerLimitingNormalCone_eq_embeddedNormalSubspace`), so $\mathcal{M}$ is normally
   regular at every point (`Optimization.isNormallyRegularAt_of_isEmbeddedSubmanifold`).
3. **Continuity of tangent and normal orthogonal projections and outer semicontinuity**:
   on any $C^r$ ($1 \le r$) embedded submanifold $\mathcal{M}$ in finite dimensions, the orthogonal
   projection maps $x \mapsto \mathrm{P}_{\mathrm{T}_x\mathcal{M}}$ and
   $x \mapsto \mathrm{P}_{\mathrm{N}_x\mathcal{M}}$ are continuous on $\mathcal{M}$ in operator
   norm (`Optimization.continuousOn_embeddedTangentSubspace_starProjection`,
   `Optimization.continuousOn_embeddedNormalSubspace_starProjection`), proved via the local
   submersion Gram formula $\mathrm{P}_{\mathrm{N}_z\mathcal{M}} = L(z)^* (L(z) L(z)^*)^{-1} L(z)$.
   Consequently, the normal bundle has closed graph along $\mathcal{M}$
   (`Optimization.mem_embeddedNormalSubspace_of_tendsto`).
4. **Concrete witnesses**:
   the ambient space (`Optimization.embeddedNormalSubspace_univ`), the unit sphere
   $\mathbb{S}^{n-1} \subset E$ (`Optimization.embeddedNormalSubspace_unitSphere`,
   `Optimization.mem_embeddedNormalSubspace_unitSphere`), and the round 2-sphere
   $\mathbb{S}^2 \subset \mathbb{R}^3$ (`Optimization.innerLimitingNormalCone_unitSphere_witness`).

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.embeddedNormalSubspace`, `Optimization.embeddedNormalSubspace_def`,
  `Optimization.mem_embeddedNormalSubspace_iff`,
  `Optimization.mem_embeddedNormalSubspace_iff_inner`,
  `Optimization.embeddedTangentSubspace_starProjection_eq_zero_iff`,
  `Optimization.exists_add_eq_zero_embeddedNormalSubspace_iff`,
  `Optimization.sub_starProjection_mem_embeddedNormalSubspace`.
* `Optimization.innerFrechetNormalCone_eq_embeddedNormalSubspace`,
  `Optimization.innerLimitingNormalCone_eq_embeddedNormalSubspace`,
  `Optimization.isNormallyRegularAt_of_isEmbeddedSubmanifold`.
* `Optimization.continuousOn_embeddedNormalSubspace_starProjection`,
  `Optimization.continuousOn_embeddedTangentSubspace_starProjection`,
  `Optimization.mem_embeddedNormalSubspace_of_tendsto`.
* `Optimization.embeddedNormalSubspace_univ`,
  `Optimization.embeddedNormalSubspace_unitSphere`,
  `Optimization.mem_embeddedNormalSubspace_unitSphere`,
  `Optimization.innerLimitingNormalCone_unitSphere_witness`.
-/

public section

open Filter Manifold Metric Module Set Topology VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Optimization

/-! ### 1. Embedded normal subspace and orthogonal projection API -/

section EmbeddedNormalSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **embedded normal subspace** of a subset `M ⊆ E` at `x : E`, defined as the orthogonal
complement `(embeddedTangentSubspace M x)ᗮ` inside the ambient inner product space `E`. -/
def embeddedNormalSubspace (M : Set E) (x : E) : Submodule ℝ E :=
  (embeddedTangentSubspace M x)ᗮ

/-- Definitional unfolding of `Optimization.embeddedNormalSubspace`. -/
theorem embeddedNormalSubspace_def (M : Set E) (x : E) :
    embeddedNormalSubspace M x = (embeddedTangentSubspace M x)ᗮ := by
  rfl

/-- Membership characterization of `Optimization.embeddedNormalSubspace` via orthogonality to
`embeddedTangentSubspace M x`. -/
@[simp, grind =]
theorem mem_embeddedNormalSubspace_iff {M : Set E} {x v : E} :
    v ∈ embeddedNormalSubspace M x ↔ ∀ w ∈ embeddedTangentSubspace M x, ⟪w, v⟫_ℝ = 0 := by
  rw [embeddedNormalSubspace_def, Submodule.mem_orthogonal]

/-- Equivalent inner-product characterization of `Optimization.embeddedNormalSubspace` with `v` in
the left slot. -/
theorem mem_embeddedNormalSubspace_iff_inner {M : Set E} {x v : E} :
    v ∈ embeddedNormalSubspace M x ↔ ∀ w ∈ embeddedTangentSubspace M x, ⟪v, w⟫_ℝ = 0 := by
  rw [mem_embeddedNormalSubspace_iff]
  exact forall₂_congr fun _ _ ↦ by rw [real_inner_comm]

variable [FiniteDimensional ℝ E]

/-- Orthogonal projection onto `embeddedTangentSubspace M x` vanishes at `v` if and only if
`v ∈ embeddedNormalSubspace M x`. -/
theorem embeddedTangentSubspace_starProjection_eq_zero_iff {M : Set E} {x v : E} :
    (embeddedTangentSubspace M x).starProjection v = 0 ↔ v ∈ embeddedNormalSubspace M x := by
  rw [embeddedNormalSubspace_def, Submodule.starProjection_apply_eq_zero_iff]

/-- First-order variational stationarity equivalence on an embedded submanifold: `v` admits a
normal vector `n ∈ N_x M` with `v + n = 0` iff the tangential projection of `v` vanishes. -/
theorem exists_add_eq_zero_embeddedNormalSubspace_iff {M : Set E} {x v : E} :
    (∃ n ∈ embeddedNormalSubspace M x, v + n = 0) ↔
      (embeddedTangentSubspace M x).starProjection v = 0 := by
  rw [embeddedTangentSubspace_starProjection_eq_zero_iff]
  constructor
  · rintro ⟨n, hn, hsum⟩
    have hv : v = -n := eq_neg_of_add_eq_zero_left hsum
    rw [hv]
    exact (embeddedNormalSubspace M x).neg_mem hn
  · intro hv
    exact ⟨-v, (embeddedNormalSubspace M x).neg_mem hv, add_neg_cancel v⟩

/-- The normal residual `v - P_{T_x M}(v)` belongs to `embeddedNormalSubspace M x`. -/
theorem sub_starProjection_mem_embeddedNormalSubspace (M : Set E) (x v : E) :
    v - (embeddedTangentSubspace M x).starProjection v ∈ embeddedNormalSubspace M x := by
  rw [embeddedNormalSubspace_def, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.starProjection_apply_mem (embeddedTangentSubspace M x)ᗮ v

end EmbeddedNormalSubspace

/-! ### 2. Normal cone identification and normal regularity for `C^r` embedded submanifolds -/

section NormalConeIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma innerFrechetNormalCone_eq_of_inter_nhds {S₁ S₂ U : Set E} {x : E}
    (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerFrechetNormalCone S₁ x = innerFrechetNormalCone S₂ x := by
  have hx_iff : x ∈ S₁ ↔ x ∈ S₂ := by
    simpa [mem_inter_iff, mem_of_mem_nhds hU] using congrArg (x ∈ ·) hEq
  have hnhds : 𝓝[S₁] x = 𝓝[S₂] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU)]
  ext v
  simp only [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff, hx_iff, hnhds]

private lemma innerLimitingNormalCone_eq_of_inter_nhds [CompleteSpace E] {S₁ S₂ U : Set E} {x : E}
    (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerLimitingNormalCone S₁ x = innerLimitingNormalCone S₂ x := by
  suffices hsub : ∀ {A B : Set E}, A ∩ U = B ∩ U →
      innerLimitingNormalCone A x ⊆ innerLimitingNormalCone B x from
    Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB v hv
  rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv ⊢
  rcases hv with ⟨u, w, huA, hu, hw, hmem⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hU))
  refine ⟨fun n ↦ u (n + N), fun n ↦ w (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), hw.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
  · exact (hAB ▸ ⟨huA (n + N), interior_subset (hN _ (Nat.le_add_left N n))⟩ :
      u (n + N) ∈ B ∩ U).1
  · have hUn : U ∈ 𝓝 (u (n + N)) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset
    rw [← innerFrechetNormalCone_eq_of_inter_nhds hUn hAB]
    exact hmem (n + N)

private lemma range_adjoint_eq_orthogonal_ker_fd [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] G) :
    (Set.range (ContinuousLinearMap.adjoint L)) = ((LinearMap.ker L.toLinearMap)ᗮ : Set E) := by
  have hclosed : IsClosed ((ContinuousLinearMap.adjoint L).range : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  have hcl : (ContinuousLinearMap.adjoint L).range.topologicalClosure =
      (ContinuousLinearMap.adjoint L).range := hclosed.submodule_topologicalClosure_eq
  have horth : (LinearMap.ker L.toLinearMap)ᗮ = (ContinuousLinearMap.adjoint L).range := by
    have h := ContinuousLinearMap.orthogonal_ker L
    rw [hcl] at h
    exact h
  rw [horth]
  rfl

/-- Local Euclidean submersion extracted from
`Manifold.IsEmbeddedSubmanifold.exists_local_submersion`, with codomain
`EuclideanSpace ℝ (Fin (finrank ℝ E - d))`. -/
private lemma exists_local_euclidean_submersion {r : ℕ∞ω} {d : ℕ} {M : Set E} {x : E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) (hx : x ∈ M) :
    ∃ (U : Set E) (Φ : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))),
      IsOpen U ∧ x ∈ U ∧
      ContDiffAt ℝ 1 Φ x ∧
      M ∩ U = (Φ ⁻¹' {(0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d)))}) ∩ U ∧
      Function.Surjective (fderiv ℝ Φ x) ∧
      LinearMap.ker (fderiv ℝ Φ x).toLinearMap = embeddedTangentSubspace M x := by
  obtain ⟨U, g, hU, hxU, hg_mdiff, hMU, hsurj_g, hker_g⟩ := hM.exists_local_submersion hr hx
  let k := Module.finrank ℝ E - d
  let equiv : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let Φ : E → EuclideanSpace ℝ (Fin k) := fun z ↦ equiv (g z)
  have hg_cd : ContDiffOn ℝ 1 g U := (contMDiffOn_iff_contDiffOn.mp hg_mdiff).of_le hr
  have hg_cdAt : ContDiffAt ℝ 1 g x := hg_cd.contDiffAt (hU.mem_nhds hxU)
  have hΦ_cdAt : ContDiffAt ℝ 1 Φ x := equiv.contDiff.contDiffAt.comp x hg_cdAt
  have hΦ_fderiv : fderiv ℝ Φ x = (equiv : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp
      (fderiv ℝ g x) := by
    have hg_diff : DifferentiableAt ℝ g x := hg_cdAt.differentiableAt (by simp)
    exact (equiv.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
  have hsurj_Φ : Function.Surjective (fderiv ℝ Φ x) := by
    rw [hΦ_fderiv]
    have hsurj_fg : Function.Surjective (fderiv ℝ g x) := by
      intro w
      obtain ⟨v, hv⟩ := hsurj_g ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm w)
      refine ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) x v, ?_⟩
      rw [mfderiv_eq_fderiv] at hv
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.injective hv
    exact equiv.surjective.comp hsurj_fg
  have hker_Φ : LinearMap.ker (fderiv ℝ Φ x).toLinearMap = embeddedTangentSubspace M x := by
    ext v
    rw [mem_embeddedTangentSubspace_iff, ← hker_g]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_fderiv,
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [map_eq_zero_iff _ equiv.injective,
      map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.injective]
  refine ⟨U, Φ, hU, hxU, hΦ_cdAt, ?_, hsurj_Φ, hker_Φ⟩
  rw [hMU]
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, Φ]
  exact ⟨fun ⟨hzU, hgz⟩ ↦ ⟨by simp [hgz], hzU⟩,
    fun ⟨hΦz, hzU⟩ ↦ ⟨hzU, equiv.injective (by simpa [map_zero] using hΦz)⟩⟩

variable [FiniteDimensional ℝ E]

/-- **Primal Fréchet normal cone of a $C^r$ (`1 ≤ r`) embedded submanifold**: at every `x ∈ M`,
`VariationalAnalysis.innerFrechetNormalCone M x` equals the linear normal subspace
`embeddedNormalSubspace M x`. -/
theorem innerFrechetNormalCone_eq_embeddedNormalSubspace {r : ℕ∞ω} {d : ℕ} {M : Set E} {x : E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) (hx : x ∈ M) :
    VariationalAnalysis.innerFrechetNormalCone M x = (embeddedNormalSubspace M x : Set E) := by
  obtain ⟨U, Φ, hU, hxU, hΦ_cd, hMU, hsurj, hker⟩ :=
    exists_local_euclidean_submersion hr hM hx
  have hΦx : Φ x = 0 := by
    have hx' : x ∈ (Φ ⁻¹' {0}) ∩ U := hMU ▸ ⟨hx, hxU⟩
    exact hx'.1
  rw [innerFrechetNormalCone_eq_of_inter_nhds (hU.mem_nhds hxU) hMU,
    innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hΦ_cd hsurj,
    hΦx, innerFrechetNormalCone_singleton_self, Set.image_univ,
    range_adjoint_eq_orthogonal_ker_fd, hker, embeddedNormalSubspace_def]

/-- **Primal limiting (Mordukhovich) normal cone of a $C^r$ (`1 ≤ r`) embedded submanifold**: at
every `x ∈ M`, `VariationalAnalysis.innerLimitingNormalCone M x` equals the linear normal subspace
`embeddedNormalSubspace M x`. -/
theorem innerLimitingNormalCone_eq_embeddedNormalSubspace {r : ℕ∞ω} {d : ℕ} {M : Set E} {x : E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) (hx : x ∈ M) :
    VariationalAnalysis.innerLimitingNormalCone M x = (embeddedNormalSubspace M x : Set E) := by
  obtain ⟨U, Φ, hU, hxU, hΦ_cd, hMU, hsurj, hker⟩ :=
    exists_local_euclidean_submersion hr hM hx
  have hΦx : Φ x = 0 := by
    have hx' : x ∈ (Φ ⁻¹' {0}) ∩ U := hMU ▸ ⟨hx, hxU⟩
    exact hx'.1
  have hclosed : ∃ W ∈ 𝓝 (Φ x), IsClosed (({0} : Set _) ∩ W) :=
    ⟨Set.univ, Filter.univ_mem, by simp⟩
  rw [innerLimitingNormalCone_eq_of_inter_nhds (hU.mem_nhds hxU) hMU,
    innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΦ_cd
      (by simp [hΦx]) hclosed hsurj,
    hΦx, innerLimitingNormalCone_singleton_self, Set.image_univ,
    range_adjoint_eq_orthogonal_ker_fd, hker, embeddedNormalSubspace_def]

/-- Every $C^r$ (`1 ≤ r`) embedded submanifold `M ⊆ E` of a finite-dimensional real inner product
space is **normally regular** (`VariationalAnalysis.IsNormallyRegularAt`) at every `x ∈ M`. -/
theorem isNormallyRegularAt_of_isEmbeddedSubmanifold {r : ℕ∞ω} {d : ℕ} {M : Set E} {x : E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) (hx : x ∈ M) :
    VariationalAnalysis.IsNormallyRegularAt M x := by
  rw [isNormallyRegularAt_iff]
  refine ⟨hx, ?_⟩
  have hinner : innerLimitingNormalCone M x = innerFrechetNormalCone M x := by
    rw [innerLimitingNormalCone_eq_embeddedNormalSubspace hr hM hx,
      innerFrechetNormalCone_eq_embeddedNormalSubspace hr hM hx]
  ext ξ
  let v : E := (InnerProductSpace.toDual ℝ E).symm ξ
  have hξ : ξ = innerSL ℝ v := by
    ext w
    change ξ w = ⟪v, w⟫_ℝ
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := ξ)).symm
  rw [hξ]
  exact Set.ext_iff.mp hinner v

end NormalConeIdentification

/-! ### 3. Continuity of tangent and normal orthogonal projections and outer semicontinuity -/

section ProjectionContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a surjective linear map `L : E →L[ℝ] G` between finite-dimensional real inner product
spaces, the Gram operator `L ∘ L† : G →L[ℝ] G` is a unit in the Banach algebra `G →L[ℝ] G`. -/
private lemma isUnit_comp_adjoint_of_surjective
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {L : E →L[ℝ] G} (hL : Function.Surjective L) :
    IsUnit (L.comp (ContinuousLinearMap.adjoint L)) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (L.comp (ContinuousLinearMap.adjoint L)) := by
    have hker : LinearMap.ker (L.comp (ContinuousLinearMap.adjoint L)).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have h0 : L ((ContinuousLinearMap.adjoint L) u) = 0 := hu
      have hnorm : ‖(ContinuousLinearMap.adjoint L) u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, h0,
          inner_zero_right]
      have hadj0 : (ContinuousLinearMap.adjoint L) u = 0 := by
        have hsq : ‖(ContinuousLinearMap.adjoint L) u‖ = 0 := sq_eq_zero_iff.mp hnorm
        exact norm_eq_zero.mp hsq
      exact ext_inner_left ℝ fun w ↦ by
        obtain ⟨v, rfl⟩ := hL w
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj0, inner_zero_right, inner_zero_right]
    exact LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩

/-- Explicit Gram projection formula: if `L : E →L[ℝ] G` is surjective between finite-dimensional
real inner product spaces, then orthogonal projection onto `(ker L)ᗮ` is
`L† ∘ (L ∘ L†)⁻¹ ∘ L`. -/
private lemma starProjection_orthogonal_ker_eq_gram
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {L : E →L[ℝ] G} (hL : Function.Surjective L) :
    (LinearMap.ker L.toLinearMap)ᗮ.starProjection =
      (ContinuousLinearMap.adjoint L).comp
        ((Ring.inverse (L.comp (ContinuousLinearMap.adjoint L))).comp L) := by
  set K : Submodule ℝ E := LinearMap.ker L.toLinearMap
  set A : G →L[ℝ] G := L.comp (ContinuousLinearMap.adjoint L)
  have hA : IsUnit A := isUnit_comp_adjoint_of_surjective hL
  ext v
  have hdecomp : v = K.starProjection v + Kᗮ.starProjection v :=
    (Submodule.starProjection_add_starProjection_orthogonal v).symm
  have h1 : L (K.starProjection v) = 0 := Submodule.starProjection_apply_mem K v
  have h2_mem : Kᗮ.starProjection v ∈ (Kᗮ : Set E) := Submodule.starProjection_apply_mem Kᗮ v
  rw [← range_adjoint_eq_orthogonal_ker_fd L] at h2_mem
  rcases h2_mem with ⟨u, hu⟩
  have hLv : L v = A u := by
    conv_lhs => rw [hdecomp]
    rw [map_add, h1, zero_add, ← hu]
    rfl
  have hinv : Ring.inverse A (A u) = u := by
    have hmul : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
    exact DFunLike.congr_fun hmul u
  change Kᗮ.starProjection v = (ContinuousLinearMap.adjoint L) ((Ring.inverse A) (L v))
  rw [hLv, hinv, hu]

omit [FiniteDimensional ℝ E] in
/-- At any point `z ∈ e.source` of a `C^r` (`1 ≤ r`) slice chart `e : OpenPartialHomeomorph E
(F × G)` with `C^r` inverse, the derivative of the normal-coordinate component `z ↦ (e z).2` is
surjective. -/
private lemma surjective_fderiv_snd_of_sliceChart
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} (hr : 1 ≤ r) {e : OpenPartialHomeomorph E (F × G)} {z : E}
    (hz : z ∈ e.source)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    Function.Surjective (fderiv ℝ (fun y ↦ (e y).2) z) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have he_cd : ContDiffAt ℝ r e z :=
    (contMDiffOn_iff_contDiffOn.mp he).contDiffAt (e.open_source.mem_nhds hz)
  have hesymm_cd : ContDiffAt ℝ r e.symm (e z) :=
    (contMDiffOn_iff_contDiffOn.mp hesymm).contDiffAt (e.open_target.mem_nhds (e.map_source hz))
  have he_diff : DifferentiableAt ℝ e z := he_cd.differentiableAt hr0
  have hesymm_diff : DifferentiableAt ℝ e.symm (e z) := hesymm_cd.differentiableAt hr0
  have hcomp_id : (e ∘ e.symm) =ᶠ[𝓝 (e z)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with w hw
    exact e.right_inv hw
  have hderiv_comp : (fderiv ℝ e z).comp (fderiv ℝ e.symm (e z)) =
      ContinuousLinearMap.id ℝ (F × G) := by
    have h1 : HasFDerivAt (e ∘ e.symm)
        ((fderiv ℝ e (e.symm (e z))).comp (fderiv ℝ e.symm (e z))) (e z) := by
      have he_at : DifferentiableAt ℝ e (e.symm (e z)) := by rwa [e.left_inv hz]
      exact he_at.hasFDerivAt.comp (e z) hesymm_diff.hasFDerivAt
    have h2 : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℝ (F × G)) (e z) :=
      (hasFDerivAt_id (e z)).congr_of_eventuallyEq hcomp_id
    have heq := h1.unique h2
    rwa [e.left_inv hz] at heq
  have hsnd_fderiv : fderiv ℝ (fun y ↦ (e y).2) z =
      (ContinuousLinearMap.snd ℝ F G).comp (fderiv ℝ e z) :=
    ((ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp z he_diff.hasFDerivAt).fderiv
  intro w
  refine ⟨fderiv ℝ e.symm (e z) (0, w), ?_⟩
  rw [hsnd_fderiv, ContinuousLinearMap.comp_apply]
  have happly := DFunLike.congr_fun hderiv_comp (0, w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happly
  rw [happly]
  rfl

/-- **Continuity of the normal orthogonal projection on a $C^r$ (`1 ≤ r`) embedded submanifold**:
the operator-valued map `x ↦ (embeddedNormalSubspace M x).starProjection` is continuous on `M`
in the operator norm topology. -/
theorem continuousOn_embeddedNormalSubspace_starProjection {r : ℕ∞ω} {d : ℕ} {M : Set E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) :
    ContinuousOn (fun x ↦ (embeddedNormalSubspace M x).starProjection) M := by
  intro x hxM
  obtain ⟨e, hxsrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).mp hM).2 x hxM
  let k := Module.finrank ℝ E - d
  let F := Fin d → ℝ
  let G := EuclideanSpace ℝ (Fin k)
  let equiv : (Fin k → ℝ) ≃L[ℝ] G := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let g : E → G := fun z ↦ equiv (e z).2
  let L : E → E →L[ℝ] G := fun z ↦ fderiv ℝ g z
  let A : E → G →L[ℝ] G := fun z ↦ (L z).comp (ContinuousLinearMap.adjoint (L z))
  let Q : E → E →L[ℝ] E := fun z ↦
    (ContinuousLinearMap.adjoint (L z)).comp ((Ring.inverse (A z)).comp (L z))
  have hg_cd : ContDiffOn ℝ 1 g e.source := by
    have he_cd : ContDiffOn ℝ 1 e e.source := (contMDiffOn_iff_contDiffOn.mp he).of_le hr
    have hsnd_cd : ContDiff ℝ 1 (fun p : F × (Fin k → ℝ) ↦ equiv p.2) :=
      equiv.contDiff.comp contDiff_snd
    exact hsnd_cd.comp_contDiffOn he_cd
  have hL_cont : ContinuousOn L e.source :=
    (hg_cd.continuousOn_fderivWithin e.open_source.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen e.open_source hz).symm
  have hL_contAt : ContinuousAt L x := hL_cont.continuousAt (e.open_source.mem_nhds hxsrc)
  have hL_fderiv : ∀ z ∈ e.source,
      L z = (equiv : (Fin k → ℝ) →L[ℝ] G).comp (fderiv ℝ (fun y ↦ (e y).2) z) := by
    intro z hz
    have he_diff : DifferentiableAt ℝ e z :=
      ((contMDiffOn_iff_contDiffOn.mp he).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt
        (ENat.one_le_iff_ne_zero_withTop.mp hr)
    have hsnd_diff : DifferentiableAt ℝ (fun y ↦ (e y).2) z :=
      (ContinuousLinearMap.snd ℝ F (Fin k → ℝ)).differentiableAt.comp z he_diff
    exact (equiv.hasFDerivAt.comp z hsnd_diff.hasFDerivAt).fderiv
  have hL_surj : ∀ z ∈ e.source, Function.Surjective (L z) := by
    intro z hz
    rw [hL_fderiv z hz]
    exact equiv.surjective.comp (surjective_fderiv_snd_of_sliceChart hr hz he hesymm)
  have hadj_contAt : ContinuousAt (fun z ↦ ContinuousLinearMap.adjoint (L z)) x :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hL_contAt
  have hA_contAt : ContinuousAt A x := by
    have hcomp_cont : Continuous (fun p : (E →L[ℝ] G) × (G →L[ℝ] E) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ G E G).isBoundedBilinearMap.continuous
    exact hcomp_cont.continuousAt.comp (hL_contAt.prodMk hadj_contAt)
  have hAx_unit : IsUnit (A x) := isUnit_comp_adjoint_of_surjective (hL_surj x hxsrc)
  obtain ⟨u, hu⟩ := hAx_unit
  have hinv_contAt : ContinuousAt (fun z ↦ Ring.inverse (A z)) x := by
    have hru : ContinuousAt Ring.inverse (A x) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hru.comp hA_contAt
  have hQ_contAt : ContinuousAt Q x := by
    have hcomp1 : Continuous (fun p : (G →L[ℝ] G) × (E →L[ℝ] G) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ E G G).isBoundedBilinearMap.continuous
    have hcomp2 : Continuous (fun p : (G →L[ℝ] E) × (E →L[ℝ] G) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ E G E).isBoundedBilinearMap.continuous
    exact hcomp2.continuousAt.comp
      (hadj_contAt.prodMk (hcomp1.continuousAt.comp (hinv_contAt.prodMk hL_contAt)))
  have hQ_eq : ∀ z ∈ M ∩ e.source, (embeddedNormalSubspace M z).starProjection = Q z := by
    rintro z ⟨hzM, hzsrc⟩
    have hker : LinearMap.ker (L z).toLinearMap = embeddedTangentSubspace M z := by
      ext v
      rw [mem_embeddedTangentSubspace_iff_ker_snd_fderiv hr hzsrc hzM hslice he hesymm]
      have he_diff : DifferentiableAt ℝ e z :=
        ((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
          (e.open_source.mem_nhds hzsrc)).differentiableAt
            (ENat.one_le_iff_ne_zero_withTop.mp hr)
      have hsnd_fderiv : fderiv ℝ (fun y ↦ (e y).2) z =
          (ContinuousLinearMap.snd ℝ F (Fin k → ℝ)).comp (fderiv ℝ e z) :=
        ((ContinuousLinearMap.snd ℝ F (Fin k → ℝ)).hasFDerivAt.comp z
          he_diff.hasFDerivAt).fderiv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_fderiv z hzsrc, hsnd_fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact map_eq_zero_iff _ equiv.injective
    rw [embeddedNormalSubspace_def, ← hker]
    exact starProjection_orthogonal_ker_eq_gram (hL_surj z hzsrc)
  refine hQ_contAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hQ_eq x ⟨hxM, hxsrc⟩)
  filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hxsrc),
    self_mem_nhdsWithin] with z hzsrc hzM
  exact hQ_eq z ⟨hzM, hzsrc⟩

/-- **Continuity of the tangent orthogonal projection on a $C^r$ (`1 ≤ r`) embedded submanifold**:
the operator-valued map `x ↦ (embeddedTangentSubspace M x).starProjection` is continuous on `M`
in the operator norm topology. -/
theorem continuousOn_embeddedTangentSubspace_starProjection {r : ℕ∞ω} {d : ℕ} {M : Set E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) :
    ContinuousOn (fun x ↦ (embeddedTangentSubspace M x).starProjection) M := by
  have hnorm := continuousOn_embeddedNormalSubspace_starProjection hr hM
  have heq : (fun x ↦ (embeddedTangentSubspace M x).starProjection) =
      fun x ↦ ContinuousLinearMap.id ℝ E - (embeddedNormalSubspace M x).starProjection := by
    funext x
    rw [embeddedNormalSubspace_def, Submodule.starProjection_orthogonal]
    abel
  rw [heq]
  exact continuousOn_const.sub hnorm

/-- **Outer semicontinuity (closed graph) of the normal subspace along a $C^r$ (`1 ≤ r`) embedded
submanifold**: if `x n ∈ M`, `x n → xBar ∈ M`, `s n ∈ N_{x n} M`, and `s n → sBar`, then
`sBar ∈ N_{xBar} M`. -/
theorem mem_embeddedNormalSubspace_of_tendsto {r : ℕ∞ω} {d : ℕ} {M : Set E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M)
    {x s : ℕ → E} {xBar sBar : E}
    (hxM : ∀ n, x n ∈ M) (hxBar : xBar ∈ M)
    (hs : ∀ n, s n ∈ embeddedNormalSubspace M (x n))
    (hx_lim : Tendsto x atTop (𝓝 xBar)) (hs_lim : Tendsto s atTop (𝓝 sBar)) :
    sBar ∈ embeddedNormalSubspace M xBar := by
  rw [← embeddedTangentSubspace_starProjection_eq_zero_iff]
  have hcont : ContinuousWithinAt (fun z ↦ (embeddedTangentSubspace M z).starProjection) M xBar :=
    continuousOn_embeddedTangentSubspace_starProjection hr hM xBar hxBar
  have hx_within : Tendsto x atTop (𝓝[M] xBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim (Eventually.of_forall hxM)
  have hP_lim : Tendsto (fun n ↦ (embeddedTangentSubspace M (x n)).starProjection) atTop
      (𝓝 (embeddedTangentSubspace M xBar).starProjection) :=
    hcont.tendsto.comp hx_within
  have heval_lim : Tendsto (fun n ↦ (embeddedTangentSubspace M (x n)).starProjection (s n)) atTop
      (𝓝 ((embeddedTangentSubspace M xBar).starProjection sBar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto
      ((embeddedTangentSubspace M xBar).starProjection, sBar)).comp (hP_lim.prodMk_nhds hs_lim)
  have hzero : ∀ n, (embeddedTangentSubspace M (x n)).starProjection (s n) = 0 := fun n ↦
    embeddedTangentSubspace_starProjection_eq_zero_iff.mpr (hs n)
  have heval_zero : Tendsto (fun n ↦ (embeddedTangentSubspace M (x n)).starProjection (s n)) atTop
      (𝓝 (0 : E)) := by
    simp only [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique heval_lim heval_zero

end ProjectionContinuity

/-! ### 4. Concrete witnesses: ambient space and unit sphere -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The embedded normal subspace of the whole space `Set.univ : Set E` at any point `x` is `⊥`. -/
theorem embeddedNormalSubspace_univ (x : E) :
    embeddedNormalSubspace (Set.univ : Set E) x = ⊥ := by
  have htan : embeddedTangentSubspace (Set.univ : Set E) x = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_embeddedTangentSubspace_iff, Manifold.submanifoldTangentSubspace_def]
    have hset : extChartAt 𝓘(ℝ, E) x ''
        ((Set.univ : Set E) ∩ (extChartAt 𝓘(ℝ, E) x).source) = Set.univ := by
      simp
    rw [hset, tangentConeAt_univ]
    exact @Submodule.subset_span ℝ E _ _ _ _ _ (Set.mem_univ v)
  rw [embeddedNormalSubspace_def, htan, Submodule.top_orthogonal_eq_bot]

/-- On the unit sphere `Metric.sphere (0 : E) 1` in a finite-dimensional real inner product space,
the embedded normal subspace at `x` is the radial line `ℝ ∙ x`. -/
theorem embeddedNormalSubspace_unitSphere [FiniteDimensional ℝ E]
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    embeddedNormalSubspace (Metric.sphere (0 : E) 1) x = Submodule.span ℝ ({x} : Set E) := by
  have htan : embeddedTangentSubspace (Metric.sphere (0 : E) 1) x =
      (Submodule.span ℝ ({x} : Set E))ᗮ := by
    ext v
    rw [embeddedTangentSubspace_unitSphere hx v,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [embeddedNormalSubspace_def, htan, Submodule.orthogonal_orthogonal]

/-- Membership characterization for `embeddedNormalSubspace (Metric.sphere 0 1) x`: a vector `v`
is normal to the unit sphere at `x` if and only if `v = t • x` for some scalar `t : ℝ`. -/
theorem mem_embeddedNormalSubspace_unitSphere [FiniteDimensional ℝ E]
    {x v : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    v ∈ embeddedNormalSubspace (Metric.sphere (0 : E) 1) x ↔ ∃ t : ℝ, v = t • x := by
  rw [embeddedNormalSubspace_unitSphere hx, Submodule.mem_span_singleton]
  exact exists_congr fun t ↦ eq_comm

/-- Concrete non-flat witness on the round unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$:
at the north pole $e_0$, both the Fréchet and limiting normal cones coincide with the radial
line $\mathbb{R} e_0$, $\mathbb{S}^2$ is normally regular at $e_0$, the tangent and normal
orthogonal projections are continuous on $\mathbb{S}^2$, and $e_1 \notin N_{\mathbb{S}^2}(e_0)$. -/
theorem innerLimitingNormalCone_unitSphere_witness :
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    VariationalAnalysis.innerFrechetNormalCone S2 e₀ = (Submodule.span ℝ ({e₀} : Set _) : Set _) ∧
      VariationalAnalysis.innerLimitingNormalCone S2 e₀ =
        (Submodule.span ℝ ({e₀} : Set _) : Set _) ∧
      VariationalAnalysis.IsNormallyRegularAt S2 e₀ ∧
      ContinuousOn (fun x ↦ (embeddedTangentSubspace S2 x).starProjection) S2 ∧
      ContinuousOn (fun x ↦ (embeddedNormalSubspace S2 x).starProjection) S2 ∧
      e₀ ∈ VariationalAnalysis.innerLimitingNormalCone S2 e₀ ∧
      e₁ ∉ VariationalAnalysis.innerLimitingNormalCone S2 e₀ := by
  intro S2 e₀ e₁
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hdim1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ 2 S2 := by
    simpa [S2, hdim] using isEmbeddedSubmanifold_unitSphere (E := EuclideanSpace ℝ (Fin 3)) hdim1
  have he₀ : e₀ ∈ S2 := by simp [S2, e₀]
  have hnorm_eq : embeddedNormalSubspace S2 e₀ = Submodule.span ℝ ({e₀} : Set _) :=
    embeddedNormalSubspace_unitSphere he₀
  have hfre : innerFrechetNormalCone S2 e₀ = (Submodule.span ℝ ({e₀} : Set _) : Set _) := by
    rw [innerFrechetNormalCone_eq_embeddedNormalSubspace le_top hS2 he₀, hnorm_eq]
  have hlim : innerLimitingNormalCone S2 e₀ = (Submodule.span ℝ ({e₀} : Set _) : Set _) := by
    rw [innerLimitingNormalCone_eq_embeddedNormalSubspace le_top hS2 he₀, hnorm_eq]
  have hreg : IsNormallyRegularAt S2 e₀ :=
    isNormallyRegularAt_of_isEmbeddedSubmanifold le_top hS2 he₀
  have hctan : ContinuousOn (fun x ↦ (embeddedTangentSubspace S2 x).starProjection) S2 :=
    continuousOn_embeddedTangentSubspace_starProjection le_top hS2
  have hcnorm : ContinuousOn (fun x ↦ (embeddedNormalSubspace S2 x).starProjection) S2 :=
    continuousOn_embeddedNormalSubspace_starProjection le_top hS2
  have he₀_mem : e₀ ∈ innerLimitingNormalCone S2 e₀ := by
    rw [hlim]
    exact Submodule.subset_span (Set.mem_singleton e₀)
  have he₁_notMem : e₁ ∉ innerLimitingNormalCone S2 e₀ := by
    rw [hlim, SetLike.mem_coe, Submodule.mem_span_singleton]
    rintro ⟨t, ht⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
    simp [e₀, e₁] at h1
  exact ⟨hfre, hlim, hreg, hctan, hcnorm, he₀_mem, he₁_notMem⟩

end Witnesses

end Optimization

end
