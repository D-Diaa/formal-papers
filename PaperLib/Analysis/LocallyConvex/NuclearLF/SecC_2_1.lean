/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Topologies of Uniform Convergence on Mapping Spaces and Continuous Linear Maps

This module develops the theory of `𝔖`-topologies (topologies of uniform convergence on families
of sets `𝔖`) on general function spaces `X → F`, vector subspaces `L ≤ X → F`, continuous linear
mapping spaces `E →Lᵤ[𝕜, 𝔖] F`, and `𝔖`-duals `E →Lᵤ[𝕜, 𝔖] 𝕜`, together with their defining
supremum seminorms and equicontinuity properties.

## Main definitions

- `PaperLib.UniformOnFun.nhdsZeroSet`: basic `0`-neighborhood `U(T, V) = {f | f '' T ⊆ V}` in
  `X →ᵤ[𝔖] F`.
- `PaperLib.UniformConvergenceCLM.supSeminorm`,
  `PaperLib.UniformConvergenceCLM.supSeminormFamily`: the supremum seminorms
  `q_{T, ν}(f) = sSup (insert 0 ((ν ∘ f) '' T))` on `E →SLᵤ[σ, 𝔖] F` for von Neumann bounded
  `T ⊆ E` and continuous seminorms `ν` on `F`.
- `PaperLib.PrecompactConvergenceCLM`: `E →SLᵤ[σ, {S | IsCompact (closure S)}] F`, the topology of
  uniform convergence on precompact (relatively compact) subsets of `E`, together with its
  identification `PaperLib.PrecompactConvergenceCLM.equivCompactConvergenceCLM` with compact
  convergence `E →SL_c[σ] F` when `E` is Hausdorff.
- `PaperLib.TotallyBoundedConvergenceCLM`: `E →SLᵤ[σ, {S | TotallyBounded S}] F`, the topology of
  uniform convergence on totally bounded subsets of `E`.
- `PaperLib.UniformConvergenceDual`, `PaperLib.PrecompactDual`,
  `PaperLib.uniformConvergenceDualFiniteEquivWeakDual`,
  `PaperLib.uniformConvergenceDualBoundedEquivStrongDual`: the `𝔖`-dual `E →Lᵤ[𝕜, 𝔖] 𝕜` and its
  canonical identifications with the weak dual, precompact dual, and strong dual.
- `PaperLib.UniformConvergenceCLM.equicontinuousCompactHomeomorphPointwise`,
  `PaperLib.UniformConvergenceCLM.equicontinuousPrecompactHomeomorphPointwise`,
  `PaperLib.UniformConvergenceCLM.equicontinuousTotallyBoundedHomeomorphPointwise`: canonical
  homeomorphisms between compact, precompact, totally bounded, and pointwise subspace topologies on
  equicontinuous subsets of `E →SL[σ] F`.

## Main results

- `PaperLib.UniformOnFun.hasBasis_nhds_zero_of_basis_nhdsZeroSet`: neighborhood basis at `0` for
  `X →ᵤ[𝔖] F` from any neighborhood basis at `0` in `F`.
- `PaperLib.UniformOnFun.uniformSpace_eq_of_cofinal`,
  `PaperLib.UniformOnFun.topologicalSpace_eq_of_cofinal`,
  `PaperLib.UniformOnFun.topologicalSpace_eq_of_exists_superset`: invariance of the `𝔖`-uniformity
  and `𝔖`-topology under passing to a cofinal subfamily of `𝔖`.
- `PaperLib.UniformOnFun.continuousSMul_submodule_iff_image_bounded`: characterization of when a
  vector subspace `L ≤ X →ᵤ[𝔖] F` has continuous scalar multiplication in the `𝔖`-topology.
- `PaperLib.UniformOnFun.tvs_locallyConvex_t2_submodule`: Hausdorff locally convex TVS structure on
  subspaces of continuous functions sending members of `𝔖` to bounded sets when `⋃₀ 𝔖` is dense
  in `X`.
- `PaperLib.UniformConvergenceCLM.t2Space_of_dense_span_sUnion`,
  `PaperLib.UniformConvergenceCLM.tvs_locallyConvex_t2`: Hausdorff locally convex TVS structure on
  `E →SLᵤ[σ, 𝔖] F` when `F` is Hausdorff locally convex and `Submodule.span 𝕜₁ (⋃₀ 𝔖)` is dense
  in `E`.
- `PaperLib.UniformConvergenceCLM.withSeminorms`,
  `PaperLib.UniformConvergenceCLM.polynormableSpace`: generation of the `𝔖`-topology on
  `E →SLᵤ[σ, 𝔖] F` by supremum seminorms, and preservation of polynormability.
- `PaperLib.UniformConvergenceCLM.equicontinuous_iff_nhds_zero`,
  `PaperLib.UniformConvergenceCLM.isVonNBounded_of_equicontinuous`: `0`-neighborhood
  characterization and boundedness of equicontinuous subsets of `E →SL[σ] F`.
- `PaperLib.UniformConvergenceCLM.comap_uniformSpace_eq_pointwise_of_equicontinuous` and
  `comap_uniformSpace_totallyBounded_eq_pointwise_of_equicontinuous` (together with the
  corresponding `subtype_topologicalSpace_*_eq_pointwise_of_equicontinuous` theorems): coincidence
  of compact, precompact, totally bounded, and pointwise subspace uniformities and topologies on
  equicontinuous subsets.

## Implementation notes

Non-vacuity and concrete domain checks on `EuclideanSpace ℂ (Fin 2)` and `ℕ → ℂ` are included as
unnamed `example` blocks at the end of the file so the public `PaperLib` API remains focused on
general reusable definitions and theorems.

## References

- H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999,
  Chapter III, §§3–4, doi:10.1007/978-1-4612-1468-7.
- N. Bourbaki, *Topological Vector Spaces*, Chapters 1–5, Springer, 2003, Chapter III,
  doi:10.1007/978-3-642-61715-7.
-/

public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise UniformConvergence UniformConvergenceCLM Uniformity

namespace PaperLib

/-! ### General `𝔖`-topologies on function spaces and subspaces -/

section FunctionSpaces

variable {X F : Type*}

namespace UniformOnFun

/-- Basic `0`-neighborhood `U(T, V) = {f : X →ᵤ[𝔖] F | f '' T ⊆ V}` in the `𝔖`-topology. -/
def nhdsZeroSet (𝔖 : Set (Set X)) (T : Set X) (V : Set F) : Set (X →ᵤ[𝔖] F) :=
  {f : X →ᵤ[𝔖] F | (_root_.UniformOnFun.toFun 𝔖 f) '' T ⊆ V}

/-- Definitional unfolding of `nhdsZeroSet`. -/
theorem nhdsZeroSet_def (𝔖 : Set (Set X)) (T : Set X) (V : Set F) :
    nhdsZeroSet 𝔖 T V = {f : X →ᵤ[𝔖] F | (_root_.UniformOnFun.toFun 𝔖 f) '' T ⊆ V} := by
  rfl

/-- Membership characterization for `nhdsZeroSet`: `f ∈ U(T, V)` iff `f x ∈ V` for all `x ∈ T`. -/
@[simp, grind =]
theorem mem_nhdsZeroSet {𝔖 : Set (Set X)} {T : Set X} {V : Set F} {f : X →ᵤ[𝔖] F} :
    f ∈ nhdsZeroSet 𝔖 T V ↔ ∀ x ∈ T, _root_.UniformOnFun.toFun 𝔖 f x ∈ V := by
  simp [nhdsZeroSet, Set.subset_def]

/-- For a nonempty upwards-directed family `𝔖` of subsets of `X` and any neighborhood basis `b`
of `0` in a uniform additive group `F`, the sets `U(T, b i)` form a neighborhood basis of `0` in
`X →ᵤ[𝔖] F`. -/
theorem hasBasis_nhds_zero_of_basis_nhdsZeroSet {ι : Type*} [AddCommGroup F] [UniformSpace F]
    [IsUniformAddGroup F] (𝔖 : Set (Set X)) (h𝔖₁ : 𝔖.Nonempty) (h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖)
    {p : ι → Prop} {b : ι → Set F} (hb : (𝓝 (0 : F)).HasBasis p b) :
    (𝓝 (0 : X →ᵤ[𝔖] F)).HasBasis (fun Ti : Set X × ι ↦ Ti.1 ∈ 𝔖 ∧ p Ti.2)
      (fun Ti ↦ nhdsZeroSet 𝔖 Ti.1 (b Ti.2)) := by
  convert _root_.UniformOnFun.hasBasis_nhds_zero_of_basis 𝔖 h𝔖₁ h𝔖₂ hb using 2
  ext f
  simp [mem_nhdsZeroSet]

/-- The uniform structure on `X →ᵤ[𝔖] F` is unchanged by passing to a cofinal subfamily `𝔖' ⊆ 𝔖`
(where every `S ∈ 𝔖` is contained in a finite union of members of `𝔖'`). -/
theorem uniformSpace_eq_of_cofinal [UniformSpace F] {𝔖 𝔖' : Set (Set X)}
    (hsub : 𝔖' ⊆ 𝔖) (hcof : ∀ S ∈ 𝔖, ∃ T ⊆ 𝔖', T.Finite ∧ S ⊆ ⋃₀ T) :
    _root_.UniformOnFun.uniformSpace X F 𝔖 = _root_.UniformOnFun.uniformSpace X F 𝔖' := by
  refine le_antisymm (_root_.UniformOnFun.mono le_rfl hsub) ?_
  have hc := _root_.UniformOnFun.uniformContinuous_ofFun_toFun (α := X) (β := F) 𝔖 𝔖' hcof
  intro U hU
  exact hc hU

/-- The topology on `X →ᵤ[𝔖] F` is unchanged by passing to a cofinal subfamily `𝔖' ⊆ 𝔖`. -/
theorem topologicalSpace_eq_of_cofinal [UniformSpace F] {𝔖 𝔖' : Set (Set X)}
    (hsub : 𝔖' ⊆ 𝔖) (hcof : ∀ S ∈ 𝔖, ∃ T ⊆ 𝔖', T.Finite ∧ S ⊆ ⋃₀ T) :
    _root_.UniformOnFun.topologicalSpace X F 𝔖 = _root_.UniformOnFun.topologicalSpace X F 𝔖' := by
  have hu : _root_.UniformOnFun.uniformSpace X F 𝔖 = _root_.UniformOnFun.uniformSpace X F 𝔖' :=
    uniformSpace_eq_of_cofinal hsub hcof
  exact congrArg (fun u : UniformSpace (X → F) ↦ u.toTopologicalSpace) hu

/-- For a family `𝔖` and a cofinal subfamily `𝔖' ⊆ 𝔖` (`∀ S ∈ 𝔖, ∃ T ∈ 𝔖', S ⊆ T`), the
`𝔖`-topology and `𝔖'`-topology coincide. -/
theorem topologicalSpace_eq_of_exists_superset [UniformSpace F] {𝔖 𝔖' : Set (Set X)}
    (hsub : 𝔖' ⊆ 𝔖) (hcof : ∀ S ∈ 𝔖, ∃ T ∈ 𝔖', S ⊆ T) :
    _root_.UniformOnFun.topologicalSpace X F 𝔖 = _root_.UniformOnFun.topologicalSpace X F 𝔖' :=
  topologicalSpace_eq_of_cofinal hsub fun S hS ↦ by
    obtain ⟨T, hT, hST⟩ := hcof S hS
    exact ⟨{T}, singleton_subset_iff.mpr hT, finite_singleton T, by simpa using hST⟩

/-- Translation by any element of `X →ᵤ[𝔖] F` is continuous for the `𝔖`-topology. -/
theorem continuous_add_left [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
    (𝔖 : Set (Set X)) (f₀ : X →ᵤ[𝔖] F) :
    Continuous (fun f : X →ᵤ[𝔖] F ↦ f₀ + f) :=
  continuous_const.add continuous_id

/-- A vector subspace `L ≤ X →ᵤ[𝔖] F` is a topological vector space (equivalently, has continuous
scalar multiplication) in the induced `𝔖`-topology if and only if for every `f ∈ L` and every
`T ∈ 𝔖`, the image `f '' T` is von Neumann bounded in `F`. -/
theorem continuousSMul_submodule_iff_image_bounded {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
    {𝔖 : Set (Set X)} (L : Submodule 𝕜 (X →ᵤ[𝔖] F)) :
    ContinuousSMul 𝕜 L ↔
      ∀ f ∈ L, ∀ T ∈ 𝔖, IsVonNBounded 𝕜 ((_root_.UniformOnFun.toFun 𝔖 f) '' T) := by
  constructor
  · intro hsmul f hf T hT V hV
    have htend : Tendsto (fun c : 𝕜 ↦ c • (⟨f, hf⟩ : L)) (𝓝 (0 : 𝕜)) (𝓝 (0 : L)) := by
      have hcont : Continuous (fun c : 𝕜 ↦ c • (⟨f, hf⟩ : L)) :=
        continuous_id.smul continuous_const
      simpa using hcont.tendsto (0 : 𝕜)
    have hVent : {p : F × F | p.2 - p.1 ∈ V} ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap hV
    have hU : {g : X →ᵤ[𝔖] F | ∀ x ∈ T, _root_.UniformOnFun.toFun 𝔖 g x ∈ V} ∈
        𝓝 (0 : X →ᵤ[𝔖] F) := by
      have hU' := _root_.UniformOnFun.gen_mem_nhds (β := F) (𝔖 := 𝔖) (0 : X →ᵤ[𝔖] F) hT hVent
      filter_upwards [hU'] with g hg x hx
      simpa using hg x hx
    have hpre : ((↑) : L → X →ᵤ[𝔖] F) ⁻¹'
        {g | ∀ x ∈ T, _root_.UniformOnFun.toFun 𝔖 g x ∈ V} ∈ 𝓝 (0 : L) :=
      continuous_subtype_val.tendsto 0 hU
    have h0 : ∀ᶠ c : 𝕜 in 𝓝 (0 : 𝕜), ∀ x ∈ T, _root_.UniformOnFun.toFun 𝔖 (c • f) x ∈ V :=
      htend hpre
    rw [Metric.eventually_nhds_iff] at h0
    obtain ⟨δ, hδ, hδ_prop⟩ := h0
    refine Absorbs.of_norm ⟨δ⁻¹ + 1, fun c hc y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    have hnorm_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hnorm_pos
    rw [mem_smul_set_iff_inv_smul_mem₀ hc_ne]
    have hinv_lt : dist (c⁻¹) 0 < δ := by
      rw [dist_zero_right, norm_inv]
      have h1 : δ⁻¹ < ‖c‖ := lt_of_lt_of_le (lt_add_one _) hc
      exact inv_lt_of_inv_lt₀ hδ h1
    exact hδ_prop hinv_lt x hx
  · intro h
    exact _root_.UniformOnFun.continuousSMul_submodule_of_image_bounded 𝕜 X F L h

/-- If `𝔖` is nonempty and directed upwards under inclusion and `F` is locally convex over `R`,
then any subspace `L ≤ X →ᵤ[𝔖] F` is locally convex over `R` in the induced `𝔖`-topology. -/
theorem locallyConvexSpace_submodule {R 𝕜 : Type*} [Semiring R] [PartialOrder R] [Ring 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module R F] [UniformSpace F]
    [IsUniformAddGroup F] [LocallyConvexSpace R F]
    {𝔖 : Set (Set X)} (h𝔖₁ : 𝔖.Nonempty) (h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖)
    (L : Submodule 𝕜 (X →ᵤ[𝔖] F)) [Module R L]
    (hsmul : ∀ (r : R) (f : L), ((r • f : L) : X →ᵤ[𝔖] F) = r • (f : X →ᵤ[𝔖] F)) :
    LocallyConvexSpace R L := by
  have hb0 : (𝓝 (0 : L)).HasBasis
      (fun SV : Set X × Set F ↦ SV.1 ∈ 𝔖 ∧ SV.2 ∈ 𝓝 (0 : F) ∧ Convex R SV.2)
      (fun SV ↦ {f : L | ∀ x ∈ SV.1, _root_.UniformOnFun.toFun 𝔖 (f : X →ᵤ[𝔖] F) x ∈ SV.2}) := by
    rw [nhds_induced]
    exact (_root_.UniformOnFun.hasBasis_nhds_zero_of_basis 𝔖 h𝔖₁ h𝔖₂
      (LocallyConvexSpace.convex_basis_zero R F)).comap ((↑) : L → X →ᵤ[𝔖] F)
  refine LocallyConvexSpace.ofBasisZero R L _ _ hb0 ?_
  rintro ⟨S, V⟩ ⟨_, _, hVconv⟩ f hf g hg a b ha hb hab x hx
  have heq : _root_.UniformOnFun.toFun 𝔖 ((a • f + b • g : L) : X →ᵤ[𝔖] F) x =
      a • _root_.UniformOnFun.toFun 𝔖 (f : X →ᵤ[𝔖] F) x +
        b • _root_.UniformOnFun.toFun 𝔖 (g : X →ᵤ[𝔖] F) x := by
    simp [hsmul]
  rw [heq]
  exact hVconv (hf x hx) (hg x hx) ha hb hab

/-- **Schaefer Ch. III, §3.2 (Hausdorffness on continuous function subspaces).**
Let `X` be a topological space, `F` a Hausdorff uniform space, and `𝔖` a family of subsets of `X`
whose union `⋃₀ 𝔖` is dense in `X`. If every element of a subset `L ⊆ X →ᵤ[𝔖] F` is continuous as
a function `X → F`, then `L` is Hausdorff in the induced `𝔖`-topology. -/
theorem t2Space_subtype_of_dense_sUnion [TopologicalSpace X] [UniformSpace F] [T2Space F]
    {𝔖 : Set (Set X)} (hdense : Dense (⋃₀ 𝔖)) {L : Set (X →ᵤ[𝔖] F)}
    (hcont : ∀ f ∈ L, Continuous (_root_.UniformOnFun.toFun 𝔖 f)) :
    T2Space L where
  t2 f g hfg := by
    have hne : _root_.UniformOnFun.toFun 𝔖 (f : X →ᵤ[𝔖] F) ≠
        _root_.UniformOnFun.toFun 𝔖 (g : X →ᵤ[𝔖] F) := fun h ↦
      hfg (Subtype.ext ((_root_.UniformOnFun.toFun 𝔖).injective h))
    have hne_on : ∃ x ∈ ⋃₀ 𝔖,
        _root_.UniformOnFun.toFun 𝔖 (f : X →ᵤ[𝔖] F) x ≠
          _root_.UniformOnFun.toFun 𝔖 (g : X →ᵤ[𝔖] F) x := by
      by_contra hall
      push Not at hall
      exact hne (Continuous.ext_on hdense (hcont f f.2) (hcont g g.2) hall)
    obtain ⟨x, hx, hfx⟩ := hne_on
    have heval : Continuous (fun h : L ↦ _root_.UniformOnFun.toFun 𝔖 (h : X →ᵤ[𝔖] F) x) :=
      (_root_.UniformOnFun.uniformContinuous_eval_of_mem_sUnion F 𝔖 hx).continuous.comp
        continuous_subtype_val
    exact separated_by_continuous heval hfx

/-- **Schaefer Ch. III, §3.2.** Let `F` be a Hausdorff locally convex topological vector space over
`𝕜` (with `[NontriviallyNormedField 𝕜]` and real local convexity), `X` a topological space, and `𝔖`
a nonempty upwards-directed family of subsets of `X` whose union is dense in `X`. If a linear
subspace `L ≤ X →ᵤ[𝔖] F` consists of continuous functions `X → F` sending every `T ∈ 𝔖` to a von
Neumann bounded set in `F`, then `L` is a Hausdorff locally convex topological vector space under
the induced `𝔖`-topology. -/
theorem tvs_locallyConvex_t2_submodule [TopologicalSpace X] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    [T2Space F] {𝔖 : Set (Set X)} (h𝔖₁ : 𝔖.Nonempty) (h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖)
    (hdense : Dense (⋃₀ 𝔖)) (L : Submodule 𝕜 (X →ᵤ[𝔖] F))
    (hcont : ∀ f ∈ L, Continuous (_root_.UniformOnFun.toFun 𝔖 f))
    (hbdd : ∀ f ∈ L, ∀ T ∈ 𝔖, IsVonNBounded 𝕜 ((_root_.UniformOnFun.toFun 𝔖 f) '' T)) :
    IsTopologicalAddGroup L ∧ ContinuousSMul 𝕜 L ∧ LocallyConvexSpace ℝ L ∧ T2Space L :=
  ⟨inferInstance, (continuousSMul_submodule_iff_image_bounded L).mpr hbdd,
    locallyConvexSpace_submodule h𝔖₁ h𝔖₂ L fun _ _ ↦ rfl,
    t2Space_subtype_of_dense_sUnion hdense hcont⟩

end UniformOnFun

end FunctionSpaces

/-! ### `𝔖`-topologies on continuous linear maps and generating seminorms -/

section CLMTopologies

namespace UniformConvergenceCLM

section HausdorffAndCofinal

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- **Schaefer Ch. III, Corollary to 3.2 (Hausdorffness).**
If `F` is Hausdorff and the linear span of `⋃₀ 𝔖` is dense in `E`, then `E →SLᵤ[σ, 𝔖] F` is
Hausdorff. -/
theorem t2Space_of_dense_span_sUnion [T2Space F] (𝔖 : Set (Set E))
    (hdense : Dense (Submodule.span 𝕜₁ (⋃₀ 𝔖) : Set E)) :
    T2Space (E →SLᵤ[σ, 𝔖] F) where
  t2 f g hfg := by
    have hne : ∃ x ∈ ⋃₀ 𝔖, f x ≠ g x := by
      by_contra hall
      push Not at hall
      have hspan : Set.EqOn (f : E → F) (g : E → F) (Submodule.span 𝕜₁ (⋃₀ 𝔖) : Set E) := by
        intro x hx
        refine Submodule.span_induction (fun y hy ↦ hall y hy) (by simp)
          (fun y z _ _ hy hz ↦ by simp [hy, hz])
          (fun c y _ hy ↦ by simp [map_smulₛₗ, hy]) hx
      exact hfg (DFunLike.ext' (Continuous.ext_on hdense f.continuous g.continuous hspan))
    obtain ⟨x, hx, hfx⟩ := hne
    let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
    have heval : Continuous (fun h : E →SLᵤ[σ, 𝔖] F ↦ h x) :=
      (UniformOnFun.uniformContinuous_eval_of_mem_sUnion F 𝔖 hx).continuous.comp
        (UniformConvergenceCLM.isEmbedding_coeFn σ F 𝔖).continuous
    exact separated_by_continuous heval hfx

/-- **Schaefer Ch. III, Corollary to 3.2.**
Let `E` and `F` be topological vector spaces with `F` Hausdorff and locally convex over `R`, and
let `𝔖` be a nonempty upwards-directed family of von Neumann bounded subsets of `E` whose union
linearly generates a dense subspace of `E`. Then `E →SLᵤ[σ, 𝔖] F` is a Hausdorff locally convex
topological vector space. -/
theorem tvs_locallyConvex_t2 {R : Type*} [Semiring R] [PartialOrder R] [RingHomSurjective σ]
    [RingHomIsometric σ] [ContinuousSMul 𝕜₂ F] [Module R F] [ContinuousConstSMul R F]
    [LocallyConvexSpace R F] [SMulCommClass 𝕜₂ R F] [T2Space F]
    (𝔖 : Set (Set E)) (h𝔖₁ : 𝔖.Nonempty) (h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖)
    (h𝔖₃ : ∀ S ∈ 𝔖, IsVonNBounded 𝕜₁ S)
    (hdense : Dense (Submodule.span 𝕜₁ (⋃₀ 𝔖) : Set E)) :
    IsTopologicalAddGroup (E →SLᵤ[σ, 𝔖] F) ∧ ContinuousSMul 𝕜₂ (E →SLᵤ[σ, 𝔖] F) ∧
      LocallyConvexSpace R (E →SLᵤ[σ, 𝔖] F) ∧ T2Space (E →SLᵤ[σ, 𝔖] F) :=
  ⟨inferInstance, UniformConvergenceCLM.continuousSMul σ F 𝔖 h𝔖₃,
    UniformConvergenceCLM.locallyConvexSpace R 𝔖 h𝔖₁ h𝔖₂,
    t2Space_of_dense_span_sUnion 𝔖 hdense⟩

/-- The `𝔖`-topology on `E →SLᵤ[σ, 𝔖] F` is unchanged by passing to a cofinal subfamily
`𝔖' ⊆ 𝔖`. -/
theorem topologicalSpace_eq_of_cofinal {𝔖 𝔖' : Set (Set E)}
    (hsub : 𝔖' ⊆ 𝔖) (hcof : ∀ S ∈ 𝔖, ∃ T ⊆ 𝔖', T.Finite ∧ S ⊆ ⋃₀ T) :
    UniformConvergenceCLM.instTopologicalSpace σ F 𝔖 =
      UniformConvergenceCLM.instTopologicalSpace σ F 𝔖' := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  rw [UniformConvergenceCLM.topologicalSpace_eq, UniformConvergenceCLM.topologicalSpace_eq]
  have htop := UniformOnFun.topologicalSpace_eq_of_cofinal (X := E) (F := F) hsub hcof
  exact congrArg (TopologicalSpace.induced _) htop

end HausdorffAndCofinal

section Seminorms

variable {𝕜₁ 𝕜₂ : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomSurjective σ] [RingHomIsometric σ]
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]

/-- Boundedness of `ν ∘ f` on a von Neumann bounded set `T ⊆ E` for any continuous seminorm `ν`
on `F` and continuous semilinear map `f : E →SL[σ] F`. -/
theorem bddAbove_seminorm_image {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) (f : E →SL[σ] F) :
    BddAbove ((fun x : E ↦ ν (f x)) '' T) := by
  have himg : IsVonNBounded 𝕜₂ (f '' T) := hT.image f
  have hball : ν.ball 0 1 ∈ 𝓝 (0 : F) := by
    rw [Seminorm.ball_zero_eq]
    exact (isOpen_lt hν continuous_const).mem_nhds (by simp)
  obtain ⟨r, hr_pos, hr⟩ := (himg hball).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜₂ r
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem := hr c hc.le (mem_image_of_mem f hx)
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (lt_trans hr_pos hc)
  rw [Seminorm.smul_ball_zero hc_ne, mul_one, Seminorm.mem_ball_zero] at hmem
  exact hmem.le

variable [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜₂ F]

/-- The supremum seminorm `q_{T, ν}(f) = sSup (insert 0 ((ν ∘ f) '' T))` on `E →SLᵤ[σ, 𝔖] F`
for a von Neumann bounded set `T ⊆ E` and a continuous seminorm `ν` on `F`.
Using `insert 0` ensures `q_{T, ν}(f) = 0` when `T = ∅` and agrees with `sSup ((ν ∘ f) '' T)`
whenever `T` is nonempty. -/
noncomputable def supSeminorm (𝔖 : Set (Set E)) {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) : Seminorm 𝕜₂ (E →SLᵤ[σ, 𝔖] F) where
  toFun f := sSup (insert (0 : ℝ) ((fun x : E ↦ ν (f x)) '' T))
  map_zero' := by
    apply le_antisymm
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨x, _, rfl⟩)
      · exact le_rfl
      · simp
    · exact le_csSup ((bddAbove_seminorm_image hT hν 0).insert 0) (mem_insert 0 _)
  add_le' f g := by
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact add_nonneg
        (le_csSup ((bddAbove_seminorm_image hT hν f).insert 0) (mem_insert 0 _))
        (le_csSup ((bddAbove_seminorm_image hT hν g).insert 0) (mem_insert 0 _))
    · calc ν ((f + g) x) = ν (f x + g x) := rfl
        _ ≤ ν (f x) + ν (g x) := map_add_le_add ν _ _
        _ ≤ sSup (insert 0 ((fun x ↦ ν (f x)) '' T)) +
              sSup (insert 0 ((fun x ↦ ν (g x)) '' T)) :=
          add_le_add
            (le_csSup ((bddAbove_seminorm_image hT hν f).insert 0)
              (mem_insert_of_mem _ (mem_image_of_mem _ hx)))
            (le_csSup ((bddAbove_seminorm_image hT hν g).insert 0)
              (mem_insert_of_mem _ (mem_image_of_mem _ hx)))
  neg' f := by
    congr 1; congr 1; ext y
    simp only [mem_image, neg_apply, map_neg_eq_map]
  smul' c f := by
    apply le_antisymm
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨x, hx, rfl⟩)
      · exact mul_nonneg (norm_nonneg c)
          (le_csSup ((bddAbove_seminorm_image hT hν f).insert 0) (mem_insert 0 _))
      · change ν (c • f x) ≤ ‖c‖ * sSup (insert 0 ((fun x ↦ ν (f x)) '' T))
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup ((bddAbove_seminorm_image hT hν f).insert 0)
            (mem_insert_of_mem _ (mem_image_of_mem _ hx)))
          (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        exact le_csSup ((bddAbove_seminorm_image hT hν (0 • f)).insert 0) (mem_insert 0 _)
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc_pos]
        refine csSup_le (insert_nonempty 0 _) ?_
        rintro y (rfl | ⟨x, hx, rfl⟩)
        · exact div_nonneg
            (le_csSup ((bddAbove_seminorm_image hT hν (c • f)).insert 0) (mem_insert 0 _))
            hc_pos.le
        · rw [le_div_iff₀' hc_pos, ← map_smul_eq_mul ν c (f x)]
          exact le_csSup ((bddAbove_seminorm_image hT hν (c • f)).insert 0)
            (mem_insert_of_mem _ (mem_image_of_mem _ hx))

/-- Definitional unfolding of `supSeminorm`. -/
theorem supSeminorm_def (𝔖 : Set (Set E)) {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) (f : E →SLᵤ[σ, 𝔖] F) :
    supSeminorm 𝔖 hT hν f = sSup (insert (0 : ℝ) ((fun x : E ↦ ν (f x)) '' T)) := by
  rfl

/-- For nonempty `T`, `supSeminorm` equals `sSup ((fun x ↦ ν (f x)) '' T)`. -/
theorem supSeminorm_eq_sSup_of_nonempty (𝔖 : Set (Set E)) {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    (hTne : T.Nonempty) {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) (f : E →SLᵤ[σ, 𝔖] F) :
    supSeminorm 𝔖 hT hν f = sSup ((fun x : E ↦ ν (f x)) '' T) := by
  apply le_antisymm
  · refine csSup_le (insert_nonempty 0 _) ?_
    rintro y (rfl | hy)
    · obtain ⟨x, hx⟩ := hTne
      exact le_trans (apply_nonneg ν (f x))
        (le_csSup (bddAbove_seminorm_image hT hν f) (mem_image_of_mem _ hx))
    · exact le_csSup (bddAbove_seminorm_image hT hν f) hy
  · refine csSup_le (hTne.image _) fun y hy ↦ ?_
    exact le_csSup ((bddAbove_seminorm_image hT hν f).insert 0) (mem_insert_of_mem _ hy)

/-- Pointwise domination: `ν (f x) ≤ supSeminorm 𝔖 hT hν f` for every `x ∈ T`. -/
theorem apply_le_supSeminorm {𝔖 : Set (Set E)} {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) (f : E →SLᵤ[σ, 𝔖] F) {x : E} (hx : x ∈ T) :
    ν (f x) ≤ supSeminorm 𝔖 hT hν f :=
  le_csSup ((bddAbove_seminorm_image hT hν f).insert 0)
    (mem_insert_of_mem _ (mem_image_of_mem _ hx))

/-- Universal property of `supSeminorm`: for `r ≥ 0`, `supSeminorm 𝔖 hT hν f ≤ r` if and only if
`∀ x ∈ T, ν (f x) ≤ r`. -/
theorem supSeminorm_le_iff {𝔖 : Set (Set E)} {T : Set E} (hT : IsVonNBounded 𝕜₁ T)
    {ν : Seminorm 𝕜₂ F} (hν : Continuous ν) {f : E →SLᵤ[σ, 𝔖] F} {r : ℝ} (hr : 0 ≤ r) :
    supSeminorm 𝔖 hT hν f ≤ r ↔ ∀ x ∈ T, ν (f x) ≤ r := by
  constructor
  · intro h x hx
    exact (apply_le_supSeminorm hT hν f hx).trans h
  · intro h
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact hr
    · exact h x hx

/-- The family of supremum seminorms `(T, i) ↦ q_{T, i}` on `E →SLᵤ[σ, 𝔖] F` induced by a family
`ν` of continuous seminorms on `F`. -/
noncomputable def supSeminormFamily {ι : Type*} (𝔖 : Set (Set E))
    (h𝔖 : ∀ S ∈ 𝔖, IsVonNBounded 𝕜₁ S) {ν : SeminormFamily 𝕜₂ F ι} (hν : ∀ i, Continuous (ν i)) :
    SeminormFamily 𝕜₂ (E →SLᵤ[σ, 𝔖] F) (𝔖 × ι) :=
  fun Ti ↦ supSeminorm 𝔖 (h𝔖 Ti.1.1 Ti.1.2) (hν Ti.2)

/-- Evaluation formula for `supSeminormFamily` at index `(T, i)` and map `f`. -/
theorem supSeminormFamily_apply {ι : Type*} (𝔖 : Set (Set E))
    (h𝔖 : ∀ S ∈ 𝔖, IsVonNBounded 𝕜₁ S) {ν : SeminormFamily 𝕜₂ F ι} (hν : ∀ i, Continuous (ν i))
    (T : 𝔖) (i : ι) (f : E →SLᵤ[σ, 𝔖] F) :
    supSeminormFamily 𝔖 h𝔖 hν (T, i) f =
      sSup (insert (0 : ℝ) ((fun x : E ↦ ν i (f x)) '' T.1)) := by
  rfl

/-- **Schaefer Ch. III, p. 81 (Seminorms generating the `𝔖`-topology).**
If `ν : SeminormFamily 𝕜₂ F ι` generates the topology on `F` (`WithSeminorms ν`) and every
`T ∈ 𝔖` is von Neumann bounded in `E`, then the family of supremum seminorms
`q_{T, i}(f) = sup_{x ∈ T} ν_i(f x)` generates the `𝔖`-topology on `E →SLᵤ[σ, 𝔖] F`. -/
theorem withSeminorms {ι : Type*} (𝔖 : Set (Set E))
    (h𝔖 : ∀ S ∈ 𝔖, IsVonNBounded 𝕜₁ S) {ν : SeminormFamily 𝕜₂ F ι} (hν : WithSeminorms ν) :
    WithSeminorms (supSeminormFamily (σ := σ) 𝔖 h𝔖 hν.continuous_seminorm) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  rw [_root_.UniformConvergenceCLM.nhds_zero_eq_of_basis σ F 𝔖 hν.hasBasis]
  refine le_antisymm ?_ ?_
  · -- Step 1: The `𝔖`-topology is finer than the topology induced by `supSeminormFamily`.
    refine le_iInf fun ⟨T, i⟩ ↦ ?_
    rw [← Filter.map_le_iff_le_comap, Metric.nhds_basis_ball.ge_iff]
    intro r hr
    rw [Filter.mem_map]
    have hr2 : 0 < r / 2 := half_pos hr
    have hball_mem : (ν i).ball 0 (r / 2) ∈ ν.basisSets := by
      rw [← Finset.sup_singleton (f := ν) (b := i)]
      exact ν.basisSets_mem {i} hr2
    have hmem : {f : E →SLᵤ[σ, 𝔖] F | MapsTo f T.1 ((ν i).ball 0 (r / 2))} ∈
        ⨅ S ∈ 𝔖, ⨅ U ∈ ν.basisSets, 𝓟 {f : E →SLᵤ[σ, 𝔖] F | MapsTo f S U} :=
      Filter.mem_iInf_of_mem T.1 (Filter.mem_iInf_of_mem T.2
        (Filter.mem_iInf_of_mem ((ν i).ball 0 (r / 2))
          (Filter.mem_iInf_of_mem hball_mem (Filter.mem_principal_self _))))
    refine Filter.mem_of_superset hmem ?_
    intro f hf
    have hnn : 0 ≤ supSeminorm 𝔖 (h𝔖 T.1 T.2) (hν.continuous_seminorm i) f :=
      apply_nonneg _ f
    change dist (supSeminorm 𝔖 (h𝔖 T.1 T.2) (hν.continuous_seminorm i) f) 0 < r
    rw [Real.dist_0_eq_abs, abs_of_nonneg hnn]
    have hle : supSeminorm 𝔖 (h𝔖 T.1 T.2) (hν.continuous_seminorm i) f ≤ r / 2 := by
      rw [supSeminorm_le_iff (h𝔖 T.1 T.2) (hν.continuous_seminorm i) hr2.le]
      intro x hx
      have hfx : f x ∈ (ν i).ball 0 (r / 2) := hf hx
      rw [Seminorm.mem_ball_zero] at hfx
      exact hfx.le
    exact lt_of_le_of_lt hle (half_lt_self hr)
  · -- Step 2: Conversely, every basic `𝔖`-neighborhood contains a finite intersection of
    -- supremum-seminorm balls.
    refine le_iInf fun S ↦ le_iInf fun hS ↦ le_iInf fun U ↦ le_iInf fun hU ↦ ?_
    obtain ⟨I, r, hr, rfl⟩ := ν.basisSets_iff.mp hU
    clear hU
    rw [le_principal_iff]
    let 𝓕 : Filter (E →SLᵤ[σ, 𝔖] F) :=
      ⨅ Ti : 𝔖 × ι,
        Filter.comap (supSeminormFamily (σ := σ) 𝔖 h𝔖 hν.continuous_seminorm Ti) (𝓝 (0 : ℝ))
    have hI : {f : E →SLᵤ[σ, 𝔖] F | ∀ i ∈ I,
        supSeminorm 𝔖 (h𝔖 S hS) (hν.continuous_seminorm i) f < r} ∈ 𝓕 := by
      classical
      induction I using Finset.induction_on with
      | empty =>
        exact Filter.mem_of_superset Filter.univ_mem fun _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim
      | @insert a s _ ih =>
        have ha : {f : E →SLᵤ[σ, 𝔖] F |
            supSeminorm 𝔖 (h𝔖 S hS) (hν.continuous_seminorm a) f < r} ∈ 𝓕 := by
          refine Filter.mem_of_superset
            (Filter.mem_iInf_of_mem (⟨S, hS⟩, a)
              (Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hr))) ?_
          intro f hf
          have hnn : 0 ≤ supSeminorm 𝔖 (h𝔖 S hS) (hν.continuous_seminorm a) f :=
            apply_nonneg _ f
          have hf' : dist (supSeminorm 𝔖 (h𝔖 S hS) (hν.continuous_seminorm a) f) 0 < r := hf
          rwa [Real.dist_0_eq_abs, abs_of_nonneg hnn] at hf'
        refine Filter.mem_of_superset (Filter.inter_mem ha ih) ?_
        rintro f ⟨hfa, hfs⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hfa
        · exact hfs i his
    refine Filter.mem_of_superset hI ?_
    intro f hf x hx
    change f x ∈ (I.sup ν).ball 0 r
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    exact lt_of_le_of_lt (apply_le_supSeminorm (h𝔖 S hS) (hν.continuous_seminorm i) f hx) (hf i hi)

/-- If `F` is polynormable and every `T ∈ 𝔖` is von Neumann bounded in `E`, then
`E →SLᵤ[σ, 𝔖] F` is polynormable. -/
theorem polynormableSpace [PolynormableSpace 𝕜₂ F] (𝔖 : Set (Set E))
    (h𝔖 : ∀ S ∈ 𝔖, IsVonNBounded 𝕜₁ S) :
    PolynormableSpace 𝕜₂ (E →SLᵤ[σ, 𝔖] F) :=
  (withSeminorms 𝔖 h𝔖 (PolynormableSpace.withSeminorms 𝕜₂ F)).toPolynormableSpace

end Seminorms

end UniformConvergenceCLM

end CLMTopologies

/-! ### Special `𝔖`-topologies: precompact convergence and `𝔖`-duals -/

section PrecompactBasic

/-- Every compact set in a Hausdorff space is precompact. -/
theorem PrecompactConvergenceCLM.isCompact_closure_of_isCompact {E : Type*} [TopologicalSpace E]
    [T2Space E] {S : Set E} (hS : IsCompact S) : IsCompact (closure S) := by
  rwa [hS.isClosed.closure_eq]

end PrecompactBasic

section SpecialTopologies

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]

variable (σ E F) in
/-- The space of continuous semilinear maps `E →SL[σ] F` equipped with the topology of uniform
convergence on precompact (relatively compact) subsets of `E`, i.e., subsets `S ⊆ E` whose
closure `closure S` is compact. -/
abbrev PrecompactConvergenceCLM :=
  UniformConvergenceCLM σ F {S : Set E | IsCompact (closure S)}

namespace PrecompactConvergenceCLM

/-- Every precompact subset of a topological vector space is von Neumann bounded. -/
theorem isVonNBounded_of_isCompact_closure [IsTopologicalAddGroup E] [ContinuousSMul 𝕜₁ E]
    {S : Set E} (hS : IsCompact (closure S)) : IsVonNBounded 𝕜₁ S :=
  (hS.isVonNBounded 𝕜₁).subset subset_closure

variable [IsTopologicalAddGroup F]

/-- Joint continuity of scalar multiplication on `PrecompactConvergenceCLM σ E F`. -/
instance instContinuousSMul [RingHomSurjective σ] [RingHomIsometric σ]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜₁ E] [ContinuousSMul 𝕜₂ F] :
    ContinuousSMul 𝕜₂ (PrecompactConvergenceCLM σ E F) :=
  UniformConvergenceCLM.continuousSMul σ F _ fun _ hS ↦ isVonNBounded_of_isCompact_closure hS

/-- Local convexity of `PrecompactConvergenceCLM σ E F` when `F` is locally convex. -/
instance instLocallyConvexSpace {R : Type*} [Semiring R] [PartialOrder R]
    [Module R F] [ContinuousConstSMul R F] [LocallyConvexSpace R F] [SMulCommClass 𝕜₂ R F] :
    LocallyConvexSpace R (PrecompactConvergenceCLM σ E F) :=
  UniformConvergenceCLM.locallyConvexSpace R _ ⟨∅, by simp⟩
    (directedOn_of_sup_mem fun S T (hS : IsCompact (closure S)) (hT : IsCompact (closure T)) ↦ by
      change IsCompact (closure (S ∪ T))
      rw [closure_union]
      exact hS.union hT)

/-- Hausdorff separation on `PrecompactConvergenceCLM σ E F` when `E` and `F` are Hausdorff. -/
instance instT2Space [T2Space E] [T2Space F] : T2Space (PrecompactConvergenceCLM σ E F) :=
  UniformConvergenceCLM.t2Space σ F _ <| eq_univ_of_forall fun x ↦
    mem_sUnion.mpr ⟨{x}, by simp, mem_singleton x⟩

/-- In a Hausdorff domain `E`, the topology of uniform convergence on precompact sets coincides
with the topology of compact convergence `E →SL_c[σ] F`, because compact sets form a cofinal
subfamily of precompact sets. -/
theorem topologicalSpace_eq_compactConvergenceCLM [T2Space E] :
    (inferInstance : TopologicalSpace (PrecompactConvergenceCLM σ E F)) =
      (inferInstance : TopologicalSpace (CompactConvergenceCLM σ E F)) :=
  UniformConvergenceCLM.topologicalSpace_eq_of_cofinal
    (fun _ hS ↦ isCompact_closure_of_isCompact hS)
    (fun S hS ↦ ⟨{closure S}, singleton_subset_iff.mpr hS, finite_singleton _,
      by simpa using subset_closure⟩)

variable (σ E F) in
/-- Continuous linear equivalence identifying `PrecompactConvergenceCLM σ E F` with
`CompactConvergenceCLM σ E F` when `E` is Hausdorff. -/
def equivCompactConvergenceCLM [T2Space E] [ContinuousConstSMul 𝕜₂ F] :
    PrecompactConvergenceCLM σ E F ≃L[𝕜₂] CompactConvergenceCLM σ E F where
  __ := LinearEquiv.refl 𝕜₂ (E →SL[σ] F)
  continuous_toFun := continuous_id_of_le (topologicalSpace_eq_compactConvergenceCLM).le
  continuous_invFun := continuous_id_of_le (topologicalSpace_eq_compactConvergenceCLM).ge

/-- Pointwise evaluation of `equivCompactConvergenceCLM` agrees with the underlying map. -/
@[simp]
theorem equivCompactConvergenceCLM_apply [T2Space E] [ContinuousConstSMul 𝕜₂ F]
    (f : PrecompactConvergenceCLM σ E F) (x : E) :
    equivCompactConvergenceCLM σ E F f x = f x := by
  rfl

/-- Pointwise evaluation of `(equivCompactConvergenceCLM).symm` agrees with the underlying map. -/
@[simp]
theorem equivCompactConvergenceCLM_symm_apply [T2Space E] [ContinuousConstSMul 𝕜₂ F]
    (f : CompactConvergenceCLM σ E F) (x : E) :
    (equivCompactConvergenceCLM σ E F).symm f x = f x := by
  rfl

end PrecompactConvergenceCLM

end SpecialTopologies

section TotallyBoundedTopologies

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [UniformSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]

variable (σ E F) in
/-- The space of continuous semilinear maps `E →SL[σ] F` equipped with the topology of uniform
convergence on totally bounded (precompact in the uniform sense) subsets of `E`. -/
abbrev TotallyBoundedConvergenceCLM :=
  UniformConvergenceCLM σ F {S : Set E | TotallyBounded S}

namespace TotallyBoundedConvergenceCLM

variable [IsTopologicalAddGroup F]

/-- Joint continuity of scalar multiplication on `TotallyBoundedConvergenceCLM σ E F`. -/
instance instContinuousSMul [RingHomSurjective σ] [RingHomIsometric σ]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜₁ E] [ContinuousSMul 𝕜₂ F] :
    ContinuousSMul 𝕜₂ (TotallyBoundedConvergenceCLM σ E F) :=
  UniformConvergenceCLM.continuousSMul σ F _ fun _ hS ↦ hS.isVonNBounded 𝕜₁

/-- Local convexity of `TotallyBoundedConvergenceCLM σ E F` when `F` is locally convex. -/
instance instLocallyConvexSpace {R : Type*} [Semiring R] [PartialOrder R]
    [Module R F] [ContinuousConstSMul R F] [LocallyConvexSpace R F] [SMulCommClass 𝕜₂ R F] :
    LocallyConvexSpace R (TotallyBoundedConvergenceCLM σ E F) :=
  UniformConvergenceCLM.locallyConvexSpace R _ ⟨∅, totallyBounded_empty⟩
    (directedOn_of_sup_mem fun _ _ hS hT ↦ hS.union hT)

/-- Hausdorff separation on `TotallyBoundedConvergenceCLM σ E F` when `F` is Hausdorff. -/
instance instT2Space [T2Space F] : T2Space (TotallyBoundedConvergenceCLM σ E F) :=
  UniformConvergenceCLM.t2Space σ F _ <| eq_univ_of_forall fun x ↦
    mem_sUnion.mpr ⟨{x}, totallyBounded_singleton x, mem_singleton x⟩

end TotallyBoundedConvergenceCLM

end TotallyBoundedTopologies

section Duals

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The `𝔖`-dual `E'_𝔖` of `E`, i.e., the continuous dual `E →L[𝕜] 𝕜` endowed with the topology
of uniform convergence on the sets in `𝔖`. -/
abbrev UniformConvergenceDual (𝔖 : Set (Set E)) := E →Lᵤ[𝕜, 𝔖] 𝕜

/-- The precompact dual of `E`: `E →L[𝕜] 𝕜` equipped with the topology of uniform convergence on
precompact subsets of `E`. -/
abbrev PrecompactDual := PrecompactConvergenceCLM (RingHom.id 𝕜) E 𝕜

/-- The weak dual `E'_σ` identifies with the `𝔖`-dual for finite subsets of `E`. -/
def uniformConvergenceDualFiniteEquivWeakDual :
    UniformConvergenceDual 𝕜 E {S : Set E | S.Finite} ≃L[𝕜] WeakDual 𝕜 E :=
  PointwiseConvergenceCLM.equivWeakDual 𝕜 E

/-- Pointwise evaluation of `uniformConvergenceDualFiniteEquivWeakDual`. -/
@[simp]
theorem uniformConvergenceDualFiniteEquivWeakDual_apply
    (f : UniformConvergenceDual 𝕜 E {S : Set E | S.Finite}) (x : E) :
    uniformConvergenceDualFiniteEquivWeakDual 𝕜 E f x = f x := by
  rfl

/-- Pointwise evaluation of `(uniformConvergenceDualFiniteEquivWeakDual).symm`. -/
@[simp]
theorem uniformConvergenceDualFiniteEquivWeakDual_symm_apply
    (f : WeakDual 𝕜 E) (x : E) :
    (uniformConvergenceDualFiniteEquivWeakDual 𝕜 E).symm f x = f x := by
  rfl

/-- The strong dual `E'_β` (`StrongDual 𝕜 E`) identifies with the `𝔖`-dual for all von Neumann
bounded subsets of `E`. -/
def uniformConvergenceDualBoundedEquivStrongDual :
    UniformConvergenceDual 𝕜 E {S : Set E | IsVonNBounded 𝕜 S} ≃L[𝕜] StrongDual 𝕜 E where
  __ := LinearEquiv.refl 𝕜 (E →L[𝕜] 𝕜)
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Pointwise evaluation of `uniformConvergenceDualBoundedEquivStrongDual`. -/
@[simp]
theorem uniformConvergenceDualBoundedEquivStrongDual_apply
    (f : UniformConvergenceDual 𝕜 E {S : Set E | IsVonNBounded 𝕜 S}) (x : E) :
    uniformConvergenceDualBoundedEquivStrongDual 𝕜 E f x = f x := by
  rfl

/-- Pointwise evaluation of `(uniformConvergenceDualBoundedEquivStrongDual).symm`. -/
@[simp]
theorem uniformConvergenceDualBoundedEquivStrongDual_symm_apply
    (f : StrongDual 𝕜 E) (x : E) :
    (uniformConvergenceDualBoundedEquivStrongDual 𝕜 E).symm f x = f x := by
  rfl

end Duals

/-! ### Equicontinuous subsets of `E →SL[σ] F` (Schaefer Ch. III, Cor. to 4.1 & 4.5) -/

section Equicontinuity

namespace UniformConvergenceCLM

section NhdsZeroAndBounded

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F]

/-- Characterization of equicontinuity of a set `H ⊆ E →SL[σ] F` in terms of `0`-neighborhoods:
`H` is equicontinuous (as a family of maps `E → F`) if and only if for every `0`-neighborhood
`V ⊆ F`, there exists a `0`-neighborhood `U ⊆ E` such that `f '' U ⊆ V` for all `f ∈ H`. -/
theorem equicontinuous_iff_nhds_zero {H : Set (E →SL[σ] F)} :
    Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) ↔
      ∀ V ∈ 𝓝 (0 : F), ∃ U ∈ 𝓝 (0 : E), ∀ f ∈ H, f '' U ⊆ V := by
  constructor
  · intro heq V hV
    have hUent : {p : F × F | p.2 - p.1 ∈ V} ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap hV
    have h0 := heq 0 _ hUent
    refine ⟨{x : E | ∀ f : H, ((f : E →SL[σ] F) 0, (f : E →SL[σ] F) x) ∈
      {p : F × F | p.2 - p.1 ∈ V}}, h0, ?_⟩
    rintro f hf _ ⟨x, hx, rfl⟩
    simpa using hx ⟨f, hf⟩
  · intro h x₀ W hW
    obtain ⟨V, hV, hVW⟩ := ((𝓝 (0 : F)).basis_sets.uniformity_of_nhds_zero).mem_iff.mp hW
    obtain ⟨U, hU, hUV⟩ := h V hV
    have hx₀U : (fun y ↦ x₀ + y) '' U ∈ 𝓝 x₀ := by
      rw [← map_add_left_nhds_zero]
      exact image_mem_map hU
    filter_upwards [hx₀U] with x hx f
    rcases hx with ⟨u, hu, rfl⟩
    refine hVW ?_
    change (f : E →SL[σ] F) (x₀ + u) - (f : E →SL[σ] F) x₀ ∈ V
    rw [map_add, add_sub_cancel_left]
    exact hUV f f.2 (mem_image_of_mem _ hu)

/-- **Schaefer Ch. III, Corollary to 4.1 (boundedness of equicontinuous sets).**
Every equicontinuous subset `H ⊆ E →SL[σ] F` is von Neumann bounded in `E →SLᵤ[σ, 𝔖] F` for any
family `𝔖` of von Neumann bounded subsets of `E`. -/
theorem isVonNBounded_of_equicontinuous [RingHomSurjective σ] [RingHomIsometric σ]
    [ContinuousConstSMul 𝕜₂ F] {𝔖 : Set (Set E)} (h𝔖 : ∀ T ∈ 𝔖, IsVonNBounded 𝕜₁ T)
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    IsVonNBounded 𝕜₂ ((_root_.UniformConvergenceCLM.ofFun σ F 𝔖) '' H) := by
  rw [_root_.UniformConvergenceCLM.isVonNBounded_iff]
  intro T hT V hV
  obtain ⟨U, hU, hUV⟩ := equicontinuous_iff_nhds_zero.mp hH V hV
  obtain ⟨r, _, hr⟩ := (h𝔖 T hT hU).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc y hy ↦ ?_⟩
  rcases hy with ⟨f, ⟨f₀, hf₀, rfl⟩, x, hx, rfl⟩
  obtain ⟨a, rfl⟩ := RingHom.surjective σ c
  have ha : r ≤ ‖a‖ := by rwa [RingHomIsometric.norm_map] at hc
  rcases hr a ha hx with ⟨u, hu, rfl⟩
  refine ⟨f₀ u, hUV f₀ hf₀ (mem_image_of_mem _ hu), ?_⟩
  exact (map_smulₛₗ f₀ a u).symm

end NhdsZeroAndBounded

section SubspaceTopologyAgreement

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F]

private theorem comap_uniformSpace_eq_comap_uniformOnFun
    (𝔖 : Set (Set E)) (H : Set (E →SL[σ] F)) :
    (_root_.UniformConvergenceCLM.instUniformSpace σ F 𝔖).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F 𝔖 f.1) =
      (_root_.UniformOnFun.uniformSpace E F 𝔖).comap
        (fun (f : H) ↦ _root_.UniformOnFun.ofFun 𝔖 (fun x : E ↦ (f : E →SL[σ] F) x)) := by
  rw [_root_.UniformConvergenceCLM.uniformSpace_eq, ← UniformSpace.comap_comap]
  rfl

/-- **Schaefer Ch. III, §4.5 (uniform-structure coincidence on equicontinuous sets).**
On an equicontinuous subset `H ⊆ E →SL[σ] F`, the uniform structure inherited from uniform
convergence on any compact covering `𝔖` of `E` coincides with the uniform structure inherited
from pointwise convergence `E →SLₚₜ[σ] F`. -/
theorem comap_uniformSpace_eq_pointwise_of_equicontinuous
    {𝔖 : Set (Set E)} (hcov : ⋃₀ 𝔖 = univ) (hcomp : ∀ K ∈ 𝔖, IsCompact K)
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    (_root_.UniformConvergenceCLM.instUniformSpace σ F 𝔖).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F 𝔖 f.1) =
      (_root_.UniformConvergenceCLM.instUniformSpace σ F {S : Set E | S.Finite}).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) := by
  have h1 := comap_uniformSpace_eq_comap_uniformOnFun (σ := σ) (F := F) 𝔖 H
  have h2 : (_root_.UniformConvergenceCLM.instUniformSpace σ F {S : Set E | S.Finite}).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) =
      (Pi.uniformSpace (fun _ : E ↦ F)).comap (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) := by
    have hpt : (_root_.UniformConvergenceCLM.instUniformSpace σ F {S : Set E | S.Finite}) =
        (Pi.uniformSpace (fun _ : E ↦ F)).comap
          (fun f : E →SLᵤ[σ, {S : Set E | S.Finite}] F ↦ (f : E → F)) := by
      have he := (PointwiseConvergenceCLM.isUniformEmbedding_coeFn σ E F).isUniformInducing
      exact he.comap_uniformSpace.symm
    rw [hpt, ← UniformSpace.comap_comap]
    rfl
  rw [h1, h2]
  have hpi := EquicontinuousOn.comap_uniformOnFun_eq (X := E) (α := F)
    (F := fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) hcomp (fun K _ ↦ hH.equicontinuousOn K)
  change (_root_.UniformOnFun.uniformSpace E F 𝔖).comap
      (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) = _
  rw [hpi]
  let φ : ((⋃₀ 𝔖) → F) ≃ᵤ (E → F) :=
    UniformEquiv.piCongrLeft (β := fun _ ↦ F) (Equiv.subtypeUnivEquiv (eq_univ_iff_forall.mp hcov))
  have hcomp_eq : (⋃₀ 𝔖).domRestrict ∘ (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) =
      φ.symm ∘ (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x) := rfl
  rw [hcomp_eq, UniformSpace.comap_comap]
  exact congrArg (UniformSpace.comap _) φ.symm.isUniformInducing.comap_uniformSpace

/-- **Schaefer Ch. III, §4.5 (topology coincidence: compact vs. pointwise convergence).**
On an equicontinuous subset `H ⊆ E →SL[σ] F`, the subspace topology inherited from compact
convergence `E →SL_c[σ] F` equals the subspace topology inherited from pointwise convergence
`E →SLₚₜ[σ] F`. -/
theorem subtype_topologicalSpace_compact_eq_pointwise_of_equicontinuous
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | IsCompact S}).induced
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | IsCompact S} f.1) =
      (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | S.Finite}).induced
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) := by
  have hu := comap_uniformSpace_eq_pointwise_of_equicontinuous
    (σ := σ) (E := E) (F := F) sUnion_isCompact_eq_univ (fun _ h ↦ h) hH
  have ht := congrArg (fun u : UniformSpace H ↦ u.toTopologicalSpace) hu
  simpa only [UniformSpace.toTopologicalSpace_comap,
    _root_.UniformConvergenceCLM.uniformity_toTopologicalSpace_eq] using ht

/-- **Schaefer Ch. III, §4.5 (topology coincidence: precompact vs. pointwise convergence).**
When `E` is Hausdorff and `H ⊆ E →SL[σ] F` is equicontinuous, the subspace topology inherited from
precompact convergence `PrecompactConvergenceCLM σ E F` equals the subspace topology inherited
from pointwise convergence `PointwiseConvergenceCLM σ E F`. -/
theorem subtype_topologicalSpace_precompact_eq_pointwise_of_equicontinuous [T2Space E]
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    (_root_.UniformConvergenceCLM.instTopologicalSpace σ F
          {S : Set E | IsCompact (closure S)}).induced
        (fun f : H ↦
          _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | IsCompact (closure S)} f.1) =
      (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | S.Finite}).induced
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) := by
  have hpre : _root_.UniformConvergenceCLM.instTopologicalSpace σ F
        {S : Set E | IsCompact (closure S)} =
      _root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | IsCompact S} :=
    PrecompactConvergenceCLM.topologicalSpace_eq_compactConvergenceCLM
  change (_root_.UniformConvergenceCLM.instTopologicalSpace σ F
        {S : Set E | IsCompact (closure S)}).induced (fun f : H ↦ f.1) =
    (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | S.Finite}).induced
      (fun f : H ↦ f.1)
  rw [hpre]
  exact subtype_topologicalSpace_compact_eq_pointwise_of_equicontinuous hH

/-- **Schaefer Ch. III, §4.5 (homeomorphism on equicontinuous sets: precompact vs. pointwise).**
When `E` is Hausdorff and `H ⊆ E →SL[σ] F` is equicontinuous, the identity yields a homeomorphism
between `H` with the subspace topology from `PrecompactConvergenceCLM σ E F` and `H` with the
subspace topology from `PointwiseConvergenceCLM σ E F`. -/
def equicontinuousPrecompactHomeomorphPointwise [T2Space E] {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    {f : PrecompactConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} ≃ₜ
      {f : PointwiseConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_id_of_le (subtype_topologicalSpace_precompact_eq_pointwise_of_equicontinuous hH).le
  continuous_invFun :=
    continuous_id_of_le (subtype_topologicalSpace_precompact_eq_pointwise_of_equicontinuous hH).ge

/-- Pointwise evaluation of `equicontinuousPrecompactHomeomorphPointwise`. -/
@[simp]
theorem equicontinuousPrecompactHomeomorphPointwise_apply [T2Space E] {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : PrecompactConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    (equicontinuousPrecompactHomeomorphPointwise hH f).1 x = f.1 x := by
  rfl

/-- Pointwise evaluation of `(equicontinuousPrecompactHomeomorphPointwise).symm`. -/
@[simp]
theorem equicontinuousPrecompactHomeomorphPointwise_symm_apply [T2Space E] {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : PointwiseConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    ((equicontinuousPrecompactHomeomorphPointwise hH).symm f).1 x = f.1 x := by
  rfl

/-- **Schaefer Ch. III, §4.5 (homeomorphism on equicontinuous sets: compact vs. pointwise).**
For any equicontinuous subset `H ⊆ E →SL[σ] F`, the identity yields a homeomorphism between `H`
with the subspace topology from `CompactConvergenceCLM σ E F` and `H` with the subspace topology
from `PointwiseConvergenceCLM σ E F`. -/
def equicontinuousCompactHomeomorphPointwise {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    {f : CompactConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} ≃ₜ
      {f : PointwiseConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_id_of_le (subtype_topologicalSpace_compact_eq_pointwise_of_equicontinuous hH).le
  continuous_invFun :=
    continuous_id_of_le (subtype_topologicalSpace_compact_eq_pointwise_of_equicontinuous hH).ge

/-- Pointwise evaluation of `equicontinuousCompactHomeomorphPointwise`. -/
@[simp]
theorem equicontinuousCompactHomeomorphPointwise_apply {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : CompactConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    (equicontinuousCompactHomeomorphPointwise hH f).1 x = f.1 x := by
  rfl

/-- Pointwise evaluation of `(equicontinuousCompactHomeomorphPointwise).symm`. -/
@[simp]
theorem equicontinuousCompactHomeomorphPointwise_symm_apply {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : PointwiseConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    ((equicontinuousCompactHomeomorphPointwise hH).symm f).1 x = f.1 x := by
  rfl

end SubspaceTopologyAgreement

section TotallyBoundedAgreement

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F]

private theorem exists_nhds_zero_add_three_subset {N : Set F} (hN : N ∈ 𝓝 (0 : F)) :
    ∃ N₁ ∈ 𝓝 (0 : F), ∀ a ∈ N₁, ∀ b ∈ N₁, ∀ c ∈ N₁, a + b + c ∈ N := by
  have hcont : Continuous (fun p : (F × F) × F ↦ p.1.1 + p.1.2 + p.2) :=
    (continuous_fst.fst.add continuous_fst.snd).add continuous_snd
  have hpre : (fun p : (F × F) × F ↦ p.1.1 + p.1.2 + p.2) ⁻¹' N ∈
      𝓝 (((0 : F), (0 : F)), (0 : F)) :=
    hcont.tendsto ((0, 0), 0) (by simpa using hN)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  obtain ⟨A, hA, C, hC, hAC⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := Filter.mem_prod_iff.mp hA
  refine ⟨A₁ ∩ A₂ ∩ C, Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hC, fun a ha b hb c hc ↦ ?_⟩
  exact hAC (mk_mem_prod (hA₁₂ (mk_mem_prod ha.1.1 hb.1.2)) hc.2)

/-- **Schaefer Ch. III, §4.5 (uniform-structure coincidence: totally bounded vs. pointwise).**
On an equicontinuous subset `H ⊆ E →SL[σ] F`, the uniform structure inherited from uniform
convergence on totally bounded subsets of `E` coincides with the uniform structure inherited from
pointwise convergence `E →SLₚₜ[σ] F`. -/
theorem comap_uniformSpace_totallyBounded_eq_pointwise_of_equicontinuous
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    (_root_.UniformConvergenceCLM.instUniformSpace σ F {S : Set E | TotallyBounded S}).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | TotallyBounded S} f.1) =
      (_root_.UniformConvergenceCLM.instUniformSpace σ F {S : Set E | S.Finite}).comap
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) := by
  -- Step 1: Rewrite both subspace uniformities as comaps of `UniformOnFun.uniformSpace`.
  rw [comap_uniformSpace_eq_comap_uniformOnFun (σ := σ) (F := F) {S : Set E | TotallyBounded S} H,
    comap_uniformSpace_eq_comap_uniformOnFun (σ := σ) (F := F) {S : Set E | S.Finite} H]
  refine le_antisymm ?_ ?_
  · -- Step 2: Every finite set is totally bounded, so totally bounded convergence is finer.
    have hmono : (_root_.UniformOnFun.uniformSpace E F {S : Set E | TotallyBounded S} :
          UniformSpace (E → F)) ≤
        (_root_.UniformOnFun.uniformSpace E F {S : Set E | S.Finite} : UniformSpace (E → F)) :=
      _root_.UniformOnFun.mono le_rfl fun _ hS ↦ hS.totallyBounded
    exact UniformSpace.comap_monotone hmono
  · -- Step 3: Conversely, cover each totally bounded `S` by finitely many translates of a
    -- uniform equicontinuity `0`-neighborhood `U₀`.
    rw [UniformSpace.le_def]
    intro W hW
    rw [uniformity_comap] at hW ⊢
    obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hW
    have hbasis := _root_.UniformOnFun.hasBasis_uniformity E F {S : Set E | TotallyBounded S}
      ⟨∅, totallyBounded_empty⟩ (directedOn_of_sup_mem fun _ _ hS hT ↦ hS.union hT)
    rw [hbasis.mem_iff] at hV
    obtain ⟨⟨S, E_ent⟩, ⟨hS, hE_ent⟩, hSV⟩ := hV
    rw [uniformity_eq_comap_nhds_zero] at hE_ent
    obtain ⟨N, hN, hNE⟩ := Filter.mem_comap.mp hE_ent
    obtain ⟨N₁, hN₁, hN₁3⟩ := exists_nhds_zero_add_three_subset hN
    have hN₁_sym : N₁ ∩ (-N₁) ∈ 𝓝 (0 : F) :=
      Filter.inter_mem hN₁ (neg_mem_nhds_zero F hN₁)
    obtain ⟨U₀, hU₀, hU₀_img⟩ := equicontinuous_iff_nhds_zero.mp hH (N₁ ∩ (-N₁)) hN₁_sym
    obtain ⟨F₀, hF₀_fin, hF₀_cov⟩ :=
      totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hS U₀ hU₀
    have hN₁_ent : {p : F × F | p.2 - p.1 ∈ N₁} ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.preimage_mem_comap hN₁
    have hpt_mem : _root_.UniformOnFun.gen {S : Set E | S.Finite} F₀ {p : F × F | p.2 - p.1 ∈ N₁} ∈
        (_root_.UniformOnFun.uniformSpace E F {S : Set E | S.Finite}).uniformity :=
      _root_.UniformOnFun.gen_mem_uniformity F {S : Set E | S.Finite} hF₀_fin hN₁_ent
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hpt_mem) ?_
    rintro ⟨f, g⟩ hfg
    refine hVW (hSV ?_)
    intro x hx
    obtain ⟨y, hyF₀, hxy⟩ := Set.mem_iUnion₂.mp (hF₀_cov hx)
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ U₀, y + u = x := by
      rcases hxy with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    have hgu : (g : E →SL[σ] F) u ∈ N₁ := (hU₀_img g g.2 (mem_image_of_mem _ hu)).1
    have hdiff_y : (g : E →SL[σ] F) y - (f : E →SL[σ] F) y ∈ N₁ := hfg y hyF₀
    have hfu_neg : -(f : E →SL[σ] F) u ∈ N₁ := by
      have hfneg := (hU₀_img f f.2 (mem_image_of_mem _ hu)).2
      simpa using hfneg
    have hsum : (g : E →SL[σ] F) (y + u) - (f : E →SL[σ] F) (y + u) =
        (g : E →SL[σ] F) u + ((g : E →SL[σ] F) y - (f : E →SL[σ] F) y) +
          (-(f : E →SL[σ] F) u) := by
      rw [map_add, map_add]
      abel
    refine hNE ?_
    change (g : E →SL[σ] F) (y + u) - (f : E →SL[σ] F) (y + u) ∈ N
    rw [hsum]
    exact hN₁3 _ hgu _ hdiff_y _ hfu_neg

/-- **Schaefer Ch. III, §4.5 (topology coincidence: totally bounded vs. pointwise convergence).**
On an equicontinuous subset `H ⊆ E →SL[σ] F`, the subspace topology inherited from uniform
convergence on totally bounded subsets of `E` coincides with the subspace topology inherited from
pointwise convergence `E →SLₚₜ[σ] F`. -/
theorem subtype_topologicalSpace_totallyBounded_eq_pointwise_of_equicontinuous
    {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | TotallyBounded S}).induced
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | TotallyBounded S} f.1) =
      (_root_.UniformConvergenceCLM.instTopologicalSpace σ F {S : Set E | S.Finite}).induced
        (fun f : H ↦ _root_.UniformConvergenceCLM.ofFun σ F {S : Set E | S.Finite} f.1) := by
  have hu := comap_uniformSpace_totallyBounded_eq_pointwise_of_equicontinuous (σ := σ) hH
  have ht := congrArg (fun u : UniformSpace H ↦ u.toTopologicalSpace) hu
  simpa only [UniformSpace.toTopologicalSpace_comap,
    _root_.UniformConvergenceCLM.uniformity_toTopologicalSpace_eq] using ht

/-- **Schaefer Ch. III, §4.5 (equicontinuous homeomorphism: totally bounded vs. pointwise).**
For any equicontinuous subset `H ⊆ E →SL[σ] F`, the identity yields a homeomorphism between `H`
with the subspace topology from `TotallyBoundedConvergenceCLM σ E F` and `H` with the subspace
topology from `PointwiseConvergenceCLM σ E F`. -/
def equicontinuousTotallyBoundedHomeomorphPointwise {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x)) :
    {f : TotallyBoundedConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} ≃ₜ
      {f : PointwiseConvergenceCLM σ E F //
        (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H} where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_id_of_le
      (subtype_topologicalSpace_totallyBounded_eq_pointwise_of_equicontinuous hH).le
  continuous_invFun :=
    continuous_id_of_le
      (subtype_topologicalSpace_totallyBounded_eq_pointwise_of_equicontinuous hH).ge

/-- Pointwise evaluation of `equicontinuousTotallyBoundedHomeomorphPointwise`. -/
@[simp]
theorem equicontinuousTotallyBoundedHomeomorphPointwise_apply {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : TotallyBoundedConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    (equicontinuousTotallyBoundedHomeomorphPointwise hH f).1 x = f.1 x := by
  rfl

/-- Pointwise evaluation of `(equicontinuousTotallyBoundedHomeomorphPointwise).symm`. -/
@[simp]
theorem equicontinuousTotallyBoundedHomeomorphPointwise_symm_apply {H : Set (E →SL[σ] F)}
    (hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →SL[σ] F) x))
    (f : {f : PointwiseConvergenceCLM σ E F //
      (_root_.UniformConvergenceCLM.ofFun σ F _).symm f ∈ H}) (x : E) :
    ((equicontinuousTotallyBoundedHomeomorphPointwise hH).symm f).1 x = f.1 x := by
  rfl

end TotallyBoundedAgreement

end UniformConvergenceCLM

end Equicontinuity

/-! ### Private non-vacuity and concrete domain checks -/

section Witnesses

-- Concrete check on `E = F = EuclideanSpace ℂ (Fin 2)` verifying joint satisfiability of the
-- `𝔖`-topology and equicontinuity theorems.
example :
    let E := EuclideanSpace ℂ (Fin 2)
    let 𝔖 : Set (Set E) := {S | IsVonNBounded ℂ S}
    let H : Set (E →L[ℂ] E) := Metric.closedBall (0 : E →L[ℂ] E) 1
    (IsTopologicalAddGroup (E →Lᵤ[ℂ, 𝔖] E) ∧ ContinuousSMul ℂ (E →Lᵤ[ℂ, 𝔖] E) ∧
      LocallyConvexSpace ℝ (E →Lᵤ[ℂ, 𝔖] E) ∧ T2Space (E →Lᵤ[ℂ, 𝔖] E)) ∧
    Equicontinuous (fun (f : H) (x : E) ↦ (f : E →L[ℂ] E) x) ∧
    IsVonNBounded ℂ ((_root_.UniformConvergenceCLM.ofFun (RingHom.id ℂ) E 𝔖) '' H) := by
  intro E 𝔖 H
  have h𝔖₁ : 𝔖.Nonempty := ⟨∅, isVonNBounded_empty ℂ E⟩
  have h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖 := directedOn_of_sup_mem fun _ _ ↦ IsVonNBounded.union
  have h𝔖₃ : ∀ S ∈ 𝔖, IsVonNBounded ℂ S := fun _ h ↦ h
  have hdense : Dense (Submodule.span ℂ (⋃₀ 𝔖) : Set E) := by
    rw [sUnion_isVonNBounded_eq_univ, Submodule.span_univ]
    exact dense_univ
  have hH : Equicontinuous (fun (f : H) (x : E) ↦ (f : E →L[ℂ] E) x) := by
    rw [UniformConvergenceCLM.equicontinuous_iff_nhds_zero]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨Metric.ball (0 : E) ε, Metric.ball_mem_nhds 0 hε, ?_⟩
    rintro f hf _ ⟨x, hx, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hfn : ‖f‖ ≤ 1 := by simpa [H, Metric.mem_closedBall, dist_zero_right] using hf
    calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < ε := hx
  exact ⟨UniformConvergenceCLM.tvs_locallyConvex_t2 𝔖 h𝔖₁ h𝔖₂ h𝔖₃ hdense, hH,
    UniformConvergenceCLM.isVonNBounded_of_equicontinuous h𝔖₃ hH⟩

-- Concrete non-normable Fréchet check on `E = ℕ → ℂ` verifying supremum seminorm evaluation
-- on the closed unit polydisk.
example :
    let E := ℕ → ℂ
    let T : Set E := {x : E | ∀ n : ℕ, ‖x n‖ ≤ 1}
    let hT : IsVonNBounded ℂ T := by
      rw [isVonNBounded_pi_iff]
      intro n
      refine (NormedSpace.isVonNBounded_closedBall ℂ ℂ 1).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hx n
    let hν : Continuous (normSeminorm ℂ ℂ) := by
      simpa [coe_normSeminorm] using (continuous_norm : Continuous (norm : ℂ → ℝ))
    UniformConvergenceCLM.supSeminorm (σ := RingHom.id ℂ) (E := E) (F := ℂ)
      {T} hT hν (_root_.UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ {T}
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) 0)) = 1 := by
  intro E T hT hν
  have hTne : T.Nonempty := ⟨0, fun _ ↦ by change ‖(0 : ℂ)‖ ≤ 1; simp⟩
  rw [UniformConvergenceCLM.supSeminorm_eq_sSup_of_nonempty _ hT hTne hν]
  apply le_antisymm
  · refine csSup_le (hTne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx 0
  · refine le_csSup (UniformConvergenceCLM.bddAbove_seminorm_image hT hν _) ?_
    refine ⟨fun _ ↦ 1, fun _ ↦ by change ‖(1 : ℂ)‖ ≤ 1; simp, ?_⟩
    change ‖(1 : ℂ)‖ = 1
    simp

end Witnesses

end PaperLib
