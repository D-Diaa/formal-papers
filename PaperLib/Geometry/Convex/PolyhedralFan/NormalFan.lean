module

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# General Polyhedral Fans with Lineality, Skeletons, and Polytope Normal Fans

Real polyhedral fans without the salience restriction, supporting cones with nontrivial lineality
spaces, codimension-$k$ skeletons and relative-interior strata, normal fans of arbitrary nonempty
convex polytopes, and Minkowski-sum common refinement:

- **Pointed cone span, lineality, face dimension, and interior (`PointedCone`)**: translation
  invariance (`add_mem_iff_of_neg_mem`, `add_mem_iff_of_mem_lineal`), equality of `vectorSpan` and
  `Submodule.span` (`vectorSpan_coe_eq_span`, `affineDim_coe_eq_finrank_span`), strict dimension
  drop on proper faces (`IsFaceOf.eq_of_span_eq`, `IsFaceOf.affineDim_lt_of_ne`), and ambient vs.
  relative interior (`intrinsicInterior_eq_interior_of_finrank_vectorSpan_eq`,
  `interior_nonempty_of_finrank_vectorSpan_eq`, `interior_eq_empty_of_finrank_vectorSpan_lt`).
- **General polyhedral fans (`Convex.GeneralPolyhedralFan`)**: finite families of finitely
  generated pointed cones closed under faces and meeting in common faces, embedding
  `PolyhedralFan.toGeneralPolyhedralFan`, common lineality `lineality` / `linealityCone`, support,
  completeness, refinement (`Refines`, `IsCoarseningOf`), `mapEquiv`, `coarsestCommonRefinement`,
  relative-interior carrier `carrier`, and codimension-$k$ skeleton `codimSkeleton`.
- **Polytope normal fans & Minkowski sums (`Convex.IsPolytope.generalNormalFan`)**: face-inclusion
  reversal `normalCone_subset_normalCone_iff`, complete normal fan of any nonempty polytope with
  lineality `(vectorSpan ℝ P)ᗮ`, skeleton cones indexed by `k ≤ affineDim F`, Minkowski-sum
  refinement `generalNormalFan_add`, and a non-salient planar segment witness.

## Main declarations

- `PointedCone.add_mem_iff_of_neg_mem`, `PointedCone.vectorSpan_coe_eq_span`,
  `PointedCone.affineDim_coe_eq_finrank_span`, `PointedCone.IsFaceOf.eq_of_span_eq`,
  `PointedCone.IsFaceOf.affineDim_lt_of_ne`,
  `PointedCone.intrinsicInterior_eq_interior_of_finrank_vectorSpan_eq`,
  `PointedCone.interior_nonempty_of_finrank_vectorSpan_eq`,
  `PointedCone.interior_eq_empty_of_finrank_vectorSpan_lt`.
- `Convex.GeneralPolyhedralFan`, `Convex.PolyhedralFan.toGeneralPolyhedralFan`,
  `Convex.GeneralPolyhedralFan.conesFinset`, `Convex.GeneralPolyhedralFan.lineality`,
  `Convex.GeneralPolyhedralFan.linealityCone`, `Convex.GeneralPolyhedralFan.mem_cone_add_iff`,
  `Convex.GeneralPolyhedralFan.support`, `Convex.GeneralPolyhedralFan.IsComplete`,
  `Convex.GeneralPolyhedralFan.Refines`, `Convex.GeneralPolyhedralFan.IsCoarseningOf`,
  `Convex.GeneralPolyhedralFan.mapEquiv`, `Convex.GeneralPolyhedralFan.coarsestCommonRefinement`,
  `Convex.GeneralPolyhedralFan.carrier`, `Convex.GeneralPolyhedralFan.codimSkeleton`,
  `Convex.GeneralPolyhedralFan.codimSkeleton_support_sdiff_succ`,
  `Convex.GeneralPolyhedralFan.univ_sdiff_codimSkeleton_one_support`.
- `Convex.normalCone_add`, `Convex.IsPolytope.normalCone_subset_normalCone_iff`,
  `Convex.IsPolytope.generalNormalFan`, `Convex.IsPolytope.isComplete_generalNormalFan`,
  `Convex.IsPolytope.carrier_generalNormalFan`, `Convex.IsPolytope.lineality_generalNormalFan`,
  `Convex.IsPolytope.codimSkeleton_generalNormalFan_cones`,
  `Convex.IsPolytope.generalNormalFan_add`, `Convex.generalNormalFan_horizontalSegmentFinTwo`.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Pointed cone span, lineality, face dimension, and interior -/

namespace PointedCone

section ModuleConeSpan

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- If both `u` and `-u` belong to a pointed cone `σ`, then `σ` is invariant under `+ u`. -/
theorem add_mem_iff_of_neg_mem {σ : PointedCone ℝ E} {u : E} (hu : u ∈ σ) (hnu : -u ∈ σ) (x : E) :
    x + u ∈ σ ↔ x ∈ σ :=
  ⟨fun h ↦ by simpa [add_neg_cancel_right] using σ.add_mem h hnu, fun hx ↦ σ.add_mem hx hu⟩

/-- Every pointed cone is translation-invariant along its lineality submodule `σ.lineal`. -/
theorem add_mem_iff_of_mem_lineal {σ : PointedCone ℝ E} {u : E} (hu : u ∈ σ.lineal) (x : E) :
    x + u ∈ σ ↔ x ∈ σ :=
  let ⟨hu₁, hu₂⟩ := mem_lineal.mp hu; add_mem_iff_of_neg_mem hu₁ hu₂ x

/-- For any pointed cone `σ`, `vectorSpan ℝ (σ : Set E)` coincides with `Submodule.span ℝ σ`. -/
theorem vectorSpan_coe_eq_span (σ : PointedCone ℝ E) :
    vectorSpan ℝ (σ : Set E) = Submodule.span ℝ (σ : Set E) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ by
    simpa [sub_zero] using vsub_mem_vectorSpan ℝ hx σ.zero_mem)
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

/-- The affine dimension of a pointed cone equals the `ℝ`-finrank of its linear span. -/
theorem affineDim_coe_eq_finrank_span (σ : PointedCone ℝ E) :
    Convex.affineDim (σ : Set E) = Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) := by
  rw [Convex.affineDim_def, σ.vectorSpan_coe_eq_span]

/-- Linear equivalences preserve the affine dimension of pointed cones. -/
theorem affineDim_map_linearEquiv (σ : PointedCone ℝ E) (e : E ≃ₗ[ℝ] F) :
    Convex.affineDim (σ.map (e : E →ₗ[ℝ] F) : Set F) = Convex.affineDim (σ : Set E) := by
  rw [affineDim_coe_eq_finrank_span, affineDim_coe_eq_finrank_span, coe_map,
    ← Submodule.map_span, LinearEquiv.finrank_map_eq]

/-- A face `τ` of a pointed cone `σ` with the same linear span as `σ` must equal `σ`. -/
theorem IsFaceOf.eq_of_span_eq {σ τ : PointedCone ℝ E} (hτ : τ.IsFaceOf σ)
    (hspan : Submodule.span ℝ (τ : Set E) = Submodule.span ℝ (σ : Set E)) : τ = σ := by
  refine le_antisymm hτ.le fun y hy ↦ ?_
  obtain ⟨p, hp, n, hn, rfl⟩ := mem_span.mp (hspan.symm ▸ Submodule.subset_span hy)
  exact hτ.mem_of_add_mem_left hy (hτ.le hn) (by simpa [sub_add_cancel] using hp)

/-- Any proper face of a pointed cone in a finite-dimensional space has strictly smaller dimension.
-/
theorem IsFaceOf.affineDim_lt_of_ne [FiniteDimensional ℝ E] {σ τ : PointedCone ℝ E}
    (hτ : τ.IsFaceOf σ) (hne : τ ≠ σ) :
    Convex.affineDim (τ : Set E) < Convex.affineDim (σ : Set E) := by
  rw [τ.affineDim_coe_eq_finrank_span, σ.affineDim_coe_eq_finrank_span]
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (Submodule.span_mono hτ.le) fun hEq ↦ hne (hτ.eq_of_span_eq hEq))

end ModuleConeSpan

section NormedConeInterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pointed cone of strictly smaller dimension than `E` has empty ambient interior. -/
theorem interior_eq_empty_of_finrank_vectorSpan_lt {σ : PointedCone ℝ E}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (σ : Set E)) < Module.finrank ℝ E) :
    interior (σ : Set E) = ∅ := by
  refine Set.not_nonempty_iff_eq_empty.mp fun ⟨p, hp⟩ ↦ hdim.ne ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have htop : vectorSpan ℝ (σ : Set E) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : p + t • v ∈ (σ : Set E) := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ (σ : Set E) := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
    simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ (σ : Set E)).smul_mem t⁻¹ hsub
  rw [htop, finrank_top]

variable [FiniteDimensional ℝ E]

/-- When a pointed cone spans `E`, its relative interior coincides with its ambient interior. -/
theorem intrinsicInterior_eq_interior_of_finrank_vectorSpan_eq {σ : PointedCone ℝ E}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (σ : Set E)) = Module.finrank ℝ E) :
    intrinsicInterior ℝ (σ : Set E) = interior (σ : Set E) := by
  have htop : affineSpan ℝ (σ : Set E) = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ σ.zero_mem⟩).mp
      (by rw [direction_affineSpan]; exact Submodule.eq_top_of_finrank_eq hdim)
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, htop, mem_interior_iff_mem_nhds]
  simp only [AffineSubspace.mem_top, forall_const, true_and]; rfl

/-- Full-dimensional pointed cones in finite-dimensional normed spaces have nonempty interior. -/
theorem interior_nonempty_of_finrank_vectorSpan_eq {σ : PointedCone ℝ E}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (σ : Set E)) = Module.finrank ℝ E) :
    (interior (σ : Set E)).Nonempty := by
  rw [← intrinsicInterior_eq_interior_of_finrank_vectorSpan_eq hdim]
  exact (Set.nonempty_of_mem σ.zero_mem).intrinsicInterior σ.convex

end NormedConeInterior

end PointedCone

/-! ### 2. General polyhedral fans, lineality, transport, and common refinement -/

namespace Convex

/-- A **general real polyhedral fan** in `E` is a finite collection of finitely generated pointed
cones closed under faces whose pairwise intersections are faces of each (without salience). -/
structure GeneralPolyhedralFan (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The set of pointed cones belonging to the fan. -/
  cones : Set (PointedCone ℝ E)
  /-- A polyhedral fan contains only finitely many cones. -/
  finite_cones : cones.Finite
  /-- Every cone in the fan is finitely generated over `ℝ≥0`. -/
  isFG : ∀ ⦃σ⦄, σ ∈ cones → σ.FG
  /-- The fan is closed under passing to faces. -/
  mem_of_isFaceOf : ∀ ⦃σ τ⦄, σ ∈ cones → τ.IsFaceOf σ → τ ∈ cones
  /-- The intersection of any two cones in the fan is a face of the left cone. -/
  inf_isFaceOf_left : ∀ ⦃σ τ⦄, σ ∈ cones → τ ∈ cones → (σ ⊓ τ).IsFaceOf σ

/-- View a salient `PolyhedralFan E` as a `GeneralPolyhedralFan E` by forgetting salience. -/
def PolyhedralFan.toGeneralPolyhedralFan {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : PolyhedralFan E) : GeneralPolyhedralFan E where
  cones := Δ.cones
  finite_cones := Δ.finite_cones
  isFG := Δ.isFG
  mem_of_isFaceOf := Δ.mem_of_isFaceOf
  inf_isFaceOf_left := Δ.inf_isFaceOf_left

/-- Forgetting salience preserves the underlying set of cones. -/
@[simp]
theorem PolyhedralFan.toGeneralPolyhedralFan_cones {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : PolyhedralFan E) : Δ.toGeneralPolyhedralFan.cones = Δ.cones := by rfl

namespace GeneralPolyhedralFan

section ModuleBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (Δ : GeneralPolyhedralFan E) {σ τ : PointedCone ℝ E}

/-- Two general polyhedral fans are equal if and only if they have the same set of cones. -/
@[ext]
theorem ext {Δ₁ Δ₂ : GeneralPolyhedralFan E} (h : Δ₁.cones = Δ₂.cones) : Δ₁ = Δ₂ := by
  cases Δ₁; cases Δ₂; cases h; rfl

/-- The intersection of any two cones of `Δ` is a face of the right cone. -/
theorem inf_isFaceOf_right {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) :
    (σ ⊓ τ).IsFaceOf τ := inf_comm σ τ ▸ Δ.inf_isFaceOf_left hτ hσ

/-- The intersection of two cones of `Δ` belongs to `Δ`. -/
theorem inf_mem {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) :
    σ ⊓ τ ∈ Δ.cones := Δ.mem_of_isFaceOf hσ (Δ.inf_isFaceOf_left hσ hτ)

/-- The cones of a general polyhedral fan form a meet-semilattice under intersection. -/
@[instance_reducible]
def instSemilatticeInfCones : SemilatticeInf Δ.cones :=
  Subtype.semilatticeInf fun _ _ ↦ Δ.inf_mem

attribute [instance] instSemilatticeInfCones

/-- Coercing the meet of two fan cones yields their intersection as pointed cones. -/
@[simp, norm_cast]
theorem coe_inf (σ τ : Δ.cones) : ((σ ⊓ τ : Δ.cones) : PointedCone ℝ E) = σ.1 ⊓ τ.1 := by rfl

/-- The subtype of cones of a general polyhedral fan is finite. -/
instance instFiniteCones : Finite Δ.cones := Δ.finite_cones.to_subtype

/-- The cones of `Δ` packaged as a `Finset`. -/
noncomputable def conesFinset (Δ : GeneralPolyhedralFan E) : Finset (PointedCone ℝ E) :=
  Δ.finite_cones.toFinset

@[simp, grind =]
theorem mem_conesFinset {Δ : GeneralPolyhedralFan E} {σ : PointedCone ℝ E} :
    σ ∈ Δ.conesFinset ↔ σ ∈ Δ.cones := Δ.finite_cones.mem_toFinset

@[simp, norm_cast]
theorem coe_conesFinset (Δ : GeneralPolyhedralFan E) :
    (Δ.conesFinset : Set (PointedCone ℝ E)) = Δ.cones := Δ.finite_cones.coe_toFinset

/-- Inclusion between cones of `Δ` implies the face relation. -/
theorem isFaceOf_of_le {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones)
    (h : τ ≤ σ) : τ.IsFaceOf σ := inf_eq_left.mpr h ▸ Δ.inf_isFaceOf_right hτ hσ

/-- All cones in a general polyhedral fan share the same lineality submodule. -/
theorem lineal_eq_of_mem {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) :
    σ.lineal = τ.lineal :=
  ((Δ.inf_isFaceOf_left hσ hτ).lineal_congr).symm.trans ((Δ.inf_isFaceOf_right hσ hτ).lineal_congr)

/-- The **lineality space** of `Δ`: the common lineality submodule `σ.lineal` of its cones. -/
noncomputable def lineality (Δ : GeneralPolyhedralFan E) : Submodule ℝ E :=
  ⨆ σ ∈ Δ.cones, σ.lineal

theorem lineality_def (Δ : GeneralPolyhedralFan E) : Δ.lineality = ⨆ σ ∈ Δ.cones, σ.lineal := by
  rfl

/-- For every cone `σ ∈ Δ.cones`, `Δ.lineality` equals `σ.lineal`. -/
theorem lineality_eq_lineal {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) :
    Δ.lineality = σ.lineal :=
  le_antisymm (iSup₂_le fun _ hτ ↦ (Δ.lineal_eq_of_mem hτ hσ).le) (le_iSup₂_of_le σ hσ le_rfl)

/-- The lineality submodule of `Δ` viewed as a pointed cone in `E`. -/
noncomputable def linealityCone (Δ : GeneralPolyhedralFan E) : PointedCone ℝ E :=
  PointedCone.ofSubmodule Δ.lineality

theorem linealityCone_def (Δ : GeneralPolyhedralFan E) :
    Δ.linealityCone = PointedCone.ofSubmodule Δ.lineality := by rfl

@[simp, grind =]
theorem mem_linealityCone_iff {Δ : GeneralPolyhedralFan E} {x : E} :
    x ∈ Δ.linealityCone ↔ x ∈ Δ.lineality := by rfl

/-- In any nonempty general polyhedral fan, `Δ.linealityCone` belongs to `Δ.cones`. -/
theorem linealityCone_mem_cones {Δ : GeneralPolyhedralFan E} (hne : Δ.cones.Nonempty) :
    Δ.linealityCone ∈ Δ.cones := by
  obtain ⟨σ, hσ⟩ := hne
  rw [linealityCone, Δ.lineality_eq_lineal hσ]
  exact Δ.mem_of_isFaceOf hσ (PointedCone.IsFaceOf.lineal σ)

/-- `Δ.linealityCone` is contained in every cone of `Δ`. -/
theorem linealityCone_le {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) :
    Δ.linealityCone ≤ σ := by
  rw [linealityCone, Δ.lineality_eq_lineal hσ]; exact PointedCone.lineal_le σ

/-- Every cone of `Δ` is translation-invariant along `Δ.lineality`. -/
theorem mem_cone_add_iff {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) {v : E}
    (hv : v ∈ Δ.lineality) (x : E) : x + v ∈ σ ↔ x ∈ σ :=
  PointedCone.add_mem_iff_of_mem_lineal (Δ.lineality_eq_lineal hσ ▸ hv) x

/-- Any submodule contained in a cone of `Δ` lies in `Δ.lineality`, so every cone of `Δ` is
translation-invariant along it. -/
theorem mem_cone_add_iff_of_ofSubmodule_le {Δ : GeneralPolyhedralFan E} {L : Submodule ℝ E}
    {σ₀ : PointedCone ℝ E} (hσ₀ : σ₀ ∈ Δ.cones) (hL : PointedCone.ofSubmodule L ≤ σ₀)
    (hσ : σ ∈ Δ.cones) {v : E} (hv : v ∈ L) (x : E) : x + v ∈ σ ↔ x ∈ σ :=
  Δ.mem_cone_add_iff hσ (Δ.lineality_eq_lineal hσ₀ ▸
    (PointedCone.gc_ofSubmodule_lineal (R := ℝ) (E := E) L σ₀).mp hL hv) x

/-- The **support** `|Δ|` of a general polyhedral fan is the union of its cones. -/
def support : Set E := ⋃ σ ∈ Δ.cones, (σ : Set E)

theorem support_def : Δ.support = ⋃ σ ∈ Δ.cones, (σ : Set E) := by rfl

@[simp, grind =]
theorem mem_support {x : E} : x ∈ Δ.support ↔ ∃ σ ∈ Δ.cones, x ∈ σ := by simp [support]

/-- Every cone of `Δ` is contained in `Δ.support`. -/
theorem subset_support {Δ : GeneralPolyhedralFan E} (hσ : σ ∈ Δ.cones) :
    (σ : Set E) ⊆ Δ.support := fun _ hx ↦ Δ.mem_support.mpr ⟨σ, hσ, hx⟩

/-- A general polyhedral fan is **complete** if its support is `Set.univ`. -/
def IsComplete : Prop := Δ.support = Set.univ

theorem isComplete_def : Δ.IsComplete = (Δ.support = Set.univ) := by rfl

@[grind =]
theorem isComplete_iff : Δ.IsComplete ↔ ∀ x : E, ∃ σ ∈ Δ.cones, x ∈ σ := by
  simp [IsComplete, Set.eq_univ_iff_forall]

/-- Every complete general polyhedral fan has at least one cone. -/
theorem IsComplete.cones_nonempty {Δ : GeneralPolyhedralFan E} (h : Δ.IsComplete) :
    Δ.cones.Nonempty :=
  let ⟨σ, hσ, _⟩ := Δ.isComplete_iff.mp h 0; ⟨σ, hσ⟩

/-- `Δ₁` **refines** `Δ₂` if they have equal support and every cone of `Δ₁` lies in one of `Δ₂`. -/
def Refines (Δ₁ Δ₂ : GeneralPolyhedralFan E) : Prop :=
  Δ₁.support = Δ₂.support ∧ ∀ ⦃σ⦄, σ ∈ Δ₁.cones → ∃ τ ∈ Δ₂.cones, σ ≤ τ

theorem refines_def (Δ₁ Δ₂ : GeneralPolyhedralFan E) :
    Δ₁.Refines Δ₂ = (Δ₁.support = Δ₂.support ∧ ∀ ⦃σ⦄, σ ∈ Δ₁.cones → ∃ τ ∈ Δ₂.cones, σ ≤ τ) := by
  rfl

/-- `Δ₂` is a **coarsening** of `Δ₁` if `Δ₁` refines `Δ₂`. -/
def IsCoarseningOf (Δ₂ Δ₁ : GeneralPolyhedralFan E) : Prop := Δ₁.Refines Δ₂

theorem isCoarseningOf_def (Δ₂ Δ₁ : GeneralPolyhedralFan E) :
    Δ₂.IsCoarseningOf Δ₁ = Δ₁.Refines Δ₂ := by rfl

@[simp, grind =]
theorem isCoarseningOf_iff {Δ₂ Δ₁ : GeneralPolyhedralFan E} :
    Δ₂.IsCoarseningOf Δ₁ ↔ Δ₁.Refines Δ₂ := by rfl

/-- Refinement of general polyhedral fans is reflexive. -/
@[refl]
theorem Refines.refl (Δ : GeneralPolyhedralFan E) : Δ.Refines Δ :=
  ⟨rfl, fun σ hσ ↦ ⟨σ, hσ, le_rfl⟩⟩

/-- Refinement of general polyhedral fans is transitive. -/
theorem Refines.trans {Δ₁ Δ₂ Δ₃ : GeneralPolyhedralFan E} (h₁₂ : Δ₁.Refines Δ₂)
    (h₂₃ : Δ₂.Refines Δ₃) : Δ₁.Refines Δ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun _ hσ ↦
    let ⟨_, hτ, hστ⟩ := h₁₂.2 hσ; let ⟨ω, hω, hτω⟩ := h₂₃.2 hτ; ⟨ω, hω, hστ.trans hτω⟩⟩

end ModuleBasic

section MapEquiv

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Transport a general polyhedral fan along a linear equivalence `e : E ≃ₗ[ℝ] F`. -/
def mapEquiv (Δ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) : GeneralPolyhedralFan F where
  cones := PointedCone.map (e : E →ₗ[ℝ] F) '' Δ.cones
  finite_cones := Δ.finite_cones.image _
  isFG := by
    rintro _ ⟨σ, hσ, rfl⟩; exact (Δ.isFG hσ).map ((e : E →ₗ[ℝ] F).restrictScalars (Nonneg ℝ))
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    refine ⟨τ.map (e.symm : F →ₗ[ℝ] E), Δ.mem_of_isFaceOf hσ ?_, ?_⟩
    · have hmap := hτ.map (e.symm : F →ₗ[ℝ] E) e.symm.injective
      rwa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] at hmap
    · rw [PointedCone.map_map, e.comp_symm, PointedCone.map_id]
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have hinf : PointedCone.map (e : E →ₗ[ℝ] F) (σ ⊓ τ) =
        PointedCone.map (e : E →ₗ[ℝ] F) σ ⊓ PointedCone.map (e : E →ₗ[ℝ] F) τ := by
      ext y; simp only [Submodule.mem_inf, PointedCone.mem_map]
      refine ⟨fun ⟨x, ⟨hxσ, hxτ⟩, hy⟩ ↦ ⟨⟨x, hxσ, hy⟩, ⟨x, hxτ, hy⟩⟩, ?_⟩
      rintro ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
      obtain rfl := e.injective (hy₁.trans hy₂.symm); exact ⟨x₁, ⟨hx₁, hx₂⟩, hy₁⟩
    rw [← hinf]; exact (Δ.inf_isFaceOf_left hσ hτ).map_equiv e

@[simp, grind =]
theorem mem_mapEquiv_cones (Δ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) {τ : PointedCone ℝ F} :
    τ ∈ (Δ.mapEquiv e).cones ↔ ∃ σ ∈ Δ.cones, PointedCone.map (e : E →ₗ[ℝ] F) σ = τ := by rfl

/-- The support of `Δ.mapEquiv e` is `e '' Δ.support`. -/
@[simp, grind =]
theorem support_mapEquiv (Δ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).support = e '' Δ.support := by
  ext y; simp only [mem_support, mem_mapEquiv_cones, mem_image]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, x, hx, hy⟩ ↦ ⟨x, ⟨σ, hσ, hx⟩, hy⟩,
    fun ⟨x, ⟨σ, hσ, hx⟩, hy⟩ ↦ ⟨PointedCone.map (e : E →ₗ[ℝ] F) σ, ⟨σ, hσ, rfl⟩, x, hx, hy⟩⟩

/-- `Δ.mapEquiv e` is complete if and only if `Δ` is complete. -/
@[simp]
theorem isComplete_mapEquiv_iff (Δ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).IsComplete ↔ Δ.IsComplete := by
  rw [IsComplete, IsComplete, support_mapEquiv]
  refine ⟨fun h ↦ eq_univ_of_forall fun x ↦ ?_,
    fun h ↦ by rw [h, image_univ]; exact e.surjective.range_eq⟩
  obtain ⟨x', hx', hex⟩ := h.ge (mem_univ (e x)); exact e.injective hex ▸ hx'

/-- Transporting along a linear equivalence preserves refinement. -/
theorem Refines.mapEquiv {Δ₁ Δ₂ : GeneralPolyhedralFan E} (h : Δ₁.Refines Δ₂) (e : E ≃ₗ[ℝ] F) :
    (Δ₁.mapEquiv e).Refines (Δ₂.mapEquiv e) := by
  refine ⟨by rw [support_mapEquiv, support_mapEquiv, h.1], ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨τ, hτ, hστ⟩ := h.2 hσ
  exact ⟨_, ⟨τ, hτ, rfl⟩, fun _ ⟨x, hx, hy⟩ ↦ ⟨x, hστ hx, hy⟩⟩

/-- `Δ₁.mapEquiv e` refines `Δ₂.mapEquiv e` if and only if `Δ₁` refines `Δ₂`. -/
@[simp]
theorem refines_mapEquiv_iff (Δ₁ Δ₂ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ₁.mapEquiv e).Refines (Δ₂.mapEquiv e) ↔ Δ₁.Refines Δ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have hback := h.mapEquiv e.symm
  have hid (Δ : GeneralPolyhedralFan E) : (Δ.mapEquiv e).mapEquiv e.symm = Δ := by
    ext σ; simp only [mem_mapEquiv_cones]
    refine ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, hEq⟩ ↦ ?_,
      fun hσ ↦ ⟨_, ⟨σ, hσ, rfl⟩, by rw [PointedCone.map_map, e.symm_comp, PointedCone.map_id]⟩⟩
    rw [PointedCone.map_map, e.symm_comp, PointedCone.map_id] at hEq; exact hEq ▸ hτ
  rwa [hid Δ₁, hid Δ₂] at hback

end MapEquiv

section CoarsestCommonRefinement

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

/-- The **coarsest common refinement** of two general polyhedral fans in a finite-dimensional real
vector space, consisting of all pairwise intersections `σ₁ ⊓ σ₂`. -/
def coarsestCommonRefinement (Δ₁ Δ₂ : GeneralPolyhedralFan E) : GeneralPolyhedralFan E where
  cones := {τ | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂}
  finite_cones := by
    rw [show {τ : PointedCone ℝ E | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂} =
      (fun p : PointedCone ℝ E × PointedCone ℝ E ↦ p.1 ⊓ p.2) '' (Δ₁.cones ×ˢ Δ₂.cones) by
      ext τ; simp only [mem_ofPred_eq, mem_image, Prod.exists, mem_prod]
      exact ⟨fun ⟨σ₁, hσ₁, σ₂, hσ₂, hEq⟩ ↦ ⟨σ₁, σ₂, ⟨hσ₁, hσ₂⟩, hEq.symm⟩,
        fun ⟨σ₁, σ₂, ⟨hσ₁, hσ₂⟩, hEq⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, hEq.symm⟩⟩]
    exact (Δ₁.finite_cones.prod Δ₂.finite_cones).image _
  isFG := by
    rintro _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    exact PointedCone.fg_iff_dualFG.mpr ((PointedCone.fg_iff_dualFG.mp (Δ₁.isFG hσ₁)).inf
      (PointedCone.fg_iff_dualFG.mp (Δ₂.isFG hσ₂)))
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ hτ
    let p : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E := LinearMap.id
    have hfg : (σ₁ ⊓ σ₂).FG := PointedCone.fg_iff_dualFG.mpr
      ((PointedCone.fg_iff_dualFG.mp (Δ₁.isFG hσ₁)).inf
        (PointedCone.fg_iff_dualFG.mp (Δ₂.isFG hσ₂)))
    obtain ⟨f, hf, rfl⟩ := hτ.exists_nonneg_linear_inf_ker hfg
    have hdual_eq : PointedCone.dual p.flip ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) =
        PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂ := by
      have hsup_fg : (PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂).FG :=
        ((PointedCone.DualFG.dual_of_fg p.flip (Δ₁.isFG hσ₁)).fg).sup
          ((PointedCone.DualFG.dual_of_fg p.flip (Δ₂.isFG hσ₂)).fg)
      have hbipolar : PointedCone.dual p
          (PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂ : PointedCone ℝ _) =
          σ₁ ⊓ σ₂ := by
        rw [PointedCone.dual_sup, PointedCone.dual_union,
          (Δ₁.isFG hσ₁).cone_dual_dual_flip_id, (Δ₂.isFG hσ₂).cone_dual_dual_flip_id]
      refine le_antisymm (fun g hg ↦ ?_)
        (sup_le (PointedCone.dual_anti fun _ hx ↦ hx.1) (PointedCone.dual_anti fun _ hx ↦ hx.2))
      by_contra hg_not
      obtain ⟨Ψ, hΨ, hΨg⟩ := hsup_fg.exists_cone_dual_nonneg_and_lt_zero hg_not
      let x : E := (Module.evalEquiv ℝ E).symm Ψ
      have hx_mem : x ∈ σ₁ ⊓ σ₂ := by rw [← hbipolar]; intro h hh; simpa [x, p] using hΨ h hh
      have hgx : 0 ≤ g x := by simpa [p] using hg hx_mem
      have hΨg_eq : Ψ g = g x := by simp [x]
      linarith
    have hf_mem : f ∈ PointedCone.dual p.flip ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) :=
      fun _ hx ↦ hf _ hx
    rw [hdual_eq] at hf_mem; obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf_mem
    have hf₁' : ∀ x ∈ σ₁, 0 ≤ f₁ x := fun _ hx ↦ hf₁ hx
    have hf₂' : ∀ x ∈ σ₂, 0 ≤ f₂ x := fun _ hx ↦ hf₂ hx
    refine ⟨_, Δ₁.mem_of_isFaceOf hσ₁ (PointedCone.isFaceOf_inf_ker hf₁'),
      _, Δ₂.mem_of_isFaceOf hσ₂ (PointedCone.isFaceOf_inf_ker hf₂'), ?_⟩
    ext x
    simp only [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker,
      LinearMap.add_apply]
    exact ⟨fun ⟨⟨hx₁, hx₂⟩, hsum⟩ ↦
      let ⟨h0₁, h0₂⟩ := (add_eq_zero_iff_of_nonneg (hf₁' x hx₁) (hf₂' x hx₂)).mp hsum
      ⟨⟨hx₁, h0₁⟩, ⟨hx₂, h0₂⟩⟩,
      fun ⟨⟨hx₁, h0₁⟩, ⟨hx₂, h0₂⟩⟩ ↦ ⟨⟨hx₁, hx₂⟩, by rw [h0₁, h0₂, add_zero]⟩⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
    rw [show (σ₁ ⊓ σ₂) ⊓ (τ₁ ⊓ τ₂) = (σ₁ ⊓ τ₁) ⊓ (σ₂ ⊓ τ₂) by ac_rfl]
    exact (Δ₁.inf_isFaceOf_left hσ₁ hτ₁).inf (Δ₂.inf_isFaceOf_left hσ₂ hτ₂)

theorem coarsestCommonRefinement_cones_def (Δ₁ Δ₂ : GeneralPolyhedralFan E) :
    (Δ₁.coarsestCommonRefinement Δ₂).cones =
      {τ | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂} := by rfl

@[simp, grind =]
theorem mem_coarsestCommonRefinement_cones {Δ₁ Δ₂ : GeneralPolyhedralFan E}
    {τ : PointedCone ℝ E} :
    τ ∈ (Δ₁.coarsestCommonRefinement Δ₂).cones ↔
      ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂ := by rfl

/-- Coarsest common refinement is commutative. -/
theorem coarsestCommonRefinement_comm (Δ₁ Δ₂ : GeneralPolyhedralFan E) :
    Δ₁.coarsestCommonRefinement Δ₂ = Δ₂.coarsestCommonRefinement Δ₁ := by
  ext τ; simp only [mem_coarsestCommonRefinement_cones]
  exact ⟨fun ⟨σ₁, hσ₁, σ₂, hσ₂, h⟩ ↦ ⟨σ₂, hσ₂, σ₁, hσ₁, h.trans (inf_comm _ _)⟩,
    fun ⟨σ₂, hσ₂, σ₁, hσ₁, h⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, h.trans (inf_comm _ _)⟩⟩

/-- The support of `Δ₁.coarsestCommonRefinement Δ₂` is `Δ₁.support ∩ Δ₂.support`. -/
@[simp, grind =]
theorem support_coarsestCommonRefinement (Δ₁ Δ₂ : GeneralPolyhedralFan E) :
    (Δ₁.coarsestCommonRefinement Δ₂).support = Δ₁.support ∩ Δ₂.support := by
  ext x; simp only [mem_support, mem_coarsestCommonRefinement_cones, mem_inter_iff]
  exact ⟨fun ⟨_, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩ ↦ ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩,
    fun ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩ ↦ ⟨σ₁ ⊓ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩⟩

/-- When `Δ₁.support ⊆ Δ₂.support`, `Δ₁.coarsestCommonRefinement Δ₂` refines `Δ₁`. -/
theorem coarsestCommonRefinement_refines_left {Δ₁ Δ₂ : GeneralPolyhedralFan E}
    (hsupp : Δ₁.support ⊆ Δ₂.support) : (Δ₁.coarsestCommonRefinement Δ₂).Refines Δ₁ :=
  ⟨by rw [support_coarsestCommonRefinement, inter_eq_left.mpr hsupp],
    fun _ ⟨σ₁, hσ₁, _, _, hEq⟩ ↦ ⟨σ₁, hσ₁, hEq ▸ inf_le_left⟩⟩

/-- When `Δ₂.support ⊆ Δ₁.support`, `Δ₁.coarsestCommonRefinement Δ₂` refines `Δ₂`. -/
theorem coarsestCommonRefinement_refines_right {Δ₁ Δ₂ : GeneralPolyhedralFan E}
    (hsupp : Δ₂.support ⊆ Δ₁.support) : (Δ₁.coarsestCommonRefinement Δ₂).Refines Δ₂ :=
  coarsestCommonRefinement_comm Δ₁ Δ₂ ▸ coarsestCommonRefinement_refines_left hsupp

/-- The coarsest common refinement of two complete general polyhedral fans is complete. -/
theorem isComplete_coarsestCommonRefinement {Δ₁ Δ₂ : GeneralPolyhedralFan E}
    (h₁ : Δ₁.IsComplete) (h₂ : Δ₂.IsComplete) :
    (Δ₁.coarsestCommonRefinement Δ₂).IsComplete := by
  rw [IsComplete, support_coarsestCommonRefinement, h₁, h₂, univ_inter]

end CoarsestCommonRefinement

/-! ### 3. Relative-interior partition, carrier cones, and codimension-`k` skeletons -/

section CarrierAndSkeleton

section CodimSkeletonModule

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- The **codimension-`k` skeleton** of `Δ`: all cones `σ ∈ Δ.cones` with
`Convex.affineDim (σ : Set E) + k ≤ Module.finrank ℝ E`. -/
def codimSkeleton (Δ : GeneralPolyhedralFan E) (k : ℕ) : GeneralPolyhedralFan E where
  cones := {σ ∈ Δ.cones | Convex.affineDim (σ : Set E) + k ≤ Module.finrank ℝ E}
  finite_cones := Δ.finite_cones.subset fun _ h ↦ h.1
  isFG := fun _ h ↦ Δ.isFG h.1
  mem_of_isFaceOf := fun _ _ ⟨hσ, hdim⟩ hτ ↦
    ⟨Δ.mem_of_isFaceOf hσ hτ, (Nat.add_le_add_right (by
      rw [PointedCone.affineDim_coe_eq_finrank_span, PointedCone.affineDim_coe_eq_finrank_span]
      exact Submodule.finrank_mono (Submodule.span_mono hτ.le)) k).trans hdim⟩
  inf_isFaceOf_left := fun _ _ hσ hτ ↦ Δ.inf_isFaceOf_left hσ.1 hτ.1

@[simp, grind =]
theorem mem_codimSkeleton_cones {Δ : GeneralPolyhedralFan E} {k : ℕ} {σ : PointedCone ℝ E} :
    σ ∈ (Δ.codimSkeleton k).cones ↔
      σ ∈ Δ.cones ∧ Convex.affineDim (σ : Set E) + k ≤ Module.finrank ℝ E := by rfl

/-- The codimension-`0` skeleton of `Δ` is `Δ` itself. -/
@[simp]
theorem codimSkeleton_zero (Δ : GeneralPolyhedralFan E) : Δ.codimSkeleton 0 = Δ := by
  ext σ; simp only [mem_codimSkeleton_cones, add_zero, and_iff_left_iff_imp]
  intro _; rw [Convex.affineDim_def]; exact Submodule.finrank_le _

/-- Linear equivalences commute with `codimSkeleton`. -/
theorem mapEquiv_codimSkeleton (Δ : GeneralPolyhedralFan E) (e : E ≃ₗ[ℝ] F) (k : ℕ) :
    (Δ.codimSkeleton k).mapEquiv e = (Δ.mapEquiv e).codimSkeleton k := by
  ext τ; simp only [mem_mapEquiv_cones, mem_codimSkeleton_cones, e.finrank_eq]
  refine ⟨fun ⟨σ, ⟨hσ, hdim⟩, hEq⟩ ↦ ⟨⟨σ, hσ, hEq⟩, ?_⟩,
    fun ⟨⟨σ, hσ, hEq⟩, hdim⟩ ↦ ⟨σ, ⟨hσ, ?_⟩, hEq⟩⟩
  · subst hEq; rwa [PointedCone.affineDim_map_linearEquiv]
  · subst hEq; rwa [PointedCone.affineDim_map_linearEquiv] at hdim

end CodimSkeletonModule

section NormedCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cones of `Δ` sharing a point in both relative interiors are equal. -/
theorem eq_of_mem_intrinsicInterior {Δ : GeneralPolyhedralFan E} {σ τ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) {x : E}
    (hxσ : x ∈ intrinsicInterior ℝ (σ : Set E)) (hxτ : x ∈ intrinsicInterior ℝ (τ : Set E)) :
    σ = τ := by
  have hx_inf : x ∈ σ ⊓ τ := ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxτ⟩
  exact ((Δ.inf_isFaceOf_left hσ hτ).eq_of_mem_intrinsicInterior hxσ hx_inf).symm.trans
    ((Δ.inf_isFaceOf_right hσ hτ).eq_of_mem_intrinsicInterior hxτ hx_inf)

/-- Distinct cones of a general polyhedral fan have disjoint relative interiors. -/
theorem disjoint_intrinsicInterior {Δ : GeneralPolyhedralFan E} {σ τ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) (hne : σ ≠ τ) :
    Disjoint (intrinsicInterior ℝ (σ : Set E)) (intrinsicInterior ℝ (τ : Set E)) :=
  Set.disjoint_left.mpr fun _ hxσ hxτ ↦ hne (Δ.eq_of_mem_intrinsicInterior hσ hτ hxσ hxτ)

variable [FiniteDimensional ℝ E]

/-- The support of any general polyhedral fan in a finite-dimensional real normed space is closed.
-/
theorem isClosed_support (Δ : GeneralPolyhedralFan E) : IsClosed Δ.support :=
  Δ.finite_cones.isClosed_biUnion fun _ hσ ↦ PointedCone.FG.isClosed (Δ.isFG hσ)

/-- Every point `x ∈ Δ.support` belongs to the relative interior of a unique cone of `Δ`. -/
theorem existsUnique_mem_intrinsicInterior (Δ : GeneralPolyhedralFan E) {x : E}
    (hx : x ∈ Δ.support) :
    ∃! σ : PointedCone ℝ E, σ ∈ Δ.cones ∧ x ∈ intrinsicInterior ℝ (σ : Set E) := by
  obtain ⟨ω, hω, hxω⟩ := Δ.mem_support.mp hx
  obtain ⟨σ, ⟨hσω, hxσ⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (Δ.isFG hω) hxω
  exact ⟨σ, ⟨Δ.mem_of_isFaceOf hω hσω, hxσ⟩,
    fun τ ⟨hτ, hxτ⟩ ↦ Δ.eq_of_mem_intrinsicInterior hτ (Δ.mem_of_isFaceOf hω hσω) hxτ hxσ⟩

/-- The **carrier cone** `Δ.carrier x`: the unique cone `σ ∈ Δ.cones` with
`x ∈ intrinsicInterior ℝ (σ : Set E)` when `x ∈ Δ.support`, and `Δ.linealityCone` otherwise. -/
noncomputable def carrier (Δ : GeneralPolyhedralFan E) (x : E) : PointedCone ℝ E := by
  classical
  exact if hx : x ∈ Δ.support then (Δ.existsUnique_mem_intrinsicInterior hx).choose
    else Δ.linealityCone

/-- Outside `Δ.support`, `Δ.carrier x` defaults to `Δ.linealityCone`. -/
theorem carrier_of_notMem_support (Δ : GeneralPolyhedralFan E) {x : E} (hx : x ∉ Δ.support) :
    Δ.carrier x = Δ.linealityCone := by
  classical simp [carrier, hx]

/-- When `x ∈ Δ.support`, `Δ.carrier x` belongs to `Δ.cones`. -/
theorem carrier_mem_cones_of_mem_support {Δ : GeneralPolyhedralFan E} {x : E}
    (hx : x ∈ Δ.support) : Δ.carrier x ∈ Δ.cones := by
  classical simpa [carrier, hx] using (Δ.existsUnique_mem_intrinsicInterior hx).choose_spec.1.1

/-- Whenever `Δ.cones` is nonempty, `Δ.carrier x ∈ Δ.cones` for every `x : E`. -/
theorem carrier_mem_cones {Δ : GeneralPolyhedralFan E} (hne : Δ.cones.Nonempty) (x : E) :
    Δ.carrier x ∈ Δ.cones := by
  by_cases hx : x ∈ Δ.support
  · exact Δ.carrier_mem_cones_of_mem_support hx
  · rw [Δ.carrier_of_notMem_support hx]; exact Δ.linealityCone_mem_cones hne

/-- When `x ∈ Δ.support`, `x` lies in the relative interior of `Δ.carrier x`. -/
theorem mem_intrinsicInterior_carrier {Δ : GeneralPolyhedralFan E} {x : E} (hx : x ∈ Δ.support) :
    x ∈ intrinsicInterior ℝ (Δ.carrier x : Set E) := by
  classical simpa [carrier, hx] using (Δ.existsUnique_mem_intrinsicInterior hx).choose_spec.1.2

/-- When `x ∈ Δ.support`, `x ∈ Δ.carrier x`. -/
theorem mem_carrier {Δ : GeneralPolyhedralFan E} {x : E} (hx : x ∈ Δ.support) : x ∈ Δ.carrier x :=
  intrinsicInterior_subset (Δ.mem_intrinsicInterior_carrier hx)

/-- Uniqueness of the carrier cone: if `σ ∈ Δ.cones` and `x ∈ intrinsicInterior ℝ (σ : Set E)`,
then `σ = Δ.carrier x`. -/
theorem eq_carrier_of_mem_intrinsicInterior {Δ : GeneralPolyhedralFan E} {σ : PointedCone ℝ E}
    {x : E} (hσ : σ ∈ Δ.cones) (hx : x ∈ intrinsicInterior ℝ (σ : Set E)) : σ = Δ.carrier x :=
  have hx_supp : x ∈ Δ.support := Δ.subset_support hσ (intrinsicInterior_subset hx)
  Δ.eq_of_mem_intrinsicInterior hσ (Δ.carrier_mem_cones_of_mem_support hx_supp)
    hx (Δ.mem_intrinsicInterior_carrier hx_supp)

/-- Minimality of the carrier cone: for `x ∈ Δ.support` and `σ ∈ Δ.cones`,
`Δ.carrier x ≤ σ ↔ x ∈ σ`. -/
theorem carrier_le_iff {Δ : GeneralPolyhedralFan E} {x : E} (hx : x ∈ Δ.support)
    {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) : Δ.carrier x ≤ σ ↔ x ∈ σ := by
  refine ⟨fun hle ↦ hle (Δ.mem_carrier hx), fun hxσ ↦ ?_⟩
  exact inf_eq_left.mp ((Δ.inf_isFaceOf_left (Δ.carrier_mem_cones_of_mem_support hx) hσ)
    |>.eq_of_mem_intrinsicInterior (Δ.mem_intrinsicInterior_carrier hx) ⟨Δ.mem_carrier hx, hxσ⟩)

/-- Two general polyhedral fans with the same support and identical carrier cones on their support
are equal. -/
theorem ext_of_carrier {Δ₁ Δ₂ : GeneralPolyhedralFan E} (hsupp : Δ₁.support = Δ₂.support)
    (hcarr : ∀ x ∈ Δ₁.support, Δ₁.carrier x = Δ₂.carrier x) : Δ₁ = Δ₂ := by
  have hsub {A B : GeneralPolyhedralFan E} (hs : A.support ⊆ B.support)
      (hc : ∀ x ∈ A.support, A.carrier x = B.carrier x) : A.cones ⊆ B.cones := fun σ hσ ↦ by
    obtain ⟨x, hx⟩ := (Set.nonempty_of_mem σ.zero_mem).intrinsicInterior σ.convex
    have hxA : x ∈ A.support := A.subset_support hσ (intrinsicInterior_subset hx)
    rw [A.eq_carrier_of_mem_intrinsicInterior hσ hx, hc x hxA]
    exact B.carrier_mem_cones_of_mem_support (hs hxA)
  exact ext (Subset.antisymm (hsub hsupp.le hcarr)
    (hsub hsupp.ge fun x hx ↦ (hcarr x (hsupp.symm ▸ hx)).symm))

/-- On `Δ₁.support ∩ Δ₂.support`, the carrier cone in `Δ₁.coarsestCommonRefinement Δ₂` is the
intersection of the two carrier cones. -/
theorem carrier_coarsestCommonRefinement {Δ₁ Δ₂ : GeneralPolyhedralFan E} {x : E}
    (hx₁ : x ∈ Δ₁.support) (hx₂ : x ∈ Δ₂.support) :
    (Δ₁.coarsestCommonRefinement Δ₂).carrier x = Δ₁.carrier x ⊓ Δ₂.carrier x := by
  have hmem : Δ₁.carrier x ⊓ Δ₂.carrier x ∈ (Δ₁.coarsestCommonRefinement Δ₂).cones :=
    ⟨_, Δ₁.carrier_mem_cones_of_mem_support hx₁, _, Δ₂.carrier_mem_cones_of_mem_support hx₂, rfl⟩
  have hint : x ∈ intrinsicInterior ℝ ((Δ₁.carrier x ⊓ Δ₂.carrier x : PointedCone ℝ E) : Set E) :=
    TauCeti.intrinsicInterior_inter_intrinsicInterior_subset
      ⟨Δ₁.mem_intrinsicInterior_carrier hx₁, Δ₂.mem_intrinsicInterior_carrier hx₂⟩
  exact ((Δ₁.coarsestCommonRefinement Δ₂).eq_carrier_of_mem_intrinsicInterior hmem hint).symm

/-- Union-of-subcones characterization of `Refines` in finite dimensions. -/
theorem refines_iff_forall_eq_biUnion {Δ₁ Δ₂ : GeneralPolyhedralFan E} :
    Δ₁.Refines Δ₂ ↔ Δ₁.support = Δ₂.support ∧
      ∀ τ ∈ Δ₂.cones, (τ : Set E) = ⋃ σ ∈ {σ ∈ Δ₁.cones | σ ≤ τ}, (σ : Set E) := by
  refine ⟨fun ⟨hsupp, hle⟩ ↦ ⟨hsupp, fun τ hτ ↦ Subset.antisymm (fun x hxτ ↦ ?_)
    (iUnion₂_subset fun _ hσ ↦ hσ.2)⟩, fun ⟨hsupp, hU⟩ ↦ ⟨hsupp, fun σ hσ ↦ ?_⟩⟩
  · obtain ⟨υ, ⟨hυτ, hxυ⟩, -⟩ :=
      PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (Δ₂.isFG hτ) hxτ
    have hυ : υ ∈ Δ₂.cones := Δ₂.mem_of_isFaceOf hτ hυτ
    have hx₁ : x ∈ Δ₁.support := hsupp.symm ▸ Δ₂.subset_support hτ hxτ
    let σ := Δ₁.carrier x
    obtain ⟨τ', hτ', hστ'⟩ := hle (Δ₁.carrier_mem_cones_of_mem_support hx₁)
    have hυ_eq : υ ⊓ τ' = υ := (Δ₂.inf_isFaceOf_left hυ hτ').eq_of_mem_intrinsicInterior hxυ
      ⟨intrinsicInterior_subset hxυ, hστ' (Δ₁.mem_carrier hx₁)⟩
    have hυ_face : υ.IsFaceOf τ' := Δ₂.isFaceOf_of_le hτ' hυ (inf_eq_left.mp hυ_eq)
    have hσ_le_υ : σ ≤ υ := inf_eq_left.mp ((hυ_face.inf_of_le hστ').eq_of_mem_intrinsicInterior
      (Δ₁.mem_intrinsicInterior_carrier hx₁) ⟨Δ₁.mem_carrier hx₁, intrinsicInterior_subset hxυ⟩)
    exact mem_iUnion₂.mpr ⟨σ, ⟨Δ₁.carrier_mem_cones_of_mem_support hx₁, hσ_le_υ.trans hυτ.le⟩,
      Δ₁.mem_carrier hx₁⟩
  · obtain ⟨x, hxσ⟩ := (Set.nonempty_of_mem σ.zero_mem).intrinsicInterior σ.convex
    have hx₁ : x ∈ Δ₁.support := Δ₁.subset_support hσ (intrinsicInterior_subset hxσ)
    obtain ⟨τ, hτ, hxτ⟩ := Δ₂.mem_support.mp (hsupp ▸ hx₁)
    change x ∈ (τ : Set E) at hxτ; rw [hU τ hτ] at hxτ
    obtain ⟨σ', ⟨hσ', hσ'τ⟩, hxσ'⟩ := mem_iUnion₂.mp hxτ
    rw [Δ₁.eq_carrier_of_mem_intrinsicInterior hσ hxσ]
    exact ⟨τ, hτ, ((Δ₁.carrier_le_iff hx₁ hσ').mpr hxσ').trans hσ'τ⟩

/-- **Stratum decomposition of `codimSkeleton`**: `(Δ.codimSkeleton k).support \
(Δ.codimSkeleton (k + 1)).support` is the union of the relative interiors of the codimension-`k`
cones of `Δ`. -/
theorem codimSkeleton_support_sdiff_succ (Δ : GeneralPolyhedralFan E) (k : ℕ) :
    (Δ.codimSkeleton k).support \ (Δ.codimSkeleton (k + 1)).support =
      ⋃ σ ∈ {σ ∈ Δ.cones | Convex.affineDim (σ : Set E) + k = Module.finrank ℝ E},
        intrinsicInterior ℝ (σ : Set E) := by
  ext x
  simp only [Set.mem_sdiff, mem_support, mem_codimSkeleton_cones, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨σ, ⟨hσ, hdimσ⟩, hxσ⟩, hnot⟩
    have hx : x ∈ Δ.support := Δ.subset_support hσ hxσ
    let τ := Δ.carrier x
    have hτ : τ ∈ Δ.cones := Δ.carrier_mem_cones_of_mem_support hx
    have hdim_le : Convex.affineDim (τ : Set E) ≤ Convex.affineDim (σ : Set E) := by
      rw [PointedCone.affineDim_coe_eq_finrank_span, PointedCone.affineDim_coe_eq_finrank_span]
      exact Submodule.finrank_mono (Submodule.span_mono ((Δ.carrier_le_iff hx hσ).mpr hxσ))
    have hnot_succ : ¬ Convex.affineDim (τ : Set E) + (k + 1) ≤ Module.finrank ℝ E :=
      fun h ↦ hnot ⟨τ, ⟨hτ, h⟩, Δ.mem_carrier hx⟩
    exact ⟨τ, ⟨hτ, by omega⟩, Δ.mem_intrinsicInterior_carrier hx⟩
  · rintro ⟨σ, ⟨hσ, hdim⟩, hx_int⟩
    refine ⟨⟨σ, ⟨hσ, hdim.le⟩, intrinsicInterior_subset hx_int⟩, ?_⟩
    rintro ⟨ω, ⟨hω, hdimω⟩, hxω⟩
    have hx : x ∈ Δ.support := Δ.subset_support hσ (intrinsicInterior_subset hx_int)
    have hle : σ ≤ ω := Δ.eq_carrier_of_mem_intrinsicInterior hσ hx_int ▸
      (Δ.carrier_le_iff hx hω).mpr hxω
    have hdim_le : Convex.affineDim (σ : Set E) ≤ Convex.affineDim (ω : Set E) := by
      rw [PointedCone.affineDim_coe_eq_finrank_span, PointedCone.affineDim_coe_eq_finrank_span]
      exact Submodule.finrank_mono (Submodule.span_mono hle)
    omega

/-- For complete `Δ`, `Set.univ \ (Δ.codimSkeleton 1).support` is the union of the relative
interiors of the full-dimensional cones of `Δ`. -/
theorem univ_sdiff_codimSkeleton_one_support {Δ : GeneralPolyhedralFan E} (hΔ : Δ.IsComplete) :
    Set.univ \ (Δ.codimSkeleton 1).support =
      ⋃ σ ∈ {σ ∈ Δ.cones | Convex.affineDim (σ : Set E) = Module.finrank ℝ E},
        intrinsicInterior ℝ (σ : Set E) := by
  rw [isComplete_def] at hΔ
  simpa [codimSkeleton_zero, hΔ] using Δ.codimSkeleton_support_sdiff_succ 0

/-- For complete `Δ`, `Set.univ \ (Δ.codimSkeleton 1).support` is the union of the ambient
interiors of the full-dimensional cones of `Δ`. -/
theorem univ_sdiff_codimSkeleton_one_support_eq_biUnion_interior {Δ : GeneralPolyhedralFan E}
    (hΔ : Δ.IsComplete) :
    Set.univ \ (Δ.codimSkeleton 1).support =
      ⋃ σ ∈ {σ ∈ Δ.cones | Convex.affineDim (σ : Set E) = Module.finrank ℝ E},
        interior (σ : Set E) := by
  rw [Δ.univ_sdiff_codimSkeleton_one_support hΔ]
  exact iUnion₂_congr fun σ hσ ↦ PointedCone.intrinsicInterior_eq_interior_of_finrank_vectorSpan_eq
    (by simpa [Convex.affineDim_def] using hσ.2)

end NormedCarrier

end CarrierAndSkeleton

end GeneralPolyhedralFan

/-! ### 4. Normal fan of an arbitrary nonempty polytope and Minkowski sums -/

section PolytopeGeneralNormalFan

section InnerProductNormalConeAdd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For nonempty subsets `F ⊆ K` and `G ⊆ L`, `normalCone (K + L) (F + G) =
normalCone K F ∩ normalCone L G`. -/
theorem normalCone_add {K L F G : Set E} (hFK : F ⊆ K) (hFne : F.Nonempty) (hGL : G ⊆ L)
    (hGne : G.Nonempty) :
    normalCone (K + L) (F + G) = normalCone K F ∩ normalCone L G := by
  ext u
  rw [mem_inter_iff, mem_normalCone_iff_forall (Set.add_subset_add hFK hGL),
    mem_normalCone_iff_forall hFK, mem_normalCone_iff_forall hGL]
  constructor
  · intro h; obtain ⟨x₀, hx₀⟩ := hFne; obtain ⟨y₀, hy₀⟩ := hGne
    refine ⟨fun x hx x' hx' ↦ ?_, fun y hy y' hy' ↦ ?_⟩
    · have hle := h (x + y₀) ⟨x, hx, y₀, hy₀, rfl⟩ (x' + y₀) ⟨x', hx', y₀, hGL hy₀, rfl⟩
      rw [inner_add_left, inner_add_left] at hle; linarith
    · have hle := h (x₀ + y) ⟨x₀, hx₀, y, hy, rfl⟩ (x₀ + y') ⟨x₀, hFK hx₀, y', hy', rfl⟩
      rw [inner_add_left, inner_add_left] at hle; linarith
  · rintro ⟨hK, hL⟩ _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    rw [inner_add_left, inner_add_left]; exact add_le_add (hK x hx x' hx') (hL y hy y' hy')

/-- Pointed-cone form of `Convex.normalCone_add`. -/
theorem normalPointedCone_add {K L F G : Set E} (hFK : F ⊆ K) (hFne : F.Nonempty) (hGL : G ⊆ L)
    (hGne : G.Nonempty) :
    normalPointedCone (K + L) (F + G) (Set.add_subset_add hFK hGL) =
      normalPointedCone K F hFK ⊓ normalPointedCone L G hGL :=
  PointedCone.ext fun u ↦ by
    change u ∈ normalCone (K + L) (F + G) ↔ u ∈ normalCone K F ∩ normalCone L G
    rw [normalCone_add hFK hFne hGL hGne]

private lemma inf_normalPointedCone_isFaceOf_left {P F₁ F₂ : Set E}
    (hF₁K : F₁ ⊆ P) (hF₁ne : F₁.Nonempty) (hF₂K : F₂ ⊆ P) :
    (normalPointedCone P F₁ hF₁K ⊓ normalPointedCone P F₂ hF₂K).IsFaceOf
      (normalPointedCone P F₁ hF₁K) := by
  refine ⟨inf_le_left, fun {u v a} hu hv ha huv ↦ ⟨hu, ?_⟩⟩
  obtain ⟨x₁, hx₁⟩ := hF₁ne; change u ∈ normalCone P F₂; rw [mem_normalCone_iff_forall hF₂K]
  intro x₂ hx₂ y hyP
  have hu₁ : ⟪x₂, u⟫ ≤ ⟪x₁, u⟫ := (hu hx₁).2 x₂ (hF₂K hx₂)
  have hv₁ : ⟪x₂, v⟫ ≤ ⟪x₁, v⟫ := (hv hx₁).2 x₂ (hF₂K hx₂)
  have huv₂ : ⟪x₁, a • u + v⟫ ≤ ⟪x₂, a • u + v⟫ := (huv.2 hx₂).2 x₁ (hF₁K hx₁)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at huv₂
  have ha_eq : a * (⟪x₁, u⟫ - ⟪x₂, u⟫) = 0 :=
    le_antisymm (by linarith) (mul_nonneg ha.le (sub_nonneg.mpr hu₁))
  exact (hu hx₁).2 y hyP |>.trans_eq
    (sub_eq_zero.mp ((mul_eq_zero.mp ha_eq).resolve_left ha.ne'))

end InnerProductNormalConeAdd

section FiniteDimPolytopeFan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Order-reversing correspondence between faces and normal cones**: for any subset `F ⊆ E` and
any nonempty face `G` of a convex polytope `P`, `F ⊆ G ↔ normalCone P G ⊆ normalCone P F`. -/
theorem IsPolytope.normalCone_subset_normalCone_iff {P F G : Set E} (hP : IsPolytope P)
    (hG : IsFace P G) (hGne : G.Nonempty) :
    F ⊆ G ↔ normalCone P G ⊆ normalCone P F := by
  refine ⟨fun h ↦ normalCone_antitone P h, fun hsub ↦ ?_⟩
  obtain ⟨u, hu⟩ := (normalCone_nonempty hG.subset).intrinsicInterior (convex_normalCone P G)
  have hGu : G = supportFaceSet P u := (hP.mem_intrinsicInterior_normalCone_iff hG hGne).mp hu
  exact hGu ▸ hsub (intrinsicInterior_subset hu)

/-- Injectivity of `normalCone P` on nonempty faces of a convex polytope `P`. -/
theorem IsPolytope.normalCone_eq_normalCone_iff {P F G : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hG : IsFace P G) (hGne : G.Nonempty) :
    normalCone P F = normalCone P G ↔ F = G :=
  ⟨fun h ↦ Subset.antisymm
    ((hP.normalCone_subset_normalCone_iff hG hGne).mpr h.ge)
    ((hP.normalCone_subset_normalCone_iff hF hFne).mpr h.le),
    fun h ↦ h ▸ rfl⟩

private lemma isFG_normalPointedCone {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F)
    (hFne : F.Nonempty) : (normalPointedCone P F hF.subset).FG := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨x₀, hx₀F⟩ := hFne
  let T := S.filter (· ∈ F)
  let φS : Finset (Module.Dual ℝ E) := S.image fun s ↦ (innerSL ℝ (x₀ - s)).toLinearMap
  let φT : Finset (Module.Dual ℝ E) := T.image fun t ↦ (innerSL ℝ (t - x₀)).toLinearMap
  refine PointedCone.fg_iff_dualFG.mpr ⟨φS ∪ φT, ?_⟩
  ext u; rw [mem_normalPointedCone_iff, mem_normalCone_iff_forall hF.subset]
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, Finset.mem_union,
    Finset.mem_image, φS, φT, T, Finset.mem_filter]
  constructor
  · intro h x hxF y hyP
    have hy_le : ⟪y, u⟫ ≤ ⟪x₀, u⟫ := by
      have hconv : Convex ℝ {z : E | ⟪z, u⟫ ≤ ⟪x₀, u⟫} := by
        convert (convex_Iic ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
        ext z; simp [real_inner_comm]
      exact convexHull_min
        (fun s hs ↦ by simpa [real_inner_comm, inner_sub_left] using h (Or.inl ⟨s, hs, rfl⟩))
        hconv hyP
    have hx_ge : ⟪x₀, u⟫ ≤ ⟪x, u⟫ := by
      have hFT : F = convexHull ℝ (T : Set E) := Subset.antisymm
        (by
          rw [show (T : Set E) = (S : Set E) ∩ F from by ext; simp [T]]
          exact fun _ hx ↦ hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hx, hx⟩)
        (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
          (hF.convex (convex_convexHull ℝ (S : Set E))))
      have hconv : Convex ℝ {z : E | ⟪x₀, u⟫ ≤ ⟪z, u⟫} := by
        convert (convex_Ici ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
        ext z; simp [real_inner_comm]
      rw [hFT] at hxF; refine convexHull_min (fun t ht ↦ ?_) hconv hxF
      simpa [real_inner_comm, inner_sub_left] using
        h (Or.inr ⟨t, Finset.mem_filter.mp (Finset.mem_coe.mp ht), rfl⟩)
    exact hy_le.trans hx_ge
  · rintro h _ (⟨s, hs, rfl⟩ | ⟨t, ⟨-, htF⟩, rfl⟩)
    · simpa [real_inner_comm, inner_sub_left] using h x₀ hx₀F s (subset_convexHull ℝ (S : Set E) hs)
    · simpa [real_inner_comm, inner_sub_left] using h t htF x₀ (hF.subset hx₀F)

/-- The **normal fan** of an arbitrary nonempty convex polytope `P` (not necessarily
full-dimensional), whose cones are `normalPointedCone P F` over all nonempty faces `F` of `P`. -/
def IsPolytope.generalNormalFan {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    GeneralPolyhedralFan E where
  cones := {σ | ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset}
  finite_cones := by
    let S : Set {F : Set E // IsFace P F} := {F | F.1.Nonempty}
    have _ : Finite {F : Set E // IsFace P F} := hP.finite_faces.to_subtype
    rw [show {σ : PointedCone ℝ E |
        ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset} =
        (fun F : {F : Set E // IsFace P F} ↦ normalPointedCone P F.1 F.2.subset) '' S by
      ext σ; simp only [mem_ofPred_eq, mem_image, Subtype.exists, S]
      exact ⟨fun ⟨F, hF, hFne, hEq⟩ ↦ ⟨F, hF, hFne, hEq.symm⟩,
        fun ⟨F, hF, hFne, hEq⟩ ↦ ⟨F, hF, hFne, hEq.symm⟩⟩]
    exact (Set.toFinite S).image _
  isFG := by rintro _ ⟨F, hF, hFne, rfl⟩; exact isFG_normalPointedCone hP hF hFne
  mem_of_isFaceOf := by
    rintro _ τ ⟨F, hF, hFne, rfl⟩ hτ
    obtain ⟨w, hw_int⟩ := (Set.nonempty_of_mem τ.zero_mem).intrinsicInterior τ.convex
    have hw_F : w ∈ normalCone P F := hτ.le (intrinsicInterior_subset hw_int)
    let G : Set E := supportFaceSet P w
    have hG_face : IsFace P G := isFace_supportFaceSet P w
    have hG_ne : G.Nonempty := supportFaceSet_nonempty hP.isCompact hne w
    refine ⟨G, hG_face, hG_ne, le_antisymm ?_ ?_⟩
    · intro v hv; rw [mem_normalPointedCone_iff]; obtain ⟨x₀, hx₀F⟩ := hFne; intro x hxG
      let g : E →ᵃ[ℝ] ℝ := (innerSL ℝ (x₀ - x)).toLinearMap.toAffineMap
      have hnonneg : ∀ u ∈ (τ : Set E), 0 ≤ g u := fun u hu ↦ by
        change 0 ≤ ⟪x₀ - x, u⟫; rw [inner_sub_left, sub_nonneg]
        exact (hτ.le hu hx₀F).2 x (hG_face.subset hxG)
      have hw0 : g w = 0 := by
        change ⟪x₀ - x, w⟫ = 0; rw [inner_sub_left]
        linarith [hxG.2 x₀ (hF.subset hx₀F), (hw_F hx₀F).2 x (hG_face.subset hxG)]
      have hv0 : ⟪x₀ - x, v⟫ = 0 :=
        TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hnonneg hw_int hw0 hv
      rw [inner_sub_left] at hv0
      exact ⟨hG_face.subset hxG, fun y hyP ↦ (hτ.le hv hx₀F).2 y hyP |>.trans_eq (by linarith)⟩
    · have hw_intG : w ∈ intrinsicInterior ℝ (normalPointedCone P G hG_face.subset : Set E) := by
        rw [coe_normalPointedCone, hP.mem_intrinsicInterior_normalCone_iff hG_face hG_ne]
      have hsub : normalPointedCone P G hG_face.subset ≤ normalPointedCone P F hF.subset :=
        normalCone_antitone P hw_F
      exact inf_eq_left.mp ((hτ.inf_of_le hsub).eq_of_mem_intrinsicInterior hw_intG
        ⟨intrinsicInterior_subset hw_intG, intrinsicInterior_subset hw_int⟩)
  inf_isFaceOf_left := by
    rintro _ _ ⟨F₁, hF₁, hF₁ne, rfl⟩ ⟨F₂, hF₂, -, rfl⟩
    exact inf_normalPointedCone_isFaceOf_left hF₁.subset hF₁ne hF₂.subset

@[simp, grind =]
theorem IsPolytope.mem_generalNormalFan_cones {P : Set E} {hP : IsPolytope P} {hne : P.Nonempty}
    {σ : PointedCone ℝ E} :
    σ ∈ (hP.generalNormalFan hne).cones ↔
      ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset := by rfl

/-- When `P` has nonempty interior, `(hP.normalFan hInt).toGeneralPolyhedralFan` coincides with
`hP.generalNormalFan`. -/
@[simp]
theorem IsPolytope.toGeneralPolyhedralFan_normalFan {P : Set E} (hP : IsPolytope P)
    (hInt : (interior P).Nonempty) :
    (hP.normalFan hInt).toGeneralPolyhedralFan =
      hP.generalNormalFan (hInt.mono interior_subset) := by ext σ; simp

/-- For every `u : E`, `normalPointedCone P (supportFaceSet P u)` belongs to
`(hP.generalNormalFan hne).cones`. -/
theorem IsPolytope.normalPointedCone_supportFaceSet_mem_generalNormalFan {P : Set E}
    (hP : IsPolytope P) (hne : P.Nonempty) (u : E) :
    normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) ∈
      (hP.generalNormalFan hne).cones :=
  ⟨supportFaceSet P u, isFace_supportFaceSet P u, supportFaceSet_nonempty hP.isCompact hne u, rfl⟩

/-- The general normal fan of any nonempty convex polytope is complete. -/
theorem IsPolytope.isComplete_generalNormalFan {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (hP.generalNormalFan hne).IsComplete :=
  (hP.generalNormalFan hne).isComplete_iff.mpr fun u ↦
    ⟨_, hP.normalPointedCone_supportFaceSet_mem_generalNormalFan hne u,
      by rw [mem_normalPointedCone_iff, mem_normalCone_iff]⟩

/-- The carrier cone of `u` in `hP.generalNormalFan hne` is `normalPointedCone P` at
`supportFaceSet P u`. -/
@[simp, grind =]
theorem IsPolytope.carrier_generalNormalFan {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    (u : E) :
    (hP.generalNormalFan hne).carrier u =
      normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) := by
  have hint : u ∈ intrinsicInterior ℝ
      (normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) : Set E) := by
    rw [coe_normalPointedCone, hP.mem_intrinsicInterior_normalCone_iff (isFace_supportFaceSet P u)
      (supportFaceSet_nonempty hP.isCompact hne u)]
  exact ((hP.generalNormalFan hne).eq_carrier_of_mem_intrinsicInterior
    (hP.normalPointedCone_supportFaceSet_mem_generalNormalFan hne u) hint).symm

/-- The lineality space of `hP.generalNormalFan hne` is `(vectorSpan ℝ P)ᗮ`. -/
@[simp]
theorem IsPolytope.lineality_generalNormalFan {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (hP.generalNormalFan hne).lineality = (vectorSpan ℝ P)ᗮ := by
  have hfaceP : IsFace P P := by simpa using isFace_supportFaceSet P 0
  have hmem : normalPointedCone P P Subset.rfl ∈ (hP.generalNormalFan hne).cones :=
    ⟨P, hfaceP, hne, rfl⟩
  rw [(hP.generalNormalFan hne).lineality_eq_lineal hmem]
  ext u; rw [PointedCone.mem_lineal]
  change u ∈ normalCone P P ∧ -u ∈ normalCone P P ↔ u ∈ (vectorSpan ℝ P)ᗮ
  rw [← Set.mem_neg, ← mem_inter_iff, normalCone_inter_neg_eq_orthogonal_vectorSpan Subset.rfl hne,
    SetLike.mem_coe]

/-- The cones of `(hP.generalNormalFan hne).codimSkeleton k` are precisely the normal cones at
nonempty faces `F` of `P` with `k ≤ affineDim F`. -/
theorem IsPolytope.codimSkeleton_generalNormalFan_cones {P : Set E} (hP : IsPolytope P)
    (hne : P.Nonempty) (k : ℕ) :
    ((hP.generalNormalFan hne).codimSkeleton k).cones =
      {σ | ∃ (F : Set E) (hF : IsFace P F),
        F.Nonempty ∧ k ≤ affineDim F ∧ σ = normalPointedCone P F hF.subset} := by
  ext σ
  simp only [GeneralPolyhedralFan.mem_codimSkeleton_cones, mem_generalNormalFan_cones,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨F, hF, hFne, rfl⟩, hdim⟩
    have hcomp := hP.finrank_vectorSpan_normalCone hF hFne
    rw [coe_normalPointedCone, affineDim_def] at hdim
    exact ⟨F, hF, hFne, by rw [affineDim_def]; omega, rfl⟩
  · rintro ⟨F, hF, hFne, hk, rfl⟩
    have hcomp := hP.finrank_vectorSpan_normalCone hF hFne
    refine ⟨⟨F, hF, hFne, rfl⟩, ?_⟩
    rw [coe_normalPointedCone, affineDim_def]; rw [affineDim_def] at hk; omega

/-- **Normal fan of a Minkowski sum**: for nonempty convex polytopes `P, Q ⊆ E`, the normal fan of
`P + Q` equals the coarsest common refinement of the normal fans of `P` and `Q`. -/
theorem IsPolytope.generalNormalFan_add {P Q : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    (hP.add hQ).generalNormalFan (hPne.add hQne) =
      (hP.generalNormalFan hPne).coarsestCommonRefinement (hQ.generalNormalFan hQne) := by
  have hcomp_add : ((hP.add hQ).generalNormalFan (hPne.add hQne)).support = Set.univ :=
    (hP.add hQ).isComplete_generalNormalFan (hPne.add hQne)
  have hcomp_ref :
      ((hP.generalNormalFan hPne).coarsestCommonRefinement (hQ.generalNormalFan hQne)).support =
        Set.univ :=
    GeneralPolyhedralFan.isComplete_coarsestCommonRefinement
      (hP.isComplete_generalNormalFan hPne) (hQ.isComplete_generalNormalFan hQne)
  refine GeneralPolyhedralFan.ext_of_carrier (hcomp_add.trans hcomp_ref.symm) fun u _ ↦ ?_
  have hP_supp : u ∈ (hP.generalNormalFan hPne).support := by
    have h := hP.isComplete_generalNormalFan hPne
    rw [GeneralPolyhedralFan.isComplete_def] at h; rw [h]; exact mem_univ u
  have hQ_supp : u ∈ (hQ.generalNormalFan hQne).support := by
    have h := hQ.isComplete_generalNormalFan hQne
    rw [GeneralPolyhedralFan.isComplete_def] at h; rw [h]; exact mem_univ u
  rw [GeneralPolyhedralFan.carrier_coarsestCommonRefinement hP_supp hQ_supp,
    (hP.add hQ).carrier_generalNormalFan (hPne.add hQne),
    hP.carrier_generalNormalFan hPne, hQ.carrier_generalNormalFan hQne]
  have hsupp_eq := supportFaceSet_add hP.isCompact hPne hQ.isCompact hQne u
  have hFne := supportFaceSet_nonempty hP.isCompact hPne u
  have hGne := supportFaceSet_nonempty hQ.isCompact hQne u
  ext v; simp only [mem_normalPointedCone_iff, Submodule.mem_inf]
  rw [hsupp_eq, normalCone_add (supportFaceSet_subset P u) hFne (supportFaceSet_subset Q u) hGne,
    mem_inter_iff]

/-- The normal fan of `P + Q` refines the normal fan of `P`. -/
theorem IsPolytope.generalNormalFan_add_refines_left {P Q : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    ((hP.add hQ).generalNormalFan (hPne.add hQne)).Refines (hP.generalNormalFan hPne) := by
  have hQ_univ : (hQ.generalNormalFan hQne).support = Set.univ :=
    hQ.isComplete_generalNormalFan hQne
  rw [hP.generalNormalFan_add hPne hQ hQne]
  exact GeneralPolyhedralFan.coarsestCommonRefinement_refines_left (hQ_univ ▸ subset_univ _)

/-- The normal fan of `P + Q` refines the normal fan of `Q`. -/
theorem IsPolytope.generalNormalFan_add_refines_right {P Q : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    ((hP.add hQ).generalNormalFan (hPne.add hQne)).Refines (hQ.generalNormalFan hQne) := by
  have hP_univ : (hP.generalNormalFan hPne).support = Set.univ :=
    hP.isComplete_generalNormalFan hPne
  rw [hP.generalNormalFan_add hPne hQ hQne]
  exact GeneralPolyhedralFan.coarsestCommonRefinement_refines_right (hP_univ ▸ subset_univ _)

end FiniteDimPolytopeFan

end PolytopeGeneralNormalFan

/-! ### 5. Non-salient normal-fan witness in `EuclideanSpace ℝ (Fin 2)` -/

section NonSalientWitness

/-- The horizontal unit segment `[0, e₀]` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def horizontalSegmentFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ 0 (EuclideanSpace.single 0 (1 : ℝ))

/-- `horizontalSegmentFinTwo` is a convex polytope in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPolytope_horizontalSegmentFinTwo : IsPolytope horizontalSegmentFinTwo :=
  isPolytope_segment 0 (EuclideanSpace.single 0 (1 : ℝ))

/-- `horizontalSegmentFinTwo` is nonempty. -/
theorem horizontalSegmentFinTwo_nonempty : horizontalSegmentFinTwo.Nonempty :=
  ⟨0, left_mem_segment ℝ 0 (EuclideanSpace.single 0 (1 : ℝ))⟩

private lemma supportFaceSet_horizontalSegmentFinTwo_eq (u : EuclideanSpace ℝ (Fin 2)) :
    supportFaceSet horizontalSegmentFinTwo u =
      if u 0 < 0 then {0}
      else if u 0 = 0 then horizontalSegmentFinTwo
      else {EuclideanSpace.single 0 (1 : ℝ)} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hseg (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ horizontalSegmentFinTwo ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = t • e₀ := by
    rw [horizontalSegmentFinTwo, segment_eq_image]
    simp only [smul_zero, zero_add, mem_image]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ⟨t, ht0, ht1, htx.symm⟩,
      fun ⟨t, ht0, ht1, htx⟩ ↦ ⟨t, ⟨ht0, ht1⟩, htx.symm⟩⟩
  have hinner (t : ℝ) : ⟪t • e₀, u⟫ = t * u 0 := by
    rw [real_inner_smul_left]; simp [e₀, EuclideanSpace.inner_single_left]
  have hinner1 : ⟪e₀, u⟫ = u 0 := by simpa using hinner 1
  split_ifs with hlt h0
  · ext x; rw [mem_supportFaceSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨t, ht0, _, rfl⟩ := (hseg x).mp hx
      have h0le := hmax 0 (left_mem_segment ℝ 0 e₀)
      rw [inner_zero_left, hinner t] at h0le
      have ht_zero : t = 0 := le_antisymm (by nlinarith) ht0
      simp [ht_zero]
    · subst hx; refine ⟨left_mem_segment ℝ 0 e₀, fun y hy ↦ ?_⟩
      obtain ⟨t, ht0, _, rfl⟩ := (hseg y).mp hy
      rw [inner_zero_left, hinner t]; nlinarith
  · ext x; rw [mem_supportFaceSet_iff]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
    obtain ⟨tx, -, -, rfl⟩ := (hseg x).mp hx
    obtain ⟨ty, -, -, rfl⟩ := (hseg y).mp hy
    rw [hinner tx, hinner ty, h0, mul_zero, mul_zero]
  · have hgt : 0 < u 0 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0)
    ext x; rw [mem_supportFaceSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨t, _, ht1, rfl⟩ := (hseg x).mp hx
      have h1le := hmax e₀ (right_mem_segment ℝ 0 e₀)
      rw [hinner1, hinner t] at h1le
      have ht_one : t = 1 := le_antisymm ht1 (by nlinarith)
      rw [ht_one, one_smul]
    · subst hx; refine ⟨right_mem_segment ℝ 0 e₀, fun y hy ↦ ?_⟩
      obtain ⟨t, _, ht1, rfl⟩ := (hseg y).mp hy
      rw [hinner1, hinner t]; nlinarith

/-- **Concrete non-salient normal fan**: the general normal fan of the horizontal unit segment in
`EuclideanSpace ℝ (Fin 2)` is complete, has empty polytope interior, has a `1`-dimensional
lineality space, has no salient cones, and consists of exactly `3` cones. -/
theorem generalNormalFan_horizontalSegmentFinTwo :
    let Δ := isPolytope_horizontalSegmentFinTwo.generalNormalFan horizontalSegmentFinTwo_nonempty
    interior horizontalSegmentFinTwo = ∅ ∧
      Δ.IsComplete ∧
      Module.finrank ℝ Δ.lineality = 1 ∧
      (∀ σ ∈ Δ.cones, ¬ (σ : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient) ∧
      Δ.conesFinset.card = 3 := by
  classical
  intro Δ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at this
  have hvspan : vectorSpan ℝ horizontalSegmentFinTwo = ℝ ∙ e₀ := by
    simpa [horizontalSegmentFinTwo, e₀] using vectorSpan_segment (R := ℝ) (p₁ := (0 : _)) (p₂ := e₀)
  have hfin_vspan : Module.finrank ℝ (vectorSpan ℝ horizontalSegmentFinTwo) = 1 := by
    rw [hvspan, finrank_span_singleton he₀_ne]
  have hint_empty : interior horizontalSegmentFinTwo = ∅ := by
    let C : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) := PointedCone.ofSubmodule (ℝ ∙ e₀)
    have hsub : horizontalSegmentFinTwo ⊆ (C : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [horizontalSegmentFinTwo, ← convexHull_pair]
      exact convexHull_min (by
        rintro _ (rfl | rfl)
        · exact C.zero_mem
        · exact Submodule.mem_span_singleton_self e₀) C.convex
    have hC_int : interior (C : Set (EuclideanSpace ℝ (Fin 2))) = ∅ :=
      PointedCone.interior_eq_empty_of_finrank_vectorSpan_lt (by
        rw [C.vectorSpan_coe_eq_span, PointedCone.coe_ofSubmodule, Submodule.span_eq,
          finrank_span_singleton he₀_ne, finrank_euclideanSpace_fin]
        omega)
    exact eq_empty_of_subset (interior_mono hsub) hC_int
  have hlin_dim : Module.finrank ℝ Δ.lineality = 1 := by
    have horth := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ horizontalSegmentFinTwo)
    rw [hfin_vspan, finrank_euclideanSpace_fin] at horth
    change Module.finrank ℝ ((isPolytope_horizontalSegmentFinTwo.generalNormalFan
      horizontalSegmentFinTwo_nonempty).lineality) = 1
    rw [IsPolytope.lineality_generalNormalFan]; omega
  have he₁_lin : e₁ ∈ Δ.lineality := by
    change e₁ ∈ (isPolytope_horizontalSegmentFinTwo.generalNormalFan
      horizontalSegmentFinTwo_nonempty).lineality
    rw [IsPolytope.lineality_generalNormalFan, hvspan, Submodule.mem_orthogonal]
    intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [real_inner_smul_left]; simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hnot_salient : ∀ σ ∈ Δ.cones, ¬ (σ : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient := by
    intro σ hσ hsal
    obtain ⟨hp, hn⟩ := PointedCone.mem_lineal.mp (Δ.lineality_eq_lineal hσ ▸ he₁_lin)
    exact hsal e₁ hp he₁_ne hn
  have hsuppL : supportFaceSet horizontalSegmentFinTwo (-e₀) = {0} := by
    rw [supportFaceSet_horizontalSegmentFinTwo_eq]; simp [e₀]
  have hsuppR : supportFaceSet horizontalSegmentFinTwo e₀ = {e₀} := by
    rw [supportFaceSet_horizontalSegmentFinTwo_eq]; simp [e₀]
  have hface0 : IsFace horizontalSegmentFinTwo {0} := hsuppL ▸ isFace_supportFaceSet _ (-e₀)
  have hfaceP : IsFace horizontalSegmentFinTwo horizontalSegmentFinTwo := by
    simpa using isFace_supportFaceSet horizontalSegmentFinTwo 0
  have hface1 : IsFace horizontalSegmentFinTwo {e₀} := hsuppR ▸ isFace_supportFaceSet _ e₀
  let σL := normalPointedCone horizontalSegmentFinTwo {0}
    (Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 e₀))
  let σM := normalPointedCone horizontalSegmentFinTwo horizontalSegmentFinTwo Subset.rfl
  let σR := normalPointedCone horizontalSegmentFinTwo {e₀}
    (Set.singleton_subset_iff.mpr (right_mem_segment ℝ 0 e₀))
  have hmemL : σL ∈ Δ.cones := ⟨{0}, hface0, singleton_nonempty 0, rfl⟩
  have hmemM : σM ∈ Δ.cones := ⟨horizontalSegmentFinTwo, hfaceP, horizontalSegmentFinTwo_nonempty,
    rfl⟩
  have hmemR : σR ∈ Δ.cones := ⟨{e₀}, hface1, singleton_nonempty e₀, rfl⟩
  have hcones_eq : Δ.conesFinset = {σL, σM, σR} := by
    ext σ; simp only [GeneralPolyhedralFan.mem_conesFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hσ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    obtain ⟨u, hu⟩ := (Set.nonempty_of_mem σ.zero_mem).intrinsicInterior σ.convex
    rw [Δ.eq_carrier_of_mem_intrinsicInterior hσ hu]
    have hcarr : Δ.carrier u = normalPointedCone horizontalSegmentFinTwo
        (supportFaceSet horizontalSegmentFinTwo u) (supportFaceSet_subset _ u) :=
      IsPolytope.carrier_generalNormalFan _ _ u
    rw [hcarr]
    have hcase := supportFaceSet_horizontalSegmentFinTwo_eq u
    split_ifs at hcase with hlt h0
    · left; exact PointedCone.ext fun v ↦ by
        change v ∈ normalCone _ _ ↔ v ∈ normalCone _ _; rw [hcase]
    · right; left; exact PointedCone.ext fun v ↦ by
        change v ∈ normalCone _ _ ↔ v ∈ normalCone _ _; rw [hcase]
    · right; right; exact PointedCone.ext fun v ↦ by
        change v ∈ normalCone _ _ ↔ v ∈ normalCone _ _; rw [hcase]
  have h0_ne_P : ({0} : Set (EuclideanSpace ℝ (Fin 2))) ≠ horizontalSegmentFinTwo := fun h ↦
    he₀_ne (mem_singleton_iff.mp (h.symm ▸ right_mem_segment ℝ 0 e₀))
  have h0_ne_1 : ({0} : Set (EuclideanSpace ℝ (Fin 2))) ≠ {e₀} := fun h ↦
    he₀_ne (mem_singleton_iff.mp (h.symm ▸ mem_singleton e₀))
  have hP_ne_1 : horizontalSegmentFinTwo ≠ {e₀} := fun h ↦
    he₀_ne.symm (mem_singleton_iff.mp (h ▸ left_mem_segment ℝ 0 e₀))
  have hcoe {A B : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))} (h : A = B) :
      (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    congrArg SetLike.coe h
  have hLM : σL ≠ σM := fun h ↦ h0_ne_P ((isPolytope_horizontalSegmentFinTwo
    |>.normalCone_eq_normalCone_iff hface0 (singleton_nonempty 0) hfaceP
      horizontalSegmentFinTwo_nonempty).mp (hcoe h))
  have hLR : σL ≠ σR := fun h ↦ h0_ne_1 ((isPolytope_horizontalSegmentFinTwo
    |>.normalCone_eq_normalCone_iff hface0 (singleton_nonempty 0) hface1
      (singleton_nonempty e₀)).mp (hcoe h))
  have hMR : σM ≠ σR := fun h ↦ hP_ne_1 ((isPolytope_horizontalSegmentFinTwo
    |>.normalCone_eq_normalCone_iff hfaceP horizontalSegmentFinTwo_nonempty hface1
      (singleton_nonempty e₀)).mp (hcoe h))
  have hcard : Δ.conesFinset.card = 3 := by
    rw [hcones_eq, Finset.card_insert_of_notMem (by simp [hLM, hLR]),
      Finset.card_insert_of_notMem (by simp [hMR]), Finset.card_singleton]
  exact ⟨hint_empty, isPolytope_horizontalSegmentFinTwo.isComplete_generalNormalFan
    horizontalSegmentFinTwo_nonempty, hlin_dim, hnot_salient, hcard⟩

end NonSalientWitness

end Convex
