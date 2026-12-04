/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Analysis.Convex.LinearImageClosure
import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Polyhedral Recession Cones, Minkowski--Weyl Decomposition, and Conic Hulls

Finite-dimensional polyhedral geometry, Minkowski--Weyl V- and H-representations for general
(possibly unbounded or empty) convex polyhedra, closedness and recession cones of Minkowski sums,
and closedness/polyhedrality of conic hulls of convex polyhedra:

1. **Minkowski--Weyl V-representation of general convex polyhedra**: homogenizing
   `P = {x | ∀ i : Fin n, g i x ≤ 0}` in `E × ℝ` and splitting generators into positive-height
   points and height-zero rays expresses every convex polyhedron as
   `convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)`
   (`Convex.exists_finset_convexHull_add_pointedCone_eq`), with
   `PointedCone.hull ℝ (R : Set E) = Set.recessionCone ℝ P` whenever `P.Nonempty`
   (`Convex.exists_finset_convexHull_add_recessionCone_eq`). Conversely, every sum of a polytope and
   a finitely generated pointed cone is a convex polyhedron
   (`Convex.isConvexPolyhedron_convexHull_add_pointedCone`,
   `Convex.isConvexPolyhedron_iff_exists_finset_convexHull_add_pointedCone`), and a pointed cone is
   a convex polyhedron if and only if it is finitely generated
   (`Convex.isConvexPolyhedron_cone_iff_fg`).
2. **Closedness and recession cones of Minkowski sums**: bounded nonempty sets have trivial
   recession cone (`Set.recessionCone_eq_bot_of_isBounded`). If two closed convex sets `D₁, D₂`
   in a finite-dimensional real normed space share no opposite nonzero recession directions, then
   `D₁ + D₂` is closed (`Convex.isClosed_add_of_recessionCone_disjoint`) and
   `Set.recessionCone ℝ (D₁ + D₂) = Set.recessionCone ℝ D₁ + Set.recessionCone ℝ D₂` when nonempty
   (`Convex.recessionCone_add_eq_of_recessionCone_disjoint`), with bounded-summand and singleton
   specializations (`Convex.isClosed_add_of_isBounded_left`,
   `Convex.isClosed_add_of_isBounded_right`, `Convex.recessionCone_add_eq_of_isBounded_left`,
   `Convex.recessionCone_add_eq_of_isBounded_right`, `Set.recessionCone_add_singleton`,
   `Set.recessionCone_sub_singleton`).
3. **Closure of convex polyhedra under operations**: convex polyhedra are preserved under
   translations (`Convex.isConvexPolyhedron_vadd`, `Convex.isConvexPolyhedron_add_singleton`,
   `Convex.isConvexPolyhedron_sub_singleton`), Cartesian products
   (`Convex.isConvexPolyhedron_prod`), linear and affine images
   (`Convex.isConvexPolyhedron_linear_image`, `Convex.isConvexPolyhedron_affine_image`), and
   Minkowski sums (`Convex.isConvexPolyhedron_add`).
4. **Closed conic hull of a nonempty convex polyhedron**: for any nonempty set `C`,
   `Set.recessionCone ℝ C` lies in `closure (PointedCone.hull ℝ C : Set E)`
   (`Convex.recessionCone_subset_closure_pointedCone_of_nonempty`). When `C` is a nonempty convex
   polyhedron in finite dimension, `closure (PointedCone.hull ℝ C : Set E)` is a finitely
   generated convex polyhedron equal to `{lam • y | y ∈ C, 0 < lam} ∪ Set.recessionCone ℝ C`
   (`Convex.fg_closure_pointedCone_of_isConvexPolyhedron`,
   `Convex.isConvexPolyhedron_closure_pointedCone_of_isConvexPolyhedron`,
   `Convex.mem_closure_pointedCone_iff_of_isConvexPolyhedron`). When `0 ∈ C`,
   `PointedCone.hull ℝ C` is already closed
   (`Convex.closure_pointedCone_eq_of_zero_mem_isConvexPolyhedron`,
   `Convex.isClosed_pointedCone_of_zero_mem_isConvexPolyhedron`). Also records polyhedrality of
   `ProperCone.nonnegOrthant ι` (`Convex.isConvexPolyhedron_nonnegOrthant`).
5. **Planar witnesses on `EuclideanSpace ℝ (Fin 2)`**: the unbounded vertical half-strip
   `Convex.verticalHalfStrip` (`Convex.verticalHalfStrip_def`,
   `Convex.mem_verticalHalfStrip_iff`, `Convex.isConvexPolyhedron_verticalHalfStrip`,
   `Convex.recessionCone_verticalHalfStrip`,
   `Convex.exists_minkowskiWeyl_witness_verticalHalfStrip`) and a non-closed Minkowski sum
   sharpness witness when opposite nonzero recession directions exist
   (`Convex.exists_nonClosed_add_of_opposite_recessionCone`).

## Main declarations

* `Convex.exists_finset_convexHull_add_pointedCone_eq`,
  `Convex.exists_finset_convexHull_add_recessionCone_eq`,
  `Convex.isConvexPolyhedron_convexHull_add_pointedCone`,
  `Convex.isConvexPolyhedron_iff_exists_finset_convexHull_add_pointedCone`,
  `Convex.isConvexPolyhedron_cone_iff_fg`.
* `Set.recessionCone_eq_bot_of_isBounded`, `Set.recessionCone_add_singleton`,
  `Set.recessionCone_sub_singleton`, `Convex.isClosed_add_of_recessionCone_disjoint`,
  `Convex.recessionCone_add_eq_of_recessionCone_disjoint`, `Convex.isClosed_add_of_isBounded_left`,
  `Convex.isClosed_add_of_isBounded_right`, `Convex.recessionCone_add_eq_of_isBounded_left`,
  `Convex.recessionCone_add_eq_of_isBounded_right`.
* `Convex.isConvexPolyhedron_vadd`, `Convex.isConvexPolyhedron_add_singleton`,
  `Convex.isConvexPolyhedron_sub_singleton`, `Convex.isConvexPolyhedron_prod`,
  `Convex.isConvexPolyhedron_linear_image`, `Convex.isConvexPolyhedron_affine_image`,
  `Convex.isConvexPolyhedron_add`.
* `Convex.recessionCone_subset_closure_pointedCone_of_nonempty`,
  `Convex.fg_closure_pointedCone_of_isConvexPolyhedron`,
  `Convex.isConvexPolyhedron_closure_pointedCone_of_isConvexPolyhedron`,
  `Convex.mem_closure_pointedCone_iff_of_isConvexPolyhedron`,
  `Convex.closure_pointedCone_eq_of_zero_mem_isConvexPolyhedron`,
  `Convex.isClosed_pointedCone_of_zero_mem_isConvexPolyhedron`,
  `Convex.isConvexPolyhedron_nonnegOrthant`.
* `Convex.verticalHalfStrip`, `Convex.verticalHalfStrip_def`,
  `Convex.mem_verticalHalfStrip_iff`, `Convex.isConvexPolyhedron_verticalHalfStrip`,
  `Convex.recessionCone_verticalHalfStrip`,
  `Convex.exists_minkowskiWeyl_witness_verticalHalfStrip`,
  `Convex.exists_nonClosed_add_of_opposite_recessionCone`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise BigOperators

/-! ### Section 1: Minkowski--Weyl V-Representation of General Convex Polyhedra -/

namespace Convex

open TauCeti (IsConvexPolyhedron isConvexPolyhedron_iff isConvexPolyhedron_setOf_forall)

section MinkowskiWeylPolyhedron

private def homogLinear {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {n : ℕ} (g : Fin n → (E →ᴬ[ℝ] ℝ)) : Option (Fin n) → (E × ℝ) →ₗ[ℝ] ℝ
  | none => -LinearMap.snd ℝ E ℝ
  | some i => (g i).linear.comp (LinearMap.fst ℝ E ℝ) + g i 0 • LinearMap.snd ℝ E ℝ

private lemma homogLinear_none {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {n : ℕ} (g : Fin n → (E →ᴬ[ℝ] ℝ)) (z : E × ℝ) :
    homogLinear g none z = -z.2 := rfl

private lemma homogLinear_some {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {n : ℕ} (g : Fin n → (E →ᴬ[ℝ] ℝ)) (i : Fin n) (z : E × ℝ) :
    homogLinear g (some i) z = (g i).linear z.1 + z.2 * g i 0 := by
  simp only [homogLinear, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, mul_comm]

private lemma continuousAffineMap_eq_linear_add_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E →ᴬ[ℝ] ℝ) (x : E) :
    f x = f.linear x + f 0 := by
  have hv := f.toAffineMap.linear_apply_vsub x 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at hv
  change f.linear x = f x - f 0 at hv
  linarith

private noncomputable def halfspaceOfDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : Module.Dual ℝ (E × ℝ)) : E →ᴬ[ℝ] ℝ :=
  let L : E →ₗ[ℝ] ℝ := -(φ.comp (LinearMap.inl ℝ E ℝ))
  { toFun := fun x ↦ L x - φ (0, 1)
    linear := L
    map_vadd' := fun p v ↦ by simp [vadd_eq_add, map_add]; ring
    cont := L.continuous_of_finiteDimensional.sub continuous_const }

private lemma halfspaceOfDual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : Module.Dual ℝ (E × ℝ)) (x : E) :
    halfspaceOfDual φ x = -φ (x, 1) := by
  have hdec : (x, (1 : ℝ)) = (x, (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by ext <;> simp
  change -(φ (x, 0)) - φ (0, 1) = -φ (x, 1)
  rw [hdec, map_add]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski--Weyl V-representation of general convex polyhedra**: every convex polyhedron `P`
in a finite-dimensional real normed space equals `convexHull ℝ (S : Set E) + PointedCone.hull ℝ R`
for finite sets `S, R : Finset E`. Whenever `P` is nonempty, `S` is a nonempty subset of `P` and
`PointedCone.hull ℝ R` coincides with `Set.recessionCone ℝ P`. -/
theorem exists_finset_convexHull_add_pointedCone_eq
    {P : Set E} (hP : IsConvexPolyhedron P) :
    ∃ S R : Finset E,
      P = convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) ∧
      (P.Nonempty →
        (S : Set E) ⊆ P ∧ S.Nonempty ∧
          (PointedCone.hull ℝ (R : Set E) : Set E) = (Set.recessionCone ℝ P : Set E)) := by
  classical
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  obtain ⟨G, hG⟩ :=
    VariationalAnalysis.exists_finset_hull_eq_setOf_forall_le_zero (homogLinear g)
  have hG_height : ∀ z ∈ G, 0 ≤ z.2 := fun z hz ↦ by
    have hz_mem : z ∈ (PointedCone.hull ℝ (G : Set (E × ℝ)) : Set (E × ℝ)) :=
      PointedCone.subset_hull (Finset.mem_coe.mpr hz)
    rw [hG, Set.mem_ofPred_eq] at hz_mem
    simpa [homogLinear_none] using hz_mem none
  have hslice_one :
      {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (G : Set (E × ℝ))} =
        {x : E | ∀ i : Fin n, g i x ≤ 0} := by
    ext x
    change (x, (1 : ℝ)) ∈ (PointedCone.hull ℝ (G : Set (E × ℝ)) : Set (E × ℝ)) ↔ _
    rw [hG]
    simp only [Set.mem_ofPred_eq, Option.forall, homogLinear_none, homogLinear_some, one_mul]
    refine ⟨fun ⟨_, hi⟩ i ↦ ?_, fun hx ↦ ⟨by norm_num, fun i ↦ ?_⟩⟩
    · rw [continuousAffineMap_eq_linear_add_zero (g i) x]; exact hi i
    · rw [← continuousAffineMap_eq_linear_add_zero (g i) x]; exact hx i
  let S : Finset E := Finset.positiveSliceGenerators G
  let R : Finset E := Finset.zeroSliceGenerators G
  have hdecomp :
      {x : E | ∀ i : Fin n, g i x ≤ 0} =
        convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) := by
    rw [← hslice_one]
    exact Finset.setOf_prod_one_mem_hull_eq_convexHull_add G hG_height
  refine ⟨S, R, hdecomp, fun hne ↦ ?_⟩
  have hSP : (S : Set E) ⊆ {x : E | ∀ i : Fin n, g i x ≤ 0} := fun x hx ↦ by
    rw [← hslice_one]
    exact Finset.mem_hull_one_of_mem_positiveSliceGenerators (Finset.mem_coe.mp hx)
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hdecomp] at hx
    obtain ⟨q, hq, _, _, _⟩ := Set.mem_add.mp hx
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨q, hq⟩)
  have hReq :
      (PointedCone.hull ℝ (R : Set E) : Set E) =
        (Set.recessionCone ℝ {x : E | ∀ i : Fin n, g i x ≤ 0} : Set E) := by
    have hcomap :
        PointedCone.hull ℝ (R : Set E) =
          (PointedCone.hull ℝ (G : Set (E × ℝ))).comap (LinearMap.inl ℝ E ℝ) :=
      (Finset.comap_inl_hull_eq_hull_zeroSliceGenerators G hG_height).symm
    have hset : {x : E | ∀ i : Fin n, (g i).toAffineMap x ≤ 0} =
        {x : E | ∀ i : Fin n, g i x ≤ 0} := rfl
    ext v
    change v ∈ PointedCone.hull ℝ (R : Set E) ↔
      v ∈ Set.recessionCone ℝ {x : E | ∀ i : Fin n, g i x ≤ 0}
    rw [hcomap, PointedCone.mem_comap, LinearMap.inl_apply, ← hset]
    rw [Set.mem_recessionCone_setOf_forall_iff (by simpa [hset] using hne)]
    change (v, (0 : ℝ)) ∈ (PointedCone.hull ℝ (G : Set (E × ℝ)) : Set (E × ℝ)) ↔ _
    rw [hG, Set.mem_ofPred_eq, Option.forall]
    simp only [homogLinear_none, neg_zero, le_refl, homogLinear_some, zero_mul, add_zero, true_and]
  exact ⟨hSP, hSne, hReq⟩

/-- **Rockafellar Theorem 19.1 (Minkowski--Weyl decomposition with recession cone)**: every nonempty
convex polyhedron `P` in a finite-dimensional real normed space is the Minkowski sum
`convexHull ℝ (S : Set E) + Set.recessionCone ℝ P` for a nonempty finite subset `S ⊆ P`. -/
theorem exists_finset_convexHull_add_recessionCone_eq
    {P : Set E} (hP : IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ S : Finset E,
      S.Nonempty ∧ (S : Set E) ⊆ P ∧
        P = convexHull ℝ (S : Set E) + (Set.recessionCone ℝ P : Set E) := by
  obtain ⟨S, R, hPeq, hne_spec⟩ :=
    exists_finset_convexHull_add_pointedCone_eq hP
  obtain ⟨hSP, hSne, hReq⟩ := hne_spec hne
  exact ⟨S, hSne, hSP, by rw [← hReq, ← hPeq]⟩

/-- **Weyl converse**: for any two finite subsets `S, R : Finset E` in a finite-dimensional real
normed space, the Minkowski sum `convexHull ℝ (S : Set E) + PointedCone.hull ℝ R` is a convex
polyhedron. -/
theorem isConvexPolyhedron_convexHull_add_pointedCone (S R : Finset E) :
    IsConvexPolyhedron
      (convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)) := by
  classical
  let T : Finset (E × ℝ) := S.image (fun s ↦ (s, (1 : ℝ))) ∪ R.image (fun r ↦ (r, (0 : ℝ)))
  have hT_height : ∀ z ∈ T, 0 ≤ z.2 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzS | hzR
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzS
      exact zero_le_one
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hzR
      exact le_rfl
  have hpos_eq : Finset.positiveSliceGenerators T = S := by
    ext x
    rw [Finset.mem_positiveSliceGenerators]
    refine ⟨?_, fun hxS ↦ ⟨(x, 1), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxS),
      zero_lt_one, by simp⟩⟩
    rintro ⟨z, hzT, hzpos, rfl⟩
    rcases Finset.mem_union.mp hzT with hzS | hzR
    · obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hzS
      simpa using hsS
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hzR
      simp at hzpos
  have hzero_eq : Finset.zeroSliceGenerators T = R := by
    ext v
    rw [Finset.mem_zeroSliceGenerators]
    refine ⟨?_, fun hvR ↦ ⟨(v, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvR),
      rfl, rfl⟩⟩
    rintro ⟨z, hzT, hz0, rfl⟩
    rcases Finset.mem_union.mp hzT with hzS | hzR
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzS
      simp at hz0
    · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hzR
      exact hrR
  have hslice :
      convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) =
        {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (T : Set (E × ℝ))} := by
    have hs := Finset.setOf_prod_one_mem_hull_eq_convexHull_add T hT_height
    rw [hpos_eq, hzero_eq] at hs
    exact hs.symm
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  have hCFG : C.FG := Submodule.fg_span T.finite_toSet
  obtain ⟨F, hF⟩ := hCFG.cone_dualFG
  have hpoly_eq :
      {x : E | (x, (1 : ℝ)) ∈ C} = {x : E | ∀ φ : F, halfspaceOfDual φ.1 x ≤ 0} := by
    ext x
    change (x, (1 : ℝ)) ∈ (C : Set (E × ℝ)) ↔ _
    rw [← hF]
    simp only [SetLike.mem_coe, PointedCone.mem_dual, LinearMap.id_apply,
      Set.mem_ofPred_eq, halfspaceOfDual_apply, neg_nonpos, Subtype.forall]
  rw [hslice, hpoly_eq]
  exact isConvexPolyhedron_setOf_forall fun φ : F ↦ halfspaceOfDual φ.1

/-- **Minkowski--Weyl characterization of convex polyhedra**: in a finite-dimensional real normed
space, `P` is a convex polyhedron if and only if `P = convexHull ℝ S + PointedCone.hull ℝ R` for
finite subsets `S, R : Finset E`. -/
theorem isConvexPolyhedron_iff_exists_finset_convexHull_add_pointedCone {P : Set E} :
    IsConvexPolyhedron P ↔
      ∃ S R : Finset E,
        P = convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) := by
  refine ⟨fun hP ↦ ?_, fun ⟨S, R, hP⟩ ↦ hP ▸ isConvexPolyhedron_convexHull_add_pointedCone S R⟩
  obtain ⟨S, R, hPeq, _⟩ := exists_finset_convexHull_add_pointedCone_eq hP
  exact ⟨S, R, hPeq⟩

/-- **Minkowski--Weyl for pointed cones**: in a finite-dimensional real normed space, a pointed
cone `C : PointedCone ℝ E` is a convex polyhedron if and only if `C` is finitely generated. -/
theorem isConvexPolyhedron_cone_iff_fg {C : PointedCone ℝ E} :
    IsConvexPolyhedron (C : Set E) ↔ C.FG := by
  refine ⟨fun hC ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · obtain ⟨S, R, -, hne_spec⟩ :=
      exists_finset_convexHull_add_pointedCone_eq hC
    obtain ⟨_, _, hReq⟩ := hne_spec ⟨0, C.zero_mem⟩
    rw [PointedCone.recessionCone_coe] at hReq
    have hCeq : C = PointedCone.hull ℝ (R : Set E) := SetLike.coe_injective hReq.symm
    rw [hCeq]
    exact Submodule.fg_span R.finite_toSet
  · have hCeq :
        (C : Set E) =
          convexHull ℝ (({0} : Finset E) : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) := by
      have hC_hull : C = PointedCone.hull ℝ (R : Set E) := hR.symm
      rw [hC_hull, Finset.coe_singleton, convexHull_singleton, Set.singleton_add]
      ext x
      simp
    rw [hCeq]
    exact isConvexPolyhedron_convexHull_add_pointedCone {0} R

end MinkowskiWeylPolyhedron

end Convex

/-! ### Section 2: Closedness and Recession Cones of Minkowski Sums -/

namespace Set

section BoundedAndTranslate

private lemma add_singleton_eq_vadd {V : Type*} [AddCommGroup V] (D : Set V) (a : V) :
    D + ({a} : Set V) = a +ᵥ D := by
  ext x
  rw [Set.mem_add, Set.mem_vadd_set]
  exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦
      ⟨y, hy, by rw [vadd_eq_add, ← hyz, Set.mem_singleton_iff.mp hz, add_comm]⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, a, rfl, by rw [← h, vadd_eq_add, add_comm]⟩⟩

private lemma sub_singleton_eq_vadd {V : Type*} [AddCommGroup V] (D : Set V) (a : V) :
    D - ({a} : Set V) = (-a) +ᵥ D := by
  ext x
  rw [Set.mem_sub, Set.mem_vadd_set]
  exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦
      ⟨y, hy, by rw [vadd_eq_add, ← hyz, Set.mem_singleton_iff.mp hz, sub_eq_neg_add]⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, a, rfl, by rw [← h, vadd_eq_add, sub_eq_neg_add]⟩⟩

/-- Every nonempty bounded subset of a real normed space has trivial recession cone `⊥`. -/
theorem recessionCone_eq_bot_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) (hne : D.Nonempty) :
    Set.recessionCone ℝ D = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hD
  by_contra hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have htp : 0 < t := div_pos (by positivity) hvp
  have hmem : x₀ + t • v ∈ D := Set.mem_recessionCone.mp hv x₀ hx₀ t htp.le
  have hbd : ‖x₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR hmem
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

/-- Translating a set by `+ {a}` leaves its recession cone unchanged. -/
theorem recessionCone_add_singleton {R V : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup V] [Module R V] (D : Set V) (a : V) :
    Set.recessionCone R (D + {a}) = Set.recessionCone R D := by
  rw [add_singleton_eq_vadd, Set.recessionCone_vadd]

/-- Translating a set by `- {a}` leaves its recession cone unchanged. -/
theorem recessionCone_sub_singleton {R V : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup V] [Module R V] (D : Set V) (a : V) :
    Set.recessionCone R (D - {a}) = Set.recessionCone R D := by
  rw [sub_singleton_eq_vadd, Set.recessionCone_vadd]

end BoundedAndTranslate

end Set

namespace Convex

section MinkowskiSumRecession

private lemma add_eq_image_prod {E : Type*} [AddCommMonoid E] [Module ℝ E] (D₁ D₂ : Set E) :
    D₁ + D₂ = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (D₁ ×ˢ D₂) := by
  ext y
  simp only [Set.mem_add, Set.mem_image, Prod.exists, Set.mem_prod, LinearMap.add_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]
  exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h⟩,
    fun ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, h⟩⟩

private lemma mem_recessionCone_prod_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D₁ D₂ : Set E} (hne₁ : D₁.Nonempty) (hne₂ : D₂.Nonempty) {η : E × E} :
    η ∈ Set.recessionCone ℝ (D₁ ×ˢ D₂) ↔
      η.1 ∈ Set.recessionCone ℝ D₁ ∧ η.2 ∈ Set.recessionCone ℝ D₂ := by
  rw [Set.mem_recessionCone, Set.mem_recessionCone, Set.mem_recessionCone]
  refine ⟨fun hη ↦ ⟨fun x₁ hx₁ t ht ↦ ?_, fun x₂ hx₂ t ht ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ t ht ↦ ⟨h₁ x₁ hx₁ t ht, h₂ x₂ hx₂ t ht⟩⟩
  · obtain ⟨x₂₀, hx₂₀⟩ := hne₂
    exact (hη (x₁, x₂₀) ⟨hx₁, hx₂₀⟩ t ht).1
  · obtain ⟨x₁₀, hx₁₀⟩ := hne₁
    exact (hη (x₁₀, x₂) ⟨hx₁₀, hx₂⟩ t ht).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rockafellar Corollary 9.1.2 (closedness of Minkowski sums)**: if `D₁` and `D₂` are closed
convex subsets of a finite-dimensional real normed space such that whenever both are nonempty they
have no opposite nonzero recession directions, then `D₁ + D₂` is closed. -/
theorem isClosed_add_of_recessionCone_disjoint {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂)
    (hrec : D₁.Nonempty ∧ D₂.Nonempty →
      ∀ v : E, v ∈ Set.recessionCone ℝ D₁ → -v ∈ Set.recessionCone ℝ D₂ → v = 0) :
    IsClosed (D₁ + D₂) := by
  rw [add_eq_image_prod]
  refine (hD₁.prod hD₂).isClosed_linear_image_of_recessionCone_ker (hD₁cl.prod hD₂cl)
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) fun hne η hη hAη ↦ ?_
  obtain ⟨hne₁, hne₂⟩ := Set.prod_nonempty_iff.mp hne
  rw [mem_recessionCone_prod_iff hne₁ hne₂] at hη
  simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hAη
  have hneg : η.2 = -η.1 := eq_neg_of_add_eq_zero_right hAη
  have h1 : η.1 = 0 := hrec ⟨hne₁, hne₂⟩ η.1 hη.1 (hneg ▸ hη.2)
  have h2 : η.2 = 0 := by rw [hneg, h1, neg_zero]
  exact Prod.ext h1 h2

/-- **Rockafellar Corollary 9.1.2 (recession cone of Minkowski sums)**: if `D₁` and `D₂` are
nonempty closed convex subsets of a finite-dimensional real normed space having no opposite nonzero
recession directions, then
`Set.recessionCone ℝ (D₁ + D₂) = Set.recessionCone ℝ D₁ + Set.recessionCone ℝ D₂`. -/
theorem recessionCone_add_eq_of_recessionCone_disjoint {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁) (hne₁ : D₁.Nonempty)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂) (hne₂ : D₂.Nonempty)
    (hrec : ∀ v : E, v ∈ Set.recessionCone ℝ D₁ → -v ∈ Set.recessionCone ℝ D₂ → v = 0) :
    Set.recessionCone ℝ (D₁ + D₂) = Set.recessionCone ℝ D₁ + Set.recessionCone ℝ D₂ := by
  rw [add_eq_image_prod]
  have himg := (hD₁.prod hD₂).recessionCone_linear_image_eq (hD₁cl.prod hD₂cl) (hne₁.prod hne₂)
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) fun η hη hAη ↦ by
      rw [mem_recessionCone_prod_iff hne₁ hne₂] at hη
      simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hAη
      have hneg : η.2 = -η.1 := eq_neg_of_add_eq_zero_right hAη
      have h1 : η.1 = 0 := hrec η.1 hη.1 (hneg ▸ hη.2)
      have h2 : η.2 = 0 := by rw [hneg, h1, neg_zero]
      exact Prod.ext h1 h2
  rw [himg]
  ext v
  simp only [PointedCone.mem_map, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    Prod.exists, mem_recessionCone_prod_iff hne₁ hne₂, Submodule.add_eq_sup, Submodule.mem_sup]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

/-- Closedness of `D₁ + D₂` when `D₁` and `D₂` are closed convex in finite dimension and `D₁` is
bounded. -/
theorem isClosed_add_of_isBounded_left {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁) (hD₁bd : Bornology.IsBounded D₁)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂) :
    IsClosed (D₁ + D₂) := by
  refine hD₁.isClosed_add_of_recessionCone_disjoint hD₁cl hD₂ hD₂cl fun ⟨hne₁, _⟩ v hv _ ↦ ?_
  rw [Set.recessionCone_eq_bot_of_isBounded hD₁bd hne₁] at hv
  exact hv

/-- Closedness of `D₁ + D₂` when `D₁` and `D₂` are closed convex in finite dimension and `D₂` is
bounded. -/
theorem isClosed_add_of_isBounded_right {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂) (hD₂bd : Bornology.IsBounded D₂) :
    IsClosed (D₁ + D₂) := by
  rw [add_comm]
  exact hD₂.isClosed_add_of_isBounded_left hD₂cl hD₂bd hD₁ hD₁cl

/-- Invariance of the recession cone under adding a bounded closed convex summand on the left. -/
theorem recessionCone_add_eq_of_isBounded_left {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁) (hne₁ : D₁.Nonempty)
    (hD₁bd : Bornology.IsBounded D₁)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂) (hne₂ : D₂.Nonempty) :
    Set.recessionCone ℝ (D₁ + D₂) = Set.recessionCone ℝ D₂ := by
  have hbot : Set.recessionCone ℝ D₁ = ⊥ := Set.recessionCone_eq_bot_of_isBounded hD₁bd hne₁
  rw [hD₁.recessionCone_add_eq_of_recessionCone_disjoint hD₁cl hne₁ hD₂ hD₂cl hne₂
    fun v hv _ ↦ by rwa [hbot] at hv, hbot, Submodule.add_eq_sup, bot_sup_eq]

/-- Invariance of the recession cone under adding a bounded closed convex summand on the right. -/
theorem recessionCone_add_eq_of_isBounded_right {D₁ D₂ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₁cl : IsClosed D₁) (hne₁ : D₁.Nonempty)
    (hD₂ : Convex ℝ D₂) (hD₂cl : IsClosed D₂) (hne₂ : D₂.Nonempty)
    (hD₂bd : Bornology.IsBounded D₂) :
    Set.recessionCone ℝ (D₁ + D₂) = Set.recessionCone ℝ D₁ := by
  rw [add_comm]
  exact hD₂.recessionCone_add_eq_of_isBounded_left hD₂cl hne₂ hD₂bd hD₁ hD₁cl hne₁

end MinkowskiSumRecession

end Convex

/-! ### Section 3: Images, Translates, Products, and Minkowski Sums of Convex Polyhedra -/

namespace Convex

open TauCeti (IsConvexPolyhedron isConvexPolyhedron_iff isConvexPolyhedron_setOf_forall)

section PolyhedronOperations

/-- Translating a convex polyhedron by `a +ᵥ P` preserves polyhedrality. -/
theorem isConvexPolyhedron_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {P : Set E} (hP : IsConvexPolyhedron P) (a : E) :
    IsConvexPolyhedron (a +ᵥ P) := by
  let A : E →ᴬ[ℝ] E :=
    { toFun := fun x ↦ (-a) + x
      linear := LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; abel
      cont := continuous_const.add continuous_id }
  have hpre : a +ᵥ P = A ⁻¹' P := by
    ext x
    simp [A, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]
  exact hP.preimage A

/-- Translating a convex polyhedron by `P + {a}` preserves polyhedrality. -/
theorem isConvexPolyhedron_add_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {P : Set E} (hP : IsConvexPolyhedron P) (a : E) :
    IsConvexPolyhedron (P + {a}) := by
  have hadd : P + ({a} : Set E) = a +ᵥ P := by
    ext x
    rw [Set.mem_add, Set.mem_vadd_set]
    exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦
        ⟨y, hy, by rw [vadd_eq_add, ← hyz, Set.mem_singleton_iff.mp hz, add_comm]⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y, hy, a, rfl, by rw [← h, vadd_eq_add, add_comm]⟩⟩
  rw [hadd]
  exact isConvexPolyhedron_vadd hP a

/-- Translating a convex polyhedron by `P - {a}` preserves polyhedrality. -/
theorem isConvexPolyhedron_sub_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {P : Set E} (hP : IsConvexPolyhedron P) (a : E) :
    IsConvexPolyhedron (P - {a}) := by
  have hsub : P - ({a} : Set E) = (-a) +ᵥ P := by
    ext x
    rw [Set.mem_sub, Set.mem_vadd_set]
    exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦
        ⟨y, hy, by rw [vadd_eq_add, ← hyz, Set.mem_singleton_iff.mp hz, sub_eq_neg_add]⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y, hy, a, rfl, by rw [← h, vadd_eq_add, sub_eq_neg_add]⟩⟩
  rw [hsub]
  exact isConvexPolyhedron_vadd hP (-a)

/-- The Cartesian product `P₁ ×ˢ P₂` of two convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {P₁ : Set E} {P₂ : Set F} (hP₁ : IsConvexPolyhedron P₁) (hP₂ : IsConvexPolyhedron P₂) :
    IsConvexPolyhedron (P₁ ×ˢ P₂) := by
  have hprod :
      P₁ ×ˢ P₂ =
        (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap ⁻¹' P₁ ∩
          (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap ⁻¹' P₂ := by
    ext ⟨x, y⟩
    simp
  rw [hprod]
  exact (hP₁.preimage (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap).inter
    (hP₂.preimage (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap)

/-- **Rockafellar Theorem 19.3 (linear image)**: the image of a convex polyhedron under a linear
map between finite-dimensional real normed spaces is a convex polyhedron. -/
theorem isConvexPolyhedron_linear_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsConvexPolyhedron P) (T : E →ₗ[ℝ] F) :
    IsConvexPolyhedron (T '' P) := by
  classical
  obtain ⟨S, R, rfl, _⟩ := exists_finset_convexHull_add_pointedCone_eq hP
  have hhull_R :
      T '' (PointedCone.hull ℝ (R : Set E) : Set E) =
        (PointedCone.hull ℝ ((R.image T : Finset F) : Set F) : Set F) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem x hx =>
        exact PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem T hx))
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact add_mem ihx ihy
      | smul c x _ ihx =>
        rw [← Nonneg.coe_smul, map_smul, Nonneg.coe_smul]
        exact PointedCone.smul_mem _ c.2 ihx
    · intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨x, PointedCone.subset_hull hx, rfl⟩
      | zero =>
        exact ⟨0, zero_mem _, map_zero T⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        obtain ⟨x₁, hx₁, rfl⟩ := ih₁
        obtain ⟨x₂, hx₂, rfl⟩ := ih₂
        exact ⟨x₁ + x₂, add_mem hx₁ hx₂, map_add T x₁ x₂⟩
      | smul c y _ ih =>
        obtain ⟨x, hx, rfl⟩ := ih
        exact ⟨c • x, PointedCone.smul_mem _ c.2 hx,
          by rw [← Nonneg.coe_smul, map_smul, Nonneg.coe_smul]⟩
  have himg :
      T '' (convexHull ℝ (S : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)) =
        convexHull ℝ ((S.image T : Finset F) : Set F) +
          (PointedCone.hull ℝ ((R.image T : Finset F) : Set F) : Set F) := by
    rw [Set.image_add, T.image_convexHull, Finset.coe_image, hhull_R]
  rw [himg]
  exact isConvexPolyhedron_convexHull_add_pointedCone (S.image T) (R.image T)

/-- **Rockafellar Theorem 19.3 (affine image)**: the image of a convex polyhedron under an affine
map between finite-dimensional real normed spaces is a convex polyhedron. -/
theorem isConvexPolyhedron_affine_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsConvexPolyhedron P) (A : E →ᵃ[ℝ] F) :
    IsConvexPolyhedron (A '' P) := by
  have himg : A '' P = A 0 +ᵥ (A.linear '' P) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · have hAx : A x = A.linear x + A 0 := by
        simpa [vadd_eq_add] using A.map_vadd 0 x
      rw [← hy, hAx]
      abel
    · have hAx : A x = A.linear x + A 0 := by
        simpa [vadd_eq_add] using A.map_vadd 0 x
      rw [hAx, hy]
      abel
  rw [himg]
  exact isConvexPolyhedron_vadd (isConvexPolyhedron_linear_image hP A.linear) (A 0)

/-- **Rockafellar Corollary 19.3.2 (Minkowski sum of polyhedra)**: the Minkowski sum `P₁ + P₂` of
two convex polyhedra in a finite-dimensional real normed space is a convex polyhedron. -/
theorem isConvexPolyhedron_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P₁ P₂ : Set E}
    (hP₁ : IsConvexPolyhedron P₁) (hP₂ : IsConvexPolyhedron P₂) :
    IsConvexPolyhedron (P₁ + P₂) := by
  have hsum : P₁ + P₂ = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (P₁ ×ˢ P₂) := by
    ext y
    simp only [Set.mem_add, Set.mem_image, Prod.exists, Set.mem_prod, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h⟩,
      fun ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, h⟩⟩
  rw [hsum]
  exact isConvexPolyhedron_linear_image (isConvexPolyhedron_prod hP₁ hP₂)
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)

end PolyhedronOperations

end Convex

/-! ### Section 4: Closed Conic Hull of a Nonempty Convex Polyhedron -/

namespace Convex

open TauCeti (IsConvexPolyhedron isConvexPolyhedron_iff isConvexPolyhedron_setOf_forall)

section ConicHullPolyhedron

/-- For any nonempty subset `C` of a real normed space, every recession direction of `C` lies in
the closure of `PointedCone.hull ℝ C`. -/
theorem recessionCone_subset_closure_pointedCone_of_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hne : C.Nonempty) :
    (Set.recessionCone ℝ C : Set E) ⊆ closure (PointedCone.hull ℝ C : Set E) := by
  intro v hv
  obtain ⟨y, hy⟩ := hne
  have hmem : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ • y + v) ∈ (PointedCone.hull ℝ C : Set E) := by
    intro n
    set t : ℝ := (n : ℝ) + 1
    have ht : 0 < t := by positivity
    have hytv : y + t • v ∈ C := Set.mem_recessionCone.mp hv y hy t ht.le
    have hcone : t⁻¹ • (y + t • v) ∈ PointedCone.hull ℝ C :=
      PointedCone.smul_mem (PointedCone.hull ℝ C) (inv_nonneg.mpr ht.le)
        (PointedCone.subset_hull hytv)
    have heq : t⁻¹ • (y + t • v) = t⁻¹ • y + v := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rwa [heq] at hcone
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ • y + v)) atTop (𝓝 v) := by
    simpa only [zero_smul, zero_add] using (hinv.smul_const y).add_const v
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

/-- **Rockafellar Theorem 19.7**: for a nonempty convex polyhedron `C` in a finite-dimensional real
normed space, `closure (PointedCone.hull ℝ C : Set E)` is a finitely generated pointed cone
coinciding with `{w : E | ∃ y ∈ C, ∃ lam : ℝ, 0 < lam ∧ w = lam • y} ∪ Set.recessionCone ℝ C`. -/
theorem fg_closure_pointedCone_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsConvexPolyhedron C) (hne : C.Nonempty) :
    ∃ K₀ : PointedCone ℝ E,
      K₀.FG ∧
      (K₀ : Set E) = closure (PointedCone.hull ℝ C : Set E) ∧
      (K₀ : Set E) =
        {w : E | ∃ y ∈ C, ∃ lam : ℝ, 0 < lam ∧ w = lam • y} ∪
          (Set.recessionCone ℝ C : Set E) := by
  classical
  obtain ⟨S, R, hCeq, hne_spec⟩ :=
    exists_finset_convexHull_add_pointedCone_eq hC
  obtain ⟨_, _, hReq⟩ := hne_spec hne
  let K₀ : PointedCone ℝ E := PointedCone.hull ℝ ((S ∪ R : Finset E) : Set E)
  have hK₀_fg : K₀.FG := Submodule.fg_span (S ∪ R).finite_toSet
  have hC_sub_K₀ : C ⊆ (K₀ : Set E) := by
    rw [hCeq]
    rintro _ ⟨q, hq, r, hr, rfl⟩
    have hqK₀ : q ∈ K₀ :=
      convexHull_min
        (fun s hs ↦ PointedCone.subset_hull
          (Finset.mem_coe.mpr (Finset.mem_union_left R (Finset.mem_coe.mp hs))))
        K₀.convex hq
    have hrK₀ : r ∈ K₀ :=
      Submodule.span_mono
        (Finset.coe_subset.mpr Finset.subset_union_right) hr
    exact K₀.add_mem hqK₀ hrK₀
  have hK₀_union :
      (K₀ : Set E) =
        {w : E | ∃ y ∈ C, ∃ lam : ℝ, 0 < lam ∧ w = lam • y} ∪
          (Set.recessionCone ℝ C : Set E) := by
    ext w
    simp only [SetLike.mem_coe, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hw
      obtain ⟨c, -, hsum⟩ := Submodule.mem_span_finset.mp hw
      let a : E → ℝ := fun s ↦ (c s : ℝ)
      let b : E → ℝ := fun r ↦ if r ∈ S then 0 else (c r : ℝ)
      have ha_nn : ∀ s ∈ S, 0 ≤ a s := fun s _ ↦ (c s).property
      have hb_nn : ∀ r ∈ R, 0 ≤ b r := fun r _ ↦ by
        dsimp only [b]; split_ifs
        · exact le_rfl
        · exact (c r).property
      have hsplit : (∑ s ∈ S, a s • s) + (∑ r ∈ R, b r • r) = w := by
        have hS : ∑ z ∈ S ∪ R, (if z ∈ S then a z • z else 0) = ∑ s ∈ S, a s • s := by
          rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
        have hR : ∑ z ∈ S ∪ R, (if z ∈ R then b z • z else 0) = ∑ r ∈ R, b r • r := by
          rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
        rw [← hS, ← hR, ← Finset.sum_add_distrib, ← hsum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        by_cases hzS : z ∈ S
        · simp [a, b, hzS, Nonneg.coe_smul]
        · have hzR : z ∈ R := (Finset.mem_union.mp hz).resolve_left hzS
          simp [b, hzS, hzR, Nonneg.coe_smul]
      let lam : ℝ := ∑ s ∈ S, a s
      have hlam_nn : 0 ≤ lam := Finset.sum_nonneg ha_nn
      set q : E := ∑ s ∈ S, a s • s
      set r₀ : E := ∑ r ∈ R, b r • r
      have hr₀_hull : r₀ ∈ PointedCone.hull ℝ (R : Set E) :=
        Submodule.sum_mem _ fun r hr ↦
          PointedCone.smul_mem _ (hb_nn r hr) (PointedCone.subset_hull (Finset.mem_coe.mpr hr))
      have hr₀_rec : r₀ ∈ Set.recessionCone ℝ C := by
        change r₀ ∈ (Set.recessionCone ℝ C : Set E)
        rw [← hReq]
        exact hr₀_hull
      rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
      · right
        have ha0 : ∀ s ∈ S, a s = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg ha_nn).mp hlam0.symm
        have hq0 : q = 0 := Finset.sum_eq_zero fun s hs ↦ by simp [ha0 s hs]
        have hw_eq : w = r₀ := by rw [← hsplit, hq0, zero_add]
        rwa [hw_eq]
      · left
        have hq_hull : lam⁻¹ • q ∈ convexHull ℝ (S : Set E) := by
          have hq_sum : lam⁻¹ • q = ∑ s ∈ S, (lam⁻¹ * a s) • s := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ smul_smul lam⁻¹ (a s) s
          rw [hq_sum]
          refine (convex_convexHull ℝ (S : Set E)).sum_mem
            (fun s hs ↦ mul_nonneg (inv_nonneg.mpr hlam_pos.le) (ha_nn s hs)) ?_
            (fun s hs ↦ subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr hs))
          rw [← Finset.mul_sum]
          exact inv_mul_cancel₀ hlam_pos.ne'
        have hr₀_smul : lam⁻¹ • r₀ ∈ (PointedCone.hull ℝ (R : Set E) : Set E) :=
          PointedCone.smul_mem _ (inv_nonneg.mpr hlam_pos.le) hr₀_hull
        have hyC : lam⁻¹ • q + lam⁻¹ • r₀ ∈ C := by
          rw [hCeq]
          exact Set.add_mem_add hq_hull hr₀_smul
        refine ⟨lam⁻¹ • q + lam⁻¹ • r₀, hyC, lam, hlam_pos, ?_⟩
        rw [smul_add, smul_inv_smul₀ hlam_pos.ne', smul_inv_smul₀ hlam_pos.ne', hsplit]
    · rintro (⟨y, hyC, lam, hlam, rfl⟩ | hw_rec)
      · exact PointedCone.smul_mem K₀ hlam.le (hC_sub_K₀ hyC)
      · have hw_coe : w ∈ (Set.recessionCone ℝ C : Set E) := hw_rec
        rw [← hReq] at hw_coe
        exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hw_coe
  have hK₀_cl : (K₀ : Set E) = closure (PointedCone.hull ℝ C : Set E) := by
    refine Subset.antisymm ?_ ?_
    · rw [hK₀_union]
      rintro w (⟨y, hyC, lam, hlam, rfl⟩ | hw_rec)
      · exact subset_closure
          (PointedCone.smul_mem (PointedCone.hull ℝ C) hlam.le (PointedCone.subset_hull hyC))
      · exact recessionCone_subset_closure_pointedCone_of_nonempty hne hw_rec
    · refine closure_minimal ?_ (PointedCone.isClosed_of_fg hK₀_fg)
      exact Submodule.span_le.mpr hC_sub_K₀
  exact ⟨K₀, hK₀_fg, hK₀_cl, hK₀_union⟩

/-- **Rockafellar Theorem 19.7 (polyhedrality of closed conic hull)**: for any nonempty convex
polyhedron `C` in a finite-dimensional real normed space, `closure (PointedCone.hull ℝ C : Set E)`
is a convex polyhedron. -/
theorem isConvexPolyhedron_closure_pointedCone_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsConvexPolyhedron C) (hne : C.Nonempty) :
    IsConvexPolyhedron (closure (PointedCone.hull ℝ C : Set E)) := by
  obtain ⟨K₀, hK₀_fg, hK₀_cl, _⟩ := fg_closure_pointedCone_of_isConvexPolyhedron hC hne
  rw [← hK₀_cl]
  exact (isConvexPolyhedron_cone_iff_fg).mpr hK₀_fg

/-- **Rockafellar Theorem 19.7 (membership in closed conic hull)**: for any nonempty convex
polyhedron `C` in a finite-dimensional real normed space,
`w ∈ closure (PointedCone.hull ℝ C : Set E)` if and only if either `w = lam • y` for some
`y ∈ C` and `lam > 0`, or `w ∈ Set.recessionCone ℝ C`. -/
theorem mem_closure_pointedCone_iff_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsConvexPolyhedron C) (hne : C.Nonempty) {w : E} :
    w ∈ closure (PointedCone.hull ℝ C : Set E) ↔
      (∃ y ∈ C, ∃ lam : ℝ, 0 < lam ∧ w = lam • y) ∨ w ∈ (Set.recessionCone ℝ C : Set E) := by
  obtain ⟨K₀, _, hK₀_cl, hK₀_union⟩ := fg_closure_pointedCone_of_isConvexPolyhedron hC hne
  rw [← hK₀_cl, hK₀_union]
  rfl

/-- **Rockafellar Corollary 19.7.1**: if `C` is a convex polyhedron in a finite-dimensional real
normed space containing `0`, then
`closure (PointedCone.hull ℝ C : Set E) = PointedCone.hull ℝ C`. -/
theorem closure_pointedCone_eq_of_zero_mem_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsConvexPolyhedron C) (h0 : (0 : E) ∈ C) :
    closure (PointedCone.hull ℝ C : Set E) = (PointedCone.hull ℝ C : Set E) := by
  refine Subset.antisymm ?_ subset_closure
  intro w hw
  rw [mem_closure_pointedCone_iff_of_isConvexPolyhedron hC ⟨0, h0⟩] at hw
  rcases hw with ⟨y, hyC, lam, hlam, rfl⟩ | hw_rec
  · exact PointedCone.smul_mem (PointedCone.hull ℝ C) hlam.le (PointedCone.subset_hull hyC)
  · have hwC : w ∈ C := by
      simpa using Set.mem_recessionCone.mp hw_rec 0 h0 1 zero_le_one
    exact PointedCone.subset_hull hwC

/-- **Rockafellar Corollary 19.7.1 (closedness)**: if `C` is a convex polyhedron in a
finite-dimensional real normed space containing `0`, then `PointedCone.hull ℝ C` is closed. -/
theorem isClosed_pointedCone_of_zero_mem_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsConvexPolyhedron C) (h0 : (0 : E) ∈ C) :
    IsClosed (PointedCone.hull ℝ C : Set E) :=
  closure_eq_iff_isClosed.mp (closure_pointedCone_eq_of_zero_mem_isConvexPolyhedron hC h0)

/-- The nonnegative orthant `ProperCone.nonnegOrthant ι` in `EuclideanSpace ℝ ι` is a convex
polyhedron for every finite index type `ι`. -/
theorem isConvexPolyhedron_nonnegOrthant (ι : Type*) [Finite ι] :
    IsConvexPolyhedron (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  classical
  let _ := Fintype.ofFinite ι
  let g : ι → (EuclideanSpace ℝ ι →ᴬ[ℝ] ℝ) := fun i ↦
    (-(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i)).toContinuousAffineMap
  rw [ProperCone.nonnegOrthant_def]
  have hset :
      {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x.ofLp i} = {x | ∀ i : ι, g i x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, g, ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
      PiLp.proj_apply, neg_nonpos]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall g

end ConicHullPolyhedron

end Convex

/-! ### Section 5: Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace Convex

open TauCeti (IsConvexPolyhedron isConvexPolyhedron_iff isConvexPolyhedron_setOf_forall)

section PlanarWitnesses

/-- The unbounded vertical half-strip `[0, 1] × [0, ∞)` in `EuclideanSpace ℝ (Fin 2)`. -/
def verticalHalfStrip : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1}

/-- Definitional presentation of `Convex.verticalHalfStrip`. -/
theorem verticalHalfStrip_def :
    verticalHalfStrip = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1} := rfl

/-- Membership characterization of `Convex.verticalHalfStrip`. -/
@[simp, grind =]
theorem mem_verticalHalfStrip_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ verticalHalfStrip ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 := Iff.rfl

private noncomputable def coordFunctional (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).toContinuousAffineMap

private lemma coordFunctional_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordFunctional i x = x i := rfl

/-- `Convex.verticalHalfStrip` is a convex polyhedron in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConvexPolyhedron_verticalHalfStrip : IsConvexPolyhedron verticalHalfStrip := by
  let g : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![-coordFunctional 0, coordFunctional 0 - ContinuousAffineMap.const ℝ _ 1, -coordFunctional 1]
  have hset : verticalHalfStrip = {x | ∀ i : Fin 3, g i x ≤ 0} := by
    ext x
    rw [mem_verticalHalfStrip_iff, Set.mem_ofPred_eq,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp [g, coordFunctional_apply]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall g

/-- The recession cone of `Convex.verticalHalfStrip` is the upward vertical ray generated by
`(0, 1)`. -/
theorem recessionCone_verticalHalfStrip :
    (Set.recessionCone ℝ verticalHalfStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      (PointedCone.hull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_recessionCone, mem_verticalHalfStrip_iff,
    PointedCone.mem_hull_singleton]
  constructor
  · intro hv
    have hv1 := hv 0 (by simp) 1 zero_le_one
    have hv0_ge : 0 ≤ v 0 := by simpa using hv1.1
    have hv1_ge : 0 ≤ v 1 := by simpa using hv1.2.2
    have hv0_le : v 0 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hvt := hv 0 (by simp) (2 / v 0) (div_nonneg zero_le_two hgt.le)
      have hbad : (2 / v 0) * v 0 ≤ 1 := by simpa using hvt.2.1
      rw [div_mul_cancel₀ _ hgt.ne'] at hbad
      linarith
    have hv0_eq : v 0 = 0 := le_antisymm hv0_le hv0_ge
    refine ⟨v 1, hv1_ge, ?_⟩
    ext i
    fin_cases i <;> simp [hv0_eq]
  · rintro ⟨c, hc, rfl⟩ x ⟨hx0, hx1, hy0⟩ t ht
    refine ⟨by simp [hx0], by simp [hx1], ?_⟩
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
    exact add_nonneg hy0 (mul_nonneg ht hc)

/-- Concrete Minkowski--Weyl witness on `EuclideanSpace ℝ (Fin 2)`: `Convex.verticalHalfStrip` is
a convex polyhedron equal to
`convexHull ℝ {(0, 0), (1, 0)} + Set.recessionCone ℝ verticalHalfStrip`. -/
theorem exists_minkowskiWeyl_witness_verticalHalfStrip :
    IsConvexPolyhedron verticalHalfStrip ∧
      verticalHalfStrip =
        convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2))) +
          (Set.recessionCone ℝ verticalHalfStrip : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨isConvexPolyhedron_verticalHalfStrip, ?_⟩
  rw [recessionCone_verticalHalfStrip]
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  ext x
  simp only [mem_verticalHalfStrip_iff, Set.mem_add]
  constructor
  · rintro ⟨hx0, hx1, hy0⟩
    refine ⟨(1 - x 0) • p₀ + x 0 • p₁, ?_, x 1 • dir,
      PointedCone.smul_mem _ hy0 (PointedCone.subset_hull (Set.mem_singleton dir)), ?_⟩
    · exact (convex_convexHull ℝ ({p₀, p₁} : Set (EuclideanSpace ℝ (Fin 2))))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 (x 0))
    · ext i
      fin_cases i <;> simp [p₀, p₁, dir]
  · rintro ⟨q, hq, r, hr, rfl⟩
    obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.mp hr
    have hq_sub : q ∈ verticalHalfStrip := by
      refine convexHull_min ?_ isConvexPolyhedron_verticalHalfStrip.convex hq
      rintro z (rfl | rfl) <;> simp [mem_verticalHalfStrip_iff]
    obtain ⟨hq0, hq1, hqy0⟩ := mem_verticalHalfStrip_iff.mp hq_sub
    refine ⟨by simp [hq0], by simp [hq1], ?_⟩
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
    exact add_nonneg hqy0 hc

/-- Sharpness witness for `Convex.isClosed_add_of_recessionCone_disjoint`: on
`EuclideanSpace ℝ (Fin 2)`, the hyperbola epigraph `D₁ = {x | 0 < x 0 ∧ 1 ≤ x 0 * x 1}` and the
downward vertical ray `D₂ = {x | x 0 = 0 ∧ x 1 ≤ 0}` are nonempty, closed, and convex, share the
opposite nonzero recession directions `±(0, 1)`, and have a non-closed Minkowski sum
`D₁ + D₂ = {z | 0 < z 0}`. -/
theorem exists_nonClosed_add_of_opposite_recessionCone :
    ∃ (D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ D₁ ∧ IsClosed D₁ ∧ D₁.Nonempty ∧
      Convex ℝ D₂ ∧ IsClosed D₂ ∧ D₂.Nonempty ∧
      v ≠ 0 ∧ v ∈ Set.recessionCone ℝ D₁ ∧ -v ∈ Set.recessionCone ℝ D₂ ∧
      ¬ IsClosed (D₁ + D₂) := by
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 1 ≤ x 0 * x 1}
  let D₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ x 1 ≤ 0}
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hD₁_conv : Convex ℝ D₁ := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    dsimp only [Set.mem_ofPred_eq] at hx0 hx1 hy0 hy1 ⊢
    have hx1_nn : 0 ≤ x 1 := by nlinarith
    have hy1_nn : 0 ≤ y 1 := by nlinarith
    have haxby_pos : 0 < a * x 0 + b * y 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hy0
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx0) (mul_nonneg hb hy0.le)
    have hprod : 1 ≤ (x 0 * x 1) * (y 0 * y 1) := by nlinarith
    have hcross : 2 ≤ x 0 * y 1 + y 0 * x 1 := by
      nlinarith [sq_nonneg (x 0 * y 1 - y 0 * x 1), mul_nonneg hx0.le hy1_nn,
        mul_nonneg hy0.le hx1_nn]
    have hexpand :
        (a * x 0 + b * y 0) * (a * x 1 + b * y 1) =
          a ^ 2 * (x 0 * x 1) + a * b * (x 0 * y 1 + y 0 * x 1) + b ^ 2 * (y 0 * y 1) := by ring
    have hsq : a ^ 2 + 2 * (a * b) + b ^ 2 = 1 := by nlinarith [hab]
    refine ⟨by simpa using haxby_pos, ?_⟩
    change 1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1)
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hD₁_cl : IsClosed D₁ := by
    have heq : D₁ = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 1 ≤ x 0 * x 1} := by
      ext x
      simp only [D₁, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨?_, h1⟩⟩
      exact h0.lt_of_ne' fun h00 ↦ by rw [h00, zero_mul] at h1; norm_num at h1
    rw [heq]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le continuous_const
        ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)))
  have hD₁_ne : D₁.Nonempty := ⟨WithLp.toLp 2 ![1, 1], by simp [D₁]⟩
  have hD₂_conv : Convex ℝ D₂ := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    dsimp only [Set.mem_ofPred_eq] at hx0 hx1 hy0 hy1 ⊢
    refine ⟨by simp [hx0, hy0], ?_⟩
    change a * x 1 + b * y 1 ≤ 0
    nlinarith
  have hD₂_cl : IsClosed D₂ :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hD₂_ne : D₂.Nonempty := ⟨0, by simp [D₂]⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp [v] at h1
  have hv_rec : v ∈ Set.recessionCone ℝ D₁ := by
    rw [Set.mem_recessionCone]
    rintro x ⟨hx0, hx1⟩ t ht
    dsimp only [D₁, Set.mem_ofPred_eq] at hx0 hx1 ⊢
    refine ⟨by simp [v, hx0], ?_⟩
    change 1 ≤ (x 0 + t * 0) * (x 1 + t * 1)
    nlinarith
  have hnv_rec : -v ∈ Set.recessionCone ℝ D₂ := by
    rw [Set.mem_recessionCone]
    rintro x ⟨hx0, hx1⟩ t ht
    dsimp only [D₂, Set.mem_ofPred_eq] at hx0 hx1 ⊢
    refine ⟨by simp [v, hx0], ?_⟩
    change x 1 + t * (-1) ≤ 0
    linarith
  have hsum_eq : D₁ + D₂ = {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} := by
    ext z
    simp only [Set.mem_add, Set.mem_ofPred_eq, D₁, D₂]
    refine ⟨fun ⟨x, ⟨hx0, _⟩, y, ⟨hy0, _⟩, hxy⟩ ↦ ?_, fun hz0 ↦ ?_⟩
    · rw [← hxy]; simp [hx0, hy0]
    · set x₁ : ℝ := max (z 1) (z 0)⁻¹
      have hx₁_le : z 1 - x₁ ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
      refine ⟨WithLp.toLp 2 ![z 0, x₁], ⟨by simp [hz0], ?_⟩,
        WithLp.toLp 2 ![0, z 1 - x₁], ⟨by simp, by simpa using hx₁_le⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (1 : ℝ) = z 0 * (z 0)⁻¹ := (mul_inv_cancel₀ hz0.ne').symm
          _ ≤ z 0 * x₁ := mul_le_mul_of_nonneg_left (le_max_right _ _) hz0.le
      · ext i
        fin_cases i <;> simp
  have hnot_cl : ¬ IsClosed (D₁ + D₂) := by
    rw [hsum_eq]
    intro hcl
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![((n : ℝ) + 1)⁻¹, 0]
    have hseq_mem : ∀ n : ℕ, seq n ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} := fun n ↦ by
      dsimp only [seq, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero]
      positivity
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpi : Tendsto (fun n : ℕ ↦ (![((n : ℝ) + 1)⁻¹, (0 : ℝ)] : Fin 2 → ℝ)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact hinv
      · exact tendsto_const_nhds
    have hcont : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have hcomp := (hcont.tendsto 0).comp hpi
      simpa [seq, Function.comp_def] using hcomp
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} :=
      hcl.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)
    simp at h0_mem
  exact ⟨D₁, D₂, v, hD₁_conv, hD₁_cl, hD₁_ne, hD₂_conv, hD₂_cl, hD₂_ne,
    hv_ne, hv_rec, hnv_rec, hnot_cl⟩

end PlanarWitnesses

end Convex
