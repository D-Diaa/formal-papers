/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Equivariant Barycentric Subdivision and Covering Maps of Free Simplicial Quotients

Bridges simplicial group actions (`IsSimplicialAction`, `IsFreeSimplicialAction`), barycentric
subdivision homeomorphisms, topological freeness (`IsFreeAction`), and covering projections
(`IsQuotientCoveringMap`, `IsCoveringMap`) on geometric realizations. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `AbstractSimplicialComplex.barycentricSubdivisionEquivariantHomeomorph`: bundled `G`-equivariant
  homeomorphism `|K.barycentricSubdivision| ≃ₜ_G |K|`.
- `AbstractSimplicialComplex.quotientProjRealizationMap`: canonical `G`-invariant continuous map
  `|K| → |K.quotient G|` induced by the orbit projection on vertices.

## Main results

- `faceBarycenter_smul`, `barycentricSubdivisionLinearMap_mapDomain_smul`,
  `barycentricSubdivisionRealizationMap_smul`, `barycentricSubdivisionRealizationHomeomorph_smul`,
  `barycentricSubdivisionRealizationHomeomorph_symm_smul`: `G`-equivariance of face barycenters
  and of the barycentric subdivision homeomorphism.
- `quotientProjRealizationMap_surjective`, `isQuotientMap_quotientProjRealizationMap`: surjectivity
  and the topological quotient-map property of `|K| → |K.quotient G|` for every group action.
- `IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap`,
  `IsFreeSimplicialAction.isCoveringMap_quotientProjRealizationMap`,
  `IsFreeSimplicialAction.isFreeAction_realization`: under a free simplicial action,
  `|K| → |K.quotient G|` is a `G`-quotient covering map (hence a covering map) and the induced
  action on `|K|` is free.
- `IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization`,
  `IsSimplicialAction.isFreeAction_barycentricSubdivision_iff`,
  `IsSimplicialAction.isFreeSimplicialAction_sd2_of_isFreeAction_realization`,
  `IsSimplicialAction.isQuotientCoveringMap_sd2_of_isFreeAction_realization`: freeness on `|K|`
  forces trivial simplex stabilizers, passes across barycentric subdivision, and promotes to a
  free simplicial action and covering projection on `sd² K`.

## References

- Glen E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer, 1993,
  doi:10.1007/978-1-4757-6848-0.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
- Edwin H. Spanier, *Algebraic Topology*, Springer, 1981, doi:10.1007/978-1-4684-9322-1.
- Rudolf Fritsch and Renzo Piccinini, *Cellular Structures in Topology*, Cambridge Studies in
  Advanced Mathematics 19, Cambridge University Press, 1990, doi:10.1017/cbo9780511983948.
-/

public section

open Finset Set TauCeti TauCeti.SetLike Topology

namespace AbstractSimplicialComplex

/-! ### 1. Equivariant Barycenters and Subdivision Homeomorphisms -/

section EquivariantSubdivision

variable {V : Type*}

/-- The barycenter of any face `σ ∈ K` lies in the geometric realization space of `K`. -/
theorem faceBarycenter_mem_realization (K : AbstractSimplicialComplex V) {σ : Finset V}
    (hσ : σ ∈ K) : K.faceBarycenter ⟨σ, hσ⟩ ∈ (K.standardGeometricComplex).space :=
  mem_realization_iff.mpr ⟨σ, hσ, K.faceBarycenter_mem ⟨σ, hσ⟩⟩

/-- Coordinate description of `faceMulAction`: `g • σ` maps the vertices of `σ` by `g • ·`. -/
@[simp]
theorem faceMulAction_smul_val (K : AbstractSimplicialComplex V) {G : Type*} [Group G]
    [MulAction G V] [K.IsSimplicialAction G] (g : G) (σ : Face K) :
    let _ := K.faceMulAction G
    (g • σ).1 = σ.1.map ⟨(g • ·), MulAction.injective g⟩ := rfl

/-- Coordinate description of `realizationMulAction`: `g • x` pushes barycentric coordinates
forward along `g • ·`. -/
@[simp]
theorem realizationMulAction_smul_val (K : AbstractSimplicialComplex V) {G : Type*} [Group G]
    [MulAction G V] [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    let _ := K.realizationMulAction G
    (g • x : K.Realization).1 = Finsupp.mapDomain (g • ·) x.1 := by
  let _ := Classical.decEq V
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (K.smulSimplicialMap g) x

/-- Face barycenters are equivariant under a simplicial group action:
`faceBarycenter K (g • σ) = Finsupp.mapDomain (g • ·) (faceBarycenter K σ)`. -/
theorem faceBarycenter_smul (K : AbstractSimplicialComplex V) {G : Type*} [Group G]
    [MulAction G V] [K.IsSimplicialAction G] (g : G) (σ : Face K) :
    let _ := K.faceMulAction G
    K.faceBarycenter (g • σ) = Finsupp.mapDomain (g • ·) (K.faceBarycenter σ) := by
  intro _; ext v
  have heq : (fun u : V ↦ g • u) = (MulAction.toPerm g : V → V) := rfl
  have hperm : (MulAction.toPerm g).symm v = g⁻¹ • v := rfl
  rw [heq, Finsupp.mapDomain_equiv_apply, faceBarycenter_apply, faceBarycenter_apply, hperm]
  have hmem : v ∈ (g • σ).1 ↔ g⁻¹ • v ∈ σ.1 := by
    rw [faceMulAction_smul_val, Finset.mem_map]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ by simpa [← huv] using hu,
      fun hv ↦ ⟨g⁻¹ • v, hv, smul_inv_smul g v⟩⟩
  have hcard : (g • σ).1.card = σ.1.card := by rw [faceMulAction_smul_val, Finset.card_map]
  by_cases h₁ : v ∈ (g • σ).1
  · have h₂ : g⁻¹ • v ∈ σ.1 := hmem.mp h₁; simp only [h₁, h₂, ↓reduceIte, hcard]
  · have h₂ : g⁻¹ • v ∉ σ.1 := mt hmem.mpr h₁; simp only [h₁, h₂, ↓reduceIte]

/-- The barycentric-subdivision linear map intertwines the induced pushforward on face chains with
the vertex pushforward on coordinate vectors. -/
theorem barycentricSubdivisionLinearMap_mapDomain_smul (K : AbstractSimplicialComplex V)
    {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G] (g : G) (a : Face K →₀ ℝ) :
    let _ := K.faceMulAction G
    K.barycentricSubdivisionLinearMap (Finsupp.mapDomain (g • ·) a) =
      Finsupp.mapDomain (g • ·) (K.barycentricSubdivisionLinearMap a) := by
  intro _
  rw [barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_mapDomain_index
      (fun σ ↦ zero_smul ℝ (K.faceBarycenter σ)) (fun _ _ _ ↦ add_smul _ _ _),
    Finsupp.sum, Finsupp.sum]
  change (∑ σ ∈ a.support, a σ • K.faceBarycenter (g • σ)) =
    (Finsupp.lmapDomain ℝ ℝ (g • ·)) (∑ σ ∈ a.support, a σ • K.faceBarycenter σ)
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [faceBarycenter_smul K g σ, map_smul]; rfl

/-- The canonical barycentric-subdivision realization map `|sd K| → |K|` is `G`-equivariant. -/
theorem barycentricSubdivisionRealizationMap_smul (K : AbstractSimplicialComplex V)
    {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G]
    (g : G) (x : K.barycentricSubdivision.Realization) :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.realizationMulAction G
    let _ := K.realizationMulAction G
    K.barycentricSubdivisionRealizationMap (g • x) =
      g • K.barycentricSubdivisionRealizationMap x := by
  intro _ _ _ _; apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_val,
    realizationMulAction_smul_val K.barycentricSubdivision g x,
    barycentricSubdivisionLinearMap_mapDomain_smul,
    realizationMulAction_smul_val K g, barycentricSubdivisionRealizationMap_val]

/-- The canonical barycentric-subdivision homeomorphism `|sd K| ≃ₜ |K|` is `G`-equivariant. -/
theorem barycentricSubdivisionRealizationHomeomorph_smul (K : AbstractSimplicialComplex V)
    {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G]
    (g : G) (x : K.barycentricSubdivision.Realization) :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.realizationMulAction G
    let _ := K.realizationMulAction G
    K.barycentricSubdivisionRealizationHomeomorph (g • x) =
      g • K.barycentricSubdivisionRealizationHomeomorph x := by
  intro _ _ _ _; simp only [barycentricSubdivisionRealizationHomeomorph_apply]
  exact K.barycentricSubdivisionRealizationMap_smul g x

/-- The inverse barycentric-subdivision homeomorphism `|K| ≃ₜ |sd K|` is `G`-equivariant. -/
theorem barycentricSubdivisionRealizationHomeomorph_symm_smul (K : AbstractSimplicialComplex V)
    {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G]
    (g : G) (y : K.Realization) :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.realizationMulAction G
    let _ := K.realizationMulAction G
    K.barycentricSubdivisionRealizationHomeomorph.symm (g • y) =
      g • K.barycentricSubdivisionRealizationHomeomorph.symm y := by
  intro _ _ _ _; apply K.barycentricSubdivisionRealizationHomeomorph.injective
  rw [Homeomorph.apply_symm_apply, K.barycentricSubdivisionRealizationHomeomorph_smul g
    (K.barycentricSubdivisionRealizationHomeomorph.symm y), Homeomorph.apply_symm_apply]

/-- Bundled `G`-equivariant homeomorphism `|K.barycentricSubdivision| ≃ₜ_G |K|`. -/
@[expose]
noncomputable def barycentricSubdivisionEquivariantHomeomorph (K : AbstractSimplicialComplex V)
    (G : Type*) [Group G] [MulAction G V] [K.IsSimplicialAction G] :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.realizationMulAction G
    let _ := K.realizationMulAction G
    EquivariantHomeomorph G K.barycentricSubdivision.Realization K.Realization :=
  let _ := K.faceMulAction G
  have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
  let _ := K.barycentricSubdivision.realizationMulAction G
  let _ := K.realizationMulAction G
  { toHomeomorph := K.barycentricSubdivisionRealizationHomeomorph
    map_smul' := K.barycentricSubdivisionRealizationHomeomorph_smul }

end EquivariantSubdivision

/-! ### 2. Quotient Realization Projection and Quotient-Map Property -/

section QuotientProjection

variable {V : Type*}

/-- Canonical continuous map `|K| → |K.quotient G|` induced by `K → K.quotient G`. -/
@[expose]
noncomputable def quotientProjRealizationMap (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] : C(K.Realization, (K.quotient G).Realization) :=
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  (K.quotientProjSimplicialMap G).realizationMap

/-- Definitional unfolding of `AbstractSimplicialComplex.quotientProjRealizationMap`. -/
lemma quotientProjRealizationMap_def (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] :
    K.quotientProjRealizationMap G =
      let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
      (K.quotientProjSimplicialMap G).realizationMap := rfl

/-- Barycentric coordinates of `quotientProjRealizationMap` push forward along `orbitQuotMk G`. -/
@[simp]
theorem quotientProjRealizationMap_val (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] (x : K.Realization) :
    (K.quotientProjRealizationMap G x : MulAction.orbitRel.Quotient G V →₀ ℝ) =
      Finsupp.mapDomain (orbitQuotMk G) x.1 := by
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (K.quotientProjSimplicialMap G) x

/-- Explicit formula for `quotientProjRealizationMap` in terms of `quotientProjSimplicialMap`. -/
theorem quotientProjRealizationMap_apply (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] (x : K.Realization) :
    K.quotientProjRealizationMap G x =
      (let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
      (K.quotientProjSimplicialMap G).realizationMap x) := rfl

/-- On vertices, `quotientProjRealizationMap` maps `vertex K v` to
`vertex (K.quotient G) (orbitQuotMk G v)`. -/
@[simp]
theorem quotientProjRealizationMap_vertex (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] (v : V) :
    K.quotientProjRealizationMap G (vertex K v) = vertex (K.quotient G) (orbitQuotMk G v) := by
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex
    (K.quotientProjSimplicialMap G) v

/-- Under a simplicial `G`-action, `quotientProjRealizationMap` is `G`-invariant. -/
@[simp]
theorem quotientProjRealizationMap_smul (K : AbstractSimplicialComplex V) {G : Type*}
    [Group G] [MulAction G V] [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    let _ := K.realizationMulAction G
    K.quotientProjRealizationMap G (g • x) = K.quotientProjRealizationMap G x := by
  intro _; apply Subtype.ext
  rw [quotientProjRealizationMap_val, realizationMulAction_smul_val K g x, ← Finsupp.mapDomain_comp]
  have hcomp : orbitQuotMk G ∘ (fun v : V ↦ g • v) = orbitQuotMk G :=
    funext fun v ↦ Quotient.sound ⟨g, rfl⟩
  rw [hcomp, quotientProjRealizationMap_val]

private lemma surjective_standardSimplex_map {α β : Type*} [DecidableEq β] {σ : Finset α}
    (f : α → β) :
    Function.Surjective (fun x : StandardSimplex σ ↦ StandardSimplex.map x f) := by
  classical
  intro y
  have hsupp_ne : y.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hy ↦ by
    have hsum := StandardSimplex.sum_eq_one y; rw [hy] at hsum; simp at hsum
  obtain ⟨b₀, hb₀⟩ := hsupp_ne
  obtain ⟨a₀, _, _⟩ := Finset.mem_image.mp (StandardSimplex.support_subset y hb₀)
  let inv : β → α := fun b ↦
    if h : b ∈ σ.image f then (Finset.mem_image.mp h).choose else a₀
  have hinv_mem : ∀ {b : β}, b ∈ σ.image f → inv b ∈ σ := fun {b} hb ↦ by
    simp only [inv, hb, ↓reduceDIte]; exact (Finset.mem_image.mp hb).choose_spec.1
  have hinv_eq : ∀ {b : β}, b ∈ σ.image f → f (inv b) = b := fun {b} hb ↦ by
    simp only [inv, hb, ↓reduceDIte]; exact (Finset.mem_image.mp hb).choose_spec.2
  let x₀ : α →₀ ℝ := Finsupp.mapDomain inv y.1
  have hx₀ : x₀ ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun a ↦ Finsupp.mapDomain_nonneg (StandardSimplex.nonneg y) a, ?_, ?_⟩
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      exact StandardSimplex.sum_eq_one y
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
      exact hinv_mem (StandardSimplex.support_subset y hb)
  refine ⟨⟨x₀, hx₀⟩, Subtype.ext ?_⟩
  rw [StandardSimplex.map_val, ← Finsupp.mapDomain_comp]
  have hsum_eq : (y.1.sum fun b r ↦ Finsupp.single ((f ∘ inv) b) r) =
      (y.1.sum fun b r ↦ Finsupp.single b r) := Finsupp.sum_congr fun b hb ↦ by
    simp only [Function.comp_apply, hinv_eq (StandardSimplex.support_subset y hb)]
  change (y.1.sum fun b r ↦ Finsupp.single ((f ∘ inv) b) r) = y.1
  rw [hsum_eq]; exact y.1.sum_single

/-- The quotient projection `quotientProjRealizationMap K G : |K| → |K / G|` is surjective for
every group action. -/
theorem quotientProjRealizationMap_surjective (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] : Function.Surjective (K.quotientProjRealizationMap G) := by
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  intro y
  obtain ⟨σ, hσ, hs⟩ := mem_quotient_iff_image.mp (support_mem (K.quotient G) y)
  have hy_mem : y.1 ∈ convexHull ℝ ((σ.image (orbitQuotMk G)).image
      (fun q ↦ Finsupp.single q (1 : ℝ)) : Set (MulAction.orbitRel.Quotient G V →₀ ℝ)) := by
    rw [hs]; simpa only [carrier_val] using mem_convexHull_carrier (K.quotient G) y
  obtain ⟨x, hx⟩ := surjective_standardSimplex_map (orbitQuotMk G) ⟨y.1, hy_mem⟩
  refine ⟨faceInclusion K ⟨σ, hσ⟩ x, Subtype.ext ?_⟩
  rw [quotientProjRealizationMap_val, faceInclusion_val, ← StandardSimplex.map_val]
  exact congrArg Subtype.val hx

/-- The quotient projection `quotientProjRealizationMap K G : |K| → |K / G|` is a topological
quotient map for every group action. -/
theorem isQuotientMap_quotientProjRealizationMap (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] : IsQuotientMap (K.quotientProjRealizationMap G) := by
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  rw [isQuotientMap_iff_isClosed]
  refine ⟨K.quotientProjRealizationMap_surjective G, fun A ↦
    ⟨fun hA ↦ hA.preimage (K.quotientProjRealizationMap G).continuous, fun hA ↦ ?_⟩⟩
  rw [isClosed_iff_faceInclusion]; intro s
  obtain ⟨σ, hσ, hs⟩ := mem_quotient_iff_image.mp s.2
  let s' : Face (K.quotient G) := ⟨σ.image (orbitQuotMk G), mem_quotient_iff_image.mpr ⟨σ, hσ, rfl⟩⟩
  rw [show s = s' from Subtype.ext hs.symm]
  let φ : StandardSimplex σ → StandardSimplex s'.1 := fun x ↦ StandardSimplex.map x (orbitQuotMk G)
  have hcomm : K.quotientProjRealizationMap G ∘ faceInclusion K ⟨σ, hσ⟩ =
      faceInclusion (K.quotient G) s' ∘ φ := funext fun x ↦ Subtype.ext <| by
    simp only [Function.comp_apply, quotientProjRealizationMap_val, faceInclusion_val,
      StandardSimplex.map_val, φ]
  have hpre : IsClosed (φ ⁻¹' (faceInclusion (K.quotient G) s' ⁻¹' A)) := by
    rw [Set.preimage_preimage]
    have hpre_eq : (fun x ↦ faceInclusion (K.quotient G) s' (φ x)) ⁻¹' A =
        faceInclusion K ⟨σ, hσ⟩ ⁻¹' (K.quotientProjRealizationMap G ⁻¹' A) := by
      rw [Set.preimage_preimage]; congr 1; funext x; exact (congrFun hcomm x).symm
    rw [hpre_eq]; exact hA.preimage (continuous_faceInclusion K ⟨σ, hσ⟩)
  rw [← Set.image_preimage_eq (faceInclusion (K.quotient G) s' ⁻¹' A)
    (surjective_standardSimplex_map (orbitQuotMk G))]
  exact (StandardSimplex.continuous_map (orbitQuotMk G)).isClosedMap _ hpre

end QuotientProjection

/-! ### 3. Quotient Covering Maps and Equivalence with Free Realization Actions -/

section CoveringAndFreeness

variable {V : Type*}

private lemma quotientProjRealizationMap_eq_iff_mem_orbit (K : AbstractSimplicialComplex V)
    (G : Type*) [Group G] [MulAction G V] [K.IsFreeSimplicialAction G]
    (x y : K.Realization) :
    let _ := K.realizationMulAction G
    K.quotientProjRealizationMap G x = K.quotientProjRealizationMap G y ↔
      x ∈ MulAction.orbit G y := by
  intro _
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  constructor
  · intro hxy
    have hmap : Finsupp.mapDomain (orbitQuotMk G) x.1 = Finsupp.mapDomain (orbitQuotMk G) y.1 :=
      by simpa only [quotientProjRealizationMap_val] using congrArg Subtype.val hxy
    have hsupp_eq : x.1.support.image (orbitQuotMk G) = y.1.support.image (orbitQuotMk G) := by
      rw [← Finsupp.support_mapDomain_of_nonneg (fun v ↦ Realization.nonneg K x v),
        ← Finsupp.support_mapDomain_of_nonneg (fun v ↦ Realization.nonneg K y v), hmap]
    have himg : (Quotient.mk (MulAction.orbitRel G V) '' (y.1.support : Set V)) =
        (Quotient.mk (MulAction.orbitRel G V) '' (x.1.support : Set V)) := by
      rw [← Finset.coe_image, ← Finset.coe_image, Finset.coe_inj]; exact hsupp_eq.symm
    obtain ⟨g, hg⟩ := IsFreeSimplicialAction.exists_smul_eq_of_image_mk_eq
      (support_mem K y) (support_mem K x) himg
    refine ⟨g, Subtype.ext ?_⟩
    have hgy_supp : (g • y).1.support = x.1.support := by
      rw [realizationMulAction_smul_val K g y,
        ← Function.Embedding.coeFn_mk (g • ·) (MulAction.injective g),
        Finsupp.support_mapDomain_embedding, ← hg]
    have hgy_map : Finsupp.mapDomain (orbitQuotMk G) (g • y).1 =
        Finsupp.mapDomain (orbitQuotMk G) x.1 := by
      have hsm := congrArg Subtype.val (K.quotientProjRealizationMap_smul g y)
      rw [quotientProjRealizationMap_val, quotientProjRealizationMap_val] at hsm
      exact hsm.trans hmap.symm
    exact Finsupp.mapDomain_injOn (x.1.support : Set V)
      (IsFreeSimplicialAction.injOn_quotient_mk (G := G) (support_mem K x))
      (show ((g • y : K.Realization).1.support : Set V) ⊆ x.1.support from by rw [hgy_supp])
      Set.Subset.rfl hgy_map
  · rintro ⟨g, rfl⟩
    exact K.quotientProjRealizationMap_smul g y

private lemma exists_disjoint_nhds_realization (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (x : K.Realization) :
    let _ := K.realizationMulAction G
    ∃ U ∈ 𝓝 x, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  intro _
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  let U : Set K.Realization := {z : K.Realization | 0 < z.1 v}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_apply v).comp (continuous_realization_coe K))
  refine ⟨U, hU_open.mem_nhds (Realization.pos_of_mem_support K x hv),
    fun g ⟨w, ⟨z, hzU, hgz⟩, hwU⟩ ↦ ?_⟩
  rw [← hgz] at hwU
  have hv_supp : v ∈ z.1.support := Finsupp.mem_support_iff.mpr (ne_of_gt hzU)
  have hgv_supp : g⁻¹ • v ∈ z.1.support := by
    have hpos : 0 < (g • z).1 v := hwU
    have heq : (g • z).1 v = z.1 (g⁻¹ • v) := by
      have hperm : (fun u : V ↦ g • u) = (MulAction.toPerm g : V → V) := rfl
      rw [realizationMulAction_smul_val K g z, hperm, Finsupp.mapDomain_equiv_apply]; rfl
    rw [heq] at hpos; exact Finsupp.mem_support_iff.mpr (ne_of_gt hpos)
  exact inv_eq_one.mp
    (IsFreeSimplicialAction.eq_one_of_smul_mem g⁻¹ (support_mem K z) v hv_supp hgv_supp)

/-- **Quotient Covering Map Theorem**: under a free simplicial action of `G` on `K`, the canonical
realization projection `|K| → |K.quotient G|` is a `G`-quotient covering map. -/
theorem IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap
    (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
    [K.IsFreeSimplicialAction G] :
    let _ := K.realizationMulAction G
    IsQuotientCoveringMap (K.quotientProjRealizationMap G) G := by
  intro _
  have _ := K.continuousConstSMul_realization G
  exact
    { toIsQuotientMap := K.isQuotientMap_quotientProjRealizationMap G
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := fun {x y} ↦
        quotientProjRealizationMap_eq_iff_mem_orbit K G x y
      disjoint := fun x ↦ exists_disjoint_nhds_realization K G x }

/-- Under a free simplicial action of `G` on `K`, the quotient projection
`quotientProjRealizationMap K G : |K| → |K / G|` is a topological covering map. -/
theorem IsFreeSimplicialAction.isCoveringMap_quotientProjRealizationMap
    (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
    [K.IsFreeSimplicialAction G] : IsCoveringMap (K.quotientProjRealizationMap G) :=
  let _ := K.realizationMulAction G
  (IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap K G).isCoveringMap

/-- Every free simplicial action induces a free action on the geometric realization `|K|`. -/
theorem IsFreeSimplicialAction.isFreeAction_realization (K : AbstractSimplicialComplex V)
    (G : Type*) [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] :
    let _ := K.realizationMulAction G
    IsFreeAction G K.Realization := by
  intro _
  have _ :=
    (IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap K G).isCancelSMul
  exact (isFreeAction_iff_isCancelSMul G K.Realization).mpr inferInstance

/-- Explicit stabilizer formulation of `IsFreeSimplicialAction.isFreeAction_realization`:
for every `g : G` and `x : K.Realization`, `g • x = x` implies `g = 1`. -/
theorem IsFreeSimplicialAction.eq_one_of_smul_realization_eq (K : AbstractSimplicialComplex V)
    {G : Type*} [Group G] [MulAction G V] [K.IsFreeSimplicialAction G]
    (g : G) (x : K.Realization) :
    let _ := K.realizationMulAction G
    g • x = x → g = 1 := by
  intro _ h; exact (IsFreeSimplicialAction.isFreeAction_realization K G).eq_one_of_smul_eq h

/-- Conversely, if a simplicial action acts freely on `|K|`, then every simplex of `K` has
trivial stabilizer (tested on the face barycenter `faceBarycenter K σ`). -/
theorem IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization
    {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (g : G) ⦃σ : Finset V⦄ (hσ : σ ∈ K)
    (hmap : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  let _ := K.faceMulAction G; let _ := K.realizationMulAction G
  let τ : Face K := ⟨σ, hσ⟩
  let b : K.Realization := ⟨K.faceBarycenter τ, K.faceBarycenter_mem_realization τ.2⟩
  refine hfree (g := g) (x := b) (Subtype.ext ?_)
  have hgτ : g • τ = τ := Subtype.ext (by simpa only [faceMulAction_smul_val] using hmap)
  rw [realizationMulAction_smul_val K g b]
  exact (K.faceBarycenter_smul g τ).symm.trans (congrArg K.faceBarycenter hgτ)

/-- A simplicial action is free on `|K|` iff it is free on `|K.barycentricSubdivision|`. -/
theorem IsSimplicialAction.isFreeAction_barycentricSubdivision_iff
    (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
    [K.IsSimplicialAction G] :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.realizationMulAction G
    let _ := K.realizationMulAction G
    IsFreeAction G K.barycentricSubdivision.Realization ↔ IsFreeAction G K.Realization := by
  intro _ _ _ _
  exact ⟨fun h ↦ h.of_map_smul K.barycentricSubdivisionRealizationHomeomorph_symm_smul,
    fun h ↦ h.of_map_smul K.barycentricSubdivisionRealizationHomeomorph_smul⟩

/-- If a simplicial `G`-action on `K` acts freely on `|K|`, then the induced action on `sd² K`
is a free simplicial action. -/
theorem IsSimplicialAction.isFreeSimplicialAction_sd2_of_isFreeAction_realization
    {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization) :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.faceMulAction G
    K.barycentricSubdivision.barycentricSubdivision.IsFreeSimplicialAction G := by
  intro _ _ _
  exact IsSimplicialAction.isFreeSimplicialAction_sd2
    (IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization hfree)

/-- Whenever a simplicial `G`-action acts freely on `|K|`, the orbit projection of the double
barycentric subdivision `sd² K` is a `G`-quotient covering map. -/
theorem IsSimplicialAction.isQuotientCoveringMap_sd2_of_isFreeAction_realization
    {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization) :
    let _ := K.faceMulAction G
    have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
    let _ := K.barycentricSubdivision.faceMulAction G
    have _ := IsSimplicialAction.isFreeSimplicialAction_sd2_of_isFreeAction_realization hfree
    let _ := K.barycentricSubdivision.barycentricSubdivision.realizationMulAction G
    IsQuotientCoveringMap
      (K.barycentricSubdivision.barycentricSubdivision.quotientProjRealizationMap G) G := by
  intro _ _ _ _ _
  exact IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap
    K.barycentricSubdivision.barycentricSubdivision G

end CoveringAndFreeness

/-! ### 4. Positive and Sharpness Witnesses -/

section ActionRealizationWitnesses

/-- Positive witness (infinite group): `|⊥| → |⊥ / ℤ|` is a `Multiplicative ℤ`-quotient covering
map under `shiftMulActionInt`. -/
theorem isQuotientCoveringMap_bot_int :
    let _ := shiftMulActionInt
    have _ := isFreeSimplicialAction_bot_int
    let _ := (⊥ : AbstractSimplicialComplex ℤ).realizationMulAction (Multiplicative ℤ)
    IsQuotientCoveringMap
      ((⊥ : AbstractSimplicialComplex ℤ).quotientProjRealizationMap (Multiplicative ℤ))
      (Multiplicative ℤ) := by
  intro _ _ _
  exact IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap _ _

/-- Positive witness (infinite group): `Multiplicative ℤ` acts freely on `|⊥|` over `ℤ`. -/
theorem isFreeAction_realization_bot_int :
    let _ := shiftMulActionInt
    have _ := isFreeSimplicialAction_bot_int
    let _ := (⊥ : AbstractSimplicialComplex ℤ).realizationMulAction (Multiplicative ℤ)
    IsFreeAction (Multiplicative ℤ) (⊥ : AbstractSimplicialComplex ℤ).Realization := by
  intro _ _ _; exact IsFreeSimplicialAction.isFreeAction_realization _ _

/-- Positive witness (finite group): `Equiv.Perm (Fin 2)` acts freely and simplicially on
`⊥ : AbstractSimplicialComplex (Fin 2)`. -/
theorem isFreeSimplicialAction_bot_perm_fin2 :
    (⊥ : AbstractSimplicialComplex (Fin 2)).IsFreeSimplicialAction (Equiv.Perm (Fin 2)) := by
  rw [isFreeSimplicialAction_iff]
  refine ⟨⟨fun g σ hσ ↦ ?_⟩, fun g σ hσ u hu hgu ↦ ?_, fun σ τ hσ hτ _ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨g • v, by simp⟩
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    rw [Finset.mem_singleton.mp hu] at hgu
    have hgv : g v = v := Finset.mem_singleton.mp hgu
    ext i; fin_cases v <;> fin_cases i <;> revert hgv <;> revert g <;> decide
  · obtain ⟨u, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hτ
    refine ⟨Equiv.swap u v, ?_⟩; ext w; simp [Equiv.Perm.smul_def, eq_comm]

/-- Positive witness (finite group): the `Equiv.Perm (Fin 2)`-quotient projection on `|⊥|` over
`Fin 2` is a `2`-sheeted quotient covering map. -/
theorem isQuotientCoveringMap_bot_perm_fin2 :
    have _ := isFreeSimplicialAction_bot_perm_fin2
    let _ := (⊥ : AbstractSimplicialComplex (Fin 2)).realizationMulAction (Equiv.Perm (Fin 2))
    IsQuotientCoveringMap
      ((⊥ : AbstractSimplicialComplex (Fin 2)).quotientProjRealizationMap (Equiv.Perm (Fin 2)))
      (Equiv.Perm (Fin 2)) := by
  intro _ _; exact IsFreeSimplicialAction.isQuotientCoveringMap_quotientProjRealizationMap _ _

/-- Sharpness witness: `Equiv.Perm (Fin 2)` acts freely on `Fin 2` and simplicially on
`⊤ : AbstractSimplicialComplex (Fin 2)`, yet does not act freely on `|⊤|`. -/
theorem not_isFreeAction_realization_top_perm_fin2 :
    have _ := isSimplicialAction_top_perm_fin2
    let _ := (⊤ : AbstractSimplicialComplex (Fin 2)).realizationMulAction (Equiv.Perm (Fin 2))
    ¬ IsFreeAction (Equiv.Perm (Fin 2)) (⊤ : AbstractSimplicialComplex (Fin 2)).Realization := by
  intro _ _ hfree
  have hmem : ({0, 1} : Finset (Fin 2)) ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) :=
    Finset.insert_nonempty (0 : Fin 2) {1}
  have hmap : ({0, 1} : Finset (Fin 2)).map
      ⟨(Equiv.swap (0 : Fin 2) 1 • ·), MulAction.injective _⟩ = {0, 1} := by
    ext x; fin_cases x <;> decide
  have h1 := IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization
    hfree (Equiv.swap (0 : Fin 2) 1) hmem hmap
  exact absurd (congrArg (· (0 : Fin 2)) h1) (by decide)

/-- Sharpness witness: on `⊤ : AbstractSimplicialComplex (Fin 2)`, `quotientProjRealizationMap`
is a quotient map yet fails to be a quotient covering map. -/
theorem not_isQuotientCoveringMap_top_perm_fin2 :
    have _ := isSimplicialAction_top_perm_fin2
    let _ := (⊤ : AbstractSimplicialComplex (Fin 2)).realizationMulAction (Equiv.Perm (Fin 2))
    ¬ IsQuotientCoveringMap
        ((⊤ : AbstractSimplicialComplex (Fin 2)).quotientProjRealizationMap (Equiv.Perm (Fin 2)))
        (Equiv.Perm (Fin 2)) := by
  intro _ _ hcov
  have _ := hcov.isCancelSMul
  exact not_isFreeAction_realization_top_perm_fin2
    ((isFreeAction_iff_isCancelSMul (Equiv.Perm (Fin 2))
      (⊤ : AbstractSimplicialComplex (Fin 2)).Realization).mpr inferInstance)

end ActionRealizationWitnesses

end AbstractSimplicialComplex
