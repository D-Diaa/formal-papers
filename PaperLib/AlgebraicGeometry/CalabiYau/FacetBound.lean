/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

/-!
# Nill's Facet Bound Conjecture for Reflexive Polytopes

This module formalizes, under standard Lean axioms, Benjamin Nill's open facet-count conjecture for
reflexive lattice polytopes (`RiemannHypothesis` pattern), together with polar vertex--facet count
duality, unconditional verifications in dimensions `0, 1` and across canonical mirror families,
conditional face-count bounds, and non-reflexive sharpness witnesses.

## Main definitions

- `AlgebraicGeometry.NillFacetConjectureFor`, `AlgebraicGeometry.NillFacetConjectureAt`,
  `AlgebraicGeometry.NillFacetConjecture`: object-wise, fixed-dimension, and global formulations of
  Nill's `6 ^ (d / 2)` facet-count conjecture for reflexive polytopes.
- `AlgebraicGeometry.octVert`, `AlgebraicGeometry.octagonVertices`,
  `AlgebraicGeometry.octagonPolytope`: explicit origin-interior non-reflexive lattice octagon in
  `EuclideanSpace ℝ (Fin 2)` with at least `8` facets.

## Main results

- `AlgebraicGeometry.IsLatticePolytope.isPolytope`,
  `AlgebraicGeometry.IsReflexivePolytope.isPolytope`,
  `AlgebraicGeometry.IsReflexivePolytope.affineDim_eq`,
  `AlgebraicGeometry.IsReflexivePolytope.card_facets_eq_faceCount`,
  `AlgebraicGeometry.card_facets_image_affineEquiv`,
  `AlgebraicGeometry.card_facets_image_linearIsometryEquiv`,
  `AlgebraicGeometry.IsReflexivePolytope.card_facets_eq_card_extremePoints_batyrevPolar`:
  full-dimensionality, `(d - 1)`-face correspondence, affine/isometric invariance, and polar
  vertex--facet count duality `N_fac(P) = |ext(P^\circ)|`.
- `AlgebraicGeometry.nillFacetConjectureFor_iff_faceCount`,
  `AlgebraicGeometry.batyrevPolar_image_linearIsometryEquiv`,
  `AlgebraicGeometry.isLatticePolytope_image_linearIsometryEquiv`,
  `AlgebraicGeometry.isReflexivePolytope_image_linearIsometryEquiv`,
  `AlgebraicGeometry.nillFacetConjectureFor_congr_linearIsometryEquiv`,
  `AlgebraicGeometry.nillFacetConjectureFor_neg`,
  `AlgebraicGeometry.NillFacetConjectureAt.bound_faceCount`,
  `AlgebraicGeometry.NillFacetConjecture.bound_faceCount`: lattice-isometry transport and
  conditional `(d - 1)`-face count bounds.
- `AlgebraicGeometry.nillFacetConjectureAt_zero`,
  `AlgebraicGeometry.IsReflexivePolytope.eq_hypercubePolytope_one`,
  `AlgebraicGeometry.nillFacetConjectureAt_one`,
  `AlgebraicGeometry.card_extremePoints_hypercubePolytope`,
  `AlgebraicGeometry.card_extremePoints_crossPolytope`,
  `AlgebraicGeometry.card_extremePoints_mirrorSimplexPolytope`,
  `AlgebraicGeometry.card_facets_hypercubePolytope`,
  `AlgebraicGeometry.nillFacetConjectureFor_hypercubePolytope`,
  `AlgebraicGeometry.card_facets_crossPolytope`,
  `AlgebraicGeometry.nillFacetConjectureFor_crossPolytope`,
  `AlgebraicGeometry.card_facets_fermatSimplexPolytope`,
  `AlgebraicGeometry.nillFacetConjectureFor_fermatSimplexPolytope`: unconditional `d = 0, 1` base
  cases (including classification `P = [-1, 1]` for `d = 1`) and exact extreme-point/facet counts
  across hypercube, cross-polytope, and Fermat/mirror simplex families.
- `AlgebraicGeometry.nillFacetConjectureFor_asymmetricIntervalPolytope`,
  `AlgebraicGeometry.two_smul_hypercubePolytope_isLatticePolytope`,
  `AlgebraicGeometry.zero_mem_interior_two_smul_hypercubePolytope`,
  `AlgebraicGeometry.not_isReflexivePolytope_two_smul_hypercubePolytope_two`,
  `AlgebraicGeometry.isLatticePolytope_octagonPolytope`,
  `AlgebraicGeometry.zero_mem_interior_octagonPolytope`,
  `AlgebraicGeometry.not_isReflexivePolytope_octagonPolytope`,
  `AlgebraicGeometry.eight_le_card_facets_octagonPolytope`: non-reflexive origin-interior lattice
  polytopes demonstrating sharpness of reflexivity.

## References

- B. Nill, "Gorenstein toric Fano varieties", *Manuscripta Math.* **116** (2005), 183–210,
  `doi:10.1007/s00229-004-0532-3`.
- V. V. Batyrev, "Dual polyhedra and mirror symmetry for Calabi–Yau hypersurfaces in toric
  varieties", *J. Algebraic Geom.* **3** (1994), 493–535, `arXiv:alg-geom/9310003`.
- M. Kreuzer and H. Skarke, "Complete classification of reflexive polyhedra in four dimensions",
  *Adv. Theor. Math. Phys.* **4** (2000), 1209–1230, `doi:10.4310/atmp.2000.v4.n6.a2`.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  124, American Mathematical Society, 2011, `doi:10.1090/gsm/124`, ISBN `978-0-8218-4819-7`.
- W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, `doi:10.1515/9781400882526`, ISBN `978-0-691-00049-7`.
-/

public section

open Set
open scoped Pointwise Topology

namespace AlgebraicGeometry

/-! ### 1. Polytope facet counts, polar duality, and transport -/

section FacetBridge

/-- Every lattice polytope in `EuclideanSpace ℝ (Fin n)` is a convex polytope. -/
theorem IsLatticePolytope.isPolytope {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : Convex.IsPolytope P := by
  classical
  obtain ⟨S, rfl⟩ := isLatticePolytope_iff.mp hP
  exact ⟨S.image (intToEuclidean n), by rw [Finset.coe_image, latticePolytope_def]⟩

/-- Every reflexive polytope in `EuclideanSpace ℝ (Fin n)` is a convex polytope. -/
theorem IsReflexivePolytope.isPolytope {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : Convex.IsPolytope P := hP.isLatticePolytope.isPolytope

/-- Every reflexive polytope in `EuclideanSpace ℝ (Fin d)` has full affine dimension `d`. -/
theorem IsReflexivePolytope.affineDim_eq {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsReflexivePolytope P) : Convex.affineDim P = d := by
  have htop : affineSpan ℝ P = ⊤ := eq_top_iff.mpr
    ((isOpen_interior.affineSpan_eq_top ⟨0, hP.zero_mem_interior⟩).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  rw [Convex.affineDim_def, ← direction_affineSpan, htop, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace_fin]

/-- For `1 ≤ d`, the facet count of a reflexive polytope `P ⊆ EuclideanSpace ℝ (Fin d)` equals
its `(d - 1)`-face count `Convex.faceCount P (d - 1)`. -/
theorem IsReflexivePolytope.card_facets_eq_faceCount {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsReflexivePolytope P) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F} =
      Convex.faceCount P (d - 1) := by
  have hdim : Convex.affineDim P = d := hP.affineDim_eq
  rw [Convex.faceCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ by
    rw [Convex.isFacet_iff_isKFace_sub_one (by omega), hdim])

private lemma card_facets_congr_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃ F)
    {P : Set E} (he : ∀ H : Set E, Convex.IsFacet (e '' P) (e '' H) ↔ Convex.IsFacet P H) :
    Nat.card {G : Set F // Convex.IsFacet (e '' P) G} =
      Nat.card {H : Set E // Convex.IsFacet P H} :=
  Nat.card_congr
    { toFun := fun ⟨G, hG⟩ ↦ ⟨e.symm '' G, (he (e.symm '' G)).mp (by
        rwa [← Set.image_comp, e.self_comp_symm, Set.image_id])⟩
      invFun := fun ⟨H, hH⟩ ↦ ⟨e '' H, (he H).mpr hH⟩
      left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (by
        change e '' (e.symm '' G) = G; rw [← Set.image_comp, e.self_comp_symm, Set.image_id])
      right_inv := fun ⟨H, _⟩ ↦ Subtype.ext (by
        change e.symm '' (e '' H) = H; rw [← Set.image_comp, e.symm_comp_self, Set.image_id]) }

/-- Affine equivalences between finite-dimensional real normed spaces preserve facet counts. -/
theorem card_facets_image_affineEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    Nat.card {G : Set F // Convex.IsFacet (e '' P) G} =
      Nat.card {H : Set E // Convex.IsFacet P H} :=
  card_facets_congr_equiv e.toEquiv (Convex.isFacet_image_affineEquiv_iff e P)

/-- Linear isometry equivalences between real normed spaces preserve facet counts. -/
theorem card_facets_image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    Nat.card {G : Set F // Convex.IsFacet (e '' P) G} =
      Nat.card {H : Set E // Convex.IsFacet P H} :=
  card_facets_congr_equiv e.toLinearEquiv.toEquiv (Convex.isFacet_image_linearIsometryEquiv e P)

private lemma affineEquiv_image_extremePoints {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

/-- **Polar Vertex–Facet Count Duality**: for `1 ≤ d`, the number of facets of any reflexive
polytope `P ⊆ EuclideanSpace ℝ (Fin d)` equals the number of extreme points of its Batyrev polar
`batyrevPolar P`. -/
theorem IsReflexivePolytope.card_facets_eq_card_extremePoints_batyrevPolar {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsReflexivePolytope P) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F} =
      Nat.card ((AlgebraicGeometry.batyrevPolar P).extremePoints ℝ) := by
  classical
  -- Step 1: Identify extreme points of `P₁ := P^{\circ, \le 1}` with those of `batyrevPolar P`.
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h⟩⟩
  let P₁ := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP₁_poly, h0₁, hP_bidual⟩ :=
    Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP.isPolytope hP.zero_mem_interior
  have hneg_eq : Nat.card (P₁.extremePoints ℝ) =
      Nat.card ((AlgebraicGeometry.batyrevPolar P).extremePoints ℝ) := by
    let negE : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (LinearEquiv.neg ℝ).toAffineEquiv
    have hneg_img : negE '' P₁ = AlgebraicGeometry.batyrevPolar P := by
      rw [batyrevPolar_eq_neg_oneSidedPolar]; ext x; simp [negE, Set.mem_neg, P₁]
    rw [← hneg_img, ← affineEquiv_image_extremePoints negE P₁]
    exact Nat.card_congr (Equiv.Set.image negE (P₁.extremePoints ℝ) negE.injective)
  rw [← hneg_eq]
  -- Step 2: Construct an explicit bijection between facets of `P` and extreme points of `P₁`.
  have hmap : ∀ F : {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F},
      ∃ v ∈ P₁.extremePoints ℝ, Convex.dualFace P₁ F.1 = {v} := fun F ↦
    Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet
      hP.isPolytope hP.zero_mem_interior F.2
  have hfac_of : ∀ v : P₁.extremePoints ℝ, Convex.IsFacet P (Convex.dualFace P {v.1}) := fun v ↦ by
    have h := Convex.isFacet_dualFace_singleton_of_mem_extremePoints hP₁_poly h0₁ v.2
    rwa [hP_bidual] at h
  refine Nat.card_congr
    { toFun := fun F ↦ ⟨(hmap F).choose, (hmap F).choose_spec.1⟩
      invFun := fun v ↦ ⟨Convex.dualFace P {v.1}, hfac_of v⟩
      left_inv := fun F ↦ Subtype.ext <| by
        dsimp only; rw [← (hmap F).choose_spec.2]
        exact Convex.dualFace_dualFace_of_zero_mem_interior
          hP.isPolytope hP.zero_mem_interior F.2.isFace
      right_inv := fun v ↦ Subtype.ext <| by
        dsimp only
        have hvface : Convex.IsFace P₁ {v.1} :=
          (hP₁_poly.isFace_iff_isExtreme (convex_singleton v.1)).mpr (isExtreme_singleton.mpr v.2)
        have hdual_v : Convex.dualFace P₁ (Convex.dualFace P {v.1}) = {v.1} := by
          have h := Convex.dualFace_dualFace_of_zero_mem_interior hP₁_poly h0₁ hvface
          rwa [hP_bidual] at h
        exact singleton_eq_singleton_iff.mp
          (((hmap ⟨Convex.dualFace P {v.1}, hfac_of v⟩).choose_spec.2).symm.trans hdual_v) }

end FacetBridge

/-! ### 2. Canonical Open Nill Facet Bound Conjecture (`RiemannHypothesis` pattern) -/

section NillConjecture

/-- Object-wise **Nill facet bound conjecture** for `P ⊆ EuclideanSpace ℝ (Fin d)`: if `P` is a
reflexive lattice polytope, then its number of facets is at most `6 ^ ((d : ℝ) / 2)`. -/
@[expose] def NillFacetConjectureFor {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsReflexivePolytope P →
    (Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F} : ℝ) ≤
      (6 : ℝ) ^ ((d : ℝ) / 2)

/-- Definitional unfolding of `NillFacetConjectureFor P`. -/
theorem nillFacetConjectureFor_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    NillFacetConjectureFor P = (IsReflexivePolytope P →
      (Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F} : ℝ) ≤
        (6 : ℝ) ^ ((d : ℝ) / 2)) := rfl

/-- Characterization of `NillFacetConjectureFor P`. -/
@[simp, grind =] theorem nillFacetConjectureFor_iff {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    NillFacetConjectureFor P ↔ (IsReflexivePolytope P →
      (Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet P F} : ℝ) ≤
        (6 : ℝ) ^ ((d : ℝ) / 2)) := Iff.rfl

/-- Dimension-`d` **Nill facet bound conjecture**. -/
@[expose] def NillFacetConjectureAt (d : ℕ) : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin d)), NillFacetConjectureFor P

/-- Definitional unfolding of `NillFacetConjectureAt d`. -/
theorem nillFacetConjectureAt_def (d : ℕ) :
    NillFacetConjectureAt d =
      (∀ P : Set (EuclideanSpace ℝ (Fin d)), NillFacetConjectureFor P) := rfl

/-- Characterization of `NillFacetConjectureAt d`. -/
@[simp, grind =] theorem nillFacetConjectureAt_iff (d : ℕ) :
    NillFacetConjectureAt d ↔
      ∀ P : Set (EuclideanSpace ℝ (Fin d)), NillFacetConjectureFor P := Iff.rfl

/-- Global **Nill facet bound conjecture** (Nill 2005). -/
@[expose] def NillFacetConjecture : Prop := ∀ d : ℕ, NillFacetConjectureAt d

/-- Definitional unfolding of `NillFacetConjecture`. -/
theorem nillFacetConjecture_def : NillFacetConjecture = (∀ d : ℕ, NillFacetConjectureAt d) := rfl

/-- Characterization of `NillFacetConjecture`. -/
@[simp, grind =] theorem nillFacetConjecture_iff :
    NillFacetConjecture ↔ ∀ d : ℕ, NillFacetConjectureAt d := Iff.rfl

/-- For `1 ≤ d`, `NillFacetConjectureFor P` is equivalent to the `(d - 1)`-face count bound
`Convex.faceCount P (d - 1) ≤ (6 : ℝ) ^ ((d : ℝ) / 2)` under `IsReflexivePolytope P`. -/
theorem nillFacetConjectureFor_iff_faceCount {d : ℕ} (hd : 1 ≤ d)
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    NillFacetConjectureFor P ↔
      (IsReflexivePolytope P → (Convex.faceCount P (d - 1) : ℝ) ≤ (6 : ℝ) ^ ((d : ℝ) / 2)) := by
  rw [nillFacetConjectureFor_iff]
  exact ⟨fun h hP ↦ hP.card_facets_eq_faceCount hd ▸ h hP,
    fun h hP ↦ (hP.card_facets_eq_faceCount hd).symm ▸ h hP⟩

/-- Batyrev polarity commutes with linear isometry equivalences. -/
theorem batyrevPolar_image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P : Set E) : batyrevPolar (e '' P) = e '' batyrevPolar P := by
  ext y; rw [mem_batyrevPolar_iff]
  refine ⟨fun hy ↦ ⟨e.symm y, mem_batyrevPolar_iff.mpr fun x hx ↦ ?_, e.apply_symm_apply y⟩,
    fun ⟨z, hz, hz'⟩ _ ⟨x, hx, hx'⟩ ↦ hz' ▸ hx' ▸ (e.inner_map_map x z).symm ▸
      mem_batyrevPolar_iff.mp hz x hx⟩
  have h := hy (e x) (Set.mem_image_of_mem e hx)
  rwa [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

private lemma isLatticePolytope_image_linearIsometryEquiv_mp {d₁ d₂ : ℕ}
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (he : e '' Set.range (intToEuclidean d₁) = Set.range (intToEuclidean d₂))
    {P : Set (EuclideanSpace ℝ (Fin d₁))} (hP : IsLatticePolytope P) :
    IsLatticePolytope (e '' P) := by
  classical
  obtain ⟨S, rfl⟩ := isLatticePolytope_iff.mp hP
  have hlat : ∀ z ∈ S, ∃ w : Fin d₂ → ℤ, e (intToEuclidean d₁ z) = intToEuclidean d₂ w := fun z _ ↦
    let ⟨w, hw⟩ := show e (intToEuclidean d₁ z) ∈ Set.range (intToEuclidean d₂) from
      he ▸ ⟨intToEuclidean d₁ z, ⟨z, rfl⟩, rfl⟩; ⟨w, hw.symm⟩
  choose f hf using hlat; refine isLatticePolytope_iff.mpr ⟨S.attach.image fun z ↦ f z.1 z.2, ?_⟩
  rw [latticePolytope_def, latticePolytope_def,
    show e '' convexHull ℝ (intToEuclidean d₁ '' (S : Set (Fin d₁ → ℤ))) =
      e.toLinearEquiv.toLinearMap '' convexHull ℝ (intToEuclidean d₁ '' (S : Set (Fin d₁ → ℤ)))
        from rfl, LinearMap.image_convexHull]
  congr 1; ext y; simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe, Finset.mem_attach,
    true_and, Subtype.exists]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ⟨f z hz, ⟨z, hz, rfl⟩, hzy ▸ (hf z hz).symm⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ⟨intToEuclidean d₁ z, ⟨z, hz, rfl⟩, hzy ▸ hf z hz⟩⟩

/-- Lattice-preserving linear isometry equivalences preserve and reflect `IsLatticePolytope`. -/
theorem isLatticePolytope_image_linearIsometryEquiv {d₁ d₂ : ℕ}
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (he : e '' Set.range (intToEuclidean d₁) = Set.range (intToEuclidean d₂))
    (P : Set (EuclideanSpace ℝ (Fin d₁))) : IsLatticePolytope (e '' P) ↔ IsLatticePolytope P := by
  have he_symm : e.symm '' Set.range (intToEuclidean d₂) = Set.range (intToEuclidean d₁) := by
    rw [← he, ← Set.image_comp]; simp
  refine ⟨fun h ↦ ?_, isLatticePolytope_image_linearIsometryEquiv_mp e he⟩
  have hback := isLatticePolytope_image_linearIsometryEquiv_mp e.symm he_symm h
  rwa [← Set.image_comp, show (e.symm ∘ e : _ → _) = id from funext e.symm_apply_apply,
    Set.image_id] at hback

/-- Lattice-preserving linear isometry equivalences preserve and reflect `IsReflexivePolytope`. -/
theorem isReflexivePolytope_image_linearIsometryEquiv {d₁ d₂ : ℕ}
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (he : e '' Set.range (intToEuclidean d₁) = Set.range (intToEuclidean d₂))
    (P : Set (EuclideanSpace ℝ (Fin d₁))) :
    IsReflexivePolytope (e '' P) ↔ IsReflexivePolytope P := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d₂)) ∈ interior (e '' P) ↔
      (0 : EuclideanSpace ℝ (Fin d₁)) ∈ interior P := by
    change (0 : EuclideanSpace ℝ (Fin d₂)) ∈ interior (e.toHomeomorph '' P) ↔ _
    rw [← e.toHomeomorph.image_interior, show (0 : EuclideanSpace ℝ (Fin d₂)) = e.toHomeomorph 0
      from (map_zero e).symm, e.toHomeomorph.injective.mem_set_image]
  rw [isReflexivePolytope_iff, isReflexivePolytope_iff,
    isLatticePolytope_image_linearIsometryEquiv e he P, batyrevPolar_image_linearIsometryEquiv e P,
    isLatticePolytope_image_linearIsometryEquiv e he (batyrevPolar P), h0]

/-- Lattice-preserving linear isometry equivalences preserve `NillFacetConjectureFor`. -/
theorem nillFacetConjectureFor_congr_linearIsometryEquiv {d₁ d₂ : ℕ}
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (he : e '' Set.range (intToEuclidean d₁) = Set.range (intToEuclidean d₂))
    (P : Set (EuclideanSpace ℝ (Fin d₁))) :
    NillFacetConjectureFor (e '' P) ↔ NillFacetConjectureFor P := by
  have hd : (d₁ : ℝ) = (d₂ : ℝ) := congrArg Nat.cast <| by
    simpa [finrank_euclideanSpace_fin] using e.toLinearEquiv.finrank_eq
  rw [nillFacetConjectureFor_iff, nillFacetConjectureFor_iff,
    isReflexivePolytope_image_linearIsometryEquiv e he P,
    card_facets_image_linearIsometryEquiv e P, hd]

/-- Negation preserves `NillFacetConjectureFor`. -/
theorem nillFacetConjectureFor_neg {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    NillFacetConjectureFor (-P) ↔ NillFacetConjectureFor P := by
  let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv := LinearEquiv.neg ℝ, norm_map' := norm_neg }
  have happly (x : EuclideanSpace ℝ (Fin d)) : negIso x = -x := rfl
  have hneg_img : negIso '' P = -P := by ext x; simp [happly]
  have hlat : negIso '' Set.range (intToEuclidean d) = Set.range (intToEuclidean d) := by
    ext x; simp only [Set.mem_image, Set.mem_range, happly]
    exact ⟨by rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨-z, by simp⟩,
      fun ⟨z, hz⟩ ↦ ⟨intToEuclidean d (-z), ⟨-z, rfl⟩, by simp [hz]⟩⟩
  rw [← hneg_img]; exact nillFacetConjectureFor_congr_linearIsometryEquiv negIso hlat P

/-- Conditional extraction of the `(d - 1)`-face count bound from `NillFacetConjectureAt d`. -/
theorem NillFacetConjectureAt.bound_faceCount {d : ℕ} (hd : 1 ≤ d) (hAt : NillFacetConjectureAt d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsReflexivePolytope P) :
    (Convex.faceCount P (d - 1) : ℝ) ≤ (6 : ℝ) ^ ((d : ℝ) / 2) :=
  (nillFacetConjectureFor_iff_faceCount hd P).mp ((nillFacetConjectureAt_iff d).mp hAt P) hP

/-- Conditional extraction of the `(d - 1)`-face count bound from `NillFacetConjecture`. -/
theorem NillFacetConjecture.bound_faceCount (hNill : NillFacetConjecture) {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsReflexivePolytope P) :
    (Convex.faceCount P (d - 1) : ℝ) ≤ (6 : ℝ) ^ ((d : ℝ) / 2) :=
  ((nillFacetConjecture_iff.mp hNill) d).bound_faceCount hd hP

end NillConjecture

/-! ### 3. Shared convex/arithmetic helpers and canonical extreme points -/

section Helpers

private lemma smul_mem_interior_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hconv : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    {x : E} (hx : x ∈ P) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t • x ∈ interior P := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨(1 - t) * r, mul_pos (sub_pos.mpr ht1) hr, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hy; have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hw : (1 - t)⁻¹ • (y - t • x) ∈ P := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul (1 - t)⁻¹ (y - t • x),
      Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    calc (1 - t)⁻¹ * ‖y - t • x‖ < (1 - t)⁻¹ * ((1 - t) * r) :=
          mul_lt_mul_of_pos_left hy (inv_pos.mpr h1t)
      _ = r := by field_simp [h1t.ne']
  exact (by rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, sub_add_cancel] :
    (1 - t) • ((1 - t)⁻¹ • (y - t • x)) + t • x = y) ▸
      hconv hw hx h1t.le ht0.le (sub_add_cancel 1 t)

private lemma nat_cast_le_six_rpow_half {k n : ℕ} (hk : k ^ 2 ≤ 6 ^ n) :
    (k : ℝ) ≤ (6 : ℝ) ^ ((n : ℝ) / 2) := by
  have hsq : (k : ℝ) ^ 2 ≤ ((6 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((6 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast hk
  by_contra hlt; push Not at hlt
  have h0 : 0 ≤ (6 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  nlinarith

private lemma single_int_injective {n : ℕ} {c : ℤ} (hc : c ≠ 0) :
    Function.Injective (fun i : Fin n ↦ Pi.single i c) := fun i j h ↦ by
  by_contra hne; have h0 := congrFun h i; dsimp only at h0
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0; exact hc h0

private lemma inner_intToEuclidean_single {n : ℕ} (j : Fin n) (c : ℤ) (z : Fin n → ℤ) :
    inner ℝ (intToEuclidean n z) (intToEuclidean n (Pi.single j c)) = (c * z j : ℝ) := by
  rw [inner_intToEuclidean, Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)]
  simp [mul_comm]

private lemma mem_extremePoints_latticePolytope_of_strict {n : ℕ} {S : Finset (Fin n → ℤ)}
    {v : Fin n → ℤ} (hv : v ∈ S) (u : EuclideanSpace ℝ (Fin n))
    (hstrict : ∀ w ∈ S, w ≠ v →
      inner ℝ (intToEuclidean n w) u < inner ℝ (intToEuclidean n v) u) :
    intToEuclidean n v ∈ (latticePolytope S).extremePoints ℝ := by
  classical
  -- Step 1: Bound the linear functional `u` on `latticePolytope S` by `c = ⟪ι_n(v), u⟫`.
  let c : ℝ := inner ℝ (intToEuclidean n v) u
  have hsub : latticePolytope S ⊆ {z : EuclideanSpace ℝ (Fin n) | inner ℝ z u ≤ c} := by
    rw [latticePolytope_def]; refine convexHull_min ?_ fun a ha b hb s t hs ht hst ↦ by
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      have hsc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
    rintro _ ⟨w, hw, rfl⟩; simp only [mem_ofPred_eq]
    exact if hwv : w = v then hwv ▸ le_rfl else (hstrict w (Finset.mem_coe.mp hw) hwv).le
  have hle : ∀ z ∈ latticePolytope S, inner ℝ z u ≤ c := fun z hz ↦ hsub hz
  -- Step 2: Show `ι_n(v)` is the unique maximizer of `⟪·, u⟫` on `latticePolytope S`.
  have heq_of_inner : ∀ z ∈ latticePolytope S, inner ℝ z u = c → z = intToEuclidean n v := by
    intro z hz hzu; let T := S.image (intToEuclidean n)
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp
      (by simpa [T, latticePolytope_def, Finset.coe_image] using hz :
        z ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))))
    have hsum_inner : ∑ x ∈ T, w x * inner ℝ x u = ∑ x ∈ T, w x * c := by
      have h1 : inner ℝ (∑ x ∈ T, w x • x) u = ∑ x ∈ T, w x * inner ℝ x u := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun x _ ↦ real_inner_smul_left x u (w x)
      rw [← h1, hzu, ← Finset.sum_mul, hw_sum, one_mul]
    have hw_eq := (Finset.sum_eq_sum_iff_of_le (fun x hx ↦ mul_le_mul_of_nonneg_left
      (hle x (by rw [latticePolytope_def, ← Finset.coe_image]; exact subset_convexHull ℝ _ hx))
      (hw_nn x hx))).mp hsum_inner
    have hw_zero : ∀ x ∈ T, x ≠ intToEuclidean n v → w x = 0 := fun x hx hne ↦ by
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
      have hlt := hstrict y hyS (fun hy ↦ hne (hy ▸ rfl))
      have heq := hw_eq (intToEuclidean n y) hx; by_contra hwx
      have hpos : 0 < w (intToEuclidean n y) := lt_of_le_of_ne (hw_nn _ hx) (Ne.symm hwx)
      nlinarith
    have hvT : intToEuclidean n v ∈ T := Finset.mem_image_of_mem _ hv
    have hwv : w (intToEuclidean n v) = 1 := by
      rw [← hw_sum]; symm
      exact Finset.sum_eq_single _ (fun x hx hne ↦ hw_zero x hx hne) fun h ↦ False.elim (h hvT)
    calc ∑ x ∈ T, w x • x = w (intToEuclidean n v) • intToEuclidean n v :=
          Finset.sum_eq_single _ (fun x hx hne ↦ by rw [hw_zero x hx hne, zero_smul])
            fun h ↦ False.elim (h hvT)
      _ = intToEuclidean n v := by rw [hwv, one_smul]
  -- Step 3: Conclude `ι_n(v)` is extreme in `latticePolytope S`.
  refine ⟨intToEuclidean_mem_latticePolytope hv, fun x hx y hy ⟨a, b, ha, hb, hab, hxya⟩ ↦ ?_⟩
  have hinner : a * inner ℝ x u + b * inner ℝ y u = c := by
    simpa [c, inner_add_left, real_inner_smul_left] using congrArg (fun z ↦ inner ℝ z u) hxya
  have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  exact heq_of_inner x hx <| by_contra fun hne ↦ by
    have hlt := lt_of_le_of_ne (hle x hx) hne
    linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left (hle y hy) hb.le]

private lemma card_extremePoints_latticePolytope_of_strict {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hstrict : ∀ v ∈ S, ∃ u : EuclideanSpace ℝ (Fin n), ∀ w ∈ S, w ≠ v →
      inner ℝ (intToEuclidean n w) u < inner ℝ (intToEuclidean n v) u) :
    Nat.card ((latticePolytope S).extremePoints ℝ) = S.card := by
  have hext : (latticePolytope S).extremePoints ℝ = intToEuclidean n '' (S : Set (Fin n → ℤ)) := by
    refine Subset.antisymm (by rw [latticePolytope_def]; exact extremePoints_convexHull_subset) ?_
    rintro _ ⟨v, hv, rfl⟩; obtain ⟨u, hu⟩ := hstrict v (Finset.mem_coe.mp hv)
    exact mem_extremePoints_latticePolytope_of_strict (Finset.mem_coe.mp hv) u hu
  rw [hext, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ (intToEuclidean_injective n),
    Set.ncard_coe_finset]

private lemma card_facets_zero {P : Set (EuclideanSpace ℝ (Fin 0))} :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin 0)) // Convex.IsFacet P F} = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨_, hF⟩ ↦ by
    have hdim := hF.finrank_vectorSpan
    have h0 : Module.finrank ℝ (vectorSpan ℝ P) = 0 := Submodule.finrank_eq_zero.mpr (by
      rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    omega⟩

end Helpers

/-! ### 4. Canonical mirror families and unconditional `d = 0`, `d = 1` proofs -/

section CanonicalBounds

/-- Exact extreme-point count of `hypercubePolytope n`: `2 ^ n` for every `n : ℕ`. -/
theorem card_extremePoints_hypercubePolytope (n : ℕ) :
    Nat.card ((hypercubePolytope n).extremePoints ℝ) = 2 ^ n := by
  rw [hypercubePolytope_def, card_extremePoints_latticePolytope_of_strict]
  · rw [hypercubeVertices_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_pair (by decide : (-1 : ℤ) ≠ 1)]
  · intro σ hσ; refine ⟨intToEuclidean n σ, fun τ hτ hne ↦ ?_⟩
    rw [inner_intToEuclidean, inner_intToEuclidean]
    have hcoord : ∀ i : Fin n, τ i * σ i ≤ σ i * σ i := fun i ↦ by
      rcases mem_hypercubeVertices_iff.mp hτ i with h | h <;>
        rcases mem_hypercubeVertices_iff.mp hσ i with hs | hs <;> simp [h, hs]
    have hex : ∃ i : Fin n, τ i * σ i < σ i * σ i := by
      by_contra hall; push Not at hall; refine hne (funext fun i ↦ ?_)
      have hi := le_antisymm (hcoord i) (hall i)
      rcases mem_hypercubeVertices_iff.mp hτ i with h | h <;>
        rcases mem_hypercubeVertices_iff.mp hσ i with hs | hs <;> simp [h, hs] at hi ⊢
    obtain ⟨i₀, hi₀⟩ := hex
    exact_mod_cast Finset.sum_lt_sum (fun i _ ↦ hcoord i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Exact extreme-point count of `crossPolytope n`: `2 * n` for every `n : ℕ`. -/
theorem card_extremePoints_crossPolytope (n : ℕ) :
    Nat.card ((crossPolytope n).extremePoints ℝ) = 2 * n := by
  rw [crossPolytope_def, card_extremePoints_latticePolytope_of_strict]
  · rw [crossPolytopeIntVertices_def, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (single_int_injective (by decide)),
      Finset.card_image_of_injective _ (single_int_injective (by decide)),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
      have h0 := congrFun hj i; by_cases hij : j = i <;> simp [hij] at h0
  · intro v hv; refine ⟨intToEuclidean n v, fun w hw hne ↦ ?_⟩
    rcases mem_crossPolytopeIntVertices_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [inner_intToEuclidean_single i 1, inner_intToEuclidean_single i 1, Pi.single_eq_same]
      rcases mem_crossPolytopeIntVertices_iff.mp hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [Pi.single_eq_of_ne (fun h ↦ hne (by rw [h]))]; norm_num
      · by_cases hij : j = i <;> simp [hij]
    · rw [inner_intToEuclidean_single i (-1), inner_intToEuclidean_single i (-1), Pi.single_eq_same]
      rcases mem_crossPolytopeIntVertices_iff.mp hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · by_cases hij : j = i <;> simp [hij]
      · rw [Pi.single_eq_of_ne (fun h ↦ hne (by rw [h]))]; norm_num

/-- Exact extreme-point count of `mirrorSimplexPolytope n`: `n + 1` for every `n : ℕ`. -/
theorem card_extremePoints_mirrorSimplexPolytope (n : ℕ) :
    Nat.card ((mirrorSimplexPolytope n).extremePoints ℝ) = n + 1 := by
  rw [mirrorSimplexPolytope_def, card_extremePoints_latticePolytope_of_strict]
  · rw [mirrorSimplexVertices_def]; by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnot : (fun _ : Fin n ↦ (-1 : ℤ)) ∉ Finset.univ.image mirrorSimplexVertex := fun hm ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        have hjj := congrFun hj j; rw [mirrorSimplexVertex_apply_same] at hjj; omega
      have hinj : Function.Injective (mirrorSimplexVertex (n := n)) := fun j k hjk ↦ by
        by_contra hne; have hjj := congrFun hjk j
        rw [mirrorSimplexVertex_apply_same, mirrorSimplexVertex_apply_of_ne hne] at hjj; omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
  · intro v hv; by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, fun w _ hne ↦ False.elim (hne (Subsingleton.elim w v))⟩
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rcases mem_mirrorSimplexVertices_iff.mp hv with rfl | ⟨j, rfl⟩
      · refine ⟨intToEuclidean n (fun _ ↦ -1), fun w hw hne ↦ ?_⟩
        rcases mem_mirrorSimplexVertices_iff.mp hw with h0 | ⟨j, rfl⟩
        · exact False.elim (hne h0)
        · rw [inner_intToEuclidean, inner_intToEuclidean]
          have hdot : ∑ i : Fin n, mirrorSimplexVertex j i * (-1 : ℤ) = -1 := by
            have hsp : ∀ i : Fin n, mirrorSimplexVertex j i * (-1 : ℤ) =
                (if i = j then -(n : ℤ) - 1 else 0) + 1 := fun i ↦ by
              split_ifs with hij
              · subst hij; rw [mirrorSimplexVertex_apply_same]; ring
              · rw [mirrorSimplexVertex_apply_of_ne hij]; ring
            simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
          rw [hdot]; simp only [mul_neg, mul_one, neg_neg, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast]
          linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      · refine ⟨intToEuclidean n (Pi.single j 1), fun w hw hne ↦ ?_⟩
        rw [inner_intToEuclidean_single j 1, inner_intToEuclidean_single j 1,
          mirrorSimplexVertex_apply_same]
        rcases mem_mirrorSimplexVertices_iff.mp hw with rfl | ⟨k, rfl⟩
        · simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, one_mul]
          linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
        · rw [mirrorSimplexVertex_apply_of_ne (fun h ↦ hne (by rw [h]))]
          simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, one_mul]
          linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]

/-- Exact facet count of the `n`-dimensional hypercube `hypercubePolytope n`: `2 * n`. -/
theorem card_facets_hypercubePolytope (n : ℕ) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin n)) // Convex.IsFacet (hypercubePolytope n) F} =
      2 * n := by
  by_cases hn0 : n = 0
  · subst hn0; exact card_facets_zero
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [(isReflexivePolytope_hypercubePolytope hn).card_facets_eq_card_extremePoints_batyrevPolar
      hn, batyrevPolar_hypercubePolytope hn, card_extremePoints_crossPolytope]

private lemma nat_hypercube_sq_le (n : ℕ) : (2 * n) ^ 2 ≤ 6 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have h1 : (2 * (m + 1 + 1)) ^ 2 ≤ 6 * (2 * (m + 1)) ^ 2 := by
        zify; nlinarith [Int.natCast_nonneg m]
      calc (2 * (m + 1 + 1)) ^ 2 ≤ 6 * (2 * (m + 1)) ^ 2 := h1
        _ ≤ 6 * 6 ^ (m + 1) := Nat.mul_le_mul_left 6 ih
        _ = 6 ^ (m + 1 + 1) := by rw [← pow_succ']

/-- Unconditional verification of `NillFacetConjectureFor` on `hypercubePolytope n`. -/
theorem nillFacetConjectureFor_hypercubePolytope (n : ℕ) :
    NillFacetConjectureFor (hypercubePolytope n) := fun _ ↦ by
  rw [card_facets_hypercubePolytope n]; exact nat_cast_le_six_rpow_half (nat_hypercube_sq_le n)

/-- Exact facet count of the `n`-dimensional cross-polytope `crossPolytope n` (`1 ≤ n`): `2 ^ n`. -/
theorem card_facets_crossPolytope {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin n)) // Convex.IsFacet (crossPolytope n) F} =
      2 ^ n := by
  rw [(isReflexivePolytope_crossPolytope hn).card_facets_eq_card_extremePoints_batyrevPolar hn,
    batyrevPolar_crossPolytope n, card_extremePoints_hypercubePolytope]

/-- Unconditional verification of `NillFacetConjectureFor` on `crossPolytope n` (`1 ≤ n`). -/
theorem nillFacetConjectureFor_crossPolytope {n : ℕ} (hn : 1 ≤ n) :
    NillFacetConjectureFor (crossPolytope n) := fun _ ↦ by
  rw [card_facets_crossPolytope hn]; refine nat_cast_le_six_rpow_half ?_
  rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide : 2 ^ 2 ≤ 6) n

/-- Exact facet count of `fermatSimplexPolytope n` (`1 ≤ n`): `n + 1`. -/
theorem card_facets_fermatSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin n)) // Convex.IsFacet (fermatSimplexPolytope n) F} =
      n + 1 := by
  rw [(isReflexivePolytope_fermatSimplexPolytope hn).card_facets_eq_card_extremePoints_batyrevPolar
    hn, batyrevPolar_fermatSimplexPolytope hn, card_extremePoints_mirrorSimplexPolytope]

private lemma nat_simplex_sq_le {n : ℕ} (hn : 1 ≤ n) : (n + 1) ^ 2 ≤ 6 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h1 : (m + 2) ^ 2 ≤ 6 * (m + 1) ^ 2 := by zify; nlinarith [Int.natCast_nonneg m]
    calc (m + 1 + 1) ^ 2 = (m + 2) ^ 2 := by ring
      _ ≤ 6 * (m + 1) ^ 2 := h1
      _ ≤ 6 * 6 ^ m := Nat.mul_le_mul_left 6 ih
      _ = 6 ^ (m + 1) := by rw [← pow_succ']

/-- Unconditional verification of `NillFacetConjectureFor` on `fermatSimplexPolytope n`
(`1 ≤ n`). -/
theorem nillFacetConjectureFor_fermatSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    NillFacetConjectureFor (fermatSimplexPolytope n) := fun _ ↦ by
  rw [card_facets_fermatSimplexPolytope hn]; exact nat_cast_le_six_rpow_half (nat_simplex_sq_le hn)

/-- Unconditional `d = 0` case of Nill's facet bound conjecture: `0 ≤ 1`. -/
theorem nillFacetConjectureAt_zero : NillFacetConjectureAt 0 := fun _ _ ↦ by
  rw [card_facets_zero]; norm_num

/-- **Classification of 1D reflexive polytopes**: every reflexive polytope in
`EuclideanSpace ℝ (Fin 1)` equals `hypercubePolytope 1` (`[-1, 1]`). -/
theorem IsReflexivePolytope.eq_hypercubePolytope_one {P : Set (EuclideanSpace ℝ (Fin 1))}
    (hP : IsReflexivePolytope P) : P = hypercubePolytope 1 := by
  -- Step 1: Bound `P` inside `[-1, 1]` using uniqueness of the interior lattice point `0`.
  have hbound (c : ℤ) (hc : c = 1 ∨ c = -1) : ∀ x ∈ P, (c : ℝ) * x 0 ≤ 1 := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    have hcn : (c : ℝ) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    have hx0 : x 0 ≠ 0 := fun h ↦ by simp [h] at hlt; linarith
    have hc2 : (c : ℝ) * (c : ℝ) = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hint : intToEuclidean 1 (fun _ ↦ c) ∈ interior P :=
      (by ext j; rw [Subsingleton.elim j 0]
          simp only [PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply]
          calc (1 / ((c : ℝ) * x 0)) * x 0 = ((c : ℝ) * (c : ℝ)) / ((c : ℝ) * x 0) * x 0 := by
                rw [hc2]
            _ = c := by field_simp [hcn, hx0] :
        (1 / ((c : ℝ) * x 0)) • x = intToEuclidean 1 (fun _ ↦ c)) ▸
        smul_mem_interior_of_zero_mem_interior hP.convex hP.zero_mem_interior hx
          (div_pos zero_lt_one (by linarith)) (by rw [div_lt_one (by linarith)]; exact hlt)
    have h0 : c = 0 := congrFun (hP.intToEuclidean_mem_interior_iff.mp hint) 0
    rcases hc with rfl | rfl <;> omega
  have hsub : P ⊆ hypercubePolytope 1 := fun x hx ↦ mem_hypercubePolytope_iff.mpr fun i ↦ by
    rw [Subsingleton.elim i 0]
    have hp := hbound 1 (Or.inl rfl) x hx; have hn := hbound (-1) (Or.inr rfl) x hx
    norm_num at hp hn; exact ⟨by linarith, by linarith⟩
  refine Subset.antisymm hsub ?_
  -- Step 2: Locate lattice generators in `S` with negative and positive coordinates.
  obtain ⟨S, hPS⟩ := isLatticePolytope_iff.mp hP.isLatticePolytope
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP.zero_mem_interior)
  have hex (c : ℤ) (hc : c = 1 ∨ c = -1) : ∃ v ∈ S, 0 < (c : ℝ) * (v 0 : ℝ) := by
    by_contra hall; push Not at hall
    have hle : P ⊆ {y : EuclideanSpace ℝ (Fin 1) | (c : ℝ) * y 0 ≤ 0} := by
      rw [hPS, latticePolytope_def]; refine convexHull_min ?_ fun a ha b hb s t hs ht _ ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
        nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
      rintro _ ⟨v, hv, rfl⟩; simpa using hall v (Finset.mem_coe.mp hv)
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (c : ℝ) * (r / 2))
    have hp_mem : p ∈ P := hball <| by
      have hnorm : ‖p‖ = r / 2 := by
        rw [PiLp.norm_eq_of_L2]; simp only [p, Fin.sum_univ_one, Real.norm_eq_abs, abs_mul,
          show |(c : ℝ)| = 1 by rcases hc with rfl | rfl <;> norm_num, one_mul,
          Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hr)]
      rw [Metric.mem_ball, dist_zero_right, hnorm]; exact half_lt_self hr
    have hpc : (c : ℝ) * p 0 ≤ 0 := hle hp_mem
    have hc2 : (c : ℝ) * ((c : ℝ) * (r / 2)) = r / 2 := by rcases hc with rfl | rfl <;> norm_num
    change (c : ℝ) * ((c : ℝ) * (r / 2)) ≤ 0 at hpc; linarith
  -- Step 3: Pin those generators to `-1` and `1`, proving `[-1, 1] ⊆ P`.
  obtain ⟨v₁, hv₁S, hv₁_lt⟩ := hex (-1) (Or.inr rfl)
  obtain ⟨v₂, hv₂S, hv₂_gt⟩ := hex 1 (Or.inl rfl)
  have hv₁_mem : intToEuclidean 1 v₁ ∈ P := hPS ▸ intToEuclidean_mem_latticePolytope hv₁S
  have hv₂_mem : intToEuclidean 1 v₂ ∈ P := hPS ▸ intToEuclidean_mem_latticePolytope hv₂S
  have h1 := (mem_hypercubePolytope_iff.mp (hsub hv₁_mem) 0).1
  have h2 := (mem_hypercubePolytope_iff.mp (hsub hv₂_mem) 0).2
  rw [intToEuclidean_apply] at h1 h2; norm_num at hv₁_lt hv₂_gt
  have hv₁_ge : (-1 : ℤ) ≤ v₁ 0 := by exact_mod_cast h1
  have hv₂_le : v₂ 0 ≤ (1 : ℤ) := by exact_mod_cast h2
  have hv₁_eq : v₁ = fun _ ↦ -1 := funext fun i ↦ by rw [Subsingleton.elim i 0]; omega
  have hv₂_eq : v₂ = fun _ ↦ 1 := funext fun i ↦ by rw [Subsingleton.elim i 0]; omega
  rw [hypercubePolytope_def, latticePolytope_def]; refine convexHull_min ?_ hP.convex
  rintro _ ⟨σ, hσ, rfl⟩
  rcases mem_hypercubeVertices_iff.mp (Finset.mem_coe.mp hσ) 0 with h0 | h0
  · exact (show σ = fun _ ↦ -1 from funext fun i ↦ by rw [Subsingleton.elim i 0, h0]) ▸
      hv₁_eq ▸ hv₁_mem
  · exact (show σ = fun _ ↦ 1 from funext fun i ↦ by rw [Subsingleton.elim i 0, h0]) ▸
      hv₂_eq ▸ hv₂_mem

/-- Unconditional `d = 1` case of Nill's facet bound conjecture: every 1D reflexive polytope has
`2 ≤ √6` facets. -/
theorem nillFacetConjectureAt_one : NillFacetConjectureAt 1 := fun P hP ↦ by
  rw [hP.eq_hypercubePolytope_one]
  exact nillFacetConjectureFor_hypercubePolytope 1 (isReflexivePolytope_hypercubePolytope le_rfl)

end CanonicalBounds

/-! ### 5. Non-reflexive sharpness witnesses -/

section Witnesses

/-- Negative non-reflexive witness in `ℝ¹`: `asymmetricIntervalPolytope = [-1, 2]` fails
reflexivity (so `NillFacetConjectureFor asymmetricIntervalPolytope` holds vacuously). -/
theorem nillFacetConjectureFor_asymmetricIntervalPolytope :
    NillFacetConjectureFor asymmetricIntervalPolytope :=
  fun h ↦ False.elim (not_isReflexivePolytope_asymmetricIntervalPolytope h)

/-- Scaling `hypercubePolytope n` by `2` yields a lattice polytope `(2 : ℝ) • hypercubePolytope n`
(`[-2, 2]^n`). -/
theorem two_smul_hypercubePolytope_isLatticePolytope (n : ℕ) :
    IsLatticePolytope ((2 : ℝ) • hypercubePolytope n) := by
  classical
  refine isLatticePolytope_iff.mpr ⟨(hypercubeVertices n).image (fun σ ↦ (2 : ℤ) • σ), ?_⟩
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (2 : ℝ) • LinearMap.id
  have hsmul (s : Set (EuclideanSpace ℝ (Fin n))) : (2 : ℝ) • s = f '' s := by
    ext y; simp [f, Set.mem_smul_set]
  rw [latticePolytope_def, hypercubePolytope_def, latticePolytope_def, hsmul,
    LinearMap.image_convexHull]
  congr 1; ext y; simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe, f,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact ⟨by rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨(2 : ℤ) • σ, ⟨σ, hσ, rfl⟩, by ext i; simp⟩,
    by rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨intToEuclidean n σ, ⟨σ, hσ, rfl⟩, by ext i; simp⟩⟩

/-- The origin `0` lies in the interior of `(2 : ℝ) • hypercubePolytope n`. -/
theorem zero_mem_interior_two_smul_hypercubePolytope (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior ((2 : ℝ) • hypercubePolytope n) := by
  have hsub : hypercubePolytope n ⊆ (2 : ℝ) • hypercubePolytope n := fun x hx ↦
    ⟨(1 / 2 : ℝ) • x, mem_hypercubePolytope_iff.mpr fun i ↦ by
      have hxi := mem_hypercubePolytope_iff.mp hx i
      simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hxi ⊢
      exact ⟨by linarith, by linarith⟩, by simp⟩
  exact interior_mono hsub (zero_mem_interior_hypercubePolytope n)

/-- Negative non-reflexive witness in `ℝ²`: the doubled square `(2 : ℝ) • hypercubePolytope 2`
(`[-2, 2]²`) is an origin-interior lattice polytope that fails reflexivity. -/
theorem not_isReflexivePolytope_two_smul_hypercubePolytope_two :
    ¬ IsReflexivePolytope ((2 : ℝ) • hypercubePolytope 2) := by
  intro hrefl
  have h2_mem : intToEuclidean 2 (fun _ ↦ 2) ∈ (2 : ℝ) • hypercubePolytope 2 :=
    ⟨intToEuclidean 2 (fun _ ↦ 1), mem_hypercubePolytope_iff.mpr fun _ ↦ by norm_num, by
      ext i; simp⟩
  have h1_int : intToEuclidean 2 (fun _ ↦ 1) ∈ interior ((2 : ℝ) • hypercubePolytope 2) :=
    (by ext i; simp : (1 / 2 : ℝ) • intToEuclidean 2 (fun _ ↦ 2) = intToEuclidean 2 (fun _ ↦ 1)) ▸
      smul_mem_interior_of_zero_mem_interior hrefl.convex
        (zero_mem_interior_two_smul_hypercubePolytope 2) h2_mem (by norm_num) (by norm_num)
  have h0 : (1 : ℤ) = 0 := congrFun (hrefl.intToEuclidean_mem_interior_iff.mp h1_int) 0; omega

/-- Vertex map `Fin 8 → Fin 2 → ℤ` of the lattice octagon `octagonPolytope`. -/
@[expose] def octVert (j : Fin 8) : Fin 2 → ℤ := match j with
  | 0 => ![2, -1] | 1 => ![2, 1] | 2 => ![1, 2] | 3 => ![-1, 2]
  | 4 => ![-2, 1] | 5 => ![-2, -1] | 6 => ![-1, -2] | 7 => ![1, -2]

private def octDir (k : Fin 8) : Fin 2 → ℤ := match k with
  | 0 => ![1, 0] | 1 => ![1, 1] | 2 => ![0, 1] | 3 => ![-1, 1]
  | 4 => ![-1, 0] | 5 => ![-1, -1] | 6 => ![0, -1] | 7 => ![1, -1]

private def octDot (v w : Fin 2 → ℤ) : ℤ := v 0 * w 0 + v 1 * w 1

/-- Vertex finset of the lattice octagon `octagonPolytope` in `Fin 2 → ℤ`. -/
@[expose] def octagonVertices : Finset (Fin 2 → ℤ) := Finset.univ.image octVert

/-- Definitional unfolding of `octagonVertices`. -/
theorem octagonVertices_def : octagonVertices = Finset.univ.image octVert := rfl

/-- An explicit origin-interior lattice octagon in `EuclideanSpace ℝ (Fin 2)` with `8` facets. -/
@[expose] noncomputable def octagonPolytope : Set (EuclideanSpace ℝ (Fin 2)) :=
  latticePolytope octagonVertices

/-- Definitional unfolding of `octagonPolytope`. -/
theorem octagonPolytope_def : octagonPolytope = latticePolytope octagonVertices := rfl

/-- `octagonPolytope` is a lattice polytope in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLatticePolytope_octagonPolytope : IsLatticePolytope octagonPolytope :=
  isLatticePolytope_latticePolytope _

private lemma intToEuclidean_octVert_mem (j : Fin 8) :
    intToEuclidean 2 (octVert j) ∈ octagonPolytope :=
  octagonPolytope_def ▸ intToEuclidean_mem_latticePolytope
    (octagonVertices_def ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The origin `0` lies in the interior of `octagonPolytope`. -/
theorem zero_mem_interior_octagonPolytope :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior octagonPolytope := by
  have hsub : hypercubePolytope 2 ⊆ octagonPolytope := by
    rw [hypercubePolytope_def, latticePolytope_def]
    refine convexHull_min ?_ (octagonPolytope_def ▸ convex_latticePolytope _)
    rintro _ ⟨σ, hσ, rfl⟩
    have hv (a b c : Fin 8) : ((1 / 2 : ℝ) • intToEuclidean 2 (octVert a) +
        ((1 / 3 : ℝ) • intToEuclidean 2 (octVert b) +
          (1 / 6 : ℝ) • intToEuclidean 2 (octVert c))) ∈ octagonPolytope := by
      have h1 := (octagonPolytope_def ▸ convex_latticePolytope octagonVertices)
        (intToEuclidean_octVert_mem b) (intToEuclidean_octVert_mem c)
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      have h2 := (octagonPolytope_def ▸ convex_latticePolytope octagonVertices)
        (intToEuclidean_octVert_mem a) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h2 using 1; ext i; simp; ring
    rcases mem_hypercubeVertices_iff.mp (Finset.mem_coe.mp hσ) 0 with h0 | h0 <;>
      rcases mem_hypercubeVertices_iff.mp (Finset.mem_coe.mp hσ) 1 with h1 | h1
    · convert hv 5 6 1 using 1; ext i; fin_cases i <;> simp [octVert, h0, h1] <;> norm_num
    · convert hv 4 3 0 using 1; ext i; fin_cases i <;> simp [octVert, h0, h1] <;> norm_num
    · convert hv 0 7 4 using 1; ext i; fin_cases i <;> simp [octVert, h0, h1] <;> norm_num
    · convert hv 1 2 5 using 1; ext i; fin_cases i <;> simp [octVert, h0, h1] <;> norm_num
  exact interior_mono hsub (zero_mem_interior_hypercubePolytope 2)

/-- `octagonPolytope` is not reflexive (it contains `ι_2(1, 0)` in its interior). -/
theorem not_isReflexivePolytope_octagonPolytope : ¬ IsReflexivePolytope octagonPolytope := by
  intro hrefl
  have h20 : intToEuclidean 2 ![2, 0] ∈ octagonPolytope := by
    have hc := (octagonPolytope_def ▸ convex_latticePolytope octagonVertices)
      (intToEuclidean_octVert_mem 0) (intToEuclidean_octVert_mem 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hc using 1; ext i; fin_cases i; · simp [octVert]; norm_num
    · simp [octVert]
  have h10_int : intToEuclidean 2 ![1, 0] ∈ interior octagonPolytope :=
    (by ext i; fin_cases i <;> simp :
      (1 / 2 : ℝ) • intToEuclidean 2 ![2, 0] = intToEuclidean 2 ![1, 0]) ▸
      smul_mem_interior_of_zero_mem_interior hrefl.convex zero_mem_interior_octagonPolytope
        h20 (by norm_num) (by norm_num)
  have h0 : (1 : ℤ) = 0 := congrFun (hrefl.intToEuclidean_mem_interior_iff.mp h10_int) 0; omega

/-- **Sharpness of reflexivity**: `octagonPolytope` is an origin-interior lattice polytope in
`EuclideanSpace ℝ (Fin 2)` with at least `8` facets, exceeding the Nill bound `6 ^ (2 / 2) = 6`. -/
theorem eight_le_card_facets_octagonPolytope :
    8 ≤ Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} ∧
      ¬ ((Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} : ℝ) ≤
        (6 : ℝ) ^ ((2 : ℝ) / 2)) := by
  -- Step 1: Verify the finite dot-product inequalities for the eight edge directions via `decide`.
  have hdec : (∀ j k : Fin 8, octDot (octVert j) (octDir k) ≤ octDot (octVert k) (octDir k)) ∧
      (∀ k : Fin 8, octDot (octVert (k + 1)) (octDir k) = octDot (octVert k) (octDir k)) ∧
      (∀ k : Fin 8, octVert k ≠ octVert (k + 1)) ∧
      (∀ k : Fin 8, 0 < octDot (octVert k) (octDir k)) ∧
      (∀ j k : Fin 8, j ≠ k → octDot (octVert j) (octDir k) +
        octDot (octVert (j + 1)) (octDir k) < 2 * octDot (octVert k) (octDir k)) := by decide
  obtain ⟨hmax_int, heq_int, hne_int, hpos_int, hsep_int⟩ := hdec
  have hdot_eq (v w : Fin 2 → ℤ) :
      inner ℝ (intToEuclidean 2 v) (intToEuclidean 2 w) = ((octDot v w : ℤ) : ℝ) := by
    rw [inner_intToEuclidean, Fin.sum_univ_two, octDot]
  have hdimP : Module.finrank ℝ (vectorSpan ℝ octagonPolytope) = 2 := by
    have htop : affineSpan ℝ octagonPolytope = ⊤ := eq_top_iff.mpr
      ((isOpen_interior.affineSpan_eq_top ⟨0, zero_mem_interior_octagonPolytope⟩).symm.le.trans
        (affineSpan_mono ℝ interior_subset))
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin]
  -- Step 2: Show each `u k` exposes a `1`-dimensional supporting facet of `octagonPolytope`.
  let u : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun k ↦ intToEuclidean 2 (octDir k)
  have hmax (k : Fin 8) : ∀ x ∈ octagonPolytope,
      inner ℝ x (u k) ≤ inner ℝ (intToEuclidean 2 (octVert k)) (u k) := by
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) |
        inner ℝ y (u k) ≤ inner ℝ (intToEuclidean 2 (octVert k)) (u k)} :=
      fun a ha b hb s t hs ht hst ↦ by
        simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
        have hsc : s * inner ℝ (intToEuclidean 2 (octVert k)) (u k) +
            t * inner ℝ (intToEuclidean 2 (octVert k)) (u k) =
              inner ℝ (intToEuclidean 2 (octVert k)) (u k) := by rw [← add_mul, hst, one_mul]
        linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
    intro x hx; rw [octagonPolytope_def, latticePolytope_def] at hx
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (octagonVertices_def ▸ Finset.mem_coe.mp hv)
    simpa [mem_ofPred_eq, u, hdot_eq] using hmax_int j k
  have hu_ne (k : Fin 8) : u k ≠ 0 := fun h ↦ by
    have h0 : inner ℝ (intToEuclidean 2 (octVert k)) (u k) = 0 := by rw [h, inner_zero_right]
    have hp : (0 : ℝ) < inner ℝ (intToEuclidean 2 (octVert k)) (u k) := by
      simpa [u, hdot_eq] using hpos_int k
    linarith
  have hfac (k : Fin 8) :
      Convex.IsFacet octagonPolytope (Convex.supportFaceSet octagonPolytope (u k)) := by
    rw [Convex.isFacet_iff_finrank_vectorSpan, hdimP]
    have ha : intToEuclidean 2 (octVert k) ∈ Convex.supportFaceSet octagonPolytope (u k) :=
      Convex.mem_supportFaceSet_iff.mpr ⟨intToEuclidean_octVert_mem k, hmax k⟩
    have hb : intToEuclidean 2 (octVert (k + 1)) ∈ Convex.supportFaceSet octagonPolytope (u k) :=
      Convex.mem_supportFaceSet_iff.mpr ⟨intToEuclidean_octVert_mem (k + 1), fun y hy ↦ by
        have := hmax k y hy
        rwa [show inner ℝ (intToEuclidean 2 (octVert (k + 1))) (u k) =
          inner ℝ (intToEuclidean 2 (octVert k)) (u k) by
            simpa [u, hdot_eq] using congrArg (Int.cast : ℤ → ℝ) (heq_int k)]⟩
    have hge1 : 1 ≤ Module.finrank ℝ
        (vectorSpan ℝ (Convex.supportFaceSet octagonPolytope (u k))) := by
      have hfin := Submodule.finrank_mono
        (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hb ha)))
      rwa [finrank_span_singleton (by rw [vsub_eq_sub, sub_ne_zero]; exact
        (intToEuclidean_injective 2).ne (hne_int k).symm)] at hfin
    have horth : vectorSpan ℝ (Convex.supportFaceSet octagonPolytope (u k)) ≤
        (Submodule.span ℝ {u k})ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub,
        inner_sub_left]
      linarith [(Convex.mem_supportFaceSet_iff.mp hx).2 y (Convex.supportFaceSet_subset _ _ hy),
        (Convex.mem_supportFaceSet_iff.mp hy).2 x (Convex.supportFaceSet_subset _ _ hx)]
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u k})
    rw [finrank_span_singleton (hu_ne k), finrank_euclideanSpace_fin] at hadd
    have hle1 := Submodule.finrank_mono horth
    exact ⟨Convex.isFace_supportFaceSet _ _, ⟨_, ha⟩, by omega⟩
  -- Step 3: Separate the eight facets by their edge midpoints to conclude `8 ≤ N_fac(Ω₂)`.
  let f : Fin 8 → {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} :=
    fun k ↦ ⟨Convex.supportFaceSet octagonPolytope (u k), hfac k⟩
  have hinj : Function.Injective f := fun j k heq ↦ by
    by_contra hjk
    let mid : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • intToEuclidean 2 (octVert j) + (1 / 2 : ℝ) • intToEuclidean 2 (octVert (j + 1))
    have hmid_j : mid ∈ (f j).1 := Convex.mem_supportFaceSet_iff.mpr
      ⟨(octagonPolytope_def ▸ convex_latticePolytope octagonVertices)
          (intToEuclidean_octVert_mem j) (intToEuclidean_octVert_mem (j + 1))
          (by norm_num) (by norm_num) (by norm_num), fun y hy ↦ by
        have hy' := hmax j y hy
        have hj1 : inner ℝ (intToEuclidean 2 (octVert (j + 1))) (u j) =
            inner ℝ (intToEuclidean 2 (octVert j)) (u j) := by
          simpa [u, hdot_eq] using congrArg (Int.cast : ℤ → ℝ) (heq_int j)
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hj1]; linarith⟩
    have hge := (Convex.mem_supportFaceSet_iff.mp (heq ▸ hmid_j : mid ∈ (f k).1)).2
      (intToEuclidean 2 (octVert k)) (intToEuclidean_octVert_mem k)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hge
    have hsep : ((octDot (octVert j) (octDir k) + octDot (octVert (j + 1)) (octDir k) : ℤ) : ℝ) <
        ((2 * octDot (octVert k) (octDir k) : ℤ) : ℝ) := by exact_mod_cast hsep_int j k hjk
    simp only [u, hdot_eq] at hge; push_cast at hsep; linarith
  have hfin : Finite {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} :=
    (isLatticePolytope_octagonPolytope.isPolytope.finite_facets).to_subtype
  have hle8 : 8 ≤
      Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hinj
  refine ⟨hle8, fun hbad ↦ ?_⟩
  have h6 : (6 : ℝ) ^ ((2 : ℝ) / 2) = 6 := by norm_num
  have hle8r : (8 : ℝ) ≤
      (Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) // Convex.IsFacet octagonPolytope F} : ℝ) := by
    exact_mod_cast hle8
  rw [h6] at hbad
  linarith

end Witnesses

end AlgebraicGeometry
