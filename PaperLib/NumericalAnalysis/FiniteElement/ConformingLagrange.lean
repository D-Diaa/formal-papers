module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Conforming Simplicial Lagrange Spaces, Newest-Vertex Bisection, and Residual Estimators

Develops conforming simplicial triangulations `Geometry.SimplicialComplex.IsConformingTriangulation`
of open domains `Ω ⊆ ℝ^d`, shape regularity, the conforming degree-`p` Lagrange finite element
subspace `FiniteElement.conformingLagrangeSubmodule Ω K p ≤ H¹₀(Ω)` with finite-dimensionality,
completeness, subdivision nestedness, and bisection cardinality growth, the newest-vertex bisection
hierarchy interface `Geometry.SimplicialComplex.NVBHierarchy`, volume and interior-facet residual
error estimators for linear and scalar quasilinear second-order elliptic PDEs, and the 1D tent
witness establishing necessity of interior normal-jump terms.

## Main declarations

* **Triangulations & subdivisions (`Geometry.SimplicialComplex`)**: `facetFinset`,
  `exists_mem_facets_subset`, `space_eq_biUnion_facetFinset`, `isSubdivision_iff`,
  `IsConformingTriangulation`, `IsConformingTriangulation.isBounded`,
  `IsConformingTriangulation.facetFinset_nonempty`.
* **Simplex geometry & Lagrange spaces (`FiniteElement`)**: `simplexDiam`, `simplexVolume`,
  `simplexCentroid`, `IsShapeRegularWith`, `simplexCentroid_mem_interior_convexHull`,
  `nonempty_interior_convexHull`, `simplexVolume_pos`, `conformingLagrangeSubmodule`, `facetPoly`,
  `facetPoly_unique`, `finiteDimensional_conformingLagrangeSubmodule`,
  `completeSpace_conformingLagrangeSubmodule`, `conformingLagrangeSubmodule_mono_of_isSubdivision`,
  `card_add_sdiff_le_of_two_children`.
* **Newest-vertex bisection (`Geometry.SimplicialComplex`)**: `NVBStep`, `IsNVBRefinement`,
  `NVBHierarchy`, `NVBHierarchy.IsAdmissible`, `NVBHierarchy.IsRefinement`,
  `NVBHierarchy.isSubdivision_of_isRefinement`, `NVBHierarchy.conformingLagrangeSubmodule_mono`,
  `NVBHierarchy.card_mono_of_isRefinement`, `NVBHierarchy.card_add_sdiff_le_of_isRefinement`,
  `NVBHierarchy.child_exists_parent_half_volume_of_isRefinement`.
* **Residual estimators & 1D witnesses (`FiniteElement`)**: `divVec`, `interiorRadialTrace`,
  `normalJumpSq`, `linearFlux`, `linearResidualVolSq`, `linearResidualJumpSq`,
  `linearResidualIndicatorSq`, `linearResidualEstimator`, `quasilinearFlux`,
  `quasilinearResidualVolSq`, `quasilinearResidualJumpSq`, `quasilinearResidualIndicatorSq`,
  `quasilinearResidualEstimator`, `unitInterval1D`, `twoIntervalTriangulation1D`,
  `leftHalfSubcomplex1D`, `not_isSubdivision_leftHalfSubcomplex1D`, `tentLagrange1D`,
  `norm_gradient_tentLagrange1D_sq`, `linearResidualVolSq_tentLagrange1D`,
  `linearResidualJumpSq_tentLagrange1D_pos`,
  `not_exists_norm_gradient_le_mul_sqrt_sum_linearResidualVolSq_tentLagrange1D`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix Topology
local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Conforming Simplicial Triangulations, Facet Finsets, and Subdivisions -/

namespace Geometry.SimplicialComplex
section GeneralComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- The `Finset` of facets (maximal faces) of `K`, defaulting to `∅` when `K.facets` is infinite. -/
noncomputable def facetFinset (K : SimplicialComplex ℝ E) : Finset (Finset E) := by
  classical exact if h : K.facets.Finite then h.toFinset else ∅
theorem facetFinset_def (K : SimplicialComplex ℝ E) :
    K.facetFinset = (by classical exact if h : K.facets.Finite then h.toFinset else ∅) := by rfl
/-- If `K` has finitely many faces, then `K` has finitely many facets. -/
theorem facets_finite_of_faces_finite {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.facets.Finite := hK.subset K.facets_subset
@[simp, grind =] theorem mem_facetFinset_iff {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {T : Finset E} : T ∈ K.facetFinset ↔ T ∈ K.facets := by
  classical
  have hfin := K.facets_finite_of_faces_finite hK
  rw [facetFinset_def]; split_ifs; exact hfin.mem_toFinset
@[simp] theorem coe_facetFinset {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    (K.facetFinset : Set (Finset E)) = K.facets := by ext T; exact K.mem_facetFinset_iff hK
/-- In a finite simplicial complex `K`, every face `s ∈ K.faces` lies in some facet `T ∈ K.facets`.
-/
theorem exists_mem_facets_subset {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) : ∃ T ∈ K.facets, s ⊆ T := by
  classical
  let F : Finset (Finset E) := hK.toFinset.filter (fun t ↦ s ⊆ t)
  have hsF : s ∈ F := Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hs, Finset.Subset.rfl⟩
  obtain ⟨T, hTF, hTmax⟩ := Finset.exists_max_image F Finset.card ⟨s, hsF⟩
  obtain ⟨hTfaces, hsT⟩ := Finset.mem_filter.mp hTF
  refine ⟨T, mem_facets.mpr ⟨hK.mem_toFinset.mp hTfaces, fun t ht hTt ↦ ?_⟩, hsT⟩
  exact Finset.eq_of_subset_of_card_le hTt
    (hTmax t (Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr ht, hsT.trans hTt⟩))
/-- For a finite simplicial complex `K`, `K.space` is the union of `convexHull ℝ T` over
`T ∈ K.facetFinset`. -/
theorem space_eq_biUnion_facetFinset {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.space = ⋃ T ∈ K.facetFinset, convexHull ℝ (T : Set E) := by
  ext x; simp only [mem_space_iff, mem_iUnion, K.mem_facetFinset_iff hK]
  refine ⟨fun ⟨s, hs, hxs⟩ ↦ ?_, fun ⟨T, hT, hxT⟩ ↦ ⟨T, K.facets_subset hT, hxT⟩⟩
  obtain ⟨T, hT, hsT⟩ := K.exists_mem_facets_subset hK hs
  exact ⟨T, hT, convexHull_mono (Finset.coe_subset.mpr hsT) hxs⟩
/-- Characterization of `Geometry.SimplicialComplex.IsSubdivision`. -/
theorem isSubdivision_iff {K' K : SimplicialComplex ℝ E} :
    K'.IsSubdivision K ↔ K'.space = K.space ∧
      ∀ s' ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (s' : Set E) ⊆ convexHull ℝ (s : Set E) :=
  ⟨fun h ↦ ⟨h.space_eq, fun _ hs' ↦ h.exists_convexHull_subset hs'⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun s' hs' ↦ h₂ s' hs'⟩⟩
end GeneralComplex
section ConformingTriangulation
variable {d : ℕ}
/-- Conforming simplicial triangulation of `Omega ⊆ ℝ^d`: `K.space = closure Omega`, `K.faces` is
finite, every facet has `d + 1` vertices, and every facet interior lies inside `Omega`. -/
def IsConformingTriangulation (Omega : Opens (Euc (Fin d)))
    (K : SimplicialComplex ℝ (Euc (Fin d))) : Prop :=
  K.space = closure (Omega : Set (Euc (Fin d))) ∧ K.faces.Finite ∧
    (∀ T ∈ K.facets, T.card = d + 1) ∧
    ∀ T ∈ K.facets, interior (convexHull ℝ (T : Set (Euc (Fin d)))) ⊆ (Omega : Set (Euc (Fin d)))
theorem isConformingTriangulation_def (Omega : Opens (Euc (Fin d)))
    (K : SimplicialComplex ℝ (Euc (Fin d))) : K.IsConformingTriangulation Omega =
      (K.space = closure (Omega : Set (Euc (Fin d))) ∧ K.faces.Finite ∧
        (∀ T ∈ K.facets, T.card = d + 1) ∧ ∀ T ∈ K.facets,
          interior (convexHull ℝ (T : Set (Euc (Fin d)))) ⊆ (Omega : Set (Euc (Fin d)))) := by rfl
theorem isConformingTriangulation_iff {Omega : Opens (Euc (Fin d))}
    {K : SimplicialComplex ℝ (Euc (Fin d))} : K.IsConformingTriangulation Omega ↔
      K.space = closure (Omega : Set (Euc (Fin d))) ∧ K.faces.Finite ∧
        (∀ T ∈ K.facets, T.card = d + 1) ∧ ∀ T ∈ K.facets,
          interior (convexHull ℝ (T : Set (Euc (Fin d)))) ⊆ (Omega : Set (Euc (Fin d))) := by rfl
/-- The underlying space of a conforming simplicial triangulation of `Omega` is compact. -/
theorem IsConformingTriangulation.isCompact_space {Omega : Opens (Euc (Fin d))}
    {K : SimplicialComplex ℝ (Euc (Fin d))} (hK : K.IsConformingTriangulation Omega) :
    IsCompact K.space := by
  rw [K.space_eq_biUnion_facetFinset hK.2.1]
  exact K.facetFinset.isCompact_biUnion fun T _ ↦ T.finite_toSet.isCompact_convexHull ℝ
/-- Any open set admitting a conforming simplicial triangulation is bounded. -/
theorem IsConformingTriangulation.isBounded {Omega : Opens (Euc (Fin d))}
    {K : SimplicialComplex ℝ (Euc (Fin d))} (hK : K.IsConformingTriangulation Omega) :
    Bornology.IsBounded (Omega : Set (Euc (Fin d))) :=
  (hK.1 ▸ hK.isCompact_space : IsCompact (closure (Omega : Set _))).isBounded.subset subset_closure
/-- If `Omega` is nonempty and `K` conforms to `Omega`, then `K.facetFinset` is nonempty. -/
theorem IsConformingTriangulation.facetFinset_nonempty {Omega : Opens (Euc (Fin d))}
    {K : SimplicialComplex ℝ (Euc (Fin d))} (hOmega : (Omega : Set (Euc (Fin d))).Nonempty)
    (hK : K.IsConformingTriangulation Omega) : K.facetFinset.Nonempty := by
  obtain ⟨x, hx⟩ := hOmega
  have hxsp : x ∈ K.space := hK.1.symm ▸ subset_closure hx
  rw [K.space_eq_biUnion_facetFinset hK.2.1, mem_iUnion₂] at hxsp
  obtain ⟨T, hT, -⟩ := hxsp; exact ⟨T, hT⟩
end ConformingTriangulation
end Geometry.SimplicialComplex

/-! ### 2. Simplex Geometry, Shape Regularity, and Conforming Lagrange Spaces -/

namespace FiniteElement
section SimplexGeometry
variable {d : ℕ}
/-- Euclidean diameter `Metric.diam (convexHull ℝ T)` of a simplex vertex finset `T` in `ℝ^d`. -/
noncomputable def simplexDiam (T : Finset (Euc (Fin d))) : ℝ :=
  Metric.diam (convexHull ℝ (T : Set (Euc (Fin d))))
theorem simplexDiam_def (T : Finset (Euc (Fin d))) :
    simplexDiam T = Metric.diam (convexHull ℝ (T : Set (Euc (Fin d)))) := by rfl
@[simp] theorem simplexDiam_nonneg (T : Finset (Euc (Fin d))) : 0 ≤ simplexDiam T :=
  Metric.diam_nonneg
/-- `d`-dimensional Lebesgue volume `(volume (convexHull ℝ T)).toReal` of `T` in `ℝ^d`. -/
noncomputable def simplexVolume (T : Finset (Euc (Fin d))) : ℝ :=
  (volume (convexHull ℝ (T : Set (Euc (Fin d))))).toReal
theorem simplexVolume_def (T : Finset (Euc (Fin d))) :
    simplexVolume T = (volume (convexHull ℝ (T : Set (Euc (Fin d))))).toReal := by rfl
@[simp] theorem simplexVolume_nonneg (T : Finset (Euc (Fin d))) : 0 ≤ simplexVolume T :=
  ENNReal.toReal_nonneg
/-- Barycenter `T.centerMass (fun _ ↦ 1) id` of a vertex finset `T` in `ℝ^d`. -/
noncomputable def simplexCentroid (T : Finset (Euc (Fin d))) : Euc (Fin d) :=
  T.centerMass (fun _ ↦ (1 : ℝ)) id
theorem simplexCentroid_def (T : Finset (Euc (Fin d))) :
    simplexCentroid T = T.centerMass (fun _ ↦ (1 : ℝ)) id := by rfl
/-- On any nonempty vertex finset `T`, `simplexCentroid T` coincides with `T.centroid ℝ id`. -/
theorem simplexCentroid_eq_centroid {T : Finset (Euc (Fin d))} (hT : T.Nonempty) :
    simplexCentroid T = T.centroid ℝ id := by
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  rw [T.centroid_eq_centerMass hT, simplexCentroid_def, Finset.centerMass, Finset.centerMass]
  simp only [Finset.centroidWeights_apply, Finset.sum_const, nsmul_eq_mul, mul_one, id_eq,
    one_smul, mul_inv_cancel₀ hcard, inv_one]; exact Finset.smul_sum
/-- `γ`-shape regularity: `0 < γ` and `simplexDiam T ≤ γ * simplexVolume T ^ (1 / d)` on facets. -/
def IsShapeRegularWith (K : Geometry.SimplicialComplex ℝ (Euc (Fin d))) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ T ∈ K.facets, simplexDiam T ≤ γ * simplexVolume T ^ (1 / (d : ℝ))
theorem isShapeRegularWith_def (K : Geometry.SimplicialComplex ℝ (Euc (Fin d))) (γ : ℝ) :
    IsShapeRegularWith K γ =
      (0 < γ ∧ ∀ T ∈ K.facets, simplexDiam T ≤ γ * simplexVolume T ^ (1 / (d : ℝ))) := by rfl
theorem isShapeRegularWith_iff
    {K : Geometry.SimplicialComplex ℝ (Euc (Fin d))} {γ : ℝ} : IsShapeRegularWith K γ ↔
      0 < γ ∧ ∀ T ∈ K.facets, simplexDiam T ≤ γ * simplexVolume T ^ (1 / (d : ℝ)) := by rfl
/-- For an affinely independent `T` of cardinality `d + 1` in `ℝ^d`, `simplexCentroid T` lies in
`interior (convexHull ℝ T)`. -/
theorem simplexCentroid_mem_interior_convexHull {T : Finset (Euc (Fin d))}
    (haff : AffineIndependent ℝ ((↑) : T → Euc (Fin d))) (hcard : T.card = d + 1) :
    simplexCentroid T ∈ interior (convexHull ℝ (T : Set (Euc (Fin d)))) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty T := hTne.coe_sort
  have hc : simplexCentroid T ∈ intrinsicInterior ℝ (convexHull ℝ (T : Set (Euc (Fin d)))) := by
    rw [simplexCentroid_eq_centroid hTne, ← Finset.centroid_univ, ← Finset.setOfPred_mem,
      ← Subtype.range_coe_subtype]
    exact haff.centroid_mem_intrinsicInterior_convexHull
  have hfinrank : Module.finrank ℝ (vectorSpan ℝ (T : Set (Euc (Fin d)))) = d := by
    have hv := haff.finrank_vectorSpan (by simpa using hcard : Fintype.card T = d + 1)
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hv
  have hvtop : vectorSpan ℝ (T : Set (Euc (Fin d))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hfinrank.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨x₀, hx₀⟩ := hTne
  have hall : ∀ y : Euc (Fin d), y ∈ affineSpan ℝ (convexHull ℝ (T : Set (Euc (Fin d)))) := by
    intro y; rw [affineSpan_convexHull]
    have hy : y -ᵥ x₀ ∈ (affineSpan ℝ (T : Set (Euc (Fin d)))).direction := by
      rw [direction_affineSpan, hvtop]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hy
      (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hx₀))
  exact mem_interior_iff_mem_nhds.mpr
    ((TauCeti.mem_intrinsicInterior_iff_eventually.mp hc).2.mono fun y hy ↦ hy (hall y))
/-- Any affinely independent `T` of cardinality `d + 1` in `ℝ^d` has nonempty Euclidean interior. -/
theorem nonempty_interior_convexHull {T : Finset (Euc (Fin d))}
    (haff : AffineIndependent ℝ ((↑) : T → Euc (Fin d))) (hcard : T.card = d + 1) :
    (interior (convexHull ℝ (T : Set (Euc (Fin d))))).Nonempty :=
  ⟨simplexCentroid T, simplexCentroid_mem_interior_convexHull haff hcard⟩
/-- Any affinely independent `T` of cardinality `d + 1` in `ℝ^d` has positive volume. -/
theorem simplexVolume_pos {T : Finset (Euc (Fin d))}
    (haff : AffineIndependent ℝ ((↑) : T → Euc (Fin d))) (hcard : T.card = d + 1) :
    0 < simplexVolume T := by
  have hpos : 0 < volume (convexHull ℝ (T : Set (Euc (Fin d)))) :=
    (isOpen_interior.measure_pos volume (nonempty_interior_convexHull haff hcard)).trans_le
      (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' (T.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
end SimplexGeometry
section ConformingLagrange
variable {d p : ℕ} {Omega : Opens (Euc (Fin d))} {K : Geometry.SimplicialComplex ℝ (Euc (Fin d))}
/-- Every polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p` is smooth of
arbitrary order `n`. -/
theorem contDiff_of_mem_polyFunSubmodule {P : Euc (Fin d) → ℝ}
    (hP : P ∈ Module.polyFunSubmodule (Euc (Fin d)) p) {n : WithTop ℕ∞} :
    ContDiff ℝ n P := by
  have hq : ∀ q : MvPolynomial (Fin d) ℝ,
      ContDiff ℝ n (fun x : Euc (Fin d) ↦ MvPolynomial.eval x.ofLp q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const (c := a)
    | add q₁ q₂ ih₁ ih₂ => simpa [map_add] using ih₁.add ih₂
    | mul_X q' i ih => simpa [map_mul] using ih.mul (EuclideanSpace.proj i).contDiff
  obtain ⟨q, -, hPq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hP
  exact (funext hPq : P = _) ▸ hq q
/-- Every polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p` is
continuous. -/
theorem continuous_of_mem_polyFunSubmodule {P : Euc (Fin d) → ℝ}
    (hP : P ∈ Module.polyFunSubmodule (Euc (Fin d)) p) : Continuous P :=
  (contDiff_of_mem_polyFunSubmodule hP (n := (⊤ : ℕ∞))).continuous
private lemma polyFun_eq_of_ae_eq_on_nonempty_open {U : Set (Euc (Fin d))}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {P₁ P₂ : Euc (Fin d) → ℝ}
    (hP₁ : P₁ ∈ Module.polyFunSubmodule (Euc (Fin d)) p)
    (hP₂ : P₂ ∈ Module.polyFunSubmodule (Euc (Fin d)) p)
    (hae : ∀ᵐ x ∂(volume.restrict U), P₁ x = P₂ x) : P₁ = P₂ := by
  have heqOn : Set.EqOn P₁ P₂ U := fun x hx ↦ by
    by_contra hne
    have hWopen : IsOpen (U ∩ {y | P₁ y ≠ P₂ y}) :=
      hUopen.inter (isOpen_ne_fun (continuous_of_mem_polyFunSubmodule hP₁)
        (continuous_of_mem_polyFunSubmodule hP₂))
    have hWzero : volume (U ∩ {y | P₁ y ≠ P₂ y}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' hUopen.measurableSet).mp hae] with y hy ⟨hyU, hyne⟩
      exact hyne (hy hyU)
    exact (hWopen.measure_pos volume ⟨x, hx, hne⟩).ne' hWzero
  obtain ⟨c, hc⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen c hc
  have hrpos : 0 < r := hr
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hrpos
  let pts : Fin (d + 1) → Euc (Fin d) :=
    Fin.lastCases c (fun j ↦ c + ε • EuclideanSpace.single j 1)
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts (Fin.last d),
      ← linearIndependent_equiv (finSuccAboveEquiv (Fin.last d))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hj := congrFun (congrArg WithLp.ofLp hg) j
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_last, pts,
      Fin.lastCases_last, Fin.lastCases_castSucc, vsub_eq_sub, add_sub_cancel_left,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hj
    have hsingle : ∀ k : Fin d, (EuclideanSpace.single k (1 : ℝ)).ofLp j =
        if j = k then 1 else 0 := fun k ↦ by simp
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hj
    exact mul_eq_zero.mp hj |>.resolve_right hε.ne'
  let S : Affine.Simplex ℝ (Euc (Fin d)) d := ⟨pts, hind⟩
  have hpts_ball : Set.range S.points ⊆ Metric.ball c r := by
    rw [show S.points = pts from rfl]; rintro _ ⟨i, rfl⟩
    refine i.lastCases (by simp [pts, hrpos]) fun j ↦ ?_
    simp only [pts, Fin.lastCases_castSucc, Metric.mem_ball, dist_self_add_left,
      norm_smul, Real.norm_of_nonneg hε.le, PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hrpos
  have hnode_U : ∀ α : MvPolynomial.PrincipalLattice d p, S.principalNode α ∈ U := fun α ↦ by
    refine hball (convexHull_min hpts_ball (convex_ball c r) ?_)
    rw [Affine.Simplex.principalNode_def]
    exact affineCombination_mem_convexHull (fun i _ ↦ Affine.Simplex.principalWeights_nonneg α i)
      (Affine.Simplex.sum_principalWeights α)
  exact sub_eq_zero.mp <|
    S.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero (sub_mem hP₁ hP₂) fun α ↦ by
      simp [heqOn (hnode_U α)]
private lemma value_zero_ae_on_inter (T : Finset (Euc (Fin d))) :
    ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set (Euc (Fin d))))),
      TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) x = 0 := by
  have h0 : TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) =
      0 := by rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_left : (Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _) ⊆ Omega)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (Euc (Fin d)))))] with x hx
  rw [h0]; exact hx
private lemma value_add_ae_on_inter (u v : TauCeti.W1p0 volume Omega 2)
    (T : Finset (Euc (Fin d))) :
    ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set (Euc (Fin d))))),
      TauCeti.W1p.value ((u + v : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) x =
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x +
          TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_left : (Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _) ⊆ Omega)
    (TauCeti.W1p.value_add_ae (u : TauCeti.W1p volume Omega 2)
      (v : TauCeti.W1p volume Omega 2))] with x hx
  rw [Submodule.coe_add u v]; exact hx
private lemma value_smul_ae_on_inter (c : ℝ) (v : TauCeti.W1p0 volume Omega 2)
    (T : Finset (Euc (Fin d))) :
    ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set (Euc (Fin d))))),
      TauCeti.W1p.value ((c • v : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) x =
        c * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_left : (Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _) ⊆ Omega)
    (TauCeti.W1p.value_smul_ae c (v : TauCeti.W1p volume Omega 2))] with x hx
  rw [Submodule.coe_smul_of_tower c v]; exact hx
private def MemConformingLagrange (Omega : Opens (Euc (Fin d)))
    (K : Geometry.SimplicialComplex ℝ (Euc (Fin d))) (p : ℕ)
    (v : TauCeti.W1p0 volume Omega 2) : Prop :=
  ∀ T ∈ K.facets, ∃ P ∈ Module.polyFunSubmodule (Euc (Fin d)) p,
    ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set (Euc (Fin d))))),
      TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x = P x
private lemma add_memConformingLagrange {u v : TauCeti.W1p0 volume Omega 2}
    (hu : MemConformingLagrange Omega K p u) (hv : MemConformingLagrange Omega K p v) :
    MemConformingLagrange Omega K p (u + v) := fun T hT ↦ by
  obtain ⟨Pu, hPu, haeu⟩ := hu T hT; obtain ⟨Pv, hPv, haev⟩ := hv T hT
  refine ⟨Pu + Pv, (Module.polyFunSubmodule (Euc (Fin d)) p).add_mem hPu hPv, ?_⟩
  filter_upwards [value_add_ae_on_inter u v T, haeu, haev] with x hx hxu hxv
  rw [hx, hxu, hxv, Pi.add_apply]
private lemma smul_memConformingLagrange (c : ℝ) {v : TauCeti.W1p0 volume Omega 2}
    (hv : MemConformingLagrange Omega K p v) : MemConformingLagrange Omega K p (c • v) :=
  fun T hT ↦ by
    obtain ⟨Pv, hPv, haev⟩ := hv T hT
    refine ⟨c • Pv, (Module.polyFunSubmodule (Euc (Fin d)) p).smul_mem c hPv, ?_⟩
    filter_upwards [value_smul_ae_on_inter c v T, haev] with x hx hxv
    rw [hx, hxv, Pi.smul_apply, smul_eq_mul]
/-- The conforming degree-`p` Lagrange finite element subspace `𝒳(Ω, K, p) ≤ H¹₀(Ω)` consisting of
all `v ∈ W^{1,2}_0(Ω)` whose restriction to `Ω ∩ conv(T)` agrees almost everywhere with a polynomial
in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p` on every facet `T ∈ K.facets`. -/
noncomputable def conformingLagrangeSubmodule (Omega : Opens (Euc (Fin d)))
    (K : Geometry.SimplicialComplex ℝ (Euc (Fin d))) (p : ℕ) :
    Submodule ℝ (TauCeti.W1p0 volume Omega 2) where
  carrier := {v : TauCeti.W1p0 volume Omega 2 | MemConformingLagrange Omega K p v}
  zero_mem' T _ := ⟨0, (Module.polyFunSubmodule (Euc (Fin d)) p).zero_mem, value_zero_ae_on_inter T⟩
  add_mem' hu hv := add_memConformingLagrange hu hv
  smul_mem' c _ hv := smul_memConformingLagrange c hv
theorem conformingLagrangeSubmodule_def (Omega : Opens (Euc (Fin d)))
    (K : Geometry.SimplicialComplex ℝ (Euc (Fin d))) (p : ℕ) :
    (conformingLagrangeSubmodule Omega K p : Set (TauCeti.W1p0 volume Omega 2)) =
      {v : TauCeti.W1p0 volume Omega 2 | ∀ T ∈ K.facets,
        ∃ P ∈ Module.polyFunSubmodule (Euc (Fin d)) p,
          ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _))),
            TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x = P x} := by rfl
theorem mem_conformingLagrangeSubmodule_iff {v : TauCeti.W1p0 volume Omega 2} :
    v ∈ conformingLagrangeSubmodule Omega K p ↔ ∀ T ∈ K.facets,
      ∃ P ∈ Module.polyFunSubmodule (Euc (Fin d)) p,
        ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _))),
          TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x = P x := by rfl
/-- Canonical polynomial representative `P_{v, T} ∈ ℙ_p(ℝ^d)` of
`v : conformingLagrangeSubmodule Omega K p` on `T ∈ K.facets` (defaulting to `0` off `K.facets`). -/
noncomputable def facetPoly (v : conformingLagrangeSubmodule Omega K p)
    (T : Finset (Euc (Fin d))) : Euc (Fin d) → ℝ := by
  classical
  exact if hT : T ∈ K.facets then (mem_conformingLagrangeSubmodule_iff.mp v.2 T hT).choose else 0
theorem facetPoly_def (v : conformingLagrangeSubmodule Omega K p) (T : Finset (Euc (Fin d))) :
    facetPoly v T = (by classical exact if hT : T ∈ K.facets then
      (mem_conformingLagrangeSubmodule_iff.mp v.2 T hT).choose else 0) := by rfl
theorem facetPoly_mem (v : conformingLagrangeSubmodule Omega K p) (T : Finset (Euc (Fin d))) :
    facetPoly v T ∈ Module.polyFunSubmodule (Euc (Fin d)) p := by
  classical rw [facetPoly_def]; split_ifs with hT
  · exact (mem_conformingLagrangeSubmodule_iff.mp v.2 T hT).choose_spec.1
  · exact (Module.polyFunSubmodule (Euc (Fin d)) p).zero_mem
theorem facetPoly_ae_eq (v : conformingLagrangeSubmodule Omega K p)
    {T : Finset (Euc (Fin d))} (hT : T ∈ K.facets) :
    ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set (Euc (Fin d))))),
      TauCeti.W1p.value (v.1 : TauCeti.W1p volume Omega 2) x = facetPoly v T x := by
  classical rw [facetPoly_def]; split_ifs
  exact (mem_conformingLagrangeSubmodule_iff.mp v.2 T hT).choose_spec.2
/-- Uniqueness of `facetPoly`: on any conforming triangulation `K` of `Omega` and facet
`T ∈ K.facets`, any polynomial `P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p` agreeing
almost everywhere with `v` on `Omega ∩ conv(T)` equals `facetPoly v T`. -/
theorem facetPoly_unique (hK : K.IsConformingTriangulation Omega)
    (v : conformingLagrangeSubmodule Omega K p) {T : Finset (Euc (Fin d))} (hT : T ∈ K.facets)
    {P : Euc (Fin d) → ℝ} (hP : P ∈ Module.polyFunSubmodule (Euc (Fin d)) p)
    (hae : ∀ᵐ x ∂(volume.restrict ((Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _))),
      TauCeti.W1p.value (v.1 : TauCeti.W1p volume Omega 2) x = P x) : P = facetPoly v T := by
  have hsub : interior (convexHull ℝ (T : Set (Euc (Fin d)))) ⊆
      (Omega : Set (Euc (Fin d))) ∩ convexHull ℝ (T : Set _) :=
    subset_inter (hK.2.2.2 T hT) interior_subset
  refine polyFun_eq_of_ae_eq_on_nonempty_open isOpen_interior
    (nonempty_interior_convexHull (K.indep (K.facets_subset hT)) (hK.2.2.1 T hT))
    hP (facetPoly_mem v T) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_of_ae_restrict_of_subset hsub (facetPoly_ae_eq v hT)] with _ hx₁ hx₂
  exact hx₁.symm.trans hx₂
theorem facetPoly_of_notMem (v : conformingLagrangeSubmodule Omega K p)
    {T : Finset (Euc (Fin d))} (hT : T ∉ K.facets) : facetPoly v T = 0 := by
  classical rw [facetPoly_def]; split_ifs; rfl
theorem facetPoly_zero (hK : K.IsConformingTriangulation Omega)
    (T : Finset (Euc (Fin d))) : facetPoly (0 : conformingLagrangeSubmodule Omega K p) T = 0 := by
  by_cases hT : T ∈ K.facets
  · exact (facetPoly_unique hK 0 hT (Module.polyFunSubmodule (Euc (Fin d)) p).zero_mem
      (by simpa only [Submodule.coe_zero, Pi.zero_apply] using
        value_zero_ae_on_inter (Omega := Omega) T)).symm
  · exact facetPoly_of_notMem (0 : conformingLagrangeSubmodule Omega K p) hT
theorem facetPoly_add (hK : K.IsConformingTriangulation Omega)
    (u v : conformingLagrangeSubmodule Omega K p) (T : Finset (Euc (Fin d))) :
    facetPoly (u + v) T = facetPoly u T + facetPoly v T := by
  by_cases hT : T ∈ K.facets
  · symm
    refine facetPoly_unique hK (u + v) hT ((Module.polyFunSubmodule (Euc (Fin d)) p).add_mem
      (facetPoly_mem u T) (facetPoly_mem v T)) ?_
    have huv := congrArg Subtype.val (Submodule.coe_add u v)
    filter_upwards [value_add_ae_on_inter u.1 v.1 T, facetPoly_ae_eq u hT,
      facetPoly_ae_eq v hT] with x hx hxu hxv
    rw [congrArg (fun w : TauCeti.W1p volume Omega 2 ↦ TauCeti.W1p.value w x) huv,
      hx, hxu, hxv, Pi.add_apply]
  · rw [facetPoly_of_notMem (u + v) hT, facetPoly_of_notMem u hT, facetPoly_of_notMem v hT,
      add_zero]
theorem facetPoly_smul (hK : K.IsConformingTriangulation Omega) (c : ℝ)
    (v : conformingLagrangeSubmodule Omega K p) (T : Finset (Euc (Fin d))) :
    facetPoly (c • v) T = c • facetPoly v T := by
  by_cases hT : T ∈ K.facets
  · symm
    refine facetPoly_unique hK (c • v) hT
      ((Module.polyFunSubmodule (Euc (Fin d)) p).smul_mem c (facetPoly_mem v T)) ?_
    have hcv := congrArg Subtype.val (Submodule.coe_smul_of_tower c v)
    filter_upwards [value_smul_ae_on_inter c v.1 T, facetPoly_ae_eq v hT] with x hx hxv
    rw [congrArg (fun w : TauCeti.W1p volume Omega 2 ↦ TauCeti.W1p.value w x) hcv,
      hx, hxv, Pi.smul_apply, smul_eq_mul]
  · rw [facetPoly_of_notMem (c • v) hT, facetPoly_of_notMem v hT, smul_zero]
theorem facetPoly_sub (hK : K.IsConformingTriangulation Omega)
    (u v : conformingLagrangeSubmodule Omega K p) (T : Finset (Euc (Fin d))) :
    facetPoly (u - v) T = facetPoly u T - facetPoly v T := by
  rw [sub_eq_add_neg, facetPoly_add hK, ← neg_one_smul ℝ v, facetPoly_smul hK,
    neg_one_smul, sub_eq_add_neg]
/-- When a refined facet `T' ∈ K'.facets` lies inside a coarse facet `T ∈ K.facets` and `v'` agrees
with `v` in `H¹₀(Ω)`, their canonical facet polynomials coincide: `facetPoly v' T' = facetPoly v T`.
-/
theorem facetPoly_eq_of_convexHull_subset {K' : Geometry.SimplicialComplex ℝ (Euc (Fin d))}
    (hK' : K'.IsConformingTriangulation Omega) {v' : conformingLagrangeSubmodule Omega K' p}
    {v : conformingLagrangeSubmodule Omega K p} (hvv : v'.1 = v.1)
    {T' T : Finset (Euc (Fin d))} (hT' : T' ∈ K'.facets) (hT : T ∈ K.facets)
    (hsub : convexHull ℝ (T' : Set (Euc (Fin d))) ⊆ convexHull ℝ (T : Set (Euc (Fin d)))) :
    facetPoly v' T' = facetPoly v T := by
  refine (facetPoly_unique hK' v' hT' (facetPoly_mem v T) ?_).symm
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_right _ hsub) (facetPoly_ae_eq v hT)] with _ hx; simpa [hvv] using hx
private noncomputable def facetPolyLM (hK : K.IsConformingTriangulation Omega) :
    conformingLagrangeSubmodule Omega K p →ₗ[ℝ]
      (K.facetFinset → Module.polyFunSubmodule (Euc (Fin d)) p) where
  toFun v T := ⟨facetPoly v T.1, facetPoly_mem v T.1⟩
  map_add' u v := by ext T x; exact congrFun (facetPoly_add hK u v T.1) x
  map_smul' c v := by ext T x; exact congrFun (facetPoly_smul hK c v T.1) x
private lemma facetPolyLM_injective (hK : K.IsConformingTriangulation Omega) :
    Function.Injective (facetPolyLM (p := p) hK) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have hcov : (Omega : Set (Euc (Fin d))) = ⋃ T ∈ (K.facetFinset : Set (Finset (Euc (Fin d)))),
      ((Omega : Set _) ∩ convexHull ℝ (T : Set _)) := by
    ext x; simp only [mem_iUnion, Finset.mem_coe, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hxsp : x ∈ K.space := hK.1.symm ▸ subset_closure hx
    rw [K.space_eq_biUnion_facetFinset hK.2.1, mem_iUnion₂] at hxsp
    obtain ⟨T, hT, hxT⟩ := hxsp; exact ⟨T, hT, hx, hxT⟩
  have hae_all : ∀ T ∈ (K.facetFinset : Set (Finset (Euc (Fin d)))),
      ∀ᵐ x ∂(volume.restrict ((Omega : Set _) ∩ convexHull ℝ (T : Set _))),
        TauCeti.W1p.value (v.1 : TauCeti.W1p volume Omega 2) x = 0 := fun T hT ↦ by
    have hP0 : facetPoly v T = 0 := congrArg Subtype.val (congrFun hv ⟨T, hT⟩)
    filter_upwards [facetPoly_ae_eq v ((K.mem_facetFinset_iff hK.2.1).mp hT)] with x hx
    rw [hx, hP0, Pi.zero_apply]
  have hae_union := (ae_restrict_biUnion_iff _ K.facetFinset.finite_toSet.countable _).mpr hae_all
  rw [← hcov] at hae_union
  have hval0 : TauCeti.W1p.value (v.1 : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) := by
    rw [show TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 by
      rw [← TauCeti.W1p.valueL_apply, map_zero]]
    exact Lp.ext (Filter.EventuallyEq.trans hae_union
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (Euc (Fin d))))).symm)
  exact Subtype.ext (Subtype.ext (TauCeti.W1p.ext_value hval0))
/-- For every conforming simplicial triangulation `K` of `Omega` and degree `p : ℕ`,
`conformingLagrangeSubmodule Omega K p` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_conformingLagrangeSubmodule (hK : K.IsConformingTriangulation Omega)
    (p : ℕ) : FiniteDimensional ℝ (conformingLagrangeSubmodule Omega K p) :=
  Module.Finite.of_injective (facetPolyLM hK) (facetPolyLM_injective hK)
section ClosedComplete
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
/-- Every conforming Lagrange subspace `conformingLagrangeSubmodule Omega K p` is closed in
`H¹₀(Ω)`. -/
theorem isClosed_conformingLagrangeSubmodule (hK : K.IsConformingTriangulation Omega) (p : ℕ) :
    IsClosed (conformingLagrangeSubmodule Omega K p : Set (TauCeti.W1p0 volume Omega 2)) := by
  have : FiniteDimensional ℝ (conformingLagrangeSubmodule Omega K p) :=
    finiteDimensional_conformingLagrangeSubmodule hK p
  exact (conformingLagrangeSubmodule Omega K p).isClosed_of_finiteDimensional
/-- Every conforming Lagrange subspace `conformingLagrangeSubmodule Omega K p` is complete in the
inherited `H¹₀(Ω)` norm. -/
theorem completeSpace_conformingLagrangeSubmodule (hK : K.IsConformingTriangulation Omega)
    (p : ℕ) : CompleteSpace (conformingLagrangeSubmodule Omega K p) :=
  (isClosed_conformingLagrangeSubmodule hK p).completeSpace_coe
end ClosedComplete
/-- Subdivision nestedness: if `K` has finitely many faces and `K'` is a subdivision of `K`, then
`conformingLagrangeSubmodule Omega K p ≤ conformingLagrangeSubmodule Omega K' p`. -/
theorem conformingLagrangeSubmodule_mono_of_isSubdivision
    {K' : Geometry.SimplicialComplex ℝ (Euc (Fin d))}
    (hK : K.faces.Finite) (hsub : K'.IsSubdivision K) (p : ℕ) :
    conformingLagrangeSubmodule Omega K p ≤ conformingLagrangeSubmodule Omega K' p := by
  intro v hv T' hT'
  obtain ⟨s, hs, hT's⟩ := hsub.exists_convexHull_subset (K'.facets_subset hT')
  obtain ⟨T, hT, hsT⟩ := K.exists_mem_facets_subset hK hs
  obtain ⟨P, hP, hae⟩ := hv T hT
  exact ⟨P, hP, ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_right _ (hT's.trans (convexHull_mono (Finset.coe_subset.mpr hsT)))) hae⟩
/-- Bisection growth bound: if every refined element `T ∈ T_H \ T_h` has at least two distinct
children `c₁, c₂ ∈ T_h \ T_H` mapped back to `T` by a parent map `π`, then
`T_H.card + (T_H \ T_h).card ≤ T_h.card`. -/
theorem card_add_sdiff_le_of_two_children {α : Type*} [DecidableEq α] (T_H T_h : Finset α)
    (π : ↥(T_h \ T_H) → ↥(T_H \ T_h))
    (hchildren : ∀ T : ↥(T_H \ T_h), ∃ c₁ c₂ : ↥(T_h \ T_H), c₁ ≠ c₂ ∧ π c₁ = T ∧ π c₂ = T) :
    T_H.card + (T_H \ T_h).card ≤ T_h.card := by
  have hfib : 2 * (T_H \ T_h).card ≤ (T_h \ T_H).card := by
    have hsum : (T_h \ T_H).card =
        ∑ T : ↥(T_H \ T_h), (Finset.univ.filter (fun c : ↥(T_h \ T_H) ↦ π c = T)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
    calc 2 * (T_H \ T_h).card = ∑ _ : ↥(T_H \ T_h), 2 := by simp [mul_comm]
      _ ≤ ∑ T : ↥(T_H \ T_h), (Finset.univ.filter (fun c : ↥(T_h \ T_H) ↦ π c = T)).card :=
          Finset.sum_le_sum fun T _ ↦ by
            obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := hchildren T
            exact Finset.one_lt_card.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩,
              c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩, hne⟩
      _ = (T_h \ T_H).card := hsum.symm
  have hsplit_H := Finset.card_inter_add_card_sdiff T_H T_h
  have hsplit_h := Finset.card_inter_add_card_sdiff T_h T_H
  rw [Finset.inter_comm T_h T_H] at hsplit_h; omega

end ConformingLagrange

end FiniteElement

/-! ### 3. Newest-Vertex Bisection Hierarchy Interface -/

namespace Geometry.SimplicialComplex
section NVB
section StepDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Single newest-vertex bisection step `K₂ = refine K₁ M` for `M ⊆ K₁.facetFinset`. -/
def NVBStep (refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E)
    (K₁ K₂ : SimplicialComplex ℝ E) : Prop := ∃ M ⊆ K₁.facetFinset, K₂ = refine K₁ M
theorem nvbStep_def (refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E)
    (K₁ K₂ : SimplicialComplex ℝ E) :
    NVBStep refine K₁ K₂ = (∃ M ⊆ K₁.facetFinset, K₂ = refine K₁ M) := by rfl
theorem nvbStep_iff
    {refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E}
    {K₁ K₂ : SimplicialComplex ℝ E} :
    NVBStep refine K₁ K₂ ↔ ∃ M ⊆ K₁.facetFinset, K₂ = refine K₁ M := by rfl
/-- Reflexive-transitive closure `K_h ∈ 𝕋(K_H)` of `NVBStep refine`. -/
def IsNVBRefinement (refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E)
    (K_H K_h : SimplicialComplex ℝ E) : Prop := Relation.ReflTransGen (NVBStep refine) K_H K_h
theorem isNVBRefinement_def
    (refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E)
    (K_H K_h : SimplicialComplex ℝ E) :
    IsNVBRefinement refine K_H K_h = Relation.ReflTransGen (NVBStep refine) K_H K_h := by rfl
@[refl] theorem IsNVBRefinement.refl
    {refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E}
    (K : SimplicialComplex ℝ E) : IsNVBRefinement refine K K := Relation.ReflTransGen.refl
theorem IsNVBRefinement.trans
    {refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E}
    {K₁ K₂ K₃ : SimplicialComplex ℝ E}
    (h₁₂ : IsNVBRefinement refine K₁ K₂) (h₂₃ : IsNVBRefinement refine K₂ K₃) :
    IsNVBRefinement refine K₁ K₃ := Relation.ReflTransGen.trans h₁₂ h₂₃
theorem IsNVBRefinement.single
    {refine : SimplicialComplex ℝ E → Finset (Finset E) → SimplicialComplex ℝ E}
    {K₁ K₂ : SimplicialComplex ℝ E} (h : NVBStep refine K₁ K₂) : IsNVBRefinement refine K₁ K₂ :=
  Relation.ReflTransGen.single h
end StepDefs
/-- Newest-vertex bisection refinement hierarchy on an open set `Omega ⊆ ℝ^d` starting from an
initial conforming simplicial triangulation `K₀`, bundling `cShape > 0`, `cSon ≥ 2`, `cMesh ≥ 1`,
and `refine` together with conformity and uniform shape regularity, marked subdivision and volume
halving, bounded son count, binary overlay, and mesh closure. -/
structure NVBHierarchy {d : ℕ} (Omega : Opens (Euc (Fin d)))
    (K₀ : SimplicialComplex ℝ (Euc (Fin d))) where
  /-- Uniform shape-regularity constant `C_shape > 0`. -/
  cShape : ℝ
  /-- Single-step child-bound constant `C_son ≥ 2`. -/
  cSon : ℝ
  /-- Cumulative mesh-closure constant `C_mesh ≥ 1`. -/
  cMesh : ℝ
  /-- Marked newest-vertex bisection operator `refine K M`. -/
  refine : SimplicialComplex ℝ (Euc (Fin d)) →
    Finset (Finset (Euc (Fin d))) → SimplicialComplex ℝ (Euc (Fin d))
  /-- Strict positivity `0 < cShape`. -/
  cShape_pos : 0 < cShape
  /-- Lower bound `2 ≤ cSon`. -/
  two_le_cSon : 2 ≤ cSon
  /-- Lower bound `1 ≤ cMesh`. -/
  one_le_cMesh : 1 ≤ cMesh
  /-- Every admissible mesh `K ∈ 𝕋(K₀)` is a conforming simplicial triangulation of `Omega`. -/
  isConforming : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → K.IsConformingTriangulation Omega
  /-- Every admissible mesh `K ∈ 𝕋(K₀)` is `cShape`-shape-regular. -/
  isShapeRegular : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → FiniteElement.IsShapeRegularWith K cShape
  /-- Refining an admissible mesh with `∅` leaves it unchanged. -/
  refine_empty : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → refine K ∅ = K
  /-- For every admissible `K` and `M ⊆ K.facetFinset`, `refine K M` is a subdivision of `K`. -/
  refine_isSubdivision : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K →
    ∀ ⦃M⦄, M ⊆ K.facetFinset → (refine K M).IsSubdivision K
  /-- Every marked facet `T ∈ M` is strictly refined (`M ⊆ ℱ(K) \ ℱ(refine K M)`). -/
  marked_subset_sdiff : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K →
    ∀ ⦃M⦄, M ⊆ K.facetFinset → M ⊆ K.facetFinset \ (refine K M).facetFinset
  /-- Facet growth bound `|ℱ(K)| + |ℱ(K) \ ℱ(refine K M)| ≤ |ℱ(refine K M)|`. -/
  card_add_sdiff_le : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → ∀ ⦃M⦄, M ⊆ K.facetFinset →
    K.facetFinset.card + (K.facetFinset \ (refine K M).facetFinset).card ≤
      (refine K M).facetFinset.card
  /-- Every new child facet `T' ∈ ℱ(refine K M) \ ℱ(K)` lies inside a refined parent facet
  `T ∈ ℱ(K) \ ℱ(refine K M)` with at most half its volume. -/
  child_exists_parent_half_volume : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → ∀ ⦃M⦄, M ⊆ K.facetFinset →
    ∀ T' ∈ (refine K M).facetFinset \ K.facetFinset,
      ∃ T ∈ K.facetFinset \ (refine K M).facetFinset,
        convexHull ℝ (T' : Set (Euc (Fin d))) ⊆ convexHull ℝ (T : Set (Euc (Fin d))) ∧
          FiniteElement.simplexVolume T' ≤ (1 / 2 : ℝ) * FiniteElement.simplexVolume T
  /-- Bounded single-step son count `|ℱ(refine K M)| ≤ cSon * |ℱ(K)|`. -/
  card_refine_le : ∀ ⦃K⦄, IsNVBRefinement refine K₀ K → ∀ ⦃M⦄, M ⊆ K.facetFinset →
    ((refine K M).facetFinset.card : ℝ) ≤ cSon * (K.facetFinset.card : ℝ)
  /-- Existence of a common overlay `K_ov ∈ 𝕋(K₁) ∩ 𝕋(K₂)`. -/
  exists_overlay : ∀ ⦃K₁ K₂⦄, IsNVBRefinement refine K₀ K₁ → IsNVBRefinement refine K₀ K₂ →
    ∃ K_ov, IsNVBRefinement refine K₁ K_ov ∧ IsNVBRefinement refine K₂ K_ov ∧
      K_ov.facetFinset.card + K₀.facetFinset.card ≤ K₁.facetFinset.card + K₂.facetFinset.card
  /-- Cumulative mesh-closure bound `|ℱ(K_L)| - |ℱ(K₀)| ≤ cMesh * ∑_{l < L} |M_l|`. -/
  mesh_closure : ∀ (KSeq : ℕ → SimplicialComplex ℝ (Euc (Fin d)))
    (MSeq : ℕ → Finset (Finset (Euc (Fin d)))),
    KSeq 0 = K₀ → (∀ l, MSeq l ⊆ (KSeq l).facetFinset) →
    (∀ l, KSeq (l + 1) = refine (KSeq l) (MSeq l)) →
    ∀ L : ℕ, ((KSeq L).facetFinset.card : ℝ) - (K₀.facetFinset.card : ℝ) ≤
      cMesh * ∑ l ∈ Finset.range L, ((MSeq l).card : ℝ)
namespace NVBHierarchy
variable {d : ℕ} {Omega : Opens (Euc (Fin d))} {K₀ : SimplicialComplex ℝ (Euc (Fin d))}
  (H : NVBHierarchy Omega K₀) {K K_H K_h : SimplicialComplex ℝ (Euc (Fin d))}
/-- Predicate `K ∈ 𝕋(K₀)` expressing that `K` is an admissible triangulation in `H`. -/
def IsAdmissible (K : SimplicialComplex ℝ (Euc (Fin d))) : Prop := IsNVBRefinement H.refine K₀ K
theorem isAdmissible_def (K : SimplicialComplex ℝ (Euc (Fin d))) :
    H.IsAdmissible K = IsNVBRefinement H.refine K₀ K := by rfl
@[simp, grind =] theorem isAdmissible_iff : H.IsAdmissible K ↔ IsNVBRefinement H.refine K₀ K := by
  rfl
/-- Predicate `K_h ∈ 𝕋(K_H)` expressing that `K_h` is an NVB refinement of `K_H` under `H`. -/
def IsRefinement (K_H K_h : SimplicialComplex ℝ (Euc (Fin d))) : Prop :=
  IsNVBRefinement H.refine K_H K_h
theorem isRefinement_def (K_H K_h : SimplicialComplex ℝ (Euc (Fin d))) :
    H.IsRefinement K_H K_h = IsNVBRefinement H.refine K_H K_h := by rfl
@[simp, grind =] theorem isRefinement_iff :
    H.IsRefinement K_H K_h ↔ IsNVBRefinement H.refine K_H K_h := by rfl
/-- The initial triangulation `K₀` is admissible in `H`. -/
theorem isAdmissible_init : H.IsAdmissible K₀ := IsNVBRefinement.refl K₀
/-- Refining a triangulation by `M ⊆ K.facetFinset` yields an `H.IsRefinement` step. -/
theorem isRefinement_refine {M : Finset (Finset (Euc (Fin d)))} (hM : M ⊆ K.facetFinset) :
    H.IsRefinement K (H.refine K M) := IsNVBRefinement.single ⟨M, hM, rfl⟩
/-- Admissibility is closed under multi-step `H.IsRefinement`. -/
theorem isAdmissible_of_isRefinement (hH : H.IsAdmissible K_H) (hHh : H.IsRefinement K_H K_h) :
    H.IsAdmissible K_h := hH.trans hHh
/-- Refining an admissible triangulation `K` along `M ⊆ K.facetFinset` preserves admissibility. -/
theorem isAdmissible_refine (hK : H.IsAdmissible K) {M : Finset (Finset (Euc (Fin d)))}
    (hM : M ⊆ K.facetFinset) : H.IsAdmissible (H.refine K M) :=
  H.isAdmissible_of_isRefinement hK (H.isRefinement_refine hM)
/-- Every multi-step NVB refinement of an admissible mesh `K_H` is a subdivision. -/
theorem isSubdivision_of_isRefinement (hH : H.IsAdmissible K_H) (hHh : H.IsRefinement K_H K_h) :
    K_h.IsSubdivision K_H := by
  induction hHh with
  | refl => exact IsSubdivision.refl K_H
  | @tail K_m _ hHm hstep ih =>
    obtain ⟨M, hM, rfl⟩ := hstep; exact (H.refine_isSubdivision (hH.trans hHm) hM).trans ih
/-- Nestedness of conforming Lagrange spaces along any NVB refinement of an admissible `K_H`. -/
theorem conformingLagrangeSubmodule_mono (hH : H.IsAdmissible K_H)
    (hHh : H.IsRefinement K_H K_h) (p : ℕ) :
    FiniteElement.conformingLagrangeSubmodule Omega K_H p ≤
      FiniteElement.conformingLagrangeSubmodule Omega K_h p :=
  FiniteElement.conformingLagrangeSubmodule_mono_of_isSubdivision
    (H.isConforming hH).2.1 (H.isSubdivision_of_isRefinement hH hHh) p
/-- Facet count is monotonically nondecreasing along any NVB refinement of an admissible `K_H`. -/
theorem card_mono_of_isRefinement (hH : H.IsAdmissible K_H) (hHh : H.IsRefinement K_H K_h) :
    K_H.facetFinset.card ≤ K_h.facetFinset.card := by
  induction hHh with
  | refl => exact le_rfl
  | @tail K_m _ hHm hstep ih =>
    obtain ⟨M, hM, rfl⟩ := hstep
    exact ih.trans ((Nat.le_add_right _ _).trans (H.card_add_sdiff_le (hH.trans hHm) hM))
private lemma multi_step_sdiff_and_parent (hH : H.IsAdmissible K_H)
    (hHh : H.IsRefinement K_H K_h) :
    K_H.facetFinset.card + (K_H.facetFinset \ K_h.facetFinset).card ≤ K_h.facetFinset.card ∧
      ∀ T' ∈ K_h.facetFinset \ K_H.facetFinset, ∃ T ∈ K_H.facetFinset \ K_h.facetFinset,
        convexHull ℝ (T' : Set (Euc (Fin d))) ⊆ convexHull ℝ (T : Set (Euc (Fin d))) ∧
          FiniteElement.simplexVolume T' ≤ (1 / 2 : ℝ) * FiniteElement.simplexVolume T := by
  classical
  have hKH_conf := H.isConforming hH
  induction hHh with
  | refl => simp
  | @tail K_m _ hHm hstep ih =>
    obtain ⟨M, hM, rfl⟩ := hstep
    have hKm : H.IsAdmissible K_m := hH.trans hHm
    obtain ⟨hcard_m, hpar_m⟩ := ih
    have hno_reappear : ∀ T₀ ∈ K_H.facetFinset, T₀ ∈ (H.refine K_m M).facetFinset →
        T₀ ∈ K_m.facetFinset := fun T₀ hT₀H hT₀next ↦ by
      by_contra hT₀m
      obtain ⟨T₁, hT₁sdiff, hsub₁, hvol₁⟩ := H.child_exists_parent_half_volume hKm hM T₀
        (Finset.mem_sdiff.mpr ⟨hT₀next, hT₀m⟩)
      have hT₀_f := (K_H.mem_facetFinset_iff hKH_conf.2.1).mp hT₀H
      have hpos₀ := FiniteElement.simplexVolume_pos
        (K_H.indep (K_H.facets_subset hT₀_f)) (hKH_conf.2.2.1 T₀ hT₀_f)
      by_cases hT₁H : T₁ ∈ K_H.facetFinset
      · have hT₁_f := (K_H.mem_facetFinset_iff hKH_conf.2.1).mp hT₁H
        have hT₀_eq := hT₀_f.2 (K_H.facets_subset hT₁_f)
          ((K_H.face_subset_face_iff (K_H.facets_subset hT₀_f) (K_H.facets_subset hT₁_f)).mp hsub₁)
        subst hT₀_eq; linarith
      · obtain ⟨T₂, hT₂sdiff, hsub₂, hvol₂⟩ :=
          hpar_m T₁ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hT₁sdiff).1, hT₁H⟩)
        have hT₂_f := (K_H.mem_facetFinset_iff hKH_conf.2.1).mp (Finset.mem_sdiff.mp hT₂sdiff).1
        have hT₀_eq := hT₀_f.2 (K_H.facets_subset hT₂_f) ((K_H.face_subset_face_iff
          (K_H.facets_subset hT₀_f) (K_H.facets_subset hT₂_f)).mp (hsub₁.trans hsub₂))
        subst hT₀_eq; linarith
    refine ⟨?_, fun T' hT' ↦ ?_⟩
    · have hsdiff_sub : K_H.facetFinset \ (H.refine K_m M).facetFinset ⊆
          (K_H.facetFinset \ K_m.facetFinset) ∪
            (K_m.facetFinset \ (H.refine K_m M).facetFinset) := fun T hT ↦ by
        obtain ⟨hTH, hTnext⟩ := Finset.mem_sdiff.mp hT
        exact if hTm : T ∈ K_m.facetFinset then
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTm, hTnext⟩)
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hTH, hTm⟩)
      have hcard_sdiff := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have hstep_card := H.card_add_sdiff_le hKm hM; omega
    · obtain ⟨hT'next, hT'H⟩ := Finset.mem_sdiff.mp hT'
      by_cases hT'm : T' ∈ K_m.facetFinset
      · obtain ⟨T, hTsdiff, hsub, hvol⟩ := hpar_m T' (Finset.mem_sdiff.mpr ⟨hT'm, hT'H⟩)
        obtain ⟨hTH, hTm⟩ := Finset.mem_sdiff.mp hTsdiff
        exact ⟨T, Finset.mem_sdiff.mpr ⟨hTH, fun h ↦ hTm (hno_reappear T hTH h)⟩, hsub, hvol⟩
      · obtain ⟨T₁, hT₁sdiff, hsub₁, hvol₁⟩ :=
          H.child_exists_parent_half_volume hKm hM T' (Finset.mem_sdiff.mpr ⟨hT'next, hT'm⟩)
        obtain ⟨hT₁m, hT₁next⟩ := Finset.mem_sdiff.mp hT₁sdiff
        by_cases hT₁H : T₁ ∈ K_H.facetFinset
        · exact ⟨T₁, Finset.mem_sdiff.mpr ⟨hT₁H, hT₁next⟩, hsub₁, hvol₁⟩
        · obtain ⟨T, hTsdiff, hsub₂, hvol₂⟩ := hpar_m T₁ (Finset.mem_sdiff.mpr ⟨hT₁m, hT₁H⟩)
          obtain ⟨hTH, hTm⟩ := Finset.mem_sdiff.mp hTsdiff
          have hvolT := FiniteElement.simplexVolume_nonneg T
          exact ⟨T, Finset.mem_sdiff.mpr ⟨hTH, fun h ↦ hTm (hno_reappear T hTH h)⟩,
            hsub₁.trans hsub₂, by linarith⟩
/-- Multi-step facet growth bound `|ℱ(K_H)| + |ℱ(K_H) \ ℱ(K_h)| ≤ |ℱ(K_h)|`. -/
theorem card_add_sdiff_le_of_isRefinement (hH : H.IsAdmissible K_H) (hHh : H.IsRefinement K_H K_h) :
    K_H.facetFinset.card + (K_H.facetFinset \ K_h.facetFinset).card ≤ K_h.facetFinset.card :=
  (H.multi_step_sdiff_and_parent hH hHh).1
/-- Multi-step child-parent volume halving along `H.IsRefinement K_H K_h`. -/
theorem child_exists_parent_half_volume_of_isRefinement (hH : H.IsAdmissible K_H)
    (hHh : H.IsRefinement K_H K_h) {T' : Finset (Euc (Fin d))}
    (hT' : T' ∈ K_h.facetFinset \ K_H.facetFinset) : ∃ T ∈ K_H.facetFinset \ K_h.facetFinset,
      convexHull ℝ (T' : Set (Euc (Fin d))) ⊆ convexHull ℝ (T : Set (Euc (Fin d))) ∧
      FiniteElement.simplexVolume T' ≤ (1 / 2 : ℝ) * FiniteElement.simplexVolume T :=
  (H.multi_step_sdiff_and_parent hH hHh).2 T' hT'
end NVBHierarchy
end NVB
end Geometry.SimplicialComplex

/-! ### 4. Volume and Interior-Facet Residual Error Estimators -/

namespace FiniteElement
section ResidualEstimators
section Operators
variable {d : ℕ}
/-- Euclidean divergence `∑ i, ⟪fderiv ℝ q x e_i, e_i⟫` of a vector field `q : ℝ^d → ℝ^d`. -/
noncomputable def divVec (q : Euc (Fin d) → Euc (Fin d)) (x : Euc (Fin d)) : ℝ :=
  ∑ i : Fin d, ⟪fderiv ℝ q x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ
theorem divVec_def (q : Euc (Fin d) → Euc (Fin d)) (x : Euc (Fin d)) : divVec q x =
      ∑ i : Fin d, ⟪fderiv ℝ q x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rfl
@[simp] theorem divVec_const (w x : Euc (Fin d)) : divVec (fun _ ↦ w) x = 0 := by
  simp [divVec_def]
@[simp] theorem divVec_zero (x : Euc (Fin d)) : divVec (0 : Euc (Fin d) → Euc (Fin d)) x = 0 :=
  divVec_const 0 x
/-- One-sided interior radial boundary trace toward `simplexCentroid T`. -/
noncomputable def interiorRadialTrace (T : Finset (Euc (Fin d))) (q : Euc (Fin d) → Euc (Fin d))
    (x : Euc (Fin d)) : Euc (Fin d) :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ q ((1 - t) • x + t • simplexCentroid T))
theorem interiorRadialTrace_def (T : Finset (Euc (Fin d))) (q : Euc (Fin d) → Euc (Fin d))
    (x : Euc (Fin d)) : interiorRadialTrace T q x =
      limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ q ((1 - t) • x + t • simplexCentroid T)) := by rfl
/-- If `q` is continuous at `x`, its interior radial trace at `x` equals `q x`. -/
theorem interiorRadialTrace_of_continuousAt (T : Finset (Euc (Fin d)))
    {q : Euc (Fin d) → Euc (Fin d)} {x : Euc (Fin d)} (hq : ContinuousAt q x) :
    interiorRadialTrace T q x = q x := by
  have hγ : Continuous (fun t : ℝ ↦ (1 - t) • x + t • simplexCentroid T) := by fun_prop
  have h0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • simplexCentroid T = x := by simp
  exact (hq.tendsto.comp ((hγ.tendsto' 0 x h0).mono_left nhdsWithin_le_nhds)).limUnder_eq
@[simp] theorem interiorRadialTrace_const (T : Finset (Euc (Fin d))) (w x : Euc (Fin d)) :
    interiorRadialTrace T (fun _ ↦ w) x = w :=
  interiorRadialTrace_of_continuousAt T continuousAt_const
/-- `interiorRadialTrace T q x` at `x ∈ convexHull ℝ T` depends only on `q` on the interior. -/
theorem interiorRadialTrace_congr_interior {T : Finset (Euc (Fin d))}
    (hc : simplexCentroid T ∈ interior (convexHull ℝ (T : Set (Euc (Fin d)))))
    {x : Euc (Fin d)} (hx : x ∈ convexHull ℝ (T : Set (Euc (Fin d))))
    {q₁ q₂ : Euc (Fin d) → Euc (Fin d)}
    (heq : Set.EqOn q₁ q₂ (interior (convexHull ℝ (T : Set (Euc (Fin d)))))) :
    interiorRadialTrace T q₁ x = interiorRadialTrace T q₂ x := by
  rw [interiorRadialTrace_def, interiorRadialTrace_def, limUnder, limUnder]
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact heq ((convex_convexHull ℝ _).combo_self_interior_mem_interior hx hc
    (sub_pos.mpr ht.2).le ht.1 (sub_add_cancel 1 t))
/-- Orientation-independent squared normal component across the shared face `T ∩ T'`. -/
noncomputable def normalJumpSq (T T' : Finset (Euc (Fin d))) (w : Euc (Fin d)) : ℝ :=
  ‖(vectorSpan ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set (Euc (Fin d))))ᗮ.starProjection w‖ ^ 2
theorem normalJumpSq_def (T T' : Finset (Euc (Fin d))) (w : Euc (Fin d)) : normalJumpSq T T' w =
    ‖(vectorSpan ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set (Euc (Fin d))))ᗮ.starProjection w‖ ^ 2 :=
  by rfl
@[simp] theorem normalJumpSq_nonneg (T T' : Finset (Euc (Fin d))) (w : Euc (Fin d)) :
    0 ≤ normalJumpSq T T' w := by rw [normalJumpSq_def]; positivity
@[simp] theorem normalJumpSq_zero (T T' : Finset (Euc (Fin d))) : normalJumpSq T T' 0 = 0 := by
  simp [normalJumpSq_def]
theorem normalJumpSq_comm (T T' : Finset (Euc (Fin d))) (w : Euc (Fin d)) :
    normalJumpSq T T' w = normalJumpSq T' T w := by
  rw [normalJumpSq_def, normalJumpSq_def, Finset.inter_comm]
/-- Across a singleton shared vertex `T ∩ T' = {z}` (as in `d = 1`), `normalJumpSq T T' w = ‖w‖^2`.
-/
theorem normalJumpSq_of_inter_eq_singleton {T T' : Finset (Euc (Fin d))} {z : Euc (Fin d)}
    (h : T ∩ T' = {z}) (w : Euc (Fin d)) : normalJumpSq T T' w = ‖w‖ ^ 2 := by
  have htop : (vectorSpan ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set (Euc (Fin d))))ᗮ = ⊤ := by
    rw [h, Finset.coe_singleton, vectorSpan_singleton, Submodule.bot_orthogonal_eq_top]
  rw [normalJumpSq_def, Submodule.starProjection_eq_self_iff.mpr (htop.symm ▸ Submodule.mem_top)]
end Operators
section LinearEstimator
variable {d p : ℕ} {Omega : Opens (Euc (Fin d))} {K : Geometry.SimplicialComplex ℝ (Euc (Fin d))}
  (A : Euc (Fin d) → Matrix (Fin d) (Fin d) ℝ) (b : Euc (Fin d) → Euc (Fin d))
  (c : Euc (Fin d) → ℝ) (f : Lp ℝ 2 (volume.restrict (Omega : Set (Euc (Fin d)))))
  (fVec : Euc (Fin d) → Euc (Fin d))
section Elem
variable (T : Finset (Euc (Fin d))) (v : conformingLagrangeSubmodule Omega K p)
/-- Elementwise linear discrete flux `q_{T, v}(x) = A(x) ∇P_{v, T}(x) - fVec(x)`. -/
noncomputable def linearFlux (x : Euc (Fin d)) : Euc (Fin d) :=
  WithLp.toLp 2 (A x *ᵥ (∇ (facetPoly v T) x).ofLp) - fVec x
theorem linearFlux_def (x : Euc (Fin d)) :
    linearFlux A fVec T v x = WithLp.toLp 2 (A x *ᵥ (∇ (facetPoly v T) x).ofLp) - fVec x := by rfl
/-- Squared elementwise interior volume residual indicator for a linear second-order elliptic PDE.
-/
noncomputable def linearResidualVolSq : ℝ :=
  simplexVolume T ^ (2 / (d : ℝ)) * ∫ x in interior (convexHull ℝ (T : Set (Euc (Fin d)))),
    (-divVec (linearFlux A fVec T v) x + ⟪b x, ∇ (facetPoly v T) x⟫_ℝ +
      c x * facetPoly v T x - f x) ^ 2
theorem linearResidualVolSq_def : linearResidualVolSq A b c f fVec T v =
    simplexVolume T ^ (2 / (d : ℝ)) * ∫ x in interior (convexHull ℝ (T : Set (Euc (Fin d)))),
      (-divVec (linearFlux A fVec T v) x + ⟪b x, ∇ (facetPoly v T) x⟫_ℝ +
        c x * facetPoly v T x - f x) ^ 2 := by rfl
/-- Squared interior-facet normal-jump residual indicator on facet `T` against `μH[d - 1]`. -/
noncomputable def linearResidualJumpSq : ℝ :=
  simplexVolume T ^ (1 / (d : ℝ)) *
    ∑ T' ∈ (K.facetFinset.erase T).filter (fun T' ↦ (T ∩ T').card = d),
      ∫ x in convexHull ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set _) ∩ (Omega : Set (Euc (Fin d))),
        normalJumpSq T T' (interiorRadialTrace T (linearFlux A fVec T v) x -
          interiorRadialTrace T' (linearFlux A fVec T' v) x) ∂μH[(d : ℝ) - 1]
theorem linearResidualJumpSq_def : linearResidualJumpSq A fVec T v =
    simplexVolume T ^ (1 / (d : ℝ)) *
      ∑ T' ∈ (K.facetFinset.erase T).filter (fun T' ↦ (T ∩ T').card = d),
        ∫ x in convexHull ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set _) ∩ (Omega : Set (Euc (Fin d))),
          normalJumpSq T T' (interiorRadialTrace T (linearFlux A fVec T v) x -
            interiorRadialTrace T' (linearFlux A fVec T' v) x) ∂μH[(d : ℝ) - 1] := by rfl
/-- Total squared local linear residual error indicator `η_H(T, v)^2`. -/
noncomputable def linearResidualIndicatorSq : ℝ :=
  linearResidualVolSq A b c f fVec T v + linearResidualJumpSq A fVec T v
theorem linearResidualIndicatorSq_def : linearResidualIndicatorSq A b c f fVec T v =
    linearResidualVolSq A b c f fVec T v + linearResidualJumpSq A fVec T v := by rfl
@[simp] theorem linearResidualVolSq_nonneg : 0 ≤ linearResidualVolSq A b c f fVec T v :=
  mul_nonneg (Real.rpow_nonneg (simplexVolume_nonneg T) _) (integral_nonneg fun _ ↦ sq_nonneg _)
@[simp] theorem linearResidualJumpSq_nonneg : 0 ≤ linearResidualJumpSq A fVec T v :=
  mul_nonneg (Real.rpow_nonneg (simplexVolume_nonneg T) _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ normalJumpSq_nonneg _ _ _)
@[simp] theorem linearResidualIndicatorSq_nonneg : 0 ≤ linearResidualIndicatorSq A b c f fVec T v :=
  add_nonneg (linearResidualVolSq_nonneg A b c f fVec T v) (linearResidualJumpSq_nonneg A fVec T v)
end Elem
section Subset
variable (U : Finset (Finset (Euc (Fin d)))) (v : conformingLagrangeSubmodule Omega K p)
/-- Linear residual error estimator `η_H(U, v) = √(∑_{T ∈ U} η_H(T, v)^2)` on `U`. -/
noncomputable def linearResidualEstimator : ℝ :=
  Real.sqrt (∑ T ∈ U, linearResidualIndicatorSq A b c f fVec T v)
theorem linearResidualEstimator_def : linearResidualEstimator A b c f fVec U v =
    Real.sqrt (∑ T ∈ U, linearResidualIndicatorSq A b c f fVec T v) := by rfl
@[simp] theorem linearResidualEstimator_nonneg : 0 ≤ linearResidualEstimator A b c f fVec U v :=
  Real.sqrt_nonneg _
@[simp] theorem sq_linearResidualEstimator : linearResidualEstimator A b c f fVec U v ^ 2 =
    ∑ T ∈ U, linearResidualIndicatorSq A b c f fVec T v :=
  Real.sq_sqrt (Finset.sum_nonneg fun T _ ↦ linearResidualIndicatorSq_nonneg A b c f fVec T v)
end Subset
@[simp] theorem linearResidualEstimator_empty (v : conformingLagrangeSubmodule Omega K p) :
    linearResidualEstimator A b c f fVec ∅ v = 0 := by simp [linearResidualEstimator_def]
/-- Subset monotonicity of `linearResidualEstimator`. -/
theorem linearResidualEstimator_mono {U₁ U₂ : Finset (Finset (Euc (Fin d)))} (h : U₁ ⊆ U₂)
    (v : conformingLagrangeSubmodule Omega K p) :
    linearResidualEstimator A b c f fVec U₁ v ≤ linearResidualEstimator A b c f fVec U₂ v :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg h fun T _ _ ↦
    linearResidualIndicatorSq_nonneg A b c f fVec T v
/-- Squared additivity of `linearResidualEstimator` over disjoint element subsets `U₁` and `U₂`. -/
theorem sq_linearResidualEstimator_union_of_disjoint {U₁ U₂ : Finset (Finset (Euc (Fin d)))}
    (h : Disjoint U₁ U₂) (v : conformingLagrangeSubmodule Omega K p) :
    linearResidualEstimator A b c f fVec (U₁ ∪ U₂) v ^ 2 =
      linearResidualEstimator A b c f fVec U₁ v ^ 2 +
        linearResidualEstimator A b c f fVec U₂ v ^ 2 := by
  rw [sq_linearResidualEstimator, sq_linearResidualEstimator, sq_linearResidualEstimator,
    Finset.sum_union h]
end LinearEstimator
section QuasilinearEstimator
variable {d p : ℕ} {Omega : Opens (Euc (Fin d))} {K : Geometry.SimplicialComplex ℝ (Euc (Fin d))}
  (a : ℝ → ℝ) (f : Lp ℝ 2 (volume.restrict (Omega : Set (Euc (Fin d)))))
  (fVec : Euc (Fin d) → Euc (Fin d))
section Elem
variable (T : Finset (Euc (Fin d))) (v : conformingLagrangeSubmodule Omega K p)
/-- Elementwise scalar quasilinear discrete flux `a(‖∇P_{v, T}(x)‖^2) ∇P_{v, T}(x) - fVec(x)`. -/
noncomputable def quasilinearFlux (x : Euc (Fin d)) : Euc (Fin d) :=
  a (‖∇ (facetPoly v T) x‖ ^ 2) • ∇ (facetPoly v T) x - fVec x
theorem quasilinearFlux_def (x : Euc (Fin d)) : quasilinearFlux a fVec T v x =
    a (‖∇ (facetPoly v T) x‖ ^ 2) • ∇ (facetPoly v T) x - fVec x := by rfl
/-- Squared elementwise interior volume residual indicator for a scalar quasilinear PDE. -/
noncomputable def quasilinearResidualVolSq : ℝ :=
  simplexVolume T ^ (2 / (d : ℝ)) * ∫ x in interior (convexHull ℝ (T : Set (Euc (Fin d)))),
    (-divVec (quasilinearFlux a fVec T v) x - f x) ^ 2
theorem quasilinearResidualVolSq_def : quasilinearResidualVolSq a f fVec T v =
    simplexVolume T ^ (2 / (d : ℝ)) * ∫ x in interior (convexHull ℝ (T : Set (Euc (Fin d)))),
      (-divVec (quasilinearFlux a fVec T v) x - f x) ^ 2 := by rfl
/-- Squared interior-facet normal-jump residual indicator for a scalar quasilinear PDE. -/
noncomputable def quasilinearResidualJumpSq : ℝ :=
  simplexVolume T ^ (1 / (d : ℝ)) *
    ∑ T' ∈ (K.facetFinset.erase T).filter (fun T' ↦ (T ∩ T').card = d),
      ∫ x in convexHull ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set _) ∩ (Omega : Set (Euc (Fin d))),
        normalJumpSq T T' (interiorRadialTrace T (quasilinearFlux a fVec T v) x -
          interiorRadialTrace T' (quasilinearFlux a fVec T' v) x) ∂μH[(d : ℝ) - 1]
theorem quasilinearResidualJumpSq_def : quasilinearResidualJumpSq a fVec T v =
    simplexVolume T ^ (1 / (d : ℝ)) *
      ∑ T' ∈ (K.facetFinset.erase T).filter (fun T' ↦ (T ∩ T').card = d),
        ∫ x in convexHull ℝ ((T ∩ T' : Finset (Euc (Fin d))) : Set _) ∩ (Omega : Set (Euc (Fin d))),
          normalJumpSq T T' (interiorRadialTrace T (quasilinearFlux a fVec T v) x -
            interiorRadialTrace T' (quasilinearFlux a fVec T' v) x) ∂μH[(d : ℝ) - 1] := by rfl
/-- Total squared local scalar quasilinear residual indicator `η_H^{nl}(T, v)^2`. -/
noncomputable def quasilinearResidualIndicatorSq : ℝ :=
  quasilinearResidualVolSq a f fVec T v + quasilinearResidualJumpSq a fVec T v
theorem quasilinearResidualIndicatorSq_def : quasilinearResidualIndicatorSq a f fVec T v =
    quasilinearResidualVolSq a f fVec T v + quasilinearResidualJumpSq a fVec T v := by rfl
@[simp] theorem quasilinearResidualVolSq_nonneg : 0 ≤ quasilinearResidualVolSq a f fVec T v :=
  mul_nonneg (Real.rpow_nonneg (simplexVolume_nonneg T) _) (integral_nonneg fun _ ↦ sq_nonneg _)
@[simp] theorem quasilinearResidualJumpSq_nonneg : 0 ≤ quasilinearResidualJumpSq a fVec T v :=
  mul_nonneg (Real.rpow_nonneg (simplexVolume_nonneg T) _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ normalJumpSq_nonneg _ _ _)
@[simp] theorem quasilinearResidualIndicatorSq_nonneg :
    0 ≤ quasilinearResidualIndicatorSq a f fVec T v :=
  add_nonneg (quasilinearResidualVolSq_nonneg a f fVec T v)
    (quasilinearResidualJumpSq_nonneg a fVec T v)
end Elem
section Subset
variable (U : Finset (Finset (Euc (Fin d)))) (v : conformingLagrangeSubmodule Omega K p)
/-- Scalar quasilinear residual error estimator `η_H^{nl}(U, v)` on `U`. -/
noncomputable def quasilinearResidualEstimator : ℝ :=
  Real.sqrt (∑ T ∈ U, quasilinearResidualIndicatorSq a f fVec T v)
theorem quasilinearResidualEstimator_def : quasilinearResidualEstimator a f fVec U v =
    Real.sqrt (∑ T ∈ U, quasilinearResidualIndicatorSq a f fVec T v) := by rfl
@[simp] theorem quasilinearResidualEstimator_nonneg :
    0 ≤ quasilinearResidualEstimator a f fVec U v := Real.sqrt_nonneg _
@[simp] theorem sq_quasilinearResidualEstimator :
    quasilinearResidualEstimator a f fVec U v ^ 2 =
      ∑ T ∈ U, quasilinearResidualIndicatorSq a f fVec T v :=
  Real.sq_sqrt (Finset.sum_nonneg fun T _ ↦ quasilinearResidualIndicatorSq_nonneg a f fVec T v)
end Subset
@[simp] theorem quasilinearResidualEstimator_empty (v : conformingLagrangeSubmodule Omega K p) :
    quasilinearResidualEstimator a f fVec ∅ v = 0 := by simp [quasilinearResidualEstimator_def]
/-- Subset monotonicity of `quasilinearResidualEstimator`. -/
theorem quasilinearResidualEstimator_mono {U₁ U₂ : Finset (Finset (Euc (Fin d)))} (h : U₁ ⊆ U₂)
    (v : conformingLagrangeSubmodule Omega K p) :
    quasilinearResidualEstimator a f fVec U₁ v ≤ quasilinearResidualEstimator a f fVec U₂ v :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg h fun T _ _ ↦
    quasilinearResidualIndicatorSq_nonneg a f fVec T v
/-- Squared additivity of `quasilinearResidualEstimator` over disjoint element subsets `U₁`, `U₂`.
-/
theorem sq_quasilinearResidualEstimator_union_of_disjoint {U₁ U₂ : Finset (Finset (Euc (Fin d)))}
    (h : Disjoint U₁ U₂) (v : conformingLagrangeSubmodule Omega K p) :
    quasilinearResidualEstimator a f fVec (U₁ ∪ U₂) v ^ 2 =
      quasilinearResidualEstimator a f fVec U₁ v ^ 2 +
        quasilinearResidualEstimator a f fVec U₂ v ^ 2 := by
  rw [sq_quasilinearResidualEstimator, sq_quasilinearResidualEstimator,
    sq_quasilinearResidualEstimator, Finset.sum_union h]
end QuasilinearEstimator
end ResidualEstimators

/-! ### 5. One-Dimensional Two-Interval Triangulation and Tent Jump-Necessity Witness -/

section OneDimWitnesses
private noncomputable def e1Isometry : Euc (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' x := by change |x 0| = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
/-- Point `t • e_0` in `EuclideanSpace ℝ (Fin 1)` corresponding to `t : ℝ`. -/
def e1Pt (t : ℝ) : Euc (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
theorem e1Pt_def (t : ℝ) : e1Pt t = WithLp.toLp 2 (fun _ ↦ t) := by rfl
@[simp, grind =] theorem e1Pt_apply (t : ℝ) (i : Fin 1) : e1Pt t i = t := by rfl
theorem e1Pt_injective : Function.Injective e1Pt := fun _ _ h ↦ congrArg (· 0) h
/-- Open unit interval `(0, 1)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1D : Opens (Euc (Fin 1)) :=
  ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous⟩
@[simp, grind =] theorem mem_unitInterval1D_iff {x : Euc (Fin 1)} :
    x ∈ unitInterval1D ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 := by rfl
/-- Left subinterval facet `{0, 1/2}` of `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def leftHalfFacet1D : Finset (Euc (Fin 1)) := {e1Pt 0, e1Pt (1 / 2)}
/-- Right subinterval facet `{1/2, 1}` of `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def rightHalfFacet1D : Finset (Euc (Fin 1)) := {e1Pt (1 / 2), e1Pt 1}
private lemma mem_convexHull_e1Pt_pair {a b : ℝ} (hab : a ≤ b) {x : Euc (Fin 1)} :
    x ∈ convexHull ℝ (({e1Pt a, e1Pt b} : Finset (Euc (Fin 1))) : Set _) ↔ x 0 ∈ Set.Icc a b := by
  refine ⟨fun hx ↦ convexHull_min (fun y hy ↦ ?_)
    ((convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap) hx,
    fun hx ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> exact ⟨by simp [hab], by simp [hab]⟩
  · rcases hab.eq_or_lt with rfl | hlt
    · have hxa : x = e1Pt a := by
        ext i; rw [Subsingleton.elim i 0, e1Pt_apply, le_antisymm hx.2 hx.1]
      exact hxa ▸ subset_convexHull ℝ _ (by simp)
    · let θ : ℝ := (x 0 - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hx_eq : (1 - θ) • e1Pt a + θ • e1Pt b = x := by
        ext i; rw [Subsingleton.elim i 0]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1Pt_apply, θ]
        field_simp [hba.ne']; ring
      exact hx_eq ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr ((div_le_one hba).mpr (sub_le_sub_right hx.2 a)))
        (div_nonneg (sub_nonneg.mpr hx.1) hba.le) (sub_add_cancel 1 θ)
private lemma affineIndependent_of_subset_pair {a b : ℝ} (hab : a ≠ b)
    {s : Finset (Euc (Fin 1))} (hs : s ⊆ {e1Pt a, e1Pt b}) :
    AffineIndependent ℝ ((↑) : s → Euc (Fin 1)) := by
  classical
  refine affineIndependent_iff.mpr fun t w hw hsum i hi ↦ ?_
  have hsum0 : ∑ j ∈ t, w j * (j.1 0 - a) = 0 := by
    have h0 := congrArg (fun x : Euc (Fin 1) ↦ x 0) hsum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at h0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, hw, zero_mul, sub_self]
  have hmem : ∀ j : s, j.1 = e1Pt a ∨ j.1 = e1Pt b := fun j ↦
    (Finset.mem_insert.mp (hs j.2)).imp_right Finset.mem_singleton.mp
  have hzero_b : ∀ j ∈ t, j.1 = e1Pt b → w j = 0 := fun j hjt hjb ↦ by
    have hterm : ∑ k ∈ t, w k * (k.1 0 - a) = w j * (j.1 0 - a) :=
      Finset.sum_eq_single j (fun k _ hkj ↦ (hmem k).elim (fun hka ↦ by simp [hka])
        fun hkb ↦ (hkj (Subtype.ext (hkb.trans hjb.symm))).elim) fun hnj ↦ (hnj hjt).elim
    rw [hjb, e1Pt_apply] at hterm
    exact (mul_eq_zero.mp (hterm.symm.trans hsum0)).resolve_right (sub_ne_zero.mpr hab.symm)
  exact (hmem i).elim (fun hia ↦ by
    rw [Finset.sum_eq_single i (fun j hjt hji ↦ hzero_b j hjt <|
      (hmem j).resolve_left fun hja ↦ hji (Subtype.ext (hja.trans hia.symm)))
      fun hni ↦ (hni hi).elim] at hw; exact hw) (hzero_b i hi)
private lemma mem_of_mem_convexHull_subset_pair {a b : ℝ} (hab : a ≠ b)
    {s : Finset (Euc (Fin 1))} (hs : s ⊆ {e1Pt a, e1Pt b})
    {x : Euc (Fin 1)} (hx : x ∈ convexHull ℝ (s : Set _)) (hxa : x = e1Pt a) : e1Pt a ∈ s := by
  by_contra hna
  have hsb : (s : Set _) ⊆ {e1Pt b} := fun y hy ↦
    (Finset.mem_insert.mp (hs hy)).elim (fun h ↦ (hna (h ▸ hy)).elim) Finset.mem_singleton.mp
  exact hab (e1Pt_injective (hxa.symm.trans ((convexHull_min hsb (convex_singleton _)) hx)))
private lemma inter_convexHull_same_pair {a b : ℝ} (hlt : a < b) {s t : Finset (Euc (Fin 1))}
    (hs : s ⊆ {e1Pt a, e1Pt b}) (ht : t ⊆ {e1Pt a, e1Pt b}) :
    convexHull ℝ (s : Set _) ∩ convexHull ℝ (t : Set _) ⊆
      convexHull ℝ ((s : Set (Euc (Fin 1))) ∩ (t : Set _)) := by
  classical
  rw [← Finset.coe_inter]; intro x ⟨hxs, hxt⟩
  by_cases has : e1Pt a ∈ s
  · by_cases hbs : e1Pt b ∈ s
    · have hs_eq := Finset.Subset.antisymm hs
        (Finset.insert_subset_iff.mpr ⟨has, by simpa using hbs⟩)
      rw [Finset.inter_eq_right.mpr (hs_eq ▸ ht)]; exact hxt
    · have hxa : x = e1Pt a := (convexHull_min (fun y hy ↦
        (Finset.mem_insert.mp (hs hy)).resolve_right
          (fun h ↦ hbs (Finset.mem_singleton.mp h ▸ hy))) (convex_singleton _)) hxs
      exact hxa ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨has, mem_of_mem_convexHull_subset_pair hlt.ne ht hxt hxa⟩))
  · have hxb : x = e1Pt b := (convexHull_min (fun y hy ↦
      (Finset.mem_insert.mp (hs hy)).elim (fun h ↦ (has (h ▸ hy)).elim) Finset.mem_singleton.mp)
      (convex_singleton _)) hxs
    exact hxb ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr
      ⟨mem_of_mem_convexHull_subset_pair hlt.ne' (by rwa [Finset.pair_comm]) hxs hxb,
       mem_of_mem_convexHull_subset_pair hlt.ne' (by rwa [Finset.pair_comm]) hxt hxb⟩))
private lemma inter_convexHull_left_right {s t : Finset (Euc (Fin 1))}
    (hs : s ⊆ leftHalfFacet1D) (ht : t ⊆ rightHalfFacet1D) :
    convexHull ℝ (s : Set _) ∩ convexHull ℝ (t : Set _) ⊆
      convexHull ℝ ((s : Set (Euc (Fin 1))) ∩ (t : Set _)) := by
  intro x ⟨hxs, hxt⟩
  have hx1 := ((mem_convexHull_e1Pt_pair (by norm_num)).mp (convexHull_mono hs hxs)).2
  have hx2 := ((mem_convexHull_e1Pt_pair (by norm_num)).mp (convexHull_mono ht hxt)).1
  have hx_eq : x = e1Pt (1 / 2) := by
    ext i; rw [Subsingleton.elim i 0, e1Pt_apply, le_antisymm hx1 hx2]
  exact hx_eq ▸ subset_convexHull ℝ _
    ⟨mem_of_mem_convexHull_subset_pair (a := 1 / 2) (b := 0) (by norm_num)
      (by simpa [leftHalfFacet1D, Finset.pair_comm] using hs) hxs hx_eq,
     mem_of_mem_convexHull_subset_pair (a := 1 / 2) (b := 1) (by norm_num) ht hxt hx_eq⟩
/-- Canonical two-interval conforming simplicial triangulation `{[0, 1/2], [1/2, 1]}` of
`unitInterval1D = (0, 1)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def twoIntervalTriangulation1D : Geometry.SimplicialComplex ℝ (Euc (Fin 1)) :=
  Geometry.SimplicialComplex.ofErase {s | s ⊆ leftHalfFacet1D ∨ s ⊆ rightHalfFacet1D}
    (fun _ hs ↦ hs.elim (affineIndependent_of_subset_pair (by norm_num))
      (affineIndependent_of_subset_pair (by norm_num)))
    (fun _ _ hts hs ↦ hs.elim (fun h ↦ .inl (hts.trans h)) (fun h ↦ .inr (hts.trans h)))
    (fun s hs t ht ↦ by
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact inter_convexHull_same_pair (by norm_num) hs ht
      · exact inter_convexHull_left_right hs ht
      · simpa [Set.inter_comm] using inter_convexHull_left_right ht hs
      · exact inter_convexHull_same_pair (by norm_num) hs ht)
private lemma faces_twoInterval_finite : twoIntervalTriangulation1D.faces.Finite := by
  classical
  refine ((leftHalfFacet1D.powerset ∪ rightHalfFacet1D.powerset).finite_toSet).subset fun _ hs ↦ ?_
  simp only [Finset.coe_union, Finset.coe_powerset, mem_union, mem_preimage,
    mem_powerset_iff, Finset.coe_subset]; exact hs.1
private lemma facets_twoInterval_eq :
    twoIntervalTriangulation1D.facets = {leftHalfFacet1D, rightHalfFacet1D} := by
  have hL_not_R : ¬ leftHalfFacet1D ⊆ rightHalfFacet1D := fun h ↦ by
    rcases Finset.mem_insert.mp
      (h (by simp [leftHalfFacet1D] : e1Pt 0 ∈ leftHalfFacet1D)) with h0 | h0
    · linarith [e1Pt_injective h0]
    · linarith [e1Pt_injective (Finset.mem_singleton.mp h0)]
  have hR_not_L : ¬ rightHalfFacet1D ⊆ leftHalfFacet1D := fun h ↦ by
    rcases Finset.mem_insert.mp
      (h (by simp [rightHalfFacet1D] : e1Pt 1 ∈ rightHalfFacet1D)) with h1 | h1
    · linarith [e1Pt_injective h1]
    · linarith [e1Pt_injective (Finset.mem_singleton.mp h1)]
  have hL_mem : leftHalfFacet1D ∈ twoIntervalTriangulation1D.faces :=
    ⟨Or.inl Finset.Subset.rfl, Finset.insert_ne_empty _ _⟩
  have hR_mem : rightHalfFacet1D ∈ twoIntervalTriangulation1D.faces :=
    ⟨Or.inr Finset.Subset.rfl, Finset.insert_ne_empty _ _⟩
  ext T; simp only [Geometry.SimplicialComplex.mem_facets, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hTf, hTmax⟩ ↦ hTf.1.elim (fun h ↦ Or.inl (hTmax leftHalfFacet1D hL_mem h))
    (fun h ↦ Or.inr (hTmax rightHalfFacet1D hR_mem h)), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hL_mem, fun _ ht hsub ↦ ht.1.elim (Finset.Subset.antisymm hsub)
      (fun htR ↦ (hL_not_R (hsub.trans htR)).elim)⟩
  · exact ⟨hR_mem, fun _ ht hsub ↦ ht.1.elim (fun htL ↦ (hR_not_L (hsub.trans htL)).elim)
      (Finset.Subset.antisymm hsub)⟩
/-- The facets of `twoIntervalTriangulation1D` are `{leftHalfFacet1D, rightHalfFacet1D}`. -/
@[simp] theorem facetFinset_twoIntervalTriangulation1D :
    twoIntervalTriangulation1D.facetFinset = {leftHalfFacet1D, rightHalfFacet1D} := by
  ext T; rw [twoIntervalTriangulation1D.mem_facetFinset_iff faces_twoInterval_finite,
    facets_twoInterval_eq]; simp
private lemma convexHull_leftHalfFacet1D :
    convexHull ℝ (leftHalfFacet1D : Set _) = e1Isometry ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
  ext x; exact mem_convexHull_e1Pt_pair (by norm_num)
private lemma convexHull_rightHalfFacet1D :
    convexHull ℝ (rightHalfFacet1D : Set _) = e1Isometry ⁻¹' Set.Icc (1 / 2 : ℝ) 1 := by
  ext x; exact mem_convexHull_e1Pt_pair (by norm_num)
/-- `twoIntervalTriangulation1D` is a conforming simplicial triangulation of `unitInterval1D`. -/
theorem isConformingTriangulation_twoIntervalTriangulation1D :
    twoIntervalTriangulation1D.IsConformingTriangulation unitInterval1D := by
  have hU_eq : (unitInterval1D : Set (Euc (Fin 1))) =
      e1Isometry.toHomeomorph ⁻¹' Set.Ioo (0 : ℝ) 1 := rfl
  refine ⟨?_, faces_twoInterval_finite, ?_, ?_⟩
  · rw [twoIntervalTriangulation1D.space_eq_biUnion_facetFinset faces_twoInterval_finite,
      facetFinset_twoIntervalTriangulation1D, Finset.set_biUnion_insert,
      Finset.set_biUnion_singleton, convexHull_leftHalfFacet1D, convexHull_rightHalfFacet1D,
      ← Set.preimage_union, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      hU_eq, ← e1Isometry.toHomeomorph.preimage_closure, closure_Ioo zero_ne_one]; rfl
  · intro T hT; rw [facets_twoInterval_eq] at hT
    rcases hT with rfl | rfl <;> exact Finset.card_pair fun h ↦ by linarith [e1Pt_injective h]
  · intro T hT; rw [facets_twoInterval_eq] at hT; rcases hT with rfl | rfl
    · rw [convexHull_leftHalfFacet1D]
      change interior (e1Isometry.toHomeomorph ⁻¹' Set.Icc (0 : ℝ) (1 / 2)) ⊆ _
      rw [← e1Isometry.toHomeomorph.preimage_interior, interior_Icc]
      exact fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
    · rw [convexHull_rightHalfFacet1D]
      change interior (e1Isometry.toHomeomorph ⁻¹' Set.Icc (1 / 2 : ℝ) 1) ⊆ _
      rw [← e1Isometry.toHomeomorph.preimage_interior, interior_Icc]
      exact fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩
/-- One-element subcomplex `{[0, 1/2]}` obtained by deleting the marked facet `rightHalfFacet1D`
from `twoIntervalTriangulation1D`. -/
noncomputable def leftHalfSubcomplex1D : Geometry.SimplicialComplex ℝ (Euc (Fin 1)) :=
  Geometry.SimplicialComplex.ofErase {s | s ⊆ leftHalfFacet1D}
    (fun _ hs ↦ affineIndependent_of_subset_pair (by norm_num) hs)
    (fun _ _ hts hs ↦ hts.trans hs)
    (fun _ hs _ ht ↦ inter_convexHull_same_pair (by norm_num) hs ht)
/-- Deleting `rightHalfFacet1D` leaves `{leftHalfFacet1D}` as the sole facet of
`leftHalfSubcomplex1D`. -/
@[simp] theorem facetFinset_leftHalfSubcomplex1D :
    leftHalfSubcomplex1D.facetFinset = {leftHalfFacet1D} := by
  have hfin : leftHalfSubcomplex1D.faces.Finite :=
    leftHalfFacet1D.powerset.finite_toSet.subset fun _ hs ↦ Finset.mem_powerset.mpr hs.1
  have hL_mem : leftHalfFacet1D ∈ leftHalfSubcomplex1D.faces :=
    ⟨Finset.Subset.rfl, Finset.insert_ne_empty _ _⟩
  ext T; rw [leftHalfSubcomplex1D.mem_facetFinset_iff hfin, Geometry.SimplicialComplex.mem_facets,
    Finset.mem_singleton]
  exact ⟨fun ⟨hT, hmax⟩ ↦ hmax leftHalfFacet1D hL_mem hT.1,
    fun h ↦ h ▸ ⟨hL_mem, fun _ ht hsub ↦ Finset.Subset.antisymm hsub ht.1⟩⟩
/-- Deleting a marked facet from `twoIntervalTriangulation1D` rather than subdividing it violates
space preservation and fails to be a subdivision. -/
theorem not_isSubdivision_leftHalfSubcomplex1D :
    ¬ leftHalfSubcomplex1D.IsSubdivision twoIntervalTriangulation1D := by
  intro hsub
  have hmemR : e1Pt 1 ∈ twoIntervalTriangulation1D.space :=
    Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨{e1Pt 1}, ⟨Or.inr (by simp [rightHalfFacet1D]), Finset.singleton_ne_empty _⟩,
        subset_convexHull ℝ _ (by simp)⟩
  rw [← hsub.space_eq, Geometry.SimplicialComplex.mem_space_iff] at hmemR
  obtain ⟨s, hs, hxs⟩ := hmemR
  have hxle := ((mem_convexHull_e1Pt_pair (by norm_num)).mp (convexHull_mono hs.1 hxs)).2
  norm_num [e1Pt_apply] at hxle
private lemma volume_unitInterval1D : volume (unitInterval1D : Set (Euc (Fin 1))) = 1 := by
  change volume (e1Isometry ⁻¹' Set.Ioo (0 : ℝ) 1) = 1
  rw [e1Isometry.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]; norm_num
private lemma simplexVolume_halfFacet1D {T : Finset (Euc (Fin 1))}
    (hT : T = leftHalfFacet1D ∨ T = rightHalfFacet1D) : simplexVolume T = 1 / 2 := by
  rcases hT with rfl | rfl <;>
    [rw [simplexVolume_def, convexHull_leftHalfFacet1D];
     rw [simplexVolume_def, convexHull_rightHalfFacet1D]] <;>
    rw [e1Isometry.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc] <;> norm_num
private instance instFiniteMeasureUnitInterval1D :
    IsFiniteMeasure (volume.restrict (unitInterval1D : Set (Euc (Fin 1)))) :=
  isFiniteMeasure_restrict.mpr
    isConformingTriangulation_twoIntervalTriangulation1D.isBounded.measure_lt_top.ne
private noncomputable def tentU11D : TauCeti.W1p volume unitInterval1D 2 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := unitInterval1D) (p := 2)
    isConformingTriangulation_twoIntervalTriangulation1D.isBounded
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).choose
private noncomputable def tentU21D : TauCeti.W1p volume unitInterval1D 2 :=
  (TauCeti.W1p.const 1 : TauCeti.W1p volume unitInterval1D 2) - tentU11D
private noncomputable def tentW1p1D : TauCeti.W1p volume unitInterval1D 2 :=
  tentU11D - TauCeti.W1p.posPart ENNReal.ofNat_ne_top (tentU11D - tentU21D)
private lemma tentW1p1D_value_and_grad :
    (TauCeti.W1p.value tentW1p1D =ᵐ[volume.restrict (unitInterval1D : Set _)]
      fun x : Euc (Fin 1) ↦ min (x 0) (1 - x 0)) ∧
    ∀ᵐ x ∂(volume.restrict (unitInterval1D : Set (Euc (Fin 1)))),
      ‖TauCeti.W1p.gradient tentW1p1D x‖ ^ 2 = 1 := by
  let e₀ : Euc (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let hspec := (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := unitInterval1D) (p := 2)
    isConformingTriangulation_twoIntervalTriangulation1D.isBounded (innerSL ℝ e₀)).choose_spec
  have hu₁v : TauCeti.W1p.value tentU11D =ᵐ[volume.restrict (unitInterval1D : Set _)]
      fun x ↦ x 0 := hspec.1.mono fun x hx ↦ hx.trans (by simp [e₀, PiLp.inner_apply])
  have hu₁g : TauCeti.W1p.gradient tentU11D =ᵐ[volume.restrict (unitInterval1D : Set _)]
      fun _ ↦ e₀ := hspec.2.mono fun _ hx ↦ hx.trans (LinearIsometryEquiv.symm_apply_apply _ e₀)
  have hu₂v : TauCeti.W1p.value tentU21D =ᵐ[volume.restrict (unitInterval1D : Set _)]
      fun x ↦ 1 - x 0 := by
    have hc := TauCeti.W1p.value_const (mu := volume) (Omega := unitInterval1D) (p := 2) 1
    filter_upwards [TauCeti.W1p.value_sub_ae (TauCeti.W1p.const 1) tentU11D,
      Lp.coeFn_const 2 (volume.restrict (unitInterval1D : Set (Euc (Fin 1)))) (1 : ℝ), hu₁v]
      with _ hsub h1c h1
    exact hsub.trans (by rw [Pi.sub_apply, hc, h1c, Function.const_apply, h1])
  have hdiffv : TauCeti.W1p.value (tentU11D - tentU21D)
      =ᵐ[volume.restrict (unitInterval1D : Set _)] fun x ↦ 2 * x 0 - 1 := by
    filter_upwards [TauCeti.W1p.value_sub_ae tentU11D tentU21D, hu₁v, hu₂v] with _ hsub h1 h2
    simp only [hsub, Pi.sub_apply, h1, h2]; ring
  have htent_eq : tentW1p1D =
      tentU11D - TauCeti.W1p.posPart ENNReal.ofNat_ne_top (tentU11D - tentU21D) := rfl
  refine ⟨?_, ?_⟩
  · rw [htent_eq]
    have hposv : TauCeti.W1p.value (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (tentU11D - tentU21D))
        =ᵐ[volume.restrict (unitInterval1D : Set _)] fun x ↦ max (2 * x 0 - 1) 0 := by
      rw [TauCeti.W1p.value_posPart]
      filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (tentU11D - tentU21D)), hdiffv]
        with _ hp hd; exact hp.trans (by rw [hd])
    filter_upwards [TauCeti.W1p.value_sub_ae tentU11D _, hu₁v, hposv] with x hsub h1 hp
    rw [hsub, Pi.sub_apply, h1, hp]; rcases le_total (x 0) (1 - x 0) with hle | hge
    · rw [max_eq_right (by linarith), min_eq_left hle, sub_zero]
    · rw [max_eq_left (by linarith), min_eq_right hge]; ring
  · have hgu₂ : TauCeti.W1p.gradient tentU21D = -TauCeti.W1p.gradient tentU11D := by
      rw [tentU21D, ← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradient_const, zero_sub, TauCeti.W1p.gradientL_apply]
    have hgdiff : TauCeti.W1p.gradient (tentU11D - tentU21D) =
        TauCeti.W1p.gradient tentU11D - TauCeti.W1p.gradient tentU21D := by
      simp only [← TauCeti.W1p.gradientL_apply, map_sub]
    have hgtent : TauCeti.W1p.gradient tentW1p1D = TauCeti.W1p.gradient tentU11D -
        TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (tentU11D - tentU21D)) := by
      rw [htent_eq]; simp only [← TauCeti.W1p.gradientL_apply, map_sub]
    have hmid_null : volume ({x : Euc (Fin 1) | x 0 = 1 / 2}) = 0 := by
      change volume (e1Isometry ⁻¹' ({1 / 2} : Set ℝ)) = 0
      rw [e1Isometry.measurePreserving.measure_preimage
        (measurableSet_singleton _).nullMeasurableSet, Real.volume_singleton]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient tentU11D)
      (TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (tentU11D - tentU21D))),
      TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (tentU11D - tentU21D),
      Lp.coeFn_sub (TauCeti.W1p.gradient tentU11D) (TauCeti.W1p.gradient tentU21D),
      Lp.coeFn_neg (TauCeti.W1p.gradient tentU11D), hu₁g, hdiffv,
      ae_restrict_of_ae (s := (unitInterval1D : Set (Euc (Fin 1))))
        (measure_eq_zero_iff_ae_notMem.mp hmid_null)] with x hst hp hsd hsn h1g hdv hne
    rw [hgtent, hst, Pi.sub_apply, hp, h1g]; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hdv]; linarith),
        sub_zero, he₀_norm, one_pow]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hdv]; linarith), hgdiff, hsd,
        Pi.sub_apply, hgu₂, hsn, Pi.neg_apply, h1g, sub_neg_eq_add,
        show e₀ - (e₀ + e₀) = -e₀ by abel, norm_neg, he₀_norm, one_pow]
private lemma poly_x0_mem : (fun x : Euc (Fin 1) ↦ x 0) ∈ Module.polyFunSubmodule (Euc (Fin 1)) 1 :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.X 0,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (MvPolynomial.totalDegree_X 0).le,
    fun _ ↦ by simp⟩
private lemma poly_one_sub_x0_mem :
    (fun x : Euc (Fin 1) ↦ 1 - x 0) ∈ Module.polyFunSubmodule (Euc (Fin 1)) 1 :=
  (Module.polyFunSubmodule (Euc (Fin 1)) 1).sub_mem
    (Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C 1,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1), fun _ ↦ by simp⟩) poly_x0_mem
private lemma tent_ae_left : ∀ᵐ x ∂(volume.restrict ((unitInterval1D : Set (Euc (Fin 1))) ∩
      convexHull ℝ (leftHalfFacet1D : Set _))), TauCeti.W1p.value tentW1p1D x = x 0 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left : (unitInterval1D : Set (Euc (Fin 1))) ∩ _ ⊆ unitInterval1D)
      tentW1p1D_value_and_grad.1,
    ae_restrict_mem (unitInterval1D.isOpen.measurableSet.inter
      (leftHalfFacet1D.finite_toSet.isClosed_convexHull ℝ).measurableSet)] with x hval hx
  have hxle : x 0 ≤ 1 / 2 := (convexHull_leftHalfFacet1D ▸ hx.2).2
  rw [hval, min_eq_left (by linarith)]
private lemma tent_ae_right : ∀ᵐ x ∂(volume.restrict ((unitInterval1D : Set (Euc (Fin 1))) ∩
      convexHull ℝ (rightHalfFacet1D : Set _))), TauCeti.W1p.value tentW1p1D x = 1 - x 0 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left : (unitInterval1D : Set (Euc (Fin 1))) ∩ _ ⊆ unitInterval1D)
      tentW1p1D_value_and_grad.1,
    ae_restrict_mem (unitInterval1D.isOpen.measurableSet.inter
      (rightHalfFacet1D.finite_toSet.isClosed_convexHull ℝ).measurableSet)] with x hval hx
  have hxge : 1 / 2 ≤ x 0 := (convexHull_rightHalfFacet1D ▸ hx.2).1
  rw [hval, min_eq_right (by linarith)]
/-- Piecewise-linear tent `v_H(x) = min(x_0, 1 - x_0)` in the conforming `ℙ_1` Lagrange space. -/
noncomputable def tentLagrange1D :
    conformingLagrangeSubmodule unitInterval1D twoIntervalTriangulation1D 1 := by
  have hw1p0 : tentW1p1D ∈ TauCeti.w1p0Submodule volume unitInterval1D 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      isConformingTriangulation_twoIntervalTriangulation1D.isBounded
      (g := fun x : Euc (Fin 1) ↦ min (x 0) (1 - x 0))
      (by fun_prop : Continuous fun x : Euc (Fin 1) ↦ min (x 0) (1 - x 0)).continuousOn
      (fun x hx ↦ ?_) tentW1p1D_value_and_grad.1
    change x ∈ frontier (e1Isometry.toHomeomorph ⁻¹' Set.Ioo (0 : ℝ) 1) at hx
    rw [← e1Isometry.toHomeomorph.preimage_frontier, frontier_Ioo zero_lt_one] at hx
    rcases hx with hx0 | hx1
    · change x 0 = 0 at hx0; simp [hx0]
    · change x 0 = 1 at hx1; simp [hx1]
  refine ⟨⟨tentW1p1D, hw1p0⟩, fun T hT ↦ ?_⟩
  rw [facets_twoInterval_eq] at hT; rcases hT with rfl | rfl
  · exact ⟨fun x ↦ x 0, poly_x0_mem, tent_ae_left⟩
  · exact ⟨fun x ↦ 1 - x 0, poly_one_sub_x0_mem, tent_ae_right⟩
/-- The squared `L²` gradient norm `∫_0^1 |v_H'|^2` of `tentLagrange1D` equals `1`. -/
theorem norm_gradient_tentLagrange1D_sq :
    ‖TauCeti.W1p.gradient ((tentLagrange1D : TauCeti.W1p0 volume unitInterval1D 2) :
      TauCeti.W1p volume unitInterval1D 2)‖ ^ 2 = 1 := by
  rw [show ((tentLagrange1D : TauCeti.W1p0 volume unitInterval1D 2) :
      TauCeti.W1p volume unitInterval1D 2) = tentW1p1D from rfl,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    integral_congr_ae tentW1p1D_value_and_grad.2, setIntegral_const, smul_eq_mul,
    Measure.real, volume_unitInterval1D]; norm_num
/-- The `L²` gradient norm of `tentLagrange1D` equals `1`. -/
@[simp] theorem norm_gradient_tentLagrange1D :
    ‖TauCeti.W1p.gradient ((tentLagrange1D : TauCeti.W1p0 volume unitInterval1D 2) :
      TauCeti.W1p volume unitInterval1D 2)‖ = 1 := by
  have hsq := norm_gradient_tentLagrange1D_sq
  nlinarith [norm_nonneg (TauCeti.W1p.gradient
    ((tentLagrange1D : TauCeti.W1p0 volume unitInterval1D 2) :
      TauCeti.W1p volume unitInterval1D 2))]
private lemma linearFlux_tent_left_right :
    linearFlux (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 leftHalfFacet1D tentLagrange1D =
      (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
    linearFlux (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 rightHalfFacet1D tentLagrange1D =
      (fun _ ↦ -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  let e₀ : Euc (Fin 1) := EuclideanSpace.single 0 1
  let L : StrongDual ℝ (Euc (Fin 1)) := InnerProductSpace.toDual ℝ (Euc (Fin 1)) e₀
  have hL : ∀ y : Euc (Fin 1), L y = y 0 := fun y ↦ by simp [L, e₀, PiLp.inner_apply]
  have hPL := (facetPoly_unique isConformingTriangulation_twoIntervalTriangulation1D tentLagrange1D
    (facets_twoInterval_eq ▸ Set.mem_insert _ _) poly_x0_mem tent_ae_left).symm
  have hPR := (facetPoly_unique isConformingTriangulation_twoIntervalTriangulation1D tentLagrange1D
    (facets_twoInterval_eq ▸ Set.mem_insert_of_mem _ rfl) poly_one_sub_x0_mem tent_ae_right).symm
  refine ⟨?_, ?_⟩
  · have hg : ∇ (fun x : Euc (Fin 1) ↦ x 0) = fun _ ↦ e₀ := by
      ext x i; rw [show (fun y : Euc (Fin 1) ↦ y 0) = ⇑L from funext fun y ↦ (hL y).symm,
        (hasGradientAt_iff_hasFDerivAt.mpr L.hasFDerivAt).gradient]
    ext x
    rw [linearFlux_def, hPL, hg, Matrix.one_mulVec, WithLp.toLp_ofLp, Pi.zero_apply, sub_zero]
  · have hg : ∇ (fun x : Euc (Fin 1) ↦ 1 - x 0) = fun _ ↦ -e₀ := by
      ext x i
      have hfd : HasFDerivAt (fun y : Euc (Fin 1) ↦ (1 : ℝ) - L y)
          (InnerProductSpace.toDual ℝ (Euc (Fin 1)) (-e₀)) x :=
        ((hasFDerivAt_const (1 : ℝ) x).sub (L.hasFDerivAt (x := x))).congr_fderiv
          (by simp [L, map_neg])
      rw [show (fun y : Euc (Fin 1) ↦ 1 - y 0) = fun y ↦ (1 : ℝ) - L y from
        funext fun y ↦ by rw [hL], (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]
    ext x
    rw [linearFlux_def, hPR, hg, Matrix.one_mulVec, WithLp.toLp_ofLp, Pi.zero_apply, sub_zero]
/-- On both facets of `twoIntervalTriangulation1D`, the interior volume residual of
`tentLagrange1D` for `-u'' = 0` vanishes identically (`-v_H'' = 0`). -/
theorem linearResidualVolSq_tentLagrange1D {T : Finset (Euc (Fin 1))}
    (hT : T ∈ twoIntervalTriangulation1D.facetFinset) :
    linearResidualVolSq (fun _ ↦ 1) 0 0 0 0 T tentLagrange1D = 0 := by
  have hconf := isConformingTriangulation_twoIntervalTriangulation1D
  have hTf := (twoIntervalTriangulation1D.mem_facetFinset_iff hconf.2.1).mp hT
  have hf0 : ∀ᵐ x ∂(volume.restrict (interior (convexHull ℝ (T : Set _)))),
      (0 : Lp ℝ 2 (volume.restrict (unitInterval1D : Set (Euc (Fin 1))))) x = 0 :=
    ae_restrict_of_ae_restrict_of_subset (hconf.2.2.2 T hTf)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (unitInterval1D : Set (Euc (Fin 1)))))
  have hdiv0 : ∀ x, divVec (linearFlux (fun _ ↦ 1) 0 T tentLagrange1D) x = 0 := by
    rw [facets_twoInterval_eq] at hTf; rcases hTf with rfl | rfl <;> intro x <;>
      [rw [linearFlux_tent_left_right.1, divVec_const];
       rw [linearFlux_tent_left_right.2, divVec_const]]
  rw [linearResidualVolSq_def, integral_eq_zero_of_ae (hf0.mono fun x hx ↦ by
    change (-divVec _ x + ⟪(0 : Euc (Fin 1) → Euc (Fin 1)) x, _⟫_ℝ +
      (0 : Euc (Fin 1) → ℝ) x * _ - _) ^ 2 = 0; rw [hx, hdiv0 x]; simp), mul_zero]
/-- On both facets of `twoIntervalTriangulation1D`, the interior-facet normal-jump residual of
`tentLagrange1D` at `x = 1/2` equals `2 > 0`. -/
theorem linearResidualJumpSq_tentLagrange1D_eq_two {T : Finset (Euc (Fin 1))}
    (hT : T ∈ twoIntervalTriangulation1D.facetFinset) :
    linearResidualJumpSq (fun _ ↦ 1) 0 T tentLagrange1D = 2 := by
  have hLR_ne : leftHalfFacet1D ≠ rightHalfFacet1D := fun h ↦ by
    rcases Finset.mem_insert.mp
      (h ▸ (by simp [leftHalfFacet1D]) : e1Pt 0 ∈ rightHalfFacet1D) with h0 | h0
    · linarith [e1Pt_injective h0]
    · linarith [e1Pt_injective (Finset.mem_singleton.mp h0)]
  have hinter : leftHalfFacet1D ∩ rightHalfFacet1D = {e1Pt (1 / 2)} := by
    ext z; simp only [leftHalfFacet1D, rightHalfFacet1D, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim
      (fun ha ↦ h2.elim (fun hb ↦ by linarith [e1Pt_injective (ha.symm.trans hb)])
        fun hb ↦ by linarith [e1Pt_injective (ha.symm.trans hb)]) id,
      fun hz ↦ by subst hz; exact ⟨Or.inr rfl, Or.inl rfl⟩⟩
  have hdom : convexHull ℝ (({e1Pt (1 / 2)} : Finset (Euc (Fin 1))) : Set _) ∩
      (unitInterval1D : Set _) = {e1Pt (1 / 2)} := by
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr
      (mem_unitInterval1D_iff.mpr (by norm_num [e1Pt_apply])))
  let e₀ : Euc (Fin 1) := EuclideanSpace.single 0 1
  have hjump_eval : ∀ (T₁ T₂ : Finset (Euc (Fin 1))) (w₁ w₂ : Euc (Fin 1)),
      (T₁ = leftHalfFacet1D ∨ T₁ = rightHalfFacet1D) →
      (twoIntervalTriangulation1D.facetFinset.erase T₁).filter (fun T' ↦ (T₁ ∩ T').card = 1) =
        {T₂} → T₁ ∩ T₂ = {e1Pt (1 / 2)} →
      linearFlux (fun _ ↦ 1) 0 T₁ tentLagrange1D = (fun _ ↦ w₁) →
      linearFlux (fun _ ↦ 1) 0 T₂ tentLagrange1D = (fun _ ↦ w₂) → ‖w₁ - w₂‖ ^ 2 = 4 →
      linearResidualJumpSq (fun _ ↦ 1) 0 T₁ tentLagrange1D = 2 := by
    intro T₁ T₂ w₁ w₂ hT₁ hfilt hint12 hfl1 hfl2 hnorm
    rw [linearResidualJumpSq_def, simplexVolume_halfFacet1D hT₁, hfilt, Finset.sum_singleton,
      hint12, hfl1, hfl2, show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num,
      TauCeti.hausdorffMeasure_zero_eq_count, hdom]
    simp only [interiorRadialTrace_const, normalJumpSq_of_inter_eq_singleton hint12, hnorm,
      setIntegral_const, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    norm_num
  rw [facetFinset_twoIntervalTriangulation1D] at hT
  rcases Finset.mem_insert.mp hT with rfl | hTR
  · refine hjump_eval leftHalfFacet1D rightHalfFacet1D e₀ (-e₀) (Or.inl rfl) ?_ hinter
      linearFlux_tent_left_right.1 linearFlux_tent_left_right.2
      (by rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul]; simp [e₀]; norm_num)
    ext T'; simp only [facetFinset_twoIntervalTriangulation1D, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hne, hm⟩, _⟩ ↦ hm.resolve_left hne,
      fun h ↦ by subst h; exact ⟨⟨hLR_ne.symm, Or.inr rfl⟩, by rw [hinter, Finset.card_singleton]⟩⟩
  · rw [Finset.mem_singleton.mp hTR]
    have hinter' : rightHalfFacet1D ∩ leftHalfFacet1D = {e1Pt (1 / 2)} := by rwa [Finset.inter_comm]
    refine hjump_eval rightHalfFacet1D leftHalfFacet1D (-e₀) e₀ (Or.inr rfl) ?_ hinter'
      linearFlux_tent_left_right.2 linearFlux_tent_left_right.1
      (by rw [← neg_add', norm_neg, ← two_smul ℝ, norm_smul]; simp [e₀]; norm_num)
    ext T'; simp only [facetFinset_twoIntervalTriangulation1D, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hne, hm⟩, _⟩ ↦ hm.resolve_right hne,
      fun h ↦ by subst h; exact ⟨⟨hLR_ne, Or.inl rfl⟩, by rw [hinter', Finset.card_singleton]⟩⟩
/-- Strict positivity of the interior normal-jump residual of `tentLagrange1D` on every facet of
`twoIntervalTriangulation1D`. -/
theorem linearResidualJumpSq_tentLagrange1D_pos {T : Finset (Euc (Fin 1))}
    (hT : T ∈ twoIntervalTriangulation1D.facetFinset) :
    0 < linearResidualJumpSq (fun _ ↦ 1) 0 T tentLagrange1D := by
  rw [linearResidualJumpSq_tentLagrange1D_eq_two hT]; norm_num
/-- **Necessity of interior facet normal jumps**: omitting the interior facet jump term destroys
reliability `‖∇(u* - v_H)‖ ≤ C * η_{H, vol}(v_H)` for every constant `C : ℝ`, witnessed on
`unitInterval1D` (`u* = 0`) by `tentLagrange1D`. -/
theorem not_exists_norm_gradient_le_mul_sqrt_sum_linearResidualVolSq_tentLagrange1D : ¬ ∃ C : ℝ,
    ‖TauCeti.W1p.gradient ((tentLagrange1D : TauCeti.W1p0 volume unitInterval1D 2) :
      TauCeti.W1p volume unitInterval1D 2)‖ ≤
      C * Real.sqrt (∑ T ∈ twoIntervalTriangulation1D.facetFinset,
        linearResidualVolSq (fun _ ↦ 1) 0 0 0 0 T tentLagrange1D) := by
  rintro ⟨C, hC⟩
  have hsum : ∑ T ∈ twoIntervalTriangulation1D.facetFinset,
      linearResidualVolSq (fun _ ↦ 1) 0 0 0 0 T tentLagrange1D = 0 :=
    Finset.sum_eq_zero fun _ hT ↦ linearResidualVolSq_tentLagrange1D hT
  rw [norm_gradient_tentLagrange1D, hsum, Real.sqrt_zero, mul_zero] at hC; linarith

end OneDimWitnesses
end FiniteElement
end
