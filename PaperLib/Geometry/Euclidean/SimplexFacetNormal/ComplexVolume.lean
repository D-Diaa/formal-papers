module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Top-Simplex Space Decomposition and Lebesgue Volume Additivity on Simplicial Complexes

For a geometric simplicial complex `K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))`,
any two distinct top-dimensional `d`-simplices `T₁, T₂ ∈ K.faces` (`#T₁ = #T₂ = d + 1`) intersect
in a lower-dimensional face whose convex hull lies in a proper affine subspace of `ℝ^d` and
therefore has `d`-dimensional Lebesgue measure zero. When `K` is pure of dimension `d`
(`K.IsPure d`), its underlying space `K.space` decomposes as the union of the convex hulls of its
`(d + 1)`-vertex faces; when `K` is also finite (`K.faces.Finite`), `K.space` is compact and Borel
measurable, and its real-valued `d`-dimensional Lebesgue volume equals the sum of the volumes of
the convex hulls of its top-dimensional simplices. All results are proved under standard Lean
axioms.

## Main declarations

- `PaperLib.Geometry.SimplicialComplex.volume_convexHull_eq_zero_of_card_le`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_convexHull_eq_zero_of_card_le`:
  in `EuclideanSpace ℝ (Fin d)`, the convex hull of any `Finset` of cardinality `≤ d` has
  Lebesgue measure zero.
- `PaperLib.Geometry.SimplicialComplex.volume_convexHull_inter_eq_zero`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_convexHull_inter_eq_zero`:
  distinct `(d + 1)`-vertex faces of `K` have Lebesgue-null convex-hull intersection.
- `PaperLib.Geometry.SimplicialComplex.space_eq_biUnion_of_isPure`,
  `PaperLib.Geometry.SimplicialComplex.space_eq_biUnion_card_eq`:
  top-simplex decomposition of `K.space` for pure geometric simplicial complexes.
- `PaperLib.Geometry.SimplicialComplex.isCompact_convexHull_finset`,
  `PaperLib.Geometry.SimplicialComplex.isCompact_space_of_finite`,
  `PaperLib.Geometry.SimplicialComplex.measurableSet_space_of_finite`:
  compactness and Borel measurability of finite convex hulls and finite complex spaces.
- `PaperLib.Geometry.SimplicialComplex.volume_biUnion_finset_of_ae_disjoint`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_biUnion_finset_of_ae_disjoint`:
  finite-family Lebesgue volume additivity across convex hulls with pairwise null intersections.
- `PaperLib.Geometry.SimplicialComplex.volume_space_eq_sum_of_coe_eq`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_space_eq_sum_of_coe_eq`,
  `PaperLib.Geometry.SimplicialComplex.volume_space_eq_sum`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_space_eq_sum`,
  `PaperLib.Geometry.SimplicialComplex.volume_real_space_bot`:
  Lebesgue volume additivity for finite pure `d`-dimensional complexes in `ℝ^d` and the void
  complex `⊥`.

## References

- R. Schneider (2013), *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press,
  `doi:10.1017/cbo9781139003858`.
- B. Grünbaum (2003), *Convex Polytopes*, Springer, `doi:10.1007/978-1-4613-0019-9`.
- D. Hug, E. Lutwak, D. Yang, and G. Zhang (2005), *On the Lp Minkowski Problem for Polytopes*,
  Discrete & Computational Geometry, `doi:10.1007/s00454-004-1149-8`.
- D. A. Klain (1995), *A short proof of Hadwiger's characterization theorem*, Mathematika,
  `doi:10.1112/s0025579300014625`.
- H. Groemer (1978), *On the extension of additive functionals on classes of convex sets*,
  Pacific Journal of Mathematics, `doi:10.2140/pjm.1978.75.397`.
-/

public section

open scoped ENNReal

namespace PaperLib.Geometry.SimplicialComplex

open _root_.Geometry (SimplicialComplex)
open _root_.Geometry.SimplicialComplex

/-! ### 1. Pairwise Lebesgue-null intersections of distinct top-dimensional simplices -/

section NullIntersections

/-- In `EuclideanSpace ℝ (Fin d)`, the convex hull of any finite point set `S` of cardinality at
most `d` lies in a proper affine subspace and therefore has `d`-dimensional Lebesgue measure
zero. -/
theorem volume_convexHull_eq_zero_of_card_le {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.card ≤ d) :
    MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine MeasureTheory.measure_mono_null
    (convexHull_subset_affineSpan (S : Set (EuclideanSpace ℝ (Fin d)))) ?_
  refine MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume
    (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ?_
  have hencard :
      (S : Set (EuclideanSpace ℝ (Fin d))).encard ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Set.encard_coe_eq_coe_finsetCard, finrank_euclideanSpace_fin]
    exact_mod_cast hS
  simpa only [Set.image_id] using
    affineSpan_image_ne_top_of_encard_le_finrank ℝ hencard id

/-- Real-valued `d`-dimensional Lebesgue volume of the convex hull of any `Finset` of cardinality
at most `d` in `EuclideanSpace ℝ (Fin d)` vanishes. -/
theorem volume_real_convexHull_eq_zero_of_card_le {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.card ≤ d) :
    MeasureTheory.volume.real (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  simp [MeasureTheory.measureReal_def, volume_convexHull_eq_zero_of_card_le hS]

/-- Pairwise distinct `(d + 1)`-vertex faces `T₁, T₂` of a geometric simplicial complex `K` in
`EuclideanSpace ℝ (Fin d)` intersect in a set of `d`-dimensional Lebesgue measure zero. -/
theorem volume_convexHull_inter_eq_zero {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hT₁ : T₁ ∈ K.faces) (hT₂ : T₂ ∈ K.faces)
    (h₁ : T₁.card = d + 1) (h₂ : T₂.card = d + 1) (hne : T₁ ≠ T₂) :
    MeasureTheory.volume
      (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  classical
  rw [K.convexHull_inter_convexHull hT₁ hT₂, ← Finset.coe_inter]
  refine volume_convexHull_eq_zero_of_card_le ?_
  have hlt : (T₁ ∩ T₂).card < T₁.card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h ↦
        hne (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right) (by omega))⟩)
  omega

/-- Real-valued `d`-dimensional Lebesgue volume of the intersection of two distinct `(d + 1)`-vertex
faces of a geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin d)` vanishes. -/
theorem volume_real_convexHull_inter_eq_zero {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hT₁ : T₁ ∈ K.faces) (hT₂ : T₂ ∈ K.faces)
    (h₁ : T₁.card = d + 1) (h₂ : T₂.card = d + 1) (hne : T₁ ≠ T₂) :
    MeasureTheory.volume.real
      (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  simp [MeasureTheory.measureReal_def, volume_convexHull_inter_eq_zero hT₁ hT₂ h₁ h₂ hne]

end NullIntersections

/-! ### 2. Top-simplex space decomposition for pure complexes -/

section SpaceDecomposition

/-- For any pure `n`-dimensional geometric simplicial complex `K` over a partially ordered ring
`𝕜`, its underlying space `K.space` equals the union of the convex hulls of its faces of
cardinality `n + 1`. -/
theorem space_eq_biUnion_of_isPure {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {n : ℕ} (hpure : K.IsPure n) :
    K.space = ⋃ T ∈ {T ∈ K.faces | T.card = n + 1}, convexHull 𝕜 (T : Set E) := by
  ext x
  simp only [mem_space_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨S, hS, hxS⟩
    obtain ⟨T, hT, hST, hcard⟩ := hpure.exists_coface hS
    exact ⟨T, ⟨hT, hcard⟩, convexHull_mono (Finset.coe_subset.mpr hST) hxS⟩
  · rintro ⟨T, ⟨hT, -⟩, hxT⟩
    exact ⟨T, hT, hxT⟩

/-- If `K` is a pure `d`-dimensional geometric simplicial complex in `EuclideanSpace ℝ (Fin d)`,
its underlying space `K.space` equals the union of the convex hulls of its `(d + 1)`-vertex
faces. -/
theorem space_eq_biUnion_card_eq {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))} (hpure : K.IsPure d) :
    K.space =
      ⋃ T ∈ {T ∈ K.faces | T.card = d + 1},
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
  space_eq_biUnion_of_isPure hpure

end SpaceDecomposition

/-! ### 3. Compactness, measurability, and Lebesgue volume additivity -/

section VolumeAdditivity

/-- In `EuclideanSpace ℝ (Fin d)`, the convex hull of any finite point set `S` is compact. -/
theorem isCompact_convexHull_finset {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
  S.finite_toSet.isCompact_convexHull ℝ

/-- The underlying space `K.space` of a finite geometric simplicial complex `K` in
`EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_space_of_finite {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))} (hfin : K.faces.Finite) :
    IsCompact K.space := by
  have hspace :
      K.space = ⋃ S ∈ K.faces, convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [mem_space_iff]
  rw [hspace]
  exact hfin.isCompact_biUnion fun S _ ↦ isCompact_convexHull_finset S

/-- The underlying space `K.space` of a finite geometric simplicial complex `K` in
`EuclideanSpace ℝ (Fin d)` is Borel measurable. -/
theorem measurableSet_space_of_finite {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))} (hfin : K.faces.Finite) :
    MeasurableSet K.space :=
  (isCompact_space_of_finite hfin).isClosed.measurableSet

/-- Finite-family `ℝ≥0∞`-valued Lebesgue measure additivity across convex hulls of finite point
sets in `EuclideanSpace ℝ (Fin d)` whose pairwise intersections have measure zero. -/
theorem volume_biUnion_finset_of_ae_disjoint {d : ℕ}
    (𝒜 : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (hdisj : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, T₁ ≠ T₂ →
      MeasureTheory.volume
        (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    MeasureTheory.volume
        (⋃ T ∈ 𝒜, convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) =
      ∑ T ∈ 𝒜, MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MeasureTheory.measure_biUnion_finset₀ (fun T₁ hT₁ T₂ hT₂ hne ↦ hdisj T₁ hT₁ T₂ hT₂ hne)
    (fun T _ ↦ (isCompact_convexHull_finset T).isClosed.measurableSet.nullMeasurableSet)

/-- Finite-family real-valued Lebesgue volume additivity across convex hulls of finite point sets
in `EuclideanSpace ℝ (Fin d)` whose pairwise intersections have measure zero. -/
theorem volume_real_biUnion_finset_of_ae_disjoint {d : ℕ}
    (𝒜 : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (hdisj : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, T₁ ≠ T₂ →
      MeasureTheory.volume
        (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
          convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    MeasureTheory.volume.real
        (⋃ T ∈ 𝒜, convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) =
      ∑ T ∈ 𝒜, MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MeasureTheory.measureReal_biUnion_finset₀
    (fun T₁ hT₁ T₂ hT₂ hne ↦ hdisj T₁ hT₁ T₂ hT₂ hne)
    (fun T _ ↦ (isCompact_convexHull_finset T).isClosed.measurableSet.nullMeasurableSet)
    (fun T _ ↦ (isCompact_convexHull_finset T).measure_lt_top.ne)

/-- For a pure `d`-dimensional geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin d)` whose
`(d + 1)`-vertex faces are given by a `Finset` `𝒜`, the `ℝ≥0∞`-valued Lebesgue measure of `K.space`
equals the sum over `T ∈ 𝒜` of `volume (convexHull ℝ T)`. -/
theorem volume_space_eq_sum_of_coe_eq {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hpure : K.IsPure d)
    (h𝒜 : (𝒜 : Set (Finset (EuclideanSpace ℝ (Fin d)))) = {T ∈ K.faces | T.card = d + 1}) :
    MeasureTheory.volume K.space =
      ∑ T ∈ 𝒜, MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [space_eq_biUnion_card_eq hpure, ← h𝒜]
  refine volume_biUnion_finset_of_ae_disjoint 𝒜 fun T₁ hT₁ T₂ hT₂ hne ↦ ?_
  have h₁ : T₁ ∈ {T ∈ K.faces | T.card = d + 1} := h𝒜 ▸ Finset.mem_coe.mpr hT₁
  have h₂ : T₂ ∈ {T ∈ K.faces | T.card = d + 1} := h𝒜 ▸ Finset.mem_coe.mpr hT₂
  exact volume_convexHull_inter_eq_zero h₁.1 h₂.1 h₁.2 h₂.2 hne

/-- For a pure `d`-dimensional geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin d)` whose
`(d + 1)`-vertex faces are given by a `Finset` `𝒜`, the real-valued Lebesgue volume of `K.space`
equals the sum over `T ∈ 𝒜` of `volume.real (convexHull ℝ T)`. -/
theorem volume_real_space_eq_sum_of_coe_eq {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hpure : K.IsPure d)
    (h𝒜 : (𝒜 : Set (Finset (EuclideanSpace ℝ (Fin d)))) = {T ∈ K.faces | T.card = d + 1}) :
    MeasureTheory.volume.real K.space =
      ∑ T ∈ 𝒜, MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [space_eq_biUnion_card_eq hpure, ← h𝒜]
  refine volume_real_biUnion_finset_of_ae_disjoint 𝒜 fun T₁ hT₁ T₂ hT₂ hne ↦ ?_
  have h₁ : T₁ ∈ {T ∈ K.faces | T.card = d + 1} := h𝒜 ▸ Finset.mem_coe.mpr hT₁
  have h₂ : T₂ ∈ {T ∈ K.faces | T.card = d + 1} := h𝒜 ▸ Finset.mem_coe.mpr hT₂
  exact volume_convexHull_inter_eq_zero h₁.1 h₂.1 h₁.2 h₂.2 hne

/-- For a finite pure `d`-dimensional geometric simplicial complex `K` in
`EuclideanSpace ℝ (Fin d)`, the `ℝ≥0∞`-valued Lebesgue measure of `K.space` equals the sum of the
measures of the convex hulls of its `(d + 1)`-vertex faces. -/
theorem volume_space_eq_sum {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    (hfin : K.faces.Finite) (hpure : K.IsPure d) :
    MeasureTheory.volume K.space =
      ∑ T ∈ hfin.toFinset.filter (fun T ↦ T.card = d + 1),
        MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine volume_space_eq_sum_of_coe_eq hpure ?_
  ext T
  simp [hfin.mem_toFinset]

/-- **Lebesgue volume additivity on finite pure `d`-complexes.** For a finite pure `d`-dimensional
geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin d)`, the real-valued `d`-dimensional
Lebesgue volume of `K.space` equals the sum of the volumes of the convex hulls of its
`(d + 1)`-vertex faces. -/
theorem volume_real_space_eq_sum {d : ℕ}
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    (hfin : K.faces.Finite) (hpure : K.IsPure d) :
    MeasureTheory.volume.real K.space =
      ∑ T ∈ hfin.toFinset.filter (fun T ↦ T.card = d + 1),
        MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine volume_real_space_eq_sum_of_coe_eq hpure ?_
  ext T
  simp [hfin.mem_toFinset]

/-- The real-valued `d`-dimensional Lebesgue volume of the void simplicial complex `⊥` in
`EuclideanSpace ℝ (Fin d)` is zero. -/
theorem volume_real_space_bot (d : ℕ) :
    MeasureTheory.volume.real
      (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))).space = 0 := by
  simp [space_bot]

end VolumeAdditivity

end PaperLib.Geometry.SimplicialComplex
