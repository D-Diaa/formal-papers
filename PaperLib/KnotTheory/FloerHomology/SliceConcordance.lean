module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.FloerHomology.GenusFiberedness
public import PaperLib.KnotTheory.FloerHomology.GridConcordance
public import TauCeti.KnotTheory.Slice.Concordance
public import TauCeti.KnotTheory.Slice.TopologicalGenus

import PaperLib.KnotTheory.Slice.SeifertPushing
import PaperLib.KnotTheory.FloerHomology.BoundaryPush
import PaperLib.KnotTheory.FloerHomology.PropertyP.Basic
import PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup
import PaperLib.KnotTheory.FloerHomology.SmoothDiscIsotopy
import PaperLib.KnotTheory.FloerHomology.SphereRecognition
import PaperLib.KnotTheory.FloerHomology.SurfaceCap
import Mathlib.Data.ZMod.Basic
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension

/-!
# Ozsváth–Szabó `τ` Slice-Genus Bound, Milnor Slice-Genus Theorem, and Genus-Zero Unknot Detection

This module records the canonical missing-pillar megatheorem for the Ozsváth–Szabó `τ` smooth
slice-genus bound, proves the genus-zero unknot characterization in `S³` under standard Lean axioms,
and develops invariance helpers, base-case witnesses, hypothesis-sharpness counterexamples, and
formal consequences:

1. **Ozsváth–Szabó `τ`-Invariant Smooth Slice-Genus Bound (2003)**
   (`PaperLib.KnotTheory.FloerHomology.SliceConcordance.ozsvathSzabo_tau_sliceGenus_bound`): for
   every knot grid diagram `G` presenting a smooth knot `K : S¹ → S³` (`hG.Presents K`) and every
   field `R` of characteristic `2` (in any universe), the concordance invariant `hG.tau R` satisfies
   `|(hG.tau R)| ≤ sliceGenus K` in `ℕ∞`.
2. **Genus-Zero Unknot Characterization in `S³`**
   (`smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`, proved under standard Lean axioms via
   surface classification, boundary inward pushing, and smooth disk ambient isotopy): every smooth
   knot `K : S¹ → S³` with `seifertGenus K = 0` is smoothly ambient isotopic to `TauCeti.unknot`.

Before introducing the megatheorem and genus-zero theorem, Part 1 establishes under standard Lean
axioms slice/Seifert invariance helpers (reusing `TauCeti.sliceGenus_mirror` and
`TauCeti.isSmoothlySlice_mirror_iff` directly from `TauCeti.KnotTheory.Mirror`), private base-case
witnesses, and hypothesis-sharpness counterexamples:

* **Seifert and slice invariance helpers** (under standard Lean axioms): smooth ambient isotopy
  invariance of Seifert genus
  (`SmoothEmbedding.SmoothAmbientIsotopic.seifertGenus_eq`), mirror invariance of Seifert genus
  (`seifertGenus_mirror`), complement homeomorphisms from smooth ambient isotopies
  (`nonempty_compl_homeomorph_of_smoothAmbientIsotopic`), and unknot-vanishing criteria
  (`seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot`,
  `not_smoothAmbientIsotopic_unknot_of_seifertGenus_ne_zero`,
  `isSmoothlySlice_of_smoothAmbientIsotopic_unknot`,
  `sliceGenus_eq_zero_of_smoothAmbientIsotopic_unknot`, `sliceGenus_eq_zero_of_concordant_unknot`,
  `topologicalSliceGenus_eq_zero_of_concordant_unknot`).
* **Base-case witnesses and sharpness for `ozsvathSzabo_tau_sliceGenus_bound`**:
  `GridDiagram.twoByTwo` has `τ = 0` (`GridDiagram.tau_twoByTwo`) and presents `unknot`, every knot
  smoothly ambient isotopic to `unknot`, and every linear-isometry image of `unknot`. Conversely,
  dropping `hG.Presents K` fails on `(GridDiagram.torusLink 1 2, unknot)` where
  `|τ| = 1 > 0 = sliceGenus unknot`, and more generally fails with arbitrarily large gap `k` on
  `(GridDiagram.torusLink 1 (2 * k), unknot)` (`tau_sliceGenus_bound_sharpness_drop_presents`,
  `tau_sliceGenus_bound_sharpness_torusLink_one_two_mul`).
* **Base-case witnesses and sharpness for `smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`**:
  the unknot and every knot smoothly ambient isotopic to it satisfy `seifertGenus K = 0` and
  `SmoothAmbientIsotopic K unknot`, whereas dropping `seifertGenus K = 0` fails on
  `TauCeti.rightHandedTrefoil` (`seifertGenus_zero_sharpness_drop_eq_zero`).

Part 3 derives consequences combining `ozsvathSzabo_tau_sliceGenus_bound` with
`smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`, Ozsváth–Szabó knot genus detection, and
Ghiggini–Ni fiberedness detection:

* `|τ| ≤ seifertGenus K` and vanishing of `τ` for smoothly slice knots and knots smoothly
  concordant to the unknot;
* **Milnor Slice-Genus Theorem** (`sliceGenus_eq_of_presents_torusLink`): every smooth knot
  presented by the standard `(p + 1, q + 1)` torus knot grid (`(p + 1).Coprime (q + 1)`) has exact
  smooth slice genus `p * q / 2 = seifertGenus K`, is non-slice and not concordant to the unknot
  whenever `1 ≤ p` and `1 ≤ q`, and realizes every natural number `k` as `sliceGenus K` along the
  `(2, 2k + 1)` torus knot family;
* Finiteness and attainment of smooth and topological slice genera for grid-presented knots;
* Exact equivalence `seifertGenus K = 0 ↔ SmoothAmbientIsotopic K unknot`, positivity of
  `seifertGenus rightHandedTrefoil`, fiberedness and smooth sliceness of genus-zero knots;
* **Ozsváth–Szabó Unknot Detection**
  (`maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot`,
  `alexanderDim_eq_zero_of_pos_iff_smoothAmbientIsotopic_unknot`,
  `smoothAmbientIsotopic_unknot_of_poincareSeries_eq_one`) and the **Top-Breadth Fibering
  Criterion** (`seifertGenus_eq_and_isFiberedKnot_of_top_alexanderDim_eq_one`).

## Main results

All public declarations live in `namespace PaperLib.KnotTheory.FloerHomology.SliceConcordance`.

### Declarations under standard Lean axioms

* `SmoothEmbedding.SmoothAmbientIsotopic.seifertGenus_eq`, `seifertGenus_mirror`,
  `nonempty_compl_homeomorph_of_smoothAmbientIsotopic`,
  `seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot`,
  `not_smoothAmbientIsotopic_unknot_of_seifertGenus_ne_zero`,
  `isSmoothlySlice_of_smoothAmbientIsotopic_unknot`,
  `sliceGenus_eq_zero_of_smoothAmbientIsotopic_unknot`,
  `sliceGenus_eq_zero_of_concordant_unknot`, `topologicalSliceGenus_eq_zero_of_concordant_unknot`:
  Seifert and slice invariance helpers.
* `GridDiagram.tau_twoByTwo`, `tau_sliceGenus_bound_sharpness_drop_presents`,
  `tau_sliceGenus_bound_sharpness_torusLink_one_two_mul`: base-case computation and sharpness
  counterexamples for `ozsvathSzabo_tau_sliceGenus_bound`.
* `seifertGenus_zero_sharpness_drop_eq_zero`: sharpness counterexample for
  `smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`.
* `smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`,
  `seifertGenus_eq_zero_iff_smoothAmbientIsotopic_unknot`,
  `seifertGenus_pos_of_not_smoothAmbientIsotopic_unknot`, `seifertGenus_rightHandedTrefoil_pos`,
  `isFiberedKnot_of_seifertGenus_eq_zero`, `isSmoothlySlice_of_seifertGenus_eq_zero`: genus-zero
  unknot characterization and consequences proved under standard Lean axioms.

### Canonical `megatheorem` pillar

* `ozsvathSzabo_tau_sliceGenus_bound`: Ozsváth–Szabó (2003) `τ` smooth slice-genus bound.

### `@[megatheorem_corollary]` consequences

* `natAbs_tau_le_seifertGenus_of_presents`, `isSmoothlySlice_imp_tau_eq_zero`,
  `not_isSmoothlySlice_of_tau_ne_zero`, `concordant_unknot_imp_tau_eq_zero`,
  `not_concordant_unknot_of_tau_ne_zero`, `sliceGenus_pos_of_tau_ne_zero`: slice and concordance
  obstructions from `τ`.
* `sliceGenus_eq_of_presents_torusLink`, `sliceGenus_eq_seifertGenus_of_presents_torusLink`,
  `sliceGenus_eq_one_of_presents_torusLink_one_two`,
  `sliceGenus_eq_three_of_presents_torusLink_two_three`,
  `sliceGenus_eq_of_presents_torusLink_one_two_mul`, `not_isSmoothlySlice_of_presents_torusLink`,
  `not_concordant_unknot_of_presents_torusLink`, `sliceGenus_lt_top_of_presents`,
  `topologicalSliceGenus_lt_top_of_presents`,
  `exists_smoothSliceSurface_genus_eq_sliceGenus_of_presents`: Milnor slice-genus theorem,
  torus-knot non-sliceness, and slice-genus finiteness and attainment.
* `maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot`,
  `alexanderDim_eq_zero_of_pos_iff_smoothAmbientIsotopic_unknot`,
  `seifertGenus_eq_and_isFiberedKnot_of_top_alexanderDim_eq_one`,
  `smoothAmbientIsotopic_unknot_of_poincareSeries_eq_one`: Ozsváth–Szabó unknot detection and
  top-breadth fibering criterion.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and the four-ball genus*, Geom. Topol. **7**
  (2003), 615–639, `doi:10.2140/gt.2003.7.615`.
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), 2339–2412, `doi:10.2140/gt.2007.11.2339`.
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015, `doi:10.1090/surv/208`.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and genus bounds*, Geom. Topol. **8** (2004),
  311–334, `doi:10.2140/gt.2004.8.311`.
* P. B. Kronheimer and T. S. Mrowka, *Gauge theory for embedded surfaces, I*, Topology **32**
  (1993), 773–826, `doi:10.1016/0040-9383(93)90051-v`.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN `0-914098-16-0`.
-/

public section

noncomputable section

open Metric Module Set Topology
open scoped Manifold ContDiff

namespace PaperLib.KnotTheory.FloerHomology.SliceConcordance

open TauCeti
open PaperLib.KnotTheory.FloerHomology
open PaperLib.KnotTheory.FloerHomology.GenusFiberedness

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### Part 1: Helpers (under standard Lean axioms), base-case witnesses, and sharpness
counterexamples -/

section StandardAxiomsSliceAndSeifertHelpers

/-- Smoothly ambient isotopic knots in `Sⁿ` have equal Seifert genus. -/
theorem SmoothEmbedding.SmoothAmbientIsotopic.seifertGenus_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)]
    {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : K.SmoothAmbientIsotopic K') :
    seifertGenus K = seifertGenus K' := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h
  have hK' : K.transDiffeomorph Φ.final = K' := SmoothEmbedding.ext fun z ↦ by simp [hΦ z]
  rw [← hK', seifertGenus_transDiffeomorph]

/-- A smooth knot in `Sⁿ` and its mirror image have the same Seifert genus. -/
@[scoped simp]
theorem seifertGenus_mirror {n : ℕ}
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} :
    seifertGenus K.mirror = seifertGenus K := by
  rw [SmoothCircleEmbedding.mirror_def, seifertGenus_transDiffeomorph]

/-- Smoothly ambient isotopic smooth knots in `S³` have homeomorphic complements. -/
theorem nonempty_compl_homeomorph_of_smoothAmbientIsotopic
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : K₁.SmoothAmbientIsotopic K₂) :
    Nonempty (↥(range (K₁ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (K₂ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp h
  have hK₂ : K₁.transDiffeomorph Φ.final = K₂ := SmoothEmbedding.ext fun z ↦ by simp [hΦ z]
  have hrange : Φ.final '' range (K₁ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      range (K₂ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [← SmoothEmbedding.range_transDiffeomorph, hK₂]
  exact nonempty_compl_homeomorph_of_diffeomorph_image_range_eq Φ.final hrange

/-- Every smooth knot in `S³` smoothly ambient isotopic to the unknot has Seifert genus `0`. -/
theorem seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    seifertGenus K = 0 :=
  (SmoothEmbedding.SmoothAmbientIsotopic.seifertGenus_eq hK).trans seifertGenus_unknot

/-- Every smooth knot in `S³` with nonzero Seifert genus is not smoothly ambient isotopic to the
unknot. -/
theorem not_smoothAmbientIsotopic_unknot_of_seifertGenus_ne_zero
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : seifertGenus K ≠ 0) :
    ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  fun hiso ↦ hK (seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot hiso)

/-- Every smooth knot in `S³` smoothly ambient isotopic to the unknot is smoothly slice. -/
theorem isSmoothlySlice_of_smoothAmbientIsotopic_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    IsSmoothlySlice K :=
  hK.isSmoothlySlice_iff.mpr isSmoothlySlice_unknot

/-- Every smooth knot in `S³` smoothly ambient isotopic to the unknot has smooth slice genus `0`. -/
theorem sliceGenus_eq_zero_of_smoothAmbientIsotopic_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    sliceGenus K = 0 :=
  hK.sliceGenus_eq.trans sliceGenus_unknot

/-- Every smooth knot in `S³` smoothly concordant to the unknot has smooth slice genus `0`. -/
theorem sliceGenus_eq_zero_of_concordant_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.Concordant K unknot) :
    sliceGenus K = 0 :=
  (isSmoothlySlice_of_concordant_unknot hK.symm).sliceGenus_eq_zero

/-- Every smooth knot in `S³` smoothly concordant to the unknot has topological slice genus `0`. -/
theorem topologicalSliceGenus_eq_zero_of_concordant_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.Concordant K unknot) :
    topologicalSliceGenus K = 0 :=
  nonpos_iff_eq_zero.1
    (sliceGenus_eq_zero_of_concordant_unknot hK ▸ topologicalSliceGenus_le_sliceGenus)

end StandardAxiomsSliceAndSeifertHelpers

section TauSliceBaseCasesAndSharpness

/-- On the standard `2 × 2` unknot grid `GridDiagram.twoByTwo`, the concordance invariant `τ`
vanishes over every field `R` of characteristic `2`. -/
theorem GridDiagram.tau_twoByTwo (R : Type*) [Field R] [CharP R 2] :
    GridDiagram.twoByTwo.isKnot_of_two.tau R = 0 := by
  have h : ∀ {G : GridDiagram 2} (hG : G.IsKnot), G = GridDiagram.unknot 0 → hG.tau R = 0 := by
    rintro G hG rfl
    exact GridDiagram.tau_unknot R hG
  exact h GridDiagram.twoByTwo.isKnot_of_two GridDiagram.unknot_zero.symm

/-- **Base-case (under standard Lean axioms) witness 1 for `ozsvathSzabo_tau_sliceGenus_bound` (the
unknot)**:
`GridDiagram.twoByTwo` presents `TauCeti.unknot`, and `|(twoByTwo.tau R)| = sliceGenus unknot = 0`
over every field `R` of characteristic `2`. -/
private theorem unknot_tau_sliceGenus_base_witness (R : Type*) [Field R] [CharP R 2] :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two unknot ∧
      ((GridDiagram.twoByTwo.isKnot_of_two.tau R).natAbs : ℕ∞) = sliceGenus unknot ∧
      sliceGenus unknot = 0 := by
  refine ⟨presents_unknot_twoByTwo, ?_, sliceGenus_unknot⟩
  rw [GridDiagram.tau_twoByTwo, Int.natAbs_zero, Nat.cast_zero, sliceGenus_unknot]

/-- **Base-case (under standard Lean axioms) witness 2 for `ozsvathSzabo_tau_sliceGenus_bound`
(ambient isotopy class
of the unknot)**: for every smooth knot `K : S¹ → S³` smoothly ambient isotopic to `unknot` and
every field `R` of characteristic `2`, `GridDiagram.twoByTwo` presents `K` and
`|(twoByTwo.tau R)| ≤ sliceGenus K` (with both equal to `0`). -/
private theorem unknot_ambientIsotopic_tau_sliceGenus_witness (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two K ∧
      ((GridDiagram.twoByTwo.isKnot_of_two.tau R).natAbs : ℕ∞) ≤ sliceGenus K := by
  refine ⟨presents_unknot_twoByTwo.of_smoothAmbientIsotopic hK.symm, ?_⟩
  rw [GridDiagram.tau_twoByTwo, Int.natAbs_zero, Nat.cast_zero]
  exact zero_le

/-- **Base-case (under standard Lean axioms) witness 3 for `ozsvathSzabo_tau_sliceGenus_bound`
(orthogonal isometry
orbit of the unknot, including reflections)**: for every linear isometry `e : ℝ⁴ ≃ₗᵢ[ℝ] ℝ⁴`,
`GridDiagram.twoByTwo` presents `unknot.transDiffeomorph (e.unitSphereDiffeomorph ∞)` and
`|(twoByTwo.tau R)| = sliceGenus (unknot.transDiffeomorph (e.unitSphereDiffeomorph ∞)) = 0`. -/
private theorem unknot_linearIsometry_tau_sliceGenus_witness (R : Type*) [Field R] [CharP R 2]
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two
        (unknot.transDiffeomorph (e.unitSphereDiffeomorph ∞)) ∧
      ((GridDiagram.twoByTwo.isKnot_of_two.tau R).natAbs : ℕ∞) =
        sliceGenus (unknot.transDiffeomorph (e.unitSphereDiffeomorph ∞)) := by
  have hslice : sliceGenus (unknot.transDiffeomorph (e.unitSphereDiffeomorph ∞)) = 0 := by
    rw [sliceGenus_congr_linearIsometryEquiv e (K := unknot) (fun z ↦ by
      rw [SmoothEmbedding.transDiffeomorph_apply,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]),
      sliceGenus_unknot]
  refine ⟨presents_unknot_twoByTwo.transDiffeomorph _, ?_⟩
  rw [GridDiagram.tau_twoByTwo, Int.natAbs_zero, Nat.cast_zero, hslice]

/-- **Sharpness (under standard Lean axioms) counterexample for
`ozsvathSzabo_tau_sliceGenus_bound`**: dropping the
presentation hypothesis `hG.Presents K` fails on `(GridDiagram.torusLink 1 2, unknot)`, where
`|(torusLink 1 2).tau R| = 1` while `sliceGenus unknot = 0`. -/
theorem tau_sliceGenus_bound_sharpness_drop_presents (R : Type*) [Field R] [CharP R 2] :
    ((((GridDiagram.isKnot_torusLink_iff 1 2).mpr (by decide)).tau R).natAbs : ℕ∞) = 1 ∧
      sliceGenus unknot = 0 ∧
      ¬ ((((GridDiagram.isKnot_torusLink_iff 1 2).mpr (by decide)).tau R).natAbs : ℕ∞) ≤
        sliceGenus unknot := by
  have htau :
      ((((GridDiagram.isKnot_torusLink_iff 1 2).mpr (by decide)).tau R).natAbs : ℕ∞) = 1 := by
    rw [GridDiagram.natAbs_tau_torusLink (p := 1) (q := 2) (by decide) R]
    rfl
  refine ⟨htau, sliceGenus_unknot, ?_⟩
  rw [htau, sliceGenus_unknot]
  exact not_le.mpr one_pos

/-- **Unbounded-gap sharpness family for `ozsvathSzabo_tau_sliceGenus_bound`**: for every `k ≥ 1`,
omitting `hG.Presents K` fails on `(GridDiagram.torusLink 1 (2 * k), unknot)`, where
`|(torusLink 1 (2 * k)).tau R| = k > 0 = sliceGenus unknot`. -/
theorem tau_sliceGenus_bound_sharpness_torusLink_one_two_mul (R : Type*) [Field R] [CharP R 2]
    {k : ℕ} (hk : 1 ≤ k) :
    (((GridDiagram.isKnot_torusLink_one_two_mul k).tau R).natAbs : ℕ∞) = (k : ℕ∞) ∧
      sliceGenus unknot = 0 ∧
      ¬ (((GridDiagram.isKnot_torusLink_one_two_mul k).tau R).natAbs : ℕ∞) ≤
        sliceGenus unknot := by
  have htau : (((GridDiagram.isKnot_torusLink_one_two_mul k).tau R).natAbs : ℕ∞) = (k : ℕ∞) := by
    rw [GridDiagram.tau_torusLink_one_two_mul R k, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨htau, sliceGenus_unknot, ?_⟩
  rw [htau, sliceGenus_unknot]
  exact not_le.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))

end TauSliceBaseCasesAndSharpness

section GenusZeroBaseCasesAndSharpness

/-- **Base-case (under standard Lean axioms) witness 1 for
`smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`**:
the standard unknot satisfies both `seifertGenus unknot = 0` and
`SmoothEmbedding.SmoothAmbientIsotopic unknot unknot`. -/
private theorem unknot_seifertGenus_zero_base_witness :
    seifertGenus unknot = 0 ∧ SmoothEmbedding.SmoothAmbientIsotopic unknot unknot :=
  ⟨seifertGenus_unknot, SmoothEmbedding.SmoothAmbientIsotopic.refl unknot⟩

/-- **Base-case (under standard Lean axioms) witness 2 for
`smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`**:
every smooth knot `K : S¹ → S³` smoothly ambient isotopic to `unknot` satisfies
`seifertGenus K = 0 ∧ SmoothEmbedding.SmoothAmbientIsotopic K unknot`. -/
private theorem ambientIsotopic_unknot_seifertGenus_zero_witness
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    seifertGenus K = 0 ∧ SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  ⟨seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot hK, hK⟩

/-- **Sharpness (under standard Lean axioms) counterexample for
`smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero`**: dropping the hypothesis
`seifertGenus K = 0` fails on `TauCeti.rightHandedTrefoil`, which is not smoothly ambient isotopic
to `TauCeti.unknot` (witnessed under standard Lean axioms via non-abelianity of its knot group).
-/
theorem seifertGenus_zero_sharpness_drop_eq_zero :
    ¬ SmoothEmbedding.SmoothAmbientIsotopic rightHandedTrefoil unknot :=
  not_smoothAmbientIsotopic_rightHandedTrefoil_unknot

end GenusZeroBaseCasesAndSharpness

/-! ### Part 2: Canonical `megatheorem` pillar and genus-zero unknot theorem -/

section Megatheorems

/-- **Ozsváth–Szabó `τ`-Invariant Smooth Slice-Genus Bound (2003)** (P. Ozsváth and Z. Szabó,
*Knot Floer homology and the four-ball genus*, Geom. Topol. 7 (2003), 615–639,
`doi:10.2140/gt.2003.7.615`, Theorem 1.1; identified combinatorially with grid homology `τ` by
C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
Geom. Topol. 11 (2007), 2339–2412, `doi:10.2140/gt.2007.11.2339`, and P. S. Ozsváth,
A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys and
Monographs 208, AMS, 2015, `doi:10.1090/surv/208`, Chapter 8): for every knot grid diagram `G`
presenting a smooth knot `K : S¹ → S³` (`hG.Presents K`) and every field `R` of characteristic `2`
(in any universe), the magnitude `|(hG.tau R)|` bounds the smooth four-ball slice genus
`sliceGenus K` from below. -/
megatheorem ozsvathSzabo_tau_sliceGenus_bound
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (R : Type*) [Field R] [CharP R 2]
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    ((hG.tau R).natAbs : ℕ∞) ≤ sliceGenus K

example (R : Type*) [Field R] [CharP R 2] :
    ((GridDiagram.twoByTwo.isKnot_of_two.tau R).natAbs : ℕ∞) ≤ sliceGenus unknot :=
  ozsvathSzabo_tau_sliceGenus_bound GridDiagram.twoByTwo.isKnot_of_two R unknot
    presents_unknot_twoByTwo

example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ((GridDiagram.twoByTwo.isKnot_of_two.tau (ULift.{1} (ZMod 2))).natAbs : ℕ∞) ≤
      sliceGenus unknot :=
  ozsvathSzabo_tau_sliceGenus_bound GridDiagram.twoByTwo.isKnot_of_two (ULift.{1} (ZMod 2)) unknot
    presents_unknot_twoByTwo

/-- **Genus-Zero Unknot Characterization in `S³`** (classical three-manifold topology via the
classification of compact orientable surfaces with one boundary component—identifying any
genus-`0` Seifert surface with a smooth embedded closed 2-disc—together with the smooth
Alexander–Schoenflies / disc-ambient-isotopy theorem in `S³`): every smooth knot `K : S¹ → S³` of
Seifert genus `0` is smoothly ambient isotopic to `TauCeti.unknot`. -/
theorem smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : seifertGenus K = 0) :
    SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  let _ : Nonempty (SeifertSurface K) := seifertGenus_lt_top_iff.mp (by simp [hK])
  obtain ⟨S, hSg⟩ := exists_genus_eq_seifertGenus (K := K)
  have hg : surfaceGenus S.carrier = 0 := by simpa [hK, S.genus_def] using hSg
  let _ : T2Space S.carrier := S.isSmoothEmbedding.isEmbedding.t2Space
  let _ : SecondCountableTopology S.carrier :=
    S.isSmoothEmbedding.isEmbedding.secondCountableTopology
  let _ : IsManifold (𝓡∂ 2) 1 S.carrier := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) S.carrier :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) S.carrier)
  let _ : IsManifold (𝓡∂ (1 + 1)) ∞ S.carrier :=
    inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S.carrier)
  let _ : IsManifold (𝓡∂ (1 + 1)) 1 S.carrier :=
    inferInstanceAs (IsManifold (𝓡∂ 2) 1 S.carrier)
  let _ : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary S.carrier) :=
    isManifold_boundary (n := 1) (k := ∞) S.carrier
  have hsub := isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := ∞) S.carrier
  obtain ⟨σ, hσ⟩ := boundaryDiffeomorphCircle_of_seifertSurface S
  obtain ⟨F, eD, hF_cd, hF0, hF_inj, hF_inv, heD_emb, hcoe_bdry⟩ :=
    exists_inwardDisc_of_surfaceGenus_eq_zero S.orientable ⟨σ⟩ hg
      (fun T _ _ _ _ _ _ _ hO hb1 => nonempty_diffeomorph_sphere_two hO hb1)
  let H : unitInterval × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => S.toFun (F p.1.1 (σ.symm p.2).1)
  have hbdry_cd : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (fun z : Circle => (σ.symm z).1) :=
    hsub.contMDiff.comp σ.symm.contMDiff
  have hH_cd : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 3) ∞ H :=
    S.isSmoothEmbedding.contMDiff.comp (hF_cd.comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk (hbdry_cd.comp contMDiff_snd)))
  have hslice_emb : ∀ t : unitInterval,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z : Circle => H (t, z)) := by
    intro t
    have hFt_cd : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (F t.1) :=
      hF_cd.comp (contMDiff_const.prodMk contMDiff_id)
    have ht_cd : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z : Circle => H (t, z)) :=
      S.isSmoothEmbedding.contMDiff.comp (hFt_cd.comp hbdry_cd)
    have ht_inj : Function.Injective (fun z : Circle => H (t, z)) :=
      S.isSmoothEmbedding.isEmbedding.injective.comp
        ((hF_inj t.1).comp (Subtype.val_injective.comp σ.symm.injective))
    have ht_imm : Manifold.IsImmersion (𝓡 1) (𝓡 3) ∞ (fun z : Circle => H (t, z)) := by
      refine ht_cd.isImmersion_of_injective_mfderiv (by simp) fun z => ?_
      have hS_md : MDifferentiableAt (𝓡∂ 2) (𝓡 3) S.toFun (F t.1 (σ.symm z).1) :=
        S.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp)
      have hFt_md : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (F t.1) (σ.symm z).1 :=
        hFt_cd.mdifferentiableAt (by simp)
      have hsub_md : MDifferentiableAt (𝓡 1) (𝓡∂ 2)
          (Subtype.val : ↥((𝓡∂ 2).boundary S.carrier) → S.carrier) (σ.symm z) :=
        hsub.contMDiff.mdifferentiableAt (by simp)
      have hσs_md : MDifferentiableAt (𝓡 1) (𝓡 1) σ.symm z :=
        σ.symm.contMDiff.mdifferentiableAt (by simp)
      have hcomp_eq : (fun w : Circle => H (t, w)) =
          S.toFun ∘ F t.1 ∘ (Subtype.val : ↥((𝓡∂ 2).boundary S.carrier) → S.carrier) ∘
            σ.symm := rfl
      rw [hcomp_eq,
        mfderiv_comp z hS_md (hFt_md.comp z (hsub_md.comp z hσs_md)),
        mfderiv_comp z hFt_md (hsub_md.comp z hσs_md),
        mfderiv_comp z hsub_md hσs_md]
      have hS_inj := S.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp)
        (F t.1 (σ.symm z).1)
      obtain ⟨eF, heF⟩ := hF_inv t.1 (σ.symm z).1
      have hF_inj_d : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F t.1) (σ.symm z).1) := by
        rw [← heF]; exact eF.injective
      have hsub_inj := hsub.isImmersion.mfderiv_injective (by simp) (σ.symm z)
      have hσs_inj : Function.Injective (mfderiv (𝓡 1) (𝓡 1) σ.symm z) := by
        intro u v huv
        have h1 := congrArg (mfderiv (𝓡 1) (𝓡 1) σ (σ.symm z)) huv
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          ← mfderiv_comp z (σ.contMDiff.mdifferentiableAt (by simp)) hσs_md] at h1
        have hid : (⇑σ ∘ ⇑σ.symm) = id := funext σ.apply_symm_apply
        rw [hid, mfderiv_id] at h1
        exact h1
      exact hS_inj.comp (hF_inj_d.comp (hsub_inj.comp hσs_inj))
    exact ⟨ht_imm, (IsClosedEmbedding.of_continuous_injective_isClosedMap
      ht_cd.continuous ht_inj ht_cd.continuous.isClosedMap).isEmbedding⟩
  let K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    SmoothEmbedding.ofIsSmoothEmbedding (fun z => H (1, z)) (hslice_emb 1)
  have hKK' : SmoothEmbedding.SmoothAmbientIsotopic K K' :=
    SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr
      (SmoothIsotopic.smoothAmbientIsotopic (smoothIsotopic_def.mpr ⟨{
        toContMDiffMap := ⟨H, hH_cd⟩
        map_zero_left := fun z => by
          change S.toFun (F 0 (σ.symm z).1) = K z
          rw [hF0, ← hσ (σ.symm z), σ.apply_symm_apply]
        map_one_left := fun z => by
          change H (1, z) = K' z
          rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
        isSmoothEmbedding := hslice_emb }⟩))
  let ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    S.toFun ∘ InteriorManifold.coeM ∘ eD
  have hψ : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ ψ :=
    isSmoothEmbedding_comp_interiorManifold heD_emb S.isSmoothEmbedding
  have hbdry : ψ '' (𝓡∂ 2).boundary (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      range K' := by
    have h1 : ψ '' (𝓡∂ 2).boundary (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        S.toFun '' (F 1 '' (𝓡∂ 2).boundary S.carrier) := by
      simp only [ψ, image_comp, hcoe_bdry]
    rw [h1]
    ext y
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨σ ⟨x, hx⟩, ?_⟩
      rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
      change S.toFun (F 1 (σ.symm (σ ⟨x, hx⟩)).1) = S.toFun (F 1 x)
      rw [σ.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
      exact ⟨F 1 (σ.symm z).1, ⟨(σ.symm z).1, (σ.symm z).2, rfl⟩, rfl⟩
  exact hKK'.trans (smoothAmbientIsotopic_unknot_of_closedBall_embedding K' ψ hψ hbdry)

end Megatheorems

/-! ### Part 3: Corollaries — Milnor slice genus, concordance obstructions, and unknot detection -/

section Corollaries

/-- **Seifert-genus bound for `τ`**: if a knot grid diagram `G` presents `K : S¹ → S³`, then
`|(hG.tau R)| ≤ seifertGenus K` over any field `R` of characteristic `2`. -/
@[megatheorem_corollary]
theorem natAbs_tau_le_seifertGenus_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    ((hG.tau R).natAbs : ℕ∞) ≤ seifertGenus K :=
  (ozsvathSzabo_tau_sliceGenus_bound hG R K hGK).trans sliceGenus_le_seifertGenus

/-- **Smooth sliceness obstruction via `τ`**: if `G` presents a smoothly slice knot `K : S¹ → S³`,
then `hG.tau R = 0` over every field `R` of characteristic `2`. -/
@[megatheorem_corollary]
theorem isSmoothlySlice_imp_tau_eq_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (hK : IsSmoothlySlice K) :
    hG.tau R = 0 := by
  have hle := ozsvathSzabo_tau_sliceGenus_bound hG R K hGK
  rw [hK.sliceGenus_eq_zero, nonpos_iff_eq_zero] at hle
  exact Int.natAbs_eq_zero.mp (by exact_mod_cast hle)

/-- **Non-sliceness from nonvanishing `τ`**: if `G` presents `K : S¹ → S³` and `hG.tau R ≠ 0`,
then `K` is not smoothly slice. -/
@[megatheorem_corollary]
theorem not_isSmoothlySlice_of_tau_ne_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (htau : hG.tau R ≠ 0) :
    ¬ IsSmoothlySlice K :=
  fun hK ↦ htau (isSmoothlySlice_imp_tau_eq_zero R hGK hK)

/-- **Concordance-to-unknot obstruction via `τ`**: if `G` presents `K : S¹ → S³` and `K` is
smoothly concordant to `unknot`, then `hG.tau R = 0` over every field `R` of characteristic `2`. -/
@[megatheorem_corollary]
theorem concordant_unknot_imp_tau_eq_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (hK : SmoothEmbedding.Concordant K unknot) :
    hG.tau R = 0 :=
  isSmoothlySlice_imp_tau_eq_zero R hGK (isSmoothlySlice_of_concordant_unknot hK.symm)

/-- **Non-concordance to the unknot from nonvanishing `τ`**: if `G` presents `K : S¹ → S³` and
`hG.tau R ≠ 0`, then `K` is not smoothly concordant to `unknot`. -/
@[megatheorem_corollary]
theorem not_concordant_unknot_of_tau_ne_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (htau : hG.tau R ≠ 0) :
    ¬ SmoothEmbedding.Concordant K unknot :=
  fun hK ↦ htau (concordant_unknot_imp_tau_eq_zero R hGK hK)

/-- **Positive smooth slice genus from nonvanishing `τ`**: if `G` presents `K : S¹ → S³` and
`hG.tau R ≠ 0`, then `0 < sliceGenus K`. -/
@[megatheorem_corollary]
theorem sliceGenus_pos_of_tau_ne_zero
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (htau : hG.tau R ≠ 0) :
    0 < sliceGenus K := by
  have hpos : (0 : ℕ∞) < ((hG.tau R).natAbs : ℕ∞) := by
    exact_mod_cast Int.natAbs_pos.mpr htau
  exact hpos.trans_le (ozsvathSzabo_tau_sliceGenus_bound hG R K hGK)

/-- **Milnor Slice-Genus Theorem (Kronheimer–Mrowka 1993; Ozsváth–Szabó 2003)**: for every coprime
pair `(p + 1, q + 1)` and every smooth knot `K : S¹ → S³` presented by the standard torus knot grid
`GridDiagram.torusLink p q`, the smooth four-ball slice genus equals `p * q / 2`. -/
@[megatheorem_corollary]
theorem sliceGenus_eq_of_presents_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    sliceGenus K = ((p * q / 2 : ℕ) : ℕ∞) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlo : ((p * q / 2 : ℕ) : ℕ∞) ≤ sliceGenus K := by
    simpa only [GridDiagram.natAbs_tau_torusLink h (ZMod 2)] using
      ozsvathSzabo_tau_sliceGenus_bound ((GridDiagram.isKnot_torusLink_iff p q).mpr h)
        (ZMod 2) K hK
  have hhi : sliceGenus K ≤ ((p * q / 2 : ℕ) : ℕ∞) :=
    sliceGenus_le_seifertGenus.trans_eq (seifertGenus_eq_of_presents_torusLink h hK)
  exact le_antisymm hhi hlo

/-- **Smooth slice genus equals Seifert genus on torus knots**: for every coprime pair
`(p + 1, q + 1)`, every smooth knot `K : S¹ → S³` presented by `GridDiagram.torusLink p q`
satisfies `sliceGenus K = seifertGenus K`. -/
@[megatheorem_corollary]
theorem sliceGenus_eq_seifertGenus_of_presents_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    sliceGenus K = seifertGenus K :=
  (sliceGenus_eq_of_presents_torusLink h hK).trans
    (seifertGenus_eq_of_presents_torusLink h hK).symm

/-- **Smooth slice genus of the trefoil**: every smooth knot `K : S¹ → S³` presented by the
`5 × 5` trefoil grid `GridDiagram.torusLink 1 2` has smooth slice genus `1`. -/
@[megatheorem_corollary]
theorem sliceGenus_eq_one_of_presents_torusLink_one_two
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff 1 2).mpr (by decide)) K) :
    sliceGenus K = 1 := by
  simpa using sliceGenus_eq_of_presents_torusLink (p := 1) (q := 2) (by decide) hK

/-- **Smooth slice genus of the `(3, 4)` torus knot**: every smooth knot `K : S¹ → S³` presented by
the `7 × 7` `(3, 4)` torus knot grid `GridDiagram.torusLink 2 3` has smooth slice genus `3`. -/
@[megatheorem_corollary]
theorem sliceGenus_eq_three_of_presents_torusLink_two_three
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff 2 3).mpr (by decide)) K) :
    sliceGenus K = 3 := by
  simpa using sliceGenus_eq_of_presents_torusLink (p := 2) (q := 3) (by decide) hK

/-- **Smooth slice genus of `(2, 2k + 1)` torus knots**: for every `k : ℕ`, every smooth knot
`K : S¹ → S³` presented by `GridDiagram.torusLink 1 (2 * k)` has smooth slice genus `k`. -/
@[megatheorem_corollary]
theorem sliceGenus_eq_of_presents_torusLink_one_two_mul (k : ℕ)
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents (GridDiagram.isKnot_torusLink_one_two_mul k) K) :
    sliceGenus K = (k : ℕ∞) := by
  have hcop : (1 + 1).Coprime (2 * k + 1) :=
    (GridDiagram.isKnot_torusLink_iff 1 (2 * k)).mp (GridDiagram.isKnot_torusLink_one_two_mul k)
  have hK' :
      GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff 1 (2 * k)).mpr hcop) K := by
    convert hK
  simpa [one_mul, Nat.mul_div_right k Nat.zero_lt_two] using
    sliceGenus_eq_of_presents_torusLink hcop hK'

/-- **Nontrivial torus knots are not smoothly slice**: for `1 ≤ p`, `1 ≤ q`, and
`(p + 1).Coprime (q + 1)`, no smooth knot `K : S¹ → S³` presented by `GridDiagram.torusLink p q` is
smoothly slice. -/
@[megatheorem_corollary]
theorem not_isSmoothlySlice_of_presents_torusLink {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    ¬ IsSmoothlySlice K := by
  intro hslice
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htau0 := isSmoothlySlice_imp_tau_eq_zero (ZMod 2) hK hslice
  have hnat : p * q / 2 = 0 := by
    rw [← GridDiagram.natAbs_tau_torusLink h (ZMod 2), htau0, Int.natAbs_zero]
  have hdvd : 2 * (p * q / 2) = p * q :=
    Nat.mul_div_cancel' (GridDiagram.two_dvd_mul_of_coprime_add_one h)
  have hpos : 1 ≤ p * q := Nat.mul_pos hp hq
  omega

/-- **Nontrivial torus knots are not smoothly concordant to the unknot**: for `1 ≤ p`, `1 ≤ q`, and
`(p + 1).Coprime (q + 1)`, no smooth knot `K : S¹ → S³` presented by `GridDiagram.torusLink p q` is
smoothly concordant to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem not_concordant_unknot_of_presents_torusLink {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (p + 1).Coprime (q + 1))
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : GridDiagram.IsKnot.Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr h) K) :
    ¬ SmoothEmbedding.Concordant K unknot :=
  fun hconc ↦ not_isSmoothlySlice_of_presents_torusLink hp hq h hK
    (isSmoothlySlice_of_concordant_unknot hconc.symm)

/-- **Finiteness of smooth slice genus for grid-presented knots**: every smooth knot `K : S¹ → S³`
presented by a knot grid diagram has finite smooth slice genus (`sliceGenus K < ⊤`). -/
@[megatheorem_corollary]
theorem sliceGenus_lt_top_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    sliceGenus K < ⊤ :=
  sliceGenus_lt_top_of_seifertGenus_lt_top (seifertGenus_lt_top_of_presents hGK)

/-- **Finiteness of topological slice genus for grid-presented knots**: every smooth knot
`K : S¹ → S³` presented by a knot grid diagram has finite topological slice genus. -/
@[megatheorem_corollary]
theorem topologicalSliceGenus_lt_top_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    topologicalSliceGenus K < ⊤ :=
  topologicalSliceGenus_lt_top_of_seifertGenus_lt_top (seifertGenus_lt_top_of_presents hGK)

/-- **Attainment of smooth slice genus for grid-presented knots**: every smooth knot `K : S¹ → S³`
presented by a knot grid diagram bounds a smooth slice surface realizing `sliceGenus K`. -/
@[megatheorem_corollary]
theorem exists_smoothSliceSurface_genus_eq_sliceGenus_of_presents
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    ∃ S : SmoothSliceSurface K, (S.genus : ℕ∞) = sliceGenus K :=
  exists_genus_eq_sliceGenus_of_seifertGenus_lt_top (seifertGenus_lt_top_of_presents hGK)

/-- **Complete genus-zero characterization of the unknot in `S³`**: a smooth knot `K : S¹ → S³` has
Seifert genus `0` if and only if it is smoothly ambient isotopic to `TauCeti.unknot`. -/
theorem seifertGenus_eq_zero_iff_smoothAmbientIsotopic_unknot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    seifertGenus K = 0 ↔ SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  ⟨smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K,
    seifertGenus_eq_zero_of_smoothAmbientIsotopic_unknot⟩

/-- **Nontrivial knots have positive Seifert genus**: if `K : S¹ → S³` is not smoothly ambient
isotopic to `unknot`, then `0 < seifertGenus K`. -/
theorem seifertGenus_pos_of_not_smoothAmbientIsotopic_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    0 < seifertGenus K :=
  pos_iff_ne_zero.mpr fun h0 ↦ hK (smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K h0)

/-- **Positivity of the Seifert genus of the right-handed trefoil**:
`0 < seifertGenus rightHandedTrefoil`, combining genus-zero unknot detection with the (Lean with
standard axioms) knottedness proof `TauCeti.not_smoothAmbientIsotopic_rightHandedTrefoil_unknot`. -/
theorem seifertGenus_rightHandedTrefoil_pos : 0 < seifertGenus rightHandedTrefoil :=
  seifertGenus_pos_of_not_smoothAmbientIsotopic_unknot
    not_smoothAmbientIsotopic_rightHandedTrefoil_unknot

/-- **Every genus-zero smooth knot in `S³` is fibered**. -/
theorem isFiberedKnot_of_seifertGenus_eq_zero
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : seifertGenus K = 0) :
    IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (isFiberedKnot_iff_of_smoothAmbientIsotopic
    (smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K hK)).mpr isFiberedKnot_unknot

/-- **Every genus-zero smooth knot in `S³` is smoothly slice**. -/
theorem isSmoothlySlice_of_seifertGenus_eq_zero
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : seifertGenus K = 0) :
    IsSmoothlySlice K :=
  isSmoothlySlice_of_smoothAmbientIsotopic_unknot
    (smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K hK)

/-- **Ozsváth–Szabó Unknot Detection Theorem (2004)**: for any knot grid diagram `G` presenting a
smooth knot `K : S¹ → S³`, any blocked column `i`, and any field `R` of characteristic `2`, the
maximal supported Alexander degree of simply blocked grid homology `G-hat(G; R)` equals `0` if and
only if `K` is smoothly ambient isotopic to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    Bigraded.maxAlexanderDegree (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) = (0 : ℤ) ↔
      SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  (seifertGenus_eq_zero_iff_maxAlexanderDegree_eq_zero i R hGK).symm.trans
    (seifertGenus_eq_zero_iff_smoothAmbientIsotopic_unknot K)

/-- **Vanishing of positive Alexander slices detects the unknot**: for any knot grid diagram `G`
presenting `K : S¹ → S³`, any blocked column `i`, and any field `R` of characteristic `2`, all
strictly positive Alexander slices of `G-hat(G; R)` vanish if and only if `K` is smoothly ambient
isotopic to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem alexanderDim_eq_zero_of_pos_iff_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    (∀ a : ℤ, 0 < a →
      Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) a = 0) ↔
      SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  obtain ⟨g, hg, hdeg⟩ := ozsvathSzabo_knotGenus_detection hG i R K hGK
  constructor
  · intro hvanish
    have hg0 : g = 0 := by
      by_contra hne
      have hpos : (0 : ℤ) < (g : ℤ) := by omega
      exact (Bigraded.alexanderDim_pos_of_maxAlexanderDegree_eq hdeg).ne' (hvanish g hpos)
    exact smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K (by rw [hg, hg0]; rfl)
  · intro hiso a ha
    have hdeg0 := (maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot i R hGK).mpr hiso
    exact Bigraded.alexanderDim_eq_zero_of_gt_maxAlexanderDegree
      (hdeg0 ▸ WithBot.coe_lt_coe.mpr ha)

/-- **Top-Breadth Fibering Criterion**: if `G` presents `K : S¹ → S³` and the simply blocked grid
homology `G-hat(G; R)` has Alexander slice dimension `1` at `g : ℕ` and vanishes in every
Alexander degree strictly above `g`, then `seifertGenus K = g` and `K` is a fibered knot. -/
@[megatheorem_corollary]
theorem seifertGenus_eq_and_isFiberedKnot_of_top_alexanderDim_eq_one
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) {g : ℕ}
    (htop : Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) (g : ℤ) = 1)
    (hgt : ∀ a : ℤ, (g : ℤ) < a →
      Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) a = 0) :
    seifertGenus K = (g : ℕ∞) ∧
      IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hmax : Bigraded.maxAlexanderDegree (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) =
      ((g : ℤ) : WithBot ℤ) :=
    Bigraded.maxAlexanderDegree_eq_coe_iff.mpr ⟨by omega, hgt⟩
  obtain ⟨g', hg', hdeg'⟩ := ozsvathSzabo_knotGenus_detection hG i R K hGK
  have hgg' : g' = g := by
    have hint : (g' : ℤ) = (g : ℤ) := WithBot.coe_injective (hdeg'.symm.trans hmax)
    exact_mod_cast hint
  have htopDim : Bigraded.topAlexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) =
      1 := by
    rw [Bigraded.topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hmax, htop]
  exact ⟨by rw [hg', hgg'], (ozsvathSzabo_ni_fiberedness_detection hG i R K hGK).mpr htopDim⟩

/-- **Unit Poincaré series detects the unknot**: if `G` presents `K : S¹ → S³` and
`hG.bigradedSimplyBlockedHomologyPoincareSeries R i = 1`, then `K` is smoothly ambient isotopic to
`TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem smoothAmbientIsotopic_unknot_of_poincareSeries_eq_one
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K)
    (hP : hG.bigradedSimplyBlockedHomologyPoincareSeries R i = 1) :
    SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  smoothAmbientIsotopic_unknot_of_seifertGenus_eq_zero K
    (seifertGenus_eq_zero_and_isFiberedKnot_of_poincareSeries_eq_one i R hGK hP).1

end Corollaries

end PaperLib.KnotTheory.FloerHomology.SliceConcordance
