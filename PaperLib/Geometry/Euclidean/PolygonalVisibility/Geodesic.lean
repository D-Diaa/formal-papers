module

public import PaperLib.Geometry.Euclidean.PolygonalVisibility.Defs
public import PaperLib.Geometry.Euclidean.PolygonalVisibility.WithHoles
public import PaperLib.Topology.Path.Variation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Geodesic Paths, Link Visibility, and Geodesic/Link Beer Indices

Intrinsic geodesic distance, path optimality, Arzelà–Ascoli shortest-path existence and Borel
measurability on compact sets, multi-link polygonal visibility (`linkVisibleIn`, `linkDistance`,
`linkVisPolygon`), generalized link/geodesic Beer indices (`linkBeerIndex`, `geodesicBeerIndex`),
and concrete quantitative separating planar witnesses:

* **Intrinsic curves and geodesic distance**: `IsCurveJoiningIn`, `eGeodesicDist`, `geodesicDist`,
  `IsGeodesicIn`, Euclidean lower bound (`edist_le_eGeodesicDist`, `dist_le_geodesicDist`),
  reflexivity/symmetry/triangle inequality, domain anti-monotonicity, and exact equality with
  Euclidean distance whenever `segment ℝ p q ⊆ S` (in particular on convex sets).
* **Compactness, geodesic attainment, and measurability**: `exists_isGeodesicIn_of_isCompact`
  (any two points at finite geodesic distance in a compact subset of a proper metric space are
  joined by a length-attaining curve) and `isClosed_setOf_eGeodesicDist_le_of_isCompact`
  (yielding global Borel measurability of `eGeodesicDist S` and `geodesicRatio S` on compact
  domains via lower semicontinuity).
* **Link distance and $k$-link visibility**: `linkVisibleIn`, `linkVisPolygon`, `linkDistance`,
  collapsing to direct visibility at `k = 1` (`linkVisibleIn_one_iff`, `linkVisPolygon_one`),
  monotonicity in `k`, symmetry, concatenation, finite-geodesic-distance guarantee, and closedness
  and Borel measurability on compact domains (`isClosed_setOf_linkVisibleIn_of_isCompact`).
* **Generalized Beer indices**: `linkBeerIndex` (`linkBeerIndex S 1 = beerIndex S`, monotonicity in
  `k`, `[0, 1]` bounds, `= 1` for convex or $k$-link-complete domains) and `geodesicBeerIndex`
  (`beerIndex S ≤ geodesicBeerIndex S ≤ 1`, `= 1` for compact convex domains).
* **Concrete planar witnesses**:
  - `Polygon.dartPolygon.enclosedRegion` is star-shaped from `0`, giving `linkVisibleIn ... 2 p q`
    for all pairs and strictly separating `linkBeerIndex ... 1 < linkBeerIndex ... 2 = 1`.
  - On `puncturedSquare.closedRegion` (`[0, 4]^2 \ (1, 2)^2`), the pair `(!₂[1 / 2, 3 / 2],
    !₂[5 / 2, 3 / 2])` has `¬ visibleIn ... p q`, `linkDistance ... p q = 2`, and exact geodesic
    distance `geodesicDist puncturedSquare.closedRegion p q = Real.sqrt 2 + 1 > 2`.

## Main definitions

* `PaperLib.EuclideanGeometry.IsCurveJoiningIn`, `PaperLib.EuclideanGeometry.eGeodesicDist`,
  `PaperLib.EuclideanGeometry.geodesicDist`, `PaperLib.EuclideanGeometry.IsGeodesicIn`.
* `PaperLib.EuclideanGeometry.linkVisibleIn`, `PaperLib.EuclideanGeometry.linkVisPolygon`,
  `PaperLib.EuclideanGeometry.linkDistance`, `PaperLib.EuclideanGeometry.linkBeerIndex`,
  `PaperLib.EuclideanGeometry.geodesicRatio`, `PaperLib.EuclideanGeometry.geodesicBeerIndex`.

## Main results

* `PaperLib.EuclideanGeometry.exists_isGeodesicIn_of_isCompact`,
  `PaperLib.EuclideanGeometry.isClosed_setOf_eGeodesicDist_le_of_isCompact`.
* `PaperLib.EuclideanGeometry.isClosed_setOf_linkVisibleIn_of_isCompact`.
* `PaperLib.EuclideanGeometry.linkBeerIndex_dartPolygon_two`,
  `PaperLib.EuclideanGeometry.linkDistance_puncturedSquare`,
  `PaperLib.EuclideanGeometry.geodesicDist_puncturedSquare`.

## References

* Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer,
  1999, doi:10.1007/978-3-662-12494-9.
* Juha Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
* Joseph O'Rourke, *Computational Geometry in C*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511804120.
* Gerald Beer, *The index of convexity and the visibility function*, Pacific Journal of
  Mathematics 44 (1973), 59–67, doi:10.2140/pjm.1973.44.59.
-/

public section

open MeasureTheory Set Filter EuclideanGeometry
open scoped EuclideanGeometry ENNReal NNReal unitInterval Topology

namespace PaperLib.EuclideanGeometry

/-! ### Section 1: Intrinsic Joining Curves and Geodesic Distance -/

section GeodesicMetric

variable {E : Type*}

/-- Predicate that `γ : ℝ → E` is a continuous curve on `[0, 1]` starting at `p`, ending at `q`,
and remaining inside `S`. -/
@[expose] def IsCurveJoiningIn [TopologicalSpace E] (S : Set E) (γ : ℝ → E) (p q : E) : Prop :=
  TauCeti.IsCurveJoining γ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S

/-- Definitional unfolding of `IsCurveJoiningIn`. -/
theorem isCurveJoiningIn_def [TopologicalSpace E] (S : Set E) (γ : ℝ → E) (p q : E) :
    IsCurveJoiningIn S γ p q = (TauCeti.IsCurveJoining γ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) :=
  rfl

/-- Characterization of `IsCurveJoiningIn`. -/
@[grind =]
theorem isCurveJoiningIn_iff [TopologicalSpace E] {S : Set E} {γ : ℝ → E} {p q : E} :
    IsCurveJoiningIn S γ p q ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S :=
  ⟨fun h ↦ ⟨h.1.continuousOn, h.1.source, h.1.target, h.2⟩,
    fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

theorem isCurveJoiningIn_mono [TopologicalSpace E] {S T : Set E} (hST : S ⊆ T) {γ : ℝ → E}
    {p q : E} (h : IsCurveJoiningIn S γ p q) : IsCurveJoiningIn T γ p q :=
  ⟨h.1, fun t ht ↦ hST (h.2 t ht)⟩

theorem isCurveJoiningIn_refl [TopologicalSpace E] {S : Set E} {p : E} (hp : p ∈ S) :
    IsCurveJoiningIn S (fun _ ↦ p) p p :=
  ⟨⟨continuousOn_const, rfl, rfl⟩, fun _ _ ↦ hp⟩

theorem isCurveJoiningIn_symm [TopologicalSpace E] {S : Set E} {γ : ℝ → E} {p q : E}
    (h : IsCurveJoiningIn S γ p q) : IsCurveJoiningIn S (fun t ↦ γ (1 - t)) q p := by
  refine ⟨⟨h.1.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_, ?_, ?_⟩,
    fun t ht ↦ h.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  · intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simpa using h.1.target
  · simpa using h.1.source

private noncomputable def isCurveJoiningIn_toPath [TopologicalSpace E] {S : Set E} {γ : ℝ → E}
    {p q : E} (h : IsCurveJoiningIn S γ p q) : Path p q where
  toFun := (Icc (0 : ℝ) 1).domRestrict γ
  continuous_toFun := h.1.continuousOn.domRestrict
  source' := h.1.source
  target' := h.1.target

private lemma isCurveJoiningIn_toPath_extend_eq [TopologicalSpace E] {S : Set E} {γ : ℝ → E}
    {p q : E} (h : IsCurveJoiningIn S γ p q) :
    EqOn (isCurveJoiningIn_toPath h).extend γ (Icc 0 1) := by
  intro t ht
  rw [(isCurveJoiningIn_toPath h).extend_apply ht]
  rfl

private lemma isCurveJoiningIn_toPath_mem [TopologicalSpace E] {S : Set E} {γ : ℝ → E}
    {p q : E} (h : IsCurveJoiningIn S γ p q) (t : I) :
    isCurveJoiningIn_toPath h t ∈ S :=
  h.2 t t.2

private lemma eVariationOn_symm_Icc [PseudoEMetricSpace E] (γ : ℝ → E) :
    eVariationOn (fun t ↦ γ (1 - t)) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ 1 - t) (Icc 0 1) := fun s _ t _ hst ↦ by linarith
  have himg : (fun t : ℝ ↦ 1 - t) '' Icc 0 1 = Icc 0 1 := by
    ext u
    refine ⟨?_, fun hu ↦ ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by ring⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp := eVariationOn.comp_eq_of_antitoneOn γ (fun t : ℝ ↦ 1 - t) hanti
  rw [himg] at hcomp
  exact hcomp

theorem isCurveJoiningIn_of_path [TopologicalSpace E] {S : Set E} {p q : E} (δ : Path p q)
    (hδ : range δ ⊆ S) : IsCurveJoiningIn S δ.extend p q := by
  refine ⟨TauCeti.isCurveJoining_extend δ, fun t ht ↦ hδ ?_⟩
  rw [δ.extend_apply ht]
  exact ⟨⟨t, ht⟩, rfl⟩

/-- Concatenation of two joining curves inside `S` yields a joining curve inside `S` whose total
variation equals the sum of the two variations. -/
theorem exists_isCurveJoiningIn_trans [PseudoEMetricSpace E] {S : Set E} {γ₁ γ₂ : ℝ → E}
    {p w q : E} (h₁ : IsCurveJoiningIn S γ₁ p w) (h₂ : IsCurveJoiningIn S γ₂ w q) :
    ∃ γ : ℝ → E, IsCurveJoiningIn S γ p q ∧
      eVariationOn γ (Icc 0 1) = eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
  let δ₁ := isCurveJoiningIn_toPath h₁
  let δ₂ := isCurveJoiningIn_toPath h₂
  let δ := δ₁.trans δ₂
  refine ⟨δ.extend, isCurveJoiningIn_of_path δ ?_, ?_⟩
  · rw [Path.trans_range]
    rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact isCurveJoiningIn_toPath_mem h₁ t
    · exact isCurveJoiningIn_toPath_mem h₂ t
  · rw [Path.eVariationOn_extend δ, Path.eVariationOn_trans δ₁ δ₂,
      ← Path.eVariationOn_extend δ₁, ← Path.eVariationOn_extend δ₂,
      eVariationOn.eq_of_eqOn (isCurveJoiningIn_toPath_extend_eq h₁),
      eVariationOn.eq_of_eqOn (isCurveJoiningIn_toPath_extend_eq h₂)]

/-- Extended intrinsic geodesic distance between `p` and `q` inside `S`: the infimum of curve
variations over all continuous curves in `S` from `p` to `q`. -/
@[expose] noncomputable def eGeodesicDist [PseudoEMetricSpace E] (S : Set E) (p q : E) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → E) (_ : IsCurveJoiningIn S γ p q), eVariationOn γ (Icc 0 1)

/-- Definitional unfolding of `eGeodesicDist`. -/
theorem eGeodesicDist_def [PseudoEMetricSpace E] (S : Set E) (p q : E) :
    eGeodesicDist S p q =
      ⨅ (γ : ℝ → E) (_ : IsCurveJoiningIn S γ p q), eVariationOn γ (Icc 0 1) :=
  rfl

/-- Real-valued intrinsic geodesic distance `(eGeodesicDist S p q).toReal`. -/
@[expose] noncomputable def geodesicDist [PseudoEMetricSpace E] (S : Set E) (p q : E) : ℝ :=
  (eGeodesicDist S p q).toReal

/-- Definitional unfolding of `geodesicDist`. -/
theorem geodesicDist_def [PseudoEMetricSpace E] (S : Set E) (p q : E) :
    geodesicDist S p q = (eGeodesicDist S p q).toReal :=
  rfl

/-- Predicate that `γ` is a shortest continuous curve from `p` to `q` inside `S`. -/
@[expose] def IsGeodesicIn [PseudoEMetricSpace E] (S : Set E) (γ : ℝ → E) (p q : E) : Prop :=
  IsCurveJoiningIn S γ p q ∧ eVariationOn γ (Icc 0 1) = eGeodesicDist S p q

/-- Definitional unfolding of `IsGeodesicIn`. -/
theorem isGeodesicIn_def [PseudoEMetricSpace E] (S : Set E) (γ : ℝ → E) (p q : E) :
    IsGeodesicIn S γ p q =
      (IsCurveJoiningIn S γ p q ∧ eVariationOn γ (Icc 0 1) = eGeodesicDist S p q) :=
  rfl

/-- Characterization of `IsGeodesicIn`. -/
@[simp, grind =]
theorem isGeodesicIn_iff [PseudoEMetricSpace E] {S : Set E} {γ : ℝ → E} {p q : E} :
    IsGeodesicIn S γ p q ↔
      IsCurveJoiningIn S γ p q ∧ eVariationOn γ (Icc 0 1) = eGeodesicDist S p q :=
  Iff.rfl

theorem eGeodesicDist_le_of_isCurveJoiningIn [PseudoEMetricSpace E] {S : Set E} {γ : ℝ → E}
    {p q : E} (h : IsCurveJoiningIn S γ p q) :
    eGeodesicDist S p q ≤ eVariationOn γ (Icc 0 1) :=
  iInf₂_le γ h

theorem edist_le_eGeodesicDist [PseudoEMetricSpace E] (S : Set E) (p q : E) :
    edist p q ≤ eGeodesicDist S p q :=
  le_iInf₂ fun _ h ↦ h.1.edist_le

theorem dist_le_geodesicDist [PseudoMetricSpace E] {S : Set E} {p q : E}
    (hfin : eGeodesicDist S p q ≠ ⊤) : dist p q ≤ geodesicDist S p q := by
  have h1 := edist_le_eGeodesicDist S p q
  rw [edist_dist] at h1
  rw [geodesicDist_def]
  calc
    dist p q = (ENNReal.ofReal (dist p q)).toReal := (ENNReal.toReal_ofReal dist_nonneg).symm
    _ ≤ (eGeodesicDist S p q).toReal := ENNReal.toReal_mono hfin h1

theorem geodesicDist_nonneg [PseudoMetricSpace E] (S : Set E) (p q : E) :
    0 ≤ geodesicDist S p q :=
  ENNReal.toReal_nonneg

theorem eGeodesicDist_self [PseudoEMetricSpace E] {S : Set E} {p : E} (hp : p ∈ S) :
    eGeodesicDist S p p = 0 := by
  refine le_antisymm ?_ bot_le
  have hconst : eVariationOn (fun _ : ℝ ↦ p) (Icc 0 1) = 0 :=
    eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  exact hconst ▸ eGeodesicDist_le_of_isCurveJoiningIn (isCurveJoiningIn_refl hp)

@[simp]
theorem geodesicDist_self [PseudoMetricSpace E] {S : Set E} {p : E} (hp : p ∈ S) :
    geodesicDist S p p = 0 := by
  simp [geodesicDist_def, eGeodesicDist_self hp]

theorem eGeodesicDist_symm [PseudoEMetricSpace E] (S : Set E) (p q : E) :
    eGeodesicDist S p q = eGeodesicDist S q p := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ hγ ↦ ?_
    calc
      eGeodesicDist S p q ≤ eVariationOn (fun t ↦ γ (1 - t)) (Icc 0 1) :=
        eGeodesicDist_le_of_isCurveJoiningIn (isCurveJoiningIn_symm hγ)
      _ = eVariationOn γ (Icc 0 1) := eVariationOn_symm_Icc γ
  · refine le_iInf₂ fun γ hγ ↦ ?_
    calc
      eGeodesicDist S q p ≤ eVariationOn (fun t ↦ γ (1 - t)) (Icc 0 1) :=
        eGeodesicDist_le_of_isCurveJoiningIn (isCurveJoiningIn_symm hγ)
      _ = eVariationOn γ (Icc 0 1) := eVariationOn_symm_Icc γ

theorem geodesicDist_symm [PseudoMetricSpace E] (S : Set E) (p q : E) :
    geodesicDist S p q = geodesicDist S q p := by
  simp [geodesicDist_def, eGeodesicDist_symm]

theorem eGeodesicDist_triangle [PseudoEMetricSpace E] (S : Set E) (p w q : E) :
    eGeodesicDist S p q ≤ eGeodesicDist S p w + eGeodesicDist S w q := by
  by_cases h1 : eGeodesicDist S p w = ⊤
  · simp [h1]
  by_cases h2 : eGeodesicDist S w q = ⊤
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1_lt : eGeodesicDist S p w < eGeodesicDist S p w + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right h1 (ENNReal.div_ne_zero.mpr ⟨by positivity, by simp⟩)
  have h2_lt : eGeodesicDist S w q < eGeodesicDist S w q + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right h2 (ENNReal.div_ne_zero.mpr ⟨by positivity, by simp⟩)
  simp only [eGeodesicDist_def, iInf_lt_iff, exists_prop] at h1_lt h2_lt
  obtain ⟨γ₁, hγ₁, hl₁⟩ := h1_lt
  obtain ⟨γ₂, hγ₂, hl₂⟩ := h2_lt
  obtain ⟨γ, hγ, hl⟩ := exists_isCurveJoiningIn_trans hγ₁ hγ₂
  calc
    eGeodesicDist S p q ≤ eVariationOn γ (Icc 0 1) := eGeodesicDist_le_of_isCurveJoiningIn hγ
    _ = eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := hl
    _ ≤ (eGeodesicDist S p w + (ε : ℝ≥0∞) / 2) + (eGeodesicDist S w q + (ε : ℝ≥0∞) / 2) :=
        add_le_add hl₁.le hl₂.le
    _ = eGeodesicDist S p w + eGeodesicDist S w q + ε := by
        rw [add_assoc, add_left_comm ((ε : ℝ≥0∞) / 2), add_assoc, ENNReal.add_halves,
          ← add_assoc]

theorem geodesicDist_triangle [PseudoMetricSpace E] {S : Set E} {p w q : E}
    (h1 : eGeodesicDist S p w ≠ ⊤) (h2 : eGeodesicDist S w q ≠ ⊤) :
    geodesicDist S p q ≤ geodesicDist S p w + geodesicDist S w q := by
  have hle := eGeodesicDist_triangle S p w q
  have hsum_ne : eGeodesicDist S p w + eGeodesicDist S w q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  simpa only [geodesicDist_def, ENNReal.toReal_add h1 h2] using
    ENNReal.toReal_mono hsum_ne hle

theorem eGeodesicDist_anti [PseudoEMetricSpace E] {S T : Set E} (hST : S ⊆ T) (p q : E) :
    eGeodesicDist T p q ≤ eGeodesicDist S p q :=
  le_iInf₂ fun _ hγ ↦ eGeodesicDist_le_of_isCurveJoiningIn (isCurveJoiningIn_mono hST hγ)

theorem eGeodesicDist_eq_edist_of_segment_subset [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {p q : E} (hseg : segment ℝ p q ⊆ S) :
    eGeodesicDist S p q = edist p q := by
  refine le_antisymm ?_ (edist_le_eGeodesicDist S p q)
  have hgs := TauCeti.isGeodesicSegment_lineMap p q
  have hjoin : IsCurveJoiningIn S (AffineMap.lineMap p q) p q :=
    ⟨hgs.isCurveJoining, fun t ht ↦ hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1,
      sub_add_cancel 1 t, by simp [AffineMap.lineMap_apply_module, sub_smul]⟩⟩
  exact (eGeodesicDist_le_of_isCurveJoiningIn hjoin).trans_eq hgs.eVariationOn_eq

theorem geodesicDist_eq_dist_of_segment_subset [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {p q : E} (hseg : segment ℝ p q ⊆ S) :
    geodesicDist S p q = dist p q := by
  simp [geodesicDist_def, eGeodesicDist_eq_edist_of_segment_subset hseg, edist_dist]

theorem eGeodesicDist_eq_edist_of_convex [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    eGeodesicDist S p q = edist p q :=
  eGeodesicDist_eq_edist_of_segment_subset (hS.segment_subset hp hq)

theorem geodesicDist_eq_dist_of_convex [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    geodesicDist S p q = dist p q :=
  geodesicDist_eq_dist_of_segment_subset (hS.segment_subset hp hq)

section AscoliGeodesic

variable [MetricSpace E]

private lemma isCompact_continuousMap_mem_lipschitzWith {S : Set E} (hS : IsCompact S)
    (B : ℝ≥0) :
    IsCompact {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f} := by
  set K : Set C(I, E) := {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {f : C(I, E) | ∀ t : I, f t ∈ S} := by
      have heq : {f : C(I, E) | ∀ t : I, f t ∈ S} = ⋂ t : I, (fun f : C(I, E) ↦ f t) ⁻¹' S := by
        ext f; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ hS.isClosed.preimage (continuous_eval_const t)
    exact h1.inter ((isClosed_setOfPred_lipschitzWith B).preimage continuous_coeFun)
  have hequi : Equicontinuous fun f : K ↦ ⇑f.1 :=
    (LipschitzWith.uniformEquicontinuous (fun f : K ↦ ⇑f.1) B fun f ↦ f.2.2).equicontinuous
  have hfpt (t : I) : ∃ Q : Set E, IsCompact Q ∧ ∀ f : K, f.1 t ∈ Q :=
    ⟨S, hS, fun f ↦ f.2.1 t⟩
  refine (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hfpt).of_isClosed_subset
    hK_closed ?_
  intro f hf
  exact subset_closure ⟨⟨f, hf⟩, rfl⟩

private lemma isCompact_continuousMap_mem_lipschitz_var {S : Set E} (hS : IsCompact S)
    (B : ℝ≥0) (c : ℝ≥0∞) :
    IsCompact {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f ∧ eVariationOn f univ ≤ c} := by
  have heq : {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f ∧ eVariationOn f univ ≤ c} =
      {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f} ∩
        {f : C(I, E) | eVariationOn f univ ≤ c} := by
    ext f; simp [and_assoc]
  rw [heq]
  exact (isCompact_continuousMap_mem_lipschitzWith hS B).inter_right
    ((ContinuousMap.lowerSemicontinuous_eVariationOn univ).isClosed_preimage c)

private lemma exists_constantSpeed_path_le_of_eGeodesicDist_lt {S : Set E} {p q : E}
    {B : ℝ≥0} {c : ℝ≥0∞} (hcB : c ≤ B) (hlt : eGeodesicDist S p q < c) :
    ∃ f : C(I, E),
      ((∀ t : I, f t ∈ S) ∧ LipschitzWith B f ∧ eVariationOn f univ ≤ c) ∧
      (f 0, f 1) = (p, q) := by
  simp only [eGeodesicDist_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨γ, hγ, hvar⟩ := hlt
  let δ : Path p q := isCurveJoiningIn_toPath hγ
  have hδ_var : eVariationOn δ univ = eVariationOn γ (Icc 0 1) := by
    rw [← Path.eVariationOn_extend δ]
    exact eVariationOn.eq_of_eqOn (isCurveJoiningIn_toPath_extend_eq hγ)
  have hδ_lt : eVariationOn δ univ < c := hδ_var ▸ hvar
  have hδ_bv : BoundedVariationOn δ univ := (lt_of_lt_of_le hδ_lt le_top).ne
  let cs : Path p q := δ.constantSpeed hδ_bv
  have hlip_cs : LipschitzWith (eVariationOn δ univ).toReal.toNNReal cs :=
    δ.lipschitzWith_constantSpeed hδ_bv
  have hle_nn : (eVariationOn δ univ).toReal.toNNReal ≤ B := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg B), ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_toReal_le.trans (hδ_lt.le.trans hcB)
  refine ⟨(cs : C(I, E)), ⟨fun t ↦ ?_, hlip_cs.weaken hle_nn, ?_⟩, ?_⟩
  · have hmem : cs t ∈ range cs := mem_range_self t
    rw [δ.range_constantSpeed hδ_bv] at hmem
    obtain ⟨u, hu⟩ := hmem
    exact hu ▸ isCurveJoiningIn_toPath_mem hγ u
  · change eVariationOn cs univ ≤ c
    rw [δ.eVariationOn_constantSpeed hδ_bv]
    exact hδ_lt.le
  · ext <;> simp [cs.source, cs.target]

private lemma eGeodesicDist_le_of_continuousMap {S : Set E} {p q : E} {f : C(I, E)}
    (hfS : ∀ t : I, f t ∈ S) (hf0 : f 0 = p) (hf1 : f 1 = q) :
    eGeodesicDist S p q ≤ eVariationOn f univ := by
  let δ : Path p q := ⟨f, hf0, hf1⟩
  have hjoin : IsCurveJoiningIn S δ.extend p q := isCurveJoiningIn_of_path δ fun x hx ↦ by
    obtain ⟨t, rfl⟩ := hx
    exact hfS t
  have heq : eVariationOn δ.extend (Icc 0 1) = eVariationOn f univ := by
    rw [Path.eVariationOn_extend δ]
    rfl
  exact heq ▸ eGeodesicDist_le_of_isCurveJoiningIn hjoin

private lemma isGeodesicIn_of_continuousMap_eq {S : Set E} {p q : E} {f : C(I, E)}
    (hfS : ∀ t : I, f t ∈ S) (hf0 : f 0 = p) (hf1 : f 1 = q)
    (hle : eVariationOn f univ ≤ eGeodesicDist S p q) :
    IsGeodesicIn S (⟨f, hf0, hf1⟩ : Path p q).extend p q := by
  let δ : Path p q := ⟨f, hf0, hf1⟩
  have hjoin : IsCurveJoiningIn S δ.extend p q := isCurveJoiningIn_of_path δ fun x hx ↦ by
    obtain ⟨t, rfl⟩ := hx
    exact hfS t
  have heq : eVariationOn δ.extend (Icc 0 1) = eVariationOn f univ := by
    rw [Path.eVariationOn_extend δ]
    rfl
  exact ⟨hjoin, le_antisymm (heq ▸ hle) (eGeodesicDist_le_of_isCurveJoiningIn hjoin)⟩

private lemma nat_add_one_inv_le_of_pos (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ M : ℕ, ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  refine ⟨M, ?_⟩
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.one_le_ofReal.mpr ?_
  have := mul_lt_mul_of_pos_right hM (by positivity : (0 : ℝ) < (M : ℝ) + 1)
  rw [one_div_mul_cancel (by positivity)] at this
  push_cast
  rw [mul_comm]
  exact this.le

private lemma add_inv_le_toNNReal_add_one {c : ℝ≥0∞} (hc : c ≠ ⊤) (n : ℕ) :
    c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((c.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
  have h1 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact_mod_cast (by omega : 1 ≤ n + 1)
  have hc_eq : c = (c.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hc).symm
  calc
    c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (c.toNNReal : ℝ≥0∞) + 1 := add_le_add hc_eq.le h1
    _ = ((c.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by simp

private lemma exists_continuousMap_var_le_of_seq {S : Set E} (hS : IsCompact S) {p q : E}
    {c : ℝ≥0∞}
    (hmem : ∀ n : ℕ, ∃ f : C(I, E),
      ((∀ t : I, f t ∈ S) ∧ LipschitzWith (c.toNNReal + 1) f ∧
        eVariationOn f univ ≤ c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∧ (f 0, f 1) = (p, q)) :
    ∃ f : C(I, E), (∀ t : I, f t ∈ S) ∧ (f 0, f 1) = (p, q) ∧ eVariationOn f univ ≤ c := by
  let B : ℝ≥0 := c.toNNReal + 1
  let ev : C(I, E) → E × E := fun f ↦ (f 0, f 1)
  have hev_cont : Continuous ev :=
    (continuous_eval_const (0 : I)).prodMk (continuous_eval_const (1 : I))
  let N (n : ℕ) : Set C(I, E) :=
    {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f ∧
      eVariationOn f univ ≤ c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} ∩ ev ⁻¹' {(p, q)}
  have hN_cpt (n : ℕ) : IsCompact (N n) :=
    (isCompact_continuousMap_mem_lipschitz_var hS B _).inter_right
      (isClosed_singleton.preimage hev_cont)
  have hN_ne (n : ℕ) : (N n).Nonempty := by
    obtain ⟨f, hf, hfev⟩ := hmem n
    exact ⟨f, hf, hfev⟩
  have hN_step (n : ℕ) : N (n + 1) ⊆ N n := by
    rintro f ⟨⟨hfS, hflip, hfvar⟩, hfev⟩
    exact ⟨⟨hfS, hflip, hfvar.trans (add_le_add_right (by gcongr; omega) c)⟩, hfev⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    N hN_step hN_ne (hN_cpt 0) (fun n ↦ (hN_cpt n).isClosed)
  simp only [mem_iInter, N, mem_inter_iff, mem_preimage, mem_singleton_iff] at hf
  refine ⟨f, (hf 0).1.1, (hf 0).2, ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨M, hM⟩ := nat_add_one_inv_le_of_pos ε hε
  exact ((hf M).1.2.2).trans (add_le_add_right hM c)

/-- On any compact set `S` in a proper metric space `E`, `{pq | pq.1 ∈ S ∧ pq.2 ∈ S ∧
eGeodesicDist S pq.1 pq.2 ≤ c}` is closed in `E × E` for every `c : ℝ≥0∞`. -/
theorem isClosed_setOf_eGeodesicDist_le_of_isCompact {S : Set E} (hS : IsCompact S) (c : ℝ≥0∞) :
    IsClosed {pq : E × E | pq.1 ∈ S ∧ pq.2 ∈ S ∧ eGeodesicDist S pq.1 pq.2 ≤ c} := by
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · convert (hS.isClosed.prod hS.isClosed) using 1
    ext pq; simp
  let B : ℝ≥0 := c.toNNReal + 1
  let ev : C(I, E) → E × E := fun f ↦ (f 0, f 1)
  have hev_cont : Continuous ev :=
    (continuous_eval_const (0 : I)).prodMk (continuous_eval_const (1 : I))
  let M (n : ℕ) : Set C(I, E) :=
    {f : C(I, E) | (∀ t : I, f t ∈ S) ∧ LipschitzWith B f ∧
      eVariationOn f univ ≤ c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}
  have hev_closed (n : ℕ) : IsClosed (ev '' M n) :=
    ((isCompact_continuousMap_mem_lipschitz_var hS B _).image hev_cont).isClosed
  have heq_set :
      {pq : E × E | pq.1 ∈ S ∧ pq.2 ∈ S ∧ eGeodesicDist S pq.1 pq.2 ≤ c} =
        (S ×ˢ S) ∩ ⋂ n : ℕ, ev '' M n := by
    ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter]
    constructor
    · rintro ⟨hp, hq, hle⟩
      refine ⟨⟨hp, hq⟩, fun n ↦ ?_⟩
      have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hlt : eGeodesicDist S p q < c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        lt_of_le_of_lt hle (ENNReal.lt_add_right hc_top hpos.ne')
      exact exists_constantSpeed_path_le_of_eGeodesicDist_lt (add_inv_le_toNNReal_add_one hc_top n)
        hlt
    · rintro ⟨⟨hp, hq⟩, hmem⟩
      obtain ⟨f, hfS, hfev, hvar⟩ := exists_continuousMap_var_le_of_seq hS hmem
      exact ⟨hp, hq, (eGeodesicDist_le_of_continuousMap hfS (congrArg Prod.fst hfev)
        (congrArg Prod.snd hfev)).trans hvar⟩
  rw [heq_set]
  exact (hS.isClosed.prod hS.isClosed).inter (isClosed_iInter hev_closed)

/-- **Existence of shortest curves on compact domains**: if `S` is compact in a metric space and
`eGeodesicDist S p q ≠ ⊤`, there exists a continuous curve in `S` attaining `eGeodesicDist S p q`.
-/
theorem exists_isGeodesicIn_of_isCompact {S : Set E} (hS : IsCompact S) {p q : E}
    (hfin : eGeodesicDist S p q ≠ ⊤) :
    ∃ γ : ℝ → E, IsGeodesicIn S γ p q := by
  have hmem : ∀ n : ℕ, ∃ f : C(I, E),
      ((∀ t : I, f t ∈ S) ∧ LipschitzWith ((eGeodesicDist S p q).toNNReal + 1) f ∧
        eVariationOn f univ ≤ eGeodesicDist S p q + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∧
      (f 0, f 1) = (p, q) := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    have hlt : eGeodesicDist S p q < eGeodesicDist S p q + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      lt_of_le_of_lt le_rfl (ENNReal.lt_add_right hfin hpos.ne')
    exact exists_constantSpeed_path_le_of_eGeodesicDist_lt (add_inv_le_toNNReal_add_one hfin n) hlt
  obtain ⟨f, hfS, hfev, hvar⟩ := exists_continuousMap_var_le_of_seq hS hmem
  exact ⟨_, isGeodesicIn_of_continuousMap_eq hfS (congrArg Prod.fst hfev)
    (congrArg Prod.snd hfev) hvar⟩

end AscoliGeodesic

end GeodesicMetric

/-! ### Section 2: Multi-Link Visibility and Generalized Beer Indices -/

section LinkVisibility

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `k`-link polygonal visibility inside `S`: `p` and `q` can be joined inside `S` by a polygonal
chain of at most `k` straight segments (`k = 0` means `p ∈ S ∧ p = q`, `k = 1` equals direct
visibility `visibleIn S p q`). -/
@[expose] def linkVisibleIn (S : Set E) : ℕ → E → E → Prop
  | 0, p, q => p ∈ S ∧ p = q
  | k + 1, p, q => ∃ w : E, linkVisibleIn S k p w ∧ visibleIn S w q

/-- Definitional unfolding of `linkVisibleIn` at `0`. -/
@[simp, grind =]
theorem linkVisibleIn_zero_iff {S : Set E} {p q : E} :
    linkVisibleIn S 0 p q ↔ p ∈ S ∧ p = q :=
  Iff.rfl

/-- Definitional unfolding of `linkVisibleIn` at `k + 1`. -/
@[grind =]
theorem linkVisibleIn_succ_iff {S : Set E} {k : ℕ} {p q : E} :
    linkVisibleIn S (k + 1) p q ↔ ∃ w : E, linkVisibleIn S k p w ∧ visibleIn S w q :=
  Iff.rfl

/-- Direct visibility `visibleIn S p q` coincides with `1`-link visibility. -/
@[grind =]
theorem linkVisibleIn_one_iff {S : Set E} {p q : E} :
    linkVisibleIn S 1 p q ↔ visibleIn S p q := by
  simp only [linkVisibleIn_succ_iff, linkVisibleIn_zero_iff]
  constructor
  · rintro ⟨w, ⟨_, rfl⟩, hwq⟩
    exact hwq
  · intro hpq
    exact ⟨p, ⟨hpq.mem_left, rfl⟩, hpq⟩

theorem linkVisibleIn.left_mem {S : Set E} :
    ∀ {k : ℕ} {p q : E}, linkVisibleIn S k p q → p ∈ S
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨_, hpw, _⟩ => hpw.left_mem

theorem linkVisibleIn.right_mem {S : Set E} :
    ∀ {k : ℕ} {p q : E}, linkVisibleIn S k p q → q ∈ S
  | 0, _, _, ⟨hp, rfl⟩ => hp
  | _ + 1, _, _, ⟨_, _, hwq⟩ => hwq.mem_right

theorem linkVisibleIn_refl {S : Set E} {p : E} (hp : p ∈ S) :
    ∀ k : ℕ, linkVisibleIn S k p p
  | 0 => ⟨hp, rfl⟩
  | k + 1 => ⟨p, linkVisibleIn_refl hp k, visibleIn_self_iff.mpr hp⟩

theorem linkVisibleIn.mono_set {S T : Set E} (hST : S ⊆ T) :
    ∀ {k : ℕ} {p q : E}, linkVisibleIn S k p q → linkVisibleIn T k p q
  | 0, _, _, ⟨hp, hEq⟩ => ⟨hST hp, hEq⟩
  | _ + 1, _, _, ⟨w, hpw, hwq⟩ => ⟨w, hpw.mono_set hST, hwq.mono hST⟩

theorem linkVisibleIn.succ {S : Set E} {k : ℕ} {p q : E} (h : linkVisibleIn S k p q) :
    linkVisibleIn S (k + 1) p q :=
  ⟨q, h, visibleIn_self_iff.mpr h.right_mem⟩

theorem linkVisibleIn.mono_k {S : Set E} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {p q : E}
    (h : linkVisibleIn S k₁ p q) : linkVisibleIn S k₂ p q := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem linkVisibleIn.trans {S : Set E} {k₁ k₂ : ℕ} {p w q : E}
    (h₁ : linkVisibleIn S k₁ p w) (h₂ : linkVisibleIn S k₂ w q) :
    linkVisibleIn S (k₁ + k₂) p q := by
  induction k₂ generalizing q with
  | zero =>
    obtain ⟨_, rfl⟩ := linkVisibleIn_zero_iff.mp h₂
    simpa using h₁
  | succ k ih =>
    obtain ⟨u, hwu, huq⟩ := linkVisibleIn_succ_iff.mp h₂
    rw [Nat.add_succ]
    exact ⟨u, ih hwu, huq⟩

theorem linkVisibleIn_symm {S : Set E} {k : ℕ} {p q : E} :
    linkVisibleIn S k p q ↔ linkVisibleIn S k q p := by
  suffices h : ∀ {a b : E}, linkVisibleIn S k a b → linkVisibleIn S k b a from
    ⟨h, h⟩
  clear p q
  induction k with
  | zero =>
    intro a b ⟨ha, rfl⟩
    exact ⟨ha, rfl⟩
  | succ k ih =>
    intro a b ⟨w, haw, hwb⟩
    have hba := hwb.symm
    have hwa := ih haw
    have h1 := (linkVisibleIn_one_iff.mpr hba).trans hwa
    rwa [Nat.add_comm] at h1

theorem linkVisibleIn_two_iff {S : Set E} {p q : E} :
    linkVisibleIn S 2 p q ↔ ∃ w : E, visibleIn S p w ∧ visibleIn S w q := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, linkVisibleIn_succ_iff]
  simp only [linkVisibleIn_one_iff]

theorem linkVisibleIn_of_convex {S : Set E} (hS : Convex ℝ S) {k : ℕ} (hk : 1 ≤ k)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) : linkVisibleIn S k p q :=
  (linkVisibleIn_one_iff.mpr (visibleIn_of_convex hS hp hq)).mono_k hk

/-- The `k`-link visibility polygon of `p` inside `S`. -/
@[expose] def linkVisPolygon (S : Set E) (k : ℕ) (p : E) : Set E :=
  {q | linkVisibleIn S k p q}

/-- Definitional unfolding of `linkVisPolygon`. -/
theorem linkVisPolygon_def (S : Set E) (k : ℕ) (p : E) :
    linkVisPolygon S k p = {q | linkVisibleIn S k p q} :=
  rfl

@[simp, grind =]
theorem mem_linkVisPolygon_iff {S : Set E} {k : ℕ} {p q : E} :
    q ∈ linkVisPolygon S k p ↔ linkVisibleIn S k p q :=
  Iff.rfl

@[simp]
theorem linkVisPolygon_one (S : Set E) (p : E) :
    linkVisPolygon S 1 p = visPolygon S p := by
  ext q; simp only [mem_linkVisPolygon_iff, linkVisibleIn_one_iff, mem_visPolygon_iff]
  exact ⟨fun h ↦ ⟨h.mem_right, h.segment_subset⟩, fun h ↦ visibleIn_iff_segment_subset.mpr h.2⟩

theorem linkVisPolygon_mono {S : Set E} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : E) :
    linkVisPolygon S k₁ p ⊆ linkVisPolygon S k₂ p := fun _ hq ↦
  hq.mono_k hk

theorem linkVisPolygon_subset {S : Set E} (k : ℕ) (p : E) :
    linkVisPolygon S k p ⊆ S := fun _ hq ↦
  hq.right_mem

/-- Minimum number of straight segments needed to connect `p` and `q` inside `S` (or `0` if
`p = q ∈ S` or no finite chain exists). -/
@[expose] noncomputable def linkDistance (S : Set E) (p q : E) : ℕ :=
  sInf {k : ℕ | linkVisibleIn S k p q}

/-- Definitional unfolding of `linkDistance`. -/
theorem linkDistance_def (S : Set E) (p q : E) :
    linkDistance S p q = sInf {k : ℕ | linkVisibleIn S k p q} :=
  rfl

theorem linkDistance_le_of_linkVisibleIn {S : Set E} {k : ℕ} {p q : E}
    (h : linkVisibleIn S k p q) : linkDistance S p q ≤ k :=
  Nat.sInf_le h

theorem linkVisibleIn_linkDistance {S : Set E} {p q : E}
    (hex : ∃ k : ℕ, linkVisibleIn S k p q) :
    linkVisibleIn S (linkDistance S p q) p q :=
  Nat.sInf_mem (s := {k : ℕ | linkVisibleIn S k p q}) hex

theorem linkDistance_eq_one_of_visibleIn_of_ne {S : Set E} {p q : E}
    (hvis : visibleIn S p q) (hne : p ≠ q) : linkDistance S p q = 1 := by
  refine le_antisymm (linkDistance_le_of_linkVisibleIn (linkVisibleIn_one_iff.mpr hvis)) ?_
  have hmem := linkVisibleIn_linkDistance ⟨1, linkVisibleIn_one_iff.mpr hvis⟩
  by_contra hlt
  have h0 : linkDistance S p q = 0 := by omega
  rw [h0, linkVisibleIn_zero_iff] at hmem
  exact hne hmem.2

end LinkVisibility

section LinkTopologyAndMetric

theorem linkVisibleIn.eGeodesicDist_ne_top {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} :
    ∀ {k : ℕ} {p q : E}, linkVisibleIn S k p q → eGeodesicDist S p q ≠ ⊤
  | 0, _, _, ⟨hp, rfl⟩ => by
    rw [eGeodesicDist_self hp]
    exact ENNReal.zero_ne_top
  | _ + 1, p, q, ⟨w, hpw, hwq⟩ => by
    have htri := eGeodesicDist_triangle S p w q
    have h1 := hpw.eGeodesicDist_ne_top
    have h2 : eGeodesicDist S w q ≠ ⊤ := by
      rw [eGeodesicDist_eq_edist_of_segment_subset (visibleIn_iff_segment_subset.mp hwq)]
      exact edist_ne_top w q
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri

theorem isClosed_setOf_linkVisibleIn_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : IsCompact S) :
    ∀ k : ℕ, IsClosed {pq : E × E | linkVisibleIn S k pq.1 pq.2}
  | 0 => by
    have heq : {pq : E × E | linkVisibleIn S 0 pq.1 pq.2} =
        (Prod.fst ⁻¹' S) ∩ {pq : E × E | pq.1 = pq.2} := by
      ext ⟨p, q⟩; simp
    rw [heq]
    exact (hS.isClosed.preimage continuous_fst).inter
      (isClosed_eq continuous_fst continuous_snd)
  | k + 1 => by
    let A : Set ((E × E) × E) :=
      {x | x.2 ∈ S ∧ linkVisibleIn S k x.1.1 x.2 ∧ visibleIn S x.2 x.1.2}
    have hA_sub : A ⊆ (S ×ˢ S) ×ˢ S := by
      rintro ⟨⟨p, q⟩, w⟩ ⟨hw, hpw, hwq⟩
      exact ⟨⟨hpw.left_mem, hwq.mem_right⟩, hw⟩
    have hA_closed : IsClosed A := by
      have heq : A = ((Prod.snd ⁻¹' S) ∩
          ((fun x : (E × E) × E ↦ (x.1.1, x.2)) ⁻¹' {pq | linkVisibleIn S k pq.1 pq.2})) ∩
          ((fun x : (E × E) × E ↦ (x.2, x.1.2)) ⁻¹' {pq | visibleIn S pq.1 pq.2}) := by
        ext ⟨⟨p, q⟩, w⟩
        simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
      rw [heq]
      have hc1 : Continuous (fun x : (E × E) × E ↦ (x.1.1, x.2)) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have hc2 : Continuous (fun x : (E × E) × E ↦ (x.2, x.1.2)) :=
        continuous_snd.prodMk (continuous_snd.comp continuous_fst)
      exact ((hS.isClosed.preimage continuous_snd).inter
        ((isClosed_setOf_linkVisibleIn_of_isCompact hS k).preimage hc1)).inter
        ((isClosed_setOf_visibleIn hS.isClosed).preimage hc2)
    have hA_cpt : IsCompact A :=
      ((hS.prod hS).prod hS).of_isClosed_subset hA_closed hA_sub
    have himg : Prod.fst '' A = {pq : E × E | linkVisibleIn S (k + 1) pq.1 pq.2} := by
      ext ⟨p, q⟩
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, A, mem_ofPred_eq,
        linkVisibleIn_succ_iff]
      constructor
      · rintro ⟨w, _, hpw, hwq⟩
        exact ⟨w, hpw, hwq⟩
      · rintro ⟨w, hpw, hwq⟩
        exact ⟨w, hpw.right_mem, hpw, hwq⟩
    rw [← himg]
    exact (hA_cpt.image continuous_fst).isClosed

theorem isClosed_linkVisPolygon_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : IsCompact S) (k : ℕ) (p : E) :
    IsClosed (linkVisPolygon S k p) :=
  (isClosed_setOf_linkVisibleIn_of_isCompact hS k).preimage (continuous_const.prodMk continuous_id)

theorem measurableSet_setOf_linkVisibleIn_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {S : Set E} (hS : IsCompact S) (k : ℕ) :
    MeasurableSet {pq : E × E | linkVisibleIn S k pq.1 pq.2} :=
  (isClosed_setOf_linkVisibleIn_of_isCompact hS k).measurableSet

end LinkTopologyAndMetric

section GeneralizedBeerIndices

/-- Pair indicator for `k`-link visibility on `ℝ² × ℝ²`. -/
noncomputable def linkPairIndicator (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  {pq | linkVisibleIn S k pq.1 pq.2}.indicator (fun _ ↦ 1)

theorem linkPairIndicator_eq_one {S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (h : linkVisibleIn S k pq.1 pq.2) : linkPairIndicator S k pq = 1 :=
  Set.indicator_of_mem h _

theorem linkPairIndicator_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (h : ¬ linkVisibleIn S k pq.1 pq.2) : linkPairIndicator S k pq = 0 :=
  Set.indicator_of_notMem h _

theorem linkPairIndicator_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ linkPairIndicator S k pq :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem linkPairIndicator_le_one (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    linkPairIndicator S k pq ≤ 1 :=
  Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _

/-- The `k`-link Beer index of `S ⊆ ℝ²`: normalized area probability that two independent uniform
points of `S` are `k`-link visible inside `S`. Equals `beerIndex S` when `k = 1`. -/
@[expose] noncomputable def linkBeerIndex (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : ℝ :=
  (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, linkPairIndicator S k (p, q)

/-- Definitional unfolding of `linkBeerIndex`. -/
theorem linkBeerIndex_def (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    linkBeerIndex S k =
      (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, linkPairIndicator S k (p, q) :=
  rfl

/-- `linkBeerIndex S 1` coincides identically with `beerIndex S`. -/
@[simp]
theorem linkBeerIndex_one (S : Set (EuclideanSpace ℝ (Fin 2))) :
    linkBeerIndex S 1 = beerIndex S := by
  have hind : linkPairIndicator S 1 =
      {r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        segment ℝ r.1 r.2 ⊆ S}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨p, q⟩
    by_cases h : segment ℝ p q ⊆ S
    · have hv : linkVisibleIn S 1 p q :=
        linkVisibleIn_one_iff.mpr (visibleIn_iff_segment_subset.mpr h)
      rw [linkPairIndicator_eq_one hv, Set.indicator_of_mem h]
    · have hnv : ¬ linkVisibleIn S 1 p q := fun hv ↦ h (visibleIn_iff_segment_subset.mp
        (linkVisibleIn_one_iff.mp hv))
      rw [linkPairIndicator_eq_zero hnv, Set.indicator_of_notMem h]
  simp [linkBeerIndex_def, beerIndex_def, hind]

theorem linkBeerIndex_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    0 ≤ linkBeerIndex S k :=
  mul_nonneg (sq_nonneg _) <| setIntegral_nonneg_of_ae <|
    Filter.Eventually.of_forall fun p ↦ setIntegral_nonneg_of_ae <|
      Filter.Eventually.of_forall fun q ↦ linkPairIndicator_nonneg S k (p, q)

private lemma integrableOn_linkPairIndicator_prod {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (k : ℕ) :
    IntegrableOn (linkPairIndicator S k) (S ×ˢ S) volume := by
  have hfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
  have hfin_prod : volume (S ×ˢ S) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (lt_top_iff_ne_top.mpr hfin)
  have : IsFiniteMeasure (volume.restrict (S ×ˢ S)) := ⟨by simpa using hfin_prod⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_const.indicator
      (measurableSet_setOf_linkVisibleIn_of_isCompact hS k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun pq ↦ ?_)
  rw [Real.norm_of_nonneg (linkPairIndicator_nonneg S k pq)]
  exact linkPairIndicator_le_one S k pq

private lemma setIntegral_prod_le_sq {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume S ≠ ⊤) (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
    (hint : IntegrableOn f (S ×ˢ S) volume) (hf1 : ∀ pq, f pq ≤ 1) :
    (∫ p in S, ∫ q in S, f (p, q)) ≤ (volume.real S) ^ 2 := by
  have hprod : ∫ p in S, ∫ q in S, f (p, q) = ∫ pq in S ×ˢ S, f pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have hfin_prod : volume (S ×ˢ S) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  have : IsFiniteMeasure (volume.restrict (S ×ˢ S)) :=
    ⟨by simpa [lt_top_iff_ne_top] using hfin_prod⟩
  calc
    ∫ p in S, ∫ q in S, f (p, q) = ∫ pq in S ×ˢ S, f pq := hprod
    _ ≤ ∫ _ in S ×ˢ S, (1 : ℝ) := integral_mono hint (integrableOn_const hfin_prod) hf1
    _ = (volume.real S) ^ 2 := by
      simp [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, sq]

theorem linkBeerIndex_le_one_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hpos : 0 < volume.real S) (k : ℕ) :
    linkBeerIndex S k ≤ 1 := by
  have hle := setIntegral_prod_le_sq hS.measure_lt_top.ne (linkPairIndicator S k)
    (integrableOn_linkPairIndicator_prod hS k) (linkPairIndicator_le_one S k)
  rw [linkBeerIndex_def]
  calc
    (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, linkPairIndicator S k (p, q)
        ≤ (volume.real S)⁻¹ ^ 2 * (volume.real S) ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = 1 := by field_simp [hpos.ne']

theorem linkBeerIndex_mono_k_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    linkBeerIndex S k₁ ≤ linkBeerIndex S k₂ := by
  have hint₁ := integrableOn_linkPairIndicator_prod hS k₁
  have hint₂ := integrableOn_linkPairIndicator_prod hS k₂
  have hprod₁ : ∫ p in S, ∫ q in S, linkPairIndicator S k₁ (p, q) =
      ∫ pq in S ×ˢ S, linkPairIndicator S k₁ pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint₁)]
  have hprod₂ : ∫ p in S, ∫ q in S, linkPairIndicator S k₂ (p, q) =
      ∫ pq in S ×ˢ S, linkPairIndicator S k₂ pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint₂)]
  rw [linkBeerIndex_def, linkBeerIndex_def, hprod₁, hprod₂]
  refine mul_le_mul_of_nonneg_left (integral_mono hint₁ hint₂ fun pq ↦ ?_) (sq_nonneg _)
  by_cases h1 : linkVisibleIn S k₁ pq.1 pq.2
  · rw [linkPairIndicator_eq_one h1, linkPairIndicator_eq_one (h1.mono_k hk)]
  · rw [linkPairIndicator_eq_zero h1]
    exact linkPairIndicator_nonneg S k₂ pq

theorem linkBeerIndex_eq_one_of_forall_linkVisibleIn {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hpos : 0 < volume.real S) (hfin : volume S ≠ ⊤) {k : ℕ}
    (hall : ∀ p ∈ S, ∀ q ∈ S, linkVisibleIn S k p q) :
    linkBeerIndex S k = 1 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hfin⟩
  have hinner : ∀ p ∈ S, (∫ q in S, linkPairIndicator S k (p, q)) = volume.real S := fun p hp ↦ by
    have hae : ∀ᵐ q ∂(volume.restrict S), linkPairIndicator S k (p, q) = (1 : ℝ) := by
      filter_upwards [ae_restrict_mem hS] with q hq
      exact linkPairIndicator_eq_one (hall p hp q hq)
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
  have houter : (∫ p in S, ∫ q in S, linkPairIndicator S k (p, q)) = (volume.real S) ^ 2 := by
    have hae : ∀ᵐ p ∂(volume.restrict S),
        (∫ q in S, linkPairIndicator S k (p, q)) = volume.real S := by
      filter_upwards [ae_restrict_mem hS] with p hp
      exact hinner p hp
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, sq]
  rw [linkBeerIndex_def, houter]
  field_simp [hpos.ne']

theorem linkBeerIndex_eq_one_of_convex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_meas : MeasurableSet S) (hS : Convex ℝ S) (hpos : 0 < volume.real S)
    (hfin : volume S ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    linkBeerIndex S k = 1 :=
  linkBeerIndex_eq_one_of_forall_linkVisibleIn hS_meas hpos hfin
    fun _ hp _ hq ↦ linkVisibleIn_of_convex hS hk hp hq

/-- Ratio `dist p q / geodesicDist S p q` in `[0, 1]`, equal to `1` on the diagonal and `0` when
no rectifiable curve in `S` joins `p` and `q`. -/
@[expose] noncomputable def geodesicRatio (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p = q then 1 else if eGeodesicDist S p q = ⊤ then 0 else dist p q / geodesicDist S p q

theorem geodesicRatio_self (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : geodesicRatio S p p = 1 := by
  simp [geodesicRatio]

theorem geodesicRatio_eq_one_of_visibleIn {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (h : visibleIn S p q) :
    geodesicRatio S p q = 1 := by
  by_cases hpq : p = q
  · rw [hpq, geodesicRatio_self]
  · have hseg := visibleIn_iff_segment_subset.mp h
    have hfin : eGeodesicDist S p q ≠ ⊤ := by
      rw [eGeodesicDist_eq_edist_of_segment_subset hseg]; exact edist_ne_top p q
    have hdist : geodesicDist S p q = dist p q := geodesicDist_eq_dist_of_segment_subset hseg
    have hpos : dist p q ≠ 0 := dist_ne_zero.mpr hpq
    simp [geodesicRatio, hpq, hfin, hdist, hpos]

theorem geodesicRatio_nonneg (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ geodesicRatio S p q := by
  dsimp [geodesicRatio]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg dist_nonneg (geodesicDist_nonneg S p q)

theorem geodesicRatio_le_one (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : geodesicRatio S p q ≤ 1 := by
  dsimp [geodesicRatio]
  split_ifs with hpq hfin
  · exact le_rfl
  · exact zero_le_one
  · have hpos : 0 < dist p q := dist_pos.mpr hpq
    have hle := dist_le_geodesicDist hfin
    exact div_le_one_of_le₀ hle (le_trans hpos.le hle)

/-- The geodesic Beer index of `S ⊆ ℝ²`: the normalized average over `(p, q) ∈ S × S` of the
Euclidean-to-geodesic distance ratio `dist p q / geodesicDist S p q`. -/
@[expose] noncomputable def geodesicBeerIndex (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, geodesicRatio S p q

theorem geodesicBeerIndex_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    geodesicBeerIndex S =
      (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, geodesicRatio S p q :=
  rfl

private lemma measurable_eGeodesicDist_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) :
    Measurable fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      eGeodesicDist S pq.1 pq.2 := by
  refine measurable_of_Iic fun c ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · have heq : (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        eGeodesicDist S pq.1 pq.2) ⁻¹' Iic ⊤ = univ := by ext pq; simp
    rw [heq]; exact MeasurableSet.univ
  · have heq : (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        eGeodesicDist S pq.1 pq.2) ⁻¹' Iic c =
        {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          pq.1 ∈ S ∧ pq.2 ∈ S ∧ eGeodesicDist S pq.1 pq.2 ≤ c} := by
      ext ⟨p, q⟩
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      constructor
      · intro hle
        have hlt : eGeodesicDist S p q < ⊤ := lt_of_le_of_lt hle hc_top.lt_top
        simp only [eGeodesicDist_def, iInf_lt_iff, exists_prop] at hlt
        obtain ⟨γ, hγ, _⟩ := hlt
        exact ⟨hγ.1.source ▸ hγ.2 0 (left_mem_Icc.mpr zero_le_one),
          hγ.1.target ▸ hγ.2 1 (right_mem_Icc.mpr zero_le_one), hle⟩
      · exact fun h ↦ h.2.2
    rw [heq]
    exact (isClosed_setOf_eGeodesicDist_le_of_isCompact hS c).measurableSet

private lemma measurable_geodesicRatio_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) :
    Measurable fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      geodesicRatio S pq.1 pq.2 := by
  have hgd : Measurable fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      eGeodesicDist S pq.1 pq.2 := measurable_eGeodesicDist_of_isCompact hS
  have heq_diag : MeasurableSet
      {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | pq.1 = pq.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have heq_top : MeasurableSet
      {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        eGeodesicDist S pq.1 pq.2 = ⊤} :=
    hgd (measurableSet_singleton ⊤)
  have hdiv : Measurable fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      dist pq.1 pq.2 / geodesicDist S pq.1 pq.2 :=
    continuous_dist.measurable.div (ENNReal.measurable_toReal.comp hgd)
  change Measurable fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    if pq.1 = pq.2 then 1 else if eGeodesicDist S pq.1 pq.2 = ⊤ then 0 else
      dist pq.1 pq.2 / geodesicDist S pq.1 pq.2
  exact Measurable.ite heq_diag measurable_const (Measurable.ite heq_top measurable_const hdiv)

private lemma integrableOn_geodesicRatio_prod_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) :
    IntegrableOn (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        geodesicRatio S pq.1 pq.2) (S ×ˢ S) volume := by
  have hfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
  have hfin_prod : volume (S ×ˢ S) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (lt_top_iff_ne_top.mpr hfin)
  have : IsFiniteMeasure (volume.restrict (S ×ˢ S)) := ⟨by simpa using hfin_prod⟩
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_geodesicRatio_of_isCompact hS).aestronglyMeasurable
    (Filter.Eventually.of_forall fun pq ↦ ?_)
  rw [Real.norm_of_nonneg (geodesicRatio_nonneg S pq.1 pq.2)]
  exact geodesicRatio_le_one S pq.1 pq.2

theorem geodesicBeerIndex_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ geodesicBeerIndex S :=
  mul_nonneg (sq_nonneg _) <| setIntegral_nonneg_of_ae <|
    Filter.Eventually.of_forall fun p ↦ setIntegral_nonneg_of_ae <|
      Filter.Eventually.of_forall fun q ↦ geodesicRatio_nonneg S p q

theorem geodesicBeerIndex_le_one_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hpos : 0 < volume.real S) :
    geodesicBeerIndex S ≤ 1 := by
  have hle := setIntegral_prod_le_sq hS.measure_lt_top.ne
    (fun pq ↦ geodesicRatio S pq.1 pq.2) (integrableOn_geodesicRatio_prod_of_isCompact hS)
    (fun pq ↦ geodesicRatio_le_one S pq.1 pq.2)
  rw [geodesicBeerIndex_def]
  calc
    (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, geodesicRatio S p q
        ≤ (volume.real S)⁻¹ ^ 2 * (volume.real S) ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = 1 := by field_simp [hpos.ne']

theorem beerIndex_le_geodesicBeerIndex_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) : beerIndex S ≤ geodesicBeerIndex S := by
  have hint_g := integrableOn_geodesicRatio_prod_of_isCompact hS
  have hint_v := integrableOn_linkPairIndicator_prod hS 1
  rw [← linkBeerIndex_one S, linkBeerIndex_def, geodesicBeerIndex_def]
  have hprod_v : ∫ p in S, ∫ q in S, linkPairIndicator S 1 (p, q) =
      ∫ pq in S ×ˢ S, linkPairIndicator S 1 pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint_v)]
  have hprod_g : ∫ p in S, ∫ q in S, geodesicRatio S p q =
      ∫ pq in S ×ˢ S, geodesicRatio S pq.1 pq.2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint_g)]
  rw [hprod_v, hprod_g]
  refine mul_le_mul_of_nonneg_left (integral_mono hint_v hint_g fun pq ↦ ?_) (sq_nonneg _)
  by_cases hvis : visibleIn S pq.1 pq.2
  · rw [linkPairIndicator_eq_one (linkVisibleIn_one_iff.mpr hvis),
      geodesicRatio_eq_one_of_visibleIn hvis]
  · rw [linkPairIndicator_eq_zero (mt linkVisibleIn_one_iff.mp hvis)]
    exact geodesicRatio_nonneg S pq.1 pq.2

theorem geodesicBeerIndex_eq_one_of_convex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hconv : Convex ℝ S) (hpos : 0 < volume.real S) :
    geodesicBeerIndex S = 1 :=
  le_antisymm (geodesicBeerIndex_le_one_of_isCompact hS hpos)
    ((beerIndex_eq_one_of_convex hS.measurableSet hconv hpos hS.measure_lt_top.ne).symm.trans_le
      (beerIndex_le_geodesicBeerIndex_of_isCompact hS))

end GeneralizedBeerIndices

/-! ### Section 3: Concrete Geodesic and Link-Visibility Witnesses -/

section Witnesses

/-- Every point of `Polygon.dartPolygon.enclosedRegion` sees the origin `0` inside
`Polygon.dartPolygon.enclosedRegion`. -/
theorem visibleIn_dartPolygon_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Polygon.dartPolygon.enclosedRegion) :
    visibleIn Polygon.dartPolygon.enclosedRegion p 0 := by
  rw [dartPolygon_enclosedRegion_eq] at hp ⊢
  refine visibleIn_iff_segment_subset.mpr ?_
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  simp only [smul_zero, add_zero, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  have hp0 : 0 ≤ p 0 := hp.1
  have hp1 : 0 ≤ p 1 := hp.2.1
  refine ⟨mul_nonneg ha hp0, mul_nonneg ha hp1, ?_⟩
  have : a ≤ 1 := by linarith
  rcases hp.2.2 with h13 | h31
  · left; calc a * p 0 + 3 * (a * p 1) = a * (p 0 + 3 * p 1) := by ring
      _ ≤ a * 2 := mul_le_mul_of_nonneg_left h13 ha
      _ ≤ 2 := by nlinarith
  · right; calc 3 * (a * p 0) + a * p 1 = a * (3 * p 0 + p 1) := by ring
      _ ≤ a * 2 := mul_le_mul_of_nonneg_left h31 ha
      _ ≤ 2 := by nlinarith

/-- Any two points of `Polygon.dartPolygon.enclosedRegion` are `2`-link visible via `0`. -/
theorem linkVisibleIn_dartPolygon_two {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Polygon.dartPolygon.enclosedRegion)
    (hq : q ∈ Polygon.dartPolygon.enclosedRegion) :
    linkVisibleIn Polygon.dartPolygon.enclosedRegion 2 p q :=
  linkVisibleIn_two_iff.mpr
    ⟨0, visibleIn_dartPolygon_zero hp, (visibleIn_dartPolygon_zero hq).symm⟩

/-- The `2`-link Beer index of the star-shaped non-convex `Polygon.dartPolygon.enclosedRegion`
equals `1`. -/
theorem linkBeerIndex_dartPolygon_two :
    linkBeerIndex Polygon.dartPolygon.enclosedRegion 2 = 1 := by
  refine linkBeerIndex_eq_one_of_forall_linkVisibleIn
    Polygon.dartPolygon.isClosed_enclosedRegion.measurableSet
    (by rw [Polygon.measureReal_enclosedRegion_dartPolygon]; exact zero_lt_one) ?_
    (fun p hp q hq ↦ linkVisibleIn_dartPolygon_two hp hq)
  rw [Polygon.enclosedRegion_eq_preimage_filledHull, ← Polygon.closedRegion_def]
  exact (planeToComplexL2.toHomeomorph.isCompact_preimage.mpr
    (Polygon.dartPolygon.map planeToComplexL2).isCompact_closedRegion).measure_lt_top.ne

/-- Strict separation of generalized Beer indices on `Polygon.dartPolygon.enclosedRegion`:
`linkBeerIndex S 1 = beerIndex S < 1 = linkBeerIndex S 2`. -/
theorem linkBeerIndex_dartPolygon_one_lt_two :
    linkBeerIndex Polygon.dartPolygon.enclosedRegion 1 <
      linkBeerIndex Polygon.dartPolygon.enclosedRegion 2 := by
  rw [linkBeerIndex_one, linkBeerIndex_dartPolygon_two]
  exact beerIndex_dartPolygon_lt_one

private noncomputable def pvP : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 3 / 2]

private noncomputable def pvQ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 2, 3 / 2]

private noncomputable def pvV₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]

private noncomputable def pvV₂ : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]

private noncomputable def pvW₂ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 3]

private lemma segment_puncturedSquare_of {p q : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a * p 0 + b * q 0) ∈ Icc 0 4 ∧ (a * p 1 + b * q 1) ∈ Icc 0 4 ∧
        ¬ ((a * p 0 + b * q 0) ∈ Ioo 1 2 ∧ (a * p 1 + b * q 1) ∈ Ioo 1 2)) :
    segment ℝ p q ⊆ puncturedSquare.closedRegion := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  rw [closedRegion_puncturedSquare]
  simpa only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h a b ha hb hab

private lemma segment_pvP_pvW₂_subset :
    segment ℝ pvP pvW₂ ⊆ puncturedSquare.closedRegion :=
  segment_puncturedSquare_of fun a b ha hb hab ↦ by
    simp only [pvP, pvW₂, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, fun h ↦ ?_⟩
    rcases le_or_gt a (1 / 2) with ha_le | ha_gt
    · have : 1 / 2 ≤ b := by linarith [ha_le, hab]
      linarith [h.2.2]
    · have : b < 1 / 2 := by linarith [ha_gt, hab]
      linarith [h.1.1]

private lemma segment_pvW₂_pvQ_subset :
    segment ℝ pvW₂ pvQ ⊆ puncturedSquare.closedRegion :=
  segment_puncturedSquare_of fun a b ha hb hab ↦ by
    simp only [pvW₂, pvQ, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, fun h ↦ ?_⟩
    rcases le_or_gt b (1 / 2) with hb_le | hb_gt
    · have : 1 / 2 ≤ a := by linarith [hb_le, hab]
      linarith [h.2.2]
    · have : a < 1 / 2 := by linarith [hb_gt, hab]
      linarith [h.1.2]

private lemma segment_pvP_pvV₁_subset :
    segment ℝ pvP pvV₁ ⊆ puncturedSquare.closedRegion :=
  segment_puncturedSquare_of fun a b ha hb hab ↦ by
    simp only [pvP, pvV₁, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      fun h ↦ by linarith [h.1.1]⟩

private lemma segment_pvV₁_pvV₂_subset :
    segment ℝ pvV₁ pvV₂ ⊆ puncturedSquare.closedRegion :=
  segment_puncturedSquare_of fun a b ha hb hab ↦ by
    simp only [pvV₁, pvV₂, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      fun h ↦ by linarith [h.2.2]⟩

private lemma segment_pvV₂_pvQ_subset :
    segment ℝ pvV₂ pvQ ⊆ puncturedSquare.closedRegion :=
  segment_puncturedSquare_of fun a b ha hb hab ↦ by
    simp only [pvV₂, pvQ, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      fun h ↦ by linarith [h.1.2]⟩

/-- The points `(1/2, 3/2)` and `(5/2, 3/2)` in `puncturedSquare.closedRegion` are not directly
visible because the horizontal midpoint `(3/2, 3/2)` falls inside the hole `(1, 2)^2`. -/
theorem not_visibleIn_puncturedSquare :
    ¬ visibleIn puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] := by
  intro hvis
  have hmid : midpoint ℝ (!₂[(1 / 2 : ℝ), 3 / 2] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 3 / 2] ∈
      puncturedSquare.closedRegion :=
    (visibleIn_iff_segment_subset.mp hvis) (midpoint_mem_segment _ _)
  rw [closedRegion_puncturedSquare] at hmid
  apply hmid.2.2
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  constructor <;> constructor <;> norm_num

/-- The points `(1/2, 3/2)` and `(5/2, 3/2)` are `2`-link visible in `puncturedSquare.closedRegion`
via `(3/2, 3)`. -/
theorem linkVisibleIn_puncturedSquare_two :
    linkVisibleIn puncturedSquare.closedRegion 2 !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] :=
  linkVisibleIn_two_iff.mpr
    ⟨pvW₂, visibleIn_iff_segment_subset.mpr segment_pvP_pvW₂_subset,
      visibleIn_iff_segment_subset.mpr segment_pvW₂_pvQ_subset⟩

/-- The exact link distance between `(1/2, 3/2)` and `(5/2, 3/2)` in `puncturedSquare.closedRegion`
is `2`. -/
theorem linkDistance_puncturedSquare :
    linkDistance puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] = 2 := by
  refine le_antisymm (linkDistance_le_of_linkVisibleIn linkVisibleIn_puncturedSquare_two) ?_
  have hmem := linkVisibleIn_linkDistance ⟨2, linkVisibleIn_puncturedSquare_two⟩
  by_contra hlt
  have hcases : linkDistance puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] = 0 ∨
      linkDistance puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] = 1 := by
    omega
  rcases hcases with h0 | h1
  · rw [h0, linkVisibleIn_zero_iff] at hmem
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem.2
    simp at this
    norm_num at this
  · rw [h1, linkVisibleIn_one_iff] at hmem
    exact not_visibleIn_puncturedSquare hmem

private lemma sqrt_one_half_eq : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2) |>.ne']
  linarith

private lemma dist_pvP_pvV₁ : dist pvP pvV₁ = Real.sqrt 2 / 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pvP, pvV₁, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : |1 / 2 - (1 : ℝ)| ^ 2 + |3 / 2 - 2| ^ 2 = (1 / 2 : ℝ) := by norm_num
  rw [hsum, sqrt_one_half_eq]

private lemma dist_pvV₁_pvV₂ : dist pvV₁ pvV₂ = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pvV₁, pvV₂, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma dist_pvV₂_pvQ : dist pvV₂ pvQ = Real.sqrt 2 / 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pvV₂, pvQ, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : |(2 : ℝ) - 5 / 2| ^ 2 + |(2 : ℝ) - 3 / 2| ^ 2 = (1 / 2 : ℝ) := by norm_num
  rw [hsum, sqrt_one_half_eq]

private lemma dist_l2_lower_y {p q : EuclideanSpace ℝ (Fin 2)} (hx : |p 0 - q 0| = 1 / 2)
    (hy : q 1 ≤ 1 ∨ 2 ≤ q 1) (hp1 : p 1 = 3 / 2) :
    Real.sqrt 2 / 2 ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  have hsq : (p 0 - q 0) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs (p 0 - q 0), hx]
  rw [hsq, hp1]
  have hle : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 + (3 / 2 - q 1) ^ 2 := by
    rcases hy with h | h <;> nlinarith
  exact sqrt_one_half_eq ▸ Real.sqrt_le_sqrt hle

private lemma eGeodesicDist_puncturedSquare_lower {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsCurveJoiningIn puncturedSquare.closedRegion γ pvP pvQ) :
    ENNReal.ofReal (Real.sqrt 2 + 1) ≤ eVariationOn γ (Icc 0 1) := by
  let x : ℝ → ℝ := fun t ↦ (γ t) 0
  let y : ℝ → ℝ := fun t ↦ (γ t) 1
  have hx_cont : ContinuousOn x (Icc 0 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hγ.1.continuousOn
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hγ.1.continuousOn
  have hx0 : x 0 = 1 / 2 := by simp [x, hγ.1.source, pvP]
  have hx1 : x 1 = 5 / 2 := by simp [x, hγ.1.target, pvQ]
  have hy0 : y 0 = 3 / 2 := by simp [y, hγ.1.source, pvP]
  have hy1 : y 1 = 3 / 2 := by simp [y, hγ.1.target, pvQ]
  let B : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 2 ≤ x t}
  have hB_closed : IsClosed B := hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hB_ne : B.Nonempty := ⟨1, ⟨right_mem_Icc.mpr zero_le_one, by rw [hx1]; norm_num⟩⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₂ : ℝ := sInf B
  have ht₂_mem : t₂ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) 1 := ht₂_mem.1
  have ht₂_ge2 : 2 ≤ x t₂ := ht₂_mem.2
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_Icc.1 fun h ↦ by
    have h0 : x 0 = x t₂ := congrArg x h
    linarith [hx0, ht₂_ge2]
  have hx_lt2 : ∀ t ∈ Ico 0 t₂, x t < 2 := fun t ht ↦ by
    by_contra hge
    exact absurd (csInf_le hB_bdd ⟨⟨ht.1, ht.2.le.trans ht₂_Icc.2⟩, not_lt.mp hge⟩)
      (not_le_of_gt ht.2)
  have ht₂_eq2 : x t₂ = 2 := by
    have ht₂_cl : t₂ ∈ closure (Ico (0 : ℝ) t₂) := by
      rw [closure_Ico ht₂_pos.ne]; exact right_mem_Icc.mpr ht₂_pos.le
    have hx_sub : Ico (0 : ℝ) t₂ ⊆ {t ∈ Icc 0 1 | x t ≤ 2} := fun t ht ↦
      ⟨⟨ht.1, ht.2.le.trans ht₂_Icc.2⟩, (hx_lt2 t ht).le⟩
    exact le_antisymm ((hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      |>.closure_subset_iff.mpr hx_sub ht₂_cl).2) ht₂_ge2
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) t₂ | x t ≤ 1}
  have hA_closed : IsClosed A :=
    (hx_cont.mono (Icc_subset_Icc_right ht₂_Icc.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht₂_pos.le, by rw [hx0]; norm_num⟩⟩
  have hA_bdd : BddAbove A := ⟨t₂, fun _ ht ↦ ht.1.2⟩
  let t₁ : ℝ := sSup A
  have ht₁_mem : t₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) t₂ := ht₁_mem.1
  have ht₁_le1 : x t₁ ≤ 1 := ht₁_mem.2
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_Icc.2 fun h ↦ by
    have h1 : x t₁ = x t₂ := congrArg x h
    linarith [ht₁_le1, ht₂_eq2]
  have hx_Ioo : ∀ t ∈ Ioo t₁ t₂, 1 < x t ∧ x t < 2 := fun t ht ↦
    ⟨by by_contra hle; exact absurd (le_csSup hA_bdd
        ⟨⟨ht₁_Icc.1.trans ht.1.le, ht.2.le⟩, not_lt.mp hle⟩) (not_le_of_gt ht.1),
      hx_lt2 t ⟨ht₁_Icc.1.trans ht.1.le, ht.2⟩⟩
  have ht₁_eq1 : x t₁ = 1 := by
    have ht₁_cl : t₁ ∈ closure (Ioo t₁ t₂) := by
      rw [closure_Ioo ht₁_lt_t₂.ne]; exact left_mem_Icc.mpr ht₁_lt_t₂.le
    have hx_sub : Ioo t₁ t₂ ⊆ {t ∈ Icc t₁ t₂ | 1 ≤ x t} := fun t ht ↦
      ⟨⟨ht.1.le, ht.2.le⟩, (hx_Ioo t ht).1.le⟩
    exact le_antisymm ht₁_le1
      (((hx_cont.mono (Icc_subset_Icc ht₁_Icc.1 ht₂_Icc.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).closure_subset_iff.mpr hx_sub ht₁_cl).2
  have hy_not_in : ∀ t ∈ Ioo t₁ t₂, y t ≤ 1 ∨ 2 ≤ y t := fun t ht ↦ by
    have hmem := hγ.2 t ⟨ht₁_Icc.1.trans ht.1.le, ht.2.le.trans ht₂_Icc.2⟩
    rw [closedRegion_puncturedSquare] at hmem
    by_contra hnot
    simp only [not_or, not_le] at hnot
    exact hmem.2.2 ⟨hx_Ioo t ht, hnot⟩
  let m : ℝ := (t₁ + t₂) / 2
  have hm_Ioo : m ∈ Ioo t₁ t₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hy_ivt : ∀ a b : ℝ, a ∈ Ioo t₁ t₂ → b ∈ Ioo t₁ t₂ → y a < 3 / 2 → 3 / 2 < y b → False := by
    intro a b ha hb hya hyb
    have hsub : uIcc a b ⊆ Icc 0 1 := uIcc_subset_Icc
      ⟨ht₁_Icc.1.trans ha.1.le, ha.2.le.trans ht₂_Icc.2⟩
      ⟨ht₁_Icc.1.trans hb.1.le, hb.2.le.trans ht₂_Icc.2⟩
    obtain ⟨s, hs_u, hs_eq⟩ := intermediate_value_uIcc (hy_cont.mono hsub)
      (Icc_subset_uIcc ⟨hya.le, hyb.le⟩)
    have hs_Ioo : s ∈ Ioo t₁ t₂ :=
      ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hs_u.1, lt_of_le_of_lt hs_u.2 (max_lt ha.2 hb.2)⟩
    rcases hy_not_in s hs_Ioo with hs_le | hs_ge <;> linarith
  have hy_endpoints : (y t₁ ≤ 1 ∧ y t₂ ≤ 1) ∨ (2 ≤ y t₁ ∧ 2 ≤ y t₂) := by
    have hsub_t12 : Icc t₁ t₂ ⊆ Icc 0 1 := Icc_subset_Icc ht₁_Icc.1 ht₂_Icc.2
    have hcl_Ioo : t₁ ∈ closure (Ioo t₁ t₂) ∧ t₂ ∈ closure (Ioo t₁ t₂) := by
      rw [closure_Ioo ht₁_lt_t₂.ne]
      exact ⟨left_mem_Icc.mpr ht₁_lt_t₂.le, right_mem_Icc.mpr ht₁_lt_t₂.le⟩
    rcases hy_not_in m hm_Ioo with hm_le | hm_ge
    · left
      have hsub_cl : Ioo t₁ t₂ ⊆ {t ∈ Icc t₁ t₂ | y t ≤ 1} := fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩,
        (hy_not_in t ht).elim id fun ht_ge ↦
          (hy_ivt m t hm_Ioo ht (by linarith) (by linarith)).elim⟩
      have hc : IsClosed {t ∈ Icc t₁ t₂ | y t ≤ 1} :=
        (hy_cont.mono hsub_t12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact ⟨(hc.closure_subset_iff.mpr hsub_cl hcl_Ioo.1).2,
        (hc.closure_subset_iff.mpr hsub_cl hcl_Ioo.2).2⟩
    · right
      have hsub_cl : Ioo t₁ t₂ ⊆ {t ∈ Icc t₁ t₂ | 2 ≤ y t} := fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩,
        (hy_not_in t ht).elim (fun ht_le ↦ (hy_ivt t m ht hm_Ioo (by linarith) (by linarith)).elim)
          id⟩
      have hc : IsClosed {t ∈ Icc t₁ t₂ | 2 ≤ y t} :=
        (hy_cont.mono hsub_t12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact ⟨(hc.closure_subset_iff.mpr hsub_cl hcl_Ioo.1).2,
        (hc.closure_subset_iff.mpr hsub_cl hcl_Ioo.2).2⟩
  have hy₁_disj : (γ t₁) 1 ≤ 1 ∨ 2 ≤ (γ t₁) 1 := hy_endpoints.elim (fun h ↦ Or.inl h.1)
    (fun h ↦ Or.inr h.1)
  have hy₂_disj : (γ t₂) 1 ≤ 1 ∨ 2 ≤ (γ t₂) 1 := hy_endpoints.elim (fun h ↦ Or.inl h.2)
    (fun h ↦ Or.inr h.2)
  have hd1 : Real.sqrt 2 / 2 ≤ dist (γ 0) (γ t₁) :=
    dist_l2_lower_y (p := γ 0) (q := γ t₁)
      (by change |x 0 - x t₁| = 1 / 2; rw [hx0, ht₁_eq1]; norm_num) hy₁_disj hy0
  have hd2 : (1 : ℝ) ≤ dist (γ t₁) (γ t₂) := by
    have hx_le : |(γ t₁) 0 - (γ t₂) 0| ≤ dist (γ t₁) (γ t₂) := by
      simpa [dist_eq_norm, Real.dist_eq] using PiLp.norm_apply_le (γ t₁ - γ t₂) 0
    have h1 : (γ t₁) 0 = 1 := ht₁_eq1
    have h2 : (γ t₂) 0 = 2 := ht₂_eq2
    rw [h1, h2] at hx_le; norm_num at hx_le; exact hx_le
  have hd3 : Real.sqrt 2 / 2 ≤ dist (γ t₂) (γ 1) :=
    dist_comm (γ 1) (γ t₂) ▸ dist_l2_lower_y (p := γ 1) (q := γ t₂)
      (by change |x 1 - x t₂| = 1 / 2; rw [hx1, ht₂_eq2]; norm_num) hy₂_disj hy1
  have hsplit1 := eVariationOn.Icc_add_Icc γ (s := univ) ht₁_Icc.1
    (ht₁_lt_t₂.le.trans ht₂_Icc.2) (mem_univ t₁)
  have hsplit2 := eVariationOn.Icc_add_Icc γ (s := univ) ht₁_lt_t₂.le ht₂_Icc.2 (mem_univ t₂)
  simp only [univ_inter] at hsplit1 hsplit2
  have hvar_eq : eVariationOn γ (Icc 0 1) =
      eVariationOn γ (Icc 0 t₁) + eVariationOn γ (Icc t₁ t₂) + eVariationOn γ (Icc t₂ 1) := by
    rw [← hsplit1, ← hsplit2, add_assoc]
  have hvar_ge : ∀ {a b r : ℝ}, a ≤ b → r ≤ dist (γ a) (γ b) →
      ENNReal.ofReal r ≤ eVariationOn γ (Icc a b) := fun {a b _} hab hr ↦
    (ENNReal.ofReal_le_ofReal hr).trans ((edist_dist (γ a) (γ b)).symm ▸
      eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))
  have he1 := hvar_ge ht₁_Icc.1 hd1
  have he2 := hvar_ge ht₁_lt_t₂.le hd2
  have he3 := hvar_ge ht₂_Icc.2 hd3
  have hsum_real :
      ENNReal.ofReal (Real.sqrt 2 + 1) =
        ENNReal.ofReal (Real.sqrt 2 / 2) + ENNReal.ofReal 1 + ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hvar_eq, hsum_real]
  exact add_le_add (add_le_add he1 he2) he3

/-- Exact intrinsic geodesic distance in `puncturedSquare.closedRegion` (`[0, 4]^2 \ (1, 2)^2`)
between `!₂[1 / 2, 3 / 2]` and `!₂[5 / 2, 3 / 2]` equals `Real.sqrt 2 + 1`. -/
theorem geodesicDist_puncturedSquare :
    geodesicDist puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] =
      Real.sqrt 2 + 1 := by
  change geodesicDist puncturedSquare.closedRegion pvP pvQ = Real.sqrt 2 + 1
  have hupper : eGeodesicDist puncturedSquare.closedRegion pvP pvQ ≤
      ENNReal.ofReal (Real.sqrt 2 + 1) := by
    have htri1 := eGeodesicDist_triangle puncturedSquare.closedRegion pvP pvV₁ pvQ
    have htri2 := eGeodesicDist_triangle puncturedSquare.closedRegion pvV₁ pvV₂ pvQ
    have h1 : eGeodesicDist puncturedSquare.closedRegion pvP pvV₁ =
        ENNReal.ofReal (Real.sqrt 2 / 2) := by
      rw [eGeodesicDist_eq_edist_of_segment_subset segment_pvP_pvV₁_subset, edist_dist,
        dist_pvP_pvV₁]
    have h2 : eGeodesicDist puncturedSquare.closedRegion pvV₁ pvV₂ = ENNReal.ofReal 1 := by
      rw [eGeodesicDist_eq_edist_of_segment_subset segment_pvV₁_pvV₂_subset, edist_dist,
        dist_pvV₁_pvV₂]
    have h3 : eGeodesicDist puncturedSquare.closedRegion pvV₂ pvQ =
        ENNReal.ofReal (Real.sqrt 2 / 2) := by
      rw [eGeodesicDist_eq_edist_of_segment_subset segment_pvV₂_pvQ_subset, edist_dist,
        dist_pvV₂_pvQ]
    have hsum : ENNReal.ofReal (Real.sqrt 2 / 2) +
        (ENNReal.ofReal 1 + ENNReal.ofReal (Real.sqrt 2 / 2)) =
        ENNReal.ofReal (Real.sqrt 2 + 1) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    calc
      eGeodesicDist puncturedSquare.closedRegion pvP pvQ
          ≤ eGeodesicDist puncturedSquare.closedRegion pvP pvV₁ +
              eGeodesicDist puncturedSquare.closedRegion pvV₁ pvQ := htri1
      _ ≤ eGeodesicDist puncturedSquare.closedRegion pvP pvV₁ +
            (eGeodesicDist puncturedSquare.closedRegion pvV₁ pvV₂ +
              eGeodesicDist puncturedSquare.closedRegion pvV₂ pvQ) :=
          add_le_add_right htri2 _
      _ = ENNReal.ofReal (Real.sqrt 2 + 1) := by rw [h1, h2, h3, hsum]
  have hlower : ENNReal.ofReal (Real.sqrt 2 + 1) ≤
      eGeodesicDist puncturedSquare.closedRegion pvP pvQ :=
    le_iInf₂ fun _ hγ ↦ eGeodesicDist_puncturedSquare_lower hγ
  have heq : eGeodesicDist puncturedSquare.closedRegion pvP pvQ =
      ENNReal.ofReal (Real.sqrt 2 + 1) :=
    le_antisymm hupper hlower
  rw [geodesicDist_def, heq, ENNReal.toReal_ofReal (by positivity)]

/-- Strict separation between Euclidean distance (`2`) and intrinsic geodesic distance
(`Real.sqrt 2 + 1`) on `puncturedSquare.closedRegion`. -/
theorem dist_lt_geodesicDist_puncturedSquare :
    dist (!₂[1 / 2, 3 / 2] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 3 / 2] <
      geodesicDist puncturedSquare.closedRegion !₂[1 / 2, 3 / 2] !₂[5 / 2, 3 / 2] := by
  have hd : dist (!₂[(1 / 2 : ℝ), 3 / 2] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 3 / 2] = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 : |1 / 2 - (5 / 2 : ℝ)| ^ 2 + |3 / 2 - 3 / 2| ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  rw [hd, geodesicDist_puncturedSquare]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end Witnesses

end PaperLib.EuclideanGeometry

