module

public import PaperLib.Analysis.MetricGraph.Geodesic
public import PaperLib.Analysis.MetricGraph.Gluing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geodesic Metric Geometry and Polish Wasserstein Spaces on Metric Multigraphs

Develops constant-speed segment-walk geodesics, Polish/compact metric topology, universal finite
$p$-moments, and geodesic $p$-Wasserstein spaces ($1 \le p \le \infty$) on metric multigraphs:

1. **Constant-speed segment-walk parameterization and geodesic spaces**:
   `MetricGraph.segWalkParam` generalizes the unit-edge construction of
   `PaperLib.Topology.GeodesicQuasiIsometry` to arbitrary metric multigraphs
   `G : MetricGraph V BEdge Ray` (including all rayless graphs `MetricGraph V BEdge Empty` with
   arbitrary edge lengths `G.edgeLen e > 0`), with endpoint clamping (`segWalkParam_of_le_zero`,
   `segWalkParam_of_length_le`), $1$-Lipschitz continuity (`dist_segWalkParam_le`,
   `lipschitzWith_one_segWalkParam`, `continuous_segWalkParam`), and the geodesic-space instance
   `MetricGraph.instIsGeodesicSpacePoint` for all walk-preconnected graphs with finitely many
   bounded edges via `G.exists_segWalk_length_eq_dist`.
2. **Compact Polish topology, finite moments, and Wasserstein geodesic spaces**:
   for connected compact rayless graphs (`[Finite BEdge] [IsEmpty Ray] [Fact G.IsConnected]`, and
   in particular `G : MetricGraph V BEdge Empty`), `G.IsCompactGraph` yields `CompactSpace G.Point`,
   `SecondCountableTopology G.Point`, `CompleteSpace G.Point`, and `PolishSpace G.Point` (without
   introducing a `MeasurableSpace` diamond); every finite/probability Borel measure on `G.Point`
   has finite $p$-moment (`MetricGraph.hasFiniteMoment_point`), so for every $1 \le p \le \infty$
   the $p$-Wasserstein space `TauCeti.WassersteinSpace p G.Point` is a geodesic metric space
   (`MetricGraph.isGeodesicSpace_wassersteinSpace`,
   `MetricGraph.exists_wasserstein_geodesicSegment`,
   `MetricGraph.exists_measure_wasserstein_geodesic`).
3. **Nontrivial positive and negative witnesses**:
   explicit geodesic and $W_p$-Wasserstein geodesic witnesses between Dirac measures on
   `segmentGraph 1 zero_lt_one` (at distance $1$) and antipodal points on
   `cycleGraph 1 zero_lt_one` (at distance $1 / 2$, with non-unique geodesics), together with a
   negative witness on a disconnected two-vertex graph failing connectedness and segment-walk
   geodesic existence.

## Main declarations

- `MetricGraph.segWalkParam`, `MetricGraph.segWalkParam_def`, `MetricGraph.segWalkParam_of_le_zero`,
  `MetricGraph.segWalkParam_of_length_le`, `MetricGraph.dist_segWalkParam_le`,
  `MetricGraph.lipschitzWith_one_segWalkParam`, `MetricGraph.continuous_segWalkParam`,
  `MetricGraph.isGeodesicSegment_segWalkParam`, `MetricGraph.instIsGeodesicSpacePoint`
- `MetricGraph.isCompactGraph_of_finite`, `MetricGraph.instFactIsCompactGraphOfIsEmpty`,
  `MetricGraph.instCompactSpacePointOfIsCompactGraph`,
  `MetricGraph.instSecondCountableTopologyPoint`, `MetricGraph.instCompleteSpacePoint`,
  `MetricGraph.instPolishSpacePoint`, `MetricGraph.hasFiniteMoment_point`,
  `MetricGraph.isGeodesicSpace_wassersteinSpace`,
  `MetricGraph.exists_wasserstein_geodesicSegment`,
  `MetricGraph.exists_measure_wasserstein_geodesic`
- `MetricGraph.exists_segmentGraph_geodesic_and_wasserstein_witness`,
  `MetricGraph.exists_cycleGraph_antipodal_geodesic_and_wasserstein_witness`,
  `MetricGraph.exists_disconnected_not_isGeodesic_witness`
-/

@[expose] public section

namespace MetricGraph

open MeasureTheory
open scoped ENNReal

/-! ### 1. Constant-Speed Segment-Walk Parameterization and Geodesic Metric Multigraphs -/

section SegWalkGeodesic

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Constant-speed parameterization of a piecewise segment walk `p : G.SegWalk x y` by arclength
$u \in [0, p.\mathrm{length}]$, clamped to `x` for $u \le 0$ and to `y` for
$u \ge p.\mathrm{length}$. -/
noncomputable def segWalkParam : ∀ {x y : G.Point}, G.SegWalk x y → ℝ → G.Point
  | x, _, .nil _ => fun _ ↦ x
  | _, _, .edgeSeg e s t _ _ q => fun u ↦
      if u < |t - s| then G.edgeMap e (s + (max 0 u / |t - s|) * (t - s))
      else segWalkParam q (u - |t - s|)
  | _, _, .raySeg r s t _ _ q => fun u ↦
      if u < |t - s| then G.rayMap r (s + (max 0 u / |t - s|) * (t - s))
      else segWalkParam q (u - |t - s|)

/-- Definitional unfolding of `MetricGraph.segWalkParam` by cases on the segment walk. -/
lemma segWalkParam_def {x y : G.Point} (p : G.SegWalk x y) (u : ℝ) :
    segWalkParam p u = match p with
      | .nil x₀ => x₀
      | .edgeSeg e s t _ _ q =>
          if u < |t - s| then G.edgeMap e (s + (max 0 u / |t - s|) * (t - s))
          else segWalkParam q (u - |t - s|)
      | .raySeg r s t _ _ q =>
          if u < |t - s| then G.rayMap r (s + (max 0 u / |t - s|) * (t - s))
          else segWalkParam q (u - |t - s|) := by
  cases p <;> rfl

/-- Evaluation of `MetricGraph.segWalkParam` on a zero-step segment walk. -/
@[simp, grind =] lemma segWalkParam_nil (x : G.Point) (u : ℝ) :
    segWalkParam (SegWalk.nil (G := G) x) u = x := rfl

/-- Evaluation of `MetricGraph.segWalkParam` on a prepended bounded-edge segment. -/
@[simp, grind =] lemma segWalkParam_edgeSeg (e : BEdge) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {z : G.Point}
    (q : G.SegWalk (G.edgeMap e t) z) (u : ℝ) :
    segWalkParam (SegWalk.edgeSeg e s t hs ht q) u =
      if u < |t - s| then G.edgeMap e (s + (max 0 u / |t - s|) * (t - s))
      else segWalkParam q (u - |t - s|) := rfl

/-- Evaluation of `MetricGraph.segWalkParam` on a prepended ray segment. -/
@[simp, grind =] lemma segWalkParam_raySeg (r : Ray) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {z : G.Point} (q : G.SegWalk (G.rayMap r t) z) (u : ℝ) :
    segWalkParam (SegWalk.raySeg r s t hs ht q) u =
      if u < |t - s| then G.rayMap r (s + (max 0 u / |t - s|) * (t - s))
      else segWalkParam q (u - |t - s|) := rfl

private lemma stepParam_of_le_zero (m : ℝ → G.Point) (s t : ℝ) (tail : ℝ → G.Point)
    {u : ℝ} (hu : u ≤ 0) (htail : tail u = m t) :
    (if u < |t - s| then m (s + (max 0 u / |t - s|) * (t - s)) else tail (u - |t - s|)) =
      m s := by
  by_cases hlt : u < |t - s|
  · simp [hlt, max_eq_left hu]
  · have hst : t = s := sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (by linarith [abs_nonneg (t - s)]) (abs_nonneg _)))
    subst hst
    simp only [sub_self, abs_zero] at hlt
    simp only [sub_self, abs_zero, sub_zero, hlt, ↓reduceIte]
    exact htail

/-- For nonpositive parameter `u ≤ 0`, `segWalkParam p u` stays clamped at the source point `x`. -/
theorem segWalkParam_of_le_zero {x y : G.Point} (p : G.SegWalk x y) {u : ℝ} (hu : u ≤ 0) :
    segWalkParam p u = x := by
  induction p generalizing u with
  | nil _ => rfl
  | edgeSeg e s t _ _ q ih => exact stepParam_of_le_zero (G.edgeMap e) s t _ hu (ih hu)
  | raySeg r s t _ _ q ih => exact stepParam_of_le_zero (G.rayMap r) s t _ hu (ih hu)

/-- Evaluation of `segWalkParam p` at `u = 0` yields the source point `x`. -/
@[simp, grind =] lemma segWalkParam_zero {x y : G.Point} (p : G.SegWalk x y) :
    segWalkParam p 0 = x :=
  segWalkParam_of_le_zero p le_rfl

private lemma stepParam_of_length_le (m : ℝ → G.Point) (s t L : ℝ) (tail : ℝ → G.Point)
    (y : G.Point) (hL : 0 ≤ L) (htail : ∀ {w : ℝ}, L ≤ w → tail w = y)
    {u : ℝ} (hu : |t - s| + L ≤ u) :
    (if u < |t - s| then m (s + (max 0 u / |t - s|) * (t - s)) else tail (u - |t - s|)) = y := by
  have hlt : ¬ u < |t - s| := not_lt.mpr (by linarith)
  simp only [hlt, ↓reduceIte]
  exact htail (by linarith)

/-- For `p.length ≤ u`, `segWalkParam p u` stays clamped at the target point `y`. -/
theorem segWalkParam_of_length_le {x y : G.Point} (p : G.SegWalk x y) {u : ℝ}
    (hu : p.length ≤ u) : segWalkParam p u = y := by
  induction p generalizing u with
  | nil _ => rfl
  | edgeSeg e s t _ _ q ih =>
    rw [SegWalk.length_edgeSeg] at hu
    exact stepParam_of_length_le (G.edgeMap e) s t q.length _ _ q.length_nonneg (fun h ↦ ih h) hu
  | raySeg r s t _ _ q ih =>
    rw [SegWalk.length_raySeg] at hu
    exact stepParam_of_length_le (G.rayMap r) s t q.length _ _ q.length_nonneg (fun h ↦ ih h) hu

/-- Evaluation of `segWalkParam p` at `u = p.length` yields the target point `y`. -/
@[simp, grind =] lemma segWalkParam_length {x y : G.Point} (p : G.SegWalk x y) :
    segWalkParam p p.length = y :=
  segWalkParam_of_length_le p le_rfl

private lemma dist_stepParam_le [Fact G.IsPreconnected] (m : ℝ → G.Point)
    (hm : ∀ a b : ℝ, dist (m a) (m b) ≤ |b - a|) (s t : ℝ) (tail : ℝ → G.Point)
    (htail0 : ∀ {w : ℝ}, w ≤ 0 → tail w = m t)
    (htail_dist : ∀ a b : ℝ, a ≤ b → dist (tail a) (tail b) ≤ b - a) {u v : ℝ} (huv : u ≤ v) :
    dist (if u < |t - s| then m (s + (max 0 u / |t - s|) * (t - s)) else tail (u - |t - s|))
      (if v < |t - s| then m (s + (max 0 v / |t - s|) * (t - s)) else tail (v - |t - s|)) ≤
      v - u := by
  let step : ℝ → G.Point := fun w ↦
    if w < |t - s| then m (s + (max 0 w / |t - s|) * (t - s)) else tail (w - |t - s|)
  change dist (step u) (step v) ≤ v - u
  have htail : ∀ {w : ℝ}, |t - s| ≤ w → step w = tail (w - |t - s|) := fun hw ↦ by
    simp [step, not_lt.mpr hw]
  have hhead_dist : ∀ {a b : ℝ}, a ≤ b → b ≤ |t - s| → dist (step a) (step b) ≤ b - a :=
    fun {a b} hab hbd ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hdpos
      · have hstep0 : ∀ {w : ℝ}, w ≤ 0 → step w = m s := fun hw ↦
          stepParam_of_le_zero m s t tail hw (htail0 hw)
        rw [hstep0 (hab.trans (hbd.trans_eq hd0.symm)), hstep0 (hbd.trans_eq hd0.symm), dist_self]
        exact sub_nonneg.mpr hab
      · have hhead : ∀ {w : ℝ}, w ≤ |t - s| →
            step w = m (s + (max 0 w / |t - s|) * (t - s)) := fun {w} hw ↦ by
          by_cases hwd : w < |t - s|
          · simp [step, hwd]
          · rw [le_antisymm hw (le_of_not_gt hwd), htail le_rfl, sub_self, htail0 le_rfl,
              max_eq_right (abs_nonneg _), div_self hdpos.ne', one_mul, add_sub_cancel]
        rw [hhead (hab.trans hbd), hhead hbd]
        refine (hm _ _).trans ?_
        rw [show (s + (max 0 b / |t - s|) * (t - s)) - (s + (max 0 a / |t - s|) * (t - s)) =
            ((max 0 b - max 0 a) / |t - s|) * (t - s) by ring, abs_mul, abs_div,
          abs_of_pos hdpos, div_mul_cancel₀ _ hdpos.ne',
          abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl hab))]
        exact (max_sub_max_le_max 0 b 0 a).trans (max_le (by linarith) le_rfl)
  rcases le_total |t - s| u with hdu | hud
  · rw [htail hdu, htail (hdu.trans huv)]
    exact (htail_dist _ _ (by linarith)).trans_eq (by ring)
  · rcases le_total v |t - s| with hvd | hdv
    · exact hhead_dist huv hvd
    · calc
        dist (step u) (step v)
            ≤ dist (step u) (step |t - s|) + dist (step |t - s|) (step v) :=
          dist_triangle _ _ _
        _ ≤ (|t - s| - u) + (v - |t - s|) :=
          add_le_add (hhead_dist hud le_rfl) (by
            rw [htail le_rfl, htail hdv]
            exact (htail_dist _ _ (by linarith)).trans_eq (by ring))
        _ = v - u := by ring

/-- Along any segment walk `p : G.SegWalk x y`, `segWalkParam p` is `1`-Lipschitz:
`dist (segWalkParam p u) (segWalkParam p v) ≤ |v - u|`. -/
theorem dist_segWalkParam_le [Fact G.IsPreconnected] {x y : G.Point} (p : G.SegWalk x y)
    (u v : ℝ) : dist (segWalkParam p u) (segWalkParam p v) ≤ |v - u| := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v u (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  induction p generalizing u v with
  | nil _ => simp [segWalkParam_nil, huv]
  | edgeSeg e s t _ _ q ih =>
    exact dist_stepParam_le (G.edgeMap e) (G.dist_edgeMap_le e) s t (segWalkParam q)
      (fun hw ↦ segWalkParam_of_le_zero q hw) ih huv
  | raySeg r s t _ _ q ih =>
    exact dist_stepParam_le (G.rayMap r) (G.dist_rayMap_le r) s t (segWalkParam q)
      (fun hw ↦ segWalkParam_of_le_zero q hw) ih huv

/-- Every segment-walk parameterization `segWalkParam p : ℝ → G.Point` is `1`-Lipschitz. -/
theorem lipschitzWith_one_segWalkParam [Fact G.IsPreconnected] {x y : G.Point}
    (p : G.SegWalk x y) : LipschitzWith 1 (segWalkParam p) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using dist_segWalkParam_le p u v

/-- Every segment-walk parameterization `segWalkParam p : ℝ → G.Point` is continuous. -/
theorem continuous_segWalkParam [Fact G.IsPreconnected] {x y : G.Point} (p : G.SegWalk x y) :
    Continuous (segWalkParam p) :=
  (lipschitzWith_one_segWalkParam p).continuous

/-- Rescaling a shortest segment walk `p : G.SegWalk x y` (`p.length = dist x y`) to `[0, 1]`
produces a constant-speed geodesic segment `TauCeti.IsGeodesicSegment` from `x` to `y`. -/
theorem isGeodesicSegment_segWalkParam [Fact G.IsPreconnected] {x y : G.Point}
    {p : G.SegWalk x y} (hp : p.length = dist x y) :
    TauCeti.IsGeodesicSegment (fun t ↦ segWalkParam p (t * dist x y)) x y := by
  refine TauCeti.isGeodesicSegment_of_dist_le
    (by rw [zero_mul, segWalkParam_zero]) (by rw [one_mul, ← hp, segWalkParam_length])
    fun s _ t _ hst ↦ (dist_segWalkParam_le p (s * dist x y) (t * dist x y)).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg dist_nonneg]

/-- Every walk-preconnected metric multigraph with finitely many bounded edges is a geodesic space
(`TauCeti.IsGeodesicSpace G.Point`). -/
instance instIsGeodesicSpacePoint [Finite BEdge] [Fact G.IsPreconnected] :
    TauCeti.IsGeodesicSpace G.Point where
  exists_isGeodesicSegment x y :=
    let ⟨p, hp⟩ := G.exists_segWalk_length_eq_dist x y
    ⟨fun t ↦ segWalkParam p (t * dist x y), isGeodesicSegment_segWalkParam hp⟩

end SegWalkGeodesic

/-! ### 2. Compactness, Polish Topology, Finite Moments, and Wasserstein Geodesics -/

section PolishAndWasserstein

variable {V BEdge Ray : Type*}

/-- Every rayless metric multigraph with finitely many bounded edges is combinatorially compact. -/
theorem isCompactGraph_of_finite (G : MetricGraph V BEdge Ray) [Finite BEdge] [IsEmpty Ray] :
    G.IsCompactGraph :=
  G.isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩

/-- `Fact` instance witnessing `G.IsCompactGraph` when `BEdge` is finite and `Ray` is empty. -/
instance instFactIsCompactGraphOfIsEmpty (G : MetricGraph V BEdge Ray) [Finite BEdge]
    [IsEmpty Ray] : Fact G.IsCompactGraph :=
  ⟨G.isCompactGraph_of_finite⟩

/-- Compactness of `G.Point` for a connected, combinatorially compact metric multigraph. -/
instance instCompactSpacePointOfIsCompactGraph (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] : CompactSpace G.Point :=
  G.compactSpace_of_isCompactGraph

/-- Second-countability of `G.Point` for a connected, combinatorially compact metric multigraph.
-/
instance instSecondCountableTopologyPoint (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] : SecondCountableTopology G.Point :=
  let _ : ProperSpace G.Point := proper_of_compact
  secondCountable_of_proper

/-- Completeness of `G.Point` for a connected, combinatorially compact metric multigraph. -/
instance instCompleteSpacePoint (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] : CompleteSpace G.Point :=
  let _ : ProperSpace G.Point := proper_of_compact
  complete_of_proper

/-- Polishness of `G.Point` for a connected compact rayless metric multigraph. -/
instance instPolishSpacePoint (G : MetricGraph V BEdge Ray) [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsConnected] : PolishSpace G.Point :=
  PolishSpace.mk

/-- On a connected compact rayless metric multigraph, every finite Borel measure (in particular,
every Borel probability measure) has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_point (G : MetricGraph V BEdge Ray) [Finite BEdge] [IsEmpty Ray]
    [Fact G.IsConnected] [MeasurableSpace G.Point] [BorelSpace G.Point] (p : ℝ≥0∞)
    (μ : Measure G.Point) [IsFiniteMeasure μ] : TauCeti.HasFiniteMoment p μ :=
  TauCeti.hasFiniteMoment_of_boundedSpace μ

/-- For every connected compact rayless metric multigraph `G` and every exponent `1 ≤ p ≤ ∞`, the
$p$-Wasserstein space `TauCeti.WassersteinSpace p G.Point` is a geodesic metric space. -/
theorem isGeodesicSpace_wassersteinSpace (G : MetricGraph V BEdge Ray) [Finite BEdge]
    [IsEmpty Ray] [Fact G.IsConnected] [MeasurableSpace G.Point] [BorelSpace G.Point]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.IsGeodesicSpace (TauCeti.WassersteinSpace p G.Point) :=
  inferInstance

/-- On a connected compact rayless metric multigraph `G`, any two Borel probability measures
`μ, ν : ProbabilityMeasure G.Point` are joined by a constant-speed $W_p$-geodesic segment in
`TauCeti.WassersteinSpace p G.Point` for every `1 ≤ p ≤ ∞`. -/
theorem exists_wasserstein_geodesicSegment (G : MetricGraph V BEdge Ray) [Finite BEdge]
    [IsEmpty Ray] [Fact G.IsConnected] [MeasurableSpace G.Point] [BorelSpace G.Point]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ ν : ProbabilityMeasure G.Point) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace p G.Point,
      TauCeti.IsGeodesicSegment γ
        (TauCeti.WassersteinSpace.mk μ (G.hasFiniteMoment_point p (μ : Measure G.Point)))
        (TauCeti.WassersteinSpace.mk ν (G.hasFiniteMoment_point p (ν : Measure G.Point))) :=
  TauCeti.IsGeodesicSpace.exists_isGeodesicSegment _ _

/-- On a connected compact rayless metric multigraph `G`, any two probability measures `μ, ν` are
joined by a family of probability measures `γ t` satisfying `γ 0 = μ`, `γ 1 = ν`, and
`W_p(γ s, γ t) = |s - t| * W_p(μ, ν)` for all `s, t ∈ [0, 1]` and all `1 ≤ p ≤ ∞`. -/
theorem exists_measure_wasserstein_geodesic (G : MetricGraph V BEdge Ray) [Finite BEdge]
    [IsEmpty Ray] [Fact G.IsConnected] [MeasurableSpace G.Point] [BorelSpace G.Point]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ ν : Measure G.Point) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ γ : ℝ → ProbabilityMeasure G.Point,
      (γ 0 : Measure G.Point) = μ ∧ (γ 1 : Measure G.Point) = ν ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        TauCeti.wassersteinEDist p (γ s : Measure G.Point) (γ t : Measure G.Point) =
          ENNReal.ofReal |s - t| * TauCeti.wassersteinEDist p μ ν := by
  obtain ⟨γ, hγ⟩ := G.exists_wasserstein_geodesicSegment p ⟨μ, ‹_›⟩ ⟨ν, ‹_›⟩
  have hcoe : ∀ (σ : ProbabilityMeasure G.Point)
      (h : TauCeti.HasFiniteMoment p (σ : Measure G.Point)),
      ((TauCeti.WassersteinSpace.mk σ h : ProbabilityMeasure G.Point) : Measure G.Point) =
        (σ : Measure G.Point) := fun σ h ↦
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk σ h)
  refine ⟨fun t ↦ (γ t : ProbabilityMeasure G.Point), ?_, ?_, fun s hs t ht ↦ ?_⟩
  · have hs0 := congrArg (fun x : TauCeti.WassersteinSpace p G.Point ↦
      ((x : ProbabilityMeasure G.Point) : Measure G.Point)) hγ.source
    exact hs0.trans (hcoe ⟨μ, ‹_›⟩ _)
  · have ht1 := congrArg (fun x : TauCeti.WassersteinSpace p G.Point ↦
      ((x : ProbabilityMeasure G.Point) : Measure G.Point)) hγ.target
    exact ht1.trans (hcoe ⟨ν, ‹_›⟩ _)
  · have hW : ∀ σ ρ : TauCeti.WassersteinSpace p G.Point,
        ENNReal.ofReal (dist σ ρ) =
          TauCeti.wassersteinEDist p ((σ : ProbabilityMeasure G.Point) : Measure G.Point)
            ((ρ : ProbabilityMeasure G.Point) : Measure G.Point) := fun σ ρ ↦ by
      rw [← edist_dist, TauCeti.WassersteinSpace.edist_def]
    rw [← hW (γ s) (γ t), hγ.dist_eq s hs t ht, ENNReal.ofReal_mul (abs_nonneg _), hW,
      hcoe ⟨μ, ‹_›⟩ _, hcoe ⟨ν, ‹_›⟩ _]
    rfl

end PolishAndWasserstein

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `segmentGraph 1 zero_lt_one`: the unit interval graph is a nontrivial
Polish geodesic space, its `p`-Wasserstein space (`1 ≤ p ≤ ∞`) is geodesic, and the Dirac
measures at `.vertex false` and `.vertex true` sit at distance `1` and are joined by both a
point-level geodesic segment and a $W_p$-Wasserstein geodesic segment. -/
theorem exists_segmentGraph_geodesic_and_wasserstein_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let G := segmentGraph 1 zero_lt_one
    let _ : MeasurableSpace G.Point := borel G.Point
    let _ : BorelSpace G.Point := ⟨rfl⟩
    Nontrivial G.Point ∧ PolishSpace G.Point ∧ TauCeti.IsGeodesicSpace G.Point ∧
      TauCeti.IsGeodesicSpace (TauCeti.WassersteinSpace p G.Point) ∧
      TauCeti.wassersteinEDist p (Measure.dirac (.vertex false : G.Point))
        (Measure.dirac (.vertex true : G.Point)) = 1 ∧
      (∃ γ : ℝ → G.Point, TauCeti.IsGeodesicSegment γ (.vertex false) (.vertex true)) ∧
      (∃ μ : ℝ → TauCeti.WassersteinSpace p G.Point,
        TauCeti.IsGeodesicSegment μ
          (TauCeti.WassersteinSpace.mk (diracProba (.vertex false))
            (G.hasFiniteMoment_point p (Measure.dirac (.vertex false))))
          (TauCeti.WassersteinSpace.mk (diracProba (.vertex true))
            (G.hasFiniteMoment_point p (Measure.dirac (.vertex true))))) := by
  intro G instM instB
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hdist : dist (Point.vertex false : G.Point) (.vertex true) = 1 :=
    dist_segmentGraph_false_true 1 zero_lt_one
  have hW : TauCeti.wassersteinEDist p (Measure.dirac (.vertex false : G.Point))
      (Measure.dirac (.vertex true : G.Point)) = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist, hdist, ENNReal.ofReal_one]
  refine ⟨inferInstance, inferInstance, inferInstance, G.isGeodesicSpace_wassersteinSpace p, hW,
    TauCeti.IsGeodesicSpace.exists_isGeodesicSegment _ _,
    G.exists_wasserstein_geodesicSegment p (diracProba (.vertex false))
      (diracProba (.vertex true))⟩

/-- Positive witness on `cycleGraph 1 zero_lt_one`: the unit circle graph is a nontrivial compact
Polish geodesic space, its `p`-Wasserstein space (`1 ≤ p ≤ ∞`) is geodesic, the vertex `.vertex ()`
and midpoint `edgeMidpoint 0` sit at distance `1 / 2` and $W_p$-distance `1 / 2`, and they are
joined by two distinct geodesic segments (hence non-unique geodesics). -/
theorem exists_cycleGraph_antipodal_geodesic_and_wasserstein_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let G := cycleGraph 1 zero_lt_one
    let _ : MeasurableSpace G.Point := borel G.Point
    let _ : BorelSpace G.Point := ⟨rfl⟩
    Nontrivial G.Point ∧ CompactSpace G.Point ∧ PolishSpace G.Point ∧
      TauCeti.IsGeodesicSpace (TauCeti.WassersteinSpace p G.Point) ∧
      TauCeti.wassersteinEDist p (Measure.dirac (.vertex () : G.Point))
        (Measure.dirac (G.edgeMidpoint 0)) = ENNReal.ofReal (1 / 2) ∧
      (∃ γ₁ γ₂ : ℝ → G.Point,
        TauCeti.IsGeodesicSegment γ₁ (.vertex ()) (G.edgeMidpoint 0) ∧
        TauCeti.IsGeodesicSegment γ₂ (.vertex ()) (G.edgeMidpoint 0) ∧
        γ₁ (1 / 2) ≠ γ₂ (1 / 2)) ∧
      (∃ μ : ℝ → TauCeti.WassersteinSpace p G.Point,
        TauCeti.IsGeodesicSegment μ
          (TauCeti.WassersteinSpace.mk (diracProba (.vertex ()))
            (G.hasFiniteMoment_point p (Measure.dirac (.vertex ()))))
          (TauCeti.WassersteinSpace.mk (diracProba (G.edgeMidpoint 0))
            (G.hasFiniteMoment_point p (Measure.dirac (G.edgeMidpoint 0))))) := by
  intro G instM instB
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hmid_dist : dist (Point.vertex () : G.Point) (G.edgeMidpoint 0) = 1 / 2 := by
    have h := dist_bouquetGraph_vertex_edgeMap 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [min_eq_left (by norm_num)] at h
    have hmid_eq : (cycleGraph 1 zero_lt_one).edgeMap 0 (1 / 2) = G.edgeMidpoint 0 := by
      simpa [G, cycleGraph_edgeLen] using G.edgeMap_half_edgeLen 0
    rw [← hmid_eq]
    exact h
  have hW : TauCeti.wassersteinEDist p (Measure.dirac (.vertex () : G.Point))
      (Measure.dirac (G.edgeMidpoint 0)) = ENNReal.ofReal (1 / 2) := by
    rw [TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist, hmid_dist]
  let γ₁ : ℝ → G.Point := fun t ↦ G.edgeMap 0 (t / 2)
  let γ₂ : ℝ → G.Point := fun t ↦ G.edgeMap 0 (1 - t / 2)
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ (.vertex ()) (G.edgeMidpoint 0) := by
    refine ⟨by simp [γ₁, G.edgeMap_zero],
      by simpa [γ₁, G, cycleGraph_edgeLen] using G.edgeMap_half_edgeLen 0,
      fun s hs t ht ↦ ?_⟩
    have hsI : s / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htI : t / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show dist (γ₁ s) (γ₁ t) =
        dist ((cycleGraph 1 zero_lt_one).edgeMap 0 (s / 2))
          ((cycleGraph 1 zero_lt_one).edgeMap 0 (t / 2)) from rfl,
      dist_cycleGraph_edgeMap 1 zero_lt_one hsI htI, hmid_dist]
    have habs : |t / 2 - s / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [min_eq_left (by linarith), show t / 2 - s / 2 = -((s - t) / 2) by ring, abs_neg,
      abs_div, abs_two]
    ring
  have hγ₂ : TauCeti.IsGeodesicSegment γ₂ (.vertex ()) (G.edgeMidpoint 0) := by
    refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
    · dsimp only [γ₂]
      rw [zero_div, sub_zero, show (1 : ℝ) = G.edgeLen 0 from rfl, G.edgeMap_edgeLen]
    · dsimp only [γ₂]
      rw [show (1 : ℝ) - 1 / 2 = G.edgeLen 0 / 2 by change 1 - 1 / 2 = 1 / 2; norm_num,
        G.edgeMap_half_edgeLen]
    · have hsI : 1 - s / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have htI : 1 - t / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show dist (γ₂ s) (γ₂ t) =
          dist ((cycleGraph 1 zero_lt_one).edgeMap 0 (1 - s / 2))
            ((cycleGraph 1 zero_lt_one).edgeMap 0 (1 - t / 2)) from rfl,
        dist_cycleGraph_edgeMap 1 zero_lt_one hsI htI, hmid_dist]
      have habs : |(1 - t / 2) - (1 - s / 2)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [min_eq_left (by linarith), show (1 - t / 2) - (1 - s / 2) = (s - t) / 2 by ring,
        abs_div, abs_two]
      ring
  have hneq : γ₁ (1 / 2) ≠ γ₂ (1 / 2) := by
    have h1 : γ₁ (1 / 2) = G.edgeMap 0 (1 / 4) := by simp [γ₁]; norm_num
    have h2 : γ₂ (1 / 2) = G.edgeMap 0 (3 / 4) := by simp [γ₂]; norm_num
    rw [h1, h2, G.edgeMap_of_mem_Ioo 0 (by simp [G]; norm_num),
      G.edgeMap_of_mem_Ioo 0 (by simp [G]; norm_num)]
    intro h
    injection h with _ hval
    have : (1 / 4 : ℝ) = 3 / 4 := congrArg Subtype.val hval
    norm_num at this
  refine ⟨inferInstance, inferInstance, inferInstance, G.isGeodesicSpace_wassersteinSpace p, hW,
    ⟨γ₁, γ₂, hγ₁, hγ₂, hneq⟩,
    G.exists_wasserstein_geodesicSegment p (diracProba (.vertex ()))
      (diracProba (G.edgeMidpoint 0))⟩

private def disconnectedTwoVertexGraph : MetricGraph Bool Empty Empty :=
  ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) Empty.elim

/-- Negative witness: a finite rayless two-vertex graph with no connecting edges has a nontrivial
point carrier, yet fails walk-preconnectedness and connectedness, and admits no combinatorial walk
or piecewise segment walk joining its two vertices. -/
theorem exists_disconnected_not_isGeodesic_witness :
    ∃ G : MetricGraph Bool Empty Empty,
      Nontrivial G.Point ∧ ¬ G.IsPreconnected ∧ ¬ G.IsConnected ∧
      IsEmpty (G.Walk false true) ∧ IsEmpty (G.SegWalk (.vertex false) (.vertex true)) := by
  refine ⟨disconnectedTwoVertexGraph, inferInstance, fun hpre ↦ ?_, fun hconn ↦ ?_,
    ⟨fun p ↦ ?_⟩, ⟨fun γ ↦ ?_⟩⟩
  · obtain ⟨p⟩ := hpre false true
    cases p with | consFwd e => exact e.elim | consBwd e => exact e.elim
  · obtain ⟨p⟩ := hconn.2 false true
    cases p with | consFwd e => exact e.elim | consBwd e => exact e.elim
  · cases p with | consFwd e => exact e.elim | consBwd e => exact e.elim
  · have hreach : ∀ {x y : disconnectedTwoVertexGraph.Point},
        disconnectedTwoVertexGraph.SegWalk x y → x = y := fun q ↦ by
      induction q with
      | nil _ => rfl
      | edgeSeg e => exact e.elim
      | raySeg r => exact r.elim
    cases Point.vertex.inj (hreach γ)

end Witnesses

end MetricGraph
