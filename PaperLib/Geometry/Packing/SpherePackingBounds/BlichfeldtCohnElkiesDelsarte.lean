module

public import PaperLib.Geometry.CohnElkies.PoissonBound
public import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Metric Packing-Covering Duality and Blichfeldt, Cohn–Elkies, and Delsarte Packing Bounds

Unified treatment of classical sphere-packing and code-packing bounds across metric,
measure-theoretic,
Euclidean, Fourier-analytic, and positive-definite kernel settings:

1. **Metric packings, coverings, and two-radius duality**: `IsMetricPacking`, `IsMetricCovering`,
   `metricPackingNumber`, `metricCoveringNumber`, bridges to `Metric.coveringNumber`,
   `Metric.packingNumber`, and `EuclideanGeometry.IsSpherePacking`, finiteness on totally bounded
   and compact sets, two-radius packing-covering duality (`packingCovering_duality_twoRadius`), and
   reverse two-radius duality (`metricPackingNumber_le_metricCoveringNumber_of_lt`).
2. **Gilbert–Varshamov greedy packing and Minkowski lower density bound**: measure-theoretic greedy
   packing lower bound (`gilbertVarshamov_greedy_packing_ge`), finite-set counting specialization
   (`gilbertVarshamov_finset_card_ge`), Euclidean Minkowski `2 ^ (-d)` lower density bound
   (`minkowski_two_pow_neg_lower_density_bound`), and ball-contained packing density bound
   (`exists_ball_contained_packing_minkowski_density`).
3. **Blichfeldt's mass-transport overlap and upper density bound**: parabolic overlap weight
   `blichfeldtWeight`, pointwise overlap bound (`sum_blichfeldtWeight_le_one`), layercake integral
   evaluation (`integral_blichfeldtWeight_eq`), bounded-domain overlap density bound
   (`blichfeldt_overlap_density_le`), and Euclidean lattice packing upper bound
   (`latticePackingDensity_le_blichfeldt`).
4. **Cohn–Elkies periodic Fourier LP bound and Delsarte kernel LP bound**: periodic packing
   predicate `IsPeriodicPacking`, Poisson summation upper bound (`cohnElkies_poisson_upperBound`),
   volume-density corollary (`cohnElkies_periodic_density_le`) with Gaussian witness, and finite
   positive-definite kernel LP bound (`delsarte_lp_packing_card_le`) with Walsh–Hadamard witness.
-/

public section

namespace DiscreteGeometry.PackingHalesJewett

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap

/-! ### 1. Metric Packings, Coverings, and Two-Radius Duality -/

section MetricPackingCovering

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `C` of `A` in a pseudo-metric space is an `r`-packing in `A` if `C ⊆ A` and any two
distinct points of `C` are at distance at least `2 * r`. -/
def IsMetricPacking (r : ℝ) (A C : Set X) : Prop :=
  C ⊆ A ∧ C.Pairwise fun x y ↦ 2 * r ≤ dist x y

/-- Definitional unfolding of `IsMetricPacking`. -/
theorem isMetricPacking_def (r : ℝ) (A C : Set X) :
    IsMetricPacking r A C = (C ⊆ A ∧ C.Pairwise fun x y ↦ 2 * r ≤ dist x y) := by rfl

/-- Characterization of `IsMetricPacking`. -/
@[simp, grind =]
theorem isMetricPacking_iff {r : ℝ} {A C : Set X} :
    IsMetricPacking r A C ↔ C ⊆ A ∧ C.Pairwise fun x y ↦ 2 * r ≤ dist x y := by rfl

/-- An `r`-packing in `A` is a subset of `A`. -/
theorem IsMetricPacking.subset {r : ℝ} {A C : Set X} (h : IsMetricPacking r A C) : C ⊆ A := h.1

/-- Distinct points in an `r`-packing are separated by distance at least `2 * r`. -/
theorem IsMetricPacking.pairwise {r : ℝ} {A C : Set X} (h : IsMetricPacking r A C) :
    C.Pairwise fun x y ↦ 2 * r ≤ dist x y := h.2

/-- Any two distinct points `x, y ∈ C` in an `r`-packing satisfy `2 * r ≤ dist x y`. -/
theorem IsMetricPacking.dist_le {r : ℝ} {A C : Set X} (h : IsMetricPacking r A C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : 2 * r ≤ dist x y :=
  h.2 hx hy hxy

/-- Distinct centers in an `r`-packing have disjoint open balls of radius `r`. -/
theorem IsMetricPacking.disjoint_ball {r : ℝ} {A C : Set X} (h : IsMetricPacking r A C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    Disjoint (Metric.ball x r) (Metric.ball y r) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball] at hzx hzy
  have h1 : dist x z < r := by simpa [dist_comm] using hzx
  have h2 : dist z y < r := hzy
  have htri : dist x y < 2 * r := by
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < r + r := add_lt_add h1 h2
      _ = 2 * r := by ring
  linarith [h.dist_le hx hy hxy]

/-- The open balls of radius `r` centered at points of an `r`-packing are pairwise disjoint. -/
theorem IsMetricPacking.pairwiseDisjoint_ball {r : ℝ} {A C : Set X}
    (h : IsMetricPacking r A C) : C.PairwiseDisjoint fun x ↦ Metric.ball x r :=
  fun _ hx _ hy hxy ↦ h.disjoint_ball hx hy hxy

/-- An `r`-packing in `A` is also an `r`-packing in any superset `B ⊇ A`. -/
theorem IsMetricPacking.mono_set {r : ℝ} {A B C : Set X}
    (h : IsMetricPacking r A C) (hAB : A ⊆ B) : IsMetricPacking r B C :=
  ⟨h.1.trans hAB, h.2⟩

/-- Any subset of an `r`-packing in `A` is again an `r`-packing in `A`. -/
theorem IsMetricPacking.subset_mono {r : ℝ} {A C D : Set X}
    (h : IsMetricPacking r A C) (hDC : D ⊆ C) : IsMetricPacking r A D :=
  ⟨hDC.trans h.1, h.2.mono hDC⟩

/-- Decreasing the packing radius preserves `IsMetricPacking`. -/
theorem IsMetricPacking.anti_radius {r s : ℝ} {A C : Set X}
    (h : IsMetricPacking r A C) (hsr : s ≤ r) : IsMetricPacking s A C :=
  ⟨h.1, h.2.mono' fun _ _ hxy ↦ by linarith⟩

/-- The empty set is an `r`-packing in any set `A`. -/
theorem isMetricPacking_empty (r : ℝ) (A : Set X) : IsMetricPacking r A ∅ :=
  ⟨Set.empty_subset A, Set.pairwise_empty _⟩

/-- Only the empty set is an `r`-packing in `∅`. -/
theorem isMetricPacking_empty_left_iff {r : ℝ} {C : Set X} :
    IsMetricPacking r ∅ C ↔ C = ∅ := by
  refine ⟨fun h ↦ Set.subset_empty_iff.mp h.1, fun h ↦ ?_⟩
  subst h
  exact isMetricPacking_empty r ∅

/-- A singleton `{x}` is an `r`-packing in `A` if and only if `x ∈ A`. -/
theorem isMetricPacking_singleton_iff {r : ℝ} {A : Set X} {x : X} :
    IsMetricPacking r A {x} ↔ x ∈ A := by
  simp [Set.singleton_subset_iff]

/-- For `0 < r`, `IsMetricPacking r Set.univ C` coincides with `EuclideanGeometry.IsSpherePacking`.
-/
theorem isMetricPacking_univ_iff_isSpherePacking {r : ℝ} (hr : 0 < r) {C : Set X} :
    IsMetricPacking r Set.univ C ↔ EuclideanGeometry.IsSpherePacking r C := by
  simp [EuclideanGeometry.isSpherePacking_iff, hr]

/-- For `0 < r`, any `r`-packing in `A` is a sphere packing of radius `r`. -/
theorem IsMetricPacking.isSpherePacking {r : ℝ} (hr : 0 < r) {A C : Set X}
    (h : IsMetricPacking r A C) : EuclideanGeometry.IsSpherePacking r C :=
  (isMetricPacking_univ_iff_isSpherePacking hr).mp (h.mono_set (Set.subset_univ A))

/-- A sphere packing `C ⊆ A` is an `r`-packing in `A`. -/
theorem isMetricPacking_of_isSpherePacking {r : ℝ} {A C : Set X}
    (hC : C ⊆ A) (h : EuclideanGeometry.IsSpherePacking r C) : IsMetricPacking r A C :=
  ⟨hC, h.2⟩

/-- A subset `C` of `A` in a pseudo-metric space is an `r`-covering of `A` if `C ⊆ A` and every
point of `A` lies within distance `r` of some point of `C`. -/
def IsMetricCovering (r : ℝ) (A C : Set X) : Prop :=
  C ⊆ A ∧ ∀ a ∈ A, ∃ x ∈ C, dist a x ≤ r

/-- Definitional unfolding of `IsMetricCovering`. -/
theorem isMetricCovering_def (r : ℝ) (A C : Set X) :
    IsMetricCovering r A C = (C ⊆ A ∧ ∀ a ∈ A, ∃ x ∈ C, dist a x ≤ r) := by rfl

/-- Characterization of `IsMetricCovering`. -/
@[simp, grind =]
theorem isMetricCovering_iff {r : ℝ} {A C : Set X} :
    IsMetricCovering r A C ↔ C ⊆ A ∧ ∀ a ∈ A, ∃ x ∈ C, dist a x ≤ r := by rfl

/-- An `r`-covering of `A` is a subset of `A`. -/
theorem IsMetricCovering.subset {r : ℝ} {A C : Set X} (h : IsMetricCovering r A C) : C ⊆ A := h.1

/-- Every point of `A` has distance at most `r` to some point of an `r`-covering `C`. -/
theorem IsMetricCovering.exists_dist_le {r : ℝ} {A C : Set X}
    (h : IsMetricCovering r A C) {a : X} (ha : a ∈ A) : ∃ x ∈ C, dist a x ≤ r :=
  h.2 a ha

/-- An `r`-covering `C` covers `A` by closed balls of radius `r`. -/
theorem IsMetricCovering.subset_iUnion_closedBall {r : ℝ} {A C : Set X}
    (h : IsMetricCovering r A C) : A ⊆ ⋃ x ∈ C, Metric.closedBall x r := by
  intro a ha
  obtain ⟨x, hxC, hax⟩ := h.2 a ha
  exact Set.mem_biUnion hxC (Metric.mem_closedBall.mpr hax)

/-- Characterization of `IsMetricCovering` in terms of a union of closed balls. -/
theorem isMetricCovering_iff_subset_iUnion_closedBall {r : ℝ} {A C : Set X} :
    IsMetricCovering r A C ↔ C ⊆ A ∧ A ⊆ ⋃ x ∈ C, Metric.closedBall x r := by
  refine ⟨fun h ↦ ⟨h.1, h.subset_iUnion_closedBall⟩, fun ⟨hCA, hcov⟩ ↦ ⟨hCA, fun a ha ↦ ?_⟩⟩
  obtain ⟨x, hxC, hax⟩ := Set.mem_iUnion₂.mp (hcov ha)
  exact ⟨x, hxC, Metric.mem_closedBall.mp hax⟩

/-- Increasing the covering radius preserves `IsMetricCovering`. -/
theorem IsMetricCovering.mono_radius {r s : ℝ} {A C : Set X}
    (h : IsMetricCovering r A C) (hrs : r ≤ s) : IsMetricCovering s A C :=
  ⟨h.1, fun a ha ↦ let ⟨x, hxC, hax⟩ := h.2 a ha; ⟨x, hxC, hax.trans hrs⟩⟩

/-- Enlarging a covering set within `A` preserves `IsMetricCovering`. -/
theorem IsMetricCovering.mono_cover {r : ℝ} {A C D : Set X}
    (h : IsMetricCovering r A C) (hCD : C ⊆ D) (hDA : D ⊆ A) : IsMetricCovering r A D :=
  ⟨hDA, fun a ha ↦ let ⟨x, hxC, hax⟩ := h.2 a ha; ⟨x, hCD hxC, hax⟩⟩

/-- The empty set is an `r`-covering of `∅`. -/
theorem isMetricCovering_empty_left (r : ℝ) : IsMetricCovering r (∅ : Set X) ∅ :=
  ⟨Set.Subset.rfl, fun _ h ↦ False.elim h⟩

/-- The empty set is an `r`-covering of `A` if and only if `A = ∅`. -/
theorem isMetricCovering_empty_right_iff {r : ℝ} {A : Set X} :
    IsMetricCovering r A ∅ ↔ A = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun a ha ↦ ?_, ?_⟩
  · obtain ⟨_, hmem, _⟩ := h.2 a ha
    exact hmem
  · rintro rfl
    exact isMetricCovering_empty_left r

/-- For `0 ≤ r`, `{x}` is an `r`-covering of `{x}`. -/
theorem isMetricCovering_singleton_self {r : ℝ} (hr : 0 ≤ r) (x : X) :
    IsMetricCovering r ({x} : Set X) {x} :=
  ⟨Set.Subset.rfl, fun a ha ↦ ⟨x, Set.mem_singleton x, by simpa [Set.mem_singleton_iff.mp ha]⟩⟩

/-- For `0 ≤ r`, every set `A` is an `r`-covering of itself. -/
theorem isMetricCovering_self {r : ℝ} (hr : 0 ≤ r) (A : Set X) :
    IsMetricCovering r A A :=
  ⟨Set.Subset.rfl, fun a ha ↦ ⟨a, ha, by simpa⟩⟩

/-- For nonnegative `ε : ℝ≥0`, `IsMetricCovering (ε : ℝ) A C` is equivalent to `C ⊆ A` together
with Mathlib's `Metric.IsCover ε A C`. -/
theorem isMetricCovering_coe_iff_isCover {ε : ℝ≥0} {A C : Set X} :
    IsMetricCovering (ε : ℝ) A C ↔ C ⊆ A ∧ Metric.IsCover ε A C := by
  simp only [isMetricCovering_iff, Metric.IsCover, SetRel.IsCover, Set.mem_ofPred_eq,
    edist_dist]
  constructor
  · rintro ⟨hCA, hcov⟩
    refine ⟨hCA, fun x hx ↦ ?_⟩
    obtain ⟨y, hyC, hxy⟩ := hcov x hx
    exact ⟨y, hyC, ENNReal.ofReal_le_of_le_toReal (by simpa using hxy)⟩
  · rintro ⟨hCA, hcov⟩
    refine ⟨hCA, fun a ha ↦ ?_⟩
    obtain ⟨x, hxC, hax⟩ := hcov ha
    exact ⟨x, hxC, (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hax⟩

/-- The `r`-packing number of `A` in `ℕ∞`: the supremum of `C.encard` over all `r`-packings
`C ⊆ A`. -/
noncomputable def metricPackingNumber (r : ℝ) (A : Set X) : ℕ∞ :=
  ⨆ (C : Set X) (_ : IsMetricPacking r A C), C.encard

/-- Definitional unfolding of `metricPackingNumber`. -/
theorem metricPackingNumber_def (r : ℝ) (A : Set X) :
    metricPackingNumber r A = ⨆ (C : Set X) (_ : IsMetricPacking r A C), C.encard := by rfl

/-- The `r`-covering number of `A` in `ℕ∞`: the infimum of `C.encard` over all `r`-coverings
`C ⊆ A`. -/
noncomputable def metricCoveringNumber (r : ℝ) (A : Set X) : ℕ∞ :=
  ⨅ (C : Set X) (_ : IsMetricCovering r A C), C.encard

/-- Definitional unfolding of `metricCoveringNumber`. -/
theorem metricCoveringNumber_def (r : ℝ) (A : Set X) :
    metricCoveringNumber r A = ⨅ (C : Set X) (_ : IsMetricCovering r A C), C.encard := by rfl

/-- Every `r`-packing `C` in `A` satisfies `C.encard ≤ metricPackingNumber r A`. -/
theorem IsMetricPacking.encard_le_metricPackingNumber {r : ℝ} {A C : Set X}
    (h : IsMetricPacking r A C) : C.encard ≤ metricPackingNumber r A :=
  le_iSup₂_of_le C h le_rfl

/-- Every `r`-covering `C` of `A` satisfies `metricCoveringNumber r A ≤ C.encard`. -/
theorem IsMetricCovering.metricCoveringNumber_le_encard {r : ℝ} {A C : Set X}
    (h : IsMetricCovering r A C) : metricCoveringNumber r A ≤ C.encard :=
  iInf₂_le C h

/-- The `r`-packing number of `∅` is `0`. -/
@[simp]
theorem metricPackingNumber_empty (r : ℝ) : metricPackingNumber r (∅ : Set X) = 0 := by
  simp [metricPackingNumber_def]

/-- The `r`-covering number of `∅` is `0`. -/
@[simp]
theorem metricCoveringNumber_empty (r : ℝ) : metricCoveringNumber r (∅ : Set X) = 0 := by
  exact le_antisymm ((isMetricCovering_empty_left r).metricCoveringNumber_le_encard.trans_eq
    Set.encard_empty) bot_le

/-- Monotonicity of `metricPackingNumber` in the ambient set. -/
theorem metricPackingNumber_mono_set {r : ℝ} {A B : Set X} (h : A ⊆ B) :
    metricPackingNumber r A ≤ metricPackingNumber r B :=
  iSup₂_le fun _ hC ↦ (hC.mono_set h).encard_le_metricPackingNumber

/-- Antitonicity of `metricPackingNumber` in the radius. -/
theorem metricPackingNumber_anti_radius {r s : ℝ} (h : s ≤ r) (A : Set X) :
    metricPackingNumber r A ≤ metricPackingNumber s A :=
  iSup₂_le fun _ hC ↦ (hC.anti_radius h).encard_le_metricPackingNumber

/-- Antitonicity of `metricCoveringNumber` in the radius. -/
theorem metricCoveringNumber_anti_radius {r s : ℝ} (h : r ≤ s) (A : Set X) :
    metricCoveringNumber s A ≤ metricCoveringNumber r A :=
  le_iInf₂ fun _ hC ↦ (hC.mono_radius h).metricCoveringNumber_le_encard

/-- The `r`-packing number of `A` is at most `A.encard`. -/
theorem metricPackingNumber_le_encard_self (r : ℝ) (A : Set X) :
    metricPackingNumber r A ≤ A.encard :=
  iSup₂_le fun _ hC ↦ Set.encard_le_encard hC.subset

/-- For `0 ≤ r`, the `r`-covering number of `A` is at most `A.encard`. -/
theorem metricCoveringNumber_le_encard_self {r : ℝ} (hr : 0 ≤ r) (A : Set X) :
    metricCoveringNumber r A ≤ A.encard :=
  (isMetricCovering_self hr A).metricCoveringNumber_le_encard

/-- For `ε : ℝ≥0`, `metricCoveringNumber (ε : ℝ) A` equals `Metric.coveringNumber ε A`. -/
theorem metricCoveringNumber_eq_coveringNumber (ε : ℝ≥0) (A : Set X) :
    metricCoveringNumber (ε : ℝ) A = Metric.coveringNumber ε A := by
  simp only [metricCoveringNumber_def, Metric.coveringNumber, isMetricCovering_coe_iff_isCover,
    iInf_and]

/-- For `ε : ℝ≥0`, `Metric.packingNumber (2 * ε) A ≤ metricPackingNumber (ε : ℝ) A`. -/
theorem packingNumber_two_mul_le_metricPackingNumber (ε : ℝ≥0) (A : Set X) :
    Metric.packingNumber (2 * ε) A ≤ metricPackingNumber (ε : ℝ) A := by
  refine iSup₂_le fun C hCA ↦ iSup_le fun hsep ↦ ?_
  refine IsMetricPacking.encard_le_metricPackingNumber ⟨hCA, fun x hx y hy hxy ↦ ?_⟩
  have hed : ((2 * ε : ℝ≥0) : ℝ≥0∞) < edist x y := hsep hx hy hxy
  rw [edist_dist, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.lt_ofReal_iff_toReal_lt
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)] at hed
  simpa using hed.le

/-- **Reverse Two-Radius Duality**: if `0 ≤ ρ < r`, then
`metricPackingNumber r A ≤ metricCoveringNumber ρ A`. -/
theorem metricPackingNumber_le_metricCoveringNumber_of_lt {ρ r : ℝ} (_hρ : 0 ≤ ρ) (hρr : ρ < r)
    (A : Set X) : metricPackingNumber r A ≤ metricCoveringNumber ρ A := by
  refine iSup₂_le fun C hC ↦ le_iInf₂ fun D hD ↦ ?_
  let f : C → D := fun x ↦
    ⟨(hD.exists_dist_le (hC.subset x.2)).choose,
      (hD.exists_dist_le (hC.subset x.2)).choose_spec.1⟩
  have hf : ∀ x : C, dist (x : X) (f x : X) ≤ ρ :=
    fun x ↦ (hD.exists_dist_le (hC.subset x.2)).choose_spec.2
  simp only [← Set.toENat_cardinalMk]
  gcongr
  refine Cardinal.mk_le_of_injective (f := f) fun x y hxy ↦ Subtype.ext ?_
  by_contra hne
  have hpack : 2 * r ≤ dist (x : X) (y : X) := hC.dist_le x.2 y.2 hne
  have htri : dist (x : X) (y : X) ≤ 2 * ρ := by
    calc dist (x : X) (y : X)
        ≤ dist (x : X) (f x : X) + dist (f x : X) (y : X) := dist_triangle _ _ _
      _ = dist (x : X) (f x : X) + dist (y : X) (f y : X) := by
          rw [hxy]; simp only [add_right_inj]; exact dist_comm _ _
      _ ≤ ρ + ρ := add_le_add (hf x) (hf y)
      _ = 2 * ρ := by ring
  linarith

/-- On a totally bounded set `A`, `metricCoveringNumber r A < ⊤` for every `0 < r`. -/
theorem metricCoveringNumber_lt_top_of_totallyBounded {r : ℝ} (hr : 0 < r)
    {A : Set X} (hA : TotallyBounded A) : metricCoveringNumber r A < ⊤ := by
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : ε ≠ 0 := Subtype.coe_ne_coe.mp hr.ne'
  obtain ⟨N, hNA, hNfin, hNcov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε hA
  have hcov : IsMetricCovering r A N :=
    (isMetricCovering_coe_iff_isCover (ε := ε)).mpr ⟨hNA, hNcov⟩
  exact hcov.metricCoveringNumber_le_encard.trans_lt hNfin.encard_lt_top

/-- On a compact set `A`, `metricCoveringNumber r A < ⊤` for every `0 < r`. -/
theorem metricCoveringNumber_lt_top_of_isCompact {r : ℝ} (hr : 0 < r)
    {A : Set X} (hA : IsCompact A) : metricCoveringNumber r A < ⊤ :=
  metricCoveringNumber_lt_top_of_totallyBounded hr hA.totallyBounded

/-- On a totally bounded set `A`, `metricPackingNumber r A < ⊤` for every `0 < r`. -/
theorem metricPackingNumber_lt_top_of_totallyBounded {r : ℝ} (hr : 0 < r)
    {A : Set X} (hA : TotallyBounded A) : metricPackingNumber r A < ⊤ :=
  (metricPackingNumber_le_metricCoveringNumber_of_lt (half_pos hr).le (half_lt_self hr) A).trans_lt
    (metricCoveringNumber_lt_top_of_totallyBounded (half_pos hr) hA)

/-- On a compact set `A`, `metricPackingNumber r A < ⊤` for every `0 < r`. -/
theorem metricPackingNumber_lt_top_of_isCompact {r : ℝ} (hr : 0 < r)
    {A : Set X} (hA : IsCompact A) : metricPackingNumber r A < ⊤ :=
  metricPackingNumber_lt_top_of_totallyBounded hr hA.totallyBounded

/-- Whenever `A.Nonempty` and `metricPackingNumber r A ≠ ⊤` (`0 ≤ r`), there exists a finite
saturated `r`-packing `C ⊆ A` attaining `C.encard = metricPackingNumber r A` and forming a
`(2 * r)`-covering of `A`. -/
theorem exists_saturated_isMetricPacking_of_ne_top {r : ℝ} (hr : 0 ≤ r)
    {A : Set X} (hA : A.Nonempty) (htop : metricPackingNumber r A ≠ ⊤) :
    ∃ C : Set X, IsMetricPacking r A C ∧ C.Finite ∧
      IsMetricCovering (2 * r) A C ∧ C.encard = metricPackingNumber r A := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hne : Nonempty {C : Set X // IsMetricPacking r A C} :=
    ⟨⟨{a₀}, isMetricPacking_singleton_iff.mpr ha₀⟩⟩
  have h_exists := ENat.exists_eq_iSup_of_lt_top
    (f := fun C : {C : Set X // IsMetricPacking r A C} ↦ (C : Set X).encard)
  rw [iSup_subtype, ← metricPackingNumber_def] at h_exists
  obtain ⟨C, hC⟩ := h_exists htop.lt_top
  have hCfin : (C : Set X).Finite := Set.encard_lt_top_iff.mp (hC ▸ htop.lt_top)
  refine ⟨C, C.2, hCfin, ⟨C.2.subset, fun a ha ↦ ?_⟩, hC⟩
  by_contra! hfar
  have ha_notMem : a ∉ (C : Set X) := fun haC ↦ by
    have hlt := hfar a haC
    rw [dist_self] at hlt
    linarith
  have hins : IsMetricPacking r A (insert a (C : Set X)) := by
    refine ⟨Set.insert_subset ha C.2.subset, ?_⟩
    have : Std.Symm (fun x y : X ↦ 2 * r ≤ dist x y) :=
      ⟨fun _ _ h ↦ by rwa [dist_comm]⟩
    exact Set.pairwise_insert_of_symm.mpr ⟨C.2.pairwise, fun y hy _ ↦ (hfar y hy).le⟩
  have hle : (insert a (C : Set X)).encard ≤ (C : Set X).encard :=
    hC ▸ hins.encard_le_metricPackingNumber
  rw [Set.encard_insert_of_notMem ha_notMem] at hle
  have hlt_top_card : (C : Set X).encard ≠ ⊤ := hC ▸ htop
  exact absurd (ENat.add_one_le_iff hlt_top_card |>.mp hle) (lt_irrefl _)

/-- **Two-Radius Packing-Covering Duality**: for any `0 ≤ r` and `A : Set X`,
`metricCoveringNumber (2 * r) A ≤ metricPackingNumber r A`. -/
theorem packingCovering_duality_twoRadius {r : ℝ} (hr : 0 ≤ r) (A : Set X) :
    metricCoveringNumber (2 * r) A ≤ metricPackingNumber r A := by
  by_cases htop : metricPackingNumber r A = ⊤
  · simp [htop]
  rcases Set.eq_empty_or_nonempty A with rfl | hA
  · simp
  obtain ⟨C, _, _, hcov, hcard⟩ := exists_saturated_isMetricPacking_of_ne_top hr hA htop
  exact hcov.metricCoveringNumber_le_encard.trans_eq hcard

/-- **Two-Sided Packing-Covering Inequality**: for `0 < r`,
`metricCoveringNumber (2 * r) A ≤ metricPackingNumber r A ≤ metricCoveringNumber (r / 2) A`. -/
theorem metricPackingNumber_two_sided_bounds {r : ℝ} (hr : 0 < r) (A : Set X) :
    metricCoveringNumber (2 * r) A ≤ metricPackingNumber r A ∧
      metricPackingNumber r A ≤ metricCoveringNumber (r / 2) A :=
  ⟨packingCovering_duality_twoRadius hr.le A,
    metricPackingNumber_le_metricCoveringNumber_of_lt (half_pos hr).le (half_lt_self hr) A⟩

/-- Positive non-vacuity witness for `IsMetricPacking` on `ℝ`. -/
theorem exists_isMetricPacking_witness :
    ∃ (A C : Set ℝ), IsMetricPacking 1 A C ∧ 1 < C.encard := by
  refine ⟨Set.Icc (0 : ℝ) 4, {0, 2}, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num
  · have : Std.Symm (fun x y : ℝ ↦ 2 * (1 : ℝ) ≤ dist x y) :=
      ⟨fun _ _ h ↦ by rwa [dist_comm]⟩
    refine Set.pairwise_insert_of_symm.mpr ⟨Set.pairwise_singleton _ _, fun y hy _ ↦ ?_⟩
    rcases hy with rfl
    rw [Real.dist_eq]
    norm_num
  · rw [Set.encard_pair (by norm_num)]
    decide

/-- Negative non-tautology witness for `IsMetricPacking` on `ℝ`. -/
theorem exists_not_isMetricPacking_witness :
    ∃ (A C : Set ℝ), C ⊆ A ∧ ¬ IsMetricPacking 1 A C := by
  refine ⟨Set.Icc (0 : ℝ) 4, {0, 1}, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num
  · rintro ⟨_, hpair⟩
    have hd : 2 * (1 : ℝ) ≤ dist (0 : ℝ) 1 :=
      hpair (Set.mem_insert (0 : ℝ) {1})
        (Set.mem_insert_of_mem (0 : ℝ) (Set.mem_singleton (1 : ℝ))) (by norm_num)
    rw [Real.dist_eq] at hd
    norm_num at hd

/-- Positive non-vacuity witness for `IsMetricCovering` on `ℝ`. -/
theorem exists_isMetricCovering_witness :
    ∃ (A C : Set ℝ), A.Nonempty ∧ IsMetricCovering 1 A C := by
  refine ⟨Set.Icc (0 : ℝ) 2, {1}, ⟨1, by simp⟩, ?_, fun a ha ↦ ?_⟩
  · simp
  · refine ⟨1, Set.mem_singleton 1, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases ha with ⟨ha0, ha2⟩
    constructor <;> linarith

/-- Negative non-tautology witness for `IsMetricCovering` on `ℝ`. -/
theorem exists_not_isMetricCovering_witness :
    ∃ (A C : Set ℝ), C ⊆ A ∧ ¬ IsMetricCovering 1 A C := by
  refine ⟨Set.Icc (0 : ℝ) 4, {1}, by simp, fun ⟨_, hcov⟩ ↦ ?_⟩
  obtain ⟨x, hx, hdist⟩ := hcov (4 : ℝ) (by simp)
  rcases hx with rfl
  rw [Real.dist_eq] at hdist
  norm_num at hdist

end MetricPackingCovering

/-! ### 2. Gilbert–Varshamov Greedy Packing & Minkowski `2^(-d)` Lower Density Bound -/

section GilbertVarshamovMinkowski

/-- **Gilbert–Varshamov Measure-Theoretic Greedy Packing Bound**: in a pseudo-metric measure space
`(X, μ)`, if every `(2 * r)`-closed ball centered in `A` has measure at most `V` (`0 < V < ∞`),
then `μ A / V ≤ metricPackingNumber r A`. -/
theorem gilbertVarshamov_greedy_packing_ge {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {r : ℝ} (_hr : 0 ≤ r) {A : Set X} {V : ℝ≥0∞}
    (hV : ∀ x ∈ A, μ (Metric.closedBall x (2 * r)) ≤ V) (hV0 : V ≠ 0) (hVt : V ≠ ⊤) :
    μ A / V ≤ metricPackingNumber r A := by
  by_cases htop : metricPackingNumber r A = ⊤
  · rw [htop]
    exact le_top
  rcases Set.eq_empty_or_nonempty A with rfl | hA
  · simp
  obtain ⟨C, hCpack, hCfin, hCcov, hCcard⟩ :=
    exists_saturated_isMetricPacking_of_ne_top _hr hA htop
  have hcover_union : A ⊆ ⋃ x ∈ C, Metric.closedBall x (2 * r) := hCcov.subset_iUnion_closedBall
  have hmeas_union : μ A ≤ ∑ x ∈ hCfin.toFinset, μ (Metric.closedBall x (2 * r)) := by
    calc μ A ≤ μ (⋃ x ∈ C, Metric.closedBall x (2 * r)) := measure_mono hcover_union
      _ = μ (⋃ x ∈ hCfin.toFinset, Metric.closedBall x (2 * r)) := by
          simp_rw [hCfin.mem_toFinset]
      _ ≤ ∑ x ∈ hCfin.toFinset, μ (Metric.closedBall x (2 * r)) :=
          measure_biUnion_finset_le _ _
  have hsum_le : (∑ x ∈ hCfin.toFinset, μ (Metric.closedBall x (2 * r))) ≤ C.encard * V := by
    have hpt : ∀ x ∈ hCfin.toFinset, μ (Metric.closedBall x (2 * r)) ≤ V := fun x hx ↦
      hV x (hCpack.subset (hCfin.mem_toFinset.mp hx))
    calc (∑ x ∈ hCfin.toFinset, μ (Metric.closedBall x (2 * r)))
        ≤ ∑ _x ∈ hCfin.toFinset, V := Finset.sum_le_sum hpt
      _ = ((hCfin.toFinset.card : ℕ∞) : ℝ≥0∞) * V := by
          rw [Finset.sum_const, nsmul_eq_mul, ENat.toENNReal_coe]
      _ = C.encard * V := by
          rw [← hCfin.encard_eq_coe_toFinset_card]
  have hle_mul : μ A ≤ (metricPackingNumber r A : ℝ≥0∞) * V := by
    simpa [hCcard] using hmeas_union.trans hsum_le
  exact (ENNReal.div_le_iff_le_mul (Or.inl hV0) (Or.inl hVt)).mpr hle_mul

/-- **Finite-Set Gilbert–Varshamov Counting Bound**: if `A : Finset X` has every `(2 * r)`-ball
intersection of cardinality at most `V`, then `(A.card : ℝ≥0∞) / V ≤ metricPackingNumber r A`. -/
theorem gilbertVarshamov_finset_card_ge {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} (hr : 0 ≤ r) (A : Finset X) {V : ℕ}
    (hV : ∀ x ∈ A, (let _ := Classical.propDecidable; (A.filter fun a ↦ dist a x ≤ 2 * r).card) ≤ V)
    (hV0 : 0 < V) :
    ((A.card : ℝ≥0∞) / (V : ℝ≥0∞)) ≤ metricPackingNumber r (A : Set X) := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let μ : Measure X := Measure.count.restrict (A : Set X)
  have hμV : ∀ x ∈ (A : Set X), μ (Metric.closedBall x (2 * r)) ≤ (V : ℝ≥0∞) := by
    intro x hx
    have hinter : Metric.closedBall x (2 * r) ∩ (A : Set X) =
        ((A.filter fun a ↦ dist a x ≤ 2 * r) : Set X) := by
      ext a
      simp [Metric.mem_closedBall, and_comm]
    rw [Measure.restrict_apply (by trivial), hinter, Measure.count_apply_finset]
    exact_mod_cast hV x (Finset.mem_coe.mp hx)
  have hμA : μ (A : Set X) = (A.card : ℝ≥0∞) := by
    rw [Measure.restrict_apply_self, Measure.count_apply_finset]
  have hgv := gilbertVarshamov_greedy_packing_ge μ hr hμV (Nat.cast_ne_zero.mpr hV0.ne')
    (ENNReal.natCast_ne_top V)
  rwa [hμA] at hgv

/-- **Euclidean Minkowski `2 ^ (-d)` Lower Density Bound**: for any `d : ℕ`, `0 < r`, and
bounded set `A : Set (EuclideanSpace ℝ (Fin d))`, the maximal `r`-packing in `A` covers at least a
`2 ^ (-d)` fraction of `volume.real A`. -/
theorem minkowski_two_pow_neg_lower_density_bound {d : ℕ} {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    (2 : ℝ)⁻¹ ^ d * MeasureTheory.volume.real A ≤
      (metricPackingNumber r A : ℝ≥0∞).toReal *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hP_lt_top : metricPackingNumber r A < ⊤ :=
    metricPackingNumber_lt_top_of_totallyBounded hr
      (hA.isCompact_closure.totallyBounded.subset subset_closure)
  let V : ℝ≥0∞ := MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r))
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      MeasureTheory.volume (Metric.closedBall x (2 * r)) = V := fun x ↦
    MeasureTheory.Measure.addHaar_closedBall_center MeasureTheory.volume x (2 * r)
  have hV_pos : 0 < V :=
    Metric.measure_closedBall_pos MeasureTheory.volume 0 (by positivity)
  have hV_lt_top : V < ⊤ := MeasureTheory.measure_closedBall_lt_top
  have hgv : MeasureTheory.volume A / V ≤ metricPackingNumber r A :=
    gilbertVarshamov_greedy_packing_ge MeasureTheory.volume hr.le (fun x _ ↦ (hV_eq x).le)
      hV_pos.ne' hV_lt_top.ne
  have hP_enn : (metricPackingNumber r A : ℝ≥0∞) ≠ ⊤ :=
    (ENat.toENNReal_lt_top.mpr hP_lt_top).ne
  have hreal_gv :
      MeasureTheory.volume.real A / V.toReal ≤ (metricPackingNumber r A : ℝ≥0∞).toReal := by
    have h1 := ENNReal.toReal_mono hP_enn hgv
    rwa [ENNReal.toReal_div] at h1
  have hV_real_pos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
  have hV_real_eq :
      V.toReal = (2 : ℝ) ^ d *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
    have hV_eq1 : V = ENNReal.ofReal ((2 : ℝ) ^ d * r ^ d) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      dsimp only [V]
      rw [MeasureTheory.Measure.addHaar_closedBall MeasureTheory.volume
        (0 : EuclideanSpace ℝ (Fin d)) (by positivity : 0 ≤ 2 * r),
        finrank_euclideanSpace_fin, mul_pow]
    have hball_eq1 :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
          ENNReal.ofReal (r ^ d) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
        (0 : EuclideanSpace ℝ (Fin d)) hr, finrank_euclideanSpace_fin]
    rw [MeasureTheory.measureReal_def, hV_eq1, hball_eq1, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_assoc]
  have hmul : MeasureTheory.volume.real A ≤ (metricPackingNumber r A : ℝ≥0∞).toReal * V.toReal :=
    (div_le_iff₀ hV_real_pos).mp hreal_gv
  rw [hV_real_eq] at hmul
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀' h2d_pos]
  linarith

/-- **Ball-Contained Minkowski Packing Density Bound**: for `0 < r < R`, there exists a finite
`r`-packing `C` whose radius-`r` open balls all lie inside `Metric.ball 0 R` and satisfy
`((R - r) / (2 * R)) ^ d * volume.real (ball 0 R) ≤ C.card * volume.real (ball 0 r)`. -/
theorem exists_ball_contained_packing_minkowski_density {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hRr : r < R) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      IsMetricPacking r (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - r)) (C : Set _) ∧
      (∀ x ∈ C, Metric.ball x r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
      ((R - r) / (2 * R)) ^ d *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
        (C.card : ℝ) *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R - r)
  have hRr_pos : 0 < R - r := sub_pos.mpr hRr
  have hA_ne : A.Nonempty := ⟨0, Metric.mem_ball_self hRr_pos⟩
  have hA_bdd : Bornology.IsBounded A := Metric.isBounded_ball
  have hP_lt_top : metricPackingNumber r A < ⊤ :=
    metricPackingNumber_lt_top_of_totallyBounded hr
      (hA_bdd.isCompact_closure.totallyBounded.subset subset_closure)
  obtain ⟨Cset, hCpack, hCfin, _, hCcard⟩ :=
    exists_saturated_isMetricPacking_of_ne_top hr.le hA_ne hP_lt_top.ne
  let C : Finset (EuclideanSpace ℝ (Fin d)) := hCfin.toFinset
  have hCcoe : (C : Set (EuclideanSpace ℝ (Fin d))) = Cset := hCfin.coe_toFinset
  have hCcard_real : (C.card : ℝ) = (metricPackingNumber r A : ℝ≥0∞).toReal := by
    have h1 : (C.card : ℕ∞) = metricPackingNumber r A := by
      rw [← hCcard, ← Set.encard_coe_eq_coe_finsetCard C, hCcoe]
    have h2 : ((C.card : ℕ∞) : ℝ≥0∞) = (metricPackingNumber r A : ℝ≥0∞) := congrArg _ h1
    rw [ENat.toENNReal_coe] at h2
    simpa [ENNReal.toReal_natCast] using congrArg ENNReal.toReal h2
  refine ⟨C, by rwa [hCcoe], ?_, ?_⟩
  · intro x hx y hy
    have hxA : dist x 0 < R - r := Metric.mem_ball.mp (hCpack.subset (hCfin.mem_toFinset.mp hx))
    rw [Metric.mem_ball] at hy ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < r + (R - r) := add_lt_add hy hxA
      _ = R := by ring
  · have hmk := minkowski_two_pow_neg_lower_density_bound hr hA_bdd
    rw [← hCcard_real] at hmk
    have hvol_ratio :
        MeasureTheory.volume.real A = ((R - r) / R) ^ d *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
      have hR_pos : 0 < R := hr.trans hRr
      simp only [A, MeasureTheory.measureReal_def,
        MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
          (0 : EuclideanSpace ℝ (Fin d)) hRr_pos,
        MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
          (0 : EuclideanSpace ℝ (Fin d)) hR_pos,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (R - r) ^ d),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ R ^ d),
        div_pow]
      have hR_pow_ne : R ^ d ≠ 0 := pow_ne_zero d hR_pos.ne'
      field_simp [hR_pow_ne]
    rw [hvol_ratio] at hmk
    have hpow : ((R - r) / (2 * R)) ^ d = (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d := by
      rw [← mul_pow]
      congr 1
      ring
    rwa [hpow, mul_assoc]

end GilbertVarshamovMinkowski

/-! ### 3. Blichfeldt's Mass-Transport Overlap & `(d + 2) * 2 ^ (-(d + 2) / 2)` Upper Bound -/

section BlichfeldtUpperBound

/-- Blichfeldt's parabolic overlap weight `w_R(v) = max 0 (1 - ‖v‖ ^ 2 / R ^ 2)`. -/
noncomputable def blichfeldtWeight {E : Type*} [NormedAddCommGroup E] (R : ℝ) (v : E) : ℝ :=
  max 0 (1 - ‖v‖ ^ 2 / R ^ 2)

/-- Definitional unfolding of `blichfeldtWeight`. -/
theorem blichfeldtWeight_def {E : Type*} [NormedAddCommGroup E] (R : ℝ) (v : E) :
    blichfeldtWeight R v = max 0 (1 - ‖v‖ ^ 2 / R ^ 2) := by rfl

/-- `blichfeldtWeight R v` is always nonnegative. -/
theorem blichfeldtWeight_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (v : E) :
    0 ≤ blichfeldtWeight R v := le_max_left 0 _

/-- At the origin, `blichfeldtWeight R 0 = 1`. -/
@[simp]
theorem blichfeldtWeight_zero {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    blichfeldtWeight R (0 : E) = 1 := by
  simp [blichfeldtWeight_def]

/-- `blichfeldtWeight R v = 0` outside the open ball `Metric.ball 0 R` when `0 < R`. -/
theorem blichfeldtWeight_eq_zero_of_notMem_ball {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 < R) {v : E} (hv : v ∉ Metric.ball (0 : E) R) :
    blichfeldtWeight R v = 0 := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hv
  rw [blichfeldtWeight_def, max_eq_left_iff, sub_nonpos, one_le_div (sq_pos_of_pos hR)]
  exact pow_le_pow_left₀ hR.le hv 2

/-- `blichfeldtWeight R` is supported in the closed ball `Metric.closedBall 0 R` for `0 < R`. -/
theorem hasCompactSupport_blichfeldtWeight {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (blichfeldtWeight R : E → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
  intro v hv
  by_contra hnot
  exact hv (blichfeldtWeight_eq_zero_of_notMem_ball hR
    fun hb ↦ hnot (Metric.ball_subset_closedBall hb))

/-- `blichfeldtWeight R` is continuous on any `NormedAddCommGroup`. -/
theorem continuous_blichfeldtWeight {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    Continuous (blichfeldtWeight R : E → ℝ) := by
  unfold blichfeldtWeight
  exact continuous_const.max (continuous_const.sub ((continuous_norm.pow 2).div_const (R ^ 2)))

private theorem double_sum_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} (S : Finset α) (u : α → E) :
    (∑ g ∈ S, ∑ h ∈ S, ‖u g - u h‖ ^ 2) =
      2 * (S.card : ℝ) * (∑ g ∈ S, ‖u g‖ ^ 2) - 2 * ‖∑ g ∈ S, u g‖ ^ 2 := by
  have hexp : ∀ g h : α, ‖u g - u h‖ ^ 2 = ‖u g‖ ^ 2 - 2 * ⟪u g, u h⟫ + ‖u h‖ ^ 2 :=
    fun g h ↦ norm_sub_sq_real (u g) (u h)
  simp_rw [hexp, sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hinner : (∑ g ∈ S, ∑ h ∈ S, ⟪u g, u h⟫) = ‖∑ g ∈ S, u g‖ ^ 2 := by
    simp_rw [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [hinner]
  ring

/-- **Blichfeldt Pointwise Overlap Bound**: in any real inner product space `E`, if `0 < r` and
`C : Finset E` has pairwise distances at least `2 * r`, then for every `z : E`,
`∑ x ∈ C, blichfeldtWeight (√2 * r) (z - x) ≤ 1`. -/
theorem sum_blichfeldtWeight_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (C : Finset E)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * r ≤ dist x y) (z : E) :
    ∑ x ∈ C, blichfeldtWeight (Real.sqrt 2 * r) (z - x) ≤ 1 := by
  classical
  let R : ℝ := Real.sqrt 2 * r
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = 2 * r ^ 2 := by simp [R, mul_pow, Real.sq_sqrt zero_le_two]
  let S : Finset E := C.filter fun x ↦ ‖z - x‖ < R
  have hsum_eq :
      ∑ x ∈ C, blichfeldtWeight R (z - x) = ∑ x ∈ S, (1 - ‖z - x‖ ^ 2 / R ^ 2) := by
    have h1 : ∑ x ∈ C, blichfeldtWeight R (z - x) = ∑ x ∈ S, blichfeldtWeight R (z - x) := by
      refine (Finset.sum_subset (Finset.filter_subset _ C) fun x hxC hxS ↦ ?_).symm
      have hge : R ≤ ‖z - x‖ := by simpa [S, hxC] using hxS
      exact blichfeldtWeight_eq_zero_of_notMem_ball hR_pos
        (by rwa [Metric.mem_ball, dist_zero_right, not_lt])
    rw [h1]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : ‖z - x‖ < R := (Finset.mem_filter.mp hx).2
    rw [blichfeldtWeight_def, max_eq_right]
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hR_pos)]
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  rw [hsum_eq]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simp [hS_empty]
  let m : ℕ := S.card
  have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hS_ne
  have hmR_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let u : E → E := fun x ↦ z - x
  have hoff_ge : (m : ℝ) * ((m : ℝ) - 1) * (4 * r ^ 2) ≤
      ∑ x ∈ S, ∑ y ∈ S, ‖u x - u y‖ ^ 2 := by
    have hinner : ∀ x ∈ S, ((m : ℝ) - 1) * (4 * r ^ 2) ≤ ∑ y ∈ S, ‖u x - u y‖ ^ 2 := by
      intro x hx
      rw [← Finset.add_sum_erase S (fun y ↦ ‖u x - u y‖ ^ 2) hx]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      have hcard : ((S.erase x).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hx, Nat.cast_sub hm_pos, Nat.cast_one]
      calc ((m : ℝ) - 1) * (4 * r ^ 2)
          = ∑ _y ∈ S.erase x, (4 * r ^ 2) := by simp [hcard]
        _ ≤ ∑ y ∈ S.erase x, ‖u x - u y‖ ^ 2 := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              have hxy_ne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
              have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
              have hyC : y ∈ C := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
              have hdist : 2 * r ≤ dist x y := hC x hxC y hyC hxy_ne
              have hnorm_eq : ‖u x - u y‖ = dist x y := by
                have hsub : u x - u y = y - x := by simp [u]
                rw [hsub, dist_comm, dist_eq_norm]
              rw [hnorm_eq]
              nlinarith [pow_le_pow_left₀ (by positivity) hdist 2]
    calc (m : ℝ) * ((m : ℝ) - 1) * (4 * r ^ 2)
        = ∑ _x ∈ S, ((m : ℝ) - 1) * (4 * r ^ 2) := by simp [m, mul_assoc]
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, ‖u x - u y‖ ^ 2 := Finset.sum_le_sum hinner
  have hupper : (∑ x ∈ S, ∑ y ∈ S, ‖u x - u y‖ ^ 2) ≤ 2 * (m : ℝ) * ∑ x ∈ S, ‖u x‖ ^ 2 := by
    rw [double_sum_norm_sub_sq S u]
    linarith [sq_nonneg ‖∑ x ∈ S, u x‖]
  have hcomb : (m : ℝ) * ((m : ℝ) - 1) * (2 * R ^ 2) ≤
      2 * (m : ℝ) * ∑ x ∈ S, ‖u x‖ ^ 2 := by
    have h4 : 4 * r ^ 2 = 2 * R ^ 2 := by rw [hR_sq]; ring
    exact (h4 ▸ hoff_ge).trans hupper
  have hdiv : (m : ℝ) - 1 ≤ (∑ x ∈ S, ‖u x‖ ^ 2) / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
    nlinarith
  calc ∑ x ∈ S, (1 - ‖u x‖ ^ 2 / R ^ 2)
      = (m : ℝ) - (∑ x ∈ S, ‖u x‖ ^ 2) / R ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_div]
    _ ≤ 1 := by linarith

/-- **Layercake Integral of `blichfeldtWeight`**: on `EuclideanSpace ℝ (Fin d)` for `0 < R`,
`∫ z, blichfeldtWeight R z = (2 / (d + 2)) * volume.real (ball 0 R)`. -/
theorem integral_blichfeldtWeight_eq {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ∫ z : EuclideanSpace ℝ (Fin d), blichfeldtWeight R z =
      (2 / ((d : ℝ) + 2)) *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hint : Integrable (blichfeldtWeight R : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (continuous_blichfeldtWeight R).integrable_of_hasCompactSupport
      (hasCompactSupport_blichfeldtWeight hR)
  have hnn : 0 ≤ᵐ[volume] (blichfeldtWeight R : EuclideanSpace ℝ (Fin d) → ℝ) :=
    ae_of_all _ fun z ↦ blichfeldtWeight_nonneg R z
  have hbdd : (blichfeldtWeight R : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ (1 : ℝ) :=
    ae_of_all _ fun z ↦ by
      rw [blichfeldtWeight_def]
      exact max_le zero_le_one (sub_le_self 1 (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [hint.integral_eq_integral_Ioc_meas_le hnn hbdd]
  let V_ball : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hlevel : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      MeasureTheory.volume.real
          {z : EuclideanSpace ℝ (Fin d) | t ≤ blichfeldtWeight R z} =
        (1 - t) ^ ((d : ℝ) / 2) * V_ball := by
    intro t ⟨ht0, ht1⟩
    let ρ : ℝ := Real.sqrt (1 - t) * R
    have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) hR.le
    have hset : {z : EuclideanSpace ℝ (Fin d) | t ≤ blichfeldtWeight R z} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      ext z
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, blichfeldtWeight_def]
      have hmax : t ≤ max 0 (1 - ‖z‖ ^ 2 / R ^ 2) ↔ t ≤ 1 - ‖z‖ ^ 2 / R ^ 2 :=
        ⟨fun h ↦ h.trans_eq (max_eq_right (ht0.le.trans (by
          rcases max_choice 0 (1 - ‖z‖ ^ 2 / R ^ 2) with h0 | h1 <;> linarith))),
         fun h ↦ h.trans (le_max_right _ _)⟩
      rw [hmax, le_sub_comm, div_le_iff₀ (sq_pos_of_pos hR)]
      have hρ_sq : ρ ^ 2 = (1 - t) * R ^ 2 := by
        simp only [ρ, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1)]
      rw [← hρ_sq]
      exact ⟨fun h ↦ nonneg_le_nonneg_of_sq_le_sq hρ_nn (by simpa only [sq] using h),
        fun h ↦ pow_le_pow_left₀ (norm_nonneg z) h 2⟩
    rw [hset, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.addHaar_closedBall MeasureTheory.volume
        (0 : EuclideanSpace ℝ (Fin d)) hρ_nn,
      finrank_euclideanSpace_fin]
    dsimp only [V_ball]
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
        (0 : EuclideanSpace ℝ (Fin d)) hR,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ_nn d),
      ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    have hpow_eq : ρ ^ d = (1 - t) ^ ((d : ℝ) / 2) * R ^ d := by
      simp only [ρ, mul_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((1 - t) ^ (1 / 2 : ℝ)) d,
        ← Real.rpow_mul (sub_nonneg.mpr ht1), one_div_mul_eq_div]
    rw [hpow_eq, mul_assoc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hlevel,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ ((d : ℝ) / 2)) 1]
  simp only [sub_self, sub_zero]
  have hp : -1 < (d : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hp1 : (d : ℝ) / 2 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow hp1, sub_zero]
  have hcoeff : 1 / ((d : ℝ) / 2 + 1) = 2 / ((d : ℝ) + 2) := by field_simp [hp1]
  rw [hcoeff]

private theorem volume_real_ball_sqrt_two_mul (d : ℕ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 * r)) =
      (2 : ℝ) ^ ((d : ℝ) / 2) *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hR_pos : 0 < Real.sqrt 2 * r := by positivity
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
      (0 : EuclideanSpace ℝ (Fin d)) hR_pos,
    MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
      (0 : EuclideanSpace ℝ (Fin d)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt 2 * r) ^ d),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ d)]
  have hsqrt_pow : (Real.sqrt 2 * r) ^ d = (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ d := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  rw [hsqrt_pow, mul_assoc]

private theorem blichfeldt_density_algebra (d : ℕ) {A Ω : ℝ} (hΩ : 0 < Ω)
    (h : A * ((2 / ((d : ℝ) + 2)) * ((2 : ℝ) ^ ((d : ℝ) / 2))) ≤ Ω) :
    A / Ω ≤ ((d : ℝ) + 2) * (2 : ℝ) ^ (-(((d : ℝ) + 2) / 2)) := by
  have hpos_d2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hpos_2d : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hdiv : A / Ω ≤ ((d : ℝ) + 2) / (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) := by
    rw [div_le_iff₀ hΩ]
    calc A = (((d : ℝ) + 2) / (2 * (2 : ℝ) ^ ((d : ℝ) / 2))) *
          (A * ((2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2))) := by
            field_simp [hpos_d2.ne', hpos_2d.ne']
      _ ≤ (((d : ℝ) + 2) / (2 * (2 : ℝ) ^ ((d : ℝ) / 2))) * Ω :=
            mul_le_mul_of_nonneg_left h (by positivity)
  refine hdiv.trans_eq ?_
  have hrpow : (2 * (2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ = (2 : ℝ) ^ (-(((d : ℝ) + 2) / 2)) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ (1 + (d : ℝ) / 2) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [h2, ← Real.rpow_neg zero_le_two]
    congr 2
    ring
  rw [div_eq_mul_inv, hrpow]

/-- **Blichfeldt's Bounded-Domain Overlap Density Upper Bound**: if `C` is a finite `r`-packing
in `ℝ^d` (`0 < r`) whose `(√2 * r)`-balls all lie in a measurable set `Ω` of finite positive
volume, then `C.card * volume.real (ball 0 r) / volume.real Ω ≤ (d + 2) * 2 ^ (-(d + 2) / 2)`. -/
theorem blichfeldt_overlap_density_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (C : Finset (EuclideanSpace ℝ (Fin d)))
    (hC : IsMetricPacking r Set.univ (C : Set (EuclideanSpace ℝ (Fin d))))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    (hΩpos : 0 < MeasureTheory.volume.real Ω) (hΩfin : MeasureTheory.volume Ω < ⊤)
    (hsub : ∀ x ∈ C, Metric.ball x (Real.sqrt 2 * r) ⊆ Ω) :
    (C.card : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) /
        MeasureTheory.volume.real Ω ≤
      ((d : ℝ) + 2) * (2 : ℝ) ^ (-(((d : ℝ) + 2) / 2)) := by
  let R : ℝ := Real.sqrt 2 * r
  have hR_pos : 0 < R := by positivity
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x z ↦ blichfeldtWeight R (z - x)
  have hf_int : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (f x) volume := fun x ↦
    ((continuous_blichfeldtWeight R).comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) fun z hz ↦ by
        by_contra hnot
        have hnot_ball : z - x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun hb ↦ by
          apply hnot
          rw [Metric.mem_ball, dist_zero_right] at hb
          exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hb.le)
        exact hz (blichfeldtWeight_eq_zero_of_notMem_ball hR_pos hnot_ball))
  have hsum_eq_card :
      ∫ z : EuclideanSpace ℝ (Fin d), ∑ x ∈ C, f x z =
        (C.card : ℝ) * ((2 / ((d : ℝ) + 2)) *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    rw [MeasureTheory.integral_finsetSum C fun x _ ↦ hf_int x]
    have heach : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ z : EuclideanSpace ℝ (Fin d), f x z =
          (2 / ((d : ℝ) + 2)) *
            MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := fun x ↦ by
      change ∫ z : EuclideanSpace ℝ (Fin d), blichfeldtWeight R (z - x) = _
      rw [← integral_blichfeldtWeight_eq hR_pos]
      simpa [sub_eq_add_neg] using
        MeasureTheory.integral_add_right_eq_self (blichfeldtWeight R) (-x)
    simp [heach]
  have hle_ind : (fun z ↦ ∑ x ∈ C, f x z) ≤ᵐ[volume] Set.indicator Ω (fun _ ↦ (1 : ℝ)) := by
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz]
      exact sum_blichfeldtWeight_le_one hr C
        (fun x hx y hy hxy ↦ hC.dist_le (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy) z
    · rw [Set.indicator_of_notMem hz]
      refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ ?_)
      have hnot_ball : z - x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun hb ↦ by
        apply hz
        refine hsub x hx ?_
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [Metric.mem_ball, dist_zero_right] using hb
      exact blichfeldtWeight_eq_zero_of_notMem_ball hR_pos hnot_ball
  have hint_le : ∫ z : EuclideanSpace ℝ (Fin d), ∑ x ∈ C, f x z ≤
      MeasureTheory.volume.real Ω := by
    have hind_int : Integrable (Set.indicator Ω (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := hΩfin.ne)).integrable_indicator hΩm
    have h1 := MeasureTheory.integral_mono_of_nonneg
      (ae_of_all _ fun z ↦ Finset.sum_nonneg fun x _ ↦ blichfeldtWeight_nonneg R (z - x))
      hind_int hle_ind
    simpa [MeasureTheory.integral_indicator hΩm, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one] using h1
  rw [hsum_eq_card, volume_real_ball_sqrt_two_mul d hr] at hint_le
  refine blichfeldt_density_algebra d hΩpos ?_
  linarith

/-- **Blichfeldt's Euclidean Lattice Packing Density Bound**: for every dimension `d : ℕ`,
`EuclideanGeometry.latticePackingDensity d ≤ (d + 2) * 2 ^ (-(d + 2) / 2)`. -/
theorem latticePackingDensity_le_blichfeldt (d : ℕ) :
    EuclideanGeometry.latticePackingDensity d ≤
      ((d : ℝ) + 2) * (2 : ℝ) ^ (-(((d : ℝ) + 2) / 2)) := by
  rw [EuclideanGeometry.latticePackingDensity_def]
  refine Real.sSup_le (fun ρ hρ ↦ ?_) (by positivity)
  rcases hρ with ⟨v, hv, rfl⟩
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin d)) :=
    (Submodule.span ℤ (Set.range v)).toAddSubgroup
  have : Countable Λ := inferInstanceAs (Countable (Submodule.span ℤ (Set.range v)))
  let F : Set (EuclideanSpace ℝ (Fin d)) := ZSpan.fundamentalDomain v
  have hF : MeasureTheory.IsAddFundamentalDomain Λ F MeasureTheory.volume :=
    EuclideanGeometry.isAddFundamentalDomain_zspan v
  let R : ℝ := Real.sqrt 2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr zero_lt_two
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (blichfeldtWeight R z)
  have hw_meas : Measurable w := (continuous_blichfeldtWeight R).measurable.ennreal_ofReal
  have hw_sum : ∀ z : EuclideanSpace ℝ (Fin d), ∑' g : Λ, w (g +ᵥ z) ≤ 1 := by
    intro z
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun S ↦ ?_
    have hnn : ∀ g ∈ S, 0 ≤ blichfeldtWeight R ((g : EuclideanSpace ℝ (Fin d)) +ᵥ z) :=
      fun g _ ↦ blichfeldtWeight_nonneg R _
    change ∑ g ∈ S, ENNReal.ofReal (blichfeldtWeight R ((g : EuclideanSpace ℝ (Fin d)) +ᵥ z)) ≤ 1
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    let Simg : Finset (EuclideanSpace ℝ (Fin d)) :=
      S.image (fun g : Λ ↦ -(g : EuclideanSpace ℝ (Fin d)))
    have hsum_img :
        ∑ g ∈ S, blichfeldtWeight R ((g : EuclideanSpace ℝ (Fin d)) +ᵥ z) =
          ∑ x ∈ Simg, blichfeldtWeight (Real.sqrt 2 * 1) (z - x) := by
      have hinj : Set.InjOn (fun g : Λ ↦ -(g : EuclideanSpace ℝ (Fin d))) (S : Set Λ) :=
        fun g₁ _ g₂ _ h ↦ Subtype.ext (neg_inj.mp h)
      rw [Finset.sum_image (fun g₁ hg₁ g₂ hg₂ h ↦ hinj hg₁ hg₂ h)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp [R, vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [hsum_img]
    refine sum_blichfeldtWeight_le_one zero_lt_one Simg (fun x hx y hy hxy ↦ ?_) z
    rcases Finset.mem_image.mp hx with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨g₂, _, rfl⟩
    simpa using hv.dist_le (Submodule.neg_mem _ g₁.2) (Submodule.neg_mem _ g₂.2) hxy
  have hlint_le : (∫⁻ z, w z ∂MeasureTheory.volume) ≤ MeasureTheory.volume F := by
    calc ∫⁻ z, w z ∂MeasureTheory.volume
        = ∑' g : Λ, ∫⁻ z in F, w (g +ᵥ z) ∂MeasureTheory.volume := hF.lintegral_eq_tsum'' w
      _ = ∫⁻ z in F, (∑' g : Λ, w (g +ᵥ z)) ∂MeasureTheory.volume :=
          (lintegral_tsum fun g ↦ (hw_meas.comp (measurable_const_vadd g)).aemeasurable).symm
      _ ≤ ∫⁻ _z in F, 1 ∂MeasureTheory.volume := lintegral_mono hw_sum
      _ = MeasureTheory.volume F := by simp
  have hint_w :
      ∫⁻ z, w z ∂MeasureTheory.volume =
        ENNReal.ofReal ((2 / ((d : ℝ) + 2)) *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    have hint_real : Integrable (blichfeldtWeight R : EuclideanSpace ℝ (Fin d) → ℝ)
        MeasureTheory.volume :=
      (continuous_blichfeldtWeight R).integrable_of_hasCompactSupport
        (hasCompactSupport_blichfeldtWeight hR_pos)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real
        (ae_of_all _ fun z ↦ blichfeldtWeight_nonneg R z), integral_blichfeldtWeight_eq hR_pos]
  have hF_fin : MeasureTheory.volume F < ⊤ :=
    EuclideanGeometry.volume_lt_top_zspan_fundamentalDomain v
  have hF_pos : 0 < MeasureTheory.volume.real F :=
    ENNReal.toReal_pos (EuclideanGeometry.volume_pos_zspan_fundamentalDomain v).ne' hF_fin.ne
  have hF_eq : MeasureTheory.volume F = ENNReal.ofReal (MeasureTheory.volume.real F) :=
    (ENNReal.ofReal_toReal hF_fin.ne).symm
  rw [hint_w, hF_eq, ENNReal.ofReal_le_ofReal_iff hF_pos.le] at hlint_le
  have hvol_R := volume_real_ball_sqrt_two_mul d zero_lt_one
  rw [mul_one] at hvol_R
  rw [hvol_R] at hlint_le
  refine blichfeldt_density_algebra d hF_pos ?_
  linarith

end BlichfeldtUpperBound

/-! ### 4. Cohn–Elkies Periodic Fourier LP Bound & Delsarte Positive-Definite Kernel LP Bound -/

section CohnElkiesPeriodicAndDelsarte

/-- A finite set of translates `T : Finset E` modulo a `ℤ`-submodule `L` forms a periodic
`r`-packing if distinct lattice-shifted pairs `(t₁ + ℓ₁)` and `(t₂ + ℓ₂)` have distance at least
`2 * r`. -/
def IsPeriodicPacking {E : Type*} [SeminormedAddCommGroup E] (L : Submodule ℤ E)
    (T : Finset E) (r : ℝ) : Prop :=
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ ℓ ∈ L, (t₁ = t₂ → ℓ ≠ 0) → 2 * r ≤ ‖t₁ - t₂ + ℓ‖

/-- Definitional unfolding of `IsPeriodicPacking`. -/
theorem isPeriodicPacking_def {E : Type*} [SeminormedAddCommGroup E] (L : Submodule ℤ E)
    (T : Finset E) (r : ℝ) :
    IsPeriodicPacking L T r =
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ ℓ ∈ L, (t₁ = t₂ → ℓ ≠ 0) → 2 * r ≤ ‖t₁ - t₂ + ℓ‖) := by rfl

/-- Characterization of `IsPeriodicPacking`. -/
@[simp, grind =]
theorem isPeriodicPacking_iff {E : Type*} [SeminormedAddCommGroup E] {L : Submodule ℤ E}
    {T : Finset E} {r : ℝ} :
    IsPeriodicPacking L T r ↔
      ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ ℓ ∈ L, (t₁ = t₂ → ℓ ≠ 0) → 2 * r ≤ ‖t₁ - t₂ + ℓ‖ := by rfl

/-- For a singleton translate `T = {0}`, `IsPeriodicPacking L {0} r` holds if and only if every
nonzero lattice vector has norm at least `2 * r`. -/
theorem isPeriodicPacking_singleton_zero_iff {E : Type*} [SeminormedAddCommGroup E]
    {L : Submodule ℤ E} {r : ℝ} :
    IsPeriodicPacking L {0} r ↔ ∀ ℓ ∈ L, ℓ ≠ 0 → 2 * r ≤ ‖ℓ‖ := by
  simp only [isPeriodicPacking_iff, Finset.mem_singleton]
  constructor
  · intro h ℓ hℓ hℓ0
    simpa using h 0 rfl 0 rfl ℓ hℓ (fun _ ↦ hℓ0)
  · intro h t₁ ht₁ t₂ ht₂ ℓ hℓ hne
    subst ht₁; subst ht₂
    simpa using h ℓ hℓ (hne rfl)

/-- Non-vacuity witness for `IsPeriodicPacking`: in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), the
standard integer lattice `ℤ^d` with `T = {0}` is a periodic `(1 / 2)`-packing. -/
theorem exists_isPeriodicPacking_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (T : Finset (EuclideanSpace ℝ (Fin d))), T.Nonempty ∧ IsPeriodicPacking L T (1 / 2) := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range o.toBasis)
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hunit : ZLattice.IsUnitMinNorm L := by
    dsimp only [L]
    rw [o.coe_toBasis]
    exact ZLattice.isUnitMinNorm_span_orthonormalBasis o
  refine ⟨L, inferInstance, inferInstance, {0}, Finset.singleton_nonempty 0, ?_⟩
  rw [isPeriodicPacking_singleton_zero_iff]
  intro ℓ hℓ hℓ0
  simpa using hunit.norm_ge_one hℓ hℓ0

private theorem sum_cexp_inner_mul_conj_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : Finset E) (m : E) :
    (∑ t₁ ∈ T, ∑ t₂ ∈ T,
      Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, m⟫ : ℝ) : ℂ))) =
      ((‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, m⟫ : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let e : E → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * ((⟪t, m⟫ : ℝ) : ℂ))
  have hterm : ∀ t₁ t₂ : E,
      Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, m⟫ : ℝ) : ℂ)) =
        e t₁ * (starRingEnd ℂ) (e t₂) := by
    intro t₁ t₂
    have hconj : (starRingEnd ℂ) (e t₂) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((⟪t₂, m⟫ : ℝ) : ℂ))) := by
      dsimp only [e]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  simp_rw [hterm]
  calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, e t₁ * (starRingEnd ℂ) (e t₂)
      = (∑ t₁ ∈ T, e t₁) * ∑ t₂ ∈ T, (starRingEnd ℂ) (e t₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (∑ t ∈ T, e t) * (starRingEnd ℂ) (∑ t ∈ T, e t) := by rw [map_sum]
    _ = ((‖∑ t ∈ T, e t‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]

/-- **Cohn–Elkies Periodic Fourier LP Upper Bound**: for a periodic `r`-packing `(L, T)` (`T`
nonempty) and a real Schwartz function `h : 𝓢(E, ℝ)` satisfying `0 ≤ (𝓕 h.ofRealSchwartz y).re`,
`0 < (𝓕 h.ofRealSchwartz 0).re`, and `h x ≤ 0` for `2 * r ≤ ‖x‖`,
`T.card / ZLattice.covolume L ≤ h 0 / (𝓕 h.ofRealSchwartz 0).re`. -/
theorem cohnElkies_poisson_upperBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset E) (hT : T.Nonempty) {r : ℝ} (hP : IsPeriodicPacking L T r)
    {h : 𝓢(E, ℝ)}
    (h_nonneg : ∀ y : E, 0 ≤ (𝓕 (h.ofRealSchwartz : E → ℂ) y).re)
    (h_pos : 0 < (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re)
    (h_nonpos : ∀ x : E, 2 * r ≤ ‖x‖ → h x ≤ 0) :
    (T.card : ℝ) / ZLattice.covolume L ≤ h 0 / (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re := by
  classical
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  let c : ℝ := (ZLattice.covolume L)⁻¹
  have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (ZLattice.covolume_pos L volume).le
  have hs_dual_sub : Summable (fun m : ZLattice.dual L ↦
      𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
        ((‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 :
          ℝ) : ℂ)) := by
    have heq_fn :
        (fun m : ZLattice.dual L ↦ 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
          ((‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 :
            ℝ) : ℂ)) =
          fun m : ZLattice.dual L ↦ ∑ t₁ ∈ T, ∑ t₂ ∈ T,
            𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
              Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ)) := by
      ext m
      rw [← sum_cexp_inner_mul_conj_eq_norm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.mul_sum _ _ _
    rw [heq_fn]
    exact summable_sum fun t₁ _ ↦ summable_sum fun t₂ _ ↦
      ZLattice.summable_poisson_right L h.ofRealSchwartz (t₁ - t₂)
  have hsum_pair :
      (∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E))) =
        c * ∑' m : ZLattice.dual L,
          (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)).re *
            ‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 := by
    have hpoisson_pair : ∀ t₁ t₂ : E,
        ((∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) : ℝ) : ℂ) =
          (c : ℂ) * ∑' m : ZLattice.dual L,
            𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
              Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ)) := by
      intro t₁ t₂
      have hleft : Summable (fun ℓ : L ↦ h.ofRealSchwartz (t₁ - t₂ + (ℓ : E))) :=
        ZLattice.summable_poisson_left L h.ofRealSchwartz (t₁ - t₂)
      have hcast : ((∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) : ℝ) : ℂ) =
          ∑' ℓ : L, h.ofRealSchwartz (t₁ - t₂ + (ℓ : E)) := by
        simpa [SchwartzMap.ofRealSchwartz_apply] using
          Complex.ofRealCLM.map_tsum (by simpa [SchwartzMap.ofRealSchwartz_apply] using hleft)
      rw [hcast, SchwartzMap.tsum_eq_tsum_dual_fourier h.ofRealSchwartz L (t₁ - t₂)]
      simp [c]
    have htsum_swap :
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : ZLattice.dual L,
            𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
              Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ)) =
          ∑' m : ZLattice.dual L,
            𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
              (∑ t₁ ∈ T, ∑ t₂ ∈ T,
                Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ))) := by
      have hs : ∀ t₁ t₂ : E, Summable (fun m : ZLattice.dual L ↦
          𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
            Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ))) :=
        fun t₁ t₂ ↦ ZLattice.summable_poisson_right L h.ofRealSchwartz (t₁ - t₂)
      have h1 : ∀ t₁ : E,
          ∑ t₂ ∈ T, ∑' m : ZLattice.dual L,
              𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
                Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ)) =
            ∑' m : ZLattice.dual L,
              ∑ t₂ ∈ T, 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
                Complex.exp (2 * Real.pi * Complex.I * ((⟪t₁ - t₂, (m : E)⟫ : ℝ) : ℂ)) :=
        fun t₁ ↦ (Summable.tsum_finsetSum fun t₂ _ ↦ hs t₁ t₂).symm
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum fun t₁ _ ↦ summable_sum fun t₂ _ ↦ hs t₁ t₂]
      exact tsum_congr fun m ↦ by simp_rw [Finset.mul_sum]
    have hsum_cpx :
        ((∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) : ℝ) : ℂ) =
          (c : ℂ) * ∑' m : ZLattice.dual L,
            𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
              ((‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 :
                ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      simp_rw [hpoisson_pair, ← Finset.mul_sum, htsum_swap, sum_cexp_inner_mul_conj_eq_norm_sq]
    have hre := congrArg Complex.reCLM hsum_cpx
    rw [Complex.reCLM_apply, Complex.ofReal_re,
      show (c : ℂ) * _ = c • _ from by rw [Complex.real_smul],
      ContinuousLinearMap.map_smul, smul_eq_mul,
      Complex.reCLM.map_tsum hs_dual_sub] at hre
    refine hre.trans ?_
    congr 1
    exact tsum_congr fun m ↦ by
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
  have hs_dual_real : Summable (fun m : ZLattice.dual L ↦
      (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)).re *
        ‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2) := by
    have hre_sum := Complex.reCLM.summable hs_dual_sub
    have heq_real :
        (fun m : ZLattice.dual L ↦ Complex.reCLM
          (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) *
            ((‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 :
              ℝ) : ℂ))) =
          fun m : ZLattice.dual L ↦ (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)).re *
            ‖∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * ((⟪t, (m : E)⟫ : ℝ) : ℂ))‖ ^ 2 := by
      ext m
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rwa [heq_real] at hre_sum
  have hlower :
      c * ((T.card : ℝ) ^ 2 * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re) ≤
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) := by
    rw [hsum_pair]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    have h0 := hs_dual_real.le_tsum (0 : ZLattice.dual L) fun m _ ↦
      mul_nonneg (h_nonneg (m : E)) (sq_nonneg _)
    simpa [Submodule.coe_zero, mul_comm] using h0
  have hupper : ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) ≤ (T.card : ℝ) * h 0 := by
    have hpt : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E)) ≤ if t₁ = t₂ then h 0 else 0 := by
      intro t₁ ht₁ t₂ ht₂
      by_cases h12 : t₁ = t₂
      · subst h12
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), sub_self]
        rw [show (∑' ℓ : L, h (0 + (ℓ : E))) = ∑' ℓ : L, h (ℓ : E) by simp,
          ZLattice.tsum_real_schwartz_eq_add_tsum_ne_zero L h]
        have htail : ∑' ℓ : {x : L // x ≠ 0}, h ((ℓ : L) : E) ≤ 0 :=
          tsum_nonpos fun ℓ ↦ h_nonpos ((ℓ : L) : E) <| by
            simpa using hP t₁ ht₁ t₁ ht₁ ((ℓ : L) : E) (ℓ : L).2
              (fun _ ↦ Subtype.coe_ne_coe.mpr ℓ.2)
        linarith
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h12)]
        exact tsum_nonpos fun ℓ ↦ h_nonpos (t₁ - t₂ + (ℓ : E)) <|
          hP t₁ ht₁ t₂ ht₂ (ℓ : E) ℓ.2 (fun heq ↦ absurd heq h12)
    calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' ℓ : L, h (t₁ - t₂ + (ℓ : E))
        ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, (if t₁ = t₂ then h 0 else 0) :=
            Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ hpt t₁ ht₁ t₂ ht₂
      _ = (T.card : ℝ) * h 0 := by
            have hinner : ∀ t₁ ∈ T, ∑ t₂ ∈ T, (if t₁ = t₂ then h 0 else 0) = h 0 :=
              fun t₁ ht₁ ↦ by simp [ht₁]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hcomb : c * ((T.card : ℝ) ^ 2 * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re) ≤
      (T.card : ℝ) * h 0 := hlower.trans hupper
  rw [div_le_div_iff₀ (ZLattice.covolume_pos L volume) h_pos]
  dsimp only [c] at hcomb
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hcomb_cov := mul_le_mul_of_nonneg_right hcomb hcov_pos.le
  have hcov_eq :
      (ZLattice.covolume L)⁻¹ * ((T.card : ℝ) ^ 2 * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re) *
          ZLattice.covolume L =
        (T.card : ℝ) ^ 2 * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re := by
    rw [mul_assoc, mul_comm ((T.card : ℝ) ^ 2 * _), ← mul_assoc,
      inv_mul_cancel₀ hcov_pos.ne', one_mul]
  rw [hcov_eq] at hcomb_cov
  nlinarith

/-- **Cohn–Elkies Periodic Packing Volume-Density Corollary**: under the hypotheses of
`cohnElkies_poisson_upperBound`, the periodic sphere packing density satisfies
`T.card * volume.real (ball 0 r) / ZLattice.covolume L ≤
  volume.real (ball 0 r) * (h 0 / (𝓕 h.ofRealSchwartz 0).re)`. -/
theorem cohnElkies_periodic_density_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset E) (hT : T.Nonempty) {r : ℝ} (hP : IsPeriodicPacking L T r)
    {h : 𝓢(E, ℝ)}
    (h_nonneg : ∀ y : E, 0 ≤ (𝓕 (h.ofRealSchwartz : E → ℂ) y).re)
    (h_pos : 0 < (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re)
    (h_nonpos : ∀ x : E, 2 * r ≤ ‖x‖ → h x ≤ 0) :
    (T.card : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : E) r) / ZLattice.covolume L ≤
      MeasureTheory.volume.real (Metric.ball (0 : E) r) *
        (h 0 / (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re) := by
  have hle := cohnElkies_poisson_upperBound L T hT hP h_nonneg h_pos h_nonpos
  have hvol_nn : 0 ≤ MeasureTheory.volume.real (Metric.ball (0 : E) r) := by positivity
  calc (T.card : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : E) r) / ZLattice.covolume L
      = MeasureTheory.volume.real (Metric.ball (0 : E) r) *
          ((T.card : ℝ) / ZLattice.covolume L) := by ring
    _ ≤ MeasureTheory.volume.real (Metric.ball (0 : E) r) *
          (h 0 / (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re) :=
        mul_le_mul_of_nonneg_left hle hvol_nn

/-- **Periodic Cohn–Elkies Non-Vacuity Witness**: for `1 ≤ d`, `ℤ^d` with `T = {0}`, `r = 1 / 2`,
and `EuclideanGeometry.cohnElkiesGaussianWitness hd` jointly satisfy all hypotheses of
`cohnElkies_periodic_density_le`. -/
theorem exists_cohnElkies_periodic_density_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (T : Finset (EuclideanSpace ℝ (Fin d))) (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)),
      T.Nonempty ∧ IsPeriodicPacking L T (1 / 2) ∧
      (∀ y, 0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin d) → ℂ) y).re) ∧
      0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin d) → ℂ) 0).re ∧
      (∀ x, 2 * (1 / 2 : ℝ) ≤ ‖x‖ → h x ≤ 0) ∧
      (T.card : ℝ) *
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) /
          ZLattice.covolume L ≤
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) *
          (h 0 / (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin d) → ℂ) 0).re) := by
  obtain ⟨L, hdisc, hlat, T, hT, hP⟩ := exists_isPeriodicPacking_witness hd
  obtain ⟨h, _, h_re, h_pos, h_nonpos, _⟩ :=
    EuclideanGeometry.exists_cohnElkies_schwartz_witness hd
  have h_nonpos' : ∀ x : EuclideanSpace ℝ (Fin d), 2 * (1 / 2 : ℝ) ≤ ‖x‖ → h x ≤ 0 :=
    fun x hx ↦ h_nonpos x (by linarith)
  exact ⟨L, hdisc, hlat, T, h, hT, hP, h_re, h_pos, h_nonpos',
    cohnElkies_periodic_density_le L T hT hP h_re h_pos h_nonpos'⟩

/-- **Delsarte Positive-Definite Kernel Linear Programming Bound**: if `K x y` admits a finite
nonnegative spectral expansion `∑ i : ι, w i * (φ i x * star (φ i y)).re` with `w i₀ > 0`,
trivial mode `φ i₀ x = 1` on `C`, `K x x ≤ M` on nonempty `C`, and `K x y ≤ 0` for distinct
`x, y ∈ C`, then `C.card ≤ M / w i₀`. -/
theorem delsarte_lp_packing_card_le {X ι : Type*} [Fintype ι]
    (K : X → X → ℝ) (w : ι → ℝ) (φ : ι → X → ℂ) (i₀ : ι)
    (hw : ∀ i : ι, 0 ≤ w i) (hw0 : 0 < w i₀)
    (hK : ∀ x y : X, K x y = ∑ i : ι, w i * (φ i x * star (φ i y)).re)
    {M : ℝ} (C : Finset X) (hC : C.Nonempty) (h_one : ∀ x ∈ C, φ i₀ x = 1)
    (h_diag : ∀ x ∈ C, K x x ≤ M)
    (h_off : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K x y ≤ 0) :
    (C.card : ℝ) ≤ M / w i₀ := by
  classical
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hspec :
      ∑ x ∈ C, ∑ y ∈ C, K x y = ∑ i : ι, w i * ‖∑ x ∈ C, φ i x‖ ^ 2 := by
    simp_rw [hK]
    have hswap1 :
        ∑ x ∈ C, ∑ y ∈ C, ∑ i : ι, w i * (φ i x * star (φ i y)).re =
          ∑ x ∈ C, ∑ i : ι, ∑ y ∈ C, w i * (φ i x * star (φ i y)).re :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm :
        ∑ x ∈ C, ∑ y ∈ C, w i * (φ i x * star (φ i y)).re =
          w i * ((∑ x ∈ C, φ i x) * star (∑ y ∈ C, φ i y)).re := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hmul_sum :
          (∑ x ∈ C, ∑ y ∈ C, φ i x * star (φ i y)) =
            (∑ x ∈ C, φ i x) * star (∑ y ∈ C, φ i y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        exact (map_sum (starRingEnd ℂ) (fun y ↦ φ i y) C).symm
      have hre_mul := congrArg Complex.reCLM hmul_sum
      simpa only [Complex.reCLM_apply, map_sum] using hre_mul
    rw [hterm]
    change w i * ((∑ x ∈ C, φ i x) * (starRingEnd ℂ) (∑ y ∈ C, φ i y)).re =
      w i * ‖∑ x ∈ C, φ i x‖ ^ 2
    rw [Complex.mul_conj']
    norm_cast
  have hlow : w i₀ * (C.card : ℝ) ^ 2 ≤ ∑ x ∈ C, ∑ y ∈ C, K x y := by
    rw [hspec]
    have hsingle := Finset.single_le_sum (f := fun i : ι ↦ w i * ‖∑ x ∈ C, φ i x‖ ^ 2)
      (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (Finset.mem_univ i₀)
    have hsum_one : ∑ x ∈ C, φ i₀ x = (C.card : ℂ) := by
      calc ∑ x ∈ C, φ i₀ x = ∑ _x ∈ C, (1 : ℂ) := Finset.sum_congr rfl fun x hx ↦ h_one x hx
        _ = (C.card : ℂ) := by simp
    rw [hsum_one, Complex.norm_natCast] at hsingle
    exact hsingle
  have hhigh : ∑ x ∈ C, ∑ y ∈ C, K x y ≤ (C.card : ℝ) * M := by
    have hpt : ∀ x ∈ C, ∑ y ∈ C, K x y ≤ M := fun x hx ↦ by
      rw [← Finset.add_sum_erase C (fun y ↦ K x y) hx]
      have hoff : ∑ y ∈ C.erase x, K x y ≤ 0 := Finset.sum_nonpos fun y hy ↦
        h_off x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      linarith [h_diag x hx]
    calc ∑ x ∈ C, ∑ y ∈ C, K x y ≤ ∑ _x ∈ C, M := Finset.sum_le_sum hpt
      _ = (C.card : ℝ) * M := by simp
  have hmul : w i₀ * (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * M := hlow.trans hhigh
  rw [le_div_iff₀ hw0]
  nlinarith

/-- **Walsh–Hadamard Delsarte Witness on `(Fin 2 → ZMod 2)`**: a concrete distance-`2` parity code
of size `2` on the binary `2`-cube together with positive-definite Walsh–Hadamard kernel weights
achieving the sharp Delsarte LP bound `2 ≤ 4 / 2 = 2`. -/
theorem exists_delsarte_walshHadamard_witness :
    ∃ (K : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℝ)
      (w : (Fin 2 → ZMod 2) → ℝ)
      (φ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℂ)
      (i₀ : Fin 2 → ZMod 2) (M : ℝ) (C : Finset (Fin 2 → ZMod 2)),
      (∀ i, 0 ≤ w i) ∧ 0 < w i₀ ∧
      (∀ x y, K x y = ∑ i, w i * (φ i x * star (φ i y)).re) ∧
      C.Nonempty ∧ (∀ x ∈ C, φ i₀ x = 1) ∧ (∀ x ∈ C, K x x ≤ M) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → K x y ≤ 0) ∧
      1 < C.card ∧ (C.card : ℝ) ≤ M / w i₀ := by
  let φ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℂ := fun i x ↦
    (((-1 : ℝ) ^ ((i 0).val * (x 0).val + (i 1).val * (x 1).val) : ℝ) : ℂ)
  let w : (Fin 2 → ZMod 2) → ℝ := fun i ↦ if i 0 = 0 then 2 else 0
  let K : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℝ := fun x y ↦
    ∑ i : Fin 2 → ZMod 2, w i * (φ i x * star (φ i y)).re
  let i₀ : Fin 2 → ZMod 2 := 0
  let c₀ : Fin 2 → ZMod 2 := ![0, 0]
  let c₁ : Fin 2 → ZMod 2 := ![1, 1]
  let C : Finset (Fin 2 → ZMod 2) := {c₀, c₁}
  have hc01 : c₀ ≠ c₁ := by decide
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw0 : 0 < w i₀ := by dsimp [w, i₀]; norm_num
  have h_one : ∀ x ∈ C, φ i₀ x = 1 := fun x _ ↦ by dsimp [φ, i₀]; norm_num
  have hphi_re : ∀ i x y : Fin 2 → ZMod 2,
      (φ i x * star (φ i y)).re =
        (-1 : ℝ) ^ ((i 0).val * (x 0).val + (i 1).val * (x 1).val) *
          (-1 : ℝ) ^ ((i 0).val * (y 0).val + (i 1).val * (y 1).val) := fun i x y ↦ by
    dsimp [φ]
    change ((((-1 : ℝ) ^ _ : ℝ) : ℂ) * (starRingEnd ℂ) (((-1 : ℝ) ^ _ : ℝ) : ℂ)).re = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_eq : ∀ g : (Fin 2 → ZMod 2) → ℝ,
      ∑ i : Fin 2 → ZMod 2, g i =
        g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := fun g ↦ by
    let e : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by ext j; fin_cases j <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
    simp_rw [hz2, Finset.sum_insert h01, Finset.sum_singleton]
    change (g ![0, 0] + g ![0, 1]) + (g ![1, 0] + g ![1, 1]) = _
    ring
  have h_diag : ∀ x ∈ C, K x x ≤ 4 := fun x _ ↦ by
    have hKeq : K x x = ∑ i : Fin 2 → ZMod 2, w i * (φ i x * star (φ i x)).re := rfl
    have hsq : ∀ i : Fin 2 → ZMod 2, (φ i x * star (φ i x)).re = 1 := fun i ↦ by
      rw [hphi_re, ← mul_pow]; norm_num
    have hsum_w : (∑ i : Fin 2 → ZMod 2, w i) = 4 := by
      rw [hsum_eq]; dsimp only [w]; simp; norm_num
    rw [hKeq, Finset.sum_congr rfl fun i _ ↦ by rw [hsq i, mul_one], hsum_w]
  have h_c0_c1 : K c₀ c₁ = 0 := by
    have hKeq : K c₀ c₁ = ∑ i : Fin 2 → ZMod 2, w i * (φ i c₀ * star (φ i c₁)).re := rfl
    rw [hKeq, Finset.sum_congr rfl fun i _ ↦ by rw [hphi_re], hsum_eq]
    dsimp only [w, c₀, c₁]
    simp [ZMod.val_one]
  have h_c1_c0 : K c₁ c₀ = 0 := by
    have hsym : K c₁ c₀ = K c₀ c₁ := Finset.sum_congr rfl fun i _ ↦ by
      rw [hphi_re, hphi_re, mul_comm ((-1 : ℝ) ^ _)]
    rw [hsym, h_c0_c1]
  have h_off : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K x y ≤ 0 := by
    intro x hx y hy hxy
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact h_c0_c1.le
    · exact h_c1_c0.le
    · exact False.elim (hxy rfl)
  refine ⟨K, w, φ, i₀, 4, C, hw_nonneg, hw0, fun _ _ ↦ rfl,
    ⟨c₀, Finset.mem_insert_self _ _⟩, h_one, h_diag, h_off, by rw [Finset.card_pair hc01]; decide,
    delsarte_lp_packing_card_le K w φ i₀ hw_nonneg hw0 (fun _ _ ↦ rfl) C
      ⟨c₀, Finset.mem_insert_self _ _⟩ h_one h_diag h_off⟩

end CohnElkiesPeriodicAndDelsarte

end DiscreteGeometry.PackingHalesJewett
