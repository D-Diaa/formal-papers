module

public import PaperLib.Geometry.Metric.GromovHausdorff.ApproxIsometry
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff Distance, Metric Correspondences, Approximate Isometries, and Finite Nets

This module establishes quantitative and asymptotic cross-stack bridges connecting Mathlib's
Gromov–Hausdorff distance `GromovHausdorff.ghDist`, metric correspondences
(`GromovHausdorff.IsMetricCorrespondence` and `GromovHausdorff.correspondenceDistortion`),
`ε`-approximate isometries (`Metric.IsQuasiIsometry 1 ε`), and finite `ε`-nets (`Metric.IsCover` /
`Metric.coveringNumber`):

1. **Relational composition of metric correspondences and subadditivity of distortion**:
   composition `Geometry.GromovInterop.correspondenceComp` of correspondences `R ⊆ X × Y` and
   `S ⊆ Y × Z`, preservation of `GromovHausdorff.IsMetricCorrespondence`, associativity, and sharp
   triangle subadditivity of both extended and real correspondence distortion.
2. **Kalton–Ostrovskii / Burago–Burago–Ivanov correspondence characterizations of `ghDist`**:
   `BddBelow` and `Nonempty` guards on the set of correspondence distortions, the direct half-bound
   `Geometry.GromovInterop.ghDist_le_half_correspondenceDistortion`, the infimum identity, and exact
   strict and non-strict threshold characterizations of `GromovHausdorff.ghDist`.
3. **Quantitative two-way approximate-isometry bridges and filter convergence TFAE**:
   bidirectional extraction of `ε`-isometries from correspondences of distortion `≤ ε`, construction
   of `(3ε)`-distorted correspondences from `ε`-isometries, the arbitrary-pseudometric equivalence
   `Geometry.GromovInterop.correspondence_iff_approxIsometry_bridge`, two-sided factor-of-`2` (and
   sharp `3/2`) `ghDist` bounds (`Geometry.GromovInterop.ghDist_le_two_mul_approxIsometry` and
   `Geometry.GromovInterop.exists_approxIsometry_two_mul_of_ghDist_lt`), and four-way convergence
   `List.TFAE`.
4. **Finite `ε`-net approximation and exact `3/2` sharpness**:
   sharp `ghDist S X ≤ ε` bounds for compact subsets and finite `ε`-covers achieving minimal
   covering cardinality `Metric.coveringNumber ε univ`, together with an exact interval evaluation
   `ghDist ([0, 1], [-1, 3]) = 3 / 2` proving sharpness of the `3ε` correspondence-distortion and
   `(3 / 2) ε` Gromov–Hausdorff bounds for `1`-isometries.

## Main declarations

* `Geometry.GromovInterop.correspondenceComp`
* `Geometry.GromovInterop.isMetricCorrespondence_comp`
* `Geometry.GromovInterop.correspondenceEDistortion_comp_le`
* `Geometry.GromovInterop.correspondenceDistortion_comp_le`
* `Geometry.GromovInterop.ghDist_le_half_correspondenceDistortion`
* `Geometry.GromovInterop.ghDist_lt_iff_exists_correspondenceDistortion_lt`
* `Geometry.GromovInterop.correspondence_iff_approxIsometry_bridge`
* `Geometry.GromovInterop.ghDist_le_two_mul_approxIsometry`
* `Geometry.GromovInterop.exists_approxIsometry_two_mul_of_ghDist_lt`
* `Geometry.GromovInterop.tendsto_ghDist_zero_tfae`
* `Geometry.GromovInterop.ghDist_finset_le_of_isCover`
* `Geometry.GromovInterop.exists_finset_net_ghDist_le`
* `Geometry.GromovInterop.ghDist_Icc_zero_one_neg_one_three_eq_three_halves`
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Geometry.GromovInterop

/-! ### 1. Relational Composition of Metric Correspondences and Distortion Subadditivity -/

section CorrespondenceComposition

variable {X Y Z W : Type*}

/-- Relational composition `R ○ S ⊆ X × Z` of two relations `R ⊆ X × Y` and `S ⊆ Y × Z`. -/
def correspondenceComp (R : Set (X × Y)) (S : Set (Y × Z)) : Set (X × Z) :=
  {p | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- Definitional unfolding of `correspondenceComp`. -/
theorem correspondenceComp_def (R : Set (X × Y)) (S : Set (Y × Z)) :
    correspondenceComp R S = {p : X × Z | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} := by
  rfl

/-- Membership characterization for `correspondenceComp`. -/
@[simp, grind =]
theorem mem_correspondenceComp_iff {R : Set (X × Y)} {S : Set (Y × Z)} {p : X × Z} :
    p ∈ correspondenceComp R S ↔ ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S := by
  rfl

/-- Associativity of relational composition of correspondences. -/
theorem correspondenceComp_assoc (R : Set (X × Y)) (S : Set (Y × Z)) (T : Set (Z × W)) :
    correspondenceComp (correspondenceComp R S) T =
      correspondenceComp R (correspondenceComp S T) := by
  ext p
  simp only [mem_correspondenceComp_iff]
  exact ⟨fun ⟨z, ⟨y, hxy, hyz⟩, hzw⟩ ↦ ⟨y, hxy, z, hyz, hzw⟩,
    fun ⟨y, hxy, z, hyz, hzw⟩ ↦ ⟨z, ⟨y, hxy, hyz⟩, hzw⟩⟩

/-- Relational composition preserves `GromovHausdorff.IsMetricCorrespondence`. -/
theorem isMetricCorrespondence_comp {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : GromovHausdorff.IsMetricCorrespondence R)
    (hS : GromovHausdorff.IsMetricCorrespondence S) :
    GromovHausdorff.IsMetricCorrespondence (correspondenceComp R S) := by
  obtain ⟨hR₁, hR₂⟩ := GromovHausdorff.isMetricCorrespondence_iff.mp hR
  obtain ⟨hS₁, hS₂⟩ := GromovHausdorff.isMetricCorrespondence_iff.mp hS
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, hxy⟩ := hR₁ x
    obtain ⟨z, hyz⟩ := hS₁ y
    exact ⟨z, y, hxy, hyz⟩
  · obtain ⟨y, hyz⟩ := hS₂ z
    obtain ⟨x, hxy⟩ := hR₂ y
    exact ⟨x, y, hxy, hyz⟩

/-- Triangle subadditivity of extended correspondence distortion under relational composition on
arbitrary pseudometric spaces. -/
theorem correspondenceEDistortion_comp_le [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (R : Set (X × Y)) (S : Set (Y × Z)) :
    GromovHausdorff.correspondenceEDistortion (correspondenceComp R S) ≤
      GromovHausdorff.correspondenceEDistortion R +
        GromovHausdorff.correspondenceEDistortion S := by
  simp only [GromovHausdorff.correspondenceEDistortion_def]
  refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
  obtain ⟨y₁, hpR, hpS⟩ := mem_correspondenceComp_iff.mp hp
  obtain ⟨y₂, hqR, hqS⟩ := mem_correspondenceComp_iff.mp hq
  have hR_le :
      edist (dist p.1 q.1) (dist y₁ y₂) ≤
        ⨆ a ∈ R, ⨆ b ∈ R, edist (dist a.1 b.1) (dist a.2 b.2) :=
    le_iSup₂_of_le (p.1, y₁) hpR
      (le_iSup₂ (f := fun r (_ : r ∈ R) ↦ edist (dist p.1 r.1) (dist y₁ r.2)) (q.1, y₂) hqR)
  have hS_le :
      edist (dist y₁ y₂) (dist p.2 q.2) ≤
        ⨆ a ∈ S, ⨆ b ∈ S, edist (dist a.1 b.1) (dist a.2 b.2) :=
    le_iSup₂_of_le (y₁, p.2) hpS
      (le_iSup₂ (f := fun s (_ : s ∈ S) ↦ edist (dist y₁ s.1) (dist p.2 s.2)) (y₂, q.2) hqS)
  exact (edist_triangle (dist p.1 q.1) (dist y₁ y₂) (dist p.2 q.2)).trans (add_le_add hR_le hS_le)

/-- Triangle subadditivity of real correspondence distortion under relational composition whenever
both factor distortions are finite. -/
theorem correspondenceDistortion_comp_le [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : GromovHausdorff.correspondenceEDistortion R ≠ ⊤)
    (hS : GromovHausdorff.correspondenceEDistortion S ≠ ⊤) :
    GromovHausdorff.correspondenceDistortion (correspondenceComp R S) ≤
      GromovHausdorff.correspondenceDistortion R +
        GromovHausdorff.correspondenceDistortion S := by
  rw [GromovHausdorff.correspondenceDistortion_def, GromovHausdorff.correspondenceDistortion_def,
    GromovHausdorff.correspondenceDistortion_def, ← ENNReal.toReal_add hR hS]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR, hS⟩)
    (correspondenceEDistortion_comp_le R S)

/-- Unconditional subadditivity of real correspondence distortion under relational composition on
compact pseudometric spaces. -/
theorem correspondenceDistortion_comp_le_of_compact [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] [CompactSpace Z]
    (R : Set (X × Y)) (S : Set (Y × Z)) :
    GromovHausdorff.correspondenceDistortion (correspondenceComp R S) ≤
      GromovHausdorff.correspondenceDistortion R +
        GromovHausdorff.correspondenceDistortion S :=
  correspondenceDistortion_comp_le
    (GromovHausdorff.correspondenceEDistortion_ne_top R)
    (GromovHausdorff.correspondenceEDistortion_ne_top S)

end CorrespondenceComposition

/-! ### 2. Kalton–Ostrovskii / Burago–Burago–Ivanov Threshold Characterizations of `ghDist` -/

section KaltonOstrovskiiThresholds

/-- The set of real distortions of all metric correspondences between nonempty pseudometric spaces
`X` and `Y` is nonempty (witnessed by `Set.univ`). -/
theorem correspondenceDistortion_image_nonempty {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] :
    (GromovHausdorff.correspondenceDistortion ''
      {R : Set (X × Y) | GromovHausdorff.IsMetricCorrespondence R}).Nonempty :=
  ⟨_, univ, GromovHausdorff.isMetricCorrespondence_univ, rfl⟩

/-- The set of real distortions of all metric correspondences between pseudometric spaces `X` and
`Y` is bounded below by `0`. -/
theorem correspondenceDistortion_image_bddBelow {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    BddBelow (GromovHausdorff.correspondenceDistortion ''
      {R : Set (X × Y) | GromovHausdorff.IsMetricCorrespondence R}) :=
  ⟨0, by rintro _ ⟨R, _, rfl⟩; exact GromovHausdorff.correspondenceDistortion_nonneg R⟩

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Direct Kalton–Ostrovskii upper bound: for nonempty compact metric spaces `X` and `Y`, every
metric correspondence `R ⊆ X × Y` satisfies `ghDist X Y ≤ correspondenceDistortion R / 2`. -/
theorem ghDist_le_half_correspondenceDistortion {R : Set (X × Y)}
    (hR : GromovHausdorff.IsMetricCorrespondence R) :
    GromovHausdorff.ghDist X Y ≤ GromovHausdorff.correspondenceDistortion R / 2 := by
  have hfin := GromovHausdorff.correspondenceEDistortion_ne_top R
  refine GromovHausdorff.ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦ ?_
  linarith [GromovHausdorff.abs_dist_sub_le_correspondenceDistortion hfin hp hq]

/-- Cross-stack Kalton–Ostrovskii / Burago–Burago–Ivanov identity expressing `ghDist X Y` as half
the infimum of `correspondenceDistortion` over all metric correspondences between `X` and `Y`. -/
theorem ghDist_eq_half_sInf_correspondenceDistortion_bridge :
    GromovHausdorff.ghDist X Y =
      (1 / 2) * sInf (GromovHausdorff.correspondenceDistortion ''
        {R : Set (X × Y) | GromovHausdorff.IsMetricCorrespondence R}) :=
  GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion

/-- Exact strict threshold characterization of `GromovHausdorff.ghDist`: for any real threshold
`r : ℝ`, `ghDist X Y < r` if and only if there exists a metric correspondence `R ⊆ X × Y` with
`correspondenceDistortion R < 2 * r`. -/
theorem ghDist_lt_iff_exists_correspondenceDistortion_lt {r : ℝ} :
    GromovHausdorff.ghDist X Y < r ↔
      ∃ R : Set (X × Y), GromovHausdorff.IsMetricCorrespondence R ∧
        GromovHausdorff.correspondenceDistortion R < 2 * r := by
  constructor
  · intro hr
    have hsInf_lt :
        sInf (GromovHausdorff.correspondenceDistortion ''
          {R : Set (X × Y) | GromovHausdorff.IsMetricCorrespondence R}) < 2 * r := by
      linarith [GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)]
    obtain ⟨_, ⟨R, hR, rfl⟩, hRlt⟩ :=
      exists_lt_of_csInf_lt correspondenceDistortion_image_nonempty hsInf_lt
    exact ⟨R, hR, hRlt⟩
  · rintro ⟨R, hR, hlt⟩
    linarith [ghDist_le_half_correspondenceDistortion hR]

/-- Exact closed threshold characterization of `GromovHausdorff.ghDist`: for any `r : ℝ`,
`ghDist X Y ≤ r` if and only if for every `δ > 0` there exists a metric correspondence `R` with
`correspondenceDistortion R ≤ 2 * (r + δ)`. -/
theorem ghDist_le_iff_forall_pos_exists_correspondenceDistortion_le {r : ℝ} :
    GromovHausdorff.ghDist X Y ≤ r ↔
      ∀ δ > 0, ∃ R : Set (X × Y), GromovHausdorff.IsMetricCorrespondence R ∧
        GromovHausdorff.correspondenceDistortion R ≤ 2 * (r + δ) := by
  constructor
  · intro hr δ hδ
    have hlt : GromovHausdorff.ghDist X Y < r + δ := by linarith
    obtain ⟨R, hR, hdis⟩ := ghDist_lt_iff_exists_correspondenceDistortion_lt.mp hlt
    exact ⟨R, hR, hdis.le⟩
  · intro h
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨R, hR, hdis⟩ := h δ hδ
    linarith [ghDist_le_half_correspondenceDistortion hR]

end KaltonOstrovskiiThresholds

/-! ### 3. Two-Way Approximate-Isometry Bridges, Factor-of-2 Bounds, and Convergence TFAE -/

section ApproxIsometryBridge

/-- Bidirectional extraction of `ε`-isometries: on arbitrary pseudometric spaces `X` and `Y`, any
metric correspondence `R ⊆ X × Y` with `0 ≤ ε` and
`correspondenceEDistortion R ≤ ENNReal.ofReal ε` yields `ε`-isometries `X → Y` and `Y → X`. -/
theorem exists_approxIsometry_both_of_correspondence {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} (hR : GromovHausdorff.IsMetricCorrespondence R)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdis : GromovHausdorff.correspondenceEDistortion R ≤ ENNReal.ofReal ε) :
    (∃ f : X → Y, Metric.IsQuasiIsometry 1 ε f) ∧
      (∃ g : Y → X, Metric.IsQuasiIsometry 1 ε g) := by
  have hfin : GromovHausdorff.correspondenceEDistortion R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdis
  have hreal_le : GromovHausdorff.correspondenceDistortion R ≤ ε := by
    rw [GromovHausdorff.correspondenceDistortion_def]
    simpa only [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hdis
  have hpq : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ ε := fun p hp q hq ↦
    (GromovHausdorff.abs_dist_sub_le_correspondenceDistortion hfin hp hq).trans hreal_le
  refine ⟨GromovHausdorff.exists_isQuasiIsometry_of_isMetricCorrespondence hR hε hpq, ?_⟩
  refine GromovHausdorff.exists_isQuasiIsometry_of_isMetricCorrespondence hR.swap hε
    fun p hp q hq ↦ ?_
  rw [abs_sub_comm]
  exact hpq p.swap hp q.swap hq

/-- Construction of a `(3ε)`-distorted metric correspondence from an `ε`-isometry `f : X → Y` on
arbitrary pseudometric spaces (via `GromovHausdorff.approxGraph ε f`). -/
theorem exists_correspondence_three_mul_of_approxIsometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometry 1 ε f) :
    ∃ R : Set (X × Y), GromovHausdorff.IsMetricCorrespondence R ∧
      GromovHausdorff.correspondenceEDistortion R ≤ ENNReal.ofReal (3 * ε) ∧
      GromovHausdorff.correspondenceDistortion R ≤ 3 * ε := by
  have hε : 0 ≤ ε := hf.isQuasiIsometricEmbedding.nonneg
  have hrough : Metric.IsRoughIsometricEmbedding ε f :=
    Metric.isRoughIsometricEmbedding_iff.mpr hf.isQuasiIsometricEmbedding
  refine ⟨GromovHausdorff.approxGraph ε f,
    GromovHausdorff.isMetricCorrespondence_approxGraph hε hf.exists_dist_le, ?_, ?_⟩
  · simpa only [show ε + 2 * ε = 3 * ε by ring] using
      GromovHausdorff.correspondenceEDistortion_approxGraph_le (η := ε) hrough
  · simpa only [show ε + 2 * ε = 3 * ε by ring] using
      GromovHausdorff.correspondenceDistortion_approxGraph_le hrough hε

/-- Arbitrary-pseudometric equivalence bridging existence of arbitrarily low-distortion metric
correspondences between `X` and `Y` with existence of `ε`-approximate isometries `X → Y` for all
`ε > 0`. -/
theorem correspondence_iff_approxIsometry_bridge (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    (∀ ε > 0, ∃ R : Set (X × Y), GromovHausdorff.IsMetricCorrespondence R ∧
        GromovHausdorff.correspondenceEDistortion R ≤ ENNReal.ofReal ε) ↔
      (∀ ε > 0, ∃ f : X → Y, Metric.IsQuasiIsometry 1 ε f) := by
  constructor
  · intro h ε hε
    obtain ⟨R, hR, hdis⟩ := h ε hε
    exact (exists_approxIsometry_both_of_correspondence hR hε.le hdis).1
  · intro h ε hε
    obtain ⟨f, hf⟩ := h (ε / 3) (by positivity)
    obtain ⟨R, hR, hdis, -⟩ := exists_correspondence_three_mul_of_approxIsometry hf
    exact ⟨R, hR, by simpa only [mul_div_cancel₀ ε (by norm_num : (3 : ℝ) ≠ 0)] using hdis⟩

/-- Sharp `(3 / 2) ε` Gromov–Hausdorff upper bound from an `ε`-isometry on nonempty compact metric
spaces. -/
theorem ghDist_le_three_halves_mul_approxIsometry {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry 1 ε f) :
    GromovHausdorff.ghDist X Y ≤ (3 / 2) * ε :=
  GromovHausdorff.ghDist_le_three_halves_mul_of_isQuasiIsometry hf

/-- Burago–Burago–Ivanov factor-of-`2` Gromov–Hausdorff upper bound: on nonempty compact metric
spaces, any `ε`-approximate isometry `f : X → Y` (`Metric.IsQuasiIsometry 1 ε f`) implies
`ghDist X Y ≤ 2 * ε`. -/
theorem ghDist_le_two_mul_approxIsometry {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry 1 ε f) :
    GromovHausdorff.ghDist X Y ≤ 2 * ε :=
  GromovHausdorff.ghDist_le_two_mul_of_isQuasiIsometry hf

private lemma ghDist_symm (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist Y X :=
  dist_comm (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace Y)

/-- Converse Burago–Burago–Ivanov factor-of-`2` extraction: on nonempty compact metric spaces,
`ghDist X Y < ε` yields `(2 * ε)`-approximate isometries in both directions `X → Y` and `Y → X`. -/
theorem exists_approxIsometry_two_mul_of_ghDist_lt {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ}
    (h : GromovHausdorff.ghDist X Y < ε) :
    (∃ f : X → Y, Metric.IsQuasiIsometry 1 (2 * ε) f) ∧
      (∃ g : Y → X, Metric.IsQuasiIsometry 1 (2 * ε) g) :=
  ⟨GromovHausdorff.exists_isQuasiIsometry_of_ghDist_lt h,
    GromovHausdorff.exists_isQuasiIsometry_of_ghDist_lt (by rwa [ghDist_symm])⟩

/-- Four-way equivalence of Gromov–Hausdorff convergence `ghDist (X i) Y → 0` along a filter `l`
on nonempty compact metric spaces via `ghDist`, correspondence distortion, forward `ε`-isometries,
and backward `ε`-isometries. -/
theorem tendsto_ghDist_zero_tfae {ι : Type*} (l : Filter ι)
    (X : ι → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    List.TFAE [
      Tendsto (fun i ↦ GromovHausdorff.ghDist (X i) Y) l (𝓝 0),
      ∀ ε > 0, ∀ᶠ i in l, ∃ R : Set (X i × Y),
        GromovHausdorff.IsMetricCorrespondence R ∧
          GromovHausdorff.correspondenceDistortion R < ε,
      ∀ ε > 0, ∀ᶠ i in l, ∃ f : X i → Y, Metric.IsQuasiIsometry 1 ε f,
      ∀ ε > 0, ∀ᶠ i in l, ∃ g : Y → X i, Metric.IsQuasiIsometry 1 ε g ] := by
  tfae_have 1 → 2 := fun h ε hε ↦ by
    filter_upwards [h.eventually (gt_mem_nhds (half_pos hε))] with i hi
    obtain ⟨R, hR, hlt⟩ := ghDist_lt_iff_exists_correspondenceDistortion_lt.mp hi
    exact ⟨R, hR, by linarith⟩
  tfae_have 2 → 3 := fun h ε hε ↦ by
    filter_upwards [h ε hε] with i ⟨R, hR, hlt⟩
    exact GromovHausdorff.exists_isQuasiIsometry_of_isMetricCorrespondence hR hε.le
      fun p hp q hq ↦
        (GromovHausdorff.abs_dist_sub_le_correspondenceDistortion
          (GromovHausdorff.correspondenceEDistortion_ne_top R) hp hq).trans hlt.le
  tfae_have 3 → 1 :=
    (GromovHausdorff.tendsto_ghDist_zero_iff_exists_isQuasiIsometry (l := l) (X := X) (Y := Y)).mpr
  tfae_have 1 → 4 := fun h ε hε ↦ by
    filter_upwards [h.eventually (gt_mem_nhds (half_pos hε))] with i hi
    simpa only [mul_div_cancel₀ ε two_ne_zero] using
      (exists_approxIsometry_two_mul_of_ghDist_lt hi).2
  tfae_have 4 → 1 := fun h ↦ by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [h (r / 2) (half_pos hr)] with i ⟨g, hgi⟩
    have hnn : 0 ≤ GromovHausdorff.ghDist (X i) Y := dist_nonneg
    have hle : GromovHausdorff.ghDist (X i) Y ≤ (3 / 2) * (r / 2) := by
      rw [ghDist_symm]
      exact ghDist_le_three_halves_mul_approxIsometry hgi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  tfae_finish

end ApproxIsometryBridge

/-! ### 4. Finite `ε`-Net Approximation Bounds and Exact `3 / 2` Sharpness Witness -/

section FiniteNetAndSharpness

/-- Sharp Gromov–Hausdorff bound for any nonempty compact `ε`-dense subset `S ⊆ X` of a compact
metric space `X`: `ghDist S X ≤ ε` (with constant `1`, without factor-of-`2` loss). -/
theorem ghDist_subtype_le_of_dense_cover {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {S : Set X} (hS_comp : IsCompact S) [Nonempty S] {ε : ℝ}
    (hdense : ∀ x : X, ∃ s ∈ S, dist s x ≤ ε) :
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
    GromovHausdorff.ghDist S X ≤ ε := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  have hrough : Metric.IsRoughIsometricEmbedding 0 (Subtype.val : S → X) :=
    isometry_subtype_coe.isRoughIsometricEmbedding_zero
  have hd : ∀ x : X, ∃ s : S, dist (s : X) x ≤ ε := fun x ↦ by
    obtain ⟨s, hs, hdist⟩ := hdense x
    exact ⟨⟨s, hs⟩, hdist⟩
  simpa only [zero_div, zero_add] using
    GromovHausdorff.ghDist_le_half_add_of_isRoughIsometricEmbedding hrough hd

/-- Sharp Gromov–Hausdorff bound for any nonempty finite `ε`-cover `F : Finset X` of a compact
metric space `X`: `ghDist F X ≤ ε`. -/
theorem ghDist_finset_le_of_isCover {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ≥0} {F : Finset X} [Nonempty F] (hcov : Metric.IsCover ε (univ : Set X) (F : Set X)) :
    GromovHausdorff.ghDist F X ≤ (ε : ℝ) := by
  refine ghDist_subtype_le_of_dense_cover F.finite_toSet.isCompact fun x ↦ ?_
  rcases mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hcov (mem_univ x)) with
    ⟨s, hsF, hxs⟩
  refine ⟨s, hsF, ?_⟩
  rw [dist_comm]
  exact mem_closedBall.mp hxs

/-- Existence of an optimal-cardinality finite `ε`-net approximating any nonempty compact metric
space `X` within Gromov–Hausdorff distance `ε`: for every `ε > 0`, there exists a nonempty
`F : Finset X` of cardinality `Metric.coveringNumber ε univ` whose subtype inclusion is an
`ε`-isometry and satisfies `ghDist F X ≤ ε`. -/
theorem exists_finset_net_ghDist_le (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (F : Finset X) (hF : F.Nonempty),
      Metric.IsCover ε (univ : Set X) (F : Set X) ∧
      (F.card : ℕ∞) = Metric.coveringNumber ε (univ : Set X) ∧
      Metric.IsQuasiIsometry 1 (ε : ℝ) (Subtype.val : F → X) ∧
      (let _ : Nonempty F := hF.to_subtype; GromovHausdorff.ghDist F X ≤ (ε : ℝ)) := by
  have htb : TotallyBounded (univ : Set X) := isCompact_univ.totallyBounded
  obtain ⟨N, -, hNf, hN_cov⟩ := exists_finite_isCover_of_totallyBounded hε.ne' htb
  have hcov_ne_top : Metric.coveringNumber ε (univ : Set X) ≠ ⊤ :=
    ne_top_of_le_ne_top hNf.encard_lt_top.ne (hN_cov.coveringNumber_le_encard (subset_univ N))
  let F : Finset X := (Metric.finite_minimalCover (ε := ε) (A := (univ : Set X))).toFinset
  have hF_coe : (F : Set X) = Metric.minimalCover ε (univ : Set X) := Set.Finite.coe_toFinset _
  have hF_cov : Metric.IsCover ε (univ : Set X) (F : Set X) := by
    rw [hF_coe]
    exact Metric.isCover_minimalCover hcov_ne_top
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hF_cov (mem_univ x₀)) with
      ⟨y, hy, -⟩
    exact ⟨y, Finset.mem_coe.mp hy⟩
  let _ : Nonempty F := hF_ne.to_subtype
  have hF_card : (F.card : ℕ∞) = Metric.coveringNumber ε (univ : Set X) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hF_coe, Metric.encard_minimalCover hcov_ne_top]
  have hqi : Metric.IsQuasiIsometry 1 (ε : ℝ) (Subtype.val : F → X) := by
    refine GromovHausdorff.isQuasiIsometry_one_iff.mpr ⟨ε.coe_nonneg, fun a b ↦ ?_, fun x ↦ ?_⟩
    · simp [Subtype.dist_eq, ε.coe_nonneg]
    · rcases mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hF_cov (mem_univ x)) with
        ⟨s, hs, hxs⟩
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [dist_comm]
      exact mem_closedBall.mp hxs
  exact ⟨F, hF_ne, hF_cov, hF_card, hqi, ghDist_finset_le_of_isCover hF_cov⟩

/-- The doubling map `x ↦ 2 * x` from `[0, 1]` into `[-1, 3]` is a `1`-approximate isometry
(`Metric.IsQuasiIsometry 1 1`). -/
theorem isQuasiIsometry_double_Icc_neg_one_three :
    Metric.IsQuasiIsometry 1 1
      (fun x : Icc (0 : ℝ) 1 ↦
        (⟨2 * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩ : Icc (-1 : ℝ) 3)) := by
  refine GromovHausdorff.isQuasiIsometry_one_iff.mpr ⟨zero_le_one, fun x x' ↦ ?_, fun y ↦ ?_⟩
  · have hd :
        dist (⟨2 * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩ : Icc (-1 : ℝ) 3)
          ⟨2 * x'.1, by linarith [x'.2.1], by linarith [x'.2.2]⟩ = 2 * dist x x' := by
      change |2 * x.1 - 2 * x'.1| = 2 * |x.1 - x'.1|
      rw [← mul_sub, abs_mul, abs_two]
    have hx_le : dist x x' ≤ 1 := by
      change |x.1 - x'.1| ≤ 1
      exact abs_le.mpr ⟨by linarith [x.2.1, x'.2.2], by linarith [x.2.2, x'.2.1]⟩
    rw [hd, show 2 * dist x x' - dist x x' = dist x x' by ring, abs_of_nonneg dist_nonneg]
    exact hx_le
  · by_cases hy0 : y.1 < 0
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      change |(2 : ℝ) * 0 - y.1| ≤ 1
      rw [mul_zero, zero_sub, abs_neg, abs_of_neg hy0]
      linarith [y.2.1]
    · by_cases hy2 : y.1 ≤ 2
      · refine ⟨⟨y.1 / 2, by linarith, by linarith⟩, ?_⟩
        change |2 * (y.1 / 2) - y.1| ≤ 1
        rw [mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero]
        exact zero_le_one
      · refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
        change |(2 : ℝ) * 1 - y.1| ≤ 1
        rw [mul_one, abs_of_neg (by linarith)]
        linarith [y.2.2]

/-- Every metric correspondence between `[0, 1]` and `[-1, 3]` has real distortion at least `3`. -/
theorem three_le_correspondenceDistortion_Icc_neg_one_three
    {R : Set (Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 3)}
    (hR : GromovHausdorff.IsMetricCorrespondence R) :
    3 ≤ GromovHausdorff.correspondenceDistortion R := by
  let y₀ : Icc (-1 : ℝ) 3 := ⟨-1, le_rfl, by norm_num⟩
  let y₁ : Icc (-1 : ℝ) 3 := ⟨3, by norm_num, le_rfl⟩
  obtain ⟨_, hR₂⟩ := GromovHausdorff.isMetricCorrespondence_iff.mp hR
  obtain ⟨x₀, hx₀⟩ := hR₂ y₀
  obtain ⟨x₁, hx₁⟩ := hR₂ y₁
  have hfin := GromovHausdorff.correspondenceEDistortion_ne_top R
  have hpq := GromovHausdorff.abs_dist_sub_le_correspondenceDistortion hfin hx₀ hx₁
  have hx_le : dist x₀ x₁ ≤ 1 := by
    change |x₀.1 - x₁.1| ≤ 1
    exact abs_le.mpr ⟨by linarith [x₀.2.1, x₁.2.2], by linarith [x₀.2.2, x₁.2.1]⟩
  have hy_eq : dist y₀ y₁ = 4 := by
    change |(-1 : ℝ) - 3| = 4
    norm_num
  have hdiff : 3 ≤ |dist x₀ x₁ - dist y₀ y₁| := by
    rw [hy_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  exact hdiff.trans hpq

/-- Exact evaluation `ghDist ([0, 1], [-1, 3]) = 3 / 2`, witnessing sharpness of the `(3 / 2) ε`
Gromov–Hausdorff bound and `3ε` correspondence-distortion bound for `ε`-approximate isometries at
`ε = 1`. -/
theorem ghDist_Icc_zero_one_neg_one_three_eq_three_halves :
    let _ : Nonempty (Icc (-1 : ℝ) 3) := ⟨⟨0, by norm_num, by norm_num⟩⟩
    GromovHausdorff.ghDist (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 3) = 3 / 2 := by
  let _ : Nonempty (Icc (-1 : ℝ) 3) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine le_antisymm ?_ ?_
  · simpa only [mul_one] using
      ghDist_le_three_halves_mul_approxIsometry isQuasiIsometry_double_Icc_neg_one_three
  · rw [GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion]
    have h3 :
        3 ≤ sInf (GromovHausdorff.correspondenceDistortion ''
          {R : Set (Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 3) |
            GromovHausdorff.IsMetricCorrespondence R}) := by
      refine le_csInf correspondenceDistortion_image_nonempty ?_
      rintro _ ⟨R, hR, rfl⟩
      exact three_le_correspondenceDistortion_Icc_neg_one_three hR
    linarith

end FiniteNetAndSharpness

end Geometry.GromovInterop

end
