module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hausdorff Metric Continuity, Diameter Lipschitzness, Dilations, and Ball Approximations

This module develops quantitative Hausdorff-metric and Vietoris-topological continuity on
`TopologicalSpace.NonemptyCompacts X` (extending `Mathlib.Topology.MetricSpace.Closeds` and
`Mathlib.Topology.MetricSpace.Bounded` while avoiding duplication with
`PaperLib.Geometry.Convex.Blaschke`):
epsilon-neighborhood characterizations of Hausdorff distance, density of finite nonempty subsets,
diameter `2`-Lipschitzness and openness of non-singleton sets, isometric functoriality, scalar
dilations, compact closed balls and the diameter-half ball approximation, and concrete
`[Nontrivial]` and `ℝ` positive/sharpness witnesses. All results hold unconditionally under
standard Lean axioms.

## Main declarations

- `PaperLib.TopologicalSpace.NonemptyCompacts.hausdorffEDist_ne_top`, `hausdorffDist_lt_iff`,
  `hausdorffDist_le_iff`, `exists_mem_dist_le_hausdorffDist`, `hausdorffDist_le_iff_exists`,
  `hausdorffDist_lt_iff_exists`, `dist_lt_iff`, `dist_le_iff`, `exists_mem_dist_le`,
  `dist_le_iff_exists`, `dist_lt_iff_exists`
- `PaperLib.TopologicalSpace.NonemptyCompacts.ofFinset`, `exists_finset_subset_dist_lt`,
  `exists_finite_dist_lt`, `denseRange_ofFinset`, `dense_setOf_finite_of_metric`
- `PaperLib.TopologicalSpace.NonemptyCompacts.exists_mem_dist_eq_diam`,
  `abs_diam_sub_diam_le_hausdorffDist`, `abs_diam_sub_diam_le`, `lipschitzWith_two_diam`,
  `uniformContinuous_diam`, `continuous_diam`, `diam_pos_iff_nontrivial`,
  `diam_eq_zero_iff_subsingleton`, `isOpen_setOf_nontrivial`
- `PaperLib.TopologicalSpace.NonemptyCompacts.isometry_map`, `diam_map_isometry`, `smul`,
  `dist_smul`, `diam_smul`, `tendsto_smul_singleton_zero`,
  `tendsto_inv_nat_smul_singleton_zero`, `closedBall`, `convex_closedBall`, `dist_closedBall_le`,
  `lipschitzWith_two_closedBall`, `continuous_closedBall`, `dist_closedBall_diam_half_le`
- `PaperLib.TopologicalSpace.NonemptyCompacts.icc`, `diam_icc`, `exists_dist_pos_and_diam_sup_pos`,
  `dist_singleton_zero_one_le_one`, `not_dist_singleton_zero_one_lt_one`,
  `dist_icc_zero_one_zero_three_eq_two`, `abs_diam_singleton_zero_sub_closedBall_one`,
  `dist_ofFinset_half_icc_zero_one_lt`, `tendsto_inv_nat_smul_icc_zero_two`,
  `dist_icc_zero_two_closedBall_zero_one`

## References

- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001.
  doi:10.1090/gsm/033.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000.
  ISBN 0-13-181629-2.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989.
  ISBN 3-88538-006-4.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped NNReal Pointwise Topology Uniformity

namespace PaperLib.TopologicalSpace.NonemptyCompacts

/-! ### Part 1: Epsilon-Neighborhood Characterizations of Hausdorff Distance -/

section PseudoMetricDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Any two nonempty compact subsets of a pseudometric space have finite Hausdorff edistance. -/
theorem hausdorffEDist_ne_top (A B : NonemptyCompacts X) :
    Metric.hausdorffEDist (A : Set X) B ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded

/-- Strict Hausdorff distance `Metric.hausdorffDist A B < ε` via pointwise `Metric.infDist`. -/
theorem hausdorffDist_lt_iff {A B : NonemptyCompacts X} {ε : ℝ} :
    Metric.hausdorffDist (A : Set X) B < ε ↔
      (∀ x ∈ A, Metric.infDist x B < ε) ∧ (∀ y ∈ B, Metric.infDist y A < ε) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ (Metric.infDist_le_hausdorffDist_of_mem hx
        (hausdorffEDist_ne_top A B)).trans_lt h, fun y hy ↦ ?_⟩
    rw [Metric.hausdorffDist_comm] at h
    exact (Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_ne_top B A)).trans_lt h
  · rintro ⟨hA, hB⟩
    obtain ⟨x₀, hx₀, hx₀_max⟩ :=
      A.isCompact.exists_isMaxOn A.nonempty (Metric.continuous_infDist_pt (B : Set X)).continuousOn
    obtain ⟨y₀, hy₀, hy₀_max⟩ :=
      B.isCompact.exists_isMaxOn B.nonempty (Metric.continuous_infDist_pt (A : Set X)).continuousOn
    have hle : Metric.hausdorffDist (A : Set X) B ≤
        max (Metric.infDist x₀ B) (Metric.infDist y₀ A) :=
      Metric.hausdorffDist_le_of_infDist (le_max_of_le_left Metric.infDist_nonneg)
        (fun x hx ↦ (hx₀_max hx).trans (le_max_left _ _))
        (fun y hy ↦ (hy₀_max hy).trans (le_max_right _ _))
    exact hle.trans_lt (max_lt (hA x₀ hx₀) (hB y₀ hy₀))

/-- Non-strict Hausdorff distance `Metric.hausdorffDist A B ≤ ε` (`0 ≤ ε`) via `Metric.infDist`.
-/
theorem hausdorffDist_le_iff {A B : NonemptyCompacts X} {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.hausdorffDist (A : Set X) B ≤ ε ↔
      (∀ x ∈ A, Metric.infDist x B ≤ ε) ∧ (∀ y ∈ B, Metric.infDist y A ≤ ε) := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ (Metric.infDist_le_hausdorffDist_of_mem hx
      (hausdorffEDist_ne_top A B)).trans h, fun y hy ↦ ?_⟩,
    fun ⟨hA, hB⟩ ↦ Metric.hausdorffDist_le_of_infDist hε hA hB⟩
  rw [Metric.hausdorffDist_comm] at h
  exact (Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_ne_top B A)).trans h

/-- Every `a ∈ A` admits a nearest neighbor `b ∈ B` within `Metric.hausdorffDist A B`. -/
theorem exists_mem_dist_le_hausdorffDist (A B : NonemptyCompacts X) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, dist a b ≤ Metric.hausdorffDist (A : Set X) B := by
  obtain ⟨b, hb, hinf⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  exact ⟨b, hb, hinf ▸ Metric.infDist_le_hausdorffDist_of_mem ha (hausdorffEDist_ne_top A B)⟩

/-- Characterization of `Metric.hausdorffDist A B ≤ ε` (`0 ≤ ε`) via `ε`-witness pairs. -/
theorem hausdorffDist_le_iff_exists {A B : NonemptyCompacts X} {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.hausdorffDist (A : Set X) B ≤ ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b ≤ ε) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hA, hB⟩ ↦
      Metric.hausdorffDist_le_of_mem_dist hε hA fun b hb ↦
        let ⟨a, ha, hab⟩ := hB b hb; ⟨a, ha, by rwa [dist_comm]⟩⟩
  · obtain ⟨b, hb, hab⟩ := exists_mem_dist_le_hausdorffDist A B ha; exact ⟨b, hb, hab.trans h⟩
  · obtain ⟨a, ha, hba⟩ := exists_mem_dist_le_hausdorffDist B A hb
    rw [Metric.hausdorffDist_comm, dist_comm] at hba; exact ⟨a, ha, hba.trans h⟩

/-- Characterization of `Metric.hausdorffDist A B < ε` via two-sided strict `ε`-witness pairs. -/
theorem hausdorffDist_lt_iff_exists {A B : NonemptyCompacts X} {ε : ℝ} :
    Metric.hausdorffDist (A : Set X) B < ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b < ε) := by
  rw [hausdorffDist_lt_iff]
  simp_rw [Metric.infDist_lt_iff B.nonempty, Metric.infDist_lt_iff A.nonempty]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hA, fun b hb ↦ let ⟨a, ha, h⟩ := hB b hb; ⟨a, ha, by rwa [dist_comm]⟩⟩,
    fun ⟨hA, hB⟩ ↦ ⟨hA, fun b hb ↦ let ⟨a, ha, h⟩ := hB b hb; ⟨a, ha, by rwa [dist_comm]⟩⟩⟩

end PseudoMetricDist

section MetricDist

variable {X : Type*} [MetricSpace X]

/-- Characterization of `dist A B < ε` on `NonemptyCompacts X` via pointwise `Metric.infDist`. -/
theorem dist_lt_iff {A B : NonemptyCompacts X} {ε : ℝ} :
    dist A B < ε ↔ (∀ x ∈ A, Metric.infDist x B < ε) ∧ (∀ y ∈ B, Metric.infDist y A < ε) := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact hausdorffDist_lt_iff

/-- Characterization of `dist A B ≤ ε` (`0 ≤ ε`) on `NonemptyCompacts X` via `Metric.infDist`. -/
theorem dist_le_iff {A B : NonemptyCompacts X} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔ (∀ x ∈ A, Metric.infDist x B ≤ ε) ∧ (∀ y ∈ B, Metric.infDist y A ≤ ε) := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact hausdorffDist_le_iff hε

/-- Every point `a ∈ A` admits a point `b ∈ B` at distance at most `dist A B`. -/
theorem exists_mem_dist_le (A B : NonemptyCompacts X) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, dist a b ≤ dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact exists_mem_dist_le_hausdorffDist A B ha

/-- Characterization of `dist A B ≤ ε` (`0 ≤ ε`) on `NonemptyCompacts X` via witness pairs. -/
theorem dist_le_iff_exists {A B : NonemptyCompacts X} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b ≤ ε) := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact hausdorffDist_le_iff_exists hε

/-- Characterization of `dist A B < ε` on `NonemptyCompacts X` via strict witness pairs. -/
theorem dist_lt_iff_exists {A B : NonemptyCompacts X} {ε : ℝ} :
    dist A B < ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b < ε) := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact hausdorffDist_lt_iff_exists

end MetricDist

/-! ### Part 2: Density of Finite Nonempty Subsets in `NonemptyCompacts X` -/

section FinsetCarrier

variable {X : Type*} [TopologicalSpace X]

/-- Package a nonempty finite set `F : Finset X` as an element of `NonemptyCompacts X`. -/
@[expose] def ofFinset (F : Finset X) (hF : F.Nonempty) : NonemptyCompacts X :=
  ⟨⟨(F : Set X), F.finite_toSet.isCompact⟩, hF⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.NonemptyCompacts.ofFinset`. -/
theorem ofFinset_def (F : Finset X) (hF : F.Nonempty) :
    ofFinset F hF = ⟨⟨(F : Set X), F.finite_toSet.isCompact⟩, hF⟩ := rfl

/-- The underlying set of `ofFinset F hF` is `(F : Set X)`. -/
@[simp, grind =] theorem coe_ofFinset (F : Finset X) (hF : F.Nonempty) :
    (ofFinset F hF : Set X) = (F : Set X) := rfl

/-- Membership in `ofFinset F hF` coincides with membership in `F`. -/
@[simp, grind =] theorem mem_ofFinset {F : Finset X} (hF : F.Nonempty) {x : X} :
    x ∈ ofFinset F hF ↔ x ∈ F := Iff.rfl

/-- Packaging `{x}` via `ofFinset` equals `{x} : NonemptyCompacts X`. -/
@[simp, grind =] theorem ofFinset_singleton (x : X) :
    ofFinset ({x} : Finset X) (Finset.singleton_nonempty x) = ({x} : NonemptyCompacts X) := by
  ext y; simp

end FinsetCarrier

section FiniteDensity

/-- Every `A : NonemptyCompacts X` in a pseudometric space admits a nonempty finite subset
`F ⊆ A` within Hausdorff distance `< ε` of `A` for any `ε > 0`. -/
theorem exists_finset_subset_dist_lt {X : Type*} [PseudoMetricSpace X]
    (A : NonemptyCompacts X) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, F.Nonempty ∧ (F : Set X) ⊆ A ∧
      Metric.hausdorffDist (F : Set X) A < ε := by
  classical
  obtain ⟨t, htA, ht_fin, ht_cov⟩ := A.isCompact.finite_cover_balls (half_pos hε)
  have ht_ne : t.Nonempty :=
    let ⟨_, hxA⟩ := A.nonempty; let ⟨y, hy⟩ := Set.mem_iUnion₂.mp (ht_cov hxA); ⟨y, hy.1⟩
  let F : Finset X := ht_fin.toFinset
  have hF_sub : (F : Set X) ⊆ A := fun x hx ↦ htA (by simpa [F, ht_fin.mem_toFinset] using hx)
  refine ⟨F, ht_fin.toFinset_nonempty.mpr ht_ne, hF_sub, ?_⟩
  have hle : Metric.hausdorffDist (F : Set X) A ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
      (fun x hx ↦ ⟨x, hF_sub hx, by simpa using (half_pos hε).le⟩) fun y hy ↦ ?_
    obtain ⟨x, hx_t, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact ⟨x, by simpa [F, ht_fin.mem_toFinset] using hx_t, (Metric.mem_ball.mp hyx).le⟩
  exact hle.trans_lt (half_lt_self hε)

variable {X : Type*} [MetricSpace X]

/-- Every `A : NonemptyCompacts X` is approximated within `< ε` by a finite member. -/
theorem exists_finite_dist_lt (A : NonemptyCompacts X) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : NonemptyCompacts X, (B : Set X).Finite ∧ dist B A < ε := by
  obtain ⟨F, hF_ne, -, hF_dist⟩ := exists_finset_subset_dist_lt A hε
  exact ⟨ofFinset F hF_ne, F.finite_toSet,
    by rwa [TopologicalSpace.NonemptyCompacts.dist_eq, coe_ofFinset]⟩

/-- The finite-subset embedding into `NonemptyCompacts X` has dense range. -/
theorem denseRange_ofFinset :
    DenseRange (fun p : {F : Finset X // F.Nonempty} ↦ ofFinset p.1 p.2) := by
  rw [Metric.denseRange_iff]
  intro A ε hε
  obtain ⟨F, hF_ne, -, hF_dist⟩ := exists_finset_subset_dist_lt A hε
  exact ⟨⟨F, hF_ne⟩, by rwa [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq, coe_ofFinset]⟩

/-- Metric-space proof that finite nonempty compact subsets are dense in `NonemptyCompacts X`
(complementing Mathlib's Vietoris-topological `NonemptyCompacts.dense_setOfPred_finite`). -/
theorem dense_setOf_finite_of_metric :
    Dense {A : NonemptyCompacts X | (A : Set X).Finite} := by
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨B, hB_fin, hB_dist⟩ := exists_finite_dist_lt A hε
  exact ⟨B, hB_dist, hB_fin⟩

end FiniteDensity

/-! ### Part 3: Diameter Lipschitzness, Continuity, and Non-Point Openness -/

section DiamContinuity

section PseudoMetricDiam

variable {X : Type*} [PseudoMetricSpace X]

/-- Any `A : NonemptyCompacts X` attains `Metric.diam A` at a pair of points `x, y ∈ A`. -/
theorem exists_mem_dist_eq_diam (A : NonemptyCompacts X) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = Metric.diam (A : Set X) := by
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (A.isCompact.prod A.isCompact).exists_isMaxOn
    (A.nonempty.prod A.nonempty) continuous_dist.continuousOn
  exact ⟨x, hxy.1, y, hxy.2, le_antisymm
    (Metric.dist_le_diam_of_mem A.isCompact.isBounded hxy.1 hxy.2)
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ hmax (Set.mk_mem_prod ha hb))⟩

private lemma diam_le_diam_add_two_mul_hausdorffDist (A B : NonemptyCompacts X) :
    Metric.diam (A : Set X) ≤ Metric.diam (B : Set X) + 2 * Metric.hausdorffDist (A : Set X) B := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hdiam⟩ := exists_mem_dist_eq_diam A
  obtain ⟨y₁, hy₁, hy₁_le⟩ := exists_mem_dist_le_hausdorffDist A B hx₁
  obtain ⟨y₂, hy₂, hy₂_le⟩ := exists_mem_dist_le_hausdorffDist A B hx₂
  calc
    Metric.diam (A : Set X) = dist x₁ x₂ := hdiam.symm
    _ ≤ dist x₁ y₁ + dist y₁ y₂ + dist y₂ x₂ := dist_triangle4 x₁ y₁ y₂ x₂
    _ ≤ Metric.hausdorffDist (A : Set X) B + Metric.diam (B : Set X) +
          Metric.hausdorffDist (A : Set X) B :=
        add_le_add (add_le_add hy₁_le
          (Metric.dist_le_diam_of_mem B.isCompact.isBounded hy₁ hy₂)) (by rwa [dist_comm])
    _ = Metric.diam (B : Set X) + 2 * Metric.hausdorffDist (A : Set X) B := by ring

/-- Pseudometric Hausdorff-distance `2`-Lipschitz bound for diameter. -/
theorem abs_diam_sub_diam_le_hausdorffDist (A B : NonemptyCompacts X) :
    |Metric.diam (A : Set X) - Metric.diam (B : Set X)| ≤
      2 * Metric.hausdorffDist (A : Set X) B := by
  refine abs_sub_le_iff.mpr ⟨by linarith [diam_le_diam_add_two_mul_hausdorffDist A B], ?_⟩
  have hBA := diam_le_diam_add_two_mul_hausdorffDist B A
  rw [Metric.hausdorffDist_comm] at hBA; linarith

/-- On a pseudometric space `X`, `Metric.diam` is uniformly continuous on `NonemptyCompacts X`. -/
theorem uniformContinuous_diam :
    UniformContinuous (fun A : NonemptyCompacts X ↦ Metric.diam (A : Set X)) := by
  rw [Metric.uniformity_basis_dist.uniformity_nonemptyCompacts.uniformContinuous_iff
    Metric.uniformity_basis_dist]
  refine fun ε hε ↦ ⟨ε / 3, by positivity, fun A B ⟨hAB, hBA⟩ ↦ ?_⟩
  have hhd : Metric.hausdorffDist (A : Set X) B ≤ ε / 3 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨y, hy, hxy⟩ := hAB hx; exact ⟨y, hy, (show dist x y < ε / 3 from hxy).le⟩
    · obtain ⟨x, hx, hxy⟩ := hBA hy
      exact ⟨x, hx, (by rw [dist_comm]; exact (show dist x y < ε / 3 from hxy).le)⟩
  have habs : |Metric.diam (A : Set X) - Metric.diam (B : Set X)| ≤ 2 * (ε / 3) :=
    (abs_diam_sub_diam_le_hausdorffDist A B).trans (mul_le_mul_of_nonneg_left hhd zero_le_two)
  rw [Set.mem_ofPred_eq, Real.dist_eq]; linarith

/-- On a pseudometric space `X`, `Metric.diam` is continuous on `NonemptyCompacts X`. -/
theorem continuous_diam :
    Continuous (fun A : NonemptyCompacts X ↦ Metric.diam (A : Set X)) :=
  uniformContinuous_diam.continuous

end PseudoMetricDiam

section MetricDiam

variable {X : Type*} [MetricSpace X]

/-- Quantitative `2`-Lipschitz estimate `|Metric.diam A - Metric.diam B| ≤ 2 * dist A B`. -/
theorem abs_diam_sub_diam_le (A B : NonemptyCompacts X) :
    |Metric.diam (A : Set X) - Metric.diam (B : Set X)| ≤ 2 * dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]; exact abs_diam_sub_diam_le_hausdorffDist A B

/-- `Metric.diam` is `2`-Lipschitz on `NonemptyCompacts X` with respect to the Hausdorff metric. -/
theorem lipschitzWith_two_diam :
    LipschitzWith 2 (fun A : NonemptyCompacts X ↦ Metric.diam (A : Set X)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using abs_diam_sub_diam_le A B

/-- A nonempty compact subset of a metric space has positive diameter iff it is nontrivial. -/
theorem diam_pos_iff_nontrivial (A : NonemptyCompacts X) :
    0 < Metric.diam (A : Set X) ↔ (A : Set X).Nontrivial := by
  refine ⟨fun hpos ↦ ?_, fun hnt ↦ Metric.diam_pos hnt A.isCompact.isBounded⟩
  by_contra hnot
  rw [Set.not_nontrivial_iff] at hnot
  rw [Metric.diam_subsingleton hnot] at hpos
  exact lt_irrefl 0 hpos

/-- A nonempty compact subset of a metric space has zero diameter iff it is a subsingleton. -/
theorem diam_eq_zero_iff_subsingleton (A : NonemptyCompacts X) :
    Metric.diam (A : Set X) = 0 ↔ (A : Set X).Subsingleton := by
  rw [← not_iff_not, ← Set.not_nontrivial_iff, not_not, ← diam_pos_iff_nontrivial]
  exact Metric.diam_nonneg.lt_iff_ne'.symm

end MetricDiam

/-- In any Hausdorff space `X`, the locus of nontrivial nonempty compact sets is open in
`NonemptyCompacts X`. -/
theorem isOpen_setOf_nontrivial {X : Type*} [TopologicalSpace X] [T2Space X] :
    IsOpen {A : NonemptyCompacts X | (A : Set X).Nontrivial} := by
  rw [isOpen_iff_forall_mem_open]
  intro A hA
  obtain ⟨x, hx, y, hy, hxy⟩ := hA
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  refine ⟨{B : NonemptyCompacts X | ((B : Set X) ∩ U).Nonempty} ∩
      {B : NonemptyCompacts X | ((B : Set X) ∩ V).Nonempty}, ?_,
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).inter
        (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV),
      ⟨⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩⟩⟩
  rintro B ⟨⟨a, haB, haU⟩, ⟨b, hbB, hbV⟩⟩
  exact ⟨a, haB, b, hbB, fun hab ↦ hUV.notMem_of_mem_left haU (hab ▸ hbV)⟩

end DiamContinuity

/-! ### Part 4: Isometries, Scalar Dilations, Closed Balls, and Diameter-Half Approximations -/

section IsometryMap

/-- Pushforward `NonemptyCompacts.map f` along an isometry `f : X → Y` is an isometry. -/
theorem isometry_map {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} (hf : Isometry f) :
    Isometry (fun A : NonemptyCompacts X ↦ A.map f hf.continuous) :=
  fun _ _ ↦ Metric.hausdorffEDist_image hf

/-- Pushforward along an isometry preserves the diameter of a nonempty compact subset. -/
theorem diam_map_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (A : NonemptyCompacts X) :
    Metric.diam ((A.map f hf.continuous : NonemptyCompacts Y) : Set Y) =
      Metric.diam (A : Set X) := by rw [NonemptyCompacts.coe_map, hf.diam_image]

end IsometryMap

section SMulAction

section ConstSMul

variable {α V : Type*} [TopologicalSpace V] [SMul α V] [ContinuousConstSMul α V]

/-- Pointwise scalar action `c • A` on `TopologicalSpace.NonemptyCompacts V`. -/
@[expose] def smul (c : α) (A : NonemptyCompacts V) : NonemptyCompacts V :=
  ⟨⟨c • (A : Set V), A.isCompact.smul c⟩, A.nonempty.smul_set⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.NonemptyCompacts.smul`. -/
theorem smul_def (c : α) (A : NonemptyCompacts V) :
    smul c A = ⟨⟨c • (A : Set V), A.isCompact.smul c⟩, A.nonempty.smul_set⟩ := rfl

/-- `SMul` instance on `TopologicalSpace.NonemptyCompacts V` induced by pointwise scaling. -/
scoped instance instSMul : SMul α (NonemptyCompacts V) where smul := smul

/-- The underlying set of `c • A` is `c • (A : Set V)`. -/
@[scoped simp, scoped grind =] theorem coe_smul (c : α) (A : NonemptyCompacts V) :
    ((c • A : NonemptyCompacts V) : Set V) = c • (A : Set V) := rfl

/-- Membership in `c • A` holds iff the element is `c • y` for some `y ∈ A`. -/
@[scoped simp, scoped grind =] theorem mem_smul {c : α} {A : NonemptyCompacts V} {x : V} :
    x ∈ c • A ↔ ∃ y ∈ A, c • y = x := Set.mem_smul_set

/-- Scaling a singleton `{x}` yields `{c • x}`. -/
@[scoped simp, scoped grind =] theorem smul_singleton (c : α) (x : V) :
    c • ({x} : NonemptyCompacts V) = {c • x} := by ext y; simp

end ConstSMul

open scoped PaperLib.TopologicalSpace.NonemptyCompacts in
/-- `MulAction` instance on `TopologicalSpace.NonemptyCompacts V`. -/
scoped instance instMulAction {α V : Type*} [Monoid α] [TopologicalSpace V]
    [MulAction α V] [ContinuousConstSMul α V] : MulAction α (NonemptyCompacts V) :=
  SetLike.coe_injective.mulAction _ coe_smul

open scoped PaperLib.TopologicalSpace.NonemptyCompacts in
/-- Scaling any nonempty compact set by `0` collapses it to `{0}`. -/
@[scoped simp, scoped grind =] theorem zero_smul_eq_singleton {α V : Type*} [Zero α] [Zero V]
    [TopologicalSpace V] [SMulWithZero α V] [ContinuousConstSMul α V] (A : NonemptyCompacts V) :
    (0 : α) • A = ({(0 : V)} : NonemptyCompacts V) :=
  NonemptyCompacts.ext (Set.zero_smul_set A.nonempty)

end SMulAction

section NormedSMul

open scoped PaperLib.TopologicalSpace.NonemptyCompacts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma dist_smul_le (c : ℝ) (A B : NonemptyCompacts V) :
    dist (c • A) (c • B) ≤ |c| * dist A B := by
  refine (dist_le_iff_exists (mul_nonneg (abs_nonneg c) dist_nonneg)).mpr ⟨?_, ?_⟩
  · intro x hx; rcases mem_smul.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := exists_mem_dist_le A B ha
    refine ⟨c • b, mem_smul.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hab (abs_nonneg c)
  · intro y hy; rcases mem_smul.mp hy with ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hba⟩ := exists_mem_dist_le B A hb
    rw [dist_comm B A, dist_comm b a] at hba
    refine ⟨c • a, mem_smul.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hba (abs_nonneg c)

/-- Homogeneity of Hausdorff distance under scalar dilation:
`dist (c • A) (c • B) = |c| * dist A B`. -/
theorem dist_smul (c : ℝ) (A B : NonemptyCompacts V) :
    dist (c • A) (c • B) = |c| * dist A B := by
  refine le_antisymm (dist_smul_le c A B) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := dist_smul_le c⁻¹ (c • A) (c • B)
    rwa [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div,
      le_div_iff₀' hc_pos] at h1

/-- Homogeneity of diameter under scalar dilation: `Metric.diam (c • A) = |c| * Metric.diam A`. -/
theorem diam_smul (c : ℝ) (A : NonemptyCompacts V) :
    Metric.diam ((c • A : NonemptyCompacts V) : Set V) = |c| * Metric.diam (A : Set V) := by
  rw [coe_smul, _root_.diam_smul₀, Real.norm_eq_abs]

/-- If `c i → 0`, then `c i • A` converges in the Hausdorff metric to `{0}`. -/
theorem tendsto_smul_singleton_zero {ι : Type*} {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (A : NonemptyCompacts V) :
    Tendsto (fun i ↦ c i • A) l (𝓝 ({(0 : V)} : NonemptyCompacts V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : (fun i ↦ dist (c i • A) ({(0 : V)} : NonemptyCompacts V)) =
      fun i ↦ |c i| * dist A ({(0 : V)} : NonemptyCompacts V) := by
    ext i
    have hs : c i • ({(0 : V)} : NonemptyCompacts V) = {0} := by rw [smul_singleton, smul_zero]
    conv_lhs => rw [← hs, dist_smul]
  rw [hdist]; simpa using hc.abs.mul_const (dist A ({(0 : V)} : NonemptyCompacts V))

/-- Contracting `A` by `(k + 1)⁻¹` converges in `NonemptyCompacts V` to `{0}`. -/
theorem tendsto_inv_nat_smul_singleton_zero (A : NonemptyCompacts V) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • A) atTop (𝓝 ({(0 : V)} : NonemptyCompacts V)) :=
  tendsto_smul_singleton_zero
    (by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0))) A

end NormedSMul

section ClosedBall

section ProperClosedBall

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- Closed metric ball `Metric.closedBall x r` (`r : ℝ≥0`) packaged in `NonemptyCompacts X`. -/
@[expose] def closedBall (x : X) (r : ℝ≥0) : NonemptyCompacts X :=
  ⟨⟨Metric.closedBall x r, isCompact_closedBall x r⟩, ⟨x, Metric.mem_closedBall_self r.coe_nonneg⟩⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.NonemptyCompacts.closedBall`. -/
theorem closedBall_def (x : X) (r : ℝ≥0) :
    closedBall x r =
      ⟨⟨Metric.closedBall x r, isCompact_closedBall x r⟩,
        ⟨x, Metric.mem_closedBall_self r.coe_nonneg⟩⟩ := rfl

/-- The underlying set of `NonemptyCompacts.closedBall x r` is `Metric.closedBall x r`. -/
@[simp, grind =] theorem coe_closedBall (x : X) (r : ℝ≥0) :
    (closedBall x r : Set X) = Metric.closedBall x r := rfl

/-- Membership in `NonemptyCompacts.closedBall x r` holds iff `dist y x ≤ r`. -/
@[simp, grind =] theorem mem_closedBall {x y : X} {r : ℝ≥0} :
    y ∈ closedBall x r ↔ dist y x ≤ r := Metric.mem_closedBall

end ProperClosedBall

private lemma exists_mem_closedBall_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y a : E} {r s : ℝ} (hs : 0 ≤ s) (ha : dist a x ≤ r) :
    ∃ b ∈ Metric.closedBall y s, dist a b ≤ dist x y + max (r - s) 0 := by
  by_cases hle : dist a x ≤ s
  · refine ⟨a - x + y, ?_, ?_⟩
    · rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
    · rw [dist_eq_norm, show a - (a - x + y) = x - y by abel, ← dist_eq_norm]
      exact le_add_of_nonneg_right (le_max_right _ _)
  · push Not at hle
    have hax_pos : 0 < dist a x := lt_of_le_of_lt hs hle
    let t : ℝ := s / dist a x
    have ht_nn : 0 ≤ t := div_nonneg hs hax_pos.le
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hax_pos).mpr hle.le)
    refine ⟨y + t • (a - x), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht_nn, ← dist_eq_norm]
      simp only [t]; rw [div_mul_cancel₀ _ hax_pos.ne']
    · have hdiff : a - (y + t • (a - x)) = (x - y) + (1 - t) • (a - x) := by
        rw [sub_smul, one_smul]; abel
      calc dist a (y + t • (a - x))
          = ‖(x - y) + (1 - t) • (a - x)‖ := by rw [dist_eq_norm, hdiff]
        _ ≤ ‖x - y‖ + ‖(1 - t) • (a - x)‖ := norm_add_le _ _
        _ = dist x y + (1 - t) * dist a x := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn, ← dist_eq_norm, ← dist_eq_norm]
        _ = dist x y + (dist a x - s) := by
            simp only [t]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hax_pos.ne']
        _ ≤ dist x y + max (r - s) 0 := add_le_add le_rfl ((sub_le_sub_right ha s).trans
            (le_max_left _ _))

section NormedProperClosedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Every compact closed ball `NonemptyCompacts.closedBall x r` in a normed space is convex. -/
theorem convex_closedBall (x : E) (r : ℝ≥0) : Convex ℝ (closedBall x r : Set E) := by
  rw [coe_closedBall]; exact _root_.convex_closedBall x (r : ℝ)

/-- Hausdorff distance between closed balls satisfies
`dist (closedBall x r) (closedBall y s) ≤ dist x y + |(r : ℝ) - s|`. -/
theorem dist_closedBall_le (x y : E) (r s : ℝ≥0) :
    dist (closedBall x r) (closedBall y s) ≤ dist x y + |(r : ℝ) - s| := by
  refine (dist_le_iff_exists (add_nonneg dist_nonneg (abs_nonneg _))).mpr
    ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := exists_mem_closedBall_dist_le s.coe_nonneg (mem_closedBall.mp ha)
    exact ⟨b, mem_closedBall.mpr hb,
      hab.trans (add_le_add le_rfl (max_le (le_abs_self _) (abs_nonneg _)))⟩
  · obtain ⟨a, ha, hba⟩ := exists_mem_closedBall_dist_le r.coe_nonneg (mem_closedBall.mp hb)
    rw [dist_comm b a, dist_comm y x] at hba
    exact ⟨a, mem_closedBall.mpr ha, hba.trans (add_le_add le_rfl
      (by rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)))⟩

/-- The closed-ball map `(x, r) ↦ NonemptyCompacts.closedBall x r` is `2`-Lipschitz. -/
theorem lipschitzWith_two_closedBall :
    LipschitzWith 2 (fun p : E × ℝ≥0 ↦ closedBall p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  calc dist (closedBall p.1 p.2) (closedBall q.1 q.2)
      ≤ dist p.1 q.1 + |(p.2 : ℝ) - q.2| := dist_closedBall_le p.1 q.1 p.2 q.2
    _ = dist p.1 q.1 + dist p.2 q.2 := by rw [NNReal.dist_eq]
    _ ≤ dist p q + dist p q := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = (2 : ℝ≥0) * dist p q := by norm_num; ring

/-- The closed-ball map `(x, r) ↦ NonemptyCompacts.closedBall x r` is continuous on `E × ℝ≥0`. -/
@[continuity, fun_prop] theorem continuous_closedBall :
    Continuous (fun p : E × ℝ≥0 ↦ closedBall p.1 p.2) :=
  lipschitzWith_two_closedBall.continuous

/-- **Diameter-half ball approximation**: for any `A : NonemptyCompacts E` and `x₀ ∈ A`,
`dist A (closedBall x₀ (diam A / 2)) ≤ diam A / 2`. -/
theorem dist_closedBall_diam_half_le (A : NonemptyCompacts E) {x₀ : E} (hx₀ : x₀ ∈ A) :
    dist A
        (closedBall x₀ ⟨Metric.diam (A : Set E) / 2, div_nonneg Metric.diam_nonneg zero_le_two⟩) ≤
      Metric.diam (A : Set E) / 2 := by
  let R : ℝ≥0 := ⟨Metric.diam (A : Set E) / 2, div_nonneg Metric.diam_nonneg zero_le_two⟩
  refine (dist_le_iff_exists (div_nonneg Metric.diam_nonneg zero_le_two)).mpr ⟨fun a ha ↦ ?_,
    fun b hb ↦ ⟨x₀, hx₀, by rw [dist_comm]; exact mem_closedBall.mp hb⟩⟩
  obtain ⟨b, hb, hab⟩ := exists_mem_closedBall_dist_le (y := x₀) (s := (R : ℝ)) R.coe_nonneg
    (Metric.dist_le_diam_of_mem A.isCompact.isBounded ha hx₀)
  have hmax : max (Metric.diam (A : Set E) - (R : ℝ)) 0 = Metric.diam (A : Set E) / 2 := by
    rw [show (R : ℝ) = Metric.diam (A : Set E) / 2 from rfl,
      show Metric.diam (A : Set E) - Metric.diam (A : Set E) / 2 =
        Metric.diam (A : Set E) / 2 by ring]
    exact max_eq_left (div_nonneg Metric.diam_nonneg zero_le_two)
  exact ⟨b, mem_closedBall.mpr hb, by rwa [dist_self, zero_add, hmax] at hab⟩

end NormedProperClosedBall
end ClosedBall

/-! ### Part 5: Concrete `[Nontrivial]` and `ℝ` Positive & Sharpness Witnesses -/

section Witnesses

/-- Closed real interval `[a, b]` (`a ≤ b`) as an element of `NonemptyCompacts ℝ`. -/
@[expose] def icc (a b : ℝ) (hab : a ≤ b) : NonemptyCompacts ℝ :=
  ⟨⟨Icc a b, isCompact_Icc⟩, nonempty_Icc.mpr hab⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.NonemptyCompacts.icc`. -/
theorem icc_def (a b : ℝ) (hab : a ≤ b) :
    icc a b hab = ⟨⟨Icc a b, isCompact_Icc⟩, nonempty_Icc.mpr hab⟩ := rfl

/-- The underlying set of `icc a b hab` is `Set.Icc a b`. -/
@[simp, grind =] theorem coe_icc (a b : ℝ) (hab : a ≤ b) : (icc a b hab : Set ℝ) = Icc a b := rfl

/-- Membership in `icc a b hab` holds iff `a ≤ x ∧ x ≤ b`. -/
@[simp, grind =] theorem mem_icc {a b : ℝ} (hab : a ≤ b) {x : ℝ} :
    x ∈ icc a b hab ↔ a ≤ x ∧ x ≤ b := Iff.rfl

/-- Diameter of `icc a b hab` equals `b - a`. -/
theorem diam_icc (a b : ℝ) (hab : a ≤ b) :
    Metric.diam (icc a b hab : Set ℝ) = b - a := by rw [coe_icc, Real.diam_Icc hab]

/-- In any nontrivial metric space `X`, distinct singletons witness positive Hausdorff distance and
positive union diameter. -/
theorem exists_dist_pos_and_diam_sup_pos {X : Type*} [MetricSpace X] [Nontrivial X] :
    ∃ A B : NonemptyCompacts X,
      0 < dist A B ∧ 0 < Metric.diam ((A ⊔ B : NonemptyCompacts X) : Set X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨{x}, {y}, by simp [dist_pos.mpr hxy, TopologicalSpace.NonemptyCompacts.dist_eq],
    (diam_pos_iff_nontrivial _).mpr ⟨x, by simp, y, by simp, hxy⟩⟩

/-- On `ℝ`, `dist {0} {1} = 1`. -/
theorem dist_singleton_zero_one_eq_one :
    dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) = 1 := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton,
    NonemptyCompacts.coe_singleton, Metric.hausdorffDist_singleton, Real.dist_eq]
  norm_num

/-- Sharpness positive witness: `dist {0} {1} ≤ 1` and its witness-pair characterization holds. -/
theorem dist_singleton_zero_one_le_one :
    dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) ≤ 1 ∧
      ((∀ a ∈ ({(0 : ℝ)} : NonemptyCompacts ℝ),
          ∃ b ∈ ({(1 : ℝ)} : NonemptyCompacts ℝ), dist a b ≤ 1) ∧
        (∀ b ∈ ({(1 : ℝ)} : NonemptyCompacts ℝ),
          ∃ a ∈ ({(0 : ℝ)} : NonemptyCompacts ℝ), dist a b ≤ 1)) :=
  have hle : dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) ≤ 1 := by
    rw [dist_singleton_zero_one_eq_one]
  ⟨hle, (dist_le_iff_exists zero_le_one).mp hle⟩

/-- Sharpness negative witness: `¬ dist {0} {1} < 1`, separating `<` from `≤`. -/
theorem not_dist_singleton_zero_one_lt_one :
    ¬ dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) < 1 := by
  rw [dist_singleton_zero_one_eq_one]; exact lt_irrefl 1

/-- Explicit Hausdorff distance between `[0, 1]` and `[0, 3]` on `ℝ`: `dist [0, 1] [0, 3] = 2`. -/
theorem dist_icc_zero_one_zero_three_eq_two :
    dist (icc 0 1 zero_le_one) (icc 0 3 (by norm_num)) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (dist_le_iff_exists (by norm_num)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨ha0, ha1⟩ := (mem_icc zero_le_one).mp ha
      exact ⟨a, (mem_icc (by norm_num)).mpr ⟨ha0, by linarith⟩, by simp⟩
    · obtain ⟨hb0, hb3⟩ := (mem_icc (by norm_num)).mp hb
      rcases le_total b 1 with hb1 | hb1
      · exact ⟨b, (mem_icc zero_le_one).mpr ⟨hb0, hb1⟩, by simp⟩
      · exact ⟨1, (mem_icc zero_le_one).mpr ⟨zero_le_one, le_rfl⟩,
          by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb1)]; linarith⟩
  · obtain ⟨a, ha, h3a⟩ := exists_mem_dist_le (icc 0 3 (by norm_num)) (icc 0 1 zero_le_one)
      ((mem_icc (by norm_num)).mpr ⟨by norm_num, le_rfl⟩)
    rw [dist_comm (icc 0 3 _) (icc 0 1 _), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (by linarith [((mem_icc zero_le_one).mp ha).2]))] at h3a
    linarith [((mem_icc zero_le_one).mp ha).2]

/-- Explicit diameter difference and `2`-Lipschitz bound for `[0, 1]` vs `[0, 3]`. -/
theorem abs_diam_icc_zero_one_sub_zero_three :
    |Metric.diam (icc 0 1 zero_le_one : Set ℝ) -
        Metric.diam (icc 0 3 (by norm_num) : Set ℝ)| = 2 ∧
      |Metric.diam (icc 0 1 zero_le_one : Set ℝ) -
          Metric.diam (icc 0 3 (by norm_num) : Set ℝ)| ≤
        2 * dist (icc 0 1 zero_le_one) (icc 0 3 (by norm_num)) :=
  ⟨by rw [diam_icc, diam_icc]; norm_num, abs_diam_sub_diam_le _ _⟩

/-- Sharpness of the Lipschitz constant `2` in `abs_diam_sub_diam_le` on `{0}` vs `[-1, 1]`. -/
theorem abs_diam_singleton_zero_sub_closedBall_one :
    dist ({(0 : ℝ)} : NonemptyCompacts ℝ) (closedBall (0 : ℝ) 1) = 1 ∧
      |Metric.diam (({(0 : ℝ)} : NonemptyCompacts ℝ) : Set ℝ) -
          Metric.diam (closedBall (0 : ℝ) 1 : Set ℝ)| =
        2 * dist ({(0 : ℝ)} : NonemptyCompacts ℝ) (closedBall (0 : ℝ) 1) := by
  have hcb : (closedBall (0 : ℝ) 1 : Set ℝ) = Icc (-1) 1 := by
    rw [coe_closedBall, Real.closedBall_eq_Icc]; norm_num
  have hdist : dist ({(0 : ℝ)} : NonemptyCompacts ℝ) (closedBall (0 : ℝ) 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine (dist_le_iff_exists zero_le_one).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · rw [NonemptyCompacts.mem_singleton] at ha; subst ha
        exact ⟨0, mem_closedBall.mpr (by simp), by simp⟩
      · exact ⟨0, (NonemptyCompacts.mem_singleton 0 0).mpr rfl,
          by rw [dist_comm]; exact mem_closedBall.mp hb⟩
    · obtain ⟨a, ha, h1a⟩ := exists_mem_dist_le (closedBall (0 : ℝ) 1) {(0 : ℝ)}
        (mem_closedBall.mpr (by norm_num : dist (1 : ℝ) 0 ≤ 1))
      rw [NonemptyCompacts.mem_singleton] at ha; subst ha
      rw [dist_comm (closedBall (0 : ℝ) 1) {(0 : ℝ)}, Real.dist_eq] at h1a; simpa using h1a
  exact ⟨hdist, by rw [hdist, NonemptyCompacts.coe_singleton, Metric.diam_singleton, hcb,
    Real.diam_Icc (by norm_num)]; norm_num⟩

/-- Explicit finite-set density witness on `ℝ`: `{0, 1 / 2, 1} ⊆ [0, 1]` approximates `[0, 1]`
within `< 1 / 2`. -/
theorem dist_ofFinset_half_icc_zero_one_lt :
    let F : Finset ℝ := {0, 1 / 2, 1}
    have hF : F.Nonempty := ⟨0, by simp [F]⟩
    (ofFinset F hF : Set ℝ) ⊆ (icc 0 1 zero_le_one : Set ℝ) ∧
      dist (ofFinset F hF) (icc 0 1 zero_le_one) < 1 / 2 := by
  intro F hF
  refine ⟨fun x hx ↦ ?_, lt_of_le_of_lt ?_ (by norm_num : (1 / 4 : ℝ) < 1 / 2)⟩
  · simp only [coe_ofFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, F] at hx
    rcases hx with rfl | rfl | rfl <;> exact (mem_icc zero_le_one).mpr (by norm_num)
  · refine (dist_le_iff_exists (by norm_num)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [mem_ofFinset hF, Finset.mem_insert, Finset.mem_singleton, F] at ha
      refine ⟨a, ?_, by simp⟩
      rcases ha with rfl | rfl | rfl <;> exact (mem_icc zero_le_one).mpr (by norm_num)
    · obtain ⟨hb0, hb1⟩ := (mem_icc zero_le_one).mp hb
      rcases le_total b (1 / 4) with hb_q1 | hb_q1
      · exact ⟨0, (mem_ofFinset hF).mpr (by simp [F]),
          by rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb0)]; linarith⟩
      · rcases le_total b (3 / 4) with hb_q3 | hb_q3
        · exact ⟨1 / 2, (mem_ofFinset hF).mpr (by simp [F]),
            by rw [dist_comm, Real.dist_eq, abs_le]; constructor <;> linarith⟩
        · exact ⟨1, (mem_ofFinset hF).mpr (by simp [F]),
            by rw [dist_comm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb1)]; linarith⟩

/-- Negative finiteness witness: `[0, 1]` is infinite. -/
theorem icc_zero_one_not_finite :
    icc 0 1 zero_le_one ∉ {A : NonemptyCompacts ℝ | (A : Set ℝ).Finite} := by
  rw [Set.mem_ofPred_eq, coe_icc]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ?_ ?_
  · intro m n hmn
    have hinv : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by simpa only [one_div] using hmn
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp hinv))
  · intro n; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- Positive finiteness witness: `ofFinset {0, 1 / 2, 1}` is finite. -/
theorem ofFinset_half_finite :
    let F : Finset ℝ := {0, 1 / 2, 1}
    ofFinset F ⟨0, by simp [F]⟩ ∈ {A : NonemptyCompacts ℝ | (A : Set ℝ).Finite} :=
  ({0, 1 / 2, 1} : Finset ℝ).finite_toSet

/-- Explicit distance along contracting dilations of `[0, 2]`:
`dist ((k + 1)⁻¹ • [0, 2]) {0} = 2 / (k + 1)`. -/
theorem dist_inv_nat_smul_icc_zero_two (k : ℕ) :
    dist (((k + 1 : ℝ)⁻¹) • icc 0 2 (by norm_num)) ({(0 : ℝ)} : NonemptyCompacts ℝ) =
      2 / (k + 1 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
  have hdist0 : dist (icc 0 2 (by norm_num)) ({(0 : ℝ)} : NonemptyCompacts ℝ) = 2 := by
    refine le_antisymm ?_ ?_
    · refine (dist_le_iff_exists (by norm_num)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · exact ⟨0, (NonemptyCompacts.mem_singleton 0 0).mpr rfl, by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ((mem_icc (by norm_num)).mp ha).1]
          exact ((mem_icc (by norm_num)).mp ha).2⟩
      · rw [NonemptyCompacts.mem_singleton] at hb; subst hb
        exact ⟨0, (mem_icc (by norm_num)).mpr ⟨le_rfl, by norm_num⟩, by simp⟩
    · obtain ⟨b, hb, h2b⟩ := exists_mem_dist_le (icc 0 2 (by norm_num)) {(0 : ℝ)}
        ((mem_icc (by norm_num)).mpr ⟨by norm_num, le_rfl⟩)
      rw [NonemptyCompacts.mem_singleton] at hb; subst hb; simpa [Real.dist_eq] using h2b
  have hs : ((k + 1 : ℝ)⁻¹) • ({(0 : ℝ)} : NonemptyCompacts ℝ) = {0} := by
    rw [smul_singleton, smul_zero]
  conv_lhs => rw [← hs, dist_smul, hdist0]
  rw [abs_of_pos hk_pos]; ring

/-- Contracting dilation witness on `[0, 2]`: `(k + 1)⁻¹ • [0, 2] → {0}`. -/
theorem tendsto_inv_nat_smul_icc_zero_two :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • icc 0 2 (by norm_num)) atTop
      (𝓝 ({(0 : ℝ)} : NonemptyCompacts ℝ)) :=
  tendsto_inv_nat_smul_singleton_zero (icc 0 2 (by norm_num))

/-- Positive openness witness: `[0, 1]` has diameter `1` and lies in the nontrivial locus. -/
theorem icc_zero_one_nontrivial :
    Metric.diam (icc 0 1 zero_le_one : Set ℝ) = 1 ∧
      icc 0 1 zero_le_one ∈ {A : NonemptyCompacts ℝ | (A : Set ℝ).Nontrivial} := by
  have hdiam : Metric.diam (icc 0 1 zero_le_one : Set ℝ) = 1 := by rw [diam_icc]; ring
  exact ⟨hdiam, by rw [Set.mem_ofPred_eq, ← diam_pos_iff_nontrivial, hdiam]; exact zero_lt_one⟩

/-- Negative openness witness: `{0}` has diameter `0` and lies outside the nontrivial locus. -/
theorem singleton_zero_not_nontrivial :
    Metric.diam (({(0 : ℝ)} : NonemptyCompacts ℝ) : Set ℝ) = 0 ∧
      ({(0 : ℝ)} : NonemptyCompacts ℝ) ∉ {A : NonemptyCompacts ℝ | (A : Set ℝ).Nontrivial} := by
  have hdiam : Metric.diam (({(0 : ℝ)} : NonemptyCompacts ℝ) : Set ℝ) = 0 := by simp
  exact ⟨hdiam, by rw [Set.mem_ofPred_eq, ← diam_pos_iff_nontrivial, hdiam]; exact lt_irrefl 0⟩

/-- Sharpness witness for `dist_closedBall_diam_half_le`: for `A = [0, 2]` and `x₀ = 0 ∈ A`,
`dist A (closedBall 0 1) = 1 = diam A / 2`. -/
theorem dist_icc_zero_two_closedBall_zero_one :
    dist (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1) =
        Metric.diam (icc 0 2 (by norm_num) : Set ℝ) / 2 ∧
      ¬ dist (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1) <
        Metric.diam (icc 0 2 (by norm_num) : Set ℝ) / 2 := by
  have hdiam : Metric.diam (icc 0 2 (by norm_num) : Set ℝ) / 2 = 1 := by rw [diam_icc]; norm_num
  have hle : dist (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1) ≤ 1 := by
    have h := dist_closedBall_diam_half_le (icc 0 2 (by norm_num))
      ((mem_icc (by norm_num)).mpr ⟨le_rfl, by norm_num⟩)
    have hR : (⟨Metric.diam (icc 0 2 (by norm_num) : Set ℝ) / 2,
        div_nonneg Metric.diam_nonneg zero_le_two⟩ : ℝ≥0) = 1 := Subtype.ext hdiam
    rwa [hR, hdiam] at h
  have hge : 1 ≤ dist (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1) := by
    obtain ⟨b, hb, h2b⟩ := exists_mem_dist_le (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1)
      ((mem_icc (by norm_num)).mpr ⟨by norm_num, le_rfl⟩)
    have hb_le : b ≤ 1 := by
      have := mem_closedBall.mp hb; rw [Real.dist_eq, sub_zero, abs_le] at this
      exact_mod_cast this.2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by linarith))] at h2b; linarith
  have heq : dist (icc 0 2 (by norm_num)) (closedBall (0 : ℝ) 1) = 1 := le_antisymm hle hge
  exact ⟨by rw [heq, hdiam], by rw [heq, hdiam]; exact lt_irrefl 1⟩

end Witnesses
end PaperLib.TopologicalSpace.NonemptyCompacts
