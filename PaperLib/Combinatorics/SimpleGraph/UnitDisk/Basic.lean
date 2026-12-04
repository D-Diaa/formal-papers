/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unit Disk Graphs and Planar Separated Point Extraction

Planar Blichfeldt extraction of `2`-separated subsets from finite `1`-separated point sets in
`ℝ²` via the minimal-distance-`3` hexagonal close-packing lattice, together with unit disk
representations of simple graphs, their equivalence with threshold-`1` geometric graphs and
`SimpleGraph.IsUnitDiskGraph`, independent-set `1`-separation, extended graph-distance lower
bounds, closure operations, and benchmark realizations and obstructions (`cycleGraph 6` and
`completeBipartiteGraph (Fin 1) (Fin 10)`).

## Main definitions

- `PaperLib.SimpleGraph.IsUnitDiskRep`: predicate asserting that `p : V → ℝ²` is a unit disk
  representation of a simple graph `G` (`G.Adj u v ↔ dist (p u) (p v) ≤ 1` for `u ≠ v`).

## Main results

- **Planar separated subset extraction (`PaperLib.EuclideanGeometry`)**:
  - `PaperLib.EuclideanGeometry.exists_isSeparated_two_subset_of_isSeparated_one`: every finite
    `1`-separated subset `X ⊆ ℝ²` contains a `2`-separated subset `Y ⊆ X` with
    `π / (18 * √3) * X.ncard ≤ Y.ncard`.
  - `PaperLib.EuclideanGeometry.exists_isSeparated_two_finset_of_isSeparated_one`: `Finset`
    specialization of planar `2`-separated subset extraction.
  - `PaperLib.EuclideanGeometry.eighteen_mul_sqrt_three_div_pi_lt_ten`: strict numerical bound
    `18 * √3 / π < 10`.
- **Unit disk representations and closure properties (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.isUnitDiskRep_def`, `PaperLib.SimpleGraph.isUnitDiskRep_iff`,
    `PaperLib.SimpleGraph.isUnitDiskRep_iff_eq_geometricGraph`,
    `PaperLib.SimpleGraph.eq_geometricGraph_one_iff_isUnitDiskRep`,
    `PaperLib.SimpleGraph.isUnitDiskGraph_iff_exists_isUnitDiskRep`.
  - `PaperLib.SimpleGraph.IsUnitDiskRep.dist_le_one_of_adj`,
    `PaperLib.SimpleGraph.IsUnitDiskRep.one_lt_dist_of_not_adj`,
    `PaperLib.SimpleGraph.IsUnitDiskRep.injOn_of_isIndepSet`,
    `PaperLib.SimpleGraph.IsUnitDiskRep.isSeparated_one_image_of_isIndepSet`,
    `PaperLib.SimpleGraph.IsUnitDiskRep.three_le_edist_of_two_lt_dist`.
  - `PaperLib.SimpleGraph.IsUnitDiskGraph.induce`,
    `PaperLib.SimpleGraph.Iso.isUnitDiskGraph_iff`,
    `PaperLib.SimpleGraph.isUnitDiskGraph_top`,
    `PaperLib.SimpleGraph.isUnitDiskGraph_bot_fin`,
    `PaperLib.SimpleGraph.IsUnitDiskGraph.sum`.
  - `PaperLib.SimpleGraph.isUnitDiskGraph_cycleGraph_six`,
    `PaperLib.SimpleGraph.not_isUnitDiskGraph_completeBipartiteGraph_one_ten`.

## References

- B. N. Clark, C. J. Colbourn, and D. S. Johnson, *Unit disk graphs*,
  Discrete Mathematics **86** (1990), 165–177. DOI: `10.1016/0012-365x(90)90358-o`.
- H. Breu and D. G. Kirkpatrick, *Unit disk graph recognition is NP-hard*,
  Computational Geometry **9** (1998), 3–24. DOI: `10.1016/s0925-7721(97)00014-x`.
- J. Pach and P. K. Agarwal, *Combinatorial Geometry*, John Wiley & Sons, 1995.
  DOI: `10.1002/9781118033203`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics **212**,
  Springer, 2002. DOI: `10.1007/978-1-4613-0039-7`.
- A. Dumitrescu and J. Pach, *Minimum Clique Partition in Unit Disk Graphs*,
  Graphs and Combinatorics **27** (2011), 399–411. DOI: `10.1007/s00373-011-1026-1`.
- M. R. Cerioli, L. Faria, T. O. Ferreira, and F. Protti, *On minimum clique partition and
  maximum independent set on unit disk graphs and penny graphs: complexity and approximation*,
  Electronic Notes in Discrete Mathematics **18** (2004), 73–79.
  DOI: `10.1016/j.endm.2004.06.012`.
-/

public section

open scoped ENNReal

/-! ### 1. Planar Blichfeldt extraction of `2`-separated subsets -/

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

section PlanarSeparatedExtraction

private theorem disjoint_ball_half_of_one_lt_dist {E : Type*} [PseudoMetricSpace E]
    {x y : E} (hd : 1 < dist x y) :
    Disjoint (Metric.ball x (1 / 2)) (Metric.ball y (1 / 2)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball] at hzx hzy
  have htri : dist x y < 1 := calc
    dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ = dist z x + dist z y := by rw [dist_comm x z]
    _ < 1 / 2 + 1 / 2 := add_lt_add hzx hzy
    _ = 1 := by norm_num
  linarith

private theorem volume_ball_fin_two_eq_ofReal (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two x r, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm]

/-- **Planar Blichfeldt Extraction**: every finite `1`-separated subset `X ⊆ ℝ²` contains a
`2`-separated subset `Y ⊆ X` of cardinality at least `π / (18 * √3) * X.ncard`. -/
theorem exists_isSeparated_two_subset_of_isSeparated_one
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hfin : X.Finite) (hsep : Metric.IsSeparated 1 X) :
    ∃ Y ⊆ X, Metric.IsSeparated 2 Y ∧
      Real.pi / (18 * Real.sqrt 3) * (X.ncard : ℝ) ≤ (Y.ncard : ℝ) := by
  classical
  have hsep_dist : X.Pairwise fun x y ↦ 1 < dist x y := by
    intro x hx y hy hne
    have hed : (1 : ℝ≥0∞) < ENNReal.ofReal (dist x y) := by
      simpa [edist_dist] using hsep hx hy hne
    have hpos : 0 < dist x y := by
      by_contra hle
      simp [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hed
    rw [← ENNReal.ofReal_one] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hed
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := hfin.toFinset
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin 2))) = X := hfin.coe_toFinset
  have hF_card : F.card = X.ncard := by rw [← hF_coe, Set.ncard_coe_finset]
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ x ∈ F, Metric.ball x (1 / 2)
  have hΩm : MeasurableSet Ω := Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_ball
  have hdisjF : (F : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      fun x ↦ Metric.ball x (1 / 2) := by
    rw [hF_coe]
    exact fun x hx y hy hne ↦ disjoint_ball_half_of_one_lt_dist (hsep_dist hx hy hne)
  have hvolΩ : MeasureTheory.volume Ω = ENNReal.ofReal ((X.ncard : ℝ) * (Real.pi / 4)) := by
    rw [MeasureTheory.measure_biUnion_finset hdisjF fun _ _ ↦ measurableSet_ball]
    have hterm : ∀ x : EuclideanSpace ℝ (Fin 2),
        MeasureTheory.volume (Metric.ball x (1 / 2)) = ENNReal.ofReal (Real.pi / 4) := fun x ↦ by
      rw [volume_ball_fin_two_eq_ofReal x (by norm_num)]
      exact congrArg ENNReal.ofReal (by ring)
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, hF_card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hΩfin : MeasureTheory.volume Ω < ⊤ := by
    rw [hvolΩ]
    exact ENNReal.ofReal_lt_top
  have hΩreal : MeasureTheory.volume.real Ω = (X.ncard : ℝ) * (Real.pi / 4) := by
    rw [MeasureTheory.measureReal_def, hvolΩ, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨b, hLfin, hLcard⟩ :=
    exists_scaledPlanarHexLattice_shift_ncard_ge (r := 3 / 2) (by norm_num) hΩm hΩfin
  rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at hLfin hLcard
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (· + b) '' scaledPlanarHexLattice 3
  let L : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ S
  have hpackS : IsSpherePacking (3 / 2) S := by
    have hpack3 := isSpherePacking_scaledPlanarHexLattice (d := 3) (by norm_num)
    exact hpack3.image_isometry (isometry_add_right b)
  let Y : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ X | ∃ z ∈ S, z ∈ Metric.ball x (1 / 2)}
  have hYX : Y ⊆ X := fun _ hx ↦ hx.1
  have hYfin : Y.Finite := hfin.subset hYX
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if hx : ∃ z ∈ S, z ∈ Metric.ball x (1 / 2) then hx.choose else 0
  have hsub_LfY : L ⊆ f '' Y := by
    rintro z ⟨hzΩ, hzS⟩
    rcases Set.mem_iUnion₂.mp hzΩ with ⟨x, hxF, hzx⟩
    have hxX : x ∈ X := hfin.mem_toFinset.mp hxF
    have hex : ∃ w ∈ S, w ∈ Metric.ball x (1 / 2) := ⟨z, hzS, hzx⟩
    refine ⟨x, ⟨hxX, hex⟩, ?_⟩
    have hfx : f x = hex.choose := by simp only [f, hex, ↓reduceDIte]
    have hfS : f x ∈ S := hfx ▸ hex.choose_spec.1
    have hfB : f x ∈ Metric.ball x (1 / 2) := hfx ▸ hex.choose_spec.2
    by_contra hne
    have h3le : 2 * (3 / 2) ≤ dist (f x) z := hpackS.dist_le hfS hzS hne
    rw [Metric.mem_ball] at hfB hzx
    have hlt1 : dist (f x) z < 1 := calc
      dist (f x) z ≤ dist (f x) x + dist x z := dist_triangle (f x) x z
      _ = dist (f x) x + dist z x := by rw [dist_comm x z]
      _ < 1 / 2 + 1 / 2 := add_lt_add hfB hzx
      _ = 1 := by norm_num
    linarith
  have hLY_ncard : L.ncard ≤ Y.ncard :=
    (Set.ncard_le_ncard hsub_LfY (hYfin.image f)).trans (Set.ncard_image_le hYfin)
  have hYsep : Metric.IsSeparated 2 Y := by
    intro x₁ hx₁ x₂ hx₂ hne
    rcases hx₁.2 with ⟨z₁, hz₁S, hz₁B⟩
    rcases hx₂.2 with ⟨z₂, hz₂S, hz₂B⟩
    have hdisj₁₂ : Disjoint (Metric.ball x₁ (1 / 2)) (Metric.ball x₂ (1 / 2)) :=
      disjoint_ball_half_of_one_lt_dist (hsep_dist hx₁.1 hx₂.1 hne)
    have hz_ne : z₁ ≠ z₂ := fun h ↦
      Set.disjoint_left.mp hdisj₁₂ hz₁B (h ▸ hz₂B)
    have h3le : 2 * (3 / 2) ≤ dist z₁ z₂ := hpackS.dist_le hz₁S hz₂S hz_ne
    rw [Metric.mem_ball] at hz₁B hz₂B
    have htri : dist z₁ z₂ ≤ dist z₁ x₁ + dist x₁ x₂ + dist z₂ x₂ := by
      simpa [dist_comm x₂ z₂] using dist_triangle4 z₁ x₁ x₂ z₂
    have h2lt : 2 < dist x₁ x₂ := by linarith
    rw [edist_dist]
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      _ < ENNReal.ofReal (dist x₁ x₂) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2lt
  refine ⟨Y, hYX, hYsep, ?_⟩
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlhs : Real.pi / (18 * Real.sqrt 3) * (X.ncard : ℝ) =
      MeasureTheory.volume.real Ω / (2 * Real.sqrt 3 * (3 / 2) ^ 2) := by
    rw [hΩreal]
    field_simp [h3_ne]
    ring
  exact (hlhs.trans_le hLcard).trans (Nat.cast_le.mpr hLY_ncard)

/-- Finite-set version of
`PaperLib.EuclideanGeometry.exists_isSeparated_two_subset_of_isSeparated_one`: every `1`-separated
`Finset` in `ℝ²` contains a `2`-separated subset of cardinality at least
`π / (18 * √3) * X.card`. -/
theorem exists_isSeparated_two_finset_of_isSeparated_one
    {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : Metric.IsSeparated 1 (X : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ Y ⊆ X, Metric.IsSeparated 2 (Y : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Real.pi / (18 * Real.sqrt 3) * (X.card : ℝ) ≤ (Y.card : ℝ) := by
  obtain ⟨S, hSX, hSsep, hScard⟩ :=
    exists_isSeparated_two_subset_of_isSeparated_one X.finite_toSet hsep
  have hSfin : S.Finite := X.finite_toSet.subset hSX
  refine ⟨hSfin.toFinset, ?_, ?_, ?_⟩
  · rw [← Finset.coe_subset, hSfin.coe_toFinset]
    exact hSX
  · rwa [hSfin.coe_toFinset]
  · rw [Set.ncard_coe_finset] at hScard
    have hcardY : (hSfin.toFinset.card : ℝ) = (S.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset, hSfin.coe_toFinset]
    linarith

/-- The reciprocal planar Blichfeldt extraction constant `18 * √3 / π` is strictly less than
`10`. -/
theorem eighteen_mul_sqrt_three_div_pi_lt_ten :
    18 * Real.sqrt 3 / Real.pi < 10 := by
  rw [div_lt_iff₀ Real.pi_pos]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsq : (18 * Real.sqrt 3) ^ 2 < (31.4 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : 18 * Real.sqrt 3 < 31.4 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  linarith

end PlanarSeparatedExtraction

end PaperLib.EuclideanGeometry

/-! ### 2. Unit disk representations and unit disk graphs -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section UnitDiskRep

variable {V W : Type*}

/-- A map `p : V → ℝ²` is a **unit disk representation** of a simple graph `G` if distinct
vertices `u ≠ v` are adjacent in `G` if and only if `Dist.dist (p u) (p v) ≤ 1`. -/
def IsUnitDiskRep (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ Dist.dist (p u) (p v) ≤ 1)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsUnitDiskRep`. -/
theorem isUnitDiskRep_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsUnitDiskRep G p = ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ Dist.dist (p u) (p v) ≤ 1) := by
  rfl

/-- Pointwise characterization of `PaperLib.SimpleGraph.IsUnitDiskRep`. -/
theorem isUnitDiskRep_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsUnitDiskRep G p ↔ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ Dist.dist (p u) (p v) ≤ 1) := by
  rfl

/-- `p` is a unit disk representation of `G` if and only if `G` equals the threshold-`1`
geometric graph `geometricGraph p 1`. -/
theorem isUnitDiskRep_iff_eq_geometricGraph {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsUnitDiskRep G p ↔ G = geometricGraph p 1 := by
  rw [isUnitDiskRep_iff, _root_.SimpleGraph.ext_iff]
  constructor
  · intro h
    ext u v
    rw [geometricGraph_adj]
    by_cases huv : u = v
    · subst huv; simp
    · exact ⟨fun hadj ↦ ⟨huv, (h huv).mp hadj⟩, fun ⟨_, hd⟩ ↦ (h huv).mpr hd⟩
  · intro h u v huv
    have hadj := congrFun (congrFun h u) v
    simp only [eq_iff_iff, geometricGraph_adj] at hadj
    exact hadj.trans (and_iff_right huv)

/-- Symmetry of `PaperLib.SimpleGraph.isUnitDiskRep_iff_eq_geometricGraph`. -/
theorem eq_geometricGraph_one_iff_isUnitDiskRep {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} :
    G = geometricGraph p 1 ↔ IsUnitDiskRep G p :=
  isUnitDiskRep_iff_eq_geometricGraph.symm

/-- `G` is a unit disk graph if and only if it admits a unit disk representation in `ℝ²`. -/
theorem isUnitDiskGraph_iff_exists_isUnitDiskRep (G : SimpleGraph V) :
    G.IsUnitDiskGraph ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsUnitDiskRep G p := by
  rw [isUnitDiskGraph_iff]
  exact exists_congr fun _ ↦ eq_geometricGraph_one_iff_isUnitDiskRep

/-- Adjacent vertices in a unit disk representation lie at Euclidean distance at most `1`. -/
theorem IsUnitDiskRep.dist_le_one_of_adj {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsUnitDiskRep G p) {u v : V}
    (hadj : G.Adj u v) : Dist.dist (p u) (p v) ≤ 1 := by
  exact (hp hadj.ne).mp hadj

/-- Distinct non-adjacent vertices in a unit disk representation lie at Euclidean distance
strictly greater than `1`. -/
theorem IsUnitDiskRep.one_lt_dist_of_not_adj {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsUnitDiskRep G p) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 1 < Dist.dist (p u) (p v) := by
  exact lt_of_not_ge fun hle ↦ hnadj ((hp hne).mpr hle)

/-- Every unit disk representation of `G` is injective on every independent set of `G`. -/
theorem IsUnitDiskRep.injOn_of_isIndepSet {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsUnitDiskRep G p) {I : Set V}
    (hI : G.IsIndepSet I) : Set.InjOn p I := by
  intro u hu v hv hpuv
  by_contra hne
  have hd : 1 < Dist.dist (p u) (p v) := hp.one_lt_dist_of_not_adj hne (hI hu hv hne)
  rw [hpuv, _root_.dist_self] at hd
  linarith

/-- The image of any independent set of `G` under a unit disk representation is `1`-separated in
`ℝ²`. -/
theorem IsUnitDiskRep.isSeparated_one_image_of_isIndepSet {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsUnitDiskRep G p) {I : Set V}
    (hI : G.IsIndepSet I) : Metric.IsSeparated 1 (p '' I) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  have huv : u ≠ v := fun h ↦ hne (congrArg p h)
  have hd : 1 < Dist.dist (p u) (p v) := hp.one_lt_dist_of_not_adj huv (hI hu hv huv)
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd

/-- If two vertices in a unit disk representation have Euclidean distance strictly greater than
`2`, then their extended shortest-walk distance in `G` is at least `3`. -/
theorem IsUnitDiskRep.three_le_edist_of_two_lt_dist {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} {u v : V} (hp : IsUnitDiskRep G p)
    (hd : 2 < Dist.dist (p u) (p v)) : 3 ≤ G.edist u v := by
  have h2lt : 2 < G.edist u v := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [_root_.dist_self] at hd
      linarith
    · intro hadj
      linarith [hp.dist_le_one_of_adj hadj]
    · rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_commonNeighbors] at hw
      have htri : Dist.dist (p u) (p v) ≤ Dist.dist (p u) (p w) + Dist.dist (p w) (p v) :=
        _root_.dist_triangle (p u) (p w) (p v)
      have h1 : Dist.dist (p u) (p w) ≤ 1 := hp.dist_le_one_of_adj hw.1
      have h2 : Dist.dist (p w) (p v) ≤ 1 := hp.dist_le_one_of_adj hw.2.symm
      linarith
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt h2lt

/-! #### Closure properties of `SimpleGraph.IsUnitDiskGraph` -/

/-- Induced subgraphs of a unit disk graph are unit disk graphs. -/
theorem IsUnitDiskGraph.induce {G : SimpleGraph V} (hG : G.IsUnitDiskGraph) (s : Set V) :
    (G.induce s).IsUnitDiskGraph := by
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep] at hG ⊢
  rcases hG with ⟨p, hp⟩
  exact ⟨fun u ↦ p u.1, fun u v hne ↦ hp (Subtype.coe_ne_coe.mpr hne)⟩

/-- Being a unit disk graph is invariant under graph isomorphism. -/
theorem Iso.isUnitDiskGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsUnitDiskGraph ↔ H.IsUnitDiskGraph :=
  ⟨_root_.SimpleGraph.IsUnitDiskGraph.congr e, _root_.SimpleGraph.IsUnitDiskGraph.congr e.symm⟩

/-- Every complete graph `⊤` is a unit disk graph. -/
theorem isUnitDiskGraph_top : (⊤ : SimpleGraph V).IsUnitDiskGraph := by
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep]
  exact ⟨fun _ ↦ 0, fun _ _ hne ↦ by simp [hne]⟩

/-- Every finite edgeless graph `⊥` on `Fin n` is a unit disk graph. -/
theorem isUnitDiskGraph_bot_fin (n : ℕ) : (⊥ : SimpleGraph (Fin n)).IsUnitDiskGraph := by
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep]
  let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![2 * (i : ℝ), 0]
  refine ⟨p, fun i j hne ↦ ?_⟩
  simp only [bot_adj, false_iff, not_le]
  have hij : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
      have hle' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hle
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
      have hle' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hle
      rw [abs_of_pos (by linarith)]
      linarith
  have hcoord : |(p i - p j) 0| ≤ Dist.dist (p i) (p j) := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p i - p j) 0
  have heval : |(p i - p j) 0| = 2 * |(i : ℝ) - (j : ℝ)| := by
    simp only [p, PiLp.sub_apply, Matrix.cons_val_zero, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- The disjoint sum `G ⊕g H` of two unit disk graphs on finite vertex types is a unit disk
graph. -/
theorem IsUnitDiskGraph.sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsUnitDiskGraph) (hH : H.IsUnitDiskGraph) : (G ⊕g H).IsUnitDiskGraph := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep] at hG hH ⊢
  rcases hG with ⟨p, hp⟩
  rcases hH with ⟨q, hq⟩
  let MV : ℝ := ∑ v : V, ‖p v‖
  let MW : ℝ := ∑ w : W, ‖q w‖
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![MV + MW + 2, 0]
  have hcross : ∀ (v : V) (w : W), 1 < Dist.dist (p v) (q w + s) := fun v w ↦ by
    have hpv : |(p v) 0| ≤ MV := by
      have h1 : |(p v) 0| ≤ ‖p v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p v) 0
      exact h1.trans (Finset.single_le_sum (fun u _ ↦ norm_nonneg (p u)) (Finset.mem_univ v))
    have hqw : |(q w) 0| ≤ MW := by
      have h1 : |(q w) 0| ≤ ‖q w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q w) 0
      exact h1.trans (Finset.single_le_sum (fun u _ ↦ norm_nonneg (q u)) (Finset.mem_univ w))
    have hcoord : |((q w + s) - p v) 0| ≤ Dist.dist (p v) (q w + s) := by
      rw [_root_.dist_comm, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((q w + s) - p v) 0
    have heval : ((q w + s) - p v) 0 = (q w) 0 + (MV + MW + 2) - (p v) 0 := by
      simp [s]
    have hge2 : 2 ≤ ((q w + s) - p v) 0 := by
      rw [heval]
      linarith [(abs_le.mp hpv).2, (abs_le.mp hqw).1]
    have habs2 : 2 ≤ |((q w + s) - p v) 0| := hge2.trans (le_abs_self _)
    linarith
  refine ⟨Sum.elim p (fun w ↦ q w + s), ?_⟩
  rintro (u | u) (v | v) hne
  · simp only [sum_adj_inl, Sum.elim_inl]
    exact hp fun h ↦ hne (congrArg Sum.inl h)
  · simp only [not_adj_sum_inl_inr, Sum.elim_inl, Sum.elim_inr, false_iff, not_le]
    exact hcross u v
  · simp only [sum_adj, Sum.elim_inr, Sum.elim_inl, false_iff, not_le]
    rw [_root_.dist_comm]
    exact hcross v u
  · simp only [sum_adj_inr, Sum.elim_inr, dist_add_right]
    exact hq fun h ↦ hne (congrArg Sum.inr h)

end UnitDiskRep

/-! #### Benchmark positive and negative witnesses -/

section Benchmarks

private noncomputable def hexCyclePoint : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | 3 => WithLp.toLp 2 ![-1, 0]
  | 4 => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
  | 5 => WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]

private theorem dist_le_one_fin_two_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    Dist.dist x y ≤ 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  have hsq : Dist.dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  constructor
  · intro h
    nlinarith [_root_.dist_nonneg (x := x) (y := y)]
  · intro h
    nlinarith [_root_.dist_nonneg (x := x) (y := y)]

/-- Positive connected non-complete benchmark witness: the `6`-cycle `cycleGraph 6` is a unit
disk graph, realized by the vertices of a regular hexagon of circumradius `1`. -/
theorem isUnitDiskGraph_cycleGraph_six : (cycleGraph 6).IsUnitDiskGraph := by
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep]
  refine ⟨hexCyclePoint, fun u v hne ↦ ?_⟩
  rw [dist_le_one_fin_two_iff]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases u <;> fin_cases v <;> dsimp only at hne ⊢
  all_goals
    first
    | exact absurd rfl hne
    | refine ⟨?_, ?_⟩
      · first
        | (intro hadj; exact absurd hadj (by decide))
        | (intro _
           simp only [hexCyclePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
           ring_nf
           try rw [h3]
           norm_num)
      · first
        | (intro _; decide)
        | (intro hle
           exfalso
           simp only [hexCyclePoint, PiLp.toLp_apply, Matrix.cons_val_zero,
             Matrix.cons_val_one] at hle
           ring_nf at hle
           try rw [h3] at hle
           norm_num at hle)

/-- Negative benchmark witness: the star graph `completeBipartiteGraph (Fin 1) (Fin 10)`
($K_{1,10}$) is not a unit disk graph, since `10` pairwise disjoint open disks of radius `1 / 2`
(total area `10 * π / 4`) cannot fit inside an open disk of radius `3 / 2` (area `9 * π / 4`). -/
theorem not_isUnitDiskGraph_completeBipartiteGraph_one_ten :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 10)).IsUnitDiskGraph := by
  rw [isUnitDiskGraph_iff_exists_isUnitDiskRep]
  rintro ⟨p, hp⟩
  let c : Fin 1 ⊕ Fin 10 := Sum.inl 0
  let q : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun i ↦ p (Sum.inr i)
  have hle1 : ∀ i : Fin 10, Dist.dist (p c) (q i) ≤ 1 := fun i ↦
    hp.dist_le_one_of_adj (Or.inl ⟨rfl, rfl⟩)
  have hgt1 : ∀ ⦃i j : Fin 10⦄, i ≠ j → 1 < Dist.dist (q i) (q j) := fun i j hij ↦
    hp.one_lt_dist_of_not_adj (Sum.inr_injective.ne hij) (by simp)
  have hdisj : ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint
      fun i ↦ Metric.ball (q i) (1 / 2) := fun i _ j _ hij ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have htri : Dist.dist (q i) (q j) < 1 := calc
      Dist.dist (q i) (q j) ≤ Dist.dist (q i) z + Dist.dist z (q j) :=
        _root_.dist_triangle (q i) z (q j)
      _ = Dist.dist z (q i) + Dist.dist z (q j) := by rw [_root_.dist_comm (q i) z]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
    linarith [hgt1 hij]
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin 10)), Metric.ball (q i) (1 / 2)) ⊆
      Metric.ball (p c) (3 / 2) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨i, _, hzi⟩
    rw [Metric.mem_ball] at hzi ⊢
    calc Dist.dist z (p c) ≤ Dist.dist z (q i) + Dist.dist (q i) (p c) :=
          _root_.dist_triangle z (q i) (p c)
      _ = Dist.dist z (q i) + Dist.dist (p c) (q i) := by rw [_root_.dist_comm (q i) (p c)]
      _ < 1 / 2 + 1 := add_lt_add_of_lt_of_le hzi (hle1 i)
      _ = 3 / 2 := by norm_num
  have hvol_le : MeasureTheory.volume
      (⋃ i ∈ (Finset.univ : Finset (Fin 10)), Metric.ball (q i) (1 / 2)) ≤
      MeasureTheory.volume (Metric.ball (p c) (3 / 2)) :=
    MeasureTheory.measure_mono hsub
  rw [MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball] at hvol_le
  have hball_half : ∀ i : Fin 10,
      MeasureTheory.volume (Metric.ball (q i) (1 / 2)) = ENNReal.ofReal (Real.pi / 4) :=
    fun i ↦ by
      rw [EuclideanSpace.volume_ball_fin_two (q i) (1 / 2),
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)
  have hball_three_half :
      MeasureTheory.volume (Metric.ball (p c) (3 / 2)) = ENNReal.ofReal (9 * Real.pi / 4) := by
    rw [EuclideanSpace.volume_ball_fin_two (p c) (3 / 2),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  simp_rw [hball_half] at hvol_le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, Nat.cast_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), hball_three_half] at hvol_le
  have hreal_le : 10 * (Real.pi / 4) ≤ 9 * Real.pi / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  nlinarith [Real.pi_pos]

end Benchmarks

end PaperLib.SimpleGraph
