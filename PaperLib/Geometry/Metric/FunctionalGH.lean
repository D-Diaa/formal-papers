/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Metric.GromovHausdorff.ApproxIsometry
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Functional Gromov–Hausdorff Distance, Approximation, and Sliceability

This module develops the general theory of nonempty compact metric Borel spaces equipped with
the Gromov–Hausdorff topology, continuous real-valued functions with varying compact metric
domain, the functional Gromov–Hausdorff distance $d_{\mathrm{GH}^0}$ in both its
$\varepsilon$-isometry formulation (`PaperLib.GromovHausdorff.ghZeroDist`) and its
Chazal–Cohen-Steiner–Guibas–Mémoli–Oudot correspondence pseudometric formulation
(`PaperLib.GromovHausdorff.corrGHZeroDist`), Lee–Morales approximate inversion of
$\varepsilon$-isometries, finite metric approximation in the Gromov–Hausdorff space, and locally
sliceable fibrewise sets.

## Main definitions

- `PaperLib.GromovHausdorff.CompactMetricSpace`: bundled nonempty compact metric Borel spaces
  with the Gromov–Hausdorff pseudometric (`PaperLib.GromovHausdorff.dist_eq_ghDist`), together
  with constructors `ofSet`, `unitInterval`, `unitCube`, `ofFinite`, and `ofFiniteSet`.
- `PaperLib.GromovHausdorff.ghApproxDist`: approximate-isometry Gromov–Hausdorff distance via
  bilateral $\varepsilon$-isometries.
- `PaperLib.GromovHausdorff.CompactContinuousMap`, `PaperLib.GromovHausdorff.domainMap`:
  continuous real-valued functions on varying compact metric Borel domains and the domain
  projection.
- `PaperLib.GromovHausdorff.ghZeroDist`, `PaperLib.GromovHausdorff.corrGHZeroDist`:
  $\varepsilon$-isometry and correspondence functional Gromov–Hausdorff distances on
  `CompactContinuousMap`.
- `PaperLib.GromovHausdorff.IsLocallySliceableMap`,
  `PaperLib.GromovHausdorff.IsLocallySliceableOver`,
  `PaperLib.GromovHausdorff.IsLocallySliceableFamily`: locally sliceable maps and fibrewise
  families.

## Main results

- `PaperLib.GromovHausdorff.ghDist_le_three_halves_mul_ghApproxDist`,
  `PaperLib.GromovHausdorff.ghApproxDist_le_two_mul_ghDist`,
  `PaperLib.GromovHausdorff.mem_nhds_iff_exists_ghApproxDist`: bi-Lipschitz and neighborhood
  equivalence between `ghApproxDist` and `ghDist`.
- `PaperLib.GromovHausdorff.exists_approxInverse_isQuasiIsometry`,
  `PaperLib.GromovHausdorff.exists_finite_ghDist_lt`,
  `PaperLib.GromovHausdorff.dense_finite_compactMetricSpace`: Lee–Morales approximate inversion
  of $\varepsilon$-isometries and density of finite metric spaces in `CompactMetricSpace`.
- `PaperLib.GromovHausdorff.lipschitzWith_one_domainMap`,
  `PaperLib.GromovHausdorff.continuous_domainMap`,
  `PaperLib.GromovHausdorff.ghZeroDist_le_two_mul_corrGHZeroDist`,
  `PaperLib.GromovHausdorff.exists_ghZeroDist_lt_of_corrGHZeroDist_lt`,
  `PaperLib.GromovHausdorff.mem_nhds_iff_exists_ghZeroDist`,
  `PaperLib.GromovHausdorff.dense_iff_forall_ghZeroDist`: pseudometric properties of
  `corrGHZeroDist` and topological equivalence with `ghZeroDist`.
- `PaperLib.GromovHausdorff.isLocallySliceableOver_preimage_iff`,
  `PaperLib.GromovHausdorff.isLocallySliceableFamily_iff`: subspace characterization of preimage
  sliceability and unfolded family sliceability.
- `PaperLib.GromovHausdorff.ghZeroDist_unitInterval_id_const_ge_half`,
  `PaperLib.GromovHausdorff.dist_unitInterval_id_const_ge_half`,
  `PaperLib.GromovHausdorff.isLocallySliceableFamily_finiteDomain`,
  `PaperLib.GromovHausdorff.not_isLocallySliceableMap_Icc_val`: lower-bound and sliceability
  examples.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces* (2007), Birkhäuser,
  doi:10.1007/978-0-8176-4583-0.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry* (2001), Graduate Studies in
  Mathematics 33, AMS, doi:10.1090/gsm/033.
* F. Mémoli, *Gromov–Wasserstein Distances and the Metric Approach to Object Matching* (2011),
  Found. Comput. Math., doi:10.1007/s10208-011-9093-5.
* F. Mémoli, *Some Properties of Gromov–Hausdorff Distances* (2012), Discrete Comput. Geom. 48,
  416–440, doi:10.1007/s00454-012-9406-8.

## Tags

Gromov-Hausdorff distance, functional Gromov-Hausdorff, approximate isometry, local sliceability
-/

public section

open Filter Metric Set GromovHausdorff
open scoped ENNReal Topology

namespace PaperLib.GromovHausdorff

/-! ### Bundled Compact Metric Borel Spaces and Gromov–Hausdorff Pseudometric -/

section CompactMetricSpace

/-- A bundled nonempty compact metric Borel space, used as a varying domain in functional
Gromov–Hausdorff spaces. -/
structure CompactMetricSpace : Type 1 where
  /-- The underlying carrier type. -/
  Carrier : Type
  /-- The metric space structure on `Carrier`. -/
  [metricSpace : MetricSpace Carrier]
  /-- Compactness of `Carrier`. -/
  [compactSpace : CompactSpace Carrier]
  /-- Nonemptiness of `Carrier`. -/
  [nonempty : Nonempty Carrier]
  /-- The measurable space structure on `Carrier`. -/
  [measurableSpace : MeasurableSpace Carrier]
  /-- Compatibility of the measurable structure with the Borel $\sigma$-algebra on `Carrier`. -/
  [borelSpace : BorelSpace Carrier]

/-- Coercion from a `CompactMetricSpace` to its underlying `Type`. -/
instance : CoeSort CompactMetricSpace Type :=
  ⟨fun X ↦ X.Carrier⟩

attribute [instance]
  CompactMetricSpace.metricSpace
  CompactMetricSpace.compactSpace
  CompactMetricSpace.nonempty
  CompactMetricSpace.measurableSpace
  CompactMetricSpace.borelSpace

/-- Constructs a `CompactMetricSpace` from a nonempty compact subset of a metric Borel space. -/
@[expose] def CompactMetricSpace.ofSet {α : Type} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (s : Set α) (hs_comp : IsCompact s) (hs_ne : s.Nonempty) :
    CompactMetricSpace where
  Carrier := s
  metricSpace := inferInstance
  compactSpace := isCompact_iff_compactSpace.mp hs_comp
  nonempty := hs_ne.to_subtype
  measurableSpace := inferInstance
  borelSpace := inferInstance

/-- The compact unit interval $[0, 1] \subseteq \mathbb{R}$ as a `CompactMetricSpace`. -/
@[expose] def CompactMetricSpace.unitInterval : CompactMetricSpace :=
  CompactMetricSpace.ofSet (Icc (0 : ℝ) 1) isCompact_Icc ⟨0, le_rfl, zero_le_one⟩

/-- The compact $n$-dimensional unit cube $[0, 1]^n \subseteq \mathbb{R}^n$ (with the Euclidean
metric) as a `CompactMetricSpace`. -/
noncomputable def CompactMetricSpace.unitCube (n : ℕ) : CompactMetricSpace :=
  CompactMetricSpace.ofSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1}
    (by
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
        have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
            ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc (0 : ℝ) 1 := by
          ext x
          simp
        rw [heq]
        exact isClosed_iInter fun i ↦
          isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
      have hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)) := fun x hx ↦ by
        rw [mem_closedBall, dist_zero_right]
        have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc
            ∑ i : Fin n, (x i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hx i
              nlinarith [hi.1, hi.2]
            _ = n := by simp
        exact Real.le_sqrt_of_sq_le hsq
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))).of_isClosed_subset
        hclosed hsub)
    ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Constructs a `CompactMetricSpace` from a nonempty finite metric Borel type. -/
@[expose] def CompactMetricSpace.ofFinite (α : Type) [MetricSpace α] [Finite α] [Nonempty α]
    [MeasurableSpace α] [BorelSpace α] : CompactMetricSpace where
  Carrier := α
  metricSpace := inferInstance
  compactSpace := Finite.compactSpace
  nonempty := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance

/-- Constructs a `CompactMetricSpace` from a nonempty finite subset of a metric Borel space. -/
@[expose] def CompactMetricSpace.ofFiniteSet {α : Type} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (s : Set α) (hs_fin : s.Finite) (hs_ne : s.Nonempty) : CompactMetricSpace :=
  CompactMetricSpace.ofSet s hs_fin.isCompact hs_ne

/-- Canonical inhabitant of `CompactMetricSpace`, given by `CompactMetricSpace.unitInterval`. -/
instance : Inhabited CompactMetricSpace :=
  ⟨CompactMetricSpace.unitInterval⟩

/-- Pseudometric space structure on `CompactMetricSpace`, induced by the Gromov–Hausdorff embedding
`toGHSpace`. -/
noncomputable instance : PseudoMetricSpace CompactMetricSpace :=
  PseudoMetricSpace.induced (fun X : CompactMetricSpace ↦ toGHSpace X.Carrier) inferInstance

/-- The distance between two `CompactMetricSpace`s equals `GromovHausdorff.ghDist` of their
carriers. -/
@[simp]
theorem dist_eq_ghDist (X Y : CompactMetricSpace) : dist X Y = ghDist X.Carrier Y.Carrier :=
  rfl

end CompactMetricSpace

/-! ### Approximate-Isometry Gromov–Hausdorff Distance -/

section GHApproxDist

private lemma csInf_le_mul_add_of_forall {S S₁ S₂ : Set ℝ} {a : ℝ} (ha : 0 < a)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hle : ∀ ε₁ ∈ S₁, ∀ ε₂ ∈ S₂, sInf S ≤ a * (ε₁ + ε₂)) :
    sInf S ≤ a * (sInf S₁ + sInf S₂) := by
  have hbound₁ : ∀ ε₂ ∈ S₂, sInf S / a - ε₂ ≤ sInf S₁ := fun ε₂ hε₂ ↦
    le_csInf h₁ fun ε₁ hε₁ ↦ sub_le_iff_le_add.2 ((div_le_iff₀' ha).2 (hle ε₁ hε₁ ε₂ hε₂))
  have hbound₂ : sInf S / a - sInf S₁ ≤ sInf S₂ :=
    le_csInf h₂ fun ε₂ hε₂ ↦ sub_le_comm.1 (hbound₁ ε₂ hε₂)
  exact (div_le_iff₀' ha).1 (sub_le_iff_le_add'.1 hbound₂)

/-- The approximate-isometry Gromov–Hausdorff distance between two compact metric spaces $X$ and
$Y$, defined as the infimum of all $\varepsilon > 0$ admitting $\varepsilon$-isometries
$i : X \to Y$ and $j : Y \to X$. -/
noncomputable def ghApproxDist (X Y : CompactMetricSpace) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
    ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j}

/-- Definitional formula for `PaperLib.GromovHausdorff.ghApproxDist`. -/
theorem ghApproxDist_def (X Y : CompactMetricSpace) :
    ghApproxDist X Y = sInf {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
      ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j} := by
  rfl

private lemma const_isQuasiIsometry_one {A B : Type*} [MetricSpace A] [CompactSpace A]
    [Nonempty A] [MetricSpace B] [CompactSpace B] (b₀ : B) {M : ℝ}
    (hA : diam (univ : Set A) ≤ M) (hB : diam (univ : Set B) ≤ M) (hM : 0 ≤ M) :
    Metric.IsQuasiIsometry 1 M (fun _ : A ↦ b₀) := by
  refine isQuasiIsometry_one_iff.2 ⟨hM, fun x x' ↦ ?_, fun y ↦ ?_⟩
  · have hx : dist x x' ≤ M :=
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x')).trans hA
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    exact hx
  · obtain ⟨x₀⟩ := ‹Nonempty A›
    exact ⟨x₀, (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ b₀) (mem_univ y)).trans hB⟩

private lemma ghApproxDistSet_nonempty (X Y : CompactMetricSpace) :
    {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
      ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j}.Nonempty := by
  obtain ⟨x₀⟩ := X.nonempty
  obtain ⟨y₀⟩ := Y.nonempty
  let M : ℝ := max (diam (univ : Set X)) (diam (univ : Set Y)) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_of_le_left diam_nonneg) one_pos
  have hX : diam (univ : Set X) ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hY : diam (univ : Set Y) ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨M, hM, fun _ ↦ y₀, const_isQuasiIsometry_one y₀ hX hY hM.le,
    fun _ ↦ x₀, const_isQuasiIsometry_one x₀ hY hX hM.le⟩

private lemma ghApproxDistSet_bddBelow (X Y : CompactMetricSpace) :
    BddBelow {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
      ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonnegativity of `PaperLib.GromovHausdorff.ghApproxDist`. -/
theorem ghApproxDist_nonneg (X Y : CompactMetricSpace) : 0 ≤ ghApproxDist X Y := by
  rw [ghApproxDist_def]
  exact le_csInf (ghApproxDistSet_nonempty X Y) fun _ h ↦ h.1.le

/-- The approximate-isometry Gromov–Hausdorff distance from a space to itself is zero. -/
@[simp]
theorem ghApproxDist_self (X : CompactMetricSpace) : ghApproxDist X X = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ghApproxDist_nonneg X X)
  rw [ghApproxDist_def, zero_add]
  have hid : Metric.IsQuasiIsometry 1 ε (id : X → X) :=
    (IsometryEquiv.refl X).isQuasiIsometry.mono le_rfl hε.le
  exact csInf_le (ghApproxDistSet_bddBelow X X) ⟨hε, id, hid, id, hid⟩

/-- Symmetry of `PaperLib.GromovHausdorff.ghApproxDist`. -/
theorem ghApproxDist_symm (X Y : CompactMetricSpace) : ghApproxDist X Y = ghApproxDist Y X := by
  have hset :
      {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
        ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j} =
      {ε : ℝ | 0 < ε ∧ ∃ i : Y → X, Metric.IsQuasiIsometry 1 ε i ∧
        ∃ j : X → Y, Metric.IsQuasiIsometry 1 ε j} := by
    ext ε
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hε, a, ha, b, hb⟩ <;> exact ⟨hε, b, hb, a, ha⟩
  rw [ghApproxDist_def, ghApproxDist_def, hset]

/-- Factor-2 relaxed triangle inequality for `PaperLib.GromovHausdorff.ghApproxDist`. -/
theorem ghApproxDist_triangle_le (X Y Z : CompactMetricSpace) :
    ghApproxDist X Z ≤ 2 * (ghApproxDist X Y + ghApproxDist Y Z) := by
  refine csInf_le_mul_add_of_forall two_pos (ghApproxDistSet_nonempty X Y)
    (ghApproxDistSet_nonempty Y Z) ?_
  rintro ε₁ ⟨hε₁, i₁, hi₁, j₁, hj₁⟩ ε₂ ⟨hε₂, i₂, hi₂, j₂, hj₂⟩
  have hcomp₁ : Metric.IsQuasiIsometry 1 (2 * (ε₁ + ε₂)) (i₂ ∘ i₁) := by
    simpa only [mul_one, one_mul] using (hi₂.comp hi₁).mono le_rfl (by linarith)
  have hcomp₂ : Metric.IsQuasiIsometry 1 (2 * (ε₁ + ε₂)) (j₁ ∘ j₂) := by
    simpa only [mul_one, one_mul] using (hj₁.comp hj₂).mono le_rfl (by linarith)
  exact csInf_le (ghApproxDistSet_bddBelow X Z) ⟨by linarith, i₂ ∘ i₁, hcomp₁, j₁ ∘ j₂, hcomp₂⟩

/-- Quantitative upper bound:
$d_{\mathrm{GH}}(X, Y) \le \frac{3}{2} d_{\mathrm{GH}}^{\mathrm{ap}}(X, Y)$. -/
theorem ghDist_le_three_halves_mul_ghApproxDist (X Y : CompactMetricSpace) :
    ghDist X.Carrier Y.Carrier ≤ (3 / 2) * ghApproxDist X Y := by
  have hle : (2 / 3) * ghDist X.Carrier Y.Carrier ≤ ghApproxDist X Y := by
    rw [ghApproxDist_def]
    refine le_csInf (ghApproxDistSet_nonempty X Y) ?_
    rintro ε ⟨_, i, hi, _⟩
    have hgh := ghDist_le_three_halves_mul_of_isQuasiIsometry hi
    linarith
  linarith

/-- Quantitative upper bound:
$d_{\mathrm{GH}}^{\mathrm{ap}}(X, Y) \le 2\, d_{\mathrm{GH}}(X, Y)$. -/
theorem ghApproxDist_le_two_mul_ghDist (X Y : CompactMetricSpace) :
    ghApproxDist X Y ≤ 2 * ghDist X.Carrier Y.Carrier := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set r : ℝ := ghDist X.Carrier Y.Carrier + δ / 2
  have hnn : 0 ≤ ghDist X.Carrier Y.Carrier :=
    hausdorffDist_optimal (X := X.Carrier) (Y := Y.Carrier) ▸ hausdorffDist_nonneg
  have hXY : ghDist X.Carrier Y.Carrier < r := by dsimp [r]; linarith
  have hYX : ghDist Y.Carrier X.Carrier < r := by
    rw [ghDist, dist_comm, ← ghDist]
    exact hXY
  obtain ⟨i, hi⟩ := exists_isQuasiIsometry_of_ghDist_lt hXY
  obtain ⟨j, hj⟩ := exists_isQuasiIsometry_of_ghDist_lt hYX
  have hmem : 2 * r ∈ {ε : ℝ | 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
      ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j} :=
    ⟨by linarith [hnn.trans_lt hXY], i, hi, j, hj⟩
  have hinf : ghApproxDist X Y ≤ 2 * r := by
    rw [ghApproxDist_def]
    exact csInf_le (ghApproxDistSet_bddBelow X Y) hmem
  dsimp [r] at hinf
  linarith

/-- Extracts bilateral $\varepsilon$-isometries with $\varepsilon < r$ whenever
`ghApproxDist X Y < r`. -/
theorem exists_isQuasiIsometry_of_ghApproxDist_lt {X Y : CompactMetricSpace} {r : ℝ}
    (hr : ghApproxDist X Y < r) :
    ∃ ε < r, 0 < ε ∧ ∃ i : X → Y, Metric.IsQuasiIsometry 1 ε i ∧
      ∃ j : Y → X, Metric.IsQuasiIsometry 1 ε j := by
  rw [ghApproxDist_def] at hr
  obtain ⟨ε, ⟨hε, i, hi, j, hj⟩, hεr⟩ := exists_lt_of_csInf_lt (ghApproxDistSet_nonempty X Y) hr
  exact ⟨ε, hεr, hε, i, hi, j, hj⟩

/-- Neighborhood characterization in `CompactMetricSpace` using `ghApproxDist`. -/
theorem mem_nhds_iff_exists_ghApproxDist {X : CompactMetricSpace} {W : Set CompactMetricSpace} :
    W ∈ 𝓝 X ↔ ∃ δ > 0, ∀ Y, ghApproxDist X Y < δ → Y ∈ W := by
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    refine ⟨(2 / 3) * r, by positivity, fun Y hY ↦ hsub ?_⟩
    rw [mem_ball, dist_comm, dist_eq_ghDist]
    linarith [ghDist_le_three_halves_mul_ghApproxDist X Y]
  · rintro ⟨δ, hδ, hW⟩
    refine ⟨δ / 2, half_pos hδ, fun Y hY ↦ hW Y ?_⟩
    rw [mem_ball, dist_comm, dist_eq_ghDist] at hY
    linarith [ghApproxDist_le_two_mul_ghDist X Y]

end GHApproxDist

/-! ### Lee–Morales Approximate Inversion and Finite Metric Density -/

section InversionAndDensity

/-- Lee–Morales approximate inversion of an $\varepsilon$-isometry: if $i : X \to Y$ is an
$\varepsilon$-isometry between pseudometric spaces, then there exists a $(3\varepsilon)$-isometry
$j : Y \to X$ satisfying $\mathrm{dist}(i(j(y)), y) \le \varepsilon$ for all $y \in Y$. -/
theorem exists_approxInverse_isQuasiIsometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {i : X → Y} (hi : Metric.IsQuasiIsometry 1 ε i) :
    ∃ j : Y → X, Metric.IsQuasiIsometry 1 (3 * ε) j ∧ ∀ y : Y, dist (i (j y)) y ≤ ε := by
  obtain ⟨j, hj, hij, -⟩ := hi.exists_quasiInverse
  refine ⟨j, ?_, hij⟩
  simpa only [mul_one] using hj

/-- Finite metric approximation in `CompactMetricSpace`: every compact metric space $X$ lies
within Gromov–Hausdorff distance strictly less than $r > 0$ of a finite `CompactMetricSpace`. -/
theorem exists_finite_ghDist_lt (X : CompactMetricSpace) {r : ℝ} (hr : 0 < r) :
    ∃ Y : CompactMetricSpace, Finite Y ∧ dist Y X < r := by
  obtain ⟨t, _, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_univ (X := X)).totallyBounded (r / 2)
      (half_pos hr)
  obtain ⟨x₀⟩ := X.nonempty
  have hx₀ : x₀ ∈ ⋃ y ∈ t, ball y (r / 2) := ht_cov (mem_univ x₀)
  obtain ⟨y₀, hy₀, -⟩ := mem_iUnion₂.1 hx₀
  let Y := CompactMetricSpace.ofFiniteSet t ht_fin ⟨y₀, hy₀⟩
  have hYfin : Finite Y := ht_fin.to_subtype
  let R : Set (↥t × X.Carrier) := {p | dist (p.1 : X.Carrier) p.2 ≤ r / 2}
  have hR : IsMetricCorrespondence R := by
    refine isMetricCorrespondence_iff.2 ⟨fun y ↦ ⟨(y : X.Carrier), ?_⟩, fun x ↦ ?_⟩
    · have hd : dist (y : X.Carrier) (y : X.Carrier) ≤ r / 2 := by
        rw [dist_self]
        linarith
      exact hd
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht_cov (mem_univ x))
      refine ⟨(⟨y, hy⟩ : ↥t), ?_⟩
      have hd : dist y x ≤ r / 2 := by
        rw [dist_comm]
        exact hxy.le
      exact hd
  have hdis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (r / 2) := by
    intro p hp q hq
    have hp' : dist (p.1 : X.Carrier) p.2 ≤ r / 2 := hp
    have hq' : dist (q.1 : X.Carrier) q.2 ≤ r / 2 := hq
    have hd₁ : dist p.1 q.1 = dist (p.1 : X.Carrier) (q.1 : X.Carrier) := rfl
    have htri1 := dist_triangle4 (p.1 : X.Carrier) p.2 q.2 (q.1 : X.Carrier)
    have htri2 := dist_triangle4 p.2 (p.1 : X.Carrier) (q.1 : X.Carrier) q.2
    rw [dist_comm q.2 (q.1 : X.Carrier)] at htri1
    rw [dist_comm p.2 (p.1 : X.Carrier)] at htri2
    rw [hd₁]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let instCompact : CompactSpace ↥t := isCompact_iff_compactSpace.mp ht_fin.isCompact
  let instNonempty : Nonempty ↥t := ⟨⟨y₀, hy₀⟩⟩
  have hgh : ghDist (↥t) X.Carrier ≤ r / 2 := ghDist_le_of_isMetricCorrespondence hR hdis
  refine ⟨Y, hYfin, ?_⟩
  rw [dist_eq_ghDist]
  exact hgh.trans_lt (half_lt_self hr)

/-- Finite metric Borel spaces are dense in `CompactMetricSpace` under the Gromov–Hausdorff
topology. -/
theorem dense_finite_compactMetricSpace : Dense {X : CompactMetricSpace | Finite X} := by
  refine Metric.dense_iff.2 fun X r hr ↦ ?_
  obtain ⟨Y, hYfin, hYdist⟩ := exists_finite_ghDist_lt X hr
  exact ⟨Y, hYdist, hYfin⟩

end InversionAndDensity

/-! ### Varying-Domain Continuous Functions and Functional GH Distances -/

section CompactContinuousMap

/-- A continuous real-valued function paired with its nonempty compact metric Borel domain. -/
@[ext]
structure CompactContinuousMap : Type 1 where
  /-- The underlying compact metric Borel domain. -/
  domain : CompactMetricSpace
  /-- The continuous real-valued function on `domain`. -/
  toFun : C(domain, ℝ)

/-- Extensionality for two `CompactContinuousMap`s sharing the same domain. -/
theorem CompactContinuousMap.ext_same {X : CompactMetricSpace} {f g : C(X, ℝ)} (h : f = g) :
    (⟨X, f⟩ : CompactContinuousMap) = ⟨X, g⟩ :=
  congrArg (CompactContinuousMap.mk X) h

/-- The domain projection from `CompactContinuousMap` to `CompactMetricSpace`. -/
@[expose] def domainMap (f : CompactContinuousMap) : CompactMetricSpace :=
  f.domain

/-- Definitional formula for `PaperLib.GromovHausdorff.domainMap`. -/
theorem domainMap_def (f : CompactContinuousMap) : domainMap f = f.domain :=
  rfl

/-- Domain projection of an explicit `CompactContinuousMap.mk`. -/
@[simp, grind =]
theorem domainMap_mk (X : CompactMetricSpace) (f : C(X, ℝ)) : domainMap ⟨X, f⟩ = X :=
  rfl

/-- The domain projection `PaperLib.GromovHausdorff.domainMap` is surjective. -/
theorem domainMap_surjective : Function.Surjective domainMap :=
  fun X ↦ ⟨⟨X, ContinuousMap.const X 0⟩, rfl⟩

/-- The $\varepsilon$-isometry functional Gromov–Hausdorff distance
$d_{\mathrm{GH}^0}^{\mathrm{ap}}$ between continuous real-valued functions on varying compact
metric domains. -/
noncomputable def ghZeroDist (f g : CompactContinuousMap) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
    Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
      (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧ (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε)}

/-- Definitional formula for `PaperLib.GromovHausdorff.ghZeroDist`. -/
theorem ghZeroDist_def (f g : CompactContinuousMap) :
    ghZeroDist f g = sInf {ε : ℝ | 0 < ε ∧
      ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
        Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
          (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧ (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε)} := by
  rfl

private lemma exists_abs_bound_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, |φ x| ≤ C := by
  by_cases hX : Nonempty X
  · obtain ⟨C, hC⟩ := (isCompact_univ.image φ.continuous.abs).bddAbove
    obtain ⟨x₀⟩ := hX
    have hC0 : 0 ≤ C := (abs_nonneg (φ x₀)).trans (hC ⟨x₀, mem_univ x₀, rfl⟩)
    exact ⟨C, hC0, fun x ↦ hC ⟨x, mem_univ x, rfl⟩⟩
  · refine ⟨0, le_rfl, fun x ↦ False.elim (hX ⟨x⟩)⟩

private lemma ghZeroDistSet_nonempty (f g : CompactContinuousMap) :
    {ε : ℝ | 0 < ε ∧ ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
      Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
        (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧
          (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε)}.Nonempty := by
  obtain ⟨x₀⟩ := f.domain.nonempty
  obtain ⟨y₀⟩ := g.domain.nonempty
  obtain ⟨C₁, hC₁, hf_bd⟩ := exists_abs_bound_compact f.toFun
  obtain ⟨C₂, hC₂, hg_bd⟩ := exists_abs_bound_compact g.toFun
  let D := max (diam (univ : Set f.domain)) (diam (univ : Set g.domain))
  let M : ℝ := D + C₁ + C₂ + 1
  have hD : 0 ≤ D := le_trans diam_nonneg (le_max_left _ _)
  have hM : 0 < M := by linarith
  have hX : diam (univ : Set f.domain) ≤ M := by
    have hle : diam (univ : Set f.domain) ≤ D := le_max_left _ _
    linarith
  have hY : diam (univ : Set g.domain) ≤ M := by
    have hle : diam (univ : Set g.domain) ≤ D := le_max_right _ _
    linarith
  refine ⟨M, hM, fun _ ↦ y₀, fun _ ↦ x₀, const_isQuasiIsometry_one y₀ hX hY hM.le,
    const_isQuasiIsometry_one x₀ hY hX hM.le, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h1 : |g.toFun y₀ - f.toFun x| ≤ |g.toFun y₀| + |f.toFun x| := abs_sub _ _
    linarith [hg_bd y₀, hf_bd x]
  · have h1 : |g.toFun y - f.toFun x₀| ≤ |g.toFun y| + |f.toFun x₀| := abs_sub _ _
    linarith [hg_bd y, hf_bd x₀]

private lemma ghZeroDistSet_bddBelow (f g : CompactContinuousMap) :
    BddBelow {ε : ℝ | 0 < ε ∧ ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
      Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
        (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧ (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε)} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonnegativity of `PaperLib.GromovHausdorff.ghZeroDist`. -/
theorem ghZeroDist_nonneg (f g : CompactContinuousMap) : 0 ≤ ghZeroDist f g := by
  rw [ghZeroDist_def]
  exact le_csInf (ghZeroDistSet_nonempty f g) fun _ h ↦ h.1.le

/-- `PaperLib.GromovHausdorff.ghZeroDist` vanishes on identical maps. -/
@[simp]
theorem ghZeroDist_self (f : CompactContinuousMap) : ghZeroDist f f = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ghZeroDist_nonneg f f)
  rw [ghZeroDist_def, zero_add]
  have hid : Metric.IsQuasiIsometry 1 ε (id : f.domain → f.domain) :=
    (IsometryEquiv.refl f.domain).isQuasiIsometry.mono le_rfl hε.le
  exact csInf_le (ghZeroDistSet_bddBelow f f)
    ⟨hε, id, id, hid, hid, fun x ↦ by simp [hε.le], fun y ↦ by simp [hε.le]⟩

/-- Symmetry of `PaperLib.GromovHausdorff.ghZeroDist`. -/
theorem ghZeroDist_symm (f g : CompactContinuousMap) : ghZeroDist f g = ghZeroDist g f := by
  have hset :
      {ε : ℝ | 0 < ε ∧ ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
        Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
          (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧ (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε)} =
      {ε : ℝ | 0 < ε ∧ ∃ (i : g.domain → f.domain) (j : f.domain → g.domain),
        Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
          (∀ x, |f.toFun (i x) - g.toFun x| ≤ ε) ∧ (∀ y, |f.toFun y - g.toFun (j y)| ≤ ε)} := by
    ext ε
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hε, i, j, hi, hj, hfi, hgj⟩
      refine ⟨hε, j, i, hj, hi, fun y ↦ ?_, fun x ↦ ?_⟩
      · simpa only [abs_sub_comm] using hgj y
      · simpa only [abs_sub_comm] using hfi x
    · rintro ⟨hε, j, i, hj, hi, hgj, hfi⟩
      refine ⟨hε, i, j, hi, hj, fun x ↦ ?_, fun y ↦ ?_⟩
      · simpa only [abs_sub_comm] using hfi x
      · simpa only [abs_sub_comm] using hgj y
  rw [ghZeroDist_def, ghZeroDist_def, hset]

/-- Factor-2 relaxed triangle inequality for `PaperLib.GromovHausdorff.ghZeroDist`. -/
theorem ghZeroDist_triangle_le (f g h : CompactContinuousMap) :
    ghZeroDist f h ≤ 2 * (ghZeroDist f g + ghZeroDist g h) := by
  refine csInf_le_mul_add_of_forall two_pos (ghZeroDistSet_nonempty f g)
    (ghZeroDistSet_nonempty g h) ?_
  rintro ε₁ ⟨hε₁, i₁, j₁, hi₁, hj₁, hfg₁, hgf₁⟩ ε₂ ⟨hε₂, i₂, j₂, hi₂, hj₂, hgh₂, hhg₂⟩
  have hcomp₁ : Metric.IsQuasiIsometry 1 (2 * (ε₁ + ε₂)) (i₂ ∘ i₁) := by
    simpa only [mul_one, one_mul] using (hi₂.comp hi₁).mono le_rfl (by linarith)
  have hcomp₂ : Metric.IsQuasiIsometry 1 (2 * (ε₁ + ε₂)) (j₁ ∘ j₂) := by
    simpa only [mul_one, one_mul] using (hj₁.comp hj₂).mono le_rfl (by linarith)
  refine csInf_le (ghZeroDistSet_bddBelow f h)
    ⟨by linarith, i₂ ∘ i₁, j₁ ∘ j₂, hcomp₁, hcomp₂, fun x ↦ ?_, fun z ↦ ?_⟩
  · simp only [Function.comp_apply]
    have htri : |h.toFun (i₂ (i₁ x)) - f.toFun x| ≤
        |h.toFun (i₂ (i₁ x)) - g.toFun (i₁ x)| + |g.toFun (i₁ x) - f.toFun x| :=
      abs_sub_le _ _ _
    linarith [hgh₂ (i₁ x), hfg₁ x]
  · simp only [Function.comp_apply]
    have htri : |h.toFun z - f.toFun (j₁ (j₂ z))| ≤
        |h.toFun z - g.toFun (j₂ z)| + |g.toFun (j₂ z) - f.toFun (j₁ (j₂ z))| :=
      abs_sub_le _ _ _
    linarith [hhg₂ z, hgf₁ (j₂ z)]

/-- On a fixed compact metric domain $X$, `ghZeroDist ⟨X, f⟩ ⟨X, g⟩` is bounded above by the
uniform distance `dist f g` in $C(X, \mathbb{R})$. -/
theorem ghZeroDist_mk_le_dist (X : CompactMetricSpace) (f g : C(X, ℝ)) :
    ghZeroDist ⟨X, f⟩ ⟨X, g⟩ ≤ dist f g := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := dist f g + δ
  have hε : 0 < ε := by linarith [dist_nonneg (x := f) (y := g)]
  have hid : Metric.IsQuasiIsometry 1 ε (id : X → X) :=
    (IsometryEquiv.refl X).isQuasiIsometry.mono le_rfl hε.le
  have hbd : ∀ x : X, |g x - f x| ≤ ε := fun x ↦ by
    have hpt : dist (g x) (f x) ≤ dist g f := ContinuousMap.dist_apply_le_dist x
    rw [Real.dist_eq, dist_comm g f] at hpt
    linarith
  rw [ghZeroDist_def]
  exact csInf_le (ghZeroDistSet_bddBelow ⟨X, f⟩ ⟨X, g⟩) ⟨hε, id, id, hid, hid, hbd, hbd⟩

/-- Uniform-distance bound for `ghZeroDist` when two `CompactContinuousMap`s have equal domains. -/
theorem ghZeroDist_le_dist_of_domain_eq {f g : CompactContinuousMap} (h : f.domain = g.domain) :
    ghZeroDist f g ≤ dist (h ▸ f.toFun) g.toFun := by
  rcases f with ⟨X, f'⟩
  rcases g with ⟨Y, g'⟩
  dsimp at h
  subst h
  exact ghZeroDist_mk_le_dist X f' g'

/-- Extracts bilateral $\varepsilon$-isometries and $\varepsilon$-function bounds with
$\varepsilon < r$ whenever `ghZeroDist f g < r`. -/
theorem exists_isQuasiIsometry_of_ghZeroDist_lt {f g : CompactContinuousMap} {r : ℝ}
    (hr : ghZeroDist f g < r) :
    ∃ ε < r, 0 < ε ∧ ∃ (i : f.domain → g.domain) (j : g.domain → f.domain),
      Metric.IsQuasiIsometry 1 ε i ∧ Metric.IsQuasiIsometry 1 ε j ∧
        (∀ x, |g.toFun (i x) - f.toFun x| ≤ ε) ∧ (∀ y, |g.toFun y - f.toFun (j y)| ≤ ε) := by
  rw [ghZeroDist_def] at hr
  obtain ⟨ε, ⟨hε, i, j, hi, hj, hfi, hgj⟩, hεr⟩ :=
    exists_lt_of_csInf_lt (ghZeroDistSet_nonempty f g) hr
  exact ⟨ε, hεr, hε, i, j, hi, hj, hfi, hgj⟩

/-! ### Correspondence Functional Gromov–Hausdorff Pseudometric -/

/-- The correspondence functional Gromov–Hausdorff pseudometric $d_{\mathrm{GH}^0}^{\mathrm{corr}}$
of Chazal–Cohen-Steiner–Guibas–Mémoli–Oudot on `CompactContinuousMap`. -/
noncomputable def corrGHZeroDist (f g : CompactContinuousMap) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × g.domain),
    IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
      ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ ε}

/-- Definitional formula for `PaperLib.GromovHausdorff.corrGHZeroDist`. -/
theorem corrGHZeroDist_def (f g : CompactContinuousMap) :
    corrGHZeroDist f g = sInf {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × g.domain),
      IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
        ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ ε} := by
  rfl

private lemma correspondenceDistortion_diagonal {X : Type*} [PseudoMetricSpace X] :
    correspondenceDistortion {p : X × X | p.1 = p.2} = 0 := by
  have he : correspondenceEDistortion {p : X × X | p.1 = p.2} ≤ 0 := by
    rw [correspondenceEDistortion_def]
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    have hp' : p.1 = p.2 := hp
    have hq' : q.1 = q.2 := hq
    rw [hp', hq', edist_self]
  rw [correspondenceDistortion_def, le_antisymm he bot_le, ENNReal.toReal_zero]

private lemma corrGHZeroDistSet_nonempty (f g : CompactContinuousMap) :
    {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × g.domain),
      IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
        ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ ε}.Nonempty := by
  obtain ⟨C₁, hC₁, hf_bd⟩ := exists_abs_bound_compact f.toFun
  obtain ⟨C₂, hC₂, hg_bd⟩ := exists_abs_bound_compact g.toFun
  let D := diam (univ : Set f.domain) + diam (univ : Set g.domain)
  let M : ℝ := D + C₁ + C₂ + 1
  have hD : 0 ≤ D := add_nonneg diam_nonneg diam_nonneg
  have hM : 0 < M := by linarith
  have hR : IsMetricCorrespondence (univ : Set (f.domain × g.domain)) :=
    isMetricCorrespondence_univ
  have hdis : correspondenceDistortion (univ : Set (f.domain × g.domain)) ≤ 2 * M := by
    have he := correspondenceEDistortion_le_of_isBounded (univ : Set (f.domain × g.domain))
      isCompact_univ.isBounded isCompact_univ.isBounded
    have hreal : correspondenceDistortion (univ : Set (f.domain × g.domain)) ≤ D := by
      rw [correspondenceDistortion_def]
      calc
        (correspondenceEDistortion (univ : Set (f.domain × g.domain))).toReal
            ≤ (ENNReal.ofReal D).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        _ = D := ENNReal.toReal_ofReal hD
    linarith
  refine ⟨M, hM, univ, hR, hdis, fun p _ ↦ ?_⟩
  have h1 : |f.toFun p.1 - g.toFun p.2| ≤ |f.toFun p.1| + |g.toFun p.2| := abs_sub _ _
  linarith [hf_bd p.1, hg_bd p.2]

private lemma corrGHZeroDistSet_bddBelow (f g : CompactContinuousMap) :
    BddBelow {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × g.domain),
      IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
        ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ ε} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Self-distance of `PaperLib.GromovHausdorff.corrGHZeroDist` is zero. -/
theorem corrGHZeroDist_self (f : CompactContinuousMap) : corrGHZeroDist f f = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · rw [corrGHZeroDist_def, zero_add]
    let R : Set (f.domain × f.domain) := {p | p.1 = p.2}
    have hR : IsMetricCorrespondence R :=
      isMetricCorrespondence_iff.2 ⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩
    have hdis : correspondenceDistortion R ≤ 2 * ε := by
      rw [correspondenceDistortion_diagonal]
      linarith
    have hmem : ε ∈ {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × f.domain),
        IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
          ∀ p ∈ R, |f.toFun p.1 - f.toFun p.2| ≤ ε} :=
      ⟨hε, R, hR, hdis, fun p hp ↦ by
        have hp' : p.1 = p.2 := hp
        simp [hp', hε.le]⟩
    exact csInf_le (corrGHZeroDistSet_bddBelow f f) hmem
  · rw [corrGHZeroDist_def]
    exact le_csInf (corrGHZeroDistSet_nonempty f f) fun _ h ↦ h.1.le

/-- Symmetry of `PaperLib.GromovHausdorff.corrGHZeroDist`. -/
theorem corrGHZeroDist_symm (f g : CompactContinuousMap) :
    corrGHZeroDist f g = corrGHZeroDist g f := by
  have hset :
      {ε : ℝ | 0 < ε ∧ ∃ R : Set (f.domain × g.domain),
        IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
          ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ ε} =
      {ε : ℝ | 0 < ε ∧ ∃ R : Set (g.domain × f.domain),
        IsMetricCorrespondence R ∧ correspondenceDistortion R ≤ 2 * ε ∧
          ∀ p ∈ R, |g.toFun p.1 - f.toFun p.2| ≤ ε} := by
    ext ε
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hε, R, hR, hdis, hbd⟩
      refine ⟨hε, Prod.swap ⁻¹' R, hR.swap, ?_, fun p hp ↦ ?_⟩
      · simpa only [correspondenceDistortion_swap] using hdis
      · rw [abs_sub_comm]
        exact hbd p.swap hp
    · rintro ⟨hε, R, hR, hdis, hbd⟩
      refine ⟨hε, Prod.swap ⁻¹' R, hR.swap, ?_, fun p hp ↦ ?_⟩
      · simpa only [correspondenceDistortion_swap] using hdis
      · rw [abs_sub_comm]
        exact hbd p.swap hp
  rw [corrGHZeroDist_def, corrGHZeroDist_def, hset]

/-- Triangle inequality for `PaperLib.GromovHausdorff.corrGHZeroDist`. -/
theorem corrGHZeroDist_triangle (f g h : CompactContinuousMap) :
    corrGHZeroDist f h ≤ corrGHZeroDist f g + corrGHZeroDist g h := by
  simp only [corrGHZeroDist_def]
  simpa only [one_mul] using csInf_le_mul_add_of_forall one_pos
    (corrGHZeroDistSet_nonempty f g) (corrGHZeroDistSet_nonempty g h)
    fun ε₁ ⟨hε₁, R₁, hR₁, hdis₁, hbd₁⟩ ε₂ ⟨hε₂, R₂, hR₂, hdis₂, hbd₂⟩ ↦ by
      let R : Set (f.domain × h.domain) := {p | ∃ y : g.domain, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂}
      have hR : IsMetricCorrespondence R := by
        refine isMetricCorrespondence_iff.2 ⟨fun x ↦ ?_, fun z ↦ ?_⟩
        · obtain ⟨y, hxy⟩ := (isMetricCorrespondence_iff.1 hR₁).1 x
          obtain ⟨z, hyz⟩ := (isMetricCorrespondence_iff.1 hR₂).1 y
          exact ⟨z, y, hxy, hyz⟩
        · obtain ⟨y, hyz⟩ := (isMetricCorrespondence_iff.1 hR₂).2 z
          obtain ⟨x, hxy⟩ := (isMetricCorrespondence_iff.1 hR₁).2 y
          exact ⟨x, y, hxy, hyz⟩
      have hdis : correspondenceDistortion R ≤ 2 * (ε₁ + ε₂) := by
        have hfin₁ := correspondenceEDistortion_ne_top R₁
        have hfin₂ := correspondenceEDistortion_ne_top R₂
        have he : correspondenceEDistortion R ≤ ENNReal.ofReal (2 * (ε₁ + ε₂)) := by
          rw [correspondenceEDistortion_def]
          refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
          obtain ⟨yₚ, hp₁, hp₂⟩ := hp
          obtain ⟨y_q, hq₁, hq₂⟩ := hq
          rw [edist_dist, Real.dist_eq]
          apply ENNReal.ofReal_le_ofReal
          have hd₁ := (abs_dist_sub_le_correspondenceDistortion hfin₁ hp₁ hq₁).trans hdis₁
          have hd₂ := (abs_dist_sub_le_correspondenceDistortion hfin₂ hp₂ hq₂).trans hdis₂
          have htri : |dist p.1 q.1 - dist p.2 q.2| ≤
              |dist p.1 q.1 - dist yₚ y_q| + |dist yₚ y_q - dist p.2 q.2| := abs_sub_le _ _ _
          linarith
        rw [correspondenceDistortion_def]
        simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * (ε₁ + ε₂))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top he
      rw [one_mul]
      exact csInf_le (corrGHZeroDistSet_bddBelow f h) ⟨by linarith, R, hR, hdis, fun p hp ↦ by
        obtain ⟨y, hp₁, hp₂⟩ := hp
        have htri : |f.toFun p.1 - h.toFun p.2| ≤
            |f.toFun p.1 - g.toFun y| + |g.toFun y - h.toFun p.2| := abs_sub_le _ _ _
        linarith [hbd₁ (p.1, y) hp₁, hbd₂ (y, p.2) hp₂]⟩

/-- Pseudometric space structure on `CompactContinuousMap`, induced by
`PaperLib.GromovHausdorff.corrGHZeroDist`. -/
noncomputable instance : PseudoMetricSpace CompactContinuousMap where
  dist := corrGHZeroDist
  dist_self := corrGHZeroDist_self
  dist_comm := corrGHZeroDist_symm
  dist_triangle := corrGHZeroDist_triangle

/-- The pseudometric distance on `CompactContinuousMap` is
`PaperLib.GromovHausdorff.corrGHZeroDist`. -/
@[simp]
theorem dist_eq_corrGHZeroDist (f g : CompactContinuousMap) : dist f g = corrGHZeroDist f g :=
  rfl

/-- Lower bound on `corrGHZeroDist` by the Gromov–Hausdorff distance between the domains. -/
theorem ghDist_le_corrGHZeroDist (f g : CompactContinuousMap) :
    ghDist f.domain.Carrier g.domain.Carrier ≤ corrGHZeroDist f g := by
  rw [corrGHZeroDist_def]
  refine le_csInf (corrGHZeroDistSet_nonempty f g) ?_
  rintro ε ⟨_, R, hR, hdis, _⟩
  have hfin := correspondenceEDistortion_ne_top R
  exact ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦
    (abs_dist_sub_le_correspondenceDistortion hfin hp hq).trans hdis

/-- The domain projection `PaperLib.GromovHausdorff.domainMap` is $1$-Lipschitz. -/
theorem lipschitzWith_one_domainMap : LipschitzWith 1 domainMap :=
  LipschitzWith.mk_one fun f g ↦ by
    rw [dist_eq_ghDist, dist_eq_corrGHZeroDist]
    exact ghDist_le_corrGHZeroDist f g

/-- The domain projection `PaperLib.GromovHausdorff.domainMap` is continuous. -/
@[fun_prop]
theorem continuous_domainMap : Continuous domainMap :=
  lipschitzWith_one_domainMap.continuous

/-- Upper bound comparing the $\varepsilon$-isometry distance and the correspondence distance:
`ghZeroDist f g ≤ 2 * corrGHZeroDist f g`. -/
theorem ghZeroDist_le_two_mul_corrGHZeroDist (f g : CompactContinuousMap) :
    ghZeroDist f g ≤ 2 * corrGHZeroDist f g := by
  have hle : ghZeroDist f g / 2 ≤ corrGHZeroDist f g := by
    rw [corrGHZeroDist_def]
    refine le_csInf (corrGHZeroDistSet_nonempty f g) ?_
    rintro ε ⟨hε, R, hR, hdis, hbd⟩
    have hR' := isMetricCorrespondence_iff.1 hR
    let i : f.domain → g.domain := fun x ↦ Classical.choose (hR'.1 x)
    let j : g.domain → f.domain := fun y ↦ Classical.choose (hR'.2 y)
    have hi_mem : ∀ x, (x, i x) ∈ R := fun x ↦ Classical.choose_spec (hR'.1 x)
    have hj_mem : ∀ y, (j y, y) ∈ R := fun y ↦ Classical.choose_spec (hR'.2 y)
    have hfin := correspondenceEDistortion_ne_top R
    have hi : Metric.IsQuasiIsometry 1 (2 * ε) i := by
      refine isQuasiIsometry_one_iff.2 ⟨by linarith, fun x x' ↦ ?_, fun y ↦ ?_⟩
      · rw [abs_sub_comm]
        exact (abs_dist_sub_le_correspondenceDistortion hfin (hi_mem x) (hi_mem x')).trans hdis
      · refine ⟨j y, ?_⟩
        have h := (abs_dist_sub_le_correspondenceDistortion hfin
          (hi_mem (j y)) (hj_mem y)).trans hdis
        simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using h
    have hj : Metric.IsQuasiIsometry 1 (2 * ε) j := by
      refine isQuasiIsometry_one_iff.2 ⟨by linarith, fun y y' ↦ ?_, fun x ↦ ?_⟩
      · exact (abs_dist_sub_le_correspondenceDistortion hfin (hj_mem y) (hj_mem y')).trans hdis
      · refine ⟨i x, ?_⟩
        have h := (abs_dist_sub_le_correspondenceDistortion hfin
          (hj_mem (i x)) (hi_mem x)).trans hdis
        change |dist (j (i x)) x - dist (i x) (i x)| ≤ 2 * ε at h
        rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
        exact h
    have hfi : ∀ x, |g.toFun (i x) - f.toFun x| ≤ 2 * ε := fun x ↦ by
      rw [abs_sub_comm]
      exact (hbd (x, i x) (hi_mem x)).trans (by linarith)
    have hgj : ∀ y, |g.toFun y - f.toFun (j y)| ≤ 2 * ε := fun y ↦ by
      rw [abs_sub_comm]
      exact (hbd (j y, y) (hj_mem y)).trans (by linarith)
    have hinf : ghZeroDist f g ≤ 2 * ε := by
      rw [ghZeroDist_def]
      exact csInf_le (ghZeroDistSet_bddBelow f g) ⟨by linarith, i, j, hi, hj, hfi, hgj⟩
    linarith
  linarith

/-- Uniform-continuity neighborhood bridge: for every `f : CompactContinuousMap` and `r > 0`,
there exists `δ > 0` such that `ghZeroDist f g < δ` implies `corrGHZeroDist f g < r`. -/
theorem exists_ghZeroDist_lt_of_corrGHZeroDist_lt (f : CompactContinuousMap) {r : ℝ}
    (hr : 0 < r) :
    ∃ δ > 0, ∀ g : CompactContinuousMap, ghZeroDist f g < δ → corrGHZeroDist f g < r := by
  have huc : UniformContinuous f.toFun :=
    CompactSpace.uniformContinuous_of_continuous f.toFun.continuous
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuous_iff.1 huc (r / 4) (by linarith)
  let δ := min (r / 4) (δ₀ / 3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨ε, hεr, hε_pos, -, j, -, hj, -, hgj⟩ := exists_isQuasiIsometry_of_ghZeroDist_lt hg
  let R : Set (f.domain × g.domain) := Prod.swap ⁻¹' approxGraph ε j
  have hj_dense : ∀ x : f.domain, ∃ y : g.domain, dist (j y) x ≤ ε :=
    (isQuasiIsometry_one_iff.1 hj).2.2
  have hR : IsMetricCorrespondence R := (isMetricCorrespondence_approxGraph hε_pos.le hj_dense).swap
  have hdis : correspondenceDistortion R ≤ 3 * ε := by
    rw [correspondenceDistortion_swap]
    have hrough : Metric.IsRoughIsometricEmbedding ε j :=
      Metric.isRoughIsometricEmbedding_iff.2 hj.isQuasiIsometricEmbedding
    linarith [correspondenceDistortion_approxGraph_le (η := ε) hrough hε_pos.le]
  have hbd : ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ r / 2 := by
    intro p hp
    have hp' : dist (j p.2) p.1 ≤ ε := mem_approxGraph_iff.1 hp
    have hdist_lt : dist (j p.2) p.1 < δ₀ := by
      have hε_le : ε < δ₀ / 3 := hεr.trans_le (min_le_right _ _)
      linarith
    have hf_diff : |f.toFun (j p.2) - f.toFun p.1| < r / 4 := by
      simpa only [Real.dist_eq] using hδ₀_spec hdist_lt
    have hg_diff : |g.toFun p.2 - f.toFun (j p.2)| < r / 4 :=
      (hgj p.2).trans_lt (hεr.trans_le (min_le_left _ _))
    have htri : |f.toFun p.1 - g.toFun p.2| ≤
        |f.toFun p.1 - f.toFun (j p.2)| + |f.toFun (j p.2) - g.toFun p.2| := abs_sub_le _ _ _
    rw [abs_sub_comm (f.toFun p.1) (f.toFun (j p.2)),
      abs_sub_comm (f.toFun (j p.2)) (g.toFun p.2)] at htri
    linarith
  let η := max ((3 / 2) * ε) (r / 2)
  have hη_pos : 0 < η := lt_max_of_lt_right (by linarith)
  have hdis_η : correspondenceDistortion R ≤ 2 * η := by
    linarith [le_max_left ((3 / 2) * ε) (r / 2)]
  have hbd_η : ∀ p ∈ R, |f.toFun p.1 - g.toFun p.2| ≤ η := fun p hp ↦
    (hbd p hp).trans (le_max_right _ _)
  have hη_lt : η < r := max_lt (by linarith [hεr.trans_le (min_le_left (r / 4) (δ₀ / 3))])
    (by linarith)
  rw [corrGHZeroDist_def]
  exact (csInf_le (corrGHZeroDistSet_bddBelow f g) ⟨hη_pos, R, hR, hdis_η, hbd_η⟩).trans_lt hη_lt

/-- Every `ghZeroDist`-ball around `f : CompactContinuousMap` is a neighborhood of `f`. -/
theorem ball_ghZeroDist_mem_nhds (f : CompactContinuousMap) {δ : ℝ} (hδ : 0 < δ) :
    {g : CompactContinuousMap | ghZeroDist f g < δ} ∈ 𝓝 f := by
  refine Metric.mem_nhds_iff.2 ⟨δ / 2, half_pos hδ, fun g hg ↦ ?_⟩
  rw [mem_ball, dist_comm, dist_eq_corrGHZeroDist] at hg
  rw [Set.mem_ofPred_eq]
  linarith [ghZeroDist_le_two_mul_corrGHZeroDist f g]

/-- Neighborhood characterization in `CompactContinuousMap` via `ghZeroDist`. -/
theorem mem_nhds_iff_exists_ghZeroDist {f : CompactContinuousMap} {W : Set CompactContinuousMap} :
    W ∈ 𝓝 f ↔ ∃ δ > 0, ∀ g : CompactContinuousMap, ghZeroDist f g < δ → g ∈ W := by
  constructor
  · intro hW
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨δ, hδ, hδ_spec⟩ := exists_ghZeroDist_lt_of_corrGHZeroDist_lt f hr
    exact ⟨δ, hδ, fun g hg ↦ hsub (by
      rw [mem_ball, dist_comm, dist_eq_corrGHZeroDist]
      exact hδ_spec g hg)⟩
  · rintro ⟨δ, hδ, hW⟩
    exact Filter.mem_of_superset (ball_ghZeroDist_mem_nhds f hδ) hW

/-- Density characterization in `CompactContinuousMap` via `ghZeroDist`. -/
theorem dense_iff_forall_ghZeroDist {S : Set CompactContinuousMap} :
    Dense S ↔ ∀ f : CompactContinuousMap, ∀ δ > 0, ∃ g ∈ S, ghZeroDist f g < δ := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  simp_rw [Metric.mem_closure_iff, dist_eq_corrGHZeroDist]
  constructor
  · intro h f δ hδ
    obtain ⟨g, hgS, hgf⟩ := h f (δ / 2) (half_pos hδ)
    refine ⟨g, hgS, ?_⟩
    have hbd := ghZeroDist_le_two_mul_corrGHZeroDist f g
    linarith
  · intro h f r hr
    obtain ⟨δ, hδ, hδ_spec⟩ := exists_ghZeroDist_lt_of_corrGHZeroDist_lt f hr
    obtain ⟨g, hgS, hfg⟩ := h f δ hδ
    exact ⟨g, hgS, hδ_spec g hfg⟩

/-- On a fixed compact metric domain $X$, `corrGHZeroDist ⟨X, f⟩ ⟨X, g⟩` is bounded above by the
uniform distance `dist f g` in $C(X, \mathbb{R})$. -/
theorem corrGHZeroDist_mk_le_dist (X : CompactMetricSpace) (f g : C(X, ℝ)) :
    corrGHZeroDist ⟨X, f⟩ ⟨X, g⟩ ≤ dist f g := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := dist f g + δ
  have hε : 0 < ε := by linarith [dist_nonneg (x := f) (y := g)]
  let R : Set (X × X) := {p | p.1 = p.2}
  have hR : IsMetricCorrespondence R :=
    isMetricCorrespondence_iff.2 ⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩
  have hdis : correspondenceDistortion R ≤ 2 * ε := by
    rw [correspondenceDistortion_diagonal]
    linarith
  have hbd : ∀ p ∈ R, |f p.1 - g p.2| ≤ ε := fun p hp ↦ by
    have hp' : p.1 = p.2 := hp
    rw [hp']
    have hpt : dist (f p.2) (g p.2) ≤ dist f g := ContinuousMap.dist_apply_le_dist p.2
    rw [Real.dist_eq] at hpt
    linarith
  rw [corrGHZeroDist_def]
  exact csInf_le (corrGHZeroDistSet_bddBelow ⟨X, f⟩ ⟨X, g⟩) ⟨hε, R, hR, hdis, hbd⟩

end CompactContinuousMap

/-! ### Locally Sliceable Fibrewise Sets -/

section LocallySliceable

/-- A map $p : C \to M$ between topological spaces is *locally sliceable* if around every point
$f \in C$ and every neighborhood $U \in \mathcal{N}(f)$, there is a neighborhood
$W \in \mathcal{N}(p(f))$ such that $p(U)$ contains $W$. -/
def IsLocallySliceableMap {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) : Prop :=
  ∀ (x : M) (f : C), p f = x → ∀ U ∈ 𝓝 f, ∃ W ∈ 𝓝 x, ∀ x' ∈ W, ∃ f' ∈ U, p f' = x'

/-- Definitional equality for `PaperLib.GromovHausdorff.IsLocallySliceableMap`. -/
theorem isLocallySliceableMap_def {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) :
    IsLocallySliceableMap p =
      (∀ (x : M) (f : C), p f = x → ∀ U ∈ 𝓝 f, ∃ W ∈ 𝓝 x, ∀ x' ∈ W, ∃ f' ∈ U, p f' = x') := by
  rfl

/-- Logical equivalence for `PaperLib.GromovHausdorff.IsLocallySliceableMap`. -/
theorem isLocallySliceableMap_iff {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) :
    IsLocallySliceableMap p ↔
      ∀ (x : M) (f : C), p f = x → ∀ U ∈ 𝓝 f, ∃ W ∈ 𝓝 x, ∀ x' ∈ W, ∃ f' ∈ U, p f' = x' :=
  Iff.rfl

/-- A map $p : C \to M$ is *locally sliceable on $S \subseteq C$ over $B \subseteq M$* if for
every $x \in B$, $f \in S$ with $p(f) = x$, and $U \in \mathcal{N}(f)$, there exists
$W \in \mathcal{N}(x)$ such that every $x' \in B \cap W$ lifts to some $f' \in S \cap U$ with
$p(f') = x'$. -/
def IsLocallySliceableOver {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) (S : Set C) (B : Set M) : Prop :=
  ∀ x ∈ B, ∀ f ∈ S, p f = x → ∀ U ∈ 𝓝 f,
    ∃ W ∈ 𝓝 x, ∀ x' ∈ B ∩ W, ∃ f' ∈ S ∩ U, p f' = x'

/-- Definitional equality for `PaperLib.GromovHausdorff.IsLocallySliceableOver`. -/
theorem isLocallySliceableOver_def {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) (S : Set C) (B : Set M) :
    IsLocallySliceableOver p S B =
      (∀ x ∈ B, ∀ f ∈ S, p f = x → ∀ U ∈ 𝓝 f,
        ∃ W ∈ 𝓝 x, ∀ x' ∈ B ∩ W, ∃ f' ∈ S ∩ U, p f' = x') := by
  rfl

/-- Logical equivalence for `PaperLib.GromovHausdorff.IsLocallySliceableOver`. -/
theorem isLocallySliceableOver_iff {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) (S : Set C) (B : Set M) :
    IsLocallySliceableOver p S B ↔
      ∀ x ∈ B, ∀ f ∈ S, p f = x → ∀ U ∈ 𝓝 f,
        ∃ W ∈ 𝓝 x, ∀ x' ∈ B ∩ W, ∃ f' ∈ S ∩ U, p f' = x' :=
  Iff.rfl

/-- Subspace-topology characterization of local sliceability on the full preimage $p^{-1}(B)$ over
$B$: `IsLocallySliceableOver p (p ⁻¹' B) B` holds if and only if the codomain-restricted subspace
map $p^{-1}(B) \to B$ is locally sliceable. -/
theorem isLocallySliceableOver_preimage_iff {C M : Type*} [TopologicalSpace C] [TopologicalSpace M]
    (p : C → M) (B : Set M) :
    IsLocallySliceableOver p (p ⁻¹' B) B ↔
      IsLocallySliceableMap (Set.codRestrict (p ∘ Subtype.val) B fun f : ↥(p ⁻¹' B) ↦ f.2) := by
  constructor
  · intro h ⟨x, hxB⟩ ⟨f, hfB⟩ hpf U hU
    rw [mem_nhds_subtype] at hU
    obtain ⟨U₀, hU₀, hU₀_sub⟩ := hU
    have hpf' : p f = x := congrArg Subtype.val hpf
    obtain ⟨W₀, hW₀, hW₀_spec⟩ := h x hxB f hfB hpf' U₀ hU₀
    refine ⟨Subtype.val ⁻¹' W₀, preimage_coe_mem_nhds_subtype.2 (nhdsWithin_le_nhds hW₀),
      fun ⟨x', hx'B⟩ hx'W₀ ↦ ?_⟩
    obtain ⟨f', ⟨hf'B, hf'U₀⟩, hpf'⟩ := hW₀_spec x' ⟨hx'B, hx'W₀⟩
    refine ⟨⟨f', hf'B⟩, hU₀_sub hf'U₀, Subtype.ext hpf'⟩
  · intro h x hxB f hfB hpf U hU
    obtain ⟨W, hW, hW_spec⟩ :=
      h ⟨x, hxB⟩ ⟨f, hfB⟩ (Subtype.ext hpf) (Subtype.val ⁻¹' U)
        (preimage_coe_mem_nhds_subtype.2 (nhdsWithin_le_nhds hU))
    rw [mem_nhds_subtype] at hW
    obtain ⟨W₀, hW₀, hW₀_sub⟩ := hW
    refine ⟨W₀, hW₀, fun x' ⟨hx'B, hx'W₀⟩ ↦ ?_⟩
    obtain ⟨⟨f', hf'B⟩, hf'U, hpf'⟩ := hW_spec ⟨x', hx'B⟩ (hW₀_sub hx'W₀)
    exact ⟨f', ⟨hf'B, hf'U⟩, congrArg Subtype.val hpf'⟩

/-- A family $F \subseteq \mathrm{CompactContinuousMap}$ is *locally sliceable* if `domainMap` is
locally sliceable on the full preimage $\mathrm{domainMap}^{-1}(\mathrm{domainMap}(F))$ over
$\mathrm{domainMap}(F)$. -/
def IsLocallySliceableFamily (F : Set CompactContinuousMap) : Prop :=
  IsLocallySliceableOver domainMap (domainMap ⁻¹' (domainMap '' F)) (domainMap '' F)

/-- Definitional equality for `PaperLib.GromovHausdorff.IsLocallySliceableFamily`. -/
theorem isLocallySliceableFamily_def (F : Set CompactContinuousMap) :
    IsLocallySliceableFamily F =
      IsLocallySliceableOver domainMap (domainMap ⁻¹' (domainMap '' F)) (domainMap '' F) := by
  rfl

/-- Unfolded neighborhood characterization of
`PaperLib.GromovHausdorff.IsLocallySliceableFamily`. -/
theorem isLocallySliceableFamily_iff (F : Set CompactContinuousMap) :
    IsLocallySliceableFamily F ↔
      ∀ x ∈ domainMap '' F, ∀ f : CompactContinuousMap, f.domain = x → ∀ U ∈ 𝓝 f,
        ∃ W ∈ 𝓝 x, ∀ x' ∈ domainMap '' F ∩ W, ∃ f' ∈ U, f'.domain = x' := by
  rw [isLocallySliceableFamily_def, isLocallySliceableOver_iff]
  constructor
  · intro h x hx f hfx U hU
    have hf_mem : f ∈ domainMap ⁻¹' (domainMap '' F) := by
      rw [Set.mem_preimage, domainMap_def, hfx]
      exact hx
    obtain ⟨W, hW, hW_spec⟩ := h x hx f hf_mem hfx U hU
    refine ⟨W, hW, fun x' hx' ↦ ?_⟩
    obtain ⟨f', ⟨_, hf'U⟩, hpf'⟩ := hW_spec x' hx'
    exact ⟨f', hf'U, hpf'⟩
  · intro h x hx f _ hfx U hU
    obtain ⟨W, hW, hW_spec⟩ := h x hx f hfx U hU
    refine ⟨W, hW, fun x' hx' ↦ ?_⟩
    obtain ⟨f', hf'U, hpf'⟩ := hW_spec x' hx'
    refine ⟨f', ⟨?_, hf'U⟩, hpf'⟩
    rw [Set.mem_preimage, domainMap_def, hpf']
    exact hx'.1

end LocallySliceable

/-! ### Lower Bounds and Sliceability Examples -/

section Witnesses

/-- The $\varepsilon$-isometry functional Gromov–Hausdorff distance `ghZeroDist` between any
constant function on a compact metric space $X$ and the coordinate inclusion
$[0, 1] \hookrightarrow \mathbb{R}$ is at least $1 / 2$. -/
theorem ghZeroDist_unitInterval_id_const_ge_half (X : CompactMetricSpace) (a : ℝ) :
    1 / 2 ≤ ghZeroDist ⟨X, ContinuousMap.const X a⟩
      ⟨CompactMetricSpace.unitInterval, ⟨Subtype.val, continuous_subtype_val⟩⟩ := by
  rw [ghZeroDist_def]
  refine le_csInf (ghZeroDistSet_nonempty _ _) ?_
  rintro ε ⟨_, -, j, -, -, -, hgj⟩
  have h0 : |(0 : ℝ) - a| ≤ ε := hgj ⟨0, le_rfl, zero_le_one⟩
  have h1 : |(1 : ℝ) - a| ≤ ε := hgj ⟨1, zero_le_one, le_rfl⟩
  have htri : |(1 : ℝ) - 0| ≤ |(1 : ℝ) - a| + |a - 0| := abs_sub_le _ _ _
  have h0_eq : |a - (0 : ℝ)| = |(0 : ℝ) - a| := abs_sub_comm a 0
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  linarith

/-- Sharpness witness: the correspondence functional Gromov–Hausdorff distance between any constant
function on a compact metric space $X$ and the coordinate inclusion $[0, 1] \hookrightarrow
\mathbb{R}$ is at least $1 / 2$. -/
theorem dist_unitInterval_id_const_ge_half (X : CompactMetricSpace) (a : ℝ) :
    1 / 2 ≤ dist (⟨X, ContinuousMap.const X a⟩ : CompactContinuousMap)
      ⟨CompactMetricSpace.unitInterval, ⟨Subtype.val, continuous_subtype_val⟩⟩ := by
  rw [dist_eq_corrGHZeroDist, corrGHZeroDist_def]
  refine le_csInf (corrGHZeroDistSet_nonempty _ _) ?_
  rintro ε ⟨_, R, hR, -, hbd⟩
  obtain ⟨x₀, hx₀⟩ := (isMetricCorrespondence_iff.1 hR).2
    (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
  obtain ⟨x₁, hx₁⟩ := (isMetricCorrespondence_iff.1 hR).2
    (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)
  have h0 : |a - (0 : ℝ)| ≤ ε := hbd (x₀, (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) hx₀
  have h1 : |a - (1 : ℝ)| ≤ ε := hbd (x₁, (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) hx₁
  have htri : |(1 : ℝ) - 0| ≤ |(1 : ℝ) - a| + |a - (0 : ℝ)| := abs_sub_le _ _ _
  have h1_eq : |(1 : ℝ) - a| = |a - (1 : ℝ)| := abs_sub_comm 1 a
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  linarith

/-- Positive nontrivial witness: the family of continuous real-valued functions on finite compact
metric Borel spaces is locally sliceable. -/
theorem isLocallySliceableFamily_finiteDomain :
    IsLocallySliceableFamily {f : CompactContinuousMap | Finite f.domain} := by
  rw [isLocallySliceableFamily_iff]
  intro x _ f hfx U hU
  obtain ⟨r, hr, hU_sub⟩ := mem_nhds_iff_exists_ghZeroDist.1 hU
  have huc : UniformContinuous f.toFun :=
    CompactSpace.uniformContinuous_of_continuous f.toFun.continuous
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuous_iff.1 huc (r / 2) (half_pos hr)
  let η := min (r / 6) (δ₀ / 3)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨ball x (η / 2), ball_mem_nhds x (half_pos hη), fun x' ⟨hx'F, hx'W⟩ ↦ ?_⟩
  have hx'fin : Finite x' := by
    obtain ⟨g, hgF, hgx'⟩ := hx'F
    rw [← hgx']
    exact hgF
  have hgh : ghDist f.domain.Carrier x'.Carrier < η / 2 := by
    rw [hfx]
    simpa only [mem_ball, dist_comm, dist_eq_ghDist] using hx'W
  obtain ⟨i, hi⟩ := exists_isQuasiIsometry_of_ghDist_lt hgh
  have hi' : Metric.IsQuasiIsometry 1 η i := by
    simpa only [mul_div_cancel₀ η two_ne_zero] using hi
  obtain ⟨j, hj, hij⟩ := exists_approxInverse_isQuasiIsometry hi'
  have hdisc : DiscreteTopology x' := Finite.instDiscreteTopology
  let f' : CompactContinuousMap := ⟨x', ⟨f.toFun ∘ j, continuous_of_discreteTopology⟩⟩
  have hf'_mem : f' ∈ U := by
    refine hU_sub f' ?_
    have hi_half : Metric.IsQuasiIsometry 1 (r / 2) i :=
      hi'.mono le_rfl (by linarith [min_le_left (r / 6) (δ₀ / 3)])
    have hj_half : Metric.IsQuasiIsometry 1 (r / 2) j :=
      hj.mono le_rfl (by linarith [min_le_left (r / 6) (δ₀ / 3)])
    have hfi : ∀ u : f.domain, |f'.toFun (i u) - f.toFun u| ≤ r / 2 := fun u ↦ by
      have hdist_u : dist (j (i u)) u ≤ 2 * η := by
        have h1 := (abs_sub_le_iff.1 ((isQuasiIsometry_one_iff.1 hi').2.1 (j (i u)) u)).2
        have h2 := hij (i u)
        linarith
      have hdist_lt : dist (j (i u)) u < δ₀ :=
        hdist_u.trans_lt (by linarith [min_le_right (r / 6) (δ₀ / 3)])
      have hfd : |f.toFun (j (i u)) - f.toFun u| < r / 2 := by
        simpa only [Real.dist_eq] using hδ₀_spec hdist_lt
      exact hfd.le
    have hinf : ghZeroDist f f' ≤ r / 2 := by
      rw [ghZeroDist_def]
      exact csInf_le (ghZeroDistSet_bddBelow f f')
        ⟨half_pos hr, i, j, hi_half, hj_half, hfi, fun y ↦ by
          change |f.toFun (j y) - f.toFun (j y)| ≤ r / 2
          rw [sub_self, abs_zero]
          linarith⟩
    exact hinf.trans_lt (half_lt_self hr)
  exact ⟨f', hf'_mem, rfl⟩

/-- Negative sharpness witness: the canonical boundary inclusion $[0, 1] \hookrightarrow \mathbb{R}$
is not locally sliceable. -/
theorem not_isLocallySliceableMap_Icc_val :
    ¬ IsLocallySliceableMap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  intro h
  obtain ⟨W, hW, hW_spec⟩ := h 0 ⟨0, le_rfl, zero_le_one⟩ rfl univ univ_mem
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hW
  have hx' : -(r / 2) ∈ W := hr_sub (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  obtain ⟨f', -, hf'⟩ := hW_spec (-(r / 2)) hx'
  linarith [f'.2.1]

end Witnesses

end PaperLib.GromovHausdorff

end
