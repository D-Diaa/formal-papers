/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt

/-!
# The Moore Plane (Niemytzky's Tangent Disc Topology)

This module constructs the Moore plane (also known as Niemytzky's tangent disc topology on the
closed upper half-plane $M = \{(x, y) \in \mathbb{R}^2 \mid y \ge 0\}$), formalized under
standard Lean axioms:

1. **Carrier and tangent disc neighborhood bases (`TopologicalSpace.MoorePlane`)**: the closed upper
   half-plane equipped with open Euclidean discs in the interior $y > 0$ and open discs tangent to
   the horizontal axis at boundary points $y = 0$, together with countable local bases of radii
   $(n + 1)^{-1}$.
2. **Topological structure, first countability, and $T_3$ separation**: openness of basic tangent
   disc neighborhoods via the Euclidean triangle inequality, neighborhood filter bases and first
   countability, continuity of both real coordinate projections, Hausdorffness ($T_2$), the closure
   inclusion $\overline{B(p, r / 2)} \subseteq B(p, r)$, regularity, and the $T_3$ property.
3. **Closed discrete boundary axis, separability, non-normality, and non-metrizability**:
   closedness of every subset of the horizontal boundary axis $y = 0$, separability via rational
   points in the open upper half-plane, failure of normality via Jones's cardinality argument, and
   failure of metrizability.

## Main definitions

- `TopologicalSpace.MoorePlane`, `TopologicalSpace.MoorePlane.origin`,
  `TopologicalSpace.MoorePlane.basicSet`, `TopologicalSpace.MoorePlane.localBase`: carrier,
  origin, positive-radius basic neighborhoods, and countable local bases.
- `TopologicalSpace.MoorePlane.instTopologicalSpace`: Niemytzky's tangent disc topology on
  `TopologicalSpace.MoorePlane`.

## Main results

- `TopologicalSpace.MoorePlane.isOpen_iff`, `TopologicalSpace.MoorePlane.isOpen_basicSet`,
  `TopologicalSpace.MoorePlane.hasBasis_nhds_basicSet`,
  `TopologicalSpace.MoorePlane.hasCountableBasis_nhds_localBase`,
  `TopologicalSpace.MoorePlane.instFirstCountableTopology`: openness of basic tangent discs,
  neighborhood bases, and first countability.
- `TopologicalSpace.MoorePlane.continuous_x`, `TopologicalSpace.MoorePlane.continuous_y`,
  `TopologicalSpace.MoorePlane.instT2Space`,
  `TopologicalSpace.MoorePlane.closure_basicSet_half_subset`,
  `TopologicalSpace.MoorePlane.instRegularSpace`, `TopologicalSpace.MoorePlane.instT3Space`:
  coordinate continuity, Hausdorffness, regularity, and the $T_3$ separation axiom.
- `TopologicalSpace.MoorePlane.basicSet_inter_y_zero`,
  `TopologicalSpace.MoorePlane.isClosed_of_subset_y_zero`,
  `TopologicalSpace.MoorePlane.instSeparableSpace`,
  `TopologicalSpace.MoorePlane.not_normalSpace`,
  `TopologicalSpace.MoorePlane.not_metrizableSpace`: closedness of boundary subsets, separability,
  non-normality, and non-metrizability.

## References

- Lynn Arthur Steen and J. Arthur Seebach, Jr., *Counterexamples in Topology*, 2nd ed.,
  Springer-Verlag, New York, 1978, Example 82, doi:10.1007/978-1-4612-6290-9.
- Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, Vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.

## Tags

Moore plane, Niemytzky plane, tangent disc topology, regular space, non-normal space,
non-metrizable space
-/

public section

open Filter Set Topology

namespace TopologicalSpace

/-- The Moore plane carrier `{(x, y) ∈ ℝ² | 0 ≤ y}`, equipped with Niemytzky's tangent disc
topology. -/
@[ext]
structure MoorePlane : Type where
  /-- Horizontal real coordinate of a point in the closed upper half-plane. -/
  x : ℝ
  /-- Vertical nonnegative real coordinate of a point in the closed upper half-plane. -/
  y : ℝ
  /-- Proof that the vertical coordinate lies in the closed upper half-plane `0 ≤ y`. -/
  y_nonneg : 0 ≤ y

namespace MoorePlane

/-- The origin `(0, 0)` of the Moore plane. -/
@[expose]
def origin : MoorePlane :=
  ⟨0, 0, le_rfl⟩

/-- Definitional unfolding of `TopologicalSpace.MoorePlane.origin`. -/
theorem origin_def : origin = ⟨0, 0, le_rfl⟩ :=
  rfl

/-- Horizontal coordinate of `TopologicalSpace.MoorePlane.origin`. -/
@[simp, grind =]
theorem origin_x : origin.x = 0 :=
  rfl

/-- Vertical coordinate of `TopologicalSpace.MoorePlane.origin`. -/
@[simp, grind =]
theorem origin_y : origin.y = 0 :=
  rfl

/-- The Moore plane contains at least two distinct points (for instance `(0, 0)` and `(1, 0)`). -/
instance instNontrivial : Nontrivial MoorePlane :=
  ⟨⟨origin, ⟨1, 0, le_rfl⟩, fun h ↦ zero_ne_one (congrArg MoorePlane.x h)⟩⟩

/-- Basic Niemytzky neighborhood of `p : MoorePlane` of radius `r`: the open Euclidean disc
centered at `p` of radius `r` intersected with the upper half-plane when `0 < p.y`, and `{p}` union
the open Euclidean disc centered at `(p.x, r)` of radius `r` tangent to the horizontal axis at `p`
when `p.y = 0`. -/
@[expose]
def basicSet (p : MoorePlane) (r : ℝ) : Set MoorePlane :=
  {q : MoorePlane |
    (0 < p.y ∧ (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2) ∨
      (p.y = 0 ∧ (q = p ∨ (q.x - p.x) ^ 2 + (q.y - r) ^ 2 < r ^ 2))}

/-- Definitional unfolding of `TopologicalSpace.MoorePlane.basicSet`. -/
theorem basicSet_def (p : MoorePlane) (r : ℝ) :
    basicSet p r =
      {q : MoorePlane |
        (0 < p.y ∧ (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2) ∨
          (p.y = 0 ∧ (q = p ∨ (q.x - p.x) ^ 2 + (q.y - r) ^ 2 < r ^ 2))} :=
  rfl

/-- Membership characterization for `TopologicalSpace.MoorePlane.basicSet`. -/
theorem mem_basicSet_iff {p q : MoorePlane} {r : ℝ} :
    q ∈ basicSet p r ↔
      (0 < p.y ∧ (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2) ∨
        (p.y = 0 ∧ (q = p ∨ (q.x - p.x) ^ 2 + (q.y - r) ^ 2 < r ^ 2)) :=
  Iff.rfl

/-- For an interior point `0 < p.y`, `basicSet p r` is the open Euclidean disc of radius `r`
within `MoorePlane`. -/
theorem basicSet_of_y_pos {p : MoorePlane} (hp : 0 < p.y) (r : ℝ) :
    basicSet p r = {q : MoorePlane | (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2} := by
  ext q
  simp [mem_basicSet_iff, hp, ne_of_gt hp]

/-- For a boundary point `p.y = 0`, `basicSet p r` is `{p}` together with the open Euclidean disc
centered at `(p.x, r)` of radius `r`. -/
theorem basicSet_of_y_zero {p : MoorePlane} (hp : p.y = 0) (r : ℝ) :
    basicSet p r = {p} ∪ {q : MoorePlane | (q.x - p.x) ^ 2 + (q.y - r) ^ 2 < r ^ 2} := by
  ext q
  simp [mem_basicSet_iff, hp]

/-- Countable local neighborhood base `localBase n p = basicSet p (1 / (n + 1))` at
`p : MoorePlane`. -/
@[expose]
noncomputable def localBase (n : ℕ) (p : MoorePlane) : Set MoorePlane :=
  basicSet p (1 / ((n : ℝ) + 1))

/-- Definitional unfolding of `TopologicalSpace.MoorePlane.localBase`. -/
theorem localBase_def (n : ℕ) (p : MoorePlane) :
    localBase n p = basicSet p (1 / ((n : ℝ) + 1)) :=
  rfl

/-- Membership characterization for `TopologicalSpace.MoorePlane.localBase`. -/
@[simp, grind =]
theorem mem_localBase_iff {n : ℕ} {p q : MoorePlane} :
    q ∈ localBase n p ↔ q ∈ basicSet p (1 / ((n : ℝ) + 1)) :=
  Iff.rfl

/-- Every point `p : MoorePlane` belongs to `basicSet p r` whenever `0 < r`. -/
theorem self_mem_basicSet {p : MoorePlane} {r : ℝ} (hr : 0 < r) :
    p ∈ basicSet p r := by
  rcases eq_or_lt_of_le p.y_nonneg with hy0 | hy_pos
  · exact Or.inr ⟨hy0.symm, Or.inl rfl⟩
  · refine Or.inl ⟨hy_pos, ?_⟩
    simpa using sq_pos_of_pos hr

/-- `basicSet p r` is monotone in the radius `r` for `0 ≤ r₁ ≤ r₂`. -/
theorem basicSet_mono {p : MoorePlane} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    basicSet p r₁ ⊆ basicSet p r₂ := by
  intro q hq
  rcases hq with ⟨hy, hball⟩ | ⟨hy0, rfl | hdisc⟩
  · refine Or.inl ⟨hy, lt_of_lt_of_le hball ?_⟩
    nlinarith
  · exact Or.inr ⟨hy0, Or.inl rfl⟩
  · refine Or.inr ⟨hy0, Or.inr ?_⟩
    nlinarith [q.y_nonneg]

private lemma tangent_disc_y_pos_and_lt {q : MoorePlane} {x₀ r : ℝ} (hr : 0 < r)
    (h : (q.x - x₀) ^ 2 + (q.y - r) ^ 2 < r ^ 2) :
    0 < q.y ∧ q.y < 2 * r ∧ (q.x - x₀) ^ 2 + q.y ^ 2 < 2 * r * q.y := by
  have hqy0 : 0 ≤ q.y := q.y_nonneg
  have hsq : 0 ≤ (q.x - x₀) ^ 2 := sq_nonneg _
  have halg : (q.x - x₀) ^ 2 + q.y ^ 2 < 2 * r * q.y := by nlinarith
  have hy_pos : 0 < q.y := by nlinarith
  have hy_lt : q.y < 2 * r := by nlinarith
  exact ⟨hy_pos, hy_lt, halg⟩

private lemma euclid_triangle (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    Real.sqrt ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2) ≤
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) +
        Real.sqrt ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2) := by
  set a := x₁ - x₂
  set b := y₁ - y₂
  set c := x₂ - x₃
  set d := y₂ - y₃
  have hx : x₁ - x₃ = a + c := by ring
  have hy : y₁ - y₃ = b + d := by ring
  rw [hx, hy]
  set u := Real.sqrt (a ^ 2 + b ^ 2)
  set v := Real.sqrt (c ^ 2 + d ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : (a * d - b * c) ^ 2 ≥ 0 := sq_nonneg _
  have hprod_sq : (a * c + b * d) ^ 2 ≤ (u * v) ^ 2 := by nlinarith
  have huv_nn : 0 ≤ u * v := mul_nonneg hu0 hv0
  have habs : a * c + b * d ≤ u * v := by nlinarith
  nlinarith

private lemma euclid_ball_trans {x₁ y₁ x₂ y₂ x₃ y₃ r : ℝ} (hr : 0 < r)
    (h₁ : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 <
      (r - Real.sqrt ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) ^ 2)
    (h₂ : (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 < r ^ 2) :
    (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2 < r ^ 2 := by
  set d := Real.sqrt ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)
  have hd_lt : d < r := (Real.sqrt_lt' hr).mpr h₂
  have hε : 0 < r - d := sub_pos.mpr hd_lt
  have h1_lt : Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) < r - d := (Real.sqrt_lt' hε).mpr h₁
  have h13 : Real.sqrt ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2) < r :=
    lt_of_le_of_lt (euclid_triangle x₁ y₁ x₂ y₂ x₃ y₃) (by linarith)
  exact (Real.sqrt_lt' hr).mp h13

/-- Niemytzky's tangent disc topology on `MoorePlane`: a set `s` is open if every `p ∈ s` admits
`r > 0` with `basicSet p r ⊆ s`. -/
instance instTopologicalSpace : TopologicalSpace MoorePlane where
  IsOpen s := ∀ p ∈ s, ∃ r > 0, basicSet p r ⊆ s
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter s t hs ht p hp := by
    rcases hs p hp.1 with ⟨r₁, hr₁, hsub₁⟩
    rcases ht p hp.2 with ⟨r₂, hr₂, hsub₂⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦ ⟨?_, ?_⟩⟩
    · exact hsub₁ (basicSet_mono (le_of_lt (lt_min hr₁ hr₂)) (min_le_left r₁ r₂) hq)
    · exact hsub₂ (basicSet_mono (le_of_lt (lt_min hr₁ hr₂)) (min_le_right r₁ r₂) hq)
  isOpen_sUnion S hS p hp := by
    rcases mem_sUnion.mp hp with ⟨t, htS, hpt⟩
    rcases hS t htS p hpt with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem htS)⟩

/-- Openness characterization in `MoorePlane`: `s` is open if and only if every `p ∈ s` admits a
positive radius `r > 0` with `basicSet p r ⊆ s`. -/
theorem isOpen_iff {s : Set MoorePlane} :
    IsOpen s ↔ ∀ p ∈ s, ∃ r > 0, basicSet p r ⊆ s :=
  Iff.rfl

/-- Every basic Niemytzky set `basicSet p r` of positive radius `0 < r` is open in `MoorePlane`. -/
theorem isOpen_basicSet {p : MoorePlane} {r : ℝ} (hr : 0 < r) :
    IsOpen (basicSet p r) := by
  rw [isOpen_iff]
  intro q hq
  rcases hq with ⟨hpy, hball⟩ | ⟨hpy0, rfl | hdisc⟩
  · -- Case 1: interior disc around `p`, `0 < p.y`
    set d := Real.sqrt ((q.x - p.x) ^ 2 + (q.y - p.y) ^ 2)
    have hε : 0 < r - d := sub_pos.mpr ((Real.sqrt_lt' hr).mpr hball)
    rcases eq_or_lt_of_le q.y_nonneg with hqy0 | hqy_pos
    · refine ⟨(r - d) / 2, half_pos hε, fun w hw ↦ ?_⟩
      rcases hw with ⟨hqy', _⟩ | ⟨_, rfl | hw_disc⟩
      · linarith
      · exact Or.inl ⟨hpy, hball⟩
      · obtain ⟨_, hw_lt, hw_alg⟩ := tangent_disc_y_pos_and_lt (half_pos hε) hw_disc
        have hwq_sq : (w.x - q.x) ^ 2 + (w.y - q.y) ^ 2 < (r - d) ^ 2 := by
          rw [← hqy0]
          nlinarith
        exact Or.inl ⟨hpy, euclid_ball_trans hr hwq_sq hball⟩
    · refine ⟨r - d, hε, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, hw_ball⟩ | ⟨hqy0, _⟩
      · exact Or.inl ⟨hpy, euclid_ball_trans hr hw_ball hball⟩
      · linarith
  · -- Case 2: boundary point `q = p`
    exact ⟨r, hr, Subset.rfl⟩
  · -- Case 3: interior point `q` of a boundary tangent disc at `p`
    obtain ⟨hqy_pos, -, -⟩ := tangent_disc_y_pos_and_lt hr hdisc
    set d := Real.sqrt ((q.x - p.x) ^ 2 + (q.y - r) ^ 2)
    have hε : 0 < r - d := sub_pos.mpr ((Real.sqrt_lt' hr).mpr hdisc)
    refine ⟨r - d, hε, fun w hw ↦ ?_⟩
    rcases hw with ⟨_, hw_ball⟩ | ⟨hqy0, _⟩
    · exact Or.inr ⟨hpy0, Or.inr (euclid_ball_trans hr hw_ball hdisc)⟩
    · linarith

/-- The neighborhoods of any `p : MoorePlane` admit the positive-radius sets `basicSet p r`
(`0 < r`) as a filter basis. -/
theorem hasBasis_nhds_basicSet (p : MoorePlane) :
    (𝓝 p).HasBasis (fun r : ℝ ↦ 0 < r) (basicSet p) := by
  refine Filter.HasBasis.mk fun s ↦ ?_
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨t, hts, hto, hpt⟩
    rcases isOpen_iff.mp hto p hpt with ⟨r, hr, hrt⟩
    exact ⟨r, hr, hrt.trans hts⟩
  · rintro ⟨r, hr, hrs⟩
    exact ⟨basicSet p r, hrs, isOpen_basicSet hr, self_mem_basicSet hr⟩

/-- The countable family `localBase n p = basicSet p (1 / (n + 1))` (`n : ℕ`) forms a countable
neighborhood basis at `p : MoorePlane`. -/
theorem hasCountableBasis_nhds_localBase (p : MoorePlane) :
    (𝓝 p).HasCountableBasis (fun _ : ℕ ↦ True) (fun n ↦ localBase n p) where
  countable := to_countable _
  toHasBasis := by
    refine Filter.HasBasis.mk fun s ↦ ?_
    rw [(hasBasis_nhds_basicSet p).mem_iff]
    constructor
    · rintro ⟨r, hr, hrs⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      have hn_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨n, trivial, (basicSet_mono hn_pos.le hn.le).trans hrs⟩
    · rintro ⟨n, -, hns⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, hns⟩

/-- The Moore plane is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology MoorePlane where
  nhds_generated_countable p := (hasCountableBasis_nhds_localBase p).isCountablyGenerated

private lemma coord_sq_lt_of_mem_basicSet_half {p q : MoorePlane} {ε : ℝ} (hε : 0 < ε)
    (hq : q ∈ basicSet p (ε / 2)) :
    (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < ε ^ 2 := by
  rcases hq with ⟨_, hball⟩ | ⟨hpy0, rfl | hdisc⟩
  · nlinarith
  · simpa using sq_pos_of_pos hε
  · obtain ⟨_, hqy_lt, hqy_alg⟩ := tangent_disc_y_pos_and_lt (half_pos hε) hdisc
    rw [hpy0]
    nlinarith

/-- The horizontal coordinate projection `MoorePlane.x : MoorePlane → ℝ` is continuous. -/
theorem continuous_x : Continuous MoorePlane.x := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, (hasBasis_nhds_basicSet p).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  have hsq := coord_sq_lt_of_mem_basicSet_half hε hq
  have hx_sq : (q.x - p.x) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (q.y - p.y)]
  rw [Metric.mem_ball, Real.dist_eq]
  exact abs_lt_of_sq_lt_sq hx_sq hε.le

/-- The vertical coordinate projection `MoorePlane.y : MoorePlane → ℝ` is continuous. -/
theorem continuous_y : Continuous MoorePlane.y := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, (hasBasis_nhds_basicSet p).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  have hsq := coord_sq_lt_of_mem_basicSet_half hε hq
  have hy_sq : (q.y - p.y) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (q.x - p.x)]
  rw [Metric.mem_ball, Real.dist_eq]
  exact abs_lt_of_sq_lt_sq hy_sq hε.le

/-- The Moore plane is a Hausdorff (`T₂`) topological space. -/
instance instT2Space : T2Space MoorePlane := by
  refine T2Space.of_injective_continuous (f := fun p : MoorePlane ↦ (p.x, p.y)) ?_
    (continuous_x.prodMk continuous_y)
  intro p q hpq
  exact MoorePlane.ext (Prod.mk.inj hpq).1 (Prod.mk.inj hpq).2

private lemma isClosed_euclid_le (a b c : ℝ) :
    IsClosed {w : MoorePlane | (w.x - a) ^ 2 + (w.y - b) ^ 2 ≤ c} :=
  isClosed_le
    (((continuous_x.sub continuous_const).pow 2).add
      ((continuous_y.sub continuous_const).pow 2))
    continuous_const

/-- For every `p : MoorePlane` and `0 < r`, the closure of `basicSet p (r / 2)` is contained in
`basicSet p r`. -/
theorem closure_basicSet_half_subset {p : MoorePlane} {r : ℝ} (hr : 0 < r) :
    closure (basicSet p (r / 2)) ⊆ basicSet p r := by
  rcases eq_or_lt_of_le p.y_nonneg with hpy0 | hpy_pos
  · have hp0 : p.y = 0 := hpy0.symm
    have hsub :
        basicSet p (r / 2) ⊆
          {w : MoorePlane | (w.x - p.x) ^ 2 + (w.y - r / 2) ^ 2 ≤ (r / 2) ^ 2} := by
      intro w hw
      rcases hw with ⟨hpy', _⟩ | ⟨_, rfl | hdisc⟩
      · linarith
      · change (w.x - w.x) ^ 2 + (w.y - r / 2) ^ 2 ≤ (r / 2) ^ 2
        rw [hp0]
        nlinarith
      · exact hdisc.le
    intro q hq
    have hq_le : (q.x - p.x) ^ 2 + (q.y - r / 2) ^ 2 ≤ (r / 2) ^ 2 :=
      closure_minimal hsub (isClosed_euclid_le p.x (r / 2) ((r / 2) ^ 2)) hq
    rcases eq_or_lt_of_le q.y_nonneg with hqy0 | hqy_pos
    · have hqy_zero : q.y = 0 := hqy0.symm
      have hqx_eq : q.x = p.x := by
        rw [hqy_zero] at hq_le
        nlinarith [sq_nonneg (q.x - p.x)]
      exact Or.inr ⟨hp0, Or.inl (MoorePlane.ext hqx_eq (hqy_zero.trans hp0.symm))⟩
    · refine Or.inr ⟨hp0, Or.inr ?_⟩
      nlinarith [mul_pos hr hqy_pos]
  · have hsub :
        basicSet p (r / 2) ⊆
          {w : MoorePlane | (w.x - p.x) ^ 2 + (w.y - p.y) ^ 2 ≤ (r / 2) ^ 2} := by
      intro w hw
      rcases hw with ⟨_, hball⟩ | ⟨hp0, _⟩
      · exact hball.le
      · linarith
    intro q hq
    have hq_le : (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 ≤ (r / 2) ^ 2 :=
      closure_minimal hsub (isClosed_euclid_le p.x p.y ((r / 2) ^ 2)) hq
    refine Or.inl ⟨hpy_pos, ?_⟩
    nlinarith

/-- The Moore plane is a regular topological space. -/
instance instRegularSpace : RegularSpace MoorePlane := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun p s hs ↦ ?_
  obtain ⟨r, hr, hrs⟩ := (hasBasis_nhds_basicSet p).mem_iff.mp hs
  refine ⟨closure (basicSet p (r / 2)), ?_, isClosed_closure,
    (closure_basicSet_half_subset hr).trans hrs⟩
  exact mem_of_superset ((hasBasis_nhds_basicSet p).mem_of_mem (half_pos hr)) subset_closure

/-- The Moore plane is a `T₃` (regular Hausdorff) topological space. -/
instance instT3Space : T3Space MoorePlane :=
  ⟨⟩

/-- On a boundary point `p.y = 0`, `basicSet p r` (`0 < r`) meets the horizontal axis
`{q | q.y = 0}` solely at `p`. -/
theorem basicSet_inter_y_zero {p : MoorePlane} (hp : p.y = 0) {r : ℝ} (hr : 0 < r) :
    basicSet p r ∩ {q : MoorePlane | q.y = 0} = {p} := by
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hq, hqy0⟩
    rcases hq with ⟨hpy_pos, _⟩ | ⟨_, rfl | hdisc⟩
    · linarith
    · rfl
    · obtain ⟨hqy_pos, -, -⟩ := tangent_disc_y_pos_and_lt hr hdisc
      linarith
  · rintro rfl
    exact ⟨self_mem_basicSet hr, hp⟩

/-- Every subset of the boundary horizontal axis `{p : MoorePlane | p.y = 0}` is closed in
`MoorePlane`. -/
theorem isClosed_of_subset_y_zero {A : Set MoorePlane} (hA : ∀ p ∈ A, p.y = 0) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro p hpA
  rcases eq_or_lt_of_le p.y_nonneg with hpy0 | hpy_pos
  · refine ⟨1, zero_lt_one, fun q hq hqA ↦ ?_⟩
    have hq_eq : q = p := by
      have hmem : q ∈ basicSet p 1 ∩ {w : MoorePlane | w.y = 0} := ⟨hq, hA q hqA⟩
      rwa [basicSet_inter_y_zero hpy0.symm zero_lt_one, mem_singleton_iff] at hmem
    exact hpA (hq_eq ▸ hqA)
  · refine ⟨p.y, hpy_pos, fun q hq hqA ↦ ?_⟩
    rcases hq with ⟨_, hball⟩ | ⟨hpy0, _⟩
    · have hqy0 : q.y = 0 := hA q hqA
      rw [hqy0] at hball
      nlinarith [sq_nonneg (q.x - p.x)]
    · linarith

/-- The Moore plane is separable, with countable dense subset given by rational coordinates in the
open upper half-plane. -/
instance instSeparableSpace : SeparableSpace MoorePlane := by
  let ratPt : ℚ × {q : ℚ // 0 < q} → MoorePlane := fun r ↦
    ⟨(r.1 : ℝ), (r.2.1 : ℝ), le_of_lt (by exact_mod_cast r.2.2)⟩
  refine ⟨range ratPt, countable_range ratPt, fun p ↦ ?_⟩
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_basicSet p)]
  intro r hr
  rcases eq_or_lt_of_le p.y_nonneg with hpy0 | hpy_pos
  · obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (lt_add_of_pos_right p.x (half_pos hr))
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (half_lt_self hr)
    have hqy_pos_real : (0 : ℝ) < (qy : ℝ) := lt_trans (half_pos hr) hqy1
    have hqy_pos : 0 < qy := by exact_mod_cast hqy_pos_real
    let w : MoorePlane := ratPt (qx, ⟨qy, hqy_pos⟩)
    refine ⟨w, mem_range_self _, Or.inr ⟨hpy0.symm, Or.inr ?_⟩⟩
    change ((qx : ℝ) - p.x) ^ 2 + ((qy : ℝ) - r) ^ 2 < r ^ 2
    nlinarith
  · obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (lt_add_of_pos_right p.x (half_pos hr))
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (lt_add_of_pos_right p.y (half_pos hr))
    have hqy_pos_real : (0 : ℝ) < (qy : ℝ) := lt_trans hpy_pos hqy1
    have hqy_pos : 0 < qy := by exact_mod_cast hqy_pos_real
    let w : MoorePlane := ratPt (qx, ⟨qy, hqy_pos⟩)
    refine ⟨w, mem_range_self _, Or.inl ⟨hpy_pos, ?_⟩⟩
    change ((qx : ℝ) - p.x) ^ 2 + ((qy : ℝ) - p.y) ^ 2 < r ^ 2
    nlinarith

/-- The Moore plane is not a normal space (Jones's lemma: separating arbitrary subsets of the
boundary axis from their axis-complements and intersecting with a countable dense subset would
inject `Set ℝ` into the power set of a countable set). -/
theorem not_normalSpace : ¬ NormalSpace MoorePlane := by
  intro hnorm
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense MoorePlane
  let axisSet : Set ℝ → Set MoorePlane := fun s ↦ {p : MoorePlane | p.y = 0 ∧ p.x ∈ s}
  have hsep : ∀ s : Set ℝ, SeparatedNhds (axisSet s) (axisSet sᶜ) := by
    intro s
    refine normal_separation
      (isClosed_of_subset_y_zero fun _ hp ↦ hp.1)
      (isClosed_of_subset_y_zero fun _ hp ↦ hp.1)
      (Set.disjoint_left.mpr fun p hps hpsc ↦ hpsc.2 hps.2)
  choose U hU using fun s ↦ hsep s
  choose V hU_open hV_open hsU hscV hUV_disj using hU
  let φ : Set ℝ → Set D := fun s ↦ (Subtype.val : D → MoorePlane) ⁻¹' U s
  have hmem_ne : ∀ {s t : Set ℝ} {x : ℝ}, φ s = φ t → x ∈ s → x ∈ t := by
    intro s t x hφ hxs
    by_contra hxt
    let p : MoorePlane := ⟨x, 0, le_rfl⟩
    have hpU : p ∈ U s := hsU s ⟨rfl, hxs⟩
    have hpV : p ∈ V t := hscV t ⟨rfl, hxt⟩
    have hopen : IsOpen (U s ∩ V t) := (hU_open s).inter (hV_open t)
    obtain ⟨q, ⟨hqUs, hqVt⟩, hqD⟩ := hDd.inter_open_nonempty (U s ∩ V t) hopen ⟨p, hpU, hpV⟩
    have hq_mem : (⟨q, hqD⟩ : D) ∈ φ s := hqUs
    rw [hφ] at hq_mem
    exact (hUV_disj t).le_bot ⟨hq_mem, hqVt⟩
  have hφ_inj : Function.Injective φ := by
    intro s t hφ
    ext x
    exact ⟨hmem_ne hφ, hmem_ne hφ.symm⟩
  have hle_set : Cardinal.mk (Set ℝ) ≤ Cardinal.mk (Set D) := Cardinal.mk_le_of_injective hφ_inj
  rw [Cardinal.mk_set, Cardinal.mk_set] at hle_set
  have hD_le : Cardinal.mk D ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hDc
  have hpow_le : (2 : Cardinal) ^ Cardinal.mk D ≤ (2 : Cardinal) ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_left two_ne_zero hD_le
  have htwo_aleph0 : (2 : Cardinal) ^ Cardinal.aleph0 = Cardinal.mk ℝ := by
    rw [Cardinal.mk_real, Cardinal.continuum]
  have hcontra : (2 : Cardinal) ^ Cardinal.mk ℝ ≤ Cardinal.mk ℝ :=
    (hle_set.trans hpow_le).trans_eq htwo_aleph0
  exact not_lt_of_ge hcontra (Cardinal.cantor (Cardinal.mk ℝ))

/-- The Moore plane is not metrizable: it is separable, whereas its boundary axis `{p | p.y = 0}`
is an uncountable discrete subspace. -/
theorem not_metrizableSpace : ¬ MetrizableSpace MoorePlane := by
  intro hmetr
  let axis : Set MoorePlane := {p : MoorePlane | p.y = 0}
  have hsep_axis : IsSeparable axis := by
    obtain ⟨d, hdc, hdd⟩ := exists_countable_dense MoorePlane
    exact ⟨d, hdc, fun p _ ↦ hdd p⟩
  have hsep_sub : SeparableSpace axis := hsep_axis.separableSpace
  have hdisc : DiscreteTopology axis := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    have hclosed_compl : IsClosed ((Subtype.val '' sᶜ) : Set MoorePlane) := by
      refine isClosed_of_subset_y_zero ?_
      rintro _ ⟨⟨p, hp⟩, _, rfl⟩
      exact hp
    have hpre : (Subtype.val : axis → MoorePlane) ⁻¹' (Subtype.val '' sᶜ) = sᶜ :=
      Subtype.val_injective.preimage_image sᶜ
    rw [← isClosed_compl_iff, ← hpre]
    exact hclosed_compl.preimage continuous_subtype_val
  obtain ⟨d, hdc, hdd⟩ := exists_countable_dense axis
  have hd_univ : d = univ := by
    have hcl : closure d = d := (isClosed_discrete d).closure_eq
    rw [← hcl]
    exact hdd.closure_eq
  have hcount_axis : (univ : Set axis).Countable := hd_univ ▸ hdc
  let emb : ℝ → axis := fun x ↦ ⟨⟨x, 0, le_rfl⟩, rfl⟩
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    exact congrArg (fun z : axis ↦ z.1.x) h
  have hcount_real : (univ : Set ℝ).Countable := by
    refine countable_of_injective_of_countable_image hemb_inj.injOn ?_
    exact hcount_axis.mono (subset_univ _)
  exact Cardinal.not_countable_real hcount_real

end MoorePlane

end TopologicalSpace
