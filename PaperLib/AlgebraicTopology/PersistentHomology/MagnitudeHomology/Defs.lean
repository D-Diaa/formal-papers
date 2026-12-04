/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Group.AddTorsor

import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Metric Betweenness, Metric Chains, Smooth and Singular Vertices, and Face Maps

This module develops the metric and combinatorial foundations of magnitude homology on
pseudo-metric and metric spaces:

- **Metric betweenness**: weak and strict metric betweenness (`PaperLib.Metric.IsMetricBetween`,
  `PaperLib.Metric.IsStrictMetricBetween`), four-point inner and outer transitivity, and
  identification with `Wbtw ℝ` / `Sbtw ℝ` in metric affine spaces modeled on strictly convex real
  normed spaces.
- **Metric chains and chain length**: raw chains, proper chains, fixed-length chains, and
  fixed-endpoint chains (`PaperLib.MagnitudeHomology.RawChain`, `ProperChain`,
  `EndpointProperChain`, `rawChainLength`, `ProperChainOfLength`, `EndpointProperChainOfLength`),
  together with endpoint partitions and triangle-inequality length bounds.
- **Smooth and singular vertices**: interior smoothness and singularity predicates, vertex sets,
  and counting identities (`PaperLib.MagnitudeHomology.IsSmoothAt`, `IsSingularAt`,
  `smoothIndices`, `singularIndices`, `smoothCount`, `singularCount`).
- **Face maps and persistence of singularity**: vertex-deletion face maps
  (`PaperLib.MagnitudeHomology.faceMap`, `ProperChain.faceOfSmooth`), the simplicial face identity,
  exact length-defect formulas, smoothness characterization via length preservation, two-step
  smoothness commutation, and persistence of singular vertices under smooth face deletions.

## Main definitions

- `PaperLib.Metric.IsMetricBetween`, `PaperLib.Metric.IsStrictMetricBetween`: metric and strict
  metric betweenness on pseudo-metric spaces.
- `PaperLib.MagnitudeHomology.RawChain`, `PaperLib.MagnitudeHomology.MemRawChain`,
  `PaperLib.MagnitudeHomology.IsProperChain`, `PaperLib.MagnitudeHomology.ProperChain`,
  `PaperLib.MagnitudeHomology.EndpointProperChain`: raw, proper, and fixed-endpoint $n$-chains.
- `PaperLib.MagnitudeHomology.rawChainLength`, `PaperLib.MagnitudeHomology.ProperChain.length`,
  `PaperLib.MagnitudeHomology.RawChainOfLength`,
  `PaperLib.MagnitudeHomology.ProperChainOfLength`,
  `PaperLib.MagnitudeHomology.EndpointProperChainOfLength`: chain length and fixed-length chain
  types.
- `PaperLib.MagnitudeHomology.IsSmoothAt`, `PaperLib.MagnitudeHomology.IsSingularAt`,
  `PaperLib.MagnitudeHomology.smoothIndices`, `PaperLib.MagnitudeHomology.singularIndices`,
  `PaperLib.MagnitudeHomology.smoothCount`, `PaperLib.MagnitudeHomology.singularCount`: smooth and
  singular vertex indices and their cardinalities.
- `PaperLib.MagnitudeHomology.faceMap`, `PaperLib.MagnitudeHomology.ProperChain.faceOfSmooth`,
  `PaperLib.MagnitudeHomology.ProperChainOfLength.faceOfSmooth`,
  `PaperLib.MagnitudeHomology.EndpointProperChainOfLength.faceOfSmooth`: vertex-deletion face maps.

## Main results

- `PaperLib.Metric.isMetricBetween_normedSpace_iff`,
  `PaperLib.Metric.isStrictMetricBetween_normedSpace_iff`,
  `PaperLib.Metric.isStrictMetricBetween_right_of_left`,
  `PaperLib.Metric.isStrictMetricBetween_outer_of_left`: affine segment characterization and
  four-point transitivity of metric betweenness.
- `PaperLib.MagnitudeHomology.ProperChain.equivZero`,
  `PaperLib.MagnitudeHomology.ProperChain.equivOne`,
  `PaperLib.MagnitudeHomology.properChainSigmaEndpointsEquiv`,
  `PaperLib.MagnitudeHomology.dist_endpoints_le_rawChainLength`,
  `PaperLib.MagnitudeHomology.ProperChain.length_pos`,
  `PaperLib.MagnitudeHomology.properChainOfLengthZeroEquiv`,
  `PaperLib.MagnitudeHomology.properChainOfLengthSigmaEndpointsEquiv`: canonical chain bijections,
  endpoint decompositions, and length bounds.
- `PaperLib.MagnitudeHomology.isSmoothAt_succ_castSucc`,
  `PaperLib.MagnitudeHomology.smoothCount_add_singularCount`,
  `PaperLib.MagnitudeHomology.two_le_singularCount_succ`,
  `PaperLib.MagnitudeHomology.singularCount_eq_sub_add_one`: interior smoothness criteria and
  smooth/singular counting laws.
- `PaperLib.MagnitudeHomology.faceMap_faceMap_succ_of_le`,
  `PaperLib.MagnitudeHomology.rawChainLength_sub_faceMap_succ_castSucc`,
  `PaperLib.MagnitudeHomology.rawChainLength_faceMap_le`,
  `PaperLib.MagnitudeHomology.ProperChain.rawChainLength_faceMap_eq_iff_isSmoothAt`,
  `PaperLib.MagnitudeHomology.ProperChain.isSmoothAt_and_isSmoothAt_faceMap_succ_iff`,
  `PaperLib.MagnitudeHomology.ProperChain.isSingularAt_faceMap_of_isSmoothAt`,
  `PaperLib.MagnitudeHomology.ProperChain.smoothCount_faceMap_add_one_le_of_isSmoothAt`:
  simplicial identity, length monotonicity, exact smoothness criteria, two-step commutation, and
  persistence of singularity.

## References

- Leonard M. Blumenthal, *Theory and Applications of Distance Geometry*, Oxford University Press,
  1953.
- Richard Hepworth and Simon Willerton, *Categorifying the magnitude of a graph*, Homology,
  Homotopy and Applications **19** (2017), no. 2, 31–60, doi:10.4310/HHA.2017.v19.n2.a3.
- Tom Leinster and Michael Shulman, *Magnitude homology of enriched categories and metric spaces*,
  Algebraic & Geometric Topology **21** (2021), no. 5, 2175–2221, doi:10.2140/agt.2021.21.2175.
- Ryuki Kaneta and Masahiko Yoshinaga, *Magnitude homology of metric spaces and order complexes*,
  Bulletin of the London Mathematical Society **53** (2021), no. 3, 893–905,
  doi:10.1112/blms.12469.

## Tags

metric betweenness, magnitude homology, proper chain, smooth vertex, singular vertex, face map
-/

public section

namespace PaperLib

namespace Metric

section PseudoMetricBetween

variable {X : Type*} [PseudoMetricSpace X]

/-- Point $y$ lies *metrically between* $x$ and $z$ if $d(x, y) + d(y, z) = d(x, z)$. -/
def IsMetricBetween (x y z : X) : Prop := dist x y + dist y z = dist x z

/-- Characterization of `PaperLib.Metric.IsMetricBetween`. -/
@[grind =]
lemma isMetricBetween_iff {x y z : X} :
    IsMetricBetween x y z ↔ dist x y + dist y z = dist x z := Iff.rfl

/-- Symmetry of metric betweenness in its outer endpoints. -/
theorem IsMetricBetween.symm {x y z : X} (h : IsMetricBetween x y z) : IsMetricBetween z y x := by
  rw [isMetricBetween_iff] at h ⊢
  rw [dist_comm z y, dist_comm y x, dist_comm z x, add_comm]
  exact h

/-- Equivalence expressing symmetry of `PaperLib.Metric.IsMetricBetween` in its outer endpoints. -/
lemma isMetricBetween_comm {x y z : X} : IsMetricBetween x y z ↔ IsMetricBetween z y x :=
  ⟨IsMetricBetween.symm, IsMetricBetween.symm⟩

/-- Every point $x$ lies metrically between $x$ and any point $z$. -/
@[simp]
lemma isMetricBetween_self_left (x z : X) : IsMetricBetween x x z := by
  rw [isMetricBetween_iff, dist_self, zero_add]

/-- Every point $z$ lies metrically between any point $x$ and $z$. -/
@[simp]
lemma isMetricBetween_self_right (x z : X) : IsMetricBetween x z z := by
  rw [isMetricBetween_iff, dist_self, add_zero]

/-- Point $y$ lies *strictly metrically between* $x$ and $z$ if $x \neq y$, $y \neq z$, and
$d(x, y) + d(y, z) = d(x, z)$. -/
def IsStrictMetricBetween (x y z : X) : Prop := x ≠ y ∧ y ≠ z ∧ IsMetricBetween x y z

/-- Characterization of `PaperLib.Metric.IsStrictMetricBetween`. -/
@[grind =]
lemma isStrictMetricBetween_iff {x y z : X} :
    IsStrictMetricBetween x y z ↔ x ≠ y ∧ y ≠ z ∧ IsMetricBetween x y z := Iff.rfl

/-- Left endpoint distinctness $x \neq y$ from `PaperLib.Metric.IsStrictMetricBetween x y z`. -/
lemma IsStrictMetricBetween.ne_left {x y z : X} (h : IsStrictMetricBetween x y z) : x ≠ y := h.1

/-- Right endpoint distinctness $y \neq z$ from `PaperLib.Metric.IsStrictMetricBetween x y z`. -/
lemma IsStrictMetricBetween.ne_right {x y z : X} (h : IsStrictMetricBetween x y z) : y ≠ z := h.2.1

/-- Underlying weak metric betweenness extracted from
`PaperLib.Metric.IsStrictMetricBetween x y z`. -/
lemma IsStrictMetricBetween.isMetricBetween {x y z : X} (h : IsStrictMetricBetween x y z) :
    IsMetricBetween x y z := h.2.2

/-- Symmetry of strict metric betweenness in its outer endpoints. -/
lemma IsStrictMetricBetween.symm {x y z : X} (h : IsStrictMetricBetween x y z) :
    IsStrictMetricBetween z y x := ⟨h.ne_right.symm, h.ne_left.symm, h.isMetricBetween.symm⟩

/-- Equivalence expressing symmetry of `PaperLib.Metric.IsStrictMetricBetween` in its outer
endpoints. -/
lemma isStrictMetricBetween_comm {x y z : X} :
    IsStrictMetricBetween x y z ↔ IsStrictMetricBetween z y x :=
  ⟨IsStrictMetricBetween.symm, IsStrictMetricBetween.symm⟩

/-- No point $x$ lies strictly metrically between $x$ and any point $z$. -/
@[simp]
lemma not_isStrictMetricBetween_self_left (x z : X) : ¬ IsStrictMetricBetween x x z :=
  fun h ↦ h.ne_left rfl

/-- No point $z$ lies strictly metrically between any point $x$ and $z$. -/
@[simp]
lemma not_isStrictMetricBetween_self_right (x z : X) : ¬ IsStrictMetricBetween x z z :=
  fun h ↦ h.ne_right rfl

/-- Inner-left transitivity of strict metric betweenness in a pseudo-metric space. -/
theorem isStrictMetricBetween_right_of_left {a b c d : X}
    (habc : IsStrictMetricBetween a b c) (hadb : IsStrictMetricBetween a d b) :
    IsStrictMetricBetween d b c := by
  simp only [isStrictMetricBetween_iff, isMetricBetween_iff] at habc hadb ⊢
  exact ⟨hadb.2.1, habc.2.1,
    by linarith [dist_triangle a d c, dist_triangle d b c, habc.2.2, hadb.2.2]⟩

/-- Inner-right transitivity of strict metric betweenness in a pseudo-metric space. -/
theorem isStrictMetricBetween_left_of_right {a b c d : X}
    (habc : IsStrictMetricBetween a b c) (hbdc : IsStrictMetricBetween b d c) :
    IsStrictMetricBetween a b d :=
  (isStrictMetricBetween_right_of_left habc.symm hbdc.symm).symm

end PseudoMetricBetween

section MetricBetween

variable {X : Type*} [MetricSpace X]

/-- In a metric space, strict metric betweenness of $y$ between $x$ and $z$ implies $x \neq z$. -/
theorem IsStrictMetricBetween.ne_outer {x y z : X} (h : IsStrictMetricBetween x y z) : x ≠ z := by
  rintro rfl
  have heq : dist x y + dist y x = 0 := by
    simpa only [isMetricBetween_iff, dist_self] using h.isMetricBetween
  linarith [dist_pos.mpr h.ne_left, dist_nonneg (x := y) (y := x)]

/-- Outer-right transitivity of strict metric betweenness in a metric space. -/
theorem isStrictMetricBetween_outer_of_left {a b c d : X}
    (habc : IsStrictMetricBetween a b c) (hacd : IsStrictMetricBetween a c d) :
    IsStrictMetricBetween a b d := by
  simp only [isStrictMetricBetween_iff, isMetricBetween_iff] at habc hacd ⊢
  have hbd_pos : 0 < dist b d := by
    linarith [dist_triangle a b d, dist_pos.mpr habc.2.1, dist_pos.mpr hacd.2.1, habc.2.2, hacd.2.2]
  exact ⟨habc.1, dist_pos.mp hbd_pos,
    by linarith [dist_triangle a b d, dist_triangle b c d, habc.2.2, hacd.2.2]⟩

/-- Outer-left transitivity of strict metric betweenness in a metric space. -/
theorem isStrictMetricBetween_outer_of_right {a b c d : X}
    (habd : IsStrictMetricBetween a b d) (hbcd : IsStrictMetricBetween b c d) :
    IsStrictMetricBetween a c d :=
  (isStrictMetricBetween_outer_of_left hbcd.symm habd.symm).symm

end MetricBetween

section NormedBetween

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- In a metric affine space modeled on a strictly convex real normed space, metric betweenness
coincides with `Wbtw ℝ`. -/
theorem isMetricBetween_normedSpace_iff {x y z : P} : IsMetricBetween x y z ↔ Wbtw ℝ x y z :=
  dist_add_dist_eq_iff

/-- In a metric affine space modeled on a strictly convex real normed space, strict metric
betweenness coincides with `Sbtw ℝ`. -/
theorem isStrictMetricBetween_normedSpace_iff {x y z : P} :
    IsStrictMetricBetween x y z ↔ Sbtw ℝ x y z := by
  rw [isStrictMetricBetween_iff, isMetricBetween_normedSpace_iff, Sbtw]
  exact ⟨fun ⟨hxy, hyz, hw⟩ ↦ ⟨hw, hxy.symm, hyz⟩, fun ⟨hw, hyx, hyz⟩ ↦ ⟨hyx.symm, hyz, hw⟩⟩

end NormedBetween

end Metric

namespace MagnitudeHomology

open PaperLib.Metric

/-- A raw $n$-chain in $X$ is an $(n + 1)$-tuple $\mathrm{Fin}(n + 1) \to X$. -/
abbrev RawChain (X : Type*) (n : ℕ) := Fin (n + 1) → X

section RawAndProperDefs

variable {X : Type*}

/-- Point $x \in X$ belongs to a raw $n$-chain $\gamma$ if $x = \gamma_i$ for some $i$. -/
def MemRawChain {n : ℕ} (x : X) (γ : RawChain X n) : Prop := ∃ i : Fin (n + 1), γ i = x

/-- Characterization of `PaperLib.MagnitudeHomology.MemRawChain`. -/
@[grind =]
lemma memRawChain_iff {n : ℕ} {x : X} {γ : RawChain X n} :
    MemRawChain x γ ↔ ∃ i : Fin (n + 1), γ i = x := Iff.rfl

/-- Every vertex $\gamma_i$ of a raw $n$-chain $\gamma$ satisfies `MemRawChain (γ i) γ`. -/
@[simp]
lemma memRawChain_apply {n : ℕ} (γ : RawChain X n) (i : Fin (n + 1)) : MemRawChain (γ i) γ :=
  ⟨i, rfl⟩

/-- A raw $n$-chain $\gamma$ in $X$ is *proper* if $\gamma_i \neq \gamma_{i + 1}$ for all $i$. -/
def IsProperChain {n : ℕ} (γ : RawChain X n) : Prop := ∀ i : Fin n, γ i.castSucc ≠ γ i.succ

/-- Characterization of `PaperLib.MagnitudeHomology.IsProperChain`. -/
@[grind =]
lemma isProperChain_iff {n : ℕ} {γ : RawChain X n} :
    IsProperChain γ ↔ ∀ i : Fin n, γ i.castSucc ≠ γ i.succ := Iff.rfl

/-- Every raw $0$-chain is vacuously proper. -/
@[simp]
lemma isProperChain_zero (γ : RawChain X 0) : IsProperChain γ := fun i ↦ Fin.elim0 i

/-- A raw $1$-chain is proper if and only if its two vertices are distinct. -/
lemma isProperChain_one_iff {φ : RawChain X 1} : IsProperChain φ ↔ φ 0 ≠ φ 1 :=
  ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- A raw $1$-chain fails to be proper if and only if its two vertices coincide. -/
lemma not_isProperChain_one_iff {φ : RawChain X 1} : ¬ IsProperChain φ ↔ φ 0 = φ 1 := by
  rw [isProperChain_one_iff, not_ne_iff]

/-- Decidability of `IsProperChain` when $X$ has decidable equality. -/
instance instDecidablePredIsProperChain [DecidableEq X] {n : ℕ} :
    DecidablePred (IsProperChain (X := X) (n := n)) :=
  fun γ ↦ decidable_of_iff (∀ i : Fin n, γ i.castSucc ≠ γ i.succ) isProperChain_iff.symm

end RawAndProperDefs

/-- The type $P_n(X)$ of proper $n$-chains in $X$ with distinct consecutive vertices. -/
@[expose]
def ProperChain (X : Type*) (n : ℕ) := {γ : RawChain X n // IsProperChain γ}

section ProperChainAPI

variable {X : Type*} {n : ℕ}

/-- Coercion of a proper $n$-chain to its vertex function $\mathrm{Fin}(n + 1) \to X$. -/
instance instCoeFunProperChain : CoeFun (ProperChain X n) (fun _ ↦ Fin (n + 1) → X) :=
  ⟨Subtype.val⟩

/-- Coercion from a proper $n$-chain to a raw $n$-chain. -/
instance instCoeOutProperChainRawChain : CoeOut (ProperChain X n) (RawChain X n) := ⟨Subtype.val⟩

/-- Constructs a proper $n$-chain from a raw $n$-chain and a proof of `IsProperChain`. -/
def ProperChain.mk (γ : RawChain X n) (h : IsProperChain γ) : ProperChain X n := ⟨γ, h⟩

/-- Coercion of `ProperChain.mk γ h` back to `RawChain X n` recovers `γ`. -/
@[simp, grind =]
lemma ProperChain.coe_mk (γ : RawChain X n) (h : IsProperChain γ) :
    ((ProperChain.mk γ h : ProperChain X n) : RawChain X n) = γ := by
  rw [ProperChain.mk]

/-- Vertex evaluation of `ProperChain.mk γ h` at index `i`. -/
@[simp, grind =]
lemma ProperChain.mk_apply (γ : RawChain X n) (h : IsProperChain γ) (i : Fin (n + 1)) :
    (ProperChain.mk γ h) i = γ i := by
  rw [ProperChain.mk]

/-- Extensionality for proper $n$-chains via vertexwise equality. -/
@[ext]
lemma ProperChain.ext {γ₁ γ₂ : ProperChain X n} (h : ∀ i : Fin (n + 1), γ₁ i = γ₂ i) :
    γ₁ = γ₂ := Subtype.ext (funext h)

/-- The underlying raw chain of a proper $n$-chain satisfies `IsProperChain`. -/
lemma ProperChain.isProper (γ : ProperChain X n) : IsProperChain (γ : RawChain X n) := γ.2

/-- Consecutive vertices of a proper $n$-chain are distinct. -/
lemma ProperChain.ne_succ (γ : ProperChain X n) (i : Fin n) : γ i.castSucc ≠ γ i.succ := γ.2 i

/-- Decidable equality on `ProperChain X n` when $X$ has decidable equality. -/
instance instDecidableEqProperChain [DecidableEq X] : DecidableEq (ProperChain X n) :=
  inferInstanceAs (DecidableEq {γ : RawChain X n // IsProperChain γ})

/-- Finiteness of `ProperChain X n` when $X$ is finite. -/
instance instFiniteProperChain [Finite X] : Finite (ProperChain X n) := Subtype.finite

/-- Finite enumeration of `ProperChain X n` when $X$ is a `Fintype` with decidable equality. -/
instance instFintypeProperChain [Fintype X] [DecidableEq X] : Fintype (ProperChain X n) :=
  inferInstanceAs (Fintype {γ : RawChain X n // IsProperChain γ})

/-- The proper $0$-chain $\langle x \rangle$ associated to $x \in X$. -/
def ProperChain.single (x : X) : ProperChain X 0 := ⟨fun _ ↦ x, isProperChain_zero _⟩

/-- Vertex evaluation of the proper $0$-chain `ProperChain.single x`. -/
@[simp, grind =]
lemma ProperChain.single_apply (x : X) (i : Fin 1) : ProperChain.single x i = x := by
  rw [ProperChain.single]

/-- The proper $1$-chain $\langle x, y \rangle$ associated to distinct points $x \neq y$ in $X$. -/
def ProperChain.pair {x y : X} (hxy : x ≠ y) : ProperChain X 1 :=
  ProperChain.mk (Fin.cons x (fun _ ↦ y)) (isProperChain_one_iff.mpr hxy)

/-- Initial vertex of the proper $1$-chain `ProperChain.pair hxy`. -/
@[simp, grind =]
lemma ProperChain.pair_zero {x y : X} (hxy : x ≠ y) : ProperChain.pair hxy 0 = x := by
  rw [ProperChain.pair, ProperChain.mk_apply]
  rfl

/-- Terminal vertex of the proper $1$-chain `ProperChain.pair hxy`. -/
@[simp, grind =]
lemma ProperChain.pair_one {x y : X} (hxy : x ≠ y) : ProperChain.pair hxy 1 = y := by
  rw [ProperChain.pair, ProperChain.mk_apply]
  rfl

end ProperChainAPI

/-- Canonical equivalence $P_0(X) \simeq X$ identifying proper $0$-chains with points of $X$. -/
def ProperChain.equivZero (X : Type*) : ProperChain X 0 ≃ X where
  toFun γ := γ 0
  invFun := ProperChain.single
  left_inv γ := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Forward evaluation of `ProperChain.equivZero`. -/
@[simp, grind =]
lemma ProperChain.equivZero_apply {X : Type*} (γ : ProperChain X 0) :
    ProperChain.equivZero X γ = γ 0 := by
  rw [ProperChain.equivZero]
  rfl

/-- Inverse evaluation of `ProperChain.equivZero`. -/
@[simp, grind =]
lemma ProperChain.equivZero_symm_apply {X : Type*} (x : X) :
    (ProperChain.equivZero X).symm x = ProperChain.single x := by
  rw [ProperChain.equivZero]
  rfl

/-- Canonical equivalence $P_1(X) \simeq \{(x, y) \in X \times X \mid x \neq y\}$. -/
def ProperChain.equivOne (X : Type*) : ProperChain X 1 ≃ {p : X × X // p.1 ≠ p.2} where
  toFun γ := ⟨(γ 0, γ 1), isProperChain_one_iff.mp γ.2⟩
  invFun p := ProperChain.pair p.2
  left_inv γ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Forward evaluation of `ProperChain.equivOne`. -/
@[simp, grind =]
lemma ProperChain.equivOne_apply {X : Type*} (γ : ProperChain X 1) :
    ProperChain.equivOne X γ = ⟨(γ 0, γ 1), isProperChain_one_iff.mp γ.2⟩ := by
  rw [ProperChain.equivOne]
  rfl

/-- Inverse evaluation of `ProperChain.equivOne`. -/
@[simp, grind =]
lemma ProperChain.equivOne_symm_apply {X : Type*} (p : {p : X × X // p.1 ≠ p.2}) :
    (ProperChain.equivOne X).symm p = ProperChain.pair p.2 := by
  rw [ProperChain.equivOne]
  rfl

/-- Proper $n$-chains in $X$ with fixed initial vertex $x$ and terminal vertex $y$. -/
@[expose]
def EndpointProperChain (X : Type*) (n : ℕ) (x y : X) :=
  {γ : ProperChain X n // γ 0 = x ∧ γ (Fin.last n) = y}

/-- Extensionality for `EndpointProperChain` via equality of underlying proper chains. -/
@[ext]
lemma EndpointProperChain.ext {X : Type*} {n : ℕ} {x y : X}
    {γ₁ γ₂ : EndpointProperChain X n x y} (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ := Subtype.ext h

/-- The initial vertex of an element of `EndpointProperChain X n x y` is `x`. -/
@[simp, grind =]
lemma EndpointProperChain.apply_zero {X : Type*} {n : ℕ} {x y : X}
    (γ : EndpointProperChain X n x y) : γ.1 0 = x := γ.2.1

/-- The terminal vertex of an element of `EndpointProperChain X n x y` is `y`. -/
@[simp, grind =]
lemma EndpointProperChain.apply_last {X : Type*} {n : ℕ} {x y : X}
    (γ : EndpointProperChain X n x y) : γ.1 (Fin.last n) = y := γ.2.2

/-- Finiteness of `EndpointProperChain X n x y` when $X$ is finite. -/
instance instFiniteEndpointProperChain {X : Type*} [Finite X] {n : ℕ} {x y : X} :
    Finite (EndpointProperChain X n x y) := Subtype.finite

/-- Canonical bijection $P_n(X) \simeq \bigsqcup_{(x, y) \in X \times X} P_n(X; x, y)$
partitioning proper $n$-chains by their initial and terminal endpoints. -/
def properChainSigmaEndpointsEquiv (X : Type*) (n : ℕ) :
    ProperChain X n ≃ Σ p : X × X, EndpointProperChain X n p.1 p.2 where
  toFun γ := ⟨(γ 0, γ (Fin.last n)), ⟨γ, rfl, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv s := by rcases s with ⟨⟨x, y⟩, ⟨γ, hx, hy⟩⟩; dsimp at hx hy; subst hx hy; rfl

/-- Forward evaluation of `properChainSigmaEndpointsEquiv`. -/
@[simp, grind =]
lemma properChainSigmaEndpointsEquiv_apply {X : Type*} {n : ℕ} (γ : ProperChain X n) :
    properChainSigmaEndpointsEquiv X n γ = ⟨(γ 0, γ (Fin.last n)), ⟨γ, rfl, rfl⟩⟩ := by
  rw [properChainSigmaEndpointsEquiv]
  rfl

/-- Inverse evaluation of `properChainSigmaEndpointsEquiv`. -/
@[simp, grind =]
lemma properChainSigmaEndpointsEquiv_symm_apply {X : Type*} {n : ℕ}
    (s : Σ p : X × X, EndpointProperChain X n p.1 p.2) :
    (properChainSigmaEndpointsEquiv X n).symm s = s.2.1 := by
  rw [properChainSigmaEndpointsEquiv]
  rfl

section PseudoMetricLength

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Length $\ell(\gamma) = \sum_{i = 0}^{n - 1} d(\gamma_i, \gamma_{i + 1})$ of a raw $n$-chain. -/
def rawChainLength (γ : RawChain X n) : ℝ := ∑ i : Fin n, dist (γ i.castSucc) (γ i.succ)

/-- Sum formula for `PaperLib.MagnitudeHomology.rawChainLength`. -/
lemma rawChainLength_eq_sum (γ : RawChain X n) :
    rawChainLength γ = ∑ i : Fin n, dist (γ i.castSucc) (γ i.succ) := by
  rw [rawChainLength]

/-- Every raw $0$-chain has length $0$. -/
@[simp, grind =]
lemma rawChainLength_zero (γ : RawChain X 0) : rawChainLength γ = 0 := by
  simp [rawChainLength]

/-- The length of a raw $1$-chain is the distance between its two vertices. -/
@[simp]
lemma rawChainLength_one (γ : RawChain X 1) : rawChainLength γ = dist (γ 0) (γ 1) := by
  simp [rawChainLength]

/-- Explicit two-term sum formula for the length of a raw $2$-chain. -/
lemma rawChainLength_two (γ : RawChain X 2) :
    rawChainLength γ = dist (γ 0) (γ 1) + dist (γ 1) (γ 2) := by
  rw [rawChainLength, Fin.sum_univ_two]
  rfl

/-- Explicit three-term sum formula for the length of a raw $3$-chain. -/
lemma rawChainLength_three (γ : RawChain X 3) :
    rawChainLength γ = dist (γ 0) (γ 1) + dist (γ 1) (γ 2) + dist (γ 2) (γ 3) := by
  rw [rawChainLength, Fin.sum_univ_three]
  rfl

/-- Appending a vertex `y` to a raw $n$-chain adds `dist (γ (Fin.last n)) y` to its length. -/
lemma rawChainLength_snoc (γ : RawChain X n) (y : X) :
    rawChainLength (Fin.snoc γ y : RawChain X (n + 1)) =
      rawChainLength γ + dist (γ (Fin.last n)) y := by
  rw [rawChainLength, Fin.sum_univ_castSucc, rawChainLength]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- Prepending a vertex `x` to a raw $n$-chain adds `dist x (γ 0)` to its length. -/
lemma rawChainLength_cons (x : X) (γ : RawChain X n) :
    rawChainLength (Fin.cons x γ : RawChain X (n + 1)) = dist x (γ 0) + rawChainLength γ := by
  rw [rawChainLength, Fin.sum_univ_succ]
  simp [rawChainLength]

/-- Every raw $n$-chain in a pseudo-metric space has nonnegative length. -/
lemma rawChainLength_nonneg (γ : RawChain X n) : 0 ≤ rawChainLength γ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Endpoint triangle inequality $d(\gamma_0, \gamma_n) \le \ell(\gamma)$ for raw $n$-chains. -/
theorem dist_endpoints_le_rawChainLength :
    ∀ γ : RawChain X n, dist (γ 0) (γ (Fin.last n)) ≤ rawChainLength γ := by
  induction n with
  | zero => intro γ; simp
  | succ n ih =>
    intro γ
    conv_rhs => rw [← Fin.cons_self_tail γ]
    rw [rawChainLength_cons]
    have htl : Fin.tail γ (Fin.last n) = γ (Fin.last (n + 1)) := by simp [Fin.tail]
    rw [← htl]
    linarith [dist_triangle (γ 0) (Fin.tail γ 0) (Fin.tail γ (Fin.last n)), ih (Fin.tail γ)]

/-- The length $\ell(\gamma)$ of a proper $n$-chain $\gamma \in P_n(X)$. -/
def ProperChain.length (γ : ProperChain X n) : ℝ := rawChainLength (γ : RawChain X n)

/-- Identification of `ProperChain.length` with `rawChainLength`. -/
@[simp, grind =]
lemma ProperChain.length_eq_rawChainLength (γ : ProperChain X n) :
    γ.length = rawChainLength (γ : RawChain X n) := by
  rw [ProperChain.length]

/-- Every proper $0$-chain has length $0$. -/
lemma ProperChain.length_zero (γ : ProperChain X 0) : γ.length = 0 := rawChainLength_zero _

/-- The length of a proper $1$-chain is the distance between its endpoints. -/
lemma ProperChain.length_one (γ : ProperChain X 1) : γ.length = dist (γ 0) (γ 1) :=
  rawChainLength_one _

/-- Every proper $n$-chain has nonnegative length. -/
lemma ProperChain.length_nonneg (γ : ProperChain X n) : 0 ≤ γ.length := rawChainLength_nonneg _

/-- Endpoint triangle inequality $d(\gamma_0, \gamma_n) \le \ell(\gamma)$ for proper $n$-chains. -/
lemma ProperChain.dist_endpoints_le_length (γ : ProperChain X n) :
    dist (γ 0) (γ (Fin.last n)) ≤ γ.length := dist_endpoints_le_rawChainLength _

end PseudoMetricLength

section MetricLength

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- In a metric space $X$, every proper $(n + 1)$-chain has strictly positive length. -/
theorem ProperChain.length_pos (γ : ProperChain X (n + 1)) : 0 < γ.length :=
  Finset.sum_pos (fun i _ ↦ dist_pos.mpr (γ.ne_succ i)) Finset.univ_nonempty

/-- In a metric space $X$, a proper $n$-chain has length $0$ if and only if $n = 0$. -/
theorem ProperChain.length_eq_zero_iff (γ : ProperChain X n) : γ.length = 0 ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ n => exact ⟨fun h ↦ absurd h γ.length_pos.ne', fun h ↦ absurd h (Nat.succ_ne_zero n)⟩

end MetricLength

/-- Raw $n$-chains in a pseudo-metric space $X$ whose length equals $\ell \in \mathbb{R}$. -/
@[expose]
def RawChainOfLength (X : Type*) [PseudoMetricSpace X] (n : ℕ) (ℓ : ℝ) :=
  {γ : RawChain X n // rawChainLength γ = ℓ}

/-- The type $P^\ell_n(X)$ of proper $n$-chains in $X$ of length $\ell \in \mathbb{R}$. -/
@[expose]
def ProperChainOfLength (X : Type*) [PseudoMetricSpace X] (n : ℕ) (ℓ : ℝ) :=
  {γ : ProperChain X n // γ.length = ℓ}

/-- Proper $n$-chains of length $\ell$ in $X$ from $x$ to $y$, denoted $P^\ell_n(X; x, y)$. -/
@[expose]
def EndpointProperChainOfLength (X : Type*) [PseudoMetricSpace X] (n : ℕ) (ℓ : ℝ) (x y : X) :=
  {γ : ProperChainOfLength X n ℓ // γ.1 0 = x ∧ γ.1 (Fin.last n) = y}

section FixedLengthAPI

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} {ℓ : ℝ} {x y : X}

/-- Coercion of a raw $n$-chain of length $\ell$ to $\mathrm{Fin}(n + 1) \to X$. -/
instance instCoeFunRawChainOfLength : CoeFun (RawChainOfLength X n ℓ) (fun _ ↦ Fin (n + 1) → X) :=
  ⟨Subtype.val⟩

/-- Extensionality for `RawChainOfLength` via vertexwise equality. -/
@[ext]
lemma RawChainOfLength.ext {γ₁ γ₂ : RawChainOfLength X n ℓ}
    (h : ∀ i : Fin (n + 1), γ₁ i = γ₂ i) : γ₁ = γ₂ := Subtype.ext (funext h)

/-- Finiteness of `RawChainOfLength X n ℓ` when $X$ is finite. -/
instance instFiniteRawChainOfLength [Finite X] : Finite (RawChainOfLength X n ℓ) := Subtype.finite

/-- Coercion of a proper $n$-chain of length $\ell$ to $\mathrm{Fin}(n + 1) \to X$. -/
instance instCoeFunProperChainOfLength :
    CoeFun (ProperChainOfLength X n ℓ) (fun _ ↦ Fin (n + 1) → X) := ⟨fun γ ↦ γ.1.1⟩

/-- Extensionality for `ProperChainOfLength` via vertexwise equality. -/
@[ext]
lemma ProperChainOfLength.ext {γ₁ γ₂ : ProperChainOfLength X n ℓ}
    (h : ∀ i : Fin (n + 1), γ₁ i = γ₂ i) : γ₁ = γ₂ := Subtype.ext (ProperChain.ext h)

/-- The underlying proper chain of an element of `ProperChainOfLength X n ℓ` has length `ℓ`. -/
@[grind =]
lemma ProperChainOfLength.length_eq (γ : ProperChainOfLength X n ℓ) : γ.1.length = ℓ := γ.2

/-- Finiteness of `ProperChainOfLength X n ℓ` when $X$ is finite. -/
instance instFiniteProperChainOfLength [Finite X] : Finite (ProperChainOfLength X n ℓ) :=
  Subtype.finite

/-- For $\ell < 0$, the type $P^\ell_n(X)$ is empty in every degree $n \in \mathbb{N}$. -/
theorem isEmpty_properChainOfLength_of_neg (n : ℕ) (hℓ : ℓ < 0) :
    IsEmpty (ProperChainOfLength X n ℓ) := ⟨fun γ ↦ (γ.1.length_nonneg.trans_eq γ.2).not_gt hℓ⟩

/-- Extensionality for `EndpointProperChainOfLength` via equality of underlying chains. -/
@[ext]
lemma EndpointProperChainOfLength.ext {γ₁ γ₂ : EndpointProperChainOfLength X n ℓ x y}
    (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ := Subtype.ext h

/-- The initial vertex of an element of `EndpointProperChainOfLength X n ℓ x y` is `x`. -/
@[simp, grind =]
lemma EndpointProperChainOfLength.apply_zero
    (γ : EndpointProperChainOfLength X n ℓ x y) : γ.1.1 0 = x := γ.2.1

/-- The terminal vertex of an element of `EndpointProperChainOfLength X n ℓ x y` is `y`. -/
@[simp, grind =]
lemma EndpointProperChainOfLength.apply_last
    (γ : EndpointProperChainOfLength X n ℓ x y) : γ.1.1 (Fin.last n) = y := γ.2.2

/-- Finiteness of `EndpointProperChainOfLength X n ℓ x y` when $X$ is finite. -/
instance instFiniteEndpointProperChainOfLength [Finite X] :
    Finite (EndpointProperChainOfLength X n ℓ x y) := Subtype.finite

/-- Whenever $\ell < d(x, y)$, the set $P^\ell_n(X; x, y)$ is empty. -/
theorem isEmpty_endpointProperChainOfLength_of_lt_dist (n : ℕ) (h : ℓ < dist x y) :
    IsEmpty (EndpointProperChainOfLength X n ℓ x y) :=
  ⟨fun γ ↦ by
    have hle := γ.1.1.dist_endpoints_le_length
    rw [γ.2.1, γ.2.2, γ.1.2] at hle
    exact hle.not_gt h⟩

end FixedLengthAPI

/-- Canonical bijection $P^0_0(X) \simeq X$ identifying length-$0$ proper $0$-chains with $X$. -/
def properChainOfLengthZeroEquiv (X : Type*) [PseudoMetricSpace X] :
    ProperChainOfLength X 0 0 ≃ X where
  toFun γ := γ 0
  invFun x := ⟨ProperChain.single x, ProperChain.length_zero _⟩
  left_inv γ := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Forward evaluation of `properChainOfLengthZeroEquiv`. -/
@[simp, grind =]
lemma properChainOfLengthZeroEquiv_apply {X : Type*} [PseudoMetricSpace X]
    (γ : ProperChainOfLength X 0 0) : properChainOfLengthZeroEquiv X γ = γ 0 := by
  rw [properChainOfLengthZeroEquiv]
  rfl

/-- Inverse evaluation of `properChainOfLengthZeroEquiv`. -/
@[simp, grind =]
lemma properChainOfLengthZeroEquiv_symm_apply {X : Type*} [PseudoMetricSpace X] (x : X) :
    (properChainOfLengthZeroEquiv X).symm x =
      ⟨ProperChain.single x, ProperChain.length_zero _⟩ := by
  rw [properChainOfLengthZeroEquiv]
  rfl

/-- In positive degree $n + 1 \ge 1$ and length $0$, $P^0_{n + 1}(X)$ is empty on a metric space. -/
theorem isEmpty_properChainOfLength_succ_zero (X : Type*) [MetricSpace X] (n : ℕ) :
    IsEmpty (ProperChainOfLength X (n + 1) 0) := ⟨fun γ ↦ γ.1.length_pos.ne' γ.2⟩

/-- For $\ell \neq 0$, the degree-$0$ chain set $P^\ell_0(X)$ is empty. -/
theorem isEmpty_properChainOfLength_zero_of_ne_zero (X : Type*) [PseudoMetricSpace X] {ℓ : ℝ}
    (hℓ : ℓ ≠ 0) : IsEmpty (ProperChainOfLength X 0 ℓ) :=
  ⟨fun γ ↦ hℓ (γ.2.symm.trans (ProperChain.length_zero γ.1))⟩

/-- Canonical bijection $P^\ell_n(X) \simeq \bigsqcup_{(x, y) \in X \times X} P^\ell_n(X; x, y)$
partitioning length-$\ell$ proper chains by their initial and terminal endpoints. -/
def properChainOfLengthSigmaEndpointsEquiv (X : Type*) [PseudoMetricSpace X] (n : ℕ) (ℓ : ℝ) :
    ProperChainOfLength X n ℓ ≃ Σ p : X × X, EndpointProperChainOfLength X n ℓ p.1 p.2 where
  toFun γ := ⟨(γ.1 0, γ.1 (Fin.last n)), ⟨γ, rfl, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv s := by rcases s with ⟨⟨x, y⟩, ⟨γ, hx, hy⟩⟩; dsimp at hx hy; subst hx hy; rfl

/-- Forward evaluation of `properChainOfLengthSigmaEndpointsEquiv`. -/
@[simp, grind =]
lemma properChainOfLengthSigmaEndpointsEquiv_apply {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} {ℓ : ℝ} (γ : ProperChainOfLength X n ℓ) :
    properChainOfLengthSigmaEndpointsEquiv X n ℓ γ =
      ⟨(γ.1 0, γ.1 (Fin.last n)), ⟨γ, rfl, rfl⟩⟩ := by
  rw [properChainOfLengthSigmaEndpointsEquiv]
  rfl

/-- Inverse evaluation of `properChainOfLengthSigmaEndpointsEquiv`. -/
@[simp, grind =]
lemma properChainOfLengthSigmaEndpointsEquiv_symm_apply {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} {ℓ : ℝ} (s : Σ p : X × X, EndpointProperChainOfLength X n ℓ p.1 p.2) :
    (properChainOfLengthSigmaEndpointsEquiv X n ℓ).symm s = s.2.1 := by
  rw [properChainOfLengthSigmaEndpointsEquiv]
  rfl

section SmoothAndSingularPoints

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Vertex index $i$ of a raw $n$-chain $\gamma$ is *smooth* if $0 < i < n$ and $\gamma_i$ lies
strictly metrically between $\gamma_{i - 1}$ and $\gamma_{i + 1}$. -/
def IsSmoothAt (γ : RawChain X n) (i : Fin (n + 1)) : Prop :=
  ∃ prev next : Fin (n + 1),
    (prev : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 1 = (next : ℕ) ∧
      IsStrictMetricBetween (γ prev) (γ i) (γ next)

/-- Characterization of `PaperLib.MagnitudeHomology.IsSmoothAt`. -/
@[grind =]
lemma isSmoothAt_iff {γ : RawChain X n} {i : Fin (n + 1)} :
    IsSmoothAt γ i ↔ ∃ prev next : Fin (n + 1),
      (prev : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 1 = (next : ℕ) ∧
        IsStrictMetricBetween (γ prev) (γ i) (γ next) := Iff.rfl

/-- The initial endpoint $i = 0$ of any raw $n$-chain is never smooth. -/
@[simp]
theorem not_isSmoothAt_zero (γ : RawChain X n) : ¬ IsSmoothAt γ 0 := by
  rintro ⟨prev, _, hprev, _, _⟩
  simp at hprev

/-- The terminal endpoint $i = n$ (`Fin.last n`) of any raw $n$-chain is never smooth. -/
@[simp]
theorem not_isSmoothAt_last (γ : RawChain X n) : ¬ IsSmoothAt γ (Fin.last n) := by
  rintro ⟨_, next, _, hnext, _⟩
  have := next.isLt
  simp only [Fin.val_last] at hnext
  omega

/-- A raw $n$-chain with $n \le 1$ has no smooth vertices. -/
lemma not_isSmoothAt_of_le_one (hn : n ≤ 1) (γ : RawChain X n) (i : Fin (n + 1)) :
    ¬ IsSmoothAt γ i := by
  rintro ⟨prev, next, hprev, hnext, _⟩
  have := next.isLt
  omega

/-- For an interior index $k + 1$ of a raw $(m + 2)$-chain $\gamma$, `IsSmoothAt` coincides with
`IsStrictMetricBetween` on $(\gamma_k, \gamma_{k + 1}, \gamma_{k + 2})$. -/
theorem isSmoothAt_succ_castSucc {m : ℕ} (γ : RawChain X (m + 2)) (k : Fin (m + 1)) :
    IsSmoothAt γ k.succ.castSucc ↔
      IsStrictMetricBetween (γ k.castSucc.castSucc) (γ k.succ.castSucc) (γ k.succ.succ) := by
  refine ⟨?_, fun hbet ↦ ⟨k.castSucc.castSucc, k.succ.succ, by simp, by simp, hbet⟩⟩
  rintro ⟨prev, next, hprev, hnext, hbet⟩
  have hp : prev = k.castSucc.castSucc := by
    ext
    simp only [Fin.val_castSucc, Fin.val_succ] at hprev ⊢
    omega
  have hn : next = k.succ.succ := by
    ext
    simp only [Fin.val_castSucc, Fin.val_succ] at hnext ⊢
    omega
  subst hp hn
  exact hbet

/-- Characterization of `IsSmoothAt γ i` for any interior index `i ≠ 0` and `i ≠ Fin.last n`. -/
lemma isSmoothAt_of_ne_zero_of_ne_last (γ : RawChain X n) {i : Fin (n + 1)}
    (hi0 : i ≠ 0) (hin : i ≠ Fin.last n) :
    IsSmoothAt γ i ↔
      IsStrictMetricBetween (γ (i.pred hi0).castSucc) (γ i) (γ (i.castPred hin).succ) := by
  have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
  constructor
  · rintro ⟨prev, next, hprev, hnext, hbet⟩
    have hp : prev = (i.pred hi0).castSucc := by
      ext
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    have hn : next = (i.castPred hin).succ := by
      ext
      simpa only [Fin.val_succ, Fin.coe_castPred] using hnext.symm
    subst hp hn
    exact hbet
  · intro hbet
    refine ⟨(i.pred hi0).castSucc, (i.castPred hin).succ, ?_, rfl, hbet⟩
    simp only [Fin.val_castSucc, Fin.val_pred]
    omega

/-- On a proper $(m + 2)$-chain $\gamma$, interior vertex $k + 1$ is smooth if and only if
$\gamma_{k + 1}$ lies metrically between $\gamma_k$ and $\gamma_{k + 2}$. -/
theorem ProperChain.isSmoothAt_succ_castSucc_iff_isMetricBetween {m : ℕ}
    (γ : ProperChain X (m + 2)) (k : Fin (m + 1)) :
    IsSmoothAt (γ : RawChain X (m + 2)) k.succ.castSucc ↔
      IsMetricBetween (γ k.castSucc.castSucc) (γ k.succ.castSucc) (γ k.succ.succ) := by
  rw [isSmoothAt_succ_castSucc, isStrictMetricBetween_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨γ.ne_succ k.castSucc, γ.ne_succ k.succ, h⟩⟩

/-- Vertex index $i$ of a raw $n$-chain $\gamma$ is *singular* if it is not smooth. -/
def IsSingularAt (γ : RawChain X n) (i : Fin (n + 1)) : Prop := ¬ IsSmoothAt γ i

/-- Characterization of `PaperLib.MagnitudeHomology.IsSingularAt`. -/
@[grind =]
lemma isSingularAt_iff {γ : RawChain X n} {i : Fin (n + 1)} :
    IsSingularAt γ i ↔ ¬ IsSmoothAt γ i := Iff.rfl

/-- The initial endpoint $0$ of any raw $n$-chain is singular. -/
@[simp]
lemma isSingularAt_zero (γ : RawChain X n) : IsSingularAt γ 0 := not_isSmoothAt_zero γ

/-- The terminal endpoint `Fin.last n` of any raw $n$-chain is singular. -/
@[simp]
lemma isSingularAt_last (γ : RawChain X n) : IsSingularAt γ (Fin.last n) := not_isSmoothAt_last γ

/-- Every vertex of a raw $n$-chain with $n \le 1$ is singular. -/
lemma isSingularAt_of_le_one (hn : n ≤ 1) (γ : RawChain X n) (i : Fin (n + 1)) :
    IsSingularAt γ i := not_isSmoothAt_of_le_one hn γ i

/-- The finite set of smooth vertex indices of a raw $n$-chain $\gamma$. -/
noncomputable def smoothIndices (γ : RawChain X n) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter (IsSmoothAt γ)

/-- Membership characterization for `PaperLib.MagnitudeHomology.smoothIndices`. -/
@[simp, grind =]
lemma mem_smoothIndices_iff {γ : RawChain X n} {i : Fin (n + 1)} :
    i ∈ smoothIndices γ ↔ IsSmoothAt γ i := by
  classical simp [smoothIndices]

/-- The finite set of singular vertex indices of a raw $n$-chain $\gamma$. -/
noncomputable def singularIndices (γ : RawChain X n) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter (IsSingularAt γ)

/-- Membership characterization for `PaperLib.MagnitudeHomology.singularIndices`. -/
@[simp, grind =]
lemma mem_singularIndices_iff {γ : RawChain X n} {i : Fin (n + 1)} :
    i ∈ singularIndices γ ↔ IsSingularAt γ i := by
  classical simp [singularIndices]

/-- The number $s(\gamma)$ of smooth vertices of a raw $n$-chain $\gamma$. -/
noncomputable def smoothCount (γ : RawChain X n) : ℕ := (smoothIndices γ).card

/-- Cardinality formula for `PaperLib.MagnitudeHomology.smoothCount`. -/
lemma smoothCount_eq_card (γ : RawChain X n) : smoothCount γ = (smoothIndices γ).card := by
  rw [smoothCount]

/-- Expresses `smoothCount γ` as a sum of indicator functions over `Fin (n + 1)`. -/
lemma smoothCount_eq_sum_ite (γ : RawChain X n) [DecidablePred (IsSmoothAt γ)] :
    smoothCount γ = ∑ i : Fin (n + 1), if IsSmoothAt γ i then 1 else 0 := by
  have heq : smoothIndices γ = Finset.univ.filter (IsSmoothAt γ) := by ext; simp
  rw [smoothCount_eq_card, heq, Finset.card_filter]

/-- `smoothCount γ = 0` holds if and only if no vertex of `γ` is smooth. -/
@[grind =]
lemma smoothCount_eq_zero_iff {γ : RawChain X n} :
    smoothCount γ = 0 ↔ ∀ i : Fin (n + 1), ¬ IsSmoothAt γ i := by
  rw [smoothCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_smoothIndices_iff]

/-- The number $\sigma(\gamma)$ of singular vertices of a raw $n$-chain $\gamma$. -/
noncomputable def singularCount (γ : RawChain X n) : ℕ := (singularIndices γ).card

/-- Cardinality formula for `PaperLib.MagnitudeHomology.singularCount`. -/
lemma singularCount_eq_card (γ : RawChain X n) : singularCount γ = (singularIndices γ).card := by
  rw [singularCount]

/-- For every raw $n$-chain $\gamma$, $s(\gamma) + \sigma(\gamma) = n + 1$. -/
theorem smoothCount_add_singularCount (γ : RawChain X n) :
    smoothCount γ + singularCount γ = n + 1 := by
  have hdisj : Disjoint (smoothIndices γ) (singularIndices γ) := by
    rw [Finset.disjoint_left]
    intro i hs hsing
    exact (isSingularAt_iff.mp (mem_singularIndices_iff.mp hsing)) (mem_smoothIndices_iff.mp hs)
  have hunion : smoothIndices γ ∪ singularIndices γ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_smoothIndices_iff, mem_singularIndices_iff,
      isSingularAt_iff, Finset.mem_univ, iff_true]
    exact em _
  rw [smoothCount_eq_card, singularCount_eq_card, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_univ, Fintype.card_fin]

/-- Every raw $n$-chain with $n \le 1$ has zero smooth vertices. -/
lemma smoothCount_eq_zero_of_le_one (hn : n ≤ 1) (γ : RawChain X n) : smoothCount γ = 0 :=
  smoothCount_eq_zero_iff.mpr (not_isSmoothAt_of_le_one hn γ)

/-- Every raw $0$-chain has zero smooth vertices. -/
@[simp, grind =]
lemma smoothCount_zero (γ : RawChain X 0) : smoothCount γ = 0 :=
  smoothCount_eq_zero_of_le_one (Nat.zero_le 1) γ

/-- Every raw $0$-chain has exactly one singular vertex. -/
@[simp, grind =]
lemma singularCount_zero (γ : RawChain X 0) : singularCount γ = 1 := by
  have h := smoothCount_add_singularCount γ
  rw [smoothCount_zero, zero_add] at h
  exact h

/-- Every raw $(n + 1)$-chain has at least two singular vertices ($0$ and $n + 1$). -/
theorem two_le_singularCount_succ (γ : RawChain X (n + 1)) : 2 ≤ singularCount γ := by
  have hsub : ({0, Fin.last (n + 1)} : Finset (Fin (n + 2))) ⊆ singularIndices γ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_singularIndices_iff]
    rcases hi with rfl | rfl <;> [exact isSingularAt_zero γ; exact isSingularAt_last γ]
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  calc
    2 = ({0, Fin.last (n + 1)} : Finset (Fin (n + 2))).card := (Finset.card_pair hne).symm
    _ ≤ (singularIndices γ).card := Finset.card_le_card hsub
    _ = singularCount γ := rfl

/-- A raw $(n + 1)$-chain has at most $n$ smooth vertices. -/
lemma smoothCount_succ_le (γ : RawChain X (n + 1)) : smoothCount γ ≤ n := by
  have := smoothCount_add_singularCount γ
  have := two_le_singularCount_succ γ
  omega

/-- For every raw $n$-chain $\gamma$, $s(\gamma) \le n$. -/
theorem smoothCount_le (γ : RawChain X n) : smoothCount γ ≤ n := by
  cases n with
  | zero => simp
  | succ n => exact (smoothCount_succ_le γ).trans (Nat.le_succ n)

/-- For every raw $n$-chain $\gamma$, $\sigma(\gamma) = n - s(\gamma) + 1$. -/
theorem singularCount_eq_sub_add_one (γ : RawChain X n) :
    singularCount γ = n - smoothCount γ + 1 := by
  have := smoothCount_add_singularCount γ
  have := smoothCount_le γ
  omega

end SmoothAndSingularPoints

section FaceMapsCombinatorial

variable {X : Type*} {n : ℕ}

/-- Vertex-deletion face map $\delta_i$ omitting the $i$-th vertex of a raw $(n + 1)$-chain. -/
def faceMap (i : Fin (n + 2)) (γ : RawChain X (n + 1)) : RawChain X n := Fin.removeNth i γ

/-- Identification of `PaperLib.MagnitudeHomology.faceMap` with `Fin.removeNth`. -/
lemma faceMap_eq_removeNth (i : Fin (n + 2)) (γ : RawChain X (n + 1)) :
    faceMap i γ = Fin.removeNth i γ := by
  rw [faceMap]

/-- Vertex evaluation of `PaperLib.MagnitudeHomology.faceMap i γ` at index `k`. -/
@[simp, grind =]
lemma faceMap_apply (i : Fin (n + 2)) (γ : RawChain X (n + 1)) (k : Fin (n + 1)) :
    faceMap i γ k = γ (i.succAbove k) := by
  rw [faceMap]
  rfl

/-- Deleting vertex $0$ from a raw chain yields its tail `Fin.tail γ`. -/
lemma faceMap_zero (γ : RawChain X (n + 1)) : faceMap 0 γ = Fin.tail γ := Fin.removeNth_zero γ

/-- Deleting the final vertex from a raw chain yields `Fin.init γ`. -/
lemma faceMap_last (γ : RawChain X (n + 1)) : faceMap (Fin.last (n + 1)) γ = Fin.init γ :=
  Fin.removeNth_last γ

/-- Deleting vertex `i.succ` from `Fin.cons x₀ τ` prepends `x₀` to `faceMap i τ`. -/
lemma faceMap_succ_cons (i : Fin (n + 2)) (x₀ : X) (τ : RawChain X (n + 1)) :
    faceMap i.succ (Fin.cons x₀ τ) = Fin.cons x₀ (faceMap i τ) :=
  Fin.cons_comp_succ_succAbove x₀ τ i

/-- Simplicial face identity $\delta_i(\delta_{j + 1}(\gamma)) = \delta_j(\delta_i(\gamma))$ for
$i \le j$. -/
theorem faceMap_faceMap_succ_of_le {i j : Fin (n + 2)} (hij : i ≤ j) (γ : RawChain X (n + 2)) :
    faceMap i (faceMap j.succ γ) = faceMap j (faceMap i.castSucc γ) := by
  rw [faceMap_eq_removeNth, faceMap_eq_removeNth, Fin.removeNth_removeNth_eq_swap,
    Fin.predAbove_succ_of_le _ _ hij, Fin.succAbove_succ_of_le _ _ hij]
  rfl

private lemma fin_succ_succ_cases {P : ∀ {n : ℕ}, Fin (n + 2) → Prop}
    (hzero : ∀ {n : ℕ}, P (n := n) 0)
    (hlast : ∀ {n : ℕ}, P (Fin.last (n + 1)))
    (hmid : ∀ {m : ℕ} (k : Fin (m + 1)), P (n := m + 1) k.succ.castSucc)
    {n : ℕ} (i : Fin (n + 2)) : P i := by
  cases i using Fin.cases with
  | zero => exact hzero
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last]; exact hlast
    | cast k =>
      rcases n with _ | m
      · exact k.elim0
      · rw [Fin.succ_castSucc]; exact hmid k

end FaceMapsCombinatorial

section FaceMapsPseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Deleting vertex $0$ reduces the length of a raw $(n + 1)$-chain by $d(\gamma_0, \gamma_1)$. -/
lemma rawChainLength_sub_faceMap_zero (γ : RawChain X (n + 1)) :
    rawChainLength γ - rawChainLength (faceMap 0 γ) = dist (γ 0) (γ 1) := by
  conv_lhs => enter [1]; rw [← Fin.cons_self_tail γ]
  rw [rawChainLength_cons, faceMap_zero]
  simp [Fin.tail]

/-- Deleting the terminal vertex reduces the length of a raw $(n + 1)$-chain by the final step
distance $d(\gamma_n, \gamma_{n + 1})$. -/
lemma rawChainLength_sub_faceMap_last (γ : RawChain X (n + 1)) :
    rawChainLength γ - rawChainLength (faceMap (Fin.last (n + 1)) γ) =
      dist (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1))) := by
  conv_lhs => enter [1]; rw [← Fin.snoc_init_self γ]
  rw [rawChainLength_snoc, faceMap_last]
  simp [Fin.init]

private lemma rawChainLength_sub_faceMap_one {m : ℕ} (γ : RawChain X (m + 2)) :
    rawChainLength γ - rawChainLength (faceMap (0 : Fin (m + 1)).succ.castSucc γ) =
      dist (γ (0 : Fin (m + 1)).castSucc.castSucc) (γ (0 : Fin (m + 1)).succ.castSucc) +
        dist (γ (0 : Fin (m + 1)).succ.castSucc) (γ (0 : Fin (m + 1)).succ.succ) -
        dist (γ (0 : Fin (m + 1)).castSucc.castSucc) (γ (0 : Fin (m + 1)).succ.succ) := by
  have hcons : γ = Fin.cons (γ (0 : Fin (m + 1)).castSucc.castSucc)
      (Fin.cons (γ (0 : Fin (m + 1)).succ.castSucc) (Fin.tail (Fin.tail γ))) := by
    ext r
    rcases r with ⟨_ | _ | r, hr⟩ <;> rfl
  have hface : faceMap (0 : Fin (m + 1)).succ.castSucc γ =
      Fin.cons (γ (0 : Fin (m + 1)).castSucc.castSucc) (Fin.tail (Fin.tail γ)) := by
    ext r
    rcases r with ⟨_ | r, hr⟩ <;> rfl
  rw [hface]
  conv_lhs => enter [1]; rw [hcons]
  rw [rawChainLength_cons, rawChainLength_cons, rawChainLength_cons]
  simp only [Fin.cons_zero]
  have ht0 : Fin.tail (Fin.tail γ) 0 = γ (0 : Fin (m + 1)).succ.succ := rfl
  rw [ht0]
  ring

/-- Exact length defect when deleting interior vertex $k + 1$ of a raw $(m + 2)$-chain $\gamma$. -/
theorem rawChainLength_sub_faceMap_succ_castSucc :
    ∀ {m : ℕ} (γ : RawChain X (m + 2)) (k : Fin (m + 1)),
      rawChainLength γ - rawChainLength (faceMap k.succ.castSucc γ) =
        dist (γ k.castSucc.castSucc) (γ k.succ.castSucc) +
          dist (γ k.succ.castSucc) (γ k.succ.succ) -
          dist (γ k.castSucc.castSucc) (γ k.succ.succ) := by
  intro m
  induction m with
  | zero =>
    intro γ k
    obtain rfl : k = 0 := by ext; omega
    exact rawChainLength_sub_faceMap_one γ
  | succ m ih =>
    intro γ k
    cases k using Fin.cases with
    | zero => exact rawChainLength_sub_faceMap_one γ
    | succ k' =>
      have hcons : γ = Fin.cons (γ 0) (Fin.tail γ) := (Fin.cons_self_tail γ).symm
      have hface : faceMap k'.succ.succ.castSucc γ =
          Fin.cons (γ 0) (faceMap k'.succ.castSucc (Fin.tail γ)) := by
        conv_lhs => rw [hcons]
        exact faceMap_succ_cons k'.succ.castSucc (γ 0) (Fin.tail γ)
      rw [hface]
      conv_lhs => enter [1]; rw [hcons]
      rw [rawChainLength_cons, rawChainLength_cons]
      have hf0 : faceMap k'.succ.castSucc (Fin.tail γ) 0 = Fin.tail γ 0 := rfl
      have hih := ih (Fin.tail γ) k'
      simp only [Fin.tail, Fin.succ_castSucc] at hih
      rw [hf0]
      linarith

/-- Triangle inequality $\ell(\delta_i(\gamma)) \le \ell(\gamma)$ for vertex-deletion face maps. -/
theorem rawChainLength_faceMap_le (i : Fin (n + 2)) (γ : RawChain X (n + 1)) :
    rawChainLength (faceMap i γ) ≤ rawChainLength γ := by
  revert γ
  refine fin_succ_succ_cases (P := fun {n} i ↦ ∀ γ : RawChain X (n + 1),
    rawChainLength (faceMap i γ) ≤ rawChainLength γ) ?_ ?_ ?_ i
  · intro _ γ
    linarith [rawChainLength_sub_faceMap_zero γ, dist_nonneg (x := γ 0) (y := γ 1)]
  · intro n γ
    linarith [rawChainLength_sub_faceMap_last γ,
      dist_nonneg (x := γ (Fin.last n).castSucc) (y := γ (Fin.last (n + 1)))]
  · intro _ k γ
    linarith [rawChainLength_sub_faceMap_succ_castSucc γ k,
      dist_triangle (γ k.castSucc.castSucc) (γ k.succ.castSucc) (γ k.succ.succ)]

end FaceMapsPseudoMetric

section FaceMapsMetric

variable {X : Type*} [MetricSpace X] {n : ℕ} {ℓ : ℝ} {x y : X}

/-- Deleting vertex $0$ strictly decreases the length of any proper $(n + 1)$-chain in a metric
space. -/
lemma ProperChain.rawChainLength_faceMap_zero_lt (γ : ProperChain X (n + 1)) :
    rawChainLength (faceMap 0 (γ : RawChain X (n + 1))) < γ.length := by
  have hpos : 0 < dist ((γ : RawChain X (n + 1)) 0) ((γ : RawChain X (n + 1)) 1) :=
    dist_pos.mpr (γ.ne_succ 0)
  linarith [rawChainLength_sub_faceMap_zero (γ : RawChain X (n + 1)), γ.length_eq_rawChainLength]

/-- Deleting the terminal vertex strictly decreases the length of any proper $(n + 1)$-chain in a
metric space. -/
lemma ProperChain.rawChainLength_faceMap_last_lt (γ : ProperChain X (n + 1)) :
    rawChainLength (faceMap (Fin.last (n + 1)) (γ : RawChain X (n + 1))) < γ.length := by
  have hpos : 0 < dist ((γ : RawChain X (n + 1)) (Fin.last n).castSucc)
      ((γ : RawChain X (n + 1)) (Fin.last (n + 1))) := dist_pos.mpr (γ.ne_succ (Fin.last n))
  linarith [rawChainLength_sub_faceMap_last (γ : RawChain X (n + 1)), γ.length_eq_rawChainLength]

/-- On a proper $(n + 1)$-chain $\gamma$, $\ell(\delta_i(\gamma)) = \ell(\gamma)$ if and only if
vertex $i$ is smooth in $\gamma$. -/
theorem ProperChain.rawChainLength_faceMap_eq_iff_isSmoothAt (γ : ProperChain X (n + 1))
    (i : Fin (n + 2)) :
    rawChainLength (faceMap i (γ : RawChain X (n + 1))) = γ.length ↔
      IsSmoothAt (γ : RawChain X (n + 1)) i := by
  revert γ
  refine fin_succ_succ_cases (P := fun {n} i ↦ ∀ γ : ProperChain X (n + 1),
    rawChainLength (faceMap i (γ : RawChain X (n + 1))) = γ.length ↔
      IsSmoothAt (γ : RawChain X (n + 1)) i) ?_ ?_ ?_ i
  · intro _ γ
    exact ⟨fun h ↦ absurd h γ.rawChainLength_faceMap_zero_lt.ne,
      fun h ↦ absurd h (not_isSmoothAt_zero _)⟩
  · intro _ γ
    exact ⟨fun h ↦ absurd h γ.rawChainLength_faceMap_last_lt.ne,
      fun h ↦ absurd h (not_isSmoothAt_last _)⟩
  · intro m k γ
    rw [γ.isSmoothAt_succ_castSucc_iff_isMetricBetween, isMetricBetween_iff,
      γ.length_eq_rawChainLength]
    have hdef := rawChainLength_sub_faceMap_succ_castSucc (γ : RawChain X (m + 2)) k
    constructor <;> intro h <;> linarith

/-- On a proper $(n + 1)$-chain $\gamma$, $\ell(\delta_i(\gamma)) < \ell(\gamma)$ if and only if
vertex $i$ is singular in $\gamma$. -/
theorem ProperChain.rawChainLength_faceMap_lt_iff_isSingularAt (γ : ProperChain X (n + 1))
    (i : Fin (n + 2)) :
    rawChainLength (faceMap i (γ : RawChain X (n + 1))) < γ.length ↔
      IsSingularAt (γ : RawChain X (n + 1)) i := by
  rw [isSingularAt_iff, ← γ.rawChainLength_faceMap_eq_iff_isSmoothAt]
  exact lt_iff_le_and_ne.trans (and_iff_right (rawChainLength_faceMap_le i _))

/-- Deleting a smooth vertex $i$ from a proper $(n + 1)$-chain yields a proper $n$-chain. -/
theorem ProperChain.isProperChain_faceMap_of_isSmoothAt (γ : ProperChain X (n + 1))
    {i : Fin (n + 2)} (hsmooth : IsSmoothAt (γ : RawChain X (n + 1)) i) :
    IsProperChain (faceMap i (γ : RawChain X (n + 1))) := by
  revert γ hsmooth
  refine fin_succ_succ_cases (P := fun {n} i ↦ ∀ γ : ProperChain X (n + 1),
    IsSmoothAt (γ : RawChain X (n + 1)) i →
      IsProperChain (faceMap i (γ : RawChain X (n + 1)))) ?_ ?_ ?_ i
  · intro _ _ h; exact absurd h (not_isSmoothAt_zero _)
  · intro _ _ h; exact absurd h (not_isSmoothAt_last _)
  · intro _ k γ hsmooth
    rw [isSmoothAt_succ_castSucc] at hsmooth
    intro r
    simp only [faceMap_apply, Fin.succAbove]
    split_ifs with hc1 hc2 hc3
    · exact γ.ne_succ r.castSucc
    · have heq : (r : ℕ) = (k : ℕ) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hc1 hc2
        omega
      have heq1 : r.castSucc.castSucc = k.castSucc.castSucc := by ext; simp [heq]
      have heq2 : r.succ.succ = k.succ.succ := by ext; simp [heq]
      rw [heq1, heq2]
      exact hsmooth.ne_outer
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hc1 hc3
      omega
    · exact γ.ne_succ r.succ

/-- Face deletion of a smooth vertex $i$ on a proper $(n + 1)$-chain, packaged in $P_n(X)$. -/
def ProperChain.faceOfSmooth (γ : ProperChain X (n + 1)) {i : Fin (n + 2)}
    (hsmooth : IsSmoothAt (γ : RawChain X (n + 1)) i) : ProperChain X n :=
  ProperChain.mk (faceMap i (γ : RawChain X (n + 1)))
    (γ.isProperChain_faceMap_of_isSmoothAt hsmooth)

/-- Underlying raw chain of `ProperChain.faceOfSmooth`. -/
@[simp, grind =]
lemma ProperChain.coe_faceOfSmooth (γ : ProperChain X (n + 1)) {i : Fin (n + 2)}
    (hsmooth : IsSmoothAt (γ : RawChain X (n + 1)) i) :
    ((γ.faceOfSmooth hsmooth : ProperChain X n) : RawChain X n) =
      faceMap i (γ : RawChain X (n + 1)) := by
  rw [ProperChain.faceOfSmooth, ProperChain.coe_mk]

/-- Deleting a smooth vertex preserves the length of a proper chain. -/
@[grind =]
lemma ProperChain.length_faceOfSmooth (γ : ProperChain X (n + 1)) {i : Fin (n + 2)}
    (hsmooth : IsSmoothAt (γ : RawChain X (n + 1)) i) :
    (γ.faceOfSmooth hsmooth).length = γ.length :=
  (γ.rawChainLength_faceMap_eq_iff_isSmoothAt i).mpr hsmooth

/-- Face deletion of a smooth vertex $i$ on $\gamma \in P^\ell_{n + 1}(X)$, in $P^\ell_n(X)$. -/
def ProperChainOfLength.faceOfSmooth (γ : ProperChainOfLength X (n + 1) ℓ) {i : Fin (n + 2)}
    (hsmooth : IsSmoothAt (γ.1 : RawChain X (n + 1)) i) : ProperChainOfLength X n ℓ :=
  ⟨γ.1.faceOfSmooth hsmooth, (γ.1.length_faceOfSmooth hsmooth).trans γ.2⟩

/-- Vertex evaluation of `ProperChainOfLength.faceOfSmooth` at index `k`. -/
@[grind =]
lemma ProperChainOfLength.coe_faceOfSmooth (γ : ProperChainOfLength X (n + 1) ℓ)
    {i : Fin (n + 2)} (hsmooth : IsSmoothAt (γ.1 : RawChain X (n + 1)) i) (k : Fin (n + 1)) :
    γ.faceOfSmooth hsmooth k = γ (i.succAbove k) := by
  rw [ProperChainOfLength.faceOfSmooth]
  rfl

/-- Underlying proper chain of `ProperChainOfLength.faceOfSmooth`. -/
@[simp, grind =]
lemma ProperChainOfLength.val_faceOfSmooth (γ : ProperChainOfLength X (n + 1) ℓ)
    {i : Fin (n + 2)} (hsmooth : IsSmoothAt (γ.1 : RawChain X (n + 1)) i) :
    (γ.faceOfSmooth hsmooth).1 = γ.1.faceOfSmooth hsmooth := by
  rw [ProperChainOfLength.faceOfSmooth]

/-- Deleting a smooth vertex $i$ of $\gamma \in P^\ell_{n + 1}(X; x, y)$ preserves both endpoints,
inducing a face operation into $P^\ell_n(X; x, y)$. -/
def EndpointProperChainOfLength.faceOfSmooth (γ : EndpointProperChainOfLength X (n + 1) ℓ x y)
    {i : Fin (n + 2)} (hsmooth : IsSmoothAt (γ.1.1 : RawChain X (n + 1)) i) :
    EndpointProperChainOfLength X n ℓ x y :=
  ⟨γ.1.faceOfSmooth hsmooth, by
    have hi0 : i ≠ 0 := fun h ↦ not_isSmoothAt_zero _ (h ▸ hsmooth)
    have hil : i ≠ Fin.last (n + 1) := fun h ↦ not_isSmoothAt_last _ (h ▸ hsmooth)
    exact ⟨by change γ.1.1 (i.succAbove 0) = x; rw [Fin.succAbove_ne_zero_zero hi0, γ.2.1],
      by change γ.1.1 (i.succAbove (Fin.last n)) = y
         rw [Fin.succAbove_ne_last_last hil, γ.2.2]⟩⟩

/-- Underlying fixed-length proper chain of `EndpointProperChainOfLength.faceOfSmooth`. -/
@[simp, grind =]
lemma EndpointProperChainOfLength.val_faceOfSmooth
    (γ : EndpointProperChainOfLength X (n + 1) ℓ x y) {i : Fin (n + 2)}
    (hsmooth : IsSmoothAt (γ.1.1 : RawChain X (n + 1)) i) :
    (γ.faceOfSmooth hsmooth).1 = γ.1.faceOfSmooth hsmooth := by
  rw [EndpointProperChainOfLength.faceOfSmooth]

private lemma ProperChain.isSmoothAt_and_isSmoothAt_faceMap_iff_length {m : ℕ}
    (γ : ProperChain X (m + 2)) (a : Fin (m + 3)) (b : Fin (m + 2)) :
    (IsSmoothAt (γ : RawChain X (m + 2)) a ∧
        IsSmoothAt (faceMap a (γ : RawChain X (m + 2))) b) ↔
      rawChainLength (faceMap b (faceMap a (γ : RawChain X (m + 2)))) = γ.length := by
  constructor
  · rintro ⟨ha, hb⟩
    exact (((γ.faceOfSmooth ha).rawChainLength_faceMap_eq_iff_isSmoothAt b).mpr hb).trans
      (γ.length_faceOfSmooth ha)
  · intro hlen
    have ha : IsSmoothAt (γ : RawChain X (m + 2)) a := by
      refine (γ.rawChainLength_faceMap_eq_iff_isSmoothAt a).mp ?_
      linarith [rawChainLength_faceMap_le b (faceMap a (γ : RawChain X (m + 2))),
        rawChainLength_faceMap_le a (γ : RawChain X (m + 2)), γ.length_eq_rawChainLength]
    exact ⟨ha, ((γ.faceOfSmooth ha).rawChainLength_faceMap_eq_iff_isSmoothAt b).mp
      (hlen.trans (γ.length_faceOfSmooth ha).symm)⟩

/-- Two-step smoothness commutation for iterated faces of a proper $(n + 2)$-chain ($i \le j$). -/
theorem ProperChain.isSmoothAt_and_isSmoothAt_faceMap_succ_iff (γ : ProperChain X (n + 2))
    {i j : Fin (n + 2)} (hij : i ≤ j) :
    (IsSmoothAt (γ : RawChain X (n + 2)) j.succ ∧
        IsSmoothAt (faceMap j.succ (γ : RawChain X (n + 2))) i) ↔
      (IsSmoothAt (γ : RawChain X (n + 2)) i.castSucc ∧
        IsSmoothAt (faceMap i.castSucc (γ : RawChain X (n + 2))) j) := by
  rw [γ.isSmoothAt_and_isSmoothAt_faceMap_iff_length,
    γ.isSmoothAt_and_isSmoothAt_faceMap_iff_length, faceMap_faceMap_succ_of_le hij]

/-- If $j$ is smooth in $\gamma \in P_{n + 1}(X)$ and $k$ is smooth in $\delta_j(\gamma)$, then
$j.\mathrm{succAbove}\,k$ is smooth in $\gamma$. -/
theorem ProperChain.isSmoothAt_of_isSmoothAt_faceMap (γ : ProperChain X (n + 1)) {j : Fin (n + 2)}
    (hj : IsSmoothAt (γ : RawChain X (n + 1)) j) {k : Fin (n + 1)}
    (hk : IsSmoothAt (faceMap j (γ : RawChain X (n + 1))) k) :
    IsSmoothAt (γ : RawChain X (n + 1)) (j.succAbove k) := by
  rcases n with _ | m
  · exact absurd hk (not_isSmoothAt_of_le_one (Nat.zero_le 1) _ k)
  have hlen := (γ.isSmoothAt_and_isSmoothAt_faceMap_iff_length j k).mp ⟨hj, hk⟩
  rw [faceMap_eq_removeNth, faceMap_eq_removeNth, Fin.removeNth_removeNth_eq_swap] at hlen
  exact ((γ.isSmoothAt_and_isSmoothAt_faceMap_iff_length (j.succAbove k) (k.predAbove j)).mpr
    hlen).1

/-- Persistence of singular vertices in smooth faces: if $j$ is smooth in $\gamma$ and
$j.\mathrm{succAbove}\,k$ is singular in $\gamma$, then $k$ is singular in $\delta_j(\gamma)$. -/
theorem ProperChain.isSingularAt_faceMap_of_isSmoothAt (γ : ProperChain X (n + 1))
    {j : Fin (n + 2)} (hj : IsSmoothAt (γ : RawChain X (n + 1)) j) {k : Fin (n + 1)}
    (hk : IsSingularAt (γ : RawChain X (n + 1)) (j.succAbove k)) :
    IsSingularAt (faceMap j (γ : RawChain X (n + 1))) k := by
  rw [isSingularAt_iff] at hk ⊢
  exact fun h ↦ hk (γ.isSmoothAt_of_isSmoothAt_faceMap hj h)

/-- Deleting a smooth vertex $j$ from $\gamma \in P_{n + 1}(X)$ decreases $s(\gamma)$ by at least
$1$: $s(\delta_j(\gamma)) + 1 \le s(\gamma)$. -/
theorem ProperChain.smoothCount_faceMap_add_one_le_of_isSmoothAt (γ : ProperChain X (n + 1))
    {j : Fin (n + 2)} (hj : IsSmoothAt (γ : RawChain X (n + 1)) j) :
    smoothCount (faceMap j (γ : RawChain X (n + 1))) + 1 ≤
      smoothCount (γ : RawChain X (n + 1)) := by
  classical
  let s := (smoothIndices (faceMap j (γ : RawChain X (n + 1)))).map (Fin.succAboveEmb j)
  have hj_notMem : j ∉ s := by
    simp only [s, Finset.mem_map, Fin.succAboveEmb_apply]
    rintro ⟨k, _, hjk⟩
    exact Fin.succAbove_ne j k hjk
  have hsub : insert j s ⊆ smoothIndices (γ : RawChain X (n + 1)) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [mem_smoothIndices_iff]
    rcases hx with rfl | hx
    · exact hj
    · rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact γ.isSmoothAt_of_isSmoothAt_faceMap hj (mem_smoothIndices_iff.mp hk)
  calc
    smoothCount (faceMap j (γ : RawChain X (n + 1))) + 1 = s.card + 1 := by simp [s, smoothCount]
    _ = (insert j s).card := (Finset.card_insert_of_notMem hj_notMem).symm
    _ ≤ (smoothIndices (γ : RawChain X (n + 1))).card := Finset.card_le_card hsub
    _ = smoothCount (γ : RawChain X (n + 1)) := rfl

end FaceMapsMetric

end MagnitudeHomology

end PaperLib
