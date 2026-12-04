/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import PaperLib.Topology.FixedPoint.Rakotch

/-!
# Rakotch Iterated Function Systems and Weighted Skew-Product Contractions

This module extends Hutchinson's iterated function system theory from Banach contractions to
nonlinear Rakotch contractions and establishes uniform Rakotch contractivity for nonlinear
skew-product couplings on `Dynamics.WeightedSkewProd`:

1. **Hausdorff image envelope bound and Rakotch IFSs**: the compact-hyperspace bound
   `PaperLib.TopologicalSpace.NonemptyCompacts.dist_map_le_rakotchEnvelope` bounding
   `dist (A.map T hT.continuous) (B.map T hT.continuous)` by `rakotchEnvelope ψ (dist A B)`,
   indexed Rakotch iterated function systems `PaperLib.Dynamics.IsRakotchIFS`, branch continuity,
   the hyperbolic-to-Rakotch bridge `PaperLib.Dynamics.IsHyperbolicIFS.isRakotchIFS`, and Rakotch
   contractivity of `Dynamics.hutchinsonOp`
   (`PaperLib.Dynamics.isRakotchContractionWith_hutchinsonOp` and
   `PaperLib.Dynamics.isRakotchContraction_hutchinsonOp`).
2. **Unique nonempty compact attractors and homeomorphic conjugacy transfer**: the hyperspace
   attractor `PaperLib.Dynamics.IsRakotchIFS.attractor` with fixed-point uniqueness, set-level
   self-similarity, Hausdorff iterate convergence, coherence with hyperbolic attractors, set-level
   existence and uniqueness `PaperLib.Dynamics.IsRakotchIFS.existsUnique_attractor_set`, and
   homeomorphic conjugacy transfer `PaperLib.Dynamics.existsUnique_attractor_set_of_homeomorph`.
3. **Weighted skew-product Rakotch contractions and separating witnesses**: the canonical skew
   weight `PaperLib.Dynamics.rakotchSkewWeight`, the skew-product coupling wrapper
   `PaperLib.Dynamics.weightedSkewCoupling`, the uniform regularized secant-slope gauge
   `PaperLib.Dynamics.rakotchSkewGauge`, uniform Rakotch contractivity
   `PaperLib.Dynamics.isRakotchContractionWith_weightedSkewCoupling` and
   `PaperLib.Dynamics.isRakotchIFS_weightedSkewCoupling`, direct-product attractor existence and
   uniqueness `PaperLib.Dynamics.existsUnique_attractor_set_skewProd`, and concrete positive and
   negative witnesses on `Set.Icc (0 : ℝ) 1`, `ℝ`, and `Dynamics.WeightedSkewProd ℝ ℝ (1 / 8)`.

## Main definitions

- `PaperLib.Dynamics.IsRakotchIFS`: indexed Rakotch iterated function system predicate.
- `PaperLib.Dynamics.IsRakotchIFS.attractor`: unique nonempty compact attractor of a finite
  nonempty Rakotch IFS on a nonempty complete metric space.
- `PaperLib.Dynamics.rakotchSkewWeight`: canonical skew-product weight
  $(1 - \alpha) / (2(C + 1))$.
- `PaperLib.Dynamics.weightedSkewCoupling`: skew-product coupling map $(t, x) \mapsto (L(t),
  F(t, x))$ on `Dynamics.WeightedSkewProd`.
- `PaperLib.Dynamics.rakotchSkewGauge`: uniform skew-product Rakotch gauge.

## Main results

- `PaperLib.TopologicalSpace.NonemptyCompacts.dist_map_le_rakotchEnvelope`: Hausdorff image bound
  under `FixedPoint.rakotchEnvelope` for a Rakotch contraction on a metric space.
- `PaperLib.Dynamics.IsHyperbolicIFS.isRakotchIFS`,
  `PaperLib.Dynamics.isRakotchContractionWith_hutchinsonOp`,
  `PaperLib.Dynamics.isRakotchContraction_hutchinsonOp`: hyperbolic-to-Rakotch bridge and Rakotch
  contractivity of the Hutchinson union operator.
- `PaperLib.Dynamics.IsRakotchIFS.existsUnique_fixedPoint_hutchinsonOp`,
  `PaperLib.Dynamics.IsRakotchIFS.hutchinsonOp_attractor`,
  `PaperLib.Dynamics.IsRakotchIFS.iUnion_image_attractor`,
  `PaperLib.Dynamics.IsRakotchIFS.eq_attractor_of_iUnion_image_eq`,
  `PaperLib.Dynamics.IsHyperbolicIFS.isRakotchIFS_attractor_eq`,
  `PaperLib.Dynamics.IsRakotchIFS.tendsto_iterate_hutchinsonOp`,
  `PaperLib.Dynamics.IsRakotchIFS.existsUnique_attractor_set`,
  `PaperLib.Dynamics.IsRakotchIFS.eq_coe_attractor_of_set_eq`,
  `PaperLib.Dynamics.IsRakotchIFS.eq_image_attractor_of_homeomorph`,
  `PaperLib.Dynamics.existsUnique_attractor_set_of_homeomorph`: hyperspace, set-level, and
  homeomorphically conjugate unique nonempty compact attractors.
- `PaperLib.Dynamics.isRakotchGauge_rakotchSkewGauge`,
  `PaperLib.Dynamics.weightedSkewDist_le_rakotchSkewGauge`,
  `PaperLib.Dynamics.isRakotchContractionWith_weightedSkewCoupling`,
  `PaperLib.Dynamics.isRakotchContractionWith_weightedSkewCoupling_rakotchSkewWeight`,
  `PaperLib.Dynamics.isRakotchIFS_weightedSkewCoupling`,
  `PaperLib.Dynamics.isRakotchIFS_weightedSkewCoupling_rakotchSkewWeight`,
  `PaperLib.Dynamics.existsUnique_attractor_set_skewProd`: weighted skew-product Rakotch
  contractions and product attractors.

## Examples

- `PaperLib.Dynamics.nonlinearRakotchIccIFS`,
  `PaperLib.Dynamics.isRakotchIFS_nonlinearRakotchIccIFS`,
  `PaperLib.Dynamics.not_isHyperbolicIFS_nonlinearRakotchIccIFS`: separating nonlinear
  non-hyperbolic Rakotch IFS on $[0, 1]$.
- `PaperLib.Dynamics.nonlinearSkewRakotchIFS`,
  `PaperLib.Dynamics.isRakotchIFS_nonlinearSkewRakotchIFS`,
  `PaperLib.Dynamics.not_isHyperbolicIFS_nonlinearSkewRakotchIFS`: separating nonlinear
  non-hyperbolic skew-product Rakotch IFS on `Dynamics.WeightedSkewProd ℝ ℝ (1 / 8)`.
- `PaperLib.Dynamics.not_isRakotchIFS_identityIFS`: identity counterexample on $\mathbb{R}$.

## References

- E. Rakotch, *A note on contractive mappings*, Proceedings of the American Mathematical Society
  13 (1962), 459–465, `doi:10.1090/s0002-9939-1962-0148046-1`.
- Michael F. Barnsley, *Fractal functions and interpolation*, Constructive Approximation 2 (1986),
  no. 1, 303–329, `doi:10.1007/bf01893434`.
- Peter R. Massopust, *Fractal Functions, Fractal Surfaces, and Wavelets*, 2nd ed., Academic
  Press, 2016, `doi:10.1016/c2015-0-01882-2`.
- Gerald A. Edgar, *Measure, Topology, and Fractal Geometry*, Undergraduate Texts in Mathematics,
  Springer, 1990, `doi:10.1007/978-1-4757-4134-6`.

## Tags

iterated function system, Rakotch contraction, Hutchinson operator, attractor, skew product
-/

public section

open Set TopologicalSpace Metric FixedPoint

namespace PaperLib

namespace TopologicalSpace.NonemptyCompacts

section HausdorffRakotchImage

/-- If $T : X \to X$ is a Rakotch contraction with gauge $\psi$ on a metric space $X$, then for
all nonempty compact sets $A, B \in \mathcal{K}(X)$, the Hausdorff distance between their images
satisfies $d_{\mathrm{H}}(T(A), T(B)) \le \widehat{\psi}(d_{\mathrm{H}}(A, B))$. -/
theorem dist_map_le_rakotchEnvelope {X : Type*} [MetricSpace X]
    {ψ : ℝ → ℝ} {T : X → X} (hT : IsRakotchContractionWith ψ T) (A B : NonemptyCompacts X) :
    dist (A.map T hT.continuous) (B.map T hT.continuous) ≤ rakotchEnvelope ψ (dist A B) := by
  have henv := hT.to_rakotchEnvelope
  have hmono := monotone_rakotchEnvelope hT.isRakotchGauge
  rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq,
    _root_.TopologicalSpace.NonemptyCompacts.coe_map,
    _root_.TopologicalSpace.NonemptyCompacts.coe_map]
  refine hausdorffDist_le_of_mem_dist (rakotchEnvelope_nonneg hT.isRakotchGauge (dist A B)) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hinf⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
    have hab : dist a b ≤ dist A B := by
      rw [← hinf, _root_.TopologicalSpace.NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem ha (edist_ne_top A B)
    exact ⟨T b, mem_image_of_mem T hb, (henv.dist_le a b).trans (hmono hab)⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hinf⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
    have hba : dist b a ≤ dist A B := by
      rw [← hinf, dist_comm A B, _root_.TopologicalSpace.NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem hb (edist_ne_top B A)
    exact ⟨T a, mem_image_of_mem T ha, (henv.dist_le b a).trans (hmono hba)⟩

end HausdorffRakotchImage

end TopologicalSpace.NonemptyCompacts

namespace Dynamics

open _root_.Dynamics _root_.FixedPoint

section RakotchIFS

open Set Filter Metric
open scoped NNReal

variable {ι X : Type*}

/-- An indexed iterated function system $w : \iota \to X \to X$ on a pseudometric space $X$ is a
*Rakotch iterated function system* if every branch $w_i$ ($i \in \iota$) is a Rakotch
contraction. -/
@[expose]
def IsRakotchIFS [PseudoMetricSpace X] (w : ι → X → X) : Prop :=
  ∀ i : ι, IsRakotchContraction (w i)

/-- Definitional equality for `PaperLib.Dynamics.IsRakotchIFS`. -/
lemma isRakotchIFS_def [PseudoMetricSpace X] (w : ι → X → X) :
    IsRakotchIFS w = ∀ i : ι, IsRakotchContraction (w i) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsRakotchIFS`. -/
lemma isRakotchIFS_iff [PseudoMetricSpace X] {w : ι → X → X} :
    IsRakotchIFS w ↔ ∀ i : ι, IsRakotchContraction (w i) :=
  Iff.rfl

/-- Each branch $w_i$ of a Rakotch IFS is a Rakotch contraction. -/
lemma IsRakotchIFS.apply [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsRakotchIFS w) (i : ι) : IsRakotchContraction (w i) :=
  hw i

/-- Every branch of a Rakotch IFS on a metric space is $1$-Lipschitz. -/
lemma IsRakotchIFS.lipschitzWith_one [MetricSpace X] {w : ι → X → X}
    (hw : IsRakotchIFS w) (i : ι) : LipschitzWith 1 (w i) :=
  (hw i).lipschitzWith_one

/-- Every branch of a Rakotch IFS on a metric space is continuous. -/
lemma IsRakotchIFS.continuous [MetricSpace X] {w : ι → X → X}
    (hw : IsRakotchIFS w) (i : ι) : Continuous (w i) :=
  (hw i).continuous

/-- Every IFS hyperbolic with contraction factor $r < 1$ on a metric space is a Rakotch IFS. -/
lemma IsHyperbolicIFSWith.isRakotchIFS [MetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) : IsRakotchIFS w :=
  fun i ↦ (hr.contractingWith i).isRakotchContraction

/-- Every hyperbolic IFS on a metric space is a Rakotch IFS. -/
theorem IsHyperbolicIFS.isRakotchIFS [MetricSpace X] {w : ι → X → X}
    (hw : IsHyperbolicIFS w) : IsRakotchIFS w :=
  let ⟨_, hr⟩ := hw
  IsHyperbolicIFSWith.isRakotchIFS hr

/-- Over a finite nonempty index type $\iota$, if each branch $w_i$ on a metric space $X$ is a
Rakotch contraction with gauge $\psi_i$, then `Dynamics.hutchinsonOp` on
`TopologicalSpace.NonemptyCompacts X` is a Rakotch contraction with gauge
`supRakotchGauge (fun i ↦ rakotchEnvelope (ψ i))`. -/
theorem isRakotchContractionWith_hutchinsonOp [MetricSpace X] [Finite ι] [Nonempty ι]
    {ψ : ι → ℝ → ℝ} {w : ι → X → X}
    (hψ : ∀ i : ι, IsRakotchContractionWith (ψ i) (w i)) :
    IsRakotchContractionWith (supRakotchGauge fun i ↦ rakotchEnvelope (ψ i))
      (hutchinsonOp w fun i ↦ (hψ i).continuous) := by
  have hgauge : IsRakotchGauge (supRakotchGauge fun i ↦ rakotchEnvelope (ψ i)) :=
    isRakotchGauge_supRakotchGauge fun i ↦ isRakotchGauge_rakotchEnvelope (hψ i).isRakotchGauge
  refine ⟨hgauge, fun A B ↦ ?_⟩
  set r := supRakotchGauge (fun i ↦ rakotchEnvelope (ψ i)) (dist A B)
  have hr : 0 ≤ r := hgauge.apply_nonneg dist_nonneg
  rw [dist_edist, ← ENNReal.toReal_ofReal hr]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  refine hausdorffEDist_iUnion_le.trans (iSup_le fun i ↦ ?_)
  change edist (A.map (w i) (hψ i).continuous) (B.map (w i) (hψ i).continuous) ≤ ENNReal.ofReal r
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    ((PaperLib.TopologicalSpace.NonemptyCompacts.dist_map_le_rakotchEnvelope (hψ i) A B).trans
      (le_supRakotchGauge (fun j ↦ rakotchEnvelope (ψ j)) i (dist A B)))

/-- Over a finite nonempty index type $\iota$, the Hutchinson operator `Dynamics.hutchinsonOp` of a
Rakotch IFS on a metric space $X$ is a Rakotch contraction on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem isRakotchContraction_hutchinsonOp [MetricSpace X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : IsRakotchIFS w) :
    IsRakotchContraction (hutchinsonOp w hw.continuous) :=
  (isRakotchContractionWith_hutchinsonOp fun i ↦ (hw i).choose_spec).isRakotchContraction

end RakotchIFS

section RakotchAttractor

open Set Filter Metric

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- Existence and uniqueness of the fixed point of `Dynamics.hutchinsonOp` on
`TopologicalSpace.NonemptyCompacts X` for a finite nonempty Rakotch IFS on a nonempty complete
metric space. -/
theorem IsRakotchIFS.existsUnique_fixedPoint_hutchinsonOp {w : ι → X → X} (hw : IsRakotchIFS w) :
    ∃! B : NonemptyCompacts X, hutchinsonOp w hw.continuous B = B :=
  (isRakotchContraction_hutchinsonOp hw).existsUnique_fixedPt

/-- The unique nonempty compact attractor of a finite nonempty Rakotch IFS $w : \iota \to X \to X$
on a nonempty complete metric space $X$, defined as the Rakotch fixed point of
`Dynamics.hutchinsonOp`. -/
@[expose]
noncomputable def IsRakotchIFS.attractor {w : ι → X → X} (hw : IsRakotchIFS w) :
    NonemptyCompacts X :=
  (isRakotchContraction_hutchinsonOp hw).fixedPoint

/-- Definitional equality for `PaperLib.Dynamics.IsRakotchIFS.attractor`. -/
lemma IsRakotchIFS.attractor_def {w : ι → X → X} (hw : IsRakotchIFS w) :
    hw.attractor = (isRakotchContraction_hutchinsonOp hw).fixedPoint :=
  rfl

/-- The attractor `hw.attractor` is fixed by `Dynamics.hutchinsonOp`. -/
@[simp, grind =]
theorem IsRakotchIFS.hutchinsonOp_attractor {w : ι → X → X} (hw : IsRakotchIFS w) :
    hutchinsonOp w hw.continuous hw.attractor = hw.attractor :=
  (isRakotchContraction_hutchinsonOp hw).isFixedPt_fixedPoint

/-- Set-level self-similarity of the Rakotch attractor: $\bigcup_{i \in \iota} w_i(G) = G$. -/
@[simp]
theorem IsRakotchIFS.iUnion_image_attractor {w : ι → X → X} (hw : IsRakotchIFS w) :
    (⋃ i : ι, w i '' (hw.attractor : Set X)) = (hw.attractor : Set X) :=
  congr_arg SetLike.coe hw.hutchinsonOp_attractor

/-- Each branch image `hw.attractor.map (w i) (hw.continuous i)` is contained in `hw.attractor`. -/
lemma IsRakotchIFS.map_attractor_le {w : ι → X → X} (hw : IsRakotchIFS w) (i : ι) :
    hw.attractor.map (w i) (hw.continuous i) ≤ hw.attractor := by
  simpa only [hw.hutchinsonOp_attractor] using map_le_hutchinsonOp w hw.continuous hw.attractor i

/-- Set-level branch invariance of the Rakotch attractor: $w_i(G) \subseteq G$ for every
$i \in \iota$. -/
lemma IsRakotchIFS.image_attractor_subset {w : ι → X → X} (hw : IsRakotchIFS w) (i : ι) :
    w i '' (hw.attractor : Set X) ⊆ (hw.attractor : Set X) :=
  hw.map_attractor_le i

/-- Any nonempty compact set $B \in \mathcal{K}(X)$ satisfying $\bigcup_{i \in \iota} w_i(B) = B$
coincides with `hw.attractor`. -/
theorem IsRakotchIFS.eq_attractor_of_iUnion_image_eq {w : ι → X → X} (hw : IsRakotchIFS w)
    {B : NonemptyCompacts X} (hB : (⋃ i : ι, w i '' (B : Set X)) = (B : Set X)) :
    B = hw.attractor :=
  (isRakotchContraction_hutchinsonOp hw).eq_fixedPoint_of_isFixedPt (NonemptyCompacts.ext hB)

/-- Coherence between the Rakotch attractor and the classical Hutchinson–Barnsley attractor for a
hyperbolic IFS. -/
theorem IsHyperbolicIFS.isRakotchIFS_attractor_eq {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    (IsHyperbolicIFS.isRakotchIFS hw).attractor = hw.attractor :=
  ((IsHyperbolicIFS.isRakotchIFS hw).eq_attractor_of_iUnion_image_eq
    (iUnion_image_attractor hw)).symm

/-- For every initial nonempty compact set $B_0 \in \mathcal{K}(X)$, the Hutchinson iterates
$\mathcal{H}_w^{[n]}(B_0)$ of a Rakotch IFS converge in the Hausdorff metric to `hw.attractor`. -/
theorem IsRakotchIFS.tendsto_iterate_hutchinsonOp {w : ι → X → X} (hw : IsRakotchIFS w)
    (B₀ : NonemptyCompacts X) :
    Tendsto (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B₀) atTop (nhds hw.attractor) :=
  (isRakotchContraction_hutchinsonOp hw).tendsto_iterate B₀

/-- Set-level uniqueness: any nonempty compact subset $B \subseteq X$ satisfying
$B = \bigcup_{i \in \iota} w_i(B)$ equals `(hw.attractor : Set X)`. -/
theorem IsRakotchIFS.eq_coe_attractor_of_set_eq {w : ι → X → X} (hw : IsRakotchIFS w)
    {B : Set X} (hne : B.Nonempty) (hK : IsCompact B) (hB : B = ⋃ i : ι, w i '' B) :
    B = (hw.attractor : Set X) :=
  congr_arg SetLike.coe (hw.eq_attractor_of_iUnion_image_eq (B := ⟨⟨B, hK⟩, hne⟩) hB.symm)

/-- Set-level existence and uniqueness of the Rakotch attractor: there exists a unique nonempty
compact subset $B \subseteq X$ satisfying $B = \bigcup_{i \in \iota} w_i(B)$. -/
theorem IsRakotchIFS.existsUnique_attractor_set {w : ι → X → X} (hw : IsRakotchIFS w) :
    ∃! B : Set X, B.Nonempty ∧ IsCompact B ∧ B = ⋃ i : ι, w i '' B :=
  ⟨(hw.attractor : Set X),
    ⟨hw.attractor.nonempty, hw.attractor.isCompact, hw.iUnion_image_attractor.symm⟩,
    fun _ ⟨hne, hK, hB⟩ ↦ hw.eq_coe_attractor_of_set_eq hne hK hB⟩

/-- Under a homeomorphism $e : X \simeq_t Y$ conjugating $w$ to $w_Y$ via
$w_{Y, i}(y) = e(w_i(e^{-1}(y)))$, the image $e(G)$ of `hw.attractor` satisfies
$e(G) = \bigcup_{i \in \iota} w_{Y, i}(e(G))$. -/
theorem IsRakotchIFS.image_homeomorph_attractor_eq {Y : Type*} [TopologicalSpace Y]
    {w : ι → X → X} (hw : IsRakotchIFS w) (e : X ≃ₜ Y) {wY : ι → Y → Y}
    (hconj : ∀ i y, wY i y = e (w i (e.symm y))) :
    e '' (hw.attractor : Set X) = ⋃ i : ι, wY i '' (e '' (hw.attractor : Set X)) := by
  have hstep : ∀ i : ι,
      wY i '' (e '' (hw.attractor : Set X)) = e '' (w i '' (hw.attractor : Set X)) := fun i ↦ by
    simp only [image_image, hconj, e.symm_apply_apply]
  simp_rw [hstep, ← image_iUnion, hw.iUnion_image_attractor]

/-- Homeomorphic conjugacy uniqueness: if $e : X \simeq_t Y$ conjugates a Rakotch IFS $w$ to $w_Y$
via $w_{Y, i}(y) = e(w_i(e^{-1}(y)))$, then any nonempty compact subset $K \subseteq Y$ satisfying
$K = \bigcup_{i \in \iota} w_{Y, i}(K)$ equals $e '' (hw.attractor : Set X)$. -/
theorem IsRakotchIFS.eq_image_attractor_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    {w : ι → X → X} (hw : IsRakotchIFS w) (e : X ≃ₜ Y) {wY : ι → Y → Y}
    (hconj : ∀ i y, wY i y = e (w i (e.symm y))) {K : Set Y}
    (hne : K.Nonempty) (hK : IsCompact K) (hinv : K = ⋃ i : ι, wY i '' K) :
    K = e '' (hw.attractor : Set X) := by
  have hstep : ∀ i : ι, e.symm '' (wY i '' K) = w i '' (e.symm '' K) := fun i ↦ by
    simp only [image_image, hconj, e.symm_apply_apply]
  have hpre : e.symm '' K = ⋃ i : ι, w i '' (e.symm '' K) := by
    calc e.symm '' K = e.symm '' (⋃ i : ι, wY i '' K) := congrArg (e.symm '' ·) hinv
      _ = ⋃ i : ι, e.symm '' (wY i '' K) := image_iUnion
      _ = ⋃ i : ι, w i '' (e.symm '' K) := by simp_rw [hstep]
  have hcoe : e.symm '' K = (hw.attractor : Set X) :=
    hw.eq_coe_attractor_of_set_eq (hne.image e.symm) (hK.image e.symm.continuous) hpre
  calc K = e '' (e.symm '' K) := by simp only [image_image, e.apply_symm_apply, image_id']
    _ = e '' (hw.attractor : Set X) := congrArg (e '' ·) hcoe

/-- Homeomorphic conjugacy transfer: if $e : X \simeq_t Y$ conjugates a finite nonempty Rakotch IFS
$w$ on a nonempty complete metric space $X$ to $w_Y : \iota \to Y \to Y$ via
$w_{Y, i}(y) = e(w_i(e^{-1}(y)))$, then there exists a unique nonempty compact subset
$K \subseteq Y$ satisfying $K = \bigcup_{i \in \iota} w_{Y, i}(K)$ (namely
`e '' (hw.attractor : Set X)`). -/
theorem existsUnique_attractor_set_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    {w : ι → X → X} (hw : IsRakotchIFS w) (e : X ≃ₜ Y) {wY : ι → Y → Y}
    (hconj : ∀ i y, wY i y = e (w i (e.symm y))) :
    ∃! K : Set Y, K.Nonempty ∧ IsCompact K ∧ K = ⋃ i : ι, wY i '' K :=
  ⟨e '' (hw.attractor : Set X),
    ⟨hw.attractor.nonempty.image e, hw.attractor.isCompact.image e.continuous,
      hw.image_homeomorph_attractor_eq e hconj⟩,
    fun _ ⟨hne, hK, hinv⟩ ↦ hw.eq_image_attractor_of_homeomorph e hconj hne hK hinv⟩

end RakotchAttractor

section WeightedSkewRakotch

open Set

/-- Canonical skew weight $\eta_{\mathrm{skew}}(\alpha, C) = \frac{1 - \alpha}{2(C + 1)}$ balancing
a horizontal contraction factor $\alpha < 1$ against a vertical shear Lipschitz constant
$C \ge 0$. -/
@[expose]
noncomputable def rakotchSkewWeight (α C : ℝ) : ℝ :=
  (1 - α) / (2 * (C + 1))

/-- Definitional equality for `PaperLib.Dynamics.rakotchSkewWeight`. -/
lemma rakotchSkewWeight_def (α C : ℝ) :
    rakotchSkewWeight α C = (1 - α) / (2 * (C + 1)) :=
  rfl

/-- Strict positivity $0 < \eta_{\mathrm{skew}}(\alpha, C)$ whenever $\alpha < 1$ and $0 \le C$. -/
theorem rakotchSkewWeight_pos {α C : ℝ} (hα1 : α < 1) (hC : 0 ≤ C) :
    0 < rakotchSkewWeight α C :=
  div_pos (by linarith) (by linarith)

/-- Upper bound $\eta_{\mathrm{skew}}(\alpha, C) \le 1 / 2$ whenever $0 \le \alpha$ and
$0 \le C$. -/
theorem rakotchSkewWeight_le_half {α C : ℝ} (hα0 : 0 ≤ α) (hC : 0 ≤ C) :
    rakotchSkewWeight α C ≤ 1 / 2 := by
  rw [rakotchSkewWeight_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Strict upper bound $\eta_{\mathrm{skew}}(\alpha, C) < 1$ whenever $0 \le \alpha$ and
$0 \le C$. -/
theorem rakotchSkewWeight_lt_one {α C : ℝ} (hα0 : 0 ≤ α) (hC : 0 ≤ C) :
    rakotchSkewWeight α C < 1 :=
  (rakotchSkewWeight_le_half hα0 hC).trans_lt (by norm_num)

/-- Exact shear-damping identity $\alpha + \eta_{\mathrm{skew}}(\alpha, C) \cdot (C + 1) =
\frac{1 + \alpha}{2}$ when $0 \le C$. -/
theorem add_mul_rakotchSkewWeight_eq (α : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    α + rakotchSkewWeight α C * (C + 1) = (1 + α) / 2 := by
  have hC1 : C + 1 ≠ 0 := by linarith
  rw [rakotchSkewWeight_def]
  field_simp [hC1]
  ring

/-- Sub-unit shear-damping bound $\alpha + \eta_{\mathrm{skew}}(\alpha, C) \cdot (C + 1) < 1$
whenever $\alpha < 1$ and $0 \le C$. -/
theorem add_mul_rakotchSkewWeight_lt_one {α C : ℝ} (hα1 : α < 1) (hC : 0 ≤ C) :
    α + rakotchSkewWeight α C * (C + 1) < 1 := by
  rw [add_mul_rakotchSkewWeight_eq α hC]
  linarith

/-- Typeclass witness `Fact (0 < rakotchSkewWeight α C)` equipping
`Dynamics.WeightedSkewProd X Y (rakotchSkewWeight α C)` with its weighted metric when $\alpha < 1$
and $0 \le C$. -/
theorem fact_rakotchSkewWeight_pos {α C : ℝ} (hα1 : α < 1) (hC : 0 ≤ C) :
    Fact (0 < rakotchSkewWeight α C) :=
  ⟨rakotchSkewWeight_pos hα1 hC⟩

/-- Skew-product coupling map $(t, x) \mapsto (L(t), F(t, x))$ lifted to
`Dynamics.WeightedSkewProd X Y η`. -/
@[expose]
def weightedSkewCoupling {X Y : Type*} (η : ℝ) (L : X → X) (F : X → Y → Y)
    (p : WeightedSkewProd X Y η) : WeightedSkewProd X Y η :=
  WeightedSkewProd.ofProd (L p.toProd.1, F p.toProd.1 p.toProd.2)

/-- Definitional equality for `PaperLib.Dynamics.weightedSkewCoupling`. -/
lemma weightedSkewCoupling_def {X Y : Type*} (η : ℝ) (L : X → X) (F : X → Y → Y)
    (p : WeightedSkewProd X Y η) :
    weightedSkewCoupling η L F p =
      WeightedSkewProd.ofProd (L p.toProd.1, F p.toProd.1 p.toProd.2) :=
  rfl

/-- Underlying pair of `PaperLib.Dynamics.weightedSkewCoupling η L F p`. -/
@[simp, grind =]
lemma toProd_weightedSkewCoupling {X Y : Type*} (η : ℝ) (L : X → X) (F : X → Y → Y)
    (p : WeightedSkewProd X Y η) :
    (weightedSkewCoupling η L F p).toProd = (L p.toProd.1, F p.toProd.1 p.toProd.2) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.weightedSkewCoupling` on `WeightedSkewProd.ofProd u`. -/
@[simp, grind =]
lemma weightedSkewCoupling_ofProd {X Y : Type*} (η : ℝ) (L : X → X) (F : X → Y → Y)
    (u : X × Y) :
    weightedSkewCoupling η L F (WeightedSkewProd.ofProd u) =
      WeightedSkewProd.ofProd (L u.1, F u.1 u.2) :=
  rfl

/-- Uniform skew-product Rakotch gauge
$\Phi(s) = \max(\alpha + \eta(C + 1), \widehat{\zeta}(s) / s) \cdot s$ for $s > 0$ and $0$ for
$s \le 0$. -/
@[expose]
noncomputable def rakotchSkewGauge (α C η : ℝ) (ζ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then max (α + η * (C + 1)) (rakotchEnvelope ζ s / s) * s else 0

/-- Definitional equality for `PaperLib.Dynamics.rakotchSkewGauge`. -/
lemma rakotchSkewGauge_def (α C η : ℝ) (ζ : ℝ → ℝ) (s : ℝ) :
    rakotchSkewGauge α C η ζ s =
      if 0 < s then max (α + η * (C + 1)) (rakotchEnvelope ζ s / s) * s else 0 :=
  rfl

/-- On $(0, \infty)$, `PaperLib.Dynamics.rakotchSkewGauge α C η ζ s` evaluates to
`max (α + η * (C + 1)) (rakotchEnvelope ζ s / s) * s`. -/
lemma rakotchSkewGauge_of_pos {α C η : ℝ} {ζ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    rakotchSkewGauge α C η ζ s = max (α + η * (C + 1)) (rakotchEnvelope ζ s / s) * s := by
  simp [rakotchSkewGauge_def, hs]

/-- On $(-\infty, 0]$, `PaperLib.Dynamics.rakotchSkewGauge α C η ζ` vanishes. -/
@[simp, grind =]
lemma rakotchSkewGauge_of_nonpos {α C η : ℝ} {ζ : ℝ → ℝ} {s : ℝ} (hs : s ≤ 0) :
    rakotchSkewGauge α C η ζ s = 0 := by
  simp [rakotchSkewGauge_def, not_lt.mpr hs]

/-- `PaperLib.Dynamics.rakotchSkewGauge α C η ζ` vanishes at $0$. -/
lemma rakotchSkewGauge_zero (α C η : ℝ) (ζ : ℝ → ℝ) :
    rakotchSkewGauge α C η ζ 0 = 0 :=
  rakotchSkewGauge_of_nonpos le_rfl

/-- Whenever $\alpha + \eta(C + 1) < 1$ and $\zeta$ is a Rakotch gauge,
`PaperLib.Dynamics.rakotchSkewGauge α C η ζ` is a Rakotch gauge. -/
theorem isRakotchGauge_rakotchSkewGauge {α C η : ℝ} {ζ : ℝ → ℝ}
    (hη_lt : α + η * (C + 1) < 1) (hζ : IsRakotchGauge ζ) :
    IsRakotchGauge (rakotchSkewGauge α C η ζ) := by
  have henv : IsRakotchGauge (rakotchEnvelope ζ) := isRakotchGauge_rakotchEnvelope hζ
  rw [isRakotchGauge_iff]
  refine ⟨fun s (hs : 0 ≤ s) ↦ ?_, fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [mem_Ici, rakotchSkewGauge_zero, le_rfl]
    · rw [mem_Ici, rakotchSkewGauge_of_pos hs_pos]
      exact mul_nonneg ((henv.div_nonneg hs_pos).trans (le_max_right _ _)) hs_pos.le
  · rw [rakotchSkewGauge_of_pos hs, mul_div_cancel_right₀ _ hs.ne']
    exact max_lt hη_lt (henv.div_lt_one hs)
  · have ht : 0 < t := hs.trans hst
    rw [rakotchSkewGauge_of_pos ht, mul_div_cancel_right₀ _ ht.ne',
      rakotchSkewGauge_of_pos hs, mul_div_cancel_right₀ _ hs.ne']
    exact max_le_max_left _ (henv.div_le_div hs hst.le)

/-- Underlying weighted-distance Rakotch contraction bound on $X \times Y$: for metric spaces
$X, Y$, $0 < \eta \le 1$, and a Rakotch gauge $\zeta$, if $L$ is $\alpha$-Lipschitz, $t \mapsto
F(t, x)$ is $C$-Lipschitz uniformly in $x$, and $x \mapsto F(t, x)$ is a $\zeta$-contraction
uniformly in $t$, then `weightedSkewDist η (L t, F t x) (L t', F t' x')` is bounded above by
`rakotchSkewGauge α C η ζ (weightedSkewDist η (t, x) (t', x'))`. -/
theorem weightedSkewDist_le_rakotchSkewGauge {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {α C η : ℝ} {ζ : ℝ → ℝ} {L : X → X} {F : X → Y → Y}
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hζ : IsRakotchGauge ζ)
    (hL : ∀ t t' : X, dist (L t) (L t') ≤ α * dist t t')
    (hF₁ : ∀ (t t' : X) (x : Y), dist (F t x) (F t' x) ≤ C * dist t t')
    (hF₂ : ∀ (t : X) (x x' : Y), dist (F t x) (F t x') ≤ ζ (dist x x'))
    (u v : X × Y) :
    weightedSkewDist η (L u.1, F u.1 u.2) (L v.1, F v.1 v.2) ≤
      rakotchSkewGauge α C η ζ (weightedSkewDist η u v) := by
  rcases eq_or_ne u v with rfl | huv
  · simp only [weightedSkewDist_self, rakotchSkewGauge_zero, le_rfl]
  · set dt := dist u.1 v.1
    set dx := dist u.2 v.2
    set dη := weightedSkewDist η u v
    set d₁ := dt + dx
    have hdt_nn : 0 ≤ dt := dist_nonneg
    have hdx_nn : 0 ≤ dx := dist_nonneg
    have hdη_eq : dη = dt + η * dx := rfl
    have hdη_pos : 0 < dη :=
      lt_of_le_of_ne (weightedSkewDist_nonneg hη_pos.le u v)
        (Ne.symm ((weightedSkewDist_eq_zero_iff hη_pos).not.mpr huv))
    have hdη_le_d₁ : dη ≤ d₁ := by
      have hmul : η * dx ≤ 1 * dx := mul_le_mul_of_nonneg_right hη_le hdx_nn
      linarith
    have hd₁_pos : 0 < d₁ := hdη_pos.trans_le hdη_le_d₁
    have hdx_le_d₁ : dx ≤ d₁ := by linarith
    have henv : IsRakotchGauge (rakotchEnvelope ζ) := isRakotchGauge_rakotchEnvelope hζ
    have hF_vert : dist (F v.1 u.2) (F v.1 v.2) ≤ rakotchEnvelope ζ dx :=
      (IsRakotchContractionWith.to_rakotchEnvelope ⟨hζ, hF₂ v.1⟩).dist_le u.2 v.2
    have hF_tri : dist (F u.1 u.2) (F v.1 v.2) ≤ C * dt + rakotchEnvelope ζ d₁ :=
      (dist_triangle (F u.1 u.2) (F v.1 u.2) (F v.1 v.2)).trans
        (add_le_add (hF₁ u.1 v.1 u.2) (hF_vert.trans (monotone_rakotchEnvelope hζ hdx_le_d₁)))
    set q₁ := rakotchEnvelope ζ d₁ / d₁
    have hq₁_lt : q₁ < 1 := henv.div_lt_one hd₁_pos
    have henv_d₁ : rakotchEnvelope ζ d₁ = q₁ * (dt + dx) :=
      (div_mul_cancel₀ (rakotchEnvelope ζ d₁) hd₁_pos.ne').symm
    have hηq₁_dt : η * q₁ * dt ≤ η * dt := by
      have hηdt : 0 ≤ η * dt := mul_nonneg hη_pos.le hdt_nn
      nlinarith
    have hstep₁ :
        weightedSkewDist η (L u.1, F u.1 u.2) (L v.1, F v.1 v.2) ≤
          (α + η * (C + 1)) * dt + q₁ * (η * dx) := by
      calc weightedSkewDist η (L u.1, F u.1 u.2) (L v.1, F v.1 v.2)
          ≤ α * dt + η * (C * dt + rakotchEnvelope ζ d₁) :=
            add_le_add (hL u.1 v.1) (mul_le_mul_of_nonneg_left hF_tri hη_pos.le)
        _ = (α + η * C) * dt + η * q₁ * dt + q₁ * (η * dx) := by
            rw [henv_d₁]
            ring
        _ ≤ (α + η * (C + 1)) * dt + q₁ * (η * dx) := by linarith
    set M₁ := max (α + η * (C + 1)) q₁
    have hstep₂ : (α + η * (C + 1)) * dt + q₁ * (η * dx) ≤ M₁ * dη := by
      have hm_left : (α + η * (C + 1)) * dt ≤ M₁ * dt :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hdt_nn
      have hm_right : q₁ * (η * dx) ≤ M₁ * (η * dx) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hη_pos.le hdx_nn)
      calc (α + η * (C + 1)) * dt + q₁ * (η * dx)
          ≤ M₁ * dt + M₁ * (η * dx) := add_le_add hm_left hm_right
        _ = M₁ * dη := by rw [hdη_eq]; ring
    have hslope_anti : q₁ ≤ rakotchEnvelope ζ dη / dη :=
      henv.div_le_div hdη_pos hdη_le_d₁
    rw [rakotchSkewGauge_of_pos hdη_pos]
    exact (hstep₁.trans hstep₂).trans
      (mul_le_mul_of_nonneg_right (max_le_max_left _ hslope_anti) hdη_pos.le)

/-- **Weighted Skew-Product Rakotch Contraction Theorem**: for metric spaces $X, Y$, weight
$0 < \eta \le 1$ satisfying $\alpha + \eta(C + 1) < 1$, and Rakotch gauge $\zeta$, if $L : X \to X$
is $\alpha$-Lipschitz, $t \mapsto F(t, x)$ is $C$-Lipschitz uniformly in $x$, and $x \mapsto
F(t, x)$ is a $\zeta$-contraction uniformly in $t$, then
`PaperLib.Dynamics.weightedSkewCoupling η L F` on `Dynamics.WeightedSkewProd X Y η` is a Rakotch
contraction with uniform gauge `PaperLib.Dynamics.rakotchSkewGauge α C η ζ` (depending only on
$(\alpha, C, \eta, \zeta)$). -/
theorem isRakotchContractionWith_weightedSkewCoupling {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {α C η : ℝ} [Fact (0 < η)] {ζ : ℝ → ℝ} {L : X → X} {F : X → Y → Y}
    (hη_le : η ≤ 1) (hη_lt : α + η * (C + 1) < 1) (hζ : IsRakotchGauge ζ)
    (hL : ∀ t t' : X, dist (L t) (L t') ≤ α * dist t t')
    (hF₁ : ∀ (t t' : X) (x : Y), dist (F t x) (F t' x) ≤ C * dist t t')
    (hF₂ : ∀ (t : X) (x x' : Y), dist (F t x) (F t x') ≤ ζ (dist x x')) :
    IsRakotchContractionWith (rakotchSkewGauge α C η ζ) (weightedSkewCoupling η L F) :=
  ⟨isRakotchGauge_rakotchSkewGauge hη_lt hζ, fun p q ↦
    weightedSkewDist_le_rakotchSkewGauge Fact.out hη_le hζ hL hF₁ hF₂ p.toProd q.toProd⟩

/-- Existential Rakotch contraction corollary for
`PaperLib.Dynamics.weightedSkewCoupling η L F`. -/
theorem isRakotchContraction_weightedSkewCoupling {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {α C η : ℝ} [Fact (0 < η)] {ζ : ℝ → ℝ} {L : X → X} {F : X → Y → Y}
    (hη_le : η ≤ 1) (hη_lt : α + η * (C + 1) < 1) (hζ : IsRakotchGauge ζ)
    (hL : ∀ t t' : X, dist (L t) (L t') ≤ α * dist t t')
    (hF₁ : ∀ (t t' : X) (x : Y), dist (F t x) (F t' x) ≤ C * dist t t')
    (hF₂ : ∀ (t : X) (x x' : Y), dist (F t x) (F t x') ≤ ζ (dist x x')) :
    IsRakotchContraction (weightedSkewCoupling η L F) :=
  (isRakotchContractionWith_weightedSkewCoupling hη_le hη_lt hζ hL hF₁ hF₂).isRakotchContraction

/-- Canonical-weight specialization of
`PaperLib.Dynamics.isRakotchContractionWith_weightedSkewCoupling` at
$\eta = \eta_{\mathrm{skew}}(\alpha, C) = \frac{1 - \alpha}{2(C + 1)}$ when $0 \le \alpha < 1$ and
$0 \le C$. -/
theorem isRakotchContractionWith_weightedSkewCoupling_rakotchSkewWeight {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {α C : ℝ} {ζ : ℝ → ℝ}
    {L : X → X} {F : X → Y → Y}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C) (hζ : IsRakotchGauge ζ)
    (hL : ∀ t t' : X, dist (L t) (L t') ≤ α * dist t t')
    (hF₁ : ∀ (t t' : X) (x : Y), dist (F t x) (F t' x) ≤ C * dist t t')
    (hF₂ : ∀ (t : X) (x x' : Y), dist (F t x) (F t x') ≤ ζ (dist x x')) :
    let _ : Fact (0 < rakotchSkewWeight α C) := fact_rakotchSkewWeight_pos hα1 hC
    IsRakotchContractionWith (rakotchSkewGauge α C (rakotchSkewWeight α C) ζ)
      (weightedSkewCoupling (rakotchSkewWeight α C) L F) :=
  let _inst : Fact (0 < rakotchSkewWeight α C) := fact_rakotchSkewWeight_pos hα1 hC
  isRakotchContractionWith_weightedSkewCoupling (rakotchSkewWeight_lt_one hα0 hC).le
    (add_mul_rakotchSkewWeight_lt_one hα1 hC) hζ hL hF₁ hF₂

/-- Family-level weighted skew-product Rakotch IFS theorem: an indexed family `(L i, F i)` sharing
$(\alpha, C, \zeta)$ with $0 < \eta \le 1$ and $\alpha + \eta(C + 1) < 1$ forms a Rakotch IFS on
`Dynamics.WeightedSkewProd X Y η`. -/
theorem isRakotchIFS_weightedSkewCoupling {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {α C η : ℝ} [Fact (0 < η)] {ζ : ℝ → ℝ} {L : ι → X → X} {F : ι → X → Y → Y}
    (hη_le : η ≤ 1) (hη_lt : α + η * (C + 1) < 1) (hζ : IsRakotchGauge ζ)
    (hL : ∀ i t t', dist (L i t) (L i t') ≤ α * dist t t')
    (hF₁ : ∀ i t t' x, dist (F i t x) (F i t' x) ≤ C * dist t t')
    (hF₂ : ∀ i t x x', dist (F i t x) (F i t x') ≤ ζ (dist x x')) :
    IsRakotchIFS (fun i ↦ weightedSkewCoupling η (L i) (F i)) :=
  fun i ↦
    (isRakotchContractionWith_weightedSkewCoupling hη_le hη_lt hζ
      (hL i) (hF₁ i) (hF₂ i)).isRakotchContraction

/-- Canonical-weight specialization of `PaperLib.Dynamics.isRakotchIFS_weightedSkewCoupling` at
$\eta = \eta_{\mathrm{skew}}(\alpha, C)$ when $0 \le \alpha < 1$ and $0 \le C$. -/
theorem isRakotchIFS_weightedSkewCoupling_rakotchSkewWeight {ι X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {α C : ℝ} {ζ : ℝ → ℝ}
    {L : ι → X → X} {F : ι → X → Y → Y}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C) (hζ : IsRakotchGauge ζ)
    (hL : ∀ i t t', dist (L i t) (L i t') ≤ α * dist t t')
    (hF₁ : ∀ i t t' x, dist (F i t x) (F i t' x) ≤ C * dist t t')
    (hF₂ : ∀ i t x x', dist (F i t x) (F i t x') ≤ ζ (dist x x')) :
    let _ : Fact (0 < rakotchSkewWeight α C) := fact_rakotchSkewWeight_pos hα1 hC
    IsRakotchIFS (fun i ↦ weightedSkewCoupling (rakotchSkewWeight α C) (L i) (F i)) :=
  let _inst : Fact (0 < rakotchSkewWeight α C) := fact_rakotchSkewWeight_pos hα1 hC
  isRakotchIFS_weightedSkewCoupling (rakotchSkewWeight_lt_one hα0 hC).le
    (add_mul_rakotchSkewWeight_lt_one hα1 hC) hζ hL hF₁ hF₂

/-- Direct-product skew-product Rakotch attractor theorem on $X \times Y$: for nonempty complete
metric spaces $X, Y$, finite nonempty $\iota$, $0 \le \alpha < 1$, $0 \le C$, and Rakotch gauge
$\zeta$, any skew-product family $\widetilde{w}_i(t, x) = (L_i(t), F_i(t, x))$ satisfying the
horizontal $\alpha$-Lipschitz, shear $C$-Lipschitz, and vertical $\zeta$-Rakotch bounds admits a
unique nonempty compact subset $K \subseteq X \times Y$ such that
$K = \bigcup_{i \in \iota} \widetilde{w}_i(K)$. -/
theorem existsUnique_attractor_set_skewProd {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] [Nonempty X] [Nonempty Y] [Finite ι] [Nonempty ι]
    {α C : ℝ} {ζ : ℝ → ℝ} {L : ι → X → X} {F : ι → X → Y → Y}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C) (hζ : IsRakotchGauge ζ)
    (hL : ∀ i t t', dist (L i t) (L i t') ≤ α * dist t t')
    (hF₁ : ∀ i t t' x, dist (F i t x) (F i t' x) ≤ C * dist t t')
    (hF₂ : ∀ i t x x', dist (F i t x) (F i t x') ≤ ζ (dist x x')) :
    ∃! K : Set (X × Y), K.Nonempty ∧ IsCompact K ∧
      K = ⋃ i : ι, (fun u : X × Y ↦ (L i u.1, F i u.1 u.2)) '' K := by
  let _inst : Fact (0 < rakotchSkewWeight α C) := fact_rakotchSkewWeight_pos hα1 hC
  have hw : IsRakotchIFS (fun i ↦ weightedSkewCoupling (rakotchSkewWeight α C) (L i) (F i)) :=
    isRakotchIFS_weightedSkewCoupling_rakotchSkewWeight hα0 hα1 hC hζ hL hF₁ hF₂
  exact existsUnique_attractor_set_of_homeomorph hw
    (WeightedSkewProd.homeomorphProd X Y (rakotchSkewWeight α C)) fun _ _ ↦ rfl

end WeightedSkewRakotch

section RakotchIFSWitnesses

open Set
open scoped NNReal

/-- Concrete two-branch nonlinear Rakotch IFS on $[0, 1]$ (`Set.Icc (0 : ℝ) 1`), with branch $0$
given by $w_0(t) = 1 / (1 + t)$ (`invOneAddIccMap`) and branch $1$ given by $w_1(t) = t / 2$. -/
@[expose]
noncomputable def nonlinearRakotchIccIFS : Fin 2 → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1
  | ⟨0, _⟩ => invOneAddIccMap
  | ⟨1, _⟩ => fun t ↦ ⟨(1 / 2 : ℝ) * (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

/-- Definitional equality for `PaperLib.Dynamics.nonlinearRakotchIccIFS`. -/
lemma nonlinearRakotchIccIFS_def :
    nonlinearRakotchIccIFS = fun
      | ⟨0, _⟩ => invOneAddIccMap
      | ⟨1, _⟩ => fun t ↦ ⟨(1 / 2 : ℝ) * (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ :=
  rfl

/-- Branch $0$ of `PaperLib.Dynamics.nonlinearRakotchIccIFS` is `invOneAddIccMap`. -/
@[simp, grind =]
lemma nonlinearRakotchIccIFS_zero :
    nonlinearRakotchIccIFS 0 = invOneAddIccMap :=
  rfl

/-- Underlying real evaluation of branch $1$ of `PaperLib.Dynamics.nonlinearRakotchIccIFS`. -/
@[simp, grind =]
lemma nonlinearRakotchIccIFS_one (t : Icc (0 : ℝ) 1) :
    (nonlinearRakotchIccIFS 1 t : ℝ) = (1 / 2 : ℝ) * (t : ℝ) :=
  rfl

/-- Positive separating witness: `PaperLib.Dynamics.nonlinearRakotchIccIFS` is a Rakotch IFS on
$[0, 1]$. -/
theorem isRakotchIFS_nonlinearRakotchIccIFS : IsRakotchIFS nonlinearRakotchIccIFS := by
  intro i
  fin_cases i
  · exact isRakotchContraction_invOneAddIccMap
  · refine (IsRakotchContractionWith.of_dist_le_mul (k := 1 / 2)
      (by norm_num) (by norm_num) fun x y ↦ ?_).isRakotchContraction
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |1 / 2 * (x : ℝ) - 1 / 2 * (y : ℝ)| ≤ 1 / 2 * |(x : ℝ) - (y : ℝ)|
    rw [← mul_sub, abs_mul]
    norm_num

/-- Negative hyperbolicity witness: for every factor $r \in \mathbb{R}_{\ge 0}$,
`PaperLib.Dynamics.nonlinearRakotchIccIFS` is not hyperbolic with contraction factor $r$. -/
theorem not_isHyperbolicIFSWith_nonlinearRakotchIccIFS (r : ℝ≥0) :
    ¬ IsHyperbolicIFSWith r nonlinearRakotchIccIFS :=
  fun hr ↦ not_contractingWith_invOneAddIccMap r (hr.contractingWith 0)

/-- Negative hyperbolicity witness: `PaperLib.Dynamics.nonlinearRakotchIccIFS` is a Rakotch IFS on
$[0, 1]$ that is not hyperbolic. -/
theorem not_isHyperbolicIFS_nonlinearRakotchIccIFS :
    ¬ IsHyperbolicIFS nonlinearRakotchIccIFS :=
  fun ⟨r, hr⟩ ↦ not_isHyperbolicIFSWith_nonlinearRakotchIccIFS r hr

/-- Concrete two-branch nonlinear weighted skew-product IFS on
`Dynamics.WeightedSkewProd ℝ ℝ (1 / 8)` at weight $\eta = \eta_{\mathrm{skew}}(1 / 2, 1) = 1 / 8$,
with $L_i(t) = t / 2 + i / 2$ and $F_i(t, x) = t + 1 / (1 + \max(x, 0))$. -/
@[expose]
noncomputable def nonlinearSkewRakotchIFS (i : Fin 2) :
    WeightedSkewProd ℝ ℝ (1 / 8) → WeightedSkewProd ℝ ℝ (1 / 8) :=
  weightedSkewCoupling (1 / 8)
    (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (i : ℝ) / 2)
    (fun (t x : ℝ) ↦ t + clampedInvOneAdd x)

/-- Definitional equality for `PaperLib.Dynamics.nonlinearSkewRakotchIFS`. -/
lemma nonlinearSkewRakotchIFS_def (i : Fin 2) :
    nonlinearSkewRakotchIFS i =
      weightedSkewCoupling (1 / 8)
        (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (i : ℝ) / 2)
        (fun (t x : ℝ) ↦ t + clampedInvOneAdd x) :=
  rfl

/-- Underlying pair evaluation of `PaperLib.Dynamics.nonlinearSkewRakotchIFS`. -/
@[simp, grind =]
lemma toProd_nonlinearSkewRakotchIFS (i : Fin 2) (p : WeightedSkewProd ℝ ℝ (1 / 8)) :
    (nonlinearSkewRakotchIFS i p).toProd =
      ((1 / 2 : ℝ) * p.toProd.1 + (i : ℝ) / 2, p.toProd.1 + clampedInvOneAdd p.toProd.2) :=
  rfl

/-- Positive skew-product witness: `PaperLib.Dynamics.nonlinearSkewRakotchIFS` is a Rakotch IFS on
`Dynamics.WeightedSkewProd ℝ ℝ (1 / 8)`. -/
theorem isRakotchIFS_nonlinearSkewRakotchIFS : IsRakotchIFS nonlinearSkewRakotchIFS := by
  refine isRakotchIFS_weightedSkewCoupling (α := 1 / 2) (C := 1) (η := 1 / 8)
    (ζ := fun s ↦ s / (1 + s)) (by norm_num) (by norm_num) isRakotchGauge_div_one_add
    (fun i t t' ↦ ?_) (fun _ t t' x ↦ ?_) (fun _ t x x' ↦ ?_)
  · rw [Real.dist_eq, Real.dist_eq]
    have hsub : (1 / 2 : ℝ) * t + (i : ℝ) / 2 - ((1 / 2 : ℝ) * t' + (i : ℝ) / 2) =
        (1 / 2 : ℝ) * (t - t') := by ring
    rw [hsub, abs_mul]
    norm_num
  · rw [dist_add_right]
    linarith [dist_nonneg (x := t) (y := t')]
  · rw [dist_add_left]
    exact isRakotchContractionWith_clampedInvOneAdd.dist_le x x'

/-- Negative hyperbolicity witness on `Dynamics.WeightedSkewProd ℝ ℝ (1 / 8)`:
`PaperLib.Dynamics.nonlinearSkewRakotchIFS` is not hyperbolic. -/
theorem not_isHyperbolicIFS_nonlinearSkewRakotchIFS :
    ¬ IsHyperbolicIFS nonlinearSkewRakotchIFS := by
  rintro ⟨r, hr⟩
  refine not_contractingWith_clampedInvOneAdd r
    ⟨hr.lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  let u : WeightedSkewProd ℝ ℝ (1 / 8) := WeightedSkewProd.ofProd (0, x)
  let v : WeightedSkewProd ℝ ℝ (1 / 8) := WeightedSkewProd.ofProd (0, y)
  have hle := hr.dist_le_mul 0 u v
  simp only [u, v, WeightedSkewProd.dist_eq, toProd_nonlinearSkewRakotchIFS, weightedSkewDist_apply,
    CharP.cast_eq_zero, zero_div, mul_zero, add_zero, zero_add, dist_self] at hle
  linarith

/-- Negative witness: `Dynamics.identityIFS` ($u_i(x) = x$) on $\mathbb{R}$ is not a Rakotch IFS. -/
theorem not_isRakotchIFS_identityIFS : ¬ IsRakotchIFS identityIFS :=
  fun hw ↦ not_isRakotchContraction_id (hw 0)

end RakotchIFSWitnesses

end Dynamics

end PaperLib
