/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Geometry.Metric.ConicalBicombing.Basic
public import Mathlib.Analysis.Convex.Uniform

/-!
# Uniformly Convex Hyperbolic Spaces and Quadratic CAT(0) Moduli

This module develops the metric geometry of uniformly convex $W$-hyperbolic spaces in the sense of
Kohlenbach via reversible conical geodesic bicombings:

- Equivalence between Kohlenbach's four $W$-hyperbolic axioms `(W1)`–`(W4)`
  (`PaperLib.UniformHyperbolic.IsWHyperbolicMap`) and reversible conical geodesic bicombings
  (`PaperLib.UniformHyperbolic.IsReversible`), together with canonical reversibility results on
  real seminormed spaces, Busemann spaces, and $\mathrm{CAT}(0)$ spaces, and equivalence of
  geodesic convexity with `(Metric.ConicalBicombing.ofCATZeroSpace X).IsConvex`.
- Takahashi strict convexity (`PaperLib.UniformHyperbolic.IsStrictlyConvex`) and Goebel--Reich /
  Kohlenbach moduli of uniform convexity (`PaperLib.UniformHyperbolic.IsUniformConvexWith`,
  `PaperLib.UniformHyperbolic.IsUniformConvex`).
- Deduction of strict convexity from uniform convexity, exact equivalence between midpoint uniform
  convexity and general-weight $\lambda \in [0, 1]$ uniform convexity under reversibility, and the
  quadratic $\lambda (1 - \lambda)$ contraction inequality.
- Explicit quadratic modulus $\eta_{\mathrm{CAT}}(r, \varepsilon) = \varepsilon^2 / 8$ for
  $\mathrm{CAT}(0)$ metric spaces (`PaperLib.UniformHyperbolic.catZeroModulus`), scale-free moduli
  on uniformly convex real normed spaces, and $r$-antitone infimum regularization
  (`PaperLib.UniformHyperbolic.infModulus`) when bounded away from zero on $(0, r]$.

## Main definitions

* `PaperLib.UniformHyperbolic.IsWHyperbolicMap`, `PaperLib.UniformHyperbolic.IsReversible`,
  `PaperLib.UniformHyperbolic.ofWHyperbolicMap`: Kohlenbach's $W$-hyperbolic axioms and reversible
  conical geodesic bicombings.
* `PaperLib.UniformHyperbolic.IsStrictlyConvex`, `PaperLib.UniformHyperbolic.IsUniformConvexWith`,
  `PaperLib.UniformHyperbolic.IsUniformConvex`, `PaperLib.UniformHyperbolic.uniformConvexScale`:
  Takahashi strict convexity, uniform convexity with an explicit modulus, and general-weight
  scaling.
* `PaperLib.UniformHyperbolic.catZeroModulus`, `PaperLib.UniformHyperbolic.catZeroReducedModulus`,
  `PaperLib.UniformHyperbolic.infModulus`: quadratic $\mathrm{CAT}(0)$ modulus and $r$-antitone
  infimum regularization.

## Main results

* `PaperLib.UniformHyperbolic.isWHyperbolicMap_iff_exists_reversible`,
  `PaperLib.UniformHyperbolic.isReversible_ofNormedSpace`,
  `PaperLib.UniformHyperbolic.isReversible_ofBusemannSpace`,
  `PaperLib.UniformHyperbolic.isReversible_ofCATZeroSpace`,
  `PaperLib.UniformHyperbolic.isGeodesicallyConvex_iff_isConvex_ofCATZeroSpace`.
* `PaperLib.UniformHyperbolic.IsUniformConvexWith.isStrictlyConvex`,
  `PaperLib.UniformHyperbolic.isUniformConvexWith_iff_forall_Icc`,
  `PaperLib.UniformHyperbolic.IsUniformConvexWith.dist_apply_le_one_sub_two_mul`.
* `PaperLib.UniformHyperbolic.isUniformConvexWith_ofCATZeroSpace`,
  `PaperLib.UniformHyperbolic.exists_isUniformConvexWith_ofNormedSpace`,
  `PaperLib.UniformHyperbolic.isUniformConvexWith_infModulus`.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, `doi:10.1007/978-3-540-77533-1`.
* U. Kohlenbach and L. Leuștean, *Mann iterates of directionally nonexpansive mappings in
  hyperbolic spaces*, Abstract and Applied Analysis **2003** (2003), no. 8, 449–477,
  `doi:10.1155/S1085337503212021`.
* W. Takahashi, *A convexity in metric space and nonexpansive mappings. I*, Kodai Math. Sem. Rep.
  **22** (1970), 142–149, `doi:10.2996/kmj/1138846111`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics, vol. 28, Cambridge University Press, 1990, `doi:10.1017/CBO9780511526152`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften, vol. 319, Springer, 1999, `doi:10.1007/978-3-662-12494-9`.
-/

public section
noncomputable section

open Filter Metric Set
open Metric (ConicalBicombing)
open scoped Topology NNReal

namespace PaperLib.UniformHyperbolic

/-! ### 1. Kohlenbach $W$-Hyperbolic Maps and Reversible Conical Bicombings -/

section WHyperbolic

variable {X : Type*} [PseudoMetricSpace X]

/-- A ternary convexity operation `W : X → X → ℝ → X` satisfies Kohlenbach's four $W$-hyperbolic
axioms `(W1)`–`(W4)` on `[0, 1]`. -/
@[expose] def IsWHyperbolicMap (W : X → X → ℝ → X) : Prop :=
  (∀ x y z : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    dist z (W x y t) ≤ (1 - t) * dist z x + t * dist z y) ∧
  (∀ x y : X, ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (W x y s) (W x y t) = |s - t| * dist x y) ∧
  (∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → W x y t = W y x (1 - t)) ∧
  (∀ x y z w : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    dist (W x z t) (W y w t) ≤ (1 - t) * dist x y + t * dist z w)

/-- Definitional unfolding of `PaperLib.UniformHyperbolic.IsWHyperbolicMap`. -/
theorem isWHyperbolicMap_def (W : X → X → ℝ → X) :
    IsWHyperbolicMap W =
      ((∀ x y z : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist z (W x y t) ≤ (1 - t) * dist z x + t * dist z y) ∧
      (∀ x y : X, ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        dist (W x y s) (W x y t) = |s - t| * dist x y) ∧
      (∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → W x y t = W y x (1 - t)) ∧
      (∀ x y z w : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist (W x z t) (W y w t) ≤ (1 - t) * dist x y + t * dist z w)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsWHyperbolicMap`. -/
@[grind =]
theorem isWHyperbolicMap_iff {W : X → X → ℝ → X} :
    IsWHyperbolicMap W ↔
      (∀ x y z : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist z (W x y t) ≤ (1 - t) * dist z x + t * dist z y) ∧
      (∀ x y : X, ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        dist (W x y s) (W x y t) = |s - t| * dist x y) ∧
      (∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → W x y t = W y x (1 - t)) ∧
      (∀ x y z w : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist (W x z t) (W y w t) ≤ (1 - t) * dist x y + t * dist z w) :=
  Iff.rfl

end WHyperbolic

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- A conical geodesic bicombing `σ` is *reversible* (satisfies Kohlenbach's axiom `(W3)`) if
`σ x y t = σ y x (1 - t)` for all `x, y ∈ X` and `t ∈ [0, 1]`. -/
@[expose] def IsReversible (σ : ConicalBicombing X) : Prop :=
  ∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t = σ y x (1 - t)

/-- Definitional equality for `PaperLib.UniformHyperbolic.IsReversible`. -/
theorem isReversible_def (σ : ConicalBicombing X) :
    IsReversible σ = (∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t = σ y x (1 - t)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsReversible`. -/
@[grind =]
theorem isReversible_iff {σ : ConicalBicombing X} :
    IsReversible σ ↔ ∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t = σ y x (1 - t) :=
  Iff.rfl

/-- Symmetry of midpoints `σ x y (1 / 2) = σ y x (1 / 2)` for a reversible conical bicombing. -/
theorem IsReversible.midpoint_comm {σ : ConicalBicombing X} (hrev : IsReversible σ) (x y : X) :
    σ x y (1 / 2) = σ y x (1 / 2) := by
  have h := hrev x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h
  exact h

/-- Axiom `(W1)` for any conical geodesic bicombing:
`dist z (σ x y t) ≤ (1 - t) * dist z x + t * dist z y` for all `t ∈ [0, 1]`. -/
theorem dist_le_convex_comb (σ : ConicalBicombing X) (z x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (σ x y t) ≤ (1 - t) * dist z x + t * dist z y := by
  have hzz : dist z (σ z z t) = 0 := by simpa using σ.dist_source_apply z z ht
  have hc := σ.dist_conical (x := z) (y := z) (x' := x) (y' := y) ht
  linarith [dist_triangle z (σ z z t) (σ x y t)]

/-- Symmetric form of `(W1)`:
`dist (σ x y t) z ≤ (1 - t) * dist x z + t * dist y z` for all `t ∈ [0, 1]`. -/
theorem dist_apply_le_convex_comb (σ : ConicalBicombing X) (x y z : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x y t) z ≤ (1 - t) * dist x z + t * dist y z := by
  simpa only [dist_comm] using dist_le_convex_comb σ z x y ht

/-- Symmetric target-distance formula `dist y (σ x y t) = (1 - t) * dist x y` for `t ∈ [0, 1]`. -/
theorem dist_target_apply (σ : ConicalBicombing X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist y (σ x y t) = (1 - t) * dist x y := by
  rw [dist_comm, σ.dist_apply_target x y ht]

/-- Every reversible conical geodesic bicombing satisfies Kohlenbach's axioms `(W1)`–`(W4)`. -/
theorem IsReversible.isWHyperbolicMap {σ : ConicalBicombing X} (hrev : IsReversible σ) :
    IsWHyperbolicMap σ :=
  ⟨fun x y z _ ht ↦ dist_le_convex_comb σ z x y ht,
   fun _ _ _ _ hs ht ↦ σ.dist_apply_eq hs ht,
   hrev,
   fun _ _ _ _ _ ht ↦ σ.dist_conical ht⟩

end PseudoMetric

section MetricEquiv

variable {X : Type*} [MetricSpace X]

/-- Construct a `ConicalBicombing X` from any map `W : X → X → ℝ → X` satisfying
`IsWHyperbolicMap`. -/
@[expose] def ofWHyperbolicMap (W : X → X → ℝ → X) (hW : IsWHyperbolicMap W) :
    ConicalBicombing X where
  toFun := W
  apply_zero' x y := by
    have h0 := hW.1 x y x (left_mem_Icc.2 zero_le_one)
    simp only [sub_zero, one_mul, dist_self, zero_mul, add_zero] at h0
    exact (dist_le_zero.1 h0).symm
  apply_one' x y := by
    have h1 := hW.1 x y y (right_mem_Icc.2 zero_le_one)
    simp only [sub_self, zero_mul, one_mul, dist_self, add_zero] at h1
    exact (dist_le_zero.1 h1).symm
  dist_apply_eq' hs ht := hW.2.1 _ _ hs ht
  dist_conical' ht := hW.2.2.2 _ _ _ _ ht

/-- Evaluation of `ofWHyperbolicMap` coincides with `W`. -/
@[simp, grind =]
theorem ofWHyperbolicMap_apply (W : X → X → ℝ → X) (hW : IsWHyperbolicMap W) (x y : X) (t : ℝ) :
    ofWHyperbolicMap W hW x y t = W x y t :=
  rfl

/-- The conical bicombing constructed from a $W$-hyperbolic map is reversible. -/
theorem isReversible_ofWHyperbolicMap (W : X → X → ℝ → X) (hW : IsWHyperbolicMap W) :
    IsReversible (ofWHyperbolicMap W hW) :=
  hW.2.2.1

end MetricEquiv

/-- On a metric space, a ternary map `W : X → X → ℝ → X` satisfies Kohlenbach's axioms `(W1)`–`(W4)`
if and only if it is the underlying map of a reversible conical geodesic bicombing. -/
theorem isWHyperbolicMap_iff_exists_reversible {X : Type*} [MetricSpace X]
    {W : X → X → ℝ → X} :
    IsWHyperbolicMap W ↔ ∃ σ : ConicalBicombing X, IsReversible σ ∧ (σ : X → X → ℝ → X) = W :=
  ⟨fun hW ↦ ⟨ofWHyperbolicMap W hW, isReversible_ofWHyperbolicMap W hW, rfl⟩,
   by rintro ⟨σ, hrev, rfl⟩; exact hrev.isWHyperbolicMap⟩

section CanonicalModels

private lemma isGeodesicSegment_one_sub {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ y x) :
    TauCeti.IsGeodesicSegment (fun t ↦ γ (1 - t)) x y := by
  refine ⟨by simpa using hγ.target, by simpa using hγ.source, fun s hs t ht ↦ ?_⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  rw [hγ.dist_eq (1 - s) hs' (1 - t) ht', dist_comm y x]
  congr 1
  rw [← abs_neg]
  ring_nf

/-- The affine conical bicombing on any real seminormed space is reversible. -/
theorem isReversible_ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsReversible (ConicalBicombing.ofNormedSpace E) := by
  intro x y t _
  simp only [ConicalBicombing.ofNormedSpace_apply]
  module

/-- The canonical conical bicombing on any Busemann space is reversible. -/
theorem isReversible_ofBusemannSpace (X : Type*) [MetricSpace X] [IsBusemannSpace X] :
    IsReversible (ConicalBicombing.ofBusemannSpace X) := by
  intro x y t ht
  have hxy := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec
  have hyx := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose_spec
  exact hxy.eqOn_of_isBusemannSpace (isGeodesicSegment_one_sub hyx) ht

/-- The canonical conical bicombing on any $\mathrm{CAT}(0)$ metric space is reversible. -/
theorem isReversible_ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    IsReversible (ConicalBicombing.ofCATZeroSpace X) := by
  intro x y t ht
  simp only [ConicalBicombing.ofCATZeroSpace_apply]
  have hseg := isGeodesicSegment_one_sub (TauCeti.isGeodesicSegment_catZeroGeodesic y x)
  exact (hseg.eq_catZeroGeodesic ht).symm

end CanonicalModels

/-- On a $\mathrm{CAT}(0)$ metric space, geodesic convexity `Metric.IsGeodesicallyConvex` coincides
with convexity `(ConicalBicombing.ofCATZeroSpace X).IsConvex` along the canonical geodesic
bicombing. -/
theorem isGeodesicallyConvex_iff_isConvex_ofCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} :
    IsGeodesicallyConvex C ↔ (ConicalBicombing.ofCATZeroSpace X).IsConvex C := by
  rw [isGeodesicallyConvex_iff, ConicalBicombing.isConvex_iff]
  refine ⟨fun hC x hx y hy t ht ↦ hC (TauCeti.isGeodesicSegment_catZeroGeodesic x y) hx hy t ht,
    fun hC γ x y hγ hx hy t ht ↦ ?_⟩
  rw [hγ.eq_catZeroGeodesic ht]
  exact hC hx hy ht

/-- On any real seminormed additive group, subset nonexpansiveness `IsNonexpansiveOn C T` is
equivalent to `LipschitzOnWith 1 T C`. -/
theorem isNonexpansiveOn_iff_lipschitzOnWith_one {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {T : E → E} :
    IsNonexpansiveOn C T ↔ LipschitzOnWith 1 T C := by
  rw [isNonexpansiveOn_iff, lipschitzOnWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]

/-! ### 2. Strict Convexity and Uniform Convexity of Conical Bicombings -/

section UniformConvexity

variable {X : Type*} [MetricSpace X]

/-- Takahashi strict convexity of `(X, d, σ)`: for every `x, y ∈ X` and `t ∈ [0, 1]`, `σ x y t` is
the unique point `z ∈ X` with `dist z x = t * dist x y` and `dist z y = (1 - t) * dist x y`. -/
@[expose] def IsStrictlyConvex (σ : ConicalBicombing X) : Prop :=
  ∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ∀ z : X,
    dist z x = t * dist x y → dist z y = (1 - t) * dist x y → z = σ x y t

/-- Definitional equality for `PaperLib.UniformHyperbolic.IsStrictlyConvex`. -/
theorem isStrictlyConvex_def (σ : ConicalBicombing X) :
    IsStrictlyConvex σ =
      (∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ∀ z : X,
        dist z x = t * dist x y → dist z y = (1 - t) * dist x y → z = σ x y t) :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsStrictlyConvex`. -/
@[grind =]
theorem isStrictlyConvex_iff {σ : ConicalBicombing X} :
    IsStrictlyConvex σ ↔
      ∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ∀ z : X,
        dist z x = t * dist x y → dist z y = (1 - t) * dist x y → z = σ x y t :=
  Iff.rfl

/-- Equivalence of `IsStrictlyConvex σ` with Takahashi's `∃! z` formulation. -/
theorem isStrictlyConvex_iff_existsUnique {σ : ConicalBicombing X} :
    IsStrictlyConvex σ ↔
      ∀ x y : X, ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        ∃! z : X, dist z x = t * dist x y ∧ dist z y = (1 - t) * dist x y := by
  refine ⟨fun hSC x y t ht ↦ ⟨σ x y t, ?_, fun z hz ↦ hSC x y ht z hz.1 hz.2⟩,
    fun hEU x y t ht z hzx hzy ↦ ?_⟩
  · dsimp only
    rw [dist_comm (σ x y t) x]
    exact ⟨σ.dist_source_apply x y ht, σ.dist_apply_target x y ht⟩
  · obtain ⟨w, _, huniq⟩ := hEU x y ht
    have hσ : dist (σ x y t) x = t * dist x y ∧ dist (σ x y t) y = (1 - t) * dist x y := by
      rw [dist_comm (σ x y t) x]
      exact ⟨σ.dist_source_apply x y ht, σ.dist_apply_target x y ht⟩
    exact (huniq z ⟨hzx, hzy⟩).trans (huniq (σ x y t) hσ).symm

/-- In a strictly convex bicombing, the initial half of `[x, y]` reparametrizes via the midpoint:
`σ x y t = σ x (σ x y (1 / 2)) (2 * t)` for all `t ∈ [0, 1 / 2]`. -/
theorem IsStrictlyConvex.apply_eq_midpoint_left {σ : ConicalBicombing X}
    (hSC : IsStrictlyConvex σ) (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    σ x y t = σ x (σ x y (1 / 2)) (2 * t) := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxm : dist x (σ x y (1 / 2)) = (1 / 2) * dist x y := σ.dist_source_apply x y hhalf
  refine hSC x (σ x y (1 / 2)) h2t (σ x y t) ?_ ?_
  · rw [dist_comm, σ.dist_source_apply x y ht1, hxm]
    ring
  · rw [σ.dist_apply_eq ht1 hhalf, abs_of_nonpos (by linarith [ht.2]), hxm]
    ring

/-- Goebel--Reich / Kohlenbach uniform convexity of `(X, d, σ)` with explicit modulus
`η : ℝ → ℝ → ℝ`: for all `r > 0` and `ε ∈ (0, 2]`, `η r ε ∈ (0, 1]` and whenever `dist x a ≤ r`,
`dist y a ≤ r`, and `ε * r ≤ dist x y`, one has `dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r`. -/
@[expose] def IsUniformConvexWith (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
    η r ε ∈ Ioc (0 : ℝ) 1 ∧
      ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
        dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r

/-- Definitional equality for `PaperLib.UniformHyperbolic.IsUniformConvexWith`. -/
theorem isUniformConvexWith_def (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) :
    IsUniformConvexWith σ η =
      (∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
        η r ε ∈ Ioc (0 : ℝ) 1 ∧
          ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
            dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r) :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsUniformConvexWith`. -/
@[grind =]
theorem isUniformConvexWith_iff {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ} :
    IsUniformConvexWith σ η ↔
      ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
        η r ε ∈ Ioc (0 : ℝ) 1 ∧
          ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
            dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r :=
  Iff.rfl

/-- A conical geodesic bicombing `σ` is *uniformly convex* if it admits a modulus of uniform
convexity. -/
@[expose] def IsUniformConvex (σ : ConicalBicombing X) : Prop :=
  ∃ η : ℝ → ℝ → ℝ, IsUniformConvexWith σ η

/-- Definitional equality for `PaperLib.UniformHyperbolic.IsUniformConvex`. -/
theorem isUniformConvex_def (σ : ConicalBicombing X) :
    IsUniformConvex σ = ∃ η : ℝ → ℝ → ℝ, IsUniformConvexWith σ η :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsUniformConvex`. -/
@[grind =]
theorem isUniformConvex_iff {σ : ConicalBicombing X} :
    IsUniformConvex σ ↔ ∃ η : ℝ → ℝ → ℝ, IsUniformConvexWith σ η :=
  Iff.rfl

/-- Every uniformly convex conical bicombing with modulus `η` is uniformly convex. -/
theorem IsUniformConvexWith.isUniformConvex {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : IsUniformConvexWith σ η) : IsUniformConvex σ :=
  ⟨η, hη⟩

/-- Every uniformly convex conical geodesic bicombing is strictly convex. -/
theorem IsUniformConvexWith.isStrictlyConvex {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : IsUniformConvexWith σ η) : IsStrictlyConvex σ := by
  intro x y t ht z hzx hzy
  set w := σ x y t
  have hwx : dist w x = t * dist x y := by rw [dist_comm]; exact σ.dist_source_apply x y ht
  have hwy : dist w y = (1 - t) * dist x y := σ.dist_apply_target x y ht
  by_contra hzw
  have hd_zw : 0 < dist z w := dist_pos.2 hzw
  have hxy_pos : 0 < dist x y := by
    by_contra hle
    have h0 : dist x y = 0 := le_antisymm (not_lt.1 hle) dist_nonneg
    rw [h0, mul_zero] at hzx hwx
    have hzx0 : z = x := dist_le_zero.1 hzx.le
    have hwx0 : w = x := dist_le_zero.1 hwx.le
    exact hzw (hzx0.trans hwx0.symm)
  have ht0 : 0 < t := by
    by_contra hle
    have ht_eq : t = 0 := le_antisymm (not_lt.1 hle) ht.1
    rw [ht_eq, zero_mul] at hzx hwx
    exact hzw ((dist_le_zero.1 hzx.le).trans (dist_le_zero.1 hwx.le).symm)
  have ht1 : t < 1 := by
    by_contra hge
    have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.1 hge)
    rw [ht_eq, sub_self, zero_mul] at hzy hwy
    exact hzw ((dist_le_zero.1 hzy.le).trans (dist_le_zero.1 hwy.le).symm)
  set r₁ : ℝ := t * dist x y
  set r₂ : ℝ := (1 - t) * dist x y
  have hr₁ : 0 < r₁ := mul_pos ht0 hxy_pos
  have hr₂ : 0 < r₂ := mul_pos (sub_pos.2 ht1) hxy_pos
  have hε₁ : dist z w / r₁ ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos hd_zw hr₁, (div_le_iff₀ hr₁).2 (by linarith [dist_triangle z x w, dist_comm x w])⟩
  have hε₂ : dist z w / r₂ ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos hd_zw hr₂, (div_le_iff₀ hr₂).2 (by linarith [dist_triangle z y w, dist_comm y w])⟩
  have huc₁ := hη hr₁ hε₁
  have huc₂ := hη hr₂ hε₂
  have hm₁ : dist (σ z w (1 / 2)) x ≤ (1 - η r₁ (dist z w / r₁)) * r₁ :=
    huc₁.2 hzx.le hwx.le (by rw [div_mul_cancel₀ _ hr₁.ne'])
  have hm₂ : dist (σ z w (1 / 2)) y ≤ (1 - η r₂ (dist z w / r₂)) * r₂ :=
    huc₂.2 hzy.le hwy.le (by rw [div_mul_cancel₀ _ hr₂.ne'])
  have hη₁_pos : 0 < η r₁ (dist z w / r₁) * r₁ := mul_pos huc₁.1.1 hr₁
  have hη₂_pos : 0 < η r₂ (dist z w / r₂) * r₂ := mul_pos huc₂.1.1 hr₂
  have htri : dist x y ≤ dist (σ z w (1 / 2)) x + dist (σ z w (1 / 2)) y := by
    simpa only [dist_comm x] using dist_triangle x (σ z w (1 / 2)) y
  linarith [show r₁ + r₂ = dist x y by dsimp [r₁, r₂]; ring]

/-- Every uniformly convex conical geodesic bicombing is strictly convex. -/
theorem IsUniformConvex.isStrictlyConvex {σ : ConicalBicombing X} (h : IsUniformConvex σ) :
    IsStrictlyConvex σ :=
  let ⟨_, hη⟩ := h
  hη.isStrictlyConvex

/-- Weight-dependent uniform-convexity factor
`uniformConvexScale η r ε t = if t ≤ 1 / 2 then 2 * t * η r ε else 2 * (1 - t) * η r ε`. -/
def uniformConvexScale (η : ℝ → ℝ → ℝ) (r ε t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * t * η r ε else 2 * (1 - t) * η r ε

/-- Definitional equality for `PaperLib.UniformHyperbolic.uniformConvexScale`. -/
theorem uniformConvexScale_def (η : ℝ → ℝ → ℝ) (r ε t : ℝ) :
    uniformConvexScale η r ε t =
      if t ≤ 1 / 2 then 2 * t * η r ε else 2 * (1 - t) * η r ε := by
  rw [uniformConvexScale]

/-- Evaluation of `uniformConvexScale` for `t ≤ 1 / 2`. -/
theorem uniformConvexScale_of_le_half (η : ℝ → ℝ → ℝ) (r ε : ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    uniformConvexScale η r ε t = 2 * t * η r ε := by
  rw [uniformConvexScale_def, ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- Evaluation of `uniformConvexScale` for `1 / 2 < t`. -/
theorem uniformConvexScale_of_gt_half (η : ℝ → ℝ → ℝ) (r ε : ℝ) {t : ℝ} (ht : 1 / 2 < t) :
    uniformConvexScale η r ε t = 2 * (1 - t) * η r ε := by
  rw [uniformConvexScale_def, ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 ht))]

/-- Closed-form expression `uniformConvexScale η r ε t = 2 * min t (1 - t) * η r ε`. -/
theorem uniformConvexScale_eq_two_mul_min (η : ℝ → ℝ → ℝ) (r ε t : ℝ) :
    uniformConvexScale η r ε t = 2 * min t (1 - t) * η r ε := by
  rw [uniformConvexScale_def]
  split_ifs with ht
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

/-- Equivalence of midpoint uniform convexity and general-weight `t ∈ [0, 1]` uniform convexity for
any reversible conical geodesic bicombing. -/
theorem isUniformConvexWith_iff_forall_Icc {σ : ConicalBicombing X} (hrev : IsReversible σ)
    {η : ℝ → ℝ → ℝ} :
    IsUniformConvexWith σ η ↔
      ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
        η r ε ∈ Ioc (0 : ℝ) 1 ∧
          ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ∀ ⦃a x y : X⦄,
            dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
              dist (σ x y t) a ≤ (1 - uniformConvexScale η r ε t) * r := by
  refine ⟨fun hη r ε hr hε ↦ ⟨(hη hr hε).1, fun t ht a x y hxa hya hxy ↦ ?_⟩,
    fun hall r ε hr hε ↦ ⟨(hall hr hε).1, fun a x y hxa hya hxy ↦ ?_⟩⟩
  · have hSC := hη.isStrictlyConvex
    by_cases hth : t ≤ 1 / 2
    · rw [uniformConvexScale_of_le_half η r ε hth,
        hSC.apply_eq_midpoint_left x y ⟨ht.1, hth⟩]
      have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [hth]⟩
      have hmid := (hη hr hε).2 hxa hya hxy
      calc
        dist (σ x (σ x y (1 / 2)) (2 * t)) a
          ≤ (1 - 2 * t) * dist x a + (2 * t) * dist (σ x y (1 / 2)) a :=
            dist_apply_le_convex_comb σ x (σ x y (1 / 2)) a h2t
        _ ≤ (1 - 2 * t) * r + (2 * t) * ((1 - η r ε) * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hxa (by linarith))
              (mul_le_mul_of_nonneg_left hmid (by linarith [ht.1]))
        _ = (1 - 2 * t * η r ε) * r := by ring
    · have hgt : 1 / 2 < t := not_le.1 hth
      rw [uniformConvexScale_of_gt_half η r ε hgt, hrev x y ht]
      have hs : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
      have h2s : 2 * (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [hSC.apply_eq_midpoint_left y x hs]
      have hmid : dist (σ y x (1 / 2)) a ≤ (1 - η r ε) * r :=
        (hη hr hε).2 hya hxa (by rwa [dist_comm y x])
      calc
        dist (σ y (σ y x (1 / 2)) (2 * (1 - t))) a
          ≤ (1 - 2 * (1 - t)) * dist y a + (2 * (1 - t)) * dist (σ y x (1 / 2)) a :=
            dist_apply_le_convex_comb σ y (σ y x (1 / 2)) a h2s
        _ ≤ (1 - 2 * (1 - t)) * r + (2 * (1 - t)) * ((1 - η r ε) * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hya (by linarith))
              (mul_le_mul_of_nonneg_left hmid (by linarith [hs.1]))
        _ = (1 - 2 * (1 - t) * η r ε) * r := by ring
  · have h := (hall hr hε).2 (t := 1 / 2) ⟨by norm_num, by norm_num⟩ hxa hya hxy
    rw [uniformConvexScale_of_le_half η r ε le_rfl] at h
    simpa using h

/-- Groetsch quadratic-weight uniform-convexity inequality: in a reversible uniformly convex
bicombing with modulus `η`, for all `r > 0`, `ε ∈ (0, 2]`, `t ∈ [0, 1]`, and `a, x, y ∈ X` with
`dist x a ≤ r`, `dist y a ≤ r`, and `ε * r ≤ dist x y`, one has
`dist (σ x y t) a ≤ (1 - 2 * t * (1 - t) * η r ε) * r`. -/
theorem IsUniformConvexWith.dist_apply_le_one_sub_two_mul {σ : ConicalBicombing X}
    (hrev : IsReversible σ) {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η) {r ε t : ℝ}
    (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1) {a x y : X}
    (hxa : dist x a ≤ r) (hya : dist y a ≤ r) (hxy : ε * r ≤ dist x y) :
    dist (σ x y t) a ≤ (1 - 2 * t * (1 - t) * η r ε) * r := by
  have h1 := ((isUniformConvexWith_iff_forall_Icc hrev).1 hη hr hε).2 ht hxa hya hxy
  have hη_pos : 0 < η r ε := (hη hr hε).1.1
  have hmin : t * (1 - t) ≤ min t (1 - t) := by
    refine le_min ?_ ?_
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
  rw [uniformConvexScale_eq_two_mul_min] at h1
  have hmul : 2 * (t * (1 - t)) * η r ε ≤ 2 * min t (1 - t) * η r ε := by
    have h2 := mul_le_mul_of_nonneg_right hmin hη_pos.le
    linarith
  have hmul_r := mul_le_mul_of_nonneg_right hmul hr.le
  linarith

end UniformConvexity

/-! ### 3. Quadratic $\mathrm{CAT}(0)$ Modulus, Normed Models, and Infimum Regularization -/

/-- Canonical quadratic modulus of uniform convexity `catZeroModulus r ε = ε ^ 2 / 8` for
$\mathrm{CAT}(0)$ spaces. -/
def catZeroModulus : ℝ → ℝ → ℝ := fun _ ε ↦ ε ^ 2 / 8

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroModulus`. -/
theorem catZeroModulus_def (r ε : ℝ) :
    catZeroModulus r ε = ε ^ 2 / 8 := by
  rw [catZeroModulus]

/-- Reduced linear factor `catZeroReducedModulus r ε = ε / 8` satisfying
`catZeroModulus r ε = ε * catZeroReducedModulus r ε`. -/
def catZeroReducedModulus : ℝ → ℝ → ℝ := fun _ ε ↦ ε / 8

/-- Definitional equality for `PaperLib.UniformHyperbolic.catZeroReducedModulus`. -/
theorem catZeroReducedModulus_def (r ε : ℝ) :
    catZeroReducedModulus r ε = ε / 8 := by
  rw [catZeroReducedModulus]

/-- Factorization `catZeroModulus r ε = ε * catZeroReducedModulus r ε`. -/
theorem catZeroModulus_eq_mul_reduced (r ε : ℝ) :
    catZeroModulus r ε = ε * catZeroReducedModulus r ε := by
  rw [catZeroModulus_def, catZeroReducedModulus_def]
  ring

/-- `catZeroModulus` is antitone (constant) in `r` for every fixed `ε`. -/
theorem antitone_catZeroModulus (ε : ℝ) :
    Antitone (fun r ↦ catZeroModulus r ε) :=
  fun _ _ _ ↦ le_rfl

/-- `catZeroReducedModulus` is monotone in `ε` for every fixed `r`. -/
theorem monotone_catZeroReducedModulus (r : ℝ) :
    Monotone (catZeroReducedModulus r) :=
  fun _ _ h ↦ by rw [catZeroReducedModulus_def, catZeroReducedModulus_def]; linarith

/-- Every $\mathrm{CAT}(0)$ metric space is uniformly convex with quadratic modulus
`catZeroModulus r ε = ε ^ 2 / 8`. -/
theorem isUniformConvexWith_ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    IsUniformConvexWith (ConicalBicombing.ofCATZeroSpace X) catZeroModulus := by
  intro r ε hr hε
  refine ⟨⟨by rw [catZeroModulus_def]; positivity [hε.1],
    by rw [catZeroModulus_def]; nlinarith [hε.1, hε.2]⟩, fun a x y hxa hya hxy ↦ ?_⟩
  rw [ConicalBicombing.ofCATZeroSpace_apply, catZeroModulus_def]
  set m := TauCeti.catZeroGeodesic x y (1 / 2)
  have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic x y
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxm : dist x m = dist x y / 2 := by
    have h1 := hseg.dist_source_apply hhalf
    dsimp [m]; linarith
  have hmy : dist m y = dist x y / 2 := by
    have h2 := hseg.dist_apply_target hhalf
    dsimp [m]; linarith
  have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hxm hmy a
  rw [dist_comm a m, dist_comm a x, dist_comm a y] at hcn
  have hxa_sq : dist x a ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hxa 2
  have hya_sq : dist y a ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hya 2
  have hxy_sq : (ε * r) ^ 2 ≤ dist x y ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hε.1.le hr.le) hxy 2
  have hsq : dist m a ^ 2 ≤ ((1 - ε ^ 2 / 8) * r) ^ 2 := by
    nlinarith [sq_nonneg (ε ^ 2 * r)]
  have hrhs_nn : 0 ≤ (1 - ε ^ 2 / 8) * r :=
    mul_nonneg (by nlinarith [hε.1, hε.2]) hr.le
  nlinarith [hsq, hrhs_nn, dist_nonneg (x := m) (y := a)]

/-- Every uniformly convex real normed vector space admits a radius-independent (hence $r$-antitone)
modulus of uniform convexity for its affine conical bicombing `ofNormedSpace E`. -/
theorem exists_isUniformConvexWith_ofNormedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    ∃ η : ℝ → ℝ → ℝ,
      IsUniformConvexWith (ConicalBicombing.ofNormedSpace E) η ∧
        ∀ ε : ℝ, Antitone (fun r ↦ η r ε) := by
  classical
  let η₀ : ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then
      min 1 ((exists_forall_closed_ball_dist_add_le_two_sub E hε).choose / 2)
    else 1
  refine ⟨fun _ ε ↦ η₀ ε, fun r ε hr hε ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩
  dsimp only [η₀]
  split_ifs with h0
  swap
  · exact absurd hε.1 h0
  set δ := (exists_forall_closed_ball_dist_add_le_two_sub E hε.1).choose
  have hδ_spec := (exists_forall_closed_ball_dist_add_le_two_sub E hε.1).choose_spec
  have hδ_pos : 0 < δ := hδ_spec.1
  refine ⟨⟨lt_min zero_lt_one (half_pos hδ_pos), min_le_left 1 (δ / 2)⟩,
    fun a x y hxa hya hxy ↦ ?_⟩
  set u : E := r⁻¹ • (x - a)
  set v : E := r⁻¹ • (y - a)
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr).2 (by linarith)
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr).2 (by linarith)
  have huv : ε ≤ ‖u - v‖ := by
    have hsub : u - v = r⁻¹ • (x - y) := by dsimp [u, v]; rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]
    exact (le_inv_mul_iff₀ hr).2 (by rwa [mul_comm])
  have hsum : ‖u + v‖ ≤ 2 - δ := hδ_spec.2 hu hv huv
  have hmid_eq : ConicalBicombing.ofNormedSpace E x y (1 / 2) - a = (r / 2) • (u + v) := by
    rw [ConicalBicombing.ofNormedSpace_apply]
    dsimp [u, v]
    rw [← smul_add, smul_smul, show (r / 2) * r⁻¹ = (1 / 2 : ℝ) by field_simp [hr.ne']]
    module
  rw [dist_eq_norm, hmid_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hle : min 1 (δ / 2) ≤ δ / 2 := min_le_right 1 (δ / 2)
  nlinarith

/-- Infimum regularization `infModulus η r ε = sInf ((fun s ↦ η s ε) '' Ioc 0 r)` over `(0, r]`. -/
noncomputable def infModulus (η : ℝ → ℝ → ℝ) (r ε : ℝ) : ℝ :=
  sInf ((fun s ↦ η s ε) '' Ioc 0 r)

/-- Definitional equality for `PaperLib.UniformHyperbolic.infModulus`. -/
theorem infModulus_def (η : ℝ → ℝ → ℝ) (r ε : ℝ) :
    infModulus η r ε = sInf ((fun s ↦ η s ε) '' Ioc 0 r) := by
  rw [infModulus]

/-- For any modulus of uniform convexity `η`, `infModulus η · ε` is antitone on `(0, ∞)`. -/
theorem antitoneOn_infModulus {X : Type*} [MetricSpace X] {σ : ConicalBicombing X}
    {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 2) :
    AntitoneOn (fun r ↦ infModulus η r ε) (Ioi 0) := by
  intro r₁ hr₁ r₂ _ hle
  dsimp only
  rw [infModulus_def, infModulus_def]
  have hbdd : BddBelow ((fun s ↦ η s ε) '' Ioc 0 r₂) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hη hs.1 hε).1.1.le⟩
  have hne : ((fun s ↦ η s ε) '' Ioc 0 r₁).Nonempty :=
    ⟨η r₁ ε, r₁, ⟨hr₁, le_rfl⟩, rfl⟩
  exact csInf_le_csInf hbdd hne (image_mono (Ioc_subset_Ioc_right hle))

/-- Whenever `infModulus η r ε > 0` for all `r > 0` and `ε ∈ (0, 2]`, `infModulus η` is a valid
modulus of uniform convexity for `σ`. -/
theorem isUniformConvexWith_infModulus {X : Type*} [MetricSpace X] {σ : ConicalBicombing X}
    {η : ℝ → ℝ → ℝ} (hη : IsUniformConvexWith σ η)
    (hpos : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → 0 < infModulus η r ε) :
    IsUniformConvexWith σ (infModulus η) := by
  intro r ε hr hε
  have hbdd : BddBelow ((fun s ↦ η s ε) '' Ioc 0 r) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hη hs.1 hε).1.1.le⟩
  have hle_self : infModulus η r ε ≤ η r ε :=
    csInf_le hbdd ⟨r, ⟨hr, le_rfl⟩, rfl⟩
  refine ⟨⟨hpos hr hε, hle_self.trans (hη hr hε).1.2⟩, fun a x y hxa hya hxy ↦ ?_⟩
  exact ((hη hr hε).2 hxa hya hxy).trans (by nlinarith)

end PaperLib.UniformHyperbolic

end
