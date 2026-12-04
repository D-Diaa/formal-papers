/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Kohlenbach Hyperbolic Spaces and Uniform Convexity

This module defines hyperbolic metric spaces in the sense of Kohlenbach (2005) — pseudometric and
metric spaces equipped with a convex combination mapping $W : X \times X \times [0, 1] \to X$
satisfying axioms (W1)--(W4) — together with $W$-convex subsets, equivalence with reversible
conical geodesic bicombings, canonical models on real normed spaces, Busemann spaces, and
$\mathrm{CAT}(0)$ spaces, and uniform convexity in the sense of Leuştean (2007), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.KohlenbachHyperbolic`: structure encoding a Kohlenbach convexity mapping
  $W : X \times X \times [0, 1] \to X$ satisfying (W1)--(W4).
- `Metric.KohlenbachHyperbolic.IsConvex`, `Metric.KohlenbachHyperbolic.restrict`: $W$-convex
  subsets and induced Kohlenbach hyperbolic structures on $W$-convex subsets.
- `Metric.KohlenbachHyperbolic.toConicalBicombing`,
  `Metric.KohlenbachHyperbolic.ofReversibleConicalBicombing`: equivalence between Kohlenbach
  hyperbolic structures and reversible conical geodesic bicombings.
- `Metric.KohlenbachHyperbolic.ofNormedSpace`, `Metric.KohlenbachHyperbolic.ofBusemannSpace`,
  `Metric.KohlenbachHyperbolic.ofCATZeroSpace`: canonical Kohlenbach hyperbolic structures on real
  normed spaces, Busemann spaces, and $\mathrm{CAT}(0)$ spaces.
- `Metric.KohlenbachHyperbolic.IsUniformlyConvex`,
  `Metric.KohlenbachHyperbolic.UniformConvexityModulus`: uniform convexity and explicit moduli of
  uniform convexity on Kohlenbach hyperbolic spaces.

## Main results

- `Metric.KohlenbachHyperbolic.apply_one`, `Metric.KohlenbachHyperbolic.apply_zero`,
  `Metric.KohlenbachHyperbolic.apply_self`: endpoint and idempotency laws in a metric space.
- `Metric.KohlenbachHyperbolic.isConvex_iff_toConicalBicombing`,
  `Metric.KohlenbachHyperbolic.convex_iff_isConvex_ofNormedSpace`: convexity equivalences with
  conical bicombings and normed-space real convexity.
- `Metric.KohlenbachHyperbolic.UniformConvexityModulus.isUniformlyConvex`,
  `Metric.KohlenbachHyperbolic.isUniformlyConvex_ofInnerProductSpace`: uniform convexity from a
  modulus and explicit modulus on real inner product spaces.

## References

- U. Kohlenbach, *Some logical metatheorems with applications in functional analysis*,
  Trans. Amer. Math. Soc. **357** (2005).
- L. Leuştean, *A quadratic rate of asymptotic regularity for CAT(0)-spaces*,
  J. Math. Anal. Appl. **325** (2007), 386--399.
-/

public section
noncomputable section

open Set
open scoped Topology

namespace Metric

/-! ### 1. Kohlenbach Hyperbolic Spaces -/

/-- A *Kohlenbach hyperbolic structure* on a pseudometric space `X` (Kohlenbach, *Trans. Amer.
Math. Soc.* 357 (2005), p. 384) is a convexity mapping `W : X → X → ℝ → X` satisfying:
- (W1) `dist u (W x y α) ≤ α * dist u x + (1 - α) * dist u y`;
- (W2) `dist (W x y α) (W x y β) = |α - β| * dist x y`;
- (W3) `W x y α = W y x (1 - α)`;
- (W4) `dist (W x z α) (W y w α) ≤ α * dist x y + (1 - α) * dist z w`
for all `u, x, y, z, w ∈ X` and `α, β ∈ [0, 1]`. -/
structure KohlenbachHyperbolic (X : Type*) [PseudoMetricSpace X] where
  /-- The convexity combination map `(x, y, α) ↦ W x y α`. -/
  toFun : X → X → ℝ → X
  /-- Distance convexity from a third point (W1). -/
  dist_self_apply' : ∀ {u x y : X} {α : ℝ}, α ∈ Icc (0 : ℝ) 1 →
    dist u (toFun x y α) ≤ α * dist u x + (1 - α) * dist u y
  /-- Constant-speed segment parameterization property (W2). -/
  dist_apply_eq' : ∀ {x y : X} {α β : ℝ}, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
    dist (toFun x y α) (toFun x y β) = |α - β| * dist x y
  /-- Symmetry / reversibility of convex combinations (W3). -/
  symm' : ∀ (x y : X) {α : ℝ}, α ∈ Icc (0 : ℝ) 1 → toFun x y α = toFun y x (1 - α)
  /-- Four-point conical distance convexity inequality (W4). -/
  dist_conical' : ∀ {x y z w : X} {α : ℝ}, α ∈ Icc (0 : ℝ) 1 →
    dist (toFun x z α) (toFun y w α) ≤ α * dist x y + (1 - α) * dist z w

namespace KohlenbachHyperbolic

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- Interpret a `KohlenbachHyperbolic X` directly as its underlying map `X → X → ℝ → X`. -/
instance instDFunLike : DFunLike (KohlenbachHyperbolic X) X (fun _ ↦ X → ℝ → X) where
  coe := KohlenbachHyperbolic.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {W₁ W₂ : KohlenbachHyperbolic X} (h : ∀ x y α, W₁ x y α = W₂ x y α) :
    W₁ = W₂ := DFunLike.ext _ _ fun x ↦ funext₂ (h x)

@[simp] theorem coe_mk (f : X → X → ℝ → X) (h1 h2 h3 h4) :
    ((⟨f, h1, h2, h3, h4⟩ : KohlenbachHyperbolic X) : X → X → ℝ → X) = f := rfl

/-- Axiom (W1): `dist u (W x y α) ≤ α * dist u x + (1 - α) * dist u y` for `α ∈ [0, 1]`. -/
theorem dist_self_apply (W : KohlenbachHyperbolic X) {u x y : X} {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    dist u (W x y α) ≤ α * dist u x + (1 - α) * dist u y := W.dist_self_apply' hα

/-- Axiom (W2): `dist (W x y α) (W x y β) = |α - β| * dist x y` for `α, β ∈ [0, 1]`. -/
theorem dist_apply_eq (W : KohlenbachHyperbolic X) {x y : X} {α β : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    dist (W x y α) (W x y β) = |α - β| * dist x y := W.dist_apply_eq' hα hβ

/-- Axiom (W3): `W x y α = W y x (1 - α)` for `α ∈ [0, 1]`. -/
theorem symm (W : KohlenbachHyperbolic X) (x y : X) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    W x y α = W y x (1 - α) := W.symm' x y hα

/-- Axiom (W4): `dist (W x z α) (W y w α) ≤ α * dist x y + (1 - α) * dist z w` for `α ∈ [0, 1]`. -/
theorem dist_conical (W : KohlenbachHyperbolic X) {x y z w : X} {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    dist (W x z α) (W y w α) ≤ α * dist x y + (1 - α) * dist z w := W.dist_conical' hα

/-- A subset `S ⊆ X` is *`W`-convex* if `W x y α ∈ S` whenever `x, y ∈ S` and `α ∈ [0, 1]`. -/
@[expose] def IsConvex (W : KohlenbachHyperbolic X) (S : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) 1 → W x y α ∈ S

/-- Definitional equality unfolding `W.IsConvex S`. -/
theorem isConvex_def (W : KohlenbachHyperbolic X) (S : Set X) :
    W.IsConvex S = (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) 1 → W x y α ∈ S) := rfl

/-- Characterization of `W`-convexity for a subset `S ⊆ X`. -/
@[grind =] theorem isConvex_iff (W : KohlenbachHyperbolic X) {S : Set X} :
    W.IsConvex S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) 1 → W x y α ∈ S :=
  Iff.rfl

/-- The empty set is `W`-convex. -/
theorem isConvex_empty (W : KohlenbachHyperbolic X) : W.IsConvex ∅ := fun _ hx ↦ hx.elim

/-- The ambient space `Set.univ` is `W`-convex. -/
theorem isConvex_univ (W : KohlenbachHyperbolic X) : W.IsConvex univ := fun _ _ _ _ _ _ ↦ trivial

/-- The intersection of two `W`-convex subsets is `W`-convex. -/
theorem IsConvex.inter (W : KohlenbachHyperbolic X) {S₁ S₂ : Set X}
    (h₁ : W.IsConvex S₁) (h₂ : W.IsConvex S₂) : W.IsConvex (S₁ ∩ S₂) :=
  fun _ hx _ hy _ hα ↦ ⟨h₁ hx.1 hy.1 hα, h₂ hx.2 hy.2 hα⟩

/-- Every closed ball `Metric.closedBall p r` is `W`-convex. -/
theorem isConvex_closedBall (W : KohlenbachHyperbolic X) (p : X) (r : ℝ) :
    W.IsConvex (closedBall p r) := by
  intro x hx y hy α hα
  rw [mem_closedBall, dist_comm] at hx hy ⊢
  calc
    dist p (W x y α) ≤ α * dist p x + (1 - α) * dist p y := W.dist_self_apply hα
    _ ≤ α * r + (1 - α) * r := add_le_add
        (mul_le_mul_of_nonneg_left hx hα.1)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hα.2))
    _ = r := by ring

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]

/-- Endpoint identity `W x y 1 = x` in a metric space. -/
@[simp, grind =] theorem apply_one (W : KohlenbachHyperbolic X) (x y : X) : W x y 1 = x := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : dist x (W x y 1) ≤ 0 := by
    have := W.dist_self_apply (u := x) (x := x) (y := y) h1
    simpa using this
  exact dist_eq_zero.1 (le_antisymm hd dist_nonneg) |>.symm

/-- Endpoint identity `W x y 0 = y` in a metric space. -/
@[simp, grind =] theorem apply_zero (W : KohlenbachHyperbolic X) (x y : X) : W x y 0 = y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [W.symm x y h0, sub_zero, W.apply_one]

/-- Idempotency `W x x α = x` for `α ∈ [0, 1]` in a metric space. -/
theorem apply_self (W : KohlenbachHyperbolic X) (x : X) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    W x x α = x := by
  have hd : dist x (W x x α) ≤ 0 := by
    have := W.dist_self_apply (u := x) (x := x) (y := x) hα
    simpa using this
  exact dist_eq_zero.1 (le_antisymm hd dist_nonneg) |>.symm

/-- The reversible conical geodesic bicombing `(x, y, t) ↦ W y x t` associated with a Kohlenbach
hyperbolic structure. -/
@[expose] def toConicalBicombing (W : KohlenbachHyperbolic X) : ConicalBicombing X where
  toFun x y t := W y x t
  apply_zero' x y := W.apply_zero y x
  apply_one' x y := W.apply_one y x
  dist_apply_eq' {x y s t} hs ht := by
    rw [W.dist_apply_eq hs ht, dist_comm y x]
  dist_conical' {x y x' y' t} ht := by
    calc
      dist (W y x t) (W y' x' t) ≤ t * dist y y' + (1 - t) * dist x x' := W.dist_conical ht
      _ = (1 - t) * dist x x' + t * dist y y' := add_comm _ _

/-- Evaluation formula for `W.toConicalBicombing`. -/
@[simp, grind =] theorem toConicalBicombing_apply (W : KohlenbachHyperbolic X)
    (x y : X) (t : ℝ) : W.toConicalBicombing x y t = W y x t := rfl

/-- Construct a Kohlenbach hyperbolic structure `W x y α = σ y x α` from a reversible conical
geodesic bicombing `σ`. -/
@[expose] def ofReversibleConicalBicombing (σ : ConicalBicombing X)
    (hrev : ∀ (x y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → σ x y t = σ y x (1 - t)) :
    KohlenbachHyperbolic X where
  toFun x y α := σ y x α
  dist_self_apply' {u x y α} hα := by
    calc
      dist u (σ y x α) = dist (σ u u α) (σ y x α) := by rw [σ.apply_self u hα]
      _ ≤ (1 - α) * dist u y + α * dist u x := σ.dist_conical hα
      _ = α * dist u x + (1 - α) * dist u y := add_comm _ _
  dist_apply_eq' {x y α β} hα hβ := by
    rw [σ.dist_apply_eq hα hβ, dist_comm y x]
  symm' x y {α} hα := hrev y x hα
  dist_conical' {x y z w α} hα := by
    calc
      dist (σ z x α) (σ w y α) ≤ (1 - α) * dist z w + α * dist x y := σ.dist_conical hα
      _ = α * dist x y + (1 - α) * dist z w := add_comm _ _

/-- Evaluation formula for `ofReversibleConicalBicombing`. -/
@[simp, grind =] theorem ofReversibleConicalBicombing_apply (σ : ConicalBicombing X)
    (hrev : ∀ (x y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → σ x y t = σ y x (1 - t))
    (x y : X) (α : ℝ) :
    ofReversibleConicalBicombing σ hrev x y α = σ y x α := rfl

/-- A subset `S ⊆ X` is `W`-convex if and only if it is convex with respect to
`W.toConicalBicombing`. -/
theorem isConvex_iff_toConicalBicombing (W : KohlenbachHyperbolic X) {S : Set X} :
    W.IsConvex S ↔ W.toConicalBicombing.IsConvex S := by
  refine ⟨fun hS x hx y hy t ht ↦ hS hy hx ht, fun hS x hx y hy α hα ↦ hS hy hx hα⟩

/-- Restrict a Kohlenbach hyperbolic structure `W` to a `W`-convex subset `K ⊆ X`. -/
@[expose] def restrict (W : KohlenbachHyperbolic X) {K : Set X} (hK : W.IsConvex K) :
    KohlenbachHyperbolic K where
  toFun x y α :=
    if hα : α ∈ Icc (0 : ℝ) 1 then ⟨W x.1 y.1 α, hK x.2 y.2 hα⟩ else x
  dist_self_apply' {u x y α} hα := by
    simp only [hα, ↓reduceDIte, Subtype.dist_eq]
    exact W.dist_self_apply hα
  dist_apply_eq' {x y α β} hα hβ := by
    simp only [hα, hβ, ↓reduceDIte, Subtype.dist_eq]
    exact W.dist_apply_eq hα hβ
  symm' x y {α} hα := by
    have h1α : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hα.2, sub_le_self 1 hα.1⟩
    simp only [hα, h1α, ↓reduceDIte, Subtype.mk.injEq]
    exact W.symm x.1 y.1 hα
  dist_conical' {x y z w α} hα := by
    simp only [hα, ↓reduceDIte, Subtype.dist_eq]
    exact W.dist_conical hα

end Metric

/-! ### 2. Canonical Kohlenbach Hyperbolic Models -/

section Models

/-- The canonical affine Kohlenbach hyperbolic structure `(x, y, α) ↦ α • x + (1 - α) • y` on a
real normed space. -/
@[expose] def ofNormedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    KohlenbachHyperbolic E where
  toFun x y α := α • x + (1 - α) • y
  dist_self_apply' {u x y α} hα := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show u - (α • x + (1 - α) • y) = α • (u - x) + (1 - α) • (u - y) by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.1, Real.norm_of_nonneg (sub_nonneg.2 hα.2)]
  dist_apply_eq' {x y α β} _ _ := by
    rw [dist_eq_norm, dist_eq_norm,
      show (α • x + (1 - α) • y) - (β • x + (1 - β) • y) = (α - β) • (x - y) by module,
      norm_smul, Real.norm_eq_abs]
  symm' x y {α} _ := by
    rw [sub_sub_cancel, add_comm]
  dist_conical' {x y z w α} hα := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (α • x + (1 - α) • z) - (α • y + (1 - α) • w) =
        α • (x - y) + (1 - α) • (z - w) by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.1, Real.norm_of_nonneg (sub_nonneg.2 hα.2)]

/-- Evaluation formula for `ofNormedSpace E`. -/
@[simp, grind =] theorem ofNormedSpace_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (α : ℝ) : ofNormedSpace E x y α = α • x + (1 - α) • y := rfl

/-- On a real normed space, `Convex ℝ S` coincides with `(ofNormedSpace E).IsConvex S`. -/
theorem convex_iff_isConvex_ofNormedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} : Convex ℝ S ↔ (ofNormedSpace E).IsConvex S := by
  refine ⟨fun hS x hx y hy α hα ↦ hS hx hy hα.1 (sub_nonneg.2 hα.2) (add_sub_cancel α 1), ?_⟩
  intro hS x hx y hy a b ha hb hab
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rw [show b = 1 - a by linarith]; exact hS hx hy ha_mem

private theorem reverse_isGeodesicSegment {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (fun t ↦ γ (1 - t)) y x where
  source := by simpa using hγ.target
  target := by simpa using hγ.source
  dist_eq s hs t ht := by
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    rw [hγ.dist_eq (1 - s) hs' (1 - t) ht', dist_comm x y,
      show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]

/-- The canonical Kohlenbach hyperbolic structure on a Busemann space `X`, given by its unique
constant-speed minimizing geodesic segments. -/
@[expose] def ofBusemannSpace (X : Type*) [MetricSpace X] [IsBusemannSpace X] :
    KohlenbachHyperbolic X where
  toFun x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose
  dist_self_apply' {u x y α} hα := by
    have hu : TauCeti.IsGeodesicSegment (fun _ : ℝ ↦ u) u u :=
      ⟨rfl, rfl, fun s _ t _ ↦ by simp⟩
    have hyx := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose_spec
    calc
      dist u ((TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose α)
        ≤ (1 - α) * dist u y + α * dist u x := hu.dist_le_convex_comb hyx hα
      _ = α * dist u x + (1 - α) * dist u y := add_comm _ _
  dist_apply_eq' {x y α β} hα hβ := by
    have hyx := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose_spec
    rw [hyx.dist_eq α hα β hβ, dist_comm y x]
  symm' x y {α} hα := by
    have hxy := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec
    have hyx := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose_spec
    exact hyx.eqOn_of_isBusemannSpace (reverse_isGeodesicSegment hxy) hα
  dist_conical' {x y z w α} hα := by
    have hzx := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x).choose_spec
    have hwy := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w y).choose_spec
    calc
      dist ((TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x).choose α)
          ((TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w y).choose α)
        ≤ (1 - α) * dist z w + α * dist x y := hzx.dist_le_convex_comb hwy hα
      _ = α * dist x y + (1 - α) * dist z w := add_comm _ _

/-- The canonical Kohlenbach hyperbolic structure on a $\mathrm{CAT}(0)$ metric space `X`. -/
@[expose] def ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    KohlenbachHyperbolic X :=
  @ofBusemannSpace X _ TauCeti.IsCATZeroSpace.toIsBusemannSpace

end Models

/-! ### 3. Uniform Convexity in Kohlenbach Hyperbolic Spaces -/

section UniformConvexity
variable {X : Type*} [PseudoMetricSpace X]

/-- A Kohlenbach hyperbolic space `(X, d, W)` is *uniformly convex* (Leuştean, *J. Math. Anal.
Appl.* 325 (2007), 386--399) if for every `r > 0` and `ε ∈ (0, 2]`, there exists `δ ∈ (0, 1]` such
that `dist (W x y (1 / 2)) u ≤ (1 - δ) * r` whenever `dist x u ≤ r`, `dist y u ≤ r`, and
`r * ε ≤ dist x y`. -/
@[expose] def IsUniformlyConvex (W : KohlenbachHyperbolic X) : Prop :=
  ∀ {r ε : ℝ}, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (u x y : X),
      dist x u ≤ r → dist y u ≤ r → r * ε ≤ dist x y → dist (W x y (1 / 2)) u ≤ (1 - δ) * r

/-- Definitional equality unfolding `W.IsUniformlyConvex`. -/
theorem isUniformlyConvex_def (W : KohlenbachHyperbolic X) :
    W.IsUniformlyConvex =
      (∀ {r ε : ℝ}, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
        ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (u x y : X),
          dist x u ≤ r → dist y u ≤ r → r * ε ≤ dist x y → dist (W x y (1 / 2)) u ≤ (1 - δ) * r) :=
  rfl

/-- Characterization of uniform convexity for a Kohlenbach hyperbolic structure `W`. -/
theorem isUniformlyConvex_iff (W : KohlenbachHyperbolic X) :
    W.IsUniformlyConvex ↔
      ∀ {r ε : ℝ}, 0 < r → ε ∈ Ioc (0 : ℝ) 2 →
        ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (u x y : X),
          dist x u ≤ r → dist y u ≤ r → r * ε ≤ dist x y → dist (W x y (1 / 2)) u ≤ (1 - δ) * r :=
  Iff.rfl

/-- An explicit *modulus of uniform convexity* `η : (0, ∞) × (0, 2] → (0, 1]` for a Kohlenbach
hyperbolic space `(X, d, W)` (Kohlenbach 2005, p. 384). -/
structure UniformConvexityModulus (W : KohlenbachHyperbolic X) where
  /-- The modulus map `(r, ε) ↦ η r ε`. -/
  toFun : ℝ → ℝ → ℝ
  /-- Positivity and upper bound `η r ε ∈ (0, 1]` on `(0, ∞) × (0, 2]`. -/
  mem_Ioc' : ∀ {r ε : ℝ}, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → toFun r ε ∈ Ioc (0 : ℝ) 1
  /-- Midpoint contraction inequality `dist (W x y (1 / 2)) u ≤ (1 - η r ε) * r`. -/
  dist_midpoint_le' : ∀ {r ε : ℝ}, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → ∀ (u x y : X),
    dist x u ≤ r → dist y u ≤ r → r * ε ≤ dist x y →
      dist (W x y (1 / 2)) u ≤ (1 - toFun r ε) * r

/-- A Kohlenbach hyperbolic space admitting a modulus of uniform convexity is uniformly convex. -/
theorem UniformConvexityModulus.isUniformlyConvex {W : KohlenbachHyperbolic X}
    (η : UniformConvexityModulus W) : W.IsUniformlyConvex :=
  fun hr hε ↦ ⟨η.toFun _ _, η.mem_Ioc' hr hε, η.dist_midpoint_le' hr hε⟩

/-- Every real inner product space is uniformly convex as a Kohlenbach hyperbolic space, with
modulus `η r ε = 1 - Real.sqrt (1 - ε ^ 2 / 4)`. -/
theorem isUniformlyConvex_ofInnerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (ofNormedSpace E).IsUniformlyConvex := by
  intro r ε hr hε
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 2 := hε.2
  have h_sub_nonneg : 0 ≤ 1 - ε ^ 2 / 4 := by nlinarith
  have h_sub_lt_one : 1 - ε ^ 2 / 4 < 1 := by nlinarith [sq_pos_of_pos hε_pos]
  let δ : ℝ := 1 - Real.sqrt (1 - ε ^ 2 / 4)
  refine ⟨δ, ⟨?_, ?_⟩, ?_⟩
  · have hsqrt_lt : Real.sqrt (1 - ε ^ 2 / 4) < 1 :=
      (Real.sqrt_lt_sqrt h_sub_nonneg h_sub_lt_one).trans_eq Real.sqrt_one
    linarith
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - ε ^ 2 / 4) := Real.sqrt_nonneg _
    linarith
  · intro u x y hxu hyu hxy
    rw [ofNormedSpace_apply]
    rw [dist_eq_norm] at hxu hyu hxy ⊢
    have hmid : (1 / 2 : ℝ) • x + (1 - (1 / 2 : ℝ)) • y - u =
        (1 / 2 : ℝ) • ((x - u) + (y - u)) := by module
    rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hpar : ‖(x - u) + (y - u)‖ ^ 2 + ‖(x - u) - (y - u)‖ ^ 2 =
        2 * (‖x - u‖ ^ 2 + ‖y - u‖ ^ 2) := parallelogram_law_with_norm ℝ (x - u) (y - u)
    rw [sub_sub_sub_cancel_right x y u] at hpar
    have hxu2 : ‖x - u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x - u)]
    have hyu2 : ‖y - u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (y - u)]
    have hxy2 : (r * ε) ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y), mul_pos hr hε_pos]
    have hsum_sq : ‖(x - u) + (y - u)‖ ^ 2 ≤ 4 * (1 - ε ^ 2 / 4) * r ^ 2 := by linarith
    have hsum_le : ‖(x - u) + (y - u)‖ ≤ 2 * Real.sqrt (1 - ε ^ 2 / 4) * r := by
      have hrhs_nonneg : 0 ≤ 2 * Real.sqrt (1 - ε ^ 2 / 4) * r := by positivity
      have hsq : ‖(x - u) + (y - u)‖ ^ 2 ≤ (2 * Real.sqrt (1 - ε ^ 2 / 4) * r) ^ 2 := by
        calc
          ‖(x - u) + (y - u)‖ ^ 2 ≤ 4 * (1 - ε ^ 2 / 4) * r ^ 2 := hsum_sq
          _ = 4 * (Real.sqrt (1 - ε ^ 2 / 4)) ^ 2 * r ^ 2 := by
              rw [Real.sq_sqrt h_sub_nonneg]
          _ = (2 * Real.sqrt (1 - ε ^ 2 / 4) * r) ^ 2 := by ring
      nlinarith [norm_nonneg ((x - u) + (y - u))]
    have h1δ : 1 - δ = Real.sqrt (1 - ε ^ 2 / 4) := sub_sub_cancel 1 _
    rw [h1δ]
    linarith

end UniformConvexity

end KohlenbachHyperbolic

end Metric
