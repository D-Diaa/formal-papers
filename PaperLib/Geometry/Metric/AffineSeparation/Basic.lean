module

public import PaperLib.Geometry.Metric.BusemannSpace

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Geodesically Affine Functions, Reversible Bicombings, and Hahn--Banach Separation

This module develops geodesic-preserving maps (`Metric.IsGeodesicPreserving`), geodesically affine
real-valued functions (`Metric.IsGeodesicallyAffine`, `Metric.geodesicallyAffineSubmodule`),
reversible geodesic bicombings (`Metric.ReversibleBicombing`) and $\mathcal{B}$-affine functions
(`Metric.ReversibleBicombing.IsAffine`, `Metric.ReversibleBicombing.affineSubmodule`), isometric
embedding predicates into strictly convex normed spaces and real Banach spaces
(`Metric.IsIsometricToStrictlyConvexSubset`,
`Metric.ReversibleBicombing.IsIsometricToBanachLinearSubset`), universe-polymorphic Hahn--Banach
point-separation along isometric maps, and canonical positive and negative geometric witnesses on
complete normed spaces, the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)`, and Lorentzian hyperbolic space
`HyperboloidSpace E`.

## Main declarations

- `Metric.IsGeodesicPreserving`, `Metric.IsGeodesicallyAffine`,
  `Metric.geodesicallyAffineSubmodule`, `Metric.IsGeodesicallyAffine.comp_isGeodesicPreserving`,
  `Metric.eqOn_Icc_of_geodesicallyAffine_separates`, `Metric.isGeodesicSegment_concat_half`:
  geodesic-preserving maps, geodesically affine functions, pullback stability, geodesic uniqueness,
  and midpoint geodesic concatenation.
- `Metric.ReversibleBicombing`, `Metric.ReversibleBicombing.ofNormedSpace`,
  `Metric.ReversibleBicombing.ofBusemannSpace`, `Metric.ReversibleBicombing.ofUniqueGeodesics`,
  `Metric.ReversibleBicombing.IsConvex`,
  `Metric.ReversibleBicombing.convex_iff_isConvex_ofNormedSpace`,
  `Metric.ReversibleBicombing.restrict`, `Metric.ReversibleBicombing.IsAffine`,
  `Metric.ReversibleBicombing.affineSubmodule`, `Metric.ReversibleBicombing.MapsTo`,
  `Metric.ReversibleBicombing.IsAffine.comp_mapsTo`,
  `Metric.ReversibleBicombing.subsegment_eq_of_isAffine_separates`: reversible geodesic bicombings,
  canonical models, $\mathcal{B}$-convex restrictions, $\mathcal{B}$-affine functions, intertwining
  pullbacks, and subsegment consistency from affine separation.
- `Metric.IsIsometricToStrictlyConvexSubset`,
  `Metric.ReversibleBicombing.IsIsometricToBanachLinearSubset`,
  `Metric.exists_isGeodesicallyAffine_ne_of_isometry_strictConvex`,
  `Metric.ReversibleBicombing.exists_isAffine_ne_of_isometry_normed`: normed-space isometric
  embedding predicates and universe-polymorphic Hahn--Banach point-separation.
- `Metric.isIsometricToBanachLinearSubset_ofNormedSpace_complete`,
  `Metric.not_isIsometricToStrictlyConvexSubset_withLp_one_prod_real`,
  `Metric.not_isIsometricToBanachLinearSubset_hyperboloidSpace`,
  `Metric.not_isIsometricToStrictlyConvexSubset_hyperboloidSpace`: positive and negative embedding
  witnesses.
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.HyperboloidSpace

open Set
open scoped InnerProductSpace

universe u v w

namespace Metric

/-- Half-speed concatenation of two constant-speed minimizing geodesic segments `γ₁` (from `x` to
`z`) and `γ₂` (from `z` to `y`) through a metric midpoint `z` produces a constant-speed minimizing
geodesic segment from `x` to `y` passing through `z` at `t = 1 / 2`. -/
theorem isGeodesicSegment_concat_half {X : Type*} [PseudoMetricSpace X]
    {γ₁ γ₂ : ℝ → X} {x z y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x z) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ z y)
    (hxz : dist x z = dist x y / 2) (hzy : dist z y = dist x y / 2) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) x y := by
  classical
  refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_
  · simp [hγ₁.source]
  · have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    rw [ite_eq_right h1, show (2 : ℝ) * 1 - 1 = 1 by ring, hγ₂.target]
  · by_cases ht_half : t ≤ 1 / 2
    · have hs_half : s ≤ 1 / 2 := hst.trans ht_half
      rw [ite_eq_left hs_half, ite_eq_left ht_half,
        hγ₁.dist_eq _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith [ht.1], by linarith⟩,
        hxz, show |2 * s - 2 * t| = 2 * (t - s) by
          rw [abs_sub_comm, show 2 * t - 2 * s = 2 * (t - s) by ring]
          exact abs_of_nonneg (by linarith)]
      ring_nf; exact le_rfl
    · push Not at ht_half
      by_cases hs_half : s ≤ 1 / 2
      · rw [ite_eq_left hs_half, ite_eq_right (not_le.2 ht_half)]
        have h1 : dist (γ₁ (2 * s)) z = (1 - 2 * s) * (dist x y / 2) := by
          rw [hγ₁.dist_apply_target ⟨by linarith [hs.1], by linarith⟩, hxz]
        have h2 : dist z (γ₂ (2 * t - 1)) = (2 * t - 1) * (dist x y / 2) := by
          rw [hγ₂.dist_source_apply ⟨by linarith, by linarith [ht.2]⟩, hzy]
        linarith [dist_triangle (γ₁ (2 * s)) z (γ₂ (2 * t - 1))]
      · push Not at hs_half
        rw [ite_eq_right (not_le.2 hs_half), ite_eq_right (not_le.2 ht_half),
          hγ₂.dist_eq _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩,
          hzy, show |(2 * s - 1) - (2 * t - 1)| = 2 * (t - s) by
            rw [abs_sub_comm, show (2 * t - 1) - (2 * s - 1) = 2 * (t - s) by ring]
            exact abs_of_nonneg (by linarith)]
        ring_nf; exact le_rfl

/-! ### 1. Geodesic-Preserving Maps and Geodesically Affine Functions -/

section GeodesicallyAffine
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y` between pseudometric spaces is *geodesic-preserving* if composition with `f`
sends every constant-speed minimizing geodesic segment in `X` to a constant-speed minimizing
geodesic segment in `Y`. -/
@[expose] def IsGeodesicPreserving (f : X → Y) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
    TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment (f ∘ γ) (f x) (f y)

theorem isGeodesicPreserving_def (f : X → Y) :
    IsGeodesicPreserving f =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
        TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment (f ∘ γ) (f x) (f y)) := rfl

@[grind =] theorem isGeodesicPreserving_iff {f : X → Y} :
    IsGeodesicPreserving f ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
        TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment (f ∘ γ) (f x) (f y) :=
  Iff.rfl

@[simp] theorem isGeodesicPreserving_id : IsGeodesicPreserving (id : X → X) :=
  fun _ _ _ hγ ↦ hγ

@[simp] theorem isGeodesicPreserving_const (c : Y) : IsGeodesicPreserving (fun _ : X ↦ c) :=
  fun _ _ _ _ ↦ TauCeti.isGeodesicSegment_const c

/-- Composition of geodesic-preserving maps is geodesic-preserving. -/
theorem IsGeodesicPreserving.comp {g : Y → Z} {f : X → Y}
    (hg : IsGeodesicPreserving g) (hf : IsGeodesicPreserving f) :
    IsGeodesicPreserving (g ∘ f) :=
  fun _ _ _ hγ ↦ hg (hf hγ)

/-- Every isometric map between pseudometric spaces is geodesic-preserving. -/
theorem _root_.Isometry.isGeodesicPreserving {f : X → Y} (hf : Isometry f) :
    IsGeodesicPreserving f :=
  fun _ _ _ hγ ↦ hγ.comp_isometry hf

/-- A real-valued function `E : X → ℝ` on a pseudometric space is *geodesically affine* if
`E (γ t) = (1 - t) * E x + t * E y` along every constant-speed minimizing geodesic segment `γ`
from `x` to `y` and every `t ∈ [0, 1]`. -/
@[expose] def IsGeodesicallyAffine (E : X → ℝ) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (γ t) = (1 - t) * E x + t * E y

theorem isGeodesicallyAffine_def (E : X → ℝ) :
    IsGeodesicallyAffine E =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (γ t) = (1 - t) * E x + t * E y) := rfl

@[grind =] theorem isGeodesicallyAffine_iff {E : X → ℝ} :
    IsGeodesicallyAffine E ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (γ t) = (1 - t) * E x + t * E y := Iff.rfl

/-- A real-valued function `E : X → ℝ` is geodesically affine if and only if `E` is
geodesic-preserving. -/
theorem isGeodesicallyAffine_iff_isGeodesicPreserving {E : X → ℝ} :
    IsGeodesicallyAffine E ↔ IsGeodesicPreserving E := by
  refine ⟨fun hE γ x y hγ ↦ ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht ↦ ?_⟩,
    fun hE γ x y hγ t ht ↦ ?_⟩
  · simp only [Function.comp_apply, Real.dist_eq, hE hγ hs, hE hγ ht]
    rw [show (1 - s) * E x + s * E y - ((1 - t) * E x + t * E y) =
        -(s - t) * (E x - E y) by ring, abs_mul, abs_neg]
  · simpa [Function.comp_apply, AffineMap.lineMap_apply_module, smul_eq_mul] using
      (hE hγ).eq_lineMap ht

@[simp] theorem isGeodesicallyAffine_const (c : ℝ) : IsGeodesicallyAffine (fun _ : X ↦ c) :=
  fun _ _ _ _ _ _ ↦ by ring

@[simp] theorem isGeodesicallyAffine_zero : IsGeodesicallyAffine (0 : X → ℝ) :=
  isGeodesicallyAffine_const 0

theorem IsGeodesicallyAffine.add {E₁ E₂ : X → ℝ}
    (h₁ : IsGeodesicallyAffine E₁) (h₂ : IsGeodesicallyAffine E₂) :
    IsGeodesicallyAffine (E₁ + E₂) :=
  fun _ _ _ hγ _ ht ↦ by simp only [Pi.add_apply, h₁ hγ ht, h₂ hγ ht]; ring

theorem IsGeodesicallyAffine.neg {E : X → ℝ} (hE : IsGeodesicallyAffine E) :
    IsGeodesicallyAffine (-E) :=
  fun _ _ _ hγ _ ht ↦ by simp only [Pi.neg_apply, hE hγ ht]; ring

theorem IsGeodesicallyAffine.sub {E₁ E₂ : X → ℝ}
    (h₁ : IsGeodesicallyAffine E₁) (h₂ : IsGeodesicallyAffine E₂) :
    IsGeodesicallyAffine (E₁ - E₂) :=
  fun _ _ _ hγ _ ht ↦ by simp only [Pi.sub_apply, h₁ hγ ht, h₂ hγ ht]; ring

theorem IsGeodesicallyAffine.smul (c : ℝ) {E : X → ℝ} (hE : IsGeodesicallyAffine E) :
    IsGeodesicallyAffine (c • E) :=
  fun _ _ _ hγ _ ht ↦ by simp only [Pi.smul_apply, smul_eq_mul, hE hγ ht]; ring

/-- Pullback of a geodesically affine function along a geodesic-preserving map. -/
theorem IsGeodesicallyAffine.comp_isGeodesicPreserving {E : Y → ℝ} {f : X → Y}
    (hE : IsGeodesicallyAffine E) (hf : IsGeodesicPreserving f) :
    IsGeodesicallyAffine (E ∘ f) :=
  fun _ _ _ hγ _ ht ↦ hE (hf hγ) ht

/-- Pullback of a geodesically affine function along an isometry. -/
theorem IsGeodesicallyAffine.comp_isometry {E : Y → ℝ} {f : X → Y}
    (hE : IsGeodesicallyAffine E) (hf : Isometry f) :
    IsGeodesicallyAffine (E ∘ f) :=
  hE.comp_isGeodesicPreserving hf.isGeodesicPreserving

/-- In a geodesic space, any geodesically affine function maps every metric midpoint of `(x, y)`
to `(E x + E y) / 2`. -/
theorem IsGeodesicallyAffine.apply_of_isMetricMidpoint [TauCeti.IsGeodesicSpace X]
    {E : X → ℝ} (hE : IsGeodesicallyAffine E) {x m y : X} (hm : IsMetricMidpoint x m y) :
    E m = (E x + E y) / 2 := by
  obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m y
  have hcat := isGeodesicSegment_concat_half hγ₁ hγ₂ hm.dist_left hm.dist_right
  have hval := hE hcat (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [le_rfl, ↓reduceIte, show (2 : ℝ) * (1 / 2) = 1 by ring, hγ₁.target] at hval
  linarith

variable (X) in
/-- The `ℝ`-submodule `𝒜(X) ⊆ (X → ℝ)` of geodesically affine real-valued functions on `X`. -/
@[expose] def geodesicallyAffineSubmodule : Submodule ℝ (X → ℝ) where
  carrier := {E | IsGeodesicallyAffine E}
  zero_mem' := isGeodesicallyAffine_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hE := hE.smul c

@[simp, grind =] theorem mem_geodesicallyAffineSubmodule {E : X → ℝ} :
    E ∈ geodesicallyAffineSubmodule X ↔ IsGeodesicallyAffine E := Iff.rfl

/-- If geodesically affine functions separate points of `X`, then any two constant-speed
minimizing geodesic segments with the same endpoints agree on `[0, 1]`. -/
theorem eqOn_Icc_of_geodesicallyAffine_separates
    (hsep : ∀ ⦃u v : X⦄, u ≠ v → ∃ E : X → ℝ, IsGeodesicallyAffine E ∧ E u ≠ E v)
    {γ₁ γ₂ : ℝ → X} {x y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  intro t ht
  by_contra hne
  obtain ⟨E, hE, hEt⟩ := hsep hne
  exact hEt ((hE hγ₁ ht).trans (hE hγ₂ ht).symm)

end GeodesicallyAffine

/-! ### 2. Reversible Geodesic Bicombings and Bicombing-Affine Functions -/

/-- A *reversible geodesic bicombing* on a pseudometric space `X` assigns to each ordered pair
`(x, y)` a constant-speed minimizing geodesic segment `ℬ x y` from `x` to `y` on `[0, 1]` satisfying
the reversal symmetry `ℬ y x t = ℬ x y (1 - t)` for all `t ∈ [0, 1]`. -/
structure ReversibleBicombing (X : Type*) [PseudoMetricSpace X] where
  /-- The geodesic selector `(x, y, t) ↦ ℬ x y t`. -/
  toFun : X → X → ℝ → X
  /-- Initial endpoint condition at `t = 0`. -/
  apply_zero' : ∀ x y : X, toFun x y 0 = x
  /-- Terminal endpoint condition at `t = 1`. -/
  apply_one' : ∀ x y : X, toFun x y 1 = y
  /-- Constant-speed minimizing geodesic property on `[0, 1]`. -/
  dist_apply_eq' : ∀ {x y : X} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (toFun x y s) (toFun x y t) = |s - t| * dist x y
  /-- Reversibility `ℬ y x t = ℬ x y (1 - t)` on `[0, 1]`. -/
  reverse' : ∀ (x y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → toFun y x t = toFun x y (1 - t)

namespace ReversibleBicombing

section PseudoMetric
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Interpret a `ReversibleBicombing X` directly as its underlying map `X → X → ℝ → X`. -/
instance instDFunLike : DFunLike (ReversibleBicombing X) X (fun _ ↦ X → ℝ → X) where
  coe := ReversibleBicombing.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {ℬ₁ ℬ₂ : ReversibleBicombing X} (h : ∀ x y t, ℬ₁ x y t = ℬ₂ x y t) :
    ℬ₁ = ℬ₂ := DFunLike.ext _ _ fun x ↦ funext₂ (h x)

@[simp] theorem coe_mk (f : X → X → ℝ → X) (h0 h1 hd hr) :
    ((⟨f, h0, h1, hd, hr⟩ : ReversibleBicombing X) : X → X → ℝ → X) = f := rfl

@[simp, grind =] theorem apply_zero (ℬ : ReversibleBicombing X) (x y : X) :
    ℬ x y 0 = x := ℬ.apply_zero' x y

@[simp, grind =] theorem apply_one (ℬ : ReversibleBicombing X) (x y : X) :
    ℬ x y 1 = y := ℬ.apply_one' x y

theorem dist_apply_eq (ℬ : ReversibleBicombing X) {x y : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (ℬ x y s) (ℬ x y t) = |s - t| * dist x y := ℬ.dist_apply_eq' hs ht

/-- Reversal symmetry `ℬ y x t = ℬ x y (1 - t)` for `t ∈ [0, 1]`. -/
theorem reverse (ℬ : ReversibleBicombing X) (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ℬ y x t = ℬ x y (1 - t) := ℬ.reverse' x y ht

/-- Every bicombing curve `ℬ x y` is a constant-speed minimizing geodesic segment from `x` to
`y`. -/
theorem isGeodesicSegment (ℬ : ReversibleBicombing X) (x y : X) :
    TauCeti.IsGeodesicSegment (ℬ x y) x y :=
  ⟨ℬ.apply_zero x y, ℬ.apply_one x y, fun _ hs _ ht ↦ ℬ.dist_apply_eq hs ht⟩

/-- Any space admitting a reversible geodesic bicombing is a geodesic space. -/
theorem isGeodesicSpace (ℬ : ReversibleBicombing X) : TauCeti.IsGeodesicSpace X :=
  ⟨fun x y ↦ ⟨ℬ x y, ℬ.isGeodesicSegment x y⟩⟩

@[continuity, fun_prop] theorem continuousOn (ℬ : ReversibleBicombing X) (x y : X) :
    ContinuousOn (ℬ x y) (Icc 0 1) := (ℬ.isGeodesicSegment x y).continuousOn

theorem dist_source_apply (ℬ : ReversibleBicombing X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist x (ℬ x y t) = t * dist x y :=
  (ℬ.isGeodesicSegment x y).dist_source_apply ht

theorem dist_apply_target (ℬ : ReversibleBicombing X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (ℬ x y t) y = (1 - t) * dist x y :=
  (ℬ.isGeodesicSegment x y).dist_apply_target ht

theorem isMetricMidpoint_half (ℬ : ReversibleBicombing X) (x y : X) :
    IsMetricMidpoint x (ℬ x y (1 / 2)) y :=
  (ℬ.isGeodesicSegment x y).isMetricMidpoint_apply_half

theorem midpoint_comm (ℬ : ReversibleBicombing X) (x y : X) :
    ℬ y x (1 / 2) = ℬ x y (1 / 2) := by
  rw [ℬ.reverse x y ⟨by norm_num, by norm_num⟩]
  exact congrArg (ℬ x y) (by ring)

/-- A subset `S ⊆ X` is *`ℬ`-convex* if `ℬ x y t ∈ S` whenever `x, y ∈ S` and `t ∈ [0, 1]`. -/
@[expose] def IsConvex (ℬ : ReversibleBicombing X) (S : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → ℬ x y t ∈ S

theorem isConvex_def (ℬ : ReversibleBicombing X) (S : Set X) :
    ℬ.IsConvex S = (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → ℬ x y t ∈ S) := rfl

@[grind =] theorem isConvex_iff (ℬ : ReversibleBicombing X) {S : Set X} :
    ℬ.IsConvex S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → ℬ x y t ∈ S :=
  Iff.rfl

@[simp] theorem isConvex_empty (ℬ : ReversibleBicombing X) : ℬ.IsConvex ∅ := fun _ hx ↦ hx.elim

@[simp] theorem isConvex_univ (ℬ : ReversibleBicombing X) : ℬ.IsConvex univ :=
  fun _ _ _ _ _ _ ↦ mem_univ _

theorem IsConvex.inter {ℬ : ReversibleBicombing X} {S₁ S₂ : Set X}
    (h₁ : ℬ.IsConvex S₁) (h₂ : ℬ.IsConvex S₂) : ℬ.IsConvex (S₁ ∩ S₂) :=
  fun _ hx _ hy _ ht ↦ ⟨h₁ hx.1 hy.1 ht, h₂ hx.2 hy.2 ht⟩

theorem isConvex_sInter (ℬ : ReversibleBicombing X) {ℱ : Set (Set X)}
    (h : ∀ S ∈ ℱ, ℬ.IsConvex S) : ℬ.IsConvex (⋂₀ ℱ) :=
  fun _ hx _ hy _ ht S hS ↦ h S hS (hx S hS) (hy S hS) ht

theorem isConvex_iInter (ℬ : ReversibleBicombing X) {ι : Sort*} {S : ι → Set X}
    (h : ∀ i, ℬ.IsConvex (S i)) : ℬ.IsConvex (⋂ i, S i) :=
  fun _ hx _ hy _ ht ↦ mem_iInter.2 fun i ↦ h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) ht

/-- Restriction of a reversible geodesic bicombing `ℬ` to a `ℬ`-convex subset `S ⊆ X`, clamping
parameters outside `[0, 1]` to `max 0 (min t 1) ∈ [0, 1]`. -/
@[expose] def restrict (ℬ : ReversibleBicombing X) {S : Set X} (hS : ℬ.IsConvex S) :
    ReversibleBicombing S where
  toFun x y t := ⟨ℬ x.1 y.1 (max 0 (min t 1)),
    hS x.2 y.2 ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  apply_zero' x y := Subtype.ext (by simp)
  apply_one' x y := Subtype.ext (by simp)
  dist_apply_eq' {x y s t} hs ht := by
    change dist (ℬ x.1 y.1 (max 0 (min s 1))) (ℬ x.1 y.1 (max 0 (min t 1))) = |s - t| * dist x.1 y.1
    rw [min_eq_left hs.2, max_eq_right hs.1, min_eq_left ht.2, max_eq_right ht.1]
    exact ℬ.dist_apply_eq hs ht
  reverse' x y {t} ht := Subtype.ext <| by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    change ℬ y.1 x.1 (max 0 (min t 1)) = ℬ x.1 y.1 (max 0 (min (1 - t) 1))
    rw [min_eq_left ht.2, max_eq_right ht.1, min_eq_left ht'.2, max_eq_right ht'.1]
    exact ℬ.reverse x.1 y.1 ht

@[simp, grind =] theorem coe_restrict_apply (ℬ : ReversibleBicombing X) {S : Set X}
    (hS : ℬ.IsConvex S) (x y : S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((ℬ.restrict hS x y t : S) : X) = ℬ x.1 y.1 t := by
  change ℬ x.1 y.1 (max 0 (min t 1)) = ℬ x.1 y.1 t
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- A real-valued function `E : X → ℝ` is *`ℬ`-affine* if
`E (ℬ x y t) = (1 - t) * E x + t * E y` for all `x, y ∈ X` and `t ∈ [0, 1]`. -/
@[expose] def IsAffine (ℬ : ReversibleBicombing X) (E : X → ℝ) : Prop :=
  ∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (ℬ x y t) = (1 - t) * E x + t * E y

theorem isAffine_def (ℬ : ReversibleBicombing X) (E : X → ℝ) :
    ℬ.IsAffine E =
      (∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (ℬ x y t) = (1 - t) * E x + t * E y) := rfl

@[grind =] theorem isAffine_iff (ℬ : ReversibleBicombing X) {E : X → ℝ} :
    ℬ.IsAffine E ↔
      ∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → E (ℬ x y t) = (1 - t) * E x + t * E y := Iff.rfl

@[simp] theorem isAffine_const (ℬ : ReversibleBicombing X) (c : ℝ) :
    ℬ.IsAffine (fun _ : X ↦ c) := fun _ _ _ _ ↦ by ring

@[simp] theorem isAffine_zero (ℬ : ReversibleBicombing X) : ℬ.IsAffine (0 : X → ℝ) :=
  ℬ.isAffine_const 0

theorem IsAffine.add {ℬ : ReversibleBicombing X} {E₁ E₂ : X → ℝ}
    (h₁ : ℬ.IsAffine E₁) (h₂ : ℬ.IsAffine E₂) : ℬ.IsAffine (E₁ + E₂) :=
  fun x y _ ht ↦ by simp only [Pi.add_apply, h₁ x y ht, h₂ x y ht]; ring

theorem IsAffine.neg {ℬ : ReversibleBicombing X} {E : X → ℝ} (hE : ℬ.IsAffine E) :
    ℬ.IsAffine (-E) :=
  fun x y _ ht ↦ by simp only [Pi.neg_apply, hE x y ht]; ring

theorem IsAffine.sub {ℬ : ReversibleBicombing X} {E₁ E₂ : X → ℝ}
    (h₁ : ℬ.IsAffine E₁) (h₂ : ℬ.IsAffine E₂) : ℬ.IsAffine (E₁ - E₂) :=
  fun x y _ ht ↦ by simp only [Pi.sub_apply, h₁ x y ht, h₂ x y ht]; ring

theorem IsAffine.smul {ℬ : ReversibleBicombing X} (c : ℝ) {E : X → ℝ} (hE : ℬ.IsAffine E) :
    ℬ.IsAffine (c • E) :=
  fun x y _ ht ↦ by simp only [Pi.smul_apply, smul_eq_mul, hE x y ht]; ring

/-- Every geodesically affine function on `X` is `ℬ`-affine for every reversible bicombing `ℬ`. -/
theorem _root_.Metric.IsGeodesicallyAffine.isAffine {E : X → ℝ} (hE : IsGeodesicallyAffine E)
    (ℬ : ReversibleBicombing X) : ℬ.IsAffine E :=
  fun x y _ ht ↦ hE (ℬ.isGeodesicSegment x y) ht

/-- The `ℝ`-submodule `𝒜_ℬ(X) ⊆ (X → ℝ)` of `ℬ`-affine real-valued functions on `X`. -/
@[expose] def affineSubmodule (ℬ : ReversibleBicombing X) : Submodule ℝ (X → ℝ) where
  carrier := {E | ℬ.IsAffine E}
  zero_mem' := ℬ.isAffine_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hE := hE.smul c

@[simp, grind =] theorem mem_affineSubmodule (ℬ : ReversibleBicombing X) {E : X → ℝ} :
    E ∈ ℬ.affineSubmodule ↔ ℬ.IsAffine E := Iff.rfl

/-- A map `f : X → Y` *intertwines* reversible bicombings `ℬ` on `X` and `ℬ'` on `Y` if
`f (ℬ x y t) = ℬ' (f x) (f y) t` for all `x, y ∈ X` and `t ∈ [0, 1]`. -/
@[expose] def MapsTo (ℬ : ReversibleBicombing X) (ℬ' : ReversibleBicombing Y) (f : X → Y) : Prop :=
  ∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (ℬ x y t) = ℬ' (f x) (f y) t

theorem mapsTo_def (ℬ : ReversibleBicombing X) (ℬ' : ReversibleBicombing Y) (f : X → Y) :
    ℬ.MapsTo ℬ' f =
      (∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (ℬ x y t) = ℬ' (f x) (f y) t) := rfl

@[grind =] theorem mapsTo_iff (ℬ : ReversibleBicombing X) (ℬ' : ReversibleBicombing Y)
    {f : X → Y} :
    ℬ.MapsTo ℬ' f ↔
      ∀ (x y : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (ℬ x y t) = ℬ' (f x) (f y) t := Iff.rfl

@[simp] theorem mapsTo_id (ℬ : ReversibleBicombing X) : ℬ.MapsTo ℬ id :=
  fun _ _ _ _ ↦ rfl

theorem MapsTo.comp {ℬ₁ : ReversibleBicombing X} {ℬ₂ : ReversibleBicombing Y}
    {ℬ₃ : ReversibleBicombing Z} {g : Y → Z} {f : X → Y}
    (hg : ℬ₂.MapsTo ℬ₃ g) (hf : ℬ₁.MapsTo ℬ₂ f) :
    ℬ₁.MapsTo ℬ₃ (g ∘ f) :=
  fun x y _ ht ↦ by simp only [Function.comp_apply, hf x y ht, hg (f x) (f y) ht]

theorem mapsTo_subtype_val (ℬ : ReversibleBicombing X) {S : Set X} (hS : ℬ.IsConvex S) :
    (ℬ.restrict hS).MapsTo ℬ Subtype.val :=
  fun x y _ ht ↦ ℬ.coe_restrict_apply hS x y ht

/-- Pullback of a `ℬ'`-affine function along a bicombing-intertwining map `f`. -/
theorem IsAffine.comp_mapsTo {ℬ : ReversibleBicombing X} {ℬ' : ReversibleBicombing Y}
    {E : Y → ℝ} {f : X → Y} (hE : ℬ'.IsAffine E) (hf : ℬ.MapsTo ℬ' f) :
    ℬ.IsAffine (E ∘ f) :=
  fun x y _ ht ↦ by simp only [Function.comp_apply, hf x y ht, hE (f x) (f y) ht]

/-- If `ℬ`-affine functions separate points of `X`, then `ℬ` is automatically subsegment
consistent: `ℬ (ℬ x y a) (ℬ x y b) u = ℬ x y ((1 - u) * a + u * b)` for all `a, b, u ∈ [0, 1]`. -/
theorem subsegment_eq_of_isAffine_separates (ℬ : ReversibleBicombing X)
    (hsep : ∀ ⦃p q : X⦄, p ≠ q → ∃ E : X → ℝ, ℬ.IsAffine E ∧ E p ≠ E q)
    (x y : X) {a b u : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ℬ (ℬ x y a) (ℬ x y b) u = ℬ x y ((1 - u) * a + u * b) := by
  have hw : (1 - u) * a + u * b ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, hb.1, hu.1, hu.2], by nlinarith [ha.2, hb.2, hu.1, hu.2]⟩
  by_contra hne
  obtain ⟨E, hE, hEpq⟩ := hsep hne
  apply hEpq
  rw [hE (ℬ x y a) (ℬ x y b) hu, hE x y ha, hE x y hb, hE x y hw]
  ring

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]

@[simp, grind =] theorem apply_self (ℬ : ReversibleBicombing X) (x : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ℬ x x t = x :=
  dist_eq_zero.1 <| by simpa [dist_comm] using ℬ.dist_source_apply x x ht

@[simp] theorem isConvex_singleton (ℬ : ReversibleBicombing X) (x : X) : ℬ.IsConvex {x} := by
  intro a ha b hb t ht; rw [mem_singleton_iff] at ha hb; rw [ha, hb]; exact ℬ.apply_self x ht

end Metric

/-! ### 3. Canonical Reversible Bicombings on Normed and Busemann Spaces -/

section Models

/-- The canonical affine reversible bicombing `(x, y, t) ↦ (1 - t) • x + t • y` on a real
seminormed space. -/
@[expose] def ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ReversibleBicombing E where
  toFun x y t := (1 - t) • x + t • y
  apply_zero' x y := by simp
  apply_one' x y := by simp
  dist_apply_eq' {x y s t} _ _ := by
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm,
      show ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (s - t) • (y - x) by module,
      norm_smul, Real.norm_eq_abs]
  reverse' x y {t} _ := by module

@[simp, grind =] theorem ofNormedSpace_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (t : ℝ) :
    ofNormedSpace E x y t = (1 - t) • x + t • y := rfl

/-- On a real seminormed space, `Convex ℝ S` coincides with `(ofNormedSpace E).IsConvex S`. -/
theorem convex_iff_isConvex_ofNormedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} : Convex ℝ S ↔ (ofNormedSpace E).IsConvex S := by
  refine ⟨fun hS x hx y hy t ht ↦ hS hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
  intro hS x hx y hy a b ha hb hab
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  rw [show a = 1 - b by linarith]; exact hS hx hy hb_mem

/-- Canonical reversible geodesic bicombing on any geodesic space in which constant-speed
minimizing geodesic segments with the same endpoints agree on `[0, 1]`. -/
@[expose] noncomputable def ofUniqueGeodesics (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X]
    (huniq : ∀ {γ₁ γ₂ : ℝ → X} {x y : X},
      TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
        EqOn γ₁ γ₂ (Icc 0 1)) :
    ReversibleBicombing X where
  toFun x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose
  apply_zero' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.source
  apply_one' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.target
  dist_apply_eq' {x y _ _} hs ht :=
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.dist_eq _ hs _ ht
  reverse' x y {_} ht :=
    huniq (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y x).choose_spec
      (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.reverse ht

/-- The canonical reversible geodesic bicombing on a Busemann space `X`. -/
@[expose] noncomputable def ofBusemannSpace (X : Type*) [MetricSpace X] [IsBusemannSpace X] :
    ReversibleBicombing X :=
  ofUniqueGeodesics X fun h₁ h₂ ↦ h₁.eqOn_of_isBusemannSpace h₂

/-- On a Busemann space, `ofBusemannSpace X x y` agrees on `[0, 1]` with every constant-speed
minimizing geodesic segment from `x` to `y`. -/
theorem ofBusemannSpace_eq_of_isGeodesicSegment {X : Type*} [MetricSpace X] [IsBusemannSpace X]
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ofBusemannSpace X x y t = γ t :=
  ((ofBusemannSpace X).isGeodesicSegment x y).eqOn_of_isBusemannSpace hγ ht

/-- On a Busemann space, `(ofBusemannSpace X).IsAffine E` coincides with
`Metric.IsGeodesicallyAffine E`. -/
theorem isAffine_ofBusemannSpace_iff_isGeodesicallyAffine {X : Type*} [MetricSpace X]
    [IsBusemannSpace X] {E : X → ℝ} :
    (ofBusemannSpace X).IsAffine E ↔ IsGeodesicallyAffine E :=
  ⟨fun hE _ x y hγ _ ht ↦ by rw [← ofBusemannSpace_eq_of_isGeodesicSegment hγ ht, hE x y ht],
    fun hE ↦ hE.isAffine (ofBusemannSpace X)⟩

end Models

end ReversibleBicombing

/-! ### 4. Normed-Space Isometric Embedding Predicates and Hahn--Banach Separation -/

/-- A metric space `M` is *isometric to a convex subset of a strictly convex real normed space* if
there exist a strictly convex real normed space `V` in the same universe and an isometric map
`φ : M → V` with `Convex ℝ (Set.range φ)`. -/
@[expose] def IsIsometricToStrictlyConvexSubset (M : Type u) [MetricSpace M] : Prop :=
  ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : StrictConvexSpace ℝ V)
    (φ : M → V), Isometry φ ∧ Convex ℝ (Set.range φ)

theorem isIsometricToStrictlyConvexSubset_def (M : Type u) [MetricSpace M] :
    IsIsometricToStrictlyConvexSubset M =
      (∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (_ : StrictConvexSpace ℝ V) (φ : M → V), Isometry φ ∧ Convex ℝ (Set.range φ)) := rfl

@[grind =] theorem isIsometricToStrictlyConvexSubset_iff {M : Type u} [MetricSpace M] :
    IsIsometricToStrictlyConvexSubset M ↔
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (_ : StrictConvexSpace ℝ V) (φ : M → V), Isometry φ ∧ Convex ℝ (Set.range φ) := Iff.rfl

/-- Every strictly convex real normed space is isometric to a convex subset of itself. -/
theorem isIsometricToStrictlyConvexSubset_of_strictConvexSpace (V : Type u)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V] :
    IsIsometricToStrictlyConvexSubset V :=
  ⟨V, inferInstance, inferInstance, inferInstance, id, isometry_id,
    by simpa only [range_id] using convex_univ⟩

/-- Transport of `Metric.IsIsometricToStrictlyConvexSubset` across an isometric equivalence within
the same universe. -/
theorem IsIsometricToStrictlyConvexSubset.of_isometryEquiv {M N : Type u}
    [MetricSpace M] [MetricSpace N] (hM : IsIsometricToStrictlyConvexSubset M) (e : M ≃ᵢ N) :
    IsIsometricToStrictlyConvexSubset N := by
  obtain ⟨V, hG, hS, hSC, φ, hφ, hconv⟩ := hM
  refine ⟨V, hG, hS, hSC, φ ∘ e.symm, hφ.comp e.symm.isometry, ?_⟩
  rwa [e.symm.surjective.range_comp]

/-- Every geodesic metric space isometric to a subset of a strictly convex real normed space is a
Busemann space. -/
theorem IsIsometricToStrictlyConvexSubset.isBusemannSpace {M : Type u} [MetricSpace M]
    [TauCeti.IsGeodesicSpace M] (hM : IsIsometricToStrictlyConvexSubset M) :
    IsBusemannSpace M := by
  obtain ⟨V, _, _, _, φ, hφ, -⟩ := hM
  refine { toIsGeodesicSpace := inferInstance, dist_midpoint_le := fun {x y z m₁ m₂} hm₁ hm₂ ↦ ?_ }
  have hle := IsBusemannSpace.dist_midpoint_le (X := V)
    (hφ.isMetricMidpoint_iff.2 hm₁) (hφ.isMetricMidpoint_iff.2 hm₂)
  rwa [hφ.dist_eq, hφ.dist_eq] at hle

/-- A reversible bicombing `ℬ` on a metric space `M` is *`ℬ`-linearly isometric to a convex subset
of a real Banach space* if there exist a real Banach space `B` in the same universe and an
isometric map `φ : M → B` with `Convex ℝ (Set.range φ)` sending every `ℬ`-segment to the affine
segment `(1 - t) • φ x + t • φ y` on `[0, 1]`. -/
@[expose] def ReversibleBicombing.IsIsometricToBanachLinearSubset {M : Type u} [MetricSpace M]
    (ℬ : ReversibleBicombing M) : Prop :=
  ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
    (φ : M → B), Isometry φ ∧ Convex ℝ (Set.range φ) ∧
      ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → φ (ℬ x y t) = (1 - t) • φ x + t • φ y

theorem ReversibleBicombing.isIsometricToBanachLinearSubset_def {M : Type u} [MetricSpace M]
    (ℬ : ReversibleBicombing M) :
    ℬ.IsIsometricToBanachLinearSubset =
      (∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
        (φ : M → B), Isometry φ ∧ Convex ℝ (Set.range φ) ∧
          ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
            φ (ℬ x y t) = (1 - t) • φ x + t • φ y) := rfl

@[grind =] theorem ReversibleBicombing.isIsometricToBanachLinearSubset_iff {M : Type u}
    [MetricSpace M] {ℬ : ReversibleBicombing M} :
    ℬ.IsIsometricToBanachLinearSubset ↔
      ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
        (φ : M → B), Isometry φ ∧ Convex ℝ (Set.range φ) ∧
          ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
            φ (ℬ x y t) = (1 - t) • φ x + t • φ y := Iff.rfl

/-- Universe-polymorphic Hahn--Banach point-separation: if `M : Type u` admits an isometric map
`φ : M → W` into a strictly convex real normed space `W : Type v` (in any universe `v`), then
geodesically affine functions `M → ℝ` separate every pair of distinct points of `M`. -/
theorem exists_isGeodesicallyAffine_ne_of_isometry_strictConvex {M : Type u} {W : Type v}
    [MetricSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W] [StrictConvexSpace ℝ W]
    {φ : M → W} (hφ : Isometry φ) {x y : M} (hxy : x ≠ y) :
    ∃ E : M → ℝ, IsGeodesicallyAffine E ∧ E x ≠ E y := by
  have hne : ‖φ x - φ y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hφ.injective.ne hxy))
  obtain ⟨L, -, hL⟩ := exists_dual_vector (𝕜 := ℝ) (φ x - φ y) hne
  refine ⟨fun z ↦ L (φ z), fun γ a b hγ t ht ↦ ?_, ?_⟩
  · have hlin := (hγ.comp_isometry hφ).eq_lineMap ht
    simp only [Function.comp_apply, AffineMap.lineMap_apply_module] at hlin
    dsimp only
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · intro heq
    dsimp only at heq
    rw [map_sub, heq, sub_self] at hL
    exact hne (by simpa using hL.symm)

/-- Universe-polymorphic Hahn--Banach point-separation for reversible bicombings: if `M : Type u`
carries `ℬ : ReversibleBicombing M` and admits an isometric map `φ : M → W` into a real normed
space `W : Type v` (in any universe `v`) sending `ℬ`-segments to affine segments, then `ℬ`-affine
functions `M → ℝ` separate every pair of distinct points of `M`. -/
theorem ReversibleBicombing.exists_isAffine_ne_of_isometry_normed {M : Type u} {W : Type v}
    [MetricSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ℬ : ReversibleBicombing M) {φ : M → W} (hφ : Isometry φ)
    (hlin : ∀ (a b : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → φ (ℬ a b t) = (1 - t) • φ a + t • φ b)
    {x y : M} (hxy : x ≠ y) :
    ∃ E : M → ℝ, ℬ.IsAffine E ∧ E x ≠ E y := by
  have hne : ‖φ x - φ y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hφ.injective.ne hxy))
  obtain ⟨L, -, hL⟩ := exists_dual_vector (𝕜 := ℝ) (φ x - φ y) hne
  refine ⟨fun z ↦ L (φ z), fun a b t ht ↦ ?_, ?_⟩
  · dsimp only
    rw [hlin a b ht, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · intro heq
    dsimp only at heq
    rw [map_sub, heq, sub_self] at hL
    exact hne (by simpa using hL.symm)

/-! ### 5. Positive and Negative Geometric Witnesses -/

/-- Positive witness: every complete real normed space equipped with its canonical affine
reversible bicombing satisfies `IsIsometricToBanachLinearSubset`. -/
theorem isIsometricToBanachLinearSubset_ofNormedSpace_complete (B : Type u)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    (ReversibleBicombing.ofNormedSpace B).IsIsometricToBanachLinearSubset :=
  ⟨B, inferInstance, inferInstance, inferInstance, id, isometry_id,
    by simpa only [range_id] using convex_univ, fun _ _ _ _ ↦ rfl⟩

/-- Negative witness separating Banach embeddability from strictly convex normed embeddability:
the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)` is not isometric to a convex subset of any strictly convex
real normed space. -/
theorem not_isIsometricToStrictlyConvexSubset_withLp_one_prod_real :
    ¬ IsIsometricToStrictlyConvexSubset (WithLp 1 (ℝ × ℝ)) := fun h ↦
  not_isBusemannNPCSpace_withLp_one_prod_real
    (@IsUniformBusemannNPCSpace.toIsBusemannNPCSpace _ _
      (@IsBusemannSpace.toIsUniformBusemannNPCSpace _ _ h.isBusemannSpace))

/-- Gram--Schmidt helper: every real inner product space of rank strictly greater than `1` contains
two orthonormal vectors. -/
private lemma exists_orthonormal_pair_of_one_lt_rank {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : 1 < Module.rank ℝ E) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  have hnt : Nontrivial E := rank_pos_iff_nontrivial (R := ℝ).mp (zero_lt_one.trans hE)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E)
  have hv₁_norm : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.2 hv₁
  set e₁ : E := ‖v₁‖⁻¹ • v₁
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hv₁_norm]
  have hnot_top : Submodule.span ℝ ({e₁} : Set E) ≠ ⊤ := fun htop ↦ by
    have hle : Module.rank ℝ E ≤ 1 := by
      rw [← rank_top ℝ E, ← htop]
      exact (rank_span_le ({e₁} : Set E)).trans (by simp)
    exact not_lt_of_ge hle hE
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ ({e₁} : Set E) := by
    by_contra! hall
    exact hnot_top (top_unique fun x _ ↦ hall x)
  set v₂ : E := w - ⟪e₁, w⟫_ℝ • e₁
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ hw <| by
    rw [sub_eq_zero.1 h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₁))
  have hv₂_orth : ⟪e₁, v₂⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      sub_self]
  set e₂ : E := ‖v₂‖⁻¹ • v₂
  refine ⟨e₁, e₂, he₁, by simp [e₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₂)], ?_⟩
  rw [inner_smul_right, hv₂_orth, mul_zero]

/-- Core curvature obstruction on `HyperboloidSpace E` (`1 < Module.rank ℝ E`): no
isometric map into any real normed space can map metric midpoints from `origin` to algebraic
midpoints. -/
private lemma hyperboloid_not_linear_midpoints {E : Type u} {W : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : 1 < Module.rank ℝ E)
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {φ : HyperboloidSpace E → W}
    (hφ : Isometry φ)
    (hmid : ∀ p : HyperboloidSpace E,
      φ (HyperboloidSpace.midpoint HyperboloidSpace.origin p) =
        (1 / 2 : ℝ) • φ HyperboloidSpace.origin + (1 / 2 : ℝ) • φ p) :
    False := by
  obtain ⟨e₁, e₂, he₁, he₂, horth⟩ := exists_orthonormal_pair_of_one_lt_rank hE
  have hp_mem : (Real.sqrt 2, e₁) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, he₁]
    exact ⟨Real.sqrt_pos.2 zero_lt_two, by rw [Real.sq_sqrt zero_le_two]; ring⟩
  have hq_mem : (Real.sqrt 2, e₂) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, he₂]
    exact ⟨Real.sqrt_pos.2 zero_lt_two, by rw [Real.sq_sqrt zero_le_two]; ring⟩
  set o : HyperboloidSpace E := HyperboloidSpace.origin
  set p : HyperboloidSpace E :=
    HyperboloidSpace.ofHyperboloid ⟨(Real.sqrt 2, e₁), hp_mem⟩
  set q : HyperboloidSpace E :=
    HyperboloidSpace.ofHyperboloid ⟨(Real.sqrt 2, e₂), hq_mem⟩
  set m₁ := HyperboloidSpace.midpoint o p
  set m₂ := HyperboloidSpace.midpoint o q
  have hdist_flat : dist m₁ m₂ = dist p q / 2 := by
    rw [← hφ.dist_eq m₁ m₂, ← hφ.dist_eq p q, dist_eq_norm, dist_eq_norm, hmid p, hmid q,
      show ((1 / 2 : ℝ) • φ o + (1 / 2 : ℝ) • φ p) - ((1 / 2 : ℝ) • φ o + (1 / 2 : ℝ) • φ q) =
        (1 / 2 : ℝ) • (φ p - φ q) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hcosh_pq : Real.cosh (dist p q) = 2 := by
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
    simp only [p, q, HyperboloidSpace.val_toHyperboloid_ofHyperboloid, horth]
    linarith [Real.mul_self_sqrt zero_le_two]
  have hcosh_half_sq : Real.cosh (dist p q / 2) ^ 2 = 3 / 2 := by
    have h2 := Real.cosh_two_mul (dist p q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, hcosh_pq] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (dist p q / 2)]
  have hdop : Real.cosh (dist o p) = Real.sqrt 2 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hdoq : Real.cosh (dist o q) = Real.sqrt 2 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hden_p : 2 * Real.cosh (dist o p / 2) = Real.sqrt (2 * (1 + Real.sqrt 2)) := by
    have hsq : (2 * Real.cosh (dist o p / 2)) ^ 2 = 2 * (1 + Real.sqrt 2) := by
      have h2 := Real.cosh_two_mul (dist o p / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, hdop] at h2
      linarith [Real.cosh_sq_sub_sinh_sq (dist o p / 2)]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hden_q : 2 * Real.cosh (dist o q / 2) = Real.sqrt (2 * (1 + Real.sqrt 2)) := by
    have hsq : (2 * Real.cosh (dist o q / 2)) ^ 2 = 2 * (1 + Real.sqrt 2) := by
      have h2 := Real.cosh_two_mul (dist o q / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, hdoq] at h2
      linarith [Real.cosh_sq_sub_sinh_sq (dist o q / 2)]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hcosh_m : Real.cosh (dist m₁ m₂) = (1 + Real.sqrt 2) / 2 := by
    rw [HyperboloidSpace.cosh_dist, HyperboloidSpace.val_midpoint,
      HyperboloidSpace.val_midpoint, TauCeti.hyperboloidNormalize_def,
      TauCeti.hyperboloidNormalize_def, HyperboloidSpace.sqrt_minkowskiNormSq_add,
      HyperboloidSpace.sqrt_minkowskiNormSq_add, hden_p, hden_q,
      TauCeti.lorentzForm_apply]
    simp only [o, p, q, HyperboloidSpace.val_origin,
      HyperboloidSpace.val_toHyperboloid_ofHyperboloid, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul, zero_add, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, mul_zero]
    have hpos : 0 < 2 * (1 + Real.sqrt 2) := by positivity
    have hnz : Real.sqrt (2 * (1 + Real.sqrt 2)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp [hnz]
    rw [Real.sq_sqrt hpos.le]
    ring
  have hsq_eq : ((1 + Real.sqrt 2) / 2) ^ 2 = 3 / 2 := by
    rw [← hcosh_m, hdist_flat, hcosh_half_sq]
  have hsqrt2 : Real.sqrt 2 = 3 / 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linarith
  have h89 : (2 : ℝ) = 9 / 4 := by
    rw [← Real.sq_sqrt zero_le_two, hsqrt2]
    norm_num
  norm_num at h89

/-- Negative witness: for any real inner product space `E` with `1 < Module.rank ℝ E` and any
reversible geodesic bicombing `ℬ` on `HyperboloidSpace E`, `ℬ` is not `ℬ`-linearly
isometric to a convex subset of any real Banach space. -/
theorem not_isIsometricToBanachLinearSubset_hyperboloidSpace {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : 1 < Module.rank ℝ E)
    (ℬ : ReversibleBicombing (HyperboloidSpace E)) :
    ¬ ℬ.IsIsometricToBanachLinearSubset := by
  rintro ⟨B, _, _, _, φ, hφ, -, hlin⟩
  let _ : IsBusemannSpace (HyperboloidSpace E) := HyperboloidSpace.isBusemannSpace
  refine hyperboloid_not_linear_midpoints hE hφ fun p ↦ ?_
  have hm_b : IsMetricMidpoint HyperboloidSpace.origin
      (ℬ HyperboloidSpace.origin p (1 / 2)) p := ℬ.isMetricMidpoint_half _ _
  have hm_h : IsMetricMidpoint HyperboloidSpace.origin
      (HyperboloidSpace.midpoint HyperboloidSpace.origin p) p :=
    isMetricMidpoint_iff.2 ⟨HyperboloidSpace.dist_midpoint_left _ _,
      by rw [dist_comm, HyperboloidSpace.midpoint_comm,
        HyperboloidSpace.dist_midpoint_left, dist_comm]⟩
  have heq : HyperboloidSpace.midpoint HyperboloidSpace.origin p =
      ℬ HyperboloidSpace.origin p (1 / 2) :=
    (eq_busemannMidpoint_of_isMetricMidpoint hm_h).trans
      (eq_busemannMidpoint_of_isMetricMidpoint hm_b).symm
  rw [heq, hlin _ _ ⟨by norm_num, by norm_num⟩]
  congr 2; norm_num

/-- Negative witness: for any real inner product space `E` with `1 < Module.rank ℝ E`, the
Lorentzian hyperbolic space `HyperboloidSpace E` is not isometric to a convex subset of any
strictly convex real normed space. -/
theorem not_isIsometricToStrictlyConvexSubset_hyperboloidSpace {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : 1 < Module.rank ℝ E) :
    ¬ IsIsometricToStrictlyConvexSubset (HyperboloidSpace E) := by
  rintro ⟨V, _, _, _, φ, hφ, -⟩
  refine hyperboloid_not_linear_midpoints hE hφ fun p ↦ ?_
  have hm : IsMetricMidpoint (φ HyperboloidSpace.origin)
      (φ (HyperboloidSpace.midpoint HyperboloidSpace.origin p)) (φ p) :=
    hφ.isMetricMidpoint_iff.2 <| isMetricMidpoint_iff.2
      ⟨HyperboloidSpace.dist_midpoint_left _ _,
        by rw [dist_comm, HyperboloidSpace.midpoint_comm,
          HyperboloidSpace.dist_midpoint_left, dist_comm]⟩
  rw [eq_midpoint_of_dist_eq_half hm.dist_left hm.dist_right, midpoint_eq_smul_add, invOf_eq_inv,
    smul_add]
  norm_num

/-- Concrete specialization: the hyperbolic plane
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is not `ℬ`-linearly isometric to a convex
subset of any real Banach space for any reversible bicombing `ℬ`. -/
theorem not_isIsometricToBanachLinearSubset_hyperboloidSpace_fin_two
    (ℬ : ReversibleBicombing (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))) :
    ¬ ℬ.IsIsometricToBanachLinearSubset := by
  refine not_isIsometricToBanachLinearSubset_hyperboloidSpace ?_ ℬ
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.mk_eq_rank''.symm]
  norm_num

/-- Concrete specialization: the hyperbolic plane
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is not isometric to a convex subset of any
strictly convex real normed space. -/
theorem not_isIsometricToStrictlyConvexSubset_hyperboloidSpace_fin_two :
    ¬ IsIsometricToStrictlyConvexSubset (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) := by
  refine not_isIsometricToStrictlyConvexSubset_hyperboloidSpace ?_
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.mk_eq_rank''.symm]
  norm_num

end Metric
