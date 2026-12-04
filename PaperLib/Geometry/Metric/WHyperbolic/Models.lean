/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Metric.WHyperbolic.Basic

import PaperLib.Geometry.Metric.CATNegOne
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Canonical $W$-Hyperbolic Models: $\mathrm{CAT}(0)$, Hyperbolic, and $\ell^1$ Spaces

This module (`PaperLib.Geometry.Metric.WHyperbolic.Models`) instantiates
`PaperLib.Metric.WSpaceStructure` and `PaperLib.Metric.WSpaceStructure.IsWHyperbolic` on
canonical geometric spaces over `PaperLib.Geometry.Metric.Hadamard` and
`PaperLib.Geometry.Metric.WHyperbolic.Basic`:

- $\mathrm{CAT}(0)$ metric spaces (`WSpaceStructure.ofCATZeroSpace`), including the equivalence
  between `IsConvex` and `Metric.IsGeodesicallyConvex` and the Bruhat--Tits comparison
  inequalities along `W.combo`.
- Concrete intended-domain positive and separation witnesses: `EuclideanSpace ℝ (Fin 2)`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` (genuine non-flat
    $\mathrm{CAT}(0)$ and
  $W$-hyperbolic space), and `WithLp 1 (ℝ × ℝ)` (normed $W$-hyperbolic space failing the
  $\mathrm{CAT}(0)$ CN inequality).

## Main declarations

- `PaperLib.Metric.WSpaceStructure.ofCATZeroSpace`,
  `PaperLib.Metric.WSpaceStructure.instIsWHyperbolicOfCATZeroSpace`
- `PaperLib.Metric.WSpaceStructure.isConvex_ofCATZeroSpace_iff`
- `PaperLib.Metric.WSpaceStructure.dist_sq_ofCATZeroSpace_le`,
  `PaperLib.Metric.WSpaceStructure.dist_sq_midpoint_ofCATZeroSpace_le`
- `PaperLib.Metric.exists_wHyperbolic_hyperboloid`
- `PaperLib.Metric.not_cn_withLp_one_prod_real`
-/

public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Metric Set

namespace PaperLib.Metric

namespace WSpaceStructure

section CATZero

/-- Canonical $W$-hyperbolic structure on any $\mathrm{CAT}(0)$ metric space via
`TauCeti.catZeroGeodesic`. -/
noncomputable def ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    WSpaceStructure X where
  combo x y t := TauCeti.catZeroGeodesic x y t

@[simp, grind =]
theorem ofCATZeroSpace_combo (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (x y : X) (t : ℝ) : (ofCATZeroSpace X).combo x y t = TauCeti.catZeroGeodesic x y t := by
  rfl

/-- Every $\mathrm{CAT}(0)$ metric space with `ofCATZeroSpace` is $W$-hyperbolic. -/
instance instIsWHyperbolicOfCATZeroSpace (X : Type*) [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] : (ofCATZeroSpace X).IsWHyperbolic where
  dist_combo_le z x y {t} ht := by
    have h := (TauCeti.isGeodesicSegment_const z).dist_le_add
      (TauCeti.isGeodesicSegment_catZeroGeodesic x y) ht
    simpa only [ofCATZeroSpace_combo] using h
  dist_combo_combo_left x y {s t} hs ht :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_eq s hs t ht
  combo_symm x y {t} ht := by
    have hrev : TauCeti.IsGeodesicSegment (fun s ↦ TauCeti.catZeroGeodesic y x (1 - s)) x y :=
      (TauCeti.isGeodesicSegment_catZeroGeodesic y x).reverse
    exact (hrev.eq_catZeroGeodesic ht).symm
  dist_combo_combo_le x z y w {t} ht :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic x z).dist_le_add
      (TauCeti.isGeodesicSegment_catZeroGeodesic y w) ht

/-- On a $\mathrm{CAT}(0)$ metric space, `(ofCATZeroSpace X).IsConvex C` coincides with
`Metric.IsGeodesicallyConvex C`. -/
theorem isConvex_ofCATZeroSpace_iff {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {C : Set X} : (ofCATZeroSpace X).IsConvex C ↔ IsGeodesicallyConvex C := by
  rw [WSpaceStructure.isConvex_iff, isGeodesicallyConvex_iff]
  refine ⟨fun hC γ x y hγ hx hy t ht ↦ ?_, fun hC x hx y hy t ht ↦ ?_⟩
  · rw [hγ.eq_catZeroGeodesic ht]
    exact hC hx hy ht
  · exact hC (TauCeti.isGeodesicSegment_catZeroGeodesic x y) hx hy t ht

/-- Comparison inequality along `ofCATZeroSpace` segments in a $\mathrm{CAT}(0)$ metric space:
`d(z, W(x, y, t))² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`. -/
theorem dist_sq_ofCATZeroSpace_le {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (z x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z ((ofCATZeroSpace X).combo x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_sq_le z ht

/-- Bruhat--Tits midpoint CN inequality for `ofCATZeroSpace` at $t = 1/2$:
`d(z, W(x, y, 1/2))² ≤ (1/2) d(z, x)² + (1/2) d(z, y)² - (1/4) d(x, y)²`. -/
theorem dist_sq_midpoint_ofCATZeroSpace_le {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (z x y : X) :
    dist z ((ofCATZeroSpace X).combo x y (1 / 2)) ^ 2 ≤
      (1 / 2 : ℝ) * dist z x ^ 2 + (1 / 2 : ℝ) * dist z y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2 := by
  have h := dist_sq_ofCATZeroSpace_le z x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

end CATZero

end WSpaceStructure

section Witnesses

/-- Non-flat intended-domain witness: the $2$-dimensional hyperbolic space
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is a complete
  $\mathrm{CAT}(0)$ and
$W$-hyperbolic space. -/
theorem exists_wHyperbolic_hyperboloid :
    ∃ W : WSpaceStructure (PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin
      2))),
      W.IsWHyperbolic :=
  ⟨WSpaceStructure.ofCATZeroSpace _, inferInstance⟩

/-- Separation witness between $W$-hyperbolic spaces and $\mathrm{CAT}(0)$ spaces: the $\ell^1$
plane `WithLp 1 (ℝ × ℝ)` carries its canonical normed $W$-hyperbolic structure yet fails the
$\mathrm{CAT}(0)$ CN inequality at $x = (1, 0)$, $y = (0, 1)$, $z = (0, 0)$. -/
theorem not_cn_withLp_one_prod_real :
    let W := WSpaceStructure.ofNormedSpace (WithLp 1 (ℝ × ℝ))
    let x : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 0)
    let y : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 1)
    let z : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 0)
    W.IsWHyperbolic ∧
      (1 / 2 : ℝ) * dist z x ^ 2 + (1 / 2 : ℝ) * dist z y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2 <
        dist z (W.combo x y (1 / 2)) ^ 2 := by
  intro W x y z
  refine ⟨inferInstance, ?_⟩
  have hd (u v : WithLp 1 (ℝ × ℝ)) : dist u v = |u.fst - v.fst| + |u.snd - v.snd| := by
    simpa [Real.dist_eq] using WithLp.prod_dist_eq_add (p := 1) (by norm_num) u v
  have hcombo : W.combo x y (1 / 2) = WithLp.toLp 1 ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    rw [WithLp.ext_iff]
    ext <;> simp [W, x, y]; norm_num
  rw [hcombo, hd, hd, hd, hd]
  simp [x, y, z]
  norm_num

end Witnesses

end PaperLib.Metric
