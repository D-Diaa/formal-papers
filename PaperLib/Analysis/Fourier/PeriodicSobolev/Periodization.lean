/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.GibbsWeighted

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spatial Periodization on the Unit Flat Torus

This module defines $k$-fold spatial periodization `torusPeriodize k f q = f (k • q)` on the unit
$d$-dimensional additive flat torus `UnitAddTorus (Fin d)`, establishes its monoid-action
identities under frequency multiplication, and proves that it preserves continuity and lifted
$C^m$-regularity (`IsTorusContDiff`).

## Main definitions

* `PaperLib.UnitAddTorus.torusPeriodize`: $k$-fold spatial periodization of a map on
  `UnitAddTorus (Fin d)` via pullback along `q ↦ k • q`.

## Main results

* `PaperLib.UnitAddTorus.torusPeriodize_apply`: pointwise evaluation formula for `torusPeriodize`.
* `PaperLib.UnitAddTorus.torusPeriodize_zero`: $0$-fold periodization collapses to the constant
  function `f 0`.
* `PaperLib.UnitAddTorus.torusPeriodize_one`: $1$-fold periodization is the identity.
* `PaperLib.UnitAddTorus.torusPeriodize_mul`: multiplicative composition law
  `torusPeriodize (m * n) f = torusPeriodize m (torusPeriodize n f)`.
* `PaperLib.UnitAddTorus.continuous_torusPeriodize`: spatial periodization preserves continuity.
* `PaperLib.UnitAddTorus.isTorusContDiff_torusPeriodize`: spatial periodization preserves lifted
  $C^m$-smoothness on `UnitAddTorus (Fin d)`.

## References

* V. I. Bogachev, *Measure Theory, Vol. I*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* R. Holley and D. Stroock, *Logarithmic Sobolev inequalities and stochastic Ising models*,
  Journal of Statistical Physics **46** (1987), no. 5–6, 1159–1194,
  DOI `10.1007/bf01011161`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

public section

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-- The $k$-fold spatial periodization of a function `f` on `UnitAddTorus (Fin d)`, defined by
pulling back along the $k$-fold additive multiplication map `q ↦ k • q`. -/
def torusPeriodize {d : ℕ} {α : Type*} (k : ℕ) (f : UnitAddTorus (Fin d) → α)
    (q : UnitAddTorus (Fin d)) : α :=
  f (k • q)

/-- Pointwise evaluation of `torusPeriodize`. -/
@[simp]
theorem torusPeriodize_apply {d : ℕ} {α : Type*} (k : ℕ) (f : UnitAddTorus (Fin d) → α)
    (q : UnitAddTorus (Fin d)) :
    torusPeriodize k f q = f (k • q) := by
  rfl

/-- Zero-fold spatial periodization is the constant function with value `f 0`. -/
@[simp]
theorem torusPeriodize_zero {d : ℕ} {α : Type*} (f : UnitAddTorus (Fin d) → α) :
    torusPeriodize 0 f = fun _ ↦ f 0 := by
  ext q
  simp only [torusPeriodize_apply, zero_smul]

/-- One-fold spatial periodization leaves a function unchanged. -/
@[simp]
theorem torusPeriodize_one {d : ℕ} {α : Type*} (f : UnitAddTorus (Fin d) → α) :
    torusPeriodize 1 f = f := by
  ext q
  simp only [torusPeriodize_apply, one_smul]

/-- Spatial periodization is compatible with multiplication of frequency factors. -/
theorem torusPeriodize_mul {d : ℕ} {α : Type*} (m n : ℕ) (f : UnitAddTorus (Fin d) → α) :
    torusPeriodize (m * n) f = torusPeriodize m (torusPeriodize n f) := by
  ext q
  simp only [torusPeriodize_apply, mul_nsmul]

/-- Spatial periodization preserves continuity on `UnitAddTorus (Fin d)`. -/
@[fun_prop]
theorem continuous_torusPeriodize {d : ℕ} {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : UnitAddTorus (Fin d) → α} (hf : Continuous f) :
    Continuous (torusPeriodize k f) := by
  exact hf.comp (continuous_id.nsmul k)

private theorem nsmul_torusProj {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    k • torusProj d x = torusProj d ((k : ℝ) • x) := by
  ext i
  rw [Pi.smul_apply, torusProj_apply, torusProj_apply, PiLp.smul_apply, smul_eq_mul,
    ← nsmul_eq_mul, ← QuotientAddGroup.mk_nsmul]

/-- Spatial periodization preserves lifted $C^m$-smoothness on `UnitAddTorus (Fin d)`. -/
theorem isTorusContDiff_torusPeriodize {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : WithTop ℕ∞} {k : ℕ} {f : UnitAddTorus (Fin d) → E}
    (hf : IsTorusContDiff m f) :
    IsTorusContDiff m (torusPeriodize k f) := by
  rw [isTorusContDiff_iff] at hf ⊢
  have hcomp : torusPeriodize k f ∘ torusProj d =
      (f ∘ torusProj d) ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • x := by
    ext x
    simp only [Function.comp_apply, torusPeriodize_apply, nsmul_torusProj]
  rw [hcomp]
  exact hf.comp (contDiff_id.const_smul (k : ℝ))

end PaperLib.UnitAddTorus

end
