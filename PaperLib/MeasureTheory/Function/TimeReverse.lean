/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interval Time-Reversal Calculus and $L^2$ Isometric Involution

Pointwise time-reversal calculus on finite intervals $[0, T]$ for vector-valued functions
`f : ℝ → E`, including algebraic laws, measure preservation of `t ↦ T - t` on `(0, T]`,
`MemLp` and Bochner interval-integral invariance, first- and second-order derivative chain rules,
and the involutive linear isometric equivalence on `Lp E 2 (volume.restrict (Ioc 0 T))`. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.timeReverse`: the pointwise time-reversal involution `t ↦ f (T - t)`.
* `PaperLib.MeasureTheory.timeReverseLp`: time-reversal as an involutive real-linear isometric
  equivalence on `Lp E 2 (volume.restrict (Ioc 0 T))`.

## Main results

* `PaperLib.MeasureTheory.timeReverse_involutive`, `PaperLib.MeasureTheory.timeReverse_timeReverse`:
  involution property of `timeReverse T`.
* `PaperLib.MeasureTheory.measurePreserving_sub_left_Ioc`: affine reflection `t ↦ T - t` preserves
  `volume.restrict (Ioc 0 T)`.
* `PaperLib.MeasureTheory.memLp_timeReverse_Ioc_iff`: `timeReverse T` preserves membership in
  `MemLp · p (volume.restrict (Ioc 0 T))` for all `p : ℝ≥0∞`.
* `PaperLib.MeasureTheory.integral_norm_sq_timeReverse`,
  `PaperLib.MeasureTheory.intervalIntegral_timeReverse`: invariance of Bochner interval integrals
  and squared-norm integrals on `[0, T]`.
* `PaperLib.MeasureTheory.hasDerivAt_timeReverse`,
  `PaperLib.MeasureTheory.hasDerivAt_second_timeReverse`: first- and second-order derivative chain
  rules under time-reversal.
* `PaperLib.MeasureTheory.timeReverseLp_symm`, `PaperLib.MeasureTheory.timeReverseLp_timeReverseLp`,
  `PaperLib.MeasureTheory.coeFn_timeReverseLp`: involution and almost-everywhere evaluation API
  for `timeReverseLp`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  New York, 2010, DOI `10.1007/978-0-387-70914-7`.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Springer, Berlin, 1973, DOI `10.1007/978-3-642-65393-3`.
* J.-L. Lions and W. A. Strauss, *Some non-linear evolution equations*, Bull. Soc. Math. France
  93 (1965), 43–96, DOI `10.24033/bsmf.1616`.

## Tags

time reversal, affine reflection, Bochner integral, Lp space, linear isometry, involution
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

section TimeReverse

variable {E : Type*}

/-- The time-reversal involution on `[0, T]` sending `f` to `t ↦ f (T - t)`. -/
@[expose] def timeReverse (T : ℝ) (f : ℝ → E) (t : ℝ) : E := f (T - t)

/-- Evaluation formula for `timeReverse`. -/
@[simp, grind =] theorem timeReverse_apply (T : ℝ) (f : ℝ → E) (t : ℝ) :
    timeReverse T f t = f (T - t) := rfl

/-- Applying `timeReverse T` twice recovers the original function. -/
@[simp, grind =] theorem timeReverse_timeReverse (T : ℝ) (f : ℝ → E) :
    timeReverse T (timeReverse T f) = f := by
  ext t
  simp only [timeReverse_apply, sub_sub_cancel]

/-- `timeReverse T` is an involution on functions `ℝ → E`. -/
theorem timeReverse_involutive (T : ℝ) : Function.Involutive (timeReverse (E := E) T) :=
  timeReverse_timeReverse T

/-- `timeReverse T` fixes the zero function. -/
@[simp] theorem timeReverse_zero [Zero E] (T : ℝ) : timeReverse T (0 : ℝ → E) = 0 := rfl

/-- `timeReverse T` distributes over pointwise addition. -/
@[simp] theorem timeReverse_add [Add E] (T : ℝ) (f g : ℝ → E) :
    timeReverse T (f + g) = timeReverse T f + timeReverse T g := rfl

/-- `timeReverse T` distributes over pointwise subtraction. -/
@[simp] theorem timeReverse_sub [Sub E] (T : ℝ) (f g : ℝ → E) :
    timeReverse T (f - g) = timeReverse T f - timeReverse T g := rfl

/-- `timeReverse T` commutes with pointwise negation. -/
@[simp] theorem timeReverse_neg [Neg E] (T : ℝ) (f : ℝ → E) :
    timeReverse T (-f) = -timeReverse T f := rfl

/-- `timeReverse T` commutes with real scalar multiplication. -/
@[simp] theorem timeReverse_smul [SMul ℝ E] (T c : ℝ) (f : ℝ → E) :
    timeReverse T (c • f) = c • timeReverse T f := rfl

/-- Reflection `t ↦ T - t` preserves `volume.restrict (Ioc 0 T)`. -/
theorem measurePreserving_sub_left_Ioc (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t)
      (volume.restrict (Ioc 0 T)) (volume.restrict (Ioc 0 T)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  simpa only [Measure.restrict_congr_set Ioo_ae_eq_Ioc] using hmp

variable [NormedAddCommGroup E]

/-- `timeReverse T` preserves membership in `MemLp · p (volume.restrict (Ioc 0 T))`. -/
theorem memLp_timeReverse_Ioc_iff {f : ℝ → E} {T : ℝ} {p : ℝ≥0∞} :
    MemLp (timeReverse T f) p (volume.restrict (Ioc 0 T)) ↔
      MemLp f p (volume.restrict (Ioc 0 T)) := by
  have hmp := measurePreserving_sub_left_Ioc T
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_measurePreserving hmp⟩
  exact (show (timeReverse T f) ∘ (fun t ↦ T - t) = f by
    ext t
    simp only [Function.comp_apply, timeReverse_apply, sub_sub_cancel]) ▸
    h.comp_measurePreserving hmp

/-- `timeReverse T` preserves the $L^2(0, T)$ squared norm integral. -/
theorem integral_norm_sq_timeReverse (T : ℝ) (f : ℝ → E) :
    ∫ t in (0 : ℝ)..T, ‖timeReverse T f t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  simpa only [timeReverse_apply, sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (fun t ↦ ‖f t‖ ^ 2) T (a := 0) (b := T)

variable [NormedSpace ℝ E]

/-- First-order chain rule for `timeReverse`: the derivative flips sign. -/
theorem hasDerivAt_timeReverse {f : ℝ → E} {f' : E} {T t : ℝ} (hf : HasDerivAt f f' (T - t)) :
    HasDerivAt (timeReverse T f) (-f') t := by
  have h := hf.scomp t ((hasDerivAt_id t).const_sub T)
  rw [neg_one_smul] at h
  exact (show f ∘ (T - ·) = timeReverse T f from rfl) ▸ h

/-- Second-order chain rule for `timeReverse`: the second derivative preserves sign. -/
theorem hasDerivAt_second_timeReverse {f f' : ℝ → E} {f'' : E} {T t : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f'' (T - t)) :
    HasDerivAt (fun s ↦ deriv (timeReverse T f) s) f'' t := by
  have hd : (fun s ↦ deriv (timeReverse T f) s) = -timeReverse T f' :=
    funext fun s ↦ (hasDerivAt_timeReverse (hf (T - s))).deriv
  rw [hd]
  simpa only [neg_neg] using (hasDerivAt_timeReverse hf').neg

/-- Interval-integral invariance under `timeReverse T` on `[0, T]`. -/
theorem intervalIntegral_timeReverse (T : ℝ) (f : ℝ → E) :
    ∫ t in (0 : ℝ)..T, timeReverse T f t = ∫ t in (0 : ℝ)..T, f t := by
  simpa only [timeReverse_apply, sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left f T (a := 0) (b := T)

/-- Time-reversal as an involutive linear isometric equivalence on
`Lp E 2 (volume.restrict (Ioc 0 T))`. -/
def timeReverseLp (T : ℝ) :
    Lp E 2 (volume.restrict (Ioc 0 T)) ≃ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ioc 0 T)) :=
  let mp := measurePreserving_sub_left_Ioc T
  let F := Lp.compMeasurePreserving (E := E) (p := 2) (fun t ↦ T - t) mp
  have hinv : ∀ g : Lp E 2 (volume.restrict (Ioc 0 T)), F (F g) = g := fun g ↦ Lp.ext (by
    filter_upwards [Lp.coeFn_compMeasurePreserving (F g) mp,
      mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g mp)] with t h1 h2
    simpa only [F, Function.comp_apply, sub_sub_cancel] using h1.trans h2)
  { toFun := F, invFun := F, left_inv := hinv, right_inv := hinv
    map_add' := fun g₁ g₂ ↦ F.map_add g₁ g₂
    map_smul' := fun c g ↦ Lp.ext (by
      rw [RingHom.id_apply]
      filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) mp, Lp.coeFn_smul c (F g),
        mp.quasiMeasurePreserving.ae (Lp.coeFn_smul c g),
        Lp.coeFn_compMeasurePreserving g mp] with t h1 h2 h3 h4
      change (Lp.compMeasurePreserving (fun t ↦ T - t) mp (c • g) : ℝ → E) t =
        (c • (Lp.compMeasurePreserving (fun t ↦ T - t) mp g) : Lp E 2 _) t
      rw [h1, Function.comp_apply, h3, Pi.smul_apply, h2, Pi.smul_apply, h4, Function.comp_apply])
    norm_map' := fun g ↦ Lp.norm_compMeasurePreserving g mp }

/-- `timeReverseLp T` is its own inverse. -/
@[simp] theorem timeReverseLp_symm (T : ℝ) :
    (timeReverseLp (E := E) T).symm = timeReverseLp T := by
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Applying `timeReverseLp T` twice is the identity. -/
@[simp] theorem timeReverseLp_timeReverseLp (T : ℝ) (g : Lp E 2 (volume.restrict (Ioc 0 T))) :
    timeReverseLp T (timeReverseLp T g) = g := (timeReverseLp T).left_inv g

/-- Almost-everywhere evaluation formula for `timeReverseLp`. -/
theorem coeFn_timeReverseLp (T : ℝ) (g : Lp E 2 (volume.restrict (Ioc 0 T))) :
    (timeReverseLp T g : ℝ → E) =ᵐ[volume.restrict (Ioc 0 T)] timeReverse T g :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_left_Ioc T)

end TimeReverse

end PaperLib.MeasureTheory
