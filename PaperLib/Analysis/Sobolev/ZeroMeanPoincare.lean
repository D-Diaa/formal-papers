/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# Zero-Mean Sobolev Spaces, Poincaré Constants, and Filonov's Inequality

This module develops the zero-mean Sobolev space `H¹_∅(Ω)` on open domains `Ω ⊆ ℝ^d` and
proves Filonov's inequality `(C⁻¹) ^ 2 ≤ κ` relating any zero-mean Poincaré constant `C > 0`
to every Dirichlet eigenvalue `κ` of `-Δ` under standard Lean axioms, with mean-value orthogonal
decomposition, nontriviality, attainment on bounded connected Lipschitz domains, and a witness.

## Main declarations

Core API: `h1ZeroMeanSubmodule`, `H1ZeroMean`, `completeSpace_h1ZeroMean`, `meanValue`,
`zeroMeanPart`, `decomposeZeroMean`, `IsZeroMeanPoincareConstant`, `zeroMeanPoincareConst`,
and Filonov's inequality `inv_sq_zeroMeanPoincareConst_le_firstDirichletEigenvalue`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace SobolevZeroMean

open TauCeti TauCeti.PDE

/-! ### Section 1: Zero-Mean Sobolev Subspace `H¹_∅(Ω)` -/

section ZeroMeanSubspace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The linear subspace of `W^{1,2}(Ω)` consisting of functions whose value component lies in
`TauCeti.PDE.l2ZeroMeanSubmodule Ω` (integrable on `Ω` with vanishing integral). -/
def h1ZeroMeanSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (W1p volume Ω 2) :=
  (l2ZeroMeanSubmodule Ω).comap (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap

/-- Unfolding identity for `SobolevZeroMean.h1ZeroMeanSubmodule`. -/
theorem h1ZeroMeanSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    h1ZeroMeanSubmodule Ω = (l2ZeroMeanSubmodule Ω).comap
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap := by rfl

/-- Membership in `h1ZeroMeanSubmodule Ω` in terms of `l2ZeroMeanSubmodule Ω`. -/
theorem mem_h1ZeroMeanSubmodule_iff (w : W1p volume Ω 2) :
    w ∈ h1ZeroMeanSubmodule Ω ↔ W1p.value w ∈ l2ZeroMeanSubmodule Ω := by
  rw [h1ZeroMeanSubmodule, Submodule.mem_comap, ContinuousLinearMap.coe_coe, W1p.valueL_apply]

/-- Any element of `h1ZeroMeanSubmodule Ω` has integrable value with vanishing integral on `Ω`. -/
theorem integral_value_eq_zero_of_mem_h1ZeroMeanSubmodule {w : W1p volume Ω 2}
    (hw : w ∈ h1ZeroMeanSubmodule Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value w x = 0 :=
  ((mem_l2ZeroMeanSubmodule_iff _).mp ((mem_h1ZeroMeanSubmodule_iff w).mp hw)).2

/-- On an open domain of finite measure, membership in `h1ZeroMeanSubmodule Ω` is equivalent to
vanishing of `∫ x in Ω, W1p.value w x`. -/
theorem mem_h1ZeroMeanSubmodule_iff_of_measure_lt_top
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (w : W1p volume Ω 2) :
    w ∈ h1ZeroMeanSubmodule Ω ↔
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value w x = 0 := by
  rw [mem_h1ZeroMeanSubmodule_iff, mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin]

/-- The zero-mean Sobolev space `H¹_∅(Ω)` as the subtype of `h1ZeroMeanSubmodule Ω`. -/
abbrev H1ZeroMean (Ω : Opens (EuclideanSpace ℝ (Fin d))) := ↥(h1ZeroMeanSubmodule Ω)

/-- On an open domain of finite measure, `h1ZeroMeanSubmodule Ω` is closed in `W^{1,2}(Ω)`. -/
theorem isClosed_h1ZeroMeanSubmodule (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    IsClosed (h1ZeroMeanSubmodule Ω : Set (W1p volume Ω 2)) :=
  (isClosed_l2ZeroMeanSubmodule hfin).preimage W1p.valueL.continuous

/-- On an open domain of finite measure, `H¹_∅(Ω)` is a complete Hilbert space. Kept as a
theorem rather than a global subtype instance. -/
theorem completeSpace_h1ZeroMean (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    CompleteSpace (H1ZeroMean Ω) :=
  (isClosed_h1ZeroMeanSubmodule hfin).completeSpace_coe

/-- The canonical isometric continuous linear inclusion `H¹_∅(Ω) → W^{1,2}(Ω)`. -/
def h1ZeroMeanInclL : H1ZeroMean Ω →L[ℝ] W1p volume Ω 2 := (h1ZeroMeanSubmodule Ω).subtypeL

/-- Unfolding identity for `SobolevZeroMean.h1ZeroMeanInclL`. -/
theorem h1ZeroMeanInclL_def :
    (h1ZeroMeanInclL : H1ZeroMean Ω →L[ℝ] W1p volume Ω 2) =
      (h1ZeroMeanSubmodule Ω).subtypeL := by rfl

@[simp] theorem h1ZeroMeanInclL_apply (w : H1ZeroMean Ω) :
    h1ZeroMeanInclL w = (w : W1p volume Ω 2) := by rfl

/-- The inclusion `H¹_∅(Ω) → W^{1,2}(Ω)` preserves the Hilbert inner product. -/
theorem inner_h1ZeroMeanInclL (u v : H1ZeroMean Ω) :
    ⟪h1ZeroMeanInclL u, h1ZeroMeanInclL v⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

/-- The inclusion `H¹_∅(Ω) → W^{1,2}(Ω)` is an isometry. -/
theorem norm_h1ZeroMeanInclL (w : H1ZeroMean Ω) : ‖h1ZeroMeanInclL w‖ = ‖w‖ := by rfl

end ZeroMeanSubspace

/-! ### Section 2: Mean Value and Zero-Mean Orthogonal Decomposition -/

section MeanDecomposition

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The continuous linear mean-value functional `u ↦ ⨍_Ω u` on `W^{1,2}(Ω)` when `Ω` has finite
Lebesgue measure. -/
def meanValueL (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    W1p volume Ω 2 →L[ℝ] ℝ :=
  ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹) •
    ((setIntegralLp (𝕜 := ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (by simpa using hfin)).comp W1p.valueL)

/-- Unfolding identity for `SobolevZeroMean.meanValueL`. -/
theorem meanValueL_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    meanValueL hfin = ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹) •
      ((setIntegralLp (𝕜 := ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (by simpa using hfin)).comp W1p.valueL) := by rfl

/-- The domain average `⨍_Ω u` of a Sobolev function `u ∈ W^{1,2}(Ω)` on a finite-measure open
set `Ω`. -/
def meanValue (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (u : W1p volume Ω 2) : ℝ :=
  meanValueL hfin u

@[simp] theorem meanValueL_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : meanValueL hfin u = meanValue hfin u := by rfl

/-- Unfolding identity relating `SobolevZeroMean.meanValue` to `MeasureTheory.setAverage`. -/
theorem meanValue_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) :
    meanValue hfin u = ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x := by
  simp only [meanValue, meanValueL, smul_apply, ContinuousLinearMap.comp_apply,
    W1p.valueL_apply, setIntegralLp_apply, smul_eq_mul]
  rw [setAverage_eq, smul_eq_mul, Measure.real_def,
    Measure.restrict_restrict Ω.isOpen.measurableSet, inter_self]

@[simp] theorem meanValue_zero (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    meanValue hfin (0 : W1p volume Ω 2) = 0 := map_zero (meanValueL hfin)

@[simp] theorem meanValue_add (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u v : W1p volume Ω 2) : meanValue hfin (u + v) = meanValue hfin u + meanValue hfin v :=
  map_add (meanValueL hfin) u v

@[simp] theorem meanValue_neg (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : meanValue hfin (-u) = -meanValue hfin u := map_neg (meanValueL hfin) u

@[simp] theorem meanValue_sub (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u v : W1p volume Ω 2) : meanValue hfin (u - v) = meanValue hfin u - meanValue hfin v :=
  map_sub (meanValueL hfin) u v

@[simp] theorem meanValue_smul (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (c : ℝ) (u : W1p volume Ω 2) : meanValue hfin (c • u) = c * meanValue hfin u :=
  map_smul (meanValueL hfin) c u

/-- Functions in `h1ZeroMeanSubmodule Ω` have zero mean value. -/
theorem meanValue_eq_zero_of_mem (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {w : W1p volume Ω 2} (hw : w ∈ h1ZeroMeanSubmodule Ω) : meanValue hfin w = 0 := by
  rw [meanValue_def, setAverage_eq, integral_value_eq_zero_of_mem_h1ZeroMeanSubmodule hw,
    smul_zero]

private lemma mem_h1ZeroMeanSubmodule_of_meanValue_eq_zero
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {w : W1p volume Ω 2} (hw : meanValue hfin w = 0) : w ∈ h1ZeroMeanSubmodule Ω := by
  rw [meanValue_def, setAverage_eq, smul_eq_mul] at hw
  rw [mem_h1ZeroMeanSubmodule_iff_of_measure_lt_top hfin]
  have hvol := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  exact (mul_eq_zero.mp hw).resolve_left
    (inv_ne_zero (by simpa [Measure.real_def] using hvol.ne'))

private theorem constW1p_zero (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    constW1p hfin 0 = 0 := W1p.ext_value <| Lp.ext <| by
  filter_upwards [value_constW1p_ae hfin 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
  rw [hx, ← W1p.valueL_apply (0 : W1p volume Ω 2), map_zero] at *; exact h0.symm

private def constW1pL (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    ℝ →L[ℝ] W1p volume Ω 2 :=
  LinearMap.mkContinuous
    { toFun := constW1p hfin
      map_add' := fun a b ↦ W1p.ext_value <| Lp.ext <| by
        filter_upwards [value_constW1p_ae hfin (a + b), value_constW1p_ae hfin a,
          value_constW1p_ae hfin b, W1p.value_add_ae (constW1p hfin a) (constW1p hfin b)]
          with x hab ha hb hadd; rw [hab, hadd, Pi.add_apply, ha, hb]
      map_smul' := fun c a ↦ W1p.ext_value <| Lp.ext <| by
        dsimp only [RingHom.id_apply]
        filter_upwards [value_constW1p_ae hfin (c • a), value_constW1p_ae hfin a,
          W1p.value_smul_ae c (constW1p hfin a)] with x hca ha hsm
        rw [hca, hsm, Pi.smul_apply, ha] }
    ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal.sqrt) fun c ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_constW1p_sq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.norm_eq_abs,
        sq_abs, mul_comm]

/-- On a nonempty finite-measure open set, the mean value of the constant Sobolev function `c`
is `c`. -/
@[simp] theorem meanValue_constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (c : ℝ) :
    meanValue hfin (constW1p hfin c) = c := by
  have hvol := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  rw [meanValue_def, setAverage_eq, integral_congr_ae (value_constW1p_ae hfin c),
    setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def, ← mul_assoc,
    inv_mul_cancel₀ hvol.ne', one_mul]

/-- The continuous linear projection of `W^{1,2}(Ω)` onto `H¹_∅(Ω)` sending `u` to
`u - constW1p (meanValue u)` on a finite-measure open set `Ω`. -/
def zeroMeanPartL (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  ContinuousLinearMap.id ℝ (W1p volume Ω 2) - (constW1pL hfin).comp (meanValueL hfin)

/-- The zero-mean part `u - constW1p (meanValue u)` of a Sobolev function `u ∈ W^{1,2}(Ω)`. -/
def zeroMeanPart (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : W1p volume Ω 2 := zeroMeanPartL hfin u

@[simp] theorem zeroMeanPartL_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : zeroMeanPartL hfin u = zeroMeanPart hfin u := by rfl

/-- Unfolding identity for `SobolevZeroMean.zeroMeanPart`. -/
theorem zeroMeanPart_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : zeroMeanPart hfin u = u - constW1p hfin (meanValue hfin u) := by rfl

/-- The zero-mean part of every Sobolev function belongs to `h1ZeroMeanSubmodule Ω`. -/
@[simp] theorem zeroMeanPart_mem (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : zeroMeanPart hfin u ∈ h1ZeroMeanSubmodule Ω := by
  rw [mem_h1ZeroMeanSubmodule_iff_of_measure_lt_top hfin, zeroMeanPart_def]
  have hae : (W1p.value (u - constW1p hfin (meanValue hfin u)) : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ W1p.value u x - meanValue hfin u := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value (constW1p hfin (meanValue hfin u))),
      value_constW1p_ae hfin (meanValue hfin u)] with x h1 h2; rw [h1, Pi.sub_apply, h2]
  have : IsFiniteMeasure (volume.restrict (Ω : Set _)) := ⟨by simpa using hfin⟩
  rw [integral_congr_ae hae, integral_sub ((Lp.memLp (W1p.value u)).integrable one_le_two)
    (integrable_const _), setIntegral_const, smul_eq_mul, Measure.real_def]
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · have hvol := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
    rw [meanValue_def, setAverage_eq, smul_eq_mul, Measure.real_def]; field_simp [hvol.ne']; ring

@[simp] theorem meanValue_zeroMeanPart (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : meanValue hfin (zeroMeanPart hfin u) = 0 :=
  meanValue_eq_zero_of_mem hfin (zeroMeanPart_mem hfin u)

@[simp] theorem gradient_zeroMeanPart (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : W1p.gradient (zeroMeanPart hfin u) = W1p.gradient u := by
  rw [zeroMeanPart_def, W1p.gradient_sub, gradient_constW1p, sub_zero]

@[simp] theorem zeroMeanPart_constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (c : ℝ) : zeroMeanPart hfin (constW1p hfin c) = 0 := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · refine W1p.ext_value (Lp.ext ?_)
    rw [ae_eq_bot.mpr (by rw [hempty, Measure.restrict_empty])]; exact Filter.eventually_bot
  · rw [zeroMeanPart_def, meanValue_constW1p hfin hne c, sub_self]

/-- Any function already in `h1ZeroMeanSubmodule Ω` coincides with its zero-mean part. -/
theorem zeroMeanPart_eq_self_of_mem (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {w : W1p volume Ω 2} (hw : w ∈ h1ZeroMeanSubmodule Ω) : zeroMeanPart hfin w = w := by
  rw [zeroMeanPart_def, meanValue_eq_zero_of_mem hfin hw, constW1p_zero, sub_zero]

/-- Canonical decomposition `u = constW1p (meanValue u) + zeroMeanPart u` in `W^{1,2}(Ω)`. -/
theorem decomposeZeroMean (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : W1p volume Ω 2) : u = constW1p hfin (meanValue hfin u) + zeroMeanPart hfin u := by
  rw [zeroMeanPart_def, add_sub_cancel]

/-- The `L²(Ω)` value component of any constant function is orthogonal to that of any zero-mean
Sobolev function. -/
theorem inner_value_constW1p_zeroMeanPart
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) (u : W1p volume Ω 2) :
    ⟪W1p.value (constW1p hfin c), W1p.value (zeroMeanPart hfin u)⟫_ℝ = 0 := by
  rw [W1p.inner_value_eq_setIntegral, integral_congr_ae
      ((value_constW1p_ae hfin c).mono fun x hx ↦
        congrArg (· * W1p.value (zeroMeanPart hfin u) x) hx),
    integral_const_mul,
    integral_value_eq_zero_of_mem_h1ZeroMeanSubmodule (zeroMeanPart_mem hfin u), mul_zero]

/-- Constant functions and zero-mean parts are orthogonal in the `W^{1,2}(Ω)` inner product. -/
theorem inner_constW1p_zeroMeanPart
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) (u : W1p volume Ω 2) :
    ⟪constW1p hfin c, zeroMeanPart hfin u⟫_ℝ = 0 := by
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (mu := volume) (Omega := Ω)
  have hadd := hsq (constW1p hfin c + zeroMeanPart hfin u)
  rw [← W1p.valueL_apply, ← W1p.gradientL_apply, map_add, map_add, W1p.valueL_apply,
    W1p.valueL_apply, W1p.gradientL_apply, W1p.gradientL_apply, norm_add_sq_real,
    norm_add_sq_real, norm_add_sq_real, hsq _, hsq _,
    inner_value_constW1p_zeroMeanPart, gradient_constW1p, inner_zero_left] at hadd
  linarith

/-- Pythagorean decomposition `‖u‖² = ‖constW1p (meanValue u)‖² + ‖zeroMeanPart u‖²` in
`W^{1,2}(Ω)`. -/
theorem norm_sq_eq_norm_constW1p_sq_add_norm_zeroMeanPart_sq
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (u : W1p volume Ω 2) :
    ‖u‖ ^ 2 = ‖constW1p hfin (meanValue hfin u)‖ ^ 2 + ‖zeroMeanPart hfin u‖ ^ 2 := by
  nth_rw 1 [decomposeZeroMean hfin u]; rw [norm_add_sq_real, inner_constW1p_zeroMeanPart]; ring

end MeanDecomposition

/-! ### Section 3: Zero-Mean Poincaré Constants, Nontriviality, and Attainment -/

section PoincareConstant

variable {d : ℕ}

/-- A nonnegative real `C` is a **zero-mean Poincaré constant** for `Ω` if
`‖w‖_{L²(Ω)} ≤ C ‖∇w‖_{L²(Ω)}` for every `w ∈ H¹_∅(Ω)`. -/
def IsZeroMeanPoincareConstant (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ w : W1p volume Ω 2, w ∈ h1ZeroMeanSubmodule Ω → ‖W1p.value w‖ ≤ C * ‖W1p.gradient w‖

/-- Unfolding characterization of `SobolevZeroMean.IsZeroMeanPoincareConstant`. -/
theorem isZeroMeanPoincareConstant_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    IsZeroMeanPoincareConstant Ω C ↔ 0 ≤ C ∧
      ∀ w : W1p volume Ω 2, w ∈ h1ZeroMeanSubmodule Ω → ‖W1p.value w‖ ≤ C * ‖W1p.gradient w‖ :=
  Iff.rfl

/-- Any constant at least as large as a zero-mean Poincaré constant is again a zero-mean Poincaré
constant. -/
theorem isZeroMeanPoincareConstant_mono {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C C' : ℝ}
    (hC : IsZeroMeanPoincareConstant Ω C) (hCC' : C ≤ C') : IsZeroMeanPoincareConstant Ω C' :=
  ⟨hC.1.trans hCC', fun w hw ↦
    (hC.2 w hw).trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg _))⟩

/-- Apply a zero-mean Poincaré constant to an element of `h1ZeroMeanSubmodule Ω`. -/
theorem IsZeroMeanPoincareConstant.norm_value_le {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hC : IsZeroMeanPoincareConstant Ω C) {w : W1p volume Ω 2}
    (hw : w ∈ h1ZeroMeanSubmodule Ω) : ‖W1p.value w‖ ≤ C * ‖W1p.gradient w‖ := hC.2 w hw

/-- On a finite-measure open set, a zero-mean Poincaré constant controls `‖u - meanValue u‖_{L²}`
by `C * ‖∇u‖_{L²}` for every `u ∈ W^{1,2}(Ω)`. -/
theorem IsZeroMeanPoincareConstant.norm_value_zeroMeanPart_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {C : ℝ} (hC : IsZeroMeanPoincareConstant Ω C) (u : W1p volume Ω 2) :
    ‖W1p.value (zeroMeanPart hfin u)‖ ≤ C * ‖W1p.gradient u‖ := by
  simpa only [gradient_zeroMeanPart] using hC.norm_value_le (zeroMeanPart_mem hfin u)

private lemma testFunction_integral_pos_of_nonneg_of_pos
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ : 𝓓(Ω, ℝ)) (hnn : ∀ x, 0 ≤ φ x)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : 0 < φ x₀) :
    0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), (φ : _ → ℝ) x := by
  have hint : IntegrableOn (φ : _ → ℝ) (Ω : Set _) volume :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  have hpos : 0 < volume {x ∈ (Ω : Set _) | 0 < (φ : _ → ℝ) x} :=
    (Ω.isOpen.inter (isOpen_lt continuous_const φ.contDiff.continuous)).measure_pos volume
      ⟨x₀, TestFunction.tsupport_subset φ (subset_tsupport _ hx₀.ne'), hx₀⟩
  exact (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn) hint).mpr <|
    lt_of_lt_of_le hpos <| measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h2.ne', h1⟩

private lemma eq_zero_on_of_continuous_of_ae_eq_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f)
    (hae : f =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) : f x = 0 := by
  by_contra hfx
  have hpos :=
    (U.isOpen.inter (isOpen_ne_fun hf continuous_const)).measure_pos volume ⟨x, hx, hfx⟩
  have hae' : ∀ᵐ y ∂volume.restrict (U : Set _), y ∉ {y ∈ (U : Set _) | f y ≠ 0} :=
    hae.mono fun _ hy hmem ↦ hmem.2 hy
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hae'
  refine hpos.ne' (measure_mono_null (fun _ hy ↦ ?_) (ae_iff.mp hae'))
  exact fun hnot ↦ hnot hy.1 hy

/-- On any nonempty open set `Ω ⊆ ℝ^{n+1}`, the difference of two suitably scaled disjoint smooth
compactly supported bumps gives an element of `H¹_∅(Ω)` with nonzero value and gradient. -/
theorem exists_h1ZeroMean_value_ne_zero_and_gradient_ne_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    ∃ w : H1ZeroMean Ω,
      W1p.value (w : W1p volume Ω 2) ≠ 0 ∧ W1p.gradient (w : W1p volume Ω 2) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₁ : EuclideanSpace ℝ (Fin (n + 1)) := x₀ - (r / 2) • e₀
  let x₂ : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + (r / 2) • e₀
  have hx₁_dist : dist x₁ x₀ = r / 2 := by rw [dist_eq_norm, show x₁ - x₀ = -((r / 2) • e₀) by
    dsimp [x₁]; abel, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hx₂_dist : dist x₂ x₀ = r / 2 := by rw [dist_eq_norm, show x₂ - x₀ = (r / 2) • e₀ by
    dsimp [x₂]; abel, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, hx₁_dist]; linarith
  have hx₂_ball : x₂ ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, hx₂_dist]; linarith
  have hsub₁ : Metric.ball x₁ (r / 4) ⊆ (Ω : Set _) := fun y hy ↦
    hball (by rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y x₁ x₀, hx₁_dist])
  have hsub₂ : Metric.ball x₂ (r / 4) ⊆ (Ω : Set _) := fun y hy ↦
    hball (by rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y x₂ x₀, hx₂_dist])
  have hdisj : Disjoint (Metric.ball x₁ (r / 4)) (Metric.ball x₂ (r / 4)) :=
    Metric.ball_disjoint_ball <| by
      rw [dist_eq_norm, show x₁ - x₂ = -(r • e₀) by dsimp [x₁, x₂]; module,
        norm_neg, norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]; linarith
  obtain ⟨g₁, hgs₁, hgc₁, hg₁, hgr₁, hgx₁⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := x₁) (by positivity : 0 < r / 4)))
  obtain ⟨g₂, hgs₂, hgc₂, hg₂, hgr₂, hgx₂⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := x₂) (by positivity : 0 < r / 4)))
  let φ₁ : 𝓓(Ω, ℝ) := ⟨g₁, hg₁, hgc₁, hgs₁.trans hsub₁⟩
  let φ₂ : 𝓓(Ω, ℝ) := ⟨g₂, hg₂, hgc₂, hgs₂.trans hsub₂⟩
  let c₁ : ℝ := ∫ x in (Ω : Set _), (φ₁ : _ → ℝ) x
  let c₂ : ℝ := ∫ x in (Ω : Set _), (φ₂ : _ → ℝ) x
  have hc₁_pos : 0 < c₁ := testFunction_integral_pos_of_nonneg_of_pos φ₁
    (fun x ↦ (hgr₁ ⟨x, rfl⟩).1) (x₀ := x₁) (by change 0 < g₁ x₁; rw [hgx₁]; exact zero_lt_one)
  have hc₂_pos : 0 < c₂ := testFunction_integral_pos_of_nonneg_of_pos φ₂
    (fun x ↦ (hgr₂ ⟨x, rfl⟩).1) (x₀ := x₂) (by change 0 < g₂ x₂; rw [hgx₂]; exact zero_lt_one)
  let ψ : 𝓓(Ω, ℝ) := c₂ • φ₁ - c₁ • φ₂
  let u : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 ψ
  have hInt : ∀ φ : 𝓓(Ω, ℝ), Integrable (φ : _ → ℝ) (volume.restrict (Ω : Set _)) := fun φ ↦
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  have hu_mean : ∫ x in (Ω : Set _), W1p.value u x = 0 := by
    rw [integral_congr_ae (W1p.value_ofTestFunctionₗ_ae ψ), show (ψ : _ → ℝ) = fun x ↦
      c₂ * φ₁ x - c₁ * φ₂ x from funext fun x ↦ by simp [ψ, smul_eq_mul],
      integral_sub ((hInt φ₁).const_mul c₂) ((hInt φ₂).const_mul c₁),
      integral_const_mul, integral_const_mul]
    change c₂ * c₁ - c₁ * c₂ = 0; ring
  have hg₂_x₁ : g₂ x₁ = 0 := by_contra fun hne2 ↦ (Set.disjoint_left.mp hdisj)
    (Metric.mem_ball_self (by positivity : 0 < r / 4)) (hgs₂ (subset_tsupport _ hne2))
  have hg₁_x₂ : g₁ x₂ = 0 := by_contra fun hne1 ↦ (Set.disjoint_left.mp hdisj)
    (hgs₁ (subset_tsupport _ hne1)) (Metric.mem_ball_self (by positivity : 0 < r / 4))
  have hψ_x₁ : ψ x₁ = c₂ := by change c₂ * g₁ x₁ - c₁ * g₂ x₁ = c₂; rw [hgx₁, hg₂_x₁]; ring
  have hψ_x₂ : ψ x₂ = -c₁ := by change c₂ * g₁ x₂ - c₁ * g₂ x₂ = -c₁; rw [hg₁_x₂, hgx₂]; ring
  have hval_ne : W1p.value u ≠ 0 := fun hzero ↦ by
    have hae : (ψ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) ψ, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))] with x hx1 hx2
      rw [← hx1, hzero, hx2]
    linarith [eq_zero_on_of_continuous_of_ae_eq_zero ψ.contDiff.continuous hae (hball hx₁_ball),
      hψ_x₁, hc₂_pos]
  have hgrad_ne : W1p.gradient u ≠ 0 := fun hzero ↦ by
    have hgrad0 : gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 ψ = 0 := by
      simpa only [u, W1p.gradient_ofTestFunctionₗ] using hzero
    have hae_grad : (∇ (ψ : _ → ℝ)) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ, Lp.coeFn_zero
        (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))] with x hx1 hx2
      rw [← hx1, hgrad0, hx2]
    have hconst := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
      (ψ.contDiff.differentiable (by simp)).differentiableOn (fun x hx ↦ by
        have hgx : (∇ (ψ : _ → ℝ)) x = 0 := eq_zero_on_of_continuous_of_ae_eq_zero
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
            (ψ.contDiff.continuous_fderiv (by simp))) hae_grad (hball hx)
        ext v; simp [← inner_gradient_left, hgx]) hx₁_ball hx₂_ball
    linarith [hψ_x₁, hψ_x₂, hc₁_pos, hc₂_pos]
  exact ⟨⟨u, (mem_h1ZeroMeanSubmodule_iff u).mpr ((mem_l2ZeroMeanSubmodule_iff _).mpr
    ⟨(((hInt φ₁).smul c₂).sub ((hInt φ₂).smul c₁)).congr (W1p.value_ofTestFunctionₗ_ae ψ).symm,
      hu_mean⟩)⟩, hval_ne, hgrad_ne⟩

/-- On any nonempty open set `Ω ⊆ ℝ^{n+1}`, `H¹_∅(Ω)` is nontrivial. -/
theorem nontrivial_h1ZeroMean {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    Nontrivial (H1ZeroMean Ω) := by
  obtain ⟨w, hval_ne, _⟩ := exists_h1ZeroMean_value_ne_zero_and_gradient_ne_zero hne
  exact ⟨⟨w, 0, fun hw ↦ hval_ne (by rw [hw]; simp [← W1p.valueL_apply])⟩⟩

/-- The optimal zero-mean Poincaré constant `C_P(Ω)` on an open domain `Ω`. -/
def zeroMeanPoincareConst (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {C : ℝ | IsZeroMeanPoincareConstant Ω C}

/-- Unfolding identity for `SobolevZeroMean.zeroMeanPoincareConst`. -/
theorem zeroMeanPoincareConst_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    zeroMeanPoincareConst Ω = sInf {C : ℝ | IsZeroMeanPoincareConstant Ω C} := by rfl

/-- The optimal zero-mean Poincaré constant is nonnegative. -/
theorem zeroMeanPoincareConst_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    0 ≤ zeroMeanPoincareConst Ω := Real.sInf_nonneg fun _ hC ↦ hC.1

/-- The optimal zero-mean Poincaré constant is bounded above by every valid constant `C`. -/
theorem zeroMeanPoincareConst_le_of_isZeroMeanPoincareConstant
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ} (hC : IsZeroMeanPoincareConstant Ω C) :
    zeroMeanPoincareConst Ω ≤ C := csInf_le ⟨0, fun _ h' ↦ h'.1⟩ hC

/-- Whenever a finite zero-mean Poincaré constant exists on `Ω`, `zeroMeanPoincareConst Ω` is
itself a zero-mean Poincaré constant. -/
theorem isZeroMeanPoincareConstant_zeroMeanPoincareConst_of_exists
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hex : ∃ C, IsZeroMeanPoincareConstant Ω C) :
    IsZeroMeanPoincareConstant Ω (zeroMeanPoincareConst Ω) := by
  refine ⟨zeroMeanPoincareConst_nonneg Ω, fun w hw ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient w)) with hgrad0 | hgrad_pos
  · obtain ⟨C₁, hC₁⟩ := hex
    have hle : ‖W1p.value w‖ ≤ 0 := by simpa [← hgrad0] using hC₁.norm_value_le hw
    rw [le_antisymm hle (norm_nonneg _), ← hgrad0, mul_zero]
  · exact (div_le_iff₀ hgrad_pos).mp <|
      le_csInf hex fun _ hC ↦ (div_le_iff₀ hgrad_pos).mpr (hC.norm_value_le hw)

/-- On a nonempty open set `Ω ⊆ ℝ^{n+1}` admitting a finite zero-mean Poincaré constant,
`zeroMeanPoincareConst Ω` is strictly positive. -/
theorem zeroMeanPoincareConst_pos_of_exists {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hex : ∃ C, IsZeroMeanPoincareConstant Ω C) : 0 < zeroMeanPoincareConst Ω := by
  refine lt_of_le_of_ne (zeroMeanPoincareConst_nonneg Ω) fun hzero ↦ ?_
  obtain ⟨w, hval_ne, _⟩ := exists_h1ZeroMean_value_ne_zero_and_gradient_ne_zero hne
  have hle := (isZeroMeanPoincareConstant_zeroMeanPoincareConst_of_exists hex).norm_value_le w.2
  rw [← hzero, zero_mul] at hle
  exact hval_ne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

private theorem isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set _), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) := e.toEquiv.image_eq_preimage_symm _
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) := by
    have h1 :=
      (measurePreserving_euclideanSplitEquiv hd).restrict_preimage Ω'.isOpen.measurableSet
    change MeasurePreserving (euclideanSplitEquiv hd)
      (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _))
    rwa [show (euclideanSplitEquiv hd) ⁻¹' (Ω' : Set _) = (Ω : Set _) from
      (euclideanSplitEquiv hd).injective.preimage_image _] at h1
  let pullL := W1p.compAffineIsometryEquivL (p := 2) e.symm hΩ'Ω
  let pushLpL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  have hfactor : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
      pushLpL.comp ((W1p.valueL (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
    ext u; simp only [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'Ω u)]
      with x hx1 hx2
    rw [show (pushLpL (W1p.value (pullL u))) x =
      (Lp.compMeasurePreserving e hmp (W1p.value (pullL u))) x from rfl, hx1,
      Function.comp_apply, hx2, e.symm_apply_apply]
  rw [hfactor]; exact
    ((W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLD hbdd').comp_clm pullL).clm_comp
      pushLpL

/-- **Existence of a zero-mean Poincaré constant on bounded connected Lipschitz domains**:
every preconnected bounded Lipschitz open domain `Ω ⊆ ℝ^d` admits a finite `C ≥ 0` such that
`‖w‖_{L²(Ω)} ≤ C ‖∇w‖_{L²(Ω)}` for all `w ∈ H¹_∅(Ω)`. -/
theorem exists_isZeroMeanPoincareConstant_of_isBoundedLipschitzDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, IsZeroMeanPoincareConstant Ω C := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · refine ⟨0, le_rfl, fun w _ ↦ ?_⟩
    have hval : W1p.value w = 0 := Lp.ext <| by
      rw [ae_eq_bot.mpr (by rw [hempty, Measure.restrict_empty])]; exact Filter.eventually_bot
    simp [hval]
  · have hK := isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hΩ
    have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (Ω : Set _)) := ⟨by simpa using hfin⟩
    obtain ⟨C, hC0, hC⟩ := W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
      hK hconn hfin.ne Subset.rfl (Ω.isOpen.measure_pos volume hne).ne'
    refine ⟨C, hC0, fun w hw ↦ ?_⟩
    have hbd := hC w
    rw [show ⨍ y in (Ω : Set _), W1p.value w y = 0 from by
      rw [← meanValue_def hfin w, meanValue_eq_zero_of_mem hfin hw],
      eLpNorm_sub_const_eq_enorm] at hbd
    have hconst0 :
        Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (0 : ℝ) = 0 := by
      refine Lp.ext ?_
      filter_upwards
        [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (0 : ℝ),
         Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
      rw [hx, Function.const_apply, h0, Pi.zero_apply]
    rw [hconst0, sub_zero, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0] at hbd
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (norm_nonneg _))).mp hbd

/-- On a preconnected bounded Lipschitz domain `Ω`, the optimal constant `zeroMeanPoincareConst Ω`
is attained as a zero-mean Poincaré constant. -/
theorem isZeroMeanPoincareConstant_zeroMeanPoincareConst {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsZeroMeanPoincareConstant Ω (zeroMeanPoincareConst Ω) :=
  isZeroMeanPoincareConstant_zeroMeanPoincareConst_of_exists
    (exists_isZeroMeanPoincareConstant_of_isBoundedLipschitzDomain hΩ hconn)

/-- On a nonempty preconnected bounded Lipschitz domain `Ω ⊆ ℝ^{n+1}`, the optimal zero-mean
Poincaré constant `zeroMeanPoincareConst Ω` is strictly positive. -/
theorem zeroMeanPoincareConst_pos {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    0 < zeroMeanPoincareConst Ω :=
  zeroMeanPoincareConst_pos_of_exists hne
    (exists_isZeroMeanPoincareConstant_of_isBoundedLipschitzDomain hΩ hconn)

end PoincareConstant

/-! ### Section 4: Filonov's Inequality -/

section FilonovInequality

private lemma innerProduct_quad_combo_sq_add_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b c : H) (α₁ α₂ : ℝ) :
    ‖a + (α₁ • b - α₂ • c)‖ ^ 2 + ‖α₂ • b + α₁ • c‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * α₁ * ⟪a, b⟫_ℝ - 2 * α₂ * ⟪a, c⟫_ℝ +
        (α₁ ^ 2 + α₂ ^ 2) * (‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_sub_right, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm c b, starRingEnd_apply, star_trivial]
  ring

private lemma filonov_combo_grad_sq_add_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u1 uc us : W1p volume Ω 2} {α₁ α₂ kappa : ℝ}
    (hu1 : ‖W1p.gradient u1‖ ^ 2 = kappa * ‖W1p.value u1‖ ^ 2)
    (huc : ⟪W1p.gradient u1, W1p.gradient uc⟫_ℝ = kappa * ⟪W1p.value u1, W1p.value uc⟫_ℝ)
    (hus : ⟪W1p.gradient u1, W1p.gradient us⟫_ℝ = kappa * ⟪W1p.value u1, W1p.value us⟫_ℝ)
    (hcs : ‖W1p.gradient uc‖ ^ 2 + ‖W1p.gradient us‖ ^ 2 =
      kappa * (‖W1p.value uc‖ ^ 2 + ‖W1p.value us‖ ^ 2)) :
    ‖W1p.gradient (u1 + α₁ • uc - α₂ • us)‖ ^ 2 + ‖W1p.gradient (α₂ • uc + α₁ • us)‖ ^ 2 =
      kappa * (‖W1p.value (u1 + α₁ • uc - α₂ • us)‖ ^ 2 +
        ‖W1p.value (α₂ • uc + α₁ • us)‖ ^ 2) := by
  simp only [add_sub_assoc, ← W1p.gradientL_apply, ← W1p.valueL_apply, map_add, map_sub,
    map_smul]
  simp only [W1p.gradientL_apply, W1p.valueL_apply]
  rw [innerProduct_quad_combo_sq_add_sq (W1p.gradient u1) (W1p.gradient uc)
      (W1p.gradient us) α₁ α₂,
    innerProduct_quad_combo_sq_add_sq (W1p.value u1) (W1p.value uc) (W1p.value us) α₁ α₂,
    hu1, huc, hus, hcs]
  ring

private lemma setIntegral_smul_mul_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (c • f) x * g x) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * g x := by
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma sq_le_of_isZeroMeanPoincareConstant {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ} (hC : IsZeroMeanPoincareConstant Ω C)
    {w : W1p volume Ω 2} (hw : w ∈ h1ZeroMeanSubmodule Ω) :
    ‖W1p.value w‖ ^ 2 ≤ C ^ 2 * ‖W1p.gradient w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (hC.norm_value_le hw) 2).trans_eq (mul_pow _ _ _)

private lemma eq_zero_of_sq_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)),
   sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))⟩

private lemma one_le_mul_of_sq_add_sq_le {A C kappa : ℝ} (hA : 0 < A)
    (hle : A ≤ C ^ 2 * (kappa * A)) : 1 ≤ C ^ 2 * kappa :=
  le_of_mul_le_mul_right (by simpa only [one_mul, mul_assoc] using hle) hA

private lemma exists_w1p_cos_shift {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u₁ : W1p0 volume Ω 2} {kappa : ℝ} {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ‖ξ‖ ^ 2 = kappa) (θ : ℝ) :
    ∃ u : W1p volume Ω 2,
      (W1p.value u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ Real.cos (⟪x, ξ⟫_ℝ + θ)) ∧
      (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ -Real.sin (⟪x, ξ⟫_ℝ + θ) • ξ) ∧
      ⟪W1p.gradient (u₁ : W1p volume Ω 2), W1p.gradient u⟫_ℝ =
        kappa * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value u⟫_ℝ := by
  obtain ⟨hcoeff, _⟩ := exists_isCoercive_laplacian_of_isBounded hΩ
  let ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := innerSL ℝ ξ
  have hℓ : ∀ x, ℓ x = ⟪x, ξ⟫_ℝ := fun x ↦ by simp [ℓ, real_inner_comm]
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ Real.cos (⟪x, ξ⟫_ℝ + θ)
  have hf_cd : ContDiff ℝ ∞ f :=
    (show f = Real.cos ∘ fun x ↦ ℓ x + θ from funext fun x ↦ congrArg Real.cos (by rw [← hℓ x]))
      ▸ Real.contDiff_cos.comp (ℓ.contDiff.add contDiff_const)
  have hφ_fderiv : ∀ x, HasFDerivAt (fun y ↦ ⟪y, ξ⟫_ℝ + θ) ℓ x := fun x ↦
    (show (fun y ↦ ⟪y, ξ⟫_ℝ + θ) = fun y ↦ ℓ y + θ from
      funext fun y ↦ congrArg (· + θ) (hℓ y).symm) ▸ ℓ.hasFDerivAt.add_const θ
  have hf_fderiv : ∀ x, HasFDerivAt f (-Real.sin (⟪x, ξ⟫_ℝ + θ) • ℓ) x := fun x ↦ by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (⟪x, ξ⟫_ℝ + θ)).comp_hasFDerivAt x (hφ_fderiv x)
  have hℓ_sum_sq : (∑ i : Fin (n + 1), ℓ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) ^ 2) =
      kappa := by
    simp_rw [hℓ, EuclideanSpace.basisFun_inner, ← hξ, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  have hdiv : ∀ x ∈ (Ω : Set _),
      divMatrixGradient (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) f x =
        -(kappa * f x) := by
    intro x hx
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply (hf_cd.of_le (by simp)).contDiffOn hx]
    have hterm : ∀ i : Fin (n + 1),
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) x
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) =
          -(ℓ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) ^ 2) * f x := fun i ↦ by
      let v := EuclideanSpace.basisFun (Fin (n + 1)) ℝ i
      have hfn : (fun y ↦ fderiv ℝ f y v) = fun y ↦ (-ℓ v) * Real.sin (⟪y, ξ⟫_ℝ + θ) :=
        funext fun y ↦ by rw [(hf_fderiv y).fderiv, smul_apply, smul_eq_mul]; ring
      have hsin : HasFDerivAt (fun y ↦ Real.sin (⟪y, ξ⟫_ℝ + θ))
          (Real.cos (⟪x, ξ⟫_ℝ + θ) • ℓ) x := by simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (⟪x, ξ⟫_ℝ + θ)).comp_hasFDerivAt x (hφ_fderiv x)
      rw [hfn, (hsin.const_mul (-ℓ v)).fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      change (-ℓ v) * (Real.cos (⟪x, ξ⟫_ℝ + θ) * ℓ v) = -(ℓ v ^ 2) * f x; dsimp [f]; ring
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hℓ_sum_sq]; ring
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ (hf_cd.of_le (by simp)).contDiffOn
    hΩ.isCompact_closure subset_closure (Set.subset_univ _)
  refine ⟨u, hu_val, hu_grad.mono fun x hx ↦ hx.trans (hasGradientAt_iff_hasFDerivAt.mpr
    ((hf_fderiv x).congr_fderiv (by ext v; simp [ℓ, smul_eq_mul]))).gradient, ?_⟩
  have htest : ∀ ψ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        ∫ x in (Ω : Set _), (kappa • W1p.value u) x * ψ x := fun ψ ↦ by
    rw [energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
      (hf_cd.of_le (by simp)).contDiffOn hu_val ψ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hu_val,
      Lp.coeFn_smul kappa (W1p.value u)] with x hxΩ hxv hxsm
    rw [hdiv x hxΩ, hxsm, Pi.smul_apply, smul_eq_mul, hxv]; ring
  have hall := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (kappa • W1p.value u) u).mpr htest u₁
  rw [energyFormH1_one_zero_zero_eq_inner, setIntegral_smul_mul_eq,
    ← W1p.inner_value_eq_setIntegral] at hall
  simpa only [real_inner_comm] using hall

private lemma filonov_sin_cos_combination_ne_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {kappa : ℝ} (hkappa_pos : 0 < kappa) {e₀ : EuclideanSpace ℝ (Fin (n + 1))} (he₀ : ‖e₀‖ = 1)
    {uc us : W1p volume Ω 2}
    (huc_val : (W1p.value uc : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ Real.cos ⟪x, Real.sqrt kappa • e₀⟫_ℝ)
    (hus_val : (W1p.value us : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ Real.sin ⟪x, Real.sqrt kappa • e₀⟫_ℝ)
    {α₁ α₂ : ℝ} (hα_pos : 0 < α₁ ^ 2 + α₂ ^ 2) :
    W1p.value (α₂ • uc + α₁ • us) ≠ 0 := by
  intro hv2
  let ξ : EuclideanSpace ℝ (Fin (n + 1)) := Real.sqrt kappa • e₀
  let ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := innerSL ℝ ξ
  have hℓ : ∀ x, ℓ x = ⟪x, ξ⟫_ℝ := fun x ↦ by simp [ℓ, real_inner_comm]
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ α₂ * Real.cos ⟪x, ξ⟫_ℝ + α₁ * Real.sin ⟪x, ξ⟫_ℝ
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.inner continuous_const))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.inner continuous_const)))
  have hg_ae : g =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    have h2v : W1p.value (α₂ • uc + α₁ • us) = α₂ • W1p.value uc + α₁ • W1p.value us := by
      simp only [← W1p.valueL_apply, map_add, map_smul]
    filter_upwards [huc_val, hus_val,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      Lp.coeFn_add (α₂ • W1p.value uc) (α₁ • W1p.value us),
      Lp.coeFn_smul α₂ (W1p.value uc), Lp.coeFn_smul α₁ (W1p.value us)]
      with x hxc hxs hx0 ha hs1 hs2
    rwa [← hv2, h2v, ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hxc, hxs] at hx0
  have hg_on : ∀ x ∈ (Ω : Set _), g x = 0 := fun x hx ↦
    eq_zero_on_of_continuous_of_ae_eq_zero hg_cont hg_ae hx
  obtain ⟨x₀, hx₀⟩ := hne
  have hgd0 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ω.isOpen.mem_nhds hx₀) fun x hx ↦ hg_on x hx)
  have hfc_fd : HasFDerivAt (fun x ↦ Real.cos ⟪x, ξ⟫_ℝ) (-Real.sin ⟪x₀, ξ⟫_ℝ • ℓ) x₀ := by
    rw [show (fun x ↦ Real.cos ⟪x, ξ⟫_ℝ) = Real.cos ∘ ℓ from
      funext fun x ↦ congrArg Real.cos (hℓ x).symm]
    simpa only [Function.comp_def, hℓ] using
      (Real.hasDerivAt_cos (ℓ x₀)).comp_hasFDerivAt x₀ ℓ.hasFDerivAt
  have hfs_fd : HasFDerivAt (fun x ↦ Real.sin ⟪x, ξ⟫_ℝ) (Real.cos ⟪x₀, ξ⟫_ℝ • ℓ) x₀ := by
    rw [show (fun x ↦ Real.sin ⟪x, ξ⟫_ℝ) = Real.sin ∘ ℓ from
      funext fun x ↦ congrArg Real.sin (hℓ x).symm]
    simpa only [Function.comp_def, hℓ] using
      (Real.hasDerivAt_sin (ℓ x₀)).comp_hasFDerivAt x₀ ℓ.hasFDerivAt
  have hgd1 : HasFDerivAt g ((-α₂ * Real.sin ⟪x₀, ξ⟫_ℝ + α₁ * Real.cos ⟪x₀, ξ⟫_ℝ) • ℓ) x₀ :=
    ((hfc_fd.const_mul α₂).add (hfs_fd.const_mul α₁)).congr_fderiv
      (by ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring)
  have heval := congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ T e₀)
    (hgd0.unique hgd1)
  have hℓe₀ : ℓ e₀ = Real.sqrt kappa := by rw [hℓ e₀]; simp [ξ, real_inner_smul_right, he₀]
  simp only [zero_apply, smul_apply, smul_eq_mul, hℓe₀] at heval
  have hder0 : -α₂ * Real.sin ⟪x₀, ξ⟫_ℝ + α₁ * Real.cos ⟪x₀, ξ⟫_ℝ = 0 :=
    (mul_eq_zero.mp heval.symm).resolve_right (Real.sqrt_pos.mpr hkappa_pos).ne'
  have hsum_sq : (α₂ * Real.cos ⟪x₀, ξ⟫_ℝ + α₁ * Real.sin ⟪x₀, ξ⟫_ℝ) ^ 2 +
      (-α₂ * Real.sin ⟪x₀, ξ⟫_ℝ + α₁ * Real.cos ⟪x₀, ξ⟫_ℝ) ^ 2 = α₁ ^ 2 + α₂ ^ 2 := by
    rw [← mul_one (α₁ ^ 2 + α₂ ^ 2), ← Real.cos_sq_add_sin_sq ⟪x₀, ξ⟫_ℝ]; ring
  have hg0 : α₂ * Real.cos ⟪x₀, ξ⟫_ℝ + α₁ * Real.sin ⟪x₀, ξ⟫_ℝ = 0 := hg_on x₀ hx₀
  rw [hg0, hder0] at hsum_sq; linarith

/-- **Filonov's inequality (general Dirichlet eigenvalue)**: on any bounded open domain
`Ω ⊆ ℝ^{n+1}`, if `C > 0` is a zero-mean Poincaré constant on `Ω` and `κ` is any Dirichlet
eigenvalue of `-Δ` on `Ω`, then `(C⁻¹) ^ 2 ≤ κ`. -/
theorem inv_sq_le_of_isDirichletEigenvalue_laplacian_of_isZeroMeanPoincareConstant
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C kappa : ℝ} (hC_pos : 0 < C) (hC : IsZeroMeanPoincareConstant Ω C)
    (hkappa : IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 kappa) : C⁻¹ ^ 2 ≤ kappa := by
  have hne := nonempty_of_isDirichletEigenvalue hkappa
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded hΩ
  have hkappa_pos : 0 < kappa := pos_of_isDirichletEigenvalue hcoeff hcoercive hkappa
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤ := hΩ.measure_lt_top
  obtain ⟨u₁, hu₁_ne, hu₁_eig⟩ := (isDirichletEigenvalue_iff (mu := volume) (Omega := Ω)
    (a := fun _ ↦ 1) (b := 0) (c := 0) kappa).mp hkappa
  let u1 : W1p volume Ω 2 := (u₁ : W1p volume Ω 2)
  have hu1_norm : ‖W1p.gradient u1‖ ^ 2 = kappa * ‖W1p.value u1‖ ^ 2 := by
    have h := hu₁_eig u₁
    simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] using h
  have hu1_val_ne : W1p.value u1 ≠ 0 := fun hval0 ↦ hu₁_ne <| Subtype.ext <| W1p.ext_value <| by
    change W1p.value u1 = W1p.value (0 : W1p volume Ω 2)
    rw [hval0, ← W1p.valueL_apply, map_zero]
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let ξ : EuclideanSpace ℝ (Fin (n + 1)) := Real.sqrt kappa • e₀
  have hξ_sq : ‖ξ‖ ^ 2 = kappa := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀, mul_one,
      Real.sq_sqrt hkappa_pos.le]
  obtain ⟨uc, huc_val0, huc_grad0, hu1_uc⟩ := exists_w1p_cos_shift hΩ (u₁ := u₁) hξ_sq 0
  obtain ⟨us, hus_val0, hus_grad0, hu1_us⟩ :=
    exists_w1p_cos_shift hΩ (u₁ := u₁) hξ_sq (-(Real.pi / 2))
  have huc_val : (W1p.value uc : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ Real.cos ⟪x, ξ⟫_ℝ := huc_val0.mono fun x hx ↦ by simpa [add_zero] using hx
  have hus_val : (W1p.value us : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ Real.sin ⟪x, ξ⟫_ℝ := hus_val0.mono fun x hx ↦ by
    simpa [← sub_eq_add_neg, Real.cos_sub_pi_div_two] using hx
  have huc_us_val : ‖W1p.value uc‖ ^ 2 + ‖W1p.value us‖ ^ 2 =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq uc, ← W1p.integral_value_sq_eq_norm_value_sq us,
      ← integral_add (by simpa [jetField_apply] using integrable_jetField_fst_sq uc)
        (by simpa [jetField_apply] using integrable_jetField_fst_sq us)]
    have hae : (fun x ↦ W1p.value uc x ^ 2 + W1p.value us x ^ 2) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ (1 : ℝ) :=
      huc_val.mp <| hus_val.mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2, Real.cos_sq_add_sin_sq]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have huc_us_grad : ‖W1p.gradient uc‖ ^ 2 + ‖W1p.gradient us‖ ^ 2 =
      kappa * (‖W1p.value uc‖ ^ 2 + ‖W1p.value us‖ ^ 2) := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uc,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq us,
      ← integral_add (by simpa [jetField_apply] using integrable_norm_jetField_snd_sq uc)
        (by simpa [jetField_apply] using integrable_norm_jetField_snd_sq us), huc_us_val]
    have hnorm_smul : ∀ c : ℝ, ‖c • ξ‖ ^ 2 = c ^ 2 * kappa := fun c ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hξ_sq]
    have hae : (fun x ↦ ‖W1p.gradient uc x‖ ^ 2 + ‖W1p.gradient us x‖ ^ 2) =ᵐ[
        volume.restrict (Ω : Set _)] fun _ ↦ kappa :=
      huc_grad0.mp <| hus_grad0.mono fun x h2 h1 ↦ by
        dsimp only
        rw [h1, h2, hnorm_smul, hnorm_smul, add_zero, ← sub_eq_add_neg, Real.sin_sub,
          Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_sub, neg_neg,
          neg_sq, ← add_mul, add_comm (Real.sin _ ^ 2), Real.cos_sq_add_sin_sq, one_mul]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  suffices 1 ≤ C ^ 2 * kappa by rwa [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hC_pos 2), mul_comm]
  let M₁ := meanValue hfin u1; let M_c := meanValue hfin uc; let M_s := meanValue hfin us
  by_cases hM : M_c ^ 2 + M_s ^ 2 = 0
  · obtain ⟨hMc0, hMs0⟩ := eq_zero_of_sq_add_sq_eq_zero hM
    have hpos_val : 0 < ‖W1p.value uc‖ ^ 2 + ‖W1p.value us‖ ^ 2 := by
      rw [huc_us_val]; exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
    refine one_le_mul_of_sq_add_sq_le hpos_val ?_
    have hle := add_le_add (sq_le_of_isZeroMeanPoincareConstant hC
      (mem_h1ZeroMeanSubmodule_of_meanValue_eq_zero hfin hne hMc0))
      (sq_le_of_isZeroMeanPoincareConstant hC
        (mem_h1ZeroMeanSubmodule_of_meanValue_eq_zero hfin hne hMs0))
    rwa [← mul_add, huc_us_grad] at hle
  · let D := M_c ^ 2 + M_s ^ 2; let α₁ := -(M₁ * M_c) / D; let α₂ := M₁ * M_s / D
    have hD_pos : 0 < D := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hM)
    let w₁ := u1 + α₁ • uc - α₂ • us; let w₂ := α₂ • uc + α₁ • us
    have hw₁_mem : w₁ ∈ h1ZeroMeanSubmodule Ω := mem_h1ZeroMeanSubmodule_of_meanValue_eq_zero
      hfin hne <| by
        simp only [w₁, meanValue_sub, meanValue_add, meanValue_smul]
        change M₁ + α₁ * M_c - α₂ * M_s = 0; dsimp [α₁, α₂, D]; field_simp [hD_pos.ne']; ring
    have hw₂_mem : w₂ ∈ h1ZeroMeanSubmodule Ω := mem_h1ZeroMeanSubmodule_of_meanValue_eq_zero
      hfin hne <| by
        simp only [w₂, meanValue_add, meanValue_smul]
        change α₂ * M_c + α₁ * M_s = 0; dsimp [α₁, α₂, D]; field_simp [hD_pos.ne']; ring
    have hw_grad_eq :=
      filonov_combo_grad_sq_add_sq (α₁ := α₁) (α₂ := α₂) hu1_norm hu1_uc hu1_us huc_us_grad
    have hpos_val : 0 < ‖W1p.value w₁‖ ^ 2 + ‖W1p.value w₂‖ ^ 2 := by
      refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun hzero ↦ ?_
      obtain ⟨hnv1, hnv2⟩ := eq_zero_of_sq_add_sq_eq_zero hzero.symm
      by_cases hM1 : M₁ = 0
      · exact hu1_val_ne ((show w₁ = u1 by simp [w₁, α₁, α₂, hM1]) ▸ norm_eq_zero.mp hnv1)
      · have hα_pos : 0 < α₁ ^ 2 + α₂ ^ 2 :=
          (show α₁ ^ 2 + α₂ ^ 2 = M₁ ^ 2 / D by dsimp [α₁, α₂, D]; field_simp [hD_pos.ne']) ▸
            div_pos (sq_pos_of_ne_zero hM1) hD_pos
        exact filonov_sin_cos_combination_ne_zero hne hkappa_pos he₀ huc_val hus_val hα_pos
          (norm_eq_zero.mp hnv2)
    refine one_le_mul_of_sq_add_sq_le hpos_val ?_
    have hle := add_le_add (sq_le_of_isZeroMeanPoincareConstant hC hw₁_mem)
      (sq_le_of_isZeroMeanPoincareConstant hC hw₂_mem)
    rwa [← mul_add, hw_grad_eq] at hle

/-- **Filonov's inequality (first Dirichlet eigenvalue)**: on a nonempty bounded open domain
`Ω ⊆ ℝ^{n+1}`, if `C > 0` is a zero-mean Poincaré constant on `Ω`, then `(C⁻¹) ^ 2` is at most the
first Dirichlet eigenvalue of `-Δ` on `Ω`. -/
theorem inv_sq_le_firstDirichletEigenvalue_of_isZeroMeanPoincareConstant
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    {C : ℝ} (hC_pos : 0 < C) (hC : IsZeroMeanPoincareConstant Ω C) :
    C⁻¹ ^ 2 ≤ firstDirichletEigenvalue hcoeff hcoercive :=
  inv_sq_le_of_isDirichletEigenvalue_laplacian_of_isZeroMeanPoincareConstant hΩ hC_pos hC
    (isDirichletEigenvalue_first hcoeff hcoercive hΩ (fun u v ↦ by
      simp only [energyFormH1_one_zero_zero_eq_inner, real_inner_comm]) hne)

/-- **Filonov's inequality for the optimal zero-mean Poincaré constant**: on a nonempty
preconnected bounded Lipschitz domain `Ω ⊆ ℝ^{n+1}`, `(zeroMeanPoincareConst Ω)⁻¹ ^ 2` is at
most the first Dirichlet eigenvalue of `-Δ` on `Ω`. -/
theorem inv_sq_zeroMeanPoincareConst_le_firstDirichletEigenvalue
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    (zeroMeanPoincareConst Ω)⁻¹ ^ 2 ≤ firstDirichletEigenvalue hcoeff hcoercive :=
  inv_sq_le_firstDirichletEigenvalue_of_isZeroMeanPoincareConstant
    (isBoundedLipschitzDomain_iff.mp hLip).1 hne hcoeff hcoercive
    (zeroMeanPoincareConst_pos hLip hconn hne)
    (isZeroMeanPoincareConstant_zeroMeanPoincareConst hLip hconn)

end FilonovInequality

/-! ### Section 5: Non-Degenerate Witness on the Unit Ball -/

section UnitBallWitness

private lemma unitBall_props (n : ℕ) :
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBoundedLipschitzDomain (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      IsPreconnected (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (B : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
  ⟨isBoundedLipschitzDomain_ball (Nat.succ_pos n) 0 zero_lt_one,
    (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).isPreconnected,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩

/-- The optimal zero-mean Poincaré constant of the unit ball `B(0, 1) ⊆ ℝ^{n+1}` is strictly
positive. -/
theorem zeroMeanPoincareConst_unitBall_pos (n : ℕ) :
    0 < zeroMeanPoincareConst
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩ :=
  let ⟨hLip, hconn, hne⟩ := unitBall_props n; zeroMeanPoincareConst_pos hLip hconn hne

/-- The optimal constant `zeroMeanPoincareConst` on the unit ball `B(0, 1) ⊆ ℝ^{n+1}` is attained
as a zero-mean Poincaré constant. -/
theorem isZeroMeanPoincareConstant_unitBall (n : ℕ) :
    IsZeroMeanPoincareConstant
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩
      (zeroMeanPoincareConst
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩) :=
  let ⟨hLip, hconn, _⟩ := unitBall_props n
  isZeroMeanPoincareConstant_zeroMeanPoincareConst hLip hconn

/-- **Non-degenerate witness of Filonov's inequality on the unit ball `B(0, 1) ⊆ ℝ^{n+1}`**. -/
theorem inv_sq_zeroMeanPoincareConst_unitBall_le_firstDirichletEigenvalue (n : ℕ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict ((⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    (zeroMeanPoincareConst
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩)⁻¹ ^ 2 ≤
      firstDirichletEigenvalue hcoeff hcoercive :=
  let ⟨hLip, hconn, hne⟩ := unitBall_props n
  inv_sq_zeroMeanPoincareConst_le_firstDirichletEigenvalue hLip hconn hne hcoeff hcoercive

end UnitBallWitness

end SobolevZeroMean
