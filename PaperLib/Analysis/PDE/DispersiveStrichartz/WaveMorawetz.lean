/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DispersiveStrichartz.WaveEnergy
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pointwise and Integrated Radial Morawetz Multiplier Identities for Classical Waves

This module develops radial and angular derivative operators, pointwise and integrated radial
Morawetz multiplier identities, and Morawetz dispersion positivity in dimension `3 ≤ dim E` for
`C³` solutions of the linear wave equation:

1. **Radial/Angular Operators and Morawetz Multipliers**:
   `radialUnit`, `radialDeriv`, `angularGradSq`, `morawetzMultiplier`, `morawetzSpatialFlux`,
   and angular nonnegativity `angularGradSq_nonneg`.
2. **Pointwise and Integrated Radial Morawetz Multiplier Identities**:
   `wave_morawetz_radial_multiplier_identity`, `morawetz_dispersion_density_nonneg`,
   `wave_morawetz_integrated_identity`, and `wave_morawetz_integrated_dispersion_le`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PDE.DispersiveStrichartz

/-! ### 1. Radial and Angular Derivatives and Morawetz Flux -/

section Morawetz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit radial vector field `x ↦ ‖x‖⁻¹ • x` (totalized to `0` at `x = 0`). -/
def radialUnit (x : E) : E :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `PDE.DispersiveStrichartz.radialUnit`. -/
theorem radialUnit_def (x : E) :
    radialUnit x = ‖x‖⁻¹ • x := by
  rfl

/-- Unit radial vector field vanishes at the origin by totalization. -/
@[simp]
theorem radialUnit_zero :
    radialUnit (0 : E) = 0 := by
  simp [radialUnit_def]

/-- Unit radial vector field has unit norm `‖ω(x)‖ = 1` away from the origin. -/
theorem norm_radialUnit_of_ne {x : E} (hx : x ≠ 0) :
    ‖radialUnit x‖ = 1 := by
  simp [radialUnit_def, norm_smul, hx]

/-- Unit radial vector field has unit inner product `⟪ω(x), ω(x)⟫ = 1` away from the origin. -/
theorem inner_self_radialUnit_of_ne {x : E} (hx : x ≠ 0) :
    ⟪radialUnit x, radialUnit x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_radialUnit_of_ne hx, one_pow]

/-- Pointwise radial derivative `∂_r f(x) = ⟪∇ f(x), x / ‖x‖⟫`. -/
def radialDeriv [CompleteSpace E] (f : E → ℝ) (x : E) : ℝ :=
  ⟪∇ f x, radialUnit x⟫_ℝ

/-- Definitional unfolding of `PDE.DispersiveStrichartz.radialDeriv`. -/
theorem radialDeriv_def [CompleteSpace E] (f : E → ℝ) (x : E) :
    radialDeriv f x = ⟪∇ f x, radialUnit x⟫_ℝ := by
  rfl

/-- Radial derivative of the zero function vanishes identically. -/
@[simp]
theorem radialDeriv_zero [CompleteSpace E] (x : E) :
    radialDeriv (0 : E → ℝ) x = 0 := by
  simp [radialDeriv_def]

/-- Scalar homogeneity of the radial derivative `∂_r (c • f) = c * ∂_r f`. -/
@[simp]
theorem radialDeriv_const_smul [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    radialDeriv (c • f) x = c * radialDeriv f x := by
  rw [radialDeriv_def, radialDeriv_def, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial, real_inner_smul_left]

/-- Negation linearity of the radial derivative `∂_r (-f) = -∂_r f`. -/
@[simp]
theorem radialDeriv_neg [CompleteSpace E] (f : E → ℝ) (x : E) :
    radialDeriv (-f) x = -radialDeriv f x := by
  simp [radialDeriv_def]

/-- Pointwise Cauchy--Schwarz bound `|∂_r f(x)| ≤ ‖∇ f(x)‖`. -/
theorem abs_radialDeriv_le_norm_gradient [CompleteSpace E] (f : E → ℝ) (x : E) :
    |radialDeriv f x| ≤ ‖∇ f x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialDeriv_def]
  · exact (abs_real_inner_le_norm (∇ f x) (radialUnit x)).trans_eq
      (by rw [norm_radialUnit_of_ne hx, mul_one])

/-- Squared angular gradient `|̸∇ f(x)|² = ‖∇ f(x)‖² - (∂_r f(x))²`. -/
def angularGradSq [CompleteSpace E] (f : E → ℝ) (x : E) : ℝ :=
  ‖∇ f x‖ ^ 2 - (radialDeriv f x) ^ 2

/-- Definitional unfolding of `PDE.DispersiveStrichartz.angularGradSq`. -/
theorem angularGradSq_def [CompleteSpace E] (f : E → ℝ) (x : E) :
    angularGradSq f x = ‖∇ f x‖ ^ 2 - (radialDeriv f x) ^ 2 := by
  rfl

/-- Squared angular gradient of the zero function vanishes identically. -/
@[simp]
theorem angularGradSq_zero [CompleteSpace E] (x : E) :
    angularGradSq (0 : E → ℝ) x = 0 := by
  simp [angularGradSq_def]

/-- Quadratic scaling of the squared angular gradient `|̸∇ (c • f)|² = c² * |̸∇ f|²`. -/
@[simp]
theorem angularGradSq_const_smul [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    angularGradSq (c • f) x = c ^ 2 * angularGradSq f x := by
  rw [angularGradSq_def, angularGradSq_def, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial, norm_smul, Real.norm_eq_abs, mul_pow, radialDeriv_const_smul, sq_abs]
  ring

/-- Negation invariance of the squared angular gradient `|̸∇ (-f)|² = |̸∇ f|²`. -/
@[simp]
theorem angularGradSq_neg [CompleteSpace E] (f : E → ℝ) (x : E) :
    angularGradSq (-f) x = angularGradSq f x := by
  simp [angularGradSq_def]

/-- Nonnegativity of the squared angular gradient `0 ≤ |̸∇ f(x)|²` everywhere on `E`. -/
theorem angularGradSq_nonneg [CompleteSpace E] (f : E → ℝ) (x : E) :
    0 ≤ angularGradSq f x := by
  have h : |radialDeriv f x| ≤ |‖∇ f x‖| := by
    rw [abs_norm]
    exact abs_radialDeriv_le_norm_gradient f x
  rw [angularGradSq_def]
  linarith [sq_le_sq.mpr h]

variable [FiniteDimensional ℝ E]

/-- Radial Morawetz multiplier `M f(x) = ∂_r f(x) + ((dim E - 1) / (2 ‖x‖)) f(x)`. -/
def morawetzMultiplier (f : E → ℝ) (x : E) : ℝ :=
  radialDeriv f x + (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * f x

/-- Definitional unfolding of `PDE.DispersiveStrichartz.morawetzMultiplier`. -/
theorem morawetzMultiplier_def (f : E → ℝ) (x : E) :
    morawetzMultiplier f x =
      radialDeriv f x + (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * f x := by
  rfl

/-- Radial Morawetz multiplier of the zero function vanishes identically. -/
@[simp]
theorem morawetzMultiplier_zero (x : E) :
    morawetzMultiplier (0 : E → ℝ) x = 0 := by
  simp [morawetzMultiplier_def]

/-- Scalar homogeneity of the radial Morawetz multiplier `M (c • f) = c * M f`. -/
@[simp]
theorem morawetzMultiplier_const_smul (c : ℝ) (f : E → ℝ) (x : E) :
    morawetzMultiplier (c • f) x = c * morawetzMultiplier f x := by
  rw [morawetzMultiplier_def, morawetzMultiplier_def, radialDeriv_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation linearity of the radial Morawetz multiplier `M (-f) = -M f`. -/
@[simp]
theorem morawetzMultiplier_neg (f : E → ℝ) (x : E) :
    morawetzMultiplier (-f) x = -morawetzMultiplier f x := by
  simp [morawetzMultiplier_def]
  ring

/-- Spatial Morawetz flux vector field `J_M(u)(t, x)`. -/
def morawetzSpatialFlux (u : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  morawetzMultiplier (u t) x • ∇ (u t) x +
    ((1 / 2 : ℝ) * ((timeDeriv u t x) ^ 2 - ‖∇ (u t) x‖ ^ 2) +
      (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖x‖ ^ 2)) * (u t x) ^ 2) • radialUnit x

/-- Definitional unfolding of `PDE.DispersiveStrichartz.morawetzSpatialFlux`. -/
theorem morawetzSpatialFlux_def (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    morawetzSpatialFlux u t x =
      morawetzMultiplier (u t) x • ∇ (u t) x +
        ((1 / 2 : ℝ) * ((timeDeriv u t x) ^ 2 - ‖∇ (u t) x‖ ^ 2) +
          (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖x‖ ^ 2)) * (u t x) ^ 2) • radialUnit x := by
  rfl

/-- Spatial Morawetz flux of the zero field vanishes identically. -/
@[simp]
theorem morawetzSpatialFlux_zero (t : ℝ) (x : E) :
    morawetzSpatialFlux (0 : ℝ → E → ℝ) t x = 0 := by
  simp [morawetzSpatialFlux_def]

/-- Quadratic scaling of the spatial Morawetz flux `J_M(c • u) = c^2 • J_M(u)`. -/
@[simp]
theorem morawetzSpatialFlux_const_smul (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    morawetzSpatialFlux (c • u) t x = c ^ 2 • morawetzSpatialFlux u t x := by
  rw [morawetzSpatialFlux_def, morawetzSpatialFlux_def, timeDeriv_const_smul]
  have hgrad : ∇ ((c • u) t) x = c • ∇ (u t) x := by
    simpa only [Pi.smul_apply, starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := u t) (x := x) c
  have hmult : morawetzMultiplier ((c • u) t) x = c * morawetzMultiplier (u t) x := by
    simpa only [Pi.smul_apply] using morawetzMultiplier_const_smul c (u t) x
  rw [hgrad, hmult, norm_smul, Real.norm_eq_abs]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs, smul_add, smul_smul]
  congr 2 <;> ring

/-- Negation invariance of the spatial Morawetz flux `J_M(-u) = J_M(u)`. -/
@[simp]
theorem morawetzSpatialFlux_neg (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    morawetzSpatialFlux (-u) t x = morawetzSpatialFlux u t x := by
  simpa only [neg_one_smul, neg_sq, one_pow, one_smul] using
    morawetzSpatialFlux_const_smul (-1 : ℝ) u t x

private def restrictSpatialCLMMor (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ F)

@[simp]
private lemma restrictSpatialCLMMor_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F →L[ℝ] ℝ) :
    restrictSpatialCLMMor F L = L.comp (ContinuousLinearMap.inr ℝ ℝ F) := rfl

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_pair_left_mor (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_pair_right_mor (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeDeriv_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ u s x) (timeDeriv u t x) t := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_mor t x)
  have hd' : HasDerivAt (fun s ↦ u s x)
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := hd
  rw [timeDeriv_def, hd'.deriv]
  exact hd'

omit [FiniteDimensional ℝ E] in
private lemma timeDeriv_eq_fderiv_uncurry_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_mor t x)
  exact (hasDerivAt_timeDeriv_mor hu t x).unique hd

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeDeriv_mor {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeDeriv u)) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : Function.uncurry (timeDeriv u) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨t, x⟩
    exact timeDeriv_eq_fderiv_uncurry_mor (hu.of_le hm1) t x
  rw [heq]
  exact (hu.fderiv_right hn).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeSecondDeriv_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ timeDeriv u s x) (timeSecondDeriv u t x) t :=
  hasDerivAt_timeDeriv_mor (contDiff_timeDeriv_mor (n := 1) hu (by norm_num)) t x

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeSecondDeriv_mor {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 2 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeSecondDeriv u)) :=
  contDiff_timeDeriv_mor (contDiff_timeDeriv_mor (n := n + 1) hu
    (by convert hn using 1; norm_num [add_assoc])) (by simp)

omit [FiniteDimensional ℝ E] in
private lemma contDiff_spatial_slice_mor {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_spatial_slice_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    fderiv ℝ (u t) x = restrictSpatialCLMMor E (fderiv ℝ (Function.uncurry u) (t, x)) := by
  rw [restrictSpatialCLMMor_apply]
  exact ((hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_pair_right_mor t x)).fderiv

private lemma contDiff_spatialGradient_mor {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × E ↦ ∇ (u p.1) p.2) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : (fun p : ℝ × E ↦ ∇ (u p.1) p.2) =
      fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm
        (restrictSpatialCLMMor E (fderiv ℝ (Function.uncurry u) p)) := by
    ext ⟨t, x⟩
    rw [gradient, fderiv_spatial_slice_mor (hu.of_le hm1) t x]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((restrictSpatialCLMMor E).contDiff.comp (hu.fderiv_right hn))

private lemma hasDerivAt_spatialGradient_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (timeDeriv u t) x) t := by
  let U := Function.uncurry u
  have hu1 : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) (by norm_num)
  have hDf : HasDerivAt (fderiv ℝ U ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) t :=
    (hu1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_mor t x)
  let Φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E := Φ.comp (restrictSpatialCLMMor E)
  have hG : HasDerivAt (fun s ↦ ∇ (u s) x) (L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0))) t := by
    have heq : (fun s ↦ ∇ (u s) x) = fun s ↦ L (fderiv ℝ U (s, x)) := by
      ext s
      have hs := fderiv_spatial_slice_mor (hu.of_le (m := 1) (by norm_num)) s x
      dsimp only [L, Φ, U]
      rw [gradient, ContinuousLinearMap.comp_apply, hs]
      rfl
    rw [heq]
    exact L.hasFDerivAt.comp_hasDerivAt t hDf
  have hcomm : restrictSpatialCLMMor E (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) =
      fderiv ℝ (timeDeriv u t) x := by
    ext v
    have hdt : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
      contDiff_timeDeriv_mor (n := 1) hu (by norm_num)
    have heq_dt : Function.uncurry (timeDeriv u) = fun q : ℝ × E ↦ fderiv ℝ U q (1, 0) := by
      ext ⟨s, y⟩
      exact timeDeriv_eq_fderiv_uncurry_mor (hu.of_le (m := 1) (by norm_num)) s y
    simp only [fderiv_spatial_slice_mor hdt t x, restrictSpatialCLMMor_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, heq_dt]
    rw [TauCeti.fderiv_clm_apply_const_apply (hu1.differentiable one_ne_zero (t, x)) (1, 0) (0, v)]
    exact (hu.contDiffAt (x := (t, x)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)
  have hLeq : L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) = ∇ (timeDeriv u t) x := by
    simp [L, Φ, hcomm, gradient]
  rwa [hLeq] at hG

private lemma continuous_waveOperator_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveOperator u p.1 p.2) := by
  have hdtt := (contDiff_timeSecondDeriv_mor (n := 1) hu (by norm_num)).continuous
  have hgrad1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) =
        fun p : ℝ × E ↦ restrictSpatialCLMMor E (fderiv ℝ (Function.uncurry u) p) := by
      funext ⟨t, x⟩; exact fderiv_spatial_slice_mor (hu.of_le (m := 1) (by norm_num)) t x
    rw [heq]; exact (restrictSpatialCLMMor E).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  let b := stdOrthonormalBasis ℝ E
  have hΔ : Continuous (fun p : ℝ × E ↦ Δ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ Δ (u p.1) p.2) =
        fun p : ℝ × E ↦ ∑ i, fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) p (0, b i) := by
      ext ⟨t, x⟩
      have hut := contDiff_spatial_slice_mor (hu.of_le (m := 2) (by norm_num)) t
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hut.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := hgrad1.clm_apply (contDiff_const (c := b i))
      have hd := (h1.differentiable one_ne_zero (t,
        x)).hasFDerivAt.comp x (hasFDerivAt_pair_right_mor t x)
      have hfd := hd.fderiv
      have h2 : fderiv ℝ (fun y : E ↦ fderiv ℝ (u t) y (b i)) x =
          fderiv ℝ ((fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) ∘ fun y : E ↦ (t, y)) x := rfl
      rw [h2, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦
      ((hgrad1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [waveOperator_def]; exact hdtt.sub hΔ

omit [FiniteDimensional ℝ E] in
private lemma timeDeriv_eq_zero_of_Ioo_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    timeDeriv u s x = 0 := by
  have hcont : Continuous (fun r ↦ timeDeriv u r x) :=
    (contDiff_timeDeriv_mor (n := 0) hu (by norm_num)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hIoo : ∀ r ∈ Set.Ioo a b, timeDeriv u r x = 0 := fun r hr ↦ by
    have hev : (fun q ↦ u q x) =ᶠ[𝓝 r] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp q (Ioo_subset_Icc_self hq) h)
    simp [timeDeriv_def, hev.deriv_eq]
  rw [← closure_Ioo hab.ne] at hs
  exact closure_minimal (fun r hr ↦ hIoo r hr) (isClosed_eq hcont continuous_const) hs

omit [FiniteDimensional ℝ E] in
private lemma timeSecondDeriv_eq_zero_of_Ioo_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    timeSecondDeriv u s x = 0 := by
  have hcont : Continuous (fun r ↦ timeSecondDeriv u r x) :=
    (contDiff_timeSecondDeriv_mor (n := 0) hu (by norm_num)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hIoo : ∀ r ∈ Set.Ioo a b, timeSecondDeriv u r x = 0 := fun r hr ↦ by
    have hev : (fun q ↦ timeDeriv u q x) =ᶠ[𝓝 r] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact timeDeriv_eq_zero_of_Ioo_mor (hu.of_le (m := 1) (by norm_num)) hab hsupp
        (Ioo_subset_Icc_self hq) hx
    simp [timeSecondDeriv_def, hev.deriv_eq]
  rw [← closure_Ioo hab.ne] at hs
  exact closure_minimal (fun r hr ↦ hIoo r hr) (isClosed_eq hcont continuous_const) hs

private lemma wave_vanish_outside_compact_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    u s x = 0 ∧ timeDeriv u s x = 0 ∧ timeSecondDeriv u s x = 0 ∧
      ∇ (u s) x = 0 ∧ Δ (u s) x = 0 ∧ waveOperator u s x = 0 := by
  have hu_x : u s x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hdt := timeDeriv_eq_zero_of_Ioo_mor (hu.of_le (m := 1) (by norm_num)) hab hsupp hs hx
  have hdtt := timeSecondDeriv_eq_zero_of_Ioo_mor (hu.of_le (m := 2) (by norm_num)) hab hsupp hs hx
  have hgrad : ∇ (u s) x = 0 := TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hΔ : Δ (u s) x = 0 := image_eq_zero_of_notMem_tsupport
    fun h ↦ hx (hsupp s hs (TauCeti.tsupport_laplacian_subset _ h))
  exact ⟨hu_x, hdt, hdtt, hgrad, hΔ, by simp [waveOperator_def, hdtt, hΔ]⟩

private lemma exists_bound_on_compact_prod_mor {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {K : Set Y} (hS : IsCompact S) (hS_ne : S.Nonempty) (hK : IsCompact K)
    {f : X → Y → ℝ} (hf : ContinuousOn (fun p : X × Y ↦ f p.1 p.2) (S ×ˢ K)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ S, ∀ x ∈ K, ‖f s x‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, le_rfl, fun _ _ _ hx ↦ hx.elim⟩
  · obtain ⟨p, _, hp⟩ :=
      (hS.prod hK).exists_isMaxOn ⟨(hS_ne.some, hK_ne.some), hS_ne.some_mem, hK_ne.some_mem⟩ hf.norm
    exact ⟨max 0 ‖f p.1 p.2‖, le_max_left _ _, fun s hs x hx ↦
      (hp (⟨hs, hx⟩ : (s, x) ∈ S ×ˢ K)).trans (le_max_right _ _)⟩

private lemma continuous_slice_of_continuousOn_prod_mor
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set X} {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {H : X → Y → ℝ} (hH_cont : ContinuousOn (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U))
    {s : X} (hs : s ∈ S) (hH_van : ∀ x ∉ K, H s x = 0) :
    Continuous (H s) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ K
  · have hc1 : ContinuousWithinAt (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U) (s, x) :=
      hH_cont (s, x) ⟨hs, hKU hx⟩
    have hc2 : ContinuousWithinAt (fun y : Y ↦ (s, y)) U x :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    have hc3 : ContinuousWithinAt (fun y : Y ↦ H s y) U x :=
      hc1.comp hc2 fun y hy ↦ ⟨hs, hy⟩
    exact hc3.continuousAt (hU.mem_nhds (hKU hx))
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (hH_van y hy).symm)

private lemma integrable_slice_of_continuousOn_prod_mor
    {X : Type*} [TopologicalSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (H : X → Y → ℝ) (hH_cont : ContinuousOn (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U))
    {s : X} (hs : s ∈ S) (hH_van : ∀ x ∉ K, H s x = 0) :
    Integrable (H s) μ :=
  (continuous_slice_of_continuousOn_prod_mor hK hU hKU hH_cont hs
    hH_van).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxn ↦ hx (hH_van x hxn))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuousOn_integral_of_continuousOn_of_support_subset_mor
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {a b : ℝ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {G : ℝ → E → ℝ} (hG_cont : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U))
    (hG_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, G s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, G s x ∂μ) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod_mor isCompact_Icc ⟨a, left_mem_Icc.mpr hab⟩ hK
      (hG_cont.mono (prod_mono_right hKU))
    let bound : E → ℝ := K.indicator fun _ ↦ B
    have hbound_int : Integrable bound μ :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    refine continuousOn_of_dominated (bound := bound)
      (fun s hs ↦ (continuous_slice_of_continuousOn_prod_mor hK hU hKU hG_cont hs
        (hG_supp s hs)).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦ ?_) hbound_int (Eventually.of_forall fun x s hs ↦ ?_)
    · by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]; exact hB s hs x hx
      · simp only [bound, indicator_of_notMem hx, hG_supp s hs x hx, norm_zero, le_refl]
    · by_cases hx : x ∈ K
      · have hc1 : ContinuousWithinAt (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U) (s, x) :=
          hG_cont (s, x) ⟨hs, hKU hx⟩
        have hc2 : ContinuousWithinAt (fun r : ℝ ↦ (r, x)) (Set.Icc a b) s :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        have hc3 : ContinuousWithinAt (fun r : ℝ ↦ G r x) (Set.Icc a b) s :=
          hc1.comp (f := fun r : ℝ ↦ (r, x)) hc2 fun r hr ↦ ⟨hr, hKU hx⟩
        exact hc3
      · exact continuousWithinAt_const.congr (fun r hr ↦ hG_supp r hr x hx) (hG_supp s hs x hx)
  · rw [Set.Icc_eq_empty hab]; exact continuousOn_empty _

private lemma continuous_waveEnergyDensity_mor {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveEnergyDensity u p.1 p.2) := by
  simp only [waveEnergyDensity_def]
  exact continuous_const.mul
    (((contDiff_timeDeriv_mor (n := 1) hu (by norm_num)).continuous.pow 2).add
      ((contDiff_spatialGradient_mor (n := 1) hu (by norm_num)).continuous.norm.pow 2))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma eq_zero_on_open_of_setIntegral_eq_zero_mor [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x : E, 0 ≤ f x)
    (hf_int_on : IntegrableOn f U μ) (hf_zero : ∫ x in U, f x ∂μ = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hae : f =ᵐ[μ.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nonneg) hf_int_on).mp hf_zero
  intro x hx
  by_contra hfx
  let V : Set E := U ∩ {y : E | 0 < f y}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hf_cont)
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨x, hx, lt_of_le_of_ne (hf_nonneg x) (Ne.symm hfx)⟩
  have hV_le : μ V ≤ (μ.restrict U) {y : E | f y ≠ 0} := by
    calc μ V = μ (V ∩ U) := by rw [Set.inter_eq_left.mpr Set.inter_subset_left]
      _ = (μ.restrict U) V := (Measure.restrict_apply hV_open.measurableSet).symm
      _ ≤ (μ.restrict U) {y : E | f y ≠ 0} := measure_mono fun y hy ↦ ne_of_gt hy.2
  exact hV_pos.ne' (le_antisymm (hV_le.trans_eq (ae_iff.mp hae)) bot_le)

private lemma hasGradientAt_const_mul' {f : E → ℝ} {f' : E} {x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.const_mul c).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]

private lemma hasGradientAt_add' {f g : E → ℝ} {f' g' : E} {x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.add hg.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]

private lemma hasGradientAt_sub' {f g : E → ℝ} {f' g' : E} {x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.sub hg.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]

private lemma hasGradientAt_mul' {f g : E → ℝ} {f' g' : E} {x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]

private lemma hasFDerivAt_inv_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖⁻¹)
      (InnerProductSpace.toDual ℝ E (-(‖x‖ ^ 2)⁻¹ • radialUnit x)) x := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (InnerProductSpace.toDual ℝ E (radialUnit x)) x := by
    refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
    ext v
    simp [radialUnit_def]
  refine ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp x hnorm).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasFDerivAt_inv_norm_sq {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2)⁻¹)
      (InnerProductSpace.toDual ℝ E ((-2 * (‖x‖ ^ 3)⁻¹) • radialUnit x)) x := by
  have hnorm_sq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 * ‖x‖) • radialUnit x)) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      radialUnit_def, real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
    have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hx_ne]
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  refine ((hasFDerivAt_inv hx2).comp x hnorm_sq).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hx_ne]

private lemma hasFDerivAt_radialUnit {x : E} (hx : x ≠ 0) :
    HasFDerivAt radialUnit
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (innerSL ℝ (radialUnit x)).smulRight (radialUnit x))) x := by
  have hinv := (hasFDerivAt_inv_norm hx).smul (hasFDerivAt_id x)
  refine hinv.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sub_apply,
    InnerProductSpace.toDual_apply_apply, radialUnit_def, smul_sub, smul_smul,
    real_inner_smul_left, id_eq]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  congr 1
  field_simp [hx_norm]

private lemma trace_fderiv_radialUnit {x : E} (hx : x ≠ 0) :
    LinearMap.trace ℝ E (fderiv ℝ radialUnit x) = ((Module.finrank ℝ E : ℝ) - 1) / ‖x‖ := by
  rw [(hasFDerivAt_radialUnit hx).fderiv]
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ⟪b i, (((‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (innerSL ℝ (radialUnit x)).smulRight (radialUnit x))) : E →L[ℝ] E) : E →ₗ[ℝ] E)
          (b i)⟫_ℝ =
        ‖x‖⁻¹ * (1 - ⟪radialUnit x, b i⟫_ℝ ^ 2) := fun i ↦ by
    change ⟪b i, ‖x‖⁻¹ • (b i - ⟪radialUnit x, b i⟫_ℝ • radialUnit x)⟫_ℝ = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow, real_inner_comm (b i)]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    b.sum_sq_inner_left (radialUnit x), norm_radialUnit_of_ne hx, one_pow]
  ring

private lemma trace_fderiv_gradient_eq_laplacian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ f) x) = Δ f x := by
  let b := stdOrthonormalBasis ℝ E
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  rw [LinearMap.trace_eq_sum_inner _ b,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf1.differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let Φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_fd : fderiv ℝ (∇ f) x = Φ.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (Φ.hasFDerivAt.comp x (hf1.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [hgrad_fd]
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))⟫_ℝ = _
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply,
    TauCeti.fderiv_clm_apply_const_apply (hf1.differentiable one_ne_zero x) (b i) (b i)]

private lemma trace_fderiv_smul {φ : E → ℝ} {Y : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hY : DifferentiableAt ℝ Y x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ φ y • Y y) x) =
      ⟪∇ φ x, Y x⟫_ℝ + φ x * LinearMap.trace ℝ E (fderiv ℝ Y x) := by
  have hfd : fderiv ℝ (fun y ↦ φ y • Y y) x =
      φ x • fderiv ℝ Y x + (fderiv ℝ φ x).smulRight (Y x) :=
    (hφ.hasFDerivAt.smul hY.hasFDerivAt).fderiv
  rw [hfd]
  change LinearMap.trace ℝ E
      (φ x • (fderiv ℝ Y x : E →ₗ[ℝ] E) + (fderiv ℝ φ x : E →ₗ[ℝ] ℝ).smulRight (Y x)) = _
  rw [map_add, map_smul (LinearMap.trace ℝ E) (φ x), smul_eq_mul, LinearMap.trace_smulRight]
  change φ x * LinearMap.trace ℝ E (fderiv ℝ Y x) + (fderiv ℝ φ x) (Y x) = _
  rw [gradient, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply, add_comm]

private lemma hasGradientAt_radialDeriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} (hx : x ≠ 0) :
    HasGradientAt (radialDeriv f)
      (fderiv ℝ (∇ f) x (radialUnit x) + ‖x‖⁻¹ • (∇ f x - radialDeriv f x • radialUnit x)) x := by
  have hgrad_fd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall fun y ↦ hf.differentiable (by norm_num) y) hgrad_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hgrad_fd.inner ℝ (hasFDerivAt_radialUnit hx)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, inner_sub_left, inner_smul_right, inner_sub_right, radialDeriv_def]
  have hs : ⟪fderiv ℝ (∇ f) x (radialUnit x), v⟫_ℝ = ⟪fderiv ℝ (∇ f) x v, radialUnit x⟫_ℝ :=
    (hsymm (radialUnit x) v).trans (real_inner_comm _ _)
  rw [hs]
  ring

private lemma hasGradientAt_morawetzMultiplier {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x : E} (hx : x ≠ 0) :
    HasGradientAt (morawetzMultiplier f)
      (fderiv ℝ (∇ f) x (radialUnit x) + ‖x‖⁻¹ • (∇ f x - radialDeriv f x • radialUnit x) +
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) • ∇ f x -
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖ ^ 2) * f x) • radialUnit x) x := by
  let c : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hinv : HasGradientAt (fun y : E ↦ ‖y‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • radialUnit x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_inv_norm hx)
  have hf_g : HasGradientAt f (∇ f x) x := (hf.differentiable (by norm_num) x).hasGradientAt
  have hcomb : HasGradientAt (morawetzMultiplier f)
      (fderiv ℝ (∇ f) x (radialUnit x) + ‖x‖⁻¹ • (∇ f x - radialDeriv f x • radialUnit x) +
        c • (‖x‖⁻¹ • ∇ f x + f x • (-(‖x‖ ^ 2)⁻¹ • radialUnit x))) x :=
    (hasGradientAt_add' (hasGradientAt_radialDeriv hf hx)
      (hasGradientAt_const_mul' c (hasGradientAt_mul' hinv hf_g))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [morawetzMultiplier_def, c]; ring)
  convert hcomb using 1
  rw [smul_add, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, add_assoc]
  congr 1
  congr 1 <;> congr 1 <;> dsimp only [c] <;> ring

private lemma hasGradientAt_morawetzFluxScalar {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) {x : E} (hx : x ≠ 0) :
    HasGradientAt
      (fun y ↦ (1 / 2 : ℝ) * ((timeDeriv u t y) ^ 2 - ‖∇ (u t) y‖ ^ 2) +
        (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖y‖ ^ 2)) * (u t y) ^ 2)
      (timeDeriv u t x • ∇ (timeDeriv u t) x - fderiv ℝ (∇ (u t)) x (∇ (u t) x) +
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖ ^ 2) * u t x) • ∇ (u t) x -
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖ ^ 3) * (u t x) ^ 2) • radialUnit x) x := by
  have hut_cd : ContDiff ℝ 2 (u t) := contDiff_spatial_slice_mor hu t
  have hgrad_fd : HasFDerivAt (∇ (u t)) (fderiv ℝ (∇ (u t)) x) x :=
    ((hut_cd.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall fun y ↦ hut_cd.differentiable (by norm_num) y) hgrad_fd
  have hdt_g : HasGradientAt (timeDeriv u t) (∇ (timeDeriv u t) x) x :=
    ((contDiff_spatial_slice_mor (contDiff_timeDeriv_mor (n := 1) hu (by norm_num))
      t).differentiable one_ne_zero x).hasGradientAt
  have hut_g : HasGradientAt (u t) (∇ (u t) x) x :=
    (hut_cd.differentiable (by norm_num) x).hasGradientAt
  have hdt2 : HasGradientAt (fun y ↦ (timeDeriv u t y) ^ 2)
      (timeDeriv u t x • ∇ (timeDeriv u t) x + timeDeriv u t x • ∇ (timeDeriv u t) x) x :=
    (hasGradientAt_mul' hdt_g hdt_g).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (timeDeriv u t y))
  have hgrad2 : HasGradientAt (fun y ↦ ‖∇ (u t) y‖ ^ 2)
      ((2 : ℝ) • fderiv ℝ (∇ (u t)) x (∇ (u t) x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hgrad_fd.inner ℝ hgrad_fd).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (real_inner_self_eq_norm_sq _).symm)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    have hs : ⟪fderiv ℝ (∇ (u t)) x (∇ (u t) x), v⟫_ℝ =
        ⟪fderiv ℝ (∇ (u t)) x v, ∇ (u t) x⟫_ℝ :=
      (hsymm (∇ (u t) x) v).trans (real_inner_comm _ _)
    rw [hs, real_inner_comm (∇ (u t) x) (fderiv ℝ (∇ (u t)) x v)]
    ring
  have hkin : HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ((timeDeriv u t y) ^ 2 - ‖∇ (u t) y‖ ^ 2))
      (timeDeriv u t x • ∇ (timeDeriv u t) x - fderiv ℝ (∇ (u t)) x (∇ (u t) x)) x := by
    convert hasGradientAt_const_mul' (1 / 2 : ℝ) (hasGradientAt_sub' hdt2 hgrad2) using 1
    module
  have hinv_sq : HasGradientAt (fun y : E ↦ (‖y‖ ^ 2)⁻¹)
      ((-2 * (‖x‖ ^ 3)⁻¹) • radialUnit x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_inv_norm_sq hx)
  have hut2 : HasGradientAt (fun y ↦ (u t y) ^ 2)
      (u t x • ∇ (u t) x + u t x • ∇ (u t) x) x :=
    (hasGradientAt_mul' hut_g hut_g).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (u t y))
  let c : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 4
  have hpot0 : HasGradientAt
      (fun y ↦ (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖y‖ ^ 2)) * (u t y) ^ 2)
      (c • ((‖x‖ ^ 2)⁻¹ • (u t x • ∇ (u t) x + u t x • ∇ (u t) x) +
        (u t x) ^ 2 • ((-2 * (‖x‖ ^ 3)⁻¹) • radialUnit x))) x :=
    (hasGradientAt_const_mul' c (hasGradientAt_mul' hinv_sq hut2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [c]; ring)
  have hpot : HasGradientAt
      (fun y ↦ (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖y‖ ^ 2)) * (u t y) ^ 2)
      ((((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖ ^ 2) * u t x) • ∇ (u t) x -
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖ ^ 3) * (u t x) ^ 2) • radialUnit x) x := by
    convert hpot0 using 1
    rw [← add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    congr 1 <;> congr 1 <;> dsimp only [c] <;> ring
  convert hasGradientAt_add' hkin hpot using 1
  abel

private lemma deriv_timeDeriv_mul_morawetzMultiplier {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    deriv (fun s ↦ timeDeriv u s x * morawetzMultiplier (u s) x) t =
      timeSecondDeriv u t x * morawetzMultiplier (u t) x +
        timeDeriv u t x * (⟪∇ (timeDeriv u t) x, radialUnit x⟫_ℝ +
          (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * timeDeriv u t x) := by
  have h1 := hasDerivAt_timeSecondDeriv_mor hu t x
  have h2 := (hasDerivAt_spatialGradient_mor hu t x).inner ℝ (hasDerivAt_const t (radialUnit x))
  rw [inner_zero_right, zero_add] at h2
  have h3 := (hasDerivAt_timeDeriv_mor (hu.of_le (m := 1) (by norm_num)) t x).const_mul
    (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖))
  have hm : HasDerivAt (fun s ↦ morawetzMultiplier (u s) x)
      (⟪∇ (timeDeriv u t) x, radialUnit x⟫_ℝ +
        (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * timeDeriv u t x) t :=
    h2.add h3
  exact (h1.mul hm).deriv

/-- **Pointwise radial Morawetz multiplier identity**: for any `C³` function `u : ℝ → E → ℝ` and
any `x ≠ 0`,
`□ u(t, x) · M u(t, x) =
  ∂_t (∂_t u · M u) - div_x J_M(u) + ‖x‖⁻¹ |̸∇ u|² + ((d - 1)(d - 3)/(4 ‖x‖³)) u²`. -/
theorem wave_morawetz_radial_multiplier_identity {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t : ℝ) {x : E} (hx : x ≠ 0) :
    waveOperator u t x * morawetzMultiplier (u t) x =
      deriv (fun s ↦ timeDeriv u s x * morawetzMultiplier (u s) x) t -
        LinearMap.trace ℝ E (fderiv ℝ (morawetzSpatialFlux u t) x) +
        ‖x‖⁻¹ * angularGradSq (u t) x +
        (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
          (4 * ‖x‖ ^ 3)) * (u t x) ^ 2 := by
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (m := 2) (by norm_num)
  have hut_cd : ContDiff ℝ 2 (u t) := contDiff_spatial_slice_mor hu2 t
  have hgrad_cd : ContDiff ℝ 1 (∇ (u t)) := hut_cd.gradient_right (m := 1) (by norm_num)
  have hM_grad := hasGradientAt_morawetzMultiplier hut_cd hx
  have hS_grad := hasGradientAt_morawetzFluxScalar hu2 t hx
  have hru_fd := hasFDerivAt_radialUnit hx
  let φ₁ : E → ℝ := morawetzMultiplier (u t)
  let Y₁ : E → E := ∇ (u t)
  let φ₂ : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ((timeDeriv u t y) ^ 2 - ‖∇ (u t) y‖ ^ 2) +
    (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖y‖ ^ 2)) * (u t y) ^ 2
  let Y₂ : E → E := radialUnit
  have hflux_fd : fderiv ℝ (morawetzSpatialFlux u t) x =
      fderiv ℝ (fun y ↦ φ₁ y • Y₁ y) x + fderiv ℝ (fun y ↦ φ₂ y • Y₂ y) x :=
    fderiv_add (hM_grad.differentiableAt.smul (hgrad_cd.differentiable one_ne_zero x))
      (hS_grad.differentiableAt.smul hru_fd.differentiableAt)
  have hdiv_sum : LinearMap.trace ℝ E (fderiv ℝ (morawetzSpatialFlux u t) x) =
      ⟪∇ φ₁ x, Y₁ x⟫_ℝ + φ₁ x * Δ (u t) x +
        (⟪∇ φ₂ x, Y₂ x⟫_ℝ + φ₂ x * (((Module.finrank ℝ E : ℝ) - 1) / ‖x‖)) := by
    rw [hflux_fd]
    change LinearMap.trace ℝ E
        ((fderiv ℝ (fun y ↦ φ₁ y • Y₁ y) x : E →ₗ[ℝ] E) +
          (fderiv ℝ (fun y ↦ φ₂ y • Y₂ y) x : E →ₗ[ℝ] E)) = _
    rw [map_add, trace_fderiv_smul hM_grad.differentiableAt (hgrad_cd.differentiable one_ne_zero x),
      trace_fderiv_gradient_eq_laplacian hut_cd x,
      trace_fderiv_smul hS_grad.differentiableAt hru_fd.differentiableAt,
        trace_fderiv_radialUnit hx]
  rw [hM_grad.gradient, hS_grad.gradient] at hdiv_sum
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall fun y ↦ hut_cd.differentiable (by norm_num) y)
    ((hgrad_cd.differentiable one_ne_zero x).hasFDerivAt)
  have hcancel : ⟪fderiv ℝ (∇ (u t)) x (radialUnit x), ∇ (u t) x⟫_ℝ =
      ⟪fderiv ℝ (∇ (u t)) x (∇ (u t) x), radialUnit x⟫_ℝ :=
    (hsymm (radialUnit x) (∇ (u t) x)).trans (real_inner_comm _ _)
  simp only [Y₁, Y₂, φ₁, φ₂, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_self_radialUnit_of_ne hx] at hdiv_sum
  rw [real_inner_comm (∇ (u t) x) (radialUnit x), ← radialDeriv_def (u t) x, hcancel] at hdiv_sum
  rw [deriv_timeDeriv_mul_morawetzMultiplier hu2 t x, hdiv_sum, waveOperator_def,
    morawetzMultiplier_def, angularGradSq_def]
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hx_ne]
  ring

/-- **Nonnegativity of Morawetz dispersion densities** in spatial dimension `3 ≤ dim E`. -/
theorem morawetz_dispersion_density_nonneg (hdim : 3 ≤ Module.finrank ℝ E)
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ ‖x‖⁻¹ * angularGradSq (u t) x ∧
      0 ≤ (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
        (4 * ‖x‖ ^ 3)) * (u t x) ^ 2 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (angularGradSq_nonneg (u t) x), ?_⟩
  have hd1 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
    linarith
  have hd3 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  positivity

private lemma integrable_trace_fderiv_of_hasCompactSupport [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) μ := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hXc.mono' fun x hx ↦ by_contra fun hn ↦ hx (by simp [fderiv_of_notMem_tsupport ℝ hn]))
  let b := stdOrthonormalBasis ℝ E
  have heq : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) =
      fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪b i, X y⟫_ℝ) x (b i) := by
    ext x
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : HasFDerivAt (fun y ↦ ⟪b i, X y⟫_ℝ) ((innerSL ℝ (b i)).comp (fderiv ℝ X x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt
    rw [hd.fderiv]
    rfl
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (((innerSL ℝ (b i)).contDiff.comp hX).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_trace_fderiv_eq_zero_of_hasCompactSupport [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hcomp : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦ ⟪b i, X y⟫_ℝ) x (b i)) μ := fun i ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      ((innerSL ℝ (b i)).contDiff.comp hX) (hXc.comp_left (map_zero _)) (b i)
  have heq : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) =
      fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪b i, X y⟫_ℝ) x (b i) := by
    ext x
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : HasFDerivAt (fun y ↦ ⟪b i, X y⟫_ℝ) ((innerSL ℝ (b i)).comp (fderiv ℝ X x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt
    rw [hd.fderiv]
    rfl
  rw [heq, integral_finsetSum _ fun i _ ↦ hcomp i]
  exact Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((innerSL ℝ (b i)).contDiff.comp hX) (hXc.comp_left (map_zero _)) (b i)

private lemma contDiff_morawetzSpatialFlux_of_zero_notMem {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hK : IsCompact K) (hK0 : (0 : E) ∉ K)
    (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContDiff ℝ 1 (morawetzSpatialFlux u t) ∧ HasCompactSupport (morawetzSpatialFlux u t) := by
  have hvan : ∀ x ∉ K, morawetzSpatialFlux u t x = 0 := fun x hx ↦ by
    have hv := wave_vanish_outside_compact_mor hu hab hsupp ht hx
    simp [morawetzSpatialFlux_def, morawetzMultiplier_def, radialDeriv_def, hv.1, hv.2.1,
      hv.2.2.2.1]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by_contra fun hn ↦ hx (hvan x hn)⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hK0) hvan)
  · have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (m := 2) (by norm_num)
    have hut_cd : ContDiff ℝ 2 (u t) := contDiff_spatial_slice_mor hu2 t
    have hdt_cd : ContDiff ℝ 1 (timeDeriv u t) :=
      contDiff_spatial_slice_mor (contDiff_timeDeriv_mor (n := 1) hu2 (by norm_num)) t
    have hgrad_cd : ContDiff ℝ 1 (∇ (u t)) := hut_cd.gradient_right (m := 1) (by norm_num)
    have hnorm_cd : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
    have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hru_cd : ContDiffAt ℝ 1 (radialUnit : E → E) x :=
      (hnorm_cd.inv hnorm_ne).smul contDiffAt_id
    have hmult_cd : ContDiffAt ℝ 1 (morawetzMultiplier (u t)) x :=
      (hgrad_cd.contDiffAt.inner ℝ hru_cd).add
        ((contDiffAt_const.div (contDiffAt_const.mul hnorm_cd) (by positivity)).mul
          (hut_cd.contDiffAt.of_le (m := 1) (by norm_num)))
    have hsc_cd : ContDiffAt ℝ 1
        (fun y : E ↦ (1 / 2 : ℝ) * ((timeDeriv u t y) ^ 2 - ‖∇ (u t) y‖ ^ 2) +
          (((Module.finrank ℝ E : ℝ) - 1) / (4 * ‖y‖ ^ 2)) * (u t y) ^ 2) x :=
      (contDiffAt_const.mul ((hdt_cd.contDiffAt.pow 2).sub
        ((hgrad_cd.contDiffAt.inner ℝ hgrad_cd.contDiffAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq _).symm)))).add
        ((contDiffAt_const.div (contDiffAt_const.mul (hnorm_cd.pow 2)) (by positivity)).mul
          ((hut_cd.contDiffAt.of_le (m := 1) (by norm_num)).pow 2))
    exact (hmult_cd.smul hgrad_cd.contDiffAt).add (hsc_cd.smul hru_cd)

/-- **Integrated radial Morawetz multiplier identity** on `[a, b] × E` for `C³` solutions with
uniform compact spatial support disjoint from `0`. -/
theorem wave_morawetz_integrated_identity [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∃ K : Set E, IsCompact K ∧ (0 : E) ∉ K ∧
      ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K) :
    ∫ t in a..b, ∫ x, waveOperator u t x * morawetzMultiplier (u t) x ∂μ =
      (∫ x, timeDeriv u b x * morawetzMultiplier (u b) x ∂μ -
        ∫ x, timeDeriv u a x * morawetzMultiplier (u a) x ∂μ) +
      (∫ t in a..b, ∫ x, ‖x‖⁻¹ * angularGradSq (u t) x ∂μ) +
      ∫ t in a..b, ∫ x,
        (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
          (4 * ‖x‖ ^ 3)) * (u t x) ^ 2 ∂μ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  obtain ⟨K, hK, hK0, hu_supp⟩ := hsupp
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isOpen_ne
  have hKU : K ⊆ U := fun x hx h0 ↦ hK0 (h0 ▸ hx)
  have hcont_norm : ContinuousOn (fun p : ℝ × E ↦ ‖p.2‖) ((Set.Icc a b) ×ˢ U) :=
    continuous_snd.norm.continuousOn
  have hnorm_ne : ∀ p ∈ (Set.Icc a b) ×ˢ U, ‖p.2‖ ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mpr hp.2
  have hcont_ru : ContinuousOn (fun p : ℝ × E ↦ radialUnit p.2) ((Set.Icc a b) ×ˢ U) :=
    (hcont_norm.inv₀ hnorm_ne).smul continuous_snd.continuousOn
  have hcont_grad : ContinuousOn (fun p : ℝ × E ↦ ∇ (u p.1) p.2) ((Set.Icc a b) ×ˢ U) :=
    (contDiff_spatialGradient_mor (n := 2) hu (by norm_num)).continuous.continuousOn
  have hcont_M : ContinuousOn (fun p : ℝ × E ↦ morawetzMultiplier (u p.1) p.2)
      ((Set.Icc a b) ×ˢ U) :=
    (hcont_grad.inner hcont_ru).add
      ((continuousOn_const.div (continuousOn_const.mul hcont_norm)
        (fun p hp ↦ mul_ne_zero two_ne_zero (hnorm_ne p hp))).mul hu.continuous.continuousOn)
  have hcont_ang : ContinuousOn (fun p : ℝ × E ↦ angularGradSq (u p.1) p.2)
      ((Set.Icc a b) ×ˢ U) :=
    (hcont_grad.norm.pow 2).sub ((hcont_grad.inner hcont_ru).pow 2)
  have hcont_f1_prod : ContinuousOn
      (fun p : ℝ × E ↦ waveOperator u p.1 p.2 * morawetzMultiplier (u p.1) p.2)
      ((Set.Icc a b) ×ˢ U) :=
    (continuous_waveOperator_mor hu).continuousOn.mul hcont_M
  have hcont_f2_prod : ContinuousOn
      (fun p : ℝ × E ↦ ‖p.2‖⁻¹ * angularGradSq (u p.1) p.2) ((Set.Icc a b) ×ˢ U) :=
    (hcont_norm.inv₀ hnorm_ne).mul hcont_ang
  have hcont_f3_prod : ContinuousOn
      (fun p : ℝ × E ↦ (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
        (4 * ‖p.2‖ ^ 3)) * (u p.1 p.2) ^ 2) ((Set.Icc a b) ×ˢ U) :=
    (continuousOn_const.div (continuousOn_const.mul (hcont_norm.pow 3))
      (fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hnorm_ne p hp)))).mul
      (hu.continuous.continuousOn.pow 2)
  let I : ℝ → ℝ := fun s ↦ ∫ x, timeDeriv u s x * morawetzMultiplier (u s) x ∂μ
  let f₁ : ℝ → ℝ := fun s ↦ ∫ x, waveOperator u s x * morawetzMultiplier (u s) x ∂μ
  let f₂ : ℝ → ℝ := fun s ↦ ∫ x, ‖x‖⁻¹ * angularGradSq (u s) x ∂μ
  let f₃ : ℝ → ℝ := fun s ↦ ∫ x,
    (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
      (4 * ‖x‖ ^ 3)) * (u s x) ^ 2 ∂μ
  have hI_cont : ContinuousOn I (Set.Icc a b) :=
    continuousOn_integral_of_continuousOn_of_support_subset_mor hK hU hKU
      ((contDiff_timeDeriv_mor (n := 2) hu (by norm_num)).continuous.continuousOn.mul hcont_M)
      fun s hs x hx ↦ by simp [(wave_vanish_outside_compact_mor hu hab_lt hu_supp hs hx).2.1]
  have hf₁_cont : ContinuousOn f₁ (Set.Icc a b) :=
    continuousOn_integral_of_continuousOn_of_support_subset_mor hK hU hKU hcont_f1_prod
      fun s hs x hx ↦ by simp [(wave_vanish_outside_compact_mor hu hab_lt hu_supp hs hx).2.2.2.2.2]
  have hf₂_cont : ContinuousOn f₂ (Set.Icc a b) :=
    continuousOn_integral_of_continuousOn_of_support_subset_mor hK hU hKU hcont_f2_prod
      fun s hs x hx ↦ by
        simp [angularGradSq_def, radialDeriv_def,
          (wave_vanish_outside_compact_mor hu hab_lt hu_supp hs hx).2.2.2.1]
  have hf₃_cont : ContinuousOn f₃ (Set.Icc a b) :=
    continuousOn_integral_of_continuousOn_of_support_subset_mor hK hU hKU hcont_f3_prod
      fun s hs x hx ↦ by simp [(wave_vanish_outside_compact_mor hu hab_lt hu_supp hs hx).1]
  have hI_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt I (f₁ s - f₂ s - f₃ s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs
    let η : ℝ := min (s - a) (b - s) / 2
    have hη_pos : 0 < η := by
      dsimp only [η]
      have : 0 < min (s - a) (b - s) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
      linarith
    have hsub_icc : Metric.closedBall s η ⊆ Set.Icc a b := fun r hr ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hr
      have hle1 : η ≤ (s - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hle2 : η ≤ (b - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith, by linarith⟩
    let G : ℝ → E → ℝ := fun r x ↦ timeDeriv u r x * morawetzMultiplier (u r) x
    let G' : ℝ → E → ℝ := fun r x ↦
      timeSecondDeriv u r x * morawetzMultiplier (u r) x +
        timeDeriv u r x * (⟪∇ (timeDeriv u r) x, radialUnit x⟫_ℝ +
          (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * timeDeriv u r x)
    have hG_cont_on : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U) :=
      (contDiff_timeDeriv_mor (n := 2) hu (by norm_num)).continuous.continuousOn.mul hcont_M
    have hG'_cont_on : ContinuousOn (fun p : ℝ × E ↦ G' p.1 p.2) ((Set.Icc a b) ×ˢ U) := by
      have hdtt : ContinuousOn (fun p : ℝ × E ↦ timeSecondDeriv u p.1 p.2) ((Set.Icc a b) ×ˢ U) :=
        (contDiff_timeSecondDeriv_mor (n := 1) hu (by norm_num)).continuous.continuousOn
      have hdt : ContinuousOn (fun p : ℝ × E ↦ timeDeriv u p.1 p.2) ((Set.Icc a b) ×ˢ U) :=
        (contDiff_timeDeriv_mor (n := 2) hu (by norm_num)).continuous.continuousOn
      have hgdt : ContinuousOn (fun p : ℝ × E ↦ ∇ (timeDeriv u p.1) p.2) ((Set.Icc a b) ×ˢ U) :=
        (contDiff_spatialGradient_mor (n := 1) (contDiff_timeDeriv_mor (n := 2) hu (by norm_num))
          (by norm_num)).continuous.continuousOn
      exact (hdtt.mul hcont_M).add (hdt.mul ((hgdt.inner hcont_ru).add
        ((continuousOn_const.div (continuousOn_const.mul hcont_norm)
          (fun p hp ↦ mul_ne_zero two_ne_zero (hnorm_ne p hp))).mul hdt)))
    obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod_mor (isCompact_closedBall s η)
      ⟨s, Metric.mem_closedBall_self hη_pos.le⟩ hK (hG'_cont_on.mono (prod_mono hsub_icc hKU))
    let bound : E → ℝ := K.indicator fun _ ↦ B
    have hbound_int : Integrable bound μ :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    have hG'_cont_s : Continuous (G' s) :=
      continuous_slice_of_continuousOn_prod_mor hK hU hKU hG'_cont_on hs_icc fun x hx ↦ by
        have hv := wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx
        simp [G', hv.2.1, hv.2.2.1]
    have h_diff : ∀ᵐ x ∂μ, ∀ r ∈ Metric.closedBall s η, HasDerivAt (G · x) (G' r x) r := by
      refine Eventually.of_forall fun x r hr ↦ ?_
      by_cases hx : x ∈ K
      · have h1 := hasDerivAt_timeSecondDeriv_mor (hu.of_le (m := 2) (by norm_num)) r x
        have h2 := (hasDerivAt_spatialGradient_mor (hu.of_le (m := 2) (by norm_num)) r x).inner ℝ
          (hasDerivAt_const r (radialUnit x))
        rw [inner_zero_right, zero_add] at h2
        have h3 := (hasDerivAt_timeDeriv_mor (hu.of_le (m := 1) (by norm_num)) r x).const_mul
          (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖))
        have hm : HasDerivAt (fun q ↦ morawetzMultiplier (u q) x)
            (⟪∇ (timeDeriv u r) x, radialUnit x⟫_ℝ +
              (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * timeDeriv u r x) r :=
          h2.add h3
        exact h1.mul hm
      · refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
        · have hr_oo : r ∈ Set.Ioo a b := by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hr
            have hle1 : η ≤ (s - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
            have hle2 : η ≤ (b - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
            exact ⟨by linarith, by linarith⟩
          filter_upwards [isOpen_Ioo.mem_nhds hr_oo] with q hq
          simp [G, (wave_vanish_outside_compact_mor hu hab_lt hu_supp
            (Ioo_subset_Icc_self hq) hx).2.1]
        · have hv := wave_vanish_outside_compact_mor hu hab_lt hu_supp (hsub_icc hr) hx
          simp [G', hv.2.1, hv.2.2.1]
    have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s hη_pos)
      (by
        filter_upwards [Metric.closedBall_mem_nhds s hη_pos] with r hr
        exact (continuous_slice_of_continuousOn_prod_mor hK hU hKU hG_cont_on (hsub_icc hr)
          fun x hx ↦ by
            simp [G, (wave_vanish_outside_compact_mor hu hab_lt hu_supp (hsub_icc hr)
              hx).2.1]).aestronglyMeasurable)
      (integrable_slice_of_continuousOn_prod_mor hK hU hKU G hG_cont_on hs_icc
        fun x hx ↦ by simp [G, (wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx).2.1])
      hG'_cont_s.aestronglyMeasurable
      (Eventually.of_forall fun x r hr ↦ by
        by_cases hx : x ∈ K
        · simp only [bound, indicator_of_mem hx]; exact hB r hr x hx
        · have hv := wave_vanish_outside_compact_mor hu hab_lt hu_supp (hsub_icc hr) hx
          simp [bound, hx, G', hv.2.1, hv.2.2.1])
      hbound_int h_diff).2
    obtain ⟨hflux_cd, hflux_supp⟩ :=
      contDiff_morawetzSpatialFlux_of_zero_notMem hu hab_lt hK hK0 hu_supp hs_icc
    have hdiv_zero := integral_trace_fderiv_eq_zero_of_hasCompactSupport (μ :=
      μ) hflux_cd hflux_supp
    have hpt_id : ∀ x : E,
        G' s x - LinearMap.trace ℝ E (fderiv ℝ (morawetzSpatialFlux u s) x) =
          waveOperator u s x * morawetzMultiplier (u s) x -
            ‖x‖⁻¹ * angularGradSq (u s) x -
            (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
              (4 * ‖x‖ ^ 3)) * (u s x) ^ 2 := by
      intro x
      by_cases hx : x ∈ K
      · have hid := wave_morawetz_radial_multiplier_identity hu s (hKU hx)
        have hder := deriv_timeDeriv_mul_morawetzMultiplier (hu.of_le (m := 2) (by norm_num)) s x
        have hder' : G' s x = timeSecondDeriv u s x * morawetzMultiplier (u s) x +
            timeDeriv u s x * (⟪∇ (timeDeriv u s) x, radialUnit x⟫_ℝ +
              (((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖x‖)) * timeDeriv u s x) := rfl
        rw [hder', ← hder]
        linarith
      · have hv := wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx
        have hflux_ev : morawetzSpatialFlux u s =ᶠ[𝓝 x] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
          have hvy := wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hy
          simp [morawetzSpatialFlux_def, hvy.1, hvy.2.1, hvy.2.2.2.1]
        have hfd0 : fderiv ℝ (morawetzSpatialFlux u s) x = 0 := by simp [hflux_ev.fderiv_eq]
        simp [G', hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2,
          angularGradSq_def, radialDeriv_def, hfd0]
    have hint_div := integrable_trace_fderiv_of_hasCompactSupport (μ := μ) hflux_cd hflux_supp
    have hint_G' := integrable_slice_of_continuousOn_prod_mor (μ := μ) hK hU hKU G' hG'_cont_on
      hs_icc fun x hx ↦ by
        have hv := wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx
        simp [G', hv.2.1, hv.2.2.1]
    have hint_f1 := integrable_slice_of_continuousOn_prod_mor (μ := μ) hK hU hKU
      (fun r x ↦ waveOperator u r x * morawetzMultiplier (u r) x) hcont_f1_prod hs_icc
      fun x hx ↦ by
        rw [(wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx).2.2.2.2.2, zero_mul]
    have hint_f2 := integrable_slice_of_continuousOn_prod_mor (μ := μ) hK hU hKU
      (fun r x ↦ ‖x‖⁻¹ * angularGradSq (u r) x) hcont_f2_prod hs_icc
      fun x hx ↦ by
        simp [angularGradSq_def, radialDeriv_def,
          (wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx).2.2.2.1]
    have hint_f3 := integrable_slice_of_continuousOn_prod_mor (μ := μ) hK hU hKU
      (fun r x ↦ (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
        (4 * ‖x‖ ^ 3)) * (u r x) ^ 2) hcont_f3_prod hs_icc
      fun x hx ↦ by
        rw [(wave_vanish_outside_compact_mor hu hab_lt hu_supp hs_icc hx).1, sq, mul_zero, mul_zero]
    have hderiv_val : ∫ x, G' s x ∂μ = f₁ s - f₂ s - f₃ s := by
      have hint_f12 : Integrable (fun x ↦ waveOperator u s x * morawetzMultiplier (u s) x -
          ‖x‖⁻¹ * angularGradSq (u s) x) μ := hint_f1.sub hint_f2
      have h1 : (∫ x, G' s x ∂μ) -
          ∫ x, LinearMap.trace ℝ E (fderiv ℝ (morawetzSpatialFlux u s) x : E →ₗ[ℝ] E) ∂μ =
          f₁ s - f₂ s - f₃ s := by
        rw [← integral_sub hint_G' hint_div, ← integral_sub hint_f1 hint_f2,
          ← integral_sub hint_f12 hint_f3]
        exact integral_congr_ae (Eventually.of_forall hpt_id)
      linarith [hdiv_zero]
    rwa [hderiv_val] at hparam
  have hf₁_int : IntervalIntegrable f₁ volume a b := hf₁_cont.intervalIntegrable_of_Icc hab
  have hf₂_int : IntervalIntegrable f₂ volume a b := hf₂_cont.intervalIntegrable_of_Icc hab
  have hf₃_int : IntervalIntegrable f₃ volume a b := hf₃_cont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hI_cont hI_deriv
    ((hf₁_int.sub hf₂_int).sub hf₃_int)
  rw [intervalIntegral.integral_sub (hf₁_int.sub hf₂_int) hf₃_int,
    intervalIntegral.integral_sub hf₁_int hf₂_int] at hftc
  change ∫ t in a..b, f₁ t = (I b - I a) + (∫ t in a..b, f₂ t) + ∫ t in a..b, f₃ t
  linarith

/-- **Integrated radial Morawetz angular-gradient dispersion bound**: in spatial dimension
`3 ≤ dim E`, any `C³` free wave (`□ u = 0`) with uniform compact spatial support disjoint from
`0` satisfies `∫_a^b ∫_E ‖x‖⁻¹ |̸∇ u|² dμ dt ≤ ∫_E ∂_t u(a) M u(a) dμ - ∫_E ∂_t u(b) M u(b) dμ`. -/
theorem wave_morawetz_integrated_dispersion_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hdim : 3 ≤ Module.finrank ℝ E) {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∃ K : Set E, IsCompact K ∧ (0 : E) ∉ K ∧
      ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    (hwave : ∀ s ∈ Set.Icc a b, ∀ x : E, waveOperator u s x = 0) :
    ∫ t in a..b, ∫ x, ‖x‖⁻¹ * angularGradSq (u t) x ∂μ ≤
      ∫ x, timeDeriv u a x * morawetzMultiplier (u a) x ∂μ -
        ∫ x, timeDeriv u b x * morawetzMultiplier (u b) x ∂μ := by
  have hid := wave_morawetz_integrated_identity (μ := μ) hu hab hsupp
  have hlhs : ∫ t in a..b, ∫ x, waveOperator u t x * morawetzMultiplier (u t) x ∂μ = 0 := by
    have hcongr : ∫ t in a..b, ∫ x, waveOperator u t x * morawetzMultiplier (u t) x ∂μ =
        ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      simp [hwave t ht]
    simpa only [intervalIntegral.integral_zero] using hcongr
  have hrad_nonneg : 0 ≤ ∫ t in a..b, ∫ x,
      (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 3) /
        (4 * ‖x‖ ^ 3)) * (u t x) ^ 2 ∂μ :=
    intervalIntegral.integral_nonneg hab fun t _ ↦
      integral_nonneg fun x ↦ (morawetz_dispersion_density_nonneg hdim u t x).2
  linarith

end Morawetz

end PDE.DispersiveStrichartz

end
