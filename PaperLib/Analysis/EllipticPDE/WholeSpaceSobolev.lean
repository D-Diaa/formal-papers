module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import PaperLib.Analysis.EllipticPDE.CalderonZygmund
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Translation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Whole-Space `W^{2,q}` Regularity and Planar `W^{2,q}(ℝ²) ↪ C₀(ℝ²) ∩ L^∞(ℝ²)`

Whole-space $L^p$ elliptic regularity ($1 < p < \infty$) for $-\Delta + 1$ via the
Mihlin–Hörmander multiplier theorem, planar $W^{2,q}(\mathbb{R}^2) \hookrightarrow
C_0(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ ($1 < q < \infty$), uniform unit-ball bounds,
and local Calderón–Zygmund + Morrey $L^\infty$ estimates on concentric planar balls.

## Main declarations

* `TauCeti.PDE.resolventSymbol`, `TauCeti.PDE.resolventDerivSymbol`,
  `TauCeti.PDE.resolventSecondDerivSymbol`: resolvent Fourier symbols with `HasTemperateGrowth`
  and Mihlin derivative bounds of arbitrary order.
* `TauCeti.PDE.neg_laplacian_add_self_toTemperedDistribution_eq_iff`: distributional
  $-\Delta u + u = \Theta$ in $\mathcal{S}'(E, \mathbb{C})$ vs. real Schwartz pairings.
* `TauCeti.PDE.exists_wkp_two_ae_eq_and_norm_le_of_neg_laplacian_add_self_eq`,
  `TauCeti.PDE.exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq`,
  `TauCeti.PDE.exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq_ofReal`:
  whole-space $W^{2,p}$ regularity and $\|w\|_{W^{2,p}} \le C \|\Theta\|_{L^p}$.
* `TauCeti.PDE.planarContinuousRep`, `TauCeti.PDE.planarContinuousRep_ae_eq`,
  `TauCeti.PDE.tendsto_cocompact_planarContinuousRep`,
  `TauCeti.PDE.exists_unitBall_bound_planarContinuousRep`: canonical $C_0(\mathbb{R}^2)$
  representative and uniform unit-ball bound.
* `TauCeti.PDE.exists_sup_closedBall_le_of_neg_laplacian_add_self_ae_eq`,
  `TauCeti.PDE.exists_sup_closedBall_le_of_neg_laplacian_add_self_weak`: local Calderón–Zygmund
  + Morrey $L^\infty$ estimate on concentric planar balls.
* `TauCeti.PDE.exists_pos_wkp_two_neg_laplacian_add_self`, `TauCeti.PDE.not_memLp_const_one`,
  `TauCeti.PDE.exists_memLp_not_exists_wkp_two_planar`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Laplacian LineDeriv NNReal
open scoped Real RealInnerProductSpace SchwartzMap Topology ZeroAtInfty

/-! ### Resolvent multiplier symbols and Mihlin bounds -/

section ResolventMultipliers

variable {E : Type*} [NormedAddCommGroup E]

/-- Fourier multiplier symbol `ξ ↦ ((2π)² ‖ξ‖² + 1)⁻¹` of `(1 - Δ)⁻¹`. -/
def resolventSymbol (ξ : E) : ℂ := ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `TauCeti.PDE.resolventSymbol`. -/
theorem resolventSymbol_def :
    (resolventSymbol (E := E)) =
      fun ξ : E ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
  ext ξ; rw [resolventSymbol]

/-- Pointwise evaluation of `TauCeti.PDE.resolventSymbol`. -/
@[simp, grind =]
theorem resolventSymbol_apply (ξ : E) :
    resolventSymbol ξ = ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [resolventSymbol]

variable [InnerProductSpace ℝ E]

/-- Fourier multiplier symbol `ξ ↦ (2π i ⟪ξ, v⟫) * ((2π)² ‖ξ‖² + 1)⁻¹` of
`∂_v (1 - Δ)⁻¹`. -/
def resolventDerivSymbol (v : E) (ξ : E) : ℂ :=
  (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) * resolventSymbol ξ

/-- Definitional unfolding of `TauCeti.PDE.resolventDerivSymbol`. -/
theorem resolventDerivSymbol_def (v : E) :
    resolventDerivSymbol v = fun ξ : E ↦
      (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) * (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  ext ξ; simp [resolventDerivSymbol]

/-- Pointwise evaluation of `TauCeti.PDE.resolventDerivSymbol`. -/
@[simp, grind =]
theorem resolventDerivSymbol_apply (v ξ : E) :
    resolventDerivSymbol v ξ =
      (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) * (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  simp [resolventDerivSymbol]

/-- Fourier multiplier symbol `ξ ↦ (-4π² ⟪ξ, v⟫ ⟪ξ, w⟫) * ((2π)² ‖ξ‖² + 1)⁻¹`
of `∂_v ∂_w (1 - Δ)⁻¹`. -/
def resolventSecondDerivSymbol (v w : E) (ξ : E) : ℂ :=
  (-(4 * π ^ 2) * ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ) * resolventSymbol ξ

/-- Definitional unfolding of `TauCeti.PDE.resolventSecondDerivSymbol`. -/
theorem resolventSecondDerivSymbol_def (v w : E) :
    resolventSecondDerivSymbol v w = fun ξ : E ↦
      (-(4 * π ^ 2) * ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ) *
        (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  ext ξ; simp [resolventSecondDerivSymbol]

/-- Pointwise evaluation of `TauCeti.PDE.resolventSecondDerivSymbol`. -/
@[simp, grind =]
theorem resolventSecondDerivSymbol_apply (v w ξ : E) :
    resolventSecondDerivSymbol v w ξ =
      (-(4 * π ^ 2) * ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ) *
        (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  simp [resolventSecondDerivSymbol]

/-- Coordinate evaluation of `resolventDerivSymbol` along a standard basis vector in `ℝⁿ`. -/
theorem resolventDerivSymbol_single {n : ℕ} (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    resolventDerivSymbol (EuclideanSpace.single j (1 : ℝ)) ξ =
      (2 * π * Complex.I * ξ.ofLp j) * (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  simp [EuclideanSpace.inner_single_right]

/-- Coordinate evaluation of `resolventSecondDerivSymbol` along standard basis vectors in
`ℝⁿ`. -/
theorem resolventSecondDerivSymbol_single {n : ℕ} (j k : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    resolventSecondDerivSymbol (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) ξ =
      (-(4 * π ^ 2) * ξ.ofLp j * ξ.ofLp k) *
        (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ)⁻¹ : ℂ) := by
  simp [EuclideanSpace.inner_single_right]

private def realResolventSymbol (ξ : E) : ℝ := ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹

private theorem realResolventSymbol_eq_rpow :
    (realResolventSymbol (E := E)) = fun ξ ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-1 : ℝ) := by
  ext ξ; rw [realResolventSymbol, Real.rpow_neg_one, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow]; congr 1; ring

private theorem contDiff_realResolventSymbol : ContDiff ℝ ∞ (realResolventSymbol (E := E)) := by
  rw [realResolventSymbol_eq_rpow]
  exact (contDiff_const.add ((contDiff_const.smul contDiff_id).norm_sq ℝ)).rpow_const_of_ne
    fun _ ↦ by positivity

private theorem exists_bracket_bound_mul_inner {f : E → ℝ} {a : ℝ} (hf : ContDiff ℝ ∞ f)
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (a - k / 2)) (v : E) (k : ℕ) :
    ∃ C : ℝ, ∀ ξ : E, ‖iteratedFDeriv ℝ k (fun ξ : E ↦ ⟪ξ, v⟫_ℝ * f ξ) ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((a + 1 / 2) - k / 2) := by
  rw [show (fun ξ : E ↦ ⟪ξ, v⟫_ℝ * f ξ) = fun ξ ↦ f ξ • (innerSL ℝ v) ξ from by
    ext ξ; rw [smul_eq_mul, innerSL_apply_apply, real_inner_comm, mul_comm]]
  obtain ⟨C, hC⟩ := (innerSL ℝ v).exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow
    (hf.of_le (mod_cast le_top)) (fun i _ ↦ hbd i) (k := k)
  exact ⟨C, fun ξ ↦ (hC ξ).trans_eq (by ring_nf)⟩

private theorem hasTemperateGrowth_and_mihlin_of_real_symbol {f : E → ℝ} {a : ℝ} (ha : a ≤ 0)
    (hf : ContDiff ℝ ∞ f)
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (a - k / 2)) (c : ℂ) :
    (fun ξ : E ↦ c * (f ξ : ℂ)).HasTemperateGrowth ∧ ∀ N : ℕ, ∃ A : ℝ≥0, ∀ k ≤ N,
      ∀ ξ : E, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (fun ξ : E ↦ c * (f ξ : ℂ)) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  let L : ℝ →L[ℝ] ℂ := c • Complex.ofRealCLM
  have hL_eq : (fun ξ : E ↦ c * (f ξ : ℂ)) = fun ξ ↦ L (f ξ) := by ext ξ; simp [L]
  have hL_bd (k : ℕ) : ∃ C : ℝ, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun ξ : E ↦ c * (f ξ : ℂ)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
    obtain ⟨C, hC⟩ := hbd k; refine ⟨‖L‖ * max C 0, fun ξ ↦ ?_⟩; rw [hL_eq]
    have hle : (1 + ‖ξ‖ ^ 2) ^ (a - k / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
    calc ‖iteratedFDeriv ℝ k (fun x ↦ L (f x)) ξ‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k f ξ‖ :=
          L.norm_iteratedFDeriv_comp_left hf.contDiffAt (mod_cast le_top)
      _ ≤ ‖L‖ * (max C 0 * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) := mul_le_mul_of_nonneg_left
          ((hC ξ).trans <| (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hle (le_max_right _ _))) (norm_nonneg L)
      _ = (‖L‖ * max C 0) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by ring
  refine ⟨?_, fun N ↦ ?_⟩
  · refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := 0)
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)) fun k ↦ ?_
    obtain ⟨C, hC⟩ := hL_bd k; exact ⟨C, fun ξ ↦ by simpa only [zero_sub] using hC ξ⟩
  · choose C hC using hL_bd; refine ⟨∑ k ∈ Finset.range (N + 1), ‖C k‖₊, fun k hk ξ hξ ↦ ?_⟩
    have hCk : ‖C k‖ ≤ ∑ j ∈ Finset.range (N + 1), ‖C j‖₊ := by
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ ‖C j‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    calc ‖iteratedFDeriv ℝ k (fun ξ : E ↦ c * (f ξ : ℂ)) ξ‖
        ≤ ‖C k‖ * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
          (hC k ξ).trans (mul_le_mul_of_nonneg_right (Real.le_norm_self _) (by positivity))
      _ ≤ (∑ j ∈ Finset.range (N + 1), ‖C j‖₊ : ℝ≥0) * (1 / ‖ξ‖ ^ k) :=
          mul_le_mul hCk (Real.one_add_sq_rpow_neg_le (norm_pos_iff.mpr hξ) k)
            (by positivity) (by positivity)
      _ = (∑ j ∈ Finset.range (N + 1), ‖C j‖₊ : ℝ≥0) / ‖ξ‖ ^ k := mul_one_div _ _

private theorem mihlin_resolventSymbol :
    (resolventSymbol (E := E)).HasTemperateGrowth ∧
      ∀ N : ℕ, ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (resolventSymbol (E := E)) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  rw [show (resolventSymbol (E := E)) = fun ξ ↦ (1 : ℂ) * (realResolventSymbol ξ : ℂ) from by
    ext ξ; rw [resolventSymbol_apply, realResolventSymbol, one_mul]]
  refine hasTemperateGrowth_and_mihlin_of_real_symbol (a := (-1 : ℝ)) (by norm_num)
    contDiff_realResolventSymbol (fun k ↦ ?_) 1
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le (E := E)
    (c := 2 * π) (by positivity) (-1) k
  exact ⟨C, fun ξ ↦ by rw [realResolventSymbol_eq_rpow]; exact hC ξ⟩

private theorem mihlin_resolventDerivSymbol (v : E) :
    (resolventDerivSymbol v).HasTemperateGrowth ∧
      ∀ N : ℕ, ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (resolventDerivSymbol v) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  rw [show resolventDerivSymbol v = fun ξ ↦
      (2 * π * Complex.I) * ((⟪ξ, v⟫_ℝ * realResolventSymbol ξ : ℝ) : ℂ) from by
    ext ξ; simp only [resolventDerivSymbol, resolventSymbol_apply, realResolventSymbol,
      Complex.ofReal_mul]; ring]
  refine hasTemperateGrowth_and_mihlin_of_real_symbol (a := (-1 : ℝ) + 1 / 2) (by norm_num)
    (by simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).contDiff.mul contDiff_realResolventSymbol)
    (exists_bracket_bound_mul_inner contDiff_realResolventSymbol (fun k ↦ ?_) v)
    (2 * π * Complex.I)
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le (E := E)
    (c := 2 * π) (by positivity) (-1) k
  exact ⟨C, fun ξ ↦ by rw [realResolventSymbol_eq_rpow]; exact hC ξ⟩

private theorem mihlin_resolventSecondDerivSymbol (v w : E) :
    (resolventSecondDerivSymbol v w).HasTemperateGrowth ∧
      ∀ N : ℕ, ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (resolventSecondDerivSymbol v w) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  rw [show resolventSecondDerivSymbol v w = fun ξ ↦ (-(4 * π ^ 2) : ℂ) *
      ((⟪ξ, w⟫_ℝ * (⟪ξ, v⟫_ℝ * realResolventSymbol ξ) : ℝ) : ℂ) from by
    ext ξ; simp only [resolventSecondDerivSymbol, resolventSymbol_apply, realResolventSymbol,
      Complex.ofReal_mul]; ring]
  have hf1 : ContDiff ℝ ∞ (fun ξ : E ↦ ⟪ξ, v⟫_ℝ * realResolventSymbol ξ) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).contDiff.mul contDiff_realResolventSymbol
  have hf2 : ContDiff ℝ ∞ (fun ξ : E ↦ ⟪ξ, w⟫_ℝ * (⟪ξ, v⟫_ℝ * realResolventSymbol ξ)) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ w).contDiff.mul hf1
  refine hasTemperateGrowth_and_mihlin_of_real_symbol (a := (-1 : ℝ) + 1 / 2 + 1 / 2)
    (by norm_num) hf2 (exists_bracket_bound_mul_inner hf1
      (exists_bracket_bound_mul_inner contDiff_realResolventSymbol (fun k ↦ ?_) v) w)
    (-(4 * π ^ 2))
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le (E := E)
    (c := 2 * π) (by positivity) (-1) k
  exact ⟨C, fun ξ ↦ by rw [realResolventSymbol_eq_rpow]; exact hC ξ⟩

/-- The resolvent symbol `((2π)² ‖ξ‖² + 1)⁻¹` has temperate growth. -/
theorem hasTemperateGrowth_resolventSymbol : (resolventSymbol (E := E)).HasTemperateGrowth :=
  mihlin_resolventSymbol.1

/-- The resolvent symbol satisfies Mihlin's derivative bound of every order `N`. -/
theorem exists_norm_iteratedFDeriv_resolventSymbol_le (N : ℕ) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resolventSymbol (E := E)) ξ‖ ≤ A / ‖ξ‖ ^ k :=
  mihlin_resolventSymbol.2 N

/-- The first-derivative resolvent symbol `(2π i ⟪ξ, v⟫) ((2π)² ‖ξ‖² + 1)⁻¹` has
temperate growth. -/
theorem hasTemperateGrowth_resolventDerivSymbol (v : E) :
    (resolventDerivSymbol v).HasTemperateGrowth :=
  (mihlin_resolventDerivSymbol v).1

/-- The first-derivative resolvent symbol satisfies Mihlin's derivative bound of every order
`N`. -/
theorem exists_norm_iteratedFDeriv_resolventDerivSymbol_le (v : E) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resolventDerivSymbol v) ξ‖ ≤ A / ‖ξ‖ ^ k :=
  (mihlin_resolventDerivSymbol v).2 N

/-- The second-derivative resolvent symbol `(-4π² ⟪ξ, v⟫ ⟪ξ, w⟫) ((2π)² ‖ξ‖² + 1)⁻¹`
has temperate growth. -/
theorem hasTemperateGrowth_resolventSecondDerivSymbol (v w : E) :
    (resolventSecondDerivSymbol v w).HasTemperateGrowth :=
  (mihlin_resolventSecondDerivSymbol v w).1

/-- The second-derivative resolvent symbol satisfies Mihlin's derivative bound of every order
`N`. -/
theorem exists_norm_iteratedFDeriv_resolventSecondDerivSymbol_le (v w : E) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resolventSecondDerivSymbol v w) ξ‖ ≤ A / ‖ξ‖ ^ k :=
  (mihlin_resolventSecondDerivSymbol v w).2 N

end ResolventMultipliers

/-! ### Whole-space `W^{2,p}` regularity for `-Δ u + u = Θ` -/

section WholeSpaceRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distributional `-Δ u + u = Θ` in `𝓢'(E, ℂ)` is equivalent to the real Schwartz test
pairing `∫ u (-Δ φ + φ) = ∫ Θ φ` for all `φ : 𝓢(E, ℝ)`. -/
theorem neg_laplacian_add_self_toTemperedDistribution_eq_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u Θ : Lp ℝ p (volume : Measure E)) :
    -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) +
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp Θ) ↔
      ∀ φ : 𝓢(E, ℝ), ∫ x, u x * (-Δ φ x + φ x) = ∫ x, Θ x * φ x := by
  have heval (φ : 𝓢(E, ℝ)) :
      (-Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) +
          Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))
          (φ.postcompCLM Complex.ofRealCLM) = ((∫ x, u x * (-Δ φ x + φ x) : ℝ) : ℂ) := by
    have hlap : Δ (φ.postcompCLM Complex.ofRealCLM) = (Δ φ).postcompCLM Complex.ofRealCLM := by
      ext x; simp only [SchwartzMap.laplacian_apply, SchwartzMap.postcompCLM_apply,
        Complex.ofRealCLM_apply]
      exact ((φ.smooth 2).contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    have htest : (-Δ φ + φ).postcompCLM Complex.ofRealCLM =
        -Δ (φ.postcompCLM Complex.ofRealCLM) + φ.postcompCLM Complex.ofRealCLM := by
      rw [hlap]; ext x; simp
    have hlhs : (-Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) +
          Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))
          (φ.postcompCLM Complex.ofRealCLM) =
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))
          ((-Δ φ + φ).postcompCLM Complex.ofRealCLM) := by
      rw [htest, add_apply, neg_apply, TemperedDistribution.laplacian_apply_apply, map_add, map_neg]
    rw [hlhs, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    exact congrArg Complex.ofReal (integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm]))
  constructor
  · intro h φ
    have h' := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (φ.postcompCLM Complex.ofRealCLM)) h
    rw [heval φ, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM] at h'
    exact Complex.ofReal_injective (by simpa only [mul_comm (φ _)] using h')
  · intro h; refine TemperedDistribution.ext_real fun φ _ ↦ ?_
    rw [heval φ, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    exact congrArg Complex.ofReal (by simpa only [mul_comm (φ _)] using h φ)

private theorem lineDeriv_resolvent_fourierMultiplier {f : 𝓢'(E, ℂ)} (v : E) :
    ∂_{v} (TemperedDistribution.fourierMultiplierCLM ℂ resolventSymbol f) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resolventDerivSymbol v) f := by
  have hinner : (fun ξ : E ↦ ((inner ℝ ξ v : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hsmul := congrArg (· f) (TemperedDistribution.fourierMultiplierCLM_smul (F := ℂ)
    (hasTemperateGrowth_resolventSymbol.mul hinner) (2 * π * Complex.I))
  simp only [smul_apply] at hsmul
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      hasTemperateGrowth_resolventSymbol hinner, ← hsmul]
  congr 2; ext ξ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, resolventDerivSymbol]; ring

private theorem lineDeriv_lineDeriv_resolvent_fourierMultiplier {f : 𝓢'(E, ℂ)} (v w : E) :
    ∂_{w} (∂_{v} (TemperedDistribution.fourierMultiplierCLM ℂ resolventSymbol f)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resolventSecondDerivSymbol v w) f := by
  have hinner : (fun ξ : E ↦ ((inner ℝ ξ w : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hsmul := congrArg (· f) (TemperedDistribution.fourierMultiplierCLM_smul (F := ℂ)
    ((hasTemperateGrowth_resolventDerivSymbol v).mul hinner) (2 * π * Complex.I))
  simp only [smul_apply] at hsmul
  rw [lineDeriv_resolvent_fourierMultiplier, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_resolventDerivSymbol v) hinner, ← hsmul]
  congr 2; ext ξ
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, resolventDerivSymbol,
    resolventSecondDerivSymbol]
  have hI : Complex.I * Complex.I = -1 := by simpa only [sq] using Complex.I_sq
  calc (2 * ↑π * Complex.I) *
        ((2 * ↑π * Complex.I * ↑⟪ξ, v⟫_ℝ * resolventSymbol ξ) * ↑⟪ξ, w⟫_ℝ)
      = (4 * ↑π ^ 2 * (Complex.I * Complex.I) * ↑⟪ξ, v⟫_ℝ * ↑⟪ξ, w⟫_ℝ) *
          resolventSymbol ξ := by ring
    _ = (-(4 * ↑π ^ 2) * ↑⟪ξ, v⟫_ℝ * ↑⟪ξ, w⟫_ℝ) * resolventSymbol ξ := by rw [hI]; ring

private theorem norm_reCLM_compLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : Lp ℂ p (volume : Measure E)) : ‖Complex.reCLM.compLp z‖ ≤ ‖z‖ :=
  (Complex.reCLM.norm_compLp_le z).trans (mul_le_of_le_one_left (norm_nonneg z)
    (Complex.reCLM.opNorm_le_bound zero_le_one fun c ↦ by simpa using Complex.abs_re_le_norm c))

private def basisInsertL (e : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (innerSL ℝ w).smulRight e
      map_add' := fun _ _ ↦ by ext h; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext h; simp [smul_smul] }

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_basisInsertL_le {e : E} (he : ‖e‖ ≤ 1) : ‖basisInsertL e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_; rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun h ↦ ?_
  change ‖⟪w, h⟫_ℝ • e‖ ≤ ‖w‖ * ‖h‖; rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    ((mul_one _).trans_le (abs_real_inner_le_norm w h))

private theorem inner_sum_toSpanSingleton_ae {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {p : ℝ≥0∞}
    (u : ι → Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (k : ι) :
    (fun x ↦ innerSL ℝ ((∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLp (u j)) x)
        (b k)) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] u k := by
  classical
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun j ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLp (u j),
    ae_all_iff.mpr fun j ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (b j)).coeFn_compLp (u j)] with x hsum hcomp
  rw [hsum, innerSL_apply_apply, sum_inner]; simp [hcomp, inner_smul_left, b.inner_eq_ite]

private theorem hasWeakLineDerivOn_reCLM_cast {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {z z' : Lp ℂ p (volume : Measure E)} {v : E} (hz : ∂_{v} (z : 𝓢'(E, ℂ)) = z') :
    let hvol : (volume : Measure E) =
        (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by simp
    HasWeakLineDerivOn (volume : Measure E) ⊤ (castLpₗᵢ (𝕜 := ℝ) hvol (Complex.reCLM.compLp z))
      (castLpₗᵢ (𝕜 := ℝ) hvol (Complex.reCLM.compLp z')) v := by
  intro hvol
  have hre :=
    (hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hz).clm_comp Complex.reCLM
  refine (hre.congr_ae (ae_restrict_of_ae ?_)).congr_ae_deriv (ae_restrict_of_ae ?_)
  · filter_upwards [Complex.reCLM.coeFn_compLp z] with x hx; rw [coeFn_castLpₗᵢ hvol _ x, hx]
  · filter_upwards [Complex.reCLM.coeFn_compLp z'] with x hx; rw [coeFn_castLpₗᵢ hvol _ x, hx]

/-- **Whole-space `Lᵖ` elliptic regularity (`1 < p < ∞`)**: if `u, Θ ∈ Lᵖ(E)` satisfy
`-Δ u + u = Θ` in `𝓢'(E, ℂ)`, then `u` is represented by `w ∈ W^{2,p}(E)` with
`‖w‖_{W^{2,p}} ≤ C ‖Θ‖_{Lᵖ}`, where `C` depends only on `E` and `p`. -/
theorem exists_wkp_two_ae_eq_and_norm_le_of_neg_laplacian_add_self_eq [Nontrivial E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u Θ : Lp ℝ p (volume : Measure E)),
        -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) +
            Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u) =
          Lp.toTemperedDistribution (Complex.ofRealCLM.compLp Θ) →
        ∃ w : Wkp (volume : Measure E) ⊤ p 2,
          (Wkp.value 2 w : E → ℝ) =ᵐ[volume] u ∧ ‖w‖ ≤ C * ‖Θ‖ := by
  let b := stdOrthonormalBasis ℝ E; let N : ℕ := finrank ℝ E + 1
  obtain ⟨C_MH, hC_MH⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le
      (F := ℂ) (V := E) (by omega : finrank ℝ E < 2 * N) hp hp_top
  obtain ⟨A₀, hA₀⟩ := exists_norm_iteratedFDeriv_resolventSymbol_le (E := E) N
  choose A₁ hA₁ using fun j ↦ exists_norm_iteratedFDeriv_resolventDerivSymbol_le (b j) N
  choose A₂ hA₂ using
    fun j k ↦ exists_norm_iteratedFDeriv_resolventSecondDerivSymbol_le (b j) (b k) N
  let C : ℝ := C_MH * (A₀ + ∑ j, A₁ j + ∑ j, ∑ k, A₂ j k)
  refine ⟨C, by positivity, fun u Θ hpde ↦ ?_⟩
  let Uc := Complex.ofRealCLM.compLp u; let Fc := Complex.ofRealCLM.compLp Θ
  have hUc_eq : (Uc : 𝓢'(E, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ resolventSymbol (Fc : 𝓢'(E, ℂ)) := by
    have hres := congrArg (TemperedDistribution.laplacianResolvent ℂ 1)
      (by simpa only [one_smul] using hpde : -Δ (Uc : 𝓢'(E, ℂ)) + (1 : ℝ) • Uc = Fc)
    rw [TemperedDistribution.laplacianResolvent_neg_laplacian_add_smul zero_lt_one,
      TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM] at hres
    simpa only [resolventSymbol_def] using hres
  have hFc_norm : ‖Fc‖ ≤ ‖Θ‖ := (Complex.ofRealCLM.norm_compLp_le Θ).trans
    (mul_le_of_le_one_left (norm_nonneg Θ)
      (Complex.ofRealCLM.opNorm_le_bound zero_le_one fun _ ↦ by simp))
  obtain ⟨z₀, hz₀, hz₀_norm⟩ := hC_MH hasTemperateGrowth_resolventSymbol hA₀ Fc
  have hUc_z₀ : Uc = z₀ := Lp.ext <| Lp.ae_eq_of_toTemperedDistribution_apply_eq Uc
    ((Lp.memLp z₀).locallyIntegrable Fact.out) fun φ ↦ by
      rw [hUc_eq, hz₀, Lp.toTemperedDistribution_apply]
  have hre_Uc : Complex.reCLM.compLp Uc = u := Lp.ext <| by
    filter_upwards [Complex.reCLM.coeFn_compLp Uc, Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
    dsimp only [Uc] at h1; rw [h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.ofReal_re]
  have hu_norm : ‖u‖ ≤ C_MH * A₀ * ‖Θ‖ :=
    (by rw [← hre_Uc] : ‖u‖ = ‖Complex.reCLM.compLp Uc‖).trans_le <|
      (norm_reCLM_compLp_le Uc).trans <| (by rw [hUc_z₀] : ‖Uc‖ = ‖z₀‖).trans_le <|
        hz₀_norm.trans (by gcongr)
  have h₁ : ∀ j, ∃ z : Lp ℂ p (volume : Measure E),
      ∂_{b j} (Uc : 𝓢'(E, ℂ)) = z ∧ ‖z‖ ≤ C_MH * A₁ j * ‖Θ‖ := fun j ↦ by
    obtain ⟨z, hz, hzn⟩ := hC_MH (hasTemperateGrowth_resolventDerivSymbol (b j)) (hA₁ j) Fc
    exact ⟨z, by rw [hUc_eq, lineDeriv_resolvent_fourierMultiplier, hz], hzn.trans (by gcongr)⟩
  choose z₁ hz₁ hz₁_norm using h₁
  have h₂ : ∀ j k, ∃ z : Lp ℂ p (volume : Measure E),
      ∂_{b k} (z₁ j : 𝓢'(E, ℂ)) = z ∧ ‖z‖ ≤ C_MH * A₂ j k * ‖Θ‖ := fun j k ↦ by
    obtain ⟨z, hz, hzn⟩ :=
      hC_MH (hasTemperateGrowth_resolventSecondDerivSymbol (b j) (b k)) (hA₂ j k) Fc
    exact ⟨z, by rw [← hz₁ j, hUc_eq, lineDeriv_lineDeriv_resolvent_fourierMultiplier, hz],
      hzn.trans (by gcongr)⟩
  choose z₂ hz₂ hz₂_norm using h₂
  have hvol : (volume : Measure E) = (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
    simp
  let u₀ := castLpₗᵢ (𝕜 := ℝ) hvol u
  let u₁ := fun j ↦ castLpₗᵢ (𝕜 := ℝ) hvol (Complex.reCLM.compLp (z₁ j))
  let u₂ := fun j k ↦ castLpₗᵢ (𝕜 := ℝ) hvol (Complex.reCLM.compLp (z₂ j k))
  let g := ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLp (u₁ j)
  have hw₁ : HasWeakFDerivOn (volume : Measure E) ⊤ u₀ (fun x ↦ innerSL ℝ (g x)) :=
    b.toBasis.hasWeakFDerivOn_of_forall (Lp.locallyIntegrableOn u₀ Fact.out) fun k ↦ by
      have hwd : HasWeakLineDerivOn (volume : Measure E) ⊤ u₀ (u₁ k) (b k) := by
        simpa only [u₀, u₁, hre_Uc] using hasWeakLineDerivOn_reCLM_cast (hz₁ k)
      simpa only [OrthonormalBasis.coe_toBasis] using
        hwd.congr_ae_deriv (inner_sum_toSpanSingleton_ae b u₁ k).symm
  let w₁ : W1p (volume : Measure E) ⊤ p := W1p.mk u₀ g hw₁
  let Dj := fun j ↦ ∑ k, (ContinuousLinearMap.toSpanSingleton ℝ (b k)).compLp (u₂ j k)
  have hDj_weak (j : Fin (finrank ℝ E)) :
      HasWeakFDerivOn (volume : Measure E) ⊤ (u₁ j) (fun x ↦ innerSL ℝ (Dj j x)) :=
    b.toBasis.hasWeakFDerivOn_of_forall (Lp.locallyIntegrableOn (u₁ j) Fact.out) fun l ↦ by
      simpa only [OrthonormalBasis.coe_toBasis] using
        (hasWeakLineDerivOn_reCLM_cast (hz₂ j l)).congr_ae_deriv
          (inner_sum_toSpanSingleton_ae b (u₂ j) l).symm
  let D : Lp (E →L[ℝ] E) p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    ∑ j, (basisInsertL (b j)).compLp (Dj j)
  have hD : HasWeakFDerivOn (volume : Measure E) ⊤ (Wkp.iteratedGradient 0 w₁) D := by
    have hsum := HasWeakFDerivOn.sum Finset.univ fun j _ ↦
      (hDj_weak j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b j))
    rw [Wkp.iteratedGradient_zero w₁, W1p.gradient_mk]
    refine (hsum.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          fun j ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLp (u₁ j),
        ae_all_iff.mpr fun j ↦
          (ContinuousLinearMap.toSpanSingleton ℝ (b j)).coeFn_compLp (u₁ j)] with x hs hc
      simp only [g, hs, hc]
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          fun j ↦ (basisInsertL (b j)).compLp (Dj j),
        ae_all_iff.mpr fun j ↦ (basisInsertL (b j)).coeFn_compLp (Dj j)] with x hs hc
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hs.symm
      ext h; rw [hc j]; simp [basisInsertL]
  let w : Wkp (volume : Measure E) ⊤ p 2 := Wkp.mk 0 w₁ D hD
  refine ⟨w, ?_, ?_⟩
  · dsimp only [w]; rw [Wkp.value_mk 0 w₁ D hD, Wkp.value_one w₁, W1p.value_mk]
    exact .of_forall fun x ↦ coeFn_castLpₗᵢ hvol u x
  · have hg_norm : ‖g‖ ≤ ∑ j, ‖u₁ j‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
      ((ContinuousLinearMap.toSpanSingleton ℝ (b j)).norm_compLp_le (u₁ j)).trans <| by
        simp [b.norm_eq_one]
    have hD_norm : ‖D‖ ≤ ∑ j, ∑ k, ‖u₂ j k‖ := (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ ((basisInsertL (b j)).norm_compLp_le (Dj j)).trans <|
        (mul_le_of_le_one_left (norm_nonneg _)
          (norm_basisInsertL_le (b.norm_eq_one j).le)).trans <|
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
            ((ContinuousLinearMap.toSpanSingleton ℝ (b k)).norm_compLp_le (u₂ j k)).trans <| by
              simp [b.norm_eq_one]
    have hsum1 : ∑ j, ‖u₁ j‖ ≤ ∑ j, (C_MH * A₁ j * ‖Θ‖) := Finset.sum_le_sum fun j _ ↦ by
      dsimp only [u₁]; rw [LinearIsometryEquiv.norm_map]
      exact (norm_reCLM_compLp_le _).trans (hz₁_norm j)
    have hsum2 : ∑ j, ∑ k, ‖u₂ j k‖ ≤ ∑ j, ∑ k, (C_MH * A₂ j k * ‖Θ‖) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
        dsimp only [u₂]; rw [LinearIsometryEquiv.norm_map]
        exact (norm_reCLM_compLp_le _).trans (hz₂_norm j k)
    have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
    dsimp only [w] at h1; rw [Wkp.lowerOrder_mk 0 w₁ D hD, Wkp.iteratedGradient_mk 0 w₁ D hD] at h1
    have h2 : ‖w₁‖ ≤ ‖u‖ + ‖g‖ := (W1p.norm_le_norm_value_add_norm_gradient w₁).trans_eq
      (by rw [W1p.value_mk, W1p.gradient_mk, LinearIsometryEquiv.norm_map])
    calc ‖w‖ ≤ ‖w₁‖ + ‖D‖ := h1
      _ ≤ (‖u‖ + ‖g‖) + ‖D‖ := add_le_add h2 le_rfl
      _ ≤ C_MH * A₀ * ‖Θ‖ + ∑ j, (C_MH * A₁ j * ‖Θ‖) +
            ∑ j, ∑ k, (C_MH * A₂ j k * ‖Θ‖) := by linarith
      _ = C * ‖Θ‖ := by simp only [C, ← Finset.sum_mul, ← Finset.mul_sum]; push_cast; ring

/-- Whole-space `Lᵖ` elliptic regularity (`1 < p < ∞`) stated directly for
`Lp ℝ p (volume.restrict (⊤ : Opens E))` and real Schwartz test pairings. -/
theorem exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq [Nontrivial E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u Θ : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))),
        (∀ φ : 𝓢(E, ℝ), ∫ x, u x * (-Δ φ x + φ x) = ∫ x, Θ x * φ x) →
        ∃ w : Wkp (volume : Measure E) ⊤ p 2, Wkp.value 2 w = u ∧ ‖w‖ ≤ C * ‖Θ‖ := by
  obtain ⟨C, hC, hreg⟩ :=
    exists_wkp_two_ae_eq_and_norm_le_of_neg_laplacian_add_self_eq (E := E) hp hp_top
  refine ⟨C, hC, fun u Θ hpde ↦ ?_⟩
  have hvol : ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) = volume := by simp
  let u' := castLpₗᵢ (𝕜 := ℝ) hvol u; let Θ' := castLpₗᵢ (𝕜 := ℝ) hvol Θ
  obtain ⟨w, hw_ae, hw_norm⟩ := hreg u' Θ'
    ((neg_laplacian_add_self_toTemperedDistribution_eq_iff u' Θ').2 fun φ ↦ by
      simpa only [u', Θ', coeFn_castLpₗᵢ] using hpde φ)
  refine ⟨w, Lp.ext (ae_restrict_of_ae ?_),
    hw_norm.trans_eq (by rw [LinearIsometryEquiv.norm_map])⟩
  filter_upwards [hw_ae] with x hx; exact hx.trans (coeFn_castLpₗᵢ hvol u x)

/-- Real-exponent `L^q` (`1 < q < ∞`) specialization of whole-space `W^{2,q}` regularity. -/
theorem exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq_ofReal [Nontrivial E]
    {q : ℝ} (hq : 1 < q) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u Θ : Lp ℝ (ENNReal.ofReal q)
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))),
        (∀ φ : 𝓢(E, ℝ), ∫ x, u x * (-Δ φ x + φ x) = ∫ x, Θ x * φ x) →
        ∃ w : Wkp (volume : Measure E) ⊤ (ENNReal.ofReal q) 2,
          Wkp.value 2 w = u ∧ ‖w‖ ≤ C * ‖Θ‖ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  exact exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq
    (by simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hq)
    ENNReal.ofReal_ne_top

end WholeSpaceRegularity

/-! ### Planar `W^{2,q}(ℝ²) ↪ C₀(ℝ²) ∩ L^∞(ℝ²)` and local Calderón–Zygmund + Morrey -/

section PlanarSobolev

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem ae_eq_comp_add_right_ball {α : Type*} {f g : E₂ → α} {z : E₂} {r : ℝ}
    (h : f =ᵐ[volume.restrict (ball z r)] g) :
    (fun y ↦ f (y + z)) =ᵐ[volume.restrict (ball 0 r)] fun y ↦ g (y + z) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [(measurePreserving_add_right (volume : Measure E₂) z).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_ball).1 h)] with y hy hy0
  exact hy (by simpa only [mem_ball_iff_norm, add_sub_cancel_right, sub_zero] using hy0)

private theorem ae_eq_sub_ball {f g : E₂ → ℝ} {z : E₂} {r : ℝ}
    (h : f =ᵐ[volume.restrict (ball 0 r)] fun y ↦ g (y + z)) :
    (fun x ↦ f (x - z)) =ᵐ[volume.restrict (ball z r)] g := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [(measurePreserving_add_right (volume : Measure E₂)
    (-z)).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_ball).1 h)] with x hx hxz
  have hx' := hx (by simpa only [mem_ball_iff_norm, sub_zero, ← sub_eq_add_neg,
    ← dist_eq_norm] using hxz)
  simpa only [← sub_eq_add_neg, sub_add_cancel] using hx'

private theorem lpNorm_comp_add_right_ball {F : Type*} [NormedAddCommGroup F] {f : E₂ → F}
    (p : ℝ≥0∞) (z : E₂) (r : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (ball z r))) :
    lpNorm (fun y ↦ f (y + z)) p (volume.restrict (ball 0 r)) =
      lpNorm f p (volume.restrict (ball z r)) := by
  have hpre : (· + z) ⁻¹' ball z r = ball (0 : E₂) r := by ext y; simp
  have hmp : MeasurePreserving (· + z) (volume.restrict (ball 0 r)) (volume.restrict (ball z r)) :=
    hpre ▸ (measurePreserving_add_right (volume : Measure E₂) z).restrict_preimage_emb
      (Homeomorph.addRight z).measurableEmbedding (ball z r)
  simp only [lpNorm, show (fun y ↦ f (y + z)) = f ∘ (· + z) from rfl,
    eLpNorm_comp_measurePreserving hf hmp]

private theorem value_restrict_translate_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (z : E₂)
    (w : Wkp (volume : Measure E₂) ⊤ p 2) :
    (Wkp.value 2 (Wkp.restrictL (le_top : ⟨ball 0 r, isOpen_ball⟩ ≤ ⊤) 2
        (Wkp.translate z 2 w)) : E₂ → ℝ) =ᵐ[volume.restrict (ball 0 r)]
      fun y ↦ Wkp.value 2 w (y + z) := by
  refine (Wkp.value_restrictL_ae (le_top : ⟨ball 0 r, isOpen_ball⟩ ≤ ⊤) 2
    (Wkp.translate z 2 w)).trans ?_
  rw [Wkp.value_translate]
  exact ae_restrict_of_ae_restrict_of_subset (by simp) (Measure.coeFn_translateLp z (Wkp.value 2 w))

private theorem grad_restrict_translate_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (z : E₂)
    (w : Wkp (volume : Measure E₂) ⊤ p 2) :
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.restrictL
        (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w))) : E₂ → E₂) =ᵐ[
      volume.restrict (ball 0 2)]
      fun y ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) (y + z) := by
  rw [Wkp.lowerOrder_restrictL]
  refine (Wkp.iteratedGradient_restrictL_ae (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 0
    (Wkp.lowerOrder 1 (Wkp.translate z 2 w))).trans ?_
  rw [Wkp.lowerOrder_translate, Wkp.iteratedGradient_translate]
  exact ae_restrict_of_ae_restrict_of_subset (by simp)
    (Measure.coeFn_translateLp z (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)))

private theorem hessian_restrict_translate_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (z : E₂)
    (w : Wkp (volume : Measure E₂) ⊤ p 2) :
    (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : ⟨ball 0 r, isOpen_ball⟩ ≤ ⊤) 2
        (Wkp.translate z 2 w)) : E₂ → (E₂ →L[ℝ] E₂)) =ᵐ[volume.restrict (ball 0 r)]
      fun y ↦ Wkp.iteratedGradient 1 w (y + z) := by
  refine (Wkp.iteratedGradient_restrictL_ae (le_top : ⟨ball 0 r, isOpen_ball⟩ ≤ ⊤) 1
    (Wkp.translate z 2 w)).trans ?_
  rw [Wkp.iteratedGradient_translate]
  exact ae_restrict_of_ae_restrict_of_subset (by simp)
    (Measure.coeFn_translateLp z (Wkp.iteratedGradient 1 w))

private noncomputable def planarGradEmbeddingL_term {q₀ s₀ : ℝ≥0} [Fact (1 ≤ (q₀ : ℝ≥0∞))]
    [Fact (1 ≤ (s₀ : ℝ≥0∞))] {Ω V : Opens E₂}
    {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (base : X →L[ℝ] Lp E₂ (q₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (Ω : Set E₂)))
    (S : W1p volume Ω (q₀ : ℝ≥0∞) →L[ℝ]
      Lp ℝ (s₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (V : Set E₂))) (i : Fin 2) :
    WeakDerivStep (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) base →L[ℝ]
      Lp E₂ (s₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (V : Set E₂)) :=
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  let step : WeakDerivStep (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) base →L[ℝ]
      W1p volume Ω (q₀ : ℝ≥0∞) :=
    WeakDerivStep.toW1pL base (innerSL ℝ (b₂ i))
  let toE₂ : Lp ℝ (s₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (V : Set E₂)) →L[ℝ]
      Lp E₂ (s₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (V : Set E₂)) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (b₂ i)).compLpL (s₀ : ℝ≥0∞)
      ((volume : Measure E₂).restrict (V : Set E₂))
  toE₂.comp (S.comp step)

private theorem exists_planarGradEmbeddingL_step {q₀ s₀ : ℝ≥0} [Fact (1 ≤ (q₀ : ℝ≥0∞))]
    [Fact (1 ≤ (s₀ : ℝ≥0∞))] {Ω V : Opens E₂} (hVΩ : V ≤ Ω)
    (S : W1p volume Ω (q₀ : ℝ≥0∞) →L[ℝ] Lp ℝ (s₀ : ℝ≥0∞) (volume.restrict V))
    (hS : ∀ v, S v =ᵐ[volume.restrict V] W1p.value v)
    {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (base : X →L[ℝ] Lp E₂ (q₀ : ℝ≥0∞) ((volume : Measure E₂).restrict (Ω : Set E₂))) :
    ∃ G : WeakDerivStep (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) base →L[ℝ]
        Lp E₂ (s₀ : ℝ≥0∞) (volume.restrict V),
      ∀ u, (G u : E₂ → E₂) =ᵐ[volume.restrict V] base (WeakDerivStep.prev base u) := by
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  let G := ∑ i : Fin 2, planarGradEmbeddingL_term (Ω := Ω) (V := V) base S i
  refine ⟨G, fun u ↦ ?_⟩
  have hcoord (i : Fin 2) :
      (planarGradEmbeddingL_term base S i u : E₂ → E₂) =ᵐ[volume.restrict V]
        fun x ↦ ⟪b₂ i, base (WeakDerivStep.prev base u) x⟫_ℝ • b₂ i := by
    let step := WeakDerivStep.toW1pL base (innerSL ℝ (b₂ i))
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (b₂ i)).coeFn_compLpL (S (step u)),
      hS (step u), ae_restrict_of_ae_restrict_of_subset hVΩ
        ((innerSL ℝ (b₂ i)).coeFn_compLpL (base (WeakDerivStep.prev base u)))]
      with x h1 h2 h3
    change ((ContinuousLinearMap.toSpanSingleton ℝ (b₂ i)).compLpL (s₀ : ℝ≥0∞)
        ((volume : Measure E₂).restrict (V : Set E₂)) (S (step u))) x = _
    rw [h1, ContinuousLinearMap.toSpanSingleton_apply, h2]
    dsimp only [step]
    rw [WeakDerivStep.value_toW1pL, h3, innerSL_apply_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i : Fin 2 ↦ planarGradEmbeddingL_term base S i u),
    ae_all_iff.mpr hcoord] with x hsum hcoords
  simp only [G, sum_apply, hsum, hcoords]
  exact b₂.sum_repr' (base (WeakDerivStep.prev base u) x)

private theorem exists_planarGradEmbeddingL {q₀ s₀ : ℝ≥0} [Fact (1 ≤ (q₀ : ℝ≥0∞))]
    [Fact (1 ≤ (s₀ : ℝ≥0∞))] {Ω V : Opens E₂} (hVΩ : V ≤ Ω)
    (S : W1p volume Ω (q₀ : ℝ≥0∞) →L[ℝ] Lp ℝ (s₀ : ℝ≥0∞) (volume.restrict V))
    (hS : ∀ v, S v =ᵐ[volume.restrict V] W1p.value v) :
    ∃ G : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2 →L[ℝ]
        Lp E₂ (s₀ : ℝ≥0∞) (volume.restrict V),
      ∀ u, (G u : E₂ → E₂) =ᵐ[volume.restrict V] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
  obtain ⟨G, hG⟩ := exists_planarGradEmbeddingL_step hVΩ S hS
    (sobolevStage (mu := volume) (Omega := Ω) (p := (q₀ : ℝ≥0∞)) 0).iteratedGradientL
  refine ⟨G, fun u ↦ ?_⟩
  rw [Wkp.iteratedGradient_eq_sobolevStage_iteratedGradientL, Wkp.lowerOrder_succ]
  exact hG u

private theorem exists_planarW2qToW1pL {q₀ s₀ : ℝ≥0} [Fact (1 ≤ (q₀ : ℝ≥0∞))]
    [Fact (1 ≤ (s₀ : ℝ≥0∞))] {Ω V : Opens E₂} (hVΩ : V ≤ Ω)
    (S : W1p volume Ω (q₀ : ℝ≥0∞) →L[ℝ] Lp ℝ (s₀ : ℝ≥0∞) (volume.restrict V))
    (hS : ∀ v, S v =ᵐ[volume.restrict V] W1p.value v) :
    ∃ T : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2 →L[ℝ] W1p volume V (s₀ : ℝ≥0∞),
      ∀ u, (W1p.value (T u) : E₂ → ℝ) =ᵐ[volume.restrict V] Wkp.value 2 u := by
  obtain ⟨G, hG⟩ := exists_planarGradEmbeddingL hVΩ S hS
  let S₁ := S.comp (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := (q₀ : ℝ≥0∞)) 1)
  have hfirst (u : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2) :
      Wkp.firstOrderL 1 u = Wkp.lowerOrder 1 u := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_succ, Wkp.firstOrder_zero]
  have hS₁ (u : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2) :
      (S₁ u : E₂ → ℝ) =ᵐ[volume.restrict V] Wkp.value 2 u := by
    rw [Wkp.value_succ, Wkp.value_one, ← hfirst]; exact hS _
  have hweak (u : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2) :
      HasWeakFDerivOn (volume : Measure E₂) V (S₁ u) (fun x ↦ innerSL ℝ (G u x)) := by
    refine (((Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).mono hVΩ).congr_ae
      ?_).congr_ae_deriv ((hG u).symm.mono fun x hx ↦ congrArg (innerSL ℝ) hx)
    filter_upwards [hS₁ u] with x hx; rw [← Wkp.value_succ 1 u]; exact hx.symm
  let F : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2 → W1p volume V (s₀ : ℝ≥0∞) :=
    fun u ↦ W1p.mk (S₁ u) (G u) (hweak u)
  have hF (u) : W1p.value (F u) = S₁ u := W1p.value_mk _ _ _
  have hGF (u) : W1p.gradient (F u) = G u := W1p.gradient_mk _ _ _
  have hadd (a b : W1p volume V (s₀ : ℝ≥0∞)) :
      W1p.value (a + b) = W1p.value a + W1p.value b := by simp only [← W1p.valueL_apply, map_add]
  have hsmul (c : ℝ) (a : W1p volume V (s₀ : ℝ≥0∞)) :
      W1p.value (c • a) = c • W1p.value a := by simp only [← W1p.valueL_apply, map_smul]
  let T : Wkp (volume : Measure E₂) Ω (q₀ : ℝ≥0∞) 2 →ₗ[ℝ] W1p volume V (s₀ : ℝ≥0∞) :=
    { toFun := F
      map_add' := fun u v ↦ W1p.ext_value (by rw [hadd, hF, hF, hF, map_add])
      map_smul' := fun c u ↦ W1p.ext_value (by rw [hsmul, hF, hF, map_smul, RingHom.id_apply]) }
  have hval : Continuous fun u ↦ W1p.value (T u) := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hF]; exact S₁.continuous
  have hgrad : Continuous fun u ↦ W1p.gradient (T u) := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hGF]; exact G.continuous
  have hcont : Continuous T := continuous_iff_continuousAt.2 fun u ↦
    W1p.tendsto_iff_value_gradient.2 ⟨hval.continuousAt, hgrad.continuousAt⟩
  exact ⟨⟨T, hcont⟩, fun u ↦ (hF u).symm ▸ hS₁ u⟩

private theorem exists_holder_ball_rep_and_bound_nnreal {q₀ : ℝ≥0} (hq₀ : 1 < q₀)
    [Fact (1 ≤ (q₀ : ℝ≥0∞))] {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) :
    ∃ M : Wkp (volume : Measure E₂) ⟨ball 0 r₂, isOpen_ball⟩ (q₀ : ℝ≥0∞) 2 →L[ℝ] (E₂ →ᵇ ℝ),
      ∀ u, (M u : E₂ → ℝ) =ᵐ[volume.restrict (ball 0 r₁)] Wkp.value 2 u := by
  let s₀ : ℝ≥0 := 2 * q₀
  have hq_real : (1 : ℝ) < q₀ := hq₀
  have hs₀_gt : (2 : ℝ) < s₀ := by change (2 : ℝ) < 2 * (q₀ : ℝ); linarith
  have h1s : Fact (1 ≤ (s₀ : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (show (1 : ℝ≥0) ≤ s₀ by exact_mod_cast (by linarith : (1 : ℝ) ≤ s₀))⟩
  let rMid : ℝ := (r₁ + r₂) / 2
  let Ω : Opens E₂ := ⟨ball 0 r₂, isOpen_ball⟩
  let Vmid : Opens E₂ := ⟨ball 0 rMid, isOpen_ball⟩
  have hr₁_mid : r₁ < rMid := by dsimp [rMid]; linarith
  have hVmid_sub : closure (Vmid : Set E₂) ⊆ Ω :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by dsimp [rMid]; linarith))
  have hK_sub : closure (ball (0 : E₂) r₁) ⊆ Vmid :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₁_mid)
  have hgap : (q₀ : ℝ)⁻¹ - (s₀ : ℝ)⁻¹ < (finrank ℝ E₂ : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have heq : (q₀ : ℝ)⁻¹ - (s₀ : ℝ)⁻¹ = (2 * (q₀ : ℝ))⁻¹ := by
      change (q₀ : ℝ)⁻¹ - (2 * (q₀ : ℝ))⁻¹ = (2 * (q₀ : ℝ))⁻¹; field_simp; ring
    rw [heq]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_subcritical_gain (μ := volume) (Ω := Ω)
    (q := q₀) (s := s₀) (by exact_mod_cast (by linarith : (q₀ : ℝ) ≤ 2 * (q₀ : ℝ)))
    hgap isBounded_ball.isCompact_closure hVmid_sub
  obtain ⟨T₂₁, hT₂₁⟩ := exists_planarW2qToW1pL (subset_closure.trans hVmid_sub) S hS
  obtain ⟨U, -, hVU, Tloc, hTloc⟩ := W1p.exists_zeroBoundaryLocalization (μ := volume) (Ω := Vmid)
    (p := (s₀ : ℝ≥0∞)) ENNReal.coe_ne_top isBounded_ball.isCompact_closure hK_sub
  have hfin2 : (finrank ℝ E₂ : ℝ≥0) < s₀ := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hs₀_gt
  let Z : W1p volume Vmid (s₀ : ℝ≥0∞) →L[ℝ] W1p volume ⊤ (s₀ : ℝ≥0∞) :=
    (w1p0Submodule volume ⊤ (s₀ : ℝ≥0∞)).toSubmodule.subtypeL.comp
      ((W1p0.extendByZeroL le_top).comp Tloc)
  let M := HolderSpace.toBoundedContinuousFunctionCLM.comp
    ((W1p.morreyEmbedding (mu := volume) hfin2).comp (Z.comp T₂₁))
  refine ⟨M, fun u ↦ ?_⟩
  have hz := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet
    (show (U : Set E₂) ⊆ ((⊤ : Opens E₂) : Set E₂) from subset_univ _)
    (W1p.value (Tloc (T₂₁ u)).1)
  rw [← W1p0.value_extendByZeroL (le_top : U ≤ ⊤)] at hz
  have hZval (x : E₂) : W1p.value (Z (T₂₁ u)) x =
      W1p.value (W1p0.extendByZeroL (le_top : U ≤ ⊤) (Tloc (T₂₁ u))).1 x := rfl
  filter_upwards [ae_restrict_of_ae (s := ball (0 : E₂) r₁)
      (W1p.value_ae_eq_morreyEmbedding hfin2 (Z (T₂₁ u))),
    ae_restrict_of_ae_restrict_of_subset (subset_univ _) hz, hTloc (T₂₁ u),
    ae_restrict_of_ae_restrict_of_subset hVU (ae_restrict_mem U.isOpen.measurableSet),
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₁_mid.le) (hT₂₁ u)]
    with x hm he ht hx hu1
  have hMx : (M u : E₂ → ℝ) x = (W1p.morreyEmbedding hfin2 (Z (T₂₁ u))) x := by
    simp only [M, ContinuousLinearMap.comp_apply,
      HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
  rw [hMx, ← hm, hZval, he, indicator_of_mem hx, ht, hu1]

private theorem exists_holder_ball_rep_and_bound {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) :
    ∃ M : Wkp (volume : Measure E₂) ⟨ball 0 r₂, isOpen_ball⟩ (ENNReal.ofReal q) 2 →L[ℝ]
        (E₂ →ᵇ ℝ),
      ∀ u, (M u : E₂ → ℝ) =ᵐ[volume.restrict (ball 0 r₁)] Wkp.value 2 u := by
  let q₀ : ℝ≥0 := Real.toNNReal q
  have hq₀ : (1 : ℝ≥0) < q₀ := by
    change (1 : ℝ) < (Real.toNNReal q : ℝ); rwa [Real.coe_toNNReal q (by linarith)]
  have hp : ENNReal.ofReal q = (q₀ : ℝ≥0∞) := by
    have hcoe : (q₀ : ℝ) = q := Real.coe_toNNReal q (zero_le_one.trans hq.le)
    rw [← hcoe]; exact ENNReal.ofReal_coe_nnreal
  have hgen : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p = (q₀ : ℝ≥0∞) →
      ∃ M : Wkp (volume : Measure E₂) ⟨ball 0 r₂, isOpen_ball⟩ p 2 →L[ℝ] (E₂ →ᵇ ℝ),
        ∀ u, (M u : E₂ → ℝ) =ᵐ[volume.restrict (ball 0 r₁)] Wkp.value 2 u := by
    intro p _ hpeq; subst hpeq
    exact exists_holder_ball_rep_and_bound_nnreal hq₀ hr₁₂
  exact hgen (ENNReal.ofReal q) hp

private noncomputable def planarBallBCF {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    Wkp (volume : Measure E₂) ⟨ball 0 2, isOpen_ball⟩ (ENNReal.ofReal q) 2 →L[ℝ] (E₂ →ᵇ ℝ) :=
  (exists_holder_ball_rep_and_bound hq one_lt_two).choose

private theorem planarBallBCF_ae {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : Wkp (volume : Measure E₂) ⟨ball 0 2, isOpen_ball⟩ (ENNReal.ofReal q) 2) :
    (planarBallBCF hq u : E₂ → ℝ) =ᵐ[volume.restrict (ball 0 1)] Wkp.value 2 u :=
  (exists_holder_ball_rep_and_bound hq one_lt_two).choose_spec u

private theorem continuous_and_ae_eq_planarRepAt {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) :
    Continuous (fun z : E₂ ↦ planarBallBCF hq
        (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)) 0) ∧
      (fun z : E₂ ↦ planarBallBCF hq (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2
          (Wkp.translate z 2 w)) 0) =ᵐ[volume] (Wkp.value 2 w : E₂ → ℝ) := by
  let u (z : E₂) :=
    Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)
  have hrep (z : E₂) : (fun x ↦ (planarBallBCF hq (u z) : E₂ → ℝ) (x - z)) =ᵐ[
      volume.restrict (ball z 1)] (Wkp.value 2 w : E₂ → ℝ) :=
    ae_eq_sub_ball ((planarBallBCF_ae hq (u z)).trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball one_le_two)
        (value_restrict_translate_ae z w)))
  obtain ⟨G, hG_cont, hG_ae⟩ := TauCeti.exists_contDiffOn_ae_eq_of_locally (μ := volume) (n := 0)
    (Ω := univ) fun z _ ↦ ⟨ball z 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),
      fun x ↦ planarBallBCF hq (u z) (x - z),
      (contDiffOn_zero (𝕜 := ℝ)).mpr ((planarBallBCF hq (u z)).continuous.comp
        ((continuous_id (X := E₂)).sub continuous_const)).continuousOn, (hrep z).symm⟩
  rw [contDiffOn_univ, contDiff_zero] at hG_cont; rw [Measure.restrict_univ] at hG_ae
  have hfun : (fun z : E₂ ↦ planarBallBCF hq (u z) 0) = G := by
    ext z
    have heq := Measure.eqOn_open_of_ae_eq (μ := volume)
      ((hrep z).trans (ae_restrict_of_ae (s := ball z 1) hG_ae)) isOpen_ball
      ((planarBallBCF hq (u z)).continuous.comp
        ((continuous_id (X := E₂)).sub continuous_const)).continuousOn
      hG_cont.continuousOn (mem_ball_self zero_lt_one)
    simpa only [sub_self] using heq
  rw [← hfun] at hG_cont hG_ae; exact ⟨hG_cont, hG_ae.symm⟩

private theorem norm_restrict_translate_le {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (z : E₂) :
    ‖Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)‖ ≤
      lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (ENNReal.ofReal q)
          (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 1 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) := by
  let u := Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h0 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
  rw [show Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) = Wkp.value 2 u from by
    rw [← Wkp.value_zero (Wkp.lowerOrder 0 _), ← Wkp.value_succ, ← Wkp.value_succ]] at h0
  have hu0 : ‖Wkp.value 2 u‖ =
      lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) :=
    (Lp.norm_eq_lpNorm_of_ae_eq (value_restrict_translate_ae z w)).trans
      (lpNorm_comp_add_right_ball (f := (Wkp.value 2 w : E₂ → ℝ)) _ z 2
        ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)))
  have hu1 : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ =
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (ENNReal.ofReal q)
        (volume.restrict (ball z 2)) :=
    (Lp.norm_eq_lpNorm_of_ae_eq (grad_restrict_translate_ae z w)).trans
      (lpNorm_comp_add_right_ball (f := (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : E₂ → E₂))
        _ z 2 ((Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl)))
  have hu2 : ‖Wkp.iteratedGradient 1 u‖ =
      lpNorm (Wkp.iteratedGradient 1 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) :=
    (Lp.norm_eq_lpNorm_of_ae_eq (hessian_restrict_translate_ae z w)).trans
      (lpNorm_comp_add_right_ball (f := (Wkp.iteratedGradient 1 w : E₂ → (E₂ →L[ℝ] E₂)))
        _ z 2 ((Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl)))
  linarith

private theorem tendsto_cocompact_lpNorm_ball {F : Type*} [NormedAddCommGroup F] {q : ℝ}
    (hq : 1 < q) (f : Lp F (ENNReal.ofReal q)
      ((volume : Measure E₂).restrict ((⊤ : Opens E₂) : Set E₂))) :
    Tendsto (fun z : E₂ ↦ lpNorm f (ENNReal.ofReal q) (volume.restrict (ball z 2)))
      (cocompact E₂) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hqt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hfm : AEStronglyMeasurable f (volume : Measure E₂) :=
    (Lp.aestronglyMeasurable f).mono_measure (by simp)
  let f₀ : E₂ → F := hfm.mk f; let g : E₂ → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ ^ q
  have hmem0 : MemLp (f : E₂ → F) (ENNReal.ofReal q) (volume : Measure E₂) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp f
  have hg_int : ∫⁻ x, g x ∂volume ≠ ⊤ := by
    have hlt := (hmem0.ae_eq hfm.ae_eq_mk).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hfm.stronglyMeasurable_mk.aestronglyMeasurable, hqt, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq0)).mp hlt |>.ne
  let Fseq : ℕ → E₂ → ℝ≥0∞ := fun N x ↦ ((closedBall (0 : E₂) N)ᶜ).indicator g x
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫⁻ x, Fseq N x ∂volume) atTop (𝓝 0) := by
    have ht := tendsto_lintegral_of_dominated_convergence (F := Fseq) (f := fun _ ↦ 0) g
      (fun _ ↦ (hfm.stronglyMeasurable_mk.eNorm.pow_const q).indicator
        measurableSet_closedBall.compl)
      (fun _ ↦ .of_forall fun _ ↦ indicator_le_self _ _ _) hg_int
      (.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun M hM ↦ ?_⟩)
        have hxM : x ∈ closedBall (0 : E₂) M := by
          simpa only [mem_closedBall_zero_iff] using hN.trans (Nat.cast_le.mpr hM)
        simp [Fseq, hxM])
    simpa only [lintegral_zero] using ht
  have hlim_lp : Tendsto (fun N : ℕ ↦ (∫⁻ x, Fseq N x ∂volume) ^ q⁻¹) atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.zero_rpow_of_pos (inv_pos.mpr hq0)]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp hlim_int
  rw [ENNReal.tendsto_atTop_zero] at hlim_lp; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := hlim_lp (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine Filter.mem_of_superset (isCompact_closedBall (0 : E₂) (N + 2)).compl_mem_cocompact ?_
  intro z hz
  have hsub : ball z 2 ⊆ (closedBall (0 : E₂) N)ᶜ := fun y hy hyc ↦ by
    rw [mem_closedBall_zero_iff] at hyc; rw [mem_ball_iff_norm] at hy
    have hz_le : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - y) y
    exact hz (by simpa only [mem_closedBall_zero_iff] using
      (show ‖z‖ < N + 2 by linarith [norm_sub_rev y z]).le)
  have hle : eLpNorm f (ENNReal.ofReal q) (volume.restrict (ball z 2)) ≤
      (∫⁻ x, Fseq N x ∂volume) ^ q⁻¹ := by
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hfm.ae_eq_mk)]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hfm.stronglyMeasurable_mk.aestronglyMeasurable.restrict, hqt, one_div,
      ← lintegral_indicator measurableSet_closedBall.compl]
  change dist (lpNorm f (ENNReal.ofReal q) (volume.restrict (ball z 2))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (hN N le_rfl))).trans_lt (by
    rw [ENNReal.toReal_ofReal (by positivity)]; linarith)

private theorem tendsto_cocompact_planarBallBCF {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (M : Wkp (volume : Measure E₂) ⟨ball 0 2, isOpen_ball⟩ (ENNReal.ofReal q) 2 →L[ℝ] (E₂ →ᵇ ℝ))
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) :
    Tendsto (fun z : E₂ ↦ M (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2
        (Wkp.translate z 2 w)) 0) (cocompact E₂) (𝓝 0) := by
  have hbound (z : E₂) : ‖M (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2
      (Wkp.translate z 2 w)) 0‖ ≤
      ‖M‖ * (lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (ENNReal.ofReal q)
          (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 1 w) (ENNReal.ofReal q) (volume.restrict (ball z 2))) :=
    ((M _).norm_coe_le_norm 0).trans ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_restrict_translate_le w z) (norm_nonneg M)))
  have htend : Tendsto (fun z : E₂ ↦ ‖M‖ *
      (lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (ENNReal.ofReal q)
          (volume.restrict (ball z 2)) +
        lpNorm (Wkp.iteratedGradient 1 w) (ENNReal.ofReal q) (volume.restrict (ball z 2))))
      (cocompact E₂) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using Tendsto.const_mul ‖M‖
      (((tendsto_cocompact_lpNorm_ball hq (Wkp.value 2 w)).add
        (tendsto_cocompact_lpNorm_ball hq (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)))).add
        (tendsto_cocompact_lpNorm_ball hq (Wkp.iteratedGradient 1 w)))
  exact squeeze_zero_norm hbound htend

/-- Canonical continuous vanishing-at-infinity representative of `w ∈ W^{2,q}(ℝ²)` for
`1 < q < ∞`. -/
noncomputable def planarContinuousRep {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) : C₀(E₂, ℝ) :=
  ⟨⟨fun z ↦ planarBallBCF hq
      (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)) 0,
    (continuous_and_ae_eq_planarRepAt hq w).1⟩,
    tendsto_cocompact_planarBallBCF hq (planarBallBCF hq) w⟩

/-- The canonical continuous representative `planarContinuousRep hq w` agrees `volume`-a.e.
with `Wkp.value 2 w`. -/
theorem planarContinuousRep_ae_eq {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) :
    (planarContinuousRep hq w : E₂ → ℝ) =ᵐ[volume] Wkp.value 2 w :=
  (continuous_and_ae_eq_planarRepAt hq w).2

/-- The canonical continuous representative vanishes at infinity: `planarContinuousRep hq w → 0`
along `cocompact ℝ²`. -/
theorem tendsto_cocompact_planarContinuousRep {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) :
    Tendsto (planarContinuousRep hq w) (cocompact E₂) (𝓝 0) :=
  zero_at_infty (planarContinuousRep hq w)

private theorem planarContinuousRep_apply {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (z : E₂) :
    planarContinuousRep hq w z = planarBallBCF hq
      (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)) 0 := rfl

private theorem norm_restrict_translate_le_three_mul {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (z : E₂) :
    ‖Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)‖ ≤
      3 * ‖Wkp.restrictL (le_top : ⟨ball z 2, isOpen_ball⟩ ≤ ⊤) 2 w‖ := by
  let Bz : Opens E₂ := ⟨ball z 2, isOpen_ball⟩
  let uz : Wkp (volume : Measure E₂) Bz (ENNReal.ofReal q) 2 :=
    Wkp.restrictL (le_top : Bz ≤ ⊤) 2 w
  have h0 : lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z 2)) ≤ ‖uz‖ :=
    (Lp.norm_eq_lpNorm_of_ae_eq
      (Wkp.value_restrictL_ae (le_top : Bz ≤ ⊤) 2 w)).symm.trans_le (Wkp.norm_value_le 2 uz)
  have h1 : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (ENNReal.ofReal q)
      (volume.restrict (ball z 2)) ≤ ‖uz‖ := by
    have hae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uz) : E₂ → E₂) =ᵐ[
        volume.restrict (ball z 2)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
      dsimp only [uz]; rw [Wkp.lowerOrder_restrictL]
      exact Wkp.iteratedGradient_restrictL_ae (le_top : Bz ≤ ⊤) 0 (Wkp.lowerOrder 1 w)
    have h1a : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uz)‖ ≤ ‖Wkp.lowerOrder 1 uz‖ :=
      Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 uz)
    have h1b : ‖Wkp.lowerOrder 1 uz‖ ≤ ‖uz‖ := Wkp.norm_lowerOrder_le 1 uz
    exact (Lp.norm_eq_lpNorm_of_ae_eq hae).symm.trans_le (h1a.trans h1b)
  have h2 : lpNorm (Wkp.iteratedGradient 1 w) (ENNReal.ofReal q)
      (volume.restrict (ball z 2)) ≤ ‖uz‖ :=
    (Lp.norm_eq_lpNorm_of_ae_eq
      (Wkp.iteratedGradient_restrictL_ae (le_top : Bz ≤ ⊤) 1 w)).symm.trans_le
      (Wkp.norm_iteratedGradient_le 1 uz)
  have h3 := (norm_restrict_translate_le w z).trans (add_le_add (add_le_add h0 h1) h2)
  exact h3.trans_eq (by ring)

private theorem unitBall_bound_of_map {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (M : Wkp (volume : Measure E₂) ⟨ball 0 2, isOpen_ball⟩ (ENNReal.ofReal q) 2 →L[ℝ] (E₂ →ᵇ ℝ))
    (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (z : E₂) :
    ‖M (Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)) 0‖ ≤
      3 * ‖M‖ * ‖Wkp.restrictL (le_top : ⟨ball z 2, isOpen_ball⟩ ≤ ⊤) 2 w‖ := by
  let u₀ := Wkp.restrictL (le_top : ⟨ball 0 2, isOpen_ball⟩ ≤ ⊤) 2 (Wkp.translate z 2 w)
  exact ((M u₀).norm_coe_le_norm 0).trans <| (M.le_opNorm u₀).trans <|
    (mul_le_mul_of_nonneg_left (norm_restrict_translate_le_three_mul w z)
      (norm_nonneg M)).trans_eq (by ring)

/-- **Uniform unit-ball `W^{2,q}(ℝ²) ↪ L^∞(ℝ²)` bound (`1 < q < ∞`)**: for a constant `K`
depending only on `q`, `|w̃(z)| ≤ K ‖w|_{B₂(z)}‖_{W^{2,q}(B₂(z))}` for every `z ∈ ℝ²`. -/
theorem exists_unitBall_bound_planarContinuousRep {q : ℝ} (hq : 1 < q) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (z : E₂),
      |planarContinuousRep hq w z| ≤
        K * ‖Wkp.restrictL (le_top : ⟨ball z 2, isOpen_ball⟩ ≤ ⊤) 2 w‖ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  refine ⟨3 * ‖planarBallBCF hq‖, mul_nonneg (by norm_num) (norm_nonneg _), fun w z ↦ ?_⟩
  rw [planarContinuousRep_apply, ← Real.norm_eq_abs]
  exact unitBall_bound_of_map (planarBallBCF hq) w z

private theorem memLp_laplacian_sub_self_op {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E₂}
    (u : Wkp (volume : Measure E₂) Ω p 2) :
    MemLp (strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ -1) u) p (volume.restrict Ω) := by
  let evalInner (i j : Fin 2) : (E₂ →L[ℝ] E₂) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ) : E₂)).comp
      (ContinuousLinearMap.apply ℝ E₂ (EuclideanSpace.single i (1 : ℝ) : E₂))
  have hterm (i j : Fin 2) : MemLp (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
      ⟪Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
      p (volume.restrict Ω) := by
    have hfun : (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
        ⟪Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) =
        fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
          evalInner i j (Wkp.iteratedGradient 1 u y) := by
      ext y; simp [evalInner, real_inner_comm]
    have hmem : MemLp (fun y ↦ evalInner i j (Wkp.iteratedGradient 1 u y)) p
        (volume.restrict Ω) :=
      (Lp.memLp (Wkp.iteratedGradient 1 u)).of_le_mul (c := 1)
        ((evalInner i j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (.of_forall fun y ↦ by
          rw [one_mul]
          change |⟪(EuclideanSpace.single j (1 : ℝ) : E₂),
            Wkp.iteratedGradient 1 u y (EuclideanSpace.single i (1 : ℝ) : E₂)⟫_ℝ| ≤ _
          refine (abs_real_inner_le_norm _ _).trans ?_
          have h1 : ‖(EuclideanSpace.single j (1 : ℝ) : E₂)‖ = 1 := by simp
          have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : E₂)‖ = 1 := by simp
          rw [h1, one_mul]
          exact ((Wkp.iteratedGradient 1 u y).le_opNorm _).trans_eq (by rw [h2, mul_one]))
    rw [hfun]; exact hmem.const_mul _
  have h0 : MemLp (fun _ : E₂ ↦ (0 : ℝ)) p (volume.restrict Ω) := by simp
  simp_rw [strongNonDivergenceOp_def, Fin.sum_univ_two]
  exact ((((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).add
    (by simpa only [Pi.zero_apply, inner_zero_left] using h0)).add
    ((Lp.memLp (Wkp.value 2 u)).const_mul _)

/-- **Local Calderón–Zygmund + Morrey `L^∞` estimate on concentric planar balls**: if
`1 < q < ∞`, `0 < r₁ < r₂`, and `-Δ w + w = Θ` a.e. on `B_{r₂}(z)`, then
`sup_{x ∈ closedBall z r₁} |w̃(x)| ≤ K (‖Θ‖_{L^q(B_{r₂}(z))} + ‖w‖_{L^q(B_{r₂}(z))})`,
with `K` independent of `z`, `w`, and `Θ`. -/
theorem exists_sup_closedBall_le_of_neg_laplacian_add_self_ae_eq {q : ℝ} (hq : 1 < q)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z : E₂) (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (Θ : E₂ → ℝ),
        (fun x ↦ -LinearMap.trace ℝ E₂ (Wkp.iteratedGradient 1 w x) + Wkp.value 2 w x)
            =ᵐ[volume.restrict (ball z r₂)] Θ →
        sSup ((fun x ↦ |planarContinuousRep hq w x|) '' closedBall z r₁) ≤
          K * (lpNorm Θ (ENNReal.ofReal q) (volume.restrict (ball z r₂)) +
            lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z r₂))) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  let rMid : ℝ := (r₁ + r₂) / 2
  obtain ⟨M, hM⟩ :=
    exists_holder_ball_rep_and_bound hq (show r₁ < rMid by dsimp [rMid]; linarith)
  let Ω : Opens E₂ := ⟨ball 0 r₂, isOpen_ball⟩
  let V : Opens E₂ := ⟨ball 0 rMid, isOpen_ball⟩
  have hVΩ : V ≤ Ω := ball_subset_ball (by dsimp [rMid]; linarith)
  have hp1 : 1 < ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hq
  obtain ⟨C_CZ, hC_CZ, hcz⟩ := exists_norm_restrictL_le_of_strongNonDivergenceOp_ae_eq
    (n := 2) (p := ENNReal.ofReal q) (by norm_num) hp1 ENNReal.ofReal_ne_top hVΩ
    isBounded_ball.isCompact_closure (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by dsimp [rMid]; linarith)))
    (a := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) continuousOn_const
    (fun _ _ ↦ ⟨1, zero_lt_one, fun ξ ↦ by simp⟩) (b := 0) aestronglyMeasurable_zero
    (β := 0) (.of_forall fun _ ↦ by simp) (c := fun _ ↦ (-1 : ℝ)) aestronglyMeasurable_const
    (γ := 1) (.of_forall fun _ ↦ by norm_num)
  refine ⟨‖M‖ * C_CZ, mul_nonneg (norm_nonneg M) hC_CZ, fun z w Θ hpde ↦ ?_⟩
  let uz := Wkp.restrictL (le_top : Ω ≤ ⊤) 2 (Wkp.translate z 2 w)
  let uV := Wkp.restrictL hVΩ 2 uz
  have huV_eq : uV = Wkp.restrictL (le_top : V ≤ ⊤) 2 (Wkp.translate z 2 w) := by
    dsimp only [uV, uz]; rw [Wkp.restrictL_restrictL]
  have htr_ae : strongNonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ -1) uz =ᵐ[volume.restrict Ω]
      fun y ↦ -Θ (y + z) := by
    filter_upwards [ae_eq_comp_add_right_ball hpde, value_restrict_translate_ae z w,
      hessian_restrict_translate_ae z w] with y hy hv hh
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)] at hy
    rw [Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _] at hy
    dsimp only [uz]; rw [strongNonDivergenceOp_apply, hv, hh]
    simp only [Pi.zero_apply, inner_zero_left, add_zero, neg_mul, one_mul, Matrix.one_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] at hy ⊢; linarith
  have hf_mem : MemLp (fun y ↦ -Θ (y + z)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    (memLp_laplacian_sub_self_op uz).ae_eq htr_ae
  let f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω) := hf_mem.toLp (fun y ↦ -Θ (y + z))
  have hcz_u : ‖uV‖ ≤ C_CZ * (‖f‖ + ‖Wkp.value 2 uz‖) :=
    hcz uz f (htr_ae.trans hf_mem.coeFn_toLp.symm)
  have hΘ_meas : AEStronglyMeasurable Θ (volume.restrict (ball z r₂)) := by
    have hsum : AEStronglyMeasurable
        (fun x ↦ -traceCLM ℝ E₂ (Wkp.iteratedGradient 1 w x) + Wkp.value 2 w x)
        (volume.restrict (ball z r₂)) :=
      ((traceCLM ℝ E₂).continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl))).neg.add
        ((Lp.aestronglyMeasurable (Wkp.value 2 w)).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl))
    exact hsum.congr ((EventuallyEq.of_eq (funext fun x ↦ by simp [traceCLM_apply])).trans hpde)
  have hf_norm : ‖f‖ = lpNorm Θ (ENNReal.ofReal q) (volume.restrict (ball z r₂)) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hf_mem.coeFn_toLp,
      show (volume.restrict (Ω : Set E₂)) = volume.restrict (ball 0 r₂) from rfl,
      show (fun y ↦ -Θ (y + z)) = -(fun y ↦ Θ (y + z)) from rfl, lpNorm_neg,
      lpNorm_comp_add_right_ball _ z r₂ hΘ_meas]
  have huz_norm : ‖Wkp.value 2 uz‖ =
      lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z r₂)) :=
    (Lp.norm_eq_lpNorm_of_ae_eq (value_restrict_translate_ae z w)).trans
      (lpNorm_comp_add_right_ball (f := (Wkp.value 2 w : E₂ → ℝ)) _ z r₂
        ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)))
  have hrep_eq : EqOn (planarContinuousRep hq w) (fun x ↦ M uV (x - z)) (closedBall z r₁) := by
    have hopen : EqOn (planarContinuousRep hq w) (fun x ↦ M uV (x - z)) (ball z r₁) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
        (planarContinuousRep hq w).continuous.continuousOn
        ((M uV).continuous.comp (continuous_id.sub continuous_const)).continuousOn
      have hae2 : (fun x ↦ M uV (x - z)) =ᵐ[volume.restrict (ball z r₁)] Wkp.value 2 w := by
        have hv := value_restrict_translate_ae (p := ENNReal.ofReal q) (r := rMid) z w
        rw [← huV_eq] at hv
        exact ae_eq_sub_ball ((hM uV).trans (ae_restrict_of_ae_restrict_of_subset
          (ball_subset_ball (by dsimp [rMid]; linarith)) hv))
      exact Filter.EventuallyEq.trans (ae_restrict_of_ae (planarContinuousRep_ae_eq hq w))
        hae2.symm
    rw [← closure_ball z hr₁.ne']
    exact hopen.closure (planarContinuousRep hq w).continuous
      ((M uV).continuous.comp (continuous_id.sub continuous_const))
  refine csSup_le (Set.Nonempty.image _ ⟨z, mem_closedBall_self hr₁.le⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hrep_eq hx]
  calc |M uV (x - z)| ≤ ‖M‖ * ‖uV‖ := ((M uV).norm_coe_le_norm _).trans (M.le_opNorm uV)
    _ ≤ ‖M‖ * (C_CZ * (‖f‖ + ‖Wkp.value 2 uz‖)) :=
        mul_le_mul_of_nonneg_left hcz_u (norm_nonneg M)
    _ = ‖M‖ * C_CZ * (lpNorm Θ (ENNReal.ofReal q) (volume.restrict (ball z r₂)) +
          lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z r₂))) := by
        rw [hf_norm, huz_norm]; ring

/-- Weak test-function form of the local Calderón–Zygmund + Morrey `L^∞` estimate on
concentric planar balls. -/
theorem exists_sup_closedBall_le_of_neg_laplacian_add_self_weak {q : ℝ} (hq : 1 < q)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z : E₂) (w : Wkp (volume : Measure E₂) ⊤ (ENNReal.ofReal q) 2) (Θ : E₂ → ℝ),
        LocallyIntegrableOn Θ (ball z r₂) volume →
        (∀ φ : 𝓓(⟨ball z r₂, isOpen_ball⟩, ℝ),
          ∫ x, Wkp.value 2 w x * (-Δ (φ : E₂ → ℝ) x + (φ : E₂ → ℝ) x) =
            ∫ x, Θ x * (φ : E₂ → ℝ) x) →
        sSup ((fun x ↦ |planarContinuousRep hq w x|) '' closedBall z r₁) ≤
          K * (lpNorm Θ (ENNReal.ofReal q) (volume.restrict (ball z r₂)) +
            lpNorm (Wkp.value 2 w) (ENNReal.ofReal q) (volume.restrict (ball z r₂))) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  obtain ⟨K, hK, hstrong⟩ :=
    exists_sup_closedBall_le_of_neg_laplacian_add_self_ae_eq hq hr₁ hr₁₂
  refine ⟨K, hK, fun z w Θ hΘ hweak ↦ hstrong z w Θ ?_⟩
  let Ωz : Opens E₂ := ⟨ball z r₂, isOpen_ball⟩
  let wz := Wkp.restrictL (le_top : Ωz ≤ ⊤) 2 w
  have hw_loc : LocallyIntegrableOn (Wkp.value 2 w) Ωz volume :=
    (Lp.locallyIntegrableOn (Wkp.value 2 w) Fact.out).mono_set (subset_univ _)
  have hw_ae : (fun x ↦ LinearMap.trace ℝ E₂ (Wkp.iteratedGradient 1 wz x)) =ᵐ[volume.restrict Ωz]
      ⇑(Wkp.value 2 w) - Θ := by
    rw [← Wkp.forall_integral_laplacian_smul_value_eq_iff wz (hw_loc.sub hΘ)]
    intro φ
    let Δφ : 𝓓(Ωz, ℝ) := LineDeriv.laplacianCLM ℝ E₂ (𝓓(Ωz, ℝ)) φ
    have hval := Wkp.value_restrictL_ae (le_top : Ωz ≤ ⊤) 2 w
    have hi1 : ∫ x, Δ (φ : E₂ → ℝ) x • Wkp.value 2 wz x =
        ∫ x, Δ (φ : E₂ → ℝ) x * Wkp.value 2 w x := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' Ωz.isOpen.measurableSet).1 hval] with x hx
      by_cases hxΩ : x ∈ (Ωz : Set E₂)
      · dsimp only [wz]; rw [smul_eq_mul, hx hxΩ]
      · have h0 : Δ (φ : E₂ → ℝ) x = 0 := by
          rw [show Δ (φ : E₂ → ℝ) = ⇑Δφ from
            (funext (TestFunction.laplacianCLM_apply φ)).symm]
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (Δφ.tsupport_subset h)
        simp only [h0, zero_smul, zero_mul]
    have hiw : Integrable (fun x ↦ (φ : E₂ → ℝ) x * Wkp.value 2 w x) volume := by
      simpa only [smul_eq_mul] using φ.integrable_smul hw_loc
    have hiΘ : Integrable (fun x ↦ Θ x * (φ : E₂ → ℝ) x) volume := by
      simpa only [smul_eq_mul, mul_comm] using φ.integrable_smul hΘ
    have hi_lap : Integrable (fun x ↦ Δ (φ : E₂ → ℝ) x * Wkp.value 2 w x) volume := by
      simpa only [Δφ, TestFunction.laplacianCLM_apply, smul_eq_mul] using
        Δφ.integrable_smul hw_loc
    have hi2 : ∫ x, (φ : E₂ → ℝ) x • (⇑(Wkp.value 2 w) - Θ) x =
        (∫ x, (φ : E₂ → ℝ) x * Wkp.value 2 w x) - (∫ x, Θ x * (φ : E₂ → ℝ) x) := by
      rw [show (fun x ↦ (φ : E₂ → ℝ) x • (⇑(Wkp.value 2 w) - Θ) x) =
          fun x ↦ (φ : E₂ → ℝ) x * Wkp.value 2 w x - Θ x * (φ : E₂ → ℝ) x from by
        ext x; simp only [Pi.sub_apply, smul_eq_mul]; ring, integral_sub hiw hiΘ]
    have hi3 :
        (∫ x, (φ : E₂ → ℝ) x * Wkp.value 2 w x) - (∫ x, Δ (φ : E₂ → ℝ) x * Wkp.value 2 w x) =
          ∫ x, Θ x * (φ : E₂ → ℝ) x := by
      rw [← integral_sub hiw hi_lap, ← hweak φ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    rw [hi1, hi2]; linarith
  filter_upwards [hw_ae, Wkp.iteratedGradient_restrictL_ae (le_top : Ωz ≤ ⊤) 1 w] with x h1 h2
  dsimp only [wz] at h1; simp only [Pi.sub_apply] at h1; rw [h2] at h1; linarith

end PlanarSobolev

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive witness**: for every `[Nontrivial E]` and `1 < q`, a smooth bump function gives a
nonzero `w ∈ W^{2,q}(E)` with `Θ = -Δ w + w ≠ 0` in `L^q(E)`. -/
theorem exists_pos_wkp_two_neg_laplacian_add_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {q : ℝ} (hq : 1 < q) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    ∃ (w : Wkp (volume : Measure E) ⊤ (ENNReal.ofReal q) 2)
      (Θ : Lp ℝ (ENNReal.ofReal q)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))),
      w ≠ 0 ∧ Θ ≠ 0 ∧
        ∀ φ : 𝓢(E, ℝ), ∫ x, Wkp.value 2 w x * (-Δ φ x + φ x) = ∫ x, Θ x * φ x := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let Θ₀ : 𝓢(E, ℝ) := -Δ ψ + ψ
  have hψ_mem : MemLp ψ (ENNReal.ofReal q)
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using ψ.memLp (ENNReal.ofReal q) volume
  have hΘ_mem : MemLp Θ₀ (ENNReal.ofReal q)
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Θ₀.memLp (ENNReal.ofReal q) volume
  let u := hψ_mem.toLp ψ; let Θ := hΘ_mem.toLp Θ₀
  have hpde : ∀ φ : 𝓢(E, ℝ), ∫ x, u x * (-Δ φ x + φ x) = ∫ x, Θ x * φ x := fun φ ↦ by
    have hψ_ae : (u : E → ℝ) =ᵐ[volume] ψ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_mem.coeFn_toLp
    have hΘ_ae : (Θ : E → ℝ) =ᵐ[volume] Θ₀ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hΘ_mem.coeFn_toLp
    rw [integral_congr_ae (hψ_ae.mono fun x hx ↦ congrArg (· * (-Δ φ x + φ x)) hx),
      show ∫ x, Θ x * φ x = ∫ x, Θ₀ x * φ x from
        integral_congr_ae (hΘ_ae.mono fun x hx ↦ congrArg (· * φ x) hx)]
    have hlap : ∫ x, ψ x * Δ φ x = ∫ x, Δ ψ x * φ x := by
      simpa only [smul_eq_mul, mul_comm] using
        SchwartzMap.integral_smul_laplacian_right_eq_left ψ φ
    have hhc : ENNReal.HolderConjugate 2 2 := ⟨by
      rw [inv_one, ← two_mul]
      exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩
    have hi1 : Integrable (fun x ↦ -(ψ x * Δ φ x)) volume :=
      ((ψ.memLp 2 volume).integrable_mul ((Δ φ).memLp 2 volume)).neg
    have hi2 : Integrable (fun x ↦ ψ x * φ x) volume :=
      (ψ.memLp 2 volume).integrable_mul (φ.memLp 2 volume)
    have hi3 : Integrable (fun x ↦ -(Δ ψ x * φ x)) volume :=
      (((Δ ψ).memLp 2 volume).integrable_mul (φ.memLp 2 volume)).neg
    simp only [Θ₀, add_apply, neg_apply, mul_add, mul_neg, add_mul, neg_mul]
    rw [integral_add hi1 hi2, integral_neg, hlap, integral_add hi3 hi2, integral_neg]
  obtain ⟨C, _, hreg⟩ :=
    exists_wkp_two_value_eq_and_norm_le_of_neg_laplacian_add_self_eq_ofReal (E := E) hq
  obtain ⟨w, hw_val, hw_norm⟩ := hreg u Θ hpde
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hzero : (u : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] 0 := by
      rw [hu0]; exact Lp.coeFn_zero _ _ _
    have hae : (ψ : E → ℝ) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_mem.coeFn_toLp.symm.trans hzero
    have h0 := Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae hae)
      isOpen_univ ψ.continuous.continuousOn continuousOn_const (mem_univ (0 : E))
    have hb0 : ψ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp only [Pi.zero_apply] at h0; linarith
  have hw_ne : w ≠ 0 :=
    fun hw0 ↦ hu_ne (by rw [← hw_val, hw0, ← Wkp.valueL_apply, map_zero])
  have hΘ_ne : Θ ≠ 0 := fun hΘ0 ↦ by
    rw [hΘ0, norm_zero, mul_zero] at hw_norm
    exact hw_ne (norm_eq_zero.mp (le_antisymm hw_norm (norm_nonneg w)))
  exact ⟨w, Θ, hw_ne, hΘ_ne, fun φ ↦ by rw [hw_val]; exact hpde φ⟩

/-- **Negative witness (global constant)**: on any nontrivial finite-dimensional inner product
space, the constant function `1` does not lie in `L^q(E)` for `0 < q < ∞`. -/
theorem not_memLp_const_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {q : ℝ} (hq : 0 < q) : ¬ MemLp (fun _ : E ↦ (1 : ℝ)) (ENNReal.ofReal q) volume := by
  intro hmem
  rcases (memLp_const_iff (μ := (volume : Measure E)) (c := (1 : ℝ))
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).1 hmem with h1 | hvol
  · exact one_ne_zero h1
  · exact hvol.ne (measure_univ_of_isAddLeftInvariant volume)

/-- **Negative witness (sharpness of `W^{2,q}(ℝ²)`)**: the characteristic function `1_{B₁(0)}`
lies in `L^q(ℝ²)` for every `1 < q < ∞`, yet has no `W^{2,q}(ℝ²)` representative. -/
theorem exists_memLp_not_exists_wkp_two_planar {q : ℝ} (hq : 1 < q) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 1).indicator fun _ ↦ 1
    MemLp f (ENNReal.ofReal q) volume ∧
      ¬ ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ (ENNReal.ofReal q) 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] f := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq.le⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 1).indicator fun _ ↦ 1
  refine ⟨?_, ?_⟩
  · exact memLp_indicator_const (ENNReal.ofReal q)
      (s := ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (measurableSet_ball (α := EuclideanSpace ℝ (Fin 2))).nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  · rintro ⟨w, hw⟩
    let wRep := planarContinuousRep hq w
    have hwae : (wRep : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] f :=
      (planarContinuousRep_ae_eq hq w).trans hw
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
    have hball : EqOn wRep (fun _ ↦ 1) (ball 0 1) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
        wRep.continuous.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae hwae, ae_restrict_mem measurableSet_ball] with x hx hxb
      dsimp only [f] at hx; rw [hx, indicator_of_mem hxb]
    have hcomp : EqOn wRep (fun _ ↦ 0) (closedBall 0 1)ᶜ := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isClosed_closedBall.isOpen_compl
        wRep.continuous.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae hwae,
        ae_restrict_mem measurableSet_closedBall.compl] with x hx hxc
      dsimp only [f] at hx
      rw [hx, indicator_of_notMem fun hxb ↦ hxc (ball_subset_closedBall hxb)]
    have hx₀_in : x₀ ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hx₀_norm]
    have hx₀_out : x₀ ∈ closure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) • x₀, fun n ↦ ?_, ?_⟩
      · have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul, hx₀_norm,
          Real.norm_of_nonneg (by positivity), mul_one]; linarith
      · simpa only [Function.comp_apply, add_zero, one_smul] using
          (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))).smul_const x₀)
    have h1 : wRep x₀ = 1 := (hball.closure wRep.continuous continuous_const) hx₀_in
    have h0 : wRep x₀ = 0 := (hcomp.closure wRep.continuous continuous_const) hx₀_out
    linarith

end Witnesses

end TauCeti.PDE
