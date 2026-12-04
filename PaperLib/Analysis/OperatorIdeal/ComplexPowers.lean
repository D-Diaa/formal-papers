/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Complex Powers of Positive Trace-Class Operators and Schatten Interpolation Norms

This module constructs bounded and unbounded complex powers `ρ ^ z` of a positive trace-class
operator `ρ : PaperLib.OperatorIdeal.TraceClassEnd H`
(`hρ : PaperLib.OperatorIdeal.IsTraceClassPositive ρ`) on an arbitrary complete complex Hilbert
space `H` under standard Lean axioms, and establishes their algebraic, spectral, Schatten-ideal,
functional-calculus, and analyticity properties.

## Main declarations

- Spectral decomposition: `PaperLib.OperatorIdeal.traceClassEigenIndex`,
  `PaperLib.OperatorIdeal.traceClassEigenbasis`, `PaperLib.OperatorIdeal.traceClassEigenvalue`,
  `PaperLib.OperatorIdeal.summable_traceClassEigenvalue`,
  `PaperLib.OperatorIdeal.tsum_traceClassEigenvalue`.
- Bounded complex powers and algebraic laws: `PaperLib.OperatorIdeal.traceClassCpow`,
  `PaperLib.OperatorIdeal.traceClassCpow_apply_eigenvector`,
  `PaperLib.OperatorIdeal.traceClassCpow_add`, `PaperLib.OperatorIdeal.traceClassCpow_adjoint`,
  `PaperLib.OperatorIdeal.traceClassCpow_one`,
  `PaperLib.OperatorIdeal.traceClassCpow_half_comp_self`,
  `PaperLib.OperatorIdeal.traceClassCpow_zero_isStarProjection`,
  `PaperLib.OperatorIdeal.traceClassCpow_zero_eq_starProjection`,
  `PaperLib.OperatorIdeal.ker_traceClassCpow_eq`,
  `PaperLib.OperatorIdeal.isometryOn_ortho_ker_traceClassCpow_it`,
  `PaperLib.OperatorIdeal.norm_traceClassCpow_le`.
- Schatten interpolation: `PaperLib.OperatorIdeal.gauge_schatten_traceClassCpow`,
  `PaperLib.OperatorIdeal.traceClassCpow_mem_schatten`,
  `PaperLib.OperatorIdeal.traceClassCpow_half_mem_hilbertSchmidt`,
  `PaperLib.OperatorIdeal.hilbertSchmidtNorm_sq_traceClassCpow_half`,
  `PaperLib.OperatorIdeal.traceClassCpow_quarter_add_it_mem_schatten_four`.
- Basis independence, functional calculus, and analyticity:
  `PaperLib.OperatorIdeal.traceClassCpow_indep`,
  `PaperLib.OperatorIdeal.traceClassCpow_eq_borelCalculus`,
  `PaperLib.OperatorIdeal.traceClassCpow_ofReal_eq_rpow`,
  `PaperLib.OperatorIdeal.differentiableOn_traceClassCpow`,
  `PaperLib.OperatorIdeal.continuousOn_traceClassCpow_apply`.
- Unbounded complex powers: `PaperLib.OperatorIdeal.traceClassUnboundedCpow`,
  `PaperLib.OperatorIdeal.mem_traceClassUnboundedCpow_domain_iff`,
  `PaperLib.OperatorIdeal.traceClassUnboundedCpow_apply`,
  `PaperLib.OperatorIdeal.dense_traceClassUnboundedCpow_domain`.

## References

* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs,
  Vol. 120, AMS, 2005.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I: *Functional Analysis*,
  Academic Press, 1980.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, Vol. 169, Springer, 1997.
-/

public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace lp NNReal Topology

namespace PaperLib.OperatorIdeal

universe u

/-! ### Private scalar and Hilbert-space auxiliary lemmas -/

private def cpowCoeff (lam : ℝ) (z : ℂ) : ℂ := if 0 < lam then (lam : ℂ) ^ z else 0

private theorem norm_cpowCoeff_le {lam B : ℝ} (hlam : lam ≤ B) (hB : 0 ≤ B) {z : ℂ}
    (hz : 0 ≤ z.re) : ‖cpowCoeff lam z‖ ≤ B ^ z.re := by
  dsimp only [cpowCoeff]; split_ifs with hpos
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; exact Real.rpow_le_rpow hpos.le hlam hz
  · rw [norm_zero]; exact Real.rpow_nonneg hB z.re

private theorem abs_log_mul_rpow_le {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ : 0 < γ) :
    |Real.log a| * a ^ γ ≤ 1 / γ := by
  rw [abs_of_neg (Real.log_neg ha0 ha1), le_div_iff₀ hγ]
  have hexp : γ * (-Real.log a) ≤ a ^ (-γ) := by
    calc γ * (-Real.log a) ≤ Real.exp (γ * (-Real.log a)) :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      _ = a ^ (-γ) := by rw [Real.rpow_def_of_pos ha0]; congr 1; ring
  calc (-Real.log a) * a ^ γ * γ = (γ * (-Real.log a)) * a ^ γ := by ring
    _ ≤ a ^ (-γ) * a ^ γ := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ha0.le γ)
    _ = 1 := by rw [← Real.rpow_add ha0, neg_add_cancel, Real.rpow_zero]

private theorem norm_exp_sub_one_sub_le_three_sq_exp (u : ℂ) :
    ‖Complex.exp u - 1 - u‖ ≤ 3 * ‖u‖ ^ 2 * Real.exp ‖u‖ := by
  by_cases hu : ‖u‖ ≤ 1
  · calc ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hu
      _ = 1 * ‖u‖ ^ 2 * 1 := by ring
      _ ≤ 3 * ‖u‖ ^ 2 * Real.exp ‖u‖ := by
        gcongr; · norm_num
        · exact Real.one_le_exp (norm_nonneg u)
  · have _hu1 : 1 ≤ ‖u‖ := (not_le.1 hu).le
    have hsq : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    have hexp_u : ‖Complex.exp u‖ ≤ Real.exp ‖u‖ :=
      (Complex.norm_exp u).trans_le (Real.exp_le_exp.2 (Complex.re_le_norm u))
    have htri : ‖Complex.exp u - 1 - u‖ ≤ ‖Complex.exp u‖ + 1 + ‖u‖ := by
      calc ‖Complex.exp u - 1 - u‖ ≤ ‖Complex.exp u - 1‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp u‖ + ‖(1 : ℂ)‖ + ‖u‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖Complex.exp u‖ + 1 + ‖u‖ := by simp
    have h3 : ‖Complex.exp u - 1 - u‖ ≤ 3 * Real.exp ‖u‖ := by
      linarith [Real.add_one_le_exp ‖u‖, Real.exp_pos ‖u‖]
    calc ‖Complex.exp u - 1 - u‖ ≤ 3 * 1 * Real.exp ‖u‖ := by linarith
      _ ≤ 3 * ‖u‖ ^ 2 * Real.exp ‖u‖ := by gcongr

private theorem norm_cpowCoeff_taylor_rem_le {lam M : ℝ} (hlamM : lam ≤ M) {z₀ w : ℂ}
    (hz₀ : 0 < z₀.re) (hw : ‖w‖ ≤ z₀.re / 2) :
    ‖cpowCoeff lam (z₀ + w) - cpowCoeff lam z₀ -
        w * (if 0 < lam then (Real.log lam : ℂ) * (lam : ℂ) ^ z₀ else 0)‖ ≤
      3 * max ((4 / z₀.re) ^ 2)
        ((max 1 M) ^ z₀.re * (Real.log (max 1 M)) ^ 2 * (max 1 M) ^ (z₀.re / 2)) * ‖w‖ ^ 2 := by
  set δ := z₀.re / 2; have hδ : 0 < δ := half_pos hz₀
  set M₁ := max 1 M; have hM₁ : 1 ≤ M₁ := le_max_left 1 M
  have hlamM₁ : lam ≤ M₁ := hlamM.trans (le_max_right 1 M)
  dsimp only [cpowCoeff]; split_ifs with hpos
  · have hfactor :
        (lam : ℂ) ^ (z₀ + w) - (lam : ℂ) ^ z₀ - w * ((Real.log lam : ℂ) * (lam : ℂ) ^ z₀) =
          (lam : ℂ) ^ z₀ *
            (Complex.exp ((Real.log lam : ℂ) * w) - 1 - (Real.log lam : ℂ) * w) := by
      rw [Complex.cpow_add z₀ w (Complex.ofReal_ne_zero.2 hpos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') w,
        Complex.ofReal_log hpos.le]; ring
    rw [hfactor, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hexp_rem := norm_exp_sub_one_sub_le_three_sq_exp ((Real.log lam : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hexp_rem
    have hstep1 :
        lam ^ z₀.re * ‖Complex.exp ((Real.log lam : ℂ) * w) - 1 - (Real.log lam : ℂ) * w‖ ≤
          3 * (lam ^ z₀.re * |Real.log lam| ^ 2 * Real.exp (|Real.log lam| * δ)) * ‖w‖ ^ 2 := by
      have hexp_mono : Real.exp (|Real.log lam| * ‖w‖) ≤ Real.exp (|Real.log lam| * δ) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
      calc lam ^ z₀.re * ‖Complex.exp ((Real.log lam : ℂ) * w) - 1 - (Real.log lam : ℂ) * w‖
          ≤ lam ^ z₀.re * (3 * (|Real.log lam| * ‖w‖) ^ 2 * Real.exp (|Real.log lam| * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hexp_rem (Real.rpow_nonneg hpos.le _)
        _ ≤ lam ^ z₀.re * (3 * (|Real.log lam| * ‖w‖) ^ 2 * Real.exp (|Real.log lam| * δ)) := by
            gcongr
        _ = 3 * (lam ^ z₀.re * |Real.log lam| ^ 2 * Real.exp (|Real.log lam| * δ)) * ‖w‖ ^ 2 := by
            ring
    refine hstep1.trans ?_; gcongr
    rcases lt_or_ge lam 1 with hlt1 | hge1
    · have hexp_eq : Real.exp (|Real.log lam| * δ) = lam ^ (-δ) := by
        rw [abs_of_neg (Real.log_neg hpos hlt1), Real.rpow_def_of_pos hpos]; congr 1; ring
      have hprod : lam ^ z₀.re * |Real.log lam| ^ 2 * Real.exp (|Real.log lam| * δ) =
          (|Real.log lam| * lam ^ (δ / 2)) ^ 2 := by
        rw [hexp_eq, mul_right_comm, ← Real.rpow_add hpos,
          show z₀.re + -δ = δ by dsimp [δ]; ring,
          show lam ^ δ = (lam ^ (δ / 2)) ^ 2 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; ring]
        ring
      rw [hprod]
      have hbound := abs_log_mul_rpow_le hpos hlt1 (half_pos hδ)
      rw [show (1 : ℝ) / (δ / 2) = 4 / z₀.re by dsimp [δ]; ring] at hbound
      exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))
        hbound 2).trans (le_max_left _ _)
    · have hlog : |Real.log lam| ≤ Real.log M₁ := by
        rw [abs_of_nonneg (Real.log_nonneg hge1)]; exact Real.log_le_log hpos hlamM₁
      have hexp_le : Real.exp (|Real.log lam| * δ) ≤ M₁ ^ δ :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlog hδ.le)).trans_eq
          (Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hM₁) δ).symm
      have h1 : lam ^ z₀.re ≤ M₁ ^ z₀.re := Real.rpow_le_rpow hpos.le hlamM₁ hz₀.le
      have h2 : |Real.log lam| ^ 2 ≤ (Real.log M₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      exact (show lam ^ z₀.re * |Real.log lam| ^ 2 * Real.exp (|Real.log lam| * δ) ≤
          M₁ ^ z₀.re * (Real.log M₁) ^ 2 * M₁ ^ δ by gcongr).trans (le_max_right _ _)
  · simp only [sub_zero, mul_zero, norm_zero]; positivity

section HilbertHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def hilbertDiagonalCLM {ι : Type*} (b : HilbertBasis ι ℂ H) (d : ℓ^∞(ι, ℂ)) :
    H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (p := 2) d ∘L b.repr.toLinearIsometry.toContinuousLinearMap

private theorem repr_hilbertDiagonalCLM {ι : Type*} (b : HilbertBasis ι ℂ H) (d : ℓ^∞(ι, ℂ))
    (ξ : H) (i : ι) : b.repr (hilbertDiagonalCLM b d ξ) i = d i * b.repr ξ i := by
  simp [hilbertDiagonalCLM, lp.diagonalCLM_apply]

private theorem hilbertDiagonalCLM_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    (d : ℓ^∞(ι, ℂ)) (i : ι) : hilbertDiagonalCLM b d (b i) = d i • b i := by
  classical
  apply b.repr.injective; ext j
  rw [repr_hilbertDiagonalCLM, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  rcases eq_or_ne j i with rfl | hji <;> simp [lp.single_apply, *]

private theorem norm_hilbertDiagonalCLM_le {ι : Type*} (b : HilbertBasis ι ℂ H) (d : ℓ^∞(ι, ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) : ‖hilbertDiagonalCLM b d‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun ξ ↦ ?_
  rw [show ‖hilbertDiagonalCLM b d ξ‖ = ‖lp.diagonalCLM (p := 2) d (b.repr ξ)‖ by
    simp [hilbertDiagonalCLM]]
  calc ‖lp.diagonalCLM (p := 2) d (b.repr ξ)‖
      ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖ξ‖ := by rw [lp.norm_diagonalCLM, b.repr.norm_map]
    _ ≤ M * ‖ξ‖ := mul_le_mul_of_nonneg_right (lp.norm_le_of_forall_le hM hd) (norm_nonneg ξ)

private theorem mem_spectrum_of_unit_eigenvector {T : H →L[ℂ] H} {v : H} {μ : ℂ}
    (hv : ‖v‖ = 1) (hTv : T v = μ • v) : μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]; intro hunit; obtain ⟨g, hg⟩ := hunit.exists_left_inv
  have h1 : g ((algebraMap ℂ (H →L[ℂ] H) μ - T) v) = v := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hg v
  rw [show (algebraMap ℂ (H →L[ℂ] H) μ - T) v = 0 by simp [Algebra.algebraMap_eq_smul_one, hTv],
    map_zero] at h1
  exact (fun h0 ↦ by simp [h0] at hv) h1.symm

private theorem borelCalculus_apply_of_unit_eigenvector [CompleteSpace H] {T : H →L[ℂ] H}
    [IsStarNormal T] (f : TauCeti.BoundedBorelFunction (spectrum ℂ T)) {v : H} {μ : ℂ}
    (hv : ‖v‖ = 1) (hTv : T v = μ • v) :
    T.borelCalculus f v = f ⟨μ, mem_spectrum_of_unit_eigenvector hv hTv⟩ • v := by
  set x₀ : spectrum ℂ T := ⟨μ, mem_spectrum_of_unit_eigenvector hv hTv⟩
  have halg (c : ℂ) : T.borelCalculus (algebraMap ℂ _ c) = c • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  let g : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) -
      algebraMap ℂ _ μ
  have hint_zero : ∫ x : spectrum ℂ T, ‖(x : ℂ) - μ‖ ^ 2 ∂(T.diagMeasure v) = 0 := by
    have h1 : ∫ x : spectrum ℂ T, ‖g x‖ ^ 2 ∂(T.diagMeasure v) = 0 := by
      rw [← T.norm_sq_borelCalculus_apply g v, map_sub, T.borelCalculus_restrict_id, halg,
        sub_apply, smul_apply, one_apply_eq_self, hTv, sub_self, norm_zero, sq, mul_zero]
    simpa [g, TauCeti.BoundedBorelFunction.sub_apply,
      TauCeti.BoundedBorelFunction.algebraMap_apply] using h1
  have hg_cont : Continuous fun x : spectrum ℂ T ↦ ‖(x : ℂ) - μ‖ ^ 2 := by fun_prop
  have hae_zero : (fun x : spectrum ℂ T ↦ ‖(x : ℂ) - μ‖ ^ 2) =ᵐ[T.diagMeasure v] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hint_zero
  let h : TauCeti.BoundedBorelFunction (spectrum ℂ T) := f - algebraMap ℂ _ (f x₀)
  have hh_ae : (fun x : spectrum ℂ T ↦ ‖h x‖ ^ 2) =ᵐ[T.diagMeasure v] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hae_zero] with x hx
    have hx_eq : x = x₀ := Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx)))
    simp [h, hx_eq, TauCeti.BoundedBorelFunction.sub_apply,
      TauCeti.BoundedBorelFunction.algebraMap_apply]
  have hh_zero : T.borelCalculus h v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
    rw [T.norm_sq_borelCalculus_apply, integral_congr_ae hh_ae, integral_zero]))
  rwa [map_sub, halg, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hh_zero

end HilbertHelpers

section ComplexPowers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Spectral eigenbasis decomposition of a positive trace-class operator -/

private theorem isCompactOperator_toCLM (ρ : TraceClassEnd H) :
    IsCompactOperator ρ.toContinuousLinearMap :=
  ρ.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top <| by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ρ.mem_finiteSubmodule

private theorem exists_spectral_data (ρ : TraceClassEnd H)
    (hρ : IsTraceClassPositive ρ) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (ν : s → ℂ), ⇑b = ((↑) : s → H) ∧
      ∀ x : s,
        Module.End.HasEigenvector (ρ.toContinuousLinearMap : Module.End ℂ H) (ν x) (x : H) :=
  ρ.toContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_toCLM ρ) (isTraceClassPositive_iff.mp hρ).isSymmetric

variable (ρ : TraceClassEnd H) (hρ : IsTraceClassPositive ρ)

include hρ in
private theorem inner_apply_symm (x y : H) :
    ⟪ρ.toContinuousLinearMap x, y⟫_ℂ = ⟪x, ρ.toContinuousLinearMap y⟫_ℂ :=
  (isTraceClassPositive_iff.mp hρ).isSymmetric x y

include hρ in
/-- Index set of the chosen orthonormal eigenbasis of a positive trace-class operator `ρ`. -/
def traceClassEigenIndex : Set H := (exists_spectral_data ρ hρ).choose

/-- Orthonormal Hilbert basis of eigenvectors of a positive trace-class operator `ρ`. -/
def traceClassEigenbasis : HilbertBasis (traceClassEigenIndex ρ hρ) ℂ H :=
  (exists_spectral_data ρ hρ).choose_spec.choose

private def rawEigenvalue : traceClassEigenIndex ρ hρ → ℂ :=
  (exists_spectral_data ρ hρ).choose_spec.choose_spec.choose

/-- Nonnegative real eigenvalue family of `ρ` along `traceClassEigenbasis ρ hρ`. -/
def traceClassEigenvalue (i : traceClassEigenIndex ρ hρ) : ℝ := (rawEigenvalue ρ hρ i).re

/-- Coercion compatibility for `traceClassEigenbasis`. -/
theorem traceClassEigenbasis_coe (i : traceClassEigenIndex ρ hρ) :
    traceClassEigenbasis ρ hρ i = (i : H) :=
  congr_fun (exists_spectral_data ρ hρ).choose_spec.choose_spec.choose_spec.1 i

private theorem rawEigenvalue_spec (i : traceClassEigenIndex ρ hρ) :
    ρ.toContinuousLinearMap (traceClassEigenbasis ρ hρ i) =
      rawEigenvalue ρ hρ i • traceClassEigenbasis ρ hρ i := by
  have hev := ((exists_spectral_data ρ hρ).choose_spec.choose_spec.choose_spec.2 i).apply_eq_smul
  change ρ.toContinuousLinearMap (i : H) = rawEigenvalue ρ hρ i • (i : H) at hev
  simpa only [traceClassEigenbasis_coe] using hev

private theorem rawEigenvalue_eq_ofReal_and_nonneg (i : traceClassEigenIndex ρ hρ) :
    (traceClassEigenvalue ρ hρ i : ℂ) = rawEigenvalue ρ hρ i ∧
      0 ≤ traceClassEigenvalue ρ hρ i := by
  set b := traceClassEigenbasis ρ hρ
  have hTb := rawEigenvalue_spec ρ hρ i
  have hinner_r : ⟪b i, ρ.toContinuousLinearMap (b i)⟫_ℂ = rawEigenvalue ρ hρ i := by
    rw [hTb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hinner_l : ⟪ρ.toContinuousLinearMap (b i), b i⟫_ℂ = star (rawEigenvalue ρ hρ i) := by
    rw [hTb, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hpos := (ContinuousLinearMap.isPositive_iff_complex _).1
    (isTraceClassPositive_iff.mp hρ) (b i)
  have hsym : star (rawEigenvalue ρ hρ i) = rawEigenvalue ρ hρ i :=
    hinner_l.symm.trans
      (((isTraceClassPositive_iff.mp hρ).isSymmetric (b i) (b i)).trans hinner_r)
  rw [hinner_l, hsym] at hpos; simpa [traceClassEigenvalue] using hpos

/-- Every eigenvalue of a positive trace-class operator `ρ` is nonnegative. -/
theorem traceClassEigenvalue_nonneg (i : traceClassEigenIndex ρ hρ) :
    0 ≤ traceClassEigenvalue ρ hρ i :=
  (rawEigenvalue_eq_ofReal_and_nonneg ρ hρ i).2

/-- Each basis vector `traceClassEigenbasis ρ hρ i` is an eigenvector of `ρ` with eigenvalue
`traceClassEigenvalue ρ hρ i`. -/
@[simp]
theorem toContinuousLinearMap_apply_traceClassEigenbasis (i : traceClassEigenIndex ρ hρ) :
    ρ.toContinuousLinearMap (traceClassEigenbasis ρ hρ i) =
      (traceClassEigenvalue ρ hρ i : ℂ) • traceClassEigenbasis ρ hρ i := by
  rw [(rawEigenvalue_eq_ofReal_and_nonneg ρ hρ i).1]; exact rawEigenvalue_spec ρ hρ i

private theorem norm_apply_traceClassEigenbasis (i : traceClassEigenIndex ρ hρ) :
    ‖ρ.toContinuousLinearMap (traceClassEigenbasis ρ hρ i)‖ = traceClassEigenvalue ρ hρ i := by
  rw [toContinuousLinearMap_apply_traceClassEigenbasis, norm_smul,
    (traceClassEigenbasis ρ hρ).orthonormal.1 i, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (traceClassEigenvalue_nonneg ρ hρ i)]

/-- The eigenvalues of `ρ` tend to `0` along `Filter.cofinite`. -/
theorem tendsto_traceClassEigenvalue_cofinite :
    Tendsto (traceClassEigenvalue ρ hρ) cofinite (𝓝 0) := by
  simpa only [norm_apply_traceClassEigenbasis] using
    (traceClassEigenbasis ρ hρ).orthonormal.tendsto_norm_apply_cofinite
      (isCompactOperator_toCLM ρ)

private theorem singularValue_toCLM_eq (n : ℕ) :
    (ρ.toContinuousLinearMap.singularValue n : ℝ) =
      TauCeti.decreasingRearrangement (traceClassEigenvalue ρ hρ) n := by
  set b := traceClassEigenbasis ρ hρ
  have hpair : Pairwise fun i j : traceClassEigenIndex ρ hρ ↦
      ⟪ρ.toContinuousLinearMap (b i), ρ.toContinuousLinearMap (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪ρ.toContinuousLinearMap (b i), ρ.toContinuousLinearMap (b j)⟫_ℂ = 0
    rw [toContinuousLinearMap_apply_traceClassEigenbasis,
      toContinuousLinearMap_apply_traceClassEigenbasis, inner_smul_left, inner_smul_right,
      b.orthonormal.2 hij, mul_zero, mul_zero]
  simpa only [show (fun i ↦ ‖ρ.toContinuousLinearMap (b i)‖) = traceClassEigenvalue ρ hρ from
    funext (norm_apply_traceClassEigenbasis ρ hρ)] using
    b.singularValue_eq_decreasingRearrangement hpair n

/-- The eigenvalues of a positive trace-class operator `ρ` are summable. -/
theorem summable_traceClassEigenvalue : Summable (traceClassEigenvalue ρ hρ) := by
  rw [← TauCeti.summable_decreasingRearrangement_iff (traceClassEigenvalue_nonneg ρ hρ)
    (tendsto_traceClassEigenvalue_cofinite ρ hρ),
    ← show (fun n : ℕ ↦ (ρ.toContinuousLinearMap.singularValue n : ℝ)) =
      TauCeti.decreasingRearrangement (traceClassEigenvalue ρ hρ) from
    funext (singularValue_toCLM_eq ρ hρ)]
  exact NNReal.summable_coe.2 ((TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff
    ρ.toContinuousLinearMap).1 ρ.mem_finiteSubmodule)

/-- The eigenvalue sum of a positive trace-class operator `ρ` equals its trace norm `‖ρ‖`. -/
theorem tsum_traceClassEigenvalue : (∑' i, traceClassEigenvalue ρ hρ i) = ‖ρ‖ := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top,
    show (fun n : ℕ ↦ (ENNReal.ofNNReal (ρ.toContinuousLinearMap.singularValue n)).toReal) =
      TauCeti.decreasingRearrangement (traceClassEigenvalue ρ hρ) from
    funext (singularValue_toCLM_eq ρ hρ)]
  exact (TauCeti.tsum_decreasingRearrangement (traceClassEigenvalue_nonneg ρ hρ)
    (tendsto_traceClassEigenvalue_cofinite ρ hρ)).symm

/-- Every eigenvalue of `ρ` is bounded above by the trace norm `‖ρ‖`. -/
theorem traceClassEigenvalue_le_norm (i : traceClassEigenIndex ρ hρ) :
    traceClassEigenvalue ρ hρ i ≤ ‖ρ‖ := by
  rw [← tsum_traceClassEigenvalue ρ hρ]
  exact (summable_traceClassEigenvalue ρ hρ).le_tsum i fun j _ ↦
    traceClassEigenvalue_nonneg ρ hρ j

/-- Every eigenvalue of `ρ` is bounded above by the operator norm `‖ρ.toContinuousLinearMap‖`. -/
theorem traceClassEigenvalue_le_opNorm (i : traceClassEigenIndex ρ hρ) :
    traceClassEigenvalue ρ hρ i ≤ ‖ρ.toContinuousLinearMap‖ := by
  rw [← norm_apply_traceClassEigenbasis]
  simpa [(traceClassEigenbasis ρ hρ).orthonormal.1 i] using
    ρ.toContinuousLinearMap.le_opNorm (traceClassEigenbasis ρ hρ i)

/-! ### 2. Bounded complex powers `traceClassCpow` (`0 ≤ z.re`) -/

private def cpowDiagSeq (z : ℂ) (hz : 0 ≤ z.re) : ℓ^∞(traceClassEigenIndex ρ hρ, ℂ) :=
  ⟨fun i ↦ cpowCoeff (traceClassEigenvalue ρ hρ i) z, memℓp_infty ⟨‖ρ‖ ^ z.re, by
    rintro _ ⟨i, rfl⟩
    exact norm_cpowCoeff_le (traceClassEigenvalue_le_norm ρ hρ i) (norm_nonneg ρ) hz⟩⟩

include hρ in
/-- **Bounded complex power `ρ ^ z` of a positive trace-class operator.**
For `0 ≤ z.re` (including imaginary exponents `z = i t`), `traceClassCpow ρ hρ z` acts on
`traceClassEigenbasis ρ hρ` by `(lam i : ℂ) ^ z` when `0 < lam i` and `0` on `ker ρ`; for
`z.re < 0`, it returns `0` (see `traceClassUnboundedCpow` for the genuine unbounded operator). -/
def traceClassCpow (z : ℂ) : H →L[ℂ] H :=
  if hz : 0 ≤ z.re then hilbertDiagonalCLM (traceClassEigenbasis ρ hρ) (cpowDiagSeq ρ hρ z hz)
  else 0

/-- Totalization of `traceClassCpow` outside the closed right half-plane. -/
theorem traceClassCpow_of_re_lt_zero {z : ℂ} (hz : z.re < 0) : traceClassCpow ρ hρ z = 0 := by
  simp [traceClassCpow, not_le.2 hz]

/-- Coordinates of `traceClassCpow ρ hρ z ξ` in `traceClassEigenbasis ρ hρ` for `0 ≤ z.re`. -/
theorem repr_traceClassCpow_apply {z : ℂ} (hz : 0 ≤ z.re) (ξ : H)
    (i : traceClassEigenIndex ρ hρ) :
    (traceClassEigenbasis ρ hρ).repr (traceClassCpow ρ hρ z ξ) i =
      (if 0 < traceClassEigenvalue ρ hρ i then
        (traceClassEigenvalue ρ hρ i : ℂ) ^ z else 0) *
        (traceClassEigenbasis ρ hρ).repr ξ i := by
  simp [traceClassCpow, hz, repr_hilbertDiagonalCLM, cpowDiagSeq, cpowCoeff]

/-- Action of `traceClassCpow ρ hρ z` on the spectral basis vectors for `0 ≤ z.re`. -/
@[simp]
theorem traceClassCpow_apply_eigenbasis {z : ℂ} (hz : 0 ≤ z.re) (i : traceClassEigenIndex ρ hρ) :
    traceClassCpow ρ hρ z (traceClassEigenbasis ρ hρ i) =
      (if 0 < traceClassEigenvalue ρ hρ i then
        (traceClassEigenvalue ρ hρ i : ℂ) ^ z else 0) • traceClassEigenbasis ρ hρ i := by
  simp [traceClassCpow, hz, hilbertDiagonalCLM_apply_basis, cpowDiagSeq, cpowCoeff]

/-- **Action of `traceClassCpow` on any eigenvector of `ρ`.** -/
theorem traceClassCpow_apply_eigenvector {z : ℂ} (hz : 0 ≤ z.re) {v : H} {μ : ℝ}
    (hv : ρ.toContinuousLinearMap v = (μ : ℂ) • v) :
    traceClassCpow ρ hρ z v = (if 0 < μ then (μ : ℂ) ^ z else 0) • v := by
  set b := traceClassEigenbasis ρ hρ
  apply b.repr.injective; ext i
  rw [repr_traceClassCpow_apply ρ hρ hz, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (traceClassEigenvalue ρ hρ i) μ with h_eq | hne
  · rw [h_eq]
  · have h2 : ⟪b i, ρ.toContinuousLinearMap v⟫_ℂ =
        (traceClassEigenvalue ρ hρ i : ℂ) * ⟪b i, v⟫_ℂ := by
      rw [← inner_apply_symm ρ hρ,
        toContinuousLinearMap_apply_traceClassEigenbasis, inner_smul_left, Complex.conj_ofReal]
    have hzero : b.repr v i = 0 := by
      rw [b.repr_apply_apply]
      have hsub : ((traceClassEigenvalue ρ hρ i - μ : ℝ) : ℂ) * ⟪b i, v⟫_ℂ = 0 := by
        rw [Complex.ofReal_sub, sub_mul, ← h2, hv, inner_smul_right, sub_self]
      exact (mul_eq_zero.1 hsub).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hne))
    rw [hzero, mul_zero, mul_zero]

/-! ### 3. Semigroup law, adjoint, real powers, and fractional roots -/

/-- **Semigroup law for bounded complex powers:** `ρ ^ (z₁ + z₂) = ρ ^ z₁ ∘L ρ ^ z₂`
whenever `0 ≤ z₁.re` and `0 ≤ z₂.re`. -/
theorem traceClassCpow_add {z₁ z₂ : ℂ} (hz₁ : 0 ≤ z₁.re) (hz₂ : 0 ≤ z₂.re) :
    traceClassCpow ρ hρ (z₁ + z₂) = (traceClassCpow ρ hρ z₁).comp (traceClassCpow ρ hρ z₂) := by
  have hz₁₂ : 0 ≤ (z₁ + z₂).re := by rw [Complex.add_re]; exact add_nonneg hz₁ hz₂
  ext ξ; apply (traceClassEigenbasis ρ hρ).repr.injective; ext i
  rw [ContinuousLinearMap.comp_apply, repr_traceClassCpow_apply ρ hρ hz₁₂,
    repr_traceClassCpow_apply ρ hρ hz₁, repr_traceClassCpow_apply ρ hρ hz₂, ← mul_assoc]
  congr 1; split_ifs with hpos
  · exact Complex.cpow_add z₁ z₂ (Complex.ofReal_ne_zero.2 hpos.ne')
  · simp

/-- Any two bounded complex powers of `ρ` commute. -/
theorem traceClassCpow_comm (z₁ z₂ : ℂ) :
    (traceClassCpow ρ hρ z₁).comp (traceClassCpow ρ hρ z₂) =
      (traceClassCpow ρ hρ z₂).comp (traceClassCpow ρ hρ z₁) := by
  by_cases hz₁ : 0 ≤ z₁.re
  · by_cases hz₂ : 0 ≤ z₂.re
    · rw [← traceClassCpow_add ρ hρ hz₁ hz₂, add_comm, traceClassCpow_add ρ hρ hz₂ hz₁]
    · simp [traceClassCpow_of_re_lt_zero ρ hρ (not_le.1 hz₂)]
  · simp [traceClassCpow_of_re_lt_zero ρ hρ (not_le.1 hz₁)]

/-- **Adjoint law for complex powers:** `(ρ ^ z)† = ρ ^ (star z)`. -/
@[simp]
theorem traceClassCpow_adjoint (z : ℂ) :
    ContinuousLinearMap.adjoint (traceClassCpow ρ hρ z) =
      traceClassCpow ρ hρ (starRingEnd ℂ z) := by
  by_cases hz : 0 ≤ z.re
  · have hzc : 0 ≤ (starRingEnd ℂ z).re := by simpa using hz
    refine (traceClassEigenbasis ρ hρ).ext_inner_apply (traceClassEigenbasis ρ hρ) fun i j ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, traceClassCpow_apply_eigenbasis ρ hρ hz,
      traceClassCpow_apply_eigenbasis ρ hρ hzc, inner_smul_left, inner_smul_right]
    rcases eq_or_ne i j with rfl | hij
    · congr 1; split_ifs with hpos
      · have harg : (traceClassEigenvalue ρ hρ i : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
        simpa using (Complex.conj_cpow (traceClassEigenvalue ρ hρ i : ℂ)
          (starRingEnd ℂ z) harg).symm
      · simp
    · simp [(traceClassEigenbasis ρ hρ).orthonormal.2 hij]
  · have hzc : (starRingEnd ℂ z).re < 0 := by simpa using not_le.1 hz
    simp [traceClassCpow_of_re_lt_zero ρ hρ (not_le.1 hz), traceClassCpow_of_re_lt_zero ρ hρ hzc]

/-- Real powers `traceClassCpow ρ hρ (r : ℂ)` are self-adjoint. -/
theorem isSelfAdjoint_traceClassCpow_ofReal (r : ℝ) :
    IsSelfAdjoint (traceClassCpow ρ hρ (r : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; simp

/-- Nonnegative real powers `traceClassCpow ρ hρ (r : ℂ)` (`0 ≤ r`) are positive operators. -/
theorem traceClassCpow_nonneg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ traceClassCpow ρ hρ (r : ℂ) := by
  have hr2 : 0 ≤ ((r / 2 : ℝ) : ℂ).re := by simp; linarith
  have hsq : traceClassCpow ρ hρ (r : ℂ) =
      (ContinuousLinearMap.adjoint (traceClassCpow ρ hρ ((r / 2 : ℝ) : ℂ))).comp
        (traceClassCpow ρ hρ ((r / 2 : ℝ) : ℂ)) := by
    rw [(isSelfAdjoint_traceClassCpow_ofReal ρ hρ (r / 2)).adjoint_eq,
      ← traceClassCpow_add ρ hρ hr2 hr2]
    congr 1; push_cast; ring
  rw [hsq]
  exact ContinuousLinearMap.nonneg_iff_isPositive.2
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-- **Unit exponent identity:** `ρ ^ 1 = ρ`. -/
@[simp]
theorem traceClassCpow_one : traceClassCpow ρ hρ 1 = ρ.toContinuousLinearMap := by
  refine (traceClassEigenbasis ρ hρ).ext_inner_apply (traceClassEigenbasis ρ hρ) fun i j ↦ ?_
  rw [traceClassCpow_apply_eigenbasis ρ hρ zero_le_one,
    toContinuousLinearMap_apply_traceClassEigenbasis]
  congr 2; split_ifs with hpos
  · simp
  · simp [le_antisymm (not_lt.1 hpos) (traceClassEigenvalue_nonneg ρ hρ j)]

/-- **Square-root composition identity:** `ρ ^ (1 / 2) ∘L ρ ^ (1 / 2) = ρ`. -/
theorem traceClassCpow_half_comp_self :
    (traceClassCpow ρ hρ (1 / 2 : ℂ)).comp (traceClassCpow ρ hρ (1 / 2 : ℂ)) =
      ρ.toContinuousLinearMap := by
  rw [← traceClassCpow_add ρ hρ (by norm_num) (by norm_num), add_halves, traceClassCpow_one]

/-- Positivity of the operator square root `ρ ^ (1 / 2)`. -/
theorem traceClassCpow_half_nonneg : 0 ≤ traceClassCpow ρ hρ (1 / 2 : ℂ) := by
  simpa using traceClassCpow_nonneg_ofReal ρ hρ (r := 1 / 2) (by norm_num)

/-- **Fourth-root composition identity:** `ρ ^ (1 / 4) ∘L ρ ^ (1 / 4) = ρ ^ (1 / 2)`. -/
theorem traceClassCpow_quarter_comp_self :
    (traceClassCpow ρ hρ (1 / 4 : ℂ)).comp (traceClassCpow ρ hρ (1 / 4 : ℂ)) =
      traceClassCpow ρ hρ (1 / 2 : ℂ) := by
  rw [← traceClassCpow_add ρ hρ (by norm_num) (by norm_num)]; congr 1; norm_num

/-- Positivity of the fourth root `ρ ^ (1 / 4)`. -/
theorem traceClassCpow_quarter_nonneg : 0 ≤ traceClassCpow ρ hρ (1 / 4 : ℂ) := by
  simpa using traceClassCpow_nonneg_ofReal ρ hρ (r := 1 / 4) (by norm_num)

/-! ### 4. Support projection `ρ ^ 0`, kernel invariance, imaginary unitaries, and norm bounds -/

/-- `P₀ := traceClassCpow ρ hρ 0` is a self-adjoint projection (`IsStarProjection`). -/
theorem traceClassCpow_zero_isStarProjection : IsStarProjection (traceClassCpow ρ hρ 0) :=
  ⟨by change (traceClassCpow ρ hρ 0).comp (traceClassCpow ρ hρ 0) = traceClassCpow ρ hρ 0
      rw [← traceClassCpow_add ρ hρ le_rfl le_rfl, add_zero],
    by simpa using isSelfAdjoint_traceClassCpow_ofReal ρ hρ 0⟩

/-- Left absorption of the support projection `traceClassCpow ρ hρ 0`. -/
@[simp]
theorem traceClassCpow_zero_comp (z : ℂ) :
    (traceClassCpow ρ hρ 0).comp (traceClassCpow ρ hρ z) = traceClassCpow ρ hρ z := by
  by_cases hz : 0 ≤ z.re
  · rw [← traceClassCpow_add ρ hρ le_rfl hz, zero_add]
  · simp [traceClassCpow_of_re_lt_zero ρ hρ (not_le.1 hz)]

/-- Right absorption of the support projection `traceClassCpow ρ hρ 0`. -/
@[simp]
theorem traceClassCpow_comp_zero (z : ℂ) :
    (traceClassCpow ρ hρ z).comp (traceClassCpow ρ hρ 0) = traceClassCpow ρ hρ z := by
  by_cases hz : 0 ≤ z.re
  · rw [← traceClassCpow_add ρ hρ hz le_rfl, add_zero]
  · simp [traceClassCpow_of_re_lt_zero ρ hρ (not_le.1 hz)]

private theorem mem_ker_toCLM_iff (ξ : H) :
    ξ ∈ LinearMap.ker ρ.toContinuousLinearMap.toLinearMap ↔
      ∀ i : traceClassEigenIndex ρ hρ,
        0 < traceClassEigenvalue ρ hρ i → (traceClassEigenbasis ρ hρ).repr ξ i = 0 := by
  let b := traceClassEigenbasis ρ hρ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← b.repr.map_eq_zero_iff, lp.ext_iff,
    funext_iff]
  refine ⟨fun h i hpos ↦ ?_, fun h i ↦ ?_⟩
  · have hi : ⟪b i, ρ.toContinuousLinearMap ξ⟫_ℂ = 0 := by simpa [b.repr_apply_apply] using h i
    rw [← inner_apply_symm ρ hρ, toContinuousLinearMap_apply_traceClassEigenbasis,
      inner_smul_left, Complex.conj_ofReal] at hi
    rw [b.repr_apply_apply]
    exact (mul_eq_zero.1 hi).resolve_left (Complex.ofReal_ne_zero.2 hpos.ne')
  · rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← inner_apply_symm ρ hρ,
      toContinuousLinearMap_apply_traceClassEigenbasis, inner_smul_left, Complex.conj_ofReal]
    rcases lt_or_eq_of_le (traceClassEigenvalue_nonneg ρ hρ i) with hpos | hzero
    · rw [← b.repr_apply_apply, h i hpos, mul_zero]
    · simp [← hzero]

private theorem mem_ortho_ker_iff (η : H) :
    η ∈ (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ ↔
      ∀ i : traceClassEigenIndex ρ hρ,
        traceClassEigenvalue ρ hρ i = 0 → (traceClassEigenbasis ρ hρ).repr η i = 0 := by
  let b := traceClassEigenbasis ρ hρ; rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hzero ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · rw [b.repr_apply_apply]; refine h (b i) ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      toContinuousLinearMap_apply_traceClassEigenbasis, hzero]; simp
  · rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
    have h0 (i : traceClassEigenIndex ρ hρ) : ⟪b.repr ξ i, b.repr η i⟫_ℂ = 0 := by
      rcases lt_or_eq_of_le (traceClassEigenvalue_nonneg ρ hρ i) with hpos | hzero
      · rw [(mem_ker_toCLM_iff ρ hρ ξ).1 hξ i hpos, inner_zero_left]
      · rw [h i hzero.symm, inner_zero_right]
    simp_rw [h0]; exact tsum_zero

/-- **Kernel invariance of bounded complex powers:** for `0 ≤ z.re`, `ker (ρ ^ z) = ker ρ`. -/
theorem ker_traceClassCpow_eq {z : ℂ} (hz : 0 ≤ z.re) :
    LinearMap.ker (traceClassCpow ρ hρ z).toLinearMap =
      LinearMap.ker ρ.toContinuousLinearMap.toLinearMap := by
  let b := traceClassEigenbasis ρ hρ; ext ξ
  rw [mem_ker_toCLM_iff ρ hρ, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← b.repr.map_eq_zero_iff, lp.ext_iff, funext_iff]
  refine ⟨fun h i hpos ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    rw [repr_traceClassCpow_apply ρ hρ hz, lp.coeFn_zero, Pi.zero_apply] at hi
    simp only [hpos, ↓reduceIte] at hi
    have hne : (traceClassEigenvalue ρ hρ i : ℂ) ^ z ≠ 0 := by
      rw [← norm_ne_zero_iff, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      exact (Real.rpow_pos_of_pos hpos z.re).ne'
    exact (mul_eq_zero.1 hi).resolve_left hne
  · rw [repr_traceClassCpow_apply ρ hρ hz, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hpos
    · rw [h i hpos, mul_zero]
    · simp

/-- **`traceClassCpow ρ hρ 0` is the orthogonal projection onto `(ker ρ)ᗮ`.** -/
theorem traceClassCpow_zero_eq_starProjection :
    traceClassCpow ρ hρ 0 =
      (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ.starProjection := by
  ext ξ; set P₀ := traceClassCpow ρ hρ 0
  have hmem : P₀ ξ ∈ (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ := by
    rw [mem_ortho_ker_iff ρ hρ]; intro i hzero
    rw [repr_traceClassCpow_apply ρ hρ le_rfl, hzero]; simp
  have hsub : ξ - P₀ ξ ∈ LinearMap.ker ρ.toContinuousLinearMap.toLinearMap := by
    rw [mem_ker_toCLM_iff ρ hρ]; intro i hpos
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_traceClassCpow_apply ρ hρ le_rfl]
    simp [hpos]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun η hη ↦
    (Submodule.mem_orthogonal _ _).1 hη _ hsub).symm

/-- For every `t : ℝ` and `ξ : H`, `‖ρ ^ (i t) ξ‖ = ‖ρ ^ 0 ξ‖`. -/
theorem norm_traceClassCpow_it_apply (t : ℝ) (ξ : H) :
    ‖traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ‖ = ‖traceClassCpow ρ hρ 0 ξ‖ := by
  let b := traceClassEigenbasis ρ hρ
  have hsq : ‖traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ‖ ^ 2 =
      ‖traceClassCpow ρ hρ 0 ξ‖ ^ 2 := by
    rw [← b.tsum_norm_sq_inner _, ← b.tsum_norm_sq_inner _]
    refine tsum_congr fun i ↦ ?_
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, repr_traceClassCpow_apply ρ hρ (by simp),
      repr_traceClassCpow_apply ρ hρ le_rfl, norm_mul, norm_mul]
    congr 2; split_ifs with hpos
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.cpow_zero, norm_one]; simp
    · rfl
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- `traceClassCpow ρ hρ 0` is contractive (`‖ρ ^ 0 ξ‖ ≤ ‖ξ‖`). -/
theorem norm_traceClassCpow_zero_apply_le (ξ : H) : ‖traceClassCpow ρ hρ 0 ξ‖ ≤ ‖ξ‖ := by
  rw [traceClassCpow_zero_eq_starProjection ρ hρ]
  exact Submodule.norm_starProjection_apply_le _ ξ

/-- For every `t : ℝ` and `ξ : H`, `‖ρ ^ (i t) ξ‖ ≤ ‖ξ‖`. -/
theorem norm_traceClassCpow_it_apply_le (t : ℝ) (ξ : H) :
    ‖traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ‖ ≤ ‖ξ‖ :=
  (norm_traceClassCpow_it_apply ρ hρ t ξ).trans_le (norm_traceClassCpow_zero_apply_le ρ hρ ξ)

/-- On `(ker ρ)ᗮ`, `traceClassCpow ρ hρ ((t : ℂ) * Complex.I)` preserves norms. -/
theorem norm_traceClassCpow_it_eq_of_mem_ortho_ker (t : ℝ) {ξ : H}
    (hξ : ξ ∈ (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ) :
    ‖traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ‖ = ‖ξ‖ := by
  rw [norm_traceClassCpow_it_apply, traceClassCpow_zero_eq_starProjection,
    Submodule.starProjection_eq_self_iff.2 hξ]

/-- Imaginary powers `ρ ^ (i t)` restrict to an isometry on `(ker ρ)ᗮ`. -/
theorem isometryOn_ortho_ker_traceClassCpow_it (t : ℝ) :
    Isometry (fun ξ : (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ ↦
      traceClassCpow ρ hρ ((t : ℂ) * Complex.I) (ξ : H)) :=
  AddMonoidHomClass.isometry_of_norm
    ((traceClassCpow ρ hρ ((t : ℂ) * Complex.I)).comp
      (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ.subtypeL)
    fun ξ ↦ norm_traceClassCpow_it_eq_of_mem_ortho_ker ρ hρ t ξ.2

/-- Imaginary powers `ρ ^ (i t)` leave `(ker ρ)ᗮ` invariant. -/
theorem traceClassCpow_it_mem_ortho_ker (t : ℝ) (ξ : H) :
    traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ ∈
      (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ := by
  rw [← Submodule.starProjection_eq_self_iff, ← traceClassCpow_zero_eq_starProjection]
  exact DFunLike.congr_fun (traceClassCpow_zero_comp ρ hρ _) ξ

include hρ in
/-- Unitary `LinearIsometryEquiv` induced by `ρ ^ (i t)` on `(ker ρ)ᗮ`. -/
def traceClassCpowItEquiv (t : ℝ) :
    (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ ≃ₗᵢ[ℂ]
      (LinearMap.ker ρ.toContinuousLinearMap.toLinearMap)ᗮ where
  toFun ξ := ⟨traceClassCpow ρ hρ ((t : ℂ) * Complex.I) ξ.1,
    traceClassCpow_it_mem_ortho_ker ρ hρ t ξ.1⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun ξ := ⟨traceClassCpow ρ hρ (((-t : ℝ) : ℂ) * Complex.I) ξ.1,
    traceClassCpow_it_mem_ortho_ker ρ hρ (-t) ξ.1⟩
  left_inv ξ := by
    ext; have h := DFunLike.congr_fun (traceClassCpow_add ρ hρ (z₁ := ((-t : ℝ) : ℂ) * Complex.I)
      (z₂ := (t : ℂ) * Complex.I) (by simp) (by simp)) ξ.1
    rw [show ((-t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 by push_cast; ring,
      traceClassCpow_zero_eq_starProjection, Submodule.starProjection_eq_self_iff.2 ξ.2] at h
    exact h.symm
  right_inv ξ := by
    ext; have h := DFunLike.congr_fun (traceClassCpow_add ρ hρ (z₁ := (t : ℂ) * Complex.I)
      (z₂ := ((-t : ℝ) : ℂ) * Complex.I) (by simp) (by simp)) ξ.1
    rw [show (t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      traceClassCpow_zero_eq_starProjection, Submodule.starProjection_eq_self_iff.2 ξ.2] at h
    exact h.symm
  norm_map' ξ := norm_traceClassCpow_it_eq_of_mem_ortho_ker ρ hρ t ξ.2

/-- **Operator-norm bound for complex powers:** `‖traceClassCpow ρ hρ z‖ ≤ ‖ρ‖ ^ z.re` for
`0 ≤ z.re` (holding uniformly including at `z.re = 0`, where `(0 : ℝ) ^ (0 : ℝ) = 1`). -/
theorem norm_traceClassCpow_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖traceClassCpow ρ hρ z‖ ≤ ‖ρ‖ ^ z.re := by
  simp only [traceClassCpow, hz, ↓reduceDIte]
  exact norm_hilbertDiagonalCLM_le (traceClassEigenbasis ρ hρ) (cpowDiagSeq ρ hρ z hz)
    (Real.rpow_nonneg (norm_nonneg ρ) z.re) fun i ↦
      norm_cpowCoeff_le (traceClassEigenvalue_le_norm ρ hρ i) (norm_nonneg ρ) hz

/-- Sharper operator-norm bound `‖traceClassCpow ρ hρ z‖ ≤ ‖ρ.toContinuousLinearMap‖ ^ z.re`. -/
theorem norm_traceClassCpow_le_opNorm_rpow {z : ℂ} (hz : 0 ≤ z.re) :
    ‖traceClassCpow ρ hρ z‖ ≤ ‖ρ.toContinuousLinearMap‖ ^ z.re := by
  simp only [traceClassCpow, hz, ↓reduceDIte]
  exact norm_hilbertDiagonalCLM_le (traceClassEigenbasis ρ hρ) (cpowDiagSeq ρ hρ z hz)
    (Real.rpow_nonneg (norm_nonneg _) z.re) fun i ↦
      norm_cpowCoeff_le (traceClassEigenvalue_le_opNorm ρ hρ i) (norm_nonneg _) hz

/-- On the imaginary axis `z.re = 0`, `‖traceClassCpow ρ hρ z‖ ≤ 1`. -/
theorem norm_traceClassCpow_le_one_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    ‖traceClassCpow ρ hρ z‖ ≤ 1 := by
  simpa [hz] using norm_traceClassCpow_le ρ hρ (le_of_eq hz.symm)

/-! ### 5. Schatten `p`-class membership and exact gauge identity -/

/-- **Exact Schatten `p`-gauge of `ρ ^ (1 / p + i t)`.**
For every `p ≥ 1` and `t : ℝ`, `‖ρ ^ (1 / p + i t)‖_p = ‖ρ‖_1 ^ (1 / p)`. -/
theorem gauge_schatten_traceClassCpow {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
        (traceClassCpow ρ hρ (((1 / p : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (ENNReal.ofReal ‖ρ‖) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set z : ℂ := ((1 / p : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hz_re : z.re = 1 / p := by simp [z]
  have hz_pos : 0 < z.re := hz_re ▸ one_div_pos.2 hp_pos
  set S := traceClassCpow ρ hρ z; let b := traceClassEigenbasis ρ hρ
  set lam := traceClassEigenvalue ρ hρ
  have hpair : Pairwise fun i j : traceClassEigenIndex ρ hρ ↦ ⟪S (b i), S (b j)⟫_ℂ = 0 := by
    intro i j hij
    rw [traceClassCpow_apply_eigenbasis ρ hρ hz_pos.le,
      traceClassCpow_apply_eigenbasis ρ hρ hz_pos.le, inner_smul_left, inner_smul_right,
      b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm_i (i : traceClassEigenIndex ρ hρ) : ‖S (b i)‖ = lam i ^ (1 / p) := by
    rw [traceClassCpow_apply_eigenbasis ρ hρ hz_pos.le, norm_smul, b.orthonormal.1 i, mul_one]
    split_ifs with hpos
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hz_re]
    · rw [show lam i = 0 from le_antisymm (not_lt.1 hpos) (traceClassEigenvalue_nonneg ρ hρ i),
        norm_zero, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
  have htend : Tendsto (fun i ↦ ‖S (b i)‖) cofinite (𝓝 0) := by
    simp_rw [hnorm_i]
    have hlim := (Real.continuousAt_rpow_const 0 (1 / p)
      (Or.inr (one_div_nonneg.2 hp_pos.le))).tendsto.comp
        (tendsto_traceClassEigenvalue_cofinite ρ hρ)
    rwa [Real.zero_rpow (one_div_ne_zero hp_pos.ne')] at hlim
  have hsing (n : ℕ) : (S.singularValue n : ℝ≥0∞) =
      ENNReal.ofReal (TauCeti.decreasingRearrangement (fun i ↦ ‖S (b i)‖) n) := by
    rw [← ENNReal.ofReal_coe_nnreal, b.singularValue_eq_decreasingRearrangement hpair n]
  rw [TauCeti.OperatorIdealFamily.gauge_schatten]; simp_rw [hsing]
  rw [TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _) htend hp_pos]
  have hterm (i : traceClassEigenIndex ρ hρ) :
      ENNReal.ofReal ‖S (b i)‖ ^ p = ENNReal.ofReal (lam i) := by
    have hlam0 := traceClassEigenvalue_nonneg ρ hρ i
    rw [hnorm_i, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hlam0 _) hp_pos.le,
      ← Real.rpow_mul hlam0, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (traceClassEigenvalue_nonneg ρ hρ)
    (summable_traceClassEigenvalue ρ hρ), tsum_traceClassEigenvalue ρ hρ]

/-- **Schatten `p`-class membership of `ρ ^ (1 / p + i t)`** for `p ≥ 1` and `t : ℝ`. -/
theorem traceClassCpow_mem_schatten {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    traceClassCpow ρ hρ (((1 / p : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    gauge_schatten_traceClassCpow ρ hρ hp t]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (zero_le_one.trans hp))
    ENNReal.ofReal_ne_top

/-- **Hilbert–Schmidt membership of `ρ ^ (1 / 2)`.** -/
theorem traceClassCpow_half_mem_hilbertSchmidt :
    traceClassCpow ρ hρ (1 / 2 : ℂ) ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
  rw [← TauCeti.OperatorIdealFamily.schatten_two]
  simpa using traceClassCpow_mem_schatten ρ hρ one_le_two 0

/-- `traceClassCpow ρ hρ (1 / 2 + i t)` satisfies `ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem isHilbertSchmidt_traceClassCpow_half_add_it (t : ℝ) :
    (traceClassCpow ρ hρ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).IsHilbertSchmidt := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    ← TauCeti.OperatorIdealFamily.schatten_two]
  simpa using traceClassCpow_mem_schatten ρ hρ one_le_two t

/-- `traceClassCpow ρ hρ (1 / 2)` satisfies `ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem isHilbertSchmidt_traceClassCpow_half :
    (traceClassCpow ρ hρ (1 / 2 : ℂ)).IsHilbertSchmidt := by
  simpa using isHilbertSchmidt_traceClassCpow_half_add_it ρ hρ 0

/-- **Hilbert–Schmidt norm identity:** `‖ρ ^ (1 / 2 + i t)‖_HS ^ 2 = ‖ρ‖`. -/
theorem hilbertSchmidtNorm_sq_traceClassCpow_half_add_it (t : ℝ) :
    (traceClassCpow ρ hρ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).hilbertSchmidtNorm ^ 2 = ‖ρ‖ := by
  have hgauge : (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge
      (traceClassCpow ρ hρ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        (ENNReal.ofReal ‖ρ‖) ^ (1 / 2 : ℝ) := by
    rw [← TauCeti.OperatorIdealFamily.schatten_two]
    simpa using gauge_schatten_traceClassCpow ρ hρ one_le_two t
  rw [← TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt, hgauge,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg ρ),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ρ)]
  norm_num

/-- **Hilbert–Schmidt norm identity for `ρ ^ (1 / 2)`:** `‖ρ ^ (1 / 2)‖_HS ^ 2 = ‖ρ‖`. -/
theorem hilbertSchmidtNorm_sq_traceClassCpow_half :
    (traceClassCpow ρ hρ (1 / 2 : ℂ)).hilbertSchmidtNorm ^ 2 = ‖ρ‖ := by
  simpa using hilbertSchmidtNorm_sq_traceClassCpow_half_add_it ρ hρ 0

/-- **Schatten `4`-class membership of `ρ ^ (1 / 4 + i t)`.** -/
theorem traceClassCpow_quarter_add_it_mem_schatten_four (t : ℝ)
    (hp4 : (1 : ℝ) ≤ 4 := by norm_num) :
    traceClassCpow ρ hρ ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ 4 hp4).operatorGauge H H).finiteSubmodule := by
  simpa using traceClassCpow_mem_schatten ρ hρ hp4 t

/-- Exact Schatten `4`-gauge of `ρ ^ (1 / 4 + i t)`. -/
theorem gauge_schatten_four_traceClassCpow_quarter_add_it (t : ℝ)
    (hp4 : (1 : ℝ) ≤ 4 := by norm_num) :
    (TauCeti.OperatorIdealFamily.schatten ℂ 4 hp4).gauge
        (traceClassCpow ρ hρ ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) =
      (ENNReal.ofReal ‖ρ‖) ^ (1 / 4 : ℝ) := by
  simpa using gauge_schatten_traceClassCpow ρ hρ hp4 t

/-! ### 6. Basis independence and Borel / `C*` functional calculus agreement -/

/-- **Eigenbasis independence of `traceClassCpow`.**
For any eigenbasis `(b', lam')` of `ρ` and `0 ≤ z.re`, `traceClassCpow ρ hρ z ξ` is the
unconditional orthogonal sum of `(if 0 < lam' j then (lam' j : ℂ) ^ z else 0) • ⟪b' j, ξ⟫ b' j`.
-/
theorem traceClassCpow_indep {ι : Type*} (b' : HilbertBasis ι ℂ H) (lam' : ι → ℝ)
    (hb' : ∀ j : ι, ρ.toContinuousLinearMap (b' j) = (lam' j : ℂ) • b' j)
    {z : ℂ} (hz : 0 ≤ z.re) (ξ : H) :
    HasSum (fun j : ι ↦ (if 0 < lam' j then (lam' j : ℂ) ^ z else 0) • ⟪b' j, ξ⟫_ℂ • b' j)
      (traceClassCpow ρ hρ z ξ) := by
  simpa [b'.repr_apply_apply] using
    (traceClassCpow ρ hρ z).hasSum_smul_repr_of_apply_eq_smul b'
      (fun j ↦ if 0 < lam' j then (lam' j : ℂ) ^ z else 0)
      (fun j ↦ traceClassCpow_apply_eigenvector ρ hρ hz (hb' j)) ξ

/-- Bounded Borel symbol `x ↦ if 0 < x.re then (x.re : ℂ) ^ z else 0` on `spectrum ℂ ρ`. -/
def cpowBorelSymbol (z : ℂ) (hz : 0 ≤ z.re) :
    TauCeti.BoundedBorelFunction (spectrum ℂ ρ.toContinuousLinearMap) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ ρ.toContinuousLinearMap ↦ cpowCoeff (x : ℂ).re z)
    (Measurable.ite
      (measurableSet_lt measurable_const
        (Complex.continuous_re.measurable.comp measurable_subtype_coe))
      ((Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp measurable_subtype_coe)).pow_const z)
      measurable_const)
    ⟨‖ρ.toContinuousLinearMap‖ ^ z.re, Real.rpow_nonneg (norm_nonneg _) z.re, fun x ↦ by
      have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
      have hre : (x : ℂ).re ≤ ‖ρ.toContinuousLinearMap‖ :=
        (Complex.re_le_norm (x : ℂ)).trans ((spectrum.norm_le_norm_mul_of_mem x.2).trans
          ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _)))
      exact norm_cpowCoeff_le hre (norm_nonneg _) hz⟩

/-- Pointwise evaluation of `cpowBorelSymbol`. -/
@[simp]
theorem cpowBorelSymbol_apply (z : ℂ) (hz : 0 ≤ z.re)
    (x : spectrum ℂ ρ.toContinuousLinearMap) :
    cpowBorelSymbol ρ z hz x = if 0 < (x : ℂ).re then ((x : ℂ).re : ℂ) ^ z else 0 := by
  simp [cpowBorelSymbol, TauCeti.BoundedBorelFunction.ofFunction_apply, cpowCoeff]

/-- **Agreement of `traceClassCpow` with the normal-operator Borel functional calculus.** -/
theorem traceClassCpow_eq_borelCalculus {z : ℂ} (hz : 0 ≤ z.re) :
    traceClassCpow ρ hρ z =
      have _ : IsStarNormal ρ.toContinuousLinearMap :=
        (isTraceClassPositive_iff.mp hρ).isSelfAdjoint.isStarNormal
      ρ.toContinuousLinearMap.borelCalculus (cpowBorelSymbol ρ z hz) := by
  let _ : IsStarNormal ρ.toContinuousLinearMap :=
    (isTraceClassPositive_iff.mp hρ).isSelfAdjoint.isStarNormal
  let b := traceClassEigenbasis ρ hρ
  refine b.ext_inner_apply b fun i j ↦ ?_
  have h1 := borelCalculus_apply_of_unit_eigenvector (cpowBorelSymbol ρ z hz)
    (b.orthonormal.1 j) (toContinuousLinearMap_apply_traceClassEigenbasis ρ hρ j)
  rw [h1, traceClassCpow_apply_eigenbasis ρ hρ hz, cpowBorelSymbol_apply, Complex.ofReal_re]

/-- **Agreement of `traceClassCpow` with the `C*`-algebra continuous functional calculus.** -/
theorem traceClassCpow_ofReal_eq_rpow {r : ℝ} (hr : 0 < r) :
    traceClassCpow ρ hρ (r : ℂ) = ρ.toContinuousLinearMap ^ r := by
  set T := ρ.toContinuousLinearMap
  have hT_nn : 0 ≤ T := isTraceClassPositive_iff_nonneg.mp hρ
  have hT_sa : IsSelfAdjoint T := (isTraceClassPositive_iff.mp hρ).isSelfAdjoint
  let _ : IsStarNormal T := hT_sa.isStarNormal
  let g : ℂ → ℂ := fun w ↦ (((max w.re 0) ^ r : ℝ) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    ((Complex.continuous_re.max continuous_const).rpow_const fun _ ↦ Or.inr hr.le)
  have hcfc_eq : T ^ r = cfc g T := by
    rw [CFC.rpow_eq_cfc_real hT_nn, cfc_real_eq_complex (fun x : ℝ ↦ x ^ r) hT_sa]
    refine cfc_congr fun w hw ↦ ?_
    rw [← SpectrumRestricts.algebraMap_image hT_sa.spectrumRestricts] at hw
    rcases hw with ⟨u, hu, rfl⟩
    simp [g, max_eq_left (spectrum_nonneg_of_nonneg hT_nn hu)]
  rw [hcfc_eq, ← T.borelCalculus_ofContinuousMap_domRestrict g hg_cont.continuousOn]
  let b := traceClassEigenbasis ρ hρ
  refine b.ext_inner_apply b fun i j ↦ ?_
  have h1 := borelCalculus_apply_of_unit_eigenvector
    (TauCeti.BoundedBorelFunction.ofContinuousMap
      ⟨(spectrum ℂ T).domRestrict g, hg_cont.continuousOn.domRestrict⟩)
    (b.orthonormal.1 j) (toContinuousLinearMap_apply_traceClassEigenbasis ρ hρ j)
  rw [h1, traceClassCpow_apply_eigenbasis ρ hρ (by simpa using hr.le)]
  congr 2
  simp only [TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
    Set.domRestrict_apply, g, Complex.ofReal_re, max_eq_left (traceClassEigenvalue_nonneg ρ hρ j)]
  split_ifs with hpos
  · exact (Complex.ofReal_cpow hpos.le r).symm
  · rw [le_antisymm (not_lt.1 hpos) (traceClassEigenvalue_nonneg ρ hρ j),
      Real.zero_rpow hr.ne', Complex.ofReal_zero]

/-! ### 7. Right half-plane holomorphy and strong continuity -/

private def cpowDerivDiagSeq (z₀ : ℂ) (hz₀ : 0 < z₀.re) : ℓ^∞(traceClassEigenIndex ρ hρ, ℂ) :=
  ⟨fun i ↦ if 0 < traceClassEigenvalue ρ hρ i then
      (Real.log (traceClassEigenvalue ρ hρ i) : ℂ) * (traceClassEigenvalue ρ hρ i : ℂ) ^ z₀
    else 0,
    memℓp_infty ⟨max (1 / z₀.re) (Real.log (max 1 ‖ρ‖) * (max 1 ‖ρ‖) ^ z₀.re), by
      rintro _ ⟨i, rfl⟩
      dsimp only; set lam := traceClassEigenvalue ρ hρ i; set M₁ := max 1 ‖ρ‖
      have hlamM₁ : lam ≤ M₁ := (traceClassEigenvalue_le_norm ρ hρ i).trans (le_max_right 1 ‖ρ‖)
      split_ifs with hpos
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        rcases lt_or_ge lam 1 with hlt1 | hge1
        · exact (abs_log_mul_rpow_le hpos hlt1 hz₀).trans (le_max_left _ _)
        · have hlog : |Real.log lam| ≤ Real.log M₁ := by
            rw [abs_of_nonneg (Real.log_nonneg hge1)]; exact Real.log_le_log hpos hlamM₁
          exact (mul_le_mul hlog (Real.rpow_le_rpow hpos.le hlamM₁ hz₀.le)
            (Real.rpow_nonneg hpos.le _) (Real.log_nonneg (le_max_left 1 ‖ρ‖))).trans
            (le_max_right _ _)
      · rw [norm_zero]; exact le_trans (div_nonneg zero_le_one hz₀.le) (le_max_left _ _)⟩⟩

/-- Complex Fréchet differentiability of `traceClassCpow ρ hρ` at any `z₀` with `0 < z₀.re`. -/
theorem differentiableAt_traceClassCpow {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ (traceClassCpow ρ hρ) z₀ := by
  let b := traceClassEigenbasis ρ hρ
  set D : H →L[ℂ] H := hilbertDiagonalCLM b (cpowDerivDiagSeq ρ hρ z₀ hz₀)
  refine HasDerivAt.differentiableAt (f' := D) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun w : ℂ ↦ ‖w‖ ^ 2) ?_ ?_
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3 * max ((4 / z₀.re) ^ 2)
      ((max 1 ‖ρ‖) ^ z₀.re * (Real.log (max 1 ‖ρ‖)) ^ 2 * (max 1 ‖ρ‖) ^ (z₀.re / 2)), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hz₀)] with w hw
    have hw_le : ‖w‖ ≤ z₀.re / 2 := (mem_ball_zero_iff.1 hw).le
    have hzw : 0 ≤ (z₀ + w).re := by
      have hre : -‖w‖ ≤ w.re := neg_le.2 ((Complex.re_le_norm (-w)).trans_eq (norm_neg w))
      rw [Complex.add_re]; linarith
    have heq : traceClassCpow ρ hρ (z₀ + w) - traceClassCpow ρ hρ z₀ - w • D =
        hilbertDiagonalCLM b (cpowDiagSeq ρ hρ (z₀ + w) hzw - cpowDiagSeq ρ hρ z₀ hz₀.le -
          w • cpowDerivDiagSeq ρ hρ z₀ hz₀) := by
      ext ξ; apply b.repr.injective; ext i
      dsimp only [D, b]
      simp only [sub_apply, smul_apply, map_sub, map_smul,
        lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        repr_hilbertDiagonalCLM]
      rw [repr_traceClassCpow_apply ρ hρ hzw, repr_traceClassCpow_apply ρ hρ hz₀.le]
      simp only [cpowDiagSeq, cpowDerivDiagSeq, cpowCoeff]
      ring
    rw [heq, Real.norm_of_nonneg (sq_nonneg ‖w‖)]
    exact norm_hilbertDiagonalCLM_le b _ (by positivity) fun i ↦
      norm_cpowCoeff_taylor_rem_le (traceClassEigenvalue_le_norm ρ hρ i) hz₀ hw_le
  · rw [Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg ‖w‖), sq]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hw).le (norm_nonneg w)

/-- **Operator-norm holomorphy of `z ↦ traceClassCpow ρ hρ z` on `{z : ℂ | 0 < z.re}`.** -/
theorem differentiableOn_traceClassCpow :
    DifferentiableOn ℂ (traceClassCpow ρ hρ) {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (differentiableAt_traceClassCpow ρ hρ hz).differentiableWithinAt

/-- Operator-norm continuity of `traceClassCpow ρ hρ` on `{z : ℂ | 0 < z.re}`. -/
theorem continuousOn_traceClassCpow_re_pos :
    ContinuousOn (traceClassCpow ρ hρ) {z : ℂ | 0 < z.re} :=
  (differentiableOn_traceClassCpow ρ hρ).continuousOn

/-- **Strong operator continuity of `z ↦ traceClassCpow ρ hρ z ξ` on `{z : ℂ | 0 ≤ z.re}`.** -/
theorem continuousOn_traceClassCpow_apply (ξ : H) :
    ContinuousOn (fun z : ℂ ↦ traceClassCpow ρ hρ z ξ) {z : ℂ | 0 ≤ z.re} := by
  classical
  let b := traceClassEigenbasis ρ hρ; set lam := traceClassEigenvalue ρ hρ
  intro z₀ hz₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set M₁ : ℝ := max 1 ‖ρ‖; set B : ℝ := M₁ ^ (‖z₀‖ + 1)
  let U : Set ℂ := {z : ℂ | 0 ≤ z.re} ∩ Metric.ball z₀ 1
  have hU_mem : U ∈ 𝓝[{z : ℂ | 0 ≤ z.re}] z₀ :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one))
  let F : ℂ → traceClassEigenIndex ρ hρ → ℝ := fun z i ↦
    if z ∈ U then ‖(cpowCoeff (lam i) z - cpowCoeff (lam i) z₀) * ⟪b i, ξ⟫_ℂ‖ ^ 2 else 0
  have hdom (z : ℂ) (i : traceClassEigenIndex ρ hρ) :
      ‖F z i‖ ≤ (2 * B) ^ 2 * ‖⟪b i, ξ⟫_ℂ‖ ^ 2 := by
    dsimp only [F]; split_ifs with hzU
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]; gcongr
      have hbound {w : ℂ} (hw_re : 0 ≤ w.re) (hw_le : w.re ≤ ‖z₀‖ + 1) :
          ‖cpowCoeff (lam i) w‖ ≤ B :=
        (norm_cpowCoeff_le ((traceClassEigenvalue_le_norm ρ hρ i).trans (le_max_right 1 ‖ρ‖))
          (zero_le_one.trans (le_max_left 1 ‖ρ‖)) hw_re).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ‖ρ‖) hw_le)
      have hz_le : z.re ≤ ‖z₀‖ + 1 := by
        have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hzU.2
        linarith [Complex.re_le_norm z, norm_le_norm_add_norm_sub' z z₀]
      calc ‖cpowCoeff (lam i) z - cpowCoeff (lam i) z₀‖
          ≤ ‖cpowCoeff (lam i) z‖ + ‖cpowCoeff (lam i) z₀‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound hzU.1 hz_le)
            (hbound hz₀ ((Complex.re_le_norm z₀).trans (by linarith)))
        _ = 2 * B := by ring
    · rw [norm_zero]; positivity
  have hterm_tend (i : traceClassEigenIndex ρ hρ) :
      Tendsto (fun z ↦ F z i) (𝓝[{z : ℂ | 0 ≤ z.re}] z₀) (𝓝 0) := by
    have hcont_i : Continuous fun z : ℂ ↦
        ‖(cpowCoeff (lam i) z - cpowCoeff (lam i) z₀) * ⟪b i, ξ⟫_ℂ‖ ^ 2 := by
      dsimp only [cpowCoeff]; split_ifs with hpos
      · exact (((continuous_const_cpow'
          (Complex.ofReal_ne_zero.2 hpos.ne')).sub continuous_const).mul
            continuous_const).norm.pow 2
      · simpa using continuous_const
    have ht1 : Tendsto (fun z ↦ ‖(cpowCoeff (lam i) z - cpowCoeff (lam i) z₀) * ⟪b i, ξ⟫_ℂ‖ ^ 2)
        (𝓝[{z : ℂ | 0 ≤ z.re}] z₀) (𝓝 0) := by
      simpa using (hcont_i.tendsto z₀).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 ≤ z.re}))
    refine ht1.congr' ?_
    filter_upwards [hU_mem] with z hzU; simp [F, hzU]
  have hsq_tend : Tendsto (fun z ↦ ∑' i, F z i) (𝓝[{z : ℂ | 0 ≤ z.re}] z₀) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence
      ((b.summable_norm_sq_inner ξ).mul_left ((2 * B) ^ 2)) hterm_tend
      (Filter.Eventually.of_forall hdom)
  have hsq_congr : (fun z ↦ ∑' i, F z i) =ᶠ[𝓝[{z : ℂ | 0 ≤ z.re}] z₀]
      fun z ↦ ‖traceClassCpow ρ hρ z ξ - traceClassCpow ρ hρ z₀ ξ‖ ^ 2 := by
    filter_upwards [hU_mem] with z hzU
    rw [← b.tsum_norm_sq_inner _]; refine tsum_congr fun i ↦ ?_
    have hinner : ⟪b i, traceClassCpow ρ hρ z ξ - traceClassCpow ρ hρ z₀ ξ⟫_ℂ =
        (cpowCoeff (lam i) z - cpowCoeff (lam i) z₀) * ⟪b i, ξ⟫_ℂ := by
      rw [← b.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        repr_traceClassCpow_apply ρ hρ hzU.1, repr_traceClassCpow_apply ρ hρ hz₀,
        b.repr_apply_apply, ← sub_mul]; rfl
    rw [hinner]; simp [F, hzU]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (hsq_tend.congr' hsq_congr)

/-- Weak operator continuity of `z ↦ ⟪η, traceClassCpow ρ hρ z ξ⟫_ℂ` on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_inner_traceClassCpow (η ξ : H) :
    ContinuousOn (fun z : ℂ ↦ ⟪η, traceClassCpow ρ hρ z ξ⟫_ℂ) {z : ℂ | 0 ≤ z.re} :=
  (continuous_const.inner continuous_id).comp_continuousOn
    (continuousOn_traceClassCpow_apply ρ hρ ξ)

/-! ### 8. Unbounded complex powers `traceClassUnboundedCpow` -/

private theorem norm_sq_unboundedTerm (z : ℂ) (ξ : H) (i : traceClassEigenIndex ρ hρ) :
    ‖if 0 < traceClassEigenvalue ρ hρ i then
        (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ
      else 0‖ ^ 2 =
      if 0 < traceClassEigenvalue ρ hρ i then
        traceClassEigenvalue ρ hρ i ^ (2 * z.re) * ‖⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ‖ ^ 2
      else 0 := by
  split_ifs with hpos
  · rw [norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 2; ring
  · simp

private theorem memℓp_two_unboundedCoeff_iff (z : ℂ) (ξ : H) :
    Memℓp (fun i : traceClassEigenIndex ρ hρ ↦
        if 0 < traceClassEigenvalue ρ hρ i then
          (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ
        else 0) 2 ↔
      Summable fun i : traceClassEigenIndex ρ hρ ↦
        if 0 < traceClassEigenvalue ρ hρ i then
          traceClassEigenvalue ρ hρ i ^ (2 * z.re) * ‖⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ‖ ^ 2
        else 0 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_unboundedTerm]

include hρ in
private def unboundedDomainSubmodule (z : ℂ) : Submodule ℂ H where
  carrier := {ξ : H | Summable fun i : traceClassEigenIndex ρ hρ ↦
    if 0 < traceClassEigenvalue ρ hρ i then
      traceClassEigenvalue ρ hρ i ^ (2 * z.re) * ‖⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ‖ ^ 2
    else 0}
  zero_mem' := by simp
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    rw [mem_ofPred_eq, ← memℓp_two_unboundedCoeff_iff] at h₁ h₂ ⊢
    refine (congr_arg (Memℓp · 2) (funext fun i ↦ ?_)).mp (h₁.add h₂)
    dsimp only [Pi.add_apply]; split_ifs
    · rw [inner_add_right, mul_add]
    · simp
  smul_mem' c {ξ} hξ := by
    rw [mem_ofPred_eq, ← memℓp_two_unboundedCoeff_iff] at hξ ⊢
    refine (congr_arg (Memℓp · 2) (funext fun i ↦ ?_)).mp (hξ.const_smul c)
    dsimp only [Pi.smul_apply]; split_ifs
    · rw [inner_smul_right, smul_eq_mul, mul_left_comm]
    · simp

private def unboundedCoordLp (z : ℂ) (ξ : unboundedDomainSubmodule ρ hρ z) :
    ℓ^2(traceClassEigenIndex ρ hρ, ℂ) :=
  ⟨fun i ↦ if 0 < traceClassEigenvalue ρ hρ i then
      (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ else 0,
    (memℓp_two_unboundedCoeff_iff ρ hρ z ξ.1).2 ξ.2⟩

private theorem tsum_unbounded_eq_repr_symm (z : ℂ) (ξ : unboundedDomainSubmodule ρ hρ z) :
    (∑' i : traceClassEigenIndex ρ hρ,
        (if 0 < traceClassEigenvalue ρ hρ i then
          (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ
        else 0) • traceClassEigenbasis ρ hρ i) =
      (traceClassEigenbasis ρ hρ).repr.symm (unboundedCoordLp ρ hρ z ξ) := by
  have hs : HasSum (fun i ↦ unboundedCoordLp ρ hρ z ξ i • traceClassEigenbasis ρ hρ i)
      ((traceClassEigenbasis ρ hρ).repr.symm (unboundedCoordLp ρ hρ z ξ)) := by
    simpa [(traceClassEigenbasis ρ hρ).repr.apply_symm_apply] using
      (traceClassEigenbasis ρ hρ).hasSum_repr
        ((traceClassEigenbasis ρ hρ).repr.symm (unboundedCoordLp ρ hρ z ξ))
  exact hs.tsum_eq

include hρ in
/-- **Unbounded complex power `ρ ^ z : H →ₗ.[ℂ] H` of a positive trace-class operator.**
Its domain is `{ξ | Summable fun i ↦ if 0 < lam i then lam i ^ (2 * z.re) * ‖⟪b i, ξ⟫‖^2 else 0}`
with action `∑' i, (if 0 < lam i then (lam i : ℂ) ^ z * ⟪b i, ξ⟫_ℂ else 0) • b i`. -/
def traceClassUnboundedCpow (z : ℂ) : H →ₗ.[ℂ] H where
  domain := unboundedDomainSubmodule ρ hρ z
  toFun := {
    toFun ξ := ∑' i : traceClassEigenIndex ρ hρ,
      (if 0 < traceClassEigenvalue ρ hρ i then
        (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ
      else 0) • traceClassEigenbasis ρ hρ i
    map_add' ξ₁ ξ₂ := by
      simp only [tsum_unbounded_eq_repr_symm]; rw [← map_add]; congr 1; ext i
      change unboundedCoordLp ρ hρ z (ξ₁ + ξ₂) i =
        unboundedCoordLp ρ hρ z ξ₁ i + unboundedCoordLp ρ hρ z ξ₂ i
      dsimp only [unboundedCoordLp]; split_ifs
      · rw [Submodule.coe_add, inner_add_right, mul_add]
      · simp
    map_smul' a ξ := by
      simp only [tsum_unbounded_eq_repr_symm, RingHom.id_apply]; rw [← map_smul]; congr 1; ext i
      change unboundedCoordLp ρ hρ z (a • ξ) i = a * unboundedCoordLp ρ hρ z ξ i
      dsimp only [unboundedCoordLp]; split_ifs
      · rw [Submodule.coe_smul_of_tower, inner_smul_right, mul_left_comm]
      · simp
  }

/-- Explicit domain membership characterization of `traceClassUnboundedCpow`. -/
@[grind =]
theorem mem_traceClassUnboundedCpow_domain_iff (z : ℂ) (ξ : H) :
    ξ ∈ (traceClassUnboundedCpow ρ hρ z).domain ↔
      Summable fun i : traceClassEigenIndex ρ hρ ↦
        if 0 < traceClassEigenvalue ρ hρ i then
          traceClassEigenvalue ρ hρ i ^ (2 * z.re) * ‖⟪traceClassEigenbasis ρ hρ i, ξ⟫_ℂ‖ ^ 2
        else 0 := Iff.rfl

/-- Explicit orthogonal-series action of `traceClassUnboundedCpow`. -/
theorem traceClassUnboundedCpow_apply (z : ℂ) (ξ : (traceClassUnboundedCpow ρ hρ z).domain) :
    traceClassUnboundedCpow ρ hρ z ξ =
      ∑' i : traceClassEigenIndex ρ hρ,
        (if 0 < traceClassEigenvalue ρ hρ i then
          (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ
        else 0) • traceClassEigenbasis ρ hρ i := (rfl)

/-- Coordinate formula for `traceClassUnboundedCpow ρ hρ z ξ` in `traceClassEigenbasis ρ hρ`. -/
theorem repr_traceClassUnboundedCpow_apply (z : ℂ) (ξ : (traceClassUnboundedCpow ρ hρ z).domain)
    (i : traceClassEigenIndex ρ hρ) :
    (traceClassEigenbasis ρ hρ).repr (traceClassUnboundedCpow ρ hρ z ξ) i =
      if 0 < traceClassEigenvalue ρ hρ i then
        (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ
      else 0 := by
  have htsum : traceClassUnboundedCpow ρ hρ z ξ =
      (traceClassEigenbasis ρ hρ).repr.symm (unboundedCoordLp ρ hρ z ξ) :=
    tsum_unbounded_eq_repr_symm ρ hρ z ξ
  rw [htsum, (traceClassEigenbasis ρ hρ).repr.apply_symm_apply]; rfl

/-- Unconditional convergence (`HasSum`) of the defining series of `traceClassUnboundedCpow`. -/
theorem hasSum_traceClassUnboundedCpow_apply (z : ℂ)
    (ξ : (traceClassUnboundedCpow ρ hρ z).domain) :
    HasSum (fun i : traceClassEigenIndex ρ hρ ↦
        (if 0 < traceClassEigenvalue ρ hρ i then
          (traceClassEigenvalue ρ hρ i : ℂ) ^ z * ⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ
        else 0) • traceClassEigenbasis ρ hρ i)
      (traceClassUnboundedCpow ρ hρ z ξ) := by
  have h := (traceClassEigenbasis ρ hρ).hasSum_repr (traceClassUnboundedCpow ρ hρ z ξ)
  simp_rw [repr_traceClassUnboundedCpow_apply] at h; exact h

/-- Parseval norm-squared identity for `traceClassUnboundedCpow`. -/
theorem norm_sq_traceClassUnboundedCpow_apply (z : ℂ)
    (ξ : (traceClassUnboundedCpow ρ hρ z).domain) :
    ‖traceClassUnboundedCpow ρ hρ z ξ‖ ^ 2 =
      ∑' i : traceClassEigenIndex ρ hρ,
        if 0 < traceClassEigenvalue ρ hρ i then
          traceClassEigenvalue ρ hρ i ^ (2 * z.re) *
            ‖⟪traceClassEigenbasis ρ hρ i, (ξ : H)⟫_ℂ‖ ^ 2
        else 0 := by
  let b := traceClassEigenbasis ρ hρ
  rw [← b.tsum_norm_sq_inner _]; refine tsum_congr fun i ↦ ?_
  rw [← b.repr_apply_apply, repr_traceClassUnboundedCpow_apply, norm_sq_unboundedTerm]

/-- Every eigenbasis vector lies in the domain of `traceClassUnboundedCpow ρ hρ z`. -/
theorem eigenbasis_mem_traceClassUnboundedCpow_domain (z : ℂ) (i : traceClassEigenIndex ρ hρ) :
    traceClassEigenbasis ρ hρ i ∈ (traceClassUnboundedCpow ρ hρ z).domain := by
  classical
  let b := traceClassEigenbasis ρ hρ; rw [mem_traceClassUnboundedCpow_domain_iff]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  rw [b.orthonormal.2 (by simpa using hj)]; simp

/-- The domain of `traceClassUnboundedCpow ρ hρ z` is dense in `H` for every `z : ℂ`. -/
theorem dense_traceClassUnboundedCpow_domain (z : ℂ) :
    Dense ((traceClassUnboundedCpow ρ hρ z).domain : Set H) := by
  let b := traceClassEigenbasis ρ hρ
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← b.dense_span]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
  exact eigenbasis_mem_traceClassUnboundedCpow_domain ρ hρ z i

/-- When `0 ≤ z.re`, `traceClassUnboundedCpow ρ hρ z` is everywhere defined (`domain = ⊤`). -/
theorem traceClassUnboundedCpow_domain_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    (traceClassUnboundedCpow ρ hρ z).domain = ⊤ := by
  ext ξ; simp only [Submodule.mem_top, iff_true, mem_traceClassUnboundedCpow_domain_iff]
  refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ ?_)
    (((traceClassEigenbasis ρ hρ).summable_norm_sq_inner ξ).mul_left (‖ρ‖ ^ (2 * z.re)))
  split_ifs with hpos
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hpos.le (traceClassEigenvalue_le_norm ρ hρ i) (by linarith))
      (sq_nonneg _)
  · positivity

/-- Coherence between `traceClassUnboundedCpow` and `traceClassCpow` when `0 ≤ z.re`. -/
theorem traceClassUnboundedCpow_eq_traceClassCpow {z : ℂ} (hz : 0 ≤ z.re)
    (ξ : (traceClassUnboundedCpow ρ hρ z).domain) :
    traceClassUnboundedCpow ρ hρ z ξ = traceClassCpow ρ hρ z (ξ : H) := by
  apply (traceClassEigenbasis ρ hρ).repr.injective; ext i
  rw [repr_traceClassUnboundedCpow_apply, repr_traceClassCpow_apply ρ hρ hz,
    (traceClassEigenbasis ρ hρ).repr_apply_apply]
  split_ifs <;> simp

/-- Inversion identity for `z.re ≤ 0`:
`traceClassCpow ρ hρ (-z) (traceClassUnboundedCpow ρ hρ z ξ) = traceClassCpow ρ hρ 0 ξ`. -/
theorem traceClassCpow_neg_apply_traceClassUnboundedCpow {z : ℂ} (hz : z.re ≤ 0)
    (ξ : (traceClassUnboundedCpow ρ hρ z).domain) :
    traceClassCpow ρ hρ (-z) (traceClassUnboundedCpow ρ hρ z ξ) =
      traceClassCpow ρ hρ 0 (ξ : H) := by
  have hnz : 0 ≤ (-z).re := by simp [hz]
  let b := traceClassEigenbasis ρ hρ; apply b.repr.injective; ext i
  rw [repr_traceClassCpow_apply ρ hρ hnz, repr_traceClassUnboundedCpow_apply,
    repr_traceClassCpow_apply ρ hρ le_rfl, b.repr_apply_apply]
  split_ifs with hpos
  · rw [← mul_assoc, ← Complex.cpow_add (-z) z (Complex.ofReal_ne_zero.2 hpos.ne'),
      neg_add_cancel]
  · simp

end ComplexPowers

end PaperLib.OperatorIdeal
