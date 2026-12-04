/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.HeckeFiniteL
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteOrder
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormTwist
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.AnalyticTools
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.RayClassB61
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.LFunctions.Hecke.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Conductor
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Zero-Free Regions, Logarithmic Derivative Bounds, and Reciprocal Bounds for Hecke L-Functions

This module establishes logarithmic-derivative estimates in the classical zero-free region and on
the `1`-line, together with polynomial reciprocal bounds on the `1`-line, for finite Hecke
`L`-functions `L_f(s, χ)` attached to finite-order Hecke characters and their imaginary norm-power
twists, as well as specializations to the continued Dedekind zeta function `dedekindZetaC K` and
the Riemann zeta function `riemannZeta`. All results are proved unconditionally under standard Lean
axioms, building on `PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.HeckeFiniteL`,
`PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.RayClassB61`, and
`TauCeti.GlobalNumberFields.HeckeCharacter`.

## Main results

* `LFunctions.finiteHeckeLFunction_mul_normPow_I_mul`: twisting a unitary Hecke character `χ`
  by `HeckeCharacter.normPow K (Complex.I * t₀)` shifts `finiteHeckeLFunction χ` vertically by
  `Complex.I * t₀`.
* `LFunctions.norm_logDeriv_finiteHeckeLFunction_le_log_sq_of_isFiniteOrder`:
  `‖logDeriv (finiteHeckeLFunction χ) s‖ ≤ C * (Real.log |s.im|) ^ 2` in the classical zero-free
  region for every finite-order Hecke character `χ : HeckeCharacter K`.
* `LFunctions.isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder` and
  `LFunctions.isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder_mul_normPow`:
  `logDeriv (finiteHeckeLFunction χ) (1 + it) = O((Real.log |t|) ^ 2)` on the `1`-line for
  finite-order Hecke characters and their imaginary norm-power twists.
* `LFunctions.isBigO_logDeriv_dedekindZetaC_one_line`:
  `logDeriv (dedekindZetaC K) (1 + it) = O((Real.log |t|) ^ 2)` for every number field `K`.
* `LFunctions.exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder` and
  `LFunctions.exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder_mul_normPow`:
  existence of `N > 0` with `(finiteHeckeLFunction χ (1 + it))⁻¹ = O(|t| ^ N)` on the `1`-line
  for finite-order Hecke characters and their imaginary norm-power twists.
* `LFunctions.exists_isBigO_inv_dedekindZetaC_one_line`: polynomial reciprocal bound on the
  `1`-line for `dedekindZetaC K`.
* `LFunctions.isBigO_logDeriv_riemannZeta_one_line` and
  `LFunctions.exists_isBigO_inv_riemannZeta_one_line`: concrete witnesses over `ℚ` for
  `riemannZeta`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain Metric NumberField Set Topology
open scoped BigOperators NumberField Real

namespace LFunctions

open TauCeti.GlobalNumberFields TauCeti.LFunctions

/-! ### 1. Vertical-Shift Helpers for `cocompact ℝ` and Meromorphic Normal Forms -/

private theorem tendsto_add_const_cocompact (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ t + t₀) (cocompact ℝ) (cocompact ℝ) := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs ⊢
  obtain ⟨K, hK, hKs⟩ := hs
  refine ⟨(Homeomorph.addRight t₀).symm '' K, hK.image (Homeomorph.addRight t₀).symm.continuous,
    fun x hx ↦ hKs fun hmem ↦ hx ⟨x + t₀, hmem, by simp [Homeomorph.addRight]⟩⟩

/-- Shifting a real variable by a fixed real constant `t₀` preserves `cocompact ℝ` bounds of the
form `g (t + t₀) =O[cocompact ℝ] (Real.log |t|) ^ 2`. -/
private theorem isBigO_log_sq_shift_cocompact {g : ℝ → ℂ} (t₀ : ℝ)
    (hg : g =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2) :
    (fun t : ℝ ↦ g (t + t₀)) =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  have hcomp : (fun t : ℝ ↦ g (t + t₀)) =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t + t₀|) ^ 2 :=
    hg.comp_tendsto (tendsto_add_const_cocompact t₀)
  refine hcomp.trans (IsBigO.of_bound 4 ?_)
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) (max (2 * |t₀| + 2) (Real.exp 1 + 1)),
    isCompact_closedBall 0 _, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at ht
  change ‖(Real.log |t + t₀|) ^ 2‖ ≤ 4 * ‖(Real.log |t|) ^ 2‖
  have ht_ge : max (2 * |t₀| + 2) (Real.exp 1 + 1) ≤ |t| := ht.le
  have ht_1 : 1 ≤ |t| := by linarith [le_max_left (2 * |t₀| + 2) (Real.exp 1 + 1), abs_nonneg t₀]
  have ht_exp : Real.exp 1 ≤ |t| := by
    linarith [le_max_right (2 * |t₀| + 2) (Real.exp 1 + 1)]
  have hlogt_ge1 : 1 ≤ Real.log |t| := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht_exp
  have hshift_lo : 1 ≤ |t + t₀| := by
    have h1 : |t| - |t₀| ≤ |t + t₀| := by
      have := abs_sub_abs_le_abs_sub t (-t₀)
      simpa using this
    linarith [le_max_left (2 * |t₀| + 2) (Real.exp 1 + 1)]
  have hshift_hi : |t + t₀| ≤ |t| ^ (2 : ℕ) := by
    have h1 : |t + t₀| ≤ |t| + |t₀| := abs_add_le t t₀
    have h2 : |t₀| ≤ |t| := by
      linarith [le_max_left (2 * |t₀| + 2) (Real.exp 1 + 1), abs_nonneg t₀]
    have h3 : 2 ≤ |t| := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hlog_le : Real.log |t + t₀| ≤ 2 * Real.log |t| := by
    calc Real.log |t + t₀| ≤ Real.log (|t| ^ (2 : ℕ)) :=
          Real.log_le_log (by linarith) hshift_hi
      _ = 2 * Real.log |t| := by rw [Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log |t + t₀| := Real.log_nonneg hshift_lo
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : (Real.log |t + t₀|) ^ 2 ≤ (2 * Real.log |t|) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  linarith

/-- Shifting a real variable by a fixed real constant `t₀` preserves `cocompact ℝ` polynomial
bounds of the form `g (t + t₀) =O[cocompact ℝ] |t| ^ N`. -/
private theorem isBigO_abs_pow_shift_cocompact {g : ℝ → ℂ} {N : ℕ} (t₀ : ℝ)
    (hg : g =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N) :
    (fun t : ℝ ↦ g (t + t₀)) =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  have hcomp : (fun t : ℝ ↦ g (t + t₀)) =O[cocompact ℝ] fun t : ℝ ↦ |t + t₀| ^ N :=
    hg.comp_tendsto (tendsto_add_const_cocompact t₀)
  refine hcomp.trans (IsBigO.of_bound ((2 : ℝ) ^ N) ?_)
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) (|t₀| + 1), isCompact_closedBall 0 _, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at ht
  change ‖|t + t₀| ^ N‖ ≤ (2 : ℝ) ^ N * ‖|t| ^ N‖
  have hle : |t + t₀| ≤ 2 * |t| := by
    have := abs_add_le t t₀
    linarith
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) N),
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) N), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hle N

/-- Translating a function in meromorphic normal form on `ℂ` preserves `MeromorphicNFOn`. -/
private theorem meromorphicNFOn_comp_add_const {g : ℂ → ℂ} (hg : MeromorphicNFOn g Set.univ)
    (c : ℂ) : MeromorphicNFOn (fun z : ℂ ↦ g (z + c)) Set.univ := by
  intro z _
  have hz := hg (Set.mem_univ (z + c))
  rw [meromorphicNFAt_iff_analyticAt_or] at hz ⊢
  rcases hz with han | ⟨hmer, hord, hval⟩
  · left
    exact AnalyticAt.comp (g := g) (f := fun w : ℂ ↦ w + c) han (analyticAt_id.add analyticAt_const)
  · right
    -- Extract the local Laurent representation `(w - (z + c)) ^ n • h w = g w` on `𝓝[≠] (z + c)`
    -- and translate it to `z`.
    have hmer_z : MeromorphicAt (fun w : ℂ ↦ g (w + c)) z := by
      obtain ⟨n, hn⟩ := hmer
      refine ⟨n, ?_⟩
      have hcomp := AnalyticAt.comp (g := fun w : ℂ ↦ (w - (z + c)) ^ n • g w)
        (f := fun w : ℂ ↦ w + c) hn (analyticAt_id.add analyticAt_const)
      refine hcomp.congr (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [Function.comp_apply, add_sub_add_right_eq_sub]
    refine ⟨hmer_z, ?_, by simpa using hval⟩
    cases ho : meromorphicOrderAt g (z + c) with
    | top => rw [ho] at hord; exact absurd hord (not_lt.mpr le_top)
    | coe n =>
      rw [ho] at hord
      have hne0 : n < 0 := WithTop.coe_lt_zero.mp hord
      obtain ⟨h, hh_an, hh0, hheq⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp ho
      have hord_z : meromorphicOrderAt (fun w : ℂ ↦ g (w + c)) z = (n : ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff hmer_z]
        refine ⟨fun w ↦ h (w + c),
          AnalyticAt.comp (g := h) (f := fun w : ℂ ↦ w + c) hh_an
            (analyticAt_id.add analyticAt_const),
          hh0, ?_⟩
        have htend : Tendsto (fun w : ℂ ↦ w + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact fun hEq ↦ hw (add_right_cancel hEq)
        filter_upwards [htend.eventually hheq] with w hw
        simpa only [add_sub_add_right_eq_sub] using hw
      rw [hord_z]
      exact WithTop.coe_lt_zero.mpr hne0

/-- Twisting a unitary Hecke character `χ` by `normPow K (Complex.I * t₀)` shifts
`finiteHeckeLFunction` vertically by `Complex.I * t₀`. -/
theorem finiteHeckeLFunction_mul_normPow_I_mul {K : Type*} [Field K] [NumberField K]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (t₀ : ℝ) (s : ℂ) :
    finiteHeckeLFunction (χ * HeckeCharacter.normPow K (Complex.I * t₀)) s =
      finiteHeckeLFunction χ (s + Complex.I * t₀) := by
  have hshift : (χ * HeckeCharacter.normPow K (Complex.I * t₀)).shift = 0 :=
    shift_mul_normPow_I_mul hχ t₀
  rw [finiteHeckeLFunction_def, finiteHeckeLFunction_def, hshift, hχ,
    Complex.ofReal_zero, add_zero, add_zero,
    heckeUnitaryWeight_eq_unitaryHeckeWeight hshift, heckeUnitaryWeight_eq_unitaryHeckeWeight hχ]
  set f₁ : ℂ → ℂ :=
    LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
  set f₂ : ℂ → ℂ := LSeries (TauCeti.normCoeff K
    (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t₀))
      hshift).toIdealArithmeticFunction)
  have hf_shift (z : ℂ) : f₂ z = f₁ (z + Complex.I * t₀) := by
    dsimp only [f₁, f₂]
    rw [unitaryHeckeWeight_mul_normPow χ hχ t₀,
      funext (TauCeti.UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t₀) (by simp)
        (unitaryHeckeWeight χ hχ))]
    exact TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t₀) z
  by_cases hex : ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ Set.EqOn g f₁ {z | 1 < z.re}
  · obtain ⟨g, hg_nf, hg_eq⟩ := hex
    have h1 : TauCeti.meromorphicContinuation 1 f₁ = g :=
      TauCeti.meromorphicContinuation_eq hg_nf hg_eq
    have hg_shift_nf : MeromorphicNFOn (fun z ↦ g (z + Complex.I * t₀)) Set.univ :=
      meromorphicNFOn_comp_add_const hg_nf (Complex.I * t₀)
    have hg_shift_eq : Set.EqOn (fun z ↦ g (z + Complex.I * t₀)) f₂ {z | 1 < z.re} := by
      intro z hz
      rw [hf_shift z]
      exact hg_eq (by simpa using hz)
    have h2 : TauCeti.meromorphicContinuation 1 f₂ = fun z ↦ g (z + Complex.I * t₀) :=
      TauCeti.meromorphicContinuation_eq hg_shift_nf hg_shift_eq
    rw [h1, h2]
  · have hnot2 : ¬ ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ Set.EqOn g f₂ {z | 1 < z.re} := by
      rintro ⟨g, hg_nf, hg_eq⟩
      apply hex
      refine ⟨fun z ↦ g (z + -(Complex.I * t₀)),
        meromorphicNFOn_comp_add_const hg_nf (-(Complex.I * t₀)), ?_⟩
      intro z hz
      have h := hg_eq (by simpa using hz : 1 < (z + -(Complex.I * t₀)).re)
      rw [hf_shift, neg_add_cancel_right] at h
      exact h
    rw [TauCeti.meromorphicContinuation_of_not_exists hex,
      TauCeti.meromorphicContinuation_of_not_exists hnot2]
    rfl

/-! ### 2. Zero-Free Region and 1-Line Bounds for Finite-Order Hecke Characters & Norm Twists -/

/-- **Logarithmic derivative bound in a classical zero-free region for finite-order Hecke
characters.**
For any number field `K` and any finite-order Hecke character `χ : HeckeCharacter K`, there exist
constants `A > 0`, `B ≥ 1` with `A / log (3 * B) ≤ 1 / 2` such that for every `α ∈ (0, 1)`, there
exist `C > 0` and `T₁ ≥ 2` with
`‖logDeriv (finiteHeckeLFunction χ) s‖ ≤ C * (Real.log |s.im|) ^ 2`
for all `s : ℂ` with `T₁ ≤ |s.im|` and `1 - α * (A / Real.log (B * (|s.im| + 3))) ≤ s.re`. -/
theorem norm_logDeriv_finiteHeckeLFunction_le_log_sq_of_isFiniteOrder
    {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) :
    ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧ A / Real.log (3 * B) ≤ 1 / 2 ∧
      ∀ {α : ℝ}, 0 < α → α < 1 →
        ∃ C > (0 : ℝ), ∃ T₁ ≥ (2 : ℝ), ∀ s : ℂ, T₁ ≤ |s.im| →
          1 - α * (A / Real.log (B * (|s.im| + 3))) ≤ s.re →
          ‖logDeriv (finiteHeckeLFunction χ) s‖ ≤ C * (Real.log |s.im|) ^ 2 := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  rw [finiteHeckeLFunction_ofRayClassCharacter]
  exact norm_logDeriv_heckeLFunctionC_le_log_sq (PrimitiveRayClassCharacter.of η)

/-- **Logarithmic derivative bound on the `1`-line for finite-order Hecke characters.**
`(fun t : ℝ ↦ logDeriv (finiteHeckeLFunction χ) (1 + t * I)) =O[cocompact ℝ]
  (fun t : ℝ ↦ (Real.log |t|) ^ 2)`. -/
theorem isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder
    {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) :
    (fun t : ℝ ↦ logDeriv (finiteHeckeLFunction χ) ((1 : ℂ) + (t : ℂ) * I))
      =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  rw [finiteHeckeLFunction_ofRayClassCharacter]
  exact isBigO_logDeriv_heckeLFunctionC_one_line (PrimitiveRayClassCharacter.of η)

/-- **Logarithmic derivative bound on the `1`-line for imaginary norm twists
`χ * normPow K (I * t₀)` of finite-order Hecke characters**:
`logDeriv (finiteHeckeLFunction (χ * normPow K (I * t₀))) (1 + it) = O((Real.log |t|) ^ 2)`. -/
theorem isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder_mul_normPow
    {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) (t₀ : ℝ) :
    (fun t : ℝ ↦ logDeriv (finiteHeckeLFunction (χ * HeckeCharacter.normPow K (Complex.I * t₀)))
        ((1 : ℂ) + (t : ℂ) * I))
      =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  have hshift : (HeckeCharacter.ofRayClassCharacter 𝔪 η).shift = 0 :=
    HeckeCharacter.shift_ofRayClassCharacter η
  have hfun : finiteHeckeLFunction
      (HeckeCharacter.ofRayClassCharacter 𝔪 η * HeckeCharacter.normPow K (Complex.I * t₀)) =
      fun s ↦ finiteHeckeLFunction (HeckeCharacter.ofRayClassCharacter 𝔪 η) (s + Complex.I * t₀) :=
    funext (finiteHeckeLFunction_mul_normPow_I_mul hshift t₀)
  have hld (t : ℝ) :
      logDeriv (finiteHeckeLFunction
        (HeckeCharacter.ofRayClassCharacter 𝔪 η * HeckeCharacter.normPow K (Complex.I * t₀)))
        ((1 : ℂ) + (t : ℂ) * I) =
      logDeriv (finiteHeckeLFunction (HeckeCharacter.ofRayClassCharacter 𝔪 η))
        ((1 : ℂ) + ((t + t₀ : ℝ) : ℂ) * I) := by
    rw [hfun, logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
    congr 2 <;> (push_cast; ring)
  simp_rw [hld]
  exact isBigO_log_sq_shift_cocompact t₀
    (isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η))

/-- **Logarithmic derivative bound on the `1`-line for the Dedekind zeta function
`dedekindZetaC K`:**
`(fun t : ℝ ↦ logDeriv (dedekindZetaC K) (1 + t * I)) =O[cocompact ℝ]
  (fun t : ℝ ↦ (Real.log |t|) ^ 2)`. -/
theorem isBigO_logDeriv_dedekindZetaC_one_line (K : Type) [Field K] [NumberField K] :
    (fun t : ℝ ↦ logDeriv (dedekindZetaC K) ((1 : ℂ) + (t : ℂ) * I))
      =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  rw [← finiteHeckeLFunction_one]
  exact isBigO_logDeriv_finiteHeckeLFunction_one_line_of_isFiniteOrder
    (HeckeCharacter.isFiniteOrder_iff (1 : HeckeCharacter K) |>.mpr ⟨1, zero_lt_one, by simp⟩)

/-- **Polynomial growth of reciprocals on the `1`-line for finite-order Hecke characters.**
For any number field `K` and any finite-order Hecke character `χ : HeckeCharacter K`, there exists
an integer `N > 0` such that
`(fun t : ℝ ↦ (finiteHeckeLFunction χ (1 + t * I))⁻¹) =O[cocompact ℝ] (fun t : ℝ ↦ |t| ^ N)`. -/
theorem exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder
    {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) :
    ∃ N : ℕ, 0 < N ∧
      (fun t : ℝ ↦ (finiteHeckeLFunction χ ((1 : ℂ) + (t : ℂ) * I))⁻¹)
        =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  rw [finiteHeckeLFunction_ofRayClassCharacter]
  exact exists_isBigO_inv_heckeLFunctionC_one_line (PrimitiveRayClassCharacter.of η)

/-- **Polynomial growth of reciprocals on the `1`-line for imaginary norm twists
`χ * normPow K (I * t₀)` of finite-order Hecke characters.** -/
theorem exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder_mul_normPow
    {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) (t₀ : ℝ) :
    ∃ N : ℕ, 0 < N ∧
      (fun t : ℝ ↦
          (finiteHeckeLFunction (χ * HeckeCharacter.normPow K (Complex.I * t₀))
            ((1 : ℂ) + (t : ℂ) * I))⁻¹)
        =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  have hshift : (HeckeCharacter.ofRayClassCharacter 𝔪 η).shift = 0 :=
    HeckeCharacter.shift_ofRayClassCharacter η
  obtain ⟨N, hN, hO⟩ := exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder
    (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)
  refine ⟨N, hN, ?_⟩
  have hval (t : ℝ) :
      (finiteHeckeLFunction
          (HeckeCharacter.ofRayClassCharacter 𝔪 η * HeckeCharacter.normPow K (Complex.I * t₀))
          ((1 : ℂ) + (t : ℂ) * I))⁻¹ =
        (finiteHeckeLFunction (HeckeCharacter.ofRayClassCharacter 𝔪 η)
          ((1 : ℂ) + ((t + t₀ : ℝ) : ℂ) * I))⁻¹ := by
    rw [finiteHeckeLFunction_mul_normPow_I_mul hshift t₀]
    congr 2; push_cast; ring
  simp_rw [hval]
  exact isBigO_abs_pow_shift_cocompact t₀ hO

/-- **Polynomial growth of reciprocals on the `1`-line for the Dedekind zeta function
`dedekindZetaC K`.** -/
theorem exists_isBigO_inv_dedekindZetaC_one_line (K : Type) [Field K] [NumberField K] :
    ∃ N : ℕ, 0 < N ∧
      (fun t : ℝ ↦ (dedekindZetaC K ((1 : ℂ) + (t : ℂ) * I))⁻¹)
        =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  rw [← finiteHeckeLFunction_one]
  exact exists_isBigO_inv_finiteHeckeLFunction_one_line_of_isFiniteOrder
    (HeckeCharacter.isFiniteOrder_iff (1 : HeckeCharacter K) |>.mpr ⟨1, zero_lt_one, by simp⟩)

/-! ### 3. Concrete Intended-Domain Witnesses (Riemann Zeta) -/

/-- **Concrete witness over `ℚ` (logarithmic derivative on the `1`-line for `riemannZeta`)**:
`logDeriv riemannZeta (1 + it) = O((log |t|)^2)` as `|t| → +∞`. -/
theorem isBigO_logDeriv_riemannZeta_one_line :
    (fun t : ℝ ↦ logDeriv riemannZeta ((1 : ℂ) + (t : ℂ) * I))
      =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  have h := isBigO_logDeriv_dedekindZetaC_one_line ℚ
  refine h.congr' ?_ EventuallyEq.rfl
  rw [Filter.EventuallyEq, Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall 0 1, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at ht
  change logDeriv (dedekindZetaC ℚ) ((1 : ℂ) + (t : ℂ) * I) =
    logDeriv riemannZeta ((1 : ℂ) + (t : ℂ) * I)
  have hs1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro heq
    have ht0 : t = 0 := by simpa using congrArg Complex.im heq
    rw [ht0, abs_zero] at ht
    linarith
  have hev : dedekindZetaC ℚ =ᶠ[𝓝 ((1 : ℂ) + (t : ℂ) * I)] riemannZeta := by
    filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds hs1] with z hz
    exact dedekindZetaC_rat_eq_riemannZeta hz
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- **Concrete witness over `ℚ` (polynomial reciprocal growth on the `1`-line for `riemannZeta`)**:
there exists `N > 0` such that `(riemannZeta (1 + it))⁻¹ = O(|t| ^ N)` as `|t| → +∞`. -/
theorem exists_isBigO_inv_riemannZeta_one_line :
    ∃ N : ℕ, 0 < N ∧
      (fun t : ℝ ↦ (riemannZeta ((1 : ℂ) + (t : ℂ) * I))⁻¹)
        =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  obtain ⟨N, hN, hO⟩ := exists_isBigO_inv_dedekindZetaC_one_line ℚ
  refine ⟨N, hN, hO.congr' ?_ EventuallyEq.rfl⟩
  rw [Filter.EventuallyEq, Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall 0 1, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at ht
  change (dedekindZetaC ℚ ((1 : ℂ) + (t : ℂ) * I))⁻¹ = (riemannZeta ((1 : ℂ) + (t : ℂ) * I))⁻¹
  have hs1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro heq
    have ht0 : t = 0 := by simpa using congrArg Complex.im heq
    rw [ht0, abs_zero] at ht
    linarith
  rw [dedekindZetaC_rat_eq_riemannZeta hs1]

end LFunctions
