/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.FeynmanKac
public import PaperLib.Probability.MarkovProcess.PathStopping

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bielecki Contraction, Strong Feller Regularity, and Stopped FKPP Dynamic Programming

Building on `PaperLib.Probability.MarkovProcess.FeynmanKac` and
`PaperLib.Probability.MarkovProcess.PathStopping`, this module establishes global existence,
uniqueness, bounds, spatial regularity, projection intertwining, and stopping-time dynamic
programming for generalized Fisher–Kolmogorov–Petrovskii–Piskunov (FKPP) solutions driven by
continuous-path Markov families. All results are proved unconditionally under standard Lean axioms.

1. **Bielecki-weighted Banach contraction, global existence and uniqueness, and exponential upper
   bound**:
   global existence and uniqueness of screened Duhamel and generalized FKPP solutions
   (`PaperLib.ProbabilityTheory.existsUnique_isFKPPDuhamelSolution`,
   `PaperLib.ProbabilityTheory.existsUnique_isFKPPGeneralizedSolution`), identification and
   regularity of the canonical selector `fkppGeneralizedSolution`, the linear exponential upper
   bound `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_le_exp_mul_integral`, and
   existence examples on `ℝ` (`β = 1`, `u₀ ≡ 1 / 2` under `wienerPathLaw`).
2. **Spatial continuity at positive times under the strong Feller property**:
   `PaperLib.ProbabilityTheory.continuous_fkppGeneralizedSolution` proves continuity of
   `x ↦ fkppGeneralizedSolution P β u₀ t x` on `S` for every `t > 0` via half-step Markov shifting
   and uniform truncation near `s = 0`.
3. **Continuous state-space projection and factor intertwining**:
   `PaperLib.ProbabilityTheory.fkppFeynmanKacOp_comp_proj`,
   `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_comp_proj`, and
   `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_of_proj`.
4. **Stopping-time and intermediate-time dynamic programming**:
   stopped payoff integrability and strong Markov dynamic programming at clamped stopping times
   `clampedStopTime t τ`
   (`PaperLib.ProbabilityTheory.IsFKPPGeneralizedSolution.eq_stopped_integral`,
   `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_stopped_integral`) and deterministic
   intermediate times `s ≤ t`
   (`PaperLib.ProbabilityTheory.IsFKPPGeneralizedSolution.eq_intermediate_integral`,
   `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_intermediate_integral`).

## Main results

* `PaperLib.ProbabilityTheory.existsUnique_isFKPPDuhamelSolution`,
  `PaperLib.ProbabilityTheory.existsUnique_isFKPPGeneralizedSolution`,
  `PaperLib.ProbabilityTheory.isFKPPGeneralizedSolution_fkppGeneralizedSolution`,
  `PaperLib.ProbabilityTheory.eq_fkppGeneralizedSolution_of_isFKPPGeneralizedSolution`,
  `PaperLib.ProbabilityTheory.isFKPPDuhamelSolution_fkppGeneralizedSolution`,
  `PaperLib.ProbabilityTheory.measurable_fkppGeneralizedSolution`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_nonneg`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_le_one`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_mem_Icc`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_fkppFeynmanKacOp`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_fkppDuhamelOp`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_le_exp_mul_integral`,
  `PaperLib.ProbabilityTheory.exists_isFKPPGeneralizedSolution_real`,
  `PaperLib.ProbabilityTheory.exists_isFKPPDuhamelSolution_real`.
* `PaperLib.ProbabilityTheory.continuous_fkppGeneralizedSolution`.
* `PaperLib.ProbabilityTheory.fkppFeynmanKacOp_comp_proj`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_comp_proj`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_of_proj`.
* `PaperLib.ProbabilityTheory.IsFKPPGeneralizedSolution.integrable_stopped_payoff`,
  `PaperLib.ProbabilityTheory.integrable_fkppGeneralizedSolution_stopped`,
  `PaperLib.ProbabilityTheory.IsFKPPGeneralizedSolution.eq_stopped_integral`,
  `PaperLib.ProbabilityTheory.IsFKPPGeneralizedSolution.eq_intermediate_integral`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_stopped_integral`,
  `PaperLib.ProbabilityTheory.fkppGeneralizedSolution_eq_intermediate_integral`.

## References

* [H. P. McKean, *Application of Brownian motion to the equation of
  Kolmogorov-Petrovskii-Piskunov*][mckean1975] (1975), Comm. Pure Appl. Math. 28,
  doi:10.1002/cpa.3160280302.
* [D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*][stroockVaradhan1997]
  (1997), Springer, doi:10.1007/3-540-28999-2.
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][karatzasShreve1998]
  (1998), Springer, doi:10.1007/978-1-4612-0949-2.
* [S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and
  Convergence*][ethierKurtz1986] (1986), John Wiley & Sons, doi:10.1002/9780470316658.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

namespace PaperLib.ProbabilityTheory

/-! ### Bielecki contraction, global existence and uniqueness, and exponential upper bound -/

section FKPPDuhamelContraction

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma fkppDuhamelOp_mem_Icc {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ r y, 0 ≤ u r y ∧ u r y ≤ 1) (t : ℝ≥0) (x : S) :
    0 ≤ fkppDuhamelOp P β u₀ u t x ∧ fkppDuhamelOp P β u₀ u t x ≤ 1 := by
  have := hP.isProbabilityMeasure x
  have hquad : ∀ r y, 0 ≤ u r y * (2 - u r y) ∧ u r y * (2 - u r y) ≤ 1 := fun r y ↦ by
    rcases hu_mem r y with ⟨h0, h1⟩
    exact ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg (1 - u r y)]⟩
  have hu₀_int : Integrable (fun ω : C(ℝ≥0, S) ↦ u₀ (ω t)) (P x) :=
    Integrable.mono' (integrable_const 1)
      (hu₀_meas.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases hu₀_mem (ω t) with ⟨h0, h1⟩; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hterm1_0 : 0 ≤ Real.exp (-β * (t : ℝ)) * ∫ ω, u₀ (ω t) ∂P x :=
    mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun ω ↦ (hu₀_mem (ω t)).1)
  have hterm1_1 : Real.exp (-β * (t : ℝ)) * ∫ ω, u₀ (ω t) ∂P x ≤ Real.exp (-β * (t : ℝ)) := by
    have hle1 := integral_mono hu₀_int (integrable_const 1) fun ω ↦ (hu₀_mem (ω t)).2
    rw [integral_const, probReal_univ, one_smul] at hle1
    exact mul_le_of_le_one_right (Real.exp_nonneg _) hle1
  have hint_duhamel := intervalIntegrable_duhamel_term hP β hu_meas hu_meas (t := t) (B := 1)
    (fun r _ y ↦ abs_le.mpr ⟨by linarith [(hu_mem r y).1], (hu_mem r y).2⟩) hu_mem x
  have hterm2_0 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
      (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) :=
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦
      mul_nonneg (mul_nonneg hβ (Real.exp_nonneg _)) (integral_nonneg fun _ ↦ (hquad _ _).1)
  have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) = 1 - Real.exp (-β * (t : ℝ)) := by
    have hderiv : ∀ s ∈ uIcc 0 (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s)) (β * Real.exp (-β * s)) s := fun s _ ↦ by
      convert ((hasDerivAt_id' s).const_mul (-β)).exp.neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
    simp only [mul_zero, Real.exp_zero]; ring
  have hterm2_1 : (∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
      (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)) ≤
      1 - Real.exp (-β * (t : ℝ)) := by
    rw [← hexp_int]
    refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hint_duhamel
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) fun s _ ↦ ?_
    let r' := t - Real.toNNReal s
    have hi := integrable_path_mul_two_sub hP hu_meas hu_meas (r := r') (s := Real.toNNReal s)
      (B := 1) (fun y ↦ abs_le.mpr ⟨by linarith [(hu_mem r' y).1], (hu_mem r' y).2⟩) (hu_mem r') x
    have hle1 : ∫ ω, u r' (ω (Real.toNNReal s)) * (2 - u r' (ω (Real.toNNReal s))) ∂P x ≤ 1 := by
      calc ∫ ω, u r' (ω (Real.toNNReal s)) * (2 - u r' (ω (Real.toNNReal s))) ∂P x
          ≤ ∫ _, (1 : ℝ) ∂P x := integral_mono hi (integrable_const 1) fun _ ↦ (hquad _ _).2
        _ = 1 := by simp
    exact mul_le_of_le_one_right (mul_nonneg hβ (Real.exp_nonneg _)) hle1
  rw [fkppDuhamelOp_apply]; exact ⟨by linarith, by linarith⟩

private lemma bielecki_duhamel_diff_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β) (u₀ : S → ℝ)
    {u₁ u₂ : ℝ≥0 → S → ℝ} (hu₁_meas : Measurable (Function.uncurry u₁))
    (hu₂_meas : Measurable (Function.uncurry u₂))
    (hu₁_mem : ∀ r y, 0 ≤ u₁ r y ∧ u₁ r y ≤ 1) (hu₂_mem : ∀ r y, 0 ≤ u₂ r y ∧ u₂ r y ≤ 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiff : ∀ r y, |u₁ r y - u₂ r y| ≤ Real.exp ((3 * β + 1) * (r : ℝ)) * D)
    (t : ℝ≥0) (x : S) :
    Real.exp (-(3 * β + 1) * (t : ℝ)) *
        |fkppDuhamelOp P β u₀ u₁ t x - fkppDuhamelOp P β u₀ u₂ t x| ≤
      ((2 / 3 : ℝ≥0) : ℝ) * D := by
  have := hP.isProbabilityMeasure x
  let L : ℝ := 3 * β + 1
  have hL_pos : 0 < L := by positivity
  have hint1 := intervalIntegrable_duhamel_term hP β hu₁_meas hu₁_meas (t := t) (B := 1)
    (fun r _ y ↦ abs_le.mpr ⟨by linarith [(hu₁_mem r y).1], (hu₁_mem r y).2⟩) hu₁_mem x
  have hint2 := intervalIntegrable_duhamel_term hP β hu₂_meas hu₂_meas (t := t) (B := 1)
    (fun r _ y ↦ abs_le.mpr ⟨by linarith [(hu₂_mem r y).1], (hu₂_mem r y).2⟩) hu₂_mem x
  let gDiff (s : ℝ) : ℝ := β * Real.exp (-β * s) *
    ((∫ ω, u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) -
      (∫ ω, u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x))
  have hdiff_duh : fkppDuhamelOp P β u₀ u₁ t x - fkppDuhamelOp P β u₀ u₂ t x =
      ∫ s in (0 : ℝ)..(t : ℝ), gDiff s := by
    rw [fkppDuhamelOp_apply, fkppDuhamelOp_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
    dsimp only [gDiff]; ring
  rw [hdiff_duh]
  have hduh_le : |∫ s in (0 : ℝ)..(t : ℝ), gDiff s| ≤
      (2 * β * D) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * ((t : ℝ) - s)) := by
    have hint_diff : IntervalIntegrable gDiff volume 0 (t : ℝ) := by
      convert hint1.sub hint2 using 1; ext s; dsimp only [gDiff]; ring
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans ?_
    refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hint_diff.norm
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) fun s ⟨hs0, hst⟩ ↦ ?_
    let r' := t - Real.toNNReal s
    have hst_nn : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
    have hcoe_sub : (r' : ℝ) = (t : ℝ) - s := by
      dsimp only [r']; rw [NNReal.coe_sub hst_nn, Real.coe_toNNReal s hs0]
    have hi1 := integrable_path_mul_two_sub hP hu₁_meas hu₁_meas
      (r := r') (s := Real.toNNReal s) (B := 1)
      (fun y ↦ abs_le.mpr ⟨by linarith [(hu₁_mem r' y).1], (hu₁_mem r' y).2⟩) (hu₁_mem r') x
    have hi2 := integrable_path_mul_two_sub hP hu₂_meas hu₂_meas
      (r := r') (s := Real.toNNReal s) (B := 1)
      (fun y ↦ abs_le.mpr ⟨by linarith [(hu₂_mem r' y).1], (hu₂_mem r' y).2⟩) (hu₂_mem r') x
    dsimp only [gDiff]
    rw [← integral_sub hi1 hi2, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hβ,
      abs_of_pos (Real.exp_pos _)]
    have he_le1 : Real.exp (-β * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_diff_le : |∫ ω, (u₁ r' (ω (Real.toNNReal s)) * (2 - u₁ r' (ω (Real.toNNReal s))) -
          u₂ r' (ω (Real.toNNReal s)) * (2 - u₂ r' (ω (Real.toNNReal s)))) ∂P x| ≤
        2 * (Real.exp (L * ((t : ℝ) - s)) * D) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * (Real.exp (L * ((t : ℝ) - s)) * D))
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      let y' := ω (Real.toNNReal s)
      rcases hu₁_mem r' y' with ⟨ha0, ha1⟩; rcases hu₂_mem r' y' with ⟨hb0, hb1⟩
      have h2ab : |2 - (u₁ r' y' + u₂ r' y')| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hu_diff : |u₁ r' y' - u₂ r' y'| ≤ Real.exp (L * ((t : ℝ) - s)) * D := by
        have hd := hdiff r' y'; rw [hcoe_sub] at hd; exact hd
      rw [Real.norm_eq_abs]
      calc |u₁ r' y' * (2 - u₁ r' y') - u₂ r' y' * (2 - u₂ r' y')|
          = |2 - (u₁ r' y' + u₂ r' y')| * |u₁ r' y' - u₂ r' y'| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ 2 * (Real.exp (L * ((t : ℝ) - s)) * D) :=
            mul_le_mul h2ab hu_diff (abs_nonneg _) (by positivity)
    calc β * Real.exp (-β * s) * _
        ≤ β * 1 * (2 * (Real.exp (L * ((t : ℝ) - s)) * D)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he_le1 hβ) hint_diff_le
            (abs_nonneg _) (by positivity)
      _ = 2 * β * D * Real.exp (L * ((t : ℝ) - s)) := by ring
  rw [integral_exp_linear_sub L (t : ℝ) hL_pos.ne'] at hduh_le
  have he_sub : Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L) ≤ 1 / L := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hL_pos, mul_sub, ← Real.exp_add, mul_one,
      neg_mul, neg_add_cancel, Real.exp_zero]; linarith [Real.exp_pos (-(L * (t : ℝ)))]
  have hdiv_le : 2 * β / L ≤ ((2 / 3 : ℝ≥0) : ℝ) := by
    push_cast; rw [div_le_div_iff₀ hL_pos (by norm_num)]; dsimp only [L]; linarith
  have hneg_L : -(3 * β + 1) * (t : ℝ) = -L * (t : ℝ) := rfl
  rw [hneg_L]
  calc Real.exp (-L * (t : ℝ)) * _
      ≤ Real.exp (-L * (t : ℝ)) * ((2 * β * D) * ((Real.exp (L * (t : ℝ)) - 1) / L)) :=
        mul_le_mul_of_nonneg_left hduh_le (Real.exp_nonneg _)
    _ = (2 * β * D) * (Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L)) := by ring
    _ ≤ (2 * β * D) * (1 / L) := mul_le_mul_of_nonneg_left he_sub (by positivity)
    _ = (2 * β / L) * D := by ring
    _ ≤ ((2 / 3 : ℝ≥0) : ℝ) * D := mul_le_mul_of_nonneg_right hdiv_le hD

/-- On a Borel space `S` equipped with a Markov path law family `P`, for any `β ≥ 0` and Borel
measurable `[0, 1]`-valued initial data `u₀ : S → ℝ`, there exists a unique screened Duhamel FKPP
solution (`IsFKPPDuhamelSolution P β u₀`). -/
theorem existsUnique_isFKPPDuhamelSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    ∃! u : ℝ≥0 → S → ℝ, IsFKPPDuhamelSolution P β u₀ u := by
  classical
  -- Step 1: Set up the Bielecki-weighted closed subset Cset ⊆ ℓ^∞(ℝ≥0 × S, ℝ).
  let L : ℝ := 3 * β + 1
  let E := lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞
  let Cset : Set E := {w : E | Measurable (fun p : ℝ≥0 × S ↦ (w : ℝ≥0 × S → ℝ) p) ∧
    ∀ p : ℝ≥0 × S, 0 ≤ (w : ℝ≥0 × S → ℝ) p ∧ (w : ℝ≥0 × S → ℝ) p ≤ Real.exp (-L * (p.1 : ℝ))}
  let unweight (w : E) (t : ℝ≥0) (x : S) : ℝ := Real.exp (L * (t : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x)
  have hunw_meas {w : E} (hw : w ∈ Cset) : Measurable (Function.uncurry (unweight w)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul hw.1
  have hunw_mem {w : E} (hw : w ∈ Cset) (t : ℝ≥0) (x : S) :
      0 ≤ unweight w t x ∧ unweight w t x ≤ 1 := by
    rcases hw.2 (t, x) with ⟨h0, h1⟩
    refine ⟨mul_nonneg (Real.exp_nonneg _) h0, ?_⟩
    calc Real.exp (L * (t : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x)
        ≤ Real.exp (L * (t : ℝ)) * Real.exp (-L * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have h0_mem : (0 : E) ∈ Cset := ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.exp_nonneg _⟩⟩
  have hC_closed : IsClosed Cset := by
    refine IsSeqClosed.isClosed fun wseq wlim hw_mem hw_tend ↦ ?_
    have hpt : ∀ p : ℝ≥0 × S, Filter.Tendsto (fun n ↦ (wseq n : ℝ≥0 × S → ℝ) p) Filter.atTop
        (𝓝 ((wlim : ℝ≥0 × S → ℝ) p)) := fun p ↦ by
      rw [Metric.tendsto_atTop] at hw_tend ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hw_tend ε hε
      refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (wseq n - wlim) p
    refine ⟨measurable_of_tendsto_metrizable (fun n ↦ (hw_mem n).1) (tendsto_pi_nhds.mpr hpt),
      fun p ↦ ⟨ge_of_tendsto (hpt p) (Filter.Eventually.of_forall fun n ↦ ((hw_mem n).2 p).1),
        le_of_tendsto (hpt p) (Filter.Eventually.of_forall fun n ↦ ((hw_mem n).2 p).2)⟩⟩
  -- Step 2: Show the Bielecki-conjugated Duhamel operator ΦB maps Cset into itself.
  have hΦ_mem_lp {w : E} (hw : w ∈ Cset) : Memℓp (fun p : ℝ≥0 × S ↦
      Real.exp (-L * (p.1 : ℝ)) * fkppDuhamelOp P β u₀ (unweight w) p.1 p.2) ∞ := by
    refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨⟨t, x⟩, rfl⟩; dsimp only
    rcases fkppDuhamelOp_mem_Icc hP hβ hu₀_meas hu₀_mem (hunw_meas hw) (hunw_mem hw) t x
      with ⟨hd0, hd1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hd0)]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) hd1).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t]))
  let ΦB (w : E) : E := if hw : w ∈ Cset then
    ⟨fun p ↦ Real.exp (-L * (p.1 : ℝ)) * fkppDuhamelOp P β u₀ (unweight w) p.1 p.2, hΦ_mem_lp hw⟩
    else 0
  have hMaps : MapsTo ΦB Cset Cset := fun w hw ↦ by
    have hΦ_eq : (ΦB w : ℝ≥0 × S → ℝ) = fun p ↦
        Real.exp (-L * (p.1 : ℝ)) * fkppDuhamelOp P β u₀ (unweight w) p.1 p.2 := by simp [ΦB, hw]
    rw [mem_ofPred_eq, hΦ_eq]
    refine ⟨(Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
      (measurable_fkppDuhamelOp hP β hu₀_meas (hunw_meas hw)), fun ⟨t, x⟩ ↦ ?_⟩
    rcases fkppDuhamelOp_mem_Icc hP hβ hu₀_meas hu₀_mem (hunw_meas hw) (hunw_mem hw) t x
      with ⟨hd0, hd1⟩
    exact ⟨mul_nonneg (Real.exp_nonneg _) hd0, mul_le_of_le_one_right (Real.exp_nonneg _) hd1⟩
  -- Step 3: Prove ΦB is a (2 / 3)-contraction on Cset and extract its fixed point.
  have hContract : ContractingWith (2 / 3 : ℝ≥0) (hMaps.restrict ΦB Cset Cset) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (by positivity) fun ⟨t, x⟩ ↦ ?_
    have happly : (ΦB w₁.1 - ΦB w₂.1 : E) (t, x) = Real.exp (-(3 * β + 1) * (t : ℝ)) *
        (fkppDuhamelOp P β u₀ (unweight w₁.1) t x - fkppDuhamelOp P β u₀ (unweight w₂.1) t x) := by
      rw [lp.coeFn_sub, Pi.sub_apply]; simp only [ΦB, w₁.2, w₂.2, ↓reduceDIte, L]; ring
    rw [happly, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine bielecki_duhamel_diff_le hP hβ u₀ (hunw_meas w₁.2) (hunw_meas w₂.2)
      (hunw_mem w₁.2) (hunw_mem w₂.2) (norm_nonneg (w₁.1 - w₂.1)) (fun r y ↦ ?_) t x
    dsimp only [unweight, L]; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (w₁.1 - w₂.1) (r, y)) (Real.exp_nonneg _)
  obtain ⟨wStar, hwStar_mem, hwStar_fix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hC_closed.isComplete hMaps hContract h0_mem
      (edist_ne_top (0 : E) (ΦB 0))
  -- Step 4: Conclude existence and uniqueness among all screened Duhamel FKPP solutions.
  refine ⟨unweight wStar,
    IsFKPPDuhamelSolution.mk (hunw_meas hwStar_mem) (hunw_mem hwStar_mem) (fun t x ↦ ?_), ?_⟩
  · have hfix_apply := congr_fun (congrArg Subtype.val hwStar_fix) (t, x)
    simp only [ΦB, hwStar_mem, ↓reduceDIte] at hfix_apply; dsimp only [unweight]
    rw [← hfix_apply, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  · intro u hu
    have hw_u_lp : Memℓp (fun p : ℝ≥0 × S ↦ Real.exp (-L * (p.1 : ℝ)) * u p.1 p.2) ∞ := by
      refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨⟨t, x⟩, rfl⟩; dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hu.nonneg t x))]
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) (hu.le_one t x)).trans
        (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t]))
    let wu : E := ⟨fun p ↦ Real.exp (-L * (p.1 : ℝ)) * u p.1 p.2, hw_u_lp⟩
    have hwu_mem : wu ∈ Cset := ⟨(Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
      hu.measurable, fun ⟨t, x⟩ ↦ ⟨mul_nonneg (Real.exp_nonneg _) (hu.nonneg t x),
        mul_le_of_le_one_right (Real.exp_nonneg _) (hu.le_one t x)⟩⟩
    have hunw_wu : unweight wu = u := by
      ext t x; dsimp only [unweight, wu]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    have hwu_fix : Function.IsFixedPt (hMaps.restrict ΦB Cset Cset) ⟨wu, hwu_mem⟩ := by
      rw [Function.IsFixedPt, Subtype.ext_iff, MapsTo.val_restrict_apply]
      ext ⟨t, x⟩; simp only [ΦB, hwu_mem, ↓reduceDIte, wu]; rw [hunw_wu, ← hu.fixed_eq t x]
    have hwStar_fix' : Function.IsFixedPt (hMaps.restrict ΦB Cset Cset) ⟨wStar, hwStar_mem⟩ :=
      Subtype.ext hwStar_fix
    have heq_sub : (⟨wu, hwu_mem⟩ : Cset) = ⟨wStar, hwStar_mem⟩ :=
      (hContract.eq_or_edist_eq_top_of_fixedPoints hwu_fix hwStar_fix').resolve_right
        (edist_ne_top _ _)
    rw [← hunw_wu, Subtype.mk.inj heq_sub]

/-- On a Borel space `S` equipped with a Markov path law family `P`, for any `β ≥ 0` and Borel
measurable `[0, 1]`-valued initial data `u₀ : S → ℝ`, there exists a unique generalized FKPP
solution (`IsFKPPGeneralizedSolution P β u₀`). -/
theorem existsUnique_isFKPPGeneralizedSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    ∃! u : ℝ≥0 → S → ℝ, IsFKPPGeneralizedSolution P β u₀ u := by
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  have hiff := fun u ↦ isFKPPGeneralizedSolution_iff_isFKPPDuhamelSolution hP β hu₀_meas hu₀_bdd u
  simp_rw [hiff]
  exact existsUnique_isFKPPDuhamelSolution hP hβ hu₀_meas hu₀_mem

/-- When `P` is a Markov path law family on a Borel space `S`, `β ≥ 0`, and `u₀ : S → ℝ` is Borel
measurable with values in `[0, 1]`, `fkppGeneralizedSolution P β u₀` satisfies
`IsFKPPGeneralizedSolution P β u₀`. -/
theorem isFKPPGeneralizedSolution_fkppGeneralizedSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    IsFKPPGeneralizedSolution P β u₀ (fkppGeneralizedSolution P β u₀) := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_isFKPPGeneralizedSolution hP hβ hu₀_meas hu₀_mem
  have hex : ∃ v, IsFKPPGeneralizedSolution P β u₀ v := ⟨u, hu⟩
  have hspec := Classical.choose_spec hex
  have hEq : fkppGeneralizedSolution P β u₀ = Classical.choose hex := by
    ext t x; rw [fkppGeneralizedSolution_def]; split_ifs with ht
    · subst ht; exact (hspec.fixed_eq 0 x |>.trans (fkppFeynmanKacOp_zero hP β u₀ _ x)).symm
    · rfl
  rw [hEq]; exact hspec

/-- Any generalized FKPP solution for `(P, β, u₀)` with `β ≥ 0` and `[0, 1]`-valued Borel
measurable initial data `u₀` coincides with `fkppGeneralizedSolution P β u₀`. -/
theorem eq_fkppGeneralizedSolution_of_isFKPPGeneralizedSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) :
    u = fkppGeneralizedSolution P β u₀ :=
  (existsUnique_isFKPPGeneralizedSolution hP hβ hu₀_meas hu₀_mem).unique hu
    (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem)

/-- Under the hypotheses of `isFKPPGeneralizedSolution_fkppGeneralizedSolution`,
`fkppGeneralizedSolution P β u₀` also satisfies `IsFKPPDuhamelSolution P β u₀`. -/
theorem isFKPPDuhamelSolution_fkppGeneralizedSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    IsFKPPDuhamelSolution P β u₀ (fkppGeneralizedSolution P β u₀) := by
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  exact (isFKPPGeneralizedSolution_iff_isFKPPDuhamelSolution hP β hu₀_meas hu₀_bdd _).mp
    (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem)

/-- Joint measurability of `fkppGeneralizedSolution P β u₀` on `ℝ≥0 × S`. -/
theorem measurable_fkppGeneralizedSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) :
    Measurable (Function.uncurry (fkppGeneralizedSolution P β u₀)) :=
  (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).measurable

/-- Pointwise nonnegativity `0 ≤ fkppGeneralizedSolution P β u₀ t x`. -/
theorem fkppGeneralizedSolution_nonneg {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    0 ≤ fkppGeneralizedSolution P β u₀ t x :=
  (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).nonneg t x

/-- Pointwise upper bound `fkppGeneralizedSolution P β u₀ t x ≤ 1`. -/
theorem fkppGeneralizedSolution_le_one {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x ≤ 1 :=
  (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).le_one t x

/-- Unit-interval membership `fkppGeneralizedSolution P β u₀ t x ∈ Set.Icc 0 1`. -/
theorem fkppGeneralizedSolution_mem_Icc {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x ∈ Icc (0 : ℝ) 1 :=
  (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).mem_Icc t x

/-- Nonlinear Feynman–Kac fixed-point equation for `fkppGeneralizedSolution P β u₀`. -/
theorem fkppGeneralizedSolution_eq_fkppFeynmanKacOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x =
      fkppFeynmanKacOp P β u₀ (fkppGeneralizedSolution P β u₀) t x :=
  (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).fixed_eq t x

/-- Screened Duhamel fixed-point equation for `fkppGeneralizedSolution P β u₀`. -/
theorem fkppGeneralizedSolution_eq_fkppDuhamelOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x =
      fkppDuhamelOp P β u₀ (fkppGeneralizedSolution P β u₀) t x :=
  (isFKPPDuhamelSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem).fixed_eq t x

/-- Linear exponential upper bound
`fkppGeneralizedSolution P β u₀ t x ≤ exp (β * t) * ∫ ω, u₀ (ω t) ∂P x`. -/
theorem fkppGeneralizedSolution_le_exp_mul_integral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x ≤ Real.exp (β * (t : ℝ)) * ∫ ω, u₀ (ω t) ∂P x := by
  have := hP.isProbabilityMeasure x
  have hu := isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  have hint_fk := integrable_fkppPathPayoff hP β hu₀_meas hu₀_bdd hu.measurable hu.bounds t x
  have hint_u0 : Integrable (fun ω : C(ℝ≥0, S) ↦ Real.exp (β * (t : ℝ)) * u₀ (ω t)) (P x) :=
    (Integrable.mono' (integrable_const 1)
      (hu₀_meas.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hu₀_bdd (ω t))).const_mul _
  rw [hu.fixed_eq t x, fkppFeynmanKacOp_apply, ← integral_const_mul]
  refine integral_mono hint_fk hint_u0 fun ω ↦ ?_
  dsimp only; rw [mul_comm (Real.exp (β * (t : ℝ)))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_intervalIntegral_one_sub_fkpp_le hu.bounds t t ω)) hβ))
    (hu₀_mem (ω t)).1

end FKPPDuhamelContraction

section FKPPExistenceWitnessesReal

/-- On `ℝ`, `wienerPathLaw` with reaction rate `β = 1` and constant initial data `u₀ ≡ 1 / 2`
admits a generalized FKPP solution. -/
theorem exists_isFKPPGeneralizedSolution_real :
    ∃ u : ℝ≥0 → ℝ → ℝ, IsFKPPGeneralizedSolution wienerPathLaw 1 (fun _ ↦ 1 / 2) u :=
  ⟨fkppGeneralizedSolution wienerPathLaw 1 (fun _ ↦ 1 / 2),
    isFKPPGeneralizedSolution_fkppGeneralizedSolution isMarkovPathLawFamily_wienerPathLaw
      zero_le_one measurable_const (fun _ ↦ ⟨by norm_num, by norm_num⟩)⟩

/-- On `ℝ`, `wienerPathLaw` with reaction rate `β = 1` and constant initial data `u₀ ≡ 1 / 2`
admits a screened Duhamel FKPP solution. -/
theorem exists_isFKPPDuhamelSolution_real :
    ∃ u : ℝ≥0 → ℝ → ℝ, IsFKPPDuhamelSolution wienerPathLaw 1 (fun _ ↦ 1 / 2) u :=
  ⟨fkppGeneralizedSolution wienerPathLaw 1 (fun _ ↦ 1 / 2),
    isFKPPDuhamelSolution_fkppGeneralizedSolution isMarkovPathLawFamily_wienerPathLaw
      zero_le_one measurable_const (fun _ ↦ ⟨by norm_num, by norm_num⟩)⟩

end FKPPExistenceWitnessesReal

/-! ### Spatial continuity at positive times under the strong Feller property -/

section FKPPSpatialContinuity

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

omit [BorelSpace S] in
private lemma abs_duhamel_term_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {w : ℝ≥0 → S → ℝ} (hw_mem : ∀ r y, 0 ≤ w r y ∧ w r y ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (r r' : ℝ≥0) (y : S) :
    |β * Real.exp (-β * s) * ∫ ω, w r (ω r') ∂P y| ≤ β := by
  have := hP.isProbabilityMeasure y
  rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-β * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hi1 : |∫ ω, w r (ω r') ∂P y| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    rcases hw_mem r (ω r') with ⟨hw0, hw1⟩
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, hw1⟩
  calc β * Real.exp (-β * s) * |∫ ω, w r (ω r') ∂P y|
      ≤ β * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 hβ) hi1 (abs_nonneg _) (by positivity)
    _ = β := by ring

private lemma continuous_truncated_duhamel_integral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (hSF : IsStrongFellerPathFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {w : ℝ≥0 → S → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_mem : ∀ r y, 0 ≤ w r y ∧ w r y ≤ 1) {δ t : ℝ≥0} (hδ_pos : 0 < δ) (hδ_le : δ ≤ t) :
    Continuous (fun x ↦ ∫ s in (δ : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
      (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)) := by
  let η : ℝ≥0 := δ / 2
  have hη_pos : 0 < η := div_pos hδ_pos zero_lt_two
  have hη_le : η ≤ δ := NNReal.half_le_self δ
  have hδt : (δ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hδ_le
  let K : ℝ × S → ℝ := fun p ↦ β * Real.exp (-β * p.1) *
    ∫ ω', w (t - Real.toNNReal p.1) (ω' (Real.toNNReal p.1 - η)) ∂P p.2
  have hK_meas : Measurable K := by
    have hc1 : Measurable (fun p : ℝ × S ↦ β * Real.exp (-β * p.1)) := by fun_prop
    have hc2 : Measurable (fun q : ℝ × S × C(ℝ≥0, S) ↦
        w (t - Real.toNNReal q.1) (q.2.2 (Real.toNNReal q.1 - η))) :=
      hw_meas.comp ((measurable_const.sub (measurable_real_toNNReal.comp measurable_fst)).prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          (((measurable_real_toNNReal.comp measurable_fst).sub measurable_const).prodMk
            measurable_snd.snd)))
    exact hc1.mul (measurable_integral_pathLaw hP hc2)
  have hK_bdd : ∀ (s : ℝ), 0 ≤ s → ∀ y : S, |K (s, y)| ≤ β := fun s hs0 y ↦
    abs_duhamel_term_le hP hβ hw_mem hs0 (t - Real.toNNReal s) (Real.toNNReal s - η) y
  let g (y : S) : ℝ := ∫ s in Ioc (δ : ℝ) (t : ℝ), K (s, y)
  have hg_meas : Measurable g := by
    have heq_g : g = fun y ↦ ∫ s : ℝ,
        {q : S × ℝ | q.2 ∈ Ioc (δ : ℝ) (t : ℝ)}.indicator (fun q ↦ K (q.2, q.1)) (y, s) := by
      ext y; dsimp only [g]; rw [← integral_indicator measurableSet_Ioc]; congr 1
    rw [heq_g]
    have hInd : Measurable ({q : S × ℝ | q.2 ∈ Ioc (δ : ℝ) (t : ℝ)}.indicator
        (fun q ↦ K (q.2, q.1))) :=
      (hK_meas.comp measurable_swap).indicator (measurableSet_Ioc.preimage measurable_snd)
    exact hInd.stronglyMeasurable.integral_prod_right'.measurable
  have hg_bdd : ∀ y : S, |g y| ≤ (t : ℝ) * β := fun y ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ K (s, y)) (C := β) (a := (δ : ℝ)) (b := (t : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le hδt, mem_Ioc] at hs; rw [Real.norm_eq_abs]
        exact hK_bdd s ((NNReal.coe_nonneg δ).trans hs.1.le) y
    rw [intervalIntegral.integral_of_le hδt, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hδt)] at hle
    linarith [mul_le_mul_of_nonneg_right (sub_le_self (t : ℝ) (NNReal.coe_nonneg δ)) hβ]
  have hI_eq : (fun x ↦ ∫ s in (δ : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
      (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)) =
      fun x ↦ ∫ ω, g (ω η) ∂P x := by
    ext x; have := hP.isProbabilityMeasure x
    let Fprod : ℝ × C(ℝ≥0, S) → ℝ := fun p ↦ K (p.1, p.2 η)
    have hFp_m := hK_meas.comp (measurable_fst.prodMk
      ((ContinuousMap.measurable_eval η).comp measurable_snd))
    have hF_int : Integrable Fprod ((volume.restrict (Ioc (δ : ℝ) (t : ℝ))).prod (P x)) := by
      have : IsFiniteMeasure ((volume.restrict (Ioc (δ : ℝ) (t : ℝ))).prod (P x)) := inferInstance
      refine Integrable.mono' (integrable_const β) hFp_m.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae]
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          Filter.Eventually.of_forall fun ω ↦ by
            dsimp only [Fprod]; rw [Real.norm_eq_abs]
            exact hK_bdd s ((NNReal.coe_nonneg δ).trans hs.1.le) (ω η)
      · exact measurableSet_le hFp_m.norm measurable_const
    dsimp only [g]
    rw [intervalIntegral.integral_of_le hδt, ← integral_integral_swap hF_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_nn : 0 ≤ s := (NNReal.coe_nonneg _).trans hs.1.le
    have hηs : η ≤ Real.toNNReal s :=
      hη_le.trans ((Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1.le)
    let H : C(ℝ≥0, S) → ℝ := fun ω' ↦ w (t - Real.toNNReal s) (ω' (Real.toNNReal s - η))
    have hH_meas : Measurable H :=
      (hw_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
        (ContinuousMap.measurable_eval _)
    have hH_bdd : ∀ ω', |H ω'| ≤ 1 := fun ω' ↦ by
      rcases hw_mem (t - Real.toNNReal s) (ω' (Real.toNNReal s - η)) with ⟨hw0, hw1⟩
      exact abs_le.mpr ⟨by linarith, hw1⟩
    have hmk := hP.markov_integral η x (G := fun _ ↦ (1 : ℝ)) measurable_const hH_meas
      (M₁ := 1) (M₂ := 1) (fun _ ↦ by norm_num) hH_bdd
    have hshift_eq : (fun ω : C(ℝ≥0, S) ↦ w (t - Real.toNNReal s) (ω (Real.toNNReal s))) =
        fun ω ↦ (1 : ℝ) * H (pathShift η ω) := by
      ext ω; simp [H, tsub_add_cancel_of_le hηs]
    rw [hshift_eq, hmk, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Fprod, K, H]; ring
  rw [hI_eq]; exact hSF.continuous_integral hη_pos hg_meas hg_bdd

/-- For a Markov path law family `P` satisfying `IsStrongFellerPathFamily P` on a Borel space `S`,
`β ≥ 0`, and `[0, 1]`-valued Borel measurable initial data `u₀`, the spatial profile
`x ↦ fkppGeneralizedSolution P β u₀ t x` is continuous on `S` for every `t > 0`. -/
theorem continuous_fkppGeneralizedSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (hSF : IsStrongFellerPathFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {t : ℝ≥0} (ht : 0 < t) : Continuous (fun x ↦ fkppGeneralizedSolution P β u₀ t x) := by
  -- Step 1: Rewrite via the screened Duhamel operator and prove continuity of the linear term.
  have hu := isFKPPDuhamelSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem
  let w (r : ℝ≥0) (y : S) : ℝ :=
    fkppGeneralizedSolution P β u₀ r y * (2 - fkppGeneralizedSolution P β u₀ r y)
  have hw_meas : Measurable (Function.uncurry w) :=
    hu.measurable.mul (measurable_const.sub hu.measurable)
  have hw_mem : ∀ r y, 0 ≤ w r y ∧ w r y ≤ 1 := fun r y ↦ by
    rcases hu.bounds r y with ⟨h0, h1⟩
    exact ⟨mul_nonneg h0 (by linarith),
      by nlinarith [sq_nonneg (1 - fkppGeneralizedSolution P β u₀ r y)]⟩
  have hfun_eq : (fun x ↦ fkppGeneralizedSolution P β u₀ t x) = fun x ↦
      Real.exp (-β * (t : ℝ)) * (∫ ω, u₀ (ω t) ∂P x) + ∫ s in (0 : ℝ)..(t : ℝ),
        β * Real.exp (-β * s) * (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) := by
    ext x; rw [hu.fixed_eq t x, fkppDuhamelOp_apply]
  rw [hfun_eq]
  refine (continuous_const.mul (hSF.continuous_integral_of_mem_Icc ht hu₀_meas hu₀_mem)).add ?_
  -- Step 2: Approximate the Duhamel integral uniformly on S by truncated integrals on [δₙ, t].
  let δ (n : ℕ) : ℝ≥0 := t / (n + 2)
  let I (x : S) : ℝ := ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
    (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
  let Iapp (n : ℕ) (x : S) : ℝ := ∫ s in (δ n : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
    (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos ht (by positivity)
  have hδ_le (n : ℕ) : δ n ≤ t := div_le_self zero_le (by norm_cast; omega)
  have hcont_app (n : ℕ) : Continuous (Iapp n) :=
    continuous_truncated_duhamel_integral hP hSF hβ hw_meas hw_mem (hδ_pos n) (hδ_le n)
  have hunif : TendstoUniformly Iapp I Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((t : ℝ) / ((n : ℝ) + 2)) * β)
        Filter.atTop (𝓝 0) := by
      have h1 := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (t : ℝ)).mul_const β
      convert h1 using 1
      · ext n; dsimp only [Function.comp_apply]; push_cast; ring
      · congr 1; ring
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn x
    have := hP.isProbabilityMeasure x
    have hint_all := intervalIntegrable_duhamel_term hP β hu.measurable hu.measurable
      (t := t) (B := 1)
      (fun r _ y ↦ abs_le.mpr ⟨by linarith [hu.nonneg r y], hu.le_one r y⟩) hu.bounds x
    have hδt : (δ n : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (hδ_le n)
    have h0δ : (0 : ℝ) ≤ (δ n : ℝ) := NNReal.coe_nonneg _
    have hsub1 : uIcc (0 : ℝ) (δ n : ℝ) ⊆ uIcc 0 (t : ℝ) := by
      rw [uIcc_of_le h0δ, uIcc_of_le (NNReal.coe_nonneg t)]; exact Icc_subset_Icc_right hδt
    have hsub2 : uIcc (δ n : ℝ) (t : ℝ) ⊆ uIcc 0 (t : ℝ) := by
      rw [uIcc_of_le hδt, uIcc_of_le (NNReal.coe_nonneg t)]; exact Icc_subset_Icc_left h0δ
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
    have hdiff_eq : I x - Iapp n x = ∫ s in (0 : ℝ)..(δ n : ℝ), β * Real.exp (-β * s) *
        (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) := by
      dsimp only [I, Iapp, w] at hsplit ⊢; linarith
    rw [Real.dist_eq, hdiff_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ β * Real.exp (-β * s) *
        ∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
      (C := β) (a := 0) (b := (δ n : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le h0δ, mem_Ioc] at hs; rw [Real.norm_eq_abs]
        exact abs_duhamel_term_le hP hβ hw_mem hs.1.le (t - Real.toNNReal s) (Real.toNNReal s) x
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0δ] at hle
    have hδ_coe : ((δ n : ℝ≥0) : ℝ) = (t : ℝ) / ((n : ℝ) + 2) := by dsimp only [δ]; push_cast; rfl
    rw [hδ_coe] at hle ⊢; linarith
  -- Step 3: Conclude continuity on S as a uniform limit of continuous functions.
  exact hunif.continuous (Filter.Eventually.of_forall hcont_app).frequently

end FKPPSpatialContinuity

/-! ### Continuous state-space projection and factor intertwining -/

section FKPPProjectionIntertwining

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  [MeasurableSpace S'] [BorelSpace S']

/-- If `π : S → S'` is continuous into a Borel space `S'` and pushes each path measure `P x`
forward along `ContinuousMap.comp ⟨π, hπ⟩` to `P' (π x)`, then `fkppFeynmanKacOp` intertwines
pullback along `π`. -/
theorem fkppFeynmanKacOp_comp_proj
    {P : S → Measure C(ℝ≥0, S)} {P' : S' → Measure C(ℝ≥0, S')} {π : S → S'} (hπ : Continuous π)
    (hmap : ∀ x : S, (P x).map (ContinuousMap.comp ⟨π, hπ⟩) = P' (π x))
    (β : ℝ) {v₀ : S' → ℝ} (hv₀_meas : Measurable v₀)
    {v : ℝ≥0 → S' → ℝ} (hv_meas : Measurable (Function.uncurry v)) (t : ℝ≥0) (x : S) :
    fkppFeynmanKacOp P β (v₀ ∘ π) (fun r z ↦ v r (π z)) t x =
      fkppFeynmanKacOp P' β v₀ v t (π x) := by
  let πMap : C(ℝ≥0, S) → C(ℝ≥0, S') := ContinuousMap.comp ⟨π, hπ⟩
  have hπMap_cont : Continuous πMap :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hπ.comp continuous_eval)
  let F : C(ℝ≥0, S') → ℝ := fun ω' ↦ v₀ (ω' t) *
    Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ), (1 - v (t - Real.toNNReal s) (ω' (Real.toNNReal s))))
  have hF_meas : Measurable F := (measurable_fkppPathPayoff β hv₀_meas hv_meas).comp
    (measurable_prodMk_left (m := inferInstance))
  rw [fkppFeynmanKacOp_apply, fkppFeynmanKacOp_apply, ← hmap x,
    integral_map hπMap_cont.measurable.aemeasurable hF_meas.stronglyMeasurable.aestronglyMeasurable]
  rfl

/-- Factor intertwining of `fkppGeneralizedSolution` under a continuous projection `π : S → S'`
between Borel spaces pushing `P x` forward to `P' (π x)`. -/
theorem fkppGeneralizedSolution_comp_proj [MeasurableSpace S] [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} {P' : S' → Measure C(ℝ≥0, S')}
    (hP : IsMarkovPathLawFamily P) (hP' : IsMarkovPathLawFamily P')
    {π : S → S'} (hπ : Continuous π)
    (hmap : ∀ x : S, (P x).map (ContinuousMap.comp ⟨π, hπ⟩) = P' (π x))
    {β : ℝ} (hβ : 0 ≤ β) {v₀ : S' → ℝ} (hv₀_meas : Measurable v₀)
    (hv₀_mem : ∀ y, 0 ≤ v₀ y ∧ v₀ y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β (v₀ ∘ π) t x = fkppGeneralizedSolution P' β v₀ t (π x) := by
  let v := fkppGeneralizedSolution P' β v₀
  have hv := isFKPPGeneralizedSolution_fkppGeneralizedSolution hP' hβ hv₀_meas hv₀_mem
  let u : ℝ≥0 → S → ℝ := fun r z ↦ v r (π z)
  have hu_sol : IsFKPPGeneralizedSolution P β (v₀ ∘ π) u := by
    refine IsFKPPGeneralizedSolution.mk
      (hv.measurable.comp (measurable_fst.prodMk (hπ.measurable.comp measurable_snd)))
      (fun r z ↦ hv.bounds r (π z)) fun r z ↦ ?_
    dsimp only [u, v]
    rw [hv.fixed_eq r (π z), ← fkppFeynmanKacOp_comp_proj hπ hmap β hv₀_meas hv.measurable r z]
  have heq := eq_fkppGeneralizedSolution_of_isFKPPGeneralizedSolution hP hβ
    (hv₀_meas.comp hπ.measurable) (fun z ↦ hv₀_mem (π z)) hu_sol
  exact (congr_fun (congr_fun heq t) x).symm

/-- Pointwise initial-data form of `fkppGeneralizedSolution_comp_proj` when
`∀ x, u₀ x = v₀ (π x)`. -/
theorem fkppGeneralizedSolution_eq_of_proj [MeasurableSpace S] [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} {P' : S' → Measure C(ℝ≥0, S')}
    (hP : IsMarkovPathLawFamily P) (hP' : IsMarkovPathLawFamily P')
    {π : S → S'} (hπ : Continuous π)
    (hmap : ∀ x : S, (P x).map (ContinuousMap.comp ⟨π, hπ⟩) = P' (π x))
    {β : ℝ} (hβ : 0 ≤ β) {u₀ : S → ℝ} {v₀ : S' → ℝ}
    (hv₀_meas : Measurable v₀) (hv₀_mem : ∀ y, 0 ≤ v₀ y ∧ v₀ y ≤ 1)
    (hu₀_eq : ∀ x, u₀ x = v₀ (π x)) (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x = fkppGeneralizedSolution P' β v₀ t (π x) := by
  have hcomp : u₀ = v₀ ∘ π := funext hu₀_eq
  rw [hcomp, fkppGeneralizedSolution_comp_proj hP hP' hπ hmap hβ hv₀_meas hv₀_mem]

end FKPPProjectionIntertwining

/-! ### Stopping-time and intermediate-time dynamic programming -/

section FKPPStoppingTimeDynamicProgramming

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- For a generalized FKPP solution `u`, horizon `t`, measurable clamped stopping time
`clampedStopTime t τ`, and state `x` with `P x` finite, the stopped FKPP payoff is Bochner
integrable under `P x`. -/
theorem IsFKPPGeneralizedSolution.integrable_stopped_payoff
    {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ} {u : ℝ≥0 → S → ℝ}
    (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0)
    {τ : C(ℝ≥0, S) → ℝ≥0∞} (hσ_meas : Measurable (clampedStopTime t τ))
    (x : S) [IsFiniteMeasure (P x)] :
    Integrable (fun ω ↦ u (t - clampedStopTime t τ ω) (ω (clampedStopTime t τ ω)) *
      Real.exp (β * ∫ s in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
        (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))))) (P x) :=
  integrable_fkppStoppedPayoff (P x) β hu.measurable hu.bounds t hσ_meas (clampedStopTime_le t τ)

/-- Bochner integrability under `P x` of the stopped FKPP payoff for `fkppGeneralizedSolution`. -/
theorem integrable_fkppGeneralizedSolution_stopped
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞} (hσ_meas : Measurable (clampedStopTime t τ)) (x : S) :
    Integrable (fun ω ↦ fkppGeneralizedSolution P β u₀ (t - clampedStopTime t τ ω)
        (ω (clampedStopTime t τ ω)) *
      Real.exp (β * ∫ s in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
        (1 - fkppGeneralizedSolution P β u₀ (t - Real.toNNReal s)
          (ω (Real.toNNReal s))))) (P x) := by
  have := hP.isProbabilityMeasure x
  exact IsFKPPGeneralizedSolution.integrable_stopped_payoff
    (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem) t hσ_meas x

/-- Stopping-time dynamic-programming identity for any `IsFKPPGeneralizedSolution` when `P`
satisfies `HasStrongMarkovAt` at `clampedStopTime t τ`. -/
theorem IsFKPPGeneralizedSolution.eq_stopped_integral
    {P : S → Measure C(ℝ≥0, S)} {β : ℝ}
    {u₀ : S → ℝ} {M₀ : ℝ} (hu₀_meas : Measurable u₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞} (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S) :
    u t x = ∫ ω, u (t - clampedStopTime t τ ω) (ω (clampedStopTime t τ ω)) *
      Real.exp (β * ∫ s in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
        (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x := by
  -- Step 1: Define bounded measurable pre- and post-stopping functionals G and H.
  let σ := clampedStopTime t τ
  let G : ℝ≥0 × C(ℝ≥0, S) → ℝ := fun p ↦ Real.exp (β * ∫ r in (0 : ℝ)..((min p.1 t : ℝ≥0) : ℝ),
    (1 - u (t - Real.toNNReal r) (p.2 (Real.toNNReal r))))
  let H : ℝ≥0 × C(ℝ≥0, S) → ℝ := fun p ↦ u₀ (p.2 (t - p.1)) *
    Real.exp (β * ∫ r in (0 : ℝ)..((t - p.1 : ℝ≥0) : ℝ),
      (1 - u (t - p.1 - Real.toNNReal r) (p.2 (Real.toNNReal r))))
  have hG_meas : Measurable G := Real.continuous_exp.measurable.comp (measurable_const.mul
    (measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × C(ℝ≥0, S) ↦ ((min p.1 t : ℝ≥0) : ℝ))
      (NNReal.continuous_coe.measurable.comp (measurable_fst.min measurable_const))
      (fun _ ↦ NNReal.coe_nonneg _)
      (measurable_const.sub (hu.measurable.comp
        ((measurable_const.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
          ((continuous_eval.comp continuous_swap).measurable.comp
            ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)))))))
  have hH_meas : Measurable H := (measurable_fkppPathPayoff β hu₀_meas hu.measurable).comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hG_bdd : ∀ p, |G p| ≤ Real.exp (|β| * (t : ℝ)) := fun ⟨s, ω⟩ ↦ by
    dsimp only [G]; rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
    calc β * ∫ r in (0 : ℝ)..((min s t : ℝ≥0) : ℝ),
          (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))
        ≤ |β| * |∫ r in (0 : ℝ)..((min s t : ℝ≥0) : ℝ),
            (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |β| * ((min s t : ℝ≥0) : ℝ) := mul_le_mul_of_nonneg_left
          (abs_intervalIntegral_one_sub_fkpp_le hu.bounds t (min s t) ω) (abs_nonneg β)
      _ ≤ |β| * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) (abs_nonneg β)
  have hH_bdd : ∀ p, |H p| ≤ M₀ * Real.exp (|β| * (t : ℝ)) := fun ⟨s, ω⟩ ↦
    (abs_fkppPathPayoff_le β hu₀_bdd hu.bounds (t - s) ω).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self)
        (abs_nonneg β))) ((abs_nonneg _).trans (hu₀_bdd (ω 0))))
  -- Step 2: Factor the Feynman–Kac payoff at σ ω into G(σ ω, α_{σ ω} ω) * H(σ ω, θ_{σ ω} ω).
  have hG_stop : ∀ ω : C(ℝ≥0, S), G (σ ω, pathStop (σ ω) ω) =
      Real.exp (β * ∫ r in (0 : ℝ)..(σ ω : ℝ),
        (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) := fun ω ↦ by
    dsimp only [G]; rw [min_eq_left (clampedStopTime_le t τ ω)]; congr 2
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hr
    have hr_le : Real.toNNReal r ≤ σ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [min_eq_left hr_le]
  have hpath_split : ∀ ω : C(ℝ≥0, S), u₀ (ω t) * Real.exp (β * ∫ r in (0 : ℝ)..(t : ℝ),
      (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) =
      G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) := fun ω ↦ by
    have hσ_le : σ ω ≤ t := clampedStopTime_le t τ ω
    have hH_eq : H (σ ω, pathShift (σ ω) ω) = u₀ (ω t) * Real.exp (β * ∫ r in (σ ω : ℝ)..(t : ℝ),
          (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) := by
      dsimp only [H]
      rw [pathShift_apply, tsub_add_cancel_of_le hσ_le, ← shift_intervalIntegral_fkpp u ω hσ_le]
    rw [hG_stop ω, hH_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_sub_fkpp hu.measurable hu.bounds t ω 0 (σ ω : ℝ))
      (intervalIntegrable_one_sub_fkpp hu.measurable hu.bounds t ω (σ ω : ℝ) (t : ℝ)),
      mul_add, Real.exp_add]; ring
  -- Step 3: Apply strong Markov disintegration at σ and collapse the conditional expectation.
  rw [hu.fixed_eq t x, fkppFeynmanKacOp_apply]; simp_rw [hpath_split]
  rw [hSM.markov_integral x hG_meas hH_meas hG_bdd hH_bdd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hH_int : (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) = u (t - σ ω) (ω (σ ω)) := by
    rw [hu.fixed_eq (t - σ ω) (ω (σ ω)), fkppFeynmanKacOp_apply]
  dsimp only; rw [hG_stop ω, hH_int, mul_comm]

/-- Deterministic intermediate-time (`s ≤ t`) dynamic-programming identity for any
`IsFKPPGeneralizedSolution` under a Markov path law family `P`. -/
theorem IsFKPPGeneralizedSolution.eq_intermediate_integral
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ}
    {u₀ : S → ℝ} {M₀ : ℝ} (hu₀_meas : Measurable u₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u)
    {s t : ℝ≥0} (hst : s ≤ t) (x : S) :
    u t x = ∫ ω, u (t - s) (ω s) *
      Real.exp (β * ∫ r in (0 : ℝ)..(s : ℝ),
        (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x := by
  have hcl : clampedStopTime (S := S) t (fun _ ↦ (s : ℝ≥0∞)) = fun _ ↦ s :=
    funext (clampedStopTime_const_of_le hst)
  have hSM : HasStrongMarkovAt P (clampedStopTime t (fun _ ↦ (s : ℝ≥0∞))) :=
    hcl ▸ hP.hasStrongMarkovAt_const s
  have hres := IsFKPPGeneralizedSolution.eq_stopped_integral hu₀_meas hu₀_bdd hu t hSM x
  simp_rw [hcl] at hres; exact hres

/-- Stopping-time dynamic-programming identity for `fkppGeneralizedSolution P β u₀` when `P`
satisfies `HasStrongMarkovAt` at `clampedStopTime t τ`. -/
theorem fkppGeneralizedSolution_eq_stopped_integral
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞} (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S) :
    fkppGeneralizedSolution P β u₀ t x =
      ∫ ω, fkppGeneralizedSolution P β u₀ (t - clampedStopTime t τ ω)
          (ω (clampedStopTime t τ ω)) *
        Real.exp (β * ∫ s in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
          (1 - fkppGeneralizedSolution P β u₀ (t - Real.toNNReal s)
            (ω (Real.toNNReal s)))) ∂P x := by
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  exact IsFKPPGeneralizedSolution.eq_stopped_integral hu₀_meas hu₀_bdd
    (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem) t hSM x

/-- Deterministic intermediate-time (`s ≤ t`) dynamic-programming identity for
`fkppGeneralizedSolution P β u₀`. -/
theorem fkppGeneralizedSolution_eq_intermediate_integral
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) (x : S) :
    fkppGeneralizedSolution P β u₀ t x = ∫ ω, fkppGeneralizedSolution P β u₀ (t - s) (ω s) *
      Real.exp (β * ∫ r in (0 : ℝ)..(s : ℝ),
        (1 - fkppGeneralizedSolution P β u₀ (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x := by
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  exact IsFKPPGeneralizedSolution.eq_intermediate_integral hP hu₀_meas hu₀_bdd
    (isFKPPGeneralizedSolution_fkppGeneralizedSolution hP hβ hu₀_meas hu₀_mem) hst x

end FKPPStoppingTimeDynamicProgramming

end PaperLib.ProbabilityTheory
