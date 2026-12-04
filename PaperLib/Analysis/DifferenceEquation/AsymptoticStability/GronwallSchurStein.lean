/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Analysis.DifferenceEquation.LinearCasorati.CasoratiAbelVariation
public import PaperLib.Analysis.ODE.BihariOsgood
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Discrete Grönwall–Bihari Inequalities, Schur–Cohn–Jury Criteria, and Stein Lyapunov Stability

This module develops classical stability inequalities and algebraic matrix/polynomial stability
criteria for linear and nonlinear difference equations on `ℕ`, proved completely under standard
Lean axioms:

1. **Discrete Grönwall and Bihari–LaSalle inequalities**:
   `PaperLib.Analysis.DifferenceCalculus.discreteGronwall_multiplicative_le`, exponential and
   monotone forcing variants, `PaperLib.Analysis.DifferenceCalculus.discreteBihari_integral_le` on
   the canonical primitive `ODE.bihariPrimitive`, and its power-law specialization
   `PaperLib.Analysis.DifferenceCalculus.discreteBihari_rpow_le`.
2. **Schur–Cohn–Jury unit-disk root criteria**:
   `PaperLib.Analysis.DifferenceCalculus.schurCohn_quadratic_cubic_iff`, `Fin 2` and `Fin 3`
   companion-matrix Schur-stability characterizations, and necessary Jury positivity at `z = 1`.
3. **Stein discrete Lyapunov characterization**:
   `PaperLib.Analysis.DifferenceCalculus.discreteLyapunov_stein_stability_iff` characterizing
   complex Schur stability `spectralRadius ℂ A < 1` via unique positive-definite solutions of
   `Aᴴ * P * A - P = -Q`, together with its existential and real-matrix specializations.
-/

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Filter Finset Polynomial

namespace PaperLib.Analysis.DifferenceCalculus

/-! ### Discrete Grönwall and Bihari–LaSalle inequalities -/

section GronwallBihari

/-- **Multiplicative discrete Grönwall inequality**: if `0 ≤ β k` and
`u n ≤ α + ∑_{k < n} β k * u k` for all `n`, then `u n ≤ α * ∏_{k < n} (1 + β k)`. -/
theorem discreteGronwall_multiplicative_le {u β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k)
    (hu : ∀ n, u n ≤ α + ∑ k ∈ range n, β k * u k) (n : ℕ) :
    u n ≤ α * ∏ k ∈ range n, (1 + β k) := by
  let v : ℕ → ℝ := fun m ↦ α + ∑ k ∈ range m, β k * u k
  have hv : ∀ m, v m ≤ α * ∏ k ∈ range m, (1 + β k) := by
    intro m; induction m with
    | zero => simp [v]
    | succ m ih =>
      have hmul : β m * u m ≤ β m * v m := mul_le_mul_of_nonneg_left (hu m) (hβ m)
      have hstep : v (m + 1) ≤ (1 + β m) * v m := by
        dsimp only [v] at hmul ⊢; rw [sum_range_succ]; linarith
      exact hstep.trans <| (mul_le_mul_of_nonneg_left ih (by linarith [hβ m])).trans_eq <| by
        rw [prod_range_succ]; ring
  exact (hu n).trans (hv n)

/-- Exponential form of the discrete Grönwall inequality: `u n ≤ α * exp (∑_{k < n} β k)`. -/
theorem discreteGronwall_exp_le {u β : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hβ : ∀ k, 0 ≤ β k)
    (hu : ∀ n, u n ≤ α + ∑ k ∈ range n, β k * u k) (n : ℕ) :
    u n ≤ α * Real.exp (∑ k ∈ range n, β k) := by
  have hprod : ∀ m, ∏ k ∈ range m, (1 + β k) ≤ Real.exp (∑ k ∈ range m, β k) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, sum_range_succ, Real.exp_add]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (β m)])
        (by linarith [hβ m]) (Real.exp_pos _).le
  exact (discreteGronwall_multiplicative_le hβ hu n).trans (mul_le_mul_of_nonneg_left (hprod n) hα)

/-- Discrete Grönwall inequality with nondecreasing forcing `α : ℕ → ℝ`. -/
theorem discreteGronwall_monotone_le {u α β : ℕ → ℝ}
    (hα_mono : Monotone α) (hβ : ∀ k, 0 ≤ β k)
    (hu : ∀ n, u n ≤ α n + ∑ k ∈ range n, β k * u k) (n : ℕ) :
    u n ≤ α n * ∏ k ∈ range n, (1 + β k) := by
  let v : ℕ → ℝ := fun m ↦ α n + ∑ k ∈ range m, β k * u k
  have hv : ∀ m ≤ n, v m ≤ α n * ∏ k ∈ range m, (1 + β k) := by
    intro m hm; induction m with
    | zero => simp [v]
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      have hmul : β m * u m ≤ β m * v m :=
        mul_le_mul_of_nonneg_left ((hu m).trans (add_le_add (hα_mono hm_le) le_rfl)) (hβ m)
      have hstep : v (m + 1) ≤ (1 + β m) * v m := by
        dsimp only [v] at hmul ⊢; rw [sum_range_succ]; linarith
      exact hstep.trans <|
        (mul_le_mul_of_nonneg_left (ih hm_le) (by linarith [hβ m])).trans_eq <| by
          rw [prod_range_succ]; ring
  exact (hu n).trans (hv n le_rfl)

private lemma intervalIntegrable_inv_bihari {ω : ℝ → ℝ} {r₀ x y : ℝ}
    (hω_cont : ContinuousOn ω (Set.Ici r₀)) (hω_pos : ∀ s ∈ Set.Ici r₀, 0 < ω s)
    (hx : r₀ ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun s ↦ (ω s)⁻¹) MeasureTheory.volume x y := by
  have hsub : Set.uIcc x y ⊆ Set.Ici r₀ := by
    rw [Set.uIcc_of_le hxy]; exact fun s hs ↦ hx.trans hs.1
  exact ((hω_cont.mono hsub).inv₀ fun s hs ↦ (hω_pos s (hsub hs)).ne').intervalIntegrable

private lemma bihariPrimitive_mono_on_Ici {ω : ℝ → ℝ} {r₀ a b : ℝ}
    (hω_cont : ContinuousOn ω (Set.Ici r₀)) (hω_pos : ∀ s ∈ Set.Ici r₀, 0 < ω s)
    (ha : r₀ ≤ a) (hab : a ≤ b) :
    ODE.bihariPrimitive ω r₀ a ≤ ODE.bihariPrimitive ω r₀ b := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_bihari hω_cont hω_pos le_rfl ha)
    (intervalIntegrable_inv_bihari hω_cont hω_pos ha hab)
  have hnn : 0 ≤ ∫ s in a..b, (ω s)⁻¹ :=
    intervalIntegral.integral_nonneg hab fun s hs ↦ inv_nonneg.mpr (hω_pos s (ha.trans hs.1)).le
  rw [ODE.bihariPrimitive_def, ODE.bihariPrimitive_def]; linarith

/-- **Discrete Bihari–LaSalle nonlinear inequality**: if `ω` is continuous, nondecreasing, and
strictly positive on `[r₀, ∞)`, `r₀ ≤ c`, `0 ≤ β k`, `r₀ ≤ u k`, and
`u n ≤ c + ∑_{k < n} β k * ω (u k)` for all `n`, then
`ODE.bihariPrimitive ω r₀ (u n) ≤ ODE.bihariPrimitive ω r₀ c + ∑_{k < n} β k`. -/
theorem discreteBihari_integral_le {ω : ℝ → ℝ} {u β : ℕ → ℝ} {r₀ c : ℝ}
    (hω_cont : ContinuousOn ω (Set.Ici r₀)) (hω_mono : MonotoneOn ω (Set.Ici r₀))
    (hω_pos : ∀ s ∈ Set.Ici r₀, 0 < ω s) (hc : r₀ ≤ c) (hβ : ∀ k, 0 ≤ β k)
    (hu0 : ∀ k, r₀ ≤ u k) (hu : ∀ n, u n ≤ c + ∑ k ∈ range n, β k * ω (u k)) (n : ℕ) :
    ODE.bihariPrimitive ω r₀ (u n) ≤
      ODE.bihariPrimitive ω r₀ c + ∑ k ∈ range n, β k := by
  let v : ℕ → ℝ := fun m ↦ c + ∑ k ∈ range m, β k * ω (u k)
  have hv_r0 : ∀ m, r₀ ≤ v m := fun m ↦ by
    have hs : 0 ≤ ∑ k ∈ range m, β k * ω (u k) :=
      sum_nonneg fun k _ ↦ mul_nonneg (hβ k) (hω_pos (u k) (hu0 k)).le
    dsimp only [v]; linarith
  have hv_step : ∀ m, v m ≤ v (m + 1) := fun m ↦ by
    have ht : 0 ≤ β m * ω (u m) := mul_nonneg (hβ m) (hω_pos (u m) (hu0 m)).le
    dsimp only [v]; rw [sum_range_succ]; linarith
  have hv_G : ∀ m, ODE.bihariPrimitive ω r₀ (v m) ≤
      ODE.bihariPrimitive ω r₀ c + ∑ k ∈ range m, β k := fun m ↦ by
    induction m with
    | zero => simp [v]
    | succ m ih =>
      have hsplit : ODE.bihariPrimitive ω r₀ (v (m + 1)) =
          ODE.bihariPrimitive ω r₀ (v m) + ∫ s in v m..v (m + 1), (ω s)⁻¹ := by
        simpa [ODE.bihariPrimitive_def] using
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_inv_bihari hω_cont hω_pos le_rfl (hv_r0 m))
            (intervalIntegrable_inv_bihari hω_cont hω_pos (hv_r0 m) (hv_step m))).symm
      have hint_le : ∫ s in v m..v (m + 1), (ω s)⁻¹ ≤ ∫ _s in v m..v (m + 1), (ω (v m))⁻¹ :=
        intervalIntegral.integral_mono_on (hv_step m)
          (intervalIntegrable_inv_bihari hω_cont hω_pos (hv_r0 m) (hv_step m))
          intervalIntegrable_const fun s hs ↦
            inv_anti₀ (hω_pos (v m) (hv_r0 m)) (hω_mono (hv_r0 m) ((hv_r0 m).trans hs.1) hs.1)
      have hconst : ∫ _s in v m..v (m + 1), (ω (v m))⁻¹ = (v (m + 1) - v m) * (ω (v m))⁻¹ := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have hpos_vm : 0 < ω (v m) := hω_pos (v m) (hv_r0 m)
      have hstep_β : (v (m + 1) - v m) * (ω (v m))⁻¹ ≤ β m := by
        rw [show v (m + 1) - v m = β m * ω (u m) by dsimp only [v]; rw [sum_range_succ]; ring]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hω_mono (hu0 m) (hv_r0 m) (hu m)) (hβ m))
          (inv_nonneg.mpr hpos_vm.le)).trans_eq (by field_simp [hpos_vm.ne'])
      rw [hsplit, sum_range_succ]; linarith
  exact (bihariPrimitive_mono_on_Ici hω_cont hω_pos (hu0 n) (hu n)).trans (hv_G n)

/-- Power-law discrete Bihari–LaSalle corollary for `ω(s) = s ^ p` with `0 ≤ p < 1`. -/
theorem discreteBihari_rpow_le {u β : ℕ → ℝ} {r₀ c p : ℝ}
    (hr₀ : 0 < r₀) (hp0 : 0 ≤ p) (hp1 : p < 1) (hc : r₀ ≤ c) (hβ : ∀ k, 0 ≤ β k)
    (hu0 : ∀ k, r₀ ≤ u k) (hu : ∀ n, u n ≤ c + ∑ k ∈ range n, β k * (u k) ^ p) (n : ℕ) :
    (u n) ^ (1 - p) ≤ c ^ (1 - p) + (1 - p) * ∑ k ∈ range n, β k := by
  have hbih := discreteBihari_integral_le
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs).ne')
    (fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hr₀.le.trans ha) hab hp0)
    (fun s hs ↦ Real.rpow_pos_of_pos (lt_of_lt_of_le hr₀ hs) p) hc hβ hu0 hu n
  have hpos1p : 0 < 1 - p := by linarith
  have hprim : ∀ {x : ℝ}, r₀ ≤ x →
      ODE.bihariPrimitive (fun s : ℝ ↦ s ^ p) r₀ x =
        (x ^ (1 - p) - r₀ ^ (1 - p)) / (1 - p) := fun {x} hx ↦ by
    rw [ODE.bihariPrimitive_def]
    have hcongr : ∫ s in r₀..x, (s ^ p)⁻¹ = ∫ s in r₀..x, s ^ (-p) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hx] at hs; rw [Real.rpow_neg (lt_of_lt_of_le hr₀ hs.1).le]
    have hderiv : ∀ s ∈ Set.uIcc r₀ x,
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - p) / (1 - p)) (s ^ (-p)) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hx] at hs
      simpa [show 1 - p - 1 = -p by ring, mul_div_cancel_left₀ _ hpos1p.ne'] using
        (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (lt_of_lt_of_le hr₀ hs.1).ne')).div_const
          (1 - p)
    have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-p)) MeasureTheory.volume r₀ x := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hx]
      exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs.1).ne'
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div]
  dsimp only [id_eq] at hbih; rw [hprim (hu0 n), hprim hc] at hbih
  have hmul := mul_le_mul_of_nonneg_left hbih hpos1p.le; rw [mul_add] at hmul
  have hl : (1 - p) * ((u n ^ (1 - p) - r₀ ^ (1 - p)) / (1 - p)) =
      u n ^ (1 - p) - r₀ ^ (1 - p) := by field_simp [hpos1p.ne']
  have hr : (1 - p) * ((c ^ (1 - p) - r₀ ^ (1 - p)) / (1 - p)) =
      c ^ (1 - p) - r₀ ^ (1 - p) := by field_simp [hpos1p.ne']
  linarith

end GronwallBihari

/-! ### Schur–Cohn–Jury unit-disk root criteria and companion-matrix stability -/

section SchurCohnJury

/-- **Explicit Schur–Cohn–Jury unit-disk root criteria for quadratic and cubic real
polynomials**. -/
theorem schurCohn_quadratic_cubic_iff (a₂ a₁ a₀ : ℝ) :
    ((X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
        0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ ∧ |a₀| < 1) ∧
      ((X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
        0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧
          |a₀| < 1 ∧ |a₀ * a₂ - a₁| < 1 - a₀ ^ 2) :=
  ⟨Polynomial.hasRootsInUnitDisk_quadratic_iff a₁ a₀,
    Polynomial.hasRootsInUnitDisk_cubic_iff a₂ a₁ a₀⟩

/-- Exact Schur–Cohn–Jury criterion for the `2 × 2` companion matrix of
`x(n + 2) + a₁ x(n + 1) + a₀ x(n) = 0`. -/
theorem companionMatrix_finTwo_isSchurStable_iff (a₁ a₀ : ℝ) :
    (companionMatrix (fun (i : Fin 2) (_ : ℕ) ↦ ![a₀, a₁] i) 0).IsSchurStable ↔
      0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ ∧ |a₀| < 1 := by
  let M := companionMatrix (fun (i : Fin 2) (_ : ℕ) ↦ ![a₀, a₁] i) 0
  have htr : M.trace = -a₁ := by
    simp only [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [companionMatrix_apply_of_lt _ 0 (i := 0) (by decide) 0,
      companionMatrix_apply_last _ 0 (i := 1) (by decide) 1]; simp
  have hdet : M.det = a₀ := by
    simpa [M] using companionMatrix_det (k := 2) (by omega)
      (fun (i : Fin 2) (_ : ℕ) ↦ ![a₀, a₁] i) 0
  rw [Matrix.isSchurStable_fin_two_iff, htr, hdet]; ring_nf

/-- Characteristic polynomial of the `3 × 3` companion matrix of
`x(n + 3) + a₂ x(n + 2) + a₁ x(n + 1) + a₀ x(n) = 0`. -/
theorem charpoly_companionMatrix_finThree (a₂ a₁ a₀ : ℝ) :
    (companionMatrix (fun (i : Fin 3) (_ : ℕ) ↦ ![a₀, a₁, a₂] i) 0).charpoly =
      X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  let M := companionMatrix (fun (i : Fin 3) (_ : ℕ) ↦ ![a₀, a₁, a₂] i) 0
  have h0 : ∀ j : Fin 3, M 0 j = if j.1 = 1 then 1 else 0 :=
    fun j ↦ companionMatrix_apply_of_lt _ 0 (i := 0) (by decide) j
  have h1 : ∀ j : Fin 3, M 1 j = if j.1 = 2 then 1 else 0 :=
    fun j ↦ companionMatrix_apply_of_lt _ 0 (i := 1) (by decide) j
  have h2 : ∀ j : Fin 3, M 2 j = -![a₀, a₁, a₂] j :=
    fun j ↦ companionMatrix_apply_last _ 0 (i := 2) (by decide) j
  change M.charpoly = _
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, h0, h1, h2]; ring

/-- Exact Schur–Cohn–Jury criterion for the `3 × 3` companion matrix of
`x(n + 3) + a₂ x(n + 2) + a₁ x(n + 1) + a₀ x(n) = 0`. -/
theorem companionMatrix_finThree_isSchurStable_iff (a₂ a₁ a₀ : ℝ) :
    (companionMatrix (fun (i : Fin 3) (_ : ℕ) ↦ ![a₀, a₁, a₂] i) 0).IsSchurStable ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧
        |a₀| < 1 ∧ |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_companionMatrix_finThree,
    Polynomial.hasRootsInUnitDisk_cubic_iff]

/-- Necessary Jury condition at `z = 1`: every monic real polynomial with all roots in the open
unit disk satisfies `p(1) > 0`. -/
theorem jury_necessary_eval_one_pos {p : ℝ[X]} (hmonic : p.Monic) (hp : p.HasRootsInUnitDisk) :
    0 < p.eval 1 := by
  by_contra hle; push Not at hle
  have hlt : p.eval 1 < 0 := lt_of_le_of_ne hle hp.eval_one_ne_zero
  have hlim : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop := by
    by_cases hdeg : p.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg] at hlt
      simp only [eval_one] at hlt; linarith
    · have hpos : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]; exact_mod_cast Nat.pos_of_ne_zero hdeg
      exact Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hpos
        (by rw [hmonic.leadingCoeff]; positivity)
  obtain ⟨M, hM⟩ := ((tendsto_atTop.mp hlim 1).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨r, hrIcc, hr0⟩ :=
    intermediate_value_Icc hM.2 p.continuous.continuousOn ⟨hlt.le, by linarith [hM.1]⟩
  dsimp only at hr0
  have hroot : Polynomial.aeval (r : ℂ) p = 0 := by
    rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hr0, map_zero]
  have hrnorm : ‖(r : ℂ)‖ < 1 := (Polynomial.hasRootsInUnitDisk_iff.mp hp) (r : ℂ) hroot
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hrIcc.1])] at hrnorm
  linarith [hrIcc.1]

end SchurCohnJury

/-! ### Stein discrete Lyapunov equation `Aᴴ P A - P = -Q` and complex Schur stability -/

section SteinLyapunovComplex

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n]

/-- The complex discrete Stein–Lyapunov operator `P ↦ Aᴴ * P * A - P`. -/
def complexSteinOp (A P : Matrix n n ℂ) : Matrix n n ℂ := Aᴴ * P * A - P

theorem complexSteinOp_def (A P : Matrix n n ℂ) :
    complexSteinOp A P = Aᴴ * P * A - P := (rfl)

private lemma frobenius_norm_conjTranspose (M : Matrix n n ℂ) : ‖Mᴴ‖ = ‖M‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.conjTranspose_apply, norm_star]; rw [Finset.sum_comm]

private lemma hermitian_dotProduct_mulVec_im {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (x : n → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x)
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, star_star]
  calc
    ∑ i : n, (∑ j : n, star (x j) * star (M i j)) * x i
        = ∑ i : n, ∑ j : n, star (x j) * (Mᴴ j i * x i) :=
          sum_congr rfl fun i _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by simp [Matrix.conjTranspose_apply]; ring
    _ = ∑ j : n, star (x j) * ∑ i : n, M j i * x i := by
          rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by rw [hM.eq, mul_sum]

section WithDecidableEq
variable [DecidableEq n]

/-- The infinite complex Stein series `∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k)`. -/
noncomputable def complexSteinSeries (A Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k)

theorem complexSteinSeries_def (A Q : Matrix n n ℂ) :
    complexSteinSeries A Q = ∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k) := (rfl)

private lemma exists_frobenius_pow_bound_of_spectralRadius_lt_one
    {A : Matrix n n ℂ} (hρ : spectralRadius ℂ A < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
  have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hρ)
  have hgr0 : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
  let γ : ℝ := (gelfandRadius A + 1) / 2
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  have hγ_gt : gelfandRadius A < γ := by dsimp [γ]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_gelfandRadius A).eventually (Iio_mem_nhds hγ_gt))
  let N' := max N 1
  have htail : ∀ k ≥ N', ‖A ^ k‖ ≤ γ ^ k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hk))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (hN k (le_trans (le_max_left N 1) hk)).le hk_pos.le
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow; exact hpow
  let C : ℝ := 1 + ∑ k ∈ range N', ‖A ^ k‖ / γ ^ k
  have hsum_nn : 0 ≤ ∑ k ∈ range N', ‖A ^ k‖ / γ ^ k :=
    sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg (A ^ k)) (pow_nonneg hγ_mem.1.le k)
  refine ⟨C, by linarith, γ, hγ_mem, fun k ↦ ?_⟩
  by_cases hk : k < N'
  · have hterm := Finset.single_le_sum
      (fun j _ ↦ div_nonneg (norm_nonneg (A ^ j)) (pow_nonneg hγ_mem.1.le j)) (mem_range.mpr hk)
    exact (div_le_iff₀ (pow_pos hγ_mem.1 k)).mp (by linarith)
  · exact (htail k (Nat.le_of_not_lt hk)).trans
      (by simpa using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ C) (pow_nonneg hγ_mem.1.le k))

/-- Summability of the complex Stein series when `spectralRadius ℂ A < 1`. -/
theorem summable_complexSteinSeries {A : Matrix n n ℂ}
    (hρ : spectralRadius ℂ A < 1) (Q : Matrix n n ℂ) :
    Summable fun k : ℕ ↦ (Aᴴ ^ k) * Q * (A ^ k) := by
  obtain ⟨C, hC, γ, hγ, hpow⟩ := exists_frobenius_pow_bound_of_spectralRadius_lt_one hρ
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left
      (C * ‖Q‖ * C)) fun k ↦ ?_
  have hstar : ‖Aᴴ ^ k‖ = ‖A ^ k‖ := by
    rw [← Matrix.conjTranspose_pow, frobenius_norm_conjTranspose]
  calc
    ‖(Aᴴ ^ k) * Q * (A ^ k)‖ ≤ (‖Aᴴ ^ k‖ * ‖Q‖) * ‖A ^ k‖ :=
      (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    _ = ‖A ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by rw [hstar]
    _ ≤ (C * γ ^ k) * ‖Q‖ * (C * γ ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)) (hpow k) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC.le (pow_nonneg hγ.1.le k)) (norm_nonneg _))
    _ = (C * ‖Q‖ * C) * (γ ^ k * γ ^ k) := by ring
    _ = (C * ‖Q‖ * C) * (γ ^ 2) ^ k := by rw [← mul_pow, sq]

/-- The complex Stein series solves `Aᴴ * P * A - P = -Q` whenever `spectralRadius ℂ A < 1`. -/
theorem complexSteinOp_complexSteinSeries {A : Matrix n n ℂ}
    (hρ : spectralRadius ℂ A < 1) (Q : Matrix n n ℂ) :
    Aᴴ * complexSteinSeries A Q * A - complexSteinSeries A Q = -Q := by
  have hsum := summable_complexSteinSeries hρ Q
  have hmul : HasSum (fun k : ℕ ↦ Aᴴ * ((Aᴴ ^ k) * Q * (A ^ k)) * A)
      (Aᴴ * complexSteinSeries A Q * A) := by
    simpa [complexSteinSeries_def] using (hsum.hasSum.mul_left Aᴴ).mul_right A
  have hshift : complexSteinSeries A Q = Q + Aᴴ * complexSteinSeries A Q * A := by
    have hstep : (fun k : ℕ ↦ (Aᴴ ^ (k + 1)) * Q * (A ^ (k + 1))) =
        fun k : ℕ ↦ Aᴴ * ((Aᴴ ^ k) * Q * (A ^ k)) * A := by
      ext k; rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
    nth_rw 1 [complexSteinSeries_def]
    rw [hsum.tsum_eq_zero_add, pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, hstep,
      hmul.tsum_eq]
  nth_rw 2 [hshift]; abel

/-- Uniqueness of the solution to `Aᴴ * P * A - P = -Q` when `spectralRadius ℂ A < 1`. -/
theorem eq_complexSteinSeries_of_eq {A P Q : Matrix n n ℂ}
    (hρ : spectralRadius ℂ A < 1) (hPQ : Aᴴ * P * A - P = -Q) :
    P = complexSteinSeries A Q := by
  let D : Matrix n n ℂ := P - complexSteinSeries A Q
  have hD_fix : Aᴴ * D * A = D := by
    have hS := complexSteinOp_complexSteinSeries hρ Q
    dsimp only [D]; rw [Matrix.mul_sub, Matrix.sub_mul]
    exact sub_eq_zero.mp (by
      have h2 : (Aᴴ * P * A - P) - (Aᴴ * complexSteinSeries A Q * A - complexSteinSeries A Q) = 0 :=
        by rw [hPQ, hS, sub_self]
      rw [← h2]; abel)
  have hD_pow : ∀ k : ℕ, (Aᴴ ^ k) * D * (A ^ k) = D := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (Aᴴ ^ (k + 1)) * D * (A ^ (k + 1)) = (Aᴴ ^ k) * (Aᴴ * D * A) * (A ^ k) := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = D := by rw [hD_fix, ih]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    ((summable_complexSteinSeries hρ D).tendsto_atTop_zero.congr hD_pow))

/-- Positive definiteness of `complexSteinSeries A Q` when `Q.PosDef` and
`spectralRadius ℂ A < 1`. -/
theorem posDef_complexSteinSeries {A Q : Matrix n n ℂ}
    (hρ : spectralRadius ℂ A < 1) (hQ : Q.PosDef) :
    (complexSteinSeries A Q).PosDef := by
  have hsum := summable_complexSteinSeries hρ Q
  have hHerm : (complexSteinSeries A Q).IsHermitian := by
    let fH : Matrix n n ℂ →+ Matrix n n ℂ :=
      { toFun := Matrix.conjTranspose, map_zero' := Matrix.conjTranspose_zero,
        map_add' := Matrix.conjTranspose_add }
    have hcont : Continuous fH :=
      (continuous_id.matrix_transpose).matrix_map Complex.continuous_conj
    rw [Matrix.IsHermitian, complexSteinSeries_def]
    change fH (∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k)) = ∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k)
    rw [(hsum.hasSum.map fH hcont).tsum_eq.symm]
    exact tsum_congr fun k ↦ by
      change ((Aᴴ ^ k) * Q * (A ^ k))ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
        Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose, hQ.isHermitian.eq,
        Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hHerm, fun x hx ↦ ?_⟩
  let qf : Matrix n n ℂ →+ ℂ :=
    { toFun := fun M ↦ star x ⬝ᵥ (M *ᵥ x), map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add] }
  have hcont_qf : Continuous qf := by
    change Continuous fun M : Matrix n n ℂ ↦ star x ⬝ᵥ (M *ᵥ x)
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hterm : ∀ k : ℕ, star x ⬝ᵥ (((Aᴴ ^ k) * Q * (A ^ k)) *ᵥ x) =
      star ((A ^ k) *ᵥ x) ⬝ᵥ (Q *ᵥ ((A ^ k) *ᵥ x)) := fun k ↦ by
    rw [← Matrix.conjTranspose_pow, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hre_sum : HasSum (fun k : ℕ ↦ (star ((A ^ k) *ᵥ x) ⬝ᵥ (Q *ᵥ ((A ^ k) *ᵥ x))).re)
      (star x ⬝ᵥ (complexSteinSeries A Q *ᵥ x)).re :=
    ((hsum.hasSum.map qf hcont_qf).map Complex.reCLM.toLinearMap.toAddMonoidHom
      Complex.reCLM.continuous).congr_fun fun k ↦ congrArg Complex.re (hterm k).symm
  have hre_pos : 0 < (star x ⬝ᵥ (complexSteinSeries A Q *ᵥ x)).re := by
    rw [← hre_sum.tsum_eq, hre_sum.summable.tsum_eq_zero_add]
    have h0 : 0 < (star x ⬝ᵥ (Q *ᵥ x)).re :=
      (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx)).1
    have htail : 0 ≤ ∑' k : ℕ, (star ((A ^ (k + 1)) *ᵥ x) ⬝ᵥ (Q *ᵥ ((A ^ (k + 1)) *ᵥ x))).re :=
      tsum_nonneg fun k ↦
        (Complex.le_def.mp
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.PosDef.posSemidef hQ)).2 _)).1
    simp only [pow_zero, Matrix.one_mulVec]; linarith
  exact Complex.lt_def.mpr ⟨hre_pos, (hermitian_dotProduct_mulVec_im hHerm x).symm⟩

end WithDecidableEq

/-- **Stein discrete Lyapunov theorem (complex existential form)**. -/
theorem discreteLyapunov_stein_exists_iff (A : Matrix n n ℂ) :
    spectralRadius ℂ A < 1 ↔
      ∃ P Q : Matrix n n ℂ, P.PosDef ∧ Q.PosDef ∧ Aᴴ * P * A - P = -Q := by
  classical
  constructor
  · intro hρ
    exact ⟨complexSteinSeries A 1, 1, posDef_complexSteinSeries hρ Matrix.PosDef.one,
      Matrix.PosDef.one, complexSteinOp_complexSteinSeries hρ 1⟩
  · rintro ⟨P, Q, hP, hQ, hStein⟩
    have hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 := fun μ hμ ↦ by
      obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hquad : star v ⬝ᵥ ((Aᴴ * P * A - P) *ᵥ v) = -(star v ⬝ᵥ (Q *ᵥ v)) := by
        rw [hStein, Matrix.neg_mulVec, dotProduct_neg]
      have hlhs : star v ⬝ᵥ ((Aᴴ * P * A - P) *ᵥ v) =
          (((‖μ‖ : ℂ) ^ 2) - 1) * (star v ⬝ᵥ (P *ᵥ v)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hAv, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hAv,
          Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, show μ * star μ = (‖μ‖ : ℂ) ^ 2 by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
        ring
      have hre := congrArg Complex.re (hlhs.symm.trans hquad)
      have hP_re : 0 < (star v ⬝ᵥ (P *ᵥ v)).re :=
        (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hv_ne)).1
      have hQ_re : 0 < (star v ⬝ᵥ (Q *ᵥ v)).re :=
        (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hv_ne)).1
      have hre_lhs : ((((‖μ‖ : ℂ) ^ 2) - 1) * (star v ⬝ᵥ (P *ᵥ v))).re =
          (‖μ‖ ^ 2 - 1) * (star v ⬝ᵥ (P *ᵥ v)).re := by
        simp [Complex.mul_re, hermitian_dotProduct_mulVec_im hP.isHermitian v, sq]
      rw [hre_lhs, Complex.neg_re] at hre
      have hsq_lt : ‖μ‖ ^ 2 < 1 := by nlinarith
      nlinarith [norm_nonneg μ]
    by_cases hn : Nonempty n
    · simpa using spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
    · have _ : IsEmpty n := not_nonempty_iff.mp hn
      simp [spectralRadius]

/-- **Stein discrete Lyapunov characterization of Schur stability**: for finite `n` and
`A : Matrix n n ℂ`, `spectralRadius ℂ A < 1` if and only if for every positive-definite `Q`,
`Aᴴ * P * A - P = -Q` admits a unique positive-definite solution `P`. -/
theorem discreteLyapunov_stein_stability_iff (A : Matrix n n ℂ) :
    spectralRadius ℂ A < 1 ↔
      ∀ Q : Matrix n n ℂ, Q.PosDef → ∃! P : Matrix n n ℂ, Aᴴ * P * A - P = -Q ∧ P.PosDef := by
  classical
  constructor
  · intro hρ Q hQ
    exact ⟨complexSteinSeries A Q,
      ⟨complexSteinOp_complexSteinSeries hρ Q, posDef_complexSteinSeries hρ hQ⟩,
      fun P ⟨hPQ, _⟩ ↦ eq_complexSteinSeries_of_eq hρ hPQ⟩
  · intro hall
    obtain ⟨P, ⟨hPeq, hPpos⟩, _⟩ := hall 1 Matrix.PosDef.one
    exact (discreteLyapunov_stein_exists_iff A).mpr ⟨P, 1, hPpos, Matrix.PosDef.one, hPeq⟩

/-- Real specialization of the Stein discrete Lyapunov theorem. -/
theorem discreteLyapunov_stein_real_stability_iff [Nonempty n] (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃! P : Matrix n n ℝ, Aᵀ * P * A - P = -Q ∧ P.PosDef := by
  classical
  rw [← Matrix.isSchurStable_iff_spectralRadius_lt_one,
    Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap]
  refine forall₂_congr fun Q _ ↦ existsUnique_congr fun P ↦ ?_
  rw [Matrix.steinLinearMap_apply]
  exact ⟨fun ⟨h, hP⟩ ↦ ⟨by rw [← h]; abel, hP⟩,
    fun ⟨h, hP⟩ ↦ ⟨by rw [← neg_neg Q, ← h]; abel, hP⟩⟩

end SteinLyapunovComplex

/-! ### Concrete stability witnesses -/

section Witnesses

/-- Concrete `2 × 2` companion-matrix Schur-stability witness
(`x_{n+2} - (1/2) x_{n+1} + (1/8) x_n = 0`). -/
private theorem witness_companionMatrix_finTwo_schurStable :
    (companionMatrix (fun (i : Fin 2) (_ : ℕ) ↦ ![((1 : ℝ) / 8), -(1 / 2)] i) 0).IsSchurStable := by
  rw [companionMatrix_finTwo_isSchurStable_iff]; norm_num

/-- Concrete `2 × 2` complex Stein–Lyapunov witness for `A = (1 / 2) • I₂` with explicit
solution `P = (4 / 3) • I₂` to `Aᴴ P A - P = -I₂`. -/
private theorem witness_complexStein_halfIdentity :
    spectralRadius ℂ (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) < 1 := by
  rw [discreteLyapunov_stein_exists_iff]
  refine ⟨(4 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 1, ?_, Matrix.PosDef.one, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
      fun x hx ↦ ?_⟩
    have h1 := Complex.lt_def.mp
      ((Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.one (n := Fin 2) (R := ℂ))).2 hx)
    simp only [Complex.zero_re, Complex.zero_im] at h1
    have hval : star x ⬝ᵥ (((4 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x) =
        (4 / 3 : ℂ) * (star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) := by
      simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hre43 : ((4 / 3 : ℂ)).re = 4 / 3 := by norm_num
    have him43 : ((4 / 3 : ℂ)).im = 0 := by norm_num
    rw [hval, Complex.lt_def]; simp only [Complex.zero_re, Complex.zero_im]
    exact ⟨by rw [Complex.mul_re, hre43, him43]; linarith [h1.1, h1.2],
      by rw [Complex.mul_im, hre43, him43]; linarith [h1.2]⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end Witnesses

end PaperLib.Analysis.DifferenceCalculus

end
