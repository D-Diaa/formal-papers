/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automorphic Green Function Boundary Asymptotics and Kudla–Bruinier Regularization

This module develops boundary asymptotics on the complex unit-ball model
`B_d ≃ U(d, 1) / (U(d) × U(1))`, global logarithmic growth estimates and Kudla–Bruinier
singularity comparisons along special divisors, and exact closed-form Kudla–Bruinier radial
integrals and dimension-`1` cutoff regularizations, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complex-ball boundary geometry and automorphic Green decay off `∂Z(v)` (`ballSqNorm`,
   `ballBoundaryGap`)**: Proves exact boundary decay `Φ_harm(v, ballLift z) = O((1 - |z|²)^d)`
   and super-exponential decay `Φ_K(v, ballLift z) = O((1 - |z|²) exp(-c / (1 - |z|²)))` away
   from the boundary trace `∂Z(v)`, together with divisor-level boundary bounds and filter limits.
2. **Global logarithmic growth estimates and Kudla–Bruinier singularity comparison**: Proves
   sharp two-sided logarithmic sandwiches for `bruinierHarmonicGreen d` and `expIntegralOne`,
   ball-model logarithmic growth bounds along `∂B_d ∩ ∂Z(v)`, and exact cancellation of
   logarithmic singularities in `specialKudlaGreen v z - specialHarmonicGreen v z` across `Z(v)`
   and weighted divisors `Z(S)`.
3. **Kudla–Bruinier radial integrals and dimension-`1` cutoff regularization
   (`bruinierDimOneTrunc`, `kudlaBruinierCutoffReg`)**: Proves the exact closed-form integrals
   `∫₀^∞ E₁(α u) du = 1 / α`, `∫₀^∞ G_d(u) / (1 + u)^{d + 1} du = (H_{2d - 1} - H_{d - 1}) / d`
   for all `d ≥ 1`, `∫₀^∞ G_d(u) du = 1 / (d - 1)` for all `d ≥ 2`, the exact dimension-`1`
   cutoff regularization `∫₀^T G_1(u) du - log T → 1`, and compatibility with
   `borcherdsTruncConst` and `borcherdsMellinConst`.

## References

* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapters 2–3.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

automorphic Green function, boundary asymptotics, complex unit ball, Bergman radial integral,
logarithmic growth, Kudla-Bruinier regularization
-/

public noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open PaperLib.BorcherdsSingularLift
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.SpecialDivisorGreen
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic

/-! ### 1. Complex-Ball Boundary Geometry and Automorphic Green Decay off `∂Z(v)` -/

section BoundaryAsymptotics

private lemma specialCycleParam_eq_div {d : ℕ} (v z : Fin (d + 1) → ℂ) :
    specialCycleParam v z = ‖hermForm z v‖ ^ 2 / (hermNormSq v * (-hermNormSq z)) :=
  rfl

private lemma divisorHarmonicGreen_eq_sum {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorHarmonicGreen S wt vec z = ∑ i ∈ S, wt i * specialHarmonicGreen (vec i) z :=
  rfl

private lemma divisorKudlaGreen_eq_sum {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorKudlaGreen S wt vec z = ∑ i ∈ S, wt i * specialKudlaGreen (vec i) z :=
  rfl

/-- Squared Euclidean norm `|z|² = ∑_{i < d} ‖z_i‖²` on `ℂ^d`. -/
@[expose]
def ballSqNorm {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖z i‖ ^ 2

/-- Defining formula for `ballSqNorm`. -/
theorem ballSqNorm_def {d : ℕ} (z : Fin d → ℂ) :
    ballSqNorm z = ∑ i : Fin d, ‖z i‖ ^ 2 :=
  rfl

/-- Non-negativity of `ballSqNorm z`. -/
theorem ballSqNorm_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ ballSqNorm z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-vector evaluation of `ballSqNorm`. -/
@[simp]
theorem ballSqNorm_zero {d : ℕ} : ballSqNorm (0 : Fin d → ℂ) = 0 := by
  simp [ballSqNorm]

/-- Boundary distance gap `1 - |z|²` measuring proximity to the Shilov/topological boundary `∂B_d`
of the open complex unit ball `B_d = {z ∈ ℂ^d | |z|² < 1}`. -/
@[expose]
def ballBoundaryGap {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  1 - ballSqNorm z

/-- Defining formula for `ballBoundaryGap`. -/
theorem ballBoundaryGap_def {d : ℕ} (z : Fin d → ℂ) :
    ballBoundaryGap z = 1 - ballSqNorm z :=
  rfl

/-- Origin evaluation `ballBoundaryGap 0 = 1`. -/
@[simp]
theorem ballBoundaryGap_zero {d : ℕ} : ballBoundaryGap (0 : Fin d → ℂ) = 1 := by
  simp [ballBoundaryGap]

/-- Identification `-hermNormSq (ballLift z) = ballBoundaryGap z`. -/
theorem neg_hermNormSq_ballLift_eq_boundaryGap {d : ℕ} (z : Fin d → ℂ) :
    -hermNormSq (ballLift z) = ballBoundaryGap z := by
  rw [hermNormSq_ballLift, ballBoundaryGap_def, ballSqNorm_def]
  ring

/-- Open unit-ball characterization: `0 < ballBoundaryGap z ↔ hermNormSq (ballLift z) < 0`. -/
theorem ballBoundaryGap_pos_iff {d : ℕ} (z : Fin d → ℂ) :
    0 < ballBoundaryGap z ↔ hermNormSq (ballLift z) < 0 := by
  rw [← neg_hermNormSq_ballLift_eq_boundaryGap]
  constructor <;> intro h <;> linarith

/-- Upper bound `ballBoundaryGap z ≤ 1` on `ℂ^d`. -/
theorem ballBoundaryGap_le_one {d : ℕ} (z : Fin d → ℂ) : ballBoundaryGap z ≤ 1 := by
  rw [ballBoundaryGap_def]
  linarith [ballSqNorm_nonneg z]

/-- Transverse special-divisor parameter on the complex unit ball `B_d`:
`R(v, ballLift z) = ‖⟨ballLift z, v⟩‖² / (q(v) * (1 - |z|²))`. -/
theorem specialCycleParam_ballLift_eq {d : ℕ} (v : Fin (d + 1) → ℂ) (z : Fin d → ℂ) :
    specialCycleParam v (ballLift z) =
      ‖hermForm (ballLift z) v‖ ^ 2 / (hermNormSq v * ballBoundaryGap z) := by
  rw [specialCycleParam_eq_div, neg_hermNormSq_ballLift_eq_boundaryGap]

/-- Boundary lower bound for `specialCycleParam`: whenever `‖⟨ballLift z, v⟩‖ ≥ δ > 0`,
`R(v, ballLift z) ≥ δ² / (q(v) * (1 - |z|²))`. -/
theorem specialCycleParam_ge_of_boundaryGap {d : ℕ} {v : Fin (d + 1) → ℂ} {z : Fin d → ℂ} {δ : ℝ}
    (hv : 0 < hermNormSq v) (hz : 0 < ballBoundaryGap z) (hδ : 0 ≤ δ)
    (hnorm : δ ≤ ‖hermForm (ballLift z) v‖) :
    δ ^ 2 / (hermNormSq v * ballBoundaryGap z) ≤ specialCycleParam v (ballLift z) := by
  rw [specialCycleParam_ballLift_eq]
  have hden : 0 < hermNormSq v * ballBoundaryGap z := mul_pos hv hz
  exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (hermForm (ballLift z) v)])
    hnorm) hden.le

/-- **Boundary Polynomial Decay of `specialHarmonicGreen` off `∂Z(v)`**: whenever `d ≥ 1` and
`‖⟨ballLift z, v⟩‖ ≥ δ > 0` on `B_d`,
`Φ_harm(v, ballLift z) ≤ ((q(v) / δ²)^d / d) * (1 - |z|²)^d`. -/
theorem specialHarmonicGreen_le_boundaryGap_pow {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → ℂ}
    {z : Fin d → ℂ} {δ : ℝ} (hv : 0 < hermNormSq v) (hz : 0 < ballBoundaryGap z) (hδ : 0 < δ)
    (hnorm : δ ≤ ‖hermForm (ballLift z) v‖) :
    specialHarmonicGreen v (ballLift z) ≤
      (hermNormSq v / δ ^ 2) ^ d / (d : ℝ) * ballBoundaryGap z ^ d := by
  have hge := specialCycleParam_ge_of_boundaryGap hv hz hδ.le hnorm
  have hR0 : 0 < δ ^ 2 / (hermNormSq v * ballBoundaryGap z) := by positivity
  have hR_pos : 0 < specialCycleParam v (ballLift z) := lt_of_lt_of_le hR0 hge
  have h1 : specialHarmonicGreen v (ballLift z) ≤
      1 / ((d : ℝ) * specialCycleParam v (ballLift z) ^ d) := by
    rw [specialHarmonicGreen_eq]
    exact bruinierHarmonicGreen_le_inv_pow hd hR_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have h2 : 1 / ((d : ℝ) * specialCycleParam v (ballLift z) ^ d) ≤
      1 / ((d : ℝ) * (δ ^ 2 / (hermNormSq v * ballBoundaryGap z)) ^ d) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hge d) hd_pos.le)
  have hrew :
      1 / ((d : ℝ) * (δ ^ 2 / (hermNormSq v * ballBoundaryGap z)) ^ d) =
        (hermNormSq v / δ ^ 2) ^ d / (d : ℝ) * ballBoundaryGap z ^ d := by
    rw [div_pow, mul_pow, div_pow]
    have hδ_ne : δ ^ 2 ^ d ≠ 0 := by positivity
    have hq_ne : hermNormSq v ^ d ≠ 0 := by positivity
    have hg_ne : ballBoundaryGap z ^ d ≠ 0 := by positivity
    field_simp [hd_pos.ne', hδ_ne, hq_ne, hg_ne]
  exact h1.trans (h2.trans_eq hrew)

/-- **Boundary Super-Exponential Decay of `specialKudlaGreen` off `∂Z(v)`**: whenever
`‖⟨ballLift z, v⟩‖ ≥ δ > 0` on `B_d`,
`Φ_K(v, ballLift z) ≤ ((1 - |z|²) / (2π δ²)) * exp(-2π δ² / (1 - |z|²))`. -/
theorem specialKudlaGreen_le_boundaryGap_exp {d : ℕ} {v : Fin (d + 1) → ℂ} {z : Fin d → ℂ} {δ : ℝ}
    (hv : 0 < hermNormSq v) (hz : 0 < ballBoundaryGap z) (hδ : 0 < δ)
    (hnorm : δ ≤ ‖hermForm (ballLift z) v‖) :
    specialKudlaGreen v (ballLift z) ≤
      (ballBoundaryGap z / (2 * Real.pi * δ ^ 2)) *
        Real.exp (-(2 * Real.pi * δ ^ 2 / ballBoundaryGap z)) := by
  rw [specialKudlaGreen_eq_expIntegralOne_div hv, neg_hermNormSq_ballLift_eq_boundaryGap]
  set t₀ : ℝ := 2 * Real.pi * δ ^ 2 / ballBoundaryGap z
  set t : ℝ := 2 * Real.pi * ‖hermForm (ballLift z) v‖ ^ 2 / ballBoundaryGap z
  have ht₀ : 0 < t₀ := by positivity
  have hle : t₀ ≤ t := by
    dsimp [t₀, t]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (hermForm (ballLift z) v)])
        hnorm) (by positivity)) hz.le
  have ht : 0 < t := lt_of_lt_of_le ht₀ hle
  have hmono : expIntegralOne t ≤ expIntegralOne t₀ := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (expIntegralOne_strictAntiOn ht₀ ht hlt).le
  have hbd : expIntegralOne t₀ ≤ Real.exp (-t₀) / t₀ := expIntegralOne_le_exp_div ht₀
  have hrew : Real.exp (-t₀) / t₀ =
      (ballBoundaryGap z / (2 * Real.pi * δ ^ 2)) *
        Real.exp (-(2 * Real.pi * δ ^ 2 / ballBoundaryGap z)) := by
    dsimp [t₀]
    field_simp [Real.pi_ne_zero, hδ.ne', hz.ne']
  exact (hmono.trans hbd).trans_eq hrew

/-- **Boundary Vanishing of `specialHarmonicGreen` off `∂Z(v)`**: along any filter `l` approaching
`∂B_d` (`ballBoundaryGap (z t) → 0⁺`) while remaining bounded away from `∂Z(v)`
(`‖⟨ballLift (z t), v⟩‖ ≥ δ > 0`), `specialHarmonicGreen v (ballLift (z t)) → 0`. -/
theorem tendsto_specialHarmonicGreen_boundary_zero {α : Type*} {l : Filter α} {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → ℂ} {z : α → Fin d → ℂ} {δ : ℝ} (hv : 0 < hermNormSq v) (hδ : 0 < δ)
    (hgap : Tendsto (fun t ↦ ballBoundaryGap (z t)) l (𝓝[>] 0))
    (hnorm : ∀ᶠ t in l, δ ≤ ‖hermForm (ballLift (z t)) v‖) :
    Tendsto (fun t ↦ specialHarmonicGreen v (ballLift (z t))) l (𝓝 0) := by
  have hgap_pos : ∀ᶠ t in l, 0 < ballBoundaryGap (z t) := hgap.eventually self_mem_nhdsWithin
  have hgap0 : Tendsto (fun t ↦ ballBoundaryGap (z t)) l (𝓝 0) :=
    hgap.mono_right nhdsWithin_le_nhds
  have hup : Tendsto (fun t ↦ (hermNormSq v / δ ^ 2) ^ d / (d : ℝ) * ballBoundaryGap (z t) ^ d)
      l (𝓝 0) := by
    have hpow : Tendsto (fun t ↦ ballBoundaryGap (z t) ^ d) l (𝓝 0) := by
      simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hd)] using hgap0.pow d
    simpa only [mul_zero] using hpow.const_mul ((hermNormSq v / δ ^ 2) ^ d / (d : ℝ))
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hgap_pos, hnorm] with t hgt hnt
    have hne : hermForm (ballLift (z t)) v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hnt)
    exact (specialHarmonicGreen_pos hd hv ((ballBoundaryGap_pos_iff (z t)).mp hgt) hne).le
  · filter_upwards [hgap_pos, hnorm] with t hgt hnt
    exact specialHarmonicGreen_le_boundaryGap_pow hd hv hgt hδ hnt

/-- **Boundary Vanishing of `specialKudlaGreen` off `∂Z(v)`**: along any filter `l` approaching
`∂B_d` while bounded away from `∂Z(v)`, `specialKudlaGreen v (ballLift (z t)) → 0`. -/
theorem tendsto_specialKudlaGreen_boundary_zero {α : Type*} {l : Filter α} {d : ℕ}
    {v : Fin (d + 1) → ℂ} {z : α → Fin d → ℂ} {δ : ℝ} (hv : 0 < hermNormSq v) (hδ : 0 < δ)
    (hgap : Tendsto (fun t ↦ ballBoundaryGap (z t)) l (𝓝[>] 0))
    (hnorm : ∀ᶠ t in l, δ ≤ ‖hermForm (ballLift (z t)) v‖) :
    Tendsto (fun t ↦ specialKudlaGreen v (ballLift (z t))) l (𝓝 0) := by
  have hgap_pos : ∀ᶠ t in l, 0 < ballBoundaryGap (z t) := hgap.eventually self_mem_nhdsWithin
  have hgap0 : Tendsto (fun t ↦ ballBoundaryGap (z t)) l (𝓝 0) :=
    hgap.mono_right nhdsWithin_le_nhds
  have hup : Tendsto (fun t ↦ ballBoundaryGap (z t) / (2 * Real.pi * δ ^ 2)) l (𝓝 0) := by
    simpa only [zero_div] using hgap0.div_const (2 * Real.pi * δ ^ 2)
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hgap_pos, hnorm] with t hgt hnt
    have hne : hermForm (ballLift (z t)) v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hnt)
    exact (specialKudlaGreen_pos hv ((ballBoundaryGap_pos_iff (z t)).mp hgt) hne).le
  · filter_upwards [hgap_pos, hnorm] with t hgt hnt
    have h1 := specialKudlaGreen_le_boundaryGap_exp hv hgt hδ hnt
    have hexp_le : Real.exp (-(2 * Real.pi * δ ^ 2 / ballBoundaryGap (z t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (div_nonneg hgt.le (by positivity : 0 ≤ 2 * Real.pi * δ ^ 2))
    linarith

/-- **Divisor-Level Boundary Polynomial Decay** for `divisorHarmonicGreen` off `∂Z(S)`. -/
theorem divisorHarmonicGreen_le_boundaryGap_pow {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (S : Finset ι)
    {wt : ι → ℝ} (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) {z : Fin d → ℂ} {δ : ℝ}
    (hz : 0 < ballBoundaryGap z) (hδ : 0 < δ)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i))
    (hnorm : ∀ i ∈ S, δ ≤ ‖hermForm (ballLift z) (vec i)‖) :
    divisorHarmonicGreen S wt vec (ballLift z) ≤
      (∑ i ∈ S, wt i * (hermNormSq (vec i) / δ ^ 2) ^ d / (d : ℝ)) * ballBoundaryGap z ^ d := by
  rw [divisorHarmonicGreen_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 := specialHarmonicGreen_le_boundaryGap_pow hd (hpos i hi) hz hδ (hnorm i hi)
  have h2 := mul_le_mul_of_nonneg_left h1 (hwt i hi)
  calc wt i * specialHarmonicGreen (vec i) (ballLift z)
      ≤ wt i * ((hermNormSq (vec i) / δ ^ 2) ^ d / (d : ℝ) * ballBoundaryGap z ^ d) := h2
    _ = wt i * (hermNormSq (vec i) / δ ^ 2) ^ d / (d : ℝ) * ballBoundaryGap z ^ d := by ring

/-- **Divisor-Level Boundary Super-Exponential Decay** for `divisorKudlaGreen` off `∂Z(S)`. -/
theorem divisorKudlaGreen_le_boundaryGap_exp {ι : Type*} {d : ℕ} (S : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) {z : Fin d → ℂ} {δ : ℝ}
    (hz : 0 < ballBoundaryGap z) (hδ : 0 < δ)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i))
    (hnorm : ∀ i ∈ S, δ ≤ ‖hermForm (ballLift z) (vec i)‖) :
    divisorKudlaGreen S wt vec (ballLift z) ≤
      (∑ i ∈ S, wt i) * (ballBoundaryGap z / (2 * Real.pi * δ ^ 2)) *
        Real.exp (-(2 * Real.pi * δ ^ 2 / ballBoundaryGap z)) := by
  rw [divisorKudlaGreen_eq_sum, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (specialKudlaGreen_le_boundaryGap_exp (hpos i hi) hz hδ (hnorm i hi)) (hwt i hi)

end BoundaryAsymptotics

/-! ### 2. Logarithmic Growth Estimates and Kudla–Bruinier Singularity Comparison -/

section LogarithmicGrowthAndComparison

private lemma bruinierHarmonicGreen_eq_sub_sum (d : ℕ) (u : ℝ) :
    bruinierHarmonicGreen d u =
      Real.log ((1 + u) / u) -
        ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1)) :=
  rfl

private lemma harmonicNumber_eq_sum (n : ℕ) :
    harmonicNumber n = ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
  rfl

/-- Global upper logarithmic bound `bruinierHarmonicGreen d u ≤ log((1 + u) / u)` for `u > 0`. -/
theorem bruinierHarmonicGreen_le_log_div (d : ℕ) {u : ℝ} (hu : 0 < u) :
    bruinierHarmonicGreen d u ≤ Real.log ((1 + u) / u) := by
  rw [bruinierHarmonicGreen_eq_sub_sum]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (d - 1),
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- **Sharp Two-Sided Logarithmic Sandwich for `bruinierHarmonicGreen d`** (`d ≥ 1`, `u > 0`):
`-log u - H_{d - 1} ≤ G_d(u) ≤ -log u - H_{d - 1} + d * u`. -/
theorem bruinierHarmonicGreen_log_sandwich {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    -Real.log u - harmonicNumber (d - 1) ≤ bruinierHarmonicGreen d u ∧
      bruinierHarmonicGreen d u ≤ -Real.log u - harmonicNumber (d - 1) + (d : ℝ) * u := by
  have hup : bruinierHarmonicGreen d u ≤ -Real.log u - harmonicNumber (d - 1) + (d : ℝ) * u := by
    have hbd := (abs_le.mp (abs_bruinierHarmonicGreen_add_log_add_harmonic_le hd hu)).2
    linarith
  have hlow : -Real.log u - harmonicNumber (d - 1) ≤ bruinierHarmonicGreen d u := by
    have hu1 : 0 < 1 + u := by linarith
    have hlog : Real.log ((1 + u) / u) + Real.log u = Real.log (1 + u) := by
      rw [Real.log_div hu1.ne' hu.ne']; ring
    have hdecomp :
        bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1) =
          Real.log (1 + u) +
            ∑ j ∈ Finset.range (d - 1), (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
      rw [bruinierHarmonicGreen_eq_sub_sum, harmonicNumber_eq_sum]
      rw [show Real.log ((1 + u) / u) -
            (∑ j ∈ Finset.range (d - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1))) +
            Real.log u + ∑ j ∈ Finset.range (d - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
          (Real.log ((1 + u) / u) + Real.log u) +
            ((∑ j ∈ Finset.range (d - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) -
              ∑ j ∈ Finset.range (d - 1),
                (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (1 + u) ^ (j + 1))) by ring,
        hlog, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp_ne : (1 + u) ^ (j + 1) ≠ 0 := by positivity
      field_simp [hj_ne, hp_ne]
    have hnn : 0 ≤ Real.log (1 + u) +
        ∑ j ∈ Finset.range (d - 1), (1 - 1 / (1 + u) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
      refine add_nonneg (Real.log_nonneg (by linarith)) (Finset.sum_nonneg fun j _ ↦ ?_)
      have hge1 : 1 ≤ (1 + u) ^ (j + 1) := one_le_pow₀ (by linarith)
      have hle1 : 1 / (1 + u) ^ (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr hge1
      exact div_nonneg (by linarith) (by positivity)
    linarith
  exact ⟨hlow, hup⟩

/-- **Sharp Two-Sided Logarithmic Sandwich for `expIntegralOne`** (`u > 0`):
`-log u + kudlaLogConst ≤ E₁(u) ≤ -log u + kudlaLogConst + u`. -/
theorem expIntegralOne_log_sandwich {u : ℝ} (hu : 0 < u) :
    -Real.log u + kudlaLogConst ≤ expIntegralOne u ∧
      expIntegralOne u ≤ -Real.log u + kudlaLogConst + u := by
  have heq : expIntegralOne u = kudlaExpIntegral u :=
    (expIntegralOne_eq_integral_Ioi hu).trans (kudlaExpIntegral_eq_integral_Ioi hu).symm
  rw [heq, kudlaExpIntegral_eq_sub_log_add_regular hu]
  have hrb := kudlaLogRemainder_bounds hu.le
  exact ⟨by linarith, by linarith⟩

/-- **Ball-Model Logarithmic Growth Sandwich for `specialHarmonicGreen`** on `B_d \ Z(v)`. -/
theorem specialHarmonicGreen_ballLift_log_bounds {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → ℂ}
    {z : Fin d → ℂ} (hv : 0 < hermNormSq v) (hz : 0 < ballBoundaryGap z)
    (hne : hermForm (ballLift z) v ≠ 0) :
    -2 * Real.log ‖hermForm (ballLift z) v‖ + Real.log (hermNormSq v * ballBoundaryGap z) -
        harmonicNumber (d - 1) ≤ specialHarmonicGreen v (ballLift z) ∧
      specialHarmonicGreen v (ballLift z) ≤
        -2 * Real.log ‖hermForm (ballLift z) v‖ + Real.log (hermNormSq v * ballBoundaryGap z) -
          harmonicNumber (d - 1) + (d : ℝ) * specialCycleParam v (ballLift z) := by
  have hz' : hermNormSq (ballLift z) < 0 := (ballBoundaryGap_pos_iff z).mp hz
  have hR : 0 < specialCycleParam v (ballLift z) := specialCycleParam_pos hv hz' hne
  have hs := bruinierHarmonicGreen_log_sandwich hd hR
  have hnorm : 0 < ‖hermForm (ballLift z) v‖ := norm_pos_iff.mpr hne
  have hlogR : Real.log (specialCycleParam v (ballLift z)) =
      2 * Real.log ‖hermForm (ballLift z) v‖ - Real.log (hermNormSq v * ballBoundaryGap z) := by
    rw [specialCycleParam_ballLift_eq,
      Real.log_div (sq_pos_of_pos hnorm).ne' (mul_pos hv hz).ne', Real.log_pow]
    push_cast
    ring
  rw [specialHarmonicGreen_eq]
  rw [hlogR] at hs
  exact ⟨by linarith, by linarith⟩

/-- **Ball-Model Logarithmic Growth Sandwich for `specialKudlaGreen`** on `B_d \ Z(v)`. -/
theorem specialKudlaGreen_ballLift_log_bounds {d : ℕ} {v : Fin (d + 1) → ℂ} {z : Fin d → ℂ}
    (hv : 0 < hermNormSq v) (hz : 0 < ballBoundaryGap z) (hne : hermForm (ballLift z) v ≠ 0) :
    -2 * Real.log ‖hermForm (ballLift z) v‖ + Real.log (ballBoundaryGap z) -
        Real.log (2 * Real.pi) + kudlaLogConst ≤ specialKudlaGreen v (ballLift z) ∧
      specialKudlaGreen v (ballLift z) ≤
        -2 * Real.log ‖hermForm (ballLift z) v‖ + Real.log (ballBoundaryGap z) -
          Real.log (2 * Real.pi) + kudlaLogConst +
          2 * Real.pi * ‖hermForm (ballLift z) v‖ ^ 2 / ballBoundaryGap z := by
  have hnorm : 0 < ‖hermForm (ballLift z) v‖ := norm_pos_iff.mpr hne
  set t : ℝ := 2 * Real.pi * ‖hermForm (ballLift z) v‖ ^ 2 / ballBoundaryGap z
  have ht : 0 < t := by positivity
  have hs := expIntegralOne_log_sandwich ht
  have hlogt : Real.log t =
      Real.log (2 * Real.pi) + 2 * Real.log ‖hermForm (ballLift z) v‖ -
        Real.log (ballBoundaryGap z) := by
    dsimp [t]
    rw [Real.log_div (by positivity) hz.ne', Real.log_mul (by positivity) (sq_pos_of_pos hnorm).ne',
      Real.log_pow]
    push_cast
    ring
  rw [specialKudlaGreen_eq_expIntegralOne_div hv, neg_hermNormSq_ballLift_eq_boundaryGap]
  rw [hlogt] at hs
  exact ⟨by linarith, by linarith⟩

/-- **Kudla–Bruinier Green Difference Cancellation Across `Z(v)`** (Bruinier 2002; BHKRY 2020):
the logarithmic singularities `-2 log ‖⟨z, v⟩‖ + log(-q(z))` of `specialKudlaGreen` and
`specialHarmonicGreen` cancel identically, leaving the finite limit
`kudlaLogConst - log(2π q(v)) + H_{d - 1}` up to `O((2π q(v) + d) R(v, z))`. -/
theorem abs_specialKudlaGreen_sub_specialHarmonicGreen_le {d : ℕ} (hd : 1 ≤ d)
    {v z : Fin (d + 1) → ℂ} (hv : 0 < hermNormSq v) (hz : hermNormSq z < 0)
    (hne : hermForm z v ≠ 0) :
    |(specialKudlaGreen v z - specialHarmonicGreen v z) -
        (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq v) + harmonicNumber (d - 1))| ≤
      (2 * Real.pi * hermNormSq v + (d : ℝ)) * specialCycleParam v z := by
  have hK := abs_specialKudlaGreen_add_two_log_le hv hz hne
  have hB := abs_specialHarmonicGreen_add_two_log_le hd hv hz hne
  have hnz : 0 < -hermNormSq z := neg_pos.mpr hz
  have hlog_mul1 : Real.log (2 * Real.pi * hermNormSq v) =
      Real.log (2 * Real.pi) + Real.log (hermNormSq v) :=
    Real.log_mul (by positivity) hv.ne'
  have hlog_mul2 : Real.log (hermNormSq v * (-hermNormSq z)) =
      Real.log (hermNormSq v) + Real.log (-hermNormSq z) :=
    Real.log_mul hv.ne' hnz.ne'
  have hsplit :
      (specialKudlaGreen v z - specialHarmonicGreen v z) -
          (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq v) + harmonicNumber (d - 1)) =
        (specialKudlaGreen v z + 2 * Real.log ‖hermForm z v‖ + Real.log (2 * Real.pi) -
          Real.log (-hermNormSq z) - kudlaLogConst) -
        (specialHarmonicGreen v z + 2 * Real.log ‖hermForm z v‖ -
          Real.log (hermNormSq v * (-hermNormSq z)) + harmonicNumber (d - 1)) := by
    rw [hlog_mul1, hlog_mul2]
    ring
  have hparam_rew :
      2 * Real.pi * ‖hermForm z v‖ ^ 2 / (-hermNormSq z) =
        2 * Real.pi * hermNormSq v * specialCycleParam v z := by
    rw [specialCycleParam_eq_div]
    field_simp [hv.ne', hnz.ne']
  rw [hsplit]
  have htri := abs_sub
    (specialKudlaGreen v z + 2 * Real.log ‖hermForm z v‖ + Real.log (2 * Real.pi) -
      Real.log (-hermNormSq z) - kudlaLogConst)
    (specialHarmonicGreen v z + 2 * Real.log ‖hermForm z v‖ -
      Real.log (hermNormSq v * (-hermNormSq z)) + harmonicNumber (d - 1))
  rw [hparam_rew] at hK
  linarith

/-- **Continuous Extension Limit of `Φ_K(v, z) - Φ_harm(v, z)` Across `Z(v)`**: along any filter
`l` in the negative cone approaching `Z(v)` (`R(v, z t) → 0⁺`),
`Φ_K(v, z t) - Φ_harm(v, z t) → kudlaLogConst - log(2π q(v)) + H_{d - 1}`. -/
theorem tendsto_specialKudlaGreen_sub_specialHarmonicGreen {α : Type*} {l : Filter α} {d : ℕ}
    (hd : 1 ≤ d) {v : Fin (d + 1) → ℂ} {z : α → Fin (d + 1) → ℂ} (hv : 0 < hermNormSq v)
    (hz : ∀ᶠ t in l, hermNormSq (z t) < 0)
    (hR : Tendsto (fun t ↦ specialCycleParam v (z t)) l (𝓝[>] 0)) :
    Tendsto (fun t ↦ specialKudlaGreen v (z t) - specialHarmonicGreen v (z t)) l
      (𝓝 (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq v) + harmonicNumber (d - 1))) := by
  have hR_pos : ∀ᶠ t in l, 0 < specialCycleParam v (z t) := hR.eventually self_mem_nhdsWithin
  have hR0 : Tendsto (fun t ↦ specialCycleParam v (z t)) l (𝓝 0) :=
    hR.mono_right nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup : Tendsto (fun t ↦ (2 * Real.pi * hermNormSq v + (d : ℝ)) * specialCycleParam v (z t))
      l (𝓝 0) := by
    simpa only [mul_zero] using hR0.const_mul (2 * Real.pi * hermNormSq v + (d : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
  filter_upwards [hz, hR_pos] with t hzt hRt
  have hne : hermForm (z t) v ≠ 0 := by
    intro h0
    have hzero := (specialCycleParam_eq_zero_iff hv hzt).mpr h0
    linarith
  simpa only [Real.norm_eq_abs] using
    abs_specialKudlaGreen_sub_specialHarmonicGreen_le hd hv hzt hne

/-- **Divisor-Level Kudla–Bruinier Difference Bound Across `Z(S)`**: the difference
`divisorKudlaGreen S wt vec z - divisorHarmonicGreen S wt vec z` extends smoothly across `Z(S)`
with explicit remainder bounded by `∑_{i ∈ S} |wt i| (2π q(v_i) + d) R(v_i, z)`. -/
theorem abs_divisorKudlaGreen_sub_divisorHarmonicGreen_le {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ) {z : Fin (d + 1) → ℂ}
    (hz : hermNormSq z < 0) (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i))
    (hne : ∀ i ∈ S, hermForm z (vec i) ≠ 0) :
    |(divisorKudlaGreen S wt vec z - divisorHarmonicGreen S wt vec z) -
        ∑ i ∈ S, wt i * (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq (vec i)) +
          harmonicNumber (d - 1))| ≤
      ∑ i ∈ S, |wt i| * ((2 * Real.pi * hermNormSq (vec i) + (d : ℝ)) *
        specialCycleParam (vec i) z) := by
  rw [divisorKudlaGreen_eq_sum, divisorHarmonicGreen_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hrew :
      (∑ i ∈ S, (wt i * specialKudlaGreen (vec i) z - wt i * specialHarmonicGreen (vec i) z -
          wt i * (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq (vec i)) +
            harmonicNumber (d - 1)))) =
        ∑ i ∈ S, wt i * ((specialKudlaGreen (vec i) z - specialHarmonicGreen (vec i) z) -
          (kudlaLogConst - Real.log (2 * Real.pi * hermNormSq (vec i)) +
            harmonicNumber (d - 1))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_specialKudlaGreen_sub_specialHarmonicGreen_le hd (hpos i hi) hz (hne i hi)) (abs_nonneg _)

end LogarithmicGrowthAndComparison

/-! ### 3. Kudla–Bruinier Radial Integrals and Dimension-1 Cutoff Regularization -/

section KudlaBruinierRegularization

private lemma neg_log_le_two_inv_sqrt {u : ℝ} (hu : 0 < u) :
    -Real.log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
  have hpow : 0 < u ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hu _
  have hle : Real.log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) :=
    (Real.log_le_sub_one_of_pos hpow).trans (by linarith)
  rw [Real.log_rpow hu] at hle
  linarith

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hup : Tendsto (fun u : ℝ ↦ 2 * u ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ 2 * u ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_const.mul
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt)
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun u : ℝ ↦ -(u * Real.log u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hln : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
      nlinarith [hu.1]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hnl := neg_log_le_two_inv_sqrt hu.1
      have hmul := mul_le_mul_of_nonneg_left hnl hu.1.le
      have hpow : u * (2 * u ^ (-(1 / 2 : ℝ))) = 2 * u ^ (1 / 2 : ℝ) := by
        calc u * (2 * u ^ (-(1 / 2 : ℝ))) = 2 * (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = 2 * u ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by rw [← Real.rpow_add hu.1]
          _ = 2 * u ^ (1 / 2 : ℝ) := by norm_num
      linarith
  simpa only [neg_neg, neg_zero] using hneg.neg

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi ε, f u) (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi 0, f u)) := by
  have hint_uIcc : IntegrableOn f (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf.mono_set Set.Ioc_subset_Ioi_self
  have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, f u) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have ht0 : Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, f u) (𝓝[>] 0) (𝓝 0) := by
    have hc := hcont 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
    exact hc.mono_left hmono
  have heq :
      (fun ε : ℝ ↦ (∫ u in Set.Ioi 0, f u) - ∫ u in (0 : ℝ)..ε, f u) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ u in Set.Ioi ε, f u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have hsplit :
        (∫ u in Set.Ioi 0, f u) = (∫ u in Set.Ioc 0 ε, f u) + ∫ u in Set.Ioi ε, f u := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hε_pos.le)),
        Set.Ioc_union_Ioi_eq_Ioi hε_pos.le]
    rw [intervalIntegral.integral_of_le hε_pos.le]
    linarith
  have ht_sub :
      Tendsto (fun ε : ℝ ↦ (∫ u in Set.Ioi 0, f u) - ∫ u in (0 : ℝ)..ε, f u) (𝓝[>] 0)
        (𝓝 (∫ u in Set.Ioi 0, f u)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht0
  exact ht_sub.congr' heq

private lemma integrableOn_Ioi_zero_of_split {f g₁ g₂ : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hg₁ : IntegrableOn g₁ (Set.Ioc 0 1)) (hg₂ : IntegrableOn g₂ (Set.Ioi 1))
    (h₁ : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖f u‖ ≤ g₁ u)
    (h₂ : ∀ u ∈ Set.Ioi (1 : ℝ), ‖f u‖ ≤ g₂ u) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨hg₁.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_,
    hg₂.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h₁ u hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h₂ u hu

/-- Global `L¹` integrability of `u ↦ E₁(α u)` on `(0, ∞)` for every `α > 0`. -/
theorem integrableOn_expIntegralOne_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ expIntegralOne (α * u)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ expIntegralOne (α * u)) (Set.Ioi 0) := fun u hu ↦ by
    have hd := (hasDerivAt_expIntegralOne (mul_pos hα hu)).comp u ((hasDerivAt_id u).const_mul α)
    exact hd.continuousAt.continuousWithinAt
  set C : ℝ := |kudlaLogConst| + |Real.log α| + α
  have hdom₁ : IntegrableOn (fun u : ℝ ↦ C + 2 * u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2)
  have hdom₂ : IntegrableOn (fun u : ℝ ↦ α⁻¹ * Real.exp (-(α * u))) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
    have hsc : IntegrableOn (fun u : ℝ ↦ α⁻¹ * Real.exp (-α * u)) (Set.Ioi 0) :=
      hexp.const_mul α⁻¹
    refine (hsc.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [neg_mul]
  refine integrableOn_Ioi_zero_of_split hcont hdom₁ hdom₂ (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hpos := expIntegralOne_pos (mul_pos hα hu.1)
    have hs := (expIntegralOne_log_sandwich (mul_pos hα hu.1)).2
    have hlog := Real.log_mul hα.ne' hu.1.ne'
    have hnl := neg_log_le_two_inv_sqrt hu.1
    rw [Real.norm_of_nonneg hpos.le]
    have hc1 : kudlaLogConst ≤ |kudlaLogConst| := le_abs_self _
    have hc2 : -Real.log α ≤ |Real.log α| := neg_le_abs _
    have hαu : α * u ≤ α := by nlinarith [hu.2]
    linarith
  · have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hpos := expIntegralOne_pos (mul_pos hα hu0)
    have hle := expIntegralOne_le_exp_div (mul_pos hα hu0)
    have hdiv : Real.exp (-(α * u)) / (α * u) ≤ Real.exp (-(α * u)) / α :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hα (by nlinarith)
    rw [Real.norm_of_nonneg hpos.le]
    linarith [show Real.exp (-(α * u)) / α = α⁻¹ * Real.exp (-(α * u)) by ring]

/-- **Exact Global Kudla Radial Integral**: `∫₀^∞ E₁(α u) du = 1 / α` for every `α > 0`. -/
theorem integral_expIntegralOne_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), expIntegralOne (α * u) = 1 / α := by
  let F : ℝ → ℝ := fun u ↦ u * expIntegralOne (α * u) - Real.exp (-(α * u)) / α
  have hint := integrableOn_expIntegralOne_Ioi hα
  have hF_deriv : ∀ u : ℝ, 0 < u → HasDerivAt F (expIntegralOne (α * u)) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ expIntegralOne (α * t)) (-Real.exp (-(α * u)) / u) u := by
      have h := (hasDerivAt_expIntegralOne (mul_pos hα hu)).comp u ((hasDerivAt_id u).const_mul α)
      refine h.congr_deriv ?_
      simp only [mul_one]
      field_simp [hα.ne', hu.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(α * t)) / α) (-Real.exp (-(α * u))) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(α * t)) (-α) u := by
        simpa [neg_mul, mul_one] using (hasDerivAt_id u).const_mul (-α)
      have h := hlin.exp.div_const α
      refine h.congr_deriv ?_
      field_simp [hα.ne']
    refine (((hasDerivAt_id u).mul hd1).sub hd2).congr_deriv ?_
    simp only [id_eq, one_mul]
    field_simp [hu.ne']
    ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * expIntegralOne (α * u)) atTop (𝓝 0) := by
      have hup : Tendsto (fun u : ℝ ↦ α⁻¹ * Real.exp (-α * u)) atTop (𝓝 0) := by
        have he : Tendsto (fun u : ℝ ↦ Real.exp (-α * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
        simpa only [mul_zero] using he.const_mul α⁻¹
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact mul_nonneg hu.le (expIntegralOne_pos (mul_pos hα hu)).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hle := expIntegralOne_le_exp_div (mul_pos hα hu)
        have hmul := mul_le_mul_of_nonneg_left hle hu.le
        have hrew : u * (Real.exp (-(α * u)) / (α * u)) = α⁻¹ * Real.exp (-α * u) := by
          rw [neg_mul]; field_simp [hα.ne', hu.ne']
        linarith
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(α * u)) / α) atTop (𝓝 0) := by
      have he : Tendsto (fun u : ℝ ↦ Real.exp (-(α * u))) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
        exact h.congr fun u ↦ by simp only [Function.comp_apply, id_eq, neg_mul]
      simpa only [zero_div] using he.div_const α
    simpa only [sub_self] using h1.sub h2
  have hIoi_eq : ∀ ε : ℝ, 0 < ε → (∫ u in Set.Ioi ε, expIntegralOne (α * u)) = -F ε := by
    intro ε hε
    have hint_eps := hint.mono_set (Set.Ioi_subset_Ioi hε.le)
    have ht_lhs := intervalIntegral_tendsto_integral_Ioi ε hint_eps tendsto_id
    have ht_rhs : Tendsto (fun Y : ℝ ↦ F Y - F ε) atTop (𝓝 (-F ε)) := by
      simpa only [zero_sub] using hF_top.sub tendsto_const_nhds
    have hftc : ∀ᶠ Y : ℝ in atTop, F Y - F ε = ∫ u in ε..Y, expIntegralOne (α * u) := by
      filter_upwards [eventually_ge_atTop ε] with Y hY
      have hiv : IntervalIntegrable (fun u : ℝ ↦ expIntegralOne (α * u)) volume ε Y := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
        exact hint_eps.mono_set Set.Ioc_subset_Ioi_self
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [Set.uIcc_of_le hY] at hu
        exact hF_deriv u (lt_of_lt_of_le hε hu.1)) hiv).symm
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hftc)
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 (-(1 / α))) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * expIntegralOne (α * u)) (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun u : ℝ ↦ u * (-Real.log u + (-Real.log α + kudlaLogConst + α * u)))
          (𝓝[>] 0) (𝓝 0) := by
        have hrew : (fun u : ℝ ↦ u * (-Real.log u + (-Real.log α + kudlaLogConst + α * u))) =
            fun u : ℝ ↦ -(u * Real.log u) + u * (-Real.log α + kudlaLogConst) + α * (u * u) := by
          funext u; ring
        rw [hrew]
        have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
        simpa using (tendsto_mul_log_nhdsGT_zero.neg.add
          (hid.mul_const (-Real.log α + kudlaLogConst))).add ((hid.mul hid).const_mul α)
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_nonneg hu.le (expIntegralOne_pos (mul_pos hα hu)).le
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hs := (expIntegralOne_log_sandwich (mul_pos hα hu)).2
        have hlog := Real.log_mul hα.ne' hu.ne'
        have hle :
            expIntegralOne (α * u) ≤ -Real.log u + (-Real.log α + kudlaLogConst + α * u) := by
          linarith
        exact mul_le_mul_of_nonneg_left hle hu.le
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(α * u)) / α) (𝓝[>] 0) (𝓝 (1 / α)) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (-(α * u)) / α) 0 :=
        ((continuous_id.const_mul α).neg.rexp.div_const α).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_sub] using h1.sub h2
  have ht_lhs0 := tendsto_setIntegral_Ioi_nhdsGT_zero hint
  have ht_rhs0 : Tendsto (fun ε : ℝ ↦ -F ε) (𝓝[>] 0) (𝓝 (1 / α)) := by
    simpa only [neg_neg] using hF_zero.neg
  exact tendsto_nhds_unique ht_lhs0 (ht_rhs0.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hIoi_eq ε hε).symm))

/-- Integrability of `u ↦ bruinierHarmonicGreen d u / (1 + u)^{d + 1}` on `(0, ∞)` (`d ≥ 1`). -/
theorem integrableOn_bruinierHarmonicGreen_radial {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun u : ℝ ↦ bruinierHarmonicGreen d u / (1 + u) ^ (d + 1)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ bruinierHarmonicGreen d u / (1 + u) ^ (d + 1))
      (Set.Ioi 0) := fun u hu ↦ by
    have h1 := (hasDerivAt_bruinierHarmonicGreen hd hu).continuousAt
    have h2 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (d + 1)) u :=
      ((continuous_const.add continuous_id).pow (d + 1)).continuousAt
    have hne : (1 + u) ^ (d + 1) ≠ 0 := by
      have hu0 : 0 < u := hu
      positivity
    exact (h1.div h2 hne).continuousWithinAt
  have hdom₁ : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ)) + 1) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2).add
      intervalIntegrable_const
  have hdom₂ : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine integrableOn_Ioi_zero_of_split hcont hdom₁ hdom₂ (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hpos := bruinierHarmonicGreen_pos hd hu.1
    have hden_ge : 1 ≤ (1 + u) ^ (d + 1) := one_le_pow₀ (by linarith [hu.1])
    have hle1 : bruinierHarmonicGreen d u / (1 + u) ^ (d + 1) ≤ bruinierHarmonicGreen d u :=
      div_le_self hpos.le hden_ge
    have hle2 : bruinierHarmonicGreen d u ≤ Real.log ((1 + u) / u) :=
      bruinierHarmonicGreen_le_log_div d hu.1
    have hlog_div : Real.log ((1 + u) / u) = Real.log (1 + u) - Real.log u :=
      Real.log_div (by linarith [hu.1]) hu.1.ne'
    have hlog1u : Real.log (1 + u) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by linarith [hu.1])).trans (by linarith [hu.2])
    have hnl := neg_log_le_two_inv_sqrt hu.1
    rw [Real.norm_of_nonneg (div_nonneg hpos.le (by positivity))]
    linarith
  · have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hpos := bruinierHarmonicGreen_pos hd hu0
    have hG := bruinierHarmonicGreen_le_inv_pow hd hu0
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hG1 : bruinierHarmonicGreen d u ≤ 1 / u := by
      have hud : u ≤ (d : ℝ) * u ^ d := by
        have hup : u ≤ u ^ d := le_self_pow₀ hu1.le (Nat.one_le_iff_ne_zero.mp hd)
        nlinarith
      exact hG.trans (div_le_div_of_nonneg_left zero_le_one hu0 hud)
    have hden_ge : u ≤ (1 + u) ^ (d + 1) := by
      calc u ≤ 1 + u := by linarith
        _ = (1 + u) ^ 1 := (pow_one _).symm
        _ ≤ (1 + u) ^ (d + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [Real.norm_of_nonneg (div_nonneg hpos.le (by positivity)),
      Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
      ← one_div]
    have hstep := div_le_div₀ (by positivity) hG1 hu0 hden_ge
    have hrew : 1 / u / u = 1 / (u * u) := by ring
    linarith

/-- **Exact Closed-Form Invariant Bergman Radial Integral of `bruinierHarmonicGreen d`** on
`D = U(d, 1) / (U(d) × U(1))`: for every dimension `d ≥ 1`,
`∫₀^∞ G_d(u) / (1 + u)^{d + 1} du = (H_{2d - 1} - H_{d - 1}) / d`. -/
theorem integral_bruinierHarmonicGreen_radial {d : ℕ} (hd : 1 ≤ d) :
    ∫ u in Set.Ioi (0 : ℝ), bruinierHarmonicGreen d u / (1 + u) ^ (d + 1) =
      (harmonicNumber (2 * d - 1) - harmonicNumber (d - 1)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have h2d : 1 ≤ 2 * d := by omega
  let W : ℝ → ℝ := fun u ↦ (1 - 1 / (1 + u) ^ d) / (d : ℝ)
  let F : ℝ → ℝ := fun u ↦
    W u * bruinierHarmonicGreen d u +
      (bruinierHarmonicGreen (2 * d) u - bruinierHarmonicGreen d u) / (d : ℝ)
  have hint := integrableOn_bruinierHarmonicGreen_radial hd
  have hW_deriv : ∀ u : ℝ, 0 < u → HasDerivAt W (1 / (1 + u) ^ (d + 1)) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d) ((d : ℝ) * (1 + u) ^ (d - 1)) u := by
      simpa using h1.fun_pow d
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t) ^ d)
        (-((d : ℝ) * (1 + u) ^ (d - 1)) / ((1 + u) ^ d) ^ 2) u := by
      simpa only [one_div] using hpow.fun_inv (pow_pos hu1 d).ne'
    have hsub := (hinv.const_sub 1).div_const (d : ℝ)
    refine hsub.congr_deriv ?_
    have hpd : (1 + u) ^ d = (1 + u) * (1 + u) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hpd1 : (1 + u) ^ (d + 1) = (1 + u) * (1 + u) ^ d := pow_succ' (1 + u) d
    have hne1 : (1 + u) ^ (d - 1) ≠ 0 := (pow_pos hu1 _).ne'
    rw [hpd1, hpd]
    field_simp [hd_pos.ne', hu1.ne', hne1]
  have hF_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt F (bruinierHarmonicGreen d u / (1 + u) ^ (d + 1)) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have hGd := hasDerivAt_bruinierHarmonicGreen hd hu
    have hG2d := hasDerivAt_bruinierHarmonicGreen h2d hu
    have hcomb := ((hW_deriv u hu).mul hGd).add ((hG2d.sub hGd).div_const (d : ℝ))
    refine hcomb.congr_deriv ?_
    dsimp [W]
    have hpow2 : (1 + u) ^ (2 * d) = (1 + u) ^ d * (1 + u) ^ d := by
      rw [← pow_add, two_mul]
    have hpd_ne : (1 + u) ^ d ≠ 0 := (pow_pos hu1 d).ne'
    rw [hpow2]
    field_simp [hd_pos.ne', hu.ne', hpd_ne]
    ring
  have hG_top : ∀ k : ℕ, 1 ≤ k → Tendsto (bruinierHarmonicGreen k) atTop (𝓝 0) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hup : Tendsto (fun u : ℝ ↦ 1 / ((k : ℝ) * u ^ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hk)).const_mul_atTop hk_pos)
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (bruinierHarmonicGreen_pos hk hu).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact bruinierHarmonicGreen_le_inv_pow hk hu
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hW_top : Tendsto W atTop (𝓝 (1 / (d : ℝ))) := by
      have hinv : Tendsto (fun u : ℝ ↦ 1 / (1 + u) ^ d) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hd)).comp
            (tendsto_const_nhds.add_atTop tendsto_id))
      simpa only [sub_zero] using (tendsto_const_nhds.sub hinv).div_const (d : ℝ)
    simpa only [mul_zero, sub_self, zero_div, add_zero] using
      (hW_top.mul (hG_top d hd)).add (((hG_top (2 * d) h2d).sub (hG_top d hd)).div_const (d : ℝ))
  have hIoi_eq : ∀ ε : ℝ, 0 < ε →
      (∫ u in Set.Ioi ε, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1)) = -F ε := by
    intro ε hε
    have hint_eps := hint.mono_set (Set.Ioi_subset_Ioi hε.le)
    have ht_lhs := intervalIntegral_tendsto_integral_Ioi ε hint_eps tendsto_id
    have ht_rhs : Tendsto (fun Y : ℝ ↦ F Y - F ε) atTop (𝓝 (-F ε)) := by
      simpa only [zero_sub] using hF_top.sub tendsto_const_nhds
    have hftc : ∀ᶠ Y : ℝ in atTop,
        F Y - F ε = ∫ u in ε..Y, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1) := by
      filter_upwards [eventually_ge_atTop ε] with Y hY
      have hiv :
          IntervalIntegrable (fun u : ℝ ↦ bruinierHarmonicGreen d u / (1 + u) ^ (d + 1))
            volume ε Y := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
        exact hint_eps.mono_set Set.Ioc_subset_Ioi_self
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [Set.uIcc_of_le hY] at hu
        exact hF_deriv u (lt_of_lt_of_le hε hu.1)) hiv).symm
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hftc)
  have hW_le : ∀ u : ℝ, 0 < u → 0 ≤ W u ∧ W u ≤ u := fun u hu ↦ by
    dsimp [W]
    have hge1 : 1 ≤ (1 + u) ^ d := one_le_pow₀ (by linarith)
    have h1 : 0 ≤ (1 - 1 / (1 + u) ^ d) / (d : ℝ) :=
      div_nonneg (by linarith [(div_le_one (by positivity : 0 < (1 + u) ^ d)).mpr hge1]) hd_pos.le
    have hgeo : (1 + u) ^ d - 1 = u * ∑ m ∈ Finset.range d, (1 + u) ^ m := by
      have hg := geom_sum_mul (1 + u) d
      linarith
    have hsum_le : ∑ m ∈ Finset.range d, (1 + u) ^ m ≤ (d : ℝ) * (1 + u) ^ d := by
      calc ∑ m ∈ Finset.range d, (1 + u) ^ m
          ≤ ∑ _m ∈ Finset.range d, (1 + u) ^ d :=
            Finset.sum_le_sum fun m hm ↦
              pow_le_pow_right₀ (by linarith) (Nat.le_of_lt (Finset.mem_range.mp hm))
        _ = (d : ℝ) * (1 + u) ^ d := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (1 - 1 / (1 + u) ^ d) / (d : ℝ) ≤ u := by
      rw [div_le_iff₀ hd_pos]
      have hsub : 1 - 1 / (1 + u) ^ d = ((1 + u) ^ d - 1) / (1 + u) ^ d := by
        field_simp [(pow_pos (by linarith : 0 < 1 + u) d).ne']
      rw [hsub, div_le_iff₀ (pow_pos (by linarith : 0 < 1 + u) d)]
      nlinarith
    exact ⟨h1, h2⟩
  have hF_zero : Tendsto F (𝓝[>] 0)
      (𝓝 (-(harmonicNumber (2 * d - 1) - harmonicNumber (d - 1)) / (d : ℝ))) := by
    have hWG : Tendsto (fun u : ℝ ↦ W u * bruinierHarmonicGreen d u) (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun u : ℝ ↦ u * (Real.log (1 + u) - Real.log u)) (𝓝[>] 0) (𝓝 0) := by
        have hrew : (fun u : ℝ ↦ u * (Real.log (1 + u) - Real.log u)) =
            fun u : ℝ ↦ u * Real.log (1 + u) - u * Real.log u := by funext u; ring
        rw [hrew]
        have h1 : Tendsto (fun u : ℝ ↦ u * Real.log (1 + u)) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun u : ℝ ↦ u * Real.log (1 + u)) 0 :=
            continuousAt_id.mul
              ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp
                ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_self] using h1.sub tendsto_mul_log_nhdsGT_zero
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_nonneg (hW_le u hu).1 (bruinierHarmonicGreen_pos hd hu).le
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have hGpos := bruinierHarmonicGreen_pos hd hu0
        have h1 := mul_le_mul_of_nonneg_right (hW_le u hu0).2 hGpos.le
        have h2 := mul_le_mul_of_nonneg_left (bruinierHarmonicGreen_le_log_div d hu0) hu0.le
        rw [Real.log_div (by linarith : (1 + u) ≠ 0) hu0.ne'] at h2
        exact h1.trans h2
    have hdiff : Tendsto (fun u : ℝ ↦ bruinierHarmonicGreen (2 * d) u - bruinierHarmonicGreen d u)
        (𝓝[>] 0) (𝓝 (-(harmonicNumber (2 * d - 1) - harmonicNumber (d - 1)))) := by
      have h1 := tendsto_bruinierHarmonicGreen_add_log h2d
      have h2 := tendsto_bruinierHarmonicGreen_add_log hd
      have hsub := h1.sub h2
      have hlim : -harmonicNumber (2 * d - 1) - -harmonicNumber (d - 1) =
          -(harmonicNumber (2 * d - 1) - harmonicNumber (d - 1)) := by ring
      rw [hlim] at hsub
      exact hsub.congr fun u ↦ by ring
    simpa only [zero_add] using hWG.add (hdiff.div_const (d : ℝ))
  have ht_lhs0 := tendsto_setIntegral_Ioi_nhdsGT_zero hint
  have ht_rhs0 : Tendsto (fun ε : ℝ ↦ -F ε) (𝓝[>] 0)
      (𝓝 ((harmonicNumber (2 * d - 1) - harmonicNumber (d - 1)) / (d : ℝ))) := by
    have h := hF_zero.neg
    rwa [neg_div, neg_neg] at h
  exact tendsto_nhds_unique ht_lhs0 (ht_rhs0.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hIoi_eq ε hε).symm))

/-- Global `L¹` integrability of `bruinierHarmonicGreen d` on `(0, ∞)` for every dimension `d ≥ 2`.
-/
theorem integrableOn_bruinierHarmonicGreen_Ioi {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (bruinierHarmonicGreen d) (Set.Ioi 0) := by
  have hd1 : 1 ≤ d := by omega
  have hcont : ContinuousOn (bruinierHarmonicGreen d) (Set.Ioi 0) := fun u hu ↦
    (hasDerivAt_bruinierHarmonicGreen hd1 hu).continuousAt.continuousWithinAt
  have hdom₁ : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ)) + 1) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2).add
      intervalIntegrable_const
  have hdom₂ : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine integrableOn_Ioi_zero_of_split hcont hdom₁ hdom₂ (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hpos := bruinierHarmonicGreen_pos hd1 hu.1
    have hle := bruinierHarmonicGreen_le_log_div d hu.1
    have hlog_div : Real.log ((1 + u) / u) = Real.log (1 + u) - Real.log u :=
      Real.log_div (by linarith [hu.1]) hu.1.ne'
    have hlog1u : Real.log (1 + u) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by linarith [hu.1])).trans (by linarith [hu.2])
    have hnl := neg_log_le_two_inv_sqrt hu.1
    rw [Real.norm_of_nonneg hpos.le]
    linarith
  · have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hpos := bruinierHarmonicGreen_pos hd1 hu0
    have hG := bruinierHarmonicGreen_le_inv_pow hd1 hu0
    have hpow : u ^ 2 ≤ (d : ℝ) * u ^ d := by
      have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hup : u ^ 2 ≤ u ^ d := pow_le_pow_right₀ hu1.le hd
      nlinarith [sq_nonneg u]
    rw [Real.norm_of_nonneg hpos.le, Real.rpow_neg hu0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
    exact hG.trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hu0) hpow)

/-- **Exact Closed-Form Global Integral of `bruinierHarmonicGreen d` (`d ≥ 2`)**:
`∫₀^∞ G_d(u) du = 1 / (d - 1)`. -/
theorem integral_bruinierHarmonicGreen_Ioi {d : ℕ} (hd : 2 ≤ d) :
    ∫ u in Set.Ioi (0 : ℝ), bruinierHarmonicGreen d u = 1 / ((d : ℝ) - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let H : ℝ → ℝ := fun u ↦
    u * bruinierHarmonicGreen d u - 1 / (((d : ℝ) - 1) * (1 + u) ^ (d - 1))
  have hint := integrableOn_bruinierHarmonicGreen_Ioi hd
  have hH_deriv : ∀ u : ℝ, 0 < u → HasDerivAt H (bruinierHarmonicGreen d u) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have hGd := hasDerivAt_bruinierHarmonicGreen hd1 hu
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (d - 1))
        (((d - 1 : ℕ) : ℝ) * (1 + u) ^ (d - 2)) u := by
      simpa [Nat.sub_sub] using h1.fun_pow (d - 1)
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / (((d : ℝ) - 1) * (1 + t) ^ (d - 1)))
        (-(1 / (1 + u) ^ d)) u := by
      have hden := hpow.const_mul ((d : ℝ) - 1)
      have hden_ne : ((d : ℝ) - 1) * (1 + u) ^ (d - 1) ≠ 0 := by positivity
      have hq := (hasDerivAt_const u (1 : ℝ)).div hden hden_ne
      refine hq.congr_deriv ?_
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
      have hpd : (1 + u) ^ d = (1 + u) ^ 2 * (1 + u) ^ (d - 2) := by
        rw [← pow_add, show 2 + (d - 2) = d by omega]
      have hpd1 : (1 + u) ^ (d - 1) = (1 + u) * (1 + u) ^ (d - 2) := by
        rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
      have hne2 : (1 + u) ^ (d - 2) ≠ 0 := (pow_pos hu1 _).ne'
      rw [hcast, hpd, hpd1]
      field_simp [hdm1_pos.ne', hu1.ne', hne2]
      ring
    refine (((hasDerivAt_id u).mul hGd).sub hinv).congr_deriv ?_
    simp only [id_eq, one_mul]
    have hpd_ne : (1 + u) ^ d ≠ 0 := (pow_pos hu1 d).ne'
    field_simp [hu.ne', hpd_ne]
    ring
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * bruinierHarmonicGreen d u) atTop (𝓝 0) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd1)
      have hup : Tendsto (fun u : ℝ ↦ 1 / ((d : ℝ) * u ^ (d - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).const_mul_atTop hd_pos)
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact mul_nonneg hu.le (bruinierHarmonicGreen_pos hd1 hu).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hG := bruinierHarmonicGreen_le_inv_pow hd1 hu
        have hmul := mul_le_mul_of_nonneg_left hG hu.le
        have hpow : u ^ d = u * u ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
        have hrew : u * (1 / ((d : ℝ) * u ^ d)) = 1 / ((d : ℝ) * u ^ (d - 1)) := by
          rw [hpow]; field_simp [hu.ne', hd_pos.ne', (pow_pos hu (d - 1)).ne']
        linarith
    have h2 : Tendsto (fun u : ℝ ↦ 1 / (((d : ℝ) - 1) * (1 + u) ^ (d - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp
          (tendsto_const_nhds.add_atTop tendsto_id)).const_mul_atTop hdm1_pos)
    simpa only [sub_self] using h1.sub h2
  have hIoi_eq : ∀ ε : ℝ, 0 < ε → (∫ u in Set.Ioi ε, bruinierHarmonicGreen d u) = -H ε := by
    intro ε hε
    have hint_eps := hint.mono_set (Set.Ioi_subset_Ioi hε.le)
    have ht_lhs := intervalIntegral_tendsto_integral_Ioi ε hint_eps tendsto_id
    have ht_rhs : Tendsto (fun Y : ℝ ↦ H Y - H ε) atTop (𝓝 (-H ε)) := by
      simpa only [zero_sub] using hH_top.sub tendsto_const_nhds
    have hftc : ∀ᶠ Y : ℝ in atTop, H Y - H ε = ∫ u in ε..Y, bruinierHarmonicGreen d u := by
      filter_upwards [eventually_ge_atTop ε] with Y hY
      have hiv : IntervalIntegrable (bruinierHarmonicGreen d) volume ε Y := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
        exact hint_eps.mono_set Set.Ioc_subset_Ioi_self
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [Set.uIcc_of_le hY] at hu
        exact hH_deriv u (lt_of_lt_of_le hε hu.1)) hiv).symm
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hftc)
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 (-(1 / ((d : ℝ) - 1)))) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * bruinierHarmonicGreen d u) (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun u : ℝ ↦ u * (Real.log (1 + u) - Real.log u)) (𝓝[>] 0) (𝓝 0) := by
        have hrew : (fun u : ℝ ↦ u * (Real.log (1 + u) - Real.log u)) =
            fun u : ℝ ↦ u * Real.log (1 + u) - u * Real.log u := by funext u; ring
        rw [hrew]
        have hc : ContinuousAt (fun u : ℝ ↦ u * Real.log (1 + u)) 0 :=
          continuousAt_id.mul
            ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp
              ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
        simpa only [zero_mul, sub_self] using
          (hc.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_mul_log_nhdsGT_zero
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_nonneg hu.le (bruinierHarmonicGreen_pos hd1 hu).le
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have hle := mul_le_mul_of_nonneg_left (bruinierHarmonicGreen_le_log_div d hu0) hu0.le
        rwa [Real.log_div (by linarith : (1 + u) ≠ 0) hu0.ne'] at hle
    have h2 : Tendsto (fun u : ℝ ↦ 1 / (((d : ℝ) - 1) * (1 + u) ^ (d - 1)))
        (𝓝[>] 0) (𝓝 (1 / ((d : ℝ) - 1))) := by
      have hc : ContinuousAt (fun u : ℝ ↦ 1 / (((d : ℝ) - 1) * (1 + u) ^ (d - 1))) 0 :=
        continuousAt_const.div
          (continuousAt_const.mul (((continuous_const.add continuous_id).pow (d - 1)).continuousAt))
          (by simp [hdm1_pos.ne'])
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_sub] using h1.sub h2
  have ht_lhs0 := tendsto_setIntegral_Ioi_nhdsGT_zero hint
  have ht_rhs0 : Tendsto (fun ε : ℝ ↦ -H ε) (𝓝[>] 0) (𝓝 (1 / ((d : ℝ) - 1))) := by
    simpa only [neg_neg] using hH_zero.neg
  exact tendsto_nhds_unique ht_lhs0 (ht_rhs0.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hIoi_eq ε hε).symm))

/-- Cutoff integral `∫₀^T G_1(u) du` of the dimension-`1` harmonic Green kernel
`G_1(u) = log((1 + u) / u)` over `(0, T]`. -/
@[expose]
def bruinierDimOneTrunc (T : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) T, bruinierHarmonicGreen 1 u

/-- Defining formula for `bruinierDimOneTrunc`. -/
theorem bruinierDimOneTrunc_def (T : ℝ) :
    bruinierDimOneTrunc T = ∫ u in Set.Ioc (0 : ℝ) T, bruinierHarmonicGreen 1 u :=
  rfl

/-- Zero-cutoff vanishing `bruinierDimOneTrunc 0 = 0`. -/
@[simp]
theorem bruinierDimOneTrunc_zero : bruinierDimOneTrunc 0 = 0 := by
  simp [bruinierDimOneTrunc]

/-- Exact closed-form evaluation `∫₀^T log((1 + u) / u) du = (1 + T) log(1 + T) - T log T`
for all `T > 0`. -/
theorem bruinierDimOneTrunc_eq {T : ℝ} (hT : 0 < T) :
    bruinierDimOneTrunc T = (1 + T) * Real.log (1 + T) - T * Real.log T := by
  let K : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u * Real.log u
  have hK_deriv : ∀ u : ℝ, 0 < u → HasDerivAt K (bruinierHarmonicGreen 1 u) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) (Real.log (1 + u) + 1) u := by
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using h1.log hu1.ne'
      refine (h1.mul hlog).congr_deriv ?_
      field_simp [hu1.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log u + 1) u := by
      refine ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).congr_deriv ?_
      simp only [id_eq, one_mul]
      field_simp [hu.ne']
    refine (hd1.sub hd2).congr_deriv ?_
    rw [bruinierHarmonicGreen_one, Real.log_div hu1.ne' hu.ne']
    ring
  have hint_0T : IntervalIntegrable (bruinierHarmonicGreen 1) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hcont : ContinuousOn (bruinierHarmonicGreen 1) (Set.Ioc 0 T) := fun u hu ↦
      (hasDerivAt_bruinierHarmonicGreen le_rfl hu.1).continuousAt.continuousWithinAt
    have hdom : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ)) + T) (Set.Ioc 0 T) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2).add
        intervalIntegrable_const
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpos := bruinierHarmonicGreen_pos le_rfl hu.1
    have hlog_div : Real.log ((1 + u) / u) = Real.log (1 + u) - Real.log u :=
      Real.log_div (by linarith [hu.1]) hu.1.ne'
    have hlog1u : Real.log (1 + u) ≤ T :=
      (Real.log_le_sub_one_of_pos (by linarith [hu.1])).trans (by linarith [hu.2])
    have hnl := neg_log_le_two_inv_sqrt hu.1
    rw [Real.norm_of_nonneg hpos.le, bruinierHarmonicGreen_one, hlog_div]
    linarith
  have hint_uIcc : IntegrableOn (bruinierHarmonicGreen 1) (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint_0T
  have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, bruinierHarmonicGreen 1 u)
      (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 :=
    nhdsWithin_le_iff.mpr <|
      mem_of_superset (Ioo_mem_nhdsGT hT) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have ht_eps : Tendsto (fun ε : ℝ ↦ ∫ u in ε..T, bruinierHarmonicGreen 1 u) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..T, bruinierHarmonicGreen 1 u)) := by
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, bruinierHarmonicGreen 1 u) (𝓝[>] 0)
        (𝓝 0) := by
      have hc := hcont 0 ⟨le_rfl, hT.le⟩
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
      exact hc.mono_left hmono
    have ht_sub :
        Tendsto (fun ε : ℝ ↦ (∫ u in (0 : ℝ)..T, bruinierHarmonicGreen 1 u) -
            ∫ u in (0 : ℝ)..ε, bruinierHarmonicGreen 1 u) (𝓝[>] 0)
          (𝓝 (∫ u in (0 : ℝ)..T, bruinierHarmonicGreen 1 u)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht0
    refine ht_sub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
    have h0ε : IntervalIntegrable (bruinierHarmonicGreen 1) volume 0 ε :=
      hint_0T.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    have hεT : IntervalIntegrable (bruinierHarmonicGreen 1) volume ε T :=
      hint_0T.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0ε hεT
    linarith
  have hK0 : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u)) 0 :=
      ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id).mul
        ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp
          ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
    have h1 : Tendsto (fun u : ℝ ↦ (1 + u) * Real.log (1 + u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h1.sub tendsto_mul_log_nhdsGT_zero
  have ht_ftc :
      Tendsto (fun ε : ℝ ↦ ∫ u in ε..T, bruinierHarmonicGreen 1 u) (𝓝[>] 0) (𝓝 (K T)) := by
    have htK : Tendsto (fun ε : ℝ ↦ K T - K ε) (𝓝[>] 0) (𝓝 (K T)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hK0
    refine htK.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
    have hεT : IntervalIntegrable (bruinierHarmonicGreen 1) volume ε T :=
      hint_0T.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
      rw [Set.uIcc_of_le hε.2.le] at hu
      exact hK_deriv u (lt_of_lt_of_le hε.1 hu.1)) hεT).symm
  rw [bruinierDimOneTrunc_def, ← intervalIntegral.integral_of_le hT.le]
  exact tendsto_nhds_unique ht_eps ht_ftc

/-- **Dimension-1 Logarithmic Cutoff Regularization**: as `T → ∞`,
`∫₀^T log((1 + u) / u) du - log T → 1`. -/
theorem tendsto_bruinierDimOneTrunc_sub_log :
    Tendsto (fun T : ℝ ↦ bruinierDimOneTrunc T - Real.log T) atTop (𝓝 1) := by
  have hinv0 : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact inv_ne_zero hT.ne'⟩
  have hslope_log : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field]
  have ht1 : Tendsto (fun T : ℝ ↦ T * Real.log (1 + T⁻¹)) atTop (𝓝 1) := by
    have hcomp := hslope_log.comp hinv0
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Function.comp_apply]
    field_simp [hT.ne']
  have ht2 : Tendsto (fun T : ℝ ↦ Real.log (1 + T⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) + T⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ ↦ Real.log ((1 : ℝ) + T⁻¹)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa only [Real.log_one] using h2
  have hsum : Tendsto (fun T : ℝ ↦ T * Real.log (1 + T⁻¹) + Real.log (1 + T⁻¹)) atTop (𝓝 1) := by
    simpa only [add_zero] using ht1.add ht2
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [bruinierDimOneTrunc_eq hT]
  have h1T : 1 + T⁻¹ = (1 + T) / T := by field_simp [hT.ne']; ring
  rw [h1T, Real.log_div (by linarith) hT.ne']
  ring

/-- Combined Kudla–Bruinier cutoff integral pairing the constant mode `borcherdsTruncConst c₀ ε T`
with the invariant radial integral of `bruinierHarmonicGreen d` over `[ε, T]`. -/
@[expose]
def kudlaBruinierCutoffReg (d : ℕ) (c₀ ε T : ℝ) : ℝ :=
  borcherdsTruncConst c₀ ε T +
    ∫ u in ε..T, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1)

/-- Defining formula for `kudlaBruinierCutoffReg`. -/
theorem kudlaBruinierCutoffReg_def (d : ℕ) (c₀ ε T : ℝ) :
    kudlaBruinierCutoffReg d c₀ ε T =
      borcherdsTruncConst c₀ ε T +
        ∫ u in ε..T, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1) :=
  rfl

/-- **Convergence of the Kudla–Bruinier Radial Cutoff Regularization**: subtracting `c₀ log T` as
`T → ∞` converges to `-c₀ log ε + ∫_ε^∞ G_d(u) / (1 + u)^{d + 1} du`, matching
`borcherdsMellinConst`. -/
theorem tendsto_kudlaBruinierCutoffReg {d : ℕ} (hd : 1 ≤ d) (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ kudlaBruinierCutoffReg d c₀ ε T - c₀ * Real.log T) atTop
      (𝓝 (-c₀ * Real.log ε +
        ∫ u in Set.Ioi ε, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1))) := by
  have hint_eps :=
    (integrableOn_bruinierHarmonicGreen_radial hd).mono_set (Set.Ioi_subset_Ioi hε.le)
  have ht_int : Tendsto (fun T : ℝ ↦ ∫ u in ε..T, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1))
      atTop (𝓝 (∫ u in Set.Ioi ε, bruinierHarmonicGreen d u / (1 + u) ^ (d + 1))) :=
    intervalIntegral_tendsto_integral_Ioi ε hint_eps tendsto_id
  have ht_sum := (tendsto_const_nhds (x := -c₀ * Real.log ε)).add ht_int
  refine ht_sum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [kudlaBruinierCutoffReg_def]
  have hconst := borcherdsTruncConst_sub_log c₀ hε hT
  linarith

end KudlaBruinierRegularization

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

private example :
    (∫ u in Set.Ioi (0 : ℝ), bruinierHarmonicGreen 1 u / (1 + u) ^ 2) = 1 ∧
    (∫ u in Set.Ioi (0 : ℝ), bruinierHarmonicGreen 2 u / (1 + u) ^ 3) = 5 / 12 ∧
    (∫ u in Set.Ioi (0 : ℝ), bruinierHarmonicGreen 2 u) = 1 ∧
    (∫ u in Set.Ioi (0 : ℝ), expIntegralOne (2 * Real.pi * u)) = 1 / (2 * Real.pi) ∧
    bruinierDimOneTrunc 1 = 2 * Real.log 2 := by
  have h1 := integral_bruinierHarmonicGreen_radial (d := 1) le_rfl
  have h2 := integral_bruinierHarmonicGreen_radial (d := 2) (by omega)
  have h3 := integral_bruinierHarmonicGreen_Ioi (d := 2) le_rfl
  have h4 := integral_expIntegralOne_Ioi (by positivity : 0 < 2 * Real.pi)
  have h5 := bruinierDimOneTrunc_eq zero_lt_one
  have hh1 : harmonicNumber 1 = 1 := by
    rw [harmonicNumber_succ, harmonicNumber_zero]; norm_num
  have hh3 : harmonicNumber 3 = 11 / 6 := by
    rw [harmonicNumber_succ, harmonicNumber_succ, harmonicNumber_succ, harmonicNumber_zero]
    norm_num
  refine ⟨?_, ?_, ?_, h4, ?_⟩
  · simpa [hh1] using h1
  · norm_num [hh1, hh3] at h2 ⊢
    exact h2
  · norm_num at h3 ⊢
    exact h3
  · norm_num at h5 ⊢
    exact h5

private example :
    let z : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    let v : Fin 3 → ℂ := stdPosVec (0 : Fin 2)
    ballBoundaryGap z = 3 / 4 ∧
    specialHarmonicGreen v (ballLift z) ≤ 9 / 2 ∧
    |(specialKudlaGreen v (ballLift z) - specialHarmonicGreen v (ballLift z)) -
        (kudlaLogConst - Real.log (2 * Real.pi) + 1)| ≤
      (2 * Real.pi + 2) / 3 := by
  intro z v
  have hsq : ballSqNorm z = 1 / 4 := by
    rw [ballSqNorm_def, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hgap : ballBoundaryGap z = 3 / 4 := by rw [ballBoundaryGap_def, hsq]; norm_num
  have hv : hermNormSq v = 1 := hermNormSq_stdPosVec (0 : Fin 2)
  have hparam : specialCycleParam v (ballLift z) = 1 / 3 := by
    rw [specialCycleParam_stdPosVec_ballLift, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hnorm : ‖hermForm (ballLift z) v‖ = 1 / 2 := by
    have hsq_eq : ‖hermForm (ballLift z) v‖ ^ 2 = 1 / 4 := by
      have hp := specialCycleParam_ballLift_eq v z
      rw [hparam, hv, hgap] at hp
      norm_num at hp
      linarith
    have hnn := norm_nonneg (hermForm (ballLift z) v)
    nlinarith
  have hdec := specialHarmonicGreen_le_boundaryGap_pow (d := 2) (by omega)
    (by rw [hv]; norm_num) (by rw [hgap]; norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hnorm.ge
  rw [hv, hgap] at hdec
  have hdiff := abs_specialKudlaGreen_sub_specialHarmonicGreen_le (d := 2) (by omega)
    (by rw [hv]; norm_num) ((ballBoundaryGap_pos_iff z).mp (by rw [hgap]; norm_num))
    (norm_pos_iff.mp (by rw [hnorm]; norm_num))
  have hh1 : harmonicNumber 1 = 1 := by
    rw [harmonicNumber_succ, harmonicNumber_zero]; norm_num
  rw [hv, hparam, mul_one, show (2 - 1 : ℕ) = 1 by rfl, hh1] at hdiff
  refine ⟨hgap, by linarith, by linarith⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
