/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.BooleanAnalysis.Bonami
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Computability.Circuit.PolynomialThreshold

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.InvarianceLevy
import CslibFrontier.Foundations.BooleanAnalysis.InvarianceNoise
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Data.Finset.PaleyZygmund
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate

/-!
# Bonami–Beckner Hypercontractivity and Invariance for Regular Multilinear Polynomials

This module develops $(2, 4)$-hypercontractivity (Bonami–Beckner), $\tau$-regularity
(`Inf_i(p) ≤ τ * Var(p)`), smooth-test-function and Lipschitz invariance principles against
independent standard Gaussians, and Berry–Esseen CDF closeness, small-ball anti-concentration, and
robust $L^1$ Chow closeness for $\tau$-regular linear threshold functions, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.BooleanFunction.cubeVariance`: hypercube variance `𝔼 x, (p x - 𝔼 y, p y) ^ 2`.
- `PaperLib.BooleanFunction.IsTauRegular`: `∀ i, influence i p ≤ τ * cubeVariance p`.
- `PaperLib.BooleanFunction.stdGaussianCubeMeasure`: standard Gaussian product measure
  `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)` on `ι → ℝ`.

## Main results

- `PaperLib.BooleanFunction.bonami_beckner_two_four_noise`,
  `PaperLib.BooleanFunction.bonami_beckner_two_four_degree`,
  `PaperLib.BooleanFunction.bonami_beckner_two_four_centered`,
  `PaperLib.BooleanFunction.bonami_beckner_lpNorm_four_le`,
  `PaperLib.BooleanFunction.bonami_beckner_tail_bound`,
  `PaperLib.BooleanFunction.bonami_beckner_anticonc_lower`: Bonami–Beckner $(2, 4)$
  hypercontractivity, degree-$d$ $L^4$–$L^2$ bounds, exponential tail bounds, and Paley–Zygmund
  anti-concentration on $\{-1, +1\}^\iota$.
- `PaperLib.BooleanFunction.abs_expect_comp_sub_gaussian_comp_contDiff_four`,
  `PaperLib.BooleanFunction.abs_expect_comp_std_sub_gaussian_comp_contDiff_four`,
  `PaperLib.BooleanFunction.abs_expect_comp_sub_gaussian_comp_contDiff_three`,
  `PaperLib.BooleanFunction.abs_expect_comp_sub_gaussian_comp_lipschitz`,
  `PaperLib.BooleanFunction.levy_gaussian_le_add_of_isTauRegular`,
  `PaperLib.BooleanFunction.levy_gaussian_sub_le_of_isTauRegular`: Mossel–O'Donnell–Oleszkiewicz
  invariance principle for $\tau$-regular multilinear polynomials ($C^4$, $C^3$, Lipschitz, and
  Lévy distance).
- `PaperLib.BooleanFunction.berryEsseen_cdf_of_isTauRegular_linear`,
  `PaperLib.BooleanFunction.smallBall_of_isTauRegular_linear`,
  `PaperLib.BooleanFunction.expect_abs_sub_le_of_isTauRegular_ltf_chow`: quantitative Berry–Esseen
  closeness, small-ball anti-concentration, and robust $L^1$ Chow closeness for $\tau$-regular
  linear threshold functions.

## References

- A. Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*, Ann. Inst. Fourier 20
  (1970), no. 2, 335–402, `doi:10.5802/aif.357`.
- W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975), no. 1, 159–182,
  `doi:10.2307/1970980`.
- E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: invariance and optimality*, Ann. of Math. 171 (2010), no. 1, 295–341,
  `doi:10.4007/annals.2010.171.295`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapters 9 & 11,
  `ISBN 978-1-107-03832-5`.
-/

public section

namespace PaperLib.BooleanFunction

open Cslib.BitString Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

/-! ### Cube Variance, $\tau$-Regularity, and Standard Gaussian Cube Measure -/

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hypercube variance `𝔼 x, (p x - 𝔼 y, p y) ^ 2` of `p : (ι → Bool) → ℝ`. -/
noncomputable def cubeVariance (p : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x : ι → Bool, (p x - 𝔼 y : ι → Bool, p y) ^ 2

/-- Definitional unfolding of `PaperLib.BooleanFunction.cubeVariance`. -/
lemma cubeVariance_def (p : (ι → Bool) → ℝ) :
    cubeVariance p = 𝔼 x : ι → Bool, (p x - 𝔼 y : ι → Bool, p y) ^ 2 := by rfl

/-- Hypercube variance is nonnegative. -/
lemma cubeVariance_nonneg (p : (ι → Bool) → ℝ) : 0 ≤ cubeVariance p :=
  Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Spectral formula for `cubeVariance`: `Var(p) = ∑_{S ≠ ∅} p̂(S)^2`. -/
theorem cubeVariance_eq_sum_fourierCoeff_sq (p : (ι → Bool) → ℝ) :
    cubeVariance p = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅), fourierCoeff p S ^ 2 := by
  simpa only [cubeVariance_def] using expect_sub_expect_sq_eq_sum_fourierCoeff_sq p

/-- Variance is bounded above by the second moment: `Var(p) ≤ 𝔼[p^2]`. -/
lemma cubeVariance_le_expect_sq (p : (ι → Bool) → ℝ) :
    cubeVariance p ≤ 𝔼 x : ι → Bool, p x ^ 2 := by
  rw [cubeVariance_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- Adding a constant leaves `cubeVariance` unchanged. -/
@[simp] lemma cubeVariance_add_const (p : (ι → Bool) → ℝ) (c : ℝ) :
    cubeVariance (fun x ↦ p x + c) = cubeVariance p := by
  simp only [cubeVariance_def, Finset.expect_add_distrib, Fintype.expect_const]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  ring

/-- Subtracting a constant leaves `cubeVariance` unchanged. -/
@[simp] lemma cubeVariance_sub_const (p : (ι → Bool) → ℝ) (c : ℝ) :
    cubeVariance (fun x ↦ p x - c) = cubeVariance p := by
  simpa only [sub_eq_add_neg] using cubeVariance_add_const p (-c)

/-- Scaling `p` by `c` scales `cubeVariance` by `c ^ 2`. -/
@[simp] lemma cubeVariance_const_mul (c : ℝ) (p : (ι → Bool) → ℝ) :
    cubeVariance (fun x ↦ c * p x) = c ^ 2 * cubeVariance p := by
  simp only [cubeVariance_def]
  have h0 : (𝔼 y : ι → Bool, c * p y) = c * 𝔼 y : ι → Bool, p y := (Finset.mul_expect _ _ _).symm
  simp_rw [h0]
  have h1 : ∀ x : ι → Bool, (c * p x - c * 𝔼 y : ι → Bool, p y) ^ 2 =
      c ^ 2 * (p x - 𝔼 y : ι → Bool, p y) ^ 2 := fun x ↦ by ring
  simp_rw [h1]
  rw [← Finset.mul_expect]

/-- `p` is `τ`-regular if every coordinate influence satisfies `Inf_i(p) ≤ τ * Var(p)`. -/
def IsTauRegular (τ : ℝ) (p : (ι → Bool) → ℝ) : Prop :=
  ∀ i : ι, influence i p ≤ τ * cubeVariance p

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsTauRegular`. -/
lemma isTauRegular_def (τ : ℝ) (p : (ι → Bool) → ℝ) :
    IsTauRegular τ p = ∀ i : ι, influence i p ≤ τ * cubeVariance p := by rfl

/-- Characterization of `PaperLib.BooleanFunction.IsTauRegular`. -/
@[grind =] lemma isTauRegular_iff (τ : ℝ) (p : (ι → Bool) → ℝ) :
    IsTauRegular τ p ↔ ∀ i : ι, influence i p ≤ τ * cubeVariance p := by exact Iff.rfl

/-- Monotonicity of `IsTauRegular` in `τ`. -/
lemma IsTauRegular.mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {p : (ι → Bool) → ℝ}
    (hp : IsTauRegular τ₁ p) : IsTauRegular τ₂ p := fun i ↦
  (hp i).trans (mul_le_mul_of_nonneg_right hτ (cubeVariance_nonneg p))

/-- Any constant function (`cubeVariance p = 0`) is `τ`-regular for every `τ : ℝ`. -/
lemma IsTauRegular.of_cubeVariance_eq_zero {τ : ℝ} {p : (ι → Bool) → ℝ}
    (hp : cubeVariance p = 0) : IsTauRegular τ p := by
  intro i
  rw [hp, mul_zero, influence_eq_sum_fourierCoeff_sq]
  have hzero : ∀ S : Finset ι, i ∈ S → fourierCoeff p S ^ 2 = 0 := by
    intro S hi
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem hi
    have hsum0 : ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T ≠ ∅), fourierCoeff p T ^ 2 = 0 :=
      (cubeVariance_eq_sum_fourierCoeff_sq p).symm.trans hp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 S
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
  exact le_of_eq (Finset.sum_eq_zero fun S hS ↦ hzero S (Finset.mem_filter.mp hS).2)

/-- Scaling by `c` preserves `τ`-regularity. -/
lemma IsTauRegular.const_mul {τ : ℝ} {p : (ι → Bool) → ℝ} (hp : IsTauRegular τ p) (c : ℝ) :
    IsTauRegular τ (fun x ↦ c * p x) := by
  intro i
  have hinf : influence i (fun x ↦ c * p x) = c ^ 2 * influence i p := by
    simp only [influence_eq_sum_fourierCoeff_sq, fourierCoeff_const_mul, mul_pow, ← mul_sum]
  rw [hinf, cubeVariance_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp i) (sq_nonneg c)

end Definitions

/-- Standard Gaussian product measure `⨂ i : ι, gaussianReal 0 1` on `ι → ℝ`. -/
noncomputable def stdGaussianCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ gaussianReal 0 1)

/-- Definitional unfolding of `PaperLib.BooleanFunction.stdGaussianCubeMeasure`. -/
@[grind =] lemma stdGaussianCubeMeasure_def (ι : Type*) [Fintype ι] :
    stdGaussianCubeMeasure ι = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by rfl

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGaussianCubeMeasure ι) := by
  rw [stdGaussianCubeMeasure_def]; infer_instance

/-! ### Bonami–Beckner $(2, 4)$-Hypercontractivity and Exponential Tail Bounds -/

section BonamiBeckner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bonami–Beckner $(2, 4)$-Hypercontractivity** for the noise operator `T_{1/√3}`:
`𝔼 (T_{1/√3} p)^4 ≤ (𝔼 p^2)^2` [Bonami 1970; Beckner 1975; O'Donnell Sec. 9.2]. -/
theorem bonami_beckner_two_four_noise (p : (ι → Bool) → ℝ) :
    𝔼 x : ι → Bool, noiseOp (Real.sqrt 3)⁻¹ p x ^ 4 ≤ (𝔼 x : ι → Bool, p x ^ 2) ^ 2 :=
  expect_noiseOp_pow_four_le p

/-- **Bonami–Beckner $(2, 4)$ Lemma for Degree-`≤ d` Polynomials**:
if `fourierCoeff p S = 0` for all `d < #S`, then `𝔼[p^4] ≤ 9^d * (𝔼[p^2])^2`. -/
theorem bonami_beckner_two_four_degree {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) :
    𝔼 x : ι → Bool, p x ^ 4 ≤ (9 : ℝ) ^ d * (𝔼 x : ι → Bool, p x ^ 2) ^ 2 :=
  expect_pow_four_le_of_fourierCoeff_eq_zero hp

/-- **Centered Bonami–Beckner $(2, 4)$ Lemma**: if `fourierCoeff p S = 0` for all `d < #S`,
then `𝔼[(p - 𝔼[p])^4] ≤ 9^d * Var(p)^2`. -/
theorem bonami_beckner_two_four_centered {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) :
    𝔼 x : ι → Bool, (p x - 𝔼 y : ι → Bool, p y) ^ 4 ≤ (9 : ℝ) ^ d * cubeVariance p ^ 2 := by
  refine bonami_beckner_two_four_degree fun S hS ↦ ?_
  have hne : S ≠ ∅ := by intro hE; rw [hE, card_empty] at hS; exact Nat.not_lt_zero _ hS
  simp [fourierCoeff_sub, hp S hS, fourierCoeff_const, hne]

/-- **$L^4$–$L^2$ Bonami–Beckner Norm Bound**: if `fourierCoeff p S = 0` for all `d < #S`, then
`‖p‖₄ ≤ √3 ^ d * ‖p‖₂`. -/
theorem bonami_beckner_lpNorm_four_le {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) :
    Cslib.lpNorm 4 p ≤ Real.sqrt 3 ^ d * Cslib.lpNorm 2 p := by
  simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using
    lpNorm_le_sqrt_pow_mul_lpNorm_two_of_fourierCoeff_eq_zero (by norm_num : (2 : ℝ) ≤ 4) hp

/-- **Bonami–Beckner Exponential Tail Bound** [O'Donnell Thm. 9.23]:
if `p` has degree at most `d`, positive variance `Var(p) > 0`, and `t ≥ √(2 e)^d`, then
`Pr[|p - 𝔼[p]| ≥ t √Var(p)] ≤ exp(-(d / (2 e)) * t^(2 / d))`. -/
theorem bonami_beckner_tail_bound {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) (hV : 0 < cubeVariance p)
    {t : ℝ} (ht : Real.sqrt (2 * Real.exp 1) ^ d ≤ t) :
    (dens {x : ι → Bool | t * Real.sqrt (cubeVariance p) ≤ |p x - 𝔼 y : ι → Bool, p y|} : ℝ) ≤
      Real.exp (-((d : ℝ) / (2 * Real.exp 1) * t ^ (2 / (d : ℝ)))) := by
  let q : (ι → Bool) → ℝ := fun x ↦ p x - 𝔼 y : ι → Bool, p y
  have hq_mem : q ∈ lowDegree ℝ ι d := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    have hne : S ≠ ∅ := by intro hE; rw [hE, card_empty] at hS; exact Nat.not_lt_zero _ hS
    simp [q, fourierCoeff_sub, hp S hS, fourierCoeff_const, hne]
  have hq_l2 : Cslib.lpNorm 2 q = Real.sqrt (cubeVariance p) := by
    rw [Cslib.lpNorm_two, cubeVariance_def]
  have hq_pos : 0 < Cslib.lpNorm 2 q := hq_l2 ▸ Real.sqrt_pos.mpr hV
  simpa [q, hq_l2] using dens_le_exp_neg_mul_rpow hq_mem hq_pos ht

/-- **Bonami–Beckner + Paley–Zygmund Anti-Concentration Lower Bound**:
if `p` has degree at most `d` and `0 < 𝔼[p^2]`, then for every `t ∈ [0, 1]`,
`(1 - t^2)^2 / 9^d ≤ Pr[|p(x)| > t √(𝔼[p^2])]`. -/
theorem bonami_beckner_anticonc_lower {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0)
    (hm : 0 < 𝔼 x : ι → Bool, p x ^ 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / (9 : ℝ) ^ d ≤
      (dens {x : ι → Bool | t * Real.sqrt (𝔼 z : ι → Bool, p z ^ 2) < |p x|} : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Fintype.sq_one_sub_sq_le_mul_dens_of_expect_pow_four_le
    (bonami_beckner_two_four_degree hp) hm ht0 ht1

end BonamiBeckner

/-! ### Invariance Principle for $\tau$-Regular Multilinear Polynomials -/

section RegularInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic influence sum bound for `τ`-regular degree-`≤ d` polynomials:
`∑_i Inf_i(p)^2 ≤ d * τ * Var(p)^2`. -/
theorem IsTauRegular.sum_influence_sq_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {p : (ι → Bool) → ℝ}
    (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p) :
    ∑ i : ι, influence i p ^ 2 ≤ (d : ℝ) * τ * cubeVariance p ^ 2 := by
  have htot : ∑ i : ι, influence i p ≤ (d : ℝ) * cubeVariance p := by
    change totalInfluence p ≤ (d : ℝ) * cubeVariance p
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, cubeVariance_eq_sum_fourierCoeff_sq]
    have hcoeff0 : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0 :=
      totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg
    have hsum1 : ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅),
          (S.card : ℝ) * fourierCoeff p S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
      have hE : S = ∅ := by simpa using hSn
      simp [hE]
    rw [hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hS : d < S.card
    · rw [hcoeff0 S hS, sq, mul_zero, mul_zero, mul_zero]
    · have hle : S.card ≤ d := not_lt.mp hS
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (sq_nonneg _)
  calc
    ∑ i : ι, influence i p ^ 2
        = ∑ i : ι, influence i p * influence i p := by simp_rw [sq]
    _ ≤ ∑ i : ι, (τ * cubeVariance p) * influence i p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hp_reg i) (influence_nonneg i p)
    _ = (τ * cubeVariance p) * ∑ i : ι, influence i p := by rw [← Finset.mul_sum]
    _ ≤ (τ * cubeVariance p) * ((d : ℝ) * cubeVariance p) := by
        refine mul_le_mul_of_nonneg_left htot (mul_nonneg hτ (cubeVariance_nonneg p))
    _ = (d : ℝ) * τ * cubeVariance p ^ 2 := by ring

/-- Three-halves power influence sum bound for `τ`-regular degree-`≤ d` polynomials:
`∑_i Inf_i(p)^(3/2) ≤ d * √τ * Var(p)^(3/2)`. -/
theorem IsTauRegular.sum_influence_rpow_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {p : (ι → Bool) → ℝ}
    (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p) :
    ∑ i : ι, influence i p ^ ((3 : ℝ) / 2) ≤
      (d : ℝ) * Real.sqrt τ * cubeVariance p ^ ((3 : ℝ) / 2) := by
  have htot : ∑ i : ι, influence i p ≤ (d : ℝ) * cubeVariance p := by
    change totalInfluence p ≤ (d : ℝ) * cubeVariance p
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, cubeVariance_eq_sum_fourierCoeff_sq]
    have hcoeff0 : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0 :=
      totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg
    have hsum1 : ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff p S ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅),
          (S.card : ℝ) * fourierCoeff p S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
      have hE : S = ∅ := by simpa using hSn
      simp [hE]
    rw [hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hS : d < S.card
    · rw [hcoeff0 S hS, sq, mul_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hS)) (sq_nonneg _)
  have hterm : ∀ i : ι, influence i p ^ ((3 : ℝ) / 2) =
      Real.sqrt (influence i p) * influence i p := fun i ↦ by
    have hnn := influence_nonneg i p
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add' hnn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
  have hsqrt_le : ∀ i : ι, Real.sqrt (influence i p) ≤ Real.sqrt τ * Real.sqrt (cubeVariance p) :=
    fun i ↦ by
      rw [← Real.sqrt_mul hτ]
      exact Real.sqrt_le_sqrt (hp_reg i)
  have hv_rpow : Real.sqrt (cubeVariance p) * cubeVariance p = cubeVariance p ^ ((3 : ℝ) / 2) := by
    have hnn := cubeVariance_nonneg p
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.rpow_add' hnn (by norm_num), Real.rpow_one]
  calc
    ∑ i : ι, influence i p ^ ((3 : ℝ) / 2)
        = ∑ i : ι, Real.sqrt (influence i p) * influence i p := Finset.sum_congr rfl fun i _ ↦
          hterm i
    _ ≤ ∑ i : ι, (Real.sqrt τ * Real.sqrt (cubeVariance p)) * influence i p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hsqrt_le i) (influence_nonneg i p)
    _ = (Real.sqrt τ * Real.sqrt (cubeVariance p)) * ∑ i : ι, influence i p := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt τ * Real.sqrt (cubeVariance p)) * ((d : ℝ) * cubeVariance p) := by
        refine mul_le_mul_of_nonneg_left htot
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (d : ℝ) * Real.sqrt τ * (Real.sqrt (cubeVariance p) * cubeVariance p) := by ring
    _ = (d : ℝ) * Real.sqrt τ * cubeVariance p ^ ((3 : ℝ) / 2) := by rw [hv_rpow]

/-- **Invariance Principle ($C^4$ Smooth Test Functions)** for `τ`-regular multilinear polynomials:
`|𝔼_x ψ(p(x)) - ∫ ψ(P(z)) dγ_I(z)| ≤ (C / 12) * d * 9^d * τ * Var(p)^2`. -/
theorem abs_expect_comp_sub_gaussian_comp_contDiff_four {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 4 ψ y| ≤ C) :
    |𝔼 x : ι → Bool, ψ (p x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι| ≤
      C / 12 * (d : ℝ) * (9 : ℝ) ^ d * τ * cubeVariance p ^ 2 := by
  have hgauss : ∀ _i : ι, HasInvarianceMoments (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal
  have hinv := abs_expect_comp_sub_integral_comp_multilinearEval_le
    (fun _ : ι ↦ gaussianReal 0 1) hgauss hp_deg hψ hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hinf := hp_reg.sum_influence_sq_le hτ hp_deg
  calc
    |𝔼 x : ι → Bool, ψ (p x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι|
        ≤ C / 12 * (9 : ℝ) ^ d * ∑ i : ι, influence i p ^ 2 := hinv
    _ ≤ C / 12 * (9 : ℝ) ^ d * ((d : ℝ) * τ * cubeVariance p ^ 2) := by
        refine mul_le_mul_of_nonneg_left hinf (by positivity)
    _ = C / 12 * (d : ℝ) * (9 : ℝ) ^ d * τ * cubeVariance p ^ 2 := by ring

/-- **Standardized $C^4$ Invariance Principle** for `τ`-regular multilinear polynomials with
positive variance: replacing `p` by `p / √Var(p)` removes the `Var(p)^2` factor, giving error
at most `(C / 12) * d * 9^d * τ`. -/
theorem abs_expect_comp_std_sub_gaussian_comp_contDiff_four {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    (hV : 0 < cubeVariance p) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {C : ℝ}
    (hC : ∀ y, |iteratedDeriv 4 ψ y| ≤ C) :
    let σ : ℝ := Real.sqrt (cubeVariance p)
    let pStd : (ι → Bool) → ℝ := fun x ↦ σ⁻¹ * p x
    |𝔼 x : ι → Bool, ψ (pStd x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff pStd) z) ∂stdGaussianCubeMeasure ι| ≤
      C / 12 * (d : ℝ) * (9 : ℝ) ^ d * τ := by
  intro σ pStd
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV
  have hvar_std : cubeVariance pStd = 1 := by
    simp only [pStd, cubeVariance_const_mul, inv_pow, σ, Real.sq_sqrt hV.le]
    exact inv_mul_cancel₀ hV.ne'
  have hreg_std : IsTauRegular τ pStd := hp_reg.const_mul σ⁻¹
  have hdeg_std : totalDegree pStd ≤ d := by
    rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [show pStd = fun x ↦ σ⁻¹ * p x from rfl, fourierCoeff_const_mul,
      totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg S hS, mul_zero]
  have hbound := abs_expect_comp_sub_gaussian_comp_contDiff_four hτ hdeg_std hreg_std hψ hC
  simpa only [hvar_std, one_pow, mul_one] using hbound

/-- **Invariance Principle ($C^3$ Smooth Test Functions)** for `τ`-regular multilinear polynomials:
`|𝔼_x ψ(p(x)) - ∫ ψ(P(z)) dγ_I(z)| ≤ (C / 3) * d * 3^d * √τ * Var(p)^(3/2)`. -/
theorem abs_expect_comp_sub_gaussian_comp_contDiff_three {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    |𝔼 x : ι → Bool, ψ (p x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι| ≤
      C / 3 * (d : ℝ) * (3 : ℝ) ^ d * Real.sqrt τ * cubeVariance p ^ ((3 : ℝ) / 2) := by
  have hgauss : ∀ _i : ι, HasInvarianceMoments (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal
  have hinv := abs_expect_comp_sub_integral_comp_multilinearEval_le_of_contDiff_three
    (fun _ : ι ↦ gaussianReal 0 1) hgauss hp_deg hψ hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hinf := hp_reg.sum_influence_rpow_le hτ hp_deg
  calc
    |𝔼 x : ι → Bool, ψ (p x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι|
        ≤ C / 3 * (3 : ℝ) ^ d * ∑ i : ι, influence i p ^ ((3 : ℝ) / 2) := hinv
    _ ≤ C / 3 * (3 : ℝ) ^ d * ((d : ℝ) * Real.sqrt τ * cubeVariance p ^ ((3 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left hinf (by positivity)
    _ = C / 3 * (d : ℝ) * (3 : ℝ) ^ d * Real.sqrt τ * cubeVariance p ^ ((3 : ℝ) / 2) := by ring

private lemma stdPoly_props {d : ℕ} {τ : ℝ} {p : (ι → Bool) → ℝ}
    (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p) (hV : 0 < cubeVariance p) :
    let σ : ℝ := Real.sqrt (cubeVariance p)
    let pStd : (ι → Bool) → ℝ := fun x ↦ σ⁻¹ * p x
    cubeVariance pStd ≤ 1 ∧ (∀ i : ι, influence i pStd ≤ τ) ∧ totalDegree pStd ≤ d := by
  intro σ pStd
  have hveq : cubeVariance pStd = 1 := by
    simp only [pStd, cubeVariance_const_mul, inv_pow, σ, Real.sq_sqrt hV.le]
    exact inv_mul_cancel₀ hV.ne'
  refine ⟨hveq.le, fun i ↦ ?_, ?_⟩
  · have h1 := (hp_reg.const_mul σ⁻¹) i
    rwa [hveq, mul_one] at h1
  · rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [show pStd = fun x ↦ σ⁻¹ * p x from rfl, fourierCoeff_const_mul,
      totalDegree_le_iff_fourierCoeff_eq_zero.mp hp_deg S hS, mul_zero]

/-- **Invariance Principle ($K$-Lipschitz Test Functions)** for `τ`-regular multilinear
polynomials: `|𝔼_x ψ(p(x)) - ∫ ψ(P(z)) dγ_I(z)| ≤ 9 * K * 2^d * τ^(1/4) * √Var(p)`. -/
theorem abs_expect_comp_sub_gaussian_comp_lipschitz {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    |𝔼 x : ι → Bool, ψ (p x) -
        ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι| ≤
      9 * (K : ℝ) * (2 : ℝ) ^ d * τ ^ (1 / 4 : ℝ) * Real.sqrt (cubeVariance p) := by
  by_cases hV : cubeVariance p = 0
  · have hconst : ∀ x : ι → Bool, p x = 𝔼 y : ι → Bool, p y := by
      have h0 : 𝔼 x : ι → Bool, (p x - 𝔼 y : ι → Bool, p y) ^ 2 = 0 := hV
      rw [Fintype.expect_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)] at h0
      intro x
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun h0 x))
    have hcoeff0 : ∀ S : Finset ι, S ≠ ∅ → fourierCoeff p S = 0 := by
      intro S hS
      have hsum0 : ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T ≠ ∅), fourierCoeff p T ^ 2 = 0 :=
        (cubeVariance_eq_sum_fourierCoeff_sq p).symm.trans hV
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 S
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))
    have hme : ∀ z : ι → ℝ, multilinearEval (fourierCoeff p) z = 𝔼 y : ι → Bool, p y := by
      intro z
      rw [multilinearEval_def]
      have hsub : ∑ S : Finset ι, fourierCoeff p S * ∏ i ∈ S, z i =
          fourierCoeff p ∅ * ∏ i ∈ (∅ : Finset ι), z i :=
        Finset.sum_eq_single ∅
          (fun S _ hS ↦ by rw [hcoeff0 S hS, zero_mul]) (fun h ↦ absurd (Finset.mem_univ ∅) h)
      rw [hsub, Finset.prod_empty, mul_one, fourierCoeff_empty]
    have hL : 𝔼 x : ι → Bool, ψ (p x) = ψ (𝔼 y : ι → Bool, p y) := by
      rw [Finset.expect_congr rfl fun x _ ↦ congrArg ψ (hconst x), Fintype.expect_const]
    have hR : ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι =
        ψ (𝔼 y : ι → Bool, p y) := by
      simp_rw [hme]
      simp [integral_const, probReal_univ]
    rw [hL, hR, sub_self, abs_zero, hV, Real.sqrt_zero, mul_zero]
  · have hVpos : 0 < cubeVariance p := lt_of_le_of_ne (cubeVariance_nonneg p) (Ne.symm hV)
    let σ : ℝ := Real.sqrt (cubeVariance p)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hVpos
    let pStd : (ι → Bool) → ℝ := fun x ↦ σ⁻¹ * p x
    obtain ⟨hvar_std, hreg_std, hdeg_std⟩ := stdPoly_props hp_deg hp_reg hVpos
    let σNN : ℝ≥0 := ⟨σ, hσ_pos.le⟩
    let ψScaled : ℝ → ℝ := fun y ↦ ψ (σ * y)
    have hψScaled : LipschitzWith (K * σNN) ψScaled := by
      have hmul : LipschitzWith σNN (fun y : ℝ ↦ σ * y) := by
        refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
        have hcoe : (σNN : ℝ) = σ := rfl
        rw [hcoe]
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hσ_pos]
        exact le_rfl
      exact hψ.comp hmul
    have hgauss : ∀ _i : ι, HasInvarianceMoments (gaussianReal 0 1) :=
      fun _ ↦ hasInvarianceMoments_gaussianReal
    have hinv :=
      Cslib.BitString.abs_expect_comp_sub_integral_comp_multilinearEval_le_of_lipschitzWith
      (fun _ : ι ↦ gaussianReal 0 1) hgauss hdeg_std hvar_std hτ hreg_std hψScaled
    have hp_eq : ∀ x, ψScaled (pStd x) = ψ (p x) := fun x ↦ by
      simp only [ψScaled, pStd, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    have hme_eq : ∀ z : ι → ℝ,
        ψScaled (multilinearEval (fourierCoeff pStd) z) =
          ψ (multilinearEval (fourierCoeff p) z) := fun z ↦ by
      have hsc : multilinearEval (fourierCoeff pStd) z =
          σ⁻¹ * multilinearEval (fourierCoeff p) z := by
        simp only [multilinearEval_def, show pStd = fun x ↦ σ⁻¹ * p x from rfl,
          fourierCoeff_const_mul, mul_assoc, ← Finset.mul_sum]
      simp only [ψScaled, hsc, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    change |𝔼 x : ι → Bool, ψScaled (pStd x) -
        ∫ z : ι → ℝ, ψScaled (multilinearEval (fourierCoeff pStd) z) ∂stdGaussianCubeMeasure ι| ≤
      9 * ((K * σNN : ℝ≥0) : ℝ) * (2 : ℝ) ^ d * τ ^ (1 / 4 : ℝ) at hinv
    simp_rw [hp_eq, hme_eq] at hinv
    calc
      |𝔼 x : ι → Bool, ψ (p x) -
          ∫ z : ι → ℝ, ψ (multilinearEval (fourierCoeff p) z) ∂stdGaussianCubeMeasure ι|
          ≤ 9 * ((K * σNN : ℝ≥0) : ℝ) * (2 : ℝ) ^ d * τ ^ (1 / 4 : ℝ) := hinv
      _ = 9 * (K : ℝ) * (2 : ℝ) ^ d * τ ^ (1 / 4 : ℝ) * σ := by
          have hcoe : ((K * σNN : ℝ≥0) : ℝ) = (K : ℝ) * σ := rfl
          rw [hcoe]
          ring

/-- **Lévy-Distance Invariance Principle (Upper Bound)** [O'Donnell Cor. 11.70]:
for `τ`-regular degree-`≤ d` `p` with `Var(p) > 0` and `δ = 4 * 2^d * τ^(1/5)`,
`Pr[p(x) ≤ u] ≤ Pr[P(G) ≤ u + δ √Var(p)] + δ`. -/
theorem levy_gaussian_le_add_of_isTauRegular {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    (hV : 0 < cubeVariance p) (u : ℝ) :
    let δ : ℝ := 4 * (2 : ℝ) ^ d * τ ^ (1 / 5 : ℝ)
    let σ : ℝ := Real.sqrt (cubeVariance p)
    (dens {x : ι → Bool | p x ≤ u} : ℝ) ≤
      (stdGaussianCubeMeasure ι).real
        {z : ι → ℝ | multilinearEval (fourierCoeff p) z ≤ u + δ * σ} + δ := by
  intro δ σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV
  let pStd : (ι → Bool) → ℝ := fun x ↦ σ⁻¹ * p x
  obtain ⟨hvar_std, hreg_std, hdeg_std⟩ := stdPoly_props hp_deg hp_reg hV
  have hgauss : ∀ _i : ι, HasInvarianceMoments (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal
  have hlev := dens_le_le_measureReal_multilinearEval_le_add
    (fun _ : ι ↦ gaussianReal 0 1) hgauss hdeg_std hvar_std hτ hreg_std (σ⁻¹ * u)
  have hset1 : Finset.univ.filter (fun x : ι → Bool ↦ pStd x ≤ σ⁻¹ * u) =
      Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pStd]
    exact mul_le_mul_iff_of_pos_left (inv_pos.mpr hσ_pos)
  have hset2 : {z : ι → ℝ | multilinearEval (fourierCoeff pStd) z ≤ σ⁻¹ * u + δ} =
      {z : ι → ℝ | multilinearEval (fourierCoeff p) z ≤ u + δ * σ} := by
    ext z
    have hsc : multilinearEval (fourierCoeff pStd) z =
        σ⁻¹ * multilinearEval (fourierCoeff p) z := by
      simp only [multilinearEval_def, show pStd = fun x ↦ σ⁻¹ * p x from rfl,
        fourierCoeff_const_mul, mul_assoc, ← Finset.mul_sum]
    have hadd : σ⁻¹ * u + δ = σ⁻¹ * (u + δ * σ) := by field_simp [hσ_pos.ne']
    simp only [Set.mem_ofPred_eq, hsc, hadd]
    exact mul_le_mul_iff_of_pos_left (inv_pos.mpr hσ_pos)
  change (dens (Finset.univ.filter (fun x : ι → Bool ↦ pStd x ≤ σ⁻¹ * u)) : ℝ) ≤
      (stdGaussianCubeMeasure ι).real
        {z : ι → ℝ | multilinearEval (fourierCoeff pStd) z ≤ σ⁻¹ * u + δ} + δ at hlev
  rw [hset1, hset2] at hlev
  exact hlev

/-- **Lévy-Distance Invariance Principle (Lower Bound)** [O'Donnell Cor. 11.70]:
for `τ`-regular degree-`≤ d` `p` with `Var(p) > 0` and `δ = 4 * 2^d * τ^(1/5)`,
`Pr[P(G) ≤ u - δ √Var(p)] - δ ≤ Pr[p(x) ≤ u]`. -/
theorem levy_gaussian_sub_le_of_isTauRegular {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : totalDegree p ≤ d) (hp_reg : IsTauRegular τ p)
    (hV : 0 < cubeVariance p) (u : ℝ) :
    let δ : ℝ := 4 * (2 : ℝ) ^ d * τ ^ (1 / 5 : ℝ)
    let σ : ℝ := Real.sqrt (cubeVariance p)
    (stdGaussianCubeMeasure ι).real
        {z : ι → ℝ | multilinearEval (fourierCoeff p) z ≤ u - δ * σ} - δ ≤
      (dens {x : ι → Bool | p x ≤ u} : ℝ) := by
  intro δ σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV
  let pStd : (ι → Bool) → ℝ := fun x ↦ σ⁻¹ * p x
  obtain ⟨hvar_std, hreg_std, hdeg_std⟩ := stdPoly_props hp_deg hp_reg hV
  have hgauss : ∀ _i : ι, HasInvarianceMoments (gaussianReal 0 1) :=
    fun _ ↦ hasInvarianceMoments_gaussianReal
  have hlev := measureReal_multilinearEval_le_sub_le_dens
    (fun _ : ι ↦ gaussianReal 0 1) hgauss hdeg_std hvar_std hτ hreg_std (σ⁻¹ * u)
  have hset1 : Finset.univ.filter (fun x : ι → Bool ↦ pStd x ≤ σ⁻¹ * u) =
      Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pStd]
    exact mul_le_mul_iff_of_pos_left (inv_pos.mpr hσ_pos)
  have hset2 : {z : ι → ℝ | multilinearEval (fourierCoeff pStd) z ≤ σ⁻¹ * u - δ} =
      {z : ι → ℝ | multilinearEval (fourierCoeff p) z ≤ u - δ * σ} := by
    ext z
    have hsc : multilinearEval (fourierCoeff pStd) z =
        σ⁻¹ * multilinearEval (fourierCoeff p) z := by
      simp only [multilinearEval_def, show pStd = fun x ↦ σ⁻¹ * p x from rfl,
        fourierCoeff_const_mul, mul_assoc, ← Finset.mul_sum]
    have hsub : σ⁻¹ * u - δ = σ⁻¹ * (u - δ * σ) := by field_simp [hσ_pos.ne']
    simp only [Set.mem_ofPred_eq, hsc, hsub]
    exact mul_le_mul_iff_of_pos_left (inv_pos.mpr hσ_pos)
  change (stdGaussianCubeMeasure ι).real
      {z : ι → ℝ | multilinearEval (fourierCoeff pStd) z ≤ σ⁻¹ * u - δ} - δ ≤
      (dens (Finset.univ.filter (fun x : ι → Bool ↦ pStd x ≤ σ⁻¹ * u)) : ℝ) at hlev
  rw [hset1, hset2] at hlev
  exact hlev

end RegularInvariance

/-! ### Berry–Esseen Closeness, Anti-Concentration, and Regular LTF Chow Closeness -/

section BerryEsseenLinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma linear_eq_expect_add_sum_single (p : (ι → Bool) → ℝ)
    (hp_deg : ∀ S : Finset ι, 1 < S.card → fourierCoeff p S = 0) (x : ι → Bool) :
    p x = (𝔼 y : ι → Bool, p y) + ∑ i : ι, fourierCoeff p {i} * signVal (x i) := by
  have hsub : ∑ S : Finset ι, fourierCoeff p S * chi ℝ S x =
      ∑ S ∈ insert (∅ : Finset ι) (Finset.univ.image (fun i : ι ↦ ({i} : Finset ι))),
        fourierCoeff p S * chi ℝ S x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hSn
    have hlt : 1 < S.card := by
      by_contra hle
      have hS1 : S.card ≤ 1 := not_lt.mp hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h0 | h1
      · exact hSn.1 (Finset.card_eq_zero.mp h0)
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        exact hSn.2 a rfl
    rw [hp_deg S hlt, zero_mul]
  rw [← sum_fourierCoeff_mul_chi p x, hsub, Finset.sum_insert (by simp), Finset.sum_image]
  · simp only [fourierCoeff_empty, chi_empty, mul_one, chi_singleton]
  · intro a _ b _ hab; exact Finset.singleton_injective hab

/-- **Berry–Esseen CDF Closeness for $\tau$-Regular Linear Polynomials**:
for any degree-`≤ 1` `τ`-regular polynomial `p` with `Var(p) > 0`,
`|Pr[p(x) ≤ u] - Φ((u - 𝔼[p]) / √Var(p))| ≤ 27 * √τ` for all `u ∈ ℝ`. -/
theorem berryEsseen_cdf_of_isTauRegular_linear {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : ∀ S : Finset ι, 1 < S.card → fourierCoeff p S = 0)
    (hp_reg : IsTauRegular τ p) (hV : 0 < cubeVariance p) (u : ℝ) :
    |(dens {x : ι → Bool | p x ≤ u} : ℝ) -
        cdf (gaussianReal 0 1) ((u - 𝔼 y : ι → Bool, p y) / Real.sqrt (cubeVariance p))| ≤
      27 * Real.sqrt τ := by
  let n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ rademacher)
  let a : Fin n → ℝ := fun j ↦ fourierCoeff p {e j}
  let X : ℕ → (Fin n → ℝ) → ℝ := fun j z ↦
    if h : j < n then a ⟨j, h⟩ * z ⟨j, h⟩ else 0
  have hX_meas : ∀ j < n, AEMeasurable (X j) P := by
    intro j hj
    simp only [X, hj, ↓reduceDIte]
    exact (measurable_const.mul (measurable_pi_apply (⟨j, hj⟩ : Fin n))).aemeasurable
  have hind_fin : iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ a j * z j) P := by
    have hpi : iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j) P :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    exact hpi.comp (fun j t ↦ a j * t) (fun j ↦ measurable_const_mul (a j))
  have hind : iIndepFun ((Finset.range n).restrict X) P := by
    let φ : {j : ℕ // j ∈ Finset.range n} → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    have heq : (Finset.range n).restrict X = fun j z ↦ a (φ j) * z (φ j) := by
      ext j z
      simp [Finset.restrict, X, φ, Finset.mem_range.mp j.2]
    rw [heq]
    exact hind_fin.precomp hφ_inj
  have hmp : ∀ k : Fin n, MeasurePreserving (fun z : Fin n → ℝ ↦ z k) P rademacher :=
    fun k ↦ measurePreserving_eval (fun _ : Fin n ↦ rademacher) k
  have hint3 : ∀ j < n, Integrable (fun z ↦ |X j z| ^ 3) P := by
    intro j hj
    have hmem3 : MemLp (id : ℝ → ℝ) 3 rademacher :=
      hasInvarianceMoments_rademacher.memLp_four.mono_exponent (by norm_num)
    have hcomp : MemLp (fun z : Fin n → ℝ ↦ z ⟨j, hj⟩) 3 P :=
      hmem3.comp_measurePreserving (hmp ⟨j, hj⟩)
    have hint_z : Integrable (fun z : Fin n → ℝ ↦ |z ⟨j, hj⟩| ^ 3) P := by
      simpa only [Real.norm_eq_abs] using hcomp.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
    have h1 : (fun z : Fin n → ℝ ↦ |X j z| ^ 3) =
        fun z ↦ |a ⟨j, hj⟩| ^ 3 * |z ⟨j, hj⟩| ^ 3 := by
      ext z; simp [X, hj, abs_mul, mul_pow]
    rw [h1]
    exact hint_z.const_mul (|a ⟨j, hj⟩| ^ 3)
  have hmean : ∀ j < n, ∫ z, X j z ∂P = 0 := by
    intro j hj
    have h1 : (fun z : Fin n → ℝ ↦ X j z) = fun z ↦ a ⟨j, hj⟩ * z ⟨j, hj⟩ := by
      ext z; simp [X, hj]
    have hm := integral_map (μ := P) (φ := fun z : Fin n → ℝ ↦ z ⟨j, hj⟩)
      (measurable_pi_apply _).aemeasurable (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
    rw [(hmp ⟨j, hj⟩).map_eq, hasInvarianceMoments_rademacher.integral_id] at hm
    rw [h1, integral_const_mul, ← hm, mul_zero]
  have hvar_term : ∀ j : Fin n, ∫ z, X j.1 z ^ 2 ∂P = a j ^ 2 := by
    intro j
    have h1 : (fun z : Fin n → ℝ ↦ X j.1 z ^ 2) = fun z ↦ a j ^ 2 * z j ^ 2 := by
      ext z; simp [X, j.2, mul_pow]
    have hm := integral_map (μ := P) (φ := fun z : Fin n → ℝ ↦ z j)
      (measurable_pi_apply _).aemeasurable (f := fun s : ℝ ↦ s ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(hmp j).map_eq, hasInvarianceMoments_rademacher.integral_sq] at hm
    rw [h1, integral_const_mul, ← hm, mul_one]
  have hmom3_term : ∀ j : Fin n, ∫ z, |X j.1 z| ^ 3 ∂P = |a j| ^ 3 := by
    intro j
    have h1 : (fun z : Fin n → ℝ ↦ |X j.1 z| ^ 3) = fun z ↦ |a j| ^ 3 * |z j| ^ 3 := by
      ext z; simp [X, j.2, abs_mul, mul_pow]
    have hm := integral_map (μ := P) (φ := fun z : Fin n → ℝ ↦ z j)
      (measurable_pi_apply _).aemeasurable (f := fun s : ℝ ↦ |s| ^ 3)
      (continuous_abs.pow 3).measurable.aestronglyMeasurable
    have hrad3 : ∫ s : ℝ, |s| ^ 3 ∂rademacher = 1 := by
      rw [integral_rademacher]; norm_num
    rw [(hmp j).map_eq, hrad3] at hm
    rw [h1, integral_const_mul, ← hm, mul_one]
  have hVeq : ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂P = cubeVariance p := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, X j z ^ 2 ∂P) n]
    have hsum1 : ∑ j : Fin n, ∫ z, X j.1 z ^ 2 ∂P = ∑ j : Fin n, a j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hvar_term j
    rw [hsum1, cubeVariance_eq_sum_fourierCoeff_sq]
    have himg : Finset.univ.image (fun j : Fin n ↦ ({e j} : Finset ι)) ⊆
        Finset.univ.filter (fun S : Finset ι ↦ S ≠ ∅) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
      simp
    rw [← Finset.sum_subset himg]
    · rw [Finset.sum_image]
      intro j₁ _ j₂ _ hj
      exact e.injective (Finset.singleton_injective hj)
    · intro S hS hSn
      have hSne : S ≠ ∅ := (Finset.mem_filter.mp hS).2
      have hlt : 1 < S.card := by
        by_contra hle
        have hS1 : S.card ≤ 1 := not_lt.mp hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h0 | h1
        · exact hSne (Finset.card_eq_zero.mp h0)
        · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
          exact hSn (Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, by simp⟩)
      rw [hp_deg S hlt, zero_pow two_ne_zero]
  have hB : 0 < ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂P := hVeq ▸ hV
  have hL3eq : ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂P = ∑ j : Fin n, |a j| ^ 3 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, |X j z| ^ 3 ∂P) n]
    exact Finset.sum_congr rfl fun j _ ↦ hmom3_term j
  have ha_le : ∀ j : Fin n, |a j| ≤ Real.sqrt τ * Real.sqrt (cubeVariance p) := by
    intro j
    have ha_sq : a j ^ 2 ≤ influence (e j) p := by
      rw [influence_eq_sum_fourierCoeff_sq]
      exact Finset.single_le_sum (f := fun S : Finset ι ↦ fourierCoeff p S ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ {e j}, Finset.mem_singleton_self (e j)⟩)
    have hinf_le : a j ^ 2 ≤ τ * cubeVariance p := ha_sq.trans (hp_reg (e j))
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hτ]
    exact Real.sqrt_le_sqrt hinf_le
  have hL3_le : ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂P ≤
      Real.sqrt τ * Real.sqrt (cubeVariance p) * cubeVariance p := by
    rw [hL3eq]
    have hVsum : ∑ j : Fin n, a j ^ 2 = cubeVariance p := by
      rw [← hVeq, ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, X j z ^ 2 ∂P) n]
      exact Finset.sum_congr rfl fun j _ ↦ (hvar_term j).symm
    calc
      ∑ j : Fin n, |a j| ^ 3
          = ∑ j : Fin n, |a j| * a j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            calc
              |a j| ^ 3 = |a j| * |a j| ^ 2 := by ring
              _ = |a j| * a j ^ 2 := by rw [sq_abs]
      _ ≤ ∑ j : Fin n, (Real.sqrt τ * Real.sqrt (cubeVariance p)) * a j ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (ha_le j) (sq_nonneg _)
      _ = Real.sqrt τ * Real.sqrt (cubeVariance p) * ∑ j : Fin n, a j ^ 2 := by
            rw [← Finset.mul_sum]
      _ = Real.sqrt τ * Real.sqrt (cubeVariance p) * cubeVariance p := by rw [hVsum]
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hind hint3 hmean hB
    ((u - 𝔼 y : ι → Bool, p y) / Real.sqrt (cubeVariance p))
  have hσ_pos : 0 < Real.sqrt (cubeVariance p) := Real.sqrt_pos.mpr hV
  have hset_eq : {z : Fin n → ℝ | (Real.sqrt (∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range n, X j z ≤ (u - 𝔼 y : ι → Bool, p y) / Real.sqrt (cubeVariance p)} =
      {z : Fin n → ℝ | ∑ j : Fin n, a j * z j ≤ u - 𝔼 y : ι → Bool, p y} := by
    have hsum_z : ∀ w : Fin n → ℝ, ∑ j ∈ Finset.range n, X j w = ∑ j : Fin n, a j * w j :=
      fun w ↦ (Finset.sum_fin_eq_sum_range fun j : Fin n ↦ a j * w j).symm
    ext z
    simp_rw [hVeq, hsum_z]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, div_eq_inv_mul,
      mul_le_mul_iff_of_pos_left (inv_pos.mpr hσ_pos)]
  have hprob_eq : P.real {z : Fin n → ℝ |
      (Real.sqrt (∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j z ≤ (u - 𝔼 y : ι → Bool, p y) / Real.sqrt (cubeVariance p)} =
      (dens {x : ι → Bool | p x ≤ u} : ℝ) := by
    rw [hset_eq]
    have hmeas : MeasurableSet {z : Fin n → ℝ | ∑ j : Fin n, a j * z j ≤ u - 𝔼 y : ι → Bool, p y} :=
      measurableSet_le
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j))
        measurable_const
    classical
    rw [show P = Measure.pi (fun _ : Fin n ↦ rademacher) from rfl,
      measureReal_pi_rademacher hmeas, ← Fintype.expect_boole]
    simp only [Set.mem_ofPred_eq]
    have heq_f : 𝔼 x : Fin n → Bool,
        (if ∑ j : Fin n, a j * signVal (x j) ≤ u - 𝔼 y : ι → Bool, p y then (1 : ℝ) else 0) =
        𝔼 x : ι → Bool, (if p x ≤ u then (1 : ℝ) else 0) := by
      have h1 : ∀ x : Fin n → Bool,
          (if ∑ j : Fin n, a j * signVal (x j) ≤ u - 𝔼 y : ι → Bool, p y then (1 : ℝ) else 0) =
          (fun y : ι → Bool ↦ if p y ≤ u then (1 : ℝ) else 0) (fun i ↦ x (e.symm i)) := by
        intro x
        have hlin := linear_eq_expect_add_sum_single p hp_deg (fun i ↦ x (e.symm i))
        have hsum_e : ∑ i : ι, fourierCoeff p {i} * signVal (x (e.symm i)) =
            ∑ j : Fin n, a j * signVal (x j) := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [a]
        dsimp only
        rw [hlin, hsum_e]
        congr 1
        exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp_rw [h1]
      exact Fintype.expect_comp_arrowCongr e (fun y : ι → Bool ↦ if p y ≤ u then (1 : ℝ) else 0)
    rw [heq_f, Fintype.expect_boole]
  have hrhs_le : 27 * (∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
      ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂P ≤ 27 * Real.sqrt τ := by
    rw [hVeq]
    have hrpow : cubeVariance p ^ (-(3 / 2 : ℝ)) =
        (Real.sqrt (cubeVariance p) * cubeVariance p)⁻¹ := by
      rw [Real.rpow_neg hV.le, Real.sqrt_eq_rpow]
      have h32 : cubeVariance p ^ (1 / 2 : ℝ) * cubeVariance p = cubeVariance p ^ (3 / 2 : ℝ) := by
        conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hV,
          Real.rpow_one]
      rw [h32]
    have hmul_pos : 0 < Real.sqrt (cubeVariance p) * cubeVariance p := mul_pos hσ_pos hV
    calc
      27 * cubeVariance p ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂P
          ≤ 27 * cubeVariance p ^ (-(3 / 2 : ℝ)) *
              (Real.sqrt τ * Real.sqrt (cubeVariance p) * cubeVariance p) := by
            exact mul_le_mul_of_nonneg_left hL3_le (by positivity)
      _ = 27 * Real.sqrt τ *
            ((Real.sqrt (cubeVariance p) * cubeVariance p)⁻¹ *
              (Real.sqrt (cubeVariance p) * cubeVariance p)) := by
            rw [hrpow]; ring
      _ = 27 * Real.sqrt τ := by
            rw [inv_mul_cancel₀ hmul_pos.ne', mul_one]
  rw [hprob_eq] at hbe
  exact hbe.trans hrhs_le

/-- **Small-Ball Anti-Concentration for $\tau$-Regular Linear Polynomials**:
for any degree-`≤ 1` `τ`-regular polynomial `p` with `Var(p) > 0` and any `ε ≥ 0`,
`Pr[|p(x)| ≤ ε] ≤ √(2 / π) * (ε / √Var(p)) + 54 * √τ`. -/
theorem smallBall_of_isTauRegular_linear {τ : ℝ} (hτ : 0 ≤ τ)
    {p : (ι → Bool) → ℝ} (hp_deg : ∀ S : Finset ι, 1 < S.card → fourierCoeff p S = 0)
    (hp_reg : IsTauRegular τ p) (hV : 0 < cubeVariance p) {ε : ℝ} (hε : 0 ≤ ε) :
    (dens {x : ι → Bool | |p x| ≤ ε} : ℝ) ≤
      Real.sqrt (2 / Real.pi) * (ε / Real.sqrt (cubeVariance p)) + 54 * Real.sqrt τ := by
  classical
  let σ : ℝ := Real.sqrt (cubeVariance p)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ * σ * Real.sqrt (2 * Real.pi)
  have hη_pos : 0 < η := by positivity
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ -ε - η))
      (Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ ε)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : p x ≤ -ε - η := (Finset.mem_filter.mp hx1).2
    have h2 : |p x| ≤ ε := (Finset.mem_filter.mp hx2).2
    have h3 : -ε ≤ p x := (abs_le.mp h2).1
    linarith
  have hsub :
      Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ -ε - η) ∪
        Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ ε) ⊆
      Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ ε) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · have hlt : p x ≤ -ε - η := (Finset.mem_filter.mp h1).2
      linarith
    · exact (abs_le.mp (Finset.mem_filter.mp h2).2).2
  have hcard_le :
      (Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ -ε - η)).card +
        (Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ ε)).card ≤
      (Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ ε)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hdens_sub :
      (dens {x : ι → Bool | |p x| ≤ ε} : ℝ) ≤
        (dens {x : ι → Bool | p x ≤ ε} : ℝ) -
          (dens {x : ι → Bool | p x ≤ -ε - η} : ℝ) := by
    simp only [← Fintype.expect_boole, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    have hcard_r : ((Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ -ε - η)).card : ℝ) +
        ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ ε)).card : ℝ) ≤
        ((Finset.univ.filter (fun x : ι → Bool ↦ p x ≤ ε)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hpos_card : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos_card.le
  have hbe_hi := berryEsseen_cdf_of_isTauRegular_linear hτ hp_deg hp_reg hV ε
  have hbe_lo := berryEsseen_cdf_of_isTauRegular_linear hτ hp_deg hp_reg hV (-ε - η)
  have hhi : (dens {x : ι → Bool | p x ≤ ε} : ℝ) ≤
      cdf (gaussianReal 0 1) ((ε - 𝔼 y : ι → Bool, p y) / σ) + 27 * Real.sqrt τ := by
    linarith [(abs_le.mp hbe_hi).2]
  have hlo : cdf (gaussianReal 0 1) ((-ε - η - 𝔼 y : ι → Bool, p y) / σ) - 27 * Real.sqrt τ ≤
      (dens {x : ι → Bool | p x ≤ -ε - η} : ℝ) := by
    linarith [(abs_le.mp hbe_lo).1]
  let x₁ : ℝ := (ε - 𝔼 y : ι → Bool, p y) / σ
  let x₂ : ℝ := (-ε - η - 𝔼 y : ι → Bool, p y) / σ
  have hdiff : x₁ - x₂ = (2 * ε + η) / σ := by
    dsimp [x₁, x₂]
    field_simp [hσ_pos.ne']
    ring
  have hdiff_nn : 0 ≤ x₁ - x₂ := by
    rw [hdiff]
    exact div_nonneg (by linarith) hσ_pos.le
  have hcdf_diff : cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂ ≤
      (2 * ε + η) / (σ * Real.sqrt (2 * Real.pi)) := by
    have hg := gaussianReal_real_Iic_add_le (0 : ℝ) x₂ one_ne_zero hdiff_nn
    rw [show x₂ + (x₁ - x₂) = x₁ by ring, ← cdf_eq_real, ← cdf_eq_real, NNReal.coe_one, mul_one]
      at hg
    calc
      cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂
          ≤ (x₁ - x₂) / Real.sqrt (2 * Real.pi) := by linarith
      _ = (2 * ε + η) / (σ * Real.sqrt (2 * Real.pi)) := by
          rw [hdiff, div_div]
  have htwo_pi : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    have h1 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    calc
      2 / (Real.sqrt 2 * Real.sqrt Real.pi)
          = Real.sqrt 2 ^ 2 / (Real.sqrt 2 * Real.sqrt Real.pi) := by rw [← h1]
      _ = Real.sqrt 2 / Real.sqrt Real.pi := by
          field_simp
  have hmain : (2 * ε + η) / (σ * Real.sqrt (2 * Real.pi)) =
      Real.sqrt (2 / Real.pi) * (ε / σ) + δ := by
    calc
      (2 * ε + η) / (σ * Real.sqrt (2 * Real.pi))
          = (2 / Real.sqrt (2 * Real.pi)) * (ε / σ) + η / (σ * Real.sqrt (2 * Real.pi)) := by
            ring
      _ = Real.sqrt (2 / Real.pi) * (ε / σ) + δ := by
            rw [htwo_pi]
            dsimp [η]
            have hne1 : σ ≠ 0 := hσ_pos.ne'
            have hne2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
            field_simp [hne1, hne2]
  linarith

/-- **Robust $L^1$ Chow Closeness for $\tau$-Regular Linear Threshold Functions**:
if `p` has degree `≤ 1`, is `τ`-regular with `Var(p) > 0`, and satisfies `0 ≤ bangSign (f x) * p x`
everywhere, then for any bounded `g : (ι → Bool) → [-1, 1]` and `t > 0`,
`𝔼 |bangSign ∘ f - g| ≤ (‖p‖₂ / t) * ‖f̂^{≤ 1} - ĝ^{≤ 1}‖₂ + 2 √(2 / π) (t / √Var(p)) + 108 √τ`.
-/
theorem expect_abs_sub_le_of_isTauRegular_ltf_chow {τ : ℝ} (hτ : 0 ≤ τ)
    {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    (hp_deg : ∀ S : Finset ι, 1 < S.card → fourierCoeff p S = 0)
    (hp_reg : IsTauRegular τ p) (hV : 0 < cubeVariance p)
    (hp_sign : ∀ x, 0 ≤ PaperLib.BooleanCircuit.bangSign (f x) * p x)
    (hg : ∀ x, |g x| ≤ 1) {t : ℝ} (ht : 0 < t) :
    𝔼 x : ι → Bool, |PaperLib.BooleanCircuit.bangSign (f x) - g x| ≤
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) / t *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1),
          (fourierCoeff (fun y ↦ PaperLib.BooleanCircuit.bangSign (f y)) S -
            fourierCoeff g S) ^ 2) +
        2 * Real.sqrt (2 / Real.pi) * (t / Real.sqrt (cubeVariance p)) +
        108 * Real.sqrt τ := by
  classical
  have htr := PaperLib.BooleanCircuit.expect_abs_sub_le_of_truncMargin hp_deg hg hp_sign ht
  have hcard_le : (Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card ≤
      (Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ t)).card :=
    Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.le⟩
  have hprob_le : ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι ≤ (dens {x : ι → Bool | |p x| ≤ t} : ℝ) := by
    have hdens_eq : (dens {x : ι → Bool | |p x| ≤ t} : ℝ) =
        ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ t)).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι := by
      rw [← Fintype.expect_boole, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
      simp [Fintype.card_bool]
    rw [hdens_eq]
    have hcr : ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) ≤
        ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| ≤ t)).card : ℝ) := by
      exact_mod_cast hcard_le
    exact div_le_div_of_nonneg_right hcr (by positivity)
  have hsb := smallBall_of_isTauRegular_linear hτ hp_deg hp_reg hV ht.le
  have h2 : 2 * ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι ≤
      2 * Real.sqrt (2 / Real.pi) * (t / Real.sqrt (cubeVariance p)) + 108 * Real.sqrt τ := by
    calc
      2 * ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι
          = 2 * (((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
              (2 : ℝ) ^ Fintype.card ι) := by ring
      _ ≤ 2 * (dens {x : ι → Bool | |p x| ≤ t} : ℝ) :=
            mul_le_mul_of_nonneg_left hprob_le (by norm_num)
      _ ≤ 2 * (Real.sqrt (2 / Real.pi) * (t / Real.sqrt (cubeVariance p)) + 54 * Real.sqrt τ) :=
            mul_le_mul_of_nonneg_left hsb (by norm_num)
      _ = 2 * Real.sqrt (2 / Real.pi) * (t / Real.sqrt (cubeVariance p)) + 108 * Real.sqrt τ := by
            ring
  linarith

end BerryEsseenLinear

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Active nontrivial witness for `IsTauRegular`, invariance, and Berry–Esseen bounds: on
`Fin 4 → Bool`, the unbiased linear form `p x = ∑ i : Fin 4, signVal (x i)` has positive variance
`4`, coordinate influences `1`, hence `IsTauRegular (1 / 4) p`, and satisfies the Berry–Esseen CDF
closeness bound `|Pr[p ≤ u] - Φ(u / 2)| ≤ 27 / 2`. -/
private theorem exists_isTauRegular_linear_witness :
    let p : (Fin 4 → Bool) → ℝ := fun x ↦ ∑ i : Fin 4, signVal (x i)
    (∀ S : Finset (Fin 4), 1 < S.card → fourierCoeff p S = 0) ∧
    cubeVariance p = 4 ∧
    IsTauRegular (1 / 4) p ∧
    ∀ u : ℝ, |(dens {x : Fin 4 → Bool | p x ≤ u} : ℝ) -
      cdf (gaussianReal 0 1) (u / 2)| ≤ 27 / 2 := by
  intro p
  have hp_eq : p = fun x ↦ ∑ i : Fin 4, (1 : ℝ) * chi ℝ {i} x := by
    funext x
    simp [p, chi_singleton]
  have hcoeff : ∀ S : Finset (Fin 4), fourierCoeff p S = if S.card = 1 then 1 else 0 := by
    intro S
    have hp_sum : p = fun x ↦ ∑ T : Finset (Fin 4),
        (if T.card = 1 then (1 : ℝ) else 0) * chi ℝ T x := by
      funext x
      rw [hp_eq]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4)))))]
      · rw [Finset.sum_image]
        · simp
        · intro a _ b _ hab; exact Finset.singleton_injective hab
      · intro T _ hTn
        have hT1 : T.card ≠ 1 := by
          intro h1
          rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
          exact hTn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        simp [hT1]
    rw [hp_sum, fourierCoeff_sum_mul_chi]
  have hp_deg : ∀ S : Finset (Fin 4), 1 < S.card → fourierCoeff p S = 0 := by
    intro S hS
    simp [hcoeff S, ne_of_gt hS]
  have hvar : cubeVariance p = 4 := by
    rw [cubeVariance_eq_sum_fourierCoeff_sq]
    have himg : Finset.univ.image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))) =
        Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; simp
      · intro h1; rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩; exact ⟨i, rfl⟩
    have hsub : Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1) ⊆
        Finset.univ.filter (fun S : Finset (Fin 4) ↦ S ≠ ∅) := by
      intro S hS
      rw [Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ S, fun h0 ↦ ?_⟩
      rw [h0, Finset.card_empty] at hS
      exact Nat.zero_ne_one hS.2
    rw [← Finset.sum_subset hsub]
    · rw [← himg, Finset.sum_image]
      · simp [hcoeff]
      · intro a _ b _ hab; exact Finset.singleton_injective hab
    · intro S _ hSn
      have hne1 : S.card ≠ 1 := by
        intro h1; exact hSn (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1⟩)
      simp [hcoeff S, hne1]
  have hreg : IsTauRegular (1 / 4) p := by
    intro i
    rw [influence_eq_sum_fourierCoeff_sq, hvar]
    have hsub : ({({i} : Finset (Fin 4))} : Finset (Finset (Fin 4))) ⊆
        Finset.univ.filter (fun S : Finset (Fin 4) ↦ i ∈ S) := by
      intro S hS
      rw [Finset.mem_singleton] at hS
      subst hS
      simp
    have hinf_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ i ∈ S),
        fourierCoeff p S ^ 2 = 1 := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_singleton, hcoeff, Finset.card_singleton]
        norm_num
      · intro S hS hSn
        have hi : i ∈ S := (Finset.mem_filter.mp hS).2
        have hSne : S ≠ {i} := by simpa using hSn
        have hcard : S.card ≠ 1 := by
          intro h1
          rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
          have hj : i = j := Finset.mem_singleton.mp hi
          exact hSne (by rw [hj])
        simp [hcoeff S, hcard]
    rw [hinf_eq]
    norm_num
  have hexp0 : 𝔼 y : Fin 4 → Bool, p y = 0 := by
    rw [← fourierCoeff_empty, hcoeff ∅]
    simp
  refine ⟨hp_deg, hvar, hreg, fun u ↦ ?_⟩
  have hbe := berryEsseen_cdf_of_isTauRegular_linear (by norm_num) hp_deg hreg
    (by rw [hvar]; norm_num) u
  have hsq : Real.sqrt (cubeVariance p) = 2 := by
    rw [hvar, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htau : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hexp0, sub_zero, hsq, htau] at hbe
  linarith

end Witnesses

end PaperLib.BooleanFunction
