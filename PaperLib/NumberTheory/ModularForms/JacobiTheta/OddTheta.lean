/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

import Mathlib.LinearAlgebra.Vandermonde
import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero

/-!
# The Odd Jacobi Theta Function, Its Squared-Modulus Expansion, and Linear Independence

This module defines the odd (shifted) Jacobi theta function
$$\theta_1(z \mid \tau) = -\sum_{n \in \mathbb{Z}}
  \exp\!\bigl(i \pi \tau (n + \tfrac{1}{2})^2\bigr)
  \exp\!\bigl(2 \pi i (n + \tfrac{1}{2})(z + \tfrac{1}{2})\bigr)$$
for $z, \tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ (`PaperLib.Complex.oddJacobiTheta`),
relates it to Mathlib's two-variable Jacobi theta function `jacobiTheta₂`, and derives its
holomorphy, exact lattice zero locus, quasi-periodicity, oddness, squared-modulus Fourier
expansion, and linear independence theorems unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Complex.oddJacobiTheta`: the odd shifted two-variable Jacobi theta function
  $\theta_1(z \mid \tau)$.

## Main results

* `PaperLib.Complex.oddJacobiTheta_def`, `PaperLib.Complex.summable_oddJacobiTheta_term`,
  `PaperLib.Complex.hasSum_oddJacobiTheta`: definitional unfolding, absolute summability, and
  `HasSum` witness for $\mathrm{Im}\,\tau > 0$.
* `PaperLib.Complex.oddJacobiTheta_eq_neg_exp_mul_jacobiTheta₂`: bridge to `jacobiTheta₂`.
* `PaperLib.Complex.differentiable_oddJacobiTheta_fst`,
  `PaperLib.Complex.continuous_oddJacobiTheta_fst`, `PaperLib.Complex.oddJacobiTheta_eq_zero_iff`,
  `PaperLib.Complex.oddJacobiTheta_eq_zero_iff_exists_int`, `PaperLib.Complex.oddJacobiTheta_zero`,
  `PaperLib.Complex.oddJacobiTheta_add_one`, `PaperLib.Complex.oddJacobiTheta_add_tau`,
  `PaperLib.Complex.oddJacobiTheta_neg`, `PaperLib.Complex.oddJacobiTheta_add_int`,
  `PaperLib.Complex.oddJacobiTheta_add_nat`: holomorphy, exact lattice zero locus
  $\mathbb{Z}\tau + \mathbb{Z}$, quasi-periodicity, and oddness.
* `PaperLib.Complex.summable_normSq_oddJacobiTheta_term`,
  `PaperLib.Complex.hasSum_normSq_oddJacobiTheta`,
  `PaperLib.Complex.normSq_oddJacobiTheta_eq_tsum`: squared-modulus Fourier expansion of
  $\|\theta_1(z \mid \tau)\|^2$.
* `PaperLib.Complex.det_exp_vandermonde_ne_zero`,
  `PaperLib.Complex.eq_zero_of_sum_exp_vandermonde_eq_zero`: non-singularity of exponential
  Vandermonde matrices for distinct shifts in $[0, 1)$.
* `PaperLib.Complex.eq_zero_of_sum_exp_mul_oddJacobiTheta_eq_zero`: linear independence of shifted
  exponential-theta products $z \mapsto e^{2\pi i \alpha z} \theta_1(z + \tau \alpha + d \mid \tau)$
  for distinct $\alpha \in [0, 1)$.
* `PaperLib.Complex.eq_zero_of_sum_exp_mul_normSq_oddJacobiTheta_eq_zero`: linear independence of
  weighted squared-modulus theta functions
  $z \mapsto e^{-4\pi \alpha\,\mathrm{Im}\,z} \|\theta_1(z + \tau \alpha + \beta \mid \tau)\|^2$
  for distinct $(\alpha, \beta) \in [0, 1)^2$.
* `PaperLib.Complex.oddJacobiTheta_zero_I`, `PaperLib.Complex.oddJacobiTheta_half_I_ne_zero`:
  concrete vanishing and nonvanishing witnesses at $\tau = i$.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1996, `doi:10.1017/9781009004091`.
* J.-i. Igusa, *Theta Functions*, Grundlehren der mathematischen Wissenschaften, vol. 194,
  Springer, 1972, `doi:10.1007/978-3-642-65315-5`.
* D. B. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics, vol. 28, Birkhäuser, 1983,
  `doi:10.1007/978-1-4899-2843-6`.

## Tags

Jacobi theta function, odd theta function, zero locus, Fourier expansion, Vandermonde, linear
independence
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real ComplexConjugate Matrix

namespace PaperLib.Complex

/-! ### Definition, Summability, and Bridge to `jacobiTheta₂` -/

private def oddJacobiThetaTerm (z τ : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2) *
    Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2))

/-- The odd (shifted) Jacobi theta function
$$\theta_1(z \mid \tau) = -\sum_{n \in \mathbb{Z}}
  \exp\!\bigl(i \pi \tau (n + \tfrac{1}{2})^2\bigr)
  \exp\!\bigl(2 \pi i (n + \tfrac{1}{2})(z + \tfrac{1}{2})\bigr).$$ -/
@[expose] def oddJacobiTheta (z τ : ℂ) : ℂ :=
  - ∑' n : ℤ,
    Complex.exp (Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2))

/-- Definitional unfolding of `PaperLib.Complex.oddJacobiTheta`. -/
lemma oddJacobiTheta_def (z τ : ℂ) :
    oddJacobiTheta z τ =
      - ∑' n : ℤ,
        Complex.exp (Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) :=
  rfl

private lemma oddJacobiTheta_term_eq (n : ℤ) (z τ : ℂ) :
    oddJacobiThetaTerm z τ n =
      Complex.exp (Complex.I * Real.pi * τ / 4 + Complex.I * Real.pi * (z + 1 / 2)) *
        jacobiTheta₂_term n (z + (1 + τ) / 2) τ := by
  rw [oddJacobiThetaTerm, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The terms of the series defining `PaperLib.Complex.oddJacobiTheta z τ` are summable whenever
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_oddJacobiTheta_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦
      Complex.exp (Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2) *
        Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
  change Summable fun n : ℤ ↦ oddJacobiThetaTerm z τ n
  simp_rw [oddJacobiTheta_term_eq]
  exact ((summable_jacobiTheta₂_term_iff (z + (1 + τ) / 2) τ).mpr hτ).mul_left _

/-- `HasSum` witness for `-PaperLib.Complex.oddJacobiTheta z τ` when $\mathrm{Im}\,\tau > 0$. -/
theorem hasSum_oddJacobiTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum
      (fun n : ℤ ↦
        Complex.exp (Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2)))
      (-oddJacobiTheta z τ) := by
  rw [oddJacobiTheta_def, neg_neg]
  exact (summable_oddJacobiTheta_term z hτ).hasSum

/-- Bridge between `PaperLib.Complex.oddJacobiTheta` and Mathlib's `jacobiTheta₂`: for all
$z, \tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$\theta_1(z \mid \tau) = -e^{i\pi\tau/4 + i\pi(z + 1/2)}\,\theta(z + (1 + \tau)/2, \tau)$. -/
theorem oddJacobiTheta_eq_neg_exp_mul_jacobiTheta₂ (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    oddJacobiTheta z τ =
      -Complex.exp (Complex.I * Real.pi * τ / 4 + Complex.I * Real.pi * (z + 1 / 2)) *
        jacobiTheta₂ (z + (1 + τ) / 2) τ := by
  have h1 : HasSum (fun n : ℤ ↦ oddJacobiThetaTerm z τ n) (-oddJacobiTheta z τ) :=
    hasSum_oddJacobiTheta z hτ
  have h2 := (hasSum_jacobiTheta₂_term (z + (1 + τ) / 2) hτ).mul_left
    (Complex.exp (Complex.I * Real.pi * τ / 4 + Complex.I * Real.pi * (z + 1 / 2)))
  simp_rw [← oddJacobiTheta_term_eq] at h2
  linear_combination -h1.unique h2

/-! ### Holomorphy, Zero Locus, Quasi-Periodicity, and Oddness -/

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, the map $z \mapsto \theta_1(z \mid \tau)$ is
entire (holomorphic on $\mathbb{C}$). -/
@[fun_prop]
theorem differentiable_oddJacobiTheta_fst {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ oddJacobiTheta z τ) := by
  have heq : (fun z ↦ oddJacobiTheta z τ) = fun z ↦
      -Complex.exp (Complex.I * Real.pi * τ / 4 + Complex.I * Real.pi * (z + 1 / 2)) *
        jacobiTheta₂ (z + (1 + τ) / 2) τ :=
    funext fun z ↦ oddJacobiTheta_eq_neg_exp_mul_jacobiTheta₂ z hτ
  rw [heq]
  intro z
  have h1 : DifferentiableAt ℂ
      (fun w ↦ -Complex.exp (Complex.I * Real.pi * τ / 4 + Complex.I * Real.pi * (w + 1 / 2))) z :=
    ((((differentiableAt_id.add (differentiableAt_const _)).const_mul _).const_add _).cexp).neg
  have h2 : DifferentiableAt ℂ (fun w ↦ jacobiTheta₂ (w + (1 + τ) / 2) τ) z :=
    (differentiableAt_jacobiTheta₂_fst (z + (1 + τ) / 2) hτ).comp z
      (differentiableAt_id.add (differentiableAt_const _))
  exact h1.mul h2

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, the map $z \mapsto \theta_1(z \mid \tau)$ is
continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_oddJacobiTheta_fst {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (fun z ↦ oddJacobiTheta z τ) :=
  (differentiable_oddJacobiTheta_fst hτ).continuous

/-- Exact zero locus of `PaperLib.Complex.oddJacobiTheta`: for $\mathrm{Im}\,\tau > 0$,
$\theta_1(z \mid \tau) = 0$ if and only if $z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem oddJacobiTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    oddJacobiTheta z τ = 0 ↔ z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [oddJacobiTheta_eq_neg_exp_mul_jacobiTheta₂ z hτ, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (Complex.exp_ne_zero _)), jacobiTheta₂_eq_zero_iff hτ]
  have hadd : z + (1 + τ) / 2 + (1 + τ) / 2 = z + (τ + 1) := by ring
  rw [hadd]
  have hmem : τ + 1 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨1, 1, ?_⟩
    simp [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
  exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice.add_mem_iff_left hmem

/-- Explicit integer-combination form of the zero locus of `PaperLib.Complex.oddJacobiTheta`: for
$\mathrm{Im}\,\tau > 0$, $\theta_1(z \mid \tau) = 0$ if and only if $z = m \tau + n$ for some
$m, n \in \mathbb{Z}$. -/
theorem oddJacobiTheta_eq_zero_iff_exists_int {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    oddJacobiTheta z τ = 0 ↔ ∃ m n : ℤ, z = m * τ + n := by
  rw [oddJacobiTheta_eq_zero_iff hτ, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, eq_comm]

/-- For every $\tau$ with $\mathrm{Im}\,\tau > 0$, $\theta_1(0 \mid \tau) = 0$. -/
theorem oddJacobiTheta_zero {τ : ℂ} (hτ : 0 < τ.im) : oddJacobiTheta 0 τ = 0 :=
  (oddJacobiTheta_eq_zero_iff hτ 0).mpr (zero_mem _)

/-- Anti-periodicity of `PaperLib.Complex.oddJacobiTheta` under $z \mapsto z + 1$. -/
theorem oddJacobiTheta_add_one (z τ : ℂ) :
    oddJacobiTheta (z + 1) τ = -oddJacobiTheta z τ := by
  change -∑' n : ℤ, oddJacobiThetaTerm (z + 1) τ n = - -∑' n : ℤ, oddJacobiThetaTerm z τ n
  rw [neg_neg, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simp only [oddJacobiThetaTerm]
  have hexp :
      Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 + 1 / 2)) =
        -Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
    have hsplit :
        2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 + 1 / 2) =
          2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2) +
            (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  rw [hexp, mul_neg, neg_neg]

/-- Quasi-periodicity of `PaperLib.Complex.oddJacobiTheta` under $z \mapsto z + \tau$. -/
theorem oddJacobiTheta_add_tau (z τ : ℂ) :
    oddJacobiTheta (z + τ) τ =
      -Complex.exp (-2 * Real.pi * Complex.I * z - Real.pi * Complex.I * τ) *
        oddJacobiTheta z τ := by
  change -∑' n : ℤ, oddJacobiThetaTerm (z + τ) τ n =
    -Complex.exp (-2 * Real.pi * Complex.I * z - Real.pi * Complex.I * τ) *
      -∑' n : ℤ, oddJacobiThetaTerm z τ n
  rw [neg_mul, mul_neg, neg_neg]
  conv_lhs => rw [← tsum_neg]
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.coe_addRight]
  have hterm :
      oddJacobiThetaTerm (z + τ) τ n =
        -(Complex.exp (-2 * Real.pi * Complex.I * z - Real.pi * Complex.I * τ) *
          oddJacobiThetaTerm z τ (n + 1)) := by
    simp only [oddJacobiThetaTerm, Int.cast_add, Int.cast_one]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hexp :
        Complex.I * Real.pi * τ * ((n : ℂ) + 1 / 2) ^ 2 +
            2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + τ + 1 / 2) =
          (-2 * Real.pi * Complex.I * z - Real.pi * Complex.I * τ +
            (Complex.I * Real.pi * τ * ((n : ℂ) + 1 + 1 / 2) ^ 2 +
              2 * Complex.I * Real.pi * ((n : ℂ) + 1 + 1 / 2) * (z + 1 / 2))) -
            Real.pi * Complex.I := by
      ring
    rw [hexp, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [hterm, neg_neg]

/-- `PaperLib.Complex.oddJacobiTheta` is an odd function of $z$. -/
theorem oddJacobiTheta_neg (z τ : ℂ) :
    oddJacobiTheta (-z) τ = -oddJacobiTheta z τ := by
  change -∑' n : ℤ, oddJacobiThetaTerm (-z) τ n = - -∑' n : ℤ, oddJacobiThetaTerm z τ n
  rw [neg_neg, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [oddJacobiThetaTerm, Equiv.neg_apply, Equiv.coe_addRight, Int.cast_neg, Int.cast_add,
    Int.cast_one]
  have h1 : (-(n : ℂ) - 1 + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by ring
  have h2 :
      Complex.exp (2 * Complex.I * Real.pi * (-(n : ℂ) - 1 + 1 / 2) * (-z + 1 / 2)) =
        -Complex.exp (2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
    have hsplit :
        2 * Complex.I * Real.pi * (-(n : ℂ) - 1 + 1 / 2) * (-z + 1 / 2) =
          2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (z + 1 / 2) +
            (-n : ℤ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, div_neg, div_one]
  have hneg : -((n : ℂ) + 1) + 1 / 2 = -(n : ℂ) - 1 + 1 / 2 := by ring
  rw [hneg, h1, h2, mul_neg, neg_neg]

/-- Integer-shift transformation law $\theta_1(z + m \mid \tau) = (-1)^m \theta_1(z \mid \tau)$
for $m \in \mathbb{Z}$. -/
theorem oddJacobiTheta_add_int (z τ : ℂ) (m : ℤ) :
    oddJacobiTheta (z + (m : ℂ)) τ = (-1 : ℂ) ^ m * oddJacobiTheta z τ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : z + (((k : ℤ) + 1 : ℤ) : ℂ) = z + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [hadd, oddJacobiTheta_add_one, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred k ih =>
    have h1 := oddJacobiTheta_add_one (z + (((-(k : ℤ) - 1 : ℤ) : ℂ))) τ
    have hadd : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [hadd, ih] at h1
    have h2 : oddJacobiTheta (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) τ =
        -((-1 : ℂ) ^ (-(k : ℤ)) * oddJacobiTheta z τ) := by
      linear_combination h1
    rw [h2, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring

/-- Natural-number-shift transformation law
$\theta_1(z + m \mid \tau) = (-1)^m \theta_1(z \mid \tau)$ for $m \in \mathbb{N}$. -/
theorem oddJacobiTheta_add_nat (z τ : ℂ) (m : ℕ) :
    oddJacobiTheta (z + (m : ℂ)) τ = (-1 : ℂ) ^ m * oddJacobiTheta z τ := by
  simpa using oddJacobiTheta_add_int z τ (m : ℤ)

/-! ### Squared-Modulus Fourier Expansion -/

private def oddThetaNormSqTerm (z τ : ℂ) (m : ℤ) : ℂ :=
  oddJacobiTheta (2 * Complex.I * (z.im : ℂ) + τ * (m : ℂ) - 1 / 2)
      (2 * Complex.I * (τ.im : ℂ)) *
    Complex.exp (Complex.I * Real.pi * τ * (m : ℂ) ^ 2) *
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2))

private lemma oddJacobiTheta_normSq_term_algebra (z τ : ℂ) (m k : ℤ) :
    oddJacobiThetaTerm z τ (k + m) * conj (oddJacobiThetaTerm z τ k) =
      Complex.exp (Complex.I * Real.pi * (2 * Complex.I * (τ.im : ℂ)) * ((k : ℂ) + 1 / 2) ^ 2) *
        Complex.exp (2 * Complex.I * Real.pi * ((k : ℂ) + 1 / 2) *
          (2 * Complex.I * (z.im : ℂ) + τ * (m : ℂ) - 1 / 2 + 1 / 2)) *
        Complex.exp (Complex.I * Real.pi * τ * (m : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) := by
  simp only [oddJacobiThetaTerm, map_mul, ← Complex.exp_conj, map_add, map_div₀, map_one,
    map_ofNat, map_pow, map_intCast, conj_I, conj_ofReal]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hτ : τ - conj τ = 2 * Complex.I * (τ.im : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have hz : z - conj z = 2 * Complex.I * (z.im : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    ring
  push_cast
  linear_combination
    (Complex.I * Real.pi * ((k : ℂ) + 1 / 2) ^ 2) * hτ +
      (2 * Complex.I * Real.pi * ((k : ℂ) + 1 / 2)) * hz

private lemma summable_prod_shift_mul_conj {f : ℤ → ℂ} (hf : Summable f) :
    Summable fun p : ℤ × ℤ ↦ f (p.2 + p.1) * conj (f p.2) := by
  have hnorm : Summable fun n : ℤ ↦ ‖f n‖ := hf.norm
  have hprod_norm : Summable fun p : ℤ × ℤ ↦ ‖f p.1‖ * ‖f p.2‖ :=
    hnorm.mul_of_nonneg hnorm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable fun p : ℤ × ℤ ↦ f p.1 * conj (f p.2) :=
    Summable.of_norm (hprod_norm.congr fun p ↦ by
      rw [← RCLike.norm_conj (f p.2), ← norm_mul])
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (p.2 + p.1, p.2)) := by
    intro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  exact hprod.comp_injective hinj

private lemma summable_oddJacobiThetaTerm_prod_shift (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun p : ℤ × ℤ ↦
      oddJacobiThetaTerm z τ (p.2 + p.1) * conj (oddJacobiThetaTerm z τ p.2) :=
  summable_prod_shift_mul_conj (summable_oddJacobiTheta_term z hτ)

private lemma oddJacobiTheta_normSq_fourier_term_eq (z τ : ℂ) (m : ℤ) :
    oddThetaNormSqTerm z τ m =
      -∑' k : ℤ, oddJacobiThetaTerm z τ (k + m) * conj (oddJacobiThetaTerm z τ k) := by
  rw [oddThetaNormSqTerm, oddJacobiTheta_def, neg_mul, neg_mul, ← tsum_mul_right, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun k ↦ ?_
  exact (oddJacobiTheta_normSq_term_algebra z τ m k).symm

/-- Summability of the Fourier series for $\|\theta_1(z \mid \tau)\|^2$ when
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_normSq_oddJacobiTheta_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦
      oddJacobiTheta (2 * Complex.I * (z.im : ℂ) + τ * (m : ℂ) - 1 / 2)
          (2 * Complex.I * (τ.im : ℂ)) *
        Complex.exp (Complex.I * Real.pi * τ * (m : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) := by
  change Summable fun m : ℤ ↦ oddThetaNormSqTerm z τ m
  simp_rw [oddJacobiTheta_normSq_fourier_term_eq]
  exact (summable_oddJacobiThetaTerm_prod_shift z hτ).prod.neg

/-- Squared-modulus Fourier expansion of `PaperLib.Complex.oddJacobiTheta`: for all
$z, \tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$$\|\theta_1(z \mid \tau)\|^2 = -\sum_{m \in \mathbb{Z}}
  \theta_1\!\bigl(2i\,\mathrm{Im}\,z + m\tau - \tfrac{1}{2} \mid 2i\,\mathrm{Im}\,\tau\bigr)
  e^{i\pi\tau m^2} e^{2\pi i m (z + 1/2)}.$$ -/
theorem normSq_oddJacobiTheta_eq_tsum (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (‖oddJacobiTheta z τ‖ ^ 2 : ℂ) =
      -∑' m : ℤ,
        oddJacobiTheta (2 * Complex.I * (z.im : ℂ) + τ * (m : ℂ) - 1 / 2)
            (2 * Complex.I * (τ.im : ℂ)) *
          Complex.exp (Complex.I * Real.pi * τ * (m : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) := by
  have hterm_norm : Summable fun n : ℤ ↦ ‖oddJacobiThetaTerm z τ n‖ :=
    (summable_oddJacobiTheta_term z hτ).norm
  have hconj_norm : Summable fun n : ℤ ↦ ‖conj (oddJacobiThetaTerm z τ n)‖ := by
    simpa only [RCLike.norm_conj] using hterm_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2 + p.1, p.2)
      invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun ⟨m, k⟩ ↦ by ext <;> simp
      right_inv := fun ⟨n, k⟩ ↦ by ext <;> simp }
  have hprod' := summable_oddJacobiThetaTerm_prod_shift z hτ
  have h1 : (‖oddJacobiTheta z τ‖ ^ 2 : ℂ) = oddJacobiTheta z τ * conj (oddJacobiTheta z τ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have htheta : oddJacobiTheta z τ = -∑' n : ℤ, oddJacobiThetaTerm z τ n := rfl
  rw [h1, htheta, map_neg, neg_mul_neg, conj_tsum,
    tsum_mul_tsum_of_summable_norm hterm_norm hconj_norm, ← e.tsum_eq]
  have hsum_eq :
      ∑' p : ℤ × ℤ, oddJacobiThetaTerm z τ (e p).1 * conj (oddJacobiThetaTerm z τ (e p).2) =
        ∑' m : ℤ, ∑' k : ℤ, oddJacobiThetaTerm z τ (k + m) * conj (oddJacobiThetaTerm z τ k) :=
    hprod'.tsum_prod
  rw [hsum_eq]
  change _ = -∑' m : ℤ, oddThetaNormSqTerm z τ m
  simp_rw [oddJacobiTheta_normSq_fourier_term_eq]
  rw [tsum_neg, neg_neg]

/-- `HasSum` witness for the squared-modulus Fourier expansion of
`PaperLib.Complex.oddJacobiTheta`. -/
theorem hasSum_normSq_oddJacobiTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum
      (fun m : ℤ ↦
        oddJacobiTheta (2 * Complex.I * (z.im : ℂ) + τ * (m : ℂ) - 1 / 2)
            (2 * Complex.I * (τ.im : ℂ)) *
          Complex.exp (Complex.I * Real.pi * τ * (m : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)))
      (-(‖oddJacobiTheta z τ‖ ^ 2 : ℂ)) := by
  rw [normSq_oddJacobiTheta_eq_tsum z hτ, neg_neg]
  exact (summable_normSq_oddJacobiTheta_term z hτ).hasSum

/-! ### Exponential Vandermonde Matrix Non-Singularity -/

/-- The exponential Vandermonde matrix with entries
$\exp(2\pi i (m + 1)(\alpha_n - d))$ ($m, n \in \mathrm{Fin}\,N$) is nonsingular whenever
$\alpha : \mathrm{Fin}\,N \to \mathbb{R}$ is injective with values in $[0, 1)$. -/
theorem det_exp_vandermonde_ne_zero {N : ℕ} {α : Fin N → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ i, 0 ≤ α i ∧ α i < 1) (d : ℂ) :
    Matrix.det
      (Matrix.of fun m n : Fin N ↦
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) + 1 : ℂ) * ((α n : ℂ) - d))) ≠ 0 := by
  let v : Fin N → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * ((α n : ℂ) - d))
  have hv_ne : ∀ n : Fin N, v n ≠ 0 := fun n ↦ Complex.exp_ne_zero _
  have hv_inj : Function.Injective v := by
    intro i j hij
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
    have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiff : ((α i : ℂ) - (α j : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2
      linear_combination hk
    have hreal : α i - α j = (k : ℝ) := by
      have hre := congrArg Complex.re hdiff
      simpa using hre
    have hlt1 : (k : ℝ) < 1 := by linarith [(hα_mem i).2, (hα_mem j).1]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [(hα_mem i).1, (hα_mem j).2]
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hlt1
      have h2 : -1 < k := by exact_mod_cast hgt1
      omega
    have heq : α i = α j := by
      rw [hk0, Int.cast_zero] at hreal
      linarith
    exact hα_inj heq
  have hmat :
      (Matrix.of fun m n : Fin N ↦
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) + 1 : ℂ) * ((α n : ℂ) - d))) =
        (Matrix.vandermonde v)ᵀ * Matrix.diagonal v := by
    ext m n
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, v, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv_ne i)

/-- Finset form of exponential Vandermonde linear independence: if $s \subset [0, 1)$ is finite,
$d \in \mathbb{C}$, and $\sum_{a \in s} c_a e^{2\pi i m (a - d)} = 0$ for all
$1 \le m \le |s|$, then $c_a = 0$ for all $a \in s$. -/
theorem eq_zero_of_sum_exp_vandermonde_eq_zero {s : Finset ℝ}
    (hs : ∀ a ∈ s, 0 ≤ a ∧ a < 1) (d : ℂ) {c : ℝ → ℂ}
    (hsum : ∀ m ∈ Finset.Icc 1 s.card,
      ∑ a ∈ s, c a * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((a : ℂ) - d)) = 0) :
    ∀ a ∈ s, c a = 0 := by
  let e : Fin s.card ≃ s := (s.equivFinOfCardEq rfl).symm
  let α : Fin s.card → ℝ := fun i ↦ (e i : ℝ)
  have hα_inj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hα_mem : ∀ i, 0 ≤ α i ∧ α i < 1 := fun i ↦ hs (e i) (e i).2
  let M : Matrix (Fin s.card) (Fin s.card) ℂ :=
    Matrix.of fun m n : Fin s.card ↦
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) + 1 : ℂ) * ((α n : ℂ) - d))
  have hdet : M.det ≠ 0 := det_exp_vandermonde_ne_zero hα_inj hα_mem d
  let w : Fin s.card → ℂ := fun n ↦ c (α n)
  have hmul : M.mulVec w = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply, w]
    have hm_mem : (m : ℕ) + 1 ∈ Finset.Icc 1 s.card :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt m.isLt⟩
    have hm := hsum ((m : ℕ) + 1) hm_mem
    have hsum_fin :
        ∑ i : Fin s.card,
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) + 1 : ℂ) * ((α i : ℂ) - d)) *
              c (α i) =
          ∑ a ∈ s,
            c a * Complex.exp (2 * Real.pi * Complex.I * (((m : ℕ) + 1 : ℕ) : ℂ) *
              ((a : ℂ) - d)) := by
      rw [← Finset.sum_coe_sort s, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hsum_fin]
    exact hm
  have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro a ha
  have h := congrFun hw0 (e.symm ⟨a, ha⟩)
  simpa [w, α] using h

/-! ### Linear Independence of Shifted Exponential-Theta Products -/

private lemma oddJacobiTheta_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    oddJacobiTheta (1 / 2) τ ≠ 0 := by
  rw [ne_eq, oddJacobiTheta_eq_zero_iff_exists_int hτ]
  rintro ⟨m, n, hmn⟩
  have him := congrArg Complex.im hmn
  simp only [one_div, inv_im, im_ofNat, neg_zero, normSq_ofNat, zero_div, add_im,
    mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
  have hm0 : m = 0 := by
    have hmul0 : (m : ℝ) * τ.im = 0 := by linarith
    have : (m : ℝ) = 0 := (mul_eq_zero.mp hmul0).resolve_right hτ.ne'
    exact_mod_cast this
  have hre := congrArg Complex.re hmn
  rw [hm0] at hre
  simp only [Int.cast_zero, zero_mul, zero_add, one_div, inv_re, re_ofNat, normSq_ofNat,
    intCast_re] at hre
  have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
  have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- Linear independence of shifted exponential-theta products: for distinct shifts in $[0, 1)$,
the entire functions $z \mapsto e^{2\pi i \alpha z} \theta_1(z + \tau \alpha + d \mid \tau)$ are
$\mathbb{C}$-linearly independent. -/
theorem eq_zero_of_sum_exp_mul_oddJacobiTheta_eq_zero {s : Finset ℝ}
    (hs : ∀ α ∈ s, 0 ≤ α ∧ α < 1) {τ : ℂ} (hτ : 0 < τ.im) (d : ℂ) {c : ℝ → ℂ}
    (hsum : ∀ z : ℂ,
      ∑ α ∈ s,
        c α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * z) *
          oddJacobiTheta (z + τ * (α : ℂ) + d) τ = 0) :
    ∀ α ∈ s, c α = 0 := by
  have hshift_eq : ∀ (m : ℕ) (z : ℂ),
      ∑ α ∈ s,
        c α * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * z) *
            oddJacobiTheta (z + τ * (α : ℂ) + d) τ) = 0 := by
    intro m z
    have hm := hsum (z + (m : ℂ))
    have hfactor :
        ∑ α ∈ s,
          c α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (z + (m : ℂ))) *
            oddJacobiTheta (z + (m : ℂ) + τ * (α : ℂ) + d) τ =
        (-1 : ℂ) ^ m * ∑ α ∈ s,
          c α * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * z) *
              oddJacobiTheta (z + τ * (α : ℂ) + d) τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have harg : z + (m : ℂ) + τ * (α : ℂ) + d = z + τ * (α : ℂ) + d + (m : ℂ) := by ring
      have hexp :
          2 * Real.pi * Complex.I * (α : ℂ) * (z + (m : ℂ)) =
            2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) +
              2 * Real.pi * Complex.I * (α : ℂ) * z := by ring
      rw [harg, oddJacobiTheta_add_nat, hexp, Complex.exp_add]
      ring
    rw [hfactor, mul_eq_zero] at hm
    exact hm.resolve_left (pow_ne_zero m (by norm_num))
  intro α hα
  have hpoint : ∀ z : ℂ,
      c α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * z) *
        oddJacobiTheta (z + τ * (α : ℂ) + d) τ = 0 := fun z ↦ by
    simpa only [mul_assoc] using eq_zero_of_sum_exp_vandermonde_eq_zero hs 0
      (c := fun β ↦ c β * (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z) *
        oddJacobiTheta (z + τ * (β : ℂ) + d) τ))
      (fun m _ ↦ by
        simp_rw [sub_zero]
        rw [← hshift_eq m z]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      α hα
  let z₀ : ℂ := 1 / 2 - τ * (α : ℂ) - d
  have hz₀ : oddJacobiTheta (z₀ + τ * (α : ℂ) + d) τ ≠ 0 := by
    have harg : z₀ + τ * (α : ℂ) + d = 1 / 2 := by simp only [z₀]; ring
    rw [harg]
    exact oddJacobiTheta_half_ne_zero hτ
  have h0 := hpoint z₀
  rw [mul_assoc, mul_eq_zero] at h0
  exact h0.resolve_right (mul_ne_zero (Complex.exp_ne_zero _) hz₀)

/-! ### Linear Independence of Weighted Squared-Modulus Theta Functions -/

private lemma integral_exp_two_pi_I_int_mul (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    set a : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    let F : ℝ → ℂ := fun x ↦ Complex.exp (a * (x : ℂ)) / a
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (a * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ)) a x := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          Complex.ofRealCLM.hasDerivAt.const_mul a
      simpa only [mul_div_cancel_right₀ _ ha] using h1.cexp.div_const a
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (a * (1 : ℂ)) = 1 := by
      rw [mul_one, show a = (k : ℂ) * (2 * Real.pi * Complex.I) by simp [a]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

private lemma summable_normSq_oddJacobiTheta_norm {τ : ℂ} (hτ : 0 < τ.im) (y : ℝ) :
    Summable fun m : ℤ ↦ ‖oddThetaNormSqTerm (Complex.I * (y : ℂ)) τ m‖ := by
  let z0 : ℂ := Complex.I * (y : ℂ)
  have hprod_norm := (summable_oddJacobiThetaTerm_prod_shift z0 hτ).norm
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hprod_norm.prod
  rw [oddJacobiTheta_normSq_fourier_term_eq, norm_neg]
  exact norm_tsum_le_tsum_norm (hprod_norm.prod_factor m)

private lemma fourier_coeff_normSq_oddJacobiTheta {τ : ℂ} (hτ : 0 < τ.im) (y : ℝ) (p : ℝ × ℝ)
    (ℓ : ℤ) :
    ∫ x in (0 : ℝ)..1,
      (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ‖ ^ 2 : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) =
      -oddThetaNormSqTerm (Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ ℓ := by
  let y' : ℝ := y + τ.im * p.1
  let z0 : ℂ := Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)
  have hz0_im : z0.im = y' := by simp [z0, y', mul_im]
  have hz_im : ∀ x : ℝ, ((x : ℂ) + z0).im = y' := fun _ ↦ by simp [hz0_im]
  let f : ℤ → ℝ → ℂ := fun m x ↦
    -(oddThetaNormSqTerm ((x : ℂ) + z0) τ m *
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)))
  -- Step 1: Expand the squared modulus as a pointwise Fourier series in `x`.
  have hpoint : ∀ x : ℝ,
      (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ‖ ^ 2 : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) =
      ∑' m : ℤ, f m x := fun x ↦ by
    have harg : ((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ) = (x : ℂ) + z0 := by
      simp only [z0]; ring
    rw [harg, normSq_oddJacobiTheta_eq_tsum _ hτ, neg_mul, ← tsum_mul_right, ← tsum_neg]
    rfl
  -- Step 2: Show each summand has `x`-independent norm dominated by the `y'`-slice majorant.
  have hf_norm : ∀ m : ℤ, ∀ x : ℝ,
      ‖f m x‖ = ‖oddThetaNormSqTerm (Complex.I * (y' : ℂ)) τ m‖ := by
    intro m x
    have hy'_im : (Complex.I * (y' : ℂ)).im = y' := by simp
    simp only [f, oddThetaNormSqTerm, norm_neg, norm_mul, hz_im x, hy'_im]
    have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)).re = 0 by
        simp [mul_re, mul_im], Real.exp_zero]
    have hnorm2 :
        ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + z0 + 1 / 2))‖ =
          ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (Complex.I * (y' : ℂ) + 1 / 2))‖ := by
      rw [Complex.norm_exp, Complex.norm_exp]
      congr 1
      have hre_eq : ∀ w : ℂ,
          (2 * Real.pi * Complex.I * (m : ℂ) * w).re = -2 * Real.pi * (m : ℝ) * w.im := fun w ↦ by
        simp [mul_re, mul_im]
      rw [hre_eq, hre_eq, show ((x : ℂ) + z0 + 1 / 2).im = y' by simp [hz0_im],
        show (Complex.I * (y' : ℂ) + 1 / 2).im = y' by simp]
    rw [hnorm1, mul_one, hnorm2]
  -- Step 3: Swap the integral and infinite sum over `[0, 1]`.
  have hf_int : ∀ m : ℤ, Integrable (f m) (volume.restrict (Ioc (0 : ℝ) 1)) := fun m ↦ by
    have hcont : Continuous (f m) := by
      dsimp only [f, oddThetaNormSqTerm]
      simp_rw [hz_im]
      fun_prop
    exact hcont.integrableOn_Ioc
  have hf_sum : Summable fun m : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖f m x‖ := by
    have hconst : ∀ m : ℤ,
        ∫ x in Ioc (0 : ℝ) 1, ‖f m x‖ = ‖oddThetaNormSqTerm (Complex.I * (y' : ℂ)) τ m‖ :=
      fun m ↦ by simp_rw [hf_norm m]; simp
    simp_rw [hconst]
    exact summable_normSq_oddJacobiTheta_norm hτ y'
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hf_int hf_sum]
  -- Step 4: Evaluate each Fourier mode integral via orthogonality of `exp (2π i k x)`.
  have hterm_int : ∀ m : ℤ,
      ∫ x in Ioc (0 : ℝ) 1, f m x = if m = ℓ then -oddThetaNormSqTerm z0 τ ℓ else 0 := by
    intro m
    let C : ℂ := -oddThetaNormSqTerm z0 τ m
    have hfx : ∀ x : ℝ,
        f m x = C * Complex.exp (2 * Real.pi * Complex.I * ((m - ℓ : ℤ) : ℂ) * (x : ℂ)) := by
      intro x
      simp only [f, C, oddThetaNormSqTerm, hz_im x, hz0_im, neg_mul]
      congr 1
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + z0 + 1 / 2)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z0 + 1 / 2)) *
              Complex.exp (2 * Real.pi * Complex.I * ((m - ℓ : ℤ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc, hexp, ← mul_assoc]
    simp_rw [hfx]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_two_pi_I_int_mul (m - ℓ)]
    by_cases hm : m = ℓ
    · subst hm; simp [C]
    · simp [hm, sub_ne_zero.mpr hm]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

private lemma fourier_sum_normSq_oddJacobiTheta_eq_zero {τ : ℂ} (hτ : 0 < τ.im)
    {S : Finset (ℝ × ℝ)} {c : ℝ × ℝ → ℂ}
    (hsum : ∀ z : ℂ,
      ∑ p ∈ S,
        c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (z.im : ℂ)) *
          (‖oddJacobiTheta (z + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ‖ ^ 2 : ℂ) = 0)
    (y : ℝ) (ℓ : ℤ) :
    ∑ p ∈ S,
      c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
        (-oddThetaNormSqTerm (Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ ℓ) = 0 := by
  have hint_zero :
      ∫ x in (0 : ℝ)..1,
        (∑ p ∈ S,
          c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
            (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
              τ‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ))) = 0 := by
    have h0 : ∀ x : ℝ,
        ∑ p ∈ S,
          c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
            (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
              τ‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) = 0 := fun x ↦ by
      rw [← Finset.sum_mul]
      have hz := hsum ((x : ℂ) + Complex.I * (y : ℂ))
      rw [show ((x : ℂ) + Complex.I * (y : ℂ)).im = y by simp] at hz
      rw [hz, zero_mul]
    simp_rw [h0]; simp
  have hint_p : ∀ p ∈ S,
      IntervalIntegrable
        (fun x : ℝ ↦
          c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
            (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
              τ‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)))
        volume 0 1 := fun p _ ↦ by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont_theta : Continuous (fun x : ℝ ↦
        oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ) :=
      (continuous_oddJacobiTheta_fst hτ).comp (by fun_prop)
    have hcont_norm : Continuous (fun x : ℝ ↦
        (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
          τ‖ ^ 2 : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp hcont_theta)).pow 2
    exact (continuous_const.mul hcont_norm).mul (by fun_prop)
  rw [intervalIntegral.integral_finsetSum hint_p] at hint_zero
  rw [← hint_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst_pull :
      ∫ x in (0 : ℝ)..1,
        c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
          (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
            τ‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) =
      (c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ))) *
        ∫ x in (0 : ℝ)..1,
          (‖oddJacobiTheta (((x : ℂ) + Complex.I * (y : ℂ)) + τ * (p.1 : ℂ) + (p.2 : ℂ))
            τ‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hconst_pull, fourier_coeff_normSq_oddJacobiTheta hτ y p ℓ]

private lemma sum_fiberwise_normSq_fourier_eq (S : Finset (ℝ × ℝ)) (c : ℝ × ℝ → ℂ)
    (τ : ℂ) (y : ℝ) (ℓ : ℤ) [DecidableEq ℝ] :
    ∑ p ∈ S,
      c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) *
        (-oddThetaNormSqTerm (Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ ℓ) =
    -(Complex.exp (Complex.I * Real.pi * τ * (ℓ : ℂ) ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (Complex.I * (y : ℂ) + 1 / 2))) *
      ∑ α ∈ S.image Prod.fst,
        (Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * τ * (α : ℂ)) *
          ∑ p ∈ S.filter (fun q ↦ q.1 = α),
            c p * Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.2 : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (2 * Complex.I * (y : ℂ))) *
          oddJacobiTheta
            ((2 * Complex.I * (y : ℂ)) + (2 * Complex.I * (τ.im : ℂ)) * (α : ℂ) +
              (τ * (ℓ : ℂ) - 1 / 2))
            (2 * Complex.I * (τ.im : ℂ)) := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S.image Prod.fst)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 = α := (Finset.mem_filter.mp hp).2
  subst hp1
  have him : (Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)).im = y + τ.im * p.1 := by
    simp [mul_im]
  have harg :
      2 * Complex.I * ((Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ)).im : ℂ) +
          τ * (ℓ : ℂ) - 1 / 2 =
        (2 * Complex.I * (y : ℂ)) + (2 * Complex.I * (τ.im : ℂ)) * (p.1 : ℂ) +
          (τ * (ℓ : ℂ) - 1 / 2) := by
    rw [him]
    push_cast
    ring
  have hexp_y :
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (2 * Complex.I * (y : ℂ))) =
        Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) := by
    congr 1
    linear_combination (4 * Real.pi * (p.1 : ℂ) * (y : ℂ)) * Complex.I_mul_I
  have hexp_ell :
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) *
          (Complex.I * (y : ℂ) + τ * (p.1 : ℂ) + (p.2 : ℂ) + 1 / 2)) =
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (Complex.I * (y : ℂ) + 1 / 2)) *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * τ * (p.1 : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.2 : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  simp only [oddThetaNormSqTerm, harg, hexp_y, hexp_ell]
  ring

private lemma sum_exp_mul_oddJacobiTheta_eq_zero_of_imag_axis (S₁ : Finset ℝ) {τ' : ℂ}
    (hτ' : 0 < τ'.im) (d : ℂ) (a : ℝ → ℂ)
    (hreal : ∀ y : ℝ,
      ∑ α ∈ S₁,
        a α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (2 * Complex.I * (y : ℂ))) *
          oddJacobiTheta ((2 * Complex.I * (y : ℂ)) + τ' * (α : ℂ) + d) τ' = 0) :
    ∀ w : ℂ,
      ∑ α ∈ S₁,
        a α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * w) *
          oddJacobiTheta (w + τ' * (α : ℂ) + d) τ' = 0 := by
  let F : ℂ → ℂ := fun w ↦
    ∑ α ∈ S₁,
      a α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * w) *
        oddJacobiTheta (w + τ' * (α : ℂ) + d) τ'
  have hF_diff : Differentiable ℂ F := fun w ↦
    DifferentiableAt.fun_sum fun α _ ↦
      (((differentiableAt_id.const_mul _).cexp).const_mul _).mul
        ((differentiable_oddJacobiTheta_fst hτ' _).comp w
          ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _)))
  have hF_analytic : AnalyticOnNhd ℂ F Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff
  have hF_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hVo, h0V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    refine ⟨2 * Complex.I * ((r / 4 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hreal (r / 4)⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖2 * Complex.I * ((r / 4 : ℝ) : ℂ)‖ = r / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        ring
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by linarith))
  exact fun w ↦ hF_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hF_freq (Set.mem_univ w)

/-- Linear independence of weighted squared-modulus theta functions: for $\mathrm{Im}\,\tau > 0$
and distinct shifts $(\alpha, \beta) \in [0, 1)^2$, the functions
$z \mapsto e^{-4\pi\alpha\,\mathrm{Im}\,z} \|\theta_1(z + \tau \alpha + \beta \mid \tau)\|^2$
are $\mathbb{C}$-linearly independent. -/
theorem eq_zero_of_sum_exp_mul_normSq_oddJacobiTheta_eq_zero {τ : ℂ} (hτ : 0 < τ.im)
    {S : Finset (ℝ × ℝ)}
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1) {c : ℝ × ℝ → ℂ}
    (hsum : ∀ z : ℂ,
      ∑ p ∈ S,
        c p * Complex.exp (-4 * Real.pi * (p.1 : ℂ) * (z.im : ℂ)) *
          (‖oddJacobiTheta (z + τ * (p.1 : ℂ) + (p.2 : ℂ)) τ‖ ^ 2 : ℂ) = 0) :
    ∀ p ∈ S, c p = 0 := by
  classical
  -- Step 1: Project to the first-coordinate support `S₁ := S.image Prod.fst`.
  let S₁ : Finset ℝ := S.image Prod.fst
  have hS₁ : ∀ α ∈ S₁, 0 ≤ α ∧ α < 1 := by
    intro α hα
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨(hS p hp).1, (hS p hp).2.1⟩
  have h2τ : 0 < (2 * Complex.I * (τ.im : ℂ)).im := by
    simpa [mul_assoc] using mul_pos two_pos hτ
  -- Step 2: Show every `ℓ`-th Fourier fiber sum in the second coordinate vanishes for `α ∈ S₁`.
  have hinner_zero : ∀ (ℓ : ℤ), ∀ α ∈ S₁,
      ∑ p ∈ S.filter (fun q ↦ q.1 = α),
        c p * Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.2 : ℂ)) = 0 := by
    intro ℓ
    let c_hat : ℝ → ℂ := fun α ↦
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * τ * (α : ℂ)) *
        ∑ p ∈ S.filter (fun q ↦ q.1 = α),
          c p * Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.2 : ℂ))
    -- Step 2a: Extract the `ℓ`-th Fourier mode on `y`-slices and regroup by `α ∈ S₁`.
    have hlin_real : ∀ y : ℝ,
        ∑ α ∈ S₁,
          c_hat α *
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (2 * Complex.I * (y : ℂ))) *
            oddJacobiTheta
              ((2 * Complex.I * (y : ℂ)) + (2 * Complex.I * (τ.im : ℂ)) * (α : ℂ) +
                (τ * (ℓ : ℂ) - 1 / 2))
              (2 * Complex.I * (τ.im : ℂ)) = 0 := by
      intro y
      have hf := fourier_sum_normSq_oddJacobiTheta_eq_zero hτ hsum y ℓ
      have hfactor_common :
          -(Complex.exp (Complex.I * Real.pi * τ * (ℓ : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (Complex.I * (y : ℂ) + 1 / 2))) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      rw [sum_fiberwise_normSq_fourier_eq S c τ y ℓ, mul_eq_zero] at hf
      exact hf.resolve_left hfactor_common
    -- Step 2b: Extend from `i ℝ` to `ℂ` via the identity theorem and apply `θ₁` independence.
    have hF_zero := sum_exp_mul_oddJacobiTheta_eq_zero_of_imag_axis S₁ h2τ
      (τ * (ℓ : ℂ) - 1 / 2) c_hat hlin_real
    have hc_hat_zero := eq_zero_of_sum_exp_mul_oddJacobiTheta_eq_zero hS₁ h2τ
      (τ * (ℓ : ℂ) - 1 / 2) hF_zero
    exact fun α hα ↦ (mul_eq_zero.mp (hc_hat_zero α hα)).resolve_left (Complex.exp_ne_zero _)
  -- Step 3: For each `p ∈ S`, apply exponential Vandermonde non-singularity on the `p.1`-fiber.
  intro p hp
  have hp1 : p.1 ∈ S₁ := Finset.mem_image_of_mem _ hp
  let S₂ : Finset ℝ := (S.filter (fun q ↦ q.1 = p.1)).image Prod.snd
  have hS₂ : ∀ β ∈ S₂, 0 ≤ β ∧ β < 1 := by
    intro β hβ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hβ
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    exact ⟨(hS q hqS).2.2.1, (hS q hqS).2.2.2⟩
  have hvan : ∀ m ∈ Finset.Icc 1 S₂.card,
      ∑ β ∈ S₂,
        c (p.1, β) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((β : ℂ) - 0)) = 0 := by
    intro m _
    rw [Finset.sum_image]
    · convert hinner_zero (m : ℤ) p.1 hp1 using 2 with q hq
      have hqp : (p.1, q.2) = q := Prod.ext (Finset.mem_filter.mp hq).2.symm rfl
      rw [hqp, sub_zero]
      push_cast
      rfl
    · intro q₁ hq₁ q₂ hq₂ h2
      exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h2
  exact eq_zero_of_sum_exp_vandermonde_eq_zero hS₂ 0 hvan p.2
    (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)

/-! ### Concrete Witnesses -/

/-- Concrete vanishing witness at $\tau = i$: $\theta_1(0 \mid i) = 0$. -/
theorem oddJacobiTheta_zero_I : oddJacobiTheta 0 Complex.I = 0 :=
  oddJacobiTheta_zero (by simp)

/-- Concrete nonvanishing witness at $\tau = i$: $\theta_1(1/2 \mid i) \neq 0$. -/
theorem oddJacobiTheta_half_I_ne_zero : oddJacobiTheta (1 / 2) Complex.I ≠ 0 :=
  oddJacobiTheta_half_ne_zero (by simp)

end PaperLib.Complex

end
