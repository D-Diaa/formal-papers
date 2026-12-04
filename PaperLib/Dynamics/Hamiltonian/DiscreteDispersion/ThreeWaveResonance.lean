/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Dynamics.Hamiltonian.DiscreteDispersion.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three-Wave Non-Resonance and Small-Divisor Scaling on Periodic Lattices

This module establishes three-wave non-resonance and asymptotic small-divisor scaling for the
nearest-neighbor harmonic chain on the periodic lattice $\mathbb{Z}/N\mathbb{Z}$. For every
$N \ge 2$, strict concavity of $\sin$ on $(0, \pi)$ implies strict subadditivity of the acoustic
dispersion $\omega_N(k) = 2 \sin(\pi \cdot \mathrm{val}(k) / N)$ across all nonzero modes and rules
out exact three-wave resonances in every momentum channel $k_1 = \sigma_2 k_2 + \sigma_3 k_3$
($\sigma_2, \sigma_3 \in \{+1, -1\}$) for both dimensionless and physical angular frequencies
$\Omega_k = \sqrt{\mu / m}\,\omega_N(k)$ ($m, \mu > 0$). For $N \ge 5$, it derives exact
trigonometric factorizations, two-sided $O(N^{-3})$ small-divisor bounds on
$2\omega_N(1) - \omega_N(2)$, $O(N^{3/2})$ amplification lower bounds, and explicit witnesses on
$\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, and $\mathbb{Z}/5\mathbb{Z}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Dynamics.periodicAcousticFreq_lt_add`: strict subadditivity $\omega_N(k_1) < \omega_N(k_2) +
  \omega_N(k_3)$ for nonzero modes $k_1 = k_2 + k_3$ ($N \ge 2$).
* `Dynamics.threeWave_freq_add_sub_pos`, `Dynamics.threeWave_freq_add_sub_ne_zero`,
  `Dynamics.threeWave_freq_sub_sub_neg`, `Dynamics.threeWave_freq_sub_sub_ne_zero`,
  `Dynamics.threeWave_freq_neg_sub_neg`, `Dynamics.threeWave_freq_neg_sub_ne_zero`: absence of
  three-wave resonances in the sum, difference, and anti-sum channels.
* `Dynamics.threeWave_physFreq_add_sub_pos`, `Dynamics.threeWave_physFreq_add_sub_ne_zero`,
  `Dynamics.threeWave_physFreq_sub_sub_neg`, `Dynamics.threeWave_physFreq_sub_sub_ne_zero`,
  `Dynamics.threeWave_physFreq_neg_sub_neg`, `Dynamics.threeWave_physFreq_neg_sub_ne_zero`,
  `Dynamics.threeWave_physFreq_sign_ne_zero`: nonvanishing of physical three-wave denominators
  $\sigma_3 \Omega_{k_3} + \sigma_2 \Omega_{k_2} - \Omega_{k_1}$ for $m, \mu > 0$.
* `Dynamics.two_mul_periodicAcousticFreq_one_sub_two`,
  `Dynamics.two_pi_sq_div_cube_le_threeWave_mismatch`,
  `Dynamics.threeWave_mismatch_le_two_pi_cube_div_cube`, `Dynamics.threeWave_amplification_ge`,
  `Dynamics.threeWave_physAmplification_ge`: exact factorizations, $O(N^{-3})$ small-divisor
  bounds, and $O(N^{3/2})$ amplification bounds for $N \ge 5$.
* `Dynamics.no_threeWave_triad_zmodTwo`, `Dynamics.threeWave_mismatch_zmodThree`,
  `Dynamics.threeWave_mismatch_zmodFive_bounds`: concrete low-order witnesses on
  $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, and $\mathbb{Z}/5\mathbb{Z}$.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics **60**, Springer-Verlag, New York, 1989, `doi:10.1007/978-1-4757-2063-1`.
* S. Ferraz-Mello, *Canonical Perturbation Theories*, Astrophysics and Space Science Library
  **345**, Springer, New York, 2007, `doi:10.1007/978-0-387-38905-9`.
* B. Rink, *Symmetry and resonance in periodic FPU chains*, Comm. Math. Phys. **218** (2001),
  665–685, `doi:10.1007/s002200100428`.

## Tags

discrete dispersion, three-wave resonance, small divisor, harmonic chain, FPU lattice
-/

public section

namespace Dynamics

/-! ### Strict Subadditivity and Absence of Three-Wave Resonances -/

section NonResonance

private lemma sin_add_sin_sub_sin_add (x y : ℝ) :
    Real.sin x + Real.sin y - Real.sin (x + y) =
      Real.sin x * (1 - Real.cos y) + Real.sin y * (1 - Real.cos x) := by
  rw [Real.sin_add]
  ring

private lemma one_sub_cos_pos_of_sin_pos {x : ℝ} (hsx : 0 < Real.sin x) :
    0 < 1 - Real.cos x := by
  by_contra h
  have hcos : Real.cos x = 1 := by linarith [Real.cos_le_one x]
  have hsq := Real.sin_sq_add_cos_sq x
  rw [hcos] at hsq
  nlinarith

private lemma sin_add_lt_sin_add_sin {x y : ℝ}
    (hx0 : 0 < x) (hxpi : x < Real.pi) (hy0 : 0 < y) (hypi : y < Real.pi) :
    Real.sin (x + y) < Real.sin x + Real.sin y := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hypi
  have hcx : 0 < 1 - Real.cos x := one_sub_cos_pos_of_sin_pos hsx
  have hcy : 0 < 1 - Real.cos y := one_sub_cos_pos_of_sin_pos hsy
  have hpos : 0 < Real.sin x * (1 - Real.cos y) + Real.sin y * (1 - Real.cos x) := by
    positivity
  linarith [sin_add_sin_sub_sin_add x y]

private lemma pi_mul_div_pos {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    0 < Real.pi * (m : ℝ) / (N : ℝ) :=
  div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm)) (Nat.cast_pos.mpr hN)

private lemma pi_mul_div_lt_pi {N m : ℕ} (hN : 0 < N) (hm : m < N) :
    Real.pi * (m : ℝ) / (N : ℝ) < Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_lt_iff₀ hNpos]
  have hmR : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm
  nlinarith [Real.pi_pos]

/-- Strict subadditivity of the periodic acoustic dispersion frequency on $\mathbb{Z}/N\mathbb{Z}$
($N \ge 2$): for any nonzero modes $k_1, k_2, k_3 \in (\mathbb{Z}/N\mathbb{Z}) \setminus \{0\}$ with
$k_1 = k_2 + k_3$, one has $\omega_N(k_1) < \omega_N(k_2) + \omega_N(k_3)$. -/
theorem periodicAcousticFreq_lt_add {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hadd : k₁ = k₂ + k₃) :
    periodicAcousticFreq N k₁ < periodicAcousticFreq N k₂ + periodicAcousticFreq N k₃ := by
  -- Step 1: Rule out `k₂.val + k₃.val = N` and unfold `periodicAcousticFreq`.
  have : NeZero N := ⟨by omega⟩
  have hN0 : 0 < N := by omega
  have ha0 : 0 < k₂.val := ZMod.val_pos.mpr hk₂
  have haN : k₂.val < N := ZMod.val_lt k₂
  have hb0 : 0 < k₃.val := ZMod.val_pos.mpr hk₃
  have hbN : k₃.val < N := ZMod.val_lt k₃
  have hk₁val : k₁.val = (k₂.val + k₃.val) % N := by rw [hadd, ZMod.val_add]
  have hab_ne : k₂.val + k₃.val ≠ N := by
    intro hsum
    exact hk₁ ((ZMod.val_eq_zero k₁).mp (by rw [hk₁val, hsum, Nat.mod_self]))
  rw [periodicAcousticFreq_def, periodicAcousticFreq_def, periodicAcousticFreq_def]
  -- Step 2: Case split on wraparound `k₂.val + k₃.val < N` vs. `k₂.val + k₃.val > N`.
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hmod : k₁.val = k₂.val + k₃.val := by rw [hk₁val, Nat.mod_eq_of_lt hlt]
    set x : ℝ := Real.pi * (k₂.val : ℝ) / (N : ℝ)
    set y : ℝ := Real.pi * (k₃.val : ℝ) / (N : ℝ)
    have hx0 : 0 < x := pi_mul_div_pos hN0 ha0
    have hxpi : x < Real.pi := pi_mul_div_lt_pi hN0 haN
    have hy0 : 0 < y := pi_mul_div_pos hN0 hb0
    have hypi : y < Real.pi := pi_mul_div_lt_pi hN0 hbN
    have hxy : Real.pi * (k₁.val : ℝ) / (N : ℝ) = x + y := by
      rw [hmod, Nat.cast_add]; dsimp [x, y]; ring
    rw [hxy]
    linarith [sin_add_lt_sin_add_sin hx0 hxpi hy0 hypi]
  · have hmod : k₁.val = k₂.val + k₃.val - N := by
      rw [hk₁val, Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt (by omega)]
    set x' : ℝ := Real.pi * ((N - k₂.val : ℕ) : ℝ) / (N : ℝ)
    set y' : ℝ := Real.pi * ((N - k₃.val : ℕ) : ℝ) / (N : ℝ)
    have hx_eq : Real.pi * (k₂.val : ℝ) / (N : ℝ) = Real.pi - x' := by
      dsimp [x']; rw [Nat.cast_sub haN.le]; field_simp; ring
    have hy_eq : Real.pi * (k₃.val : ℝ) / (N : ℝ) = Real.pi - y' := by
      dsimp [y']; rw [Nat.cast_sub hbN.le]; field_simp; ring
    have hxy_eq : Real.pi * (k₁.val : ℝ) / (N : ℝ) = Real.pi - (x' + y') := by
      rw [hmod, Nat.cast_sub hgt.le, Nat.cast_add]
      dsimp [x', y']; rw [Nat.cast_sub haN.le, Nat.cast_sub hbN.le]; field_simp; ring
    have hx0 : 0 < x' := pi_mul_div_pos hN0 (by omega)
    have hxpi : x' < Real.pi := pi_mul_div_lt_pi hN0 (by omega)
    have hy0 : 0 < y' := pi_mul_div_pos hN0 (by omega)
    have hypi : y' < Real.pi := pi_mul_div_lt_pi hN0 (by omega)
    rw [hx_eq, hy_eq, hxy_eq, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub]
    linarith [sin_add_lt_sin_add_sin hx0 hxpi hy0 hypi]

/-- Absence of three-wave resonances in the sum channel $k_1 = k_2 + k_3$:
$\omega_N(k_3) + \omega_N(k_2) - \omega_N(k_1) > 0$ for all nonzero modes $k_1, k_2, k_3$
($N \ge 2$). -/
theorem threeWave_freq_add_sub_pos {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₂ + k₃) :
    0 < periodicAcousticFreq N k₃ + periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ := by
  linarith [periodicAcousticFreq_lt_add hN hk₁ hk₂ hk₃ hres]

/-- Nonvanishing of the three-wave frequency denominator in the sum channel $k_1 = k_2 + k_3$. -/
theorem threeWave_freq_add_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₂ + k₃) :
    periodicAcousticFreq N k₃ + periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_freq_add_sub_pos hN hk₁ hk₂ hk₃ hres).ne'

/-- Absence of three-wave resonances in the difference channel $k_1 = k_3 - k_2$:
$\omega_N(k_3) - \omega_N(k_2) - \omega_N(k_1) < 0$ for all nonzero modes $k_1, k_2, k_3$
($N \ge 2$). -/
theorem threeWave_freq_sub_sub_neg {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₃ - k₂) :
    periodicAcousticFreq N k₃ - periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ < 0 := by
  have hk₃eq : k₃ = k₁ + k₂ := by rw [hres, sub_add_cancel]
  linarith [periodicAcousticFreq_lt_add hN hk₃ hk₁ hk₂ hk₃eq]

/-- Nonvanishing of the three-wave frequency denominator in the difference channel
$k_1 = k_3 - k_2$. -/
theorem threeWave_freq_sub_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₃ - k₂) :
    periodicAcousticFreq N k₃ - periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_freq_sub_sub_neg hN hk₁ hk₂ hk₃ hres).ne

/-- Absence of three-wave resonances in the anti-sum channel $k_1 = -k_2 - k_3$:
$-\omega_N(k_3) - \omega_N(k_2) - \omega_N(k_1) < 0$ for all nonzero modes $k_1, k_2, k_3$
($N \ge 2$). -/
theorem threeWave_freq_neg_sub_neg {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = -k₂ - k₃) :
    -periodicAcousticFreq N k₃ - periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ < 0 := by
  have : NeZero N := ⟨by omega⟩
  have h1 : 0 < periodicAcousticFreq N (-k₂ - k₃) := periodicAcousticFreq_pos (hres ▸ hk₁)
  have h2 : 0 < periodicAcousticFreq N k₂ := periodicAcousticFreq_pos hk₂
  have h3 : 0 < periodicAcousticFreq N k₃ := periodicAcousticFreq_pos hk₃
  rw [hres]
  linarith

/-- Nonvanishing of the three-wave frequency denominator in the anti-sum channel
$k_1 = -k_2 - k_3$. -/
theorem threeWave_freq_neg_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = -k₂ - k₃) :
    -periodicAcousticFreq N k₃ - periodicAcousticFreq N k₂ -
      periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_freq_neg_sub_neg hN hk₁ hk₂ hk₃ hres).ne

/-- Physical three-wave frequency combination in the sum channel $k_1 = k_2 + k_3$ is strictly
positive for all $m, \mu > 0$ and $N \ge 2$. -/
theorem threeWave_physFreq_add_sub_pos {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₂ + k₃) :
    0 < Real.sqrt (μ / m) * periodicAcousticFreq N k₃ +
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ := by
  have hc : 0 < Real.sqrt (μ / m) := Real.sqrt_pos.mpr (div_pos hμ hm)
  have h := mul_pos hc (threeWave_freq_add_sub_pos hN hk₁ hk₂ hk₃ hres)
  linarith

/-- Physical three-wave frequency denominator in the sum channel $k_1 = k_2 + k_3$ is nonzero. -/
theorem threeWave_physFreq_add_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₂ + k₃) :
    Real.sqrt (μ / m) * periodicAcousticFreq N k₃ +
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_physFreq_add_sub_pos hN hm hμ hk₁ hk₂ hk₃ hres).ne'

/-- Physical three-wave frequency combination in the difference channel $k_1 = k_3 - k_2$ is
strictly negative for all $m, \mu > 0$ and $N \ge 2$. -/
theorem threeWave_physFreq_sub_sub_neg {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₃ - k₂) :
    Real.sqrt (μ / m) * periodicAcousticFreq N k₃ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ < 0 := by
  have hc : 0 < Real.sqrt (μ / m) := Real.sqrt_pos.mpr (div_pos hμ hm)
  have h := mul_neg_of_pos_of_neg hc (threeWave_freq_sub_sub_neg hN hk₁ hk₂ hk₃ hres)
  linarith

/-- Physical three-wave frequency denominator in the difference channel $k_1 = k_3 - k_2$ is
nonzero. -/
theorem threeWave_physFreq_sub_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = k₃ - k₂) :
    Real.sqrt (μ / m) * periodicAcousticFreq N k₃ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_physFreq_sub_sub_neg hN hm hμ hk₁ hk₂ hk₃ hres).ne

/-- Physical three-wave frequency combination in the anti-sum channel $k_1 = -k_2 - k_3$ is
strictly negative for all $m, \mu > 0$ and $N \ge 2$. -/
theorem threeWave_physFreq_neg_sub_neg {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = -k₂ - k₃) :
    -Real.sqrt (μ / m) * periodicAcousticFreq N k₃ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ < 0 := by
  have hc : 0 < Real.sqrt (μ / m) := Real.sqrt_pos.mpr (div_pos hμ hm)
  have h := mul_neg_of_pos_of_neg hc (threeWave_freq_neg_sub_neg hN hk₁ hk₂ hk₃ hres)
  linarith

/-- Physical three-wave frequency denominator in the anti-sum channel $k_1 = -k_2 - k_3$ is
nonzero. -/
theorem threeWave_physFreq_neg_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hres : k₁ = -k₂ - k₃) :
    -Real.sqrt (μ / m) * periodicAcousticFreq N k₃ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₂ -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ ≠ 0 :=
  (threeWave_physFreq_neg_sub_neg hN hm hμ hk₁ hk₂ hk₃ hres).ne

/-- Unified nonvanishing of the physical three-wave frequency denominator
$\sigma_3 \Omega_{k_3} + \sigma_2 \Omega_{k_2} - \Omega_{k_1}$ across all sign choices
$\sigma_2, \sigma_3 \in \{+1, -1\}$ satisfying $k_1 = \sigma_2 k_2 + \sigma_3 k_3$. -/
theorem threeWave_physFreq_sign_ne_zero {N : ℕ} (hN : 2 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k₁ k₂ k₃ : ZMod N}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    {σ₂ σ₃ : ℤ} (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) (hσ₃ : σ₃ = 1 ∨ σ₃ = -1)
    (hres : k₁ = σ₂ • k₂ + σ₃ • k₃) :
    (σ₃ : ℝ) * (Real.sqrt (μ / m) * periodicAcousticFreq N k₃) +
      (σ₂ : ℝ) * (Real.sqrt (μ / m) * periodicAcousticFreq N k₂) -
      Real.sqrt (μ / m) * periodicAcousticFreq N k₁ ≠ 0 := by
  rcases hσ₂ with rfl | rfl <;> rcases hσ₃ with rfl | rfl
  · simp only [one_zsmul, Int.cast_one, one_mul] at hres ⊢
    exact threeWave_physFreq_add_sub_ne_zero hN hm hμ hk₁ hk₂ hk₃ hres
  · have hres' : k₁ = k₂ - k₃ := by simpa [sub_eq_add_neg] using hres
    have h := threeWave_physFreq_sub_sub_ne_zero hN hm hμ hk₁ hk₃ hk₂ hres'
    convert h using 1; simp only [Int.cast_neg, Int.cast_one]; ring
  · have hres' : k₁ = k₃ - k₂ := by rw [hres]; simp only [neg_smul, one_zsmul]; abel
    have h := threeWave_physFreq_sub_sub_ne_zero hN hm hμ hk₁ hk₂ hk₃ hres'
    convert h using 1; simp only [Int.cast_neg, Int.cast_one]; ring
  · have hres' : k₁ = -k₂ - k₃ := by rw [hres]; simp only [neg_smul, one_zsmul]; abel
    have h := threeWave_physFreq_neg_sub_ne_zero hN hm hμ hk₁ hk₂ hk₃ hres'
    convert h using 1; simp only [Int.cast_neg, Int.cast_one]; ring

end NonResonance

/-! ### Small-Divisor $O(N^{-3})$ Scaling and $O(N^{3/2})$ Amplification -/

section SmallDivisorScaling

private lemma sqrt_two_div_two_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 * x ≤ Real.sin x := by
  have hpi4 : 0 < Real.pi / 4 := by positivity
  set t : ℝ := (Real.pi / 4)⁻¹ * x
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [← div_eq_inv_mul, div_le_one hpi4]; exact hxpi
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmempi4 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨hpi4.le, div_le_self Real.pi_pos.le (by norm_num)⟩
  have hconv := (StrictConcaveOn.concaveOn strictConcaveOn_sin_Icc).2
    hmem0 hmempi4 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 4) = x := by
    simp only [t, smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, mul_zero, zero_add,
    Real.sin_pi_div_four] at hconv
  have hpi_le : 0 ≤ 4 - Real.pi := sub_nonneg.mpr Real.pi_lt_four.le
  have hid :
      t * (Real.sqrt 2 / 2) - Real.sqrt 2 / 2 * x =
        (4 - Real.pi) * Real.sqrt 2 * x / (2 * Real.pi) := by
    dsimp [t]
    field_simp
  have hnonneg : 0 ≤ (4 - Real.pi) * Real.sqrt 2 * x / (2 * Real.pi) := by positivity
  linarith

/-- Exact trigonometric factorizations of the near-resonant frequency mismatch
$2\omega_N(1) - \omega_N(2)$ for $N \ge 5$:
$2\omega_N(1) - \omega_N(2) = 4\sin(\pi/N)(1 - \cos(\pi/N)) = 8\sin(\pi/N)\sin^2(\pi/(2N))$. -/
theorem two_mul_periodicAcousticFreq_one_sub_two {N : ℕ} (hN : 5 ≤ N) :
    2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 =
        4 * Real.sin (Real.pi / (N : ℝ)) * (1 - Real.cos (Real.pi / (N : ℝ))) ∧
      2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 =
        8 * Real.sin (Real.pi / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
  have h1 : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := by simp
  have h2 : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := by simp
  have hw1 : periodicAcousticFreq N 1 = 2 * Real.sin (Real.pi / (N : ℝ)) := by
    rw [h1, periodicAcousticFreq_natCast_eq (by omega)]; simp
  have hw2 : periodicAcousticFreq N 2 = 2 * Real.sin (2 * (Real.pi / (N : ℝ))) := by
    rw [h2, periodicAcousticFreq_natCast_eq (by omega)]; ring_nf
  have hcos :
      2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 =
        4 * Real.sin (Real.pi / (N : ℝ)) * (1 - Real.cos (Real.pi / (N : ℝ))) := by
    rw [hw1, hw2, Real.sin_two_mul]; ring
  refine ⟨hcos, ?_⟩
  have hcos2 :
      Real.cos (Real.pi / (N : ℝ)) = 1 - 2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have harg : Real.pi / (N : ℝ) = 2 * (Real.pi / (2 * (N : ℝ))) := by ring
    rw [harg, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (Real.pi / (2 * (N : ℝ)))]
  rw [hcos, hcos2]
  ring

/-- Lower $O(N^{-3})$ small-divisor bound for $N \ge 5$:
$\frac{2\pi^2}{N^3} \le 2\omega_N(1) - \omega_N(2)$. -/
theorem two_pi_sq_div_cube_le_threeWave_mismatch {N : ℕ} (hN : 5 ≤ N) :
    2 * Real.pi ^ 2 / (N : ℝ) ^ 3 ≤
      2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hNge4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N)
  have hx1_nonneg : 0 ≤ Real.pi / (N : ℝ) := by positivity
  have hx1_le : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hNge2
  have hx2_nonneg : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hx2_le : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hNge4
  have hjor : 2 / Real.pi * (Real.pi / (N : ℝ)) ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.mul_le_sin hx1_nonneg hx1_le
  have hsin1_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) := le_trans (by positivity) hjor
  have hpi4 :
      Real.sqrt 2 / 2 * (Real.pi / (2 * (N : ℝ))) ≤ Real.sin (Real.pi / (2 * (N : ℝ))) :=
    sqrt_two_div_two_mul_le_sin hx2_nonneg hx2_le
  have hmul :
      8 * (2 / Real.pi * (Real.pi / (N : ℝ))) *
          (Real.sqrt 2 / 2 * (Real.pi / (2 * (N : ℝ)))) ^ 2 ≤
        8 * Real.sin (Real.pi / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    gcongr
  rw [← (two_mul_periodicAcousticFreq_one_sub_two hN).2] at hmul
  have hid :
      8 * (2 / Real.pi * (Real.pi / (N : ℝ))) *
          (Real.sqrt 2 / 2 * (Real.pi / (2 * (N : ℝ)))) ^ 2 =
        2 * Real.pi ^ 2 / (N : ℝ) ^ 3 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp; ring_nf; rw [hsq2]; ring
  linarith

/-- Upper $O(N^{-3})$ small-divisor bound for $N \ge 5$:
$2\omega_N(1) - \omega_N(2) \le \frac{2\pi^3}{N^3}$. -/
theorem threeWave_mismatch_le_two_pi_cube_div_cube {N : ℕ} (hN : 5 ≤ N) :
    2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 ≤
      2 * Real.pi ^ 3 / (N : ℝ) ^ 3 := by
  have hx1_nonneg : 0 ≤ Real.pi / (N : ℝ) := by positivity
  have hx2_nonneg : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hNge2 : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
  have hx2_pi : Real.pi / (2 * (N : ℝ)) ≤ Real.pi :=
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hNge2).trans
      (half_le_self Real.pi_pos.le)
  have hsin2_nonneg : 0 ≤ Real.sin (Real.pi / (2 * (N : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx2_nonneg hx2_pi
  have hsin1_le : Real.sin (Real.pi / (N : ℝ)) ≤ Real.pi / (N : ℝ) := Real.sin_le hx1_nonneg
  have hsin2_le : Real.sin (Real.pi / (2 * (N : ℝ))) ≤ Real.pi / (2 * (N : ℝ)) :=
    Real.sin_le hx2_nonneg
  have hmul :
      8 * Real.sin (Real.pi / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 ≤
        8 * (Real.pi / (N : ℝ)) * (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    gcongr
  rw [← (two_mul_periodicAcousticFreq_one_sub_two hN).2] at hmul
  have hid :
      8 * (Real.pi / (N : ℝ)) * (Real.pi / (2 * (N : ℝ))) ^ 2 =
        2 * Real.pi ^ 3 / (N : ℝ) ^ 3 := by
    field_simp; ring
  linarith

private lemma four_div_le_periodicAcousticFreq_one {N : ℕ} (hN : 5 ≤ N) :
    4 / (N : ℝ) ≤ periodicAcousticFreq N 1 := by
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  rw [← Nat.cast_one, periodicAcousticFreq_natCast_eq (by omega)]
  simp only [Nat.cast_one, mul_one]
  have hjor := Real.mul_le_sin (by positivity)
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hNge2)
  have hid : 2 * (2 / Real.pi * (Real.pi / (N : ℝ))) = 4 / (N : ℝ) := by
    field_simp; ring
  linarith

private lemma eight_div_le_periodicAcousticFreq_two {N : ℕ} (hN : 5 ≤ N) :
    8 / (N : ℝ) ≤ periodicAcousticFreq N 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  have h2 : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := by simp
  rw [h2, periodicAcousticFreq_natCast_eq (by omega)]
  simp only [Nat.cast_ofNat]
  have hle : Real.pi * 2 / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hNpos zero_lt_two]; nlinarith [Real.pi_pos]
  have hjor := Real.mul_le_sin (by positivity) hle
  have hid : 2 * (2 / Real.pi * (Real.pi * 2 / (N : ℝ))) = 8 / (N : ℝ) := by
    field_simp; ring
  linarith

private lemma rpow_three_halves_eq {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) * Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hexp : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [hexp, Real.rpow_add hNpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma two_sqrt_two_div_sqrt_le_sqrt_freq_two {N : ℕ} (hN : 5 ≤ N) :
    2 * Real.sqrt 2 / Real.sqrt (N : ℝ) ≤ Real.sqrt (periodicAcousticFreq N 2) := by
  have h8 : Real.sqrt (8 / (N : ℝ)) = 2 * Real.sqrt 2 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_div (by norm_num)]
    have h8eq : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  rw [← h8]
  exact Real.sqrt_le_sqrt (eight_div_le_periodicAcousticFreq_two hN)

private lemma mismatch_pos_of_five_le {N : ℕ} (hN : 5 ≤ N) :
    0 < 2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2 := by
  have hlo := two_pi_sq_div_cube_le_threeWave_mismatch hN
  have hpos : (0 : ℝ) < 2 * Real.pi ^ 2 / (N : ℝ) ^ 3 := by positivity
  linarith

/-- Dimensionless three-wave small-divisor amplification lower bound for $N \ge 5$:
$\frac{\omega_N(1)\sqrt{\omega_N(2)}}{2\omega_N(1) - \omega_N(2)} \ge
\frac{4\sqrt{2}}{\pi^3} N^{3/2}$. -/
theorem threeWave_amplification_ge {N : ℕ} (hN : 5 ≤ N) :
    4 * Real.sqrt 2 / Real.pi ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 2) ≤
      periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) /
        (2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2) := by
  -- Step 1: Lower-bound the numerator `ω_N(1) * √(ω_N(2))`.
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw1 : 4 / (N : ℝ) ≤ periodicAcousticFreq N 1 := four_div_le_periodicAcousticFreq_one hN
  have hw1_nonneg : 0 ≤ periodicAcousticFreq N 1 := le_trans (by positivity) hw1
  have hsqrt2 := two_sqrt_two_div_sqrt_le_sqrt_freq_two hN
  have hnum :
      8 * Real.sqrt 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
        periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) := by
    have hmul :
        (4 / (N : ℝ)) * (2 * Real.sqrt 2 / Real.sqrt (N : ℝ)) ≤
          periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) := by
      gcongr
    have hid :
        (4 / (N : ℝ)) * (2 * Real.sqrt 2 / Real.sqrt (N : ℝ)) =
          8 * Real.sqrt 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    linarith
  -- Step 2: Divide by the positive small-divisor upper bound `2π³ / N³`.
  have hden_pos := mismatch_pos_of_five_le hN
  have hden_le := threeWave_mismatch_le_two_pi_cube_div_cube hN
  have hnum_nonneg : 0 ≤ 8 * Real.sqrt 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by positivity
  have hdiv :
      (8 * Real.sqrt 2 / ((N : ℝ) * Real.sqrt (N : ℝ))) / (2 * Real.pi ^ 3 / (N : ℝ) ^ 3) ≤
        periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) /
          (2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2) :=
    div_le_div₀ (le_trans hnum_nonneg hnum) hnum hden_pos hden_le
  -- Step 3: Simplify the algebraic lower bound using `N ^ (3 / 2) = N * √N`.
  have hid :
      (8 * Real.sqrt 2 / ((N : ℝ) * Real.sqrt (N : ℝ))) / (2 * Real.pi ^ 3 / (N : ℝ) ^ 3) =
        4 * Real.sqrt 2 / Real.pi ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq (by omega)]
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp
    rw [hsqN]
    ring
  linarith

/-- Physical three-wave small-divisor amplification lower bound for $N \ge 5$ and $m, \mu > 0$:
$\frac{\Omega_1 \sqrt{\Omega_2}}{2\Omega_1 - \Omega_2} \ge
\frac{4\sqrt{2}}{\pi^3} \left(\frac{\mu}{m}\right)^{1/4} N^{3/2}$. -/
theorem threeWave_physAmplification_ge {N : ℕ} (hN : 5 ≤ N) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) :
    4 * Real.sqrt 2 / Real.pi ^ 3 * (μ / m) ^ ((1 : ℝ) / 4) *
        (N : ℝ) ^ ((3 : ℝ) / 2) ≤
      (Real.sqrt (μ / m) * periodicAcousticFreq N 1) *
          Real.sqrt (Real.sqrt (μ / m) * periodicAcousticFreq N 2) /
        (2 * (Real.sqrt (μ / m) * periodicAcousticFreq N 1) -
          Real.sqrt (μ / m) * periodicAcousticFreq N 2) := by
  have hc : 0 < μ / m := div_pos hμ hm
  have hsc : 0 < Real.sqrt (μ / m) := Real.sqrt_pos.mpr hc
  have hquart : Real.sqrt (Real.sqrt (μ / m)) = (μ / m) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]; norm_num
  have hbase := threeWave_amplification_ge hN
  have hmul :
      (μ / m) ^ ((1 : ℝ) / 4) * (4 * Real.sqrt 2 / Real.pi ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (μ / m) ^ ((1 : ℝ) / 4) *
          (periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) /
            (2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2)) := by
    gcongr
  have hidR :
      (μ / m) ^ ((1 : ℝ) / 4) *
          (periodicAcousticFreq N 1 * Real.sqrt (periodicAcousticFreq N 2) /
            (2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2)) =
        (Real.sqrt (μ / m) * periodicAcousticFreq N 1) *
            Real.sqrt (Real.sqrt (μ / m) * periodicAcousticFreq N 2) /
          (2 * (Real.sqrt (μ / m) * periodicAcousticFreq N 1) -
            Real.sqrt (μ / m) * periodicAcousticFreq N 2) := by
    rw [Real.sqrt_mul hsc.le, hquart]
    have hden_eq :
        2 * (Real.sqrt (μ / m) * periodicAcousticFreq N 1) -
          Real.sqrt (μ / m) * periodicAcousticFreq N 2 =
        Real.sqrt (μ / m) * (2 * periodicAcousticFreq N 1 - periodicAcousticFreq N 2) := by
      ring
    rw [hden_eq]
    field_simp [hsc.ne']
  linarith

end SmallDivisorScaling

/-! ### Low-Order Chain Witnesses -/

section Witnesses

/-- On $\mathbb{Z}/2\mathbb{Z}$, the three-wave resonance channel is vacuous: no nonzero modes
$k_1, k_2, k_3 \in (\mathbb{Z}/2\mathbb{Z}) \setminus \{0\}$ satisfy $k_1 = k_2 + k_3$. -/
theorem no_threeWave_triad_zmodTwo :
    ∀ k₁ k₂ k₃ : ZMod 2, k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 → k₁ ≠ k₂ + k₃ := by
  decide

/-- Minimal non-resonant triad witness on $\mathbb{Z}/3\mathbb{Z}$:
$\omega_3(1) + \omega_3(1) - \omega_3(2) = \sqrt{3}$. -/
theorem threeWave_mismatch_zmodThree :
    periodicAcousticFreq 3 1 + periodicAcousticFreq 3 1 -
      periodicAcousticFreq 3 2 = Real.sqrt 3 := by
  have h1 : (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) := by simp
  have h2 : (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) := by simp
  have hw1 : periodicAcousticFreq 3 1 = Real.sqrt 3 := by
    rw [h1, periodicAcousticFreq_natCast_eq (by decide)]
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat, Real.sin_pi_div_three]
    ring
  have hw2 : periodicAcousticFreq 3 2 = Real.sqrt 3 := by
    rw [h2, periodicAcousticFreq_natCast_eq (by decide)]
    have harg : Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  linarith

/-- Concrete small-divisor identity and two-sided numerical bounds on $\mathbb{Z}/5\mathbb{Z}$:
$2\omega_5(1) - \omega_5(2) = 8\sin(\pi/5)\sin^2(\pi/10)$,
$\frac{2\pi^2}{125} \le 2\omega_5(1) - \omega_5(2) \le \frac{2\pi^3}{125}$, and
$0.448 < 2\omega_5(1) - \omega_5(2) < 0.450$. -/
theorem threeWave_mismatch_zmodFive_bounds :
    2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 =
        8 * Real.sin (Real.pi / 5) * Real.sin (Real.pi / 10) ^ 2 ∧
      (2 * Real.pi ^ 2 / 125 ≤
          2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 ∧
        2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 ≤
          2 * Real.pi ^ 3 / 125) ∧
      ((0.448 : ℝ) <
          2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 ∧
        2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 < 0.450) := by
  -- Step 1: Specialize the general `N ≥ 5` identity and asymptotic bounds to `N = 5`.
  obtain ⟨hcos, hsin⟩ := two_mul_periodicAcousticFreq_one_sub_two (N := 5) (by decide)
  have hlo := two_pi_sq_div_cube_le_threeWave_mismatch (N := 5) (by decide)
  have hhi := threeWave_mismatch_le_two_pi_cube_div_cube (N := 5) (by decide)
  norm_num at hsin
  have hcos' :
      2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 =
        4 * Real.sin (Real.pi / 5) * (1 - Real.cos (Real.pi / 5)) := by
    simpa using hcos
  have hlo' : 2 * Real.pi ^ 2 / 125 ≤ 2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 := by
    linarith
  have hhi' : 2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2 ≤ 2 * Real.pi ^ 3 / 125 := by
    linarith
  refine ⟨hsin, ⟨hlo', hhi'⟩, ?_⟩
  -- Step 2: Evaluate `cos (π / 5) = (1 + √5) / 4` and compute `x ^ 2 = (25 - 11 * √5) / 2`.
  set x : ℝ := 2 * periodicAcousticFreq 5 1 - periodicAcousticFreq 5 2
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_val : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsqrt5_lo : (2.23606 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_hi : Real.sqrt 5 < 2.23607 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx_nonneg : 0 ≤ x := by
    rw [hcos', hcos_val]
    have h1mc : 0 ≤ 1 - (1 + Real.sqrt 5) / 4 := by linarith
    positivity
  have hx_sq : x ^ 2 = (25 - 11 * Real.sqrt 5) / 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc
        Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [h5]
    have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 5)
      rw [hcos_val] at hpyth
      nlinarith
    rw [hcos', mul_pow, mul_pow, hsin_sq, hcos_val]
    ring_nf
    rw [h5, h5_3]
    ring
  -- Step 3: Deduce `0.448 < x < 0.450` from `2.23606 < √5 < 2.23607`.
  have hx_sq_lo : (0.448 : ℝ) ^ 2 < x ^ 2 := by linarith
  have hx_sq_hi : x ^ 2 < (0.450 : ℝ) ^ 2 := by linarith
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hx_nonneg hx_sq_lo,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hx_sq_hi⟩

end Witnesses

end Dynamics
