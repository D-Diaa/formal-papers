/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Dynamics.Hamiltonian.DiscreteDispersion.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Normal Modes and Harmonic Lattice Parseval Identity

This module develops discrete Fourier normal-mode coordinates, character orthogonality,
Fourier inversion, difference and Laplacian multiplier symbols, and the harmonic lattice
Parseval diagonalization on the finite periodic chain $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 1$).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.periodicFourierMode`: normalized discrete Fourier coordinate
  $Q_k(u) = N^{-1} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} u_j e^{-2\pi i j k / N}$ for a real
  lattice configuration $u : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$.
* `PaperLib.Dynamics.physicalDispersionFreq`: physical angular dispersion frequency
  $\Omega_k = \sqrt{\mu / m}\,\omega_N(k)$.
* `PaperLib.Dynamics.normalModeAmp`: complex normal-mode coordinate
  $a_k = (2 m \Omega_k)^{-1/2} (P_k - i m \Omega_k Q_k)$ ($a_0 = 0$).

## Main results

* `PaperLib.Dynamics.periodicFourierMode_eq_sum`,
  `PaperLib.Dynamics.periodicFourierMode_zero_freq`,
  `PaperLib.Dynamics.periodicFourierMode_eq_unitaryDFT`,
  `PaperLib.Dynamics.unitaryDFT_eq_periodicFourierMode`: character-sum evaluation, linearity,
  and identification with `ZMod.unitaryDFT`.
* `PaperLib.Dynamics.physicalDispersionFreq_pos`,
  `PaperLib.Dynamics.physicalDispersionFreq_sq`: positivity, negation symmetry, and squared
  dispersion identity.
* `PaperLib.Dynamics.stdAddChar_eq_exp`, `PaperLib.Dynamics.sum_stdAddChar_div_card`,
  `PaperLib.Dynamics.star_periodicFourierMode`,
  `PaperLib.Dynamics.sum_periodicFourierMode_mul_stdAddChar`: character orthogonality,
  conjugate symmetry $\overline{Q_k(u)} = Q_{-k}(u)$, and discrete Fourier inversion.
* `PaperLib.Dynamics.periodicFourierMode_q_eq_normalModeAmp`,
  `PaperLib.Dynamics.periodicFourierMode_p_eq_normalModeAmp`: explicit inverse recovery of
  $(Q_k, P_k)$ from $(a_k, \overline{a_{-k}})$ for $k \ne 0$.
* `PaperLib.Dynamics.periodicFourierMode_periodicDiff`,
  `PaperLib.Dynamics.complexNormSq_stdAddChar_sub_one`,
  `PaperLib.Dynamics.normSq_stdAddChar_sub_one`,
  `PaperLib.Dynamics.periodicFourierMode_periodicLaplacian`: forward-difference and discrete
  Laplacian Fourier multiplier identities.
* `PaperLib.Dynamics.sum_sq_eq_card_mul_sum_normSq_periodicFourierMode`,
  `PaperLib.Dynamics.sum_harmonic_energy_eq_fourier`,
  `PaperLib.Dynamics.fourier_harmonic_energy_eq_normalModes`,
  `PaperLib.Dynamics.sum_harmonic_energy_eq_normalModes`,
  `PaperLib.Dynamics.sum_harmonic_energy_eq_normalModes_of_sum_zero`: Parseval identity for
  real lattice functions, harmonic energy diagonalization, and center-of-mass reduction.

## References

* M. J. Ablowitz, B. Prinari, and A. D. Trubatch, *Discrete and Continuous Nonlinear
  Schrödinger Systems*, Cambridge University Press, 2003.
  `doi:10.1017/cbo9780511546709`.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in
  Mathematics **60**, Springer, 1989. `doi:10.1007/978-1-4757-2063-1`.
* B. Rink, *Symmetry and Resonance in Periodic FPU Chains*, Communications in Mathematical
  Physics **218** (2001), 665–685. `doi:10.1007/s002200100428`.

## Tags

discrete Fourier transform, harmonic lattice, Parseval identity, normal modes, dispersion relation
-/

public section

open scoped BigOperators ZMod

open Dynamics

namespace PaperLib.Dynamics

/-! ### Periodic Fourier Mode Coordinates -/

section PeriodicFourierMode

/-- Normalized discrete Fourier coordinate
$Q_k(u) = \frac{1}{N} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} u_j e^{-2\pi i j k / N}$ of a real
lattice configuration $u : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def periodicFourierMode (N : ℕ) [NeZero N]
    (u : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * 𝓕 (fun j ↦ (u j : ℂ)) k

/-- Function-level definitional unfolding of `PaperLib.Dynamics.periodicFourierMode`. -/
theorem periodicFourierMode_def (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    periodicFourierMode N u = fun k ↦ (N : ℂ)⁻¹ * 𝓕 (fun j ↦ (u j : ℂ)) k := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.periodicFourierMode`. -/
@[grind =]
theorem periodicFourierMode_apply (N : ℕ) [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N u k = (N : ℂ)⁻¹ * 𝓕 (fun j ↦ (u j : ℂ)) k := by
  rfl

/-- Explicit character-sum formula for `PaperLib.Dynamics.periodicFourierMode`. -/
theorem periodicFourierMode_eq_sum (N : ℕ) [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N u k =
      (N : ℂ)⁻¹ * ∑ j : ZMod N, (u j : ℂ) * ZMod.stdAddChar (-(j * k)) := by
  rw [periodicFourierMode_apply, ZMod.dft_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Evaluation of `PaperLib.Dynamics.periodicFourierMode` at the zero wave mode $k = 0$. -/
theorem periodicFourierMode_zero_freq (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    periodicFourierMode N u 0 = (N : ℂ)⁻¹ * ∑ j : ZMod N, (u j : ℂ) := by
  rw [periodicFourierMode_apply, ZMod.dft_apply_zero]

/-- The zero lattice configuration has vanishing periodic Fourier modes. -/
@[simp]
theorem periodicFourierMode_zero (N : ℕ) [NeZero N] (k : ZMod N) :
    periodicFourierMode N 0 k = 0 := by
  have h : (fun j ↦ (((0 : ZMod N → ℝ) j) : ℂ)) = 0 := rfl
  rw [periodicFourierMode_apply, h, ZMod.dft.map_zero, Pi.zero_apply, mul_zero]

/-- Additivity of `PaperLib.Dynamics.periodicFourierMode` in the lattice configuration. -/
theorem periodicFourierMode_add (N : ℕ) [NeZero N] (u v : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (u + v) k =
      periodicFourierMode N u k + periodicFourierMode N v k := by
  have h : (fun j ↦ ((u + v) j : ℂ)) = (fun j ↦ (u j : ℂ)) + (fun j ↦ (v j : ℂ)) := by
    ext j; simp
  rw [periodicFourierMode_apply, h, ZMod.dft.map_add, Pi.add_apply, mul_add]
  rfl

/-- Negation equivariance of `PaperLib.Dynamics.periodicFourierMode`. -/
theorem periodicFourierMode_neg (N : ℕ) [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (-u) k = -periodicFourierMode N u k := by
  have h : (fun j ↦ ((-u) j : ℂ)) = -(fun j ↦ (u j : ℂ)) := by
    ext j; simp
  rw [periodicFourierMode_apply, h, map_neg ZMod.dft, Pi.neg_apply, mul_neg]
  rfl

/-- Subtraction equivariance of `PaperLib.Dynamics.periodicFourierMode`. -/
theorem periodicFourierMode_sub (N : ℕ) [NeZero N] (u v : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (u - v) k =
      periodicFourierMode N u k - periodicFourierMode N v k := by
  rw [sub_eq_add_neg, periodicFourierMode_add, periodicFourierMode_neg, ← sub_eq_add_neg]

/-- Real scalar-multiplication equivariance of `PaperLib.Dynamics.periodicFourierMode`. -/
theorem periodicFourierMode_smul (N : ℕ) [NeZero N] (c : ℝ) (u : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (c • u) k = (c : ℂ) * periodicFourierMode N u k := by
  have h : (fun j ↦ ((c • u) j : ℂ)) = (c : ℂ) • (fun j ↦ (u j : ℂ)) := by
    ext j; simp
  rw [periodicFourierMode_apply, h, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rfl

/-- Expression of `PaperLib.Dynamics.periodicFourierMode` in terms of the unitary DFT
`ZMod.unitaryDFT`. -/
theorem periodicFourierMode_eq_unitaryDFT (N : ℕ) [NeZero N]
    (u : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N u k =
      (Real.sqrt N : ℂ)⁻¹ *
        ZMod.unitaryDFT N (WithLp.toLp 2 fun j ↦ (u j : ℂ)) k := by
  rw [periodicFourierMode_apply, ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, ← mul_assoc]
  congr 1
  have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [← hsq, mul_inv]

/-- Expression of `ZMod.unitaryDFT` on a real lattice configuration in terms of
`PaperLib.Dynamics.periodicFourierMode`. -/
theorem unitaryDFT_eq_periodicFourierMode (N : ℕ) [NeZero N]
    (u : ZMod N → ℝ) (k : ZMod N) :
    ZMod.unitaryDFT N (WithLp.toLp 2 fun j ↦ (u j : ℂ)) k =
      (Real.sqrt N : ℂ) * periodicFourierMode N u k := by
  rw [periodicFourierMode_eq_unitaryDFT, ← mul_assoc]
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  rw [mul_inv_cancel₀ hsqrt, one_mul]

end PeriodicFourierMode

/-! ### Physical Dispersion Frequencies and Normal-Mode Amplitudes -/

section NormalModes

/-- Physical angular dispersion frequency $\Omega_k = \sqrt{\mu / m}\,\omega_N(k)$ for
particle mass $m$, spring stiffness $\mu$, and wave mode $k \in \mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def physicalDispersionFreq (N : ℕ) (m μ : ℝ) (k : ZMod N) : ℝ :=
  Real.sqrt (μ / m) * periodicAcousticFreq N k

/-- Definitional unfolding of `PaperLib.Dynamics.physicalDispersionFreq`. -/
theorem physicalDispersionFreq_def (N : ℕ) (m μ : ℝ) (k : ZMod N) :
    physicalDispersionFreq N m μ k = Real.sqrt (μ / m) * periodicAcousticFreq N k := by
  rfl

/-- The zero wave mode has vanishing physical angular dispersion frequency. -/
@[simp, grind =]
theorem physicalDispersionFreq_zero (N : ℕ) (m μ : ℝ) :
    physicalDispersionFreq N m μ 0 = 0 := by
  simp [physicalDispersionFreq_def]

/-- Physical angular dispersion frequency is invariant under wave-number negation
$k \mapsto -k$. -/
@[simp, grind =]
theorem physicalDispersionFreq_neg (N : ℕ) (m μ : ℝ) (k : ZMod N) :
    physicalDispersionFreq N m μ (-k) = physicalDispersionFreq N m μ k := by
  simp [physicalDispersionFreq_def]

/-- Physical angular dispersion frequency is nonnegative. -/
theorem physicalDispersionFreq_nonneg (N : ℕ) (m μ : ℝ) (k : ZMod N) :
    0 ≤ physicalDispersionFreq N m μ k :=
  mul_nonneg (Real.sqrt_nonneg _) (periodicAcousticFreq_nonneg N k)

/-- Every nonzero wave mode $k \neq 0$ ($N \neq 0$) with positive mass $m > 0$ and stiffness
$\mu > 0$ has strictly positive physical angular dispersion frequency. -/
theorem physicalDispersionFreq_pos {N : ℕ} [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k : ZMod N} (hk : k ≠ 0) :
    0 < physicalDispersionFreq N m μ k :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hμ hm)) (periodicAcousticFreq_pos hk)

/-- Every nonzero wave mode $k \neq 0$ ($N \neq 0$) with positive mass $m > 0$ and stiffness
$\mu > 0$ has nonzero physical angular dispersion frequency. -/
theorem physicalDispersionFreq_ne_zero {N : ℕ} [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) {k : ZMod N} (hk : k ≠ 0) :
    physicalDispersionFreq N m μ k ≠ 0 :=
  (physicalDispersionFreq_pos hm hμ hk).ne'

/-- Squared physical angular dispersion frequency identity:
$\Omega_k^2 = (\mu / m) \omega_N(k)^2$ for $m > 0$ and $\mu > 0$. -/
theorem physicalDispersionFreq_sq (N : ℕ) {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (k : ZMod N) :
    physicalDispersionFreq N m μ k ^ 2 = (μ / m) * periodicAcousticFreq N k ^ 2 := by
  rw [physicalDispersionFreq_def, mul_pow, Real.sq_sqrt (div_pos hμ hm).le]

/-- Complex normal-mode amplitude
$a_k = (2 m \Omega_k)^{-1/2} (P_k - i m \Omega_k Q_k)$ for $k \in \mathbb{Z}/N\mathbb{Z}$
(vanishing automatically at $k = 0$). -/
noncomputable def normalModeAmp (N : ℕ) [NeZero N] (m μ : ℝ)
    (q p : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ)⁻¹ *
    (periodicFourierMode N p k -
      Complex.I * (m : ℂ) * (physicalDispersionFreq N m μ k : ℂ) *
        periodicFourierMode N q k)

/-- Function-level definitional unfolding of `PaperLib.Dynamics.normalModeAmp`. -/
theorem normalModeAmp_def (N : ℕ) [NeZero N] (m μ : ℝ) (q p : ZMod N → ℝ) :
    normalModeAmp N m μ q p = fun k ↦
      (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ)⁻¹ *
        (periodicFourierMode N p k -
          Complex.I * (m : ℂ) * (physicalDispersionFreq N m μ k : ℂ) *
            periodicFourierMode N q k) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.normalModeAmp`. -/
theorem normalModeAmp_apply (N : ℕ) [NeZero N] (m μ : ℝ)
    (q p : ZMod N → ℝ) (k : ZMod N) :
    normalModeAmp N m μ q p k =
      (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ)⁻¹ *
        (periodicFourierMode N p k -
          Complex.I * (m : ℂ) * (physicalDispersionFreq N m μ k : ℂ) *
            periodicFourierMode N q k) := by
  rfl

/-- The zero wave mode has vanishing complex normal-mode amplitude $a_0 = 0$. -/
@[simp, grind =]
theorem normalModeAmp_zero_mode (N : ℕ) [NeZero N] (m μ : ℝ) (q p : ZMod N → ℝ) :
    normalModeAmp N m μ q p 0 = 0 := by
  simp [normalModeAmp_apply]

end NormalModes

/-! ### Character Orthogonality and Fourier Inversion -/

section OrthogonalityAndInversion

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply,
      Circle.norm_coe, one_pow, Complex.ofReal_one]
  have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)

/-- Exponential evaluation of `ZMod.stdAddChar` in terms of the canonical residue
representative: `ZMod.stdAddChar r = Complex.exp (2 * Real.pi * Complex.I * r.val / N)`. -/
theorem stdAddChar_eq_exp {N : ℕ} [NeZero N] (r : ZMod N) :
    ZMod.stdAddChar r =
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) (r.val : ℤ)
  simpa using h

/-- Discrete character orthogonality on $\mathbb{Z}/N\mathbb{Z}$:
$N^{-1} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} e^{2\pi i j r / N} = \delta_{r, 0}$. -/
theorem sum_stdAddChar_div_card {N : ℕ} [NeZero N] (r : ZMod N) :
    (N : ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (j * r) = if r = 0 then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hr
  · subst hr
    simp [inv_mul_cancel₀ hN]
  · have hprim : (ZMod.stdAddChar (N := N)).mulShift r ≠ 1 :=
      ZMod.isPrimitive_stdAddChar N hr
    have hsum : (∑ j : ZMod N, ZMod.stdAddChar (j * r)) = 0 := by
      have h0 := AddChar.sum_eq_zero_of_ne_one hprim
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
      rw [AddChar.mulShift_apply, mul_comm]
    rw [hsum, mul_zero]

/-- Conjugate symmetry of discrete Fourier modes for real lattice configurations:
$\overline{Q_k(u)} = Q_{-k}(u)$. -/
theorem star_periodicFourierMode (N : ℕ) [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    star (periodicFourierMode N u k) = periodicFourierMode N u (-k) := by
  rw [periodicFourierMode_eq_sum, periodicFourierMode_eq_sum]
  rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_natCast]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar]
  congr 2
  ring

/-- Discrete Fourier inversion on $\mathbb{Z}/N\mathbb{Z}$:
$\sum_{k \in \mathbb{Z}/N\mathbb{Z}} Q_k(u) e^{2\pi i j k / N} = u_j$. -/
theorem sum_periodicFourierMode_mul_stdAddChar (N : ℕ) [NeZero N]
    (u : ZMod N → ℝ) (j : ZMod N) :
    ∑ k : ZMod N, periodicFourierMode N u k * ZMod.stdAddChar (j * k) = (u j : ℂ) := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply (fun j' ↦ (u j' : ℂ))) j
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at hinv
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hinv
  rw [periodicFourierMode_apply, smul_eq_mul, mul_comm j k]
  ring

end OrthogonalityAndInversion

/-! ### Normal-Mode Inversion Formulas -/

section NormalModeInversion

/-- Conjugate of the negated-mode amplitude $a_{-k}$ for real lattice configurations. -/
theorem star_normalModeAmp_neg (N : ℕ) [NeZero N] (m μ : ℝ)
    (q p : ZMod N → ℝ) (k : ZMod N) :
    star (normalModeAmp N m μ q p (-k)) =
      (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ)⁻¹ *
        (periodicFourierMode N p k +
          Complex.I * (m : ℂ) * (physicalDispersionFreq N m μ k : ℂ) *
            periodicFourierMode N q k) := by
  rw [normalModeAmp_apply, physicalDispersionFreq_neg]
  simp only [Complex.star_def, map_mul, map_inv₀, map_sub, Complex.conj_ofReal, Complex.conj_I]
  simp only [← Complex.star_def, star_periodicFourierMode, neg_neg]
  ring

/-- Recovery of the displacement Fourier coordinate $Q_k$ from $(a_k, \overline{a_{-k}})$
for nonzero wave modes $k \neq 0$ ($m, \mu > 0$). -/
theorem periodicFourierMode_q_eq_normalModeAmp (N : ℕ) [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) {k : ZMod N} (hk : k ≠ 0) :
    periodicFourierMode N q k =
      Complex.I * (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ)⁻¹ *
        (normalModeAmp N m μ q p k - star (normalModeAmp N m μ q p (-k))) := by
  rw [normalModeAmp_apply, star_normalModeAmp_neg]
  set Ω : ℝ := physicalDispersionFreq N m μ k
  have hΩpos : 0 < Ω := physicalDispersionFreq_pos hm hμ hk
  have hsC : (Real.sqrt (2 * m * Ω) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hΩC : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩpos.ne'
  have hsq : (Real.sqrt (2 * m * Ω) : ℂ) ^ 2 = 2 * (m : ℂ) * (Ω : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity)
  field_simp [hsC, hmC, hΩC]
  rw [hsq]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Recovery of the momentum Fourier coordinate $P_k$ from $(a_k, \overline{a_{-k}})$
for nonzero wave modes $k \neq 0$ ($m, \mu > 0$). -/
theorem periodicFourierMode_p_eq_normalModeAmp (N : ℕ) [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) {k : ZMod N} (hk : k ≠ 0) :
    periodicFourierMode N p k =
      (Real.sqrt (2 * m * physicalDispersionFreq N m μ k) : ℂ) / 2 *
        (normalModeAmp N m μ q p k + star (normalModeAmp N m μ q p (-k))) := by
  rw [normalModeAmp_apply, star_normalModeAmp_neg]
  set Ω : ℝ := physicalDispersionFreq N m μ k
  have hΩpos : 0 < Ω := physicalDispersionFreq_pos hm hμ hk
  have hsC : (Real.sqrt (2 * m * Ω) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsC]
  ring

end NormalModeInversion

/-! ### Difference Symbols, Parseval Identity, and Harmonic Energy Diagonalization -/

section ParsevalAndDiagonalization

/-- Forward-difference Fourier multiplier identity:
$Q_k(\Delta^+ q) = (e^{2\pi i k / N} - 1) Q_k$. -/
theorem periodicFourierMode_periodicDiff (N : ℕ) [NeZero N]
    (q : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (periodicDiff N q) k =
      (ZMod.stdAddChar k - 1) * periodicFourierMode N q k := by
  have hdiff : (fun j ↦ ((periodicDiff N q j : ℝ) : ℂ)) =
      ZMod.cyclicTranslate (-1) (fun j ↦ (q j : ℂ)) - (fun j ↦ (q j : ℂ)) := by
    ext j
    simp [periodicDiff_apply, sub_neg_eq_add]
  rw [periodicFourierMode_apply, hdiff, map_sub ZMod.dft, Pi.sub_apply,
    ZMod.dft_cyclicTranslate, neg_mul, neg_neg, smul_eq_mul, periodicFourierMode_apply]
  ring

/-- Complex norm-square identity for the forward-difference symbol:
`Complex.normSq (ZMod.stdAddChar k - 1) = periodicAcousticFreq N k ^ 2`. -/
theorem complexNormSq_stdAddChar_sub_one {N : ℕ} [NeZero N] (k : ZMod N) :
    Complex.normSq (ZMod.stdAddChar k - 1) = periodicAcousticFreq N k ^ 2 := by
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
  have hexp : ZMod.stdAddChar k = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [stdAddChar_eq_exp]
    congr 1
    push_cast [θ]
    ring
  have hsub : ZMod.stdAddChar k - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsub, Complex.normSq_add_mul_I, periodicAcousticFreq_sq]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linarith [show (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 =
    Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1 - 2 * Real.cos θ by ring]

/-- Squared-modulus identity for the forward-difference symbol:
$\|e^{2\pi i k / N} - 1\|^2 = \omega_N(k)^2$. -/
theorem normSq_stdAddChar_sub_one {N : ℕ} [NeZero N] (k : ZMod N) :
    ‖ZMod.stdAddChar k - 1‖ ^ 2 = periodicAcousticFreq N k ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  exact complexNormSq_stdAddChar_sub_one k

/-- Discrete Laplacian Fourier multiplier identity:
$Q_k(\Delta q) = -\omega_N(k)^2 Q_k$. -/
theorem periodicFourierMode_periodicLaplacian (N : ℕ) [NeZero N]
    (q : ZMod N → ℝ) (k : ZMod N) :
    periodicFourierMode N (periodicLaplacian N q) k =
      -(periodicAcousticFreq N k : ℂ) ^ 2 * periodicFourierMode N q k := by
  have hlap : (fun j ↦ ((periodicLaplacian N q j : ℝ) : ℂ)) =
      (fun j ↦ ((periodicDiff N q j : ℝ) : ℂ)) -
        ZMod.cyclicTranslate 1 (fun j ↦ ((periodicDiff N q j : ℝ) : ℂ)) := by
    ext j
    simp only [Pi.sub_apply, ZMod.cyclicTranslate_apply, periodicLaplacian_apply,
      periodicDiff_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [periodicFourierMode_apply, hlap, map_sub ZMod.dft, Pi.sub_apply,
    ZMod.dft_cyclicTranslate, one_mul, smul_eq_mul, ← one_sub_mul, ← mul_assoc,
    mul_comm ((N : ℂ)⁻¹), mul_assoc, ← periodicFourierMode_apply,
    periodicFourierMode_periodicDiff]
  have hsym : (1 - ZMod.stdAddChar (-k)) * (ZMod.stdAddChar k - 1) =
      -((ZMod.stdAddChar k - 1) * star (ZMod.stdAddChar k - 1)) := by
    rw [star_sub, star_one, star_stdAddChar]
    ring
  rw [← mul_assoc, hsym, Complex.star_def, Complex.mul_conj, complexNormSq_stdAddChar_sub_one]
  push_cast
  ring

/-- Parseval's identity for real periodic lattice functions on $\mathbb{Z}/N\mathbb{Z}$:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} u_j^2 =
N \sum_{k \in \mathbb{Z}/N\mathbb{Z}} \|Q_k(u)\|^2$. -/
theorem sum_sq_eq_card_mul_sum_normSq_periodicFourierMode (N : ℕ) [NeZero N]
    (u : ZMod N → ℝ) :
    ∑ j : ZMod N, u j ^ 2 =
      (N : ℝ) * ∑ k : ZMod N, ‖periodicFourierMode N u k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdft := ZMod.sum_norm_dft_sq_eq (fun j : ZMod N ↦ (u j : ℂ))
  have hspatial : ∑ j : ZMod N, ‖(u j : ℂ)‖ ^ 2 = ∑ j : ZMod N, u j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfreq : ∑ k : ZMod N, ‖periodicFourierMode N u k‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ k : ZMod N, ‖𝓕 (fun j : ZMod N ↦ (u j : ℂ)) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [periodicFourierMode_apply, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  rw [hfreq, ← mul_assoc, hdft, hspatial]
  field_simp

/-- Harmonic lattice energy identity in discrete Fourier coordinates:
$\sum_j \bigl(\frac{p_j^2}{2m} + \frac{\mu (q_{j+1} - q_j)^2}{2}\bigr) =
N \sum_k \bigl(\frac{\|P_k\|^2}{2m} + \frac{\mu\,\omega_N(k)^2 \|Q_k\|^2}{2}\bigr)$. -/
theorem sum_harmonic_energy_eq_fourier (N : ℕ) [NeZero N] (m μ : ℝ)
    (q p : ZMod N → ℝ) :
    ∑ j : ZMod N, (p j ^ 2 / (2 * m) + μ * (q (j + 1) - q j) ^ 2 / 2) =
      (N : ℝ) * ∑ k : ZMod N,
        (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
          μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) := by
  have hp := sum_sq_eq_card_mul_sum_normSq_periodicFourierMode N p
  have hq : ∑ j : ZMod N, (q (j + 1) - q j) ^ 2 =
      (N : ℝ) * ∑ k : ZMod N,
        periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 := by
    have hdiff := sum_sq_eq_card_mul_sum_normSq_periodicFourierMode N (periodicDiff N q)
    simp_rw [periodicDiff_apply] at hdiff
    refine hdiff.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [periodicFourierMode_periodicDiff, norm_mul, mul_pow, normSq_stdAddChar_sub_one]
  have hmul :
      ∑ k : ZMod N, μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 =
        μ * ∑ k : ZMod N,
          periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hmul, hp, hq]
  ring

private lemma physicalDispersionFreq_mul_normSq_normalModeAmp (N : ℕ) [NeZero N]
    {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) {k : ZMod N} (hk : k ≠ 0) :
    physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 =
      (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
        μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) -
      physicalDispersionFreq N m μ k *
        (periodicFourierMode N p k * star (periodicFourierMode N q k)).im := by
  set Ω : ℝ := physicalDispersionFreq N m μ k
  set P : ℂ := periodicFourierMode N p k
  set Q : ℂ := periodicFourierMode N q k
  have hΩpos : 0 < Ω := physicalDispersionFreq_pos hm hμ hk
  have hΩsq : m * Ω ^ 2 = μ * periodicAcousticFreq N k ^ 2 := by
    rw [physicalDispersionFreq_sq N hm hμ k]
    field_simp [hm.ne']
  have hnorm : ‖normalModeAmp N m μ q p k‖ ^ 2 =
      (2 * m * Ω)⁻¹ * Complex.normSq (P - Complex.I * (m : ℂ) * (Ω : ℂ) * Q) := by
    rw [normalModeAmp_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity), Complex.normSq_eq_norm_sq]
  have hdiff : Complex.normSq (P - Complex.I * (m : ℂ) * (Ω : ℂ) * Q) =
      ‖P‖ ^ 2 + m ^ 2 * Ω ^ 2 * ‖Q‖ ^ 2 -
        2 * m * Ω * (P * star Q).im := by
    rw [← Complex.normSq_eq_norm_sq P, ← Complex.normSq_eq_norm_sq Q, Complex.star_def]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  change Ω * ‖normalModeAmp N m μ q p k‖ ^ 2 =
    (‖P‖ ^ 2 / (2 * m) + μ * periodicAcousticFreq N k ^ 2 * ‖Q‖ ^ 2 / 2) -
      Ω * (P * star Q).im
  rw [hnorm, hdiff, ← hΩsq]
  field_simp [hm.ne', hΩpos.ne']

/-- Equality between the Fourier-coordinate harmonic energy and the decoupled normal-mode
harmonic oscillator energy. -/
theorem fourier_harmonic_energy_eq_normalModes (N : ℕ) [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) :
    (N : ℝ) * ∑ k : ZMod N,
        (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
          μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) =
      (N : ℝ) * (periodicFourierMode N p 0).re ^ 2 / (2 * m) +
        (N : ℝ) * ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 := by
  -- Step 1: Isolate the real zero-frequency mode `k = 0`.
  have hP0im : (periodicFourierMode N p 0).im = 0 := by
    rw [periodicFourierMode_zero_freq]
    have hsum : ∑ j : ZMod N, (p j : ℂ) = ((∑ j : ZMod N, p j : ℝ) : ℂ) := by
      push_cast
      rfl
    have hinv : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, hinv, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hP0norm : ‖periodicFourierMode N p 0‖ ^ 2 = (periodicFourierMode N p 0).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hP0im]
    ring
  have hsplit :
      ∑ k : ZMod N,
          (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
            μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) =
        (periodicFourierMode N p 0).re ^ 2 / (2 * m) +
          ∑ k ∈ Finset.univ.erase 0,
            (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
              μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N)),
      periodicAcousticFreq_zero, hP0norm]
    ring
  -- Step 2: Cancel the odd cross-term sum over `k ≠ 0` under `k ↦ -k`.
  have hcross_odd : ∀ k : ZMod N,
      physicalDispersionFreq N m μ (-k) *
          (periodicFourierMode N p (-k) * star (periodicFourierMode N q (-k))).im =
        -(physicalDispersionFreq N m μ k *
          (periodicFourierMode N p k * star (periodicFourierMode N q k)).im) := by
    intro k
    rw [physicalDispersionFreq_neg, ← star_periodicFourierMode N p k,
      ← star_periodicFourierMode N q k, Complex.star_def]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcross_sum :
      ∑ k ∈ Finset.univ.erase 0,
        physicalDispersionFreq N m μ k *
          (periodicFourierMode N p k * star (periodicFourierMode N q k)).im = 0 := by
    have hsymm :
        ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ k *
            (periodicFourierMode N p k * star (periodicFourierMode N q k)).im =
        ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ (-k) *
            (periodicFourierMode N p (-k) * star (periodicFourierMode N q (-k))).im := by
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ fun k _ ↦ ?_
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, neg_ne_zero] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ h
        exact neg_inj.mp h
      · intro k hk
        refine ⟨-k, ?_, neg_neg k⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, neg_ne_zero] at hk ⊢
        exact hk
      · rw [neg_neg]
    have hneg :
        ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ (-k) *
            (periodicFourierMode N p (-k) * star (periodicFourierMode N q (-k))).im =
        - ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ k *
            (periodicFourierMode N p k * star (periodicFourierMode N q k)).im := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hcross_odd k
    linarith
  -- Step 3: Rewrite each `k ≠ 0` summand in terms of `normalModeAmp`.
  have hmodes :
      ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase 0,
          (‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
            μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) := by
    have hcongr :
        ∑ k ∈ Finset.univ.erase 0,
            physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 =
          ∑ k ∈ Finset.univ.erase 0,
            ((‖periodicFourierMode N p k‖ ^ 2 / (2 * m) +
              μ * periodicAcousticFreq N k ^ 2 * ‖periodicFourierMode N q k‖ ^ 2 / 2) -
            physicalDispersionFreq N m μ k *
              (periodicFourierMode N p k * star (periodicFourierMode N q k)).im) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact physicalDispersionFreq_mul_normSq_normalModeAmp N hm hμ q p
        (Finset.ne_of_mem_erase hk)
    rw [hcongr, Finset.sum_sub_distrib, hcross_sum, sub_zero]
  rw [hsplit, ← hmodes]
  ring

/-- Harmonic lattice Parseval identity and normal-mode energy diagonalization:
$\sum_j \bigl(\frac{p_j^2}{2m} + \frac{\mu (q_{j+1} - q_j)^2}{2}\bigr) =
\frac{N (\mathrm{Re}\,P_0)^2}{2m} + N \sum_{k \neq 0} \Omega_k \|a_k\|^2$. -/
theorem sum_harmonic_energy_eq_normalModes (N : ℕ) [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) :
    ∑ j : ZMod N, (p j ^ 2 / (2 * m) + μ * (q (j + 1) - q j) ^ 2 / 2) =
      (N : ℝ) * (periodicFourierMode N p 0).re ^ 2 / (2 * m) +
        (N : ℝ) * ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 :=
  (sum_harmonic_energy_eq_fourier N m μ q p).trans
    (fourier_harmonic_energy_eq_normalModes N hm hμ q p)

/-- Center-of-mass normal-mode energy diagonalization: when $\sum_j p_j = 0$,
$\sum_j \bigl(\frac{p_j^2}{2m} + \frac{\mu (q_{j+1} - q_j)^2}{2}\bigr) =
N \sum_{k \neq 0} \Omega_k \|a_k\|^2$. -/
theorem sum_harmonic_energy_eq_normalModes_of_sum_zero (N : ℕ) [NeZero N] {m μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (q p : ZMod N → ℝ) (hp : ∑ j : ZMod N, p j = 0) :
    ∑ j : ZMod N, (p j ^ 2 / (2 * m) + μ * (q (j + 1) - q j) ^ 2 / 2) =
      (N : ℝ) * ∑ k ∈ Finset.univ.erase 0,
        physicalDispersionFreq N m μ k * ‖normalModeAmp N m μ q p k‖ ^ 2 := by
  have hP0 : (periodicFourierMode N p 0).re = 0 := by
    rw [periodicFourierMode_zero_freq]
    have hsum : ∑ j : ZMod N, (p j : ℂ) = ((∑ j : ZMod N, p j : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, hp, Complex.ofReal_zero, mul_zero, Complex.zero_re]
  rw [sum_harmonic_energy_eq_normalModes N hm hμ q p, hP0]
  ring

end ParsevalAndDiagonalization

/-! ### Non-Vacuity Witnesses on `ZMod 4` -/

section Witnesses

private lemma zmodFour_stdAddChar_two : ZMod.stdAddChar (2 : ZMod 4) = -1 :=
  ZMod.stdAddChar_half_period (h := 2) rfl

private lemma zmodFour_sum {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private theorem zmodFourNyquist_fourier_witness :
    let q : ZMod 4 → ℝ := fun j ↦ if Even j.val then 1 else -1
    let p : ZMod 4 → ℝ := fun j ↦ 2 * q j
    (∑ j : ZMod 4, p j = 0) ∧
      periodicFourierMode 4 q 2 = 1 ∧
      periodicFourierMode 4 (periodicLaplacian 4 q) 2 = -4 ∧
      normalModeAmp 4 1 1 q p 2 = 1 - Complex.I ∧
      (4 : ℝ) * ∑ k ∈ Finset.univ.erase 0,
        physicalDispersionFreq 4 1 1 k * ‖normalModeAmp 4 1 1 q p k‖ ^ 2 = 16 := by
  intro q p
  have hq0 : q 0 = 1 := ite_eq_left (by decide)
  have hq1 : q 1 = -1 := ite_eq_right (by decide)
  have hq2 : q 2 = 1 := ite_eq_left (by decide)
  have hq3 : q 3 = -1 := ite_eq_right (by decide)
  have hp0 : p 0 = 2 := by simp [p, hq0]
  have hp1 : p 1 = -2 := by simp [p, hq1]
  have hp2 : p 2 = 2 := by simp [p, hq2]
  have hp3 : p 3 = -2 := by simp [p, hq3]
  have hsum_p : ∑ j : ZMod 4, p j = 0 := by
    rw [zmodFour_sum, hp0, hp1, hp2, hp3]
    norm_num
  have hQ2 : periodicFourierMode 4 q 2 = 1 := by
    rw [periodicFourierMode_eq_sum, zmodFour_sum, hq0, hq1, hq2, hq3]
    have h0 : -(0 * (2 : ZMod 4)) = 0 := by decide
    have h1 : -(1 * (2 : ZMod 4)) = 2 := by decide
    have h2 : -(2 * (2 : ZMod 4)) = 0 := by decide
    have h3 : -(3 * (2 : ZMod 4)) = 2 := by decide
    rw [h0, h1, h2, h3, AddChar.map_zero_eq_one, zmodFour_stdAddChar_two]
    norm_num
  have hP2 : periodicFourierMode 4 p 2 = 2 := by
    have hp_smul : p = (2 : ℝ) • q := by rfl
    rw [hp_smul, periodicFourierMode_smul, hQ2]
    norm_num
  have hω2 : periodicAcousticFreq 4 2 = 2 := by
    have h2 : (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) := by rfl
    rw [h2, periodicAcousticFreq_natCast_eq (by decide)]
    have hpi : Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
      norm_num
      ring
    rw [hpi, Real.sin_pi_div_two]
    norm_num
  have hΩ2 : physicalDispersionFreq 4 1 1 2 = 2 := by
    rw [physicalDispersionFreq_def, hω2]
    norm_num
  have hlap2 : periodicFourierMode 4 (periodicLaplacian 4 q) 2 = -4 := by
    rw [periodicFourierMode_periodicLaplacian, hω2, hQ2]
    norm_num
  have ha2 : normalModeAmp 4 1 1 q p 2 = 1 - Complex.I := by
    rw [normalModeAmp_apply, hΩ2, hP2, hQ2]
    have hsqrt4 : Real.sqrt (2 * 1 * 2) = 2 := by
      rw [show (2 * 1 * (2 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    norm_num
    ring
  have henergy :
      (4 : ℝ) * ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq 4 1 1 k * ‖normalModeAmp 4 1 1 q p k‖ ^ 2 = 16 := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by rfl
    rw [h4, ← sum_harmonic_energy_eq_normalModes_of_sum_zero 4 zero_lt_one zero_lt_one q p hsum_p,
      zmodFour_sum]
    have h01 : (0 : ZMod 4) + 1 = 1 := by rfl
    have h11 : (1 : ZMod 4) + 1 = 2 := by rfl
    have h21 : (2 : ZMod 4) + 1 = 3 := by rfl
    have h31 : (3 : ZMod 4) + 1 = 0 := by rfl
    rw [h01, h11, h21, h31, hq0, hq1, hq2, hq3, hp0, hp1, hp2, hp3]
    norm_num
  exact ⟨hsum_p, hQ2, hlap2, ha2, henergy⟩

private theorem zmodFourQuarterWave_fourier_witness :
    let q : ZMod 4 → ℝ := fun j ↦ if j = 0 then 1 else if j = 2 then -1 else 0
    periodicFourierMode 4 q 1 = 1 / 2 ∧
      periodicFourierMode 4 q 3 = 1 / 2 ∧
      physicalDispersionFreq 4 1 1 1 = √2 ∧
      (4 : ℝ) * ∑ k ∈ Finset.univ.erase 0,
        physicalDispersionFreq 4 1 1 k * ‖normalModeAmp 4 1 1 q 0 k‖ ^ 2 = 2 := by
  intro q
  have hq0 : q 0 = 1 := by rfl
  have hq1 : q 1 = 0 := by
    simp only [q, ite_eq_right (by decide : (1 : ZMod 4) ≠ 0),
      ite_eq_right (by decide : (1 : ZMod 4) ≠ 2)]
  have hq2 : q 2 = -1 := by
    simp only [q, ite_eq_right (by decide : (2 : ZMod 4) ≠ 0), ite_true]
  have hq3 : q 3 = 0 := by
    simp only [q, ite_eq_right (by decide : (3 : ZMod 4) ≠ 0),
      ite_eq_right (by decide : (3 : ZMod 4) ≠ 2)]
  have hQ1 : periodicFourierMode 4 q 1 = 1 / 2 := by
    rw [periodicFourierMode_eq_sum, zmodFour_sum, hq0, hq1, hq2, hq3]
    have h0 : -(0 * (1 : ZMod 4)) = 0 := by decide
    have h2 : -(2 * (1 : ZMod 4)) = 2 := by decide
    rw [h0, h2, AddChar.map_zero_eq_one, zmodFour_stdAddChar_two]
    norm_num
  have hQ3 : periodicFourierMode 4 q 3 = 1 / 2 := by
    have h3 : (3 : ZMod 4) = -1 := by decide
    rw [h3, ← star_periodicFourierMode, hQ1]
    norm_num
  have hΩ1 : physicalDispersionFreq 4 1 1 1 = √2 := by
    rw [physicalDispersionFreq_def, periodicAcousticFreq_four_one]
    norm_num
  have hsum0 : ∑ j : ZMod 4, (0 : ZMod 4 → ℝ) j = 0 := by simp
  have henergy :
      (4 : ℝ) * ∑ k ∈ Finset.univ.erase 0,
          physicalDispersionFreq 4 1 1 k * ‖normalModeAmp 4 1 1 q 0 k‖ ^ 2 = 2 := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by rfl
    rw [h4, ← sum_harmonic_energy_eq_normalModes_of_sum_zero 4 zero_lt_one zero_lt_one q 0 hsum0,
      zmodFour_sum]
    have h01 : (0 : ZMod 4) + 1 = 1 := by rfl
    have h11 : (1 : ZMod 4) + 1 = 2 := by rfl
    have h21 : (2 : ZMod 4) + 1 = 3 := by rfl
    have h31 : (3 : ZMod 4) + 1 = 0 := by rfl
    rw [h01, h11, h21, h31, hq0, hq1, hq2, hq3]
    norm_num
  exact ⟨hQ1, hQ3, hΩ1, henergy⟩

end Witnesses

end PaperLib.Dynamics
