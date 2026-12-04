/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Archimedean Local $\rho$-Factors: Meromorphy, Poles, and Residues

This module defines Tate's archimedean local $\rho$-factors $\rho_{\mathbb{R}, 0}(s)$,
$\rho_{\mathbb{R}, 1}(s)$, $\rho_{\mathbb{R}}(\varepsilon, s)$, and $\rho_{\mathbb{C}}(r, s)$
(under both Tate's $e^{+2\pi i \mathrm{Tr}}$ Fourier convention and the $e^{-2\pi i \mathrm{Tr}}$
convention) and establishes their global meromorphy, reflection identities, exact simple-pole loci,
closed-form residues, nonvanishing, and Fourier cancellation factors.

## Main definitions

* `PaperLib.IdelicZeta.rhoRealEven`:
  $\rho_{\mathbb{R}, 0}(s) = \Gamma_{\mathbb{R}}(s) / \Gamma_{\mathbb{R}}(1 - s)$.
* `PaperLib.IdelicZeta.rhoRealOdd`, `PaperLib.IdelicZeta.rhoRealOddFourier`:
  $\rho_{\mathbb{R}, 1}(s) = \mp i \, \Gamma_{\mathbb{R}}(s + 1) / \Gamma_{\mathbb{R}}(2 - s)$.
* `PaperLib.IdelicZeta.rhoReal`, `PaperLib.IdelicZeta.rhoRealFourier`: unified real $\rho$-factors
  indexed by parity $\varepsilon \in \mathrm{ZMod}\ 2$.
* `PaperLib.IdelicZeta.rhoComplex`, `PaperLib.IdelicZeta.rhoComplexFourier`:
  $\rho_{\mathbb{C}}(r, s) = (\mp i)^{\lvert r \rvert} (2\pi)^{1 - 2s}
  \Gamma(s + \lvert r \rvert / 2) / \Gamma(1 - s + \lvert r \rvert / 2)$ for angular weight
  $r \in \mathbb{Z}$.

## Main results

* `PaperLib.IdelicZeta.residue_Gamma_neg_nat`, `PaperLib.IdelicZeta.residue_Gammaℝ_neg_two_mul`:
  residues of $\Gamma$ at $-n$ and $\Gamma_{\mathbb{R}}$ at $-2n$, plus half-integer and
  odd-integer Gamma evaluations.
* `PaperLib.IdelicZeta.meromorphicOrderAt_rhoRealEven_eq_neg_one_iff`,
  `PaperLib.IdelicZeta.meromorphicOrderAt_rhoRealOdd_eq_neg_one_iff`,
  `PaperLib.IdelicZeta.meromorphicOrderAt_rhoComplex_eq_neg_one_iff`: exact classification of simple
  poles.
* `PaperLib.IdelicZeta.residue_rhoRealEven_neg_two_mul`,
  `PaperLib.IdelicZeta.residue_rhoRealEven_neg_even`,
  `PaperLib.IdelicZeta.residue_rhoRealOdd_neg_two_mul_sub_one`,
  `PaperLib.IdelicZeta.residue_rhoRealOdd_neg_even_add_one`,
  `PaperLib.IdelicZeta.residue_rhoRealOddFourier_neg_even_add_one`,
  `PaperLib.IdelicZeta.residue_rhoComplex_neg_half_abs_sub`,
  `PaperLib.IdelicZeta.residue_rhoComplex`,
  `PaperLib.IdelicZeta.residue_rhoComplexFourier`: exact closed-form residues, nonvanishing, and
  Fourier cancellation factors.
* `PaperLib.IdelicZeta.rhoRealEven_mul_rhoRealEven_one_sub`,
  `PaperLib.IdelicZeta.rhoRealOdd_mul_rhoRealOdd_one_sub`,
  `PaperLib.IdelicZeta.rhoComplex_mul_rhoComplex_one_sub`: reflection identities.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in Algebraic Number
  Theory (J. W. S. Cassels and A. Fröhlich, eds.), Academic Press, 1967, pp. 305–347.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics **186**, Springer, New York, 1999, doi:10.1007/978-1-4757-3085-2.
* A. Weil, *Basic Number Theory*, Grundlehren der mathematischen Wissenschaften **144**,
  Springer-Verlag, Berlin, 1967, doi:10.1007/978-1-4612-9834-2.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics
  **55**, Cambridge University Press, 1997, doi:10.1017/cbo9780511609572.
* J.-i. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced
  Mathematics **14**, American Mathematical Society, 2000, doi:10.1090/amsip/014.
-/

public section
noncomputable section

open Complex Filter Topology TauCeti.Contour
open scoped Real

namespace PaperLib.IdelicZeta

/-! ### Gamma Residues, Half-Integer Evaluations, and Simple-Pole Multiplication -/

/-- Near `s = -n`, `(s + n) * Gamma s → (-1)^n / n!`. -/
theorem tendsto_add_nat_mul_Gamma (n : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (-(n : ℂ))) * Gamma s) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hd := Complex.hasDerivAt_inv_Gamma_neg_nat n
  have hslope : Tendsto (fun s : ℂ ↦ ((Gamma s)⁻¹ - (Gamma (-(n : ℂ)))⁻¹) / (s - (-(n : ℂ))))
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr fun s ↦ by rw [slope_def_field]
  have h0 : (Gamma (-(n : ℂ)))⁻¹ = 0 := by simp [Gamma_neg_nat_eq_zero]
  have hne : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hinv := hslope.inv₀ hne
  have hlim : ((-1 : ℂ) ^ n * (n.factorial : ℂ))⁻¹ = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
    rw [mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]
  rw [hlim] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [h0, sub_zero, inv_div, div_inv_eq_mul]

/-- The residue of `Complex.Gamma` at `-n` is `(-1)^n / n!`. -/
theorem residue_Gamma_neg_nat (n : ℕ) :
    residue Gamma (-(n : ℂ)) = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have hmer : MeromorphicAt Gamma (-(n : ℂ)) :=
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [meromorphicOrderAt_Gamma_neg_nat]; decide))
  exact residue_eq_of_tendsto_sub_mul hmer (tendsto_add_nat_mul_Gamma n)

/-- Half-integer Gamma evaluation: `Gamma (n + 1/2) = (2n)! / (4^n n!) * √π`. -/
theorem Gamma_nat_add_half (n : ℕ) :
    Gamma ((n : ℂ) + 1 / 2) =
      (((2 * n).factorial : ℂ) / ((4 : ℂ) ^ n * (n.factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Complex.Gamma_one_half_eq]
    have hsqrt : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
      rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow Real.pi_pos.le,
        ← Real.sqrt_eq_rpow]
    simpa [one_div] using hsqrt
  | succ n ih =>
    have hne : (n : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep : ((n + 1 : ℕ) : ℂ) + 1 / 2 = ((n : ℂ) + 1 / 2) + 1 := by push_cast; ring
    rw [hstep, Complex.Gamma_add_one _ hne, ih]
    have hfac : ((2 * (n + 1)).factorial : ℂ) =
        ((2 * n + 2 : ℂ) * (2 * n + 1 : ℂ)) * ((2 * n).factorial : ℂ) := by
      have hnat : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hfn : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h4 : (4 : ℂ) ^ (n + 1) = 4 * (4 : ℂ) ^ n := by rw [pow_succ]; ring
    rw [hfac, hfn, h4]
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hn1, hnf, h4n]
    ring

/-- Half-integer Gamma evaluation shifted by `1`:
`Gamma (n + 3/2) = (2n + 2)! / (4^(n + 1) * (n + 1)!) * √π`. -/
theorem Gamma_nat_add_three_halves (n : ℕ) :
    Gamma ((n : ℂ) + 3 / 2) =
      (((2 * n + 2).factorial : ℂ) / ((4 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
  have h := Gamma_nat_add_half (n + 1)
  have harg : ((n + 1 : ℕ) : ℂ) + 1 / 2 = (n : ℂ) + 3 / 2 := by push_cast; ring
  rw [harg, show 2 * (n + 1) = 2 * n + 2 by omega] at h
  exact h

/-- Explicit value of `Complex.Gammaℝ (2k + 1)`: `(2k)! / (4^k * π^k * k!)`. -/
theorem Gammaℝ_two_mul_add_one (k : ℕ) :
    Gammaℝ ((2 * k + 1 : ℕ) : ℂ) =
      ((2 * k).factorial : ℂ) / ((4 : ℂ) ^ k * (Real.pi : ℂ) ^ k * (k.factorial : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : ((2 * (k + 1) + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + 2 := by push_cast; ring
    have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast, Gammaℝ_add_two hne, ih]
    have hfac : ((2 * (k + 1)).factorial : ℂ) =
        ((2 * k + 2 : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) * ((2 * k).factorial : ℂ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, Nat.factorial_succ]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hpi, hk1, hfk]
    ring

/-- Explicit value of `Complex.Gammaℝ (2k + 3)`: `(2k + 1)! / (2^(2k + 1) * π^(k + 1) * k!)`. -/
theorem Gammaℝ_two_mul_add_three (k : ℕ) :
    Gammaℝ ((2 * k + 3 : ℕ) : ℂ) =
      ((2 * k + 1).factorial : ℂ) /
        ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (k + 1) * (k.factorial : ℂ)) := by
  have hcast : ((2 * k + 3 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + 2 := by push_cast; ring
  have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcast, Gammaℝ_add_two hne, Gammaℝ_two_mul_add_one k, Nat.factorial_succ]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : (2 : ℂ) ^ (2 * k + 1) = 2 * (4 : ℂ) ^ k := by
    rw [pow_succ', pow_mul]; norm_num
  rw [hpow]
  push_cast
  field_simp [hpi, hfk]
  ring

/-- The simple-pole residue of `Complex.Gammaℝ` at `-2n` is `2 * π^n * (-1)^n / n!`. -/
theorem residue_Gammaℝ_neg_two_mul (n : ℕ) :
    residue Gammaℝ (-(2 * (n : ℂ))) =
      2 * (Real.pi : ℂ) ^ n * (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have hlimG :
      Tendsto (fun z : ℂ ↦ (z - -(n : ℂ)) * Gamma z) (𝓝[≠] (-(n : ℂ)))
        (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) :=
    tendsto_add_nat_mul_Gamma n
  have hmap : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] (-(2 * (n : ℂ)))) (𝓝[≠] (-(n : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : -(2 * (n : ℂ)) / 2 = -(n : ℂ) := by ring
      rw [← h0]
      exact (continuous_id.div_const (2 : ℂ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ -(2 * (n : ℂ)))
      intro hdiv
      apply hs
      have := congrArg (· * (2 : ℂ)) hdiv
      ring_nf at this ⊢
      exact this
  have hGcomp := hlimG.comp hmap
  have hpi : Tendsto (fun s : ℂ ↦ 2 * (Real.pi : ℂ) ^ (-s / 2)) (𝓝[≠] (-(2 * (n : ℂ))))
      (𝓝 (2 * (Real.pi : ℂ) ^ n)) := by
    have hval : 2 * (Real.pi : ℂ) ^ (-(-(2 * (n : ℂ))) / 2) = 2 * (Real.pi : ℂ) ^ n := by
      rw [neg_neg, mul_div_cancel_left₀ _ two_ne_zero, cpow_natCast]
    rw [← hval]
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact continuousAt_const.mul
      ((continuousAt_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero)).comp
        (continuousAt_id.neg.div_const 2))
  have hlim :
      Tendsto (fun s : ℂ ↦ (s - -(2 * (n : ℂ))) * Gammaℝ s) (𝓝[≠] (-(2 * (n : ℂ))))
        (𝓝 (2 * (Real.pi : ℂ) ^ n * ((-1 : ℂ) ^ n / (n.factorial : ℂ)))) := by
    refine (hpi.mul hGcomp).congr fun s ↦ ?_
    simp only [Function.comp_def, Gammaℝ_def]
    ring
  rw [residue_eq_of_tendsto_sub_mul (TauCeti.meromorphic_Gammaℝ _) hlim, mul_div_assoc]

/-- Residue of the product of a function with at most a simple pole and an analytic function:
`residue (f * g) z₀ = residue f z₀ * g z₀`. -/
theorem residue_mul_analyticAt {f g : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (hord : -1 ≤ meromorphicOrderAt f z₀) (hg : AnalyticAt ℂ g z₀) :
    residue (fun z ↦ f z * g z) z₀ = residue f z₀ * g z₀ := by
  have hfg : MeromorphicAt (fun z ↦ f z * g z) z₀ := hf.mul hg.meromorphicAt
  have hlim_f := tendsto_sub_mul_nhds_residue hf hord
  have hlim_g : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine residue_eq_of_tendsto_sub_mul hfg ?_
  refine (hlim_f.mul hlim_g).congr fun z ↦ ?_
  ring

/-- Residue of the product of an analytic function and a function with at most a simple pole:
`residue (g * f) z₀ = g z₀ * residue f z₀`. -/
theorem residue_analyticAt_mul {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hf : MeromorphicAt f z₀) (hord : -1 ≤ meromorphicOrderAt f z₀) :
    residue (fun z ↦ g z * f z) z₀ = g z₀ * residue f z₀ := by
  have h := residue_mul_analyticAt hf hord hg
  simpa [mul_comm] using h

/-! ### Definition of Archimedean Local $\rho$-Factors -/

/-- The even real Tate $\rho$-factor
$\rho_{\mathbb{R}, 0}(s) = \Gamma_{\mathbb{R}}(s) / \Gamma_{\mathbb{R}}(1 - s)$. -/
def rhoRealEven (s : ℂ) : ℂ :=
  Gammaℝ s / Gammaℝ (1 - s)

/-- Unfolding formula for `rhoRealEven`. -/
theorem rhoRealEven_def (s : ℂ) : rhoRealEven s = Gammaℝ s / Gammaℝ (1 - s) := by
  rfl

/-- The odd real Tate $\rho$-factor under Tate's $e^{+2\pi i xy}$ Fourier convention:
$\rho_{\mathbb{R}, 1}(s) = -i \, \Gamma_{\mathbb{R}}(s + 1) / \Gamma_{\mathbb{R}}(2 - s)$. -/
def rhoRealOdd (s : ℂ) : ℂ :=
  -I * (Gammaℝ (s + 1) / Gammaℝ (2 - s))

/-- Unfolding formula for `rhoRealOdd`. -/
theorem rhoRealOdd_def (s : ℂ) : rhoRealOdd s = -I * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) := by
  rfl

/-- The odd real local $\rho$-factor under Mathlib's $e^{-2\pi i xy}$ Fourier convention:
$\rho_{\mathbb{R}, 1}^{\mathcal{F}}(s) =
i \, \Gamma_{\mathbb{R}}(s + 1) / \Gamma_{\mathbb{R}}(2 - s)$. -/
def rhoRealOddFourier (s : ℂ) : ℂ :=
  I * (Gammaℝ (s + 1) / Gammaℝ (2 - s))

/-- Unfolding formula for `rhoRealOddFourier`. -/
theorem rhoRealOddFourier_def (s : ℂ) :
    rhoRealOddFourier s = I * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) := by
  rfl

/-- Relation between the two odd real $\rho$-factor conventions:
`rhoRealOddFourier s = -rhoRealOdd s`. -/
@[simp, grind =]
theorem rhoRealOddFourier_eq_neg_rhoRealOdd (s : ℂ) :
    rhoRealOddFourier s = -rhoRealOdd s := by
  simp [rhoRealOddFourier_def, rhoRealOdd_def]

/-- The real Tate $\rho$-factor $\rho_{\mathbb{R}}(\varepsilon, s)$ indexed by parity
$\varepsilon \in \mathrm{ZMod}\ 2$ (Tate convention). -/
def rhoReal (ε : ZMod 2) (s : ℂ) : ℂ :=
  if ε = 0 then rhoRealEven s else rhoRealOdd s

/-- At parity `0`, `rhoReal 0 s = rhoRealEven s`. -/
@[simp]
theorem rhoReal_zero (s : ℂ) : rhoReal 0 s = rhoRealEven s := by
  simp [rhoReal]

/-- At parity `1`, `rhoReal 1 s = rhoRealOdd s`. -/
@[simp]
theorem rhoReal_one (s : ℂ) : rhoReal 1 s = rhoRealOdd s := by
  simp [rhoReal]

/-- The real archimedean $\rho$-factor indexed by parity $\varepsilon \in \mathrm{ZMod}\ 2$
(Mathlib `𝓕` convention). -/
def rhoRealFourier (ε : ZMod 2) (s : ℂ) : ℂ :=
  if ε = 0 then rhoRealEven s else rhoRealOddFourier s

/-- At parity `0`, `rhoRealFourier 0 s = rhoRealEven s`. -/
@[simp, grind =]
theorem rhoRealFourier_zero (s : ℂ) : rhoRealFourier 0 s = rhoRealEven s := by
  simp [rhoRealFourier]

/-- At parity `1`, `rhoRealFourier 1 s = rhoRealOddFourier s`. -/
@[simp, grind =]
theorem rhoRealFourier_one (s : ℂ) : rhoRealFourier 1 s = rhoRealOddFourier s := by
  simp [rhoRealFourier]

/-- The complex Tate $\rho$-factor under Tate's $e^{+2\pi i \mathrm{Tr}_{\mathbb{C}/\mathbb{R}}}$
Fourier convention:
$\rho_{\mathbb{C}}(r, s) = (-i)^{\lvert r \rvert} (2\pi)^{1 - s} \Gamma(s + \lvert r \rvert / 2) /
((2\pi)^s \Gamma((1 - s) + \lvert r \rvert / 2))$. -/
def rhoComplex (r : ℤ) (s : ℂ) : ℂ :=
  (-I) ^ r.natAbs *
    (((2 * Real.pi : ℂ) ^ (1 - s) * Gamma (s + (r.natAbs : ℂ) / 2)) /
      ((2 * Real.pi : ℂ) ^ s * Gamma ((1 - s) + (r.natAbs : ℂ) / 2)))

/-- Unfolding formula for `rhoComplex`. -/
theorem rhoComplex_def (r : ℤ) (s : ℂ) :
    rhoComplex r s =
      (-I) ^ r.natAbs *
        (((2 * Real.pi : ℂ) ^ (1 - s) * Gamma (s + (r.natAbs : ℂ) / 2)) /
          ((2 * Real.pi : ℂ) ^ s * Gamma ((1 - s) + (r.natAbs : ℂ) / 2))) := by
  rfl

/-- Complex archimedean local $\rho$-factor for angular weight `r : ℤ` under the
$e^{-2\pi i \mathrm{Tr}_{\mathbb{C}/\mathbb{R}}(zw)}$ Fourier convention:
`ρ_ℂ^𝓕(r, s) = i^|r| * (2π)^(1 - 2s) * Γ(s + |r|/2) / Γ(1 - s + |r|/2)`. -/
def rhoComplexFourier (r : ℤ) (s : ℂ) : ℂ :=
  I ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 - 2 * s) *
    (Gamma (s + (r.natAbs : ℂ) / 2) / Gamma (1 - s + (r.natAbs : ℂ) / 2))

/-- Defining formula for `rhoComplexFourier`. -/
theorem rhoComplexFourier_def (r : ℤ) (s : ℂ) :
    rhoComplexFourier r s =
      I ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 - 2 * s) *
        (Gamma (s + (r.natAbs : ℂ) / 2) / Gamma (1 - s + (r.natAbs : ℂ) / 2)) := by
  rfl

/-- Relation between `rhoComplexFourier` and `rhoComplex`: they differ by `(-1)^|r|`. -/
theorem rhoComplexFourier_eq_neg_one_pow_mul_rhoComplex (r : ℤ) (s : ℂ) :
    rhoComplexFourier r s = (-1 : ℂ) ^ r.natAbs * rhoComplex r s := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [rhoComplexFourier_def, rhoComplex_def]
  have hpow : (2 * Real.pi : ℂ) ^ (1 - 2 * s) =
      (2 * Real.pi : ℂ) ^ (1 - s) / (2 * Real.pi : ℂ) ^ s := by
    rw [← cpow_sub _ _ h2pi]
    congr 1
    ring
  have hI : (-1 : ℂ) ^ r.natAbs * (-I) ^ r.natAbs = I ^ r.natAbs := by
    rw [← mul_pow]
    simp
  rw [hpow, mul_div_mul_comm, ← hI]
  ring

/-- Equivalent presentation of `rhoComplex` in terms of `Gammaℂ`:
`rhoComplex r s = (-i)^|r| * Gammaℂ (s + |r|/2) / Gammaℂ (1 - s + |r|/2)`. -/
theorem rhoComplex_eq_Gammaℂ_div (r : ℤ) (s : ℂ) :
    rhoComplex r s =
      (-I) ^ r.natAbs *
        (Gammaℂ (s + (r.natAbs : ℂ) / 2) / Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2)) := by
  rw [rhoComplex_def, Gammaℂ_def, Gammaℂ_def]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow1 : (2 * Real.pi : ℂ) ^ (-(s + (r.natAbs : ℂ) / 2)) =
      ((2 * Real.pi : ℂ) ^ s)⁻¹ * (2 * Real.pi : ℂ) ^ (-((r.natAbs : ℂ) / 2)) := by
    rw [neg_add, cpow_add _ _ h2pi, cpow_neg]
  have hpow2 : (2 * Real.pi : ℂ) ^ (-((1 - s) + (r.natAbs : ℂ) / 2)) =
      ((2 * Real.pi : ℂ) ^ (1 - s))⁻¹ * (2 * Real.pi : ℂ) ^ (-((r.natAbs : ℂ) / 2)) := by
    rw [neg_add, cpow_add _ _ h2pi, cpow_neg]
  have hcpow_ne : ∀ z : ℂ, (2 * Real.pi : ℂ) ^ z ≠ 0 := fun z ↦ by simp [Real.pi_ne_zero]
  rw [hpow1, hpow2]
  have hr_ne := hcpow_ne (-((r.natAbs : ℂ) / 2))
  have hs_ne := hcpow_ne s
  have h1s_ne := hcpow_ne (1 - s)
  congr 1
  field_simp [hr_ne, hs_ne, h1s_ne]

/-- `rhoComplex` depends on `r` only through `|r|`. -/
@[simp]
theorem rhoComplex_neg (r : ℤ) (s : ℂ) : rhoComplex (-r) s = rhoComplex r s := by
  simp [rhoComplex]

/-! ### Meromorphy and Reflection Identities -/

/-- `rhoRealEven` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoRealEven : Meromorphic rhoRealEven := by
  intro s
  have h1 : MeromorphicAt Gammaℝ s := TauCeti.meromorphic_Gammaℝ s
  have h2 : MeromorphicAt (fun z : ℂ ↦ (Gammaℝ (1 - z))⁻¹) s :=
    ((differentiable_Gammaℝ_inv.comp
      (differentiable_const (1 : ℂ) |>.sub differentiable_id)).analyticAt s).meromorphicAt
  have heq : rhoRealEven = fun z ↦ Gammaℝ z * (Gammaℝ (1 - z))⁻¹ :=
    funext fun z ↦ div_eq_mul_inv _ _
  rw [heq]
  exact h1.mul h2

/-- `rhoRealOdd` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoRealOdd : Meromorphic rhoRealOdd := by
  intro s
  have h1 : MeromorphicAt (fun z : ℂ ↦ Gammaℝ (z + 1)) s :=
    (TauCeti.meromorphic_Gammaℝ (s + 1)).comp_analyticAt (f := Gammaℝ) (g := fun z ↦ z + 1)
      (analyticAt_id.add analyticAt_const)
  have h2 : MeromorphicAt (fun z : ℂ ↦ (Gammaℝ (2 - z))⁻¹) s :=
    ((differentiable_Gammaℝ_inv.comp
      (differentiable_const (2 : ℂ) |>.sub differentiable_id)).analyticAt s).meromorphicAt
  have heq : rhoRealOdd = fun z ↦ -I * (Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹) :=
    funext fun z ↦ by rw [rhoRealOdd_def, div_eq_mul_inv]
  rw [heq]
  exact (analyticAt_const.meromorphicAt).mul (h1.mul h2)

/-- `rhoRealOddFourier` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoRealOddFourier : Meromorphic rhoRealOddFourier := fun s ↦ by
  have heq : rhoRealOddFourier = fun z ↦ -rhoRealOdd z :=
    funext rhoRealOddFourier_eq_neg_rhoRealOdd
  rw [heq]
  exact (meromorphic_rhoRealOdd s).neg

/-- `rhoReal ε` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoReal (ε : ZMod 2) : Meromorphic (rhoReal ε) := by
  unfold rhoReal
  split_ifs
  · exact meromorphic_rhoRealEven
  · exact meromorphic_rhoRealOdd

/-- `rhoRealFourier ε` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoRealFourier (ε : ZMod 2) : Meromorphic (rhoRealFourier ε) := by
  unfold rhoRealFourier
  split_ifs
  · exact meromorphic_rhoRealEven
  · exact meromorphic_rhoRealOddFourier

/-- `rhoComplex r` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoComplex (r : ℤ) : Meromorphic (rhoComplex r) := by
  intro s
  have h1 : MeromorphicAt (fun z : ℂ ↦ Gammaℂ (z + (r.natAbs : ℂ) / 2)) s :=
    (TauCeti.meromorphic_Gammaℂ (s + (r.natAbs : ℂ) / 2)).comp_analyticAt (f := Gammaℂ)
      (g := fun z ↦ z + (r.natAbs : ℂ) / 2) (analyticAt_id.add analyticAt_const)
  have h2 : MeromorphicAt (fun z : ℂ ↦ (Gammaℂ ((1 - z) + (r.natAbs : ℂ) / 2))⁻¹) s :=
    ((differentiable_Gammaℂ_inv.comp
      ((differentiable_const (1 : ℂ) |>.sub differentiable_id).add
        (differentiable_const _))).analyticAt s).meromorphicAt
  have heq : rhoComplex r = fun z ↦
      (-I) ^ r.natAbs * (Gammaℂ (z + (r.natAbs : ℂ) / 2) *
        (Gammaℂ ((1 - z) + (r.natAbs : ℂ) / 2))⁻¹) :=
    funext fun z ↦ by rw [rhoComplex_eq_Gammaℂ_div, div_eq_mul_inv]
  rw [heq]
  exact (analyticAt_const.meromorphicAt).mul (h1.mul h2)

/-- `rhoComplexFourier r` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_rhoComplexFourier (r : ℤ) : Meromorphic (rhoComplexFourier r) := fun s ↦ by
  have heq : rhoComplexFourier r = fun z ↦ (-1 : ℂ) ^ r.natAbs * rhoComplex r z :=
    funext (rhoComplexFourier_eq_neg_one_pow_mul_rhoComplex r)
  rw [heq]
  exact (MeromorphicAt.const _ s).mul (meromorphic_rhoComplex r s)

/-- Reflection law for `rhoRealEven`: away from poles and zeros,
`rhoRealEven s * rhoRealEven (1 - s) = 1`. -/
theorem rhoRealEven_mul_rhoRealEven_one_sub {s : ℂ}
    (h1 : Gammaℝ s ≠ 0) (h2 : Gammaℝ (1 - s) ≠ 0) :
    rhoRealEven s * rhoRealEven (1 - s) = 1 := by
  rw [rhoRealEven_def, rhoRealEven_def, sub_sub_cancel]
  field_simp [h1, h2]

/-- Reflection law for `rhoRealOdd`: away from poles and zeros,
`rhoRealOdd s * rhoRealOdd (1 - s) = -1`. -/
theorem rhoRealOdd_mul_rhoRealOdd_one_sub {s : ℂ}
    (h1 : Gammaℝ (s + 1) ≠ 0) (h2 : Gammaℝ (2 - s) ≠ 0) :
    rhoRealOdd s * rhoRealOdd (1 - s) = -1 := by
  rw [rhoRealOdd_def, rhoRealOdd_def]
  have hs1 : 1 - s + 1 = 2 - s := by ring
  have hs2 : 2 - (1 - s) = s + 1 := by ring
  rw [hs1, hs2]
  have hI : (-I) * (-I) = (-1 : ℂ) := by simp
  calc
    -I * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) * (-I * (Gammaℝ (2 - s) / Gammaℝ (s + 1)))
      = ((-I) * (-I)) * ((Gammaℝ (s + 1) / Gammaℝ (2 - s)) *
          (Gammaℝ (2 - s) / Gammaℝ (s + 1))) := by ring
    _ = -1 := by rw [hI]; field_simp [h1, h2]

/-- Reflection law for `rhoComplex`: away from poles and zeros,
`rhoComplex r s * rhoComplex (-r) (1 - s) = (-1)^|r|`. -/
theorem rhoComplex_mul_rhoComplex_one_sub {r : ℤ} {s : ℂ}
    (h1 : Gammaℂ (s + (r.natAbs : ℂ) / 2) ≠ 0)
    (h2 : Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) ≠ 0) :
    rhoComplex r s * rhoComplex (-r) (1 - s) = (-1 : ℂ) ^ r.natAbs := by
  rw [rhoComplex_neg, rhoComplex_eq_Gammaℂ_div, rhoComplex_eq_Gammaℂ_div, sub_sub_cancel]
  have hI : (-I) ^ r.natAbs * (-I) ^ r.natAbs = (-1 : ℂ) ^ r.natAbs := by
    rw [← mul_pow]
    simp
  have hdiv : (Gammaℂ (s + (r.natAbs : ℂ) / 2) / Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2)) *
      (Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) / Gammaℂ (s + (r.natAbs : ℂ) / 2)) = 1 := by
    rw [div_mul_div_comm, mul_comm (Gammaℂ (s + _)), div_self (mul_ne_zero h2 h1)]
  calc
    (-I) ^ r.natAbs * (Gammaℂ (s + (r.natAbs : ℂ) / 2) / Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2)) *
        ((-I) ^ r.natAbs *
          (Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) / Gammaℂ (s + (r.natAbs : ℂ) / 2)))
      = ((-I) ^ r.natAbs * (-I) ^ r.natAbs) *
          ((Gammaℂ (s + (r.natAbs : ℂ) / 2) / Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2)) *
            (Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) / Gammaℂ (s + (r.natAbs : ℂ) / 2))) := by ring
    _ = (-1 : ℂ) ^ r.natAbs := by rw [hI, hdiv, mul_one]

/-- Reflection law for `rhoComplex` assuming nonvanishing of the unnormalized `Gamma` factors:
`rhoComplex r s * rhoComplex (-r) (1 - s) = (-1)^|r|`. -/
theorem rhoComplex_mul_one_sub (r : ℤ) {s : ℂ}
    (hs : Gamma (s + (r.natAbs : ℂ) / 2) ≠ 0)
    (h1s : Gamma (1 - s + (r.natAbs : ℂ) / 2) ≠ 0) :
    rhoComplex r s * rhoComplex (-r) (1 - s) = (-1 : ℂ) ^ r.natAbs := by
  refine rhoComplex_mul_rhoComplex_one_sub ?_ ?_
  · rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero])) hs
  · rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero])) h1s

/-! ### Exact Pole Classification of Archimedean $\rho$-Factors -/

/-- Disjointness of poles of `Gammaℝ s` and zeros of `(Gammaℝ (1 - s))⁻¹`. -/
private theorem one_sub_ne_neg_two_mul_of_eq_neg_two_mul {s : ℂ} {k : ℕ}
    (hs : s = -(2 * (k : ℂ))) (n : ℕ) : 1 - s ≠ -(2 * (n : ℂ)) := by
  intro h
  have hre := congrArg Complex.re h
  rw [hs] at hre
  simp only [sub_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
    sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

/-- Disjointness of poles of `Gammaℝ (s + 1)` and zeros of `(Gammaℝ (2 - s))⁻¹`. -/
private theorem two_sub_ne_neg_two_mul_of_add_one_eq_neg_two_mul {s : ℂ} {k : ℕ}
    (hs : s + 1 = -(2 * (k : ℂ))) (n : ℕ) : 2 - s ≠ -(2 * (n : ℂ)) := by
  intro h
  have hre := congrArg Complex.re h
  have hre1 := congrArg Complex.re hs
  simp only [sub_re, add_re, one_re, re_ofNat, neg_re, mul_re, natCast_re, im_ofNat, natCast_im,
    mul_zero, sub_zero] at hre hre1
  linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

/-- Disjointness of poles of `Gamma (s + |r|/2)` and zeros of `(Gamma ((1 - s) + |r|/2))⁻¹`. -/
private theorem one_sub_add_half_ne_neg_nat_of_add_half_eq_neg_nat {r : ℤ} {s : ℂ} {m : ℕ}
    (hs : s + (r.natAbs : ℂ) / 2 = -(m : ℂ)) (n : ℕ) :
    (1 - s) + (r.natAbs : ℂ) / 2 ≠ -(n : ℂ) := by
  intro h
  have hsum : (s + (r.natAbs : ℂ) / 2) + ((1 - s) + (r.natAbs : ℂ) / 2) =
      1 + (r.natAbs : ℂ) := by ring
  rw [hs, h] at hsum
  have hre := congrArg Complex.re hsum
  simp only [add_re, neg_re, natCast_re, one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m,
    Nat.cast_nonneg (α := ℝ) n]

/-- Helper: in `WithTop ℤ`, if `-1 ≤ x` and `y ≤ 0`, then `-1 ≤ x - y`. -/
private lemma neg_one_le_sub_of_ge_neg_one_of_nonpos {x y : WithTop ℤ}
    (hx : (-1 : WithTop ℤ) ≤ x) (hy : y ≤ 0) : (-1 : WithTop ℤ) ≤ x - y := by
  rcases eq_or_ne y ⊤ with rfl | hne
  · exact False.elim (not_le_of_gt (WithTop.coe_lt_top 0) hy)
  · lift y to ℤ using hne with b
    rcases eq_or_ne x ⊤ with rfl | hxne
    · rw [show (⊤ : WithTop ℤ) - (b : WithTop ℤ) = ⊤ from rfl]
      exact le_top
    · lift x to ℤ using hxne with a
      rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hx
      rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hy
      change ((-1 : ℤ) : WithTop ℤ) ≤ ((a - b : ℤ) : WithTop ℤ)
      rw [WithTop.coe_le_coe]
      omega

/-- Helper: in `WithTop ℤ`, if `y ≤ 0` then `¬ (0 - y < 0)`. -/
private lemma not_zero_sub_lt_zero_of_nonpos {y : WithTop ℤ} (hy : y ≤ 0) :
    ¬ ((0 : WithTop ℤ) - y < 0) := by
  intro hlt
  rcases eq_or_ne y ⊤ with rfl | hne
  · exact not_le_of_gt (WithTop.coe_lt_top 0) hy
  · lift y to ℤ using hne with b
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hy
    change ((0 - b : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) at hlt
    rw [WithTop.coe_lt_coe] at hlt
    omega

/-- Helper: in `WithTop ℤ`, if `-1 ≤ x` and `x < 0` then `x = -1`. -/
private lemma withTop_eq_neg_one_of_ge_neg_one_of_lt_zero {x : WithTop ℤ}
    (hge : (-1 : WithTop ℤ) ≤ x) (hlt : x < 0) : x = -1 := by
  rcases eq_or_ne x ⊤ with htop | hne
  · rw [htop] at hlt
    exact absurd hlt (not_lt_of_ge le_top)
  · lift x to ℤ using hne with a
    rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hge
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe] at hlt
    change ((a : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
    rw [WithTop.coe_eq_coe]
    omega

/-- Exact meromorphic order of `rhoRealEven` at `s`. -/
theorem meromorphicOrderAt_rhoRealEven (s : ℂ) :
    meromorphicOrderAt rhoRealEven s =
      meromorphicOrderAt Gammaℝ s - meromorphicOrderAt Gammaℝ (1 - s) := by
  have heq : rhoRealEven = Gammaℝ / (fun z : ℂ ↦ Gammaℝ (1 - z)) := rfl
  rw [heq]
  have h1 : MeromorphicAt Gammaℝ s := TauCeti.meromorphic_Gammaℝ s
  have h2 : MeromorphicAt (fun z : ℂ ↦ Gammaℝ (1 - z)) s :=
    (TauCeti.meromorphic_Gammaℝ (1 - s)).comp_analyticAt (f := Gammaℝ) (g := fun z ↦ 1 - z)
      (analyticAt_const.sub analyticAt_id)
  rw [meromorphicOrderAt_div h1 h2]
  congr 1
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gammaℝ) (g := fun z : ℂ ↦ 1 - z)
    (analyticAt_const.sub analyticAt_id) (by simp)

/-- `rhoRealEven` has at most simple poles everywhere (`-1 ≤ meromorphicOrderAt rhoRealEven s`). -/
theorem neg_one_le_meromorphicOrderAt_rhoRealEven (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt rhoRealEven s := by
  rw [meromorphicOrderAt_rhoRealEven]
  refine neg_one_le_sub_of_ge_neg_one_of_nonpos ?_ (meromorphicOrderAt_Gammaℝ_nonpos (1 - s))
  by_cases h : ∃ k : ℕ, s = -(2 * (k : ℂ))
  · rw [(meromorphicOrderAt_Gammaℝ_eq_neg_one_iff s).mpr h]
  · have h0 : meromorphicOrderAt Gammaℝ s = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      exact h (Gammaℝ_eq_zero_iff.mp hz)
    rw [h0]
    exact WithTop.coe_le_coe.mpr (by norm_num)

/-- **Pole classification for `rhoRealEven`**: `rhoRealEven` has a pole at `s` iff it has a simple
pole at `s`, iff `s = -2k` for some `k : ℕ`. -/
theorem meromorphicOrderAt_rhoRealEven_lt_zero_iff (s : ℂ) :
    meromorphicOrderAt rhoRealEven s < 0 ↔ ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  rw [meromorphicOrderAt_rhoRealEven]
  constructor
  · intro hlt
    by_contra hno
    have hnot : ¬ ∃ k : ℕ, s = -(2 * (k : ℂ)) := by
      rintro ⟨k, hk⟩
      exact hno ⟨k, by push_cast; exact hk⟩
    have h1 : meromorphicOrderAt Gammaℝ s = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      exact hnot (Gammaℝ_eq_zero_iff.mp hz)
    rw [h1] at hlt
    exact not_zero_sub_lt_zero_of_nonpos (meromorphicOrderAt_Gammaℝ_nonpos (1 - s)) hlt
  · rintro ⟨k, rfl⟩
    have h1 : meromorphicOrderAt Gammaℝ (-((2 * k : ℕ) : ℂ)) = -1 :=
      (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr ⟨k, by push_cast; ring⟩
    have h2 : meromorphicOrderAt Gammaℝ (1 - -((2 * k : ℕ) : ℂ)) = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hz
      exact one_sub_ne_neg_two_mul_of_eq_neg_two_mul (k := k) (by push_cast; ring) n hn
    rw [h1, h2, sub_zero]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- `rhoRealEven` has a simple pole at `s` iff `s = -2k` for some `k : ℕ`. -/
theorem meromorphicOrderAt_rhoRealEven_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt rhoRealEven s = -1 ↔ ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  constructor
  · intro h
    exact (meromorphicOrderAt_rhoRealEven_lt_zero_iff s).mp (by rw [h]; decide)
  · rintro ⟨k, rfl⟩
    exact withTop_eq_neg_one_of_ge_neg_one_of_lt_zero
      (neg_one_le_meromorphicOrderAt_rhoRealEven _)
      ((meromorphicOrderAt_rhoRealEven_lt_zero_iff _).mpr ⟨k, rfl⟩)

/-- Every nonpositive even integer `-2k` is a simple pole of `rhoRealEven`. -/
theorem meromorphicOrderAt_rhoRealEven_neg_two_mul (k : ℕ) :
    meromorphicOrderAt rhoRealEven (-(2 * (k : ℂ))) = -1 :=
  (meromorphicOrderAt_rhoRealEven_eq_neg_one_iff _).mpr ⟨k, by push_cast; ring⟩

/-- Exact meromorphic order of `rhoRealOdd` at `s`. -/
theorem meromorphicOrderAt_rhoRealOdd (s : ℂ) :
    meromorphicOrderAt rhoRealOdd s =
      meromorphicOrderAt Gammaℝ (s + 1) - meromorphicOrderAt Gammaℝ (2 - s) := by
  have heq : rhoRealOdd =
      (fun _ : ℂ ↦ -I) * ((fun z : ℂ ↦ Gammaℝ (z + 1)) / (fun z : ℂ ↦ Gammaℝ (2 - z))) := rfl
  rw [heq]
  have h1 : MeromorphicAt (fun z : ℂ ↦ Gammaℝ (z + 1)) s :=
    (TauCeti.meromorphic_Gammaℝ (s + 1)).comp_analyticAt (f := Gammaℝ) (g := fun z ↦ z + 1)
      (analyticAt_id.add analyticAt_const)
  have h2 : MeromorphicAt (fun z : ℂ ↦ Gammaℝ (2 - z)) s :=
    (TauCeti.meromorphic_Gammaℝ (2 - s)).comp_analyticAt (f := Gammaℝ) (g := fun z ↦ 2 - z)
      (analyticAt_const.sub analyticAt_id)
  rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by simp), meromorphicOrderAt_div h1 h2]
  congr 1
  · exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1)
      (analyticAt_id.add analyticAt_const) (by simp)
  · exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gammaℝ) (g := fun z : ℂ ↦ 2 - z)
      (analyticAt_const.sub analyticAt_id) (by simp)

/-- `rhoRealOdd` has at most simple poles everywhere (`-1 ≤ meromorphicOrderAt rhoRealOdd s`). -/
theorem neg_one_le_meromorphicOrderAt_rhoRealOdd (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt rhoRealOdd s := by
  rw [meromorphicOrderAt_rhoRealOdd]
  refine neg_one_le_sub_of_ge_neg_one_of_nonpos ?_ (meromorphicOrderAt_Gammaℝ_nonpos (2 - s))
  by_cases h : ∃ k : ℕ, s + 1 = -(2 * (k : ℂ))
  · rw [(meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr h]
  · have h0 : meromorphicOrderAt Gammaℝ (s + 1) = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      exact h (Gammaℝ_eq_zero_iff.mp hz)
    rw [h0]
    exact WithTop.coe_le_coe.mpr (by norm_num)

/-- **Pole classification for `rhoRealOdd`**: `rhoRealOdd` has a pole at `s` iff it has a simple
pole at `s`, iff `s = -(2k + 1)` for some `k : ℕ`. -/
theorem meromorphicOrderAt_rhoRealOdd_lt_zero_iff (s : ℂ) :
    meromorphicOrderAt rhoRealOdd s < 0 ↔ ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  rw [meromorphicOrderAt_rhoRealOdd]
  constructor
  · intro hlt
    by_contra hno
    have hnot : ¬ ∃ k : ℕ, s + 1 = -(2 * (k : ℂ)) := by
      rintro ⟨k, hk⟩
      exact hno ⟨k, by
        have : s = -(2 * (k : ℂ)) - 1 := eq_sub_of_add_eq hk
        rw [this]
        push_cast
        ring⟩
    have h1 : meromorphicOrderAt Gammaℝ (s + 1) = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      exact hnot (Gammaℝ_eq_zero_iff.mp hz)
    rw [h1] at hlt
    exact not_zero_sub_lt_zero_of_nonpos (meromorphicOrderAt_Gammaℝ_nonpos (2 - s)) hlt
  · rintro ⟨k, rfl⟩
    have hs1 : -((2 * k + 1 : ℕ) : ℂ) + 1 = -(2 * (k : ℂ)) := by push_cast; ring
    have h1 : meromorphicOrderAt Gammaℝ (-((2 * k + 1 : ℕ) : ℂ) + 1) = -1 :=
      (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr ⟨k, hs1⟩
    have h2 : meromorphicOrderAt Gammaℝ (2 - -((2 * k + 1 : ℕ) : ℂ)) = 0 := by
      rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff]
      intro hz
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hz
      exact two_sub_ne_neg_two_mul_of_add_one_eq_neg_two_mul (k := k) hs1 n hn
    rw [h1, h2, sub_zero]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- `rhoRealOdd` has a simple pole at `s` iff `s = -(2k + 1)` for some `k : ℕ`. -/
theorem meromorphicOrderAt_rhoRealOdd_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt rhoRealOdd s = -1 ↔ ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  constructor
  · intro h
    exact (meromorphicOrderAt_rhoRealOdd_lt_zero_iff s).mp (by rw [h]; decide)
  · rintro ⟨k, rfl⟩
    exact withTop_eq_neg_one_of_ge_neg_one_of_lt_zero
      (neg_one_le_meromorphicOrderAt_rhoRealOdd _)
      ((meromorphicOrderAt_rhoRealOdd_lt_zero_iff _).mpr ⟨k, rfl⟩)

/-- Every negative odd integer `-(2k + 1)` is a simple pole of `rhoRealOdd`. -/
theorem meromorphicOrderAt_rhoRealOdd_neg_two_mul_add_one (k : ℕ) :
    meromorphicOrderAt rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) = -1 :=
  (meromorphicOrderAt_rhoRealOdd_eq_neg_one_iff _).mpr ⟨k, rfl⟩

/-- Exact meromorphic order of `rhoComplex r` at `s`. -/
theorem meromorphicOrderAt_rhoComplex (r : ℤ) (s : ℂ) :
    meromorphicOrderAt (rhoComplex r) s =
      meromorphicOrderAt Gamma (s + (r.natAbs : ℂ) / 2) -
        meromorphicOrderAt Gamma ((1 - s) + (r.natAbs : ℂ) / 2) := by
  have heq : rhoComplex r = (fun _ : ℂ ↦ (-I) ^ r.natAbs) *
      ((fun z : ℂ ↦ Gammaℂ (z + (r.natAbs : ℂ) / 2)) /
        (fun z : ℂ ↦ Gammaℂ ((1 - z) + (r.natAbs : ℂ) / 2))) :=
    funext (rhoComplex_eq_Gammaℂ_div r)
  rw [heq]
  have h1 : MeromorphicAt (fun z : ℂ ↦ Gammaℂ (z + (r.natAbs : ℂ) / 2)) s :=
    (TauCeti.meromorphic_Gammaℂ _).comp_analyticAt (f := Gammaℂ)
      (g := fun z ↦ z + (r.natAbs : ℂ) / 2) (analyticAt_id.add analyticAt_const)
  have h2 : MeromorphicAt (fun z : ℂ ↦ Gammaℂ ((1 - z) + (r.natAbs : ℂ) / 2)) s :=
    (TauCeti.meromorphic_Gammaℂ _).comp_analyticAt (f := Gammaℂ)
      (g := fun z ↦ (1 - z) + (r.natAbs : ℂ) / 2)
      ((analyticAt_const.sub analyticAt_id).add analyticAt_const)
  rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const (pow_ne_zero _ (by simp)),
    meromorphicOrderAt_div h1 h2]
  have hc1 : meromorphicOrderAt (fun z : ℂ ↦ Gammaℂ (z + (r.natAbs : ℂ) / 2)) s =
      meromorphicOrderAt Gammaℂ (s + (r.natAbs : ℂ) / 2) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gammaℂ) (g := fun z ↦ z + (r.natAbs : ℂ) / 2)
      (analyticAt_id.add analyticAt_const) (by simp)
  have hc2 : meromorphicOrderAt (fun z : ℂ ↦ Gammaℂ ((1 - z) + (r.natAbs : ℂ) / 2)) s =
      meromorphicOrderAt Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gammaℂ)
      (g := fun z ↦ (1 - z) + (r.natAbs : ℂ) / 2)
      ((analyticAt_const.sub analyticAt_id).add analyticAt_const) (by simp)
  rw [hc1, hc2, meromorphicOrderAt_Gammaℂ, meromorphicOrderAt_Gammaℂ]

/-- `rhoComplex r` has at most simple poles everywhere
(`-1 ≤ meromorphicOrderAt (rhoComplex r) s`). -/
theorem neg_one_le_meromorphicOrderAt_rhoComplex (r : ℤ) (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (rhoComplex r) s := by
  rw [meromorphicOrderAt_rhoComplex]
  refine neg_one_le_sub_of_ge_neg_one_of_nonpos ?_ (meromorphicOrderAt_Gamma_nonpos _)
  by_cases h : ∃ m : ℕ, s + (r.natAbs : ℂ) / 2 = -(m : ℂ)
  · rw [(meromorphicOrderAt_Gamma_eq_neg_one_iff _).mpr h]
  · have h0 : meromorphicOrderAt Gamma (s + (r.natAbs : ℂ) / 2) = 0 := by
      rw [meromorphicOrderAt_Gamma_eq_zero_iff]
      exact Gamma_ne_zero fun m hm ↦ h ⟨m, hm⟩
    rw [h0]
    exact WithTop.coe_le_coe.mpr (by norm_num)

/-- **Pole classification for `rhoComplex r`**: `rhoComplex r` has a pole at `s` iff it has a simple
pole at `s`, iff `s = -|r|/2 - m` for some `m : ℕ`. -/
theorem meromorphicOrderAt_rhoComplex_lt_zero_iff (r : ℤ) (s : ℂ) :
    meromorphicOrderAt (rhoComplex r) s < 0 ↔ ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  rw [meromorphicOrderAt_rhoComplex]
  constructor
  · intro hlt
    by_contra hno
    have hnot : ¬ ∃ m : ℕ, s + (r.natAbs : ℂ) / 2 = -(m : ℂ) := by
      rintro ⟨m, hm⟩
      exact hno ⟨m, by linear_combination hm⟩
    have h1 : meromorphicOrderAt Gamma (s + (r.natAbs : ℂ) / 2) = 0 := by
      rw [meromorphicOrderAt_Gamma_eq_zero_iff]
      exact Gamma_ne_zero fun m hm ↦ hnot ⟨m, hm⟩
    rw [h1] at hlt
    exact not_zero_sub_lt_zero_of_nonpos (meromorphicOrderAt_Gamma_nonpos _) hlt
  · rintro ⟨m, rfl⟩
    have hs1 : (-(r.natAbs : ℂ) / 2 - (m : ℂ)) + (r.natAbs : ℂ) / 2 = -(m : ℂ) := by ring
    have h1 : meromorphicOrderAt Gamma
        ((-(r.natAbs : ℂ) / 2 - (m : ℂ)) + (r.natAbs : ℂ) / 2) = -1 :=
      (meromorphicOrderAt_Gamma_eq_neg_one_iff _).mpr ⟨m, hs1⟩
    have h2 : meromorphicOrderAt Gamma
        ((1 - (-(r.natAbs : ℂ) / 2 - (m : ℂ))) + (r.natAbs : ℂ) / 2) = 0 := by
      rw [meromorphicOrderAt_Gamma_eq_zero_iff]
      exact Gamma_ne_zero fun n hn ↦
        one_sub_add_half_ne_neg_nat_of_add_half_eq_neg_nat (r := r) (m := m) hs1 n hn
    rw [h1, h2, sub_zero]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- `rhoComplex r` has a simple pole at `s` iff `s = -|r|/2 - m` for some `m : ℕ`. -/
theorem meromorphicOrderAt_rhoComplex_eq_neg_one_iff (r : ℤ) (s : ℂ) :
    meromorphicOrderAt (rhoComplex r) s = -1 ↔ ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  constructor
  · intro h
    exact (meromorphicOrderAt_rhoComplex_lt_zero_iff r s).mp (by rw [h]; decide)
  · rintro ⟨m, rfl⟩
    exact withTop_eq_neg_one_of_ge_neg_one_of_lt_zero
      (neg_one_le_meromorphicOrderAt_rhoComplex r _)
      ((meromorphicOrderAt_rhoComplex_lt_zero_iff r _).mpr ⟨m, rfl⟩)

/-- `rhoComplex r` has a simple pole at `s = -(|r|/2 + m)` for every `m : ℕ`. -/
theorem meromorphicOrderAt_rhoComplex_pole (r : ℤ) (m : ℕ) :
    meromorphicOrderAt (rhoComplex r) (-((r.natAbs : ℂ) / 2 + m)) = -1 :=
  (meromorphicOrderAt_rhoComplex_eq_neg_one_iff r _).mpr ⟨m, by ring⟩

/-! ### Exact Closed-Form Residues of Archimedean $\rho$-Factors -/

/-- Helper: `(π : ℂ) ^ (1 / 2 : ℂ) = √π`. -/
private lemma pi_cpow_one_half : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow Real.pi_pos.le,
    ← Real.sqrt_eq_rpow]

/-- Exact residue of `rhoRealEven` at `s = -2k`:
`Res_{s = -2k} rhoRealEven s = 2^(2k + 1) * π^(2k) * (-1)^k / (2k)!`. -/
theorem residue_rhoRealEven_neg_two_mul (k : ℕ) :
    residue rhoRealEven (-((2 * k : ℕ) : ℂ)) =
      (2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k / ((2 * k).factorial : ℂ) := by
  set s₀ : ℂ := -((2 * k : ℕ) : ℂ)
  have hG_lim : Tendsto (fun s : ℂ ↦ (s - s₀) * Gamma (s / 2)) (𝓝[≠] s₀)
      (𝓝 (2 * ((-1 : ℂ) ^ k / (k.factorial : ℂ)))) := by
    have hcomp : Tendsto (fun s : ℂ ↦ (s / 2 - (-(k : ℂ))) * Gamma (s / 2)) (𝓝[≠] s₀)
        (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
      refine (tendsto_add_nat_mul_Gamma k).comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hval : s₀ / 2 = -(k : ℂ) := by simp [s₀]; ring
        rw [← hval]
        exact ((continuous_id.div_const (2 : ℂ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro heq
        have heq' : s / 2 = -(k : ℂ) := heq
        apply hs
        change s = s₀
        have hs0 : s₀ = -(2 * (k : ℂ)) := by simp [s₀]
        rw [hs0]
        linear_combination 2 * heq'
    refine (hcomp.const_mul (2 : ℂ)).congr fun s ↦ ?_
    have hs0 : s₀ = -(2 * (k : ℂ)) := by simp [s₀]
    rw [hs0]
    ring
  have hpre_cont : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (1 / 2 - s) * (Gamma ((1 - s) / 2))⁻¹)
      s₀ := by
    have hpow : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (1 / 2 - s)) s₀ :=
      (continuousAt_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero)).comp
        (continuousAt_const.sub continuousAt_id)
    have hinv : ContinuousAt (fun s : ℂ ↦ (Gamma ((1 - s) / 2))⁻¹) s₀ :=
      (differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.sub continuous_id).div_const 2)).continuousAt
    exact hpow.mul hinv
  have hlim : Tendsto (fun s : ℂ ↦ (s - s₀) * rhoRealEven s) (𝓝[≠] s₀)
      (𝓝 (((Real.pi : ℂ) ^ (1 / 2 - s₀) * (Gamma ((1 - s₀) / 2))⁻¹) *
        (2 * ((-1 : ℂ) ^ k / (k.factorial : ℂ))))) := by
    refine ((hpre_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hG_lim).congr fun s ↦ ?_
    rw [rhoRealEven_def, Gammaℝ_def, Gammaℝ_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow : (Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) =
        (Real.pi : ℂ) ^ (1 / 2 - s) := by
      rw [← cpow_sub _ _ hpi]
      congr 1
      ring
    calc
      (Real.pi : ℂ) ^ (1 / 2 - s) * (Gamma ((1 - s) / 2))⁻¹ * ((s - s₀) * Gamma (s / 2))
        = (s - s₀) * (((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)) *
            (Gamma (s / 2) / Gamma ((1 - s) / 2))) := by
              rw [hpow, div_eq_mul_inv]
              ring
      _ = (s - s₀) * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) /
            ((Real.pi : ℂ) ^ (-(1 - s) / 2) * Gamma ((1 - s) / 2))) := by
              ring
  rw [residue_eq_of_tendsto_sub_mul (meromorphic_rhoRealEven s₀) hlim]
  have hpi_pow : (Real.pi : ℂ) ^ (1 / 2 - s₀) =
      (Real.sqrt Real.pi : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
    have hexp : 1 / 2 - s₀ = (1 / 2 : ℂ) + ((2 * k : ℕ) : ℂ) := by simp [s₀]
    rw [hexp, cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), cpow_natCast, pi_cpow_one_half]
  have hG_half : Gamma ((1 - s₀) / 2) =
      (((2 * k).factorial : ℂ) / ((4 : ℂ) ^ k * (k.factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
    have harg : (1 - s₀) / 2 = (k : ℂ) + 1 / 2 := by simp [s₀]; ring
    rw [harg, Gamma_nat_add_half k]
  rw [hpi_pow, hG_half]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hfk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2k_ne : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4k : (4 : ℂ) ^ k = (2 : ℂ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rw [h4k, pow_succ]
  field_simp [hsqrt_ne, hfk_ne, hf2k_ne]

/-- **Residue of `rhoRealEven` at `-m` for even `m ∈ 2ℕ`**:
`Res_{s = -m} ρ_ℝ(|·|^s) = 2^(m + 1) * π^m * (-1)^(m/2) / m!`. -/
theorem residue_rhoRealEven_neg_even {m : ℕ} (hm : Even m) :
    residue rhoRealEven (-(m : ℂ)) =
      (2 : ℂ) ^ (m + 1) * (Real.pi : ℂ) ^ m * (-1 : ℂ) ^ (m / 2) / (m.factorial : ℂ) := by
  obtain ⟨k, rfl⟩ := hm
  rw [show k + k = 2 * k by omega, Nat.mul_div_right k two_pos]
  exact residue_rhoRealEven_neg_two_mul k

/-- Exact residue of `rhoRealOdd` at `s = -(2k + 1)`:
`Res_{s = -(2k + 1)} rhoRealOdd s = -i * 2^(2k + 2) * π^(2k + 1) * (-1)^k / (2k + 1)!`. -/
theorem residue_rhoRealOdd_neg_two_mul_sub_one (k : ℕ) :
    residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) =
      -I * ((2 : ℂ) ^ (2 * k + 2) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k /
        ((2 * k + 1).factorial : ℂ)) := by
  set s₀ : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hG_lim : Tendsto (fun s : ℂ ↦ (s - s₀) * Gamma ((s + 1) / 2)) (𝓝[≠] s₀)
      (𝓝 (2 * ((-1 : ℂ) ^ k / (k.factorial : ℂ)))) := by
    have hcomp : Tendsto (fun s : ℂ ↦ ((s + 1) / 2 - (-(k : ℂ))) * Gamma ((s + 1) / 2)) (𝓝[≠] s₀)
        (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
      refine (tendsto_add_nat_mul_Gamma k).comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hval : (s₀ + 1) / 2 = -(k : ℂ) := by simp [s₀]; ring
        rw [← hval]
        have hcont : ContinuousAt (fun s : ℂ ↦ (s + 1) / 2) s₀ := by fun_prop
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro heq
        have heq' : (s + 1) / 2 = -(k : ℂ) := heq
        apply hs
        change s = s₀
        have hs0 : s₀ = -(2 * (k : ℂ)) - 1 := by simp [s₀]; ring
        rw [hs0]
        linear_combination 2 * heq'
    refine (hcomp.const_mul (2 : ℂ)).congr fun s ↦ ?_
    have hs0 : s₀ = -(2 * (k : ℂ)) - 1 := by simp [s₀]; ring
    rw [hs0]
    ring
  have hpre_cont : ContinuousAt
      (fun s : ℂ ↦ -I * ((Real.pi : ℂ) ^ (1 / 2 - s) * (Gamma ((2 - s) / 2))⁻¹)) s₀ := by
    have hpow : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (1 / 2 - s)) s₀ :=
      (continuousAt_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero)).comp
        (continuousAt_const.sub continuousAt_id)
    have hinv : ContinuousAt (fun s : ℂ ↦ (Gamma ((2 - s) / 2))⁻¹) s₀ :=
      (differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.sub continuous_id).div_const 2)).continuousAt
    exact continuousAt_const.mul (hpow.mul hinv)
  have hlim : Tendsto (fun s : ℂ ↦ (s - s₀) * rhoRealOdd s) (𝓝[≠] s₀)
      (𝓝 ((-I * ((Real.pi : ℂ) ^ (1 / 2 - s₀) * (Gamma ((2 - s₀) / 2))⁻¹)) *
        (2 * ((-1 : ℂ) ^ k / (k.factorial : ℂ))))) := by
    refine ((hpre_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hG_lim).congr fun s ↦ ?_
    rw [rhoRealOdd_def, Gammaℝ_def, Gammaℝ_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow : (Real.pi : ℂ) ^ (-(s + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - s) / 2) =
        (Real.pi : ℂ) ^ (1 / 2 - s) := by
      rw [← cpow_sub _ _ hpi]
      congr 1
      ring
    calc
      -I * ((Real.pi : ℂ) ^ (1 / 2 - s) * (Gamma ((2 - s) / 2))⁻¹) *
          ((s - s₀) * Gamma ((s + 1) / 2))
        = (s - s₀) * (-I * (((Real.pi : ℂ) ^ (-(s + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - s) / 2)) *
            (Gamma ((s + 1) / 2) / Gamma ((2 - s) / 2)))) := by
              rw [hpow, div_eq_mul_inv]
              ring
      _ = (s - s₀) * (-I * ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Gamma ((s + 1) / 2) /
            ((Real.pi : ℂ) ^ (-(2 - s) / 2) * Gamma ((2 - s) / 2)))) := by
              ring
  rw [residue_eq_of_tendsto_sub_mul (meromorphic_rhoRealOdd s₀) hlim]
  have hpi_pow : (Real.pi : ℂ) ^ (1 / 2 - s₀) =
      (Real.sqrt Real.pi : ℂ) * (Real.pi : ℂ) ^ (2 * k + 1) := by
    have hexp : 1 / 2 - s₀ = (1 / 2 : ℂ) + ((2 * k + 1 : ℕ) : ℂ) := by simp [s₀]; ring
    rw [hexp, cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), cpow_natCast, pi_cpow_one_half]
  have hG_half : Gamma ((2 - s₀) / 2) =
      (((2 * k + 2).factorial : ℂ) / ((4 : ℂ) ^ (k + 1) * ((k + 1).factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
    have harg : (2 - s₀) / 2 = (k : ℂ) + 3 / 2 := by simp [s₀]; ring
    rw [harg, Gamma_nat_add_three_halves k]
  rw [hpi_pow, hG_half]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hfk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2k1_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2k2 : ((2 * k + 2).factorial : ℂ) =
      (2 * ((k : ℂ) + 1)) * ((2 * k + 1).factorial : ℂ) := by
    have hnat : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1).factorial :=
      Nat.factorial_succ (2 * k + 1)
    have hcast : ((2 * k + 2).factorial : ℂ) =
        ((2 * k + 2 : ℕ) : ℂ) * ((2 * k + 1).factorial : ℂ) := by
      exact_mod_cast hnat
    rw [hcast]
    push_cast
    ring
  have hfk1 : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h4k1 : (4 : ℂ) ^ (k + 1) = (2 : ℂ) ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
    norm_num
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hf2k2, hfk1, h4k1]
  field_simp [hsqrt_ne, hfk_ne, hf2k1_ne, hk1_ne]

/-- **Residue of `rhoRealOdd` at `-(m + 1)` for even `m ∈ 2ℕ`** (Tate convention):
`Res_{s = -(m+1)} ρ_ℝ(sgn|·|^s) = -i * 2^(m + 2) * π^(m + 1) * (-1)^(m/2) / (m + 1)!`. -/
theorem residue_rhoRealOdd_neg_even_add_one {m : ℕ} (hm : Even m) :
    residue rhoRealOdd (-((m + 1 : ℕ) : ℂ)) =
      -I * ((2 : ℂ) ^ (m + 2) * (Real.pi : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m / 2) /
        ((m + 1).factorial : ℂ)) := by
  obtain ⟨k, rfl⟩ := hm
  rw [show k + k = 2 * k by omega, Nat.mul_div_right k two_pos]
  exact residue_rhoRealOdd_neg_two_mul_sub_one k

/-- **Residue of `rhoRealOddFourier` at `-(m + 1)` for even `m ∈ 2ℕ`** (Mathlib `𝓕` convention):
`Res_{s = -(m+1)} ρ_ℝ^𝓕(sgn|·|^s) = i * 2^(m + 2) * π^(m + 1) * (-1)^(m/2) / (m + 1)!`. -/
theorem residue_rhoRealOddFourier_neg_even_add_one {m : ℕ} (hm : Even m) :
    residue rhoRealOddFourier (-((m + 1 : ℕ) : ℂ)) =
      I * ((2 : ℂ) ^ (m + 2) * (Real.pi : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m / 2) /
        ((m + 1).factorial : ℂ)) := by
  have heq : rhoRealOddFourier = fun z ↦ (-1 : ℂ) * rhoRealOdd z := by
    ext z
    simp [rhoRealOddFourier_eq_neg_rhoRealOdd]
  rw [heq, residue_const_mul, residue_rhoRealOdd_neg_even_add_one hm]
  ring

/-- Exact residue of `rhoComplex r` at `s = -|r|/2 - m`:
`Res_{s = -|r|/2 - m} rhoComplex r s =
(-i)^|r| * (2π)^(1 + |r| + 2m) * (-1)^m / (Gamma(1 + |r| + m) * m!)`. -/
theorem residue_rhoComplex_neg_half_abs_sub (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) *
        ((-1 : ℂ) ^ m / (Gamma ((1 + r.natAbs + m : ℕ) : ℂ) * (m.factorial : ℂ))) := by
  set s₀ : ℂ := -(r.natAbs : ℂ) / 2 - (m : ℂ)
  have hG_lim : Tendsto (fun s : ℂ ↦ (s - s₀) * Gamma (s + (r.natAbs : ℂ) / 2)) (𝓝[≠] s₀)
      (𝓝 ((-1 : ℂ) ^ m / (m.factorial : ℂ))) := by
    have hcomp : Tendsto
        (fun s : ℂ ↦ ((s + (r.natAbs : ℂ) / 2) - (-(m : ℂ))) * Gamma (s + (r.natAbs : ℂ) / 2))
        (𝓝[≠] s₀) (𝓝 ((-1 : ℂ) ^ m / (m.factorial : ℂ))) := by
      refine (tendsto_add_nat_mul_Gamma m).comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hval : s₀ + (r.natAbs : ℂ) / 2 = -(m : ℂ) := by
          change (-(r.natAbs : ℂ) / 2 - (m : ℂ)) + (r.natAbs : ℂ) / 2 = -(m : ℂ)
          ring
        rw [← hval]
        exact ((continuous_id.add continuous_const).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro heq
        have heq' : s + (r.natAbs : ℂ) / 2 = -(m : ℂ) := heq
        apply hs
        change s = -(r.natAbs : ℂ) / 2 - (m : ℂ)
        linear_combination heq'
    refine hcomp.congr fun s ↦ ?_
    congr 1
    change (s + (r.natAbs : ℂ) / 2) - (-(m : ℂ)) = s - (-(r.natAbs : ℂ) / 2 - (m : ℂ))
    ring
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpre_cont : ContinuousAt
      (fun s : ℂ ↦ (-I) ^ r.natAbs * ((2 * Real.pi : ℂ) ^ (1 - 2 * s) *
        (Gamma ((1 - s) + (r.natAbs : ℂ) / 2))⁻¹)) s₀ := by
    have hpow : ContinuousAt (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ (1 - 2 * s)) s₀ :=
      (continuousAt_const_cpow h2pi_ne).comp
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    have hinv : ContinuousAt (fun s : ℂ ↦ (Gamma ((1 - s) + (r.natAbs : ℂ) / 2))⁻¹) s₀ :=
      (differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.sub continuous_id).add continuous_const)).continuousAt
    exact continuousAt_const.mul (hpow.mul hinv)
  have hlim : Tendsto (fun s : ℂ ↦ (s - s₀) * rhoComplex r s) (𝓝[≠] s₀)
      (𝓝 (((-I) ^ r.natAbs * ((2 * Real.pi : ℂ) ^ (1 - 2 * s₀) *
        (Gamma ((1 - s₀) + (r.natAbs : ℂ) / 2))⁻¹)) *
        ((-1 : ℂ) ^ m / (m.factorial : ℂ)))) := by
    refine ((hpre_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hG_lim).congr fun s ↦ ?_
    rw [rhoComplex_def]
    have hpow : (2 * Real.pi : ℂ) ^ (1 - s) / (2 * Real.pi : ℂ) ^ s =
        (2 * Real.pi : ℂ) ^ (1 - 2 * s) := by
      rw [← cpow_sub _ _ h2pi_ne]
      congr 1
      ring
    calc
      (-I) ^ r.natAbs * ((2 * Real.pi : ℂ) ^ (1 - 2 * s) *
          (Gamma ((1 - s) + (r.natAbs : ℂ) / 2))⁻¹) *
          ((s - s₀) * Gamma (s + (r.natAbs : ℂ) / 2))
        = (s - s₀) * ((-I) ^ r.natAbs *
            (((2 * Real.pi : ℂ) ^ (1 - s) / (2 * Real.pi : ℂ) ^ s) *
              (Gamma (s + (r.natAbs : ℂ) / 2) / Gamma ((1 - s) + (r.natAbs : ℂ) / 2)))) := by
                rw [hpow, div_eq_mul_inv]
                ring
      _ = (s - s₀) * ((-I) ^ r.natAbs *
            (((2 * Real.pi : ℂ) ^ (1 - s) * Gamma (s + (r.natAbs : ℂ) / 2)) /
              ((2 * Real.pi : ℂ) ^ s * Gamma ((1 - s) + (r.natAbs : ℂ) / 2)))) := by
                ring
  rw [residue_eq_of_tendsto_sub_mul (meromorphic_rhoComplex r s₀) hlim]
  have hexp : 1 - 2 * s₀ = ((1 + r.natAbs + 2 * m : ℕ) : ℂ) := by
    simp only [s₀, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have harg : (1 - s₀) + (r.natAbs : ℂ) / 2 = ((1 + r.natAbs + m : ℕ) : ℂ) := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    ring
  rw [hexp, cpow_natCast, harg]
  ring

/-- Alternative factorial form of `residue_rhoComplex_neg_half_abs_sub`, using
`Gamma (1 + |r| + m) = (|r| + m)!`. -/
theorem residue_rhoComplex_neg_half_abs_sub_factorial (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) *
        ((-1 : ℂ) ^ m / (((r.natAbs + m).factorial : ℂ) * (m.factorial : ℂ))) := by
  rw [residue_rhoComplex_neg_half_abs_sub]
  have hG : Gamma ((1 + r.natAbs + m : ℕ) : ℂ) = ((r.natAbs + m).factorial : ℂ) := by
    have hcast : ((1 + r.natAbs + m : ℕ) : ℂ) = ((r.natAbs + m : ℕ) : ℂ) + 1 := by
      push_cast
      ring
    rw [hcast, Complex.Gamma_nat_eq_factorial (r.natAbs + m)]
  rw [hG]

/-- **Residue of `rhoComplex r` at `s = -(|r|/2 + m)`** (Tate convention):
`Res ρ_ℂ(c_{r, s}) = (-i)^|r| * (2π)^(1 + |r| + 2m) * (-1)^m / (Γ(1 + |r| + m) * m!)`. -/
theorem residue_rhoComplex (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-((r.natAbs : ℂ) / 2 + m)) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) * (-1 : ℂ) ^ m /
        (Gamma (1 + (r.natAbs : ℂ) + m) * (m.factorial : ℂ)) := by
  rw [show -((r.natAbs : ℂ) / 2 + m) = -(r.natAbs : ℂ) / 2 - (m : ℂ) by ring,
    residue_rhoComplex_neg_half_abs_sub,
    show ((1 + r.natAbs + m : ℕ) : ℂ) = 1 + (r.natAbs : ℂ) + m by push_cast; ring]
  ring

/-- Factorial form of `residue_rhoComplex`: replacing `Γ(1 + |r| + m)` with `(|r| + m)!`. -/
theorem residue_rhoComplex_eq_factorial (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-((r.natAbs : ℂ) / 2 + m)) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) * (-1 : ℂ) ^ m /
        (((r.natAbs + m).factorial : ℂ) * (m.factorial : ℂ)) := by
  rw [show -((r.natAbs : ℂ) / 2 + m) = -(r.natAbs : ℂ) / 2 - (m : ℂ) by ring,
    residue_rhoComplex_neg_half_abs_sub_factorial]
  ring

/-- **Residue of `rhoComplexFourier r` at `s = -(|r|/2 + m)`** ($e^{-2\pi i \mathrm{Tr}}$
convention):
`Res ρ_ℂ^𝓕(c_{r, s}) = i^|r| * (2π)^(1 + |r| + 2m) * (-1)^m / (Γ(1 + |r| + m) * m!)`. -/
theorem residue_rhoComplexFourier (r : ℤ) (m : ℕ) :
    residue (rhoComplexFourier r) (-((r.natAbs : ℂ) / 2 + m)) =
      I ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) * (-1 : ℂ) ^ m /
        (Gamma (1 + (r.natAbs : ℂ) + m) * (m.factorial : ℂ)) := by
  have heq : rhoComplexFourier r = fun z ↦ (-1 : ℂ) ^ r.natAbs * rhoComplex r z :=
    funext (rhoComplexFourier_eq_neg_one_pow_mul_rhoComplex r)
  rw [heq, residue_const_mul, residue_rhoComplex r m]
  have hI : (-1 : ℂ) ^ r.natAbs * (-I) ^ r.natAbs = I ^ r.natAbs := by
    rw [← mul_pow]
    simp
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, hI]

/-- Every residue of `rhoRealEven` at a pole `s = -2k` is nonzero. -/
theorem residue_rhoRealEven_ne_zero (k : ℕ) :
    residue rhoRealEven (-((2 * k : ℕ) : ℂ)) ≠ 0 := by
  rw [residue_rhoRealEven_neg_two_mul]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Every residue of `rhoRealOdd` at a pole `s = -(2k + 1)` is nonzero. -/
theorem residue_rhoRealOdd_ne_zero (k : ℕ) :
    residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := by
  rw [residue_rhoRealOdd_neg_two_mul_sub_one]
  exact mul_ne_zero (by simp) <| div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Every residue of `rhoComplex r` at a pole `s = -|r|/2 - m` is nonzero. -/
theorem residue_rhoComplex_ne_zero (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) ≠ 0 := by
  rw [residue_rhoComplex_neg_half_abs_sub_factorial]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by simp))
      (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))
    (div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-! ### Fourier Cancellation Ratios for Derivative Residue Formulas -/

/-- Helper: `(-(2πi))^(2k) = 2^(2k) * π^(2k) * (-1)^k`. -/
private lemma neg_two_pi_I_pow_two_mul (k : ℕ) :
    (-(2 * Real.pi * I)) ^ (2 * k) =
      (2 : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k := by
  have hsq : (-(2 * Real.pi * I)) ^ 2 = (2 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 * (-1 : ℂ) := by
    ring_nf
    simp [I_sq]
  rw [pow_mul, hsq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]

/-- Fourier-moment cancellation for even real poles:
`residue rhoRealEven (-2k) = (2 / (2k)!) * (-2πi)^(2k)`. -/
theorem residue_rhoRealEven_eq_fourier_factor (k : ℕ) :
    residue rhoRealEven (-((2 * k : ℕ) : ℂ)) =
      (2 / ((2 * k).factorial : ℂ)) * (-(2 * Real.pi * I)) ^ (2 * k) := by
  rw [residue_rhoRealEven_neg_two_mul, neg_two_pi_I_pow_two_mul, pow_succ]
  ring

/-- Fourier-moment cancellation for odd real poles:
`residue rhoRealOdd (-(2k + 1)) = (2 / (2k + 1)!) * (-2πi)^(2k + 1)`. -/
theorem residue_rhoRealOdd_eq_fourier_factor (k : ℕ) :
    residue rhoRealOdd (-((2 * k + 1 : ℕ) : ℂ)) =
      (2 / ((2 * k + 1).factorial : ℂ)) * (-(2 * Real.pi * I)) ^ (2 * k + 1) := by
  rw [residue_rhoRealOdd_neg_two_mul_sub_one, pow_succ (-(2 * Real.pi * I)),
    neg_two_pi_I_pow_two_mul, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ (2 : ℂ),
    pow_succ (2 : ℂ), pow_succ (Real.pi : ℂ)]
  ring

/-- Fourier-moment cancellation for complex poles:
`residue (rhoComplex r) (-|r|/2 - m) = (2π / (m! * (m + |r|)!)) * (-2πi)^(2m + |r|)`. -/
theorem residue_rhoComplex_eq_fourier_factor (r : ℤ) (m : ℕ) :
    residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      ((2 * Real.pi : ℂ) / ((m.factorial : ℂ) * ((m + r.natAbs).factorial : ℂ))) *
        (-(2 * Real.pi * I)) ^ (2 * m + r.natAbs) := by
  rw [residue_rhoComplex_neg_half_abs_sub_factorial]
  have hpow : (-(2 * Real.pi * I)) ^ (2 * m + r.natAbs) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (r.natAbs + 2 * m) * (-1 : ℂ) ^ m := by
    rw [pow_add, neg_two_pi_I_pow_two_mul,
      show -(2 * Real.pi * I) = (-I) * (2 * Real.pi : ℂ) by ring, mul_pow,
      pow_add (2 * Real.pi : ℂ), mul_pow (2 : ℂ) (Real.pi : ℂ)]
    ring
  rw [hpow, show 1 + r.natAbs + 2 * m = (r.natAbs + 2 * m) + 1 by omega, pow_succ,
    add_comm r.natAbs m]
  ring

end PaperLib.IdelicZeta
