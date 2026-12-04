module

public import PaperLib.Dynamics.Surface.PseudoAnosovIndex

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# General `p`-Prong Orientation-Preserving Affine Saddles, Semigroup Law, and Fixed-Point Indices

This module constructs the global branch-cut-free orientation-preserving `p`-prong affine saddle
normal forms `Dynamics.prongSaddlePos p lam j : ℂ → ℂ` for arbitrary prong counts `p` (covering both
even and odd prong multiplicities `p ≥ 2`, such as `3`-prong singularities of quadratic
differentials), establishes their exact composition and iterate semigroup laws, proves compatibility
with the `(2k + 2)`-prong normal form `Dynamics.affineSaddlePos`, and computes their boundary circle
mapping degrees and intrinsic Poincaré–Hopf fixed-point indices.

## Mathematical overview

At a singularity with `p ≥ 2` prongs (cone angle `p * π`), the half-angle chart `ζ = z ^ (p / 2)` is
double-valued when `p` is odd, whereas `w = (z / ‖z‖) ^ p = e^{i p θ}` is globally single-valued on
`ℂ \ {0}` and determines the half-angle trigonometric invariants via
`(1 + w.re) / 2 = cos²(p θ / 2)`, `(1 - w.re) / 2 = sin²(p θ / 2)`, and
`w.im / 2 = sin(p θ / 2) cos(p θ / 2)`. Defining `Dynamics.prongSaddlePos p lam j z` in terms of
`u = z / ‖z‖` and `w = u ^ p` yields a globally continuous homeomorphism-type model on `ℂ` for all
`1 ≤ p` and `0 < lam` satisfying:
* **Compatibility with even-prong models**:
  `prongSaddlePos (2 * (k + 1)) lam (2 * j) z = affineSaddlePos k lam j z`;
* **Exact composition and iteration**:
  `prongSaddlePos p lam₂ j₂ (prongSaddlePos p lam₁ j₁ z) =`
  `prongSaddlePos p (lam₁ * lam₂) (j₁ + j₂) z`, hence
  `(prongSaddlePos p lam j)^[m] = prongSaddlePos p (lam ^ m) ((m : ℤ) * j)` and
  `(affineSaddlePos k lam j)^[m] = affineSaddlePos k (lam ^ m) ((m : ℤ) * j)`;
* **Exact Poincaré–Hopf fixed-point indices (`2 ≤ p`, `1 < lam`)**:
  `1 - (p : ℤ)` when `(p : ℤ) ∣ j` (all `p` prongs fixed) and `1` when `¬ (p : ℤ) ∣ j` (nontrivial
  prong rotation), witnessed concretely at the odd prong count `p = 3` (`-2` vs `1`).

## Main declarations

- `Dynamics.prongSaddlePos`, `Dynamics.prongSaddlePos_def`, `Dynamics.prongSaddlePos_zero`:
  branch-cut-free `p`-prong orientation-preserving affine saddle normal form on `ℂ`.
- `Dynamics.prongSaddlePos_two_mul_succ`: exact specialization to `Dynamics.affineSaddlePos` at even
  prong count `2 * (k + 1)` and even prong shift `2 * j`.
- `Dynamics.continuous_prongSaddlePos`, `Dynamics.prongSaddlePos_one_zero`,
  `Dynamics.prongSaddlePos_comp_apply`, `Dynamics.prongSaddlePos_iterate`,
  `Dynamics.affineSaddlePos_iterate`: continuity, identity at `(1, 0)`, composition semigroup law,
  and exact `m`-fold iterate formulas.
- `Dynamics.prongSaddlePos_pow`, `Dynamics.prongSaddlePos_eq_self_iff`: `p`-th power identity and
  uniqueness of the fixed point `0` for `1 < lam`.
- `Dynamics.circleDegree_prongSaddlePos_zero_rot`,
  `Dynamics.vectorFieldIndex_prongSaddlePos_zero_rot`,
  `Dynamics.circleDegree_prongSaddlePos_nonzero_rot`,
  `Dynamics.vectorFieldIndex_prongSaddlePos_nonzero_rot`,
  `Dynamics.vectorFieldIndex_threeProngSaddle_zero_rot`,
  `Dynamics.vectorFieldIndex_threeProngSaddle_one_rot`: boundary circle mapping degrees, intrinsic
  Poincaré–Hopf fixed-point indices for all `2 ≤ p`, and concrete `3`-prong witnesses.
-/

@[expose] public section

open Real PaperLib.PoincareHopf
open scoped Manifold

namespace Dynamics

section ProngSaddleDefs

/-- Orientation-preserving `p`-prong affine saddle normal form on `ℂ` with stretch parameter
`lam : ℝ` and prong rotation index `j : ℤ` (rotating prongs by `2π j / p`). Defined globally without
square-root or argument branch cuts via `u = z / ‖z‖` and `w = u ^ p`, covering both even and odd
prong counts `p ≥ 2`. -/
noncomputable def prongSaddlePos (p : ℕ) (lam : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else
    let u : ℂ := z / (‖z‖ : ℂ)
    let w : ℂ := u ^ p
    let A : ℝ := lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)
    let B : ℝ := (lam⁻¹ - lam) * (w.im / 2)
    let rad : ℝ :=
      (lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)) ^ ((1 : ℝ) / (p : ℝ))
    let defl : ℝ := Real.arctan (B / A)
    ((‖z‖ * rad : ℝ) : ℂ) * u *
      Complex.exp (Complex.I * ((2 * defl + 2 * π * (j : ℝ)) / (p : ℝ)))

/-- Definitional expansion of `Dynamics.prongSaddlePos`. -/
theorem prongSaddlePos_def (p : ℕ) (lam : ℝ) (j : ℤ) (z : ℂ) :
    prongSaddlePos p lam j z =
      if z = 0 then 0
      else
        let u : ℂ := z / (‖z‖ : ℂ)
        let w : ℂ := u ^ p
        let A : ℝ := lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)
        let B : ℝ := (lam⁻¹ - lam) * (w.im / 2)
        let rad : ℝ :=
          (lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)) ^ ((1 : ℝ) / (p : ℝ))
        let defl : ℝ := Real.arctan (B / A)
        ((‖z‖ * rad : ℝ) : ℂ) * u *
          Complex.exp (Complex.I * ((2 * defl + 2 * π * (j : ℝ)) / (p : ℝ))) :=
  rfl

@[simp, grind =]
theorem prongSaddlePos_zero (p : ℕ) (lam : ℝ) (j : ℤ) : prongSaddlePos p lam j 0 = 0 := by
  simp [prongSaddlePos]

end ProngSaddleDefs

section ProngSaddleAlgebra

private lemma exp_I_re_im (t : ℝ) :
    (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, and_self]

private lemma unit_re_sq_add_im_sq {w : ℂ} (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have hsq := Complex.sq_norm w
  rw [hw, one_pow, Complex.normSq_apply] at hsq
  linarith [sq w.re, sq w.im]

private lemma unit_dir_and_pow_norm (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ ‖(z / (‖z‖ : ℂ)) ^ p‖ = 1 := by
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  exact ⟨hu, by rw [norm_pow, hu, one_pow]⟩

private lemma unit_half_nonneg {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ (1 + w.re) / 2 ∧ 0 ≤ (1 - w.re) / 2 := by
  have h := unit_re_sq_add_im_sq hw
  have hsq : w.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.im]
  have habs : |w.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

private lemma unit_weighted_half_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℂ} (hw : ‖w‖ = 1) :
    0 < a * ((1 + w.re) / 2) + b * ((1 - w.re) / 2) := by
  rcases unit_half_nonneg hw with ⟨hc, hs⟩
  have hmin : 0 < min a b := lt_min ha hb
  have h1 : min a b * ((1 + w.re) / 2) ≤ a * ((1 + w.re) / 2) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hc
  have h2 : min a b * ((1 - w.re) / 2) ≤ b * ((1 - w.re) / 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hs
  nlinarith

private lemma unit_prong_pythagorean (lam : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    (lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)) ^ 2 +
      ((lam⁻¹ - lam) * (w.im / 2)) ^ 2 =
      lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2) := by
  have h := unit_re_sq_add_im_sq hw
  linear_combination ((lam⁻¹ - lam) ^ 2 / 4) * h

private lemma exp_two_mul_arctan {A B Q : ℝ} (hA : 0 < A) (hQ : 0 < Q)
    (hpyth : A ^ 2 + B ^ 2 = Q) :
    Complex.exp (Complex.I * ((2 * Real.arctan (B / A) : ℝ) : ℂ)) =
      (((A ^ 2 - B ^ 2) / Q : ℝ) : ℂ) + Complex.I * ((2 * A * B / Q : ℝ) : ℂ) := by
  set R : ℝ := Real.sqrt Q
  have hR : 0 < R := Real.sqrt_pos.mpr hQ
  have hRsq : R ^ 2 = Q := Real.sq_sqrt hQ.le
  have hsqrt : Real.sqrt (1 + (B / A) ^ 2) = R / A := by
    rw [show 1 + (B / A) ^ 2 = Q / A ^ 2 by rw [← hpyth]; field_simp [hA.ne'],
      Real.sqrt_div hQ.le, Real.sqrt_sq hA.le]
  have hcos : Real.cos (Real.arctan (B / A)) = A / R := by
    rw [Real.cos_arctan, hsqrt]; field_simp [hA.ne', hR.ne']
  have hsin : Real.sin (Real.arctan (B / A)) = B / R := by
    rw [Real.sin_arctan, hsqrt]; field_simp [hA.ne', hR.ne']
  apply Complex.ext
  · rw [(exp_I_re_im _).1, Real.cos_two_mul, hcos]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [div_pow, hRsq]
    field_simp [hQ.ne']
    nlinarith [hpyth]
  · rw [(exp_I_re_im _).2, Real.sin_two_mul, hcos, hsin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hmul : 2 * (B / R) * (A / R) = (2 * A * B) / R ^ 2 := by ring
    rw [hmul, hRsq]

private lemma prongSaddlePos_apply_of_ne_zero {p : ℕ} {lam : ℝ} {j : ℤ} {z : ℂ} (hz : z ≠ 0) :
    prongSaddlePos p lam j z =
      let u : ℂ := z / (‖z‖ : ℂ)
      let w : ℂ := u ^ p
      let A : ℝ := lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)
      let B : ℝ := (lam⁻¹ - lam) * (w.im / 2)
      let rad : ℝ :=
        (lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)) ^ ((1 : ℝ) / (p : ℝ))
      let defl : ℝ := Real.arctan (B / A)
      ((‖z‖ * rad : ℝ) : ℂ) * u *
        Complex.exp (Complex.I * (((2 * defl + 2 * π * (j : ℝ)) / (p : ℝ) : ℝ) : ℂ)) := by
  rw [prongSaddlePos_def, ite_eq_right hz]
  dsimp only
  congr 2; push_cast; ring

/-- At even prong count `2 * (k + 1)` and even prong shift `2 * j`, `Dynamics.prongSaddlePos`
specializes identically to `Dynamics.affineSaddlePos k lam j`. -/
@[simp, grind =]
theorem prongSaddlePos_two_mul_succ (k : ℕ) (lam : ℝ) (j : ℤ) (z : ℂ) :
    prongSaddlePos (2 * (k + 1)) lam (2 * j) z = affineSaddlePos k lam j z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [prongSaddlePos_apply_of_ne_zero hz, affineSaddlePos_def, ite_eq_right hz]
    dsimp only
    set u : ℂ := z / (‖z‖ : ℂ)
    set w₀ : ℂ := u ^ (k + 1)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hw₀_norm : ‖w₀‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
    have hw₀_sq : w₀.re ^ 2 + w₀.im ^ 2 = 1 := unit_re_sq_add_im_sq hw₀_norm
    have hpow : u ^ (2 * (k + 1)) = w₀ ^ 2 := by rw [mul_comm, pow_mul]
    have hre : (w₀ ^ 2).re = w₀.re ^ 2 - w₀.im ^ 2 := by simp [sq, Complex.mul_re]
    have him : (w₀ ^ 2).im = 2 * w₀.re * w₀.im := by simp [sq, Complex.mul_im]; ring
    have hc : (1 + (u ^ (2 * (k + 1))).re) / 2 = w₀.re ^ 2 := by
      rw [hpow, hre]; linarith
    have hs : (1 - (u ^ (2 * (k + 1))).re) / 2 = w₀.im ^ 2 := by
      rw [hpow, hre]; linarith
    have ht : (u ^ (2 * (k + 1))).im / 2 = w₀.im * w₀.re := by
      rw [hpow, him]; ring
    have hpcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * (k + 1 : ℝ) := by push_cast; ring
    rw [hc, hs, ht, hpcast]
    have hdefl : (lam⁻¹ - lam) * (w₀.im * w₀.re) = (lam⁻¹ - lam) * w₀.im * w₀.re := by ring
    rw [hdefl]
    congr 2
    have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k + 1 : ℝ) ≠ 0)
    push_cast
    field_simp [hkC]

/-- Polar evaluation of `Dynamics.prongSaddlePos` at `r * exp (I * θ)` (`0 < r`). -/
theorem prongSaddlePos_polar (p : ℕ) (lam : ℝ) (j : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    prongSaddlePos p lam j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((r * (lam ^ 2 * Real.cos ((p : ℝ) * θ / 2) ^ 2 +
          lam⁻¹ ^ 2 * Real.sin ((p : ℝ) * θ / 2) ^ 2) ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((θ + (2 * saddleDeflection lam ((p : ℝ) * θ / 2) + 2 * π * (j : ℝ)) / (p : ℝ) : ℝ) :
            ℂ)) := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    rw [show e = Complex.exp ((θ : ℂ) * Complex.I) by simp [e, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, he_norm, mul_one]
  have hz_ne : (r : ℂ) * e ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; rw [hz_norm, norm_zero] at this; linarith
  have hu : ((r : ℂ) * e) / (‖(r : ℂ) * e‖ : ℂ) = e := by
    rw [hz_norm, mul_div_cancel_left₀ e (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hpow : e ^ p = Complex.exp (Complex.I * (((p : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set φ : ℝ := (p : ℝ) * θ / 2
  have h2φ : (p : ℝ) * θ = 2 * φ := by simp [φ]; ring
  have hc : (1 + (e ^ p).re) / 2 = Real.cos φ ^ 2 := by
    rw [hpow, (exp_I_re_im _).1, h2φ, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq φ]
  have hs : (1 - (e ^ p).re) / 2 = Real.sin φ ^ 2 := by
    rw [hpow, (exp_I_re_im _).1, h2φ, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq φ]
  have ht : (e ^ p).im / 2 = Real.sin φ * Real.cos φ := by
    rw [hpow, (exp_I_re_im _).2, h2φ, Real.sin_two_mul]; ring
  rw [prongSaddlePos_apply_of_ne_zero hz_ne]
  dsimp only
  rw [hu, hz_norm, hc, hs, ht, mul_assoc]
  have hdefl : Real.arctan (((lam⁻¹ - lam) * (Real.sin φ * Real.cos φ)) /
      (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2)) = saddleDeflection lam φ := by
    rw [saddleDeflection_def, mul_assoc]
  rw [hdefl]
  congr 1
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Evaluation of `Dynamics.prongSaddlePos` on `Circle.exp θ`. -/
theorem prongSaddlePos_circleExp (p : ℕ) (lam : ℝ) (j : ℤ) (θ : ℝ) :
    prongSaddlePos p lam j (Circle.exp θ : ℂ) =
      (((lam ^ 2 * Real.cos ((p : ℝ) * θ / 2) ^ 2 +
          lam⁻¹ ^ 2 * Real.sin ((p : ℝ) * θ / 2) ^ 2) ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((θ + (2 * saddleDeflection lam ((p : ℝ) * θ / 2) + 2 * π * (j : ℝ)) / (p : ℝ) : ℝ) :
            ℂ)) := by
  have hce : (Circle.exp θ : ℂ) = ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Circle.coe_exp, Complex.ofReal_one, one_mul, mul_comm]
  rw [hce, prongSaddlePos_polar p lam j zero_lt_one θ, one_mul]

/-- Global continuity of `Dynamics.prongSaddlePos p lam j` for all `1 ≤ p` and `0 < lam`. -/
theorem continuous_prongSaddlePos {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (j : ℤ) :
    Continuous (prongSaddlePos p lam j) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, prongSaddlePos_zero, Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := (max (lam ^ 2) (lam⁻¹ ^ 2)) ^ ((1 : ℝ) / (p : ℝ))
    have hmax_pos : 0 < max (lam ^ 2) (lam⁻¹ ^ 2) := lt_max_of_lt_left (sq_pos_of_pos hlam)
    have hMpos : 0 < M := Real.rpow_pos_of_pos hmax_pos _
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hMpos)] with z' hz'
    rw [dist_eq_norm, sub_zero]
    by_cases hz'0 : z' = 0
    · simp [hz'0, hε]
    · set u : ℂ := z' / (‖z'‖ : ℂ)
      set w : ℂ := u ^ p
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z'),
          div_self (norm_ne_zero_iff.mpr hz'0)]
      have hw_norm : ‖w‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
      rcases unit_half_nonneg hw_norm with ⟨hc, hs⟩
      set rad : ℝ :=
        (lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)) ^ ((1 : ℝ) / (p : ℝ))
      have hrad_nn : 0 ≤ rad := Real.rpow_nonneg (by positivity) _
      have hrad_le : rad ≤ M := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have h1 : lam ^ 2 * ((1 + w.re) / 2) ≤ max (lam ^ 2) (lam⁻¹ ^ 2) * ((1 + w.re) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hc
        have h2 : lam⁻¹ ^ 2 * ((1 - w.re) / 2) ≤ max (lam ^ 2) (lam⁻¹ ^ 2) * ((1 - w.re) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hs
        linarith
      have hnorm_val : ‖prongSaddlePos p lam j z'‖ = ‖z'‖ * rad := by
        rw [prongSaddlePos_apply_of_ne_zero hz'0]
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg z') hrad_nn), hu_norm, mul_one,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_val]
      have hz'lt : ‖z'‖ < ε / M := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
      calc
        ‖z'‖ * rad ≤ ‖z'‖ * M := mul_le_mul_of_nonneg_left hrad_le (norm_nonneg z')
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hz'lt hMpos
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
  · have hopen : IsOpen {z' : ℂ | z' ≠ 0} := isOpen_ne
    have huc : ContinuousOn (fun z' : ℂ ↦ z' / (‖z'‖ : ℂ)) {z' : ℂ | z' ≠ 0} :=
      continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z' hz' ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz')
    have hwc : ContinuousOn (fun z' : ℂ ↦ (z' / (‖z'‖ : ℂ)) ^ p) {z' : ℂ | z' ≠ 0} :=
      huc.pow p
    have hre : ContinuousOn (fun z' : ℂ ↦ ((z' / (‖z'‖ : ℂ)) ^ p).re) {z' : ℂ | z' ≠ 0} :=
      Complex.continuous_re.comp_continuousOn hwc
    have him : ContinuousOn (fun z' : ℂ ↦ ((z' / (‖z'‖ : ℂ)) ^ p).im) {z' : ℂ | z' ≠ 0} :=
      Complex.continuous_im.comp_continuousOn hwc
    have hwnorm : ∀ z' ∈ {z' : ℂ | z' ≠ 0}, ‖(z' / (‖z'‖ : ℂ)) ^ p‖ = 1 := fun z' hz' ↦ by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z'),
        div_self (norm_ne_zero_iff.mpr hz'), one_pow]
    have hc_cont : ContinuousOn (fun z' : ℂ ↦ (1 + ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2)
        {z' : ℂ | z' ≠ 0} := (continuousOn_const.add hre).div_const 2
    have hs_cont : ContinuousOn (fun z' : ℂ ↦ (1 - ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2)
        {z' : ℂ | z' ≠ 0} := (continuousOn_const.sub hre).div_const 2
    have ht_cont : ContinuousOn (fun z' : ℂ ↦ ((z' / (‖z'‖ : ℂ)) ^ p).im / 2)
        {z' : ℂ | z' ≠ 0} := him.div_const 2
    have hrad_c : ContinuousOn (fun z' : ℂ ↦
        (lam ^ 2 * ((1 + ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2) +
          lam⁻¹ ^ 2 * ((1 - ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2)) ^ ((1 : ℝ) / (p : ℝ)))
        {z' : ℂ | z' ≠ 0} :=
      ((continuousOn_const.mul hc_cont).add (continuousOn_const.mul hs_cont)).rpow_const
        fun z' hz' ↦ Or.inl (unit_weighted_half_pos (sq_pos_of_pos hlam)
          (sq_pos_of_pos hinv_pos) (hwnorm z' hz')).ne'
    have hdef_c : ContinuousOn (fun z' : ℂ ↦
        Real.arctan (((lam⁻¹ - lam) * (((z' / (‖z'‖ : ℂ)) ^ p).im / 2)) /
          (lam * ((1 + ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2) +
            lam⁻¹ * ((1 - ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2)))) {z' : ℂ | z' ≠ 0} :=
      Real.continuous_arctan.comp_continuousOn <|
        (continuousOn_const.mul ht_cont).div
          ((continuousOn_const.mul hc_cont).add (continuousOn_const.mul hs_cont))
          fun z' hz' ↦ (unit_weighted_half_pos hlam hinv_pos (hwnorm z' hz')).ne'
    have hbody_c : ContinuousOn (fun z' : ℂ ↦
        ((‖z'‖ * ((lam ^ 2 * ((1 + ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2) +
          lam⁻¹ ^ 2 * ((1 - ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2)) ^ ((1 : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
          (z' / (‖z'‖ : ℂ)) *
          Complex.exp (Complex.I *
            (((2 * Real.arctan (((lam⁻¹ - lam) * (((z' / (‖z'‖ : ℂ)) ^ p).im / 2)) /
              (lam * ((1 + ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2) +
                lam⁻¹ * ((1 - ((z' / (‖z'‖ : ℂ)) ^ p).re) / 2))) +
              2 * π * (j : ℝ)) / (p : ℝ) : ℝ) : ℂ))) {z' : ℂ | z' ≠ 0} :=
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_norm.continuousOn.mul hrad_c)).mul huc).mul <|
        Complex.continuous_exp.comp_continuousOn <|
          continuousOn_const.mul <|
            Complex.continuous_ofReal.comp_continuousOn <|
              (((continuousOn_const.mul hdef_c).add continuousOn_const).div_const _)
    refine (hbody_c.continuousAt (hopen.mem_nhds hz)).congr ?_
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    exact (prongSaddlePos_apply_of_ne_zero hz').symm

/-- At unit stretch `lam = 1` and zero prong shift `j = 0`, `prongSaddlePos p 1 0` is the identity
map on `ℂ`. -/
@[simp, grind =]
theorem prongSaddlePos_one_zero (p : ℕ) (z : ℂ) :
    prongSaddlePos p 1 0 z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [prongSaddlePos_apply_of_ne_zero hz]
    dsimp only
    have hbase : (1 : ℝ) ^ 2 * ((1 + ((z / (‖z‖ : ℂ)) ^ p).re) / 2) +
        (1 : ℝ)⁻¹ ^ 2 * ((1 - ((z / (‖z‖ : ℂ)) ^ p).re) / 2) = 1 := by norm_num; ring
    have hnum : ((1 : ℝ)⁻¹ - 1) * (((z / (‖z‖ : ℂ)) ^ p).im / 2) = 0 := by norm_num
    rw [hbase, Real.one_rpow, mul_one, hnum, zero_div, Real.arctan_zero]
    simp only [Int.cast_zero, mul_zero, add_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma prong_step_re_im {lam₁ c s t Q₁ : ℝ} (hlam₁ : lam₁ ≠ 0) (hQ₁ : Q₁ ≠ 0)
    (hcs_sum : c + s = 1) (hcs_prod : c * s = t ^ 2) :
    let A₁ := lam₁ * c + lam₁⁻¹ * s
    let B₁ := (lam₁⁻¹ - lam₁) * t
    ((c - s) * ((A₁ ^ 2 - B₁ ^ 2) / Q₁) - 2 * t * (2 * A₁ * B₁ / Q₁) =
        (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) / Q₁) ∧
      ((c - s) * (2 * A₁ * B₁ / Q₁) + 2 * t * ((A₁ ^ 2 - B₁ ^ 2) / Q₁) = 2 * t / Q₁) := by
  have h1 : lam₁ * lam₁⁻¹ = 1 := mul_inv_cancel₀ hlam₁
  have ht2 : t ^ 2 = c * s := hcs_prod.symm
  dsimp only
  constructor
  · apply mul_right_cancel₀ hQ₁
    have hlhs : ((c - s) * (((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2) / Q₁) -
        2 * t * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t) / Q₁)) * Q₁ =
        (c - s) * ((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2) -
          2 * t * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t)) := by
      field_simp [hQ₁]
    rw [hlhs, div_mul_cancel₀ _ hQ₁]
    calc (c - s) * ((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2) -
            2 * t * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t))
        = (c - s) * (lam₁ * c + lam₁⁻¹ * s) ^ 2 -
            ((c - s) * (lam₁⁻¹ - lam₁) ^ 2 + 4 * (lam₁ * c + lam₁⁻¹ * s) * (lam₁⁻¹ - lam₁)) *
              t ^ 2 := by ring
      _ = (c - s) * (lam₁ * c + lam₁⁻¹ * s) ^ 2 -
            ((c - s) * (lam₁⁻¹ - lam₁) ^ 2 + 4 * (lam₁ * c + lam₁⁻¹ * s) * (lam₁⁻¹ - lam₁)) *
              (c * s) := by rw [ht2]
      _ = (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) * (c + s) ^ 2 := by
          field_simp [hlam₁]; ring
      _ = lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s := by rw [hcs_sum]; ring
  · apply mul_right_cancel₀ hQ₁
    have hlhs : ((c - s) * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t) / Q₁) +
        2 * t * (((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2) / Q₁)) * Q₁ =
        (c - s) * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t)) +
          2 * t * ((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2) := by
      field_simp [hQ₁]
    rw [hlhs, div_mul_cancel₀ _ hQ₁]
    calc (c - s) * (2 * (lam₁ * c + lam₁⁻¹ * s) * ((lam₁⁻¹ - lam₁) * t)) +
            2 * t * ((lam₁ * c + lam₁⁻¹ * s) ^ 2 - ((lam₁⁻¹ - lam₁) * t) ^ 2)
        = 2 * t * ((c - s) * (lam₁ * c + lam₁⁻¹ * s) * (lam₁⁻¹ - lam₁) +
            (lam₁ * c + lam₁⁻¹ * s) ^ 2 - (lam₁⁻¹ - lam₁) ^ 2 * t ^ 2) := by ring
      _ = 2 * t * ((c - s) * (lam₁ * c + lam₁⁻¹ * s) * (lam₁⁻¹ - lam₁) +
            (lam₁ * c + lam₁⁻¹ * s) ^ 2 - (lam₁⁻¹ - lam₁) ^ 2 * (c * s)) := by rw [ht2]
      _ = 2 * t * ((lam₁ * lam₁⁻¹) * (c + s) ^ 2) := by ring
      _ = 2 * t := by rw [h1, hcs_sum]; ring

private lemma prong_step_AB {lam₁ lam₂ c s t Q₁ : ℝ} (hlam₁ : lam₁ ≠ 0) (hQ₁ : Q₁ ≠ 0)
    (hcs_prod : c * s = t ^ 2) (hQ₁_def : Q₁ = lam₁ ^ 2 * c + lam₁⁻¹ ^ 2 * s) :
    let A₁ := lam₁ * c + lam₁⁻¹ * s
    let B₁ := (lam₁⁻¹ - lam₁) * t
    let A₂ := lam₂ * (lam₁ ^ 2 * c / Q₁) + lam₂⁻¹ * (lam₁⁻¹ ^ 2 * s / Q₁)
    let B₂ := (lam₂⁻¹ - lam₂) * (t / Q₁)
    A₁ * A₂ - B₁ * B₂ = (lam₁ * lam₂) * c + (lam₁ * lam₂)⁻¹ * s ∧
      A₁ * B₂ + B₁ * A₂ = ((lam₁ * lam₂)⁻¹ - (lam₁ * lam₂)) * t := by
  have h1 : lam₁ * lam₁⁻¹ = 1 := mul_inv_cancel₀ hlam₁
  have ht2 : t ^ 2 = c * s := hcs_prod.symm
  dsimp only
  rw [mul_inv]
  constructor
  · apply mul_right_cancel₀ hQ₁
    have hlhs : ((lam₁ * c + lam₁⁻¹ * s) *
        (lam₂ * (lam₁ ^ 2 * c / Q₁) + lam₂⁻¹ * (lam₁⁻¹ ^ 2 * s / Q₁)) -
        (lam₁⁻¹ - lam₁) * t * ((lam₂⁻¹ - lam₂) * (t / Q₁))) * Q₁ =
        (lam₁ * c + lam₁⁻¹ * s) * (lam₂ * lam₁ ^ 2 * c + lam₂⁻¹ * lam₁⁻¹ ^ 2 * s) -
          (lam₁⁻¹ - lam₁) * (lam₂⁻¹ - lam₂) * t ^ 2 := by
      field_simp [hQ₁]
    rw [hlhs, ht2, hQ₁_def]
    linear_combination c * s * (lam₁ * lam₂ - lam₁ * lam₂⁻¹ - lam₁⁻¹ * lam₂ + lam₁⁻¹ * lam₂⁻¹) * h1
  · apply mul_right_cancel₀ hQ₁
    have hlhs : ((lam₁ * c + lam₁⁻¹ * s) * ((lam₂⁻¹ - lam₂) * (t / Q₁)) +
        (lam₁⁻¹ - lam₁) * t * (lam₂ * (lam₁ ^ 2 * c / Q₁) + lam₂⁻¹ * (lam₁⁻¹ ^ 2 * s / Q₁))) *
          Q₁ =
        t * ((lam₁ * c + lam₁⁻¹ * s) * (lam₂⁻¹ - lam₂) +
          (lam₁⁻¹ - lam₁) * (lam₂ * lam₁ ^ 2 * c + lam₂⁻¹ * lam₁⁻¹ ^ 2 * s)) := by
      field_simp [hQ₁]
    rw [hlhs, hQ₁_def]
    linear_combination t * (lam₁ * c * (lam₂ - lam₂⁻¹) + lam₁⁻¹ * s * (lam₂ - lam₂⁻¹)) * h1

private lemma arctan_add_eq_arctan {A₁ B₁ Q₁ A₂ B₂ Q₂ A₁₂ B₁₂ Q₁₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 0 < A₁₂)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hQ₁₂ : 0 < Q₁₂)
    (hpy₁ : A₁ ^ 2 + B₁ ^ 2 = Q₁) (hpy₂ : A₂ ^ 2 + B₂ ^ 2 = Q₂) (hpy₁₂ : A₁₂ ^ 2 + B₁₂ ^ 2 = Q₁₂)
    (hQ_mul : Q₁ * Q₂ = Q₁₂) (hre : A₁ * A₂ - B₁ * B₂ = A₁₂) (him : A₁ * B₂ + B₁ * A₂ = B₁₂) :
    Real.arctan (B₁ / A₁) + Real.arctan (B₂ / A₂) = Real.arctan (B₁₂ / A₁₂) := by
  have hcos_sin : ∀ {A B Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hpy : A ^ 2 + B ^ 2 = Q),
      Real.cos (Real.arctan (B / A)) = A / Real.sqrt Q ∧
        Real.sin (Real.arctan (B / A)) = B / Real.sqrt Q := by
    intro A B Q hA hQ hpy
    have hR : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    have hsq : Real.sqrt (1 + (B / A) ^ 2) = Real.sqrt Q / A := by
      rw [show 1 + (B / A) ^ 2 = Q / A ^ 2 by rw [← hpy]; field_simp [hA.ne'],
        Real.sqrt_div hQ.le, Real.sqrt_sq hA.le]
    exact ⟨by rw [Real.cos_arctan, hsq]; field_simp [hA.ne', hR.ne'],
      by rw [Real.sin_arctan, hsq]; field_simp [hA.ne', hR.ne']⟩
  obtain ⟨hc1, hs1⟩ := hcos_sin hA₁ hQ₁ hpy₁
  obtain ⟨hc2, hs2⟩ := hcos_sin hA₂ hQ₂ hpy₂
  obtain ⟨hc12, hs12⟩ := hcos_sin hA₁₂ hQ₁₂ hpy₁₂
  have hR_mul : Real.sqrt Q₁ * Real.sqrt Q₂ = Real.sqrt Q₁₂ := by
    rw [← Real.sqrt_mul hQ₁.le, hQ_mul]
  set d₁ := Real.arctan (B₁ / A₁)
  set d₂ := Real.arctan (B₂ / A₂)
  set d₁₂ := Real.arctan (B₁₂ / A₁₂)
  have hcos_eq : Real.cos (d₁ + d₂) = Real.cos d₁₂ := by
    rw [Real.cos_add, hc1, hs1, hc2, hs2, hc12, div_mul_div_comm, div_mul_div_comm, ← sub_div,
      hR_mul, hre]
  have hsin_eq : Real.sin (d₁ + d₂) = Real.sin d₁₂ := by
    rw [Real.sin_add, hc1, hs1, hc2, hs2, hs12, div_mul_div_comm, div_mul_div_comm, ← add_div,
      hR_mul, add_comm (B₁ * A₂), him]
  have hexpC : Circle.exp (d₁ + d₂ - d₁₂) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_sub, Real.sin_sub, hcos_eq, hsin_eq]
    have hre1 : Real.cos d₁₂ * Real.cos d₁₂ + Real.sin d₁₂ * Real.sin d₁₂ = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq d₁₂
    have him0 : Real.sin d₁₂ * Real.cos d₁₂ - Real.cos d₁₂ * Real.sin d₁₂ = 0 := by ring
    rw [hre1, him0, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexpC
  have habs : |d₁ + d₂ - d₁₂| < 2 * π := abs_lt.mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (B₁ / A₁), Real.neg_pi_div_two_lt_arctan (B₂ / A₂),
        Real.arctan_lt_pi_div_two (B₁₂ / A₁₂), Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two (B₁ / A₁), Real.arctan_lt_pi_div_two (B₂ / A₂),
        Real.neg_pi_div_two_lt_arctan (B₁₂ / A₁₂), Real.pi_pos]⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs
    nlinarith [Real.pi_pos]
  rw [hm0, Int.cast_zero, zero_mul] at hm
  linarith

/-- **Exact composition law for `prongSaddlePos`.** For `1 ≤ p` and `0 < lam₁`, `0 < lam₂`,
composing two `p`-prong affine saddles multiplies their stretch factors and adds their prong
rotation indices. -/
theorem prongSaddlePos_comp_apply {p : ℕ} (hp : 1 ≤ p) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (j₁ j₂ : ℤ) (z : ℂ) :
    prongSaddlePos p lam₂ j₂ (prongSaddlePos p lam₁ j₁ z) =
      prongSaddlePos p (lam₁ * lam₂) (j₁ + j₂) z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hlam₁₂ : 0 < lam₁ * lam₂ := mul_pos hlam₁ hlam₂
    set u : ℂ := z / (‖z‖ : ℂ)
    set w : ℂ := u ^ p
    obtain ⟨hu_norm, hw_norm⟩ := unit_dir_and_pow_norm p hz
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := unit_re_sq_add_im_sq hw_norm
    set c : ℝ := (1 + w.re) / 2
    set s : ℝ := (1 - w.re) / 2
    set t : ℝ := w.im / 2
    have hcs_sum : c + s = 1 := by simp [c, s]; ring
    have hcs_prod : c * s = t ^ 2 := by
      simp only [c, s, t]; linear_combination -hw_sq / 4
    set A₁ : ℝ := lam₁ * c + lam₁⁻¹ * s
    set B₁ : ℝ := (lam₁⁻¹ - lam₁) * t
    set Q₁ : ℝ := lam₁ ^ 2 * c + lam₁⁻¹ ^ 2 * s
    have hA₁ : 0 < A₁ := unit_weighted_half_pos hlam₁ (inv_pos.mpr hlam₁) hw_norm
    have hQ₁ : 0 < Q₁ := unit_weighted_half_pos (sq_pos_of_pos hlam₁)
      (sq_pos_of_pos (inv_pos.mpr hlam₁)) hw_norm
    have hpyth₁ : A₁ ^ 2 + B₁ ^ 2 = Q₁ := unit_prong_pythagorean lam₁ hw_norm
    set rad₁ : ℝ := Q₁ ^ ((1 : ℝ) / (p : ℝ))
    have hrad₁_pos : 0 < rad₁ := Real.rpow_pos_of_pos hQ₁ _
    set d₁ : ℝ := Real.arctan (B₁ / A₁)
    set e₁ : ℂ := Complex.exp (Complex.I * (((2 * d₁ + 2 * π * (j₁ : ℝ)) / (p : ℝ) : ℝ) : ℂ))
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [show e₁ = Complex.exp ((((2 * d₁ + 2 * π * (j₁ : ℝ)) / (p : ℝ) : ℝ) : ℂ) * Complex.I) by
        simp [e₁, mul_comm], Complex.norm_exp_ofReal_mul_I]
    set z₁ : ℂ := prongSaddlePos p lam₁ j₁ z
    have hz₁_eq : z₁ = ((‖z‖ * rad₁ : ℝ) : ℂ) * (u * e₁) := by
      rw [show z₁ = prongSaddlePos p lam₁ j₁ z from rfl, prongSaddlePos_apply_of_ne_zero hz]
      dsimp only
      rw [mul_assoc]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_z₁ : ‖z₁‖ = ‖z‖ * rad₁ := by
      rw [hz₁_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hz_pos.le hrad₁_pos.le), norm_mul, hu_norm, he₁_norm,
        mul_one, mul_one]
    have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_z₁]; positivity)
    have hu₁_eq : z₁ / (‖z₁‖ : ℂ) = u * e₁ := by
      rw [hnorm_z₁, hz₁_eq,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hz_pos hrad₁_pos).ne')]
    have he₁_pow : e₁ ^ p = Complex.exp (Complex.I * ((2 * d₁ : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (Complex.I * (((2 * d₁ + 2 * π * (j₁ : ℝ)) / (p : ℝ) : ℝ) : ℂ)) =
          Complex.I * ((2 * d₁ : ℝ) : ℂ) + (j₁ : ℤ) * (2 * π * Complex.I) := by
        push_cast; field_simp [hpC]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    set w₁ : ℂ := (z₁ / (‖z₁‖ : ℂ)) ^ p
    have hw₁_u : w₁ = (u * e₁) ^ p := congrArg (· ^ p) hu₁_eq
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [hw₁_u, norm_pow, norm_mul, hu_norm, he₁_norm, mul_one, one_pow]
    have hw₁_eq : w₁ = w *
        ((((A₁ ^ 2 - B₁ ^ 2) / Q₁ : ℝ) : ℂ) + Complex.I * ((2 * A₁ * B₁ / Q₁ : ℝ) : ℂ)) := by
      rw [hw₁_u, mul_pow, he₁_pow, exp_two_mul_arctan hA₁ hQ₁ hpyth₁]
    obtain ⟨hstep_re, hstep_im⟩ := prong_step_re_im (Q₁ := Q₁) hlam₁.ne' hQ₁.ne' hcs_sum hcs_prod
    have hw₁_re : w₁.re = (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) / Q₁ := by
      rw [hw₁_eq]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_mul, one_mul, zero_add]
      rw [show w.re = c - s by simp [c, s]; ring, show w.im = 2 * t by simp [t]; ring]
      exact hstep_re
    have hw₁_im : w₁.im = 2 * t / Q₁ := by
      rw [hw₁_eq]
      simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        zero_mul, one_mul, zero_add]
      rw [show w.re = c - s by simp [c, s]; ring, show w.im = 2 * t by simp [t]; ring]
      exact hstep_im
    have hc₁ : (1 + w₁.re) / 2 = lam₁ ^ 2 * c / Q₁ := by
      rw [hw₁_re, div_eq_div_iff two_ne_zero hQ₁.ne']
      have hlhs : (1 + (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) / Q₁) * Q₁ =
          Q₁ + (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) := by field_simp [hQ₁.ne']
      rw [hlhs]; simp only [Q₁]; ring
    have hs₁ : (1 - w₁.re) / 2 = lam₁⁻¹ ^ 2 * s / Q₁ := by
      rw [hw₁_re, div_eq_div_iff two_ne_zero hQ₁.ne']
      have hlhs : (1 - (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) / Q₁) * Q₁ =
          Q₁ - (lam₁ ^ 2 * c - lam₁⁻¹ ^ 2 * s) := by field_simp [hQ₁.ne']
      rw [hlhs]; simp only [Q₁]; ring
    have ht₁ : w₁.im / 2 = t / Q₁ := by rw [hw₁_im]; ring
    set Q₁₂ : ℝ := (lam₁ * lam₂) ^ 2 * c + (lam₁ * lam₂)⁻¹ ^ 2 * s
    have hQ₁₂ : 0 < Q₁₂ := unit_weighted_half_pos (sq_pos_of_pos hlam₁₂)
      (sq_pos_of_pos (inv_pos.mpr hlam₁₂)) hw_norm
    set Q₂ : ℝ := lam₂ ^ 2 * ((1 + w₁.re) / 2) + lam₂⁻¹ ^ 2 * ((1 - w₁.re) / 2)
    have hQ₂_eq : Q₂ = Q₁₂ / Q₁ := by
      simp only [Q₂, hc₁, hs₁, Q₁₂, mul_inv]; field_simp [hQ₁.ne']
    have hrad_mul : rad₁ * Q₂ ^ ((1 : ℝ) / (p : ℝ)) = Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) := by
      rw [hQ₂_eq, Real.div_rpow hQ₁₂.le hQ₁.le, mul_comm, div_mul_cancel₀ _ hrad₁_pos.ne']
    set A₂ : ℝ := lam₂ * ((1 + w₁.re) / 2) + lam₂⁻¹ * ((1 - w₁.re) / 2)
    set B₂ : ℝ := (lam₂⁻¹ - lam₂) * (w₁.im / 2)
    set A₁₂ : ℝ := (lam₁ * lam₂) * c + (lam₁ * lam₂)⁻¹ * s
    set B₁₂ : ℝ := ((lam₁ * lam₂)⁻¹ - (lam₁ * lam₂)) * t
    obtain ⟨hAB_re0, hAB_im0⟩ := prong_step_AB (lam₂ := lam₂) hlam₁.ne' hQ₁.ne' hcs_prod rfl
    set d₂ : ℝ := Real.arctan (B₂ / A₂)
    set d₁₂ : ℝ := Real.arctan (B₁₂ / A₁₂)
    have hd_sum : d₁ + d₂ = d₁₂ :=
      arctan_add_eq_arctan (Q₂ := Q₂)
        hA₁ (unit_weighted_half_pos hlam₂ (inv_pos.mpr hlam₂) hw₁_norm)
        (unit_weighted_half_pos hlam₁₂ (inv_pos.mpr hlam₁₂) hw_norm)
        hQ₁ (by rw [hQ₂_eq]; exact div_pos hQ₁₂ hQ₁) hQ₁₂
        hpyth₁ (unit_prong_pythagorean lam₂ hw₁_norm)
        (unit_prong_pythagorean (lam₁ * lam₂) hw_norm)
        (by rw [hQ₂_eq, mul_div_cancel₀ _ hQ₁.ne'])
        (by simpa only [A₁, B₁, A₂, B₂, hc₁, hs₁, ht₁, A₁₂] using hAB_re0)
        (by simpa only [A₁, B₁, A₂, B₂, hc₁, hs₁, ht₁, B₁₂] using hAB_im0)
    have hlhs_form : prongSaddlePos p lam₂ j₂ z₁ =
        ((‖z‖ * Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (u * e₁) *
          Complex.exp (Complex.I * (((2 * d₂ + 2 * π * (j₂ : ℝ)) / (p : ℝ) : ℝ) : ℂ)) := by
      rw [prongSaddlePos_apply_of_ne_zero hz₁_ne]
      dsimp only
      have hQ₂_sub : (lam₂ ^ 2 * ((1 + ((z₁ / (‖z₁‖ : ℂ)) ^ p).re) / 2) +
          lam₂⁻¹ ^ 2 * ((1 - ((z₁ / (‖z₁‖ : ℂ)) ^ p).re) / 2)) ^ ((1 : ℝ) / (p : ℝ)) =
          Q₂ ^ ((1 : ℝ) / (p : ℝ)) := rfl
      have hd₂_sub : Real.arctan (((lam₂⁻¹ - lam₂) * (((z₁ / (‖z₁‖ : ℂ)) ^ p).im / 2)) /
          (lam₂ * ((1 + ((z₁ / (‖z₁‖ : ℂ)) ^ p).re) / 2) +
            lam₂⁻¹ * ((1 - ((z₁ / (‖z₁‖ : ℂ)) ^ p).re) / 2))) = d₂ := rfl
      rw [hQ₂_sub, hd₂_sub, hu₁_eq, hnorm_z₁, mul_assoc (‖z‖) rad₁, hrad_mul]
    have hrhs_form : prongSaddlePos p (lam₁ * lam₂) (j₁ + j₂) z =
        ((‖z‖ * Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * u *
          Complex.exp (Complex.I *
            (((2 * d₁₂ + 2 * π * ((j₁ + j₂ : ℤ) : ℝ)) / (p : ℝ) : ℝ) : ℂ)) := by
      rw [prongSaddlePos_apply_of_ne_zero hz]
    have hexp_merge :
        e₁ * Complex.exp (Complex.I * (((2 * d₂ + 2 * π * (j₂ : ℝ)) / (p : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I *
            (((2 * d₁₂ + 2 * π * ((j₁ + j₂ : ℤ) : ℝ)) / (p : ℝ) : ℝ) : ℂ)) := by
      simp only [e₁]
      rw [← Complex.exp_add]
      congr 1
      have hreal : (2 * d₁ + 2 * π * (j₁ : ℝ)) / (p : ℝ) +
          (2 * d₂ + 2 * π * (j₂ : ℝ)) / (p : ℝ) =
          (2 * d₁₂ + 2 * π * ((j₁ + j₂ : ℤ) : ℝ)) / (p : ℝ) := by
        rw [← hd_sum]; push_cast; ring
      rw [← mul_add, ← Complex.ofReal_add, hreal]
    calc prongSaddlePos p lam₂ j₂ (prongSaddlePos p lam₁ j₁ z)
        = prongSaddlePos p lam₂ j₂ z₁ := rfl
      _ = ((‖z‖ * Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (u * e₁) *
            Complex.exp (Complex.I * (((2 * d₂ + 2 * π * (j₂ : ℝ)) / (p : ℝ) : ℝ) : ℂ)) :=
          hlhs_form
      _ = ((‖z‖ * Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * u *
            (e₁ * Complex.exp (Complex.I * (((2 * d₂ + 2 * π * (j₂ : ℝ)) / (p : ℝ) : ℝ) : ℂ))) :=
          by ring
      _ = ((‖z‖ * Q₁₂ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * u *
            Complex.exp (Complex.I *
              (((2 * d₁₂ + 2 * π * ((j₁ + j₂ : ℤ) : ℝ)) / (p : ℝ) : ℝ) : ℂ)) := by
          rw [hexp_merge]
      _ = prongSaddlePos p (lam₁ * lam₂) (j₁ + j₂) z := hrhs_form.symm

/-- **Exact `m`-fold iteration law for `prongSaddlePos`.** For all `1 ≤ p`, `0 < lam`, `j : ℤ`, and
`m : ℕ`, `(prongSaddlePos p lam j)^[m] = prongSaddlePos p (lam ^ m) ((m : ℤ) * j)`. -/
theorem prongSaddlePos_iterate {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (j : ℤ) (m : ℕ) :
    (prongSaddlePos p lam j)^[m] = prongSaddlePos p (lam ^ m) ((m : ℤ) * j) := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    ext z
    rw [Function.iterate_succ_apply', ih,
      prongSaddlePos_comp_apply hp (pow_pos hlam m) hlam ((m : ℤ) * j) j z, pow_succ]
    congr 2; push_cast; ring

/-- **Exact `m`-fold iteration law for `affineSaddlePos`.** For all `k : ℕ`, `0 < lam`, `j : ℤ`, and
`m : ℕ`, `(affineSaddlePos k lam j)^[m] = affineSaddlePos k (lam ^ m) ((m : ℤ) * j)`. -/
theorem affineSaddlePos_iterate (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (j : ℤ) (m : ℕ) :
    (affineSaddlePos k lam j)^[m] = affineSaddlePos k (lam ^ m) ((m : ℤ) * j) := by
  have hfun : affineSaddlePos k lam j = prongSaddlePos (2 * (k + 1)) lam (2 * j) := by
    ext z; exact (prongSaddlePos_two_mul_succ k lam j z).symm
  ext z
  rw [hfun, prongSaddlePos_iterate (by omega) hlam (2 * j) m,
    show ((m : ℤ) * (2 * j)) = 2 * ((m : ℤ) * j) by ring, prongSaddlePos_two_mul_succ]

/-- When `(p : ℤ) ∣ j` and `1 ≤ p`, the prong rotation is trivial and `prongSaddlePos p lam j`
agrees with `prongSaddlePos p lam 0`. -/
theorem prongSaddlePos_eq_zero_rot {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) {j : ℤ} (hj : (p : ℤ) ∣ j)
    (z : ℂ) :
    prongSaddlePos p lam j z = prongSaddlePos p lam 0 z := by
  rcases hj with ⟨q, rfl⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [prongSaddlePos_apply_of_ne_zero hz, prongSaddlePos_apply_of_ne_zero hz]
    dsimp only
    congr 1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    set d : ℝ := Real.arctan (((lam⁻¹ - lam) * (((z / (‖z‖ : ℂ)) ^ p).im / 2)) /
      (lam * ((1 + ((z / (‖z‖ : ℂ)) ^ p).re) / 2) +
        lam⁻¹ * ((1 - ((z / (‖z‖ : ℂ)) ^ p).re) / 2)))
    have hsplit :
        Complex.I * (((2 * d + 2 * π * (((p : ℤ) * q : ℤ) : ℝ)) / (p : ℝ) : ℝ) : ℂ) =
          Complex.I * (((2 * d + 2 * π * ((0 : ℤ) : ℝ)) / (p : ℝ) : ℝ) : ℂ) +
            (q : ℤ) * (2 * π * Complex.I) := by
      push_cast; field_simp [hpC]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **`p`-th power norm identity for `prongSaddlePos`.** For `1 ≤ p` and `0 < lam`,
`‖prongSaddlePos p lam j z‖ ^ p =`
`‖z‖ ^ p * (lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2))` on `z ≠ 0`. -/
theorem norm_prongSaddlePos_pow {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (j : ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    ‖prongSaddlePos p lam j z‖ ^ p =
      ‖z‖ ^ p * (lam ^ 2 * ((1 + ((z / (‖z‖ : ℂ)) ^ p).re) / 2) +
        lam⁻¹ ^ 2 * ((1 - ((z / (‖z‖ : ℂ)) ^ p).re) / 2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set u : ℂ := z / (‖z‖ : ℂ)
  set w : ℂ := u ^ p
  obtain ⟨hu_norm, hw_norm⟩ := unit_dir_and_pow_norm p hz
  set Q : ℝ := lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)
  have hQ : 0 < Q := unit_weighted_half_pos (sq_pos_of_pos hlam)
    (sq_pos_of_pos (inv_pos.mpr hlam)) hw_norm
  have hrad_nn : 0 ≤ Q ^ ((1 : ℝ) / (p : ℝ)) := Real.rpow_nonneg hQ.le _
  rw [prongSaddlePos_apply_of_ne_zero hz]
  dsimp only
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) hrad_nn), hu_norm, mul_one,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
    ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ.le,
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- **`p`-th power identity for `prongSaddlePos`.** Raising `prongSaddlePos p lam j z` to the `p`-th
power multiplies `z ^ p` by `(A + I * B) ^ 2`. -/
theorem prongSaddlePos_pow {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (j : ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    (prongSaddlePos p lam j z) ^ p =
      z ^ p * (((lam * ((1 + ((z / (‖z‖ : ℂ)) ^ p).re) / 2) +
          lam⁻¹ * ((1 - ((z / (‖z‖ : ℂ)) ^ p).re) / 2) : ℝ) : ℂ) +
        Complex.I * (((lam⁻¹ - lam) * (((z / (‖z‖ : ℂ)) ^ p).im / 2) : ℝ) : ℂ)) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  set u : ℂ := z / (‖z‖ : ℂ)
  set w : ℂ := u ^ p
  obtain ⟨_, hw_norm⟩ := unit_dir_and_pow_norm p hz
  set A : ℝ := lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)
  set B : ℝ := (lam⁻¹ - lam) * (w.im / 2)
  set Q : ℝ := lam ^ 2 * ((1 + w.re) / 2) + lam⁻¹ ^ 2 * ((1 - w.re) / 2)
  have hA : 0 < A := unit_weighted_half_pos hlam (inv_pos.mpr hlam) hw_norm
  have hQ : 0 < Q := unit_weighted_half_pos (sq_pos_of_pos hlam)
    (sq_pos_of_pos (inv_pos.mpr hlam)) hw_norm
  have hpyth : A ^ 2 + B ^ 2 = Q := unit_prong_pythagorean lam hw_norm
  have hlhs : prongSaddlePos p lam j z =
      ((‖z‖ * Q ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * u *
        Complex.exp (Complex.I * (((2 * Real.arctan (B / A) + 2 * π * (j : ℝ)) / (p : ℝ) : ℝ) :
          ℂ)) := by
    rw [prongSaddlePos_apply_of_ne_zero hz]
  rw [hlhs, mul_pow, mul_pow, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ.le,
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← Complex.exp_nat_mul]
  have harg : (p : ℂ) *
      (Complex.I * (((2 * Real.arctan (B / A) + 2 * π * (j : ℝ)) / (p : ℝ) : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.arctan (B / A) : ℝ) : ℂ) + (j : ℤ) * (2 * π * Complex.I) := by
    push_cast; field_simp [hpC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    exp_two_mul_arctan hA hQ hpyth]
  have hz_eq : ((‖z‖ ^ p : ℝ) : ℂ) * u ^ p = z ^ p := by
    have hu_z : (‖z‖ : ℂ) * u = z :=
      mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    rw [Complex.ofReal_pow, ← mul_pow, hu_z]
  have hQ_exp : ((Q : ℝ) : ℂ) *
      ((((A ^ 2 - B ^ 2) / Q : ℝ) : ℂ) + Complex.I * ((2 * A * B / Q : ℝ) : ℂ)) =
      ((A : ℂ) + Complex.I * (B : ℂ)) ^ 2 := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_mul, one_mul, zero_add]
      field_simp [hQ.ne']
    · simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, zero_mul, one_mul, zero_add]
      field_simp [hQ.ne']; ring
  calc
    (((‖z‖ ^ p : ℝ) : ℂ) * (Q : ℂ)) * u ^ p *
        ((((A ^ 2 - B ^ 2) / Q : ℝ) : ℂ) + Complex.I * ((2 * A * B / Q : ℝ) : ℂ))
      = (((‖z‖ ^ p : ℝ) : ℂ) * u ^ p) * ((Q : ℂ) *
          ((((A ^ 2 - B ^ 2) / Q : ℝ) : ℂ) + Complex.I * ((2 * A * B / Q : ℝ) : ℂ))) := by ring
    _ = z ^ p * ((A : ℂ) + Complex.I * (B : ℂ)) ^ 2 := by rw [hz_eq, hQ_exp]

/-- Unique fixed point of `prongSaddlePos p lam j` when `1 ≤ p` and `1 < lam`:
`prongSaddlePos p lam j z = z ↔ z = 0`. -/
theorem prongSaddlePos_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 1 < lam) (j : ℤ)
    (z : ℂ) :
    prongSaddlePos p lam j z = z ↔ z = 0 := by
  constructor
  · intro hfix
    by_contra hz
    have hlam_pos : 0 < lam := by linarith
    have hpow := congrArg (· ^ p) hfix
    rw [prongSaddlePos_pow hp hlam_pos j hz] at hpow
    have hzp_ne : z ^ p ≠ 0 := pow_ne_zero p hz
    have hsq_one : (((lam * ((1 + ((z / (‖z‖ : ℂ)) ^ p).re) / 2) +
          lam⁻¹ * ((1 - ((z / (‖z‖ : ℂ)) ^ p).re) / 2) : ℝ) : ℂ) +
        Complex.I * (((lam⁻¹ - lam) * (((z / (‖z‖ : ℂ)) ^ p).im / 2) : ℝ) : ℂ)) ^ 2 = 1 :=
      mul_left_cancel₀ hzp_ne (hpow.trans (mul_one _).symm)
    set u : ℂ := z / (‖z‖ : ℂ)
    set w : ℂ := u ^ p
    obtain ⟨_, hw_norm⟩ := unit_dir_and_pow_norm p hz
    set A : ℝ := lam * ((1 + w.re) / 2) + lam⁻¹ * ((1 - w.re) / 2)
    set B : ℝ := (lam⁻¹ - lam) * (w.im / 2)
    have hA : 0 < A := unit_weighted_half_pos hlam_pos (inv_pos.mpr hlam_pos) hw_norm
    have him := congrArg Complex.im hsq_one
    simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      zero_mul, one_mul, zero_add, Complex.one_im] at him
    have hB0 : B = 0 := by nlinarith
    have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
    have hdiff_ne : lam⁻¹ - lam ≠ 0 := by linarith
    have hw_im0 : w.im = 0 := by
      have : (lam⁻¹ - lam) * (w.im / 2) = 0 := hB0
      have h1 := (mul_eq_zero.mp this).resolve_left hdiff_ne
      linarith
    have hw_re_sq : w.re ^ 2 = 1 := by
      have := unit_re_sq_add_im_sq hw_norm; rw [hw_im0] at this; linarith
    have hre := congrArg Complex.re hsq_one
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_mul,
      one_mul, zero_add, Complex.one_re] at hre
    rw [show B = 0 from hB0] at hre
    have hA1 : A = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hw_re_sq with hw1 | hwm1
    · have : A = lam := by simp [A, hw1]
      linarith
    · have : A = lam⁻¹ := by simp [A, hwm1]
      linarith
  · rintro rfl; exact prongSaddlePos_zero p lam j

end ProngSaddleAlgebra

section ProngSaddleIndices

/-- **Boundary circle degree of `prongSaddlePos` with zero prong rotation.** For every `2 ≤ p`,
`1 < lam`, and `(p : ℤ) ∣ j`, the normalized displacement map
`w ↦ (prongSaddlePos p lam j w - w) / ‖...‖` on `Circle` has mapping degree `1 - (p : ℤ)`. -/
theorem circleDegree_prongSaddlePos_zero_rot {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 1 < lam)
    {j : ℤ} (hj : (p : ℤ) ∣ j) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖prongSaddlePos p lam j w - w‖⁻¹ : ℝ) • (prongSaddlePos p lam j w - w)) :
    u.circleDegree = 1 - (p : ℤ) := by
  have hp1 : 1 ≤ p := by omega
  have hlam0 : 0 < lam := by linarith
  have hg₀ : Continuous (fun w : Circle ↦ prongSaddlePos p lam j w - w) :=
    ((continuous_prongSaddlePos hp1 hlam0 j).comp continuous_subtype_val).sub
      continuous_subtype_val
  have hne₀ : ∀ w : Circle, prongSaddlePos p lam j w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((prongSaddlePos_eq_self_iff hp1 hlam j w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu]
  set n : ℤ := 1 - (p : ℤ)
  have hg₁ : Continuous (fun w : Circle ↦ ((w ^ n : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_zpow n)
  have hne₁ : ∀ w : Circle, ((w ^ n : Circle) : ℂ) ≠ 0 := fun w ↦ Circle.coe_ne_zero (w ^ n)
  rw [← circleDegree_normalize_zpow n]
  refine circleDegree_normalize_eq_of_linear_ne_zero hg₀ hg₁ hne₀ hne₁ fun t w hzero ↦ ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h01 : 0 < 1 - (t : ℝ) ∨ 0 < (t : ℝ) := by
    by_cases ht : (t : ℝ) = 0
    · left; linarith
    · right; exact lt_of_le_of_ne ht0 (Ne.symm ht)
  set φ : ℝ := (p : ℝ) * θ / 2
  set Q : ℝ := lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2
  set R : ℝ := Q ^ ((1 : ℝ) / (p : ℝ))
  set δ : ℝ := 2 * saddleDeflection lam φ / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hQpos : 0 < Q := by
    have hmin : 0 < min (lam ^ 2) (lam⁻¹ ^ 2) :=
      lt_min (sq_pos_of_pos hlam0) (sq_pos_of_pos (inv_pos.mpr hlam0))
    have h1 : min (lam ^ 2) (lam⁻¹ ^ 2) * Real.cos φ ^ 2 ≤ lam ^ 2 * Real.cos φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (lam ^ 2) (lam⁻¹ ^ 2) * Real.sin φ ^ 2 ≤ lam⁻¹ ^ 2 * Real.sin φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hRpos : 0 < R := Real.rpow_pos_of_pos hQpos _
  have hpos0 : prongSaddlePos p lam j (Circle.exp θ : ℂ) =
      ((R : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + δ : ℝ) : ℂ)) := by
    rw [prongSaddlePos_eq_zero_rot hp1 lam hj, prongSaddlePos_circleExp, Int.cast_zero,
      mul_zero, add_zero]
  have hce : (Circle.exp θ : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Circle.coe_exp, mul_comm]
  have hpow_n : (((Circle.exp θ) ^ n : Circle) : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ)) := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, ← Complex.exp_add]
    congr 1; simp only [n, φ]; push_cast; ring
  have hfact : Complex.exp (Complex.I * (θ : ℂ)) *
      ((1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
        (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ))) = 0 := by
    have hmul : Complex.exp (Complex.I * (θ : ℂ)) *
        ((1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
          (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ))) =
        (1 - (t : ℝ)) • (prongSaddlePos p lam j (Circle.exp θ : ℂ) - (Circle.exp θ : ℂ)) +
          (t : ℝ) • (((Circle.exp θ) ^ n : Circle) : ℂ) := by
      rw [hpos0, hce, hpow_n, Complex.real_smul, Complex.real_smul, Complex.real_smul,
        Complex.real_smul]
      have hexp : Complex.exp (Complex.I * ((θ + δ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (δ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hmul]; exact hzero
  have hcomb : (1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
      (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (Complex.exp_ne_zero _)
  have hcomb_im := congrArg Complex.im hcomb
  have hcomb_re := congrArg Complex.re hcomb
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.one_im, sub_zero,
    (exp_I_re_im _).2, Real.sin_neg, Complex.zero_im] at hcomb_im
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re,
    (exp_I_re_im _).1, Real.cos_neg, Complex.zero_re] at hcomb_re
  have hδ_lt : δ < π / 2 := by
    have h1 : saddleDeflection lam φ < π / 2 := Real.arctan_lt_pi_div_two _
    by_cases hs : 0 ≤ saddleDeflection lam φ
    · have : δ ≤ 2 * saddleDeflection lam φ / 2 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_two hp2
      linarith
    · have : δ < 0 := div_neg_of_neg_of_pos (by linarith) hp_pos
      linarith [Real.pi_pos]
  have hδ_gt : -(π / 2) < δ := by
    have h1 : -(π / 2) < saddleDeflection lam φ := Real.neg_pi_div_two_lt_arctan _
    by_cases hs : 0 ≤ saddleDeflection lam φ
    · have : 0 ≤ δ := div_nonneg (by linarith) hp_pos.le; linarith [Real.pi_pos]
    · have hdiv : saddleDeflection lam φ ≤ δ := by rw [le_div_iff₀ hp_pos]; nlinarith
      linarith
  have hinv_lt : lam⁻¹ < lam := (inv_lt_one_of_one_lt₀ hlam).trans hlam
  have hden : 0 < lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2 := by
    have hmin : 0 < min lam lam⁻¹ := lt_min hlam0 (inv_pos.mpr hlam0)
    have h1 : min lam lam⁻¹ * Real.cos φ ^ 2 ≤ lam * Real.cos φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min lam lam⁻¹ * Real.sin φ ^ 2 ≤ lam⁻¹ * Real.sin φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    nlinarith [Real.cos_sq_add_sin_sq φ]
  rcases lt_trichotomy (Real.sin (2 * φ)) 0 with hsin_neg | hsin_zero | hsin_pos
  · have hsc_neg : Real.sin φ * Real.cos φ < 0 := by linarith [Real.sin_two_mul φ]
    have hsd_pos : 0 < saddleDeflection lam φ := by
      rw [saddleDeflection_def, Real.arctan_pos]
      exact div_pos (by rw [mul_assoc]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hinv_lt) hsc_neg)
        hden
    have hδ_pos : 0 < δ := div_pos (by linarith) hp_pos
    have h1 : 0 < R * Real.sin δ :=
      mul_pos hRpos (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos]))
    have h2 : 0 < -Real.sin (2 * φ) := neg_pos.mpr hsin_neg
    rcases h01 with h1t | h2t <;> nlinarith
  · have hsc0 : Real.sin φ * Real.cos φ = 0 := by linarith [Real.sin_two_mul φ]
    have hδ0 : δ = 0 := by
      simp only [δ, saddleDeflection_def]
      rw [mul_assoc (lam⁻¹ - lam), hsc0, mul_zero, zero_div, Real.arctan_zero, mul_zero, zero_div]
    rw [hδ0, Real.cos_zero, mul_one] at hcomb_re
    rcases mul_eq_zero.mp hsc0 with hsin0 | hcos0
    · have hcos2 : Real.cos φ ^ 2 = 1 := by
        have hsc := Real.cos_sq_add_sin_sq φ; rw [hsin0] at hsc; linarith
      have hcos2φ : Real.cos (2 * φ) = 1 := by rw [Real.cos_two_mul, hcos2]; ring
      have hR_gt : 1 < R := by
        simp only [R, Q]
        rw [hcos2, hsin0, zero_pow two_ne_zero, mul_zero, add_zero, mul_one]
        exact Real.one_lt_rpow (by nlinarith) (by positivity)
      rw [hcos2φ] at hcomb_re
      rcases h01 with h1t | h2t <;> nlinarith
    · have hsin2 : Real.sin φ ^ 2 = 1 := by
        have hsc := Real.cos_sq_add_sin_sq φ; rw [hcos0] at hsc; linarith
      have hcos2φ : Real.cos (2 * φ) = -1 := by rw [Real.cos_two_mul, hcos0]; ring
      have hR_lt : R < 1 := by
        simp only [R, Q]
        rw [hcos0, hsin2, zero_pow two_ne_zero, mul_zero, zero_add, mul_one]
        have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam0
        have hinv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
        exact Real.rpow_lt_one (sq_nonneg _) (by nlinarith) (by positivity)
      rw [hcos2φ] at hcomb_re
      rcases h01 with h1t | h2t <;> nlinarith
  · have hsc_pos : 0 < Real.sin φ * Real.cos φ := by linarith [Real.sin_two_mul φ]
    have hsd_neg : saddleDeflection lam φ < 0 := by
      rw [saddleDeflection_def, Real.arctan_lt_zero]
      exact div_neg_of_neg_of_pos
        (by rw [mul_assoc]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hinv_lt) hsc_pos) hden
    have hδ_neg : δ < 0 := div_neg_of_neg_of_pos (by linarith) hp_pos
    have hsinδ_neg : Real.sin δ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hδ_neg) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    have h1 : R * Real.sin δ < 0 := mul_neg_of_pos_of_neg hRpos hsinδ_neg
    have h2 : -Real.sin (2 * φ) < 0 := neg_neg_of_pos hsin_pos
    rcases h01 with h1t | h2t <;> nlinarith

/-- **Intrinsic Poincaré–Hopf fixed-point index of `prongSaddlePos` with zero prong rotation.**
For every `2 ≤ p`, `1 < lam`, and `(p : ℤ) ∣ j`, the local index of
`z ↦ prongSaddlePos p lam j z - z` at `0` equals `1 - (p : ℤ)`. -/
theorem vectorFieldIndex_prongSaddlePos_zero_rot {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 1 < lam)
    {j : ℤ} (hj : (p : ℤ) ∣ j) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((prongSaddlePos p lam j z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model
          ((continuous_prongSaddlePos (by omega) (by linarith) j).sub continuous_id))
        (0 : ℂ) =
      1 - (p : ℤ) := by
  rw [vectorFieldIndex_zero_eq_normalize
    ((continuous_prongSaddlePos (by omega) (by linarith) j).sub continuous_id)
    (fun z ↦ by
      change prongSaddlePos p lam j z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact prongSaddlePos_eq_self_iff (by omega) hlam j z)]
  exact circleDegree_prongSaddlePos_zero_rot hp hlam hj _ (fun _ ↦ rfl)

/-- **Boundary circle degree of `prongSaddlePos` with nonzero prong rotation.** For every `2 ≤ p`,
`1 < lam`, and `¬ (p : ℤ) ∣ j`, the normalized displacement map
`w ↦ (prongSaddlePos p lam j w - w) / ‖...‖` on `Circle` has mapping degree `1`. -/
theorem circleDegree_prongSaddlePos_nonzero_rot {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 1 < lam)
    {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖prongSaddlePos p lam j w - w‖⁻¹ : ℝ) • (prongSaddlePos p lam j w - w)) :
    u.circleDegree = 1 := by
  have hp1 : 1 ≤ p := by omega
  have hlam0 : 0 < lam := by linarith
  have hg₀ : Continuous (fun w : Circle ↦ prongSaddlePos p lam j w - w) :=
    ((continuous_prongSaddlePos hp1 hlam0 j).comp continuous_subtype_val).sub
      continuous_subtype_val
  have hne₀ : ∀ w : Circle, prongSaddlePos p lam j w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((prongSaddlePos_eq_self_iff hp1 hlam j w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu, ← circleDegree_normalize_neg_id]
  refine circleDegree_normalize_eq_of_linear_ne_zero hg₀ continuous_subtype_val.neg hne₀
    (fun w ↦ neg_ne_zero.mpr (Circle.coe_ne_zero w)) fun t w hzero ↦ ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have hsimp : (1 - (t : ℝ)) • prongSaddlePos p lam j (Circle.exp θ : ℂ) = (Circle.exp θ : ℂ) := by
    change (1 - (t : ℝ)) • (prongSaddlePos p lam j (Circle.exp θ : ℂ) - (Circle.exp θ : ℂ)) +
      (t : ℝ) • (-(Circle.exp θ : ℂ)) = 0 at hzero
    rw [Complex.real_smul, Complex.real_smul] at hzero
    rw [Complex.real_smul]; push_cast at hzero ⊢; linear_combination hzero
  rw [prongSaddlePos_circleExp, Circle.coe_exp] at hsimp
  have ht1_nn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  set φ : ℝ := (p : ℝ) * θ / 2
  set Q : ℝ := lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2
  set R : ℝ := Q ^ ((1 : ℝ) / (p : ℝ))
  have hQpos : 0 < Q := by
    have hmin : 0 < min (lam ^ 2) (lam⁻¹ ^ 2) :=
      lt_min (sq_pos_of_pos hlam0) (sq_pos_of_pos (inv_pos.mpr hlam0))
    have h1 : min (lam ^ 2) (lam⁻¹ ^ 2) * Real.cos φ ^ 2 ≤ lam ^ 2 * Real.cos φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (lam ^ 2) (lam⁻¹ ^ 2) * Real.sin φ ^ 2 ≤ lam⁻¹ ^ 2 * Real.sin φ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hQpos _
  set α : ℝ := (2 * saddleDeflection lam φ + 2 * π * (j : ℝ)) / (p : ℝ)
  have hnorm_eq : (1 - (t : ℝ)) * R = 1 := by
    have hn := congrArg norm hsimp
    rw [norm_smul, Real.norm_of_nonneg ht1_nn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le,
      show Complex.I * ((θ + α : ℝ) : ℂ) = ((θ + α : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    exact hn
  have hexp_eq : Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    have hsplit_exp : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul : (((1 - (t : ℝ)) * R : ℝ) : ℂ) *
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (α : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← hsplit_exp, Complex.ofReal_mul, mul_assoc]
      simpa only [Complex.real_smul] using hsimp
    rw [hnorm_eq, Complex.ofReal_one, one_mul] at hmul
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans (mul_one _).symm)
  have hexpC : Circle.exp α = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, mul_comm (α : ℂ) Complex.I]
    exact hexp_eq
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexpC
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hmul_p : 2 * saddleDeflection lam φ + 2 * π * (j : ℝ) =
      (m : ℝ) * (2 * π) * (p : ℝ) := by
    have h1 := congrArg (· * (p : ℝ)) hm; dsimp only [α] at h1
    field_simp [hp_pos.ne'] at h1; linarith
  have hdiff : 2 * saddleDeflection lam φ =
      (((p : ℤ) * m - j : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have hne_int : (p : ℤ) * m - j ≠ 0 := fun h0 ↦
    hj ⟨m, by have : (p : ℤ) * m = j := sub_eq_zero.mp h0; linarith⟩
  have habs_ge : (1 : ℝ) ≤ |(((p : ℤ) * m - j : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne_int
  have habs_def : |2 * saddleDeflection lam φ| < π :=
    abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (((lam⁻¹ - lam) * Real.sin φ *
      Real.cos φ) / (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2)), saddleDeflection_def lam φ],
      by linarith [Real.arctan_lt_pi_div_two (((lam⁻¹ - lam) * Real.sin φ *
        Real.cos φ) / (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2)),
        saddleDeflection_def lam φ]⟩
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs_def
  nlinarith [Real.pi_pos]

/-- **Intrinsic Poincaré–Hopf fixed-point index of `prongSaddlePos` with nonzero prong rotation.**
For every `2 ≤ p`, `1 < lam`, and `¬ (p : ℤ) ∣ j`, the local index of
`z ↦ prongSaddlePos p lam j z - z` at `0` equals `1`. -/
theorem vectorFieldIndex_prongSaddlePos_nonzero_rot {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 1 < lam)
    {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((prongSaddlePos p lam j z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model
          ((continuous_prongSaddlePos (by omega) (by linarith) j).sub continuous_id))
        (0 : ℂ) = 1 := by
  rw [vectorFieldIndex_zero_eq_normalize
    ((continuous_prongSaddlePos (by omega) (by linarith) j).sub continuous_id)
    (fun z ↦ by
      change prongSaddlePos p lam j z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact prongSaddlePos_eq_self_iff (by omega) hlam j z)]
  exact circleDegree_prongSaddlePos_nonzero_rot hp hlam hj _ (fun _ ↦ rfl)

/-- Concrete odd-prong witness (`p = 3`, `j = 0`): a `3`-prong orientation-preserving affine saddle
fixing all three prongs has Poincaré–Hopf fixed-point index `-2` at `0`. -/
theorem vectorFieldIndex_threeProngSaddle_zero_rot {lam : ℝ} (hlam : 1 < lam) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((prongSaddlePos 3 lam 0 z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model
          ((continuous_prongSaddlePos (by decide) (by linarith) 0).sub continuous_id))
        (0 : ℂ) = -2 := by
  simpa using vectorFieldIndex_prongSaddlePos_zero_rot (p := 3) (by decide) hlam (j := 0)
    (dvd_zero 3)

/-- Concrete odd-prong witness (`p = 3`, `j = 1`): a `3`-prong orientation-preserving affine saddle
cyclically rotating its three prongs by `2π / 3` has Poincaré–Hopf fixed-point index `1` at `0`. -/
theorem vectorFieldIndex_threeProngSaddle_one_rot {lam : ℝ} (hlam : 1 < lam) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((prongSaddlePos 3 lam 1 z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model
          ((continuous_prongSaddlePos (by decide) (by linarith) 1).sub continuous_id))
        (0 : ℂ) = 1 :=
  vectorFieldIndex_prongSaddlePos_nonzero_rot (p := 3) (by decide) hlam (j := 1) (by decide)

end ProngSaddleIndices

end Dynamics

end
