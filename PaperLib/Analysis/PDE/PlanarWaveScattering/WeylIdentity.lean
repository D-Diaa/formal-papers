module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weyl Spherical-to-Plane-Wave Identity

This module establishes the Weyl spherical-to-plane-wave angular-spectrum representation for the
outgoing 3D Helmholtz fundamental solution and the static Newtonian potential under standard Lean
axioms:

$$\frac{e^{i \kappa \sqrt{x^2 + y^2 + z^2}}}{\sqrt{x^2 + y^2 + z^2}}
  = \frac{i}{2\pi} \iint_{\mathbb{R}^2}
    \frac{e^{i (k_x x + k_y y + k_z |z|)}}{k_z}\,\mathrm{d}k_x\,\mathrm{d}k_y
  \qquad (z \neq 0,\ \kappa \ge 0),$$

where $k_z = \sqrt{\kappa^2 - (k_x^2 + k_y^2)}$ in the propagating disk $k_x^2 + k_y^2 \le \kappa^2$
and $k_z = i\sqrt{k_x^2 + k_y^2 - \kappa^2}$ in the evanescent exterior
$k_x^2 + k_y^2 > \kappa^2$.

The development proceeds in four stages:
1. **Complex longitudinal wavenumber and regularized Yukawa branch**: explicit Cartesian square root
   $w_\varepsilon(k_x, k_y) = \sqrt{k_x^2 + k_y^2 + (\varepsilon - i\kappa)^2}$ with
   $\mathrm{Re}\,w_\varepsilon > 0$ for $\varepsilon > 0$, sharp norm and high-frequency
   coercivity bounds, and the limiting absorption limit $w_\varepsilon \to -i k_z$ as
   $\varepsilon \to 0^+$ away from the resonant circle $k_x^2 + k_y^2 = \kappa^2$.
2. **Complex Lorentzian 1D Fourier inversion**: evaluation of
   $\int_{\mathbb{R}} e^{i \xi z} (\xi^2 + w^2)^{-1}\,\mathrm{d}\xi = (\pi / w) e^{-w |z|}$
   for $\mathrm{Re}\,w > 0$ via 1D Fourier inversion on $t \mapsto e^{-w |t|}$.
3. **3D Yukawa–Helmholtz Fourier transform**: $L^1(\mathbb{R}^3)$ and $L^2(\mathbb{R}^3)$
   integrability of $K_{\varepsilon,\kappa}(r) = e^{(-\varepsilon + i\kappa)\|r\|} / \|r\|$ and its
   3D physics Fourier transform $4\pi / (\|\xi\|^2 + (\varepsilon - i\kappa)^2)$.
4. **Weyl identities**: cylinder truncation, 3D $L^2$ Bochner–Plancherel inversion, and continuity
   off $\{z = 0\}$ give the regularized Yukawa–Weyl identity for $\varepsilon > 0$; dominated
   convergence with a polar integrable majorant as $\varepsilon \to 0^+$ yields Weyl's Helmholtz
   identity for $\kappa \ge 0$ and its static $\kappa = 0$ Newtonian potential specialization.

## Main definitions

* `PaperLib.Fourier.weylLongitudinal`: complex longitudinal wavenumber $k_z$ across propagating
  and evanescent regimes.
* `PaperLib.Fourier.yukawaBranch`: regularized right-half-plane Yukawa square-root branch
  $w_\varepsilon$.
* `PaperLib.Fourier.yukawaKernel3D`: regularized 3D Yukawa–Helmholtz outgoing fundamental kernel
  $K_{\varepsilon,\kappa}$.

## Main results

* `PaperLib.Fourier.weylLongitudinal_apply`, `PaperLib.Fourier.weylLongitudinal_sq`,
  `PaperLib.Fourier.weylLongitudinal_ne_zero`: evaluation, dispersion relation, and nonvanishing
  off the resonant circle.
* `PaperLib.Fourier.yukawaBranch_apply`, `PaperLib.Fourier.yukawaBranch_sq`,
  `PaperLib.Fourier.yukawaBranch_re_pos`, `PaperLib.Fourier.yukawaBranch_ne_zero`,
  `PaperLib.Fourier.norm_yukawaBranch_sq`, `PaperLib.Fourier.sq_sub_le_norm_yukawaBranch_pow_four`,
  `PaperLib.Fourier.abs_sub_le_norm_yukawaBranch_sq`,
  `PaperLib.Fourier.sqrt_abs_sub_le_norm_yukawaBranch`, `PaperLib.Fourier.le_norm_yukawaBranch`,
  `PaperLib.Fourier.highFreq_re_yukawaBranch`, `PaperLib.Fourier.tendsto_yukawaBranch_nhdsGT_zero`:
  regularized Yukawa branch bounds, high-frequency decay, and limiting absorption limit.
* `PaperLib.Fourier.integrable_cexp_I_mul_div_sq_add_sq`,
  `PaperLib.Fourier.integral_cexp_I_mul_div_sq_add_sq`: complex Lorentzian Fourier inversion for
  $\mathrm{Re}\,w > 0$.
* `PaperLib.Fourier.yukawaKernel3D_apply`, `PaperLib.Fourier.integrable_yukawaKernel3D`,
  `PaperLib.Fourier.memLp_two_yukawaKernel3D`, `PaperLib.Fourier.fourierPhys_yukawaKernel3D`:
  integrability, $L^2$ membership, and 3D Fourier transform of the Yukawa–Helmholtz kernel.
* `PaperLib.Fourier.weyl_yukawa_eq_integral`, `PaperLib.Fourier.weyl_spherical_wave_eq_integral`,
  `PaperLib.Fourier.weyl_newtonian_potential_eq_integral`: regularized Yukawa–Weyl identity, Weyl's
  outgoing Helmholtz identity, and the static Newtonian potential representation.

## References

* Hermann Weyl, *Ausbreitung elektromagnetischer Wellen über einem ebenen Leiter*,
  Annalen der Physik **365** (1919), 481–500.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace PaperLib.Fourier

/-! ### Part 1: Complex Longitudinal Wavenumber & Regularized Yukawa Branch -/

section Wavenumber

/-- Complex longitudinal wavenumber `k_z(kx, ky)` for wavenumber `κ`:
`√(κ² - (kx² + ky²))` in the propagating disk `kx² + ky² ≤ κ²`, and
`i √((kx² + ky²) - κ²)` in the evanescent exterior `kx² + ky² > κ²`. -/
def weylLongitudinal (κ kx ky : ℝ) : ℂ :=
  if kx ^ 2 + ky ^ 2 ≤ κ ^ 2 then (Real.sqrt (κ ^ 2 - (kx ^ 2 + ky ^ 2)) : ℂ)
  else Complex.I * (Real.sqrt ((kx ^ 2 + ky ^ 2) - κ ^ 2) : ℂ)

/-- Evaluation formula for `weylLongitudinal`. -/
theorem weylLongitudinal_apply (κ kx ky : ℝ) :
    weylLongitudinal κ kx ky =
      if kx ^ 2 + ky ^ 2 ≤ κ ^ 2 then (Real.sqrt (κ ^ 2 - (kx ^ 2 + ky ^ 2)) : ℂ)
      else Complex.I * (Real.sqrt ((kx ^ 2 + ky ^ 2) - κ ^ 2) : ℂ) := by
  rfl

/-- Dispersion relation `(weylLongitudinal κ kx ky) ^ 2 = κ ^ 2 - (kx ^ 2 + ky ^ 2)`. -/
@[simp]
theorem weylLongitudinal_sq (κ kx ky : ℝ) :
    (weylLongitudinal κ kx ky) ^ 2 = ((κ ^ 2 - (kx ^ 2 + ky ^ 2) : ℝ) : ℂ) := by
  rw [weylLongitudinal_apply]; split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
  · have hlt : κ ^ 2 < kx ^ 2 + ky ^ 2 := not_le.mp h
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hlt.le)]
    push_cast; ring

/-- Away from the resonant circle `kx ^ 2 + ky ^ 2 = κ ^ 2`, `weylLongitudinal κ kx ky` is
nonzero. -/
theorem weylLongitudinal_ne_zero {κ kx ky : ℝ} (hne : kx ^ 2 + ky ^ 2 ≠ κ ^ 2) :
    weylLongitudinal κ kx ky ≠ 0 := by
  intro hz; have hsq := congrArg (· ^ 2) hz
  rw [weylLongitudinal_sq, zero_pow two_ne_zero] at hsq
  exact hne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsq)).symm

/-- Explicit right-half-plane square root branch of
`((kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * ε * κ : ℝ) : ℂ)`
for Yukawa regularization `ε > 0`. -/
def yukawaBranch (ε κ kx ky : ℝ) : ℂ :=
  let u : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2
  let v : ℝ := -2 * ε * κ
  let R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  let p : ℝ := Real.sqrt ((R + u) / 2)
  let q : ℝ := v / (2 * p)
  (p : ℂ) + Complex.I * (q : ℂ)

/-- Evaluation formula for `yukawaBranch`. -/
theorem yukawaBranch_apply (ε κ kx ky : ℝ) :
    yukawaBranch ε κ kx ky =
      let u : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2
      let v : ℝ := -2 * ε * κ
      let R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
      let p : ℝ := Real.sqrt ((R + u) / 2)
      let q : ℝ := v / (2 * p)
      (p : ℂ) + Complex.I * (q : ℂ) := by
  rfl

private lemma yukawa_radicand_pos {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    0 < Real.sqrt ((kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2) ^ 2 + (-2 * ε * κ) ^ 2) +
      (kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2) := by
  set u : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2; set v : ℝ := -2 * ε * κ
  set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  by_cases hκ : κ = 0
  · subst hκ
    have hu : 0 < u := by dsimp [u]; linarith [sq_nonneg kx, sq_nonneg ky, sq_pos_of_pos hε]
    linarith [Real.sqrt_nonneg (u ^ 2 + v ^ 2)]
  · have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hε.ne') hκ
    have habs : |u| < R := (Real.sqrt_sq_eq_abs u).symm ▸
      Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hv))
    linarith [neg_le_abs u]

/-- For `ε > 0`, the real part of `yukawaBranch ε κ kx ky` is strictly positive. -/
theorem yukawaBranch_re_pos {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    0 < (yukawaBranch ε κ kx ky).re := by
  rw [yukawaBranch_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
  exact Real.sqrt_pos.mpr (half_pos (yukawa_radicand_pos hε κ kx ky))

/-- For `ε > 0`, `yukawaBranch ε κ kx ky` is nonzero. -/
theorem yukawaBranch_ne_zero {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    yukawaBranch ε κ kx ky ≠ 0 := fun h ↦
  lt_irrefl 0 (h ▸ yukawaBranch_re_pos hε κ kx ky)

/-- Squaring identity for `yukawaBranch` when `ε > 0`:
`(yukawaBranch ε κ kx ky) ^ 2 = (kx ^ 2 + ky ^ 2 : ℂ) + (ε - i κ) ^ 2`. -/
theorem yukawaBranch_sq {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    (yukawaBranch ε κ kx ky) ^ 2 =
      ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2 := by
  rw [yukawaBranch_apply]
  set u : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2; set v : ℝ := -2 * ε * κ
  set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2); set p : ℝ := Real.sqrt ((R + u) / 2)
  set q : ℝ := v / (2 * p)
  have hRu : 0 < R + u := yukawa_radicand_pos hε κ kx ky
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (half_pos hRu)
  have hp_sq : p ^ 2 = (R + u) / 2 := Real.sq_sqrt (half_pos hRu).le
  have hR_sq : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have h2pq : 2 * p * q = v := by change 2 * p * (v / (2 * p)) = v; field_simp [hp_pos.ne']
  have hv2 : (-2) ^ 2 * ε ^ 2 * κ ^ 2 = (R - u) * (R + u) := by dsimp [v] at hR_sq; linarith
  have hq_sq : q ^ 2 = (R - u) / 2 := by
    change (-2 * ε * κ / (2 * p)) ^ 2 = (R - u) / 2
    rw [div_pow, mul_pow, mul_pow, mul_pow, hp_sq, hv2]; field_simp [hRu.ne']
  have hcomplex : ((p : ℂ) + Complex.I * (q : ℂ)) ^ 2 = (u : ℂ) + Complex.I * (v : ℂ) := by
    rw [show u = p ^ 2 - q ^ 2 by linarith, ← h2pq]
    push_cast; linear_combination (q : ℂ) ^ 2 * Complex.I_sq
  rw [hcomplex]; dsimp [u, v]; push_cast; linear_combination -(κ : ℂ) ^ 2 * Complex.I_sq

/-- Exact squared norm formula for `yukawaBranch` when `ε > 0`. -/
theorem norm_yukawaBranch_sq {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    ‖yukawaBranch ε κ kx ky‖ ^ 2 =
      Real.sqrt ((kx ^ 2 + ky ^ 2 - κ ^ 2) ^ 2 +
        2 * ε ^ 2 * (kx ^ 2 + ky ^ 2 + κ ^ 2) + ε ^ 4) := by
  rw [← norm_pow, yukawaBranch_sq hε]
  set a : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2; set b : ℝ := -2 * ε * κ
  have hrew : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2 =
      (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [a, b]; push_cast; linear_combination (κ : ℂ) ^ 2 * Complex.I_sq
  rw [hrew, Complex.norm_add_mul_I]; congr 1; dsimp [a, b]; ring

private lemma norm_yukawaBranch_pow_four {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    ‖yukawaBranch ε κ kx ky‖ ^ 4 =
      (kx ^ 2 + ky ^ 2 - κ ^ 2) ^ 2 + 2 * ε ^ 2 * (kx ^ 2 + ky ^ 2 + κ ^ 2) + ε ^ 4 := by
  rw [show ‖yukawaBranch ε κ kx ky‖ ^ 4 = (‖yukawaBranch ε κ kx ky‖ ^ 2) ^ 2 by ring,
    norm_yukawaBranch_sq hε, Real.sq_sqrt (by positivity)]

/-- Fourth-power lower bound `(kx ^ 2 + ky ^ 2 - κ ^ 2) ^ 2 ≤ ‖yukawaBranch ε κ kx ky‖ ^ 4`. -/
theorem sq_sub_le_norm_yukawaBranch_pow_four {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    (kx ^ 2 + ky ^ 2 - κ ^ 2) ^ 2 ≤ ‖yukawaBranch ε κ kx ky‖ ^ 4 := by
  rw [norm_yukawaBranch_pow_four hε]
  linarith [show 0 ≤ 2 * ε ^ 2 * (kx ^ 2 + ky ^ 2 + κ ^ 2) + ε ^ 4 by positivity]

/-- Quadratic lower bound `|kx ^ 2 + ky ^ 2 - κ ^ 2| ≤ ‖yukawaBranch ε κ kx ky‖ ^ 2`. -/
theorem abs_sub_le_norm_yukawaBranch_sq {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    |kx ^ 2 + ky ^ 2 - κ ^ 2| ≤ ‖yukawaBranch ε κ kx ky‖ ^ 2 :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    ((sq_sub_le_norm_yukawaBranch_pow_four hε κ kx ky).trans_eq (by ring)) (sq_nonneg _))

/-- Square-root lower bound `Real.sqrt |kx ^ 2 + ky ^ 2 - κ ^ 2| ≤ ‖yukawaBranch ε κ kx ky‖`. -/
theorem sqrt_abs_sub_le_norm_yukawaBranch {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    Real.sqrt |kx ^ 2 + ky ^ 2 - κ ^ 2| ≤ ‖yukawaBranch ε κ kx ky‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _, abs_sub_le_norm_yukawaBranch_sq hε κ kx ky⟩

/-- Uniform regularization lower bound `ε ≤ ‖yukawaBranch ε κ kx ky‖` for `ε > 0`. -/
theorem le_norm_yukawaBranch {ε : ℝ} (hε : 0 < ε) (κ kx ky : ℝ) :
    ε ≤ ‖yukawaBranch ε κ kx ky‖ := by
  have h4 : ε ^ 4 ≤ ‖yukawaBranch ε κ kx ky‖ ^ 4 := by
    rw [norm_yukawaBranch_pow_four hε]
    linarith [show 0 ≤ (kx ^ 2 + ky ^ 2 - κ ^ 2) ^ 2 +
      2 * ε ^ 2 * (kx ^ 2 + ky ^ 2 + κ ^ 2) by positivity]
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h4

/-- High-frequency coercivity bound: when `kx ^ 2 + ky ^ 2 ≥ 2 * κ ^ 2 + 1` and `ε > 0`,
`(yukawaBranch ε κ kx ky).re ≥ (1 / Real.sqrt 2) * Real.sqrt (kx ^ 2 + ky ^ 2)`. -/
theorem highFreq_re_yukawaBranch {ε : ℝ} (hε : 0 < ε) {κ kx ky : ℝ}
    (hfreq : 2 * κ ^ 2 + 1 ≤ kx ^ 2 + ky ^ 2) :
    (1 / Real.sqrt 2) * Real.sqrt (kx ^ 2 + ky ^ 2) ≤ (yukawaBranch ε κ kx ky).re := by
  rw [yukawaBranch_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
  set u : ℝ := kx ^ 2 + ky ^ 2 - κ ^ 2 + ε ^ 2; set v : ℝ := -2 * ε * κ
  set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  have huR : u ≤ R := (le_abs_self u).trans ((Real.sqrt_sq_eq_abs u).symm ▸
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v)))
  have hhalf : (kx ^ 2 + ky ^ 2) / 2 ≤ (R + u) / 2 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε; dsimp [u] at huR ⊢; linarith
  have hsq := Real.sqrt_le_sqrt hhalf
  rwa [Real.sqrt_div (by positivity), div_eq_mul_inv, ← one_div, mul_comm] at hsq

/-- Limiting absorption limit: for `0 ≤ κ` and `kx ^ 2 + ky ^ 2 ≠ κ ^ 2`, as `ε → 0⁺`,
`yukawaBranch ε κ kx ky` converges to `-Complex.I * weylLongitudinal κ kx ky`. -/
theorem tendsto_yukawaBranch_nhdsGT_zero {κ kx ky : ℝ} (hκ : 0 ≤ κ)
    (hne : kx ^ 2 + ky ^ 2 ≠ κ ^ 2) :
    Tendsto (fun ε ↦ yukawaBranch ε κ kx ky) (𝓝[>] 0)
      (𝓝 (-Complex.I * weylLongitudinal κ kx ky)) := by
  set s : ℝ := kx ^ 2 + ky ^ 2
  let u : ℝ → ℝ := fun ε ↦ s - κ ^ 2 + ε ^ 2; let v : ℝ → ℝ := fun ε ↦ -2 * ε * κ
  let R : ℝ → ℝ := fun ε ↦ Real.sqrt ((u ε) ^ 2 + (v ε) ^ 2)
  let p : ℝ → ℝ := fun ε ↦ Real.sqrt ((R ε + u ε) / 2)
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 (s - κ ^ 2)) := by
    have h : Continuous u := by dsimp [u]; fun_prop
    simpa [u] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous v := by dsimp [v]; fun_prop
    simpa [v] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 |s - κ ^ 2|) := by
    simpa [R, Real.sqrt_sq_eq_abs] using ((hu_lim.pow 2).add (hv_lim.pow 2)).sqrt
  have hp_lim : Tendsto p (𝓝[>] 0) (𝓝 (Real.sqrt ((|s - κ ^ 2| + (s - κ ^ 2)) / 2))) :=
    ((hR_lim.add hu_lim).div_const 2).sqrt
  rcases hne.lt_or_gt with hlt | hgt
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (by rintro rfl; linarith [show 0 ≤ s by positivity])
    have habs : |s - κ ^ 2| = κ ^ 2 - s := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    have hp_zero : Tendsto p (𝓝[>] 0) (𝓝 0) := by simpa [habs] using hp_lim
    let q' : ℝ → ℝ := fun ε ↦ Real.sqrt ((R ε - u ε) / 2)
    have hq'_lim : Tendsto q' (𝓝[>] 0) (𝓝 (Real.sqrt (κ ^ 2 - s))) := by
      have heq : (|s - κ ^ 2| - (s - κ ^ 2)) / 2 = κ ^ 2 - s := by rw [habs]; ring
      simpa [q', heq] using ((hR_lim.sub hu_lim).div_const 2).sqrt
    have hev_eq : (fun ε ↦ yukawaBranch ε κ kx ky) =ᶠ[𝓝[>] 0]
        fun ε ↦ (p ε : ℂ) + Complex.I * ((-q' ε : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [yukawaBranch_apply]
      change (p ε : ℂ) + Complex.I * ((v ε / (2 * p ε) : ℝ) : ℂ) =
        (p ε : ℂ) + Complex.I * ((-q' ε : ℝ) : ℂ)
      congr 3
      have hRu_pos : 0 < R ε + u ε := yukawa_radicand_pos hε κ kx ky
      have hp_pos : 0 < p ε := Real.sqrt_pos.mpr (half_pos hRu_pos)
      have hR_sq : (R ε) ^ 2 = (u ε) ^ 2 + (v ε) ^ 2 := Real.sq_sqrt (by positivity)
      have hprod : 2 * p ε * q' ε = -v ε := by
        have hmul : p ε * q' ε = Real.sqrt (((R ε + u ε) / 2) * ((R ε - u ε) / 2)) := by
          dsimp [p, q']; rw [← Real.sqrt_mul (half_pos hRu_pos).le]
        have hrad_eq : ((R ε + u ε) / 2) * ((R ε - u ε) / 2) = (-v ε / 2) ^ 2 := by
          have : (R ε + u ε) * (R ε - u ε) = (v ε) ^ 2 := by linarith
          linarith
        rw [mul_assoc, hmul, hrad_eq, Real.sqrt_sq (by dsimp [v]; nlinarith)]; ring
      rw [div_eq_iff (mul_ne_zero two_ne_zero hp_pos.ne')]; linarith
    refine Tendsto.congr' hev_eq.symm ?_
    have htarget : -Complex.I * weylLongitudinal κ kx ky =
        ((0 : ℝ) : ℂ) + Complex.I * ((-Real.sqrt (κ ^ 2 - s) : ℝ) : ℂ) := by
      rw [weylLongitudinal_apply]; split_ifs with hle
      · push_cast; ring
      · exact absurd hlt.le hle
    rw [htarget]
    exact (Complex.continuous_ofReal.tendsto 0).comp hp_zero |>.add
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hq'_lim.neg))
  · have habs : |s - κ ^ 2| = s - κ ^ 2 := abs_of_pos (sub_pos.mpr hgt)
    have hp_lim' : Tendsto p (𝓝[>] 0) (𝓝 (Real.sqrt (s - κ ^ 2))) := by
      have heq : (|s - κ ^ 2| + (s - κ ^ 2)) / 2 = s - κ ^ 2 := by rw [habs]; ring
      simpa [heq] using hp_lim
    have hp_pos_lim : 0 < Real.sqrt (s - κ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
    have hq_lim : Tendsto (fun ε ↦ v ε / (2 * p ε)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv := Tendsto.div hv_lim (tendsto_const_nhds.mul hp_lim')
        (mul_ne_zero two_ne_zero hp_pos_lim.ne')
      rw [zero_div] at hdiv; exact hdiv.congr fun _ ↦ rfl
    have htarget : -Complex.I * weylLongitudinal κ kx ky =
        (Real.sqrt (s - κ ^ 2) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
      rw [weylLongitudinal_apply]; split_ifs with hle
      · exact absurd hgt (not_lt.mpr hle)
      · rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; simp; rfl
    rw [htarget]
    exact (Complex.continuous_ofReal.tendsto _).comp hp_lim' |>.add
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp hq_lim))

end Wavenumber

/-! ### Part 2: Complex Lorentzian 1D Fourier Inversion -/

section ComplexLorentzian

private lemma norm_sq_add_sq_ge_of_re_pos {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    w.re ^ 2 * (x ^ 2 + w.re ^ 2) ≤ 2 * ‖w‖ ^ 2 * ‖(x : ℂ) ^ 2 + w ^ 2‖ := by
  set a : ℝ := w.re; set b : ℝ := w.im
  have hnorm_sq : ‖(x : ℂ) ^ 2 + w ^ 2‖ ^ 2 =
      ((x - b) ^ 2 + a ^ 2) * ((x + b) ^ 2 + a ^ 2) := by
    have hre : ((x : ℂ) ^ 2 + w ^ 2).re = x ^ 2 + a ^ 2 - b ^ 2 := by simp [a, b, sq]; ring
    have him : ((x : ℂ) ^ 2 + w ^ 2).im = 2 * a * b := by simp [a, b, sq]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have h1 : a ^ 2 * (x ^ 2 + a ^ 2) ≤ 2 * (b ^ 2 + a ^ 2) * ((x - b) ^ 2 + a ^ 2) := by
    nlinarith [sq_nonneg (x - b), sq_nonneg (x - 2 * b), sq_nonneg b, sq_nonneg a]
  have h2 : a ^ 2 * (x ^ 2 + a ^ 2) ≤ 2 * (b ^ 2 + a ^ 2) * ((x + b) ^ 2 + a ^ 2) := by
    nlinarith [sq_nonneg (x + b), sq_nonneg (x + 2 * b), sq_nonneg b, sq_nonneg a]
  have hsq : (a ^ 2 * (x ^ 2 + a ^ 2)) ^ 2 ≤
      (2 * (b ^ 2 + a ^ 2) * ‖(x : ℂ) ^ 2 + w ^ 2‖) ^ 2 := by
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [mul_pow, mul_pow, hnorm_sq]; linarith
  have hw_sq : b ^ 2 + a ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [a, b]; ring
  rw [hw_sq] at hsq; exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma sq_add_sq_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    (x : ℂ) ^ 2 + w ^ 2 ≠ 0 := fun h ↦ by
  have hle := norm_sq_add_sq_ge_of_re_pos hw x; rw [h, norm_zero, mul_zero] at hle
  linarith [show 0 < w.re ^ 2 * (x ^ 2 + w.re ^ 2) by positivity]

/-- For any complex parameter `w` with `0 < w.re` and any `z : ℝ`, the oscillatory complex
Lorentzian `ξ ↦ exp (i ξ z) / (ξ ^ 2 + w ^ 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cexp_I_mul_div_sq_add_sq {w : ℂ} (hw : 0 < w.re) (z : ℝ) :
    Integrable
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * ((ξ * z : ℝ) : ℂ)) / ((ξ : ℂ) ^ 2 + w ^ 2)) := by
  have hinv : Integrable (fun ξ : ℝ ↦ (2 * ‖w‖ ^ 2 / w.re ^ 2) * (ξ ^ 2 + w.re ^ 2)⁻¹) :=
    (TauCeti.integrable_inv_sq_add_sq hw.ne').const_mul _
  have hcont : Continuous
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * ((ξ * z : ℝ) : ℂ)) / ((ξ : ℂ) ^ 2 + w ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (sq_add_sq_ne_zero_of_re_pos hw)
  refine hinv.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * ((ξ * z : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((ξ * z : ℝ) : ℂ) = ((ξ * z : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_div, hexp, div_le_iff₀ (norm_pos_iff.mpr (sq_add_sq_ne_zero_of_re_pos hw ξ))]
  have hreal_pos : 0 < ξ ^ 2 + w.re ^ 2 := by positivity
  calc
    (1 : ℝ) = (w.re ^ 2 * (ξ ^ 2 + w.re ^ 2)) / (w.re ^ 2 * (ξ ^ 2 + w.re ^ 2)) := by
      field_simp [hw.ne']
    _ ≤ (2 * ‖w‖ ^ 2 * ‖(ξ : ℂ) ^ 2 + w ^ 2‖) / (w.re ^ 2 * (ξ ^ 2 + w.re ^ 2)) :=
      div_le_div_of_nonneg_right (norm_sq_add_sq_ge_of_re_pos hw ξ) (by positivity)
    _ = (2 * ‖w‖ ^ 2 / w.re ^ 2) * (ξ ^ 2 + w.re ^ 2)⁻¹ * ‖(ξ : ℂ) ^ 2 + w ^ 2‖ := by
      field_simp [hw.ne', hreal_pos.ne']

private lemma fourier_cexp_neg_mul_abs {w : ℂ} (hw : 0 < w.re) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ Complex.exp (-w * Complex.ofReal |t|)) η =
      2 * w / (((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2) := by
  rw [Real.fourier_eq']; let b : ℝ := -2 * Real.pi * η
  have hrew : (∫ t : ℝ, Complex.exp (((-2 * Real.pi * ⟪t, η⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        Complex.exp (-w * Complex.ofReal |t|)) =
      ∫ t : ℝ, Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (-w * Complex.ofReal |t|) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [b]; rw [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 2; push_cast; ring
  rw [hrew]
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) * Complex.exp (-w * Complex.ofReal |t|)) := by
    refine (TauCeti.integrable_exp_neg_mul_abs hw).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
    have hexp1 : ‖Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
      rw [show (b : ℂ) * (t : ℂ) * Complex.I = ((b * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp (-w * Complex.ofReal |t|)‖ = Real.exp (-(w.re * |t|)) := by
      rw [Complex.norm_exp]; simp [neg_mul]
    rw [norm_mul, hexp1, one_mul, hexp2]
  let c₁ : ℂ := w + (b : ℂ) * Complex.I; let c₂ : ℂ := -w + (b : ℂ) * Complex.I
  have hm : EqOn
      (fun t : ℝ ↦ Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (-w * Complex.ofReal |t|))
      (fun t : ℝ ↦ Complex.exp (c₁ * (t : ℂ))) (Iic 0) := fun t ht ↦ by
    have habs : Complex.ofReal |t| = -(t : ℂ) := by
      rw [abs_of_nonpos (mem_Iic.mp ht), Complex.ofReal_neg]
    dsimp only [c₁]; rw [habs, ← Complex.exp_add]; congr 1; ring
  have hp : EqOn
      (fun t : ℝ ↦ Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (-w * Complex.ofReal |t|))
      (fun t : ℝ ↦ Complex.exp (c₂ * (t : ℂ))) (Ioi 0) := fun t ht ↦ by
    have habs : Complex.ofReal |t| = (t : ℂ) := by rw [abs_of_pos (mem_Ioi.mp ht)]
    dsimp only [c₂]; rw [habs, ← Complex.exp_add]; congr 1; ring
  have hc₁_re : 0 < c₁.re := by simp [c₁, hw]
  have hc₂_re : c₂.re < 0 := by simp [c₂, hw]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc₁_re; exact lt_irrefl 0 hc₁_re
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc₂_re; exact lt_irrefl 0 hc₂_re
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun measurableSet_Iic hm, setIntegral_congr_fun measurableSet_Ioi hp,
    integral_exp_mul_complex_Iic hc₁_re, integral_exp_mul_complex_Ioi hc₂_re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden_ne : ((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
    sq_add_sq_ne_zero_of_re_pos hw (2 * Real.pi * η)
  have hprod : c₁ * c₂ = -(((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2) := by
    dsimp [c₁, c₂, b]; push_cast
    linear_combination (2 * (Real.pi : ℂ) * (η : ℂ)) ^ 2 * Complex.I_sq
  have hsum : c₂ - c₁ = -2 * w := by dsimp [c₁, c₂]; ring
  field_simp [hc₁_ne, hc₂_ne, hden_ne]
  rw [← sub_eq_add_neg, hsum,
    show -2 * w * (((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2) =
      -(((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2) * (2 * w) by ring,
    ← hprod]; ring

/-- **Complex Lorentzian 1D Fourier inversion**: for any `w : ℂ` with `0 < w.re` and any `z : ℝ`,
`∫ ξ : ℝ, exp (i ξ z) / (ξ ^ 2 + w ^ 2) = (π / w) * exp (-w |z|)`. -/
theorem integral_cexp_I_mul_div_sq_add_sq {w : ℂ} (hw : 0 < w.re) (z : ℝ) :
    ∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ * z : ℝ) : ℂ)) / ((ξ : ℂ) ^ 2 + w ^ 2) =
      (Real.pi / w) * Complex.exp (-w * Complex.ofReal |z|) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-w * Complex.ofReal |t|)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int : Integrable f := by
    refine (TauCeti.integrable_exp_neg_mul_abs hw).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
    have hexp : ‖Complex.exp (-w * Complex.ofReal |t|)‖ = Real.exp (-(w.re * |t|)) := by
      rw [Complex.norm_exp]; simp [neg_mul]
    dsimp [f]; rw [hexp]
  have hFf_int : Integrable (𝓕 f) := by
    have h0 := (integrable_cexp_I_mul_div_sq_add_sq hw 0).comp_mul_left'
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have h0' : Integrable (fun η : ℝ ↦ 1 / (((2 * Real.pi * η : ℝ) : ℂ) ^ 2 + w ^ 2)) :=
      h0.congr (.of_forall fun η ↦ by simp)
    refine (h0'.const_mul (2 * w)).congr (.of_forall fun η ↦ ?_)
    rw [fourier_cexp_neg_mul_abs hw η]; ring
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) z
  rw [Real.fourierInv_eq'] at hinv
  let H : ℝ → ℂ := fun ξ ↦
    (2 * w) * (Complex.exp (Complex.I * ((ξ * z : ℝ) : ℂ)) / ((ξ : ℂ) ^ 2 + w ^ 2))
  have hrew :
      (∫ η : ℝ, Complex.exp (((2 * Real.pi * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f η) =
        ∫ η : ℝ, H (2 * Real.pi * η) := by
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only [f, H]
    rw [smul_eq_mul, fourier_cexp_neg_mul_abs hw η, RCLike.inner_apply, starRingEnd_apply,
      star_trivial]
    have hexp : ((2 * Real.pi * (z * η) : ℝ) : ℂ) * Complex.I =
        Complex.I * (((2 * Real.pi * η) * z : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]; ring
  rw [hrew, Measure.integral_comp_mul_left H (2 * Real.pi),
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul, integral_const_mul] at hinv
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * w) = w / Real.pi := by
    push_cast; field_simp [hpi_ne]
  rw [← mul_assoc, hcoeff] at hinv
  have hmul := congrArg (fun u : ℂ ↦ (Real.pi / w) * u) hinv
  have hcancel : (Real.pi / w) * (w / Real.pi) = 1 := by field_simp [hw_ne, hpi_ne]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

private lemma integral_inv_sq_add_sq_real {a : ℝ} (ha : 0 < a) :
    ∫ ξ : ℝ, (ξ ^ 2 + a ^ 2)⁻¹ = Real.pi / a := by
  have hlor := congrArg Complex.re
    (integral_cexp_I_mul_div_sq_add_sq (w := (a : ℂ)) (by simp [ha]) 0)
  have h1 : (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ * 0 : ℝ) : ℂ)) /
        ((ξ : ℂ) ^ 2 + (a : ℂ) ^ 2)) =
      ((∫ ξ : ℝ, (ξ ^ 2 + a ^ 2)⁻¹ : ℝ) : ℂ) :=
    (integral_congr_ae (.of_forall fun ξ ↦ by simp)).trans integral_ofReal
  rw [h1, Complex.ofReal_re] at hlor
  simpa [← Complex.ofReal_div] using hlor

end ComplexLorentzian

/-! ### Part 3: 3D Yukawa–Helmholtz Fourier Transform -/

section YukawaKernel3D

/-- Regularized 3D Yukawa–Helmholtz outgoing fundamental kernel
`K_{ε,κ}(r) = exp ((-ε + i κ) ‖r‖) / ‖r‖` for `r ≠ 0` and `0` at `r = 0`. -/
def yukawaKernel3D (ε κ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if r = 0 then 0
  else Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (‖r‖ : ℂ)) / (‖r‖ : ℂ)

/-- Evaluation formula for `yukawaKernel3D`. -/
theorem yukawaKernel3D_apply (ε κ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    yukawaKernel3D ε κ r =
      if r = 0 then 0
      else Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (‖r‖ : ℂ)) / (‖r‖ : ℂ) := by
  rfl

private lemma measurable_yukawaKernel3D (ε κ : ℝ) : Measurable (yukawaKernel3D ε κ) := by
  have hfun : yukawaKernel3D ε κ = fun r : EuclideanSpace ℝ (Fin 3) ↦
      if r = 0 then 0
      else Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (‖r‖ : ℂ)) / (‖r‖ : ℂ) := rfl
  rw [hfun]; exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma norm_yukawaKernel3D_le (ε κ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    ‖yukawaKernel3D ε κ r‖ ≤ Real.exp (-ε * ‖r‖) / ‖r‖ := by
  rw [yukawaKernel3D_apply]; split_ifs with hr
  · simp [hr]
  · rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg r)]
    have hre : (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (‖r‖ : ℂ)).re = -ε * ‖r‖ := by simp
    rw [hre]

/-- For `ε > 0`, `yukawaKernel3D ε κ` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_yukawaKernel3D {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    Integrable (yukawaKernel3D ε κ) := by
  have hrad : Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-ε * ‖r‖) / ‖r‖) volume := by
    rw [integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3)) volume
      (f := fun t : ℝ ↦ Real.exp (-ε * t) / t), finrank_euclideanSpace_fin]
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hε).congr_fun ?_ measurableSet_Ioi
    intro t (ht : 0 < t); dsimp only; rw [smul_eq_mul, pow_one, ← neg_mul]; field_simp [ht.ne']
  exact hrad.mono' (measurable_yukawaKernel3D ε κ).aestronglyMeasurable
    (.of_forall (norm_yukawaKernel3D_le ε κ))

/-- For `ε > 0`, `yukawaKernel3D ε κ` belongs to `L²(EuclideanSpace ℝ (Fin 3))`. -/
theorem memLp_two_yukawaKernel3D {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    MemLp (yukawaKernel3D ε κ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_yukawaKernel3D ε κ).aestronglyMeasurable]
  have hrad : Integrable
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(2 * ε * ‖r‖)) / ‖r‖ ^ 2) volume := by
    rw [integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3)) volume
      (f := fun t : ℝ ↦ Real.exp (-(2 * ε * t)) / t ^ 2), finrank_euclideanSpace_fin]
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * ε)).congr_fun
      ?_ measurableSet_Ioi
    intro t (ht : 0 < t); dsimp only; rw [smul_eq_mul, pow_zero, one_mul]; field_simp [ht.ne']
  refine hrad.mono' ((measurable_yukawaKernel3D ε κ).norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖yukawaKernel3D ε κ r‖ ^ 2 ≤ (Real.exp (-ε * ‖r‖) / ‖r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_yukawaKernel3D_le ε κ r) 2
    _ = Real.exp (-(2 * ε * ‖r‖)) / ‖r‖ ^ 2 := by rw [div_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma integrableOn_cexp_neg_add_I_mul_Ioi {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (((-ε : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)))
      (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hre : (((-ε : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)).re = -ε * t := by simp
  rw [Complex.norm_exp, hre]

private lemma fourierPhys_yukawaKernel3D_ne_zero {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    ∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪r, ξ⟫_ℝ : ℂ)) * yukawaKernel3D ε κ r =
      ((4 * Real.pi : ℝ) : ℂ) /
        (((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2) := by
  let g : ℝ → ℂ := fun t ↦
    if t = 0 then 0
    else Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (t : ℂ)) / (t : ℂ)
  have hker_app : ∀ r : EuclideanSpace ℝ (Fin 3), yukawaKernel3D ε κ r = g ‖r‖ := fun r ↦ by
    rw [yukawaKernel3D_apply]; simp [g]
  have hg_int : Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ g ‖r‖) volume :=
    (funext hker_app) ▸ integrable_yukawaKernel3D hε κ
  have hrad := MeasureTheory.fourierPhys_radial_finThree hg_int hξ
  simp_rw [← hker_app] at hrad; rw [hrad]
  let c₁ : ℂ := (-ε : ℂ) + Complex.I * ((κ + ‖ξ‖ : ℝ) : ℂ)
  let c₂ : ℂ := (-ε : ℂ) + Complex.I * ((κ - ‖ξ‖ : ℝ) : ℂ)
  have hc₁_re : c₁.re < 0 := by simp [c₁, hε]
  have hc₂_re : c₂.re < 0 := by simp [c₂, hε]
  have hint₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (c₁ * (t : ℂ))) (Ioi 0) :=
    integrableOn_cexp_neg_add_I_mul_Ioi hε (κ + ‖ξ‖)
  have hint₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (c₂ * (t : ℂ))) (Ioi 0) :=
    integrableOn_cexp_neg_add_I_mul_Ioi hε (κ - ‖ξ‖)
  have hcongr : EqOn (fun t : ℝ ↦ g t * (Real.sin (t * ‖ξ‖) : ℂ) * (t : ℂ))
      (fun t : ℝ ↦
        (1 / (2 * Complex.I)) * (Complex.exp (c₁ * (t : ℂ)) - Complex.exp (c₂ * (t : ℂ))))
      (Ioi 0) := by
    intro t (ht : 0 < t); dsimp only [g]; split_ifs with h0
    · exact absurd h0 ht.ne'
    · have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hsin : (Real.sin (t * ‖ξ‖) : ℂ) =
          (Complex.exp (Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ))) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : ((t * ‖ξ‖ : ℝ) : ℂ) * Complex.I = Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ) := by ring
        have h2 : -((t * ‖ξ‖ : ℝ) : ℂ) * Complex.I = -Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ) := by ring
        rw [h1, h2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hexp1 : Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (t : ℂ)) *
          Complex.exp (Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ)) = Complex.exp (c₁ * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [c₁]; push_cast; ring
      have hexp2 : Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (t : ℂ)) *
          Complex.exp (-Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ)) = Complex.exp (c₂ * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [c₂]; push_cast; ring
      rw [hsin, ← hexp1, ← hexp2]; field_simp [ht_c, Complex.I_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint₁ hint₂, integral_exp_mul_complex_Ioi hc₁_re,
    integral_exp_mul_complex_Ioi hc₂_re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc₁_re; exact lt_irrefl 0 hc₁_re
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc₂_re; exact lt_irrefl 0 hc₂_re
  have hξ_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  have hden_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2 ≠ 0 := by
    simpa using sq_add_sq_ne_zero_of_re_pos
      (by simp [hε] : 0 < ((ε : ℂ) - Complex.I * (κ : ℂ)).re) ‖ξ‖
  have hprod : c₁ * c₂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2 := by
    dsimp [c₁, c₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdiff : c₁ - c₂ = 2 * Complex.I * (‖ξ‖ : ℂ) := by dsimp [c₁, c₂]; push_cast; ring
  have hcomb : -1 / c₁ - -1 / c₂ = (c₁ - c₂) / (c₁ * c₂) := by
    field_simp [hc₁_ne, hc₂_ne]; ring
  rw [hcomb, hdiff, hprod]; push_cast; field_simp [hξ_ne, Complex.I_ne_zero, hden_ne]

/-- **3D Yukawa–Helmholtz Fourier transform**: for `ε > 0`, `κ : ℝ`, and
`ξ : EuclideanSpace ℝ (Fin 3)`,
`∫ r, exp (-i ⟪r, ξ⟫) * yukawaKernel3D ε κ r = 4π / (‖ξ‖² + (ε - i κ)²)`. -/
theorem fourierPhys_yukawaKernel3D {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪r, ξ⟫_ℝ : ℂ)) * yukawaKernel3D ε κ r =
      ((4 * Real.pi : ℝ) : ℂ) /
        (((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ
    let L : EuclideanSpace ℝ (Fin 3) → ℂ := fun η ↦
      ∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪r, η⟫_ℝ : ℂ)) * yukawaKernel3D ε κ r
    have hL_cont : Continuous L := by
      refine continuous_of_dominated (bound := fun r ↦ ‖yukawaKernel3D ε κ r‖)
        (fun η ↦ ((integrable_yukawaKernel3D hε κ).bdd_mul (c := 1) (by fun_prop)
          (.of_forall fun r ↦ ?_)).aestronglyMeasurable)
        (fun η ↦ .of_forall fun r ↦ ?_) (integrable_yukawaKernel3D hε κ).norm
        (.of_forall fun r ↦ by fun_prop)
      · rw [show -Complex.I * (⟪r, η⟫_ℝ : ℂ) = ((-⟪r, η⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · rw [norm_mul, show -Complex.I * (⟪r, η⟫_ℝ : ℂ) =
            ((-⟪r, η⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    let R : EuclideanSpace ℝ (Fin 3) → ℂ := fun η ↦
      ((4 * Real.pi : ℝ) : ℂ) / (((‖η‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2)
    have hR_cont : Continuous R := continuous_const.div (by fun_prop) fun η ↦ by
      simpa using sq_add_sq_ne_zero_of_re_pos
        (by simp [hε] : 0 < ((ε : ℂ) - Complex.I * (κ : ℂ)).re) ‖η‖
    let seq : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun n ↦ EuclideanSpace.single 0 (1 / ((n : ℝ) + 1))
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n h ↦
      one_div_ne_zero (Nat.cast_add_one_ne_zero n)
        (by simpa [seq] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : (fun n : ℕ ↦ ‖seq n - 0‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
        ext n; simp only [sub_zero, seq, PiLp.norm_single, Real.norm_eq_abs]
        exact abs_of_pos (by positivity)
      rw [hnorm]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique ((hL_cont.tendsto 0).comp hseq_tend)
      (((hR_cont.tendsto 0).comp hseq_tend).congr fun n ↦
        (fourierPhys_yukawaKernel3D_ne_zero hε κ (hseq_ne n)).symm)
  · exact fourierPhys_yukawaKernel3D_ne_zero hε κ hξ

end YukawaKernel3D

/-! ### Part 4: Weyl's Spherical-to-Plane-Wave Identity -/

section WeylIdentity

private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma norm_euclideanTwo (u : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (u 0 ^ 2 + u 1 ^ 2) = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private def spaceEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans
      MeasurableEquiv.prodComm)

private lemma spaceEquiv_apply (r : EuclideanSpace ℝ (Fin 3)) :
    spaceEquiv r = ((r 0, r 1), r 2) := rfl

private lemma spaceEquiv_symm_apply (p : (ℝ × ℝ) × ℝ) :
    spaceEquiv.symm p = WithLp.toLp 2 ![p.1.1, p.1.2, p.2] := by
  apply spaceEquiv.injective; rw [spaceEquiv.apply_symm_apply, spaceEquiv_apply]; rfl

private lemma measurePreserving_spaceEquiv : MeasurePreserving spaceEquiv volume volume := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  refine hswap.comp (((MeasurePreserving.id volume).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))))

private lemma inner_spaceEquiv_symm (p : (ℝ × ℝ) × ℝ) (q : (ℝ × ℝ) × ℝ) :
    ⟪spaceEquiv.symm p, spaceEquiv.symm q⟫_ℝ = p.1.1 * q.1.1 + p.1.2 * q.1.2 + p.2 * q.2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [spaceEquiv_symm_apply]; ring

private lemma norm_spaceEquiv_symm (p : (ℝ × ℝ) × ℝ) :
    ‖spaceEquiv.symm p‖ = Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), spaceEquiv_symm_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private def yukawaIntegrand (ε κ x y z : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
    yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z|) / yukawaBranch ε κ p.1 p.2

private lemma continuous_yukawaBranch {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ yukawaBranch ε κ p.1 p.2) := by
  have hrew : (fun p : ℝ × ℝ ↦ yukawaBranch ε κ p.1 p.2) = fun p : ℝ × ℝ ↦
      ((Real.sqrt ((Real.sqrt ((p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 + ε ^ 2) ^ 2 + (-2 * ε * κ) ^ 2) +
        (p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 + ε ^ 2)) / 2) : ℝ) : ℂ) +
      Complex.I * (((-2 * ε * κ) / (2 * Real.sqrt ((Real.sqrt ((p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 +
        ε ^ 2) ^ 2 + (-2 * ε * κ) ^ 2) + (p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 + ε ^ 2)) / 2)) : ℝ) : ℂ) := by
    ext p; rw [yukawaBranch_apply]
  rw [hrew]
  refine Continuous.add (by fun_prop) (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  refine continuous_const.div (by fun_prop) fun p ↦ ?_
  have hpos : 0 < Real.sqrt ((Real.sqrt ((p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 + ε ^ 2) ^ 2 +
      (-2 * ε * κ) ^ 2) + (p.1 ^ 2 + p.2 ^ 2 - κ ^ 2 + ε ^ 2)) / 2) :=
    Real.sqrt_pos.mpr (half_pos (yukawa_radicand_pos hε κ p.1 p.2))
  positivity

private lemma norm_yukawaIntegrand_eq (ε κ x y z : ℝ) (p : ℝ × ℝ) :
    ‖yukawaIntegrand ε κ x y z p‖ =
      Real.exp (-(yukawaBranch ε κ p.1 p.2).re * |z|) / ‖yukawaBranch ε κ p.1 p.2‖ := by
  dsimp only [yukawaIntegrand]; rw [norm_div, Complex.norm_exp]; congr 2
  have hre : (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
      yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z|).re =
      -(yukawaBranch ε κ p.1 p.2).re * |z| := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]; ring
  exact hre

private lemma integrable_exp_neg_mul_sqrt_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) volume := by
  rw [← measurePreserving_planeEquiv.integrable_comp_emb planeEquiv.measurableEmbedding]
  have hcomp :
      ((fun p : ℝ × ℝ ↦ Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ∘ planeEquiv) =
        fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(a * ‖u‖)) := by
    ext u; change Real.exp (-a * Real.sqrt (u 0 ^ 2 + u 1 ^ 2)) = Real.exp (-(a * ‖u‖))
    rw [norm_euclideanTwo u, neg_mul]
  rw [hcomp]; exact TauCeti.integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin 2)) volume ha

private lemma integrable_yukawaIntegrand_of_pos {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(yukawaBranch ε κ p.1 p.2).re * c) / ‖yukawaBranch ε κ p.1 p.2‖) volume := by
  set a : ℝ := c / Real.sqrt 2; have ha : 0 < a := by positivity
  set C : ℝ := ε⁻¹ * Real.exp (a * Real.sqrt (2 * κ ^ 2 + 1))
  have hmaj : Integrable (fun p : ℝ × ℝ ↦ C * Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      volume := (integrable_exp_neg_mul_sqrt_sq_add_sq ha).const_mul C
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      Real.exp (-(yukawaBranch ε κ p.1 p.2).re * c) / ‖yukawaBranch ε κ p.1 p.2‖) :=
    Continuous.div (Real.continuous_exp.comp
      ((Complex.continuous_re.comp (continuous_yukawaBranch hε κ)).neg.mul continuous_const))
      (continuous_yukawaBranch hε κ).norm
      fun p ↦ norm_ne_zero_iff.mpr (yukawaBranch_ne_zero hε κ p.1 p.2)
  refine hmaj.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  have hinv : (‖yukawaBranch ε κ p.1 p.2‖)⁻¹ ≤ ε⁻¹ :=
    (inv_le_inv₀ (norm_pos_iff.mpr (yukawaBranch_ne_zero hε κ p.1 p.2)) hε).mpr
      (le_norm_yukawaBranch hε κ p.1 p.2)
  by_cases hfreq : 2 * κ ^ 2 + 1 ≤ p.1 ^ 2 + p.2 ^ 2
  · have hre := highFreq_re_yukawaBranch hε hfreq
    have hexp : Real.exp (-(yukawaBranch ε κ p.1 p.2).re * c) ≤
        Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := Real.exp_le_exp.mpr (by
      rw [show -a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) =
        -(c * (1 / Real.sqrt 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) by dsimp [a]; ring,
        neg_mul, neg_le_neg_iff, mul_comm _ c]
      exact mul_le_mul_of_nonneg_left hre hc.le)
    exact (mul_le_mul hinv hexp (Real.exp_pos _).le (inv_nonneg.mpr hε.le)).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (inv_nonneg.mpr hε.le) (Real.one_le_exp (by positivity)))
        (Real.exp_pos _).le)
  · have hlt : p.1 ^ 2 + p.2 ^ 2 < 2 * κ ^ 2 + 1 := not_le.mp hfreq
    have hexp1 : Real.exp (-(yukawaBranch ε κ p.1 p.2).re * c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [yukawaBranch_re_pos hε κ p.1 p.2])
    have hexp2 : 1 ≤ Real.exp (a * Real.sqrt (2 * κ ^ 2 + 1)) *
        Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hlt.le])
    exact (mul_le_mul hinv hexp1 (Real.exp_pos _).le (inv_nonneg.mpr hε.le)).trans (by
      rw [mul_one, show C * Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) =
        ε⁻¹ * (Real.exp (a * Real.sqrt (2 * κ ^ 2 + 1)) *
          Real.exp (-a * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) by dsimp [C]; ring]
      exact le_mul_of_one_le_right (inv_nonneg.mpr hε.le) hexp2)

private lemma continuous_yukawaIntegrand {ε : ℝ} (hε : 0 < ε) (κ x y z : ℝ) :
    Continuous (yukawaIntegrand ε κ x y z) :=
  Continuous.div (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).sub
      ((continuous_yukawaBranch hε κ).mul continuous_const)))
    (continuous_yukawaBranch hε κ) (fun p ↦ yukawaBranch_ne_zero hε κ p.1 p.2)

private lemma integrable_yukawaIntegrand {ε : ℝ} (hε : 0 < ε) (κ x y : ℝ)
    {z : ℝ} (hz : z ≠ 0) :
    Integrable (yukawaIntegrand ε κ x y z) volume :=
  (integrable_yukawaIntegrand_of_pos hε κ (abs_pos.mpr hz)).mono'
    (continuous_yukawaIntegrand hε κ x y z).aestronglyMeasurable
    (.of_forall fun p ↦ (norm_yukawaIntegrand_eq ε κ x y z p).le)

private lemma mem_box_of_sq_add_sq_le {M : ℕ} {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℝ) ^ 2) :
    p ∈ Icc (-(M : ℝ)) (M : ℝ) ×ˢ Icc (-(M : ℝ)) (M : ℝ) :=
  ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]) (Nat.cast_nonneg M),
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.1]) (Nat.cast_nonneg M)⟩

private lemma bochnerFourierInv_cyl_eq {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (M : ℕ) (x y z : ℝ) :
    let Khat : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) •
        (((4 * Real.pi : ℝ) : ℂ) /
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2))
    let cyl : Set (EuclideanSpace ℝ (Fin 3)) := { ξ | (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤ (M : ℝ) ^ 2 }
    let D : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℝ) ^ 2 }
    Integrable (cyl.indicator Khat) volume ∧
      bochnerFourierInv (cyl.indicator Khat) (spaceEquiv.symm ((x, y), z)) =
        (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, D.indicator (yukawaIntegrand ε κ x y z) p := by
  intro Khat cyl D
  have hD_meas : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  let F : (ℝ × ℝ) × ℝ → ℂ := fun q ↦
    D.indicator (fun p : ℝ × ℝ ↦
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        (((4 * Real.pi : ℝ) : ℂ) /
          (((q.2 : ℝ) : ℂ) ^ 2 + (yukawaBranch ε κ p.1 p.2) ^ 2))) q.1
  have hF_eq : (fun q : (ℝ × ℝ) × ℝ ↦ (cyl.indicator Khat) (spaceEquiv.symm q)) = F := by
    ext ⟨p, kz⟩
    have hmem : spaceEquiv.symm (p, kz) ∈ cyl ↔ p ∈ D := by simp [cyl, D, spaceEquiv_symm_apply]
    by_cases hp : p ∈ D
    · rw [indicator_of_mem (hmem.mpr hp)]; dsimp only [F, Khat]
      rw [indicator_of_mem hp, Complex.real_smul, spaceEquiv_symm_apply, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      simp only [show (![p.1, p.2, kz] 0) = p.1 from rfl, show (![p.1, p.2, kz] 1) = p.2 from rfl,
        show (![p.1, p.2, kz] 2) = kz from rfl, Real.norm_eq_abs, sq_abs]
      rw [yukawaBranch_sq hε]; push_cast; ring_nf
    · rw [indicator_of_notMem (mt hmem.mp hp)]; dsimp only [F]; rw [indicator_of_notMem hp]
  have hD_fin : volume D < ⊤ := (measure_mono fun _ hp ↦ mem_box_of_sq_add_sq_le hp).trans_lt
    (by rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
  have hF_int : Integrable F (volume.prod volume) := by
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      have hF_rew : F = (D ×ˢ (univ : Set ℝ)).indicator (fun q : (ℝ × ℝ) × ℝ ↦
          (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            (((4 * Real.pi : ℝ) : ℂ) /
              (((q.2 : ℝ) : ℂ) ^ 2 + (yukawaBranch ε κ q.1.1 q.1.2) ^ 2))) := by
        ext ⟨p, kz⟩; by_cases hp : p ∈ D <;> simp [F, hp]
      rw [hF_rew]
      refine AEStronglyMeasurable.indicator ?_ (hD_meas.prod MeasurableSet.univ)
      refine (continuous_const.mul (continuous_const.div ?_ fun q ↦ ?_)).aestronglyMeasurable
      · exact (Complex.continuous_ofReal.comp continuous_snd).pow 2 |>.add
          (((continuous_yukawaBranch hε κ).comp continuous_fst).pow 2)
      · exact sq_add_sq_ne_zero_of_re_pos (yukawaBranch_re_pos hε κ q.1.1 q.1.2) q.2
    rw [integrable_prod_iff hF_meas]
    refine ⟨.of_forall fun p ↦ ?_, ?_⟩
    · by_cases hp : p ∈ D
      · have hslice : (fun kz : ℝ ↦ F (p, kz)) = fun kz : ℝ ↦
            (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((4 * Real.pi : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((kz * 0 : ℝ) : ℂ)) /
                ((kz : ℂ) ^ 2 + (yukawaBranch ε κ p.1 p.2) ^ 2)) := by
          ext kz; dsimp only [F]; rw [indicator_of_mem hp]
          simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_div]; ring
        rw [hslice]
        exact (integrable_cexp_I_mul_div_sq_add_sq (yukawaBranch_re_pos hε κ p.1 p.2) 0).const_mul _
      · rw [show (fun kz : ℝ ↦ F (p, kz)) = 0 from
          funext fun kz ↦ by dsimp only [F]; rw [indicator_of_notMem hp]; rfl]
        exact integrable_zero _ _ _
    · let c₀ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (4 * Real.pi)
      let g : ℝ × ℝ → ℝ := fun p ↦
        c₀ * (2 * ‖yukawaBranch ε κ p.1 p.2‖ ^ 2 / (yukawaBranch ε κ p.1 p.2).re ^ 3) * Real.pi
      have hg_cont : Continuous g :=
        (continuous_const.mul (Continuous.div
          (continuous_const.mul ((continuous_yukawaBranch hε κ).norm.pow 2))
          ((Complex.continuous_re.comp (continuous_yukawaBranch hε κ)).pow 3)
          fun p ↦ pow_ne_zero 3 (yukawaBranch_re_pos hε κ p.1 p.2).ne')).mul continuous_const
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (-(M : ℝ)) (M : ℝ) ×ˢ Icc (-(M : ℝ)) (M : ℝ))).exists_bound_of_continuousOn
        hg_cont.continuousOn
      have hB_int : Integrable (D.indicator fun _ : ℝ × ℝ ↦ B) volume :=
        (integrable_indicator_iff hD_meas).mpr (integrableOn_const (C := B) (hs := hD_fin.ne))
      refine hB_int.mono' hF_meas.norm.integral_prod_right' (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hp : p ∈ D
      · rw [indicator_of_mem hp]
        set w : ℂ := yukawaBranch ε κ p.1 p.2
        have hw_re : 0 < w.re := yukawaBranch_re_pos hε κ p.1 p.2
        have hslice_le : ∫ kz : ℝ, ‖F (p, kz)‖ ≤ g p := by
          have hpt : ∀ kz : ℝ, ‖F (p, kz)‖ ≤
              (c₀ * (2 * ‖w‖ ^ 2 / w.re ^ 2)) * (kz ^ 2 + w.re ^ 2)⁻¹ := by
            intro kz; dsimp only [F]; rw [indicator_of_mem hp]
            have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
            have hden_pos : 0 < ‖(kz : ℂ) ^ 2 + w ^ 2‖ :=
              norm_pos_iff.mpr (sq_add_sq_ne_zero_of_re_pos hw_re kz)
            have hreal_pos : 0 < kz ^ 2 + w.re ^ 2 := by positivity
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              mul_div_assoc', div_le_iff₀ hden_pos]
            exact (le_mul_of_one_le_right hc₀ ((one_le_div (by positivity)).mpr
              (norm_sq_add_sq_ge_of_re_pos hw_re kz))).trans_eq
              (by field_simp [hw_re.ne', hreal_pos.ne'])
          have hint_f : Integrable (fun kz : ℝ ↦ F (p, kz)) := by
            have hslice : (fun kz : ℝ ↦ F (p, kz)) = fun kz : ℝ ↦
                (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((4 * Real.pi : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((kz * 0 : ℝ) : ℂ)) / ((kz : ℂ) ^ 2 + w ^ 2)) := by
              ext kz; dsimp only [F]; rw [indicator_of_mem hp]
              simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_div]; ring
            rw [hslice]; exact (integrable_cexp_I_mul_div_sq_add_sq hw_re 0).const_mul _
          exact (integral_mono hint_f.norm
            ((TauCeti.integrable_inv_sq_add_sq hw_re.ne').const_mul _) hpt).trans_eq
            (by rw [integral_const_mul, integral_inv_sq_add_sq_real hw_re]; dsimp only [g, w]; ring)
        exact hslice_le.trans ((le_abs_self (g p)).trans (hB p (mem_box_of_sq_add_sq_le hp)))
      · rw [indicator_of_notMem hp, show (fun kz : ℝ ↦ ‖F (p, kz)‖) = 0 from
          funext fun kz ↦ by dsimp only [F]; rw [indicator_of_notMem hp, norm_zero]; rfl]
        simp
  have hF_int' : Integrable F volume := by rw [Measure.volume_eq_prod]; exact hF_int
  have hKhatM_int : Integrable (cyl.indicator Khat) volume :=
    (measurePreserving_spaceEquiv.symm.integrable_comp_emb spaceEquiv.symm.measurableEmbedding).mp
      (by simpa [Function.comp_def, hF_eq] using hF_int')
  refine ⟨hKhatM_int, ?_⟩
  rw [bochnerFourierInv_def, finrank_euclideanSpace_fin, Complex.real_smul]
  have htrans := (measurePreserving_spaceEquiv.symm.integral_comp
    spaceEquiv.symm.measurableEmbedding
    (fun ξ ↦ Complex.exp ((⟪ξ, spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
      (cyl.indicator Khat) ξ)).symm
  change (∫ ξ : EuclideanSpace ℝ (Fin 3),
      Complex.exp ((⟪ξ, spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
        (cyl.indicator Khat) ξ) = _ at htrans
  rw [show (fun q : (ℝ × ℝ) × ℝ ↦
      Complex.exp ((⟪spaceEquiv.symm q, spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
        (cyl.indicator Khat) (spaceEquiv.symm q)) =
      fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp ((⟪spaceEquiv.symm q, spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
          F q from funext fun q ↦ by rw [← hF_eq]] at htrans
  have hprod_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      Complex.exp ((⟪spaceEquiv.symm q, spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
        F q) (volume.prod volume) :=
    hF_int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun q ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [htrans, Measure.volume_eq_prod, integral_prod _ hprod_int]
  have houter : (∫ p : ℝ × ℝ, ∫ kz : ℝ,
        Complex.exp ((⟪spaceEquiv.symm (p, kz), spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) * Complex.I) •
          F (p, kz)) =
      ∫ p : ℝ × ℝ,
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((4 * Real.pi : ℝ) : ℂ) *
          (Real.pi : ℂ) * D.indicator (yukawaIntegrand ε κ x y z) p := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp]
      have hinner : (fun kz : ℝ ↦
            Complex.exp ((⟪spaceEquiv.symm (p, kz), spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) *
              Complex.I) • F (p, kz)) =
          fun kz : ℝ ↦
            (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((4 * Real.pi : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((kz * z : ℝ) : ℂ)) /
                ((kz : ℂ) ^ 2 + (yukawaBranch ε κ p.1 p.2) ^ 2)) := by
        ext kz; dsimp only [F]; rw [indicator_of_mem hp, smul_eq_mul, inner_spaceEquiv_symm]
        rw [show ((p.1 * x + p.2 * y + kz * z : ℝ) : ℂ) * Complex.I =
          Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) + Complex.I * ((kz * z : ℝ) : ℂ) by
            push_cast; ring, Complex.exp_add]; ring
      rw [hinner, integral_const_mul,
        integral_cexp_I_mul_div_sq_add_sq (yukawaBranch_re_pos hε κ p.1 p.2) z]
      dsimp only [yukawaIntegrand]
      have hw_ne : yukawaBranch ε κ p.1 p.2 ≠ 0 := yukawaBranch_ne_zero hε κ p.1 p.2
      rw [show Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
        yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z| =
        Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) +
          -yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z| by ring, Complex.exp_add]
      field_simp [hw_ne]
    · rw [indicator_of_notMem hp, show (fun kz : ℝ ↦
        Complex.exp ((⟪spaceEquiv.symm (p, kz), spaceEquiv.symm ((x, y), z)⟫_ℝ : ℂ) *
          Complex.I) • F (p, kz)) = 0 from
        funext fun kz ↦ by dsimp only [F]; rw [indicator_of_notMem hp, smul_zero]; rfl]
      simp
  rw [houter, integral_const_mul, ← mul_assoc]
  congr 1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) =
      ((2 * Real.pi) ^ 3)⁻¹ := by
    rw [← Real.rpow_add h2pi_pos, show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]
  exact_mod_cast (by rw [show (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) *
    (4 * Real.pi) * Real.pi) = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
    (4 * Real.pi ^ 2) by ring, hpow]; field_simp [Real.pi_ne_zero]; ring :
    (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (4 * Real.pi) * Real.pi) =
      1 / (2 * Real.pi))

private lemma continuousAt_yukawaIntegral {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ 2 ≠ 0) :
    ContinuousAt (fun r : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, yukawaIntegrand ε κ (r 0) (r 1) (r 2) p) r₀ := by
  set δ : ℝ := |r₀ 2| / 2; have hδ : 0 < δ := half_pos (abs_pos.mpr hr₀)
  have hint_dom : ContinuousOn
      (fun r : EuclideanSpace ℝ (Fin 3) ↦
        ∫ p : ℝ × ℝ, yukawaIntegrand ε κ (r 0) (r 1) (r 2) p)
      (Metric.ball r₀ δ) := by
    refine continuousOn_of_dominated
      (bound := fun p : ℝ × ℝ ↦
        Real.exp (-(yukawaBranch ε κ p.1 p.2).re * δ) / ‖yukawaBranch ε κ p.1 p.2‖)
      (fun r hr ↦ ?_) (fun r hr ↦ .of_forall fun p ↦ ?_)
      (integrable_yukawaIntegrand_of_pos hε κ hδ) (.of_forall fun p ↦ ?_)
    · have hdist : |r 2 - r₀ 2| < δ := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (r - r₀) 2).trans_lt (mem_ball_iff_norm.mp hr)
      have hr2 : r 2 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, abs_neg] at hdist; dsimp [δ] at hdist; linarith [abs_pos.mpr hr₀]
      exact (integrable_yukawaIntegrand hε κ (r 0) (r 1) hr2).aestronglyMeasurable
    · rw [norm_yukawaIntegrand_eq]
      have hdist : |r 2 - r₀ 2| < δ := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (r - r₀) 2).trans_lt (mem_ball_iff_norm.mp hr)
      have htri : |r₀ 2| - |r 2| ≤ |r 2 - r₀ 2| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (r₀ 2) (r 2)
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (by dsimp [δ] at hdist ⊢; linarith)
          (yukawaBranch_re_pos hε κ p.1 p.2).le)) (norm_nonneg _)
    · refine Continuous.continuousOn (Continuous.div (Complex.continuous_exp.comp ?_)
        continuous_const (fun _ ↦ yukawaBranch_ne_zero hε κ p.1 p.2))
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).add
         (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))))).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))))
  exact (continuousOn_const.mul hint_dom).continuousAt (Metric.ball_mem_nhds r₀ hδ)

/-- **Regularized Yukawa–Weyl identity**: for `ε > 0`, `κ : ℝ`, and `(x, y, z) : ℝ × ℝ × ℝ`
with `z ≠ 0`, `exp ((-ε + i κ) √(x² + y² + z²)) / √(x² + y² + z²)` equals
`(1 / (2π)) ∬ exp (i(kx x + ky y) - w |z|) / w`. -/
theorem weyl_yukawa_eq_integral {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {x y z : ℝ} (hz : z ≠ 0) :
    Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ p : ℝ × ℝ,
          Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
            yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z|) /
          yukawaBranch ε κ p.1 p.2 := by
  let K : EuclideanSpace ℝ (Fin 3) → ℂ := yukawaKernel3D ε κ
  have hK₁ : Integrable K volume := integrable_yukawaKernel3D hε κ
  have hK₂ : MemLp K 2 volume := memLp_two_yukawaKernel3D hε κ
  let Khat : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
    ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) •
      (((4 * Real.pi : ℝ) : ℂ) /
        (((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((ε : ℂ) - Complex.I * (κ : ℂ)) ^ 2))
  have hFK : bochnerFourier K = Khat := by
    ext ξ; rw [bochnerFourier_def, finrank_euclideanSpace_fin]; congr 1
    refine (integral_congr_ae (.of_forall fun r ↦ ?_)).trans (fourierPhys_yukawaKernel3D hε κ ξ)
    rw [smul_eq_mul]; congr 2; ring
  have hPlanch := hK₁.coeFn_bochnerPlancherelEquiv_toLp hK₂; rw [hFK] at hPlanch
  have hKhat₂ : MemLp Khat 2 volume := (Lp.memLp _).ae_eq hPlanch
  have hK_inv : hK₂.toLp K =
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).symm (hKhat₂.toLp Khat) := by
    rw [← Lp.ext_iff.mpr (hPlanch.trans hKhat₂.coeFn_toLp.symm),
      LinearIsometryEquiv.symm_apply_apply]
  let cyl : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun M ↦ { ξ | (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤ (M : ℝ) ^ 2 }
  have hcyl_meas : ∀ M : ℕ, MeasurableSet (cyl M) := fun M ↦
    measurableSet_le (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).pow 2)).measurable measurable_const
  let KhatM : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun M ↦ (cyl M).indicator Khat
  have hKhatM₁ : ∀ M : ℕ, Integrable (KhatM M) volume :=
    fun M ↦ (bochnerFourierInv_cyl_eq hε κ M 0 0 1).1
  have hKhatM₂ : ∀ M : ℕ, MemLp (KhatM M) 2 volume :=
    fun M ↦ hKhat₂.indicator (hcyl_meas M).nullMeasurableSet
  have hL2_tend : Tendsto (fun M : ℕ ↦ (hKhatM₂ M).toLp (KhatM M)) atTop
      (𝓝 (hKhat₂.toLp Khat)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ M : ℕ, ‖(hKhatM₂ M).toLp (KhatM M) - hKhat₂.toLp Khat‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖KhatM M ξ - Khat ξ‖ ^ 2 := by
      intro M
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hKhatM₂ M).toLp (KhatM M)) (hKhat₂.toLp Khat),
        (hKhatM₂ M).coeFn_toLp, hKhat₂.coeFn_toLp] with ξ hξ1 hξ2 hξ3
      rw [hξ1, Pi.sub_apply, hξ2, hξ3]
      change (⟪KhatM M ξ - Khat ξ, KhatM M ξ - Khat ξ⟫_ℂ).re = ‖KhatM M ξ - Khat ξ‖ ^ 2
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    have hint_tend : Tendsto (fun M : ℕ ↦
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖KhatM M ξ - Khat ξ‖ ^ 2) atTop (𝓝 0) := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin 3)) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖Khat ξ‖ ^ 2)
        (fun M ↦ (((hKhatM₂ M).aestronglyMeasurable.sub hKhat₂.aestronglyMeasurable).norm.pow 2))
        hKhat₂.norm.integrable_sq
        (fun M ↦ .of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hξ : ξ ∈ cyl M <;> simp [KhatM, hξ])
        (.of_forall fun ξ ↦ ?_)
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Real.sqrt ((ξ 0) ^ 2 + (ξ 1) ^ 2))
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
      have hle : (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM₀.trans (Nat.cast_le.mpr hM)) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      simp [KhatM, cyl, hle]
    simpa [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)] using hint_tend.sqrt
  have hL2_inv_tend : Tendsto (fun M : ℕ ↦
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).symm
        ((hKhatM₂ M).toLp (KhatM M))) atTop (𝓝 (hK₂.toLp K)) :=
    hK_inv ▸ ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).symm.continuous.tendsto _
      |>.comp hL2_tend)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hL2_inv_tend).exists_seq_tendsto_ae
  let W : EuclideanSpace ℝ (Fin 3) → ℂ := fun r ↦
    (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, yukawaIntegrand ε κ (r 0) (r 1) (r 2) p
  have hW_lim : ∀ r : EuclideanSpace ℝ (Fin 3), r 2 ≠ 0 →
      Tendsto (fun M : ℕ ↦ bochnerFourierInv (KhatM M) r) atTop (𝓝 (W r)) := by
    intro r hr2
    have hrew : (fun M : ℕ ↦ bochnerFourierInv (KhatM M) r) = fun M : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ p : ℝ × ℝ, { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℝ) ^ 2 }.indicator
            (yukawaIntegrand ε κ (r 0) (r 1) (r 2)) p := by
      ext M; have h := (bochnerFourierInv_cyl_eq hε κ M (r 0) (r 1) (r 2)).2
      change bochnerFourierInv (KhatM M) (spaceEquiv.symm (spaceEquiv r)) = _ at h
      rwa [spaceEquiv.symm_apply_apply r] at h
    rw [hrew]; refine tendsto_const_nhds.mul ?_
    have hint_r := integrable_yukawaIntegrand hε κ (r 0) (r 1) hr2
    refine tendsto_integral_of_dominated_convergence
      (fun p ↦ ‖yukawaIntegrand ε κ (r 0) (r 1) (r 2) p‖)
      (fun M ↦ hint_r.aestronglyMeasurable.indicator
        (measurableSet_le (by fun_prop) measurable_const))
      hint_r.norm
      (fun M ↦ .of_forall fun p ↦ by by_cases hp : p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℝ) ^ 2 <;> simp [hp])
      (.of_forall fun p ↦ ?_)
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
    have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (M : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM₀.trans (Nat.cast_le.mpr hM)) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact (indicator_of_mem hle _).symm
  have hae_r2 : ∀ᵐ r : EuclideanSpace ℝ (Fin 3) ∂volume, r 2 ≠ 0 := by
    rw [ae_iff]; simp only [not_not]
    rw [show { r : EuclideanSpace ℝ (Fin 3) | r 2 = 0 } =
      spaceEquiv ⁻¹' ((univ : Set (ℝ × ℝ)) ×ˢ ({0} : Set ℝ)) by ext r; simp [spaceEquiv_apply],
      measurePreserving_spaceEquiv.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae_inv : ∀ᵐ r : EuclideanSpace ℝ (Fin 3) ∂volume, ∀ M : ℕ,
      ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).symm
        ((hKhatM₂ M).toLp (KhatM M))) r = bochnerFourierInv (KhatM M) r :=
    ae_all_iff.mpr fun M ↦ (hKhatM₁ M).coeFn_bochnerPlancherelEquiv_symm_toLp (hKhatM₂ M)
  have hKW_ae : K =ᵐ[volume] W := by
    filter_upwards [hK₂.coeFn_toLp, hφ_ae, hae_r2, hae_inv] with r hr1 hr2 hr3 hr4
    exact tendsto_nhds_unique (hr1 ▸ hr2.congr fun k ↦ hr4 (φ k))
      ((hW_lim r hr3).comp hφ_mono.tendsto_atTop)
  have hKW_on : ∀ r : EuclideanSpace ℝ (Fin 3), r 2 ≠ 0 → K r = W r := by
    intro r₀ hr₀; by_contra hne
    have hr₀_ne : r₀ ≠ 0 := fun h ↦ hr₀ (by simp [h])
    have hK_cont : ContinuousAt K r₀ := by
      refine ContinuousAt.congr (((by fun_prop : Continuous fun r : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (‖r‖ : ℂ))).continuousAt).div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₀_ne))) ?_
      filter_upwards [eventually_ne_nhds hr₀_ne] with r hr
      dsimp only [K]; rw [yukawaKernel3D_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr]; rfl
    have hW_cont : ContinuousAt W r₀ := continuousAt_yukawaIntegral hε κ hr₀
    set η₀ : ℝ := ‖K r₀ - W r₀‖ / 2; have hη₀ : 0 < η₀ := half_pos (norm_sub_pos_iff.mpr hne)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (hK_cont.sub hW_cont).tendsto) η₀ hη₀)
    have hsub : Metric.ball r₀ η ⊆ { r : EuclideanSpace ℝ (Fin 3) | K r ≠ W r } := fun r hr hEq ↦ by
      have hdist := hball (Metric.mem_ball.mp hr)
      have hEq' : (K - W) r = 0 := sub_eq_zero.mpr hEq
      rw [hEq', dist_zero_left, Pi.sub_apply] at hdist
      dsimp only [η₀] at hdist; linarith [norm_nonneg (K r₀ - W r₀)]
    exact (Metric.measure_ball_pos volume r₀ hη).ne'
      (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hKW_ae).le) bot_le)
  let r₀ : EuclideanSpace ℝ (Fin 3) := spaceEquiv.symm ((x, y), z)
  have hr₀_0 : r₀ 0 = x := rfl; have hr₀_1 : r₀ 1 = y := rfl; have hr₀_2 : r₀ 2 = z := rfl
  have hmain := hKW_on r₀ (by simpa [hr₀_2] using hz)
  have hK_val : K r₀ =
      Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) := by
    have hr₀_ne : r₀ ≠ 0 := fun h' ↦
      hz (by simpa [hr₀_2] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h')
    dsimp only [K]; rw [yukawaKernel3D_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr₀_ne,
      norm_spaceEquiv_symm ((x, y), z)]
  rw [hK_val] at hmain; simp only [W, hr₀_0, hr₀_1, hr₀_2] at hmain; exact hmain

private def weylInnerRad (κ R₀ ρ : ℝ) : ℝ :=
  if ρ ≤ R₀ then if κ = 0 then ρ⁻¹ else (Real.sqrt κ * Real.sqrt |ρ - κ|)⁻¹ else 0

private lemma measurable_weylInnerRad (κ R₀ : ℝ) : Measurable (weylInnerRad κ R₀) :=
  Measurable.ite measurableSet_Iic
    (Measurable.ite (MeasurableSet.const _) (by fun_prop) (by fun_prop)) measurable_const

private lemma integrable_weylMajorant {κ : ℝ} (hκ : 0 ≤ κ) {z : ℝ} (hz : z ≠ 0) :
    let R₀ : ℝ := Real.sqrt (2 * κ ^ 2 + 1)
    Integrable (fun p : ℝ × ℝ ↦
      weylInnerRad κ R₀ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) +
        Real.sqrt 2 * Real.exp (-(|z| / Real.sqrt 2) * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) volume := by
  intro R₀
  have hR₀_ge : 1 ≤ R₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge
  refine Integrable.add ?_
    ((integrable_exp_neg_mul_sqrt_sq_add_sq (by positivity : 0 < |z| / Real.sqrt 2)).const_mul _)
  rw [← measurePreserving_planeEquiv.integrable_comp_emb planeEquiv.measurableEmbedding,
    show ((fun p : ℝ × ℝ ↦ weylInnerRad κ R₀ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ∘ planeEquiv) =
      fun u : EuclideanSpace ℝ (Fin 2) ↦ weylInnerRad κ R₀ ‖u‖ from funext fun u ↦ by
        change weylInnerRad κ R₀ (Real.sqrt (u 0 ^ 2 + u 1 ^ 2)) = _; rw [norm_euclideanTwo u],
    integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 2)) volume (f := weylInnerRad κ R₀),
    finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  by_cases hκ0 : κ = 0
  · have hR₀1 : R₀ = 1 := by simp [R₀, hκ0]
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
    refine IntegrableOn.union ?_ ?_
    · have hlt : volume (Ioo (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hlt.ne)).congr_fun
        (fun ρ hρ ↦ (mul_inv_cancel₀ hρ.1.ne').symm.trans (by
          simp [weylInnerRad, hR₀1, hρ.2.le, hκ0])) measurableSet_Ioo
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_zero.congr_fun (fun ρ (hρ : 1 < ρ) ↦ by
        simp only [weylInnerRad, hR₀1, not_le.mpr hρ, ↓reduceIte, mul_zero]) measurableSet_Ioi
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
    have hκR₀ : κ < R₀ := by
      rw [← Real.sqrt_sq hκ_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg κ) (by nlinarith)
    rw [← Ioc_union_Ioi_eq_Ioi hR₀_pos.le]
    refine IntegrableOn.union ?_ ?_
    · rw [← Ioc_union_Ioc_eq_Ioc hκ_pos.le hκR₀.le]
      refine IntegrableOn.union ?_ ?_
      · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hsub : IntervalIntegrable (fun ρ : ℝ ↦ (κ - ρ) ^ (-(1 / 2 : ℝ))) volume 0 κ := by
          simpa only [sub_zero, sub_self] using
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num) :
              IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 κ).comp_sub_left κ
              (by simp)).symm
        refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hκ_pos.le).mp hsub).const_mul
          (R₀ / Real.sqrt κ)).mono'
          (measurable_id.mul (measurable_weylInnerRad κ R₀)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hρ_le : ρ ≤ R₀ := hρ.2.le.trans hκR₀.le
        have hval : ρ * weylInnerRad κ R₀ ρ = (ρ / Real.sqrt κ) * (κ - ρ) ^ (-(1 / 2 : ℝ)) := by
          simp only [weylInnerRad, hρ_le, ↓reduceIte, hκ0,
            show |ρ - κ| = κ - ρ by rw [abs_of_neg (sub_neg.mpr hρ.2)]; ring]
          rw [Real.rpow_neg (sub_pos.mpr hρ.2).le, ← Real.sqrt_eq_rpow]; ring
        have hrpow : 0 ≤ (κ - ρ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.mpr hρ.2).le _
        rw [hval, Real.norm_of_nonneg (mul_nonneg (div_nonneg hρ.1.le (Real.sqrt_nonneg κ)) hrpow)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hρ_le (Real.sqrt_nonneg κ)) hrpow
      · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hsub : IntervalIntegrable (fun ρ : ℝ ↦ (ρ - κ) ^ (-(1 / 2 : ℝ))) volume κ R₀ := by
          simpa only [zero_add, sub_add_cancel] using
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num) :
              IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 (R₀ - κ)).comp_sub_right
              κ (by simp)
        refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hκR₀.le).mp hsub).const_mul
          (R₀ / Real.sqrt κ)).mono'
          (measurable_id.mul (measurable_weylInnerRad κ R₀)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hval : ρ * weylInnerRad κ R₀ ρ = (ρ / Real.sqrt κ) * (ρ - κ) ^ (-(1 / 2 : ℝ)) := by
          simp only [weylInnerRad, hρ.2.le, ↓reduceIte, hκ0, abs_of_pos (sub_pos.mpr hρ.1)]
          rw [Real.rpow_neg (sub_pos.mpr hρ.1).le, ← Real.sqrt_eq_rpow]; ring
        have hrpow : 0 ≤ (ρ - κ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.mpr hρ.1).le _
        rw [hval, Real.norm_of_nonneg
          (mul_nonneg (div_nonneg (hκ_pos.le.trans hρ.1.le) (Real.sqrt_nonneg κ)) hrpow)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hρ.2.le (Real.sqrt_nonneg κ)) hrpow
    · exact integrableOn_zero.congr_fun (fun ρ (hρ : R₀ < ρ) ↦ by
        simp only [weylInnerRad, not_le.mpr hρ, ↓reduceIte, mul_zero]) measurableSet_Ioi

/-- **Weyl's spherical-to-plane-wave identity**: for `0 ≤ κ` and `(x, y, z) : ℝ × ℝ × ℝ`
with `z ≠ 0`,
`exp (i κ √(x² + y² + z²)) / √(x² + y² + z²) = (i / (2π)) ∬ exp (i(kx x + ky y + kz |z|)) / kz`. -/
theorem weyl_spherical_wave_eq_integral {κ : ℝ} (hκ : 0 ≤ κ) {x y z : ℝ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * ((κ * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) =
      (Complex.I / (2 * Real.pi : ℂ)) *
        ∫ p : ℝ × ℝ,
          Complex.exp (Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
            weylLongitudinal κ p.1 p.2 * Complex.ofReal |z|)) /
          weylLongitudinal κ p.1 p.2 := by
  set R₀ : ℝ := Real.sqrt (2 * κ ^ 2 + 1)
  have hR₀_ge : 1 ≤ R₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge
  let M : ℝ × ℝ → ℝ := fun p ↦
    weylInnerRad κ R₀ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) +
      Real.sqrt 2 * Real.exp (-(|z| / Real.sqrt 2) * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  have hM_int : Integrable M volume := integrable_weylMajorant hκ hz
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ κ := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 κ
    have hS_meas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
    have hS_rad : TauCeti.IsRadialGraph S := by
      rw [TauCeti.isRadialGraph_iff]; intro u hu r₁ r₂ hr₁ hr₂ h1 h2
      simp only [S, mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one,
        Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le] at h1 h2
      exact h1.trans h2.symm
    rw [ae_iff]; simp only [not_not]
    have hpre : { p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = κ } = planeEquiv.symm ⁻¹' S := by
      ext p; have h := norm_euclideanTwo (planeEquiv.symm p)
      have h0 : (planeEquiv.symm p) 0 = p.1 := rfl; have h1 : (planeEquiv.symm p) 1 = p.2 := rfl
      rw [h0, h1] at h; simp [S, h]
    rw [hpre, measurePreserving_planeEquiv.symm.measure_preimage hS_meas.nullMeasurableSet,
      volume.addHaar_eq_zero_of_isRadialGraph hS_meas hS_rad]
  have hF_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (yukawaIntegrand ε κ x y z) volume :=
    eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
      (continuous_yukawaIntegrand hε κ x y z).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖yukawaIntegrand ε κ x y z p‖ ≤ M p := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [hae_ne] with p hp_ne
    rw [norm_yukawaIntegrand_eq]
    set ρ : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hρ_sq : ρ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hρ_le : ρ ≤ R₀
    · have hexp : Real.exp (-(yukawaBranch ε κ p.1 p.2).re * |z|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [yukawaBranch_re_pos hε κ p.1 p.2, abs_pos.mpr hz])
      have hden_ge : Real.sqrt |p.1 ^ 2 + p.2 ^ 2 - κ ^ 2| ≤ ‖yukawaBranch ε κ p.1 p.2‖ :=
        sqrt_abs_sub_le_norm_yukawaBranch hε κ p.1 p.2
      have hsub_eq : |p.1 ^ 2 + p.2 ^ 2 - κ ^ 2| = |ρ - κ| * (ρ + κ) := by
        rw [← hρ_sq, show ρ ^ 2 - κ ^ 2 = (ρ - κ) * (ρ + κ) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hκ)]
      have hinner_ge : (weylInnerRad κ R₀ ρ)⁻¹ ≤ Real.sqrt |p.1 ^ 2 + p.2 ^ 2 - κ ^ 2| ∧
          0 < weylInnerRad κ R₀ ρ := by
        by_cases hκ0 : κ = 0
        · subst hκ0
          have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (by simpa using hp_ne.symm)
          simp only [weylInnerRad, hρ_le, ↓reduceIte, inv_inv]
          rw [hsub_eq, sub_zero, add_zero, abs_of_pos hρ_pos, ← sq, Real.sqrt_sq hρ_pos.le]
          exact ⟨le_rfl, inv_pos.mpr hρ_pos⟩
        · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
          have habs_pos : 0 < |ρ - κ| := abs_pos.mpr (sub_ne_zero.mpr hp_ne)
          simp only [weylInnerRad, hρ_le, ↓reduceIte, hκ0, inv_inv]
          refine ⟨?_, by positivity⟩
          rw [← Real.sqrt_mul hκ_pos.le, hsub_eq, mul_comm |ρ - κ|]
          exact Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)])
      exact ((div_le_div₀ zero_le_one hexp (inv_pos.mpr hinner_ge.2)
        (hinner_ge.1.trans hden_ge)).trans_eq (by rw [one_div, inv_inv])).trans
        (le_add_of_nonneg_right (by positivity))
    · have hρ_gt : R₀ < ρ := not_le.mp hρ_le
      have hfreq : 2 * κ ^ 2 + 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have hlt := pow_lt_pow_left₀ hρ_gt hR₀_pos.le two_ne_zero
        rw [Real.sq_sqrt (by positivity), hρ_sq] at hlt; linarith
      have hre := highFreq_re_yukawaBranch hε hfreq
      have hden_ge : 1 / Real.sqrt 2 ≤ ‖yukawaBranch ε κ p.1 p.2‖ :=
        ((mul_le_mul_of_nonneg_left (hR₀_ge.trans hρ_gt.le) (by positivity)).trans_eq'
          (mul_one _)).trans (hre.trans (Complex.re_le_norm _))
      have hexp : Real.exp (-(yukawaBranch ε κ p.1 p.2).re * |z|) ≤
          Real.exp (-(|z| / Real.sqrt 2) * ρ) := Real.exp_le_exp.mpr (by
        rw [show -(|z| / Real.sqrt 2) * ρ = -(|z| * (1 / Real.sqrt 2 * ρ)) by ring,
          neg_mul, neg_le_neg_iff, mul_comm _ |z|]
        exact mul_le_mul_of_nonneg_left hre (abs_nonneg z))
      exact ((div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hden_ge).trans_eq
        (by rw [div_eq_mul_inv, one_div, inv_inv, mul_comm])).trans
        (le_add_of_nonneg_left (by dsimp [weylInnerRad]; split_ifs <;> positivity))
  let F₀ : ℝ × ℝ → ℂ := fun p ↦
    Complex.I * (Complex.exp (Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
      weylLongitudinal κ p.1 p.2 * Complex.ofReal |z|)) / weylLongitudinal κ p.1 p.2)
  have hF_lim : ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun ε : ℝ ↦ yukawaIntegrand ε κ x y z p) (𝓝[>] 0) (𝓝 (F₀ p)) := by
    filter_upwards [hae_ne] with p hp_ne
    have hsq_ne : p.1 ^ 2 + p.2 ^ 2 ≠ κ ^ 2 := fun hsq ↦ hp_ne (by rw [hsq, Real.sqrt_sq hκ])
    have hw_lim := tendsto_yukawaBranch_nhdsGT_zero hκ hsq_ne
    have hnum_lim : Tendsto (fun ε : ℝ ↦
        Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
          yukawaBranch ε κ p.1 p.2 * Complex.ofReal |z|)) (𝓝[>] 0)
        (𝓝 (Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
          (-Complex.I * weylLongitudinal κ p.1 p.2) * Complex.ofReal |z|))) :=
      (tendsto_const_nhds.sub (hw_lim.mul tendsto_const_nhds)).cexp
    have hdiv_lim := hnum_lim.div hw_lim
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (weylLongitudinal_ne_zero hsq_ne))
    rwa [show Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
      (-Complex.I * weylLongitudinal κ p.1 p.2) * Complex.ofReal |z|) /
      (-Complex.I * weylLongitudinal κ p.1 p.2) = F₀ p by
      dsimp only [F₀]
      rw [show Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
        (-Complex.I * weylLongitudinal κ p.1 p.2) * Complex.ofReal |z| =
        Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
          weylLongitudinal κ p.1 p.2 * Complex.ofReal |z|) by ring,
        div_eq_mul_inv, mul_inv, ← one_div,
        show (1 : ℂ) / (-Complex.I) = Complex.I by rw [one_div, inv_neg, Complex.inv_I, neg_neg]]
      ring] at hdiv_lim
  have hint_lim :=
    tendsto_integral_filter_of_dominated_convergence M hF_meas hF_bound hM_int hF_lim
  have hrhs_lim : Tendsto (fun ε : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, yukawaIntegrand ε κ x y z p) (𝓝[>] 0)
      (𝓝 ((Complex.I / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
        Complex.exp (Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
          weylLongitudinal κ p.1 p.2 * Complex.ofReal |z|)) /
        weylLongitudinal κ p.1 p.2)) := by
    have hmul : Tendsto (fun ε : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, yukawaIntegrand ε κ x y z p) (𝓝[>] 0)
        (𝓝 ((1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, F₀ p)) :=
      tendsto_const_nhds.mul hint_lim
    rwa [show (1 / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ, F₀ p =
      (Complex.I / (2 * Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
        Complex.exp (Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
          weylLongitudinal κ p.1 p.2 * Complex.ofReal |z|)) /
        weylLongitudinal κ p.1 p.2 by dsimp only [F₀]; rw [integral_const_mul]; ring] at hmul
  have hlhs_lim : Tendsto (fun ε : ℝ ↦
      Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * ((κ * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ))) := by
    have h0 := ((by fun_prop : Continuous fun ε : ℝ ↦
      Complex.exp (((-ε : ℂ) + Complex.I * (κ : ℂ)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    rwa [show Complex.exp (((-(0 : ℝ) : ℂ) + Complex.I * (κ : ℂ)) *
      (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ)) =
      Complex.exp (Complex.I * ((κ * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ)) by
        congr 1; push_cast; ring] at h0
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (eventually_of_mem self_mem_nhdsWithin
    fun _ (hε : 0 < _) ↦ (weyl_yukawa_eq_integral hε κ hz).symm))

/-- **Static Newtonian potential Weyl identity**: specialization of
`weyl_spherical_wave_eq_integral` at `κ = 0` for `z ≠ 0`:
`1 / √(x² + y² + z²) = (1 / (2π)) ∬ exp (i(kx x + ky y) - √(kx² + ky²) |z|) / √(kx² + ky²)`. -/
theorem weyl_newtonian_potential_eq_integral {x y z : ℝ} (hz : z ≠ 0) :
    (1 / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ p : ℝ × ℝ,
          Complex.exp (Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
            ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * |z| : ℝ) : ℂ)) /
          (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℂ) := by
  have h := weyl_spherical_wave_eq_integral (le_refl 0) (x := x) (y := y) hz
  rw [show Complex.exp (Complex.I * ((0 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ)) /
    (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) =
    (1 / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) : ℂ) by simp] at h
  have hkz : ∀ p : ℝ × ℝ,
      weylLongitudinal 0 p.1 p.2 = Complex.I * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℂ) := fun p ↦ by
    rw [weylLongitudinal_apply]; split_ifs with hle
    · simp [le_antisymm (by simpa using hle) (by positivity)]
    · simp
  refine h.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; rw [hkz p]
  by_cases h0 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = 0
  · simp [h0]
  · have h0_c : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    rw [show Complex.I * (((p.1 * x + p.2 * y : ℝ) : ℂ) +
      Complex.I * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℂ) * Complex.ofReal |z|) =
      Complex.I * ((p.1 * x + p.2 * y : ℝ) : ℂ) -
        ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * |z| : ℝ) : ℂ) by
          rw [mul_add, ← mul_assoc, ← mul_assoc, Complex.I_mul_I]
          push_cast; simp [sub_eq_add_neg]]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI, h0_c, Real.pi_ne_zero]

end WeylIdentity

end PaperLib.Fourier
