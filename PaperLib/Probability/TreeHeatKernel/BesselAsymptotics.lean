module

public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Space–Time Asymptotics and Global Comparability of the Integer Lattice Heat Kernel

This module develops the saddle-point contour-shift integral representation, uniform space–time
asymptotics as $j^2 + t^2 \to \infty$, and global two-sided comparability on
$\mathbb{Z} \times (0, \infty)$ for the continuous-time integer lattice heat kernel
`PaperLib.Lattice.heatKernel (1 / 2) j t = Real.exp (-t) * Real.besselI (j : ℝ) t`, formalizing the
Cowling–Meda–Setti uniform Bessel–lattice asymptotic theorem (`\label{thm:heat Z asym}`).

## Main declarations

* `Lattice.etaFun`, `Lattice.etaFun_def`, `Lattice.etaFun_zero`, `Lattice.etaFun_pos`,
  `Lattice.etaFun_neg`, `Lattice.etaFun_hasDerivAt`: the hyperbolic saddle-point ratio
  $\eta(z) = z + \sqrt{1 + z^2}$ on $\mathbb{R}$, its strict positivity, inversion symmetry
  $\eta(-z) = \eta(z)^{-1}$, and exact derivative $\eta(z) / \sqrt{1 + z^2}$.
* `Lattice.xiFun`, `Lattice.xiFun_def`, `Lattice.xiFun_zero`, `Lattice.xiFun_neg`,
  `Lattice.xiFun_hasDerivAt`, `Lattice.sqrt_one_add_sq_eq_xiFun_add`, `Lattice.xiFun_le_one`,
  `Lattice.xiFun_lt_one`, `Lattice.xiFun_pos_of_abs_le_one`: the scaled saddle-point phase function
  $\xi(z) = \sqrt{1 + z^2} - z \log(z + \sqrt{1 + z^2})$, its evenness, derivative
  $-\log \eta(z)$, Legendre identity $\sqrt{1 + z^2} = \xi(z) + z \log \eta(z)$, global upper bound
  $\xi(z) \le 1$ (strict for $z \ne 0$), and positivity on $[-1, 1]$.
* `Lattice.latticeRatioFun`, `Lattice.latticeRatioFun_def`, `Lattice.latticeRatioFun_zero`,
  `Lattice.latticeRatioFun_eq_etaFun_inv`, `Lattice.latticeRateFun`, `Lattice.latticeRateFun_def`,
  `Lattice.latticeRateFun_zero`, `Lattice.latticeRateFun_eq_mul_xiFun_inv`,
  `Lattice.latticeRateFun_eq_sub_log`: reciprocal time-to-space parameterizations
  $(1 + \sqrt{1 + u^2}) / u$ and $\sqrt{1 + u^2} + \log(u / (1 + \sqrt{1 + u^2}))$ and their exact
  bridges to `etaFun` and `xiFun`.
* `Lattice.integerHeatProfile`, `Lattice.integerHeatProfile_def`,
  `Lattice.integerHeatProfile_neg`, `Lattice.integerHeatProfile_zero_left`,
  `Lattice.integerHeatProfile_pos`, `Lattice.integerHeatProfile_le_one`,
  `Lattice.integerHeatProfile_nat_eq_xiFun`,
  `Lattice.integerHeatProfile_nat_eq_latticeRateFun`: the positive space–time asymptotic profile
  for `PaperLib.Lattice.heatKernel (1 / 2) j t` and its exact bridges to `xiFun` and
  `latticeRateFun`.
* `Lattice.latticeHeatKernel_eq_contour_integral`: exact saddle-point contour-shift integral
  representation of `PaperLib.Lattice.heatKernel (1 / 2) n t` via Cauchy's theorem on the
  rectangle $[-\pi, \pi] \times [0, \psi]$ with $\exp \psi = (n + \sqrt{n^2 + t^2}) / t$.
* `Lattice.exists_abs_latticeHeatKernel_div_integerHeatProfile_sub_one_le`,
  `Lattice.tendsto_latticeHeatKernel_div_integerHeatProfile_atTop`,
  `Lattice.exists_latticeHeatKernel_two_sided_bounds`: uniform space–time asymptotic equivalence
  as $j^2 + t^2 \to \infty$, uniform-in-$j$ long-time limit as $t \to \infty$, and global
  two-sided comparability on $\mathbb{Z} \times (0, \infty)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Lattice

/-! ### Saddle-point phase functions `etaFun`, `xiFun`, and reciprocal parameterizations -/

/-- The companion hyperbolic ratio $\eta(z) = z + \sqrt{1 + z^2} = \exp(\mathrm{arsinh}\,z)$. -/
def etaFun (z : ℝ) : ℝ :=
  z + Real.sqrt (1 + z ^ 2)

/-- Unfolds `Lattice.etaFun` to $z + \sqrt{1 + z^2}$. -/
theorem etaFun_def (z : ℝ) : etaFun z = z + Real.sqrt (1 + z ^ 2) := rfl

@[simp, grind =]
theorem etaFun_zero : etaFun 0 = 1 := by
  simp [etaFun_def]

private lemma etaFun_eq_exp_arsinh (z : ℝ) : etaFun z = Real.exp (Real.arsinh z) :=
  (Real.exp_arsinh z).symm

/-- Strict positivity $0 < \eta(z)$ for every real $z$. -/
theorem etaFun_pos (z : ℝ) : 0 < etaFun z := by
  rw [etaFun_eq_exp_arsinh]
  exact Real.exp_pos _

/-- Reflection-inversion symmetry $\eta(-z) = \eta(z)^{-1}$ for every real $z$. -/
theorem etaFun_neg (z : ℝ) : etaFun (-z) = (etaFun z)⁻¹ := by
  rw [etaFun_eq_exp_arsinh, etaFun_eq_exp_arsinh, Real.arsinh_neg, Real.exp_neg]

/-- Exact derivative $\eta'(z) = \eta(z) / \sqrt{1 + z^2}$ for every real $z$. -/
theorem etaFun_hasDerivAt (z : ℝ) :
    HasDerivAt etaFun (etaFun z / Real.sqrt (1 + z ^ 2)) z := by
  have hd := (Real.hasStrictDerivAt_arsinh z).hasDerivAt.exp
  rw [← etaFun_eq_exp_arsinh] at hd
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall etaFun_eq_exp_arsinh)).congr_deriv
    (div_eq_mul_inv _ _).symm

/-- The scaled saddle-point phase function
$\xi(z) = \sqrt{1 + z^2} - z \log(z + \sqrt{1 + z^2})$. -/
def xiFun (z : ℝ) : ℝ :=
  Real.sqrt (1 + z ^ 2) - z * Real.log (z + Real.sqrt (1 + z ^ 2))

/-- Unfolds `Lattice.xiFun` to $\sqrt{1 + z^2} - z \log(z + \sqrt{1 + z^2})$. -/
theorem xiFun_def (z : ℝ) :
    xiFun z = Real.sqrt (1 + z ^ 2) - z * Real.log (z + Real.sqrt (1 + z ^ 2)) := rfl

private lemma xiFun_eq_sqrt_sub_mul_arsinh (z : ℝ) :
    xiFun z = Real.sqrt (1 + z ^ 2) - z * Real.arsinh z := by
  rw [xiFun_def, ← etaFun_def, etaFun_eq_exp_arsinh, Real.log_exp]

@[simp, grind =]
theorem xiFun_zero : xiFun 0 = 1 := by
  simp [xiFun_def]

@[simp, grind =]
theorem xiFun_neg (z : ℝ) : xiFun (-z) = xiFun z := by
  rw [xiFun_eq_sqrt_sub_mul_arsinh, xiFun_eq_sqrt_sub_mul_arsinh, neg_sq, Real.arsinh_neg,
    neg_mul_neg]

/-- Legendre decomposition $\sqrt{1 + z^2} = \xi(z) + z \log \eta(z)$ for every real $z$. -/
theorem sqrt_one_add_sq_eq_xiFun_add (z : ℝ) :
    Real.sqrt (1 + z ^ 2) = xiFun z + z * Real.log (etaFun z) := by
  rw [xiFun_def, etaFun_def]
  ring

/-- Exact derivative $\xi'(z) = -\log \eta(z)$ for every real $z$. -/
theorem xiFun_hasDerivAt (z : ℝ) :
    HasDerivAt xiFun (-Real.log (etaFun z)) z := by
  have h1p : 0 < 1 + z ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).const_add 1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (z / Real.sqrt (1 + z ^ 2)) z := by
    refine (HasDerivAt.sqrt hsq h1p.ne').congr_deriv ?_
    have hs : Real.sqrt (1 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp
  have hprod : HasDerivAt (fun x : ℝ ↦ x * Real.arsinh x)
      (Real.arsinh z + z / Real.sqrt (1 + z ^ 2)) z := by
    refine ((hasDerivAt_id z).mul (Real.hasStrictDerivAt_arsinh z).hasDerivAt).congr_deriv ?_
    rw [one_mul, id_eq, div_eq_mul_inv]
  have hxi : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) - x * Real.arsinh x)
      (-Real.log (etaFun z)) z := by
    refine (hsqrt.sub hprod).congr_deriv ?_
    rw [etaFun_eq_exp_arsinh, Real.log_exp]
    ring
  exact hxi.congr_of_eventuallyEq (Eventually.of_forall xiFun_eq_sqrt_sub_mul_arsinh)

private lemma antitoneOn_xiFun_Ici : AntitoneOn xiFun (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ ↦ (xiFun_hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (xiFun_hasDerivAt x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(xiFun_hasDerivAt x).deriv, etaFun_eq_exp_arsinh, Real.log_exp,
    Left.neg_nonpos_iff, Real.arsinh_nonneg_iff]
  exact hx.le

/-- Global sharp upper bound $\xi(z) \le 1$ for every real $z$. -/
theorem xiFun_le_one (z : ℝ) : xiFun z ≤ 1 := by
  wlog hz : 0 ≤ z generalizing z
  · rw [← xiFun_neg]
    exact this (-z) (by linarith)
  simpa only [xiFun_zero] using antitoneOn_xiFun_Ici (le_rfl : (0 : ℝ) ≤ 0) hz hz

/-- Strict upper bound $\xi(z) < 1$ for every nonzero real $z$. -/
theorem xiFun_lt_one {z : ℝ} (hz : z ≠ 0) : xiFun z < 1 := by
  wlog hpos : 0 < z generalizing z
  · have hneg : 0 < -z := by
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · linarith
      · exact absurd rfl hz
      · exact absurd hgt hpos
    rw [← xiFun_neg]
    exact this (neg_ne_zero.mpr hz) hneg
  have hstrict : StrictAntiOn xiFun (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ ↦ (xiFun_hasDerivAt x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(xiFun_hasDerivAt x).deriv, etaFun_eq_exp_arsinh, Real.log_exp,
      Left.neg_neg_iff, Real.arsinh_pos_iff]
    exact hx
  simpa only [xiFun_zero] using hstrict (le_rfl : (0 : ℝ) ≤ 0) hpos.le hpos

/-- Strict positivity $0 < \xi(z)$ on the closed unit interval $|z| \le 1$. -/
theorem xiFun_pos_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) : 0 < xiFun z := by
  wlog hnn : 0 ≤ z generalizing z
  · rw [← xiFun_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  have hz1 : z ≤ 1 := (le_abs_self z).trans hz
  have hle : xiFun 1 ≤ xiFun z := antitoneOn_xiFun_Ici hnn zero_le_one hz1
  refine lt_of_lt_of_le ?_ hle
  rw [xiFun_def, one_pow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog_lt : Real.log (1 + Real.sqrt 2) < 7 / 5 := by
    have hexp_ge : 1 + (7 / 5 : ℝ) + (7 / 5 : ℝ) ^ 2 / 2 < Real.exp (7 / 5) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 5 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hlt_exp : 1 + Real.sqrt 2 < Real.exp (7 / 5) := by linarith
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt_exp
  linarith

/-- Reciprocal time-to-space hyperbolic ratio
$\eta_{\mathrm{lat}}(u) = (1 + \sqrt{1 + u^2}) / u$. -/
def latticeRatioFun (u : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + u ^ 2)) / u

/-- Unfolds `Lattice.latticeRatioFun` to $(1 + \sqrt{1 + u^2}) / u$. -/
theorem latticeRatioFun_def (u : ℝ) :
    latticeRatioFun u = (1 + Real.sqrt (1 + u ^ 2)) / u := rfl

@[simp, grind =]
theorem latticeRatioFun_zero : latticeRatioFun 0 = 0 := by
  simp [latticeRatioFun_def]

/-- Reciprocal bridge `latticeRatioFun u = etaFun u⁻¹` for $u > 0$. -/
theorem latticeRatioFun_eq_etaFun_inv {u : ℝ} (hu : 0 < u) :
    latticeRatioFun u = etaFun u⁻¹ := by
  rw [latticeRatioFun_def, etaFun_def, inv_pow]
  have hsq : 1 + (u ^ 2)⁻¹ = (1 + u ^ 2) / u ^ 2 := by
    field_simp [hu.ne']
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
  field_simp [hu.ne']

/-- Reciprocal time-to-space rate function
$\xi_{\mathrm{lat}}(u) = \sqrt{1 + u^2} + \log(u / (1 + \sqrt{1 + u^2}))$. -/
def latticeRateFun (u : ℝ) : ℝ :=
  Real.sqrt (1 + u ^ 2) + Real.log (u / (1 + Real.sqrt (1 + u ^ 2)))

/-- Unfolds `Lattice.latticeRateFun` to $\sqrt{1 + u^2} + \log(u / (1 + \sqrt{1 + u^2}))$. -/
theorem latticeRateFun_def (u : ℝ) :
    latticeRateFun u = Real.sqrt (1 + u ^ 2) + Real.log (u / (1 + Real.sqrt (1 + u ^ 2))) := rfl

@[simp, grind =]
theorem latticeRateFun_zero : latticeRateFun 0 = 1 := by
  simp [latticeRateFun_def]

/-- Logarithmic decomposition `latticeRateFun u = √(1 + u^2) - log (latticeRatioFun u)` for
$u > 0$. -/
theorem latticeRateFun_eq_sub_log {u : ℝ} (hu : 0 < u) :
    latticeRateFun u = Real.sqrt (1 + u ^ 2) - Real.log (latticeRatioFun u) := by
  rw [latticeRateFun_def, latticeRatioFun_def]
  have hpos : 0 < 1 + Real.sqrt (1 + u ^ 2) := by positivity
  rw [Real.log_div hu.ne' hpos.ne', Real.log_div hpos.ne' hu.ne']
  ring

/-- Reciprocal bridge `latticeRateFun u = u * xiFun u⁻¹` for $u > 0$. -/
theorem latticeRateFun_eq_mul_xiFun_inv {u : ℝ} (hu : 0 < u) :
    latticeRateFun u = u * xiFun u⁻¹ := by
  rw [latticeRateFun_eq_sub_log hu, latticeRatioFun_eq_etaFun_inv hu, xiFun_def, ← etaFun_def]
  have hsq : 1 + u⁻¹ ^ 2 = (1 + u ^ 2) / u ^ 2 := by
    field_simp [hu.ne']
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le, mul_sub]
  have h1 : u * (Real.sqrt (1 + u ^ 2) / u) = Real.sqrt (1 + u ^ 2) :=
    mul_div_cancel₀ _ hu.ne'
  have h2 : u * (u⁻¹ * Real.log (etaFun u⁻¹)) = Real.log (etaFun u⁻¹) := by
    rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  rw [h1, h2]

/-! ### The integer lattice heat asymptotic profile `integerHeatProfile` -/

/-- The positive space–time asymptotic profile for `PaperLib.Lattice.heatKernel (1 / 2) j t`:
$$\frac{\exp(-t + \sqrt{j^2 + t^2})}{\sqrt{2\pi}\,(1 + j^2 + t^2)^{1/4}}
  \left(\frac{t}{|j| + \sqrt{j^2 + t^2}}\right)^{|j|}.$$ -/
def integerHeatProfile (j : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-t + Real.sqrt ((j : ℝ) ^ 2 + t ^ 2)) /
    (Real.sqrt (2 * Real.pi) * (1 + (j : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) *
    (t / ((j.natAbs : ℝ) + Real.sqrt ((j : ℝ) ^ 2 + t ^ 2))) ^ j.natAbs

/-- Unfolds `Lattice.integerHeatProfile`. -/
theorem integerHeatProfile_def (j : ℤ) (t : ℝ) :
    integerHeatProfile j t =
      Real.exp (-t + Real.sqrt ((j : ℝ) ^ 2 + t ^ 2)) /
        (Real.sqrt (2 * Real.pi) * (1 + (j : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) *
        (t / ((j.natAbs : ℝ) + Real.sqrt ((j : ℝ) ^ 2 + t ^ 2))) ^ j.natAbs := rfl

@[simp, grind =]
theorem integerHeatProfile_neg (j : ℤ) (t : ℝ) :
    integerHeatProfile (-j) t = integerHeatProfile j t := by
  rw [integerHeatProfile_def, integerHeatProfile_def, Int.cast_neg, neg_sq, Int.natAbs_neg]

@[simp, grind =]
theorem integerHeatProfile_zero_left {t : ℝ} (ht : 0 ≤ t) :
    integerHeatProfile 0 t =
      1 / (Real.sqrt (2 * Real.pi) * (1 + t ^ 2) ^ (1 / 4 : ℝ)) := by
  rw [integerHeatProfile_def]
  simp [Real.sqrt_sq ht]

/-- Strict positivity `0 < integerHeatProfile j t` for every `j : ℤ` and `0 < t`. -/
theorem integerHeatProfile_pos (j : ℤ) {t : ℝ} (ht : 0 < t) :
    0 < integerHeatProfile j t := by
  rw [integerHeatProfile_def]
  have _h1 : 0 < 1 + (j : ℝ) ^ 2 + t ^ 2 := by positivity
  have _h2 : 0 < (j.natAbs : ℝ) + Real.sqrt ((j : ℝ) ^ 2 + t ^ 2) := by
    have _hR : 0 < Real.sqrt ((j : ℝ) ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  positivity

/-- Exact bridge expressing `integerHeatProfile n t` ($n \in \mathbb{N}$, $t > 0$) via `xiFun`:
`integerHeatProfile n t = exp(-t + t * xiFun (n / t)) / (√(2π) * (1 + n^2 + t^2)^(1/4))`. -/
theorem integerHeatProfile_nat_eq_xiFun (n : ℕ) {t : ℝ} (ht : 0 < t) :
    integerHeatProfile (n : ℤ) t =
      Real.exp (-t + t * xiFun ((n : ℝ) / t)) /
        (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) := by
  rw [integerHeatProfile_def, Int.cast_natCast, Int.natAbs_natCast]
  have _hR_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < (n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) := by positivity
  have hsqrt_rel : Real.sqrt (1 + ((n : ℝ) / t) ^ 2) =
      Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) / t := by
    have h1 : 1 + ((n : ℝ) / t) ^ 2 = ((n : ℝ) ^ 2 + t ^ 2) / t ^ 2 := by
      field_simp [ht.ne']
      ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have heta_rel : (n : ℝ) / t + Real.sqrt (1 + ((n : ℝ) / t) ^ 2) =
      ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) / t := by
    rw [hsqrt_rel, add_div]
  have hxi_mul : t * xiFun ((n : ℝ) / t) =
      Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) -
        (n : ℝ) * Real.log (((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) / t) := by
    rw [xiFun_def, heta_rel, hsqrt_rel, mul_sub, mul_div_cancel₀ _ ht.ne', ← mul_assoc,
      mul_div_cancel₀ _ ht.ne']
  have hpow_exp : (t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2))) ^ n =
      Real.exp (-(n : ℝ) * Real.log (((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) / t)) := by
    have hq_pos : 0 < t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) := div_pos ht hden_pos
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos,
      Real.log_div ht.ne' hden_pos.ne', Real.log_div hden_pos.ne' ht.ne']
    congr 1
    ring
  rw [hxi_mul, hpow_exp, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

/-- Exact bridge expressing `integerHeatProfile n t` ($n \ne 0$, $t > 0$) via `latticeRateFun`:
`integerHeatProfile n t` equals
`exp(-t + n * latticeRateFun (t / n)) / (√(2π) * (1 + n^2 + t^2)^(1/4))`. -/
theorem integerHeatProfile_nat_eq_latticeRateFun {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 0 < t) :
    integerHeatProfile (n : ℤ) t =
      Real.exp (-t + (n : ℝ) * latticeRateFun (t / (n : ℝ))) /
        (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hu : 0 < t / (n : ℝ) := div_pos ht hn_pos
  rw [integerHeatProfile_nat_eq_xiFun n ht, latticeRateFun_eq_mul_xiFun_inv hu, inv_div]
  have hmul : (n : ℝ) * (t / (n : ℝ) * xiFun ((n : ℝ) / t)) = t * xiFun ((n : ℝ) / t) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
  rw [hmul]

/-- Global upper bound `integerHeatProfile j t ≤ 1` for every `j : ℤ` and `0 < t`. -/
theorem integerHeatProfile_le_one (j : ℤ) {t : ℝ} (ht : 0 < t) :
    integerHeatProfile j t ≤ 1 := by
  have habs : integerHeatProfile j t = integerHeatProfile (j.natAbs : ℤ) t := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simp
    · simp
  rw [habs, integerHeatProfile_nat_eq_xiFun j.natAbs ht]
  have hexp_le : Real.exp (-t + t * xiFun ((j.natAbs : ℝ) / t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [xiFun_le_one ((j.natAbs : ℝ) / t)]
  have hpi_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have hrpow_ge : 1 ≤ (1 + ((j.natAbs : ℤ) : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [sq_nonneg ((j.natAbs : ℤ) : ℝ), sq_nonneg t]) (by norm_num)
  have hden_ge : 1 ≤ Real.sqrt (2 * Real.pi) *
      (1 + ((j.natAbs : ℤ) : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hpi_ge hrpow_ge
  exact div_le_one_of_le₀ (hexp_le.trans hden_ge) (by positivity)

/-! ### Exact contour-shift integral representation -/

private lemma even_integral_neg_pi_pi {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ θ : ℝ, g (-θ) = g θ) :
    ∫ θ in (-Real.pi)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
    rw [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ (heven θ).symm
  linarith

private lemma complex_re_integral {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    (∫ θ in a..b, g θ).re = ∫ θ in a..b, (g θ).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) a b)).symm

/-- **Exact saddle-point contour-shift representation** of the integer lattice heat kernel:
for every `n : ℕ` and `0 < t`, letting $R = \sqrt{n^2 + t^2}$,
$$h_t^{\mathbb{Z}}(n) = \left(e^{-t + R} \left(\frac{t}{n + R}\right)^n\right)
  \frac{1}{2\pi} \int_{-\pi}^{\pi} e^{-R(1 - \cos\theta)} \cos\bigl(n(\theta - \sin\theta)\bigr)
  \,d\theta.$$ -/
theorem latticeHeatKernel_eq_contour_integral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t =
      (Real.exp (-t + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) *
        (t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2))) ^ n) *
        ((1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            Real.exp (-Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) * (1 - Real.cos θ)) *
              Real.cos ((n : ℝ) * (θ - Real.sin θ))) := by
  let R : ℝ := Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)
  have _hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let ψ : ℝ := Real.arsinh ((n : ℝ) / t)
  have hsinh : t * Real.sinh ψ = (n : ℝ) := by
    dsimp [ψ]
    rw [Real.sinh_arsinh, mul_div_cancel₀ _ ht.ne']
  have hcosh : t * Real.cosh ψ = R := by
    dsimp [ψ, R]
    rw [Real.cosh_arsinh]
    have hsq : 1 + ((n : ℝ) / t) ^ 2 = ((n : ℝ) ^ 2 + t ^ 2) / t ^ 2 := by
      field_simp [ht.ne']
      ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, mul_div_cancel₀ _ ht.ne']
  have hexp_neg_mul : Real.exp (-(n : ℝ) * ψ) = (t / ((n : ℝ) + R)) ^ n := by
    have hexp_ψ : Real.exp ψ = ((n : ℝ) + R) / t := by
      dsimp [ψ]
      rw [Real.exp_arsinh]
      have hsq : 1 + ((n : ℝ) / t) ^ 2 = ((n : ℝ) ^ 2 + t ^ 2) / t ^ 2 := by
        field_simp [ht.ne']
        ring
      rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, add_div]
    have hexp_neg : Real.exp (-ψ) = t / ((n : ℝ) + R) := by
      rw [Real.exp_neg, hexp_ψ, inv_div]
    rw [show -(n : ℝ) * ψ = (n : ℝ) * (-ψ) by ring, Real.exp_nat_mul, hexp_neg]
  let f : ℂ → ℂ := fun z ↦ Complex.exp ((t : ℂ) * Complex.cos z - Complex.I * (n : ℂ) * z)
  have hf_diff : Differentiable ℂ f := by
    dsimp [f]
    fun_prop
  have hf_per : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z := fun z ↦ by
    dsimp [f]
    have hcos : Complex.cos (z + (2 * Real.pi : ℝ)) = Complex.cos z := by
      simpa [Complex.ofReal_mul] using Complex.cos_add_two_pi z
    have harg : (t : ℂ) * Complex.cos (z + (2 * Real.pi : ℝ)) -
        Complex.I * (n : ℂ) * (z + (2 * Real.pi : ℝ)) =
        ((t : ℂ) * Complex.cos z - Complex.I * (n : ℂ) * z) +
          (-(n : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hcos]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((-Real.pi : ℝ) : ℂ) ((Real.pi : ℂ) + (-ψ : ℂ) * Complex.I) hf_diff.differentiableOn
  have hz_re : ((-Real.pi : ℝ) : ℂ).re = -Real.pi := Complex.ofReal_re (-Real.pi)
  have hz_im : ((-Real.pi : ℝ) : ℂ).im = 0 := Complex.ofReal_im (-Real.pi)
  have hw_re : ((Real.pi : ℂ) + (-ψ : ℂ) * Complex.I).re = Real.pi := by simp
  have hw_im : ((Real.pi : ℂ) + (-ψ : ℂ) * Complex.I).im = -ψ := by simp
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have hvert : (∫ y : ℝ in (0 : ℝ)..(-ψ), f ((Real.pi : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..(-ψ), f (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hadd : ((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I + (2 * Real.pi : ℝ) =
        (Real.pi : ℂ) + (y : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← hadd, hf_per]
  rw [hvert, add_sub_cancel_right] at hrect
  have hshift_c : (∫ θ : ℝ in (-Real.pi)..Real.pi, f ((θ : ℂ) + (0 : ℝ) * Complex.I)) =
      ∫ θ : ℝ in (-Real.pi)..Real.pi, f ((θ : ℂ) + ((-ψ : ℝ) : ℂ) * Complex.I) :=
    sub_eq_zero.mp hrect
  have hbot_re : (∫ θ : ℝ in (-Real.pi)..Real.pi, f ((θ : ℂ) + (0 : ℝ) * Complex.I)).re =
      2 * Real.pi * Real.exp t * PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t := by
    rw [complex_re_integral (by dsimp [f]; fun_prop)]
    have hpt (θ : ℝ) : (f ((θ : ℂ) + (0 : ℝ) * Complex.I)).re =
        Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ) := by
      dsimp [f]
      simp only [zero_mul, add_zero, ← Complex.ofReal_cos]
      have harg : (t : ℂ) * ((Real.cos θ : ℝ) : ℂ) - Complex.I * (n : ℂ) * (θ : ℂ) =
          ((t * Real.cos θ : ℝ) : ℂ) + ((-((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.re_ofReal_mul]
      have hre_part : ((((Real.cos (-((n : ℝ) * θ)) : ℝ) : ℂ) +
            ((Real.sin (-((n : ℝ) * θ)) : ℝ) : ℂ) * Complex.I)).re =
          Real.cos ((n : ℝ) * θ) := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Real.cos_neg]
        ring
      rw [hre_part]
    have hcongr : (∫ θ : ℝ in (-Real.pi)..Real.pi, (f ((θ : ℂ) + (0 : ℝ) * Complex.I)).re) =
        ∫ θ : ℝ in (-Real.pi)..Real.pi, Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ hpt θ
    rw [hcongr, even_integral_neg_pi_pi (by fun_prop) (fun θ ↦ by simp [mul_neg]),
      PaperLib.Lattice.heatKernel_eq_integral]
    have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ)) =
        Real.exp t * ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (-2 * (1 / 2 : ℝ) * t * (1 - Real.cos θ)) * Real.cos (((n : ℤ) : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Int.cast_natCast, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hint_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have htop_re :
      (∫ θ : ℝ in (-Real.pi)..Real.pi, f ((θ : ℂ) + ((-ψ : ℝ) : ℂ) * Complex.I)).re =
        Real.exp R * (t / ((n : ℝ) + R)) ^ n *
          ∫ θ : ℝ in (-Real.pi)..Real.pi,
            Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ)) := by
    rw [complex_re_integral (by dsimp [f]; fun_prop), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [f]
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
      ← Complex.ofReal_sinh, Real.cosh_neg, Real.sinh_neg]
    have harg : (t : ℂ) * (((Real.cos θ : ℝ) : ℂ) * ((Real.cosh ψ : ℝ) : ℂ) -
          ((Real.sin θ : ℝ) : ℂ) * ((-Real.sinh ψ : ℝ) : ℂ) * Complex.I) -
          Complex.I * (n : ℂ) * ((θ : ℂ) + ((-ψ : ℝ) : ℂ) * Complex.I) =
        (((t * Real.cosh ψ) * Real.cos θ - (n : ℝ) * ψ : ℝ) : ℂ) +
          ((-(n : ℝ) * θ + (t * Real.sinh ψ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (n : ℂ) * (ψ : ℂ) * Complex.I_sq
    rw [harg, hcosh, hsinh, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
    have hre_trig : ((((Real.cos (-(n : ℝ) * θ + (n : ℝ) * Real.sin θ) : ℝ) : ℂ) +
          ((Real.sin (-(n : ℝ) * θ + (n : ℝ) * Real.sin θ) : ℝ) : ℂ) * Complex.I)).re =
        Real.cos ((n : ℝ) * (θ - Real.sin θ)) := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [show -(n : ℝ) * θ + (n : ℝ) * Real.sin θ = -((n : ℝ) * (θ - Real.sin θ)) by ring,
        Real.cos_neg]
      ring
    have hexp_split : Real.exp (R * Real.cos θ - (n : ℝ) * ψ) =
        Real.exp R * (t / ((n : ℝ) + R)) ^ n * Real.exp (-R * (1 - Real.cos θ)) := by
      rw [← hexp_neg_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hre_trig, hexp_split, mul_assoc]
  have hre_eq : 2 * Real.pi * Real.exp t * PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t =
      Real.exp R * (t / ((n : ℝ) + R)) ^ n *
        ∫ θ : ℝ in (-Real.pi)..Real.pi,
          Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ)) := by
    rw [← hbot_re, ← htop_re, hshift_c]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_t_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hexp_sub : Real.exp (-t + R) = Real.exp R / Real.exp t := by
    rw [Real.exp_add, Real.exp_neg, div_eq_mul_inv, mul_comm]
  dsimp [R] at hre_eq ⊢
  rw [hexp_sub]
  calc PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t
      = (2 * Real.pi * Real.exp t)⁻¹ *
          (2 * Real.pi * Real.exp t * PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t) := by
        field_simp
    _ = (2 * Real.pi * Real.exp t)⁻¹ *
          (Real.exp (Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) *
            (t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2))) ^ n *
            ∫ θ : ℝ in (-Real.pi)..Real.pi,
              Real.exp (-Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) * (1 - Real.cos θ)) *
                Real.cos ((n : ℝ) * (θ - Real.sin θ))) := by
        rw [hre_eq]
    _ = (Real.exp (Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) / Real.exp t *
          (t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2))) ^ n) *
          ((1 / (2 * Real.pi)) *
            ∫ θ : ℝ in (-Real.pi)..Real.pi,
              Real.exp (-Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) * (1 - Real.cos θ)) *
                Real.cos ((n : ℝ) * (θ - Real.sin θ))) := by
        field_simp

/-! ### Uniform space–time asymptotics and global two-sided comparability -/

private lemma contour_ratio_identity (n : ℕ) {t : ℝ} (ht : 0 < t) :
    PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t / integerHeatProfile (n : ℤ) t =
      Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) *
        ((1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            Real.exp (-Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) * (1 - Real.cos θ)) *
              Real.cos ((n : ℝ) * (θ - Real.sin θ))) := by
  let R : ℝ := Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)
  have _hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < (n : ℝ) + R := by positivity
  have hpow_ne : (t / ((n : ℝ) + R)) ^ n ≠ 0 := pow_ne_zero n (div_pos ht hden_pos).ne'
  have hexp_ne : Real.exp (-t + R) ≠ 0 := (Real.exp_pos _).ne'
  have _hD_ne : Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := by
    have _h1 : 0 < 1 + (n : ℝ) ^ 2 + t ^ 2 := by positivity
    positivity
  rw [latticeHeatKernel_eq_contour_integral n ht, integerHeatProfile_def, Int.cast_natCast,
    Int.natAbs_natCast]
  dsimp [R] at hpow_ne hexp_ne ⊢
  field_simp

private lemma zero_order_contour_integral_eq (R : ℝ) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (-Real.pi)..Real.pi, Real.exp (-R * (1 - Real.cos θ))) =
      Real.exp (-R) * Real.besselI 0 R := by
  have heven : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) :=
    even_integral_neg_pi_pi (by fun_prop) fun θ ↦ by simp
  have hk := PaperLib.Lattice.heatKernel_eq_integral (1 / 2) 0 R
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hk
  have hk_def := PaperLib.Lattice.heatKernel_def (1 / 2) 0 R
  have h2R : -2 * (1 / 2 : ℝ) * R = -R := by ring
  have h2R' : 2 * (1 / 2 : ℝ) * R = R := by ring
  rw [h2R, h2R', Int.cast_zero] at hk_def
  have h2R_int : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-2 * (1 / 2 : ℝ) * R * (1 - Real.cos θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [h2R]
  rw [h2R_int, hk_def] at hk
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [heven]
  calc 1 / (2 * Real.pi) * (2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)))
      = 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) := by field_simp
    _ = Real.exp (-R) * Real.besselI 0 R := hk.symm

private lemma one_sub_cos_le_half_sq (x : ℝ) :
    1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma contour_integral_sub_besselI_zero_le (n : ℕ) {R : ℝ}
    (hn : (n : ℝ) ≤ R) (hR1 : 1 ≤ R) :
    |(1 / (2 * Real.pi)) *
        (∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ))) -
      Real.exp (-R) * Real.besselI 0 R| ≤
      (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (Real.exp (-R) * Real.besselI 0 R) +
        2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let δ : ℝ := R ^ (-(2 / 5 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hR_pos _
  have hδ_le_one : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_one.trans (by linarith [Real.two_le_pi])
  have hlhs_eq :
      (1 / (2 * Real.pi)) *
        (∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ))) -
        Real.exp (-R) * Real.besselI 0 R =
      (1 / (2 * Real.pi)) *
        ((∫ θ in (-Real.pi)..Real.pi,
            Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ))) -
          ∫ θ in (-Real.pi)..Real.pi, Real.exp (-R * (1 - Real.cos θ))) := by
    rw [← zero_order_contour_integral_eq R, ← mul_sub]
  rw [hlhs_eq]
  let h : ℝ → ℝ := fun θ ↦
    Real.exp (-R * (1 - Real.cos θ)) * (1 - Real.cos ((n : ℝ) * (θ - Real.sin θ)))
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have he_cont : Continuous (fun θ : ℝ ↦ Real.exp (-R * (1 - Real.cos θ))) := by fun_prop
  have hh_nonneg (θ : ℝ) : 0 ≤ h θ :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
  have hh_even (θ : ℝ) : h (-θ) = h θ := by
    dsimp [h]
    rw [Real.cos_neg, Real.sin_neg, sub_neg_eq_add]
    have harg : (n : ℝ) * (-θ + Real.sin θ) = -((n : ℝ) * (θ - Real.sin θ)) := by ring
    rw [harg, Real.cos_neg]
  have hint_sub :
      (∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ))) -
        (∫ θ in (-Real.pi)..Real.pi, Real.exp (-R * (1 - Real.cos θ))) =
      -∫ θ in (-Real.pi)..Real.pi, h θ := by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      (he_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [h]; ring
  have hsplit_pi : ∫ θ in (-Real.pi)..Real.pi, h θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, h θ :=
    even_integral_neg_pi_pi hh_cont hh_even
  have hsplit_δ : ∫ θ in (0 : ℝ)..Real.pi, h θ =
      (∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) 0 δ)
      (hh_cont.intervalIntegrable (μ := volume) δ Real.pi)).symm
  have hloc_pt : ∀ θ ∈ Icc (0 : ℝ) δ,
      h θ ≤ (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * Real.exp (-R * (1 - Real.cos θ)) := by
    intro θ hθ
    have hsin_bd : |(n : ℝ) * (θ - Real.sin θ)| ≤ R * (δ ^ 3 / 6) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have h1 : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := Real.abs_sub_sin_le θ
      rw [abs_of_nonneg hθ.1] at h1
      have h2 : θ ^ 3 / 6 ≤ δ ^ 3 / 6 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hθ.1 hθ.2 3) (by norm_num)
      exact mul_le_mul hn (h1.trans h2) (abs_nonneg _) hR_pos.le
    have hδ3 : R * δ ^ 3 = R ^ (-(1 / 5 : ℝ)) := by
      dsimp [δ]
      rw [← Real.rpow_natCast (R ^ (-(2 / 5 : ℝ))) 3, ← Real.rpow_mul hR_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR_pos]
      congr 1
      norm_num
    have hcos_bd : 1 - Real.cos ((n : ℝ) * (θ - Real.sin θ)) ≤
        (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) := by
      have h1 := one_sub_cos_le_half_sq ((n : ℝ) * (θ - Real.sin θ))
      have h2 : ((n : ℝ) * (θ - Real.sin θ)) ^ 2 ≤ (R * (δ ^ 3 / 6)) ^ 2 := by
        rw [← sq_abs ((n : ℝ) * (θ - Real.sin θ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_bd 2
      have h3 : (R * (δ ^ 3 / 6)) ^ 2 / 2 = (1 / 72 : ℝ) * (R * δ ^ 3) ^ 2 := by ring
      have h4 : (R ^ (-(1 / 5 : ℝ))) ^ 2 = R ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR_pos.le]
        congr 1
        norm_num
      calc 1 - Real.cos ((n : ℝ) * (θ - Real.sin θ))
          ≤ ((n : ℝ) * (θ - Real.sin θ)) ^ 2 / 2 := h1
        _ ≤ (R * (δ ^ 3 / 6)) ^ 2 / 2 := by linarith
        _ = (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) := by rw [h3, hδ3, h4]
    dsimp [h]
    calc Real.exp (-R * (1 - Real.cos θ)) * (1 - Real.cos ((n : ℝ) * (θ - Real.sin θ)))
        ≤ Real.exp (-R * (1 - Real.cos θ)) * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcos_bd (Real.exp_pos _).le
      _ = (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * Real.exp (-R * (1 - Real.cos θ)) := by ring
  have hloc_int : ∫ θ in (0 : ℝ)..δ, h θ ≤
      (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) := by
    have h1 := intervalIntegral.integral_mono_on hδ_pos.le
      (hh_cont.intervalIntegrable (μ := volume) 0 δ)
      ((he_cont.const_mul ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)))).intervalIntegrable
        (μ := volume) 0 δ) hloc_pt
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ θ in (0 : ℝ)..δ, Real.exp (-R * (1 - Real.cos θ)) ≤
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)) := by
      have hsplit_e := (intervalIntegral.integral_add_adjacent_intervals
        (he_cont.intervalIntegrable (μ := volume) 0 δ)
        (he_cont.intervalIntegrable (μ := volume) δ Real.pi)).symm
      have htail_nn : 0 ≤ ∫ θ in δ..Real.pi, Real.exp (-R * (1 - Real.cos θ)) :=
        intervalIntegral.integral_nonneg hδ_le_pi fun θ _ ↦ (Real.exp_pos _).le
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have htail_pt : ∀ θ ∈ Icc δ Real.pi,
      h θ ≤ 2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
    intro θ hθ
    have hcos_le : 1 - Real.cos ((n : ℝ) * (θ - Real.sin θ)) ≤ 2 := by
      linarith [Real.neg_one_le_cos ((n : ℝ) * (θ - Real.sin θ))]
    have hjordan : 2 / Real.pi ^ 2 * δ ^ 2 ≤ 1 - Real.cos θ := by
      have hc := Real.cos_le_one_sub_mul_cos_sq (x := θ)
        (by rw [abs_of_nonneg (hδ_pos.le.trans hθ.1)]; exact hθ.2)
      have hsq : δ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hδ_pos.le hθ.1 2
      have hmul : 2 / Real.pi ^ 2 * δ ^ 2 ≤ 2 / Real.pi ^ 2 * θ ^ 2 := by gcongr
      linarith
    have hRδ2 : R * δ ^ 2 = R ^ (1 / 5 : ℝ) := by
      dsimp [δ]
      rw [← Real.rpow_natCast (R ^ (-(2 / 5 : ℝ))) 2, ← Real.rpow_mul hR_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR_pos]
      congr 1
      norm_num
    have hexp_bd : Real.exp (-R * (1 - Real.cos θ)) ≤
        Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hjordan hR_pos.le
      calc -R * (1 - Real.cos θ)
          = -(R * (1 - Real.cos θ)) := by ring
        _ ≤ -(R * (2 / Real.pi ^ 2 * δ ^ 2)) := neg_le_neg hmul
        _ = -(2 / Real.pi ^ 2) * (R * δ ^ 2) := by ring
        _ = -(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ) := by rw [hRδ2]
    dsimp [h]
    calc Real.exp (-R * (1 - Real.cos θ)) * (1 - Real.cos ((n : ℝ) * (θ - Real.sin θ)))
        ≤ Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) * 2 :=
          mul_le_mul hexp_bd hcos_le (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := mul_comm _ _
  have htail_int : ∫ θ in δ..Real.pi, h θ ≤
      2 * Real.pi * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
    have h1 := intervalIntegral.integral_mono_on hδ_le_pi
      (hh_cont.intervalIntegrable (μ := volume) δ Real.pi)
      (intervalIntegrable_const) htail_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : Real.pi - δ ≤ Real.pi := by linarith
    exact h1.trans (by
      calc (Real.pi - δ) * (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)))
          ≤ Real.pi * (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = 2 * Real.pi * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by ring)
  have hh_int_nn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, h θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hh_nonneg θ
  rw [hint_sub, mul_neg, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
    abs_of_nonneg hh_int_nn, hsplit_pi, hsplit_δ]
  have hbessel_eq : (1 / (2 * Real.pi)) *
      (2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ))) =
      Real.exp (-R) * Real.besselI 0 R := by
    rw [← even_integral_neg_pi_pi he_cont (fun θ ↦ by simp), zero_order_contour_integral_eq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc 1 / (2 * Real.pi) * (2 * ((∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ))
      ≤ 1 / (2 * Real.pi) *
          (2 * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) *
            (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ))) +
            2 * Real.pi * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)))) := by
        gcongr
    _ = (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) *
          ((1 / (2 * Real.pi)) *
            (2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-R * (1 - Real.cos θ)))) +
          2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
        field_simp
    _ = (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (Real.exp (-R) * Real.besselI 0 R) +
          2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
        rw [hbessel_eq]

private lemma tendsto_aux_contour_error :
    Tendsto (fun R : ℝ ↦
      2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
        Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
  let a : ℝ := 2 / Real.pi ^ 2
  have ha : 0 < a := by positivity
  have hsub : Tendsto (fun R : ℝ ↦ a * R ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul_atTop ha
  have hpow_exp : Tendsto (fun u : ℝ ↦ u ^ (3 : ℕ) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have hcomp0 : Tendsto (fun R : ℝ ↦
      (a * R ^ (1 / 5 : ℝ)) ^ (3 : ℕ) * Real.exp (-(a * R ^ (1 / 5 : ℝ)))) atTop (𝓝 0) :=
    hpow_exp.comp hsub
  have hcomp : Tendsto (fun R : ℝ ↦
      (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) / a ^ (3 : ℕ)) *
        ((a * R ^ (1 / 5 : ℝ)) ^ (3 : ℕ) * Real.exp (-(a * R ^ (1 / 5 : ℝ)))))
      atTop (𝓝 0) := by
    simpa using hcomp0.const_mul
      (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) / a ^ (3 : ℕ))
  refine squeeze_zero' (Eventually.of_forall fun R ↦ by positivity) ?_ hcomp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hrpow1 : (2 * R ^ 2) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * R ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow zero_le_two (sq_nonneg R), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hR_pos.le]
    congr 2
    norm_num
  have hrpow2 : R ^ (1 / 2 : ℝ) ≤ R ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hrpow3 : (R ^ (1 / 5 : ℝ)) ^ (3 : ℕ) = R ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hR_pos.le]
    congr 1
    norm_num
  have halg : (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) / a ^ (3 : ℕ)) *
      ((a * R ^ (1 / 5 : ℝ)) ^ (3 : ℕ) * Real.exp (-(a * R ^ (1 / 5 : ℝ)))) =
      2 * Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ (1 / 4 : ℝ) * R ^ (3 / 5 : ℝ)) *
        Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
    rw [mul_pow, hrpow3]
    dsimp [a]
    have ha_ne : (2 / Real.pi ^ 2 : ℝ) ≠ 0 := ha.ne'
    field_simp [ha_ne]
  rw [hrpow1, halg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow2 (by positivity)) (by positivity))
    (Real.exp_pos _).le

private lemma abs_one_add_inv_sq_rpow_quarter_sub_one_le {R : ℝ} (hR1 : 1 ≤ R) :
    |(1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) - 1| ≤ R ^ (-2 : ℝ) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hu_nn : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR_pos.le _
  have hge1 : 1 ≤ (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hle : (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 + R ^ (-2 : ℝ) :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Uniform space–time asymptotics of the integer lattice heat kernel**:
for every `ε > 0`, there exists `R₀ > 0` such that for all `j : ℤ` and `t > 0` with
`R₀ ^ 2 ≤ j ^ 2 + t ^ 2`,
`|PaperLib.Lattice.heatKernel (1 / 2) j t / integerHeatProfile j t - 1| ≤ ε`. -/
theorem exists_abs_latticeHeatKernel_div_integerHeatProfile_sub_one_le :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (j : ℤ) (t : ℝ), 0 < t → R₀ ^ 2 ≤ (j : ℝ) ^ 2 + t ^ 2 →
        |PaperLib.Lattice.heatKernel (1 / 2) j t / integerHeatProfile j t - 1| ≤ ε := by
  intro ε hε
  obtain ⟨C₀, _hC₀, hbessel⟩ := Real.exists_abs_besselI_sub_leading_le_large 0
  let E : ℝ → ℝ := fun R ↦
    (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) *
      ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) +
        C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) +
    R ^ (-2 : ℝ) +
    2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
      Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hr_neg2 : Tendsto (fun R : ℝ ↦ R ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    have hr_25 : Tendsto (fun R : ℝ ↦ R ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)
    have hq : Tendsto (fun R : ℝ ↦ (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ ↦ 1 + R ^ (-2 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hr_neg2
      rw [add_zero] at h1
      simpa using h1.rpow tendsto_const_nhds (Or.inl one_ne_zero)
    have hinv : Tendsto (fun R : ℝ ↦ C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C₀ * Real.sqrt (2 * Real.pi))
    have hinner : Tendsto (fun R : ℝ ↦
        (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) +
          C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
        simpa using hr_25.const_mul (1 / 72 : ℝ)
      have h2 : Tendsto (fun R : ℝ ↦ 1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      simpa using (h1.mul h2).add hinv
    have hprod : Tendsto (fun R : ℝ ↦
        (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) *
          ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) +
            C₀ * Real.sqrt (2 * Real.pi) * R⁻¹)) atTop (𝓝 0) := by
      simpa using hq.mul hinner
    have hsum1 : Tendsto (fun R : ℝ ↦
        (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) *
          ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) +
            C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) + R ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa using hprod.add hr_neg2
    simpa [E] using hsum1.add tendsto_aux_contour_error
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hE_lim.eventually (Iic_mem_nhds hε))
  let R₀ : ℝ := max 1 M
  refine ⟨R₀, by positivity, fun j t ht hR₀_sq ↦ ?_⟩
  have hsymm : PaperLib.Lattice.heatKernel (1 / 2) j t / integerHeatProfile j t =
      PaperLib.Lattice.heatKernel (1 / 2) (j.natAbs : ℤ) t /
        integerHeatProfile (j.natAbs : ℤ) t := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j <;> simp
  let n : ℕ := j.natAbs
  have hn_sq : (n : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
    dsimp [n]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j <;> simp
  let R : ℝ := Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)
  have hR_ge_R₀ : R₀ ≤ R := by
    have hR₀_pos : 0 < R₀ := by positivity
    rw [← Real.sqrt_sq hR₀_pos.le]
    exact Real.sqrt_le_sqrt (by rwa [hn_sq])
  have hR1 : 1 ≤ R := (le_max_left 1 M).trans hR_ge_R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_M : M ≤ R := (le_max_right 1 M).trans hR_ge_R₀
  have hn_le_R : (n : ℝ) ≤ R := by
    dsimp [R]
    have h1 : Real.sqrt ((n : ℝ) ^ 2) ≤ Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at h1
  have hR_sq : R ^ 2 = (n : ℝ) ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsymm, contour_ratio_identity n ht]
  let J : ℝ := (1 / (2 * Real.pi)) *
    ∫ θ in (-Real.pi)..Real.pi,
      Real.exp (-R * (1 - Real.cos θ)) * Real.cos ((n : ℝ) * (θ - Real.sin θ))
  let B₀ : ℝ := Real.exp (-R) * Real.besselI 0 R
  have hJB : |J - B₀| ≤ (1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * B₀ +
      2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) :=
    contour_integral_sub_besselI_zero_le n hn_le_R hR1
  have hB₀_asymp : |Real.sqrt (2 * Real.pi * R) * B₀ - 1| ≤
      C₀ * Real.sqrt (2 * Real.pi) * R⁻¹ := by
    have hb := hbessel R hR1
    have hlead : Real.sqrt (2 * Real.pi * R) * Real.exp (-R) *
        ((2 * Real.pi * R) ^ (-(1 / 2 : ℝ)) * Real.exp R) = 1 := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * R), ← Real.sqrt_eq_rpow,
        mul_mul_mul_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hpow : Real.sqrt (2 * Real.pi * R) * R ^ (-(3 / 2 : ℝ)) =
        Real.sqrt (2 * Real.pi) * R⁻¹ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_eq_rpow R, mul_assoc,
        ← Real.rpow_add hR_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    have hsub : Real.sqrt (2 * Real.pi * R) * B₀ - 1 =
        Real.sqrt (2 * Real.pi * R) * Real.exp (-R) *
          (Real.besselI 0 R - (2 * Real.pi * R) ^ (-(1 / 2 : ℝ)) * Real.exp R) := by
      dsimp [B₀]
      rw [mul_sub, hlead]
      ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    calc Real.sqrt (2 * Real.pi * R) * Real.exp (-R) *
          |Real.besselI 0 R - (2 * Real.pi * R) ^ (-(1 / 2 : ℝ)) * Real.exp R|
        ≤ Real.sqrt (2 * Real.pi * R) * Real.exp (-R) *
            (C₀ * R ^ (-(3 / 2 : ℝ)) * Real.exp R) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C₀ * (Real.sqrt (2 * Real.pi * R) * R ^ (-(3 / 2 : ℝ))) *
            (Real.exp (-R) * Real.exp R) := by ring
      _ = C₀ * Real.sqrt (2 * Real.pi) * R⁻¹ := by
          rw [hpow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          ring
  have hB₀_upper : Real.sqrt (2 * Real.pi * R) * B₀ ≤ 1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹ := by
    linarith [(abs_le.mp hB₀_asymp).2]
  have hfactor : Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) =
      (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi * R) := by
    have h1R : 1 + (n : ℝ) ^ 2 + t ^ 2 = (1 + R ^ (-2 : ℝ)) * R ^ 2 := by
      have hsum_eq : 1 + (n : ℝ) ^ 2 + t ^ 2 = 1 + R ^ 2 := by linarith [hR_sq]
      rw [hsum_eq, add_mul, one_mul, Real.rpow_neg hR_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero 2 hR_pos.ne')]
      ring
    have hrpow_R2 : (R ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt R := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [h1R, Real.mul_rpow (by positivity) (sq_nonneg R), hrpow_R2,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  have hquarter_le : (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) ≤ (2 * R ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show 1 + (n : ℝ) ^ 2 + t ^ 2 = 1 + R ^ 2 by linarith [hR_sq]]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hR1]) (by norm_num)
  let Q : ℝ := (1 + R ^ (-2 : ℝ)) ^ (1 / 4 : ℝ)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  have hdecomp : Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * J - 1 =
      Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * (J - B₀) +
        Q * (Real.sqrt (2 * Real.pi * R) * B₀ - 1) + (Q - 1) := by
    rw [hfactor]
    dsimp [Q]
    ring
  have hterm1 : |Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * (J - B₀)| ≤
      Q * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹)) +
        2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
          Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
    let P : ℝ := Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)
    have hP_pos : 0 < P := by dsimp [P]; positivity
    have hP_eq : P = Q * Real.sqrt (2 * Real.pi * R) := hfactor
    change |P * (J - B₀)| ≤ _
    rw [abs_mul, abs_of_pos hP_pos]
    calc P * |J - B₀|
        ≤ P * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * B₀ +
              2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hJB hP_pos.le
      _ = P * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * B₀) +
            P * (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) := mul_add _ _ _
      _ = Q * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (Real.sqrt (2 * Real.pi * R) * B₀)) +
            P * (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) := by
          congr 1
          rw [hP_eq]
          ring
      _ ≤ Q * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) * (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹)) +
            2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
              Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hB₀_upper (by positivity)) hQ_pos.le
          · dsimp [P]
            calc Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) *
                  (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)))
                ≤ Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
                    (2 * Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ))) := by gcongr
              _ = 2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
                    Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) := by ring
  have hterm2 : |Q * (Real.sqrt (2 * Real.pi * R) * B₀ - 1)| ≤
      Q * (C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) := by
    rw [abs_mul, abs_of_pos hQ_pos]
    exact mul_le_mul_of_nonneg_left hB₀_asymp hQ_pos.le
  have hterm3 : |Q - 1| ≤ R ^ (-2 : ℝ) := abs_one_add_inv_sq_rpow_quarter_sub_one_le hR1
  change |Real.sqrt (2 * Real.pi) * (1 + ((n : ℤ) : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * J - 1| ≤ ε
  rw [Int.cast_natCast, hdecomp]
  have htri : |Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * (J - B₀) +
        Q * (Real.sqrt (2 * Real.pi * R) * B₀ - 1) + (Q - 1)| ≤
      |Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * (J - B₀)| +
        |Q * (Real.sqrt (2 * Real.pi * R) * B₀ - 1)| + |Q - 1| := by
    refine (abs_add_le _ _).trans ?_
    linarith [abs_add_le
      (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) * (J - B₀))
      (Q * (Real.sqrt (2 * Real.pi * R) * B₀ - 1))]
  have hE_le : E R ≤ ε := hM R hR_M
  have hsum_E : Q * ((1 / 72 : ℝ) * R ^ (-(2 / 5 : ℝ)) *
        (1 + C₀ * Real.sqrt (2 * Real.pi) * R⁻¹)) +
      2 * Real.sqrt (2 * Real.pi) * (2 * R ^ 2) ^ (1 / 4 : ℝ) *
        Real.exp (-(2 / Real.pi ^ 2) * R ^ (1 / 5 : ℝ)) +
      Q * (C₀ * Real.sqrt (2 * Real.pi) * R⁻¹) + R ^ (-2 : ℝ) = E R := by
    dsimp [E, Q]
    ring
  linarith

/-- **Uniform-in-space long-time asymptotic limit**: as $t \to \infty$,
`PaperLib.Lattice.heatKernel (1 / 2) j t / integerHeatProfile j t → 1` uniformly over all
`j : ℤ`. -/
theorem tendsto_latticeHeatKernel_div_integerHeatProfile_atTop :
    TendstoUniformly
      (fun (t : ℝ) (j : ℤ) ↦ PaperLib.Lattice.heatKernel (1 / 2) j t / integerHeatProfile j t)
      (fun _ ↦ (1 : ℝ)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨R₀, hR₀_pos, hbd⟩ :=
    exists_abs_latticeHeatKernel_div_integerHeatProfile_sub_one_le (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (max 1 R₀)] with t ht j
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₀).trans ht)
  have hR₀_le_t : R₀ ≤ t := (le_max_right 1 R₀).trans ht
  have hsq : R₀ ^ 2 ≤ (j : ℝ) ^ 2 + t ^ 2 := by
    have ht2 : R₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hR₀_pos.le hR₀_le_t 2
    linarith [sq_nonneg (j : ℝ)]
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbd j t ht_pos hsq) (half_lt_self hε)

/-- **Global two-sided comparability of the integer lattice heat kernel**: there exist constants
`0 < c₁` and `0 < C₁` such that for all `j : ℤ` and `0 < t`,
`c₁ * integerHeatProfile j t ≤ PaperLib.Lattice.heatKernel (1 / 2) j t` and
`PaperLib.Lattice.heatKernel (1 / 2) j t ≤ C₁ * integerHeatProfile j t`. -/
theorem exists_latticeHeatKernel_two_sided_bounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (j : ℤ) (t : ℝ), 0 < t →
        c₁ * integerHeatProfile j t ≤ PaperLib.Lattice.heatKernel (1 / 2) j t ∧
          PaperLib.Lattice.heatKernel (1 / 2) j t ≤ C₁ * integerHeatProfile j t := by
  obtain ⟨R₀, hR₀_pos, hasymp⟩ :=
    exists_abs_latticeHeatKernel_div_integerHeatProfile_sub_one_le (1 / 2) (by norm_num)
  let R₁ : ℝ := max 1 R₀
  have hR₁_ge_one : 1 ≤ R₁ := le_max_left 1 R₀
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_ge_one
  let N : ℕ := Nat.floor R₁
  let a₁ : ℝ := Real.exp (-R₁) / ((2 : ℝ) ^ N * (N.factorial : ℝ))
  let A₂ : ℝ := Real.exp R₁
  let A₁ : ℝ := Real.exp (R₁ ^ 2)
  let a₂ : ℝ := Real.exp (-R₁) /
    (Real.sqrt (2 * Real.pi) * (1 + R₁ ^ 2) ^ (1 / 4 : ℝ) * (2 * R₁) ^ N)
  have _hfac_pos : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
  have hA₂_pos : 0 < A₂ := by dsimp [A₂]; positivity
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have ha₂_pos : 0 < a₂ := by dsimp [a₂]; positivity
  let c₁ : ℝ := min (1 / 2) (a₁ / A₂)
  let C₁ : ℝ := max (3 / 2) (A₁ / a₂)
  refine ⟨c₁, by dsimp [c₁]; positivity, C₁, by dsimp [C₁]; positivity, fun j t ht ↦ ?_⟩
  by_cases hfar : R₁ ^ 2 ≤ (j : ℝ) ^ 2 + t ^ 2
  · have hR₀_sq : R₀ ^ 2 ≤ (j : ℝ) ^ 2 + t ^ 2 :=
      (pow_le_pow_left₀ hR₀_pos.le (le_max_right 1 R₀) 2).trans hfar
    have hbd := abs_le.mp (hasymp j t ht hR₀_sq)
    have hP_pos : 0 < integerHeatProfile j t := integerHeatProfile_pos j ht
    have hlow_half :
        (1 / 2 : ℝ) * integerHeatProfile j t ≤ PaperLib.Lattice.heatKernel (1 / 2) j t := by
      rw [← le_div_iff₀ hP_pos]
      linarith [hbd.1]
    have hhigh_32 :
        PaperLib.Lattice.heatKernel (1 / 2) j t ≤ (3 / 2 : ℝ) * integerHeatProfile j t := by
      rw [← div_le_iff₀ hP_pos]
      linarith [hbd.2]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hP_pos.le).trans hlow_half,
      hhigh_32.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP_pos.le)⟩
  · have hfar_lt : (j : ℝ) ^ 2 + t ^ 2 < R₁ ^ 2 := lt_of_not_ge hfar
    have hsymm_K : PaperLib.Lattice.heatKernel (1 / 2) j t =
        PaperLib.Lattice.heatKernel (1 / 2) (j.natAbs : ℤ) t := by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j <;> simp
    have hsymm_P : integerHeatProfile j t = integerHeatProfile (j.natAbs : ℤ) t := by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j <;> simp
    let n : ℕ := j.natAbs
    have hn_sq : (n : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
      dsimp [n]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j <;> simp
    rw [hsymm_K, hsymm_P]
    change c₁ * integerHeatProfile (n : ℤ) t ≤ PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t ∧
      PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t ≤ C₁ * integerHeatProfile (n : ℤ) t
    let R : ℝ := Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_le : R ≤ R₁ := by
      rw [← Real.sqrt_sq hR₁_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hn_sq, hfar_lt])
    have hn_le_R : (n : ℝ) ≤ R := by
      dsimp [R]
      have h1 : Real.sqrt ((n : ℝ) ^ 2) ≤ Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at h1
    have ht_le_R : t ≤ R := by
      dsimp [R]
      have h1 : Real.sqrt (t ^ 2) ≤ Real.sqrt ((n : ℝ) ^ 2 + t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (n : ℝ)])
      rwa [Real.sqrt_sq ht.le] at h1
    have hn_le_R₁ : (n : ℝ) ≤ R₁ := hn_le_R.trans hR_le
    have ht_le_R₁ : t ≤ R₁ := ht_le_R.trans hR_le
    have hn_le_N : n ≤ N := Nat.le_floor hn_le_R₁
    have hK_eq : PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t =
        Real.exp (-t) * Real.besselI (n : ℝ) t := by
      rw [PaperLib.Lattice.heatKernel_def, Int.cast_natCast]
      congr 2 <;> ring
    have hK_low : a₁ * t ^ n ≤ PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t := by
      have hb_term : (t / 2) ^ n / (n.factorial : ℝ) ≤ Real.besselI (n : ℝ) t := by
        have h0 := le_hasSum (Real.hasSum_besselI_natCast n t) 0 fun k _ ↦ by positivity
        simpa [div_pow] using h0
      have hpow2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hn_le_N
      have hfac_le : (n.factorial : ℝ) ≤ (N.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hn_le_N)
      have hb_low : t ^ n / ((2 : ℝ) ^ N * (N.factorial : ℝ)) ≤ Real.besselI (n : ℝ) t := by
        refine (le_trans ?_ hb_term)
        rw [div_pow, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hpow2 hfac_le (by positivity) (by positivity))
      have hexp_low : Real.exp (-R₁) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (neg_le_neg ht_le_R₁)
      rw [hK_eq]
      dsimp [a₁]
      calc Real.exp (-R₁) / ((2 : ℝ) ^ N * (N.factorial : ℝ)) * t ^ n
          = Real.exp (-R₁) * (t ^ n / ((2 : ℝ) ^ N * (N.factorial : ℝ))) := by ring
        _ ≤ Real.exp (-t) * Real.besselI (n : ℝ) t :=
            mul_le_mul hexp_low hb_low (by positivity) (Real.exp_pos _).le
    have hK_high : PaperLib.Lattice.heatKernel (1 / 2) (n : ℤ) t ≤ A₁ * t ^ n := by
      have hb_up := PaperLib.Real.besselI_le_factorial n ht.le
      have h2n_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hfac_ge : (1 : ℝ) ≤ (n.factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos n)
      have hden_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) :=
        one_le_mul_of_one_le_of_one_le h2n_ge hfac_ge
      have hpow_le : (t / 2) ^ n / (n.factorial : ℝ) ≤ t ^ n := by
        rw [div_pow, div_div]
        exact div_le_self (by positivity) hden_ge
      have hexp_up : Real.exp (-t) * Real.exp ((t / 2) ^ 2) ≤ Real.exp (R₁ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [ht, ht_le_R₁]
      rw [hK_eq]
      dsimp [A₁]
      calc Real.exp (-t) * Real.besselI (n : ℝ) t
          ≤ Real.exp (-t) * ((t / 2) ^ n * Real.exp ((t / 2) ^ 2) / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hb_up (Real.exp_pos _).le
        _ = (Real.exp (-t) * Real.exp ((t / 2) ^ 2)) * ((t / 2) ^ n / (n.factorial : ℝ)) := by ring
        _ ≤ Real.exp (R₁ ^ 2) * t ^ n :=
            mul_le_mul hexp_up hpow_le (by positivity) (Real.exp_pos _).le
    have hP_high : integerHeatProfile (n : ℤ) t ≤ A₂ * t ^ n := by
      rw [integerHeatProfile_def, Int.cast_natCast, Int.natAbs_natCast]
      have hpi_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.one_le_sqrt]
        linarith [Real.two_le_pi]
      have hrpow_ge : 1 ≤ (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith [sq_nonneg (n : ℝ), sq_nonneg t]) (by norm_num)
      have hden_ge : 1 ≤ Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) :=
        one_le_mul_of_one_le_of_one_le hpi_ge hrpow_ge
      have hexp_le : Real.exp (-t + R) ≤ Real.exp R₁ :=
        Real.exp_le_exp.mpr (by linarith [ht, hR_le])
      have hfrac_le : Real.exp (-t + R) /
          (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) ≤ Real.exp R₁ :=
        (div_le_self (Real.exp_pos _).le hden_ge).trans hexp_le
      have hpow_le : (t / ((n : ℝ) + R)) ^ n ≤ t ^ n := by
        rcases eq_or_ne n 0 with hn0 | hn0
        · rw [hn0]
          simp
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
          have hdiv_le : t / ((n : ℝ) + R) ≤ t := div_le_self ht.le (by linarith [hR_pos])
          exact pow_le_pow_left₀ (by positivity) hdiv_le n
      dsimp [A₂, R] at hfrac_le hpow_le ⊢
      exact mul_le_mul hfrac_le hpow_le (by positivity) (Real.exp_pos _).le
    have hP_low : a₂ * t ^ n ≤ integerHeatProfile (n : ℤ) t := by
      rw [integerHeatProfile_def, Int.cast_natCast, Int.natAbs_natCast]
      have hexp_ge : Real.exp (-R₁) ≤ Real.exp (-t + R) :=
        Real.exp_le_exp.mpr (by linarith [ht_le_R₁, hR_pos])
      have h1R_le : (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ) ≤ (1 + R₁ ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith [hfar_lt, hn_sq]) (by norm_num)
      have hfrac_ge : Real.exp (-R₁) /
          (Real.sqrt (2 * Real.pi) * (1 + R₁ ^ 2) ^ (1 / 4 : ℝ)) ≤
          Real.exp (-t + R) /
            (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) := by
        refine div_le_div₀ (Real.exp_pos _).le hexp_ge (by positivity) ?_
        exact mul_le_mul_of_nonneg_left h1R_le (by positivity)
      have h2R₁_ge : 1 ≤ 2 * R₁ := by linarith [hR₁_ge_one]
      have hpow_2R₁ : (2 * R₁) ^ n ≤ (2 * R₁) ^ N := pow_le_pow_right₀ h2R₁_ge hn_le_N
      have hnR_le : (n : ℝ) + R ≤ 2 * R₁ := by linarith [hn_le_R₁, hR_le]
      have hpow_ge : t ^ n / (2 * R₁) ^ N ≤ (t / ((n : ℝ) + R)) ^ n := by
        have hstep1 : t ^ n / (2 * R₁) ^ N ≤ t ^ n / (2 * R₁) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_2R₁
        have hstep2 : t / (2 * R₁) ≤ t / ((n : ℝ) + R) :=
          div_le_div_of_nonneg_left ht.le (by positivity) hnR_le
        rw [← div_pow] at hstep1
        exact hstep1.trans (pow_le_pow_left₀ (by positivity) hstep2 n)
      dsimp [a₂, R] at hfrac_ge hpow_ge ⊢
      calc Real.exp (-R₁) /
            (Real.sqrt (2 * Real.pi) * (1 + R₁ ^ 2) ^ (1 / 4 : ℝ) * (2 * R₁) ^ N) * t ^ n
          = (Real.exp (-R₁) / (Real.sqrt (2 * Real.pi) * (1 + R₁ ^ 2) ^ (1 / 4 : ℝ))) *
              (t ^ n / (2 * R₁) ^ N) := by ring
        _ ≤ Real.exp (-t + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2)) /
              (Real.sqrt (2 * Real.pi) * (1 + (n : ℝ) ^ 2 + t ^ 2) ^ (1 / 4 : ℝ)) *
              (t / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + t ^ 2))) ^ n :=
            mul_le_mul hfrac_ge hpow_ge (by positivity) (by positivity)
    have hP_pos : 0 < integerHeatProfile (n : ℤ) t := integerHeatProfile_pos (n : ℤ) ht
    refine ⟨?_, ?_⟩
    · have h1 : c₁ * integerHeatProfile (n : ℤ) t ≤ (a₁ / A₂) * integerHeatProfile (n : ℤ) t :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hP_pos.le
      have h2 : (a₁ / A₂) * integerHeatProfile (n : ℤ) t ≤ a₁ * t ^ n := by
        calc (a₁ / A₂) * integerHeatProfile (n : ℤ) t
            ≤ (a₁ / A₂) * (A₂ * t ^ n) :=
              mul_le_mul_of_nonneg_left hP_high (div_nonneg ha₁_pos.le hA₂_pos.le)
          _ = a₁ * t ^ n := by field_simp [hA₂_pos.ne']
      exact (h1.trans h2).trans hK_low
    · have h1 : A₁ * t ^ n ≤ (A₁ / a₂) * integerHeatProfile (n : ℤ) t := by
        calc A₁ * t ^ n
            = (A₁ / a₂) * (a₂ * t ^ n) := by field_simp [ha₂_pos.ne']
          _ ≤ (A₁ / a₂) * integerHeatProfile (n : ℤ) t :=
              mul_le_mul_of_nonneg_left hP_low (div_nonneg hA₁_pos.le ha₂_pos.le)
      have h2 : (A₁ / a₂) * integerHeatProfile (n : ℤ) t ≤ C₁ * integerHeatProfile (n : ℤ) t :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hP_pos.le
      exact (hK_high.trans h1).trans h2

end Lattice
