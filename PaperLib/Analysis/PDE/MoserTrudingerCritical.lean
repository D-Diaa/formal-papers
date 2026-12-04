/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.BallDirichletModes
public import PaperLib.Analysis.SobolevSymmetrization.CriticalMoserTrudinger
public import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
import PaperLib.Analysis.PDE.FelliSchneider
import PaperLib.Analysis.Sobolev.WeightedRadialApprox
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Critical Moser–Trudinger Sharpness, CKN Weighted Inequalities, and Lyapunov–Schmidt Reduction

This module develops the sharp two-dimensional `4π` Moser–Trudinger inequality and logarithmic
Moser blow-up sequence, the Caffarelli–Kohn–Nirenberg (CKN) weighted Sobolev exponents, Felli–
Schneider symmetry-breaking threshold, and weighted Hardy–CKN remainder identity (`b = a + 1`), and
the finite-dimensional variational Lyapunov–Schmidt reduction framework:

1. **CKN critical exponent (`cknCritExp`), Felli–Schneider curve (`felliSchneiderCurve`), and
   weighted Hardy–CKN remainder identity (`ckn_hardy_remainder_identity`, `ckn_hardy_inequality`)**:
   exact algebraic properties of `b_FS(a)` (`b_FS(0) = 0`, `b_FS(a) < a + 1`, `a < b_FS(a) ↔ a < 0`)
   and the sharp `((n - 2 - 2a) / 2)^2` weighted Hardy–CKN identity on `C^1_c(ℝ^n \ {0})` under
   standard Lean axioms.
2. **Variational Lyapunov–Schmidt reducer (`LyapunovSchmidtReducer`,
   `existsUnique_orth_contraction_fixedPoint`, `variational_lyapunov_schmidt_reduction`)**:
   quantitative Banach contraction solver on closed orthogonal subspaces and exact critical-point
   lifting from the reduced functional `Ĩ(ξ) = I(z_ξ + w(ξ))` under standard Lean axioms.
3. **Sharp `4π` Moser–Trudinger bound and Moser sequence blow-up (`moserUnitDiskSeq`,
   `moser_trudinger_two_dim_subcritical_and_critical`, `moser_4pi_sharpness_witness`)**:
   uniform `α ∈ [0, 4π]` exponential bound on bounded planar domains `Ω ⊂ ℝ^2` and explicit unit-
   disk blow-up `∫_{B_1} exp(α m_k^2) ≥ π k^(α / (2π) - 2) → +∞` for `α > 4π` under standard Lean
   axioms.
4. **Radial CKN admissibility (`IsRadialCKNAdmissible`), Felli–Schneider symmetry breaking
   (`ckn_felli_schneider_symmetry_breaking`, proved under standard Lean axioms), published
   Dolbeault–Esteban–Loss literature pillar (`ckn_dolbeault_esteban_loss_radial_rigidity`), and
   corollaries/witnesses (`moser_trudinger_sharp_4pi`, `ckn_radial_rigidity_above_felli_schneider`,
   `ckn_neg_weight_symmetry_breaking_witness`, `isRadialCKNAdmissible_exp_neg_sq_witness`,
   `not_isRadialCKNAdmissible_jump`, `not_isRadialCKNAdmissible_const_one`)**.

## Main declarations

* `PaperLib.Analysis.PDE.cknCritExp`, `PaperLib.Analysis.PDE.felliSchneiderCurve`,
  `PaperLib.Analysis.PDE.cknGradEnergy`, `PaperLib.Analysis.PDE.cknWeightedLpIntegral`,
  `PaperLib.Analysis.PDE.ckn_hardy_remainder_identity`,
  `PaperLib.Analysis.PDE.ckn_hardy_inequality`
* `PaperLib.Analysis.PDE.LyapunovSchmidtReducer`,
  `PaperLib.Analysis.PDE.existsUnique_orth_contraction_fixedPoint`,
  `PaperLib.Analysis.PDE.variational_lyapunov_schmidt_reduction`
* `PaperLib.Analysis.PDE.moserUnitDiskSeq`, `PaperLib.Analysis.PDE.moserUnitDiskSeq_def`,
  `PaperLib.Analysis.PDE.moser_trudinger_two_dim_subcritical_and_critical`
* `PaperLib.Analysis.PDE.IsRadialCKNAdmissible`, `PaperLib.Analysis.PDE.isRadialCKNAdmissible_def`,
  `PaperLib.Analysis.PDE.ckn_inequality_of_isRadialCKNAdmissible`,
  `PaperLib.Analysis.PDE.ckn_dolbeault_esteban_loss_radial_rigidity`,
  `PaperLib.Analysis.PDE.ckn_felli_schneider_symmetry_breaking`,
  `PaperLib.Analysis.PDE.moser_trudinger_sharp_4pi`,
  `PaperLib.Analysis.PDE.ckn_radial_rigidity_above_felli_schneider`,
  `PaperLib.Analysis.PDE.not_isRadialCKNAdmissible_jump`,
  `PaperLib.Analysis.PDE.not_isRadialCKNAdmissible_const_one`

## Source correspondence

* Literature: J. Moser, *Indiana Univ. Math. J.* **20** (1971), 1077–1092;
  L. Caffarelli, R. Kohn, and L. Nirenberg, *Compos. Math.* **53** (1984), 259–275;
  V. Felli and M. Schneider, *J. Differential Equations* **191** (2003), 121–142;
  J. Dolbeault, M. J. Esteban, and M. Loss, *Invent. Math.* **206** (2016), 397–420;
  A. Ambrosetti and A. Malchiodi, *Perturbation Methods and Semilinear Elliptic Problems on `ℝ^n`*,
  Birkhäuser, 2006.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.PDE

/-! ### 1. CKN Exponents, Felli–Schneider Curve, and Weighted Hardy–CKN Remainder Identity -/

/-- The critical Caffarelli–Kohn–Nirenberg exponent `p = 2 n / (n - 2 + 2 (b - a))`, guarded by
`0` outside the positive-denominator regime `n - 2 + 2 (b - a) > 0`. -/
def cknCritExp (n : ℕ) (a b : ℝ) : ℝ :=
  if (n : ℝ) - 2 + 2 * (b - a) ≤ 0 then 0 else 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a))

/-- Definitional unfolding of `cknCritExp`. -/
theorem cknCritExp_def (n : ℕ) (a b : ℝ) :
    cknCritExp n a b =
      if (n : ℝ) - 2 + 2 * (b - a) ≤ 0 then 0
      else 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a)) := by
  rfl

/-- Guarded vanishing of `cknCritExp` when `(n : ℝ) - 2 + 2 * (b - a) ≤ 0`. -/
@[simp]
theorem cknCritExp_of_nonpos {n : ℕ} {a b : ℝ} (h : (n : ℝ) - 2 + 2 * (b - a) ≤ 0) :
    cknCritExp n a b = 0 := by
  simp [cknCritExp, h]

/-- Active formula for `cknCritExp` when `0 < (n : ℝ) - 2 + 2 * (b - a)`. -/
theorem cknCritExp_of_pos {n : ℕ} {a b : ℝ} (h : 0 < (n : ℝ) - 2 + 2 * (b - a)) :
    cknCritExp n a b = 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a)) := by
  simp [cknCritExp, not_le.mpr h]

/-- Strict positivity of `cknCritExp n a b` for `3 ≤ n` and `a ≤ b`. -/
theorem cknCritExp_pos {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    0 < cknCritExp n a b := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 + 2 * (b - a) := by linarith
  rw [cknCritExp_of_pos hden]
  exact div_pos (by linarith) hden

/-- At the weighted Hardy endpoint `b = a + 1` (`1 ≤ n`), `cknCritExp n a (a + 1) = 2`. -/
@[simp]
theorem cknCritExp_hardy_endpoint {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    cknCritExp n a (a + 1) = 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) - 2 + 2 * ((a + 1) - a) = (n : ℝ) := by ring
  rw [cknCritExp_of_pos (by linarith), hden]
  field_simp [(by linarith : (n : ℝ) ≠ 0)]

/-- At `a = b = 0` (`3 ≤ n`), `cknCritExp n 0 0 = 2 * n / (n - 2)`. -/
theorem cknCritExp_sobolev {n : ℕ} (hn : 3 ≤ n) :
    cknCritExp n 0 0 = 2 * (n : ℝ) / ((n : ℝ) - 2) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [cknCritExp_of_pos (by linarith)]
  ring

/-- The Felli–Schneider symmetry-breaking threshold curve
`b_FS(a) = n (n - 2 - 2 a) / (2 √((n - 2 - 2 a)^2 + 4 (n - 1))) + a - (n - 2) / 2` for `n ≥ 3`,
guarded by `a` when `n < 3`. -/
def felliSchneiderCurve (n : ℕ) (a : ℝ) : ℝ :=
  if n < 3 then a
  else
    (n : ℝ) * ((n : ℝ) - 2 - 2 * a) /
        (2 * Real.sqrt (((n : ℝ) - 2 - 2 * a) ^ 2 + 4 * ((n : ℝ) - 1))) +
      a - ((n : ℝ) - 2) / 2

/-- Definitional unfolding of `felliSchneiderCurve`. -/
theorem felliSchneiderCurve_def (n : ℕ) (a : ℝ) :
    felliSchneiderCurve n a =
      if n < 3 then a
      else
        (n : ℝ) * ((n : ℝ) - 2 - 2 * a) /
            (2 * Real.sqrt (((n : ℝ) - 2 - 2 * a) ^ 2 + 4 * ((n : ℝ) - 1))) +
          a - ((n : ℝ) - 2) / 2 := by
  rfl

/-- Guarded evaluation of `felliSchneiderCurve` for `n < 3`. -/
@[simp]
theorem felliSchneiderCurve_of_lt_three {n : ℕ} (hn : n < 3) (a : ℝ) :
    felliSchneiderCurve n a = a := by
  simp [felliSchneiderCurve, hn]

/-- Formula for `felliSchneiderCurve n a` in dimensions `n ≥ 3`. -/
theorem felliSchneiderCurve_of_three_le {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    felliSchneiderCurve n a =
      (n : ℝ) * ((n : ℝ) - 2 - 2 * a) /
          (2 * Real.sqrt (((n : ℝ) - 2 - 2 * a) ^ 2 + 4 * ((n : ℝ) - 1))) +
        a - ((n : ℝ) - 2) / 2 := by
  simp [felliSchneiderCurve, not_lt.mpr hn]

/-- At unweighted Sobolev exponent `a = 0`, `felliSchneiderCurve n 0 = 0` for every `n : ℕ`. -/
@[simp]
theorem felliSchneiderCurve_zero (n : ℕ) : felliSchneiderCurve n 0 = 0 := by
  by_cases hn : n < 3
  · simp [hn]
  · have hn3 : 3 ≤ n := not_lt.mp hn
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [felliSchneiderCurve_of_three_le hn3]
    have hrad : ((n : ℝ) - 2 - 2 * 0) ^ 2 + 4 * ((n : ℝ) - 1) = (n : ℝ) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by linarith)]
    field_simp [(by linarith : (n : ℝ) ≠ 0)]
    ring

/-- Strict upper bound `felliSchneiderCurve n a < a + 1` for all `3 ≤ n` and `a : ℝ`. -/
theorem felliSchneiderCurve_lt_add_one {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    felliSchneiderCurve n a < a + 1 := by
  rw [felliSchneiderCurve_of_three_le hn]
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set d : ℝ := (n : ℝ) - 2 - 2 * a
  set rad : ℝ := d ^ 2 + 4 * ((n : ℝ) - 1)
  have hrad_pos : 0 < rad := by simp only [rad]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt rad := Real.sqrt_pos.mpr hrad_pos
  have hd_lt_sqrt : d < Real.sqrt rad := by
    by_cases hd : d ≤ 0
    · exact hd.trans_lt hsqrt_pos
    · push Not at hd
      rw [← Real.sqrt_sq hd.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg d) (by simp only [rad]; linarith)
  have hquot : (n : ℝ) * d / (2 * Real.sqrt rad) < (n : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two hsqrt_pos) zero_lt_two]
    nlinarith
  linarith

/-- Characterization of the non-trivial Felli–Schneider symmetry-breaking regime: for `3 ≤ n` and
`a < (n - 2) / 2`, `a < felliSchneiderCurve n a` holds if and only if `a < 0`. -/
theorem lt_felliSchneiderCurve_iff_neg {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) :
    a < felliSchneiderCurve n a ↔ a < 0 := by
  rw [felliSchneiderCurve_of_three_le hn]
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set d : ℝ := (n : ℝ) - 2 - 2 * a
  have hd_pos : 0 < d := by simp only [d]; linarith
  set rad : ℝ := d ^ 2 + 4 * ((n : ℝ) - 1)
  have hrad_pos : 0 < rad := by simp only [rad]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt rad := Real.sqrt_pos.mpr hrad_pos
  have hstep1 :
      a < (n : ℝ) * d / (2 * Real.sqrt rad) + a - ((n : ℝ) - 2) / 2 ↔
        ((n : ℝ) - 2) * Real.sqrt rad < (n : ℝ) * d := by
    constructor
    · intro h
      have h1 : ((n : ℝ) - 2) / 2 < (n : ℝ) * d / (2 * Real.sqrt rad) := by linarith
      rw [div_lt_div_iff₀ zero_lt_two (mul_pos zero_lt_two hsqrt_pos)] at h1
      linarith
    · intro h
      have h1 : ((n : ℝ) - 2) / 2 < (n : ℝ) * d / (2 * Real.sqrt rad) := by
        rw [div_lt_div_iff₀ zero_lt_two (mul_pos zero_lt_two hsqrt_pos)]
        linarith
      linarith
  rw [hstep1]
  have hlhs_nn : 0 ≤ ((n : ℝ) - 2) * Real.sqrt rad := mul_nonneg (by linarith) hsqrt_pos.le
  have hrhs_nn : 0 ≤ (n : ℝ) * d := mul_nonneg (by linarith) hd_pos.le
  rw [← sq_lt_sq₀ hlhs_nn hrhs_nn, mul_pow, Real.sq_sqrt hrad_pos.le]
  have :
      ((n : ℝ) * d) ^ 2 - ((n : ℝ) - 2) ^ 2 * rad =
        4 * ((n : ℝ) - 1) * (d ^ 2 - ((n : ℝ) - 2) ^ 2) := by
    simp only [rad]; ring
  constructor
  · intro hsq
    have : 0 < 4 * ((n : ℝ) - 1) * (d ^ 2 - ((n : ℝ) - 2) ^ 2) := by linarith
    have hd_sq : ((n : ℝ) - 2) ^ 2 < d ^ 2 := by
      by_contra hle; push Not at hle
      have : 4 * ((n : ℝ) - 1) * (d ^ 2 - ((n : ℝ) - 2) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hd_gt : (n : ℝ) - 2 < d := (sq_lt_sq₀ (by linarith) hd_pos.le).mp hd_sq
    simp only [d] at hd_gt
    linarith
  · intro ha_neg
    have hd_gt : (n : ℝ) - 2 < d := by simp only [d]; linarith
    have hd_sq : ((n : ℝ) - 2) ^ 2 < d ^ 2 := (sq_lt_sq₀ (by linarith) hd_pos.le).mpr hd_gt
    have : 0 < 4 * ((n : ℝ) - 1) * (d ^ 2 - ((n : ℝ) - 2) ^ 2) :=
      mul_pos (by linarith) (sub_pos.mpr hd_sq)
    linarith

/-- The weighted CKN Dirichlet energy `∫_{ℝ^n} ‖x‖^(-2 a) ‖∇ u(x)‖^2 dx`. -/
def cknGradEnergy (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2

/-- Definitional unfolding of `cknGradEnergy`. -/
theorem cknGradEnergy_def (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    cknGradEnergy n a u =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 := by
  rfl

/-- At `u = 0`, `cknGradEnergy n a 0 = 0`. -/
@[simp]
theorem cknGradEnergy_zero (n : ℕ) (a : ℝ) : cknGradEnergy n a 0 = 0 := by
  have hg : gradient (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 :=
    funext fun x ↦ (hasGradientAt_const x (0 : ℝ)).gradient
  rw [cknGradEnergy, hg]
  simp

/-- Nonnegativity of `cknGradEnergy`. -/
theorem cknGradEnergy_nonneg (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ cknGradEnergy n a u :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg _)

/-- The weighted CKN `L^p` integral `∫_{ℝ^n} (‖x‖^(-b) |u(x)|)^(cknCritExp n a b) dx`. -/
def cknWeightedLpIntegral (n : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ cknCritExp n a b

/-- Definitional unfolding of `cknWeightedLpIntegral`. -/
theorem cknWeightedLpIntegral_def (n : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    cknWeightedLpIntegral n a b u =
      ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ cknCritExp n a b := by
  rfl

/-- At `u = 0` (`3 ≤ n`, `a ≤ b`), `cknWeightedLpIntegral n a b 0 = 0`. -/
@[simp]
theorem cknWeightedLpIntegral_zero {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    cknWeightedLpIntegral n a b 0 = 0 := by
  have hp : cknCritExp n a b ≠ 0 := (cknCritExp_pos hn hab).ne'
  simp [cknWeightedLpIntegral, Real.zero_rpow hp]

/-- Nonnegativity of `cknWeightedLpIntegral`. -/
theorem cknWeightedLpIntegral_nonneg (n : ℕ) (a b : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ cknWeightedLpIntegral n a b u :=
  integral_nonneg fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)) _

/-- At the weighted Hardy endpoint `b = a + 1` (`1 ≤ n`),
`cknWeightedLpIntegral n a (a + 1) u = ∫ x, ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2`. -/
theorem cknWeightedLpIntegral_hardy_endpoint {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    cknWeightedLpIntegral n a (a + 1) u =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2 := by
  rw [cknWeightedLpIntegral_def, cknCritExp_hardy_endpoint hn]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_two, mul_pow, sq_abs, ← Real.rpow_natCast (‖x‖ ^ (-(a + 1))) 2,
    ← Real.rpow_mul (norm_nonneg x)]
  have hexp : -(a + 1) * ((2 : ℕ) : ℝ) = -(2 * a + 2) := by push_cast; ring
  rw [hexp]

private lemma integral_fderivDivergence_eq_zero_of_compact {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f := by
      change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
      exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (m + 1) → ℝ,
        (∑ j : Fin (m + 1), fderiv ℝ f u (Pi.single j 1) j) =
          fderivDivergence F (e.symm u) := by
      intro u; rw [fderivDivergence_apply]
      have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
        pj.hasFDerivAt.comp u hfd.hasFDerivAt
      let qj : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
        (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
      have hchain : HasFDerivAt (pj ∘ f)
          ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
        hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
      have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    have hme_eq : ∀ u : Fin (m + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma fderivDivergence_smul_id {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    fderivDivergence (fun z ↦ φ z • z) x = fderiv ℝ φ x x + (n : ℝ) * φ x := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun z ↦ φ z * z j) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x (x j • EuclideanSpace.single j 1) + φ x := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd : HasFDerivAt (fun z ↦ φ z * z j) _ x :=
      (hφ.hasFDerivAt.mul qj.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, map_smul]
    have hqj : qj (EuclideanSpace.single j 1) = 1 := by simp [qj]
    have hqjx : qj x = x j := rfl
    rw [hqj, hqjx]; ring
  have hsum : (∑ j : Fin n, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (φ z • z) j) x
      (EuclideanSpace.single j 1)) =
      ∑ j : Fin n, (fderiv ℝ φ x (x j • EuclideanSpace.single j 1) + φ x) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, Finset.sum_add_distrib, ← map_sum]
  have hx_sum : (∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ)) = x := by
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    apply e.injective
    ext k
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hjk
      rw [map_smul, Pi.smul_apply]
      have h0 : e (EuclideanSpace.single j (1 : ℝ)) k = 0 := by
        change (EuclideanSpace.single j (1 : ℝ)) k = 0
        simp [hjk.symm]
      rw [h0, smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hx_sum]
  simp

private lemma contDiff_away_from_zero_mul {n : ℕ} (p : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, g z = 0) :
    ContDiff ℝ 1 (fun x ↦ ‖x‖ ^ p * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
  · have hev : (fun z ↦ ‖z‖ ^ p * g z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hzδ : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ :=
        ball_subset_ball (by linarith) hz
      simp [hzero z hzδ]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hnx : 0 < ‖x‖ := by
      rw [mem_ball_zero_iff, not_lt] at hx
      linarith
    have hnsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
    have hnsq_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using contDiff_id.inner ℝ contDiff_id
    have hrpow_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2) ^ (p / 2)) x :=
      hnsq_cd.contDiffAt.rpow_const_of_ne hnsq_pos.ne'
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p * g z) =ᶠ[𝓝 x]
        fun z ↦ (‖z‖ ^ 2) ^ (p / 2) * g z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hnx)] with z _
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
      congr 2; ring
    exact (hrpow_cd.mul hg.contDiffAt).congr_of_eventuallyEq heq

private lemma continuous_away_from_zero_mul {n : ℕ} (p : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, g z = 0) :
    Continuous (fun x ↦ ‖x‖ ^ p * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
  · have hev : (fun z ↦ ‖z‖ ^ p * g z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      simp [hzero z (ball_subset_ball (by linarith) hz)]
    exact continuousAt_const.congr hev.symm
  · have hnx : 0 < ‖x‖ := by
      rw [mem_ball_zero_iff, not_lt] at hx
      linarith
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul hg.continuousAt

/-- **Exact weighted Hardy–CKN remainder identity (`b = a + 1`)**: for every `n ≥ 1`, `a ∈ ℝ`, and
`u ∈ C^1_c(ℝ^n \ {0})`,
`cknGradEnergy n a u - ((n - 2 - 2a) / 2)^2 * cknWeightedLpIntegral n a (a + 1) u` equals the
nonnegative squared remainder integral
`∫_{ℝ^n} ‖‖x‖^(-a) • ∇ u(x) + ((n - 2 - 2a) / 2 * ‖x‖^(-a - 2) * u(x)) • x‖^2 dx`. -/
theorem ckn_hardy_remainder_identity {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u) :
    cknGradEnergy n a u - (((n : ℝ) - 2 - 2 * a) / 2) ^ 2 *
        cknWeightedLpIntegral n a (a + 1) u =
      ∫ x : EuclideanSpace ℝ (Fin n),
        ‖‖x‖ ^ (-a) • gradient u x +
          ((((n : ℝ) - 2 - 2 * a) / 2) * ‖x‖ ^ (-(a + 2)) * u x) • x‖ ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport u).isOpen_compl 0 h0
  have hu_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, u z = 0 := fun z hz ↦ by
    by_contra hne
    exact hδ_ball hz (subset_tsupport u (Function.mem_support.mpr hne))
  have hgrad_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2), gradient u z = 0 := by
    intro z hz
    have hev : u =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hu_ball w (ball_subset_ball (by linarith) hw)
    have hfd : HasFDerivAt u (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    rw [gradient, hfd.fderiv, map_zero]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_away_from_zero_mul (-(2 * a + 2)) (hu.pow 2) hδ_pos fun z hz ↦ by simp [hu_ball z hz]
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ φ x • x
  have hF_cd : ContDiff ℝ 1 F := hφ_cd.smul contDiff_id
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.mono hsupp fun x hx ↦ ?_
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp [F, φ, hx]
  obtain ⟨_, hdiv_zero⟩ := integral_fderivDivergence_eq_zero_of_compact hn hF_cd hF_supp
  set γ : ℝ := ((n : ℝ) - 2 - 2 * a) / 2
  have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      fderivDivergence F x =
        2 * γ * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) +
          2 * (‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) := by
    intro x
    rw [fderivDivergence_smul_id (hφ_cd.differentiable one_ne_zero x)]
    by_cases hx0 : x = 0
    · subst hx0
      have hφ_ev : φ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with z hz
        simp [φ, hu_ball z hz]
      have hd0 : fderiv ℝ φ 0 = 0 :=
        ((hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq
          hφ_ev).fderiv
      rw [hd0]
      simp [φ, hu_ball 0 (mem_ball_self hδ_pos)]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hnsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hnsq_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hrpow_d : HasDerivAt (fun t : ℝ ↦ t ^ (-(a + 1)))
          (-(a + 1) * (‖x‖ ^ 2) ^ (-(a + 1) - 1)) (‖x‖ ^ 2) :=
        ((hasDerivAt_id (‖x‖ ^ 2)).rpow_const (p := -(a + 1)) (Or.inl hnsq_pos.ne')).congr_deriv
          (by simp)
      have hw_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2) ^ (-(a + 1)))
          ((-(a + 1) * (‖x‖ ^ 2) ^ (-(a + 1) - 1)) • ((2 : ℕ) • innerSL ℝ x)) x :=
        (hrpow_d.comp_hasFDerivAt x hnsq_fd).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hu_diff : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
      have hu2_fd : HasFDerivAt (fun z ↦ u z ^ 2)
          (((2 : ℝ) * u x) • fderiv ℝ u x) x := by
        refine (hu_diff.hasFDerivAt.pow 2).congr_fderiv ?_
        ext v; simp
      have hφ_eq : φ =ᶠ[𝓝 x] fun z ↦ (‖z‖ ^ 2) ^ (-(a + 1)) * u z ^ 2 := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with z _
        simp only [φ]
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
        congr 2; ring
      have hφ_fd := (hw_fd.mul hu2_fd).congr_of_eventuallyEq hφ_eq
      rw [hφ_fd.fderiv]
      have hgrad_x : fderiv ℝ u x x = ⟪x, gradient u x⟫_ℝ := by
        rw [(hasGradientAt_iff_hasFDerivAt.mp hu_diff.hasGradientAt).fderiv,
          InnerProductSpace.toDual_apply_apply, real_inner_comm]
      have hpow1 : (‖x‖ ^ 2) ^ (-(a + 1) - 1) * ‖x‖ ^ 2 = ‖x‖ ^ (-(2 * a + 2)) := by
        rw [← Real.rpow_add_one hnsq_pos.ne', ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul hnx.le]
        congr 1; ring
      have hpow0 : (‖x‖ ^ 2) ^ (-(a + 1)) = ‖x‖ ^ (-(2 * a + 2)) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
        congr 1; norm_num; ring
      simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul, hgrad_x, φ, γ]
      calc (‖x‖ ^ 2) ^ (-(a + 1)) * (2 * u x * ⟪x, gradient u x⟫_ℝ) +
              u x ^ 2 * (-(a + 1) * (‖x‖ ^ 2) ^ (-(a + 1) - 1) * (2 * ‖x‖ ^ 2)) +
              (n : ℝ) * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2)
          = -(2 * (a + 1)) * ((‖x‖ ^ 2) ^ (-(a + 1) - 1) * ‖x‖ ^ 2) * u x ^ 2 +
              2 * (‖x‖ ^ 2) ^ (-(a + 1)) * u x * ⟪x, gradient u x⟫_ℝ +
              (n : ℝ) * ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2 := by ring
        _ = 2 * (((n : ℝ) - 2 - 2 * a) / 2) * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) +
              2 * (‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) := by
            rw [hpow1, hpow0]
            ring
  have hgrad_cont : Continuous (gradient u) := hu.continuous_gradient one_ne_zero
  have hint_g : Integrable (fun x ↦ ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2) := by
    have hc := continuous_away_from_zero_mul (-(2 * a)) (hgrad_cont.norm.pow 2)
      (half_pos hδ_pos) fun z hz ↦ by simp [hgrad_ball z hz]
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.mono hsupp.gradient fun x hx ↦ ?_)
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp [hx]
  have hint_u2 : Integrable (fun x ↦ ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) := by
    have hc := continuous_away_from_zero_mul (-(2 * a + 2)) (hu.continuous.pow 2) hδ_pos
      fun z hz ↦ by simp [hu_ball z hz]
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.mono hsupp fun x hx ↦ ?_)
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp [hx]
  have hint_cross : Integrable (fun x ↦ ‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) := by
    have heq_c : (fun x ↦ ‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) =
        fun x ↦ ‖x‖ ^ (-(2 * a + 2)) * (u x * ⟪x, gradient u x⟫_ℝ) := funext fun _ ↦ mul_assoc _ _ _
    rw [heq_c]
    have hc := continuous_away_from_zero_mul (-(2 * a + 2))
      (hu.continuous.mul (continuous_id.inner hgrad_cont)) hδ_pos fun z hz ↦ by simp [hu_ball z hz]
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.mono hsupp fun x hx ↦ ?_)
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp [hx]
  have hcross_eq :
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ =
        -γ * ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2 := by
    have hsum_zero :
        (2 * γ) * (∫ x, ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) +
          2 * (∫ x, ‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) = 0 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_u2.const_mul _) (hint_cross.const_mul _)]
      simpa only [← hdiv_pt] using hdiv_zero
    linarith
  have hpt_sq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖‖x‖ ^ (-a) • gradient u x + (γ * ‖x‖ ^ (-(a + 2)) * u x) • x‖ ^ 2 =
        ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 +
          2 * γ * (‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) +
          γ ^ 2 * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp [hu_ball 0 (mem_ball_self hδ_pos), hgrad_ball 0 (mem_ball_self (half_pos hδ_pos))]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, ← Real.rpow_natCast (‖x‖ ^ (-a)) 2, ← Real.rpow_mul hnx.le]
      have hp1 : ‖x‖ ^ (-a * ((2 : ℕ) : ℝ)) = ‖x‖ ^ (-(2 * a)) := by
        congr 1; norm_num; ring
      have hp2 : ‖x‖ ^ (-a) * ‖x‖ ^ (-(a + 2)) = ‖x‖ ^ (-(2 * a + 2)) := by
        rw [← Real.rpow_add hnx]; congr 1; ring
      have hp3 : (‖x‖ ^ (-(a + 2))) ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ (-(2 * a + 2)) := by
        rw [← Real.rpow_natCast (‖x‖ ^ (-(a + 2))) 2, ← Real.rpow_mul hnx.le,
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnx]
        congr 1; norm_num; ring
      have hcomm : ⟪gradient u x, x⟫_ℝ = ⟪x, gradient u x⟫_ℝ := real_inner_comm _ _
      simp only [conj_trivial, hcomm]
      rw [hp1]
      calc ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 +
              2 * (‖x‖ ^ (-a) * (γ * ‖x‖ ^ (-(a + 2)) * u x * ⟪x, gradient u x⟫_ℝ)) +
              (γ * ‖x‖ ^ (-(a + 2)) * u x) ^ 2 * ‖x‖ ^ 2
          = ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 +
              2 * γ * ((‖x‖ ^ (-a) * ‖x‖ ^ (-(a + 2))) * u x * ⟪x, gradient u x⟫_ℝ) +
              γ ^ 2 * (((‖x‖ ^ (-(a + 2))) ^ 2 * ‖x‖ ^ 2) * u x ^ 2) := by ring
        _ = ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 +
              2 * γ * (‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) +
              γ ^ 2 * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) := by rw [hp2, hp3]
  have hint_ab := hint_g.add (hint_cross.const_mul (2 * γ))
  have hrhs_int :
      ∫ x : EuclideanSpace ℝ (Fin n),
          (‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2 +
            2 * γ * (‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) +
            γ ^ 2 * (‖x‖ ^ (-(2 * a + 2)) * u x ^ 2)) =
        (∫ x, ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2) +
          2 * γ * (∫ x, ‖x‖ ^ (-(2 * a + 2)) * u x * ⟪x, gradient u x⟫_ℝ) +
          γ ^ 2 * (∫ x, ‖x‖ ^ (-(2 * a + 2)) * u x ^ 2) := by
    have h1 := integral_add hint_ab (hint_u2.const_mul (γ ^ 2))
    have h2 := integral_add hint_g (hint_cross.const_mul (2 * γ))
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  rw [cknGradEnergy_def, cknWeightedLpIntegral_hardy_endpoint hn,
    integral_congr_ae (ae_of_all _ hpt_sq), hrhs_int, hcross_eq]
  ring

/-- **Sharp weighted Hardy–CKN inequality at `b = a + 1`**: for every `n ≥ 1`, `a ∈ ℝ`, and
`u ∈ C^1_c(ℝ^n \ {0})`,
`((n - 2 - 2 a) / 2)^2 * cknWeightedLpIntegral n a (a + 1) u ≤ cknGradEnergy n a u`. -/
theorem ckn_hardy_inequality {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u) :
    (((n : ℝ) - 2 - 2 * a) / 2) ^ 2 * cknWeightedLpIntegral n a (a + 1) u ≤
      cknGradEnergy n a u := by
  have hid := ckn_hardy_remainder_identity hn a hu hsupp h0
  have hrhs :
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin n),
        ‖‖x‖ ^ (-a) • gradient u x +
          ((((n : ℝ) - 2 - 2 * a) / 2) * ‖x‖ ^ (-(a + 2)) * u x) • x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### 2. Variational Lyapunov–Schmidt Reducer and Quantitative Contraction Solver -/

/-- Finite-dimensional variational Lyapunov–Schmidt reducer for an energy functional `I : H → ℝ`
around a parametrized manifold `z : P → H` over an open parameter domain `paramDomain ⊆ P`. -/
@[ext]
structure LyapunovSchmidtReducer {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P] (I : H → ℝ) (z : P → H) where
  /-- Open parameter domain `𝒪 ⊆ P`. -/
  paramDomain : Set P
  /-- Openness of `paramDomain`. -/
  isOpen_paramDomain : IsOpen paramDomain
  /-- Orthogonal subspace `K_ξ^⊥ ≤ H` at each parameter `ξ`. -/
  orthSubspace : P → Submodule ℝ H
  /-- Closedness of `orthSubspace ξ` in `H` for `ξ ∈ paramDomain`. -/
  isClosed_orthSubspace : ∀ ξ ∈ paramDomain, IsClosed (orthSubspace ξ : Set H)
  /-- Continuous linear projection `Π_ξ^⊥ : H →L[ℝ] H` onto `orthSubspace ξ`. -/
  orthProj : P → (H →L[ℝ] H)
  /-- Image of `orthProj ξ` lies in `orthSubspace ξ`. -/
  orthProj_mem : ∀ ξ ∈ paramDomain, ∀ v : H, orthProj ξ v ∈ orthSubspace ξ
  /-- `orthProj ξ` restricts to the identity on `orthSubspace ξ`. -/
  orthProj_id_on : ∀ ξ ∈ paramDomain, ∀ w ∈ orthSubspace ξ, orthProj ξ w = w
  /-- Variational correction `w(ξ) ∈ orthSubspace ξ`. -/
  corr : P → H
  /-- Membership `corr ξ ∈ orthSubspace ξ` on `paramDomain`. -/
  corr_mem : ∀ ξ ∈ paramDomain, corr ξ ∈ orthSubspace ξ
  /-- Auxiliary Lyapunov–Schmidt equation `Π_ξ^⊥ (∇ I (z_ξ + w(ξ))) = 0` on `paramDomain`. -/
  orth_grad_eq_zero : ∀ ξ ∈ paramDomain, orthProj ξ (gradient I (z ξ + corr ξ)) = 0
  /-- Non-degeneracy of the reduced tangent map: any vector annihilated by both `Π_ξ^⊥` and all
  directional derivatives of `ζ ↦ z_ζ + w(ζ)` at `ξ` vanishes. -/
  eq_zero_of_orthProj_and_tangent_orth :
    ∀ ξ ∈ paramDomain, ∀ v : H,
      orthProj ξ v = 0 →
      (∀ p : P, ⟪v, fderiv ℝ (fun ζ ↦ z ζ + corr ζ) ξ p⟫_ℝ = 0) →
      v = 0

/-- Canonical `Inhabited` instance for `LyapunovSchmidtReducer` on the quadratic energy
`x ↦ (1 / 2) * ‖x‖^2` over the zero manifold `ξ ↦ 0`. -/
instance LyapunovSchmidtReducer.instInhabitedQuadZero {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Inhabited (LyapunovSchmidtReducer (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ : P ↦ (0 : H))) :=
  ⟨{ paramDomain := univ
     isOpen_paramDomain := isOpen_univ
     orthSubspace := fun _ ↦ ⊤
     isClosed_orthSubspace := fun _ _ ↦ isClosed_univ
     orthProj := fun _ ↦ ContinuousLinearMap.id ℝ H
     orthProj_mem := fun _ _ _ ↦ Submodule.mem_top
     orthProj_id_on := fun _ _ _ _ ↦ rfl
     corr := fun _ ↦ 0
     corr_mem := fun _ _ ↦ Submodule.zero_mem _
     orth_grad_eq_zero := fun _ _ ↦ by
       have hg := TauCeti.gradient_mul_norm_sq_add (E := H) 1 0 (0 : H)
       simp only [add_zero, one_smul] at hg
       simp only [zero_add, ContinuousLinearMap.id_apply]
       exact hg
     eq_zero_of_orthProj_and_tangent_orth := fun _ _ _ hv _ ↦ hv }⟩

/-- The finite-dimensional reduced functional `Ĩ(ξ) = I(z_ξ + w(ξ))` associated with a
`LyapunovSchmidtReducer`. -/
def LyapunovSchmidtReducer.reducedFunctional {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {I : H → ℝ} {z : P → H} (R : LyapunovSchmidtReducer I z) (ξ : P) : ℝ :=
  I (z ξ + R.corr ξ)

/-- Pointwise evaluation of `LyapunovSchmidtReducer.reducedFunctional`. -/
@[simp]
theorem LyapunovSchmidtReducer.reducedFunctional_apply {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {I : H → ℝ} {z : P → H} (R : LyapunovSchmidtReducer I z) (ξ : P) :
    R.reducedFunctional ξ = I (z ξ + R.corr ξ) := by
  rfl

/-- **Exact variational critical-point lifting (gradient form)**: every critical point
`ξ ∈ R.paramDomain` of `R.reducedFunctional` produces an exact critical point `z ξ + R.corr ξ` of
`I` (`∇ I (z ξ + R.corr ξ) = 0`). -/
theorem LyapunovSchmidtReducer.gradient_eq_zero_of_fderiv_reducedFunctional_eq_zero
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {I : H → ℝ} {z : P → H}
    (R : LyapunovSchmidtReducer I z) {ξ : P} (hξ : ξ ∈ R.paramDomain)
    (hI : DifferentiableAt ℝ I (z ξ + R.corr ξ))
    (hzc : DifferentiableAt ℝ (fun ζ ↦ z ζ + R.corr ζ) ξ)
    (hcrit : fderiv ℝ R.reducedFunctional ξ = 0) :
    gradient I (z ξ + R.corr ξ) = 0 := by
  refine R.eq_zero_of_orthProj_and_tangent_orth ξ hξ _ (R.orth_grad_eq_zero ξ hξ) fun p ↦ ?_
  have hchain : HasFDerivAt R.reducedFunctional
      ((fderiv ℝ I (z ξ + R.corr ξ)).comp (fderiv ℝ (fun ζ ↦ z ζ + R.corr ζ) ξ)) ξ :=
    hI.hasFDerivAt.comp ξ hzc.hasFDerivAt
  have hp := congrArg (fun L : P →L[ℝ] ℝ ↦ L p) (hchain.fderiv.symm.trans hcrit)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hp
  rwa [(hasGradientAt_iff_hasFDerivAt.mp hI.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply] at hp

/-- **Exact variational critical-point lifting (Fréchet derivative form)**: every critical point
`ξ ∈ R.paramDomain` of `R.reducedFunctional` satisfies `fderiv ℝ I (z ξ + R.corr ξ) = 0`. -/
theorem LyapunovSchmidtReducer.fderiv_eq_zero_of_fderiv_reducedFunctional_eq_zero
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {I : H → ℝ} {z : P → H}
    (R : LyapunovSchmidtReducer I z) {ξ : P} (hξ : ξ ∈ R.paramDomain)
    (hI : DifferentiableAt ℝ I (z ξ + R.corr ξ))
    (hzc : DifferentiableAt ℝ (fun ζ ↦ z ζ + R.corr ζ) ξ)
    (hcrit : fderiv ℝ R.reducedFunctional ξ = 0) :
    fderiv ℝ I (z ξ + R.corr ξ) = 0 := by
  have hg := R.gradient_eq_zero_of_fderiv_reducedFunctional_eq_zero hξ hI hzc hcrit
  rw [(hasGradientAt_iff_hasFDerivAt.mp hI.hasGradientAt).fderiv, hg, map_zero]

/-- **Quantitative Banach contraction solver on closed orthogonal subspaces**: if `W ≤ H` is a
closed subspace, `L : W ≃L[ℝ] W` is a continuous linear isomorphism, and `R_nl : W → W` satisfies
`‖L.symm (R_nl 0)‖ ≤ (1 - q) * rad` and `‖L.symm (R_nl w₁ - R_nl w₂)‖ ≤ q * ‖w₁ - w₂‖` on
`closedBall (0 : W) rad` (`0 ≤ q < 1`, `0 ≤ rad`), then there exists a unique
`w ∈ closedBall (0 : W) rad` solving `L w = R_nl w`, and `‖w‖ ≤ (1 - q)⁻¹ * ‖L.symm (R_nl 0)‖`. -/
theorem existsUnique_orth_contraction_fixedPoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {W : Submodule ℝ H} (hW : IsClosed (W : Set H)) (L : W ≃L[ℝ] W) (R_nl : W → W)
    {q rad : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hrad : 0 ≤ rad)
    (hzero_le : ‖L.symm (R_nl 0)‖ ≤ (1 - q) * rad)
    (hlip : ∀ w₁ ∈ closedBall (0 : W) rad, ∀ w₂ ∈ closedBall (0 : W) rad,
      ‖L.symm (R_nl w₁ - R_nl w₂)‖ ≤ q * ‖w₁ - w₂‖) :
    (∃ w ∈ closedBall (0 : W) rad,
      L w = R_nl w ∧ ‖w‖ ≤ (1 - q)⁻¹ * ‖L.symm (R_nl 0)‖) ∧
    (∀ w₁ ∈ closedBall (0 : W) rad, ∀ w₂ ∈ closedBall (0 : W) rad,
      L w₁ = R_nl w₁ → L w₂ = R_nl w₂ → w₁ = w₂) := by
  have _ : CompleteSpace W := hW.completeSpace_coe
  set s : Set W := closedBall (0 : W) rad
  have hs_closed : IsClosed s := isClosed_closedBall
  have _ : CompleteSpace s := hs_closed.completeSpace_coe
  have h0_mem : (0 : W) ∈ s := mem_closedBall_self hrad
  have _ : Nonempty s := ⟨⟨0, h0_mem⟩⟩
  let T : W → W := fun w ↦ L.symm (R_nl w)
  have hmaps : MapsTo T s s := by
    intro w hw
    have hwn : ‖w‖ ≤ rad := mem_closedBall_zero_iff.mp hw
    rw [mem_closedBall_zero_iff]
    calc ‖T w‖ = ‖(T w - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T w - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ = ‖L.symm (R_nl w - R_nl 0)‖ + ‖L.symm (R_nl 0)‖ := by rw [← map_sub]
      _ ≤ q * ‖w - 0‖ + (1 - q) * rad := add_le_add (hlip w hw 0 h0_mem) hzero_le
      _ ≤ q * rad + (1 - q) * rad := by
          rw [sub_zero]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hwn hq_nn) _
      _ = rad := by ring
  let K : ℝ≥0 := ⟨q, hq_nn⟩
  have hK_lt : K < 1 := by exact_mod_cast hq_lt
  have hT_contr : ContractingWith K (hmaps.restrict T s s) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T x.1) (T y.1) ≤ (K : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, show T x.1 - T y.1 = L.symm (R_nl x.1 - R_nl y.1) from
      (map_sub L.symm _ _).symm]
    exact hlip x.1 x.2 y.1 y.2
  let w_star : s := ContractingWith.fixedPoint (hmaps.restrict T s s) hT_contr
  have hw_fix : T w_star.1 = w_star.1 :=
    congrArg Subtype.val hT_contr.fixedPoint_isFixedPt
  have hw_eq : L w_star.1 = R_nl w_star.1 := by
    calc L w_star.1 = L (T w_star.1) := by rw [hw_fix]
      _ = R_nl w_star.1 := L.apply_symm_apply _
  have hw_norm : ‖w_star.1‖ ≤ (1 - q)⁻¹ * ‖L.symm (R_nl 0)‖ := by
    have hd := hT_contr.dist_fixedPoint_le ⟨0, h0_mem⟩
    change dist (0 : W) w_star.1 ≤ dist (0 : W) (T 0) / (1 - q) at hd
    rw [dist_zero_left, dist_zero_left, div_eq_inv_mul] at hd
    exact hd
  refine ⟨⟨w_star.1, w_star.2, hw_eq, hw_norm⟩, fun w₁ hw₁ w₂ hw₂ heq₁ heq₂ ↦ ?_⟩
  have hf₁ : IsFixedPt (hmaps.restrict T s s) ⟨w₁, hw₁⟩ :=
    Subtype.ext (show L.symm (R_nl w₁) = w₁ by rw [← heq₁, L.symm_apply_apply])
  have hf₂ : IsFixedPt (hmaps.restrict T s s) ⟨w₂, hw₂⟩ :=
    Subtype.ext (show L.symm (R_nl w₂) = w₂ by rw [← heq₂, L.symm_apply_apply])
  exact congrArg Subtype.val (hT_contr.fixedPoint_unique' hf₁ hf₂)

/-- **Abstract variational Lyapunov–Schmidt reduction and sharp `b = a + 1` CKN inequality**. -/
theorem variational_lyapunov_schmidt_reduction
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {I : H → ℝ} {z : P → H}
    (R : LyapunovSchmidtReducer I z)
    {W : Submodule ℝ H} (hW : IsClosed (W : Set H)) (L : W ≃L[ℝ] W) (R_nl : W → W)
    {q rad : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hrad : 0 ≤ rad)
    (hzero_le : ‖L.symm (R_nl 0)‖ ≤ (1 - q) * rad)
    (hlip : ∀ w₁ ∈ closedBall (0 : W) rad, ∀ w₂ ∈ closedBall (0 : W) rad,
      ‖L.symm (R_nl w₁ - R_nl w₂)‖ ≤ q * ‖w₁ - w₂‖)
    {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    ((∃ w ∈ closedBall (0 : W) rad,
        L w = R_nl w ∧ ‖w‖ ≤ (1 - q)⁻¹ * ‖L.symm (R_nl 0)‖) ∧
      (∀ w₁ ∈ closedBall (0 : W) rad, ∀ w₂ ∈ closedBall (0 : W) rad,
        L w₁ = R_nl w₁ → L w₂ = R_nl w₂ → w₁ = w₂)) ∧
    (∀ ξ ∈ R.paramDomain,
      DifferentiableAt ℝ I (z ξ + R.corr ξ) →
      DifferentiableAt ℝ (fun ζ ↦ z ζ + R.corr ζ) ξ →
      fderiv ℝ R.reducedFunctional ξ = 0 →
      gradient I (z ξ + R.corr ξ) = 0 ∧ fderiv ℝ I (z ξ + R.corr ξ) = 0) ∧
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
      (((n : ℝ) - 2 - 2 * a) / 2) ^ 2 * cknWeightedLpIntegral n a (a + 1) u ≤
        cknGradEnergy n a u) := by
  refine ⟨existsUnique_orth_contraction_fixedPoint hW L R_nl hq_nn hq_lt hrad hzero_le hlip,
    fun ξ hξ hI hzc hcrit ↦
      ⟨R.gradient_eq_zero_of_fderiv_reducedFunctional_eq_zero hξ hI hzc hcrit,
        R.fderiv_eq_zero_of_fderiv_reducedFunctional_eq_zero hξ hI hzc hcrit⟩,
    fun u hu hsupp h0 ↦ ckn_hardy_inequality (by omega) a hu hsupp h0⟩

/-! ### 3. Sharp `4π` Moser–Trudinger Bound and Moser Logarithmic Blow-Up Witness -/

local instance instFactOneLeTwoMoserTrudinger : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **Planar `[0, 4π]` Moser–Trudinger inequality (standard Lean axioms)**: on every bounded open
domain `Ω ⊆ ℝ^2`, for every `α ∈ [0, 4π]` and `u ∈ W^{1,2}_0(Ω)` with `‖∇ u‖_{L^2(Ω)} ≤ 1`,
`exp(α u^2)` is integrable on `Ω` and
`∫_Ω exp(α u(x)^2) dx ≤ SobolevSymmetrization.moserCriticalConstant 2 * volume.real Ω`. -/
theorem moser_trudinger_two_dim_subcritical_and_critical
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {α : ℝ} (hα : α ∈ Icc 0 (4 * Real.pi))
    (u : TauCeti.W1p0 volume Ω ((2 : ℕ) : ℝ≥0∞))
    (hu : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖ ≤ 1) :
    IntegrableOn
        (fun x ↦ Real.exp (α *
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          Real.exp (α *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2) ≤
        SobolevSymmetrization.moserCriticalConstant 2 *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hint_crit :=
    SobolevSymmetrization.integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le_one
      (by decide : 2 ≤ 2) hΩ u hu
  have hle_crit :=
    SobolevSymmetrization.setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le_one
      (by decide : 2 ≤ 2) hΩ u hu
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      Real.exp (α * (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2) ≤
        Real.exp (TauCeti.moserCritExp 2 *
          |TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x| ^
            ((2 : ℝ) / ((2 : ℝ) - 1))) := by
    intro x
    apply Real.exp_le_exp.mpr
    rw [TauCeti.moserCritExp_two, show (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, sq_abs]
    exact mul_le_mul_of_nonneg_right hα.2 (sq_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Real.exp (α *
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  have hint : IntegrableOn
      (fun x ↦ Real.exp (α *
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    refine hint_crit.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt x
  exact ⟨hint, (integral_mono hint hint_crit hpt).trans hle_crit⟩

private lemma one_div_nat_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (1 : ℝ) / (k : ℝ) := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  positivity

private lemma one_div_nat_lt_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) / (k : ℝ) < 1 := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_one (by linarith)]
  linarith

/-- The normalized logarithmic Moser sequence `m_k ∈ W^{1,2}_0(B_1(0))` (`B_1(0) ⊂ ℝ^2`), equal for
`k ≥ 2` to `√(log k / (2π)) * moserLogW1p0` at inner truncation radius `δ = 1 / k`, and `0` for
`k < 2`. -/
def moserUnitDiskSeq (k : ℕ) :
    TauCeti.W1p0 volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞) :=
  if hk : 2 ≤ k then
    (Real.sqrt (Real.log (k : ℝ) / (2 * Real.pi))) •
      TauCeti.PDE.moserLogW1p0 (n := 2) (R := 1) (by decide)
        (one_div_nat_pos hk) (one_div_nat_lt_one hk)
  else 0

/-- Definitional unfolding of `moserUnitDiskSeq`. -/
theorem moserUnitDiskSeq_def (k : ℕ) :
    moserUnitDiskSeq k =
      if hk : 2 ≤ k then
        (Real.sqrt (Real.log (k : ℝ) / (2 * Real.pi))) •
          TauCeti.PDE.moserLogW1p0 (n := 2) (δ := 1 / (k : ℝ)) (R := 1) (by decide)
            (by have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                positivity)
            (by have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                rw [div_lt_one (by linarith)]; linarith)
      else 0 := by
  rfl

/-- Active formula for `moserUnitDiskSeq k` when `2 ≤ k`. -/
theorem moserUnitDiskSeq_of_two_le {k : ℕ} (hk : 2 ≤ k) (hδ : 0 < (1 : ℝ) / (k : ℝ))
    (hδ1 : (1 : ℝ) / (k : ℝ) < 1) :
    moserUnitDiskSeq k =
      (Real.sqrt (Real.log (k : ℝ) / (2 * Real.pi))) •
        TauCeti.PDE.moserLogW1p0 (n := 2) (R := 1) (by decide) hδ hδ1 := by
  simp only [moserUnitDiskSeq, hk, ↓reduceDIte]
  rfl

/-- Guarded vanishing of `moserUnitDiskSeq` for `k < 2`. -/
@[simp]
theorem moserUnitDiskSeq_of_lt_two {k : ℕ} (hk : k < 2) : moserUnitDiskSeq k = 0 := by
  simp only [moserUnitDiskSeq, not_le.mpr hk, ↓reduceDIte]

private lemma volume_ball_two (r : ℝ) (hr : 0 ≤ r) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgamma : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    rw [show (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgamma, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2), ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr 2)
      Real.pi_pos.le), mul_comm]

/-- For every `k ≥ 2`, `moserUnitDiskSeq k` has exact unit `L^2`-gradient norm `‖∇ m_k‖_2 = 1`. -/
theorem norm_gradient_moserUnitDiskSeq {k : ℕ} (hk : 2 ≤ k) :
    ‖TauCeti.W1p.gradient
      (moserUnitDiskSeq k :
        TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞))‖ = 1 := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ : 0 < (1 : ℝ) / (k : ℝ) := one_div_nat_pos hk
  have hδ1 : (1 : ℝ) / (k : ℝ) < 1 := one_div_nat_lt_one hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  set u₀ : TauCeti.W1p0 volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞) :=
    TauCeti.PDE.moserLogW1p0 (n := 2) (R := 1) (by decide) hδ hδ1
  set c : ℝ := Real.sqrt (Real.log (k : ℝ) / (2 * Real.pi))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hlog_pos (mul_pos zero_lt_two Real.pi_pos))
  have hdef : moserUnitDiskSeq k = c • u₀ := moserUnitDiskSeq_of_two_le hk hδ hδ1
  have hgrad_smul :
      TauCeti.W1p.gradient
        (moserUnitDiskSeq k : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) =
        c • TauCeti.W1p.gradient
          (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) := by
    rw [hdef, SetLike.val_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply]
  rw [hgrad_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hint_u0 :
      ∫ x in (Real.openBallOpens 2 1 : Set (EuclideanSpace ℝ (Fin 2))),
          ‖TauCeti.W1p.gradient
            (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x‖ ^
              ((2 : ℕ) : ℝ) =
        ((2 : ℕ) : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal *
          Real.log (1 / (1 / (k : ℝ))) ^ (1 - ((2 : ℕ) : ℝ)) :=
    TauCeti.PDE.integral_norm_gradient_rpow_moserLogW1p0 (n := 2) (R := 1) (by decide) hδ hδ1
  have hnorm_rpow := Lp.integral_norm_rpow_eq_norm_rpow
    (p := ((2 : ℕ) : ℝ≥0∞)) (by norm_num) (ENNReal.natCast_ne_top 2)
    (TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)))
  rw [ENNReal.toReal_natCast] at hnorm_rpow
  have hnorm_sq :
      ‖TauCeti.W1p.gradient
        (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞))‖ ^ 2 =
        2 * Real.pi / Real.log (k : ℝ) := by
    rw [← Real.rpow_natCast, ← hnorm_rpow, hint_u0, volume_ball_two 1 zero_le_one]
    have hdiv_k : (1 : ℝ) / ((1 : ℝ) / (k : ℝ)) = (k : ℝ) := by
      field_simp [(by linarith : (k : ℝ) ≠ 0)]
    rw [hdiv_k, show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hprod_sq :
      (c * ‖TauCeti.W1p.gradient
        (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞))‖) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, hnorm_sq, Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))]
    field_simp [hlog_pos.ne', Real.pi_pos.ne']
  exact (sq_eq_sq₀ (mul_nonneg hc_pos.le (norm_nonneg _)) zero_le_one).mp hprod_sq

/-- Quantitative unit-disk exponential lower bound for `moserUnitDiskSeq`: for every `k ≥ 2` and
`α ≥ 0`, `exp(α m_k^2)` is integrable on `B_1(0) ⊂ ℝ^2` and
`π * k^(α / (2π) - 2) ≤ ∫_{B_1(0)} exp(α m_k(x)^2) dx`. -/
theorem setIntegral_exp_moserUnitDiskSeq_ge {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn
        (fun x ↦ Real.exp (α *
          (TauCeti.W1p.value (moserUnitDiskSeq k :
            TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume ∧
      Real.pi * (k : ℝ) ^ (α / (2 * Real.pi) - 2) ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (α *
            (TauCeti.W1p.value (moserUnitDiskSeq k :
              TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2) := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hδ : 0 < (1 : ℝ) / (k : ℝ) := one_div_nat_pos hk
  have hδ1 : (1 : ℝ) / (k : ℝ) < 1 := one_div_nat_lt_one hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  set u₀ : TauCeti.W1p0 volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞) :=
    TauCeti.PDE.moserLogW1p0 (n := 2) (R := 1) (by decide) hδ hδ1
  set c : ℝ := Real.sqrt (Real.log (k : ℝ) / (2 * Real.pi))
  have hdef : moserUnitDiskSeq k = c • u₀ := moserUnitDiskSeq_of_two_le hk hδ hδ1
  have hval_smul :
      TauCeti.W1p.value (moserUnitDiskSeq k :
        TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) =
      c • TauCeti.W1p.value (u₀ :
        TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) := by
    rw [hdef, SetLike.val_smul, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hu0_ae :
      (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
        fun x ↦ TauCeti.PDE.moserLogProfile (1 / (k : ℝ)) 1 ‖x‖ :=
    TauCeti.PDE.value_moserLogW1p0_ae (n := 2) (R := 1) (by decide) hδ hδ1
  have hae_val :
      (TauCeti.W1p.value (moserUnitDiskSeq k :
        TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
        fun x ↦ c * TauCeti.PDE.moserLogProfile (1 / (k : ℝ)) 1 ‖x‖ := by
    rw [hval_smul]
    have hsmul_ae := Lp.coeFn_smul c
      (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)))
    filter_upwards [hsmul_ae, hu0_ae] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Real.exp (α *
        (TauCeti.W1p.value (moserUnitDiskSeq k :
          TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  have hint : IntegrableOn
      (fun x ↦ Real.exp (α *
        (TauCeti.W1p.value (moserUnitDiskSeq k :
          TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (α * c ^ 2))
        (ball 0 1) volume := integrableOn_const (hs := isBounded_ball.measure_lt_top.ne)
    refine hconst.mono' hmeas ?_
    filter_upwards [hae_val, ae_restrict_mem measurableSet_ball] with x hx hx_ball
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hx]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hα
    rw [mul_pow]
    have hp_nn := TauCeti.PDE.moserLogProfile_nonneg hδ hδ1 (mem_ball_zero_iff.mp hx_ball).le
    have hp_le := TauCeti.PDE.moserLogProfile_le_one (r := ‖x‖) hδ hδ1
    exact mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ hp_nn hp_le)
  refine ⟨hint, ?_⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / (k : ℝ)) ⊆ ball 0 1 :=
    ball_subset_ball hδ1.le
  have hmono_set := setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (ae_of_all _ fun _ hx ↦ hsub hx)
  have hae_small :
      (fun x ↦ Real.exp (α *
          (TauCeti.W1p.value (moserUnitDiskSeq k :
            TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / (k : ℝ)))]
        fun _ ↦ Real.exp (α * c ^ 2) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae_val,
      ae_restrict_mem measurableSet_ball] with x hx hx_in
    rw [hx, TauCeti.PDE.moserLogProfile_of_le (mem_ball_zero_iff.mp hx_in).le, mul_one]
  have hinner :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / (k : ℝ)),
          Real.exp (α *
            (TauCeti.W1p.value (moserUnitDiskSeq k :
              TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2) =
        Real.pi * (k : ℝ) ^ (α / (2 * Real.pi) - 2) := by
    rw [integral_congr_ae hae_small, setIntegral_const, Measure.real_def, smul_eq_mul,
      volume_ball_two (1 / (k : ℝ)) hδ.le]
    have hcsq : c ^ 2 = Real.log (k : ℝ) / (2 * Real.pi) :=
      Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
    have hexp_k : Real.exp (α * c ^ 2) = (k : ℝ) ^ (α / (2 * Real.pi)) := by
      rw [hcsq, show α * (Real.log (k : ℝ) / (2 * Real.pi)) =
        Real.log (k : ℝ) * (α / (2 * Real.pi)) by ring, Real.rpow_def_of_pos hk_pos]
    have hk_inv_sq : (1 / (k : ℝ)) ^ 2 = (k : ℝ) ^ (-2 : ℝ) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_neg hk_pos.le]
      norm_num
    rw [hexp_k, hk_inv_sq, mul_assoc, ← Real.rpow_add hk_pos]
    have hexp_eq : (-2 : ℝ) + α / (2 * Real.pi) = α / (2 * Real.pi) - 2 := by ring
    rw [hexp_eq]
  exact hinner.symm.trans_le hmono_set

/-- **Moser sequence blow-up witness showing sharpness of `α = 4π` on the unit disk** (`B_1 ⊂ ℝ^2`,
standard Lean axioms): `‖∇ m_k‖_2 = 1` for all `k ≥ 2`, and for every `α > 4π`,
`∫_{B_1} exp(α m_k^2) ≥ π k^(α / (2π) - 2) → +∞` as `k → ∞`. -/
private theorem moser_4pi_sharpness_witness {α : ℝ} (hα : 4 * Real.pi < α) :
    (∀ k : ℕ, 2 ≤ k →
      ‖TauCeti.W1p.gradient
        (moserUnitDiskSeq k :
          TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞))‖ = 1 ∧
      Real.pi * (k : ℝ) ^ (α / (2 * Real.pi) - 2) ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (α *
            (TauCeti.W1p.value (moserUnitDiskSeq k :
              TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2)) ∧
    Tendsto
      (fun k : ℕ ↦
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (α *
            (TauCeti.W1p.value (moserUnitDiskSeq k :
              TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2))
      atTop atTop := by
  have hα_nn : 0 ≤ α := by linarith [Real.pi_pos]
  have hexp_pos : 0 < α / (2 * Real.pi) - 2 := by
    have hgt : 2 < α / (2 * Real.pi) := by
      rw [lt_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
      linarith
    linarith
  refine ⟨fun k hk ↦ ⟨norm_gradient_moserUnitDiskSeq hk,
    (setIntegral_exp_moserUnitDiskSeq_ge hk hα_nn).2⟩, ?_⟩
  have hbase : Tendsto (fun k : ℕ ↦ Real.pi * (k : ℝ) ^ (α / (2 * Real.pi) - 2)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop Real.pi_pos
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (setIntegral_exp_moserUnitDiskSeq_ge hk hα_nn).2

/-! ### 4. Radial CKN Admissibility, Published CKN Pillars, and Sharpness Witnesses -/

/-- Admissibility predicate for radial Caffarelli–Kohn–Nirenberg trial profiles `g : ℝ → ℝ` on
`(0, ∞)` in `D^{1,2}_a(ℝ^n) ∩ L^p_b(ℝ^n)`: `g` is `C^1` on `(0, ∞)` and `x ↦ g ‖x‖` has
integrable weighted Dirichlet energy `‖x‖^(-2 a) ‖∇ (g ‖x‖)‖^2` and integrable weighted `L^p`
density `(‖x‖^(-b) |g ‖x‖|)^(cknCritExp n a b)` on `ℝ^n`. -/
def IsRadialCKNAdmissible (n : ℕ) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g (Ioi 0) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x‖ ^ (-b) * |g ‖x‖|) ^ cknCritExp n a b)

/-- Definitional characterization of `IsRadialCKNAdmissible`. -/
theorem isRadialCKNAdmissible_def (n : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    IsRadialCKNAdmissible n a b g ↔
      ContDiffOn ℝ 1 g (Ioi 0) ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ (-b) * |g ‖x‖|) ^ cknCritExp n a b) := by
  rfl

private lemma radial_comp_norm_gradient {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (fun y ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x ∧
      ‖gradient (fun y ↦ g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds hnx)).differentiableAt one_ne_zero).hasDerivAt
  have hfd := TauCeti.PDE.hasFDerivAt_comp_norm hx hd
  have hgrad : gradient (fun y ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x := by
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]
  refine ⟨hgrad, ?_⟩
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

private lemma ckn_exponent_balance {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hab : a ≤ b) :
    (n : ℝ) - b * cknCritExp n a b =
      cknCritExp n a b * ((n : ℝ) - 2 - 2 * a) / 2 ∧
      0 < (n : ℝ) - b * cknCritExp n a b := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 + 2 * (b - a) := by linarith
  have hp : cknCritExp n a b = 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a)) :=
    cknCritExp_of_pos hden
  have hp_pos : 0 < cknCritExp n a b := cknCritExp_pos hn hab
  have heq : (n : ℝ) - b * cknCritExp n a b =
      cknCritExp n a b * ((n : ℝ) - 2 - 2 * a) / 2 := by
    rw [hp]
    field_simp [hden.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos (mul_pos hp_pos (by linarith)) zero_lt_two

/-- **Approximation extension of CKN inequalities to radial `D^{1,2}_a(ℝ^n) ∩ L^p_b(ℝ^n)`
profiles (standard Lean axioms)**: if `n ≥ 3`, `a < (n - 2) / 2`, `a ≤ b`, and a
constant `C` satisfies the CKN inequality for every test function in `C^1_c(ℝ^n \ {0})`, then the
same inequality holds for `x ↦ g ‖x‖` whenever `IsRadialCKNAdmissible n a b g`. -/
theorem ckn_inequality_of_isRadialCKNAdmissible {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hab : a ≤ b) {C : ℝ}
    (hCKN : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
      C * (cknWeightedLpIntegral n a b u) ^ (2 / cknCritExp n a b) ≤ cknGradEnergy n a u)
    {g : ℝ → ℝ} (hg : IsRadialCKNAdmissible n a b g) :
    C * (cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖)) ^ (2 / cknCritExp n a b) ≤
      cknGradEnergy n a (fun x ↦ g ‖x‖) := by
  have hp_pos : 0 < cknCritExp n a b := cknCritExp_pos hn hab
  have hnbp_pos : 0 < (n : ℝ) - b * cknCritExp n a b := (ckn_exponent_balance hn ha hab).2
  exact PaperLib.Analysis.Sobolev.weighted_radial_inequality_of_compactSupport_compl_zero
    (by omega : 1 ≤ n) ha hp_pos hnbp_pos (div_pos zero_lt_two hp_pos)
    (fun u hu hsupp h0 ↦ by simpa [cknWeightedLpIntegral, cknGradEnergy] using hCKN u hu hsupp h0)
    hg.1 hg.2.1 hg.2.2

/-- **Caffarelli–Kohn–Nirenberg Weighted Inequality and Dolbeault–Esteban–Loss Radial Rigidity**
(L. Caffarelli, R. Kohn, and L. Nirenberg, *Compos. Math.* **53** (1984), no. 3, 259–275, Theorem,
p. 259; J. Dolbeault, M. J. Esteban, and M. Loss, *Invent. Math.* **206** (2016), no. 2, 397–420,
Theorem 1.1, p. 399). -/
megatheorem ckn_dolbeault_esteban_loss_radial_rigidity {n : ℕ} (hn : 3 ≤ n)
    {a b : ℝ} (ha : a < ((n : ℝ) - 2) / 2) (hab : a < b) (hb1 : b < a + 1) :
    ∃ C_opt : ℝ,
      0 < C_opt ∧
        IsGreatest
          {C : ℝ | ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
            C * (cknWeightedLpIntegral n a b u) ^ (2 / cknCritExp n a b) ≤
              cknGradEnergy n a u}
          C_opt ∧
        (felliSchneiderCurve n a ≤ b →
          ∃ g : ℝ → ℝ,
            IsRadialCKNAdmissible n a b g ∧
              (∀ r > 0, 0 < g r) ∧
              0 < cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖) ∧
              cknGradEnergy n a (fun x ↦ g ‖x‖) =
                C_opt * (cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖)) ^
                  (2 / cknCritExp n a b))

/-- **Felli–Schneider Non-Radial Symmetry Breaking Below `felliSchneiderCurve`**
(V. Felli and M. Schneider, *J. Differential Equations* **191** (2003), no. 1, 121–142,
Theorem 1.1, p. 123; F. Catrina and Z.-Q. Wang, *Comm. Pure Appl. Math.* **54** (2001), no. 2,
229–258, Theorem 1.2, p. 231). Proved under standard Lean axioms via the Pöschl–Teller first
spherical-harmonic perturbation in Emden–Fowler cylindrical coordinates. -/
theorem ckn_felli_schneider_symmetry_breaking {n : ℕ} (hn : 3 ≤ n)
    {a b : ℝ} (ha_neg : a < 0) (hab : a ≤ b) (hb_fs : b < felliSchneiderCurve n a) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u ∧
        0 < cknWeightedLpIntegral n a b u ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          (∃ g : ℝ → ℝ, ∀ x, v x = g ‖x‖) →
          ContDiff ℝ 1 v → HasCompactSupport v → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport v →
          0 < cknWeightedLpIntegral n a b v →
          cknGradEnergy n a u / (cknWeightedLpIntegral n a b u) ^ (2 / cknCritExp n a b) <
            cknGradEnergy n a v / (cknWeightedLpIntegral n a b v) ^ (2 / cknCritExp n a b) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 + 2 * (b - a) := by linarith
  have hp_eq : cknCritExp n a b = 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a)) :=
    cknCritExp_of_pos hden
  rw [felliSchneiderCurve_of_three_le hn] at hb_fs
  simpa only [cknGradEnergy_def, cknWeightedLpIntegral_def, hp_eq] using
    PaperLib.Analysis.PDE.felli_schneider_symmetry_breaking hn ha_neg hab hb_fs

/-- **Sharp `4π` Planar Moser–Trudinger Inequality and Supercritical Unit-Disk Unboundedness**
(standard Lean axioms): uniform `C_0 |Ω|` exponential bound for `α ∈ [0, 4π]` on every bounded
planar domain `Ω ⊂ ℝ^2` and unboundedness on `B_1(0) ⊂ ℝ^2` for every `α > 4π`. -/
theorem moser_trudinger_sharp_4pi
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {α_sub α_sup : ℝ} (hα_sub : α_sub ∈ Icc 0 (4 * Real.pi)) (hα_sup : 4 * Real.pi < α_sup) :
    (∀ u : TauCeti.W1p0 volume Ω ((2 : ℕ) : ℝ≥0∞),
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖ ≤ 1 →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          Real.exp (α_sub *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x) ^ 2) ≤
        SobolevSymmetrization.moserCriticalConstant 2 *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ M : ℝ, ∃ u : TauCeti.W1p0 volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞),
      ‖TauCeti.W1p.gradient
          (u : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞))‖ ≤ 1 ∧
        M < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (α_sup *
            (TauCeti.W1p.value
              (u : TauCeti.W1p volume (Real.openBallOpens 2 1) ((2 : ℕ) : ℝ≥0∞)) x) ^ 2)) := by
  refine ⟨fun u hu ↦ (moser_trudinger_two_dim_subcritical_and_critical hΩ hα_sub u hu).2,
    fun M ↦ ?_⟩
  have hsharp := moser_4pi_sharpness_witness hα_sup
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hsharp.2) (M + 1))
  set k := max N 2
  refine ⟨moserUnitDiskSeq k, (hsharp.1 k (le_max_right N 2)).1.le, ?_⟩
  linarith [hN k (le_max_left N 2)]

/-- Radial CKN optimizer existence and sharp constant characterization in the
Dolbeault–Esteban–Loss symmetry region `felliSchneiderCurve n a ≤ b < a + 1`. -/
@[megatheorem_corollary]
theorem ckn_radial_rigidity_above_felli_schneider {n : ℕ} (hn : 3 ≤ n)
    {a b : ℝ} (ha : a < ((n : ℝ) - 2) / 2) (hab : a < b)
    (hb_fs : felliSchneiderCurve n a ≤ b) (hb1 : b < a + 1) :
    ∃ C_opt : ℝ, 0 < C_opt ∧
      IsGreatest
        {C : ℝ | ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
          C * (cknWeightedLpIntegral n a b u) ^ (2 / cknCritExp n a b) ≤
            cknGradEnergy n a u}
        C_opt ∧
      ∃ g : ℝ → ℝ,
        IsRadialCKNAdmissible n a b g ∧
        (∀ r > 0, 0 < g r) ∧
        0 < cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖) ∧
        cknGradEnergy n a (fun x ↦ g ‖x‖) =
          C_opt * (cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖)) ^
            (2 / cknCritExp n a b) := by
  obtain ⟨C_opt, hC_pos, hC_greatest, hrad⟩ :=
    ckn_dolbeault_esteban_loss_radial_rigidity hn ha hab hb1
  exact ⟨C_opt, hC_pos, hC_greatest, hrad hb_fs⟩

/-- Concrete `n = 3, a = b = -2` non-radial CKN symmetry-breaking witness: since `-2 < 0`,
`-2 < felliSchneiderCurve 3 (-2)` holds automatically and yields a smooth test function strictly
beating all radial test functions. -/
private theorem ckn_neg_weight_symmetry_breaking_witness :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport u ∧
        0 < cknWeightedLpIntegral 3 (-2) (-2) u ∧
        ∀ v : EuclideanSpace ℝ (Fin 3) → ℝ,
          (∃ g : ℝ → ℝ, ∀ x, v x = g ‖x‖) →
          ContDiff ℝ 1 v → HasCompactSupport v → (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport v →
          0 < cknWeightedLpIntegral 3 (-2) (-2) v →
          cknGradEnergy 3 (-2) u /
              (cknWeightedLpIntegral 3 (-2) (-2) u) ^ (2 / cknCritExp 3 (-2) (-2)) <
            cknGradEnergy 3 (-2) v /
              (cknWeightedLpIntegral 3 (-2) (-2) v) ^ (2 / cknCritExp 3 (-2) (-2)) := by
  have hfs : (-2 : ℝ) < felliSchneiderCurve 3 (-2) :=
    (lt_felliSchneiderCurve_iff_neg (by decide : 3 ≤ 3) (by norm_num)).mpr (by norm_num)
  exact ckn_felli_schneider_symmetry_breaking (by decide : 3 ≤ 3) (by norm_num) le_rfl hfs

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ (1 : ℝ)), 0, fun h ↦
    (by norm_num : (1 : ℝ) ≠ 0) (by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)⟩⟩

/-- **Positive non-degenerate admissibility witness (standard Lean axioms)**: `g(r) = exp(-r^2)`
satisfies `IsRadialCKNAdmissible n a b`, strict positivity, and positive weighted `L^p` integral
for all `n ≥ 3`, `a < (n - 2) / 2`, and `a ≤ b`. -/
private theorem isRadialCKNAdmissible_exp_neg_sq_witness {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hab : a ≤ b) :
    IsRadialCKNAdmissible n a b (fun r ↦ Real.exp (-r ^ 2)) ∧
      (∀ r > 0, 0 < Real.exp (-r ^ 2)) ∧
      0 < cknWeightedLpIntegral n a b (fun x ↦ Real.exp (-‖x‖ ^ 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  set p : ℝ := cknCritExp n a b
  have hp_pos : 0 < p := cknCritExp_pos hn hab
  have hnbp_pos : 0 < (n : ℝ) - b * p := (ckn_exponent_balance hn ha hab).2
  have hg1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-r ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have h0_null : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  have hgrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ Real.exp (-‖y‖ ^ 2)) x‖ ^ 2) := by
    have h1d : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) • (r ^ (-(2 * a)) *
        (4 * r ^ 2 * Real.exp (-2 * r ^ 2)))) (Ioi 0) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num)
          (s := (n : ℝ) + 1 - 2 * a) (by linarith)).const_mul 4)
        (fun r hr ↦ ?_) measurableSet_Ioi
      have hr_pos : 0 < r := mem_Ioi.mp hr
      simp only [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← Real.rpow_natCast r 2]
      rw [show r ^ ((n : ℝ) + 1 - 2 * a) =
          r ^ ((n - 1 : ℕ) : ℝ) * r ^ (-(2 * a)) * r ^ ((2 : ℕ) : ℝ) by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1; push_cast [show 1 ≤ n by omega]; ring]
      ring
    refine ((MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦
        r ^ (-(2 * a)) * (4 * r ^ 2 * Real.exp (-2 * r ^ 2)))).mpr
      (by simpa [finrank_euclideanSpace_fin] using h1d)).congr ?_
    filter_upwards [h0_null] with x hx
    rw [(radial_comp_norm_gradient hg1.contDiffOn hx).2, sq_abs]
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r ^ 2))
        (Real.exp (-‖x‖ ^ 2) * (-2 * ‖x‖)) ‖x‖ := by
      have hd_neg : HasDerivAt (fun r : ℝ ↦ -r ^ 2) (-2 * ‖x‖) ‖x‖ := by
        simpa [zero_sub] using ((hasDerivAt_pow 2 ‖x‖).const_sub (0 : ℝ)).congr_deriv
          (by simp)
      exact hd_neg.exp
    rw [hd.deriv, mul_pow, show (Real.exp (-‖x‖ ^ 2)) ^ 2 = Real.exp (-2 * ‖x‖ ^ 2) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    ring
  have hlp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x‖ ^ (-b) * |Real.exp (-‖x‖ ^ 2)|) ^ p) := by
    have h1d : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) • (r ^ (-b * p) *
        Real.exp (-p * r ^ 2))) (Ioi 0) := by
      refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := p) hp_pos
        (s := (n : ℝ) - 1 - b * p) (by linarith)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr_pos : 0 < r := mem_Ioi.mp hr
      simp only [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← mul_assoc, ← Real.rpow_add hr_pos]
      congr 2; push_cast [show 1 ≤ n by omega]; ring
    refine ((MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦ r ^ (-b * p) * Real.exp (-p * r ^ 2))).mpr
      (by simpa [finrank_euclideanSpace_fin] using h1d)).congr ?_
    filter_upwards [h0_null] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [abs_of_pos (Real.exp_pos _), Real.mul_rpow (Real.rpow_nonneg hnx.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hnx.le, ← Real.exp_mul]
    congr 2; ring
  refine ⟨⟨hg1.contDiffOn, hgrad_int, hlp_int⟩, fun r _ ↦ Real.exp_pos _, ?_⟩
  have hF_nn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x‖ ^ (-b) * |Real.exp (-‖x‖ ^ 2)|) ^ p := ae_of_all _ fun _ ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _
  refine lt_of_le_of_ne (cknWeightedLpIntegral_nonneg n a b _) fun heq ↦ ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hF_nn hlp_int).mp heq.symm
  have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} ⊆
      {x : EuclideanSpace ℝ (Fin n) | (‖x‖ ^ (-b) * |Real.exp (-‖x‖ ^ 2)|) ^ p ≠ 0} :=
    fun x hx ↦ (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.2) _)
      (abs_pos.mpr (Real.exp_pos _).ne')) _).ne'
  have hzero_m : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) = 0 :=
    measure_mono_null hsub (ae_iff.mp hzero)
  rw [measure_sdiff_null (measure_singleton _)] at hzero_m
  exact hball_pos.ne' hzero_m

/-- **Negative admissibility witness (standard Lean axioms)**: the discontinuous jump profile
`r ↦ if r < 1 then 1 else ε * exp(-r^2)` (`ε ≠ exp 1`) with a jump discontinuity at `r = 1`
fails `IsRadialCKNAdmissible` for all `n, a, b`. -/
theorem not_isRadialCKNAdmissible_jump (n : ℕ) (a b : ℝ) {ε : ℝ} (hε : ε ≠ Real.exp 1) :
    ¬ IsRadialCKNAdmissible n a b (fun r ↦ if r < 1 then 1 else ε * Real.exp (-r ^ 2)) := by
  rintro ⟨hcd, -, -⟩
  have hcont : ContinuousAt (fun r : ℝ ↦ if r < 1 then 1 else ε * Real.exp (-r ^ 2)) 1 :=
    hcd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hleft : Tendsto (fun r : ℝ ↦ if r < 1 then 1 else ε * Real.exp (-r ^ 2)) (𝓝[<] 1)
      (𝓝 1) := by
    have hev : (fun r : ℝ ↦ if r < 1 then 1 else ε * Real.exp (-r ^ 2)) =ᶠ[𝓝[<] 1] 1 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [mem_Iio.mp hr]
    exact tendsto_const_nhds.congr' hev.symm
  have hright : Tendsto (fun r : ℝ ↦ if r < 1 then 1 else ε * Real.exp (-r ^ 2)) (𝓝[<] 1)
      (𝓝 (ε * Real.exp (-1))) := by
    have heq : (if (1 : ℝ) < 1 then 1 else ε * Real.exp (-(1 : ℝ) ^ 2)) = ε * Real.exp (-1) := by
      simp
    simpa only [heq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1eq := tendsto_nhds_unique hleft hright
  apply hε
  calc ε = ε * Real.exp (-1) * Real.exp 1 := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 1 * Real.exp 1 := by rw [← h1eq]
    _ = Real.exp 1 := one_mul _

/-- **Negative integrability witness (standard Lean axioms)**: the smooth constant profile `r ↦ 1`
is `C^1` on `(0, ∞)` yet fails `IsRadialCKNAdmissible n a b` for `n ≥ 3`, `a < (n - 2)/2`,
and `a ≤ b` because its weighted `L^p` density is non-integrable at infinity. -/
theorem not_isRadialCKNAdmissible_const_one {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hab : a ≤ b) :
    ¬ IsRadialCKNAdmissible n a b (fun _ ↦ 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  rintro ⟨-, -, hlp⟩
  set p : ℝ := cknCritExp n a b
  have hnbp_pos : 0 < (n : ℝ) - b * p := (ckn_exponent_balance hn ha hab).2
  have h0_null : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  have hrad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (-b * p)) := by
    refine hlp.congr ?_
    filter_upwards [h0_null] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [abs_one, mul_one, ← Real.rpow_mul hnx.le]
  have h1d : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - b * p)) (Ioi 0) := by
    have h1 := (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦ r ^ (-b * p))).mp hrad
    rw [finrank_euclideanSpace_fin] at h1
    refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add (mem_Ioi.mp hr)]
    congr 1; push_cast [show 1 ≤ n by omega]; ring
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 0) (by linarith) h1d

end PaperLib.Analysis.PDE

end
