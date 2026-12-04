/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicHelmholtz.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Periodic Helmholtz Inverse Operator, Elliptic Positivity, and Interval Positivity Principle

Elliptic inverse operator `PaperLib.Fourier.helmholtzFourInv` for
$(4 + \partial_{\theta\theta})^{-1}$ on $(2\pi / m)$-periodic functions ($m \ge 3$), establishing
periodicity, equivalence with the full-circle convolution against
`PaperLib.Fourier.helmholtzKernel 2`, $C^1$ and $C^2$ regularity, classical ODE inversion
$G'' + 4 G = h$, uniform bounds on $G$, $G'$, and $G''$, uniqueness of periodic solutions, uniform
elliptic positivity for $m \ge 4$, vanishing rigidity, and the short-interval positivity principle
on intervals of length $< \pi / 2$ with a sharp counterexample. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Fourier.helmholtzFourInv`: $(2\pi/m)$-periodic convolution inverse operator for
  $(4 + \partial_{\theta\theta})^{-1}$.

## Main results

* `PaperLib.Fourier.helmholtzFourInv_def`, `PaperLib.Fourier.helmholtzFourInv_zero`,
  `PaperLib.Fourier.helmholtzFourInv_const`, `PaperLib.Fourier.periodic_helmholtzFourInv`,
  `PaperLib.Fourier.helmholtzFourInv_eq_fullCircle`: basic evaluations, $(2\pi/m)$-periodicity,
  and full-circle equivalence.
* `PaperLib.Fourier.hasDerivAt_helmholtzFourInv`, `PaperLib.Fourier.contDiff_one_helmholtzFourInv`,
  `PaperLib.Fourier.norm_helmholtzFourInv_le`, `PaperLib.Fourier.norm_helmholtzFourInv_le_quarter`,
  `PaperLib.Fourier.norm_deriv_helmholtzFourInv_le`: $C^1$ regularity and uniform $L^\infty$ bounds.
* `PaperLib.Fourier.hasDerivAt_deriv_helmholtzFourInv`,
  `PaperLib.Fourier.contDiff_two_helmholtzFourInv`,
  `PaperLib.Fourier.second_deriv_add_four_mul_helmholtzFourInv`,
  `PaperLib.Fourier.norm_second_deriv_helmholtzFourInv_le`,
  `PaperLib.Fourier.eq_zero_of_second_deriv_add_four_mul_eq_zero`,
  `PaperLib.Fourier.eq_helmholtzFourInv_of_periodic`: $C^2$ regularity, ODE inversion,
  second-derivative bound, and uniqueness.
* `PaperLib.Fourier.elliptic_estimate_helmholtzFour`,
  `PaperLib.Fourier.eq_zero_of_helmholtzFourInv_eq_zero`: uniform elliptic positivity and vanishing
  rigidity for $m \ge 4$.
* `PaperLib.Fourier.deriv_eq_of_second_deriv_add_four_mul_eq_const`,
  `PaperLib.Fourier.pos_of_second_deriv_add_four_mul_eq_const`: exact trigonometric representation
  and short-interval positivity principle for $G'' + 4 G = c$.
* `PaperLib.Fourier.helmholtzFourInv_four_cos_four`,
  `PaperLib.Fourier.counterexample_interval_positivity_length`: concrete evaluation and sharpness
  counterexample.

## References

* M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences, vol. 115,
  Springer, 2010, DOI `10.1007/978-1-4419-7055-8`.
* Ph. Clément and L. A. Peletier, *An anti-maximum principle for second-order elliptic operators*,
  J. Differential Equations **34** (1979), no. 2, 218–229,
  DOI `10.1016/0022-0396(79)90006-8`.
* A. Constantin and J. Escher, *Wave breaking for nonlinear nonlocal shallow water equations*,
  Acta Math. **181** (1998), no. 2, 229–243, DOI `10.1007/BF02392586`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Interval Real Topology NNReal

namespace PaperLib.Fourier

private lemma two_pi_div_pos' {m : ℕ} (hm : 3 ≤ m) : 0 < 2 * Real.pi / m := by
  have hm0 : (0 : ℝ) < m := by positivity
  positivity

private lemma neg_pi_div_lt_pi_div {m : ℕ} (hm : 3 ≤ m) : -Real.pi / m < Real.pi / m := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hpos : 0 < Real.pi / m := by positivity
  rw [neg_div]
  linarith

private lemma neg_pi_div_le_pi_div {m : ℕ} (hm : 3 ≤ m) : -Real.pi / m ≤ Real.pi / m :=
  (neg_pi_div_lt_pi_div hm).le

private lemma sin_two_pi_div_pos' {m : ℕ} (hm : 3 ≤ m) : 0 < Real.sin (2 * Real.pi / m) := by
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlt : 2 * Real.pi / m < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (two_pi_div_pos' hm) hlt

private lemma exists_add_int_mul_mem_Ioc' {p : ℝ} (hp : 0 < p) (x a : ℝ) :
    ∃ k : ℤ, x + k * p ∈ Set.Ioc a (a + p) := by
  refine ⟨-toIocDiv hp a x, ?_⟩
  have hmem := toIocMod_mem_Ioc hp a x
  have hsum : toIocMod hp a x + (toIocDiv hp a x : ℝ) * p = x := by
    have := toIocMod_add_toIocDiv_zsmul hp a x
    rwa [zsmul_eq_mul] at this
  have heq : x + ((-toIocDiv hp a x : ℤ) : ℝ) * p = toIocMod hp a x := by
    push_cast; linarith
  rwa [heq]

/-! ### 1. Elliptic Inverse Operator and Full-Circle Equivalence -/

section InverseOperator

/-- The $m$-fold periodic inverse operator $(4 + \partial_{\theta\theta})^{-1}$ acting on
$h : \mathbb{R} \to \mathbb{R}$, given by
`(m / (2 * π)) * ∫ ω in (-π / m)..(π / m), helmholtzKernelSymm 2 m (θ - ω) * h ω`. -/
def helmholtzFourInv (m : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m),
    helmholtzKernelSymm 2 m (θ - ω) * h ω

/-- Unfolding formula for `helmholtzFourInv`. -/
theorem helmholtzFourInv_def (m : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    helmholtzFourInv m h θ =
      (m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymm 2 m (θ - ω) * h ω := by
  simp only [helmholtzFourInv]

/-- Evaluation of `helmholtzFourInv m` on the zero function. -/
@[simp]
theorem helmholtzFourInv_zero (m : ℕ) (θ : ℝ) : helmholtzFourInv m 0 θ = 0 := by
  simp [helmholtzFourInv_def]

/-- Evaluation of `helmholtzFourInv m` on a constant function `c` (`m ≥ 3`): `c / 4`. -/
@[simp]
theorem helmholtzFourInv_const {m : ℕ} (hm : 3 ≤ m) (c θ : ℝ) :
    helmholtzFourInv m (fun _ ↦ c) θ = c / 4 := by
  rw [helmholtzFourInv_def]
  have hsub : ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * c =
      c * ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) := by
    simp_rw [mul_comm _ c, intervalIntegral.integral_const_mul]
  have hcomp : ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) =
      ∫ u in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m u := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ helmholtzKernelSymm 2 m u) θ]
    have hper := (periodic_helmholtzKernelSymm 2 m).intervalIntegral_add_eq (θ - Real.pi / m)
      (-Real.pi / m)
    rw [show θ - Real.pi / m + 2 * Real.pi / m = θ - (-Real.pi / m) by ring,
      show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] at hper
    exact hper
  rw [hsub, hcomp, mul_left_comm, integral_helmholtzKernelSymm (k := 2) (by decide) (by omega)]
  norm_num; ring

/-- `(2 * π / m)`-periodicity of `helmholtzFourInv m h` on `ℝ`. -/
theorem periodic_helmholtzFourInv (m : ℕ) (h : ℝ → ℝ) :
    Function.Periodic (helmholtzFourInv m h) (2 * Real.pi / m) := by
  intro θ
  simp only [helmholtzFourInv_def]
  congr 2
  ext ω
  rw [show θ + 2 * Real.pi / m - ω = (θ - ω) + 2 * Real.pi / m by ring,
    helmholtzKernelSymm_add_period 2]

private lemma intervalIntegrable_helmholtzKernelSymm_mul {m : ℕ} {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m)) (θ : ℝ) :
    IntervalIntegrable (fun ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω)
      volume (-Real.pi / m) (Real.pi / m) := by
  have hcont : Continuous (fun ω ↦ helmholtzKernelSymm 2 m (θ - ω)) :=
    (continuous_helmholtzKernelSymm 2 m).comp (continuous_const.sub continuous_id)
  exact hh.continuousOn_mul hcont.continuousOn

/-- Equivalence of `helmholtzFourInv m h θ` with the full-circle integral
`(1 / (2 * π)) * ∫ ω in (-π)..π, helmholtzKernel 2 (θ - ω) * h ω` whenever `h` is
`(2 * π / m)`-periodic and integrable on `[-π, π]`. -/
theorem helmholtzFourInv_eq_fullCircle {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi / m))
    (hh : IntervalIntegrable h volume (-Real.pi) Real.pi) (θ : ℝ) :
    helmholtzFourInv m h θ =
      (1 / (2 * Real.pi)) * ∫ ω in (-Real.pi)..Real.pi, helmholtzKernel 2 (θ - ω) * h ω := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_full : IntervalIntegrable (fun ω ↦ helmholtzKernel 2 (θ - ω) * h ω)
      volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun ω ↦ helmholtzKernel 2 (θ - ω)) :=
      (continuous_helmholtzKernel 2).comp (continuous_const.sub continuous_id)
    exact hh.continuousOn_mul hcont.continuousOn
  have hper_full :
      Function.Periodic (fun ω ↦ helmholtzKernel 2 (θ - ω) * h ω) (2 * Real.pi) := by
    intro ω
    dsimp only
    have hsub : θ - (ω + 2 * Real.pi) = (θ - ω) - 2 * Real.pi := by ring
    have hK : helmholtzKernel 2 ((θ - ω) - 2 * Real.pi) = helmholtzKernel 2 (θ - ω) :=
      (periodic_helmholtzKernel 2).sub_eq (θ - ω)
    have hh_2pi : h (ω + 2 * Real.pi) = h ω := by
      have hm_eq : (2 * Real.pi : ℝ) = (m : ℕ) * (2 * Real.pi / m) := by field_simp [hm0]
      rw [hm_eq]; exact hper.nat_mul m ω
    rw [hsub, hK, hh_2pi]
  have hint_all : ∀ a b : ℝ,
      IntervalIntegrable (fun ω ↦ helmholtzKernel 2 (θ - ω) * h ω) volume a b := by
    have hbase : IntervalIntegrable (fun ω ↦ helmholtzKernel 2 (θ - ω) * h ω)
        volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hint_full
    exact hper_full.intervalIntegrable Real.two_pi_pos.ne' hbase
  have hshift_full : ∫ ω in (-Real.pi)..Real.pi, helmholtzKernel 2 (θ - ω) * h ω =
      ∫ ω in (0 : ℝ)..(2 * Real.pi), helmholtzKernel 2 (θ - ω) * h ω := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper_full.intervalIntegral_add_eq (-Real.pi) 0
  let pts : ℕ → ℝ := fun j ↦ j * (2 * Real.pi / m)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsm : pts m = 2 * Real.pi := by simp [pts]; field_simp [hm0]
  have hsum_adj : ∫ ω in (0 : ℝ)..(2 * Real.pi), helmholtzKernel 2 (θ - ω) * h ω =
      ∑ j ∈ Finset.range m, ∫ ω in pts j..pts (j + 1), helmholtzKernel 2 (θ - ω) * h ω := by
    rw [← hpts0, ← hptsm]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun j _ ↦ hint_all (pts j) (pts (j + 1))).symm
  have hsum_shift : ∀ j ∈ Finset.range m,
      ∫ ω in pts j..pts (j + 1), helmholtzKernel 2 (θ - ω) * h ω =
        ∫ ω in (0 : ℝ)..(2 * Real.pi / m),
          helmholtzKernel 2 (θ - ω - j * (2 * Real.pi / m)) * h ω := by
    intro j _
    have hpts_succ : pts (j + 1) = 2 * Real.pi / m + pts j := by
      simp only [pts]; push_cast; ring
    have hpts_zero : pts j = 0 + pts j := (zero_add _).symm
    rw [hpts_succ]
    nth_rw 1 [hpts_zero]
    rw [← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    have hper_h : h (ω + (j : ℕ) * (2 * Real.pi / m)) = h ω := hper.nat_mul j ω
    simp only [pts]
    rw [hper_h]; congr 2; ring
  have hint_j : ∀ j ∈ Finset.range m,
      IntervalIntegrable (fun ω ↦ helmholtzKernel 2 (θ - ω - j * (2 * Real.pi / m)) * h ω)
        volume 0 (2 * Real.pi / m) := by
    intro j _
    have heq : (fun ω ↦ helmholtzKernel 2 (θ - ω - j * (2 * Real.pi / m)) * h ω) =
        (fun ω ↦ helmholtzKernel 2 (θ - (ω + pts j)) * h (ω + pts j)) := by
      ext ω
      have hper_h : h (ω + (j : ℕ) * (2 * Real.pi / m)) = h ω := hper.nat_mul j ω
      simp only [pts]; rw [hper_h]; congr 2; ring
    rw [heq]
    have h1 := (hint_all (pts j) (pts (j + 1))).comp_add_right (pts j)
    have hsub1 : pts j - pts j = 0 := sub_self _
    have hsub2 : pts (j + 1) - pts j = 2 * Real.pi / m := by
      simp only [pts]; push_cast; ring
    rwa [hsub1, hsub2] at h1
  rw [hshift_full, hsum_adj, Finset.sum_congr rfl hsum_shift,
    ← intervalIntegral.integral_finsetSum hint_j]
  have hsum_kern : ∀ ω : ℝ,
      ∑ j ∈ Finset.range m, helmholtzKernel 2 (θ - ω - j * (2 * Real.pi / m)) * h ω =
        (m * helmholtzKernelSymm 2 m (θ - ω)) * h ω := by
    intro ω
    rw [← Finset.sum_mul, helmholtzKernelSymm_eq_avg (k := 2) (by decide) (by omega) (θ - ω),
      mul_inv_cancel_left₀ hm0]
    congr 1
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have h0 := Finset.sum_range_succ'
      (fun j ↦ helmholtzKernel 2 (θ - ω - j * (2 * Real.pi / m))) (m - 1)
    have h1 := Finset.sum_range_succ'
      (fun j ↦ helmholtzKernel 2 (θ - ω + j * (2 * Real.pi / m))) (m - 1)
    rw [hm1] at h0 h1
    rw [h0, h1]
    have hrev : ∑ k ∈ Finset.range (m - 1),
        helmholtzKernel 2 (θ - ω - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) =
        ∑ j ∈ Finset.range (m - 1),
          helmholtzKernel 2 (θ - ω + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hidx : m - 1 - 1 - j + 1 = m - (j + 1) := by omega
      rw [hidx, Nat.cast_sub (by omega : j + 1 ≤ m)]
      have harg : θ - ω - ((m : ℝ) - ((j + 1 : ℕ) : ℝ)) * (2 * Real.pi / m) =
          (θ - ω + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) - 2 * Real.pi := by
        field_simp [hm0]; ring
      rw [harg]
      exact (periodic_helmholtzKernel 2).sub_eq _
    rw [hrev]; simp
  simp_rw [hsum_kern, mul_assoc, intervalIntegral.integral_const_mul]
  have hper_int :
      Function.Periodic (fun ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω) (2 * Real.pi / m) := by
    intro ω
    dsimp only
    have hsub : θ - (ω + 2 * Real.pi / m) = (θ - ω) - 2 * Real.pi / m := by ring
    rw [hsub, (periodic_helmholtzKernelSymm 2 m).sub_eq (θ - ω), hper ω]
  have hshift2 : ∫ ω in (0 : ℝ)..(2 * Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω =
      ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω := by
    simpa [show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring, zero_add] using
      hper_int.intervalIntegral_add_eq 0 (-Real.pi / m)
  rw [hshift2, helmholtzFourInv_def]
  ring

/-! ### 2. $C^1$ Regularity and Uniform Bounds -/

private lemma measurable_toIocDiv_zero {p : ℝ} (hp : 0 < p) : Measurable (toIocDiv hp 0) := by
  refine measurable_to_countable' fun k ↦ ?_
  have heq : toIocDiv hp 0 ⁻¹' {k} = Set.Ioc (k * p) ((k + 1) * p) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, toIocDiv_eq_iff, Set.mem_Ioc, zero_add,
      zsmul_eq_mul]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [heq]
  exact measurableSet_Ioc

private lemma measurable_helmholtzKernelSymmDeriv_two {m : ℕ} (hm : 3 ≤ m) :
    Measurable (helmholtzKernelSymmDeriv 2 m) := by
  have hp := two_pi_div_pos' hm
  have hmod : Measurable (toIocMod hp 0) := by
    have heq : toIocMod hp 0 = fun x ↦ x - (toIocDiv hp 0 x : ℝ) * (2 * Real.pi / m) := by
      ext x
      have h := toIocMod_add_toIocDiv_zsmul hp 0 x
      rw [zsmul_eq_mul] at h
      linarith
    rw [heq]
    exact measurable_id.sub
      (((measurable_from_top.comp (measurable_toIocDiv_zero hp)).mul_const _))
  have heq : helmholtzKernelSymmDeriv 2 m = fun θ ↦
      -(Real.pi / (m * Real.sin (2 * Real.pi / m))) *
        Real.sin (2 * (toIocMod hp 0 θ - Real.pi / m)) := by
    ext θ
    simpa using helmholtzKernelSymmDeriv_def (k := 2) (by decide) (by omega : 2 < m) θ
  rw [heq]
  exact measurable_const.mul (Real.continuous_sin.measurable.comp
    (measurable_const.mul (hmod.sub measurable_const)))

private lemma continuousAt_helmholtzKernelSymmDeriv_two_of_notMem {m : ℕ} (hm : 3 ≤ m) {u : ℝ}
    (hu : ∀ k : ℤ, u ≠ k * (2 * Real.pi / m)) :
    ContinuousAt (helmholtzKernelSymmDeriv 2 m) u := by
  obtain ⟨k, hk⟩ := exists_add_int_mul_mem_Ioc' (two_pi_div_pos' hm) u 0
  rw [zero_add] at hk
  have hmem : u + k * (2 * Real.pi / m) ∈ Set.Ioo 0 (2 * Real.pi / m) :=
    ⟨hk.1, lt_of_le_of_ne hk.2 fun heq ↦ hu (1 - k) (by push_cast; linarith)⟩
  have hopen : IsOpen ((fun x : ℝ ↦ x + k * (2 * Real.pi / m)) ⁻¹' Set.Ioo 0 (2 * Real.pi / m)) :=
    isOpen_Ioo.preimage (continuous_id.add continuous_const)
  have hcont_loc : ContinuousAt
      (fun x ↦ -(Real.pi / (m * Real.sin (2 * Real.pi / m))) *
        Real.sin (2 * (x + k * (2 * Real.pi / m) - Real.pi / m))) u := by fun_prop
  refine hcont_loc.congr ?_
  filter_upwards [hopen.mem_nhds hmem] with x hx
  have hmod : toIocMod (two_pi_div_pos' hm) 0 x = x + k * (2 * Real.pi / m) := by
    rw [← toIocMod_add_zsmul (two_pi_div_pos' hm) 0 x k, zsmul_eq_mul]
    exact (toIocMod_eq_self (two_pi_div_pos' hm)).mpr
      (by simpa [zero_add] using Set.Ioo_subset_Ioc_self hx)
  simpa [hmod] using
    (helmholtzKernelSymmDeriv_def (k := 2) (by decide) (by omega : 2 < m) x).symm

private lemma countable_period_shift {m : ℕ} (θ₀ : ℝ) :
    ({ω : ℝ | ∃ k : ℤ, θ₀ - ω = k * (2 * Real.pi / m)} : Set ℝ).Countable := by
  refine (Set.countable_range (fun k : ℤ ↦ θ₀ - k * (2 * Real.pi / m))).mono ?_
  rintro ω ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- Pointwise differentiability of `helmholtzFourInv m h` for any `h` integrable on
`[-π / m, π / m]` (`m ≥ 3`), with explicit kernel-derivative integral formula. -/
theorem hasDerivAt_helmholtzFourInv {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m)) (θ₀ : ℝ) :
    HasDerivAt (helmholtzFourInv m h)
      ((m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymmDeriv 2 m (θ₀ - ω) * h ω) θ₀ := by
  let L : ℝ := Real.pi / (m * Real.sin (2 * Real.pi / m))
  have hL : 0 ≤ L := by
    have : (0 : ℝ) < m := by positivity
    have hsin := sin_two_pi_div_pos' hm
    positivity
  have hle := neg_pi_div_le_pi_div hm
  let F : ℝ → ℝ → ℝ := fun θ ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω
  let F' : ℝ → ℝ := fun ω ↦ helmholtzKernelSymmDeriv 2 m (θ₀ - ω) * h ω
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ)
      (volume.restrict (Ι (-Real.pi / m) (Real.pi / m))) := by
    rw [uIoc_of_le hle]
    exact Filter.Eventually.of_forall fun θ ↦
      (intervalIntegrable_helmholtzKernelSymm_mul hh θ).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F θ₀) volume (-Real.pi / m) (Real.pi / m) :=
    intervalIntegrable_helmholtzKernelSymm_mul hh θ₀
  have hF'_meas : AEStronglyMeasurable F'
      (volume.restrict (Ι (-Real.pi / m) (Real.pi / m))) := by
    rw [uIoc_of_le hle]
    have hm1 : Measurable (fun ω : ℝ ↦ helmholtzKernelSymmDeriv 2 m (θ₀ - ω)) :=
      (measurable_helmholtzKernelSymmDeriv_two hm).comp (measurable_const.sub measurable_id)
    exact hm1.aestronglyMeasurable.mul hh.1.aestronglyMeasurable
  have h_lipsch : ∀ᵐ ω ∂volume, ω ∈ Ι (-Real.pi / m) (Real.pi / m) →
      LipschitzOnWith (Real.nnabs (L * |h ω|)) (fun θ ↦ F θ ω) Set.univ := by
    refine Filter.Eventually.of_forall fun ω _ ↦ ?_
    rw [lipschitzOnWith_univ, lipschitzWith_iff_dist_le_mul]
    intro θ₁ θ₂
    simp only [F, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg hL (abs_nonneg (h ω)))]
    have hK := (lipschitzWith_helmholtzKernelSymm (k := 2) (m := m)
      (by decide) (by omega)).dist_le_mul (θ₁ - ω) (θ₂ - ω)
    rw [Real.dist_eq, Real.dist_eq, show θ₁ - ω - (θ₂ - ω) = θ₁ - θ₂ by ring] at hK
    simp only [Nat.cast_ofNat] at hK
    calc
      |helmholtzKernelSymm 2 m (θ₁ - ω) - helmholtzKernelSymm 2 m (θ₂ - ω)| * |h ω|
          ≤ (L * |θ₁ - θ₂|) * |h ω| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
      _ = L * |h ω| * |θ₁ - θ₂| := by ring
  have bound_integrable :
      IntervalIntegrable (fun ω ↦ L * |h ω|) volume (-Real.pi / m) (Real.pi / m) :=
    hh.abs.const_mul L
  have h_diff : ∀ᵐ ω ∂volume, ω ∈ Ι (-Real.pi / m) (Real.pi / m) →
      HasDerivAt (fun θ ↦ F θ ω) (F' ω) θ₀ := by
    filter_upwards [compl_mem_ae_iff.mpr ((countable_period_shift (m := m) θ₀).measure_zero volume)]
      with ω hω _
    have hnot : ∀ k : ℤ, θ₀ - ω ≠ k * (2 * Real.pi / m) := fun k heq ↦ hω ⟨k, heq⟩
    have hK := (hasDerivAt_helmholtzKernelSymm_of_notMem (k := 2) (by decide) (by omega) hnot).comp
      θ₀ ((hasDerivAt_id θ₀).sub_const ω)
    simp only [Function.comp_def, mul_one] at hK
    exact hK.mul_const (h ω)
  obtain ⟨_, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (Filter.univ_mem) hF_meas hF_int hF'_meas h_lipsch bound_integrable h_diff
  exact hderiv.const_mul (m / (2 * Real.pi))

/-- $C^1(\mathbb{R})$ regularity of `helmholtzFourInv m h` for any `h` integrable on
`[-π / m, π / m]` (`m ≥ 3`). -/
theorem contDiff_one_helmholtzFourInv {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m)) :
    ContDiff ℝ 1 (helmholtzFourInv m h) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun θ ↦ (hasDerivAt_helmholtzFourInv hm hh θ).differentiableAt, ?_⟩
  have hderiv_eq : deriv (helmholtzFourInv m h) = fun θ ↦
      (m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω :=
    funext fun θ ↦ (hasDerivAt_helmholtzFourInv hm hh θ).deriv
  rw [hderiv_eq]
  refine continuous_const.mul ?_
  have hle := neg_pi_div_le_pi_div hm
  simp_rw [intervalIntegral.integral_of_le hle]
  let L : ℝ := Real.pi / (m * Real.sin (2 * Real.pi / m))
  have h_bound : ∀ θ : ℝ, ∀ᵐ ω ∂(volume.restrict (Set.Ioc (-Real.pi / m) (Real.pi / m))),
      ‖helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω‖ ≤ L * |h ω| := fun θ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      have hK :=
        norm_helmholtzKernelSymmDeriv_le (k := 2) (m := m) (by decide) (by omega) (θ - ω)
      simp only [Nat.cast_ofNat] at hK
      exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
  have h_meas : ∀ θ : ℝ, AEStronglyMeasurable (fun ω ↦ helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω)
      (volume.restrict (Set.Ioc (-Real.pi / m) (Real.pi / m))) := fun θ ↦
    ((measurable_helmholtzKernelSymmDeriv_two hm).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hh.1.aestronglyMeasurable
  rw [continuous_iff_continuousAt]
  intro θ₀
  have hcont_param : ∀ᵐ ω ∂(volume.restrict (Set.Ioc (-Real.pi / m) (Real.pi / m))),
      ContinuousAt (fun θ ↦ helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω) θ₀ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr ((countable_period_shift (m := m) θ₀).measure_zero volume)]
      with ω hω _
    have hnot : ∀ k : ℤ, θ₀ - ω ≠ k * (2 * Real.pi / m) := fun k hk ↦ hω ⟨k, hk⟩
    have hsub : ContinuousAt (fun θ : ℝ ↦ θ - ω) θ₀ := continuousAt_id.sub continuousAt_const
    exact ((continuousAt_helmholtzKernelSymmDeriv_two_of_notMem hm hnot).comp_of_eq hsub rfl).mul
      continuousAt_const
  exact continuousAt_of_dominated (Filter.Eventually.of_forall h_meas)
    (Filter.Eventually.of_forall h_bound) (hh.abs.1.const_mul L) hcont_param

/-- Uniform $L^\infty$ bound on `helmholtzFourInv m h` for `m ≥ 3` and bounded `h`. -/
theorem norm_helmholtzFourInv_le {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    {M : ℝ} (hbdd : ∀ ω ∈ Set.Icc (-Real.pi / m) (Real.pi / m), ‖h ω‖ ≤ M)
    (θ : ℝ) :
    ‖helmholtzFourInv m h θ‖ ≤ (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) * M := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hle := neg_pi_div_le_pi_div hm
  have hsin := sin_two_pi_div_pos' hm
  set C : ℝ := Real.pi / (2 * m * Real.sin (2 * Real.pi / m))
  have hC : 0 ≤ C := by positivity
  rw [helmholtzFourInv_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hkern_le : ∀ ω : ℝ, ‖helmholtzKernelSymm 2 m (θ - ω)‖ ≤ C := by
    intro ω
    obtain ⟨k, hk⟩ := exists_add_int_mul_mem_Ioc' (two_pi_div_pos' hm) (θ - ω) 0
    rw [zero_add] at hk
    have hper : helmholtzKernelSymm 2 m (θ - ω) =
        helmholtzKernelSymm 2 m ((θ - ω) + k * (2 * Real.pi / m)) :=
      ((periodic_helmholtzKernelSymm 2 m).int_mul k (θ - ω)).symm
    have hcos := helmholtzKernelSymm_eq_cos (k := 2) (by decide) (by omega)
      (Set.Ioc_subset_Icc_self hk)
    simp only [Nat.cast_ofNat] at hcos
    rw [hper, hcos, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
    exact mul_le_of_le_one_right hC (Real.abs_cos_le_one _)
  have hint_norm : |∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω| ≤
      (C * M) * |Real.pi / m - (-Real.pi / m)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ω hω ↦ ?_
    rw [uIoc_of_le hle] at hω
    rw [norm_mul]
    exact mul_le_mul (hkern_le ω) (hbdd ω ⟨hω.1.le, hω.2⟩) (norm_nonneg _) hC
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hint_norm
  calc
    (m / (2 * Real.pi)) * |∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymm 2 m (θ - ω) * h ω|
        ≤ (m / (2 * Real.pi)) * ((C * M) * (Real.pi / m - (-Real.pi / m))) := by gcongr
    _ = C * M := by field_simp [hm0.ne', Real.pi_ne_zero]; ring

/-- Sharp uniform $L^\infty$ bound `‖helmholtzFourInv m h θ‖ ≤ M / 4` for `m ≥ 4`. -/
theorem norm_helmholtzFourInv_le_quarter {m : ℕ} (hm : 4 ≤ m) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m))
    {M : ℝ} (hbdd : ∀ ω ∈ Set.Icc (-Real.pi / m) (Real.pi / m), ‖h ω‖ ≤ M) (θ : ℝ) :
    ‖helmholtzFourInv m h θ‖ ≤ M / 4 := by
  have hm3 : 3 ≤ m := by omega
  have hle := neg_pi_div_le_pi_div hm3
  rw [helmholtzFourInv_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / (2 * Real.pi))]
  have hmono := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle
    (f := fun ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω)
  have hnn_k : ∀ x : ℝ, 0 ≤ helmholtzKernelSymm 2 m x :=
    helmholtzKernelSymm_nonneg (k := 2) (by decide) (by omega)
  have hle_int : ∫ ω in (-Real.pi / m)..(Real.pi / m),
      |helmholtzKernelSymm 2 m (θ - ω) * h ω| ≤
      ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * M := by
    refine intervalIntegral.integral_mono_on hle ?_ ?_ fun ω hω ↦ ?_
    · exact (intervalIntegrable_helmholtzKernelSymm_mul hh θ).abs
    · exact ((continuous_helmholtzKernelSymm 2 m).comp
        (continuous_const.sub continuous_id)).intervalIntegrable _ _ |>.mul_const M
    · rw [abs_mul, abs_of_nonneg (hnn_k (θ - ω))]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbdd ω hω)
        (hnn_k (θ - ω))
  have hcomp : ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * M =
      M * ∫ u in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m u := by
    simp_rw [mul_comm _ M, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ helmholtzKernelSymm 2 m u) θ]
    have hper := (periodic_helmholtzKernelSymm 2 m).intervalIntegral_add_eq (θ - Real.pi / m)
      (-Real.pi / m)
    rw [show θ - Real.pi / m + 2 * Real.pi / m = θ - (-Real.pi / m) by ring,
      show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] at hper
    exact hper
  calc
    (m / (2 * Real.pi)) * |∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymm 2 m (θ - ω) * h ω|
        ≤ (m / (2 * Real.pi)) * (M * ∫ u in (-Real.pi / m)..(Real.pi / m),
            helmholtzKernelSymm 2 m u) := by
          gcongr; exact hmono.trans (hcomp ▸ hle_int)
    _ = M * ((m / (2 * Real.pi)) * ∫ u in (-Real.pi / m)..(Real.pi / m),
          helmholtzKernelSymm 2 m u) := by ring
    _ = M / 4 := by
      rw [integral_helmholtzKernelSymm (k := 2) (by decide) (by omega)]
      norm_num; ring

/-- Uniform $L^\infty$ bound on `deriv (helmholtzFourInv m h)` for `m ≥ 3` and bounded `h`. -/
theorem norm_deriv_helmholtzFourInv_le {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m))
    {M : ℝ} (hbdd : ∀ ω ∈ Set.Icc (-Real.pi / m) (Real.pi / m), ‖h ω‖ ≤ M)
    (θ : ℝ) :
    ‖deriv (helmholtzFourInv m h) θ‖ ≤ (Real.pi / (m * Real.sin (2 * Real.pi / m))) * M := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hle := neg_pi_div_le_pi_div hm
  have hsin := sin_two_pi_div_pos' hm
  set L : ℝ := Real.pi / (m * Real.sin (2 * Real.pi / m))
  have hL : 0 ≤ L := by positivity
  rw [(hasDerivAt_helmholtzFourInv hm hh θ).deriv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity)]
  have hint_norm : |∫ ω in (-Real.pi / m)..(Real.pi / m),
      helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω| ≤
      (L * M) * |Real.pi / m - (-Real.pi / m)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ω hω ↦ ?_
    rw [uIoc_of_le hle] at hω
    rw [norm_mul]
    have hK :=
      norm_helmholtzKernelSymmDeriv_le (k := 2) (m := m) (by decide) (by omega) (θ - ω)
    simp only [Nat.cast_ofNat] at hK
    exact mul_le_mul hK (hbdd ω ⟨hω.1.le, hω.2⟩) (norm_nonneg _) hL
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hint_norm
  calc
    (m / (2 * Real.pi)) * |∫ ω in (-Real.pi / m)..(Real.pi / m),
        helmholtzKernelSymmDeriv 2 m (θ - ω) * h ω|
        ≤ (m / (2 * Real.pi)) * ((L * M) * (Real.pi / m - (-Real.pi / m))) := by gcongr
    _ = L * M := by field_simp [hm0.ne', Real.pi_ne_zero]; ring

/-! ### 3. $C^2$ Regularity, ODE Inversion, and Uniqueness -/

private lemma helmholtzFourInv_local_decomp {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m)) (θ₀ : ℝ) :
    ∀ θ ∈ Set.Ioo (θ₀ - Real.pi / m) (θ₀ + Real.pi / m),
      helmholtzFourInv m h θ =
        (1 / (4 * Real.sin (2 * Real.pi / m))) *
          (Real.cos (2 * θ) *
            ((∫ ω in (θ₀ - Real.pi / m)..θ, Real.cos (2 * (ω + Real.pi / m)) * h ω) +
             (∫ ω in θ..(θ₀ + Real.pi / m), Real.cos (2 * (ω - Real.pi / m)) * h ω)) +
           Real.sin (2 * θ) *
            ((∫ ω in (θ₀ - Real.pi / m)..θ, Real.sin (2 * (ω + Real.pi / m)) * h ω) +
             (∫ ω in θ..(θ₀ + Real.pi / m), Real.sin (2 * (ω - Real.pi / m)) * h ω))) := by
  intro θ hθ
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin0 : Real.sin (2 * Real.pi / m) ≠ 0 := (sin_two_pi_div_pos' hm).ne'
  set s : ℝ := θ₀ - Real.pi / m
  have hs_end : s + 2 * Real.pi / m = θ₀ + Real.pi / m := by simp only [s]; ring
  have hper_int : Function.Periodic (fun ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω)
      (2 * Real.pi / m) := by
    intro ω
    dsimp only
    have hsub : θ - (ω + 2 * Real.pi / m) = (θ - ω) - 2 * Real.pi / m := by ring
    rw [hsub, (periodic_helmholtzKernelSymm 2 m).sub_eq (θ - ω), hper ω]
  have hshift : ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω =
      ∫ ω in s..(θ₀ + Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω := by
    rw [← hs_end]
    have hper_eq := hper_int.intervalIntegral_add_eq (-Real.pi / m) s
    simpa [show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] using hper_eq
  have hcont_kern : Continuous (fun ω ↦ helmholtzKernelSymm 2 m (θ - ω) * h ω) :=
    ((continuous_helmholtzKernelSymm 2 m).comp (continuous_const.sub continuous_id)).mul hc
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_kern.intervalIntegrable (μ := volume) s θ)
    (hcont_kern.intervalIntegrable (μ := volume) θ (θ₀ + Real.pi / m))).symm
  have hleft : ∫ ω in s..θ, helmholtzKernelSymm 2 m (θ - ω) * h ω =
      (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
        (Real.cos (2 * θ) * (∫ ω in s..θ, Real.cos (2 * (ω + Real.pi / m)) * h ω) +
         Real.sin (2 * θ) * (∫ ω in s..θ, Real.sin (2 * (ω + Real.pi / m)) * h ω)) := by
    have hcongr : ∫ ω in s..θ, helmholtzKernelSymm 2 m (θ - ω) * h ω =
        ∫ ω in s..θ, (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
          (Real.cos (2 * θ) * (Real.cos (2 * (ω + Real.pi / m)) * h ω) +
           Real.sin (2 * θ) * (Real.sin (2 * (ω + Real.pi / m)) * h ω)) := by
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [uIcc_of_le hθ.1.le] at hω
      have hmem : θ - ω ∈ Set.Icc 0 (2 * Real.pi / m) :=
        ⟨sub_nonneg.mpr hω.2, by linarith [hω.1, hθ.2]⟩
      have hcos := helmholtzKernelSymm_eq_cos (k := 2) (by decide) (by omega) hmem
      simp only [Nat.cast_ofNat] at hcos
      rw [hcos, show 2 * (θ - ω - Real.pi / m) = 2 * θ - 2 * (ω + Real.pi / m) by ring,
        Real.cos_sub]
      ring
    have hi1 :
        IntervalIntegrable (fun ω ↦ Real.cos (2 * θ) * (Real.cos (2 * (ω + Real.pi / m)) * h ω))
        volume s θ := Continuous.intervalIntegrable (by fun_prop) s θ
    have hi2 :
        IntervalIntegrable (fun ω ↦ Real.sin (2 * θ) * (Real.sin (2 * (ω + Real.pi / m)) * h ω))
        volume s θ := Continuous.intervalIntegrable (by fun_prop) s θ
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hright : ∫ ω in θ..(θ₀ + Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω =
      (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
        (Real.cos (2 * θ) *
            (∫ ω in θ..(θ₀ + Real.pi / m), Real.cos (2 * (ω - Real.pi / m)) * h ω) +
          Real.sin (2 * θ) *
            (∫ ω in θ..(θ₀ + Real.pi / m), Real.sin (2 * (ω - Real.pi / m)) * h ω)) := by
    have hcongr : ∫ ω in θ..(θ₀ + Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω =
        ∫ ω in θ..(θ₀ + Real.pi / m), (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
          (Real.cos (2 * θ) * (Real.cos (2 * (ω - Real.pi / m)) * h ω) +
           Real.sin (2 * θ) * (Real.sin (2 * (ω - Real.pi / m)) * h ω)) := by
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [uIcc_of_le hθ.2.le] at hω
      have hmem : θ - ω + 2 * Real.pi / m ∈ Set.Icc 0 (2 * Real.pi / m) :=
        ⟨by linarith [hω.2, hθ.1], by linarith [hω.1]⟩
      have hcos := helmholtzKernelSymm_eq_cos (k := 2) (by decide) (by omega) hmem
      simp only [Nat.cast_ofNat] at hcos
      rw [← helmholtzKernelSymm_add_period 2 m (θ - ω), hcos,
        show 2 * (θ - ω + 2 * Real.pi / m - Real.pi / m) = 2 * θ - 2 * (ω - Real.pi / m) by ring,
        Real.cos_sub]
      ring
    have hi1 : IntervalIntegrable
        (fun ω ↦ Real.cos (2 * θ) * (Real.cos (2 * (ω - Real.pi / m)) * h ω))
        volume θ (θ₀ + Real.pi / m) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable
        (fun ω ↦ Real.sin (2 * θ) * (Real.sin (2 * (ω - Real.pi / m)) * h ω))
        volume θ (θ₀ + Real.pi / m) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [helmholtzFourInv_def, hshift, hsplit, hleft, hright]
  have hconst : (m : ℝ) / (2 * Real.pi) * (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) =
      1 / (4 * Real.sin (2 * Real.pi / m)) := by
    field_simp [hm0, hsin0, Real.pi_ne_zero]; ring
  calc
    (m / (2 * Real.pi)) *
        ((Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
            (Real.cos (2 * θ) * (∫ ω in s..θ, Real.cos (2 * (ω + Real.pi / m)) * h ω) +
             Real.sin (2 * θ) * (∫ ω in s..θ, Real.sin (2 * (ω + Real.pi / m)) * h ω)) +
          (Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) *
            (Real.cos (2 * θ) *
                (∫ ω in θ..(θ₀ + Real.pi / m), Real.cos (2 * (ω - Real.pi / m)) * h ω) +
             Real.sin (2 * θ) *
                (∫ ω in θ..(θ₀ + Real.pi / m), Real.sin (2 * (ω - Real.pi / m)) * h ω)))
        = ((m : ℝ) / (2 * Real.pi) * (Real.pi / (2 * m * Real.sin (2 * Real.pi / m)))) *
            (Real.cos (2 * θ) *
              ((∫ ω in s..θ, Real.cos (2 * (ω + Real.pi / m)) * h ω) +
               (∫ ω in θ..(θ₀ + Real.pi / m), Real.cos (2 * (ω - Real.pi / m)) * h ω)) +
             Real.sin (2 * θ) *
              ((∫ ω in s..θ, Real.sin (2 * (ω + Real.pi / m)) * h ω) +
               (∫ ω in θ..(θ₀ + Real.pi / m), Real.sin (2 * (ω - Real.pi / m)) * h ω))) := by ring
    _ = _ := by rw [hconst]

/-- Second derivative of `helmholtzFourInv m h` for continuous `(2 * π / m)`-periodic `h`:
`(helmholtzFourInv m h)'' θ₀ = h θ₀ - 4 * helmholtzFourInv m h θ₀`. -/
theorem hasDerivAt_deriv_helmholtzFourInv {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m)) (θ₀ : ℝ) :
    HasDerivAt (deriv (helmholtzFourInv m h)) (h θ₀ - 4 * helmholtzFourInv m h θ₀) θ₀ := by
  set s : ℝ := θ₀ - Real.pi / m
  set t : ℝ := θ₀ + Real.pi / m
  set C₀ : ℝ := 1 / (4 * Real.sin (2 * Real.pi / m))
  have hsin0 : Real.sin (2 * Real.pi / m) ≠ 0 := (sin_two_pi_div_pos' hm).ne'
  let fCp : ℝ → ℝ := fun ω ↦ Real.cos (2 * (ω + Real.pi / m)) * h ω
  let fCm : ℝ → ℝ := fun ω ↦ Real.cos (2 * (ω - Real.pi / m)) * h ω
  let fSp : ℝ → ℝ := fun ω ↦ Real.sin (2 * (ω + Real.pi / m)) * h ω
  let fSm : ℝ → ℝ := fun ω ↦ Real.sin (2 * (ω - Real.pi / m)) * h ω
  have hfCp : Continuous fCp := by fun_prop
  have hfCm : Continuous fCm := by fun_prop
  have hfSp : Continuous fSp := by fun_prop
  have hfSm : Continuous fSm := by fun_prop
  let A : ℝ → ℝ := fun θ ↦ (∫ ω in s..θ, fCp ω) + (∫ ω in θ..t, fCm ω)
  let B : ℝ → ℝ := fun θ ↦ (∫ ω in s..θ, fSp ω) + (∫ ω in θ..t, fSm ω)
  have hA : ∀ θ : ℝ, HasDerivAt A (-2 * Real.sin (2 * θ) * Real.sin (2 * Real.pi / m) * h θ) θ := by
    intro θ
    have h1 := intervalIntegral.integral_hasDerivAt_right (hfCp.intervalIntegrable s θ)
      (hfCp.stronglyMeasurableAtFilter volume (𝓝 θ)) hfCp.continuousAt
    have h2 := intervalIntegral.integral_hasDerivAt_left (hfCm.intervalIntegrable θ t)
      (hfCm.stronglyMeasurableAtFilter volume (𝓝 θ)) hfCm.continuousAt
    convert h1.add h2 using 1
    simp only [fCp, fCm]
    rw [show 2 * (θ + Real.pi / m) = 2 * θ + 2 * Real.pi / m by ring,
      show 2 * (θ - Real.pi / m) = 2 * θ - 2 * Real.pi / m by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hB : ∀ θ : ℝ, HasDerivAt B (2 * Real.cos (2 * θ) * Real.sin (2 * Real.pi / m) * h θ) θ := by
    intro θ
    have h1 := intervalIntegral.integral_hasDerivAt_right (hfSp.intervalIntegrable s θ)
      (hfSp.stronglyMeasurableAtFilter volume (𝓝 θ)) hfSp.continuousAt
    have h2 := intervalIntegral.integral_hasDerivAt_left (hfSm.intervalIntegrable θ t)
      (hfSm.stronglyMeasurableAtFilter volume (𝓝 θ)) hfSm.continuousAt
    convert h1.add h2 using 1
    simp only [fSp, fSm]
    rw [show 2 * (θ + Real.pi / m) = 2 * θ + 2 * Real.pi / m by ring,
      show 2 * (θ - Real.pi / m) = 2 * θ - 2 * Real.pi / m by ring,
      Real.sin_add, Real.sin_sub]
    ring
  let G_loc : ℝ → ℝ := fun θ ↦ C₀ * (Real.cos (2 * θ) * A θ + Real.sin (2 * θ) * B θ)
  let G'_loc : ℝ → ℝ := fun θ ↦ C₀ * (-2 * Real.sin (2 * θ) * A θ + 2 * Real.cos (2 * θ) * B θ)
  have hG_loc_deriv : ∀ θ : ℝ, HasDerivAt G_loc (G'_loc θ) θ := by
    intro θ
    have h2θ : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ := h2θ.cos
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ := h2θ.sin
    convert ((hcos.mul (hA θ)).add (hsin.mul (hB θ))).const_mul C₀ using 1
    simp only [G'_loc]; ring
  have hG'_loc_deriv : HasDerivAt G'_loc (h θ₀ - 4 * G_loc θ₀) θ₀ := by
    have h2θ : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ₀ := by simpa using (hasDerivAt_id θ₀).const_mul 2
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * θ₀) * 2) θ₀ := h2θ.cos
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * θ₀) * 2) θ₀ := h2θ.sin
    have hterm1 : HasDerivAt (fun x : ℝ ↦ -2 * Real.sin (2 * x) * A x)
        ((-2 * (Real.cos (2 * θ₀) * 2)) * A θ₀ +
          (-2 * Real.sin (2 * θ₀)) * (-2 * Real.sin (2 * θ₀) * Real.sin (2 * Real.pi / m) * h θ₀))
        θ₀ := (hsin.const_mul (-2)).mul (hA θ₀)
    have hterm2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos (2 * x) * B x)
        ((2 * (-Real.sin (2 * θ₀) * 2)) * B θ₀ +
          (2 * Real.cos (2 * θ₀)) * (2 * Real.cos (2 * θ₀) * Real.sin (2 * Real.pi / m) * h θ₀))
        θ₀ := (hcos.const_mul 2).mul (hB θ₀)
    convert (hterm1.add hterm2).const_mul C₀ using 1
    simp only [G_loc, C₀]
    have htrig : Real.sin (2 * θ₀) ^ 2 + Real.cos (2 * θ₀) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * θ₀)
    field_simp [hsin0]
    linear_combination -4 * h θ₀ * Real.sin (2 * Real.pi / m) * htrig
  have hmem0 : θ₀ ∈ Set.Ioo s t := by
    have : (0 : ℝ) < m := by positivity
    have hp : 0 < Real.pi / m := by positivity
    exact ⟨by simp only [s]; linarith, by simp only [t]; linarith⟩
  have hG_eq : ∀ θ ∈ Set.Ioo s t, helmholtzFourInv m h θ = G_loc θ :=
    helmholtzFourInv_local_decomp hm hc hper θ₀
  have hG'_eq : deriv (helmholtzFourInv m h) =ᶠ[𝓝 θ₀] G'_loc := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem0] with θ hθ
    have hloc : helmholtzFourInv m h =ᶠ[𝓝 θ] G_loc :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun x hx ↦ hG_eq x hx
    exact (hloc.hasDerivAt_iff.mpr (hG_loc_deriv θ)).deriv
  rw [hG_eq θ₀ hmem0]
  exact hG'_loc_deriv.congr_of_eventuallyEq hG'_eq

/-- Classical ODE inversion: `G'' + 4 G = h` everywhere on `ℝ` for continuous `(2 * π / m)`-periodic
`h` (`m ≥ 3`). -/
theorem second_deriv_add_four_mul_helmholtzFourInv {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m)) (θ : ℝ) :
    deriv (deriv (helmholtzFourInv m h)) θ + 4 * helmholtzFourInv m h θ = h θ := by
  have h2 := (hasDerivAt_deriv_helmholtzFourInv hm hc hper θ).deriv
  linarith

/-- $C^2(\mathbb{R})$ regularity of `helmholtzFourInv m h` for continuous `(2 * π / m)`-periodic `h`
(`m ≥ 3`). -/
theorem contDiff_two_helmholtzFourInv {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m)) :
    ContDiff ℝ 2 (helmholtzFourInv m h) := by
  have hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m) := hc.intervalIntegrable _ _
  have hC1 : ContDiff ℝ 1 (helmholtzFourInv m h) := contDiff_one_helmholtzFourInv hm hh
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun θ ↦ (hasDerivAt_helmholtzFourInv hm hh θ).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun θ ↦ (hasDerivAt_deriv_helmholtzFourInv hm hc hper θ).differentiableAt, ?_⟩
  have h2 : deriv (deriv (helmholtzFourInv m h)) = fun θ ↦ h θ - 4 * helmholtzFourInv m h θ :=
    funext fun θ ↦ (hasDerivAt_deriv_helmholtzFourInv hm hc hper θ).deriv
  rw [h2]
  exact hc.sub (continuous_const.mul hC1.continuous)

/-- Uniform $L^\infty$ bound on the second derivative of `helmholtzFourInv m h` for bounded
continuous `(2 * π / m)`-periodic `h` (`m ≥ 3`). -/
theorem norm_second_deriv_helmholtzFourInv_le {m : ℕ} (hm : 3 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m))
    {M : ℝ} (hbdd : ∀ ω ∈ Set.Icc (-Real.pi / m) (Real.pi / m), ‖h ω‖ ≤ M)
    (θ : ℝ) :
    ‖deriv (deriv (helmholtzFourInv m h)) θ‖ ≤
      (1 + 2 * Real.pi / (m * Real.sin (2 * Real.pi / m))) * M := by
  have h2 := (hasDerivAt_deriv_helmholtzFourInv hm hc hper θ).deriv
  have hG := norm_helmholtzFourInv_le hm hbdd θ
  have hh_bd : ‖h θ‖ ≤ M := by
    obtain ⟨k, hk⟩ := exists_add_int_mul_mem_Ioc' (two_pi_div_pos' hm) θ (-Real.pi / m)
    have hmem : θ + k * (2 * Real.pi / m) ∈ Set.Icc (-Real.pi / m) (Real.pi / m) := by
      have h1 : -Real.pi / m + 2 * Real.pi / m = Real.pi / m := by ring
      rw [h1] at hk
      exact Set.Ioc_subset_Icc_self hk
    have hpe : h θ = h (θ + k * (2 * Real.pi / m)) := (hper.int_mul k θ).symm
    rw [hpe]
    exact hbdd _ hmem
  calc
    ‖deriv (deriv (helmholtzFourInv m h)) θ‖ = ‖h θ - 4 * helmholtzFourInv m h θ‖ := by rw [h2]
    _ ≤ ‖h θ‖ + ‖4 * helmholtzFourInv m h θ‖ := norm_sub_le _ _
    _ = ‖h θ‖ + 4 * ‖helmholtzFourInv m h θ‖ := by rw [norm_mul, Real.norm_ofNat]
    _ ≤ M + 4 * ((Real.pi / (2 * m * Real.sin (2 * Real.pi / m))) * M) := by gcongr
    _ = (1 + 2 * Real.pi / (m * Real.sin (2 * Real.pi / m))) * M := by ring

/-- Uniqueness of homogeneous `(2 * π / m)`-periodic solutions to `u'' + 4 u = 0` (`m ≥ 3`). -/
theorem eq_zero_of_second_deriv_add_four_mul_eq_zero {m : ℕ} (hm : 3 ≤ m) {u : ℝ → ℝ}
    (hper : Function.Periodic u (2 * Real.pi / m))
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hode : ∀ θ, deriv (deriv u) θ + 4 * u θ = 0) (θ : ℝ) :
    u θ = 0 := by
  let W₁ : ℝ → ℝ := fun x ↦ u x * Real.cos (2 * x) - (1 / 2) * deriv u x * Real.sin (2 * x)
  let W₂ : ℝ → ℝ := fun x ↦ u x * Real.sin (2 * x) + (1 / 2) * deriv u x * Real.cos (2 * x)
  have hW₁ : ∀ x : ℝ, HasDerivAt W₁ 0 x := by
    intro x
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h1 := (hu1 x).hasDerivAt.mul h2x.cos
    have h2 := ((hu2 x).hasDerivAt.const_mul (1 / 2)).mul h2x.sin
    convert h1.sub h2 using 1
    have ho := hode x
    linear_combination (1 / 2) * Real.sin (2 * x) * ho
  have hW₂ : ∀ x : ℝ, HasDerivAt W₂ 0 x := by
    intro x
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h1 := (hu1 x).hasDerivAt.mul h2x.sin
    have h2 := ((hu2 x).hasDerivAt.const_mul (1 / 2)).mul h2x.cos
    convert h1.add h2 using 1
    have ho := hode x
    linear_combination -(1 / 2) * Real.cos (2 * x) * ho
  have hW₁_const : ∀ x : ℝ, W₁ x = W₁ 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hW₁ t).differentiableAt) (fun t ↦ (hW₁ t).deriv) x 0
  have hW₂_const : ∀ x : ℝ, W₂ x = W₂ 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hW₂ t).differentiableAt) (fun t ↦ (hW₂ t).deriv) x 0
  have hu_eq : ∀ x : ℝ, u x = W₁ 0 * Real.cos (2 * x) + W₂ 0 * Real.sin (2 * x) := by
    intro x
    have h1 := hW₁_const x
    have h2 := hW₂_const x
    have htrig := Real.sin_sq_add_cos_sq (2 * x)
    simp only [W₁, W₂] at h1 h2 ⊢
    linear_combination Real.cos (2 * x) * h1 + Real.sin (2 * x) * h2 - u x * htrig
  have hdu_eq :
      ∀ x : ℝ, deriv u x = -2 * W₁ 0 * Real.sin (2 * x) + 2 * W₂ 0 * Real.cos (2 * x) := by
    intro x
    have h1 := hW₁_const x
    have h2 := hW₂_const x
    have htrig := Real.sin_sq_add_cos_sq (2 * x)
    simp only [W₁, W₂] at h1 h2 ⊢
    linear_combination -2 * Real.sin (2 * x) * h1 + 2 * Real.cos (2 * x) * h2 - deriv u x * htrig
  have hper_du : Function.Periodic (deriv u) (2 * Real.pi / m) := by
    intro x
    have hshift : (u ∘ fun t ↦ t + 2 * Real.pi / m) = u := funext hper
    have hd : HasDerivAt (u ∘ fun t ↦ t + 2 * Real.pi / m) (deriv u (x + 2 * Real.pi / m)) x := by
      simpa using (hu1 (x + 2 * Real.pi / m)).hasDerivAt.comp x ((hasDerivAt_id x).add_const _)
    rw [hshift] at hd
    exact hd.deriv.symm
  have hper_u_pm : u (Real.pi / m) = u (-Real.pi / m) := by
    simpa [show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] using hper (-Real.pi / m)
  have hper_du_pm : deriv u (Real.pi / m) = deriv u (-Real.pi / m) := by
    simpa [show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] using hper_du (-Real.pi / m)
  have hsin_ne : Real.sin (2 * Real.pi / m) ≠ 0 := (sin_two_pi_div_pos' hm).ne'
  rw [hu_eq, hu_eq, show 2 * (-Real.pi / m) = -(2 * Real.pi / m) by ring,
    show 2 * (Real.pi / m) = 2 * Real.pi / m by ring, Real.cos_neg, Real.sin_neg] at hper_u_pm
  have hB : W₂ 0 = 0 := by
    have : 2 * W₂ 0 * Real.sin (2 * Real.pi / m) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2B | hsin0
    · linarith
    · exact absurd hsin0 hsin_ne
  rw [hdu_eq, hdu_eq, show 2 * (-Real.pi / m) = -(2 * Real.pi / m) by ring,
    show 2 * (Real.pi / m) = 2 * Real.pi / m by ring, Real.cos_neg, Real.sin_neg] at hper_du_pm
  have hA : W₁ 0 = 0 := by
    have : 4 * W₁ 0 * Real.sin (2 * Real.pi / m) = 0 := by linarith
    rcases mul_eq_zero.mp this with h4A | hsin0
    · linarith
    · exact absurd hsin0 hsin_ne
  rw [hu_eq θ, hA, hB]; ring

/-- Uniqueness of `(2 * π / m)`-periodic solutions to `u'' + 4 u = h` (`m ≥ 3`):
every such solution equals `helmholtzFourInv m h`. -/
theorem eq_helmholtzFourInv_of_periodic {m : ℕ} (hm : 3 ≤ m) {h u : ℝ → ℝ}
    (hc : Continuous h) (hper_h : Function.Periodic h (2 * Real.pi / m))
    (hper_u : Function.Periodic u (2 * Real.pi / m))
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hode : ∀ θ, deriv (deriv u) θ + 4 * u θ = h θ) (θ : ℝ) :
    u θ = helmholtzFourInv m h θ := by
  let G := helmholtzFourInv m h
  have hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m) := hc.intervalIntegrable _ _
  have hG1 : Differentiable ℝ G := fun x ↦ (hasDerivAt_helmholtzFourInv hm hh x).differentiableAt
  have hG2 : Differentiable ℝ (deriv G) :=
    fun x ↦ (hasDerivAt_deriv_helmholtzFourInv hm hc hper_h x).differentiableAt
  have hdiff_d1 : deriv (u - G) = fun x ↦ deriv u x - deriv G x :=
    funext fun x ↦ ((hu1 x).hasDerivAt.sub (hG1 x).hasDerivAt).deriv
  have hdiff_zero : (u - G) θ = 0 := by
    refine eq_zero_of_second_deriv_add_four_mul_eq_zero hm
      (fun x ↦ ?_) (hu1.sub hG1) (by rw [hdiff_d1]; exact hu2.sub hG2) (fun x ↦ ?_) θ
    · simp only [Pi.sub_apply]
      have hGper : G (x + 2 * Real.pi / m) = G x := periodic_helmholtzFourInv m h x
      rw [hper_u x, hGper]
    · rw [hdiff_d1]
      have hd2 : deriv (fun t ↦ deriv u t - deriv G t) x = deriv (deriv u) x - deriv (deriv G) x :=
        ((hu2 x).hasDerivAt.sub (hG2 x).hasDerivAt).deriv
      rw [hd2]
      have hGode := second_deriv_add_four_mul_helmholtzFourInv hm hc hper_h x
      simp only [Pi.sub_apply]
      linarith [hode x]
  simp only [Pi.sub_apply] at hdiff_zero
  linarith

end InverseOperator

/-! ### 4. Uniform Elliptic Positivity Estimate and Vanishing Rigidity -/

section EllipticEstimate

/-- Uniform elliptic positivity estimate for `m ≥ 4` and nonnegative `h`:
`(6 * π / (m * tan (2 * π / m))) * ((m / (2 * π)) * ∫ ω in (-π/m)..(π/m), h ω)
  ≤ 12 * helmholtzFourInv m h θ`. -/
theorem elliptic_estimate_helmholtzFour {m : ℕ} (hm : 4 ≤ m) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi / m) (Real.pi / m))
    (hnn : ∀ ω ∈ Set.Icc (-Real.pi / m) (Real.pi / m), 0 ≤ h ω) (θ : ℝ) :
    (6 * Real.pi / (m * Real.tan (2 * Real.pi / m))) *
        ((m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m), h ω) ≤
      12 * helmholtzFourInv m h θ := by
  have hm3 : 3 ≤ m := by omega
  have hle := neg_pi_div_le_pi_div hm3
  set c : ℝ := Real.pi / (2 * m * Real.tan (2 * Real.pi / m))
  have hint_le : ∫ ω in (-Real.pi / m)..(Real.pi / m), c * h ω ≤
      ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω := by
    refine intervalIntegral.integral_mono_on hle (hh.const_mul c)
      (intervalIntegrable_helmholtzKernelSymm_mul hh θ) fun ω hω ↦ ?_
    have hge := helmholtzKernelSymm_ge (k := 2) (m := m) (by decide) (by omega) (θ - ω)
    simp only [Nat.cast_ofNat] at hge
    exact mul_le_mul_of_nonneg_right hge (hnn ω hω)
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hscale : 0 ≤ 12 * ((m : ℝ) / (2 * Real.pi)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint_le hscale
  calc
    (6 * Real.pi / (m * Real.tan (2 * Real.pi / m))) *
        ((m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m), h ω)
        = (12 * ((m : ℝ) / (2 * Real.pi))) * (c * ∫ ω in (-Real.pi / m)..(Real.pi / m), h ω) := by
      simp only [c]; ring
    _ ≤ (12 * ((m : ℝ) / (2 * Real.pi))) *
          ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm 2 m (θ - ω) * h ω := hmul
    _ = 12 * helmholtzFourInv m h θ := by rw [helmholtzFourInv_def]; ring

/-- Vanishing rigidity for `m ≥ 4`: if `h` is continuous, `(2 * π / m)`-periodic, and nonnegative,
and `helmholtzFourInv m h θ₀ = 0` at a single point `θ₀`, then `h ≡ 0`. -/
theorem eq_zero_of_helmholtzFourInv_eq_zero {m : ℕ} (hm : 4 ≤ m) {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi / m))
    (hnn : ∀ ω, 0 ≤ h ω) {θ₀ : ℝ} (h0 : helmholtzFourInv m h θ₀ = 0) (ω : ℝ) :
    h ω = 0 := by
  have hm3 : 3 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hle := neg_pi_div_le_pi_div hm3
  let g : ℝ → ℝ := fun x ↦ helmholtzKernelSymm 2 m (θ₀ - x) * h x
  have hg_cont : Continuous g :=
    ((continuous_helmholtzKernelSymm 2 m).comp (continuous_const.sub continuous_id)).mul hc
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (helmholtzKernelSymm_nonneg (k := 2) (by decide) (by omega) (θ₀ - x)) (hnn x)
  have hg_per : Function.Periodic g (2 * Real.pi / m) := by
    intro x
    dsimp only [g]
    rw [show θ₀ - (x + 2 * Real.pi / m) = (θ₀ - x) - 2 * Real.pi / m by ring,
      (periodic_helmholtzKernelSymm 2 m).sub_eq (θ₀ - x), hper x]
  have hint0 : ∫ x in (-Real.pi / m)..(Real.pi / m), g x = 0 := by
    rw [helmholtzFourInv_def] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hae0 : g =ᵐ[volume.restrict (Set.Ioc (-Real.pi / m) (Real.pi / m))] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle
      (Filter.Eventually.of_forall hg_nn) (hg_cont.intervalIntegrable _ _)).mp hint0
  have hg_ioo : ∀ x ∈ Set.Ioo (-Real.pi / m) (Real.pi / m), g x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
    let U : Set ℝ := {y | 0 < g y} ∩ Set.Ioo (-Real.pi / m) (Real.pi / m)
    have hU_open : IsOpen U := (isOpen_lt continuous_const hg_cont).inter isOpen_Ioo
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hpos, hx⟩
    have hU_zero : volume U = 0 := by
      have hsub : U ⊆ {y | g y ≠ 0} ∩ Set.Ioc (-Real.pi / m) (Real.pi / m) :=
        fun y hy ↦ ⟨hy.1.ne', Set.Ioo_subset_Ioc_self hy.2⟩
      have hzero : volume ({y | g y ≠ 0} ∩ Set.Ioc (-Real.pi / m) (Real.pi / m)) = 0 := by
        have hae' : volume.restrict (Set.Ioc (-Real.pi / m) (Real.pi / m)) {y | g y ≠ 0} = 0 :=
          ae_iff.mp hae0
        rwa [Measure.restrict_apply' measurableSet_Ioc] at hae'
      exact measure_mono_null hsub hzero
    exact hU_pos.ne' hU_zero
  have hg_icc : ∀ x ∈ Set.Icc (-Real.pi / m) (Real.pi / m), g x = 0 := by
    have hcl : closure (Set.Ioo (-Real.pi / m) (Real.pi / m)) =
        Set.Icc (-Real.pi / m) (Real.pi / m) :=
      closure_Ioo (neg_pi_div_lt_pi_div hm3).ne
    intro x hx
    rw [← hcl] at hx
    exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hg_ioo hx
  have hg_all : ∀ x : ℝ, g x = 0 := by
    intro x
    obtain ⟨k, hk⟩ := exists_add_int_mul_mem_Ioc' (two_pi_div_pos' hm3) x (-Real.pi / m)
    rw [show -Real.pi / m + 2 * Real.pi / m = Real.pi / m by ring] at hk
    have hpe : g x = g (x + k * (2 * Real.pi / m)) := (hg_per.int_mul k x).symm
    rw [hpe]
    exact hg_icc _ (Set.Ioc_subset_Icc_self hk)
  by_cases hm5 : 5 ≤ m
  · have hKpos : 0 < helmholtzKernelSymm 2 m (θ₀ - ω) :=
      (helmholtzKernelSymm_two_pos_of_ge_five hm5 (θ₀ - ω)).1.trans_le
        (helmholtzKernelSymm_two_pos_of_ge_five hm5 (θ₀ - ω)).2
    exact (mul_eq_zero.mp (hg_all ω)).resolve_left hKpos.ne'
  · have hm4 : m = 4 := by omega
    subst hm4
    by_contra hne
    have hpos : 0 < h ω := lt_of_le_of_ne (hnn ω) (Ne.symm hne)
    let U : Set ℝ := {y | 0 < h y}
    have hU_pos : 0 < volume U := (isOpen_lt continuous_const hc).measure_pos volume ⟨ω, hpos⟩
    have hcount : ({y : ℝ | ∃ k : ℤ, 2 * (θ₀ - y) = k * Real.pi} : Set ℝ).Countable := by
      refine (Set.countable_range (fun k : ℤ ↦ θ₀ - (k : ℝ) * Real.pi / 2)).mono ?_
      rintro y ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hsub : U ⊆ {y : ℝ | ∃ k : ℤ, 2 * (θ₀ - y) = k * Real.pi} := by
      intro y hy
      have hK0 : helmholtzKernelSymm 2 (2 * 2) (θ₀ - y) = 0 :=
        (mul_eq_zero.mp (hg_all y)).resolve_right hy.ne'
      have hiff := (helmholtzKernelSymm_two_mul_eq_zero_iff (k := 2) (by decide) (θ₀ - y)).mp hK0
      simpa using hiff
    exact hU_pos.ne' (measure_mono_null hsub (hcount.measure_zero volume))

end EllipticEstimate

/-! ### 5. Short-Interval Positivity Principle for $G'' + 4 G = c$ -/

section IntervalPositivity

private lemma eq_of_hasDerivAt_zero_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ θ ∈ Set.Icc a b, HasDerivAt f 0 θ) {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    f θ = f a := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn f (Set.Icc a θ) :=
      fun x hx ↦ (hf x ⟨hx.1, hx.2.trans hθ.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a θ, HasDerivAt f 0 x :=
      fun x hx ↦ hf x ⟨hx.1.le, hx.2.le.trans hθ.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hdiff
    have hne : θ - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h0 : f θ - f a = 0 := by
      have := (div_eq_iff hne).mp hc.symm
      simpa using this
    linarith

/-- Exact trigonometric representation of `G'` on `[a, b]` when `b - a < π / 2` and
`G'' + 4 G = c` on `[a, b]`. -/
theorem deriv_eq_of_second_deriv_add_four_mul_eq_const {a b c : ℝ} (hab : a < b)
    (hlen : b - a < Real.pi / 2) {G G' : ℝ → ℝ}
    (hG : ∀ θ ∈ Set.Icc a b, HasDerivAt G (G' θ) θ)
    (hG' : ∀ θ ∈ Set.Icc a b, HasDerivAt G' (c - 4 * G θ) θ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    G' θ = (G' a * Real.sin (2 * (b - θ)) + G' b * Real.sin (2 * (θ - a))) /
      Real.sin (2 * (b - a)) := by
  let Gt : ℝ → ℝ := fun x ↦ G x - c / 4
  let W₁ : ℝ → ℝ := fun x ↦ Gt x * Real.cos (2 * x) - (1 / 2) * G' x * Real.sin (2 * x)
  let W₂ : ℝ → ℝ := fun x ↦ Gt x * Real.sin (2 * x) + (1 / 2) * G' x * Real.cos (2 * x)
  have hW₁ : ∀ x ∈ Set.Icc a b, HasDerivAt W₁ 0 x := by
    intro x hx
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have hGt : HasDerivAt Gt (G' x) x := (hG x hx).sub_const (c / 4)
    convert (hGt.mul h2x.cos).sub (((hG' x hx).const_mul (1 / 2)).mul h2x.sin) using 1
    simp only [Gt]; ring
  have hW₂ : ∀ x ∈ Set.Icc a b, HasDerivAt W₂ 0 x := by
    intro x hx
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have hGt : HasDerivAt Gt (G' x) x := (hG x hx).sub_const (c / 4)
    convert (hGt.mul h2x.sin).add (((hG' x hx).const_mul (1 / 2)).mul h2x.cos) using 1
    simp only [Gt]; ring
  have hG'_repr : ∀ x ∈ Set.Icc a b,
      G' x = 2 * W₂ a * Real.cos (2 * x) - 2 * W₁ a * Real.sin (2 * x) := by
    intro x hx
    have h1 := eq_of_hasDerivAt_zero_on_Icc hW₁ hx
    have h2 := eq_of_hasDerivAt_zero_on_Icc hW₂ hx
    have htrig := Real.sin_sq_add_cos_sq (2 * x)
    simp only [W₁, W₂, Gt] at h1 h2 ⊢
    linear_combination -2 * Real.sin (2 * x) * h1 + 2 * Real.cos (2 * x) * h2 - G' x * htrig
  have hsin_pos : 0 < Real.sin (2 * (b - a)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [eq_div_iff hsin_pos.ne', hG'_repr θ hθ, hG'_repr a ⟨le_rfl, hab.le⟩,
    hG'_repr b ⟨hab.le, le_rfl⟩]
  rw [show 2 * (b - θ) = 2 * b - 2 * θ by ring, show 2 * (θ - a) = 2 * θ - 2 * a by ring,
    show 2 * (b - a) = 2 * b - 2 * a by ring,
    Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

/-- Short-interval positivity principle: if `b - a < π / 2`, `G'' + 4 G = c` on `[a, b]`, and
`G' a > 0`, `G' b > 0`, then `G' θ > 0` for all `θ ∈ [a, b]`. -/
theorem pos_of_second_deriv_add_four_mul_eq_const {a b c : ℝ} (hab : a < b)
    (hlen : b - a < Real.pi / 2) {G G' : ℝ → ℝ}
    (hG : ∀ θ ∈ Set.Icc a b, HasDerivAt G (G' θ) θ)
    (hG' : ∀ θ ∈ Set.Icc a b, HasDerivAt G' (c - 4 * G θ) θ)
    (ha : 0 < G' a) (hb : 0 < G' b) {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    0 < G' θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt_a
  · exact ha
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_b
    · exact hb
    · rw [deriv_eq_of_second_deriv_add_four_mul_eq_const hab hlen hG hG' hθ]
      have h1 : 0 < Real.sin (2 * (b - θ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h2 : 0 < Real.sin (2 * (θ - a)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h3 : 0 < Real.sin (2 * (b - a)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity

end IntervalPositivity

/-! ### 6. Concrete Evaluation, Positivity Witnesses, and Sharpness Counterexample -/

section Witnesses

/-- Concrete evaluation at `m = 4` on the `4`-fold periodic cosine mode `h θ = cos (4 * θ)`:
`helmholtzFourInv 4 (fun θ ↦ cos (4 * θ)) θ = -cos (4 * θ) / 12`. -/
theorem helmholtzFourInv_four_cos_four (θ : ℝ) :
    helmholtzFourInv 4 (fun t ↦ Real.cos (4 * t)) θ = -Real.cos (4 * θ) / 12 := by
  let u : ℝ → ℝ := fun t ↦ -Real.cos (4 * t) / 12
  have hu1 : ∀ x : ℝ, HasDerivAt u (Real.sin (4 * x) / 3) x := by
    intro x
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    convert (h4.cos.neg).div_const 12 using 1; ring
  have hu2 : ∀ x : ℝ, HasDerivAt (deriv u) (4 * Real.cos (4 * x) / 3) x := by
    intro x
    have hdu : deriv u = fun t ↦ Real.sin (4 * t) / 3 := funext fun t ↦ (hu1 t).deriv
    rw [hdu]
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    convert h4.sin.div_const 3 using 1; ring
  have hper_cos : Function.Periodic (fun t : ℝ ↦ Real.cos (4 * t)) (2 * Real.pi / (4 : ℕ)) := by
    intro t
    dsimp only
    rw [show 4 * (t + 2 * Real.pi / (4 : ℕ)) = 4 * t + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi]
  have hper_u : Function.Periodic u (2 * Real.pi / (4 : ℕ)) := by
    intro t; simp only [u, hper_cos t]
  have heq := eq_helmholtzFourInv_of_periodic (m := 4) (by decide) (by fun_prop) hper_cos hper_u
    (fun x ↦ (hu1 x).differentiableAt) (fun x ↦ (hu2 x).differentiableAt)
    (fun x ↦ by rw [(hu2 x).deriv]; simp only [u]; ring) θ
  exact heq.symm

-- Non-vacuity witness for `m = 5`: `h θ = 1 + cos (5 * θ)` is continuous,
-- `(2 * π / 5)`-periodic, nonnegative, and satisfies `helmholtzFourInv 5 h θ > 0` for all `θ`.
example :
    let h : ℝ → ℝ := fun θ ↦ 1 + Real.cos (5 * θ)
    Continuous h ∧ Function.Periodic h (2 * Real.pi / (5 : ℕ)) ∧ (∀ ω, 0 ≤ h ω) ∧
      ∀ θ, 0 < helmholtzFourInv 5 h θ := by
  dsimp only
  have hper_h : Function.Periodic (fun θ : ℝ ↦ 1 + Real.cos (5 * θ)) (2 * Real.pi / (5 : ℕ)) := by
    intro t
    dsimp only
    rw [show 5 * (t + 2 * Real.pi / (5 : ℕ)) = 5 * t + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi]
  refine ⟨by fun_prop, hper_h, fun ω ↦ by linarith [Real.neg_one_le_cos (5 * ω)], fun θ ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ 1 / 4 - Real.cos (5 * t) / 21
  have hu1 : ∀ x : ℝ, HasDerivAt u (5 * Real.sin (5 * x) / 21) x := by
    intro x
    have h5 : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 x := by simpa using (hasDerivAt_id x).const_mul 5
    convert (hasDerivAt_const x (1 / 4 : ℝ)).sub (h5.cos.div_const 21) using 1; ring
  have hu2 : ∀ x : ℝ, HasDerivAt (deriv u) (25 * Real.cos (5 * x) / 21) x := by
    intro x
    have hdu : deriv u = fun t ↦ 5 * Real.sin (5 * t) / 21 := funext fun t ↦ (hu1 t).deriv
    rw [hdu]
    have h5 : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 x := by simpa using (hasDerivAt_id x).const_mul 5
    convert (h5.sin.const_mul 5).div_const 21 using 1; ring
  have hper_u : Function.Periodic u (2 * Real.pi / (5 : ℕ)) := by
    intro t
    simp only [u]
    rw [show 5 * (t + 2 * Real.pi / (5 : ℕ)) = 5 * t + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi]
  have heq := eq_helmholtzFourInv_of_periodic (m := 5) (by decide) (by fun_prop) hper_h hper_u
    (fun x ↦ (hu1 x).differentiableAt) (fun x ↦ (hu2 x).differentiableAt)
    (fun x ↦ by rw [(hu2 x).deriv]; simp only [u]; ring) θ
  rw [← heq]
  have hcos := Real.cos_le_one (5 * θ)
  dsimp only [u]
  linarith

-- Non-vacuity witness for `pos_of_second_deriv_add_four_mul_eq_const` on `[π / 8, 3 * π / 8]`.
example :
    ∀ θ ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), 0 < Real.sin (2 * θ) := by
  intro θ hθ
  let G : ℝ → ℝ := fun x ↦ -Real.cos (2 * x) / 2 + 1 / 4
  let G' : ℝ → ℝ := fun x ↦ Real.sin (2 * x)
  have hG : ∀ x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), HasDerivAt G (G' x) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert (h2.cos.neg.div_const 2).add_const (1 / 4 : ℝ) using 1
    simp only [G']; ring
  have hG' : ∀ x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), HasDerivAt G' (1 - 4 * G x) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert h2.sin using 1
    simp only [G]; ring
  have ha : 0 < G' (Real.pi / 8) := by
    simp only [G', show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    positivity
  have hb : 0 < G' (3 * Real.pi / 8) := by
    simp only [G', show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
    positivity
  exact pos_of_second_deriv_add_four_mul_eq_const (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hG hG' ha hb hθ

/-- Sharpness counterexample for the interval-length threshold `π / 2`: on `[-π / 3, π / 3]`
(length `2 * π / 3 > π / 2`), `G θ = -(1 / 2) * sin (2 * θ)` satisfies `G'' + 4 G = 0` with
`G' (-π / 3) > 0` and `G' (π / 3) > 0`, yet `G' 0 = -1 < 0`. -/
theorem counterexample_interval_positivity_length :
    let a : ℝ := -Real.pi / 3
    let b : ℝ := Real.pi / 3
    let G : ℝ → ℝ := fun θ ↦ -(1 / 2) * Real.sin (2 * θ)
    let G' : ℝ → ℝ := fun θ ↦ -Real.cos (2 * θ)
    a < b ∧ Real.pi / 2 < b - a ∧
      (∀ θ ∈ Set.Icc a b, HasDerivAt G (G' θ) θ) ∧
      (∀ θ ∈ Set.Icc a b, HasDerivAt G' (0 - 4 * G θ) θ) ∧
      0 < G' a ∧ 0 < G' b ∧ G' 0 < 0 := by
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_, ?_, ?_, ?_⟩
  · intro θ _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    convert h2.sin.const_mul (-(1 / 2)) using 1; ring
  · intro θ _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    convert h2.cos.neg using 1; ring
  · dsimp only
    rw [show 2 * (-Real.pi / 3) = -(2 * Real.pi / 3) by ring, Real.cos_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · dsimp only
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · simp

end Witnesses

end PaperLib.Fourier
