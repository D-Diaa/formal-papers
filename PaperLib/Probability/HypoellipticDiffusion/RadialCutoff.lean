module

public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth Radial Cutoffs and Generator Linearity for Boundary Langevin Diffusions

This module constructs a smooth compactly supported radial cutoff family
$\chi_R(x) = \chi_0\big((\sum_i x_i^2)/R^2\big)$ on $\iota \to \mathbb{R}$, together with
compact-support preservation, algebraic linearity, and a Leibniz commutator identity for
`BoundaryLangevinDiffusion.unscaledGeneratorAt t` at an arbitrary time `t : ℝ`.

Because every energy-conserving vector field (`B.A₀` and `B.X k`) is tangent to Euclidean spheres,
it annihilates $\chi_R$ identically everywhere. Consequently, the commutator
`B.unscaledGeneratorAt t (fun y ↦ χ_R y * F y) - χ_R * B.unscaledGeneratorAt t F` depends only on
the boundary Ornstein–Uhlenbeck and forcing coordinates $(i_-, i_+)$, with uniform-in-$R$ bounds
on $|x_i \partial_i \chi_R|$ and $O(1/R), O(1/R^2)$ bounds on
$\partial_i \chi_R, \partial_i^2 \chi_R$.

## Main declarations

- `PaperLib.Probability.radialCutoff`: smooth compactly supported radial cutoff $\chi_R$.
- `PaperLib.Probability.vecFieldAct_radialCutoff_eq_zero`: every vector field orthogonal to the
  position vector annihilates `radialCutoff R`.
- `PaperLib.Probability.exists_radialCutoff_deriv_bounds`: uniform derivative bounds for
  `radialCutoff R`.
- `PaperLib.Probability.unscaledGeneratorAt_mul_radialCutoff`: exact Leibniz identity for
  `B.unscaledGeneratorAt t` applied to `radialCutoff R * F` at arbitrary time `t : ℝ`.
- `PaperLib.Probability.hasCompactSupport_vecFieldAct`: first-order vector field action preserves
  compact support.
- `PaperLib.Probability.hasCompactSupport_unscaledGeneratorAt`,
  `PaperLib.Probability.unscaledGeneratorAt_add`,
  `PaperLib.Probability.unscaledGeneratorAt_const_mul`: compact-support preservation, additivity,
  and scalar homogeneity of `B.unscaledGeneratorAt t` at arbitrary time `t : ℝ`.
- `ProbabilityTheory.BoundaryLangevinDiffusion.exists_radial_cutoff_family`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.hasCompactSupport_unscaledGeneratorAt`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.unscaledGeneratorAt_add`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.unscaledGeneratorAt_const_mul`:
  time `t = 0` specializations preserving compatibility with downstream modules.
-/

open Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PaperLib.Probability

open ProbabilityTheory

section RadialCutoffCore

private def rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i : ι, (x i) ^ 2

private lemma rSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ rSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sq_le_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (x i) ^ 2 ≤ rSq x :=
  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma abs_le_sqrt_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Real.sqrt (rSq x) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_rSq x i)

private lemma norm_sq_le_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ ^ 2 ≤ rSq x := by
  have h1 : ‖x‖ ≤ Real.sqrt (rSq x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using abs_le_sqrt_rSq x i
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (rSq x)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) h1 2
    _ = rSq x := Real.sq_sqrt (rSq_nonneg x)

private lemma contDiff_rSq {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (rSq (ι := ι)) := by
  unfold rSq
  refine ContDiff.sum fun i _ ↦ ?_
  let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact pi.contDiff.pow 2

private lemma vecFieldAct_rSq {ι : Type*} [Fintype ι]
    (M : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vecFieldAct M rSq x = 2 * ∑ i : ι, x i * M x i := by
  have hhd : ∀ i : ι, HasFDerivAt (fun y : ι → ℝ ↦ (y i) ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj i) x := fun i ↦ by
    let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h := (pi.hasFDerivAt (x := x)).pow 2
    simpa [pi, pow_one, mul_comm] using h
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hhd i
  rw [show rSq = fun y : ι → ℝ ↦ ∑ i : ι, (y i) ^ 2 from rfl,
    vecFieldAct_eq_fderiv M hsum.differentiableAt, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma coordPartial_rSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ℝ) : coordPartial i rSq x = 2 * x i := by
  change vecFieldAct (fun _ ↦ Pi.single i 1) rSq x = 2 * x i
  rw [vecFieldAct_rSq]
  have hsum : (∑ j : ι, x j * (Pi.single i (1 : ℝ) : ι → ℝ) j) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth radial cutoff on `ι → ℝ` equal to `1` on `∑ i, (x i) ^ 2 ≤ R ^ 2` and `0` on
`2 * R ^ 2 ≤ ∑ i, (x i) ^ 2` for `R > 0`. -/
public noncomputable def radialCutoff {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) : ℝ :=
  unitBump (rSq x / R ^ 2)

/-- `radialCutoff R` is smooth on `ι → ℝ`. -/
public theorem contDiff_radialCutoff {ι : Type*} [Fintype ι] (R : ℝ) :
    ContDiff ℝ ∞ (radialCutoff (ι := ι) R) :=
  unitBump.contDiff.comp (contDiff_rSq.div_const (R ^ 2))

/-- `radialCutoff R` is everywhere nonnegative. -/
public theorem radialCutoff_nonneg {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) :
    0 ≤ radialCutoff R x := unitBump.nonneg

/-- `radialCutoff R` is everywhere bounded above by `1`. -/
public theorem radialCutoff_le_one {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) :
    radialCutoff R x ≤ 1 := unitBump.le_one

/-- `radialCutoff R` equals `1` on the closed Euclidean ball of radius `R`. -/
public theorem radialCutoff_eq_one {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {x : ι → ℝ} (hx : ∑ i, (x i) ^ 2 ≤ R ^ 2) : radialCutoff R x = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (rSq_nonneg x) (sq_nonneg R))]
  exact (div_le_one (sq_pos_of_pos hR)).mpr hx

/-- `radialCutoff R` vanishes outside the Euclidean ball of radius `√2 * R`. -/
public theorem radialCutoff_eq_zero {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {x : ι → ℝ} (hx : 2 * R ^ 2 ≤ ∑ i, (x i) ^ 2) : radialCutoff R x = 0 := by
  apply unitBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (rSq_nonneg x) (sq_nonneg R))]
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr hx

/-- `radialCutoff R` has compact support for every `R > 0`. -/
public theorem hasCompactSupport_radialCutoff {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff (ι := ι) R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ι → ℝ) (Real.sqrt 2 * R)) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have h2R : 2 * R ^ 2 ≤ rSq x := by
    have hsq : (Real.sqrt 2 * R) ^ 2 < ‖x‖ ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    have h2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    linarith [norm_sq_le_rSq x]
  exact hx (radialCutoff_eq_zero hR h2R)

private lemma vecFieldAct_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {ψ : ℝ → ℝ} {g : E → ℝ} {x : E}
    (hψ : DifferentiableAt ℝ ψ (g x)) (hg : DifferentiableAt ℝ g x) :
    vecFieldAct M (fun y ↦ ψ (g y)) x = deriv ψ (g x) * vecFieldAct M g x := by
  have hcomp : HasFDerivAt (fun y ↦ ψ (g y)) ((deriv ψ (g x)) • fderiv ℝ g x) x :=
    (hψ.hasDerivAt.hasFDerivAt.comp x hg.hasFDerivAt).congr_fderiv (by
      ext v; simp [mul_comm])
  rw [vecFieldAct_eq_fderiv M hcomp.differentiableAt, hcomp.fderiv,
    vecFieldAct_eq_fderiv M hg]
  simp [smul_eq_mul]

/-- Any vector field tangent to Euclidean spheres (`∑ i, x i * M x i = 0`) annihilates
`radialCutoff R` everywhere. -/
public theorem vecFieldAct_radialCutoff_eq_zero {ι : Type*} [Fintype ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    (R : ℝ) (x : ι → ℝ) : vecFieldAct M (radialCutoff R) x = 0 := by
  have h1 : vecFieldAct M (radialCutoff R) x =
      deriv unitBump (rSq x / R ^ 2) * vecFieldAct M (fun y ↦ rSq y / R ^ 2) x :=
    vecFieldAct_comp_real M
      (((unitBump.contDiff (n := 1)).differentiable one_ne_zero) _)
      (((contDiff_rSq.div_const (R ^ 2)).differentiable (by simp)) x)
  have hdiv : vecFieldAct M (fun y ↦ rSq y / R ^ 2) x = vecFieldAct M rSq x / R ^ 2 := by
    simp_rw [div_eq_mul_inv, mul_comm (rSq _)]
    rw [vecFieldAct_const_mul, mul_comm]
  rw [h1, hdiv, vecFieldAct_rSq, hM x, mul_zero, zero_div, mul_zero]

private lemma coordPartial_radialCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) (i : ι) (x : ι → ℝ) :
    coordPartial i (radialCutoff R) x =
      deriv unitBump (rSq x / R ^ 2) * (2 * x i / R ^ 2) := by
  change vecFieldAct (fun _ ↦ Pi.single i 1) (fun y ↦ (unitBump : ℝ → ℝ) (rSq y / R ^ 2)) x = _
  rw [vecFieldAct_comp_real _
    (((unitBump.contDiff (n := 1)).differentiable one_ne_zero) _)
    (((contDiff_rSq.div_const (R ^ 2)).differentiable (by simp)) x)]
  congr 1
  have hdiv : vecFieldAct (fun _ ↦ Pi.single i 1) (fun y ↦ rSq y / R ^ 2) x =
      coordPartial i rSq x / R ^ 2 := by
    simp_rw [div_eq_mul_inv, mul_comm (rSq _)]
    rw [vecFieldAct_const_mul]
    change (R ^ 2)⁻¹ * coordPartial i rSq x = _
    ring
  rw [hdiv, coordPartial_rSq]

private lemma contDiff_deriv_unitBump : ContDiff ℝ ∞ (deriv (unitBump : ℝ → ℝ)) :=
  (contDiff_infty_iff_deriv.mp unitBump.contDiff).2

private lemma contDiff_deriv2_unitBump :
    ContDiff ℝ ∞ (deriv (deriv (unitBump : ℝ → ℝ))) :=
  (contDiff_infty_iff_deriv.mp contDiff_deriv_unitBump).2

private lemma coordPartial_coordPartial_radialCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) (i : ι) (x : ι → ℝ) :
    coordPartial i (coordPartial i (radialCutoff R)) x =
      deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) * (2 * x i / R ^ 2) ^ 2 +
        deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 / R ^ 2) := by
  have hfun : coordPartial i (radialCutoff (ι := ι) R) =
      fun y ↦ deriv (unitBump : ℝ → ℝ) (rSq y / R ^ 2) * (2 * y i / R ^ 2) :=
    funext (coordPartial_radialCutoff R i)
  rw [hfun]
  have hd1 : DifferentiableAt ℝ (fun y : ι → ℝ ↦ deriv (unitBump : ℝ → ℝ) (rSq y / R ^ 2)) x :=
    ((contDiff_deriv_unitBump.comp (contDiff_rSq.div_const (R ^ 2))).differentiable (by simp)) x
  let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd2 : DifferentiableAt ℝ (fun y : ι → ℝ ↦ 2 * y i / R ^ 2) x :=
    (((contDiff_const.mul (pi.contDiff (n := 1))).div_const (R ^ 2)).differentiable one_ne_zero) x
  have hprod : coordPartial i
        (fun y ↦ deriv (unitBump : ℝ → ℝ) (rSq y / R ^ 2) * (2 * y i / R ^ 2)) x =
      coordPartial i (fun y ↦ deriv (unitBump : ℝ → ℝ) (rSq y / R ^ 2)) x * (2 * x i / R ^ 2) +
        deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * coordPartial i (fun y ↦ 2 * y i / R ^ 2) x := by
    change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
    exact vecFieldAct_mul _ hd1 hd2
  have hpart1 : coordPartial i (fun y ↦ deriv (unitBump : ℝ → ℝ) (rSq y / R ^ 2)) x =
      deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) * (2 * x i / R ^ 2) := by
    change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
    rw [vecFieldAct_comp_real _
      ((contDiff_deriv_unitBump.differentiable (by simp)) _)
      (((contDiff_rSq.div_const (R ^ 2)).differentiable (by simp)) x)]
    congr 1
    simp_rw [div_eq_mul_inv, mul_comm (rSq _)]
    rw [vecFieldAct_const_mul]
    change (R ^ 2)⁻¹ * coordPartial i rSq x = _
    rw [coordPartial_rSq]; ring
  have hpart2 : coordPartial i (fun y : ι → ℝ ↦ 2 * y i / R ^ 2) x = 2 / R ^ 2 := by
    have heq : (fun y : ι → ℝ ↦ 2 * y i / R ^ 2) = fun y ↦ (2 / R ^ 2) * y i := by
      ext y; ring
    rw [heq]
    change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
    rw [vecFieldAct_const_mul]
    change (2 / R ^ 2) * coordPartial i (fun y : ι → ℝ ↦ y i) x = _
    simp [coordPartial_eval]
  rw [hprod, hpart1, hpart2]; ring

private lemma deriv_unitBump_eq_zero_of_lt_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    deriv (unitBump : ℝ → ℝ) s = 0 := by
  have hev : (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    unitBump.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_unitBump_eq_zero_of_two_lt {s : ℝ} (h2 : 2 < s) :
    deriv (unitBump : ℝ → ℝ) s = 0 := by
  have hev : (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h2] with t ht
    apply unitBump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (zero_lt_two.trans ht)]
    exact ht.le
  rw [hev.deriv_eq, deriv_const]

private lemma deriv2_unitBump_eq_zero_of_lt_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    deriv (deriv (unitBump : ℝ → ℝ)) s = 0 := by
  have hev : deriv (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    have hball : s ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with t ht
    have hev1 : (unitBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      unitBump.eventuallyEq_one_of_mem_ball ht
    rw [hev1.deriv_eq, deriv_const]
  rw [hev.deriv_eq, deriv_const]

private lemma deriv2_unitBump_eq_zero_of_two_lt {s : ℝ} (h2 : 2 < s) :
    deriv (deriv (unitBump : ℝ → ℝ)) s = 0 := by
  have hev : deriv (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h2] with t ht
    exact deriv_unitBump_eq_zero_of_two_lt ht
  rw [hev.deriv_eq, deriv_const]

private lemma exists_unitBump_deriv_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
      |deriv (unitBump : ℝ → ℝ) s| ≤ M ∧ |deriv (deriv (unitBump : ℝ → ℝ)) s| ≤ M := by
  have hsupp1 : HasCompactSupport (deriv (unitBump : ℝ → ℝ)) := unitBump.hasCompactSupport.deriv
  have hsupp2 : HasCompactSupport (deriv (deriv (unitBump : ℝ → ℝ))) := hsupp1.deriv
  obtain ⟨M1, hM1⟩ := contDiff_deriv_unitBump.continuous.bounded_above_of_compact_support hsupp1
  obtain ⟨M2, hM2⟩ := contDiff_deriv2_unitBump.continuous.bounded_above_of_compact_support hsupp2
  refine ⟨max (max M1 M2) 0, le_max_right _ _, fun s ↦ ⟨?_, ?_⟩⟩
  · exact (hM1 s).trans ((le_max_left M1 M2).trans (le_max_left _ 0))
  · exact (hM2 s).trans ((le_max_right M1 M2).trans (le_max_left _ 0))

/-- First and second coordinate partials of `radialCutoff R` vanish strictly inside the Euclidean
ball of radius `R`. -/
public theorem coordPartial_radialCutoff_eq_zero_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 0 < R) (i : ι) {x : ι → ℝ} (hx : ∑ j, (x j) ^ 2 < R ^ 2) :
    coordPartial i (radialCutoff R) x = 0 ∧
      coordPartial i (coordPartial i (radialCutoff R)) x = 0 := by
  have hs0 : 0 ≤ rSq x / R ^ 2 := div_nonneg (rSq_nonneg x) (sq_nonneg R)
  have hs1 : rSq x / R ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr hx
  rw [coordPartial_radialCutoff, coordPartial_coordPartial_radialCutoff,
    deriv_unitBump_eq_zero_of_lt_one hs0 hs1, deriv2_unitBump_eq_zero_of_lt_one hs0 hs1]
  simp

/-- Uniform-in-`R` first- and second-order coordinate derivative bounds for `radialCutoff R`. -/
public theorem exists_radialCutoff_deriv_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (i : ι) (x : ι → ℝ),
      |coordPartial i (radialCutoff R) x| ≤ C / R ∧
      |x i * coordPartial i (radialCutoff R) x| ≤ C ∧
      |coordPartial i (coordPartial i (radialCutoff R)) x| ≤ C / R ^ 2 := by
  obtain ⟨M, hM_nn, hM⟩ := exists_unitBump_deriv_bounds
  refine ⟨10 * M, by positivity, fun {R} hR i x ↦ ?_⟩
  by_cases hgt : 2 * R ^ 2 < rSq x
  · have h2 : 2 < rSq x / R ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hR)).mpr hgt
    have hd1 : deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) = 0 :=
      deriv_unitBump_eq_zero_of_two_lt h2
    have hd2 : deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) = 0 :=
      deriv2_unitBump_eq_zero_of_two_lt h2
    rw [coordPartial_radialCutoff, coordPartial_coordPartial_radialCutoff, hd1, hd2]
    simp only [zero_mul, mul_zero, add_zero, abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · push Not at hgt
    have hxi2 : (x i) ^ 2 ≤ 2 * R ^ 2 := (sq_le_rSq x i).trans hgt
    have hxi : |x i| ≤ Real.sqrt 2 * R := by
      have hsq : |x i| ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]; exact hxi2
      nlinarith [abs_nonneg (x i), mul_nonneg (Real.sqrt_nonneg 2) hR.le]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    obtain ⟨hm1, hm2⟩ := hM (rSq x / R ^ 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [coordPartial_radialCutoff, abs_mul, abs_div, abs_mul,
        show |(2 : ℝ)| = 2 from abs_of_nonneg zero_le_two, abs_of_pos (sq_pos_of_pos hR)]
      have hfrac : 2 * |x i| / R ^ 2 ≤ 4 / R := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR) hR]
        have : |x i| ≤ 2 * R := hxi.trans (mul_le_mul_of_nonneg_right hsqrt2 hR.le)
        nlinarith [sq_pos_of_pos hR]
      calc |deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2)| * (2 * |x i| / R ^ 2)
          ≤ M * (4 / R) := mul_le_mul hm1 hfrac (by positivity) hM_nn
        _ ≤ 10 * M / R := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hR]; linarith
    · rw [coordPartial_radialCutoff]
      have heq : x i * (deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 * x i / R ^ 2)) =
          deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 * (x i) ^ 2 / R ^ 2) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (x i) ^ 2 / R ^ 2)]
      have hfrac : 2 * (x i) ^ 2 / R ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR)]; linarith
      calc |deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2)| * (2 * (x i) ^ 2 / R ^ 2)
          ≤ M * 4 := mul_le_mul hm1 hfrac (by positivity) hM_nn
        _ ≤ 10 * M := by linarith
    · rw [coordPartial_coordPartial_radialCutoff]
      have h1 : |deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) * (2 * x i / R ^ 2) ^ 2| ≤
          8 * M / R ^ 2 := by
        rw [abs_mul,
          show |(2 * x i / R ^ 2) ^ 2| = (2 * x i / R ^ 2) ^ 2 from abs_of_nonneg (sq_nonneg _)]
        have hsq : (2 * x i / R ^ 2) ^ 2 ≤ 8 / R ^ 2 := by
          have : (2 * x i / R ^ 2) ^ 2 = 4 * (x i) ^ 2 / R ^ 4 := by ring
          rw [this, div_le_div_iff₀ (pow_pos hR 4) (sq_pos_of_pos hR)]
          nlinarith [sq_pos_of_pos hR]
        calc |deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2)| * (2 * x i / R ^ 2) ^ 2
            ≤ M * (8 / R ^ 2) := mul_le_mul hm2 hsq (sq_nonneg _) hM_nn
          _ = 8 * M / R ^ 2 := by ring
      have h2 : |deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 / R ^ 2)| ≤ 2 * M / R ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
        calc |deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2)| * (2 / R ^ 2)
            ≤ M * (2 / R ^ 2) := mul_le_mul_of_nonneg_right hm1 (by positivity)
          _ = 2 * M / R ^ 2 := by ring
      calc |deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) * (2 * x i / R ^ 2) ^ 2 +
              deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 / R ^ 2)|
          ≤ |deriv (deriv (unitBump : ℝ → ℝ)) (rSq x / R ^ 2) * (2 * x i / R ^ 2) ^ 2| +
              |deriv (unitBump : ℝ → ℝ) (rSq x / R ^ 2) * (2 / R ^ 2)| := abs_add_le _ _
        _ ≤ 8 * M / R ^ 2 + 2 * M / R ^ 2 := add_le_add h1 h2
        _ = 10 * M / R ^ 2 := by ring

/-- Exact Leibniz commutator formula for `B.unscaledGeneratorAt t` applied to
`radialCutoff R * F` at an arbitrary time `t : ℝ`. -/
public theorem unscaledGeneratorAt_mul_radialCutoff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (t R : ℝ) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (x : ι → ℝ) :
    B.unscaledGeneratorAt t (fun y ↦ radialCutoff R y * F y) x =
      radialCutoff R x * B.unscaledGeneratorAt t F x +
      B.τExt t * coordPartial B.iPlus (radialCutoff R) x * F x +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus (radialCutoff R) x *
              coordPartial B.iMinus F x +
            coordPartial B.iMinus (coordPartial B.iMinus (radialCutoff R)) x * F x) -
          x B.iMinus * coordPartial B.iMinus (radialCutoff R) x * F x +
        ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus (radialCutoff R) x *
              coordPartial B.iPlus F x +
            coordPartial B.iPlus (coordPartial B.iPlus (radialCutoff R)) x * F x) -
          x B.iPlus * coordPartial B.iPlus (radialCutoff R) x * F x)) := by
  have hχ : ContDiff ℝ ∞ (radialCutoff (ι := ι) R) := contDiff_radialCutoff R
  have hskew : ∀ (M : (ι → ℝ) → (ι → ℝ)), (∀ y, ∑ i, y i * M y i = 0) →
      ∀ (G : (ι → ℝ) → ℝ), ContDiff ℝ ∞ G → ∀ y,
        vecFieldAct M (fun z ↦ radialCutoff R z * G z) y =
          radialCutoff R y * vecFieldAct M G y := fun M hM G hG y ↦ by
    rw [vecFieldAct_mul M ((hχ.differentiable (by simp)) y) ((hG.differentiable (by simp)) y),
      vecFieldAct_radialCutoff_eq_zero hM R y, zero_mul, zero_add]
  have hdrift : vecFieldAct (B.driftAt t) (fun y ↦ radialCutoff R y * F y) x =
      radialCutoff R x * vecFieldAct (B.driftAt t) F x +
        B.τExt t * coordPartial B.iPlus (radialCutoff R) x * F x := by
    have hd_prod : DifferentiableAt ℝ (fun y ↦ radialCutoff R y * F y) x :=
      ((hχ.mul hF).differentiable (by simp)) x
    have hdF : DifferentiableAt ℝ F x := (hF.differentiable (by simp)) x
    have hsplit : ∀ (G : (ι → ℝ) → ℝ), DifferentiableAt ℝ G x →
        vecFieldAct (B.driftAt t) G x =
          vecFieldAct B.A₀ G x + B.τExt t * coordPartial B.iPlus G x := fun G hG ↦ by
      rw [vecFieldAct_eq_fderiv _ hG, BoundaryLangevinDiffusion.driftAt_apply, map_add, map_smul,
        smul_eq_mul, ← vecFieldAct_eq_fderiv B.A₀ hG, coordPartial_apply, hG.lineDeriv_eq_fderiv]
    rw [hsplit _ hd_prod, hsplit _ hdF, hskew B.A₀ B.sum_mul_A₀_eq_zero F hF x]
    have hcp : coordPartial B.iPlus (fun y ↦ radialCutoff R y * F y) x =
        coordPartial B.iPlus (radialCutoff R) x * F x +
          radialCutoff R x * coordPartial B.iPlus F x := by
      change vecFieldAct (fun _ ↦ Pi.single B.iPlus 1) _ x = _
      exact vecFieldAct_mul _ ((hχ.differentiable (by simp)) x) hdF
    rw [hcp]; ring
  have hbulk : ∀ k : κ,
      vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ radialCutoff R y * F y)) x =
        radialCutoff R x * vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x := fun k ↦ by
    have h1 : vecFieldAct (B.X k) (fun y ↦ radialCutoff R y * F y) =
        fun y ↦ radialCutoff R y * vecFieldAct (B.X k) F y :=
      funext (hskew (B.X k) (B.sum_mul_X_eq_zero k) F hF)
    rw [h1]
    exact hskew (B.X k) (B.sum_mul_X_eq_zero k) _ (contDiff_vecFieldAct (B.contDiff_X k) hF) x
  have hou : ∀ (i : ι) (T : ℝ≥0),
      coordOrnsteinUhlenbeck i T (fun y ↦ radialCutoff R y * F y) x =
        radialCutoff R x * coordOrnsteinUhlenbeck i T F x +
          ((T : ℝ) * (2 * coordPartial i (radialCutoff R) x * coordPartial i F x +
              coordPartial i (coordPartial i (radialCutoff R)) x * F x) -
            x i * coordPartial i (radialCutoff R) x * F x) := fun i T ↦ by
    have h1 : coordPartial i (fun y ↦ radialCutoff R y * F y) =
        fun y ↦ coordPartial i (radialCutoff R) y * F y +
          radialCutoff R y * coordPartial i F y := funext fun y ↦ by
      change vecFieldAct (fun _ ↦ Pi.single i 1) _ y = _
      exact vecFieldAct_mul _ ((hχ.differentiable (by simp)) y) ((hF.differentiable (by simp)) y)
    have h2 : coordPartial i (coordPartial i (fun y ↦ radialCutoff R y * F y)) x =
        coordPartial i (coordPartial i (radialCutoff R)) x * F x +
          2 * coordPartial i (radialCutoff R) x * coordPartial i F x +
          radialCutoff R x * coordPartial i (coordPartial i F) x := by
      rw [h1]
      have hdA : DifferentiableAt ℝ (fun y ↦ coordPartial i (radialCutoff R) y * F y) x :=
        (((contDiff_coordPartial i hχ).mul hF).differentiable (by simp)) x
      have hdB : DifferentiableAt ℝ (fun y ↦ radialCutoff R y * coordPartial i F y) x :=
        ((hχ.mul (contDiff_coordPartial i hF)).differentiable (by simp)) x
      have hadd : coordPartial i (fun y ↦ coordPartial i (radialCutoff R) y * F y +
            radialCutoff R y * coordPartial i F y) x =
          coordPartial i (fun y ↦ coordPartial i (radialCutoff R) y * F y) x +
          coordPartial i (fun y ↦ radialCutoff R y * coordPartial i F y) x := by
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        exact vecFieldAct_add _ hdA hdB
      have hpA : coordPartial i (fun y ↦ coordPartial i (radialCutoff R) y * F y) x =
          coordPartial i (coordPartial i (radialCutoff R)) x * F x +
            coordPartial i (radialCutoff R) x * coordPartial i F x := by
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        exact vecFieldAct_mul _ (((contDiff_coordPartial i hχ).differentiable (by simp)) x)
          ((hF.differentiable (by simp)) x)
      have hpB : coordPartial i (fun y ↦ radialCutoff R y * coordPartial i F y) x =
          coordPartial i (radialCutoff R) x * coordPartial i F x +
            radialCutoff R x * coordPartial i (coordPartial i F) x := by
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        exact vecFieldAct_mul _ ((hχ.differentiable (by simp)) x)
          (((contDiff_coordPartial i hF).differentiable (by simp)) x)
      rw [hadd, hpA, hpB]; ring
    rw [coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply, h2, congrFun h1 x]
    ring
  rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply,
    BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdrift]
  simp_rw [hbulk, ← Finset.mul_sum, hou]
  ring

end RadialCutoffCore

section GeneratorAlgebra

/-- Action of a vector field preserves compact support. -/
public theorem hasCompactSupport_vecFieldAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {φ : E → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (vecFieldAct M φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hzero : vecFieldAct M φ x = 0 := by
    have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hdiff : DifferentiableAt ℝ φ x :=
      (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
    rw [vecFieldAct_eq_fderiv M hdiff, hfd]; simp
  exact hx hzero

/-- `B.unscaledGeneratorAt t` preserves compact support for every time `t : ℝ`. -/
public theorem hasCompactSupport_unscaledGeneratorAt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) {φ : (ι → ℝ) → ℝ}
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (B.unscaledGeneratorAt t φ) := by
  have h1 : HasCompactSupport (vecFieldAct (B.driftAt t) φ) :=
    hasCompactSupport_vecFieldAct _ hsupp
  have h2 : HasCompactSupport (fun x ↦ (B.γ / 2) *
      ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x) := by
    have hsum : HasCompactSupport (fun x ↦
        ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x) := by
      have heq : (fun x ↦ ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x) =
          ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) := by
        ext x; simp
      rw [heq]
      exact HasCompactSupport.finset_sum fun k _ ↦
        hasCompactSupport_vecFieldAct _ (hasCompactSupport_vecFieldAct _ hsupp)
    exact hsum.mul_left
  have hcp : ∀ (i : ι) {ψ : (ι → ℝ) → ℝ}, HasCompactSupport ψ →
      HasCompactSupport (coordPartial i ψ) := fun i {_} hψ ↦
    hasCompactSupport_vecFieldAct (fun _ ↦ Pi.single i 1) hψ
  have hou : ∀ (i : ι) (T : ℝ≥0), HasCompactSupport (coordOrnsteinUhlenbeck i T φ) := fun i T ↦ by
    have hA : HasCompactSupport (fun x ↦ (T : ℝ) * coordPartial i (coordPartial i φ) x) :=
      (hcp i (hcp i hsupp)).mul_left
    have hB : HasCompactSupport (fun x ↦ x i * coordPartial i φ x) :=
      (hcp i hsupp).mul_left
    exact hA.sub hB
  have h3 : HasCompactSupport (fun x ↦ (B.γTilde / 2) *
      (coordOrnsteinUhlenbeck B.iMinus B.TMinus φ x +
        coordOrnsteinUhlenbeck B.iPlus B.TPlus φ x)) :=
    ((hou B.iMinus B.TMinus).add (hou B.iPlus B.TPlus)).mul_left
  exact (h1.add h2).add h3

/-- Pointwise additivity of `B.unscaledGeneratorAt t` on smooth functions for every time `t : ℝ`. -/
public theorem unscaledGeneratorAt_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : ι → ℝ) :
    B.unscaledGeneratorAt t (fun y ↦ F y + G y) x =
      B.unscaledGeneratorAt t F x + B.unscaledGeneratorAt t G x := by
  have h1 : ∀ M : (ι → ℝ) → (ι → ℝ),
      vecFieldAct M (fun y ↦ F y + G y) x = vecFieldAct M F x + vecFieldAct M G x := fun M ↦
    vecFieldAct_add M ((hF.differentiable (by simp)) x) ((hG.differentiable (by simp)) x)
  have h2 : ∀ M : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ M →
      vecFieldAct M (vecFieldAct M (fun y ↦ F y + G y)) x =
        vecFieldAct M (vecFieldAct M F) x + vecFieldAct M (vecFieldAct M G) x := fun M hM ↦ by
    have hfun : vecFieldAct M (fun y ↦ F y + G y) =
        fun y ↦ vecFieldAct M F y + vecFieldAct M G y := funext fun y ↦
      vecFieldAct_add M ((hF.differentiable (by simp)) y) ((hG.differentiable (by simp)) y)
    rw [hfun]
    exact vecFieldAct_add M (((contDiff_vecFieldAct hM hF).differentiable (by simp)) x)
      (((contDiff_vecFieldAct hM hG).differentiable (by simp)) x)
  have hcp1 : ∀ i : ι, coordPartial i (fun y ↦ F y + G y) x =
      coordPartial i F x + coordPartial i G x := fun i ↦ h1 (fun _ ↦ Pi.single i 1)
  have hcp2 : ∀ i : ι, coordPartial i (coordPartial i (fun y ↦ F y + G y)) x =
      coordPartial i (coordPartial i F) x + coordPartial i (coordPartial i G) x := fun i ↦
    h2 (fun _ ↦ Pi.single i 1) contDiff_const
  simp only [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, coordOrnsteinUhlenbeck_apply,
    h1 (B.driftAt t), hcp1, hcp2]
  have hbulk : ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ F y + G y)) x =
      (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x) +
      (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) G) x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h2 (B.X k) (B.contDiff_X k)
  rw [hbulk]; ring

/-- Scalar homogeneity of `B.unscaledGeneratorAt t` for every time `t : ℝ`. -/
public theorem unscaledGeneratorAt_const_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (t c : ℝ) {F : (ι → ℝ) → ℝ}
    (x : ι → ℝ) :
    B.unscaledGeneratorAt t (fun y ↦ c * F y) x = c * B.unscaledGeneratorAt t F x := by
  have h1 : ∀ M : (ι → ℝ) → (ι → ℝ),
      vecFieldAct M (fun y ↦ c * F y) x = c * vecFieldAct M F x := fun M ↦
    vecFieldAct_const_mul M c F x
  have h2 : ∀ M : (ι → ℝ) → (ι → ℝ),
      vecFieldAct M (vecFieldAct M (fun y ↦ c * F y)) x =
        c * vecFieldAct M (vecFieldAct M F) x := fun M ↦ by
    have hfun : vecFieldAct M (fun y ↦ c * F y) = fun y ↦ c * vecFieldAct M F y :=
      funext (vecFieldAct_const_mul M c F)
    rw [hfun, vecFieldAct_const_mul]
  have hcp1 : ∀ i : ι, coordPartial i (fun y ↦ c * F y) x = c * coordPartial i F x :=
    fun i ↦ h1 (fun _ ↦ Pi.single i 1)
  have hcp2 : ∀ i : ι, coordPartial i (coordPartial i (fun y ↦ c * F y)) x =
      c * coordPartial i (coordPartial i F) x := fun i ↦ h2 (fun _ ↦ Pi.single i 1)
  simp only [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, coordOrnsteinUhlenbeck_apply,
    h1 (B.driftAt t), h2, hcp1, hcp2, ← Finset.mul_sum]
  ring

end GeneratorAlgebra

end PaperLib.Probability

namespace ProbabilityTheory

/-- Existence of a smooth compactly supported radial cutoff family `χ : ℝ → (ι → ℝ) → ℝ`
annihilated by every energy-conserving vector field (`B.A₀` and `B.X k`), with uniform derivative
bounds and an exact Leibniz identity under `B.unscaledGeneratorAt 0`. See
`PaperLib.Probability.radialCutoff` and `PaperLib.Probability.unscaledGeneratorAt_mul_radialCutoff`
for the standalone cutoff construction and arbitrary-time version. -/
public theorem BoundaryLangevinDiffusion.exists_radial_cutoff_family {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) :
    ∃ (χ : ℝ → (ι → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ R : ℝ, ContDiff ℝ ∞ (χ R)) ∧
      (∀ R x, 0 ≤ χ R x ∧ χ R x ≤ 1) ∧
      (∀ {R : ℝ}, 0 < R → HasCompactSupport (χ R)) ∧
      (∀ {R : ℝ}, 0 < R → ∀ x, ∑ i, (x i) ^ 2 ≤ R ^ 2 → χ R x = 1) ∧
      (∀ {R : ℝ}, 0 < R → ∀ x, 2 * R ^ 2 ≤ ∑ i, (x i) ^ 2 → χ R x = 0) ∧
      (∀ {R : ℝ}, 0 < R → ∀ (i : ι) (x : ι → ℝ),
        |coordPartial i (χ R) x| ≤ C / R ∧
        |x i * coordPartial i (χ R) x| ≤ C ∧
        |coordPartial i (coordPartial i (χ R)) x| ≤ C / R ^ 2) ∧
      (∀ {R : ℝ}, 0 < R → ∀ (i : ι) (x : ι → ℝ), ∑ j, (x j) ^ 2 < R ^ 2 →
        coordPartial i (χ R) x = 0 ∧ coordPartial i (coordPartial i (χ R)) x = 0) ∧
      (∀ (R : ℝ) (x : ι → ℝ), vecFieldAct B.A₀ (χ R) x = 0 ∧
        ∀ k : κ, vecFieldAct (B.X k) (χ R) x = 0) ∧
      (∀ (R : ℝ) {F : (ι → ℝ) → ℝ}, ContDiff ℝ ∞ F → ∀ x,
        B.unscaledGeneratorAt 0 (fun y ↦ χ R y * F y) x =
          χ R x * B.unscaledGeneratorAt 0 F x +
          B.τExt 0 * coordPartial B.iPlus (χ R) x * F x +
          (B.γTilde / 2) *
            ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus (χ R) x *
                  coordPartial B.iMinus F x +
                coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x * F x) -
              x B.iMinus * coordPartial B.iMinus (χ R) x * F x +
            ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus (χ R) x *
                  coordPartial B.iPlus F x +
                coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x * F x) -
              x B.iPlus * coordPartial B.iPlus (χ R) x * F x))) := by
  obtain ⟨C, hC_nn, hC⟩ := PaperLib.Probability.exists_radialCutoff_deriv_bounds (ι := ι)
  exact ⟨PaperLib.Probability.radialCutoff, C, hC_nn,
    PaperLib.Probability.contDiff_radialCutoff,
    fun R x ↦ ⟨PaperLib.Probability.radialCutoff_nonneg R x,
      PaperLib.Probability.radialCutoff_le_one R x⟩,
    fun hR ↦ PaperLib.Probability.hasCompactSupport_radialCutoff hR,
    fun hR _ hx ↦ PaperLib.Probability.radialCutoff_eq_one hR hx,
    fun hR _ hx ↦ PaperLib.Probability.radialCutoff_eq_zero hR hx,
    fun hR i x ↦ hC hR i x,
    fun hR i _ hx ↦ PaperLib.Probability.coordPartial_radialCutoff_eq_zero_of_lt hR i hx,
    fun R x ↦ ⟨PaperLib.Probability.vecFieldAct_radialCutoff_eq_zero B.sum_mul_A₀_eq_zero R x,
      fun k ↦ PaperLib.Probability.vecFieldAct_radialCutoff_eq_zero (B.sum_mul_X_eq_zero k) R x⟩,
    fun R {_} hF x ↦ PaperLib.Probability.unscaledGeneratorAt_mul_radialCutoff B 0 R hF x⟩

/-- `B.unscaledGeneratorAt 0` preserves compact support. See
`PaperLib.Probability.hasCompactSupport_unscaledGeneratorAt` for arbitrary time `t : ℝ`. -/
public theorem BoundaryLangevinDiffusion.hasCompactSupport_unscaledGeneratorAt {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) {φ : (ι → ℝ) → ℝ}
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (B.unscaledGeneratorAt 0 φ) :=
  PaperLib.Probability.hasCompactSupport_unscaledGeneratorAt B 0 hsupp

/-- Pointwise additivity of `B.unscaledGeneratorAt 0` on smooth functions. See
`PaperLib.Probability.unscaledGeneratorAt_add` for arbitrary time `t : ℝ`. -/
public theorem BoundaryLangevinDiffusion.unscaledGeneratorAt_add {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : ι → ℝ) :
    B.unscaledGeneratorAt 0 (fun y ↦ F y + G y) x =
      B.unscaledGeneratorAt 0 F x + B.unscaledGeneratorAt 0 G x :=
  PaperLib.Probability.unscaledGeneratorAt_add B 0 hF hG x

/-- Scalar homogeneity of `B.unscaledGeneratorAt 0`. See
`PaperLib.Probability.unscaledGeneratorAt_const_mul` for arbitrary time `t : ℝ`. -/
public theorem BoundaryLangevinDiffusion.unscaledGeneratorAt_const_mul {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (c : ℝ) {F : (ι → ℝ) → ℝ}
    (x : ι → ℝ) :
    B.unscaledGeneratorAt 0 (fun y ↦ c * F y) x = c * B.unscaledGeneratorAt 0 F x :=
  PaperLib.Probability.unscaledGeneratorAt_const_mul B 0 c x

end ProbabilityTheory
