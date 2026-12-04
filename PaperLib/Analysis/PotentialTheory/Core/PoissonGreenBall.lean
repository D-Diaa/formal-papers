module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.PDE.GreenFunction.BoundaryConcentration
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Poisson Kernel, Sharp Harnack Inequality, Kelvin Reflection, and Green Kernel on Euclidean Balls

This module develops the classical potential-theoretic kernels and estimates on arbitrary open
Euclidean balls `B(x₀, R) ⊆ ℝᵈ`, proved entirely under standard Lean axioms on top of the
unit-ball harmonic analysis API.

## Main declarations

* `PotentialTheory.euclideanPoissonKernel`: the Poisson kernel of `B(x₀, R)` in `ℝᵈ`, its scaling
  law to `TauCeti.ballPoissonKernel`, positivity, boundary vanishing, harmonicity, spherical
  normalization, and approximate-identity boundary concentration.
* `PotentialTheory.euclideanBallPoissonIntegral`,
  `PotentialTheory.euclideanBallDirichletSolution`,
  `PotentialTheory.poissonIntegral_solves_ballDirichlet`: the Poisson integral operator on
  `B(x₀, R)`, linearity, monotonicity, boundary limits, and existence and uniqueness of the
  Schwarz solution to the Dirichlet problem on `B(x₀, R)`.
* `PotentialTheory.harnack_inequality_positiveHarmonic`: the sharp Harnack inequality for
  nonnegative harmonic functions on `B(x₀, R)` without boundary continuity hypotheses.
* `PotentialTheory.liouville_of_harmonicOnNhd_boundedBelow`,
  `PotentialTheory.liouville_of_harmonicOnNhd_bounded`: Liouville's theorem for one-sided and
  two-sided bounded entire harmonic functions.
* `PotentialTheory.norm_fderiv_le_of_harmonicOnNhd_nonneg`,
  `PotentialTheory.norm_fderiv_le_of_harmonicOnNhd_bounded`: sharp Cauchy gradient estimates
  deduced from the Harnack inequality.
* `PotentialTheory.kelvinReflectBall`: Kelvin inversion across a sphere `S(x₀, R)` in a real
  inner product space, with involution, sphere fixed-point, and Apollonius distance identities.
* `PotentialTheory.euclideanBallGreenKernel`: the Dirichlet Green kernel of `B(x₀, R)` in all
  dimensions (the smooth logarithmic kernel for `d = 2` and the rescaled Newtonian
  method-of-images kernel for `d ≠ 2`), with symmetry, positivity, boundary vanishing,
  Kelvin-reflection representation, harmonicity off the pole, and outward normal derivative
  equal to the negative Poisson kernel.
-/

public section

noncomputable section

namespace PotentialTheory

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped RealInnerProductSpace Topology

/-! ### Helper scaling identities -/

private theorem rescale_mem_unitBall_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x : E} {R : ℝ} (hR : 0 < R) :
    R⁻¹ • (x - x₀) ∈ ball (0 : E) 1 ↔ x ∈ ball x₀ R := by
  rw [mem_ball_zero_iff, mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR, mul_one]

private theorem norm_rescale_eq_one_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ y : E} {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • (y - x₀)‖ = 1 ↔ y ∈ sphere x₀ R := by
  rw [mem_sphere, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    inv_mul_eq_one₀ hR.ne', eq_comm]

private theorem norm_rescale_le_one_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ y : E} {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • (y - x₀)‖ ≤ 1 ↔ y ∈ closedBall x₀ R := by
  rw [mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    inv_mul_le_iff₀ hR, mul_one]

private theorem rescale_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ x y : E} {R : ℝ} (hR : R ≠ 0) :
    R⁻¹ • (x - x₀) = R⁻¹ • (y - x₀) ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (fun v ↦ R • v) h
    simp only [smul_smul, mul_inv_cancel₀ hR, one_smul] at h'
    exact sub_left_inj.mp h'
  · rintro rfl; rfl

private theorem rescale_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ x y : E) (R : ℝ) :
    R⁻¹ • (x - x₀) - R⁻¹ • (y - x₀) = R⁻¹ • (x - y) := by
  rw [← smul_sub, sub_sub_sub_cancel_right]

private theorem rescale_sphere_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {R : ℝ} (hR : R ≠ 0) (θ : E) :
    R⁻¹ • (x₀ + R • θ - x₀) = θ := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR, one_smul]

private theorem sphere_point_mem_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 ≤ R) (θ : sphere (0 : E) 1) :
    x₀ + R • (θ : E) ∈ sphere x₀ R := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR, norm_eq_of_mem_sphere θ, mul_one]

private theorem ball_sub_radius_subset {E : Type*} [SeminormedAddCommGroup E]
    {x₀ x : E} {R : ℝ} : ball x (R - ‖x - x₀‖) ⊆ ball x₀ R := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz ⊢
  calc
    ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by abel_nf
    _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
    _ < (R - ‖x - x₀‖) + ‖x - x₀‖ := by linarith
    _ = R := sub_add_cancel _ _

private theorem volume_real_unitBall_fin_two :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem volume_real_unitBall_fin_three :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp [ENNReal.toReal_ofReal hpi]
  ring

private theorem reflection_poly_sub_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ x y : E) (R : ℝ) :
    ‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4 -
      R ^ 2 * ‖x - y‖ ^ 2 = (R ^ 2 - ‖x - x₀‖ ^ 2) * (R ^ 2 - ‖y - x₀‖ ^ 2) := by
  have hsub : x - y = (x - x₀) - (y - x₀) := by abel
  rw [hsub, norm_sub_sq_real (x - x₀) (y - x₀)]
  ring

private theorem reflection_poly_pos {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ x y : E} {R : ℝ} (h : ‖x - x₀‖ * ‖y - x₀‖ ≠ R ^ 2) :
    0 < ‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4 := by
  have hsq : 0 < (R ^ 2 - ‖x - x₀‖ * ‖y - x₀‖) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have hcs : ⟪x - x₀, y - x₀⟫_ℝ ≤ ‖x - x₀‖ * ‖y - x₀‖ := real_inner_le_norm _ _
  nlinarith [sq_nonneg R]

private theorem tendsto_rescale_nhdsWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ y₀ : E} {R : ℝ} (hR : 0 < R) :
    Tendsto (fun x : E ↦ R⁻¹ • (x - x₀)) (𝓝[ball x₀ R] y₀)
      (𝓝[ball (0 : E) 1] (R⁻¹ • (y₀ - x₀))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (by fun_prop : Continuous (fun x : E ↦ R⁻¹ • (x - x₀))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (rescale_mem_unitBall_iff hR).mpr hx

/-! ### Section 1: Euclidean Ball Poisson Kernel -/

/-- The Poisson kernel of the open Euclidean ball `B(x₀, R)` in `ℝᵈ`:
`P_{x₀, R}(x, y) = (R² - ‖x - x₀‖²) / (d ω_d R ‖x - y‖ᵈ)`, where `ω_d` is the Lebesgue volume
of the unit ball in `ℝᵈ`. -/
def euclideanPoissonKernel (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (R ^ 2 - ‖x - x₀‖ ^ 2) /
    ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R * ‖x - y‖ ^ d)

/-- Definitional formula for `euclideanPoissonKernel`. -/
theorem euclideanPoissonKernel_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanPoissonKernel d x₀ R x y =
      (R ^ 2 - ‖x - x₀‖ ^ 2) /
        ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R * ‖x - y‖ ^ d) := by
  rw [euclideanPoissonKernel]

/-- Scaling relation expressing `euclideanPoissonKernel` in terms of `TauCeti.ballPoissonKernel`
on the unit ball. -/
theorem euclideanPoissonKernel_eq_rpow_mul_ballPoissonKernel
    {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanPoissonKernel d x₀ R x y =
      R ^ (1 - (d : ℝ)) *
        TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) (R⁻¹ • (y - x₀)) := by
  rw [euclideanPoissonKernel_def, TauCeti.ballPoissonKernel_def, rescale_sub_eq, norm_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow, mul_pow, inv_pow, inv_pow,
    Real.rpow_sub hR, Real.rpow_one, Real.rpow_natCast]
  rcases eq_or_ne (‖x - y‖ ^ d) 0 with hxy | hxy
  · simp [hxy]
  · rcases eq_or_ne (d : ℝ) 0 with hd | hd
    · simp [hd]
    · have hω : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
        (TauCeti.volume_real_unitBall_pos d).ne'
      field_simp [hR.ne', pow_ne_zero d hR.ne', hxy, hd, hω]

/-- Natural-power scaling relation `R ^ (d - 1) * P_{x₀, R}(x, y) = P_{0, 1}(u, v)` for `1 ≤ d`. -/
theorem pow_mul_euclideanPoissonKernel_eq_ballPoissonKernel
    {d : ℕ} (hd : 1 ≤ d) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    R ^ (d - 1) * euclideanPoissonKernel d x₀ R x y =
      TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) (R⁻¹ • (y - x₀)) := by
  rw [euclideanPoissonKernel_eq_rpow_mul_ballPoissonKernel hR, ← mul_assoc,
    ← Real.rpow_natCast R (d - 1), ← Real.rpow_add hR,
    show ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) = 0 by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
    Real.rpow_zero, one_mul]

/-- The Euclidean ball Poisson kernel is strictly positive for `x ∈ B(x₀, R)` and `x ≠ y` in
every positive dimension `d ≥ 1`. -/
theorem euclideanPoissonKernel_pos {d : ℕ} (hd : 1 ≤ d) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) (hxy : x ≠ y) :
    0 < euclideanPoissonKernel d x₀ R x y := by
  rw [euclideanPoissonKernel_def]
  have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hnum : 0 < R ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hωpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.volume_real_unitBall_pos d
  have hdist : 0 < ‖x - y‖ ^ d := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) d
  exact div_pos hnum (by positivity)

/-- The Euclidean ball Poisson kernel is nonnegative on `closedBall x₀ R`. -/
theorem euclideanPoissonKernel_nonneg {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 ≤ R) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall x₀ R) :
    0 ≤ euclideanPoissonKernel d x₀ R x y := by
  rw [euclideanPoissonKernel_def]
  have hx' : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hnum : 0 ≤ R ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
  have hω : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (TauCeti.volume_real_unitBall_pos d).le
  exact div_nonneg hnum (by positivity)

/-- The Euclidean ball Poisson kernel vanishes whenever `‖x - x₀‖ = R`. -/
theorem euclideanPoissonKernel_eq_zero_of_norm_sub_eq {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ = R) :
    euclideanPoissonKernel d x₀ R x y = 0 := by
  rw [euclideanPoissonKernel_def, hx, sub_self, zero_div]

/-- Value of the Poisson kernel at the ball center `x = x₀` for a boundary point `y ∈ S(x₀, R)`. -/
theorem euclideanPoissonKernel_center {d : ℕ} (hd : 1 ≤ d) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    euclideanPoissonKernel d x₀ R x₀ y =
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ (d - 1))⁻¹ := by
  rw [euclideanPoissonKernel_def]
  have hy' : ‖x₀ - y‖ = R := by rw [norm_sub_rev]; simpa [mem_sphere, dist_eq_norm] using hy
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, hy']
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hωne : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (TauCeti.volume_real_unitBall_pos d).ne'
  have hpow : R * R ^ d = R ^ 2 * R ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ k => simp [pow_succ]; ring
  rw [mul_assoc ((d : ℝ) * _), hpow]
  field_simp [hR.ne', hdne, hωne, pow_ne_zero (d - 1) hR.ne']

/-- For every boundary point `y ∈ sphere x₀ R`, the Poisson kernel `x ↦ P_{x₀, R}(x, y)` is
harmonic on `ℝᵈ \ {y}`. -/
theorem harmonicOnNhd_euclideanPoissonKernel_left {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    HarmonicOnNhd (fun x ↦ euclideanPoissonKernel d x₀ R x y) ({y}ᶜ : Set _) := by
  have hfun : (fun x ↦ euclideanPoissonKernel d x₀ R x y) =
      R ^ (1 - (d : ℝ)) •
        fun x ↦ TauCeti.ballPoissonKernel d (-(R⁻¹ • x₀) + R⁻¹ • x) (R⁻¹ • (y - x₀)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [euclideanPoissonKernel_eq_rpow_mul_ballPoissonKernel hR, neg_add_eq_sub, ← smul_sub]
  rw [hfun]
  have hbase : HarmonicOnNhd (fun z ↦ TauCeti.ballPoissonKernel d z (R⁻¹ • (y - x₀)))
      ({R⁻¹ • (y - x₀)}ᶜ : Set _) :=
    TauCeti.harmonicOnNhd_ballPoissonKernel_left ((norm_rescale_eq_one_iff hR).mpr hy)
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -(R⁻¹ • x₀) + R⁻¹ • x) ⁻¹'
      ({R⁻¹ • (y - x₀)}ᶜ : Set _) = ({y}ᶜ : Set _) := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [neg_add_eq_sub, ← smul_sub, rescale_eq_iff hR.ne']
  have hcomp : HarmonicOnNhd
      (fun x ↦ TauCeti.ballPoissonKernel d (-(R⁻¹ • x₀) + R⁻¹ • x) (R⁻¹ • (y - x₀)))
      ({y}ᶜ : Set _) := by
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_const_add_smul_iff (-(R⁻¹ • x₀))
      (inv_ne_zero hR.ne')).mpr hbase
  exact hcomp.const_smul

/-- Spherical normalization of the Euclidean ball Poisson kernel: for `d ≥ 1`, `R > 0`, and
`x ∈ ball x₀ R`, the scaled spherical integral equals `1`. -/
theorem integral_euclideanPoissonKernel_sphere_eq_one {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    R ^ (d - 1) *
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        euclideanPoissonKernel d x₀ R x (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))
        ∂volume.toSphere = 1 := by
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [pow_mul_euclideanPoissonKernel_eq_ballPoissonKernel hd hR,
    rescale_sphere_point x₀ hR.ne']
  exact TauCeti.integral_ballPoissonKernel (by omega)
    (by simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx)

/-- Approximate-identity boundary concentration of the Euclidean ball Poisson kernel: the mass
outside a fixed `δ`-neighbourhood of `y₀ ∈ sphere x₀ R` vanishes as `x → y₀` inside `ball x₀ R`. -/
theorem tendsto_setIntegral_euclideanPoissonKernel_away {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ sphere x₀ R) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        R ^ (d - 1) *
          ∫ θ in {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
              δ ≤ dist (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) y₀},
            euclideanPoissonKernel d x₀ R x (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))
            ∂volume.toSphere)
      (𝓝[ball x₀ R] y₀) (𝓝 0) := by
  let z : EuclideanSpace ℝ (Fin d) := R⁻¹ • (y₀ - x₀)
  have hset : {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      δ ≤ dist (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) y₀} =
      {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        δ / R ≤ dist (θ : EuclideanSpace ℝ (Fin d)) z} := by
    ext θ
    simp only [mem_ofPred_eq, dist_eq_norm, z]
    have hdiff : x₀ + R • (θ : EuclideanSpace ℝ (Fin d)) - y₀ =
        R • ((θ : EuclideanSpace ℝ (Fin d)) - R⁻¹ • (y₀ - x₀)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR, mul_comm]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      R ^ (d - 1) *
        ∫ θ in {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            δ ≤ dist (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) y₀},
          euclideanPoissonKernel d x₀ R x (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))
          ∂volume.toSphere) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ θ in {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            δ / R ≤ dist (θ : EuclideanSpace ℝ (Fin d)) z},
          TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) (θ : EuclideanSpace ℝ (Fin d))
          ∂volume.toSphere := by
    funext x
    rw [hset, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun
      (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).measurableSet
      fun θ _ ↦ ?_
    rw [pow_mul_euclideanPoissonKernel_eq_ballPoissonKernel hd hR, rescale_sphere_point x₀ hR.ne']
  rw [hfun]
  exact (TauCeti.tendsto_setIntegral_ballPoissonKernel_away
    ((norm_rescale_eq_one_iff hR).mpr hy₀) (div_pos hδ hR)).comp (tendsto_rescale_nhdsWithin hR)

/-! ### Section 2: Euclidean Ball Poisson Integral & Schwarz Dirichlet Solution -/

/-- The Poisson integral of a boundary function `g` on the ball `B(x₀, R)` in `ℝᵈ`. -/
def euclideanBallPoissonIntegral (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R ^ (d - 1) *
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      euclideanPoissonKernel d x₀ R x (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) *
        g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere

/-- Definitional formula for `euclideanBallPoissonIntegral`. -/
theorem euclideanBallPoissonIntegral_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallPoissonIntegral d x₀ R g x =
      R ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          euclideanPoissonKernel d x₀ R x (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) *
            g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere := by
  rw [euclideanBallPoissonIntegral]

/-- Identification of `euclideanBallPoissonIntegral` with `TauCeti.ballPoissonIntegral` of the
rescaled boundary function `θ ↦ g (x₀ + R • θ)`. -/
theorem euclideanBallPoissonIntegral_eq_ballPoissonIntegral {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallPoissonIntegral d x₀ R g x =
      TauCeti.ballPoissonIntegral
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))))
        (R⁻¹ • (x - x₀)) := by
  rw [euclideanBallPoissonIntegral_def, TauCeti.ballPoissonIntegral_def,
    ← MeasureTheory.integral_const_mul]
  congr 1 with θ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [euclideanPoissonKernel_def, TauCeti.ballPoissonKernel_def]
  · rw [← mul_assoc, pow_mul_euclideanPoissonKernel_eq_ballPoissonKernel hd hR,
      rescale_sphere_point x₀ hR.ne']

/-- The Poisson integral `euclideanBallPoissonIntegral d x₀ R g` is harmonic off `sphere x₀ R`. -/
theorem harmonicOnNhd_euclideanBallPoissonIntegral {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    HarmonicOnNhd (euclideanBallPoissonIntegral d x₀ R g) (sphere x₀ R)ᶜ := by
  have hfun : euclideanBallPoissonIntegral d x₀ R g =
      fun x ↦ TauCeti.ballPoissonIntegral
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d))))
        (-(R⁻¹ • x₀) + R⁻¹ • x) := by
    funext x
    rw [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR, smul_sub, neg_add_eq_sub]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -(R⁻¹ • x₀) + R⁻¹ • x) ⁻¹'
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = (sphere x₀ R)ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_sphere_zero_iff_norm]
    rw [neg_add_eq_sub, ← smul_sub, norm_rescale_eq_one_iff hR]
  rw [hfun, ← hpre]
  exact (TauCeti.harmonicOnNhd_comp_const_add_smul_iff (-(R⁻¹ • x₀))
    (inv_ne_zero hR.ne')).mpr TauCeti.harmonicOnNhd_ballPoissonIntegral

/-- The Poisson integral of `0` vanishes identically. -/
@[simp]
theorem euclideanBallPoissonIntegral_zero (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallPoissonIntegral d x₀ R (fun _ ↦ 0) x = 0 := by
  simp [euclideanBallPoissonIntegral_def]

/-- Additivity of the Euclidean ball Poisson integral for integrable boundary data. -/
theorem euclideanBallPoissonIntegral_add {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g₁ (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g₂ (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) volume.toSphere)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallPoissonIntegral d x₀ R (g₁ + g₂) x =
      euclideanBallPoissonIntegral d x₀ R g₁ x + euclideanBallPoissonIntegral d x₀ R g₂ x := by
  simp only [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  exact TauCeti.ballPoissonIntegral_add hg₁ hg₂

/-- Scalar homogeneity of the Euclidean ball Poisson integral. -/
theorem euclideanBallPoissonIntegral_smul {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallPoissonIntegral d x₀ R (a • g) x =
      a * euclideanBallPoissonIntegral d x₀ R g x := by
  simp only [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  have hsmul : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (a • g) (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) =
      a • (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) := rfl
  rw [hsmul, TauCeti.ballPoissonIntegral_smul, smul_eq_mul]

/-- The Euclidean ball Poisson integral preserves constants on `ball x₀ R`. -/
theorem euclideanBallPoissonIntegral_const {d : ℕ} (hd : 1 ≤ d) {x₀ : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) (a : ℝ) :
    euclideanBallPoissonIntegral d x₀ R (fun _ ↦ a) x = a := by
  rw [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  exact TauCeti.ballPoissonIntegral_const (by omega)
    (by simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx) a

/-- Monotonicity of the Euclidean ball Poisson integral on `ball x₀ R`. -/
theorem euclideanBallPoissonIntegral_mono {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g₁ (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g₂ (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))) volume.toSphere)
    (hle : ∀ y ∈ sphere x₀ R, g₁ y ≤ g₂ y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    euclideanBallPoissonIntegral d x₀ R g₁ x ≤ euclideanBallPoissonIntegral d x₀ R g₂ x := by
  simp only [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  exact TauCeti.ballPoissonIntegral_mono hg₁ hg₂
    (fun θ ↦ hle _ (sphere_point_mem_sphere x₀ hR.le θ))
    (by simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx)

/-- Nonnegativity of the Euclidean ball Poisson integral for boundary data nonnegative on
`sphere x₀ R`. -/
theorem euclideanBallPoissonIntegral_nonneg {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ y ∈ sphere x₀ R, 0 ≤ g y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    0 ≤ euclideanBallPoissonIntegral d x₀ R g x := by
  rw [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  exact TauCeti.ballPoissonIntegral_nonneg
    (fun θ ↦ hg _ (sphere_point_mem_sphere x₀ hR.le θ))
    (by simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx)

/-- Boundary limit of `euclideanBallPoissonIntegral`: for continuous boundary data `g` on
`sphere x₀ R`, the Poisson integral converges to `g y₀` as `x → y₀` inside `ball x₀ R`. -/
theorem tendsto_euclideanBallPoissonIntegral {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (sphere x₀ R))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ sphere x₀ R) :
    Tendsto (euclideanBallPoissonIntegral d x₀ R g) (𝓝[ball x₀ R] y₀) (𝓝 (g y₀)) := by
  let g₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun θ ↦ g (x₀ + R • (θ : EuclideanSpace ℝ (Fin d)))
  have hg₁ : Continuous g₁ :=
    hg.comp_continuous (by fun_prop) (fun θ ↦ sphere_point_mem_sphere x₀ hR.le θ)
  let z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨R⁻¹ • (y₀ - x₀), by rw [mem_sphere_zero_iff_norm]; exact (norm_rescale_eq_one_iff hR).mpr hy₀⟩
  have hgz : g₁ z = g y₀ := by
    dsimp [g₁, z]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have hfun : euclideanBallPoissonIntegral d x₀ R g =
      fun x ↦ TauCeti.ballPoissonIntegral g₁ (R⁻¹ • (x - x₀)) := by
    funext x; exact euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR g x
  rw [hfun, ← hgz]
  exact (TauCeti.tendsto_ballPoissonIntegral hg₁ z).comp (tendsto_rescale_nhdsWithin hR)

/-- Poisson integral representation of a function harmonic on `ball x₀ R` and continuous on
`closedBall x₀ R`. -/
theorem eqOn_euclideanBallPoissonIntegral_of_harmonicOnNhd {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn u (closedBall x₀ R)) (hu : HarmonicOnNhd u (ball x₀ R)) :
    EqOn u (euclideanBallPoissonIntegral d x₀ R u) (ball x₀ R) := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u (x₀ + R • z)
  have hvc : ContinuousOn v (closedBall 0 1) :=
    hc.comp (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + R • z)).continuousOn
      fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR]
        have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
        nlinarith
  have heq := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hvc
    ((TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x₀ hR).mpr hu)
  intro x hx
  have hval := heq ((rescale_mem_unitBall_iff hR).mpr hx)
  rw [euclideanBallPoissonIntegral_eq_ballPoissonIntegral hR]
  have hvx : v (R⁻¹ • (x - x₀)) = u x := by
    dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  simpa only [v, hvx] using hval

/-- The Schwarz extension solving the Dirichlet problem on `ball x₀ R`: equal to the Poisson
integral on `ball x₀ R` and to the boundary datum `g` outside `ball x₀ R`. -/
def euclideanBallDirichletSolution (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (x ∈ ball x₀ R) (Classical.propDecidable _)
    (euclideanBallPoissonIntegral d x₀ R g x) (g x)

/-- Definitional formula for `euclideanBallDirichletSolution`. -/
theorem euclideanBallDirichletSolution_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBallDirichletSolution d x₀ R g x =
      @ite ℝ (x ∈ ball x₀ R) (Classical.propDecidable _)
        (euclideanBallPoissonIntegral d x₀ R g x) (g x) := by
  rw [euclideanBallDirichletSolution]

/-- On `ball x₀ R`, `euclideanBallDirichletSolution` agrees with the Poisson integral. -/
@[simp]
theorem euclideanBallDirichletSolution_of_mem_ball {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    euclideanBallDirichletSolution d x₀ R g x = euclideanBallPoissonIntegral d x₀ R g x := by
  classical
  rw [euclideanBallDirichletSolution_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On `sphere x₀ R`, `euclideanBallDirichletSolution` agrees with `g`. -/
theorem euclideanBallDirichletSolution_of_mem_sphere {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (g : EuclideanSpace ℝ (Fin d) → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ sphere x₀ R) :
    euclideanBallDirichletSolution d x₀ R g y = g y := by
  classical
  rw [euclideanBallDirichletSolution_def]
  refine ite_eq_right_iff.mpr fun hmem ↦ ?_
  have h1 : dist y x₀ < R := mem_ball.mp hmem
  rw [mem_sphere.mp hy] at h1
  exact False.elim (lt_irrefl R h1)

/-- Existence and uniqueness of the classical Schwarz solution to the Dirichlet problem on an
arbitrary Euclidean ball `ball x₀ R` (`d ≥ 1`, `R > 0`, `g` continuous on `sphere x₀ R`). -/
theorem poissonIntegral_solves_ballDirichlet {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (sphere x₀ R)) :
    let u := euclideanBallDirichletSolution d x₀ R g
    HarmonicOnNhd u (ball x₀ R) ∧ ContinuousOn u (closedBall x₀ R) ∧
      EqOn u g (sphere x₀ R) ∧ EqOn u (euclideanBallPoissonIntegral d x₀ R g) (ball x₀ R) ∧
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        HarmonicOnNhd v (ball x₀ R) → ContinuousOn v (closedBall x₀ R) →
        EqOn v g (sphere x₀ R) → EqOn v u (closedBall x₀ R) := by
  intro u
  have heq_ball : EqOn u (euclideanBallPoissonIntegral d x₀ R g) (ball x₀ R) :=
    fun _ hx ↦ euclideanBallDirichletSolution_of_mem_ball g hx
  have heq_sphere : EqOn u g (sphere x₀ R) :=
    fun _ hy ↦ euclideanBallDirichletSolution_of_mem_sphere g hy
  have hharm : HarmonicOnNhd u (ball x₀ R) := fun x hx ↦ by
    have hP := harmonicOnNhd_euclideanBallPoissonIntegral hR g x
      (by rw [mem_compl_iff, mem_sphere]; exact (mem_ball.mp hx).ne)
    exact (harmonicAt_congr_nhds
      (by filter_upwards [isOpen_ball.mem_nhds hx] with z hz; exact heq_ball hz)).mpr hP
  have hcont : ContinuousOn u (closedBall x₀ R) := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_closedBall.mp hx) with hxeq | hxlt
    · have hxs : x ∈ sphere x₀ R := mem_sphere.mpr hxeq
      have h1 : Tendsto u (𝓝[ball x₀ R] x) (𝓝 (u x)) := by
        rw [heq_sphere hxs]
        exact (tendsto_euclideanBallPoissonIntegral hR hg hxs).congr'
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (heq_ball hz).symm)
      have h2 : Tendsto u (𝓝[sphere x₀ R] x) (𝓝 (u x)) := by
        rw [heq_sphere hxs]
        exact (hg x hxs).tendsto.congr'
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (heq_sphere hz).symm)
      rw [ContinuousWithinAt, ← ball_union_sphere, nhdsWithin_union]; exact h1.sup h2
    · exact (hharm x (mem_ball.mpr hxlt)).1.continuousAt.continuousWithinAt
  refine ⟨hharm, hcont, heq_sphere, heq_ball, fun v hv_harm hv_cont hv_eq x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_closedBall.mp hx) with hxeq | hxlt
  · rw [hv_eq (mem_sphere.mpr hxeq), heq_sphere (mem_sphere.mpr hxeq)]
  · have hxb : x ∈ ball x₀ R := mem_ball.mpr hxlt
    rw [heq_ball hxb, eqOn_euclideanBallPoissonIntegral_of_harmonicOnNhd hd hR hv_cont hv_harm hxb,
      euclideanBallPoissonIntegral_def, euclideanBallPoissonIntegral_def]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [hv_eq (sphere_point_mem_sphere x₀ hR.le θ)]

/-! ### Section 3: Sharp Harnack Inequality, Liouville Theorem, & Cauchy Gradient Estimates -/

private theorem harnack_inequality_of_continuousOn {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn u (closedBall x₀ ρ)) (hu : HarmonicOnNhd u (ball x₀ ρ))
    (hnonneg : ∀ z ∈ closedBall x₀ ρ, 0 ≤ u z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ ρ) :
    (1 - ‖x - x₀‖ / ρ) / (1 + ‖x - x₀‖ / ρ) ^ (d - 1) * u x₀ ≤ u x ∧
      u x ≤ (1 + ‖x - x₀‖ / ρ) / (1 - ‖x - x₀‖ / ρ) ^ (d - 1) * u x₀ := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun θ ↦ u (x₀ + ρ • (θ : EuclideanSpace ℝ (Fin d)))
  have hg_int : Integrable g volume.toSphere := by
    have hg_cont : Continuous g := hc.comp_continuous (by fun_prop)
      (fun θ ↦ sphere_subset_closedBall (sphere_point_mem_sphere x₀ hρ.le θ))
    simpa only [integrableOn_univ] using hg_cont.continuousOn.integrableOn_compact isCompact_univ
  have hg_nn : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ g θ :=
    fun θ ↦ hnonneg _ (sphere_subset_closedBall (sphere_point_mem_sphere x₀ hρ.le θ))
  let w : EuclideanSpace ℝ (Fin d) := ρ⁻¹ • (x - x₀)
  have hw_norm : ‖w‖ = ‖x - x₀‖ / ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), div_eq_inv_mul]
  have hw_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hρ).mpr hx
  have hux : u x = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      TauCeti.ballPoissonKernel d w (θ : EuclideanSpace ℝ (Fin d)) * g θ ∂volume.toSphere := by
    rw [eqOn_euclideanBallPoissonIntegral_of_harmonicOnNhd hd hρ hc hu hx,
      euclideanBallPoissonIntegral_eq_ballPoissonIntegral hρ, TauCeti.ballPoissonIntegral_def]
  have hux₀ : u x₀ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      TauCeti.ballPoissonKernel d 0 (θ : EuclideanSpace ℝ (Fin d)) * g θ ∂volume.toSphere := by
    rw [eqOn_euclideanBallPoissonIntegral_of_harmonicOnNhd hd hρ hc hu (mem_ball_self hρ),
      euclideanBallPoissonIntegral_eq_ballPoissonIntegral hρ, TauCeti.ballPoissonIntegral_def,
      sub_self, smul_zero]
  have hw_int := TauCeti.integrable_ballPoissonKernel_mul (x := w) hg_int
  have h0_int := TauCeti.integrable_ballPoissonKernel_mul (x := 0) hg_int
  rw [hux, hux₀, ← hw_norm]
  refine ⟨?_, ?_⟩
  · rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono (h0_int.const_mul _) hw_int fun θ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (TauCeti.mul_ballPoissonKernel_zero_le_ballPoissonKernel hw_lt (norm_eq_of_mem_sphere θ))
      (hg_nn θ)
  · rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono hw_int (h0_int.const_mul _) fun θ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (TauCeti.ballPoissonKernel_le_mul_ballPoissonKernel_zero hw_lt (norm_eq_of_mem_sphere θ))
      (hg_nn θ)

private theorem harnack_factor_eq {d : ℕ} (hd : 1 ≤ d) {ρ s : ℝ} (hρ : 0 < ρ) :
    (1 + s / ρ) / (1 - s / ρ) ^ (d - 1) =
      ρ ^ ((d : ℝ) - 2) * (ρ + s) / (ρ - s) ^ (d - 1) := by
  have h1 : 1 + s / ρ = (ρ + s) / ρ := by field_simp [hρ.ne']
  have h2 : 1 - s / ρ = (ρ - s) / ρ := by field_simp [hρ.ne']
  have hexp : ρ ^ ((d : ℝ) - 2) = ρ ^ (d - 1) / ρ := by
    rw [show ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) - 1 by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
      Real.rpow_sub hρ, Real.rpow_natCast, Real.rpow_one]
  rw [h1, h2, div_pow, hexp]
  rcases eq_or_ne ((ρ - s) ^ (d - 1)) 0 with h0 | h0
  · simp [h0]
  · field_simp [hρ.ne', h0]

/-- **Sharp Harnack inequality** for nonnegative harmonic functions on an open Euclidean ball
`ball x₀ R` (`d ≥ 1`, `R > 0`), without any boundary continuity hypothesis. -/
theorem harnack_inequality_positiveHarmonic {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R))
    (hnonneg : ∀ z ∈ ball x₀ R, 0 ≤ u z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    R ^ ((d : ℝ) - 2) * (R - ‖x - x₀‖) / (R + ‖x - x₀‖) ^ (d - 1) * u x₀ ≤ u x ∧
      u x ≤ R ^ ((d : ℝ) - 2) * (R + ‖x - x₀‖) / (R - ‖x - x₀‖) ^ (d - 1) * u x₀ := by
  set r : ℝ := ‖x - x₀‖
  have hrR : r < R := by simpa [r, mem_ball, dist_eq_norm] using hx
  have hne : (𝓝[<] R).NeBot := nhdsLT_neBot R
  have hev : ∀ᶠ ρ in 𝓝[<] R,
      ρ ^ ((d : ℝ) - 2) * (ρ - r) / (ρ + r) ^ (d - 1) * u x₀ ≤ u x ∧
        u x ≤ ρ ^ ((d : ℝ) - 2) * (ρ + r) / (ρ - r) ^ (d - 1) * u x₀ := by
    filter_upwards [Ioo_mem_nhdsLT hrR] with ρ ⟨hrρ, hρR⟩
    have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hrρ
    have hsub : closedBall x₀ ρ ⊆ ball x₀ R := closedBall_subset_ball hρR
    have hρ_ineq := harnack_inequality_of_continuousOn hd hρ0
      (fun z hz ↦ (hu z (hsub hz)).1.continuousAt.continuousWithinAt)
      (fun z hz ↦ hu z (hsub (ball_subset_closedBall hz)))
      (fun z hz ↦ hnonneg z (hsub hz))
      (by simpa [mem_ball, dist_eq_norm] using hrρ)
    have hlo := harnack_factor_eq hd hρ0 (s := -r)
    have hhi := harnack_factor_eq hd hρ0 (s := r)
    simp only [neg_div, ← sub_eq_add_neg, sub_neg_eq_add] at hlo
    rwa [hlo, hhi] at hρ_ineq
  have hcont_lo : ContinuousAt
      (fun ρ : ℝ ↦ ρ ^ ((d : ℝ) - 2) * (ρ - r) / (ρ + r) ^ (d - 1) * u x₀) R :=
    ((((continuousAt_id.rpow_const (Or.inl hR.ne')).mul
      (continuousAt_id.sub continuousAt_const)).div
      ((continuousAt_id.add continuousAt_const).pow _)
      (pow_ne_zero _ (by dsimp; linarith [norm_nonneg (x - x₀)]))).mul continuousAt_const)
  have hcont_hi : ContinuousAt
      (fun ρ : ℝ ↦ ρ ^ ((d : ℝ) - 2) * (ρ + r) / (ρ - r) ^ (d - 1) * u x₀) R :=
    ((((continuousAt_id.rpow_const (Or.inl hR.ne')).mul
      (continuousAt_id.add continuousAt_const)).div
      ((continuousAt_id.sub continuousAt_const).pow _)
      (pow_ne_zero _ (by dsimp; linarith))).mul continuousAt_const)
  exact ⟨le_of_tendsto (hcont_lo.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h ↦ h.1),
    ge_of_tendsto (hcont_hi.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h ↦ h.2)⟩

/-- Natural-power form of the sharp Harnack inequality for `d ≥ 2`. -/
theorem harnack_inequality_positiveHarmonic_nat {d : ℕ} (hd : 2 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hnonneg : ∀ z ∈ ball x₀ R, 0 ≤ u z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    R ^ (d - 2) * (R - ‖x - x₀‖) / (R + ‖x - x₀‖) ^ (d - 1) * u x₀ ≤ u x ∧
      u x ≤ R ^ (d - 2) * (R + ‖x - x₀‖) / (R - ‖x - x₀‖) ^ (d - 1) * u x₀ := by
  have h := harnack_inequality_positiveHarmonic (by omega) hR hu hnonneg hx
  have hcast : R ^ ((d : ℝ) - 2) = R ^ (d - 2) := by
    rw [← Real.rpow_natCast R (d - 2), Nat.cast_sub hd, Nat.cast_ofNat]
  simpa only [hcast] using h

/-- **Liouville's theorem (bounded below)**: an entire harmonic function on `ℝᵈ` bounded below
is constant. -/
theorem liouville_of_harmonicOnNhd_boundedBelow {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {c : ℝ} (hc : ∀ x, c ≤ u x)
    (x y : EuclideanSpace ℝ (Fin d)) : u x = u y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact congrArg u (Subsingleton.elim x y)
  · suffices h0 : ∀ z : EuclideanSpace ℝ (Fin d), u z = u 0 by rw [h0 x, h0 y]
    intro z
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ u w - c
    have hv_harm : HarmonicOnNhd v Set.univ := fun w _ ↦ (hu w trivial).sub (harmonicAt_const c)
    have hv_nn : ∀ w, 0 ≤ v w := fun w ↦ sub_nonneg.mpr (hc w)
    have hdiv : Tendsto (fun R : ℝ ↦ ‖z‖ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hev : ∀ᶠ R : ℝ in atTop,
        (1 - ‖z‖ / R) / (1 + ‖z‖ / R) ^ (d - 1) * v 0 ≤ v z ∧
          v z ≤ (1 + ‖z‖ / R) / (1 - ‖z‖ / R) ^ (d - 1) * v 0 := by
      filter_upwards [eventually_gt_atTop (max ‖z‖ 0)] with R hR
      have hR0 : 0 < R := (le_max_right _ _).trans_lt hR
      have hzR : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
        simpa [mem_ball_zero_iff] using (le_max_left _ _).trans_lt hR
      have hh := harnack_inequality_positiveHarmonic (x₀ := 0) hd hR0
        (hv_harm.mono (subset_univ _)) (fun w _ ↦ hv_nn w) hzR
      have hlo := harnack_factor_eq hd hR0 (s := -‖z‖)
      have hhi := harnack_factor_eq hd hR0 (s := ‖z‖)
      simp only [neg_div, ← sub_eq_add_neg, sub_neg_eq_add] at hlo
      rw [sub_zero, ← hlo, ← hhi] at hh
      exact hh
    have h1 : Tendsto (fun R : ℝ ↦ (1 : ℝ) + ‖z‖ / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have h2 : Tendsto (fun R : ℝ ↦ (1 : ℝ) - ‖z‖ / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have hlim_lo : Tendsto (fun R : ℝ ↦ (1 - ‖z‖ / R) / (1 + ‖z‖ / R) ^ (d - 1) * v 0)
        atTop (𝓝 (v 0)) := by
      simpa using (h2.div (h1.pow (d - 1)) (by simp)).mul_const (v 0)
    have hlim_hi : Tendsto (fun R : ℝ ↦ (1 + ‖z‖ / R) / (1 - ‖z‖ / R) ^ (d - 1) * v 0)
        atTop (𝓝 (v 0)) := by
      simpa using (h1.div (h2.pow (d - 1)) (by simp)).mul_const (v 0)
    have hv_eq : v z = v 0 :=
      le_antisymm (ge_of_tendsto hlim_hi (hev.mono fun _ h ↦ h.2))
        (le_of_tendsto hlim_lo (hev.mono fun _ h ↦ h.1))
    linarith [show u z - c = u 0 - c from hv_eq]

/-- **Liouville's theorem (bounded above)**: an entire harmonic function on `ℝᵈ` bounded above
is constant. -/
theorem liouville_of_harmonicOnNhd_boundedAbove {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {c : ℝ} (hc : ∀ x, u x ≤ c)
    (x y : EuclideanSpace ℝ (Fin d)) : u x = u y := by
  have h := liouville_of_harmonicOnNhd_boundedBelow (fun w _ ↦ (hu w trivial).neg) (c := -c)
    (fun w ↦ neg_le_neg (hc w)) x y
  simp only [Pi.neg_apply, neg_inj] at h
  exact h

/-- **Liouville's theorem (bounded)**: a bounded entire harmonic function on `ℝᵈ` is constant. -/
theorem liouville_of_harmonicOnNhd_bounded {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) : u x = u y :=
  liouville_of_harmonicOnNhd_boundedBelow hu (c := -M) (fun w ↦ (abs_le.mp (hM w)).1) x y

private theorem hasDerivAt_harnack_factor {d : ℕ} (hd : 1 ≤ d) (R c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + c * t / R) / (1 - c * t / R) ^ (d - 1))
      (c * (d : ℝ) / R) 0 := by
  have hmul : HasDerivAt (fun t : ℝ ↦ c * t / R) (c / R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).div_const R
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + c * t / R) (c / R) 0 := hmul.const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - c * t / R) ^ (d - 1))
      (((d - 1 : ℕ) : ℝ) * (1 - c * 0 / R) ^ (d - 1 - 1) * (-(c / R))) 0 :=
    (hmul.const_sub 1).pow (d - 1)
  refine (h1.div h2 (by simp)).congr_deriv ?_
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  simp only [mul_zero, zero_div, add_zero, sub_zero, one_pow, mul_one, hd_cast]
  ring

/-- **Sharp Cauchy gradient estimate at the ball center** for nonnegative harmonic functions:
`‖∇u(x₀)‖ ≤ (d / R) u(x₀)`. -/
theorem norm_fderiv_center_le_of_harmonicOnNhd_nonneg {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R))
    (hnonneg : ∀ z ∈ ball x₀ R, 0 ≤ u z) :
    ‖fderiv ℝ u x₀‖ ≤ (d : ℝ) / R * u x₀ := by
  have hux₀_nn : 0 ≤ u x₀ := hnonneg x₀ (mem_ball_self hR)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : fderiv ℝ u x₀ = 0 := by ext v; simp [Subsingleton.elim v 0]
    simp [h0]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
      suffices he_bound : |fderiv ℝ u x₀ e| ≤ (d : ℝ) / R * u x₀ by
        have hv_eq : v = ‖v‖ • e := by
          dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
        conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hvpos,
          Real.norm_eq_abs]
        nlinarith
      have hdiff : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • e) := by
        simpa using ((hu x₀ (mem_ball_self hR)).1.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • e)) (fderiv ℝ u x₀ e) 0 := by
        have hray : HasDerivAt (fun t : ℝ ↦ x₀ + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀
        simpa [Function.comp_def] using hdiff.comp_hasDerivAt 0 hray
      have hlim_u : Tendsto (fun t : ℝ ↦ (u (x₀ + t • e) - u x₀) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ u x₀ e)) := by
        simpa [smul_eq_mul, div_eq_inv_mul, zero_smul, add_zero] using
          hcomp.tendsto_slope_zero_right
      have hlim_hi : Tendsto
          (fun t : ℝ ↦ ((1 + t / R) / (1 - t / R) ^ (d - 1) - 1) / t * u x₀)
          (𝓝[>] (0 : ℝ)) (𝓝 ((d : ℝ) / R * u x₀)) := by
        have hslope := (hasDerivAt_harnack_factor hd R 1).tendsto_slope_zero_right
        have h' : Tendsto (fun t : ℝ ↦ ((1 + t / R) / (1 - t / R) ^ (d - 1) - 1) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 ((d : ℝ) / R)) := by
          simpa [smul_eq_mul, div_eq_inv_mul] using hslope
        exact h'.mul_const (u x₀)
      have hlim_lo : Tendsto
          (fun t : ℝ ↦ ((1 - t / R) / (1 + t / R) ^ (d - 1) - 1) / t * u x₀)
          (𝓝[>] (0 : ℝ)) (𝓝 (-((d : ℝ) / R) * u x₀)) := by
        have hslope := (hasDerivAt_harnack_factor hd R (-1)).tendsto_slope_zero_right
        have h' : Tendsto (fun t : ℝ ↦ ((1 - t / R) / (1 + t / R) ^ (d - 1) - 1) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 (-((d : ℝ) / R))) := by
          simpa [smul_eq_mul, div_eq_inv_mul, neg_div, ← sub_eq_add_neg,
            sub_neg_eq_add] using hslope
        exact h'.mul_const (u x₀)
      have hev_ineq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ((1 - t / R) / (1 + t / R) ^ (d - 1) - 1) / t * u x₀ ≤
              (u (x₀ + t • e) - u x₀) / t ∧
            (u (x₀ + t • e) - u x₀) / t ≤
              ((1 + t / R) / (1 - t / R) ^ (d - 1) - 1) / t * u x₀ := by
        filter_upwards [Ioo_mem_nhdsGT hR] with t ⟨ht0, htR⟩
        have hnorm : ‖x₀ + t • e - x₀‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, he_norm, mul_one]
        have hh := harnack_inequality_positiveHarmonic hd hR hu hnonneg
          (by rw [mem_ball, dist_eq_norm, hnorm]; exact htR)
        have hlo := harnack_factor_eq hd hR (s := -t)
        have hhi := harnack_factor_eq hd hR (s := t)
        simp only [neg_div, ← sub_eq_add_neg, sub_neg_eq_add] at hlo
        rw [hnorm, ← hlo, ← hhi] at hh
        exact ⟨by rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht0]; linarith [hh.1],
          by rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht0]; linarith [hh.2]⟩
      have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      exact abs_le.mpr
        ⟨by linarith [le_of_tendsto_of_tendsto hlim_lo hlim_u (hev_ineq.mono fun _ h ↦ h.1)],
         le_of_tendsto_of_tendsto hlim_u hlim_hi (hev_ineq.mono fun _ h ↦ h.2)⟩

/-- **Sharp Cauchy gradient estimate** at any interior point `x ∈ ball x₀ R` for a nonnegative
harmonic function: `‖∇u(x)‖ ≤ (d / (R - ‖x - x₀‖)) u(x)`. -/
theorem norm_fderiv_le_of_harmonicOnNhd_nonneg {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R))
    (hnonneg : ∀ z ∈ ball x₀ R, 0 ≤ u z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    ‖fderiv ℝ u x‖ ≤ (d : ℝ) / (R - ‖x - x₀‖) * u x :=
  norm_fderiv_center_le_of_harmonicOnNhd_nonneg
    (sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hx))
    (fun _ hz ↦ hu _ (ball_sub_radius_subset hz))
    (fun _ hz ↦ hnonneg _ (ball_sub_radius_subset hz))

/-- **Sharp Cauchy gradient estimate at the ball center** for a bounded harmonic function:
if `|u| ≤ M` on `ball x₀ R`, then `‖∇u(x₀)‖ ≤ (d / R) M`. -/
theorem norm_fderiv_center_le_of_harmonicOnNhd_bounded {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R))
    {M : ℝ} (hM : ∀ z ∈ ball x₀ R, |u z| ≤ M) :
    ‖fderiv ℝ u x₀‖ ≤ (d : ℝ) / R * M := by
  have h1_harm : HarmonicOnNhd (fun z ↦ u z + M) (ball x₀ R) :=
    fun z hz ↦ (hu z hz).add (harmonicAt_const M)
  have h2_harm : HarmonicOnNhd (fun z ↦ M - u z) (ball x₀ R) :=
    fun z hz ↦ (harmonicAt_const M).sub (hu z hz)
  have hb1 := norm_fderiv_center_le_of_harmonicOnNhd_nonneg hR h1_harm
    (fun z hz ↦ by linarith [(abs_le.mp (hM z hz)).1])
  have hb2 := norm_fderiv_center_le_of_harmonicOnNhd_nonneg hR h2_harm
    (fun z hz ↦ by linarith [(abs_le.mp (hM z hz)).2])
  have hdiff : DifferentiableAt ℝ u x₀ :=
    (hu x₀ (mem_ball_self hR)).1.differentiableAt (by norm_num)
  rw [(hdiff.hasFDerivAt.add_const M).fderiv] at hb1
  rw [(hdiff.hasFDerivAt.const_sub M).fderiv, norm_neg] at hb2
  linarith

/-- **Sharp Cauchy gradient estimate** at any interior point `x ∈ ball x₀ R` for a bounded
harmonic function: if `|u| ≤ M` on `ball x₀ R`, then `‖∇u(x)‖ ≤ (d / (R - ‖x - x₀‖)) M`. -/
theorem norm_fderiv_le_of_harmonicOnNhd_bounded {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R))
    {M : ℝ} (hM : ∀ z ∈ ball x₀ R, |u z| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) :
    ‖fderiv ℝ u x‖ ≤ (d : ℝ) / (R - ‖x - x₀‖) * M :=
  norm_fderiv_center_le_of_harmonicOnNhd_bounded
    (sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hx))
    (fun _ hz ↦ hu _ (ball_sub_radius_subset hz))
    (fun _ hz ↦ hM _ (ball_sub_radius_subset hz))

/-! ### Section 4: Kelvin Reflection & Euclidean Ball Green Kernel -/

section KelvinReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Kelvin inversion (spherical reflection) of `x` across the sphere `sphere x₀ R`:
`x* = x₀ + (R² / ‖x - x₀‖²) (x - x₀)`. -/
def kelvinReflectBall (x₀ : E) (R : ℝ) (x : E) : E :=
  x₀ + (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)

/-- Definitional formula for `kelvinReflectBall`. -/
theorem kelvinReflectBall_def (x₀ : E) (R : ℝ) (x : E) :
    kelvinReflectBall x₀ R x = x₀ + (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
  rw [kelvinReflectBall]

/-- Displacement of the Kelvin reflection from the ball center `x₀`. -/
theorem kelvinReflectBall_sub_center (x₀ : E) (R : ℝ) (x : E) :
    kelvinReflectBall x₀ R x - x₀ = (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
  rw [kelvinReflectBall_def, add_sub_cancel_left]

/-- Radius of the Kelvin reflection: `‖x* - x₀‖ = R² / ‖x - x₀‖` for `x ≠ x₀`. -/
theorem norm_kelvinReflectBall_sub (x₀ : E) (R : ℝ) {x : E} (hx : x ≠ x₀) :
    ‖kelvinReflectBall x₀ R x - x₀‖ = R ^ 2 / ‖x - x₀‖ := by
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [kelvinReflectBall_sub_center, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg R) (sq_nonneg _))]
  field_simp [hpos.ne']

/-- Kelvin reflection fixes every point on the sphere `sphere x₀ R`. -/
theorem kelvinReflectBall_of_mem_sphere {x₀ : E} {R : ℝ} {x : E} (hx : x ∈ sphere x₀ R) :
    kelvinReflectBall x₀ R x = x := by
  have hnorm : ‖x - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx
  rw [kelvinReflectBall_def, hnorm]
  rcases eq_or_ne R 0 with rfl | hR
  · simp [sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
  · rw [div_self (pow_ne_zero 2 hR), one_smul, add_sub_cancel]

/-- Kelvin reflection is an involution on `E \ {x₀}` for `R ≠ 0`. -/
theorem kelvinReflectBall_involutive {x₀ : E} {R : ℝ} (hR : R ≠ 0) {x : E} (hx : x ≠ x₀) :
    kelvinReflectBall x₀ R (kelvinReflectBall x₀ R x) = x := by
  have hnorm_ne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [kelvinReflectBall_def, norm_kelvinReflectBall_sub x₀ R hx, kelvinReflectBall_sub_center,
    smul_smul]
  have hcoeff : R ^ 2 / (R ^ 2 / ‖x - x₀‖) ^ 2 * (R ^ 2 / ‖x - x₀‖ ^ 2) = 1 := by
    field_simp [hR, hnorm_ne]
  rw [hcoeff, one_smul, add_sub_cancel]

/-- Fundamental distance identity for Kelvin reflection:
`‖x - x₀‖² ‖y - x*‖² = ‖x - x₀‖² ‖y - x₀‖² - 2 R² ⟪x - x₀, y - x₀⟫ + R⁴` for `x ≠ x₀`. -/
theorem norm_mul_norm_sub_kelvinReflectBall_sq (x₀ : E) (R : ℝ) {x : E} (hx : x ≠ x₀) (y : E) :
    ‖x - x₀‖ ^ 2 * ‖y - kelvinReflectBall x₀ R x‖ ^ 2 =
      ‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4 := by
  have hnorm_ne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hdiff : y - kelvinReflectBall x₀ R x =
      (y - x₀) - (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
    rw [kelvinReflectBall_def]; abel
  rw [hdiff]
  generalize x - x₀ = u at hnorm_ne ⊢
  generalize y - x₀ = v
  rw [norm_sub_sq_real v ((R ^ 2 / ‖u‖ ^ 2) • u), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg R) (sq_nonneg _)), real_inner_smul_right,
    real_inner_comm v u]
  field_simp [hnorm_ne]

/-- Apollonius sphere identity: for `y ∈ sphere x₀ R` and `x ≠ x₀` with `0 ≤ R`,
`‖x - x₀‖ ‖y - x*‖ = R ‖y - x‖`. -/
theorem norm_mul_norm_sub_kelvinReflectBall_of_mem_sphere {x₀ : E} {R : ℝ} (hR : 0 ≤ R)
    {x : E} (hx : x ≠ x₀) {y : E} (hy : y ∈ sphere x₀ R) :
    ‖x - x₀‖ * ‖y - kelvinReflectBall x₀ R x‖ = R * ‖y - x‖ := by
  have hy' : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
  have hsq : (‖x - x₀‖ * ‖y - kelvinReflectBall x₀ R x‖) ^ 2 = (R * ‖y - x‖) ^ 2 := by
    rw [mul_pow, mul_pow, norm_mul_norm_sub_kelvinReflectBall_sq x₀ R hx y, norm_sub_rev y x, hy']
    have hpoly := reflection_poly_sub_norm_sub_sq x₀ x y R
    rw [hy', sub_self, mul_zero] at hpoly
    linarith
  have h1 : 0 ≤ ‖x - x₀‖ * ‖y - kelvinReflectBall x₀ R x‖ := by positivity
  have h2 : 0 ≤ R * ‖y - x‖ := by positivity
  nlinarith [sq_abs (‖x - x₀‖ * ‖y - kelvinReflectBall x₀ R x‖), sq_abs (R * ‖y - x‖)]

end KelvinReflection

/-- The Dirichlet Green kernel of the open Euclidean ball `B(x₀, R)` in `ℝᵈ`:
* for `d = 2`, the smooth logarithmic Green kernel
  `(4π)⁻¹ log ((‖x - x₀‖² ‖y - x₀‖² - 2 R² ⟪x - x₀, y - x₀⟫ + R⁴) / (R² ‖x - y‖²))`;
* for `d ≠ 2`, the rescaled unit-ball Green kernel
  `R^(2 - d) G_{0, 1}(R⁻¹ (x - x₀), R⁻¹ (y - x₀))`. -/
def euclideanBallGreenKernel (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if d = 2 then
    (4 * Real.pi)⁻¹ *
      Real.log
        ((‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4) /
          (R ^ 2 * ‖x - y‖ ^ 2))
  else
    R ^ (2 - (d : ℝ)) *
      TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (R⁻¹ • (y - x₀))

/-- Formula for the planar (`d = 2`) ball Green kernel. -/
theorem euclideanBallGreenKernel_two_def (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    euclideanBallGreenKernel 2 x₀ R x y =
      (4 * Real.pi)⁻¹ *
        Real.log
          ((‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4) /
            (R ^ 2 * ‖x - y‖ ^ 2)) := by
  simp [euclideanBallGreenKernel]

/-- Formula for `euclideanBallGreenKernel` in dimensions `d ≠ 2`. -/
theorem euclideanBallGreenKernel_of_ne_two {d : ℕ} (hd : d ≠ 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanBallGreenKernel d x₀ R x y =
      R ^ (2 - (d : ℝ)) *
        TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (R⁻¹ • (y - x₀)) := by
  simp [euclideanBallGreenKernel, hd]

/-- Symmetry of the Euclidean ball Green kernel in all dimensions `d`. -/
theorem euclideanBallGreenKernel_comm (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanBallGreenKernel d x₀ R x y = euclideanBallGreenKernel d x₀ R y x := by
  by_cases hd : d = 2
  · subst hd
    rw [euclideanBallGreenKernel_two_def, euclideanBallGreenKernel_two_def,
      real_inner_comm (x - x₀) (y - x₀), mul_comm (‖x - x₀‖ ^ 2), norm_sub_rev x y]
  · rw [euclideanBallGreenKernel_of_ne_two hd, euclideanBallGreenKernel_of_ne_two hd,
      TauCeti.ballGreenKernel_comm]

/-- Strict positivity of the Euclidean ball Green kernel on `ball x₀ R` off the diagonal. -/
theorem euclideanBallGreenKernel_pos {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) (hxy : x ≠ y) :
    0 < euclideanBallGreenKernel d x₀ R x y := by
  by_cases hd : d = 2
  · subst hd
    rw [euclideanBallGreenKernel_two_def]
    have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
    have hden : 0 < R ^ 2 * ‖x - y‖ ^ 2 := by
      have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      positivity
    have hdiff : 0 < (R ^ 2 - ‖x - x₀‖ ^ 2) * (R ^ 2 - ‖y - x₀‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg (x - x₀)]) (by nlinarith [norm_nonneg (y - x₀)])
    have hgt : R ^ 2 * ‖x - y‖ ^ 2 <
        ‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4 := by
      linarith [reflection_poly_sub_norm_sub_sq x₀ x y R]
    exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hden).mpr hgt))
  · rw [euclideanBallGreenKernel_of_ne_two hd]
    have hux : ‖R⁻¹ • (x - x₀)‖ < 1 := by
      simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx
    have huy : ‖R⁻¹ • (y - x₀)‖ < 1 := by
      simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hy
    have hne : R⁻¹ • (y - x₀) ≠ R⁻¹ • (x - x₀) :=
      fun heq ↦ hxy ((rescale_eq_iff hR.ne').mp heq).symm
    exact mul_pos (Real.rpow_pos_of_pos hR _) (TauCeti.ballGreenKernel_pos hd hux huy hne)

/-- Vanishing of `euclideanBallGreenKernel` when the second variable lies on `sphere x₀ R`. -/
theorem euclideanBallGreenKernel_eq_zero_of_mem_sphere_right {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    euclideanBallGreenKernel d x₀ R x y = 0 := by
  by_cases hd : d = 2
  · subst hd
    rw [euclideanBallGreenKernel_two_def]
    have hy' : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
    have hpoly : ‖x - x₀‖ ^ 2 * ‖y - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, y - x₀⟫_ℝ + R ^ 4 =
        R ^ 2 * ‖x - y‖ ^ 2 := by
      have h := reflection_poly_sub_norm_sub_sq x₀ x y R
      rw [hy', sub_self, mul_zero] at h
      rw [hy']; linarith
    rw [hpoly]
    rcases eq_or_ne (R ^ 2 * ‖x - y‖ ^ 2) 0 with h0 | h0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]
  · rw [euclideanBallGreenKernel_of_ne_two hd,
      TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right _ ((norm_rescale_eq_one_iff hR).mpr hy),
      mul_zero]

/-- Vanishing of `euclideanBallGreenKernel` when the first variable lies on `sphere x₀ R`. -/
theorem euclideanBallGreenKernel_eq_zero_of_mem_sphere_left {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ sphere x₀ R) (y : EuclideanSpace ℝ (Fin d)) :
    euclideanBallGreenKernel d x₀ R x y = 0 := by
  rw [euclideanBallGreenKernel_comm]
  exact euclideanBallGreenKernel_eq_zero_of_mem_sphere_right hR y hx

/-- Method-of-images Kelvin reflection formula for `euclideanBallGreenKernel` in dimensions `d ≠ 2`
for every pole `x ≠ x₀`. -/
theorem euclideanBallGreenKernel_eq_kelvinReflect {d : ℕ} (hd : d ≠ 2)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) (y : EuclideanSpace ℝ (Fin d)) :
    euclideanBallGreenKernel d x₀ R x y =
      TauCeti.newtonianKernel d (y - x) -
        TauCeti.newtonianKernel d
          ((‖x - x₀‖ / R) • (y - kelvinReflectBall x₀ R x)) := by
  rw [euclideanBallGreenKernel_of_ne_two hd, TauCeti.ballGreenKernel_def, mul_sub]
  have hu_ne : R⁻¹ • (x - x₀) ≠ 0 := smul_ne_zero (inv_ne_zero hR.ne') (sub_ne_zero.mpr hx)
  rw [TauCeti.ballGreenCorrector_eq_newtonianKernel hu_ne]
  have h1 : R ^ (2 - (d : ℝ)) *
      TauCeti.newtonianKernel d (R⁻¹ • (y - x₀) - R⁻¹ • (x - x₀)) =
      TauCeti.newtonianKernel d (y - x) := by
    have hsm := TauCeti.newtonianKernel_smul d R (R⁻¹ • (y - x₀) - R⁻¹ • (x - x₀))
    rw [Real.norm_eq_abs, abs_of_pos hR] at hsm
    rw [← hsm, rescale_sub_eq, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have h2 : R ^ (2 - (d : ℝ)) *
      TauCeti.newtonianKernel d
        (‖R⁻¹ • (x - x₀)‖ • (R⁻¹ • (y - x₀)) - ‖R⁻¹ • (x - x₀)‖⁻¹ • (R⁻¹ • (x - x₀))) =
      TauCeti.newtonianKernel d ((‖x - x₀‖ / R) • (y - kelvinReflectBall x₀ R x)) := by
    have hsm := TauCeti.newtonianKernel_smul d R
      (‖R⁻¹ • (x - x₀)‖ • (R⁻¹ • (y - x₀)) - ‖R⁻¹ • (x - x₀)‖⁻¹ • (R⁻¹ • (x - x₀)))
    rw [Real.norm_eq_abs, abs_of_pos hR] at hsm
    rw [← hsm]
    congr 1
    have hu_norm_ne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    have hnorm : ‖R⁻¹ • (x - x₀)‖ = ‖x - x₀‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
    have hvec : y - kelvinReflectBall x₀ R x =
        (y - x₀) - (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
      rw [kelvinReflectBall_def]; abel
    rw [hnorm, hvec]
    generalize x - x₀ = u at hu_norm_ne ⊢
    generalize y - x₀ = v
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hR.ne']
    · congr 1; field_simp [hR.ne', hu_norm_ne]
  rw [h1, h2]

/-- Method-of-images Kelvin reflection formula for the planar (`d = 2`) ball Green kernel for
every pole `x ≠ x₀`, `y ≠ x`, and `y ≠ x*`. -/
theorem euclideanBallGreenKernel_two_eq_kelvinReflect
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ x₀) (hxy : y ≠ x)
    (hyref : y ≠ kelvinReflectBall x₀ R x) :
    euclideanBallGreenKernel 2 x₀ R x y =
      -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖ -
        (-(2 * Real.pi)⁻¹ *
          Real.log ‖(‖x - x₀‖ / R) • (y - kelvinReflectBall x₀ R x)‖) := by
  rw [euclideanBallGreenKernel_two_def, ← norm_mul_norm_sub_kelvinReflectBall_sq x₀ R hx y,
    norm_sub_rev x y]
  have h1 : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h2 : 0 < ‖y - kelvinReflectBall x₀ R x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyref)
  have h3 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1 hR)]
  have hfrac : (‖x - x₀‖ ^ 2 * ‖y - kelvinReflectBall x₀ R x‖ ^ 2) / (R ^ 2 * ‖y - x‖ ^ 2) =
      (((‖x - x₀‖ / R) * ‖y - kelvinReflectBall x₀ R x‖) / ‖y - x‖) ^ 2 := by
    field_simp [hR.ne', h3.ne']
  rw [hfrac, Real.log_pow, Real.log_div (mul_pos (div_pos h1 hR) h2).ne' h3.ne']
  push_cast; ring

/-- Harmonicity of the Euclidean ball Green kernel `y ↦ G_{x₀, R}(x, y)` on `ball x₀ R \ {x}`
for every dimension `d` and every pole `x ∈ closedBall x₀ R`. -/
theorem harmonicOnNhd_euclideanBallGreenKernel {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall x₀ R) :
    HarmonicOnNhd (euclideanBallGreenKernel d x₀ R x) (ball x₀ R \ {x}) := by
  by_cases hd : d = 2
  · subst hd
    intro y ⟨hy_ball, hy_ne⟩
    have hyx : y ≠ x := hy_ne
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rcases eq_or_ne x x₀ with rfl | hx₀
    · have hharm : HarmonicAt
          (fun z : EuclideanSpace ℝ (Fin 2) ↦
            (2 * Real.pi)⁻¹ * Real.log R - (2 * Real.pi)⁻¹ * Real.log ‖z - x‖) y :=
        (harmonicAt_const _).sub
          ((TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two hfin hyx).const_smul
            (c := (2 * Real.pi)⁻¹))
      refine (harmonicAt_congr_nhds ?_).mpr hharm
      filter_upwards [isOpen_compl_singleton.mem_nhds hyx] with z hz
      rw [euclideanBallGreenKernel_two_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul,
        inner_zero_left, mul_zero, sub_zero, zero_add, norm_sub_rev x z]
      have hzpos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hfrac : R ^ 4 / (R ^ 2 * ‖z - x‖ ^ 2) = (R / ‖z - x‖) ^ 2 := by
        field_simp [hR.ne', hzpos.ne']
      rw [hfrac, Real.log_pow, Real.log_div hR.ne' hzpos.ne']
      push_cast; ring
    · have hyref : y ≠ kelvinReflectBall x₀ R x := by
        intro heq
        have hy_lt : ‖y - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hy_ball
        have hx_le : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
        have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
        have href_ge : R ≤ ‖kelvinReflectBall x₀ R x - x₀‖ := by
          rw [norm_kelvinReflectBall_sub x₀ R hx₀, le_div_iff₀ hpos]; nlinarith
        rw [← heq] at href_ge; linarith
      have h1 : HarmonicAt (fun z ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z - x‖) y :=
        (TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two hfin hyx).const_smul
          (c := -(2 * Real.pi)⁻¹)
      have h2 : HarmonicAt (fun z ↦ -(2 * Real.pi)⁻¹ *
          (Real.log (‖x - x₀‖ / R) + Real.log ‖z - kelvinReflectBall x₀ R x‖)) y :=
        ((harmonicAt_const _).add
          (TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two hfin hyref)).const_smul
          (c := -(2 * Real.pi)⁻¹)
      refine (harmonicAt_congr_nhds ?_).mpr (h1.sub h2)
      have hopen : IsOpen (({x}ᶜ ∩ {kelvinReflectBall x₀ R x}ᶜ) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
        isOpen_compl_singleton.inter isOpen_compl_singleton
      filter_upwards [hopen.mem_nhds ⟨hyx, hyref⟩] with z ⟨hzx, hzref⟩
      rw [euclideanBallGreenKernel_two_eq_kelvinReflect hR hx₀ hzx hzref]
      have hpos1 : 0 < ‖x - x₀‖ / R := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)) hR
      have hpos2 : 0 < ‖z - kelvinReflectBall x₀ R x‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hzref)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos1, Real.log_mul hpos1.ne' hpos2.ne']
      rfl
  · have hfun : euclideanBallGreenKernel d x₀ R x =
        R ^ (2 - (d : ℝ)) •
          fun y ↦ TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (-(R⁻¹ • x₀) + R⁻¹ • y) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [euclideanBallGreenKernel_of_ne_two hd]
      congr 2; rw [neg_add_eq_sub, ← smul_sub]
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -(R⁻¹ • x₀) + R⁻¹ • y) ⁻¹'
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {R⁻¹ • (x - x₀)}) = ball x₀ R \ {x} := by
      ext y
      simp only [mem_preimage, Set.mem_sdiff, mem_singleton_iff]
      rw [neg_add_eq_sub, ← smul_sub, rescale_mem_unitBall_iff hR, rescale_eq_iff hR.ne']
    rw [hfun]
    have hcomp : HarmonicOnNhd
        (fun y ↦ TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (-(R⁻¹ • x₀) + R⁻¹ • y))
        (ball x₀ R \ {x}) := by
      rw [← hpre]
      exact (TauCeti.harmonicOnNhd_comp_const_add_smul_iff (-(R⁻¹ • x₀))
        (inv_ne_zero hR.ne')).mpr
        (TauCeti.harmonicOnNhd_ballGreenKernel ((norm_rescale_le_one_iff hR).mpr hx))
    exact hcomp.const_smul

/-- Outward radial derivative of `euclideanBallGreenKernel` at the boundary sphere `sphere x₀ R`:
for every dimension `d`, `R > 0`, `x ∈ ball x₀ R`, and unit vector `θ`, the radial derivative at
`t = R` equals `-euclideanPoissonKernel d x₀ R x (x₀ + R • θ)`. -/
theorem hasDerivAt_euclideanBallGreenKernel_radial {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    HasDerivAt (fun t : ℝ ↦ euclideanBallGreenKernel d x₀ R x (x₀ + t • θ))
      (-euclideanPoissonKernel d x₀ R x (x₀ + R • θ)) R := by
  by_cases hd : d = 2
  · subst hd
    let a : ℝ := ‖x - x₀‖ ^ 2
    let b : ℝ := ⟪x - x₀, θ⟫_ℝ
    let P : ℝ → ℝ := fun t ↦ a * t ^ 2 - 2 * R ^ 2 * b * t + R ^ 4
    let Q : ℝ → ℝ := fun t ↦ R ^ 2 * (a - 2 * b * t + t ^ 2)
    have hnorm_y : ∀ t : ℝ, ‖x - (x₀ + t • θ)‖ ^ 2 = a - 2 * b * t + t ^ 2 := fun t ↦ by
      have hsub : x - (x₀ + t • θ) = (x - x₀) - t • θ := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs,
        real_inner_smul_right]; dsimp [a, b]; ring
    have hfun : (fun t : ℝ ↦ euclideanBallGreenKernel 2 x₀ R x (x₀ + t • θ)) =
        fun t : ℝ ↦ (4 * Real.pi)⁻¹ * Real.log (P t / Q t) := by
      funext t
      rw [euclideanBallGreenKernel_two_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hθ, mul_one, sq_abs, real_inner_smul_right, hnorm_y t]
      dsimp [P, Q, a, b]; ring_nf
    rw [hfun]
    have hP : HasDerivAt P (2 * a * R - 2 * R ^ 2 * b) R :=
      ((((hasDerivAt_pow 2 R).const_mul a).sub
        ((hasDerivAt_id R).const_mul (2 * R ^ 2 * b))).add_const (R ^ 4)).congr_deriv (by ring)
    have hQ : HasDerivAt Q (R ^ 2 * (-2 * b + 2 * R)) R :=
      ((((((hasDerivAt_id R).const_mul (2 * b)).const_sub a).add
        (hasDerivAt_pow 2 R)).const_mul (R ^ 2))).congr_deriv (by ring)
    have hdist_pos : 0 < ‖x - (x₀ + R • θ)‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      rw [heq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hθ, mul_one] at hx'
      exact lt_irrefl R hx'
    have hQR_eq : Q R = R ^ 2 * ‖x - (x₀ + R • θ)‖ ^ 2 := by dsimp [Q]; rw [hnorm_y R]
    have hPR_eq : P R = Q R := by dsimp [P, Q]; ring
    have hQR_pos : 0 < Q R := by rw [hQR_eq]; positivity
    have hdiv_ne : P R / Q R ≠ 0 := by rw [hPR_eq, div_self hQR_pos.ne']; exact one_ne_zero
    refine (((hP.div hQ hQR_pos.ne').log hdiv_ne).const_mul (4 * Real.pi)⁻¹).congr_deriv ?_
    rw [euclideanPoissonKernel_def, volume_real_unitBall_fin_two, Pi.div_apply, hPR_eq,
      div_self hQR_pos.ne', div_one, hQR_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdn : ‖x - (x₀ + R • θ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdist_pos.ne'
    dsimp [a]; field_simp [hR.ne', hpi, hdn]; ring
  · have hfun : (fun t : ℝ ↦ euclideanBallGreenKernel d x₀ R x (x₀ + t • θ)) =
        fun t : ℝ ↦ R ^ (2 - (d : ℝ)) *
          TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) ((t / R) • θ) := by
      funext t
      rw [euclideanBallGreenKernel_of_ne_two hd, add_sub_cancel_left, smul_smul, div_eq_inv_mul]
    rw [hfun]
    have hrad : HasDerivAt (fun s : ℝ ↦ TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (s • θ))
        (-TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) θ) (R / R) := by
      rw [div_self hR.ne']; exact TauCeti.hasDerivAt_ballGreenKernel_radial hd hθ
    have hlin : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ R :=
      ((hasDerivAt_id R).div_const R).congr_deriv (one_div R)
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) ((t / R) • θ))
        (-TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) θ * R⁻¹) R :=
      HasDerivAt.comp (h₂ := fun s : ℝ ↦ TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (s • θ))
        (h := fun t : ℝ ↦ t / R) R hrad hlin
    refine (hcomp.const_mul (R ^ (2 - (d : ℝ)))).congr_deriv ?_
    rw [euclideanPoissonKernel_eq_rpow_mul_ballPoissonKernel hR, rescale_sphere_point x₀ hR.ne']
    have hexp : R ^ (2 - (d : ℝ)) * R⁻¹ = R ^ (1 - (d : ℝ)) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hR]; congr 1; ring
    linear_combination -TauCeti.ballPoissonKernel d (R⁻¹ • (x - x₀)) θ * hexp

private theorem differentiableAt_euclideanBallGreenKernel_boundary {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) (hy : y ∈ sphere x₀ R) :
    DifferentiableAt ℝ (euclideanBallGreenKernel d x₀ R x) y := by
  have hyx : y ≠ x := fun heq ↦ by
    have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
    rw [heq] at hy'; linarith
  by_cases hd : d = 2
  · subst hd
    let fnum : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      ‖x - x₀‖ ^ 2 * ‖z - x₀‖ ^ 2 - 2 * R ^ 2 * ⟪x - x₀, z - x₀⟫_ℝ + R ^ 4
    let fden : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ R ^ 2 * ‖x - z‖ ^ 2
    have hfun : euclideanBallGreenKernel 2 x₀ R x =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (4 * Real.pi)⁻¹ * Real.log (fnum z * (fden z)⁻¹) := by
      funext z
      rw [euclideanBallGreenKernel_two_def, div_eq_mul_inv]
    rw [hfun]
    have hnum_diff : DifferentiableAt ℝ fnum y :=
      ((((((hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x₀)).differentiableAt.const_mul _).sub
        (((innerSL ℝ (x - x₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x₀)).differentiableAt.const_mul _)).add
        (differentiableAt_const _)))
    have hden_diff : DifferentiableAt ℝ fden y :=
      (((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)).differentiableAt).const_mul (R ^ 2)
    have hden_ne : fden y ≠ 0 := by
      have hxy : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx.symm)
      dsimp [fden]; positivity
    have hnum_pos : 0 < fnum y := by
      refine reflection_poly_pos ?_
      have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      have hy' : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
      rw [hy']; nlinarith
    have hq_diff : DifferentiableAt ℝ (fun z ↦ fnum z * (fden z)⁻¹) y :=
      hnum_diff.mul (hden_diff.inv hden_ne)
    exact (hq_diff.log (mul_ne_zero hnum_pos.ne' (inv_ne_zero hden_ne))).const_mul _
  · have hfun : euclideanBallGreenKernel d x₀ R x = fun z ↦
        R ^ (2 - (d : ℝ)) * TauCeti.ballGreenKernel d (R⁻¹ • (x - x₀)) (R⁻¹ • (z - x₀)) := by
      funext z; exact euclideanBallGreenKernel_of_ne_two hd x₀ R x z
    rw [hfun]
    have hpoly : 0 < ‖R⁻¹ • (x - x₀)‖ ^ 2 * ‖R⁻¹ • (y - x₀)‖ ^ 2 -
        2 * ⟪R⁻¹ • (x - x₀), R⁻¹ • (y - x₀)⟫_ℝ + 1 := by
      have hx1 : ‖R⁻¹ • (x - x₀)‖ < 1 := by
        simpa [mem_ball_zero_iff] using (rescale_mem_unitBall_iff hR).mpr hx
      have hy1 : ‖R⁻¹ • (y - x₀)‖ = 1 := (norm_rescale_eq_one_iff hR).mpr hy
      exact TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
        (by rw [hy1, mul_one]; exact hx1.ne)
    exact ((TauCeti.hasFDerivAt_ballGreenKernel hd
      (fun heq ↦ hyx ((rescale_eq_iff hR.ne').mp heq)) hpoly).differentiableAt.comp y
      (by fun_prop)).const_mul _

/-- Outward unit normal derivative of `euclideanBallGreenKernel` on `sphere x₀ R`:
`D_y G_{x₀, R}(x, y) (R⁻¹ (y - x₀)) = -P_{x₀, R}(x, y)` for every dimension `d`, `R > 0`,
`x ∈ ball x₀ R`, and `y ∈ sphere x₀ R`. -/
theorem fderiv_euclideanBallGreenKernel_normal {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ R) (hy : y ∈ sphere x₀ R) :
    fderiv ℝ (euclideanBallGreenKernel d x₀ R x) y (R⁻¹ • (y - x₀)) =
      -euclideanPoissonKernel d x₀ R x y := by
  let θ : EuclideanSpace ℝ (Fin d) := R⁻¹ • (y - x₀)
  have hθ : ‖θ‖ = 1 := (norm_rescale_eq_one_iff hR).mpr hy
  have hy_eq : x₀ + R • θ = y := by
    dsimp [θ]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have hdiff : HasFDerivAt (euclideanBallGreenKernel d x₀ R x)
      (fderiv ℝ (euclideanBallGreenKernel d x₀ R x) y) (x₀ + R • θ) := by
    rw [hy_eq]; exact (differentiableAt_euclideanBallGreenKernel_boundary hR hx hy).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ euclideanBallGreenKernel d x₀ R x (x₀ + t • θ))
      (fderiv ℝ (euclideanBallGreenKernel d x₀ R x) y θ) R := by
    simpa [Function.comp_def] using
      hdiff.comp_hasDerivAt R (by simpa using ((hasDerivAt_id R).smul_const θ).const_add x₀)
  have hrad := hasDerivAt_euclideanBallGreenKernel_radial hR hx hθ
  rw [hy_eq] at hrad
  exact hcomp.unique hrad

/-! ### Section 5: Concrete Non-Vacuity Witnesses in Dimensions 2 and 3 -/

/-- Non-vacuity witness in `ℝ²`: the Poisson kernel at the center of `B(0, R)` equals
`(2πR)⁻¹` for every boundary point `y ∈ S(0, R)`. -/
theorem euclideanPoissonKernel_two_center_witness {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ sphere 0 R) :
    euclideanPoissonKernel 2 0 R 0 y = (2 * Real.pi * R)⁻¹ := by
  rw [euclideanPoissonKernel_center (by omega) hR hy, volume_real_unitBall_fin_two]
  norm_num

/-- Non-vacuity witness in `ℝ³`: the Poisson kernel at the center of `B(0, R)` equals
`(4πR²)⁻¹` for every boundary point `y ∈ S(0, R)`. -/
theorem euclideanPoissonKernel_three_center_witness {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphere 0 R) :
    euclideanPoissonKernel 3 0 R 0 y = (4 * Real.pi * R ^ 2)⁻¹ := by
  rw [euclideanPoissonKernel_center (by omega) hR hy, volume_real_unitBall_fin_three]
  norm_num

/-- Non-vacuity witness in `ℝ²`: at `x = 0` and `y = (1/2, 0)` in the unit disk `B(0, 1)`, the
Green kernel equals `(2π)⁻¹ log 2 > 0`. -/
theorem euclideanBallGreenKernel_two_witness :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
    euclideanBallGreenKernel 2 0 1 0 y = (2 * Real.pi)⁻¹ * Real.log 2 ∧
      0 < euclideanBallGreenKernel 2 0 1 0 y := by
  intro y
  have hy_norm : ‖y‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two]
  have hval : euclideanBallGreenKernel 2 0 1 0 y = (2 * Real.pi)⁻¹ * Real.log 2 := by
    rw [euclideanBallGreenKernel_two_def]
    simp only [sub_zero, zero_sub, norm_zero, norm_neg, hy_norm, inner_zero_left]
    have h4 : ((0 : ℝ) ^ 2 * (1 / 2) ^ 2 - 2 * 1 ^ 2 * 0 + 1 ^ 4) / (1 ^ 2 * (1 / 2) ^ 2) =
        2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; ring
  exact ⟨hval, by rw [hval]; exact mul_pos (by positivity) (Real.log_pos (by norm_num))⟩

/-- Non-vacuity witness in `ℝ³`: at `x = 0` and `y = (1/2, 0, 0)` in the unit ball `B(0, 1)`, the
Green kernel equals `(4π)⁻¹ > 0`. -/
theorem euclideanBallGreenKernel_three_witness :
    let y : EuclideanSpace ℝ (Fin 3) := !₂[(1 / 2 : ℝ), 0, 0]
    euclideanBallGreenKernel 3 0 1 0 y = (4 * Real.pi)⁻¹ ∧
      0 < euclideanBallGreenKernel 3 0 1 0 y := by
  intro y
  have hy_norm : ‖y‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_three]
  have hval : euclideanBallGreenKernel 3 0 1 0 y = (4 * Real.pi)⁻¹ := by
    rw [euclideanBallGreenKernel_of_ne_two (by decide), Real.one_rpow, one_mul, inv_one,
      sub_zero, sub_zero, one_smul, one_smul, TauCeti.ballGreenKernel_def, sub_zero,
      TauCeti.newtonianKernel_three, TauCeti.ballGreenCorrector_zero_left,
      volume_real_unitBall_fin_three, hy_norm]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  exact ⟨hval, by rw [hval]; positivity⟩

/-- Non-vacuity witness in `ℝ³`: the Euclidean ball Poisson integral reproduces the nonconstant
harmonic coordinate function `x ↦ x 0` throughout `ball 0 1`. -/
theorem euclideanBallPoissonIntegral_linear_witness
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    euclideanBallPoissonIntegral 3 0 1 (fun z ↦ z 0) x = x 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hharm : HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) (ball 0 1) := by
    intro z _
    refine ⟨L.contDiff.contDiffAt, ?_⟩
    filter_upwards with w
    rw [TauCeti.laplacian_eq_traceL]
    have hfderiv : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) = fun _ ↦ L := by
      funext u; exact L.fderiv
    rw [hfderiv, fderiv_const_apply, map_zero]
    rfl
  exact (eqOn_euclideanBallPoissonIntegral_of_harmonicOnNhd (by omega) one_pos
    L.continuous.continuousOn hharm hx).symm

end PotentialTheory

end
