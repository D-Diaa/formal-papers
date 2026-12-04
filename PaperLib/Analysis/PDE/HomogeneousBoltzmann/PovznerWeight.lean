/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Truncated Convex Povzner Weights

Convex $C^1$ energy truncations $\psi_{p, A}(s)$ of the polynomial moment weight $(1 + s)^{p/2}$
($p > 2$, $A \ge 0$), energy-compensated and smoothly capped $C^1_b(\mathbb{R}^3)$ velocity test
functions, non-grazing midpoint convexity drop lower bounds, and post-collisional azimuthal energy
kinematics under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerTruncWeight`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerBoundedTest`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isBoundedC1Vel_povznerBoundedTest`: $C^1$ convex
  energy truncation $\psi_{p, A}$ and energy-compensated test function
  $\tilde{\varphi}_{p, A} \in C^1_b$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerCapTest`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isBoundedC1Vel_povznerCapTest`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerCapTest_bounds`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.tendsto_povznerCapTest_atTop`: smoothly capped
  lower-comparison test function in $C^1_b(\mathbb{R}^3)$ converging pointwise to `velPolyWeight p`.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerMidpointDrop`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerMidpointDrop_nonneg`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerDropGap`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerDropRatio`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerMidpointDrop_ge_cap`: non-grazing convex
  midpoint drop lower bound.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerAzimuthalDev`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.norm_sigmaPostVel_sq_eq_mean_add_dev`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.abs_povznerAzimuthalDev_bounds`: post-collisional
  azimuthal energy deviation and Cauchy--Schwarz / polar-angle bounds.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces
  of infinite range*, Arch. Ration. Mech. Anal. (1983), `doi:10.1007/bf00251722`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* A. Ya. Povzner, *On the Boltzmann equation in the kinetic theory of gases*, Mat. Sb. (1962).
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Arch. Ration. Mech. Anal. 143 (1998), 273–307, `doi:10.1007/s002050050106`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Truncated convex energy weights and $C^1_b(\mathbb{R}^3)$ test functions -/

private def povznerTruncSlope (p A s : ℝ) : ℝ :=
  (p / 2) * (min (1 + A) (1 + max 0 s)) ^ (p / 2 - 1)

private lemma min_one_add_pos {A s : ℝ} (hA : 0 ≤ A) :
    0 < min (1 + A) (1 + max 0 s) :=
  lt_min (by linarith) (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 s)))

private lemma one_le_min_one_add {A s : ℝ} (hA : 0 ≤ A) :
    1 ≤ min (1 + A) (1 + max 0 s) :=
  le_min (by linarith) (le_add_of_nonneg_right (le_max_left 0 s))

private lemma continuous_povznerTruncSlope {p A : ℝ} (hA : 0 ≤ A) :
    Continuous (povznerTruncSlope p A) := by
  unfold povznerTruncSlope
  exact continuous_const.mul (Continuous.rpow_const
    (continuous_const.min (continuous_const.add (continuous_const.max continuous_id)))
    fun s ↦ Or.inl (min_one_add_pos hA).ne')

private lemma monotone_povznerTruncSlope {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) :
    Monotone (povznerTruncSlope p A) := by
  intro s₁ s₂ hs
  unfold povznerTruncSlope
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow (min_one_add_pos hA).le ?_ (by linarith)
  exact min_le_min_left (1 + A) (by linarith [max_le_max_left (0 : ℝ) hs])

private lemma povznerTruncSlope_of_ge {p A s : ℝ} (hA : 0 ≤ A) (hs : A ≤ s) :
    povznerTruncSlope p A s = (p / 2) * (1 + A) ^ (p / 2 - 1) := by
  unfold povznerTruncSlope
  rw [max_eq_right (hA.trans hs), min_eq_left (by linarith)]

private lemma povznerTruncSlope_of_mem_Icc {p A s : ℝ} (hs0 : 0 ≤ s) (hsA : s ≤ A) :
    povznerTruncSlope p A s = (p / 2) * (1 + s) ^ (p / 2 - 1) := by
  unfold povznerTruncSlope
  rw [max_eq_right hs0, min_eq_right (by linarith)]

/-- Truncated $C^1$ convex energy weight
$\psi_{p, A}(s) = 1 + \int_0^s \frac{p}{2}\bigl(\min(1 + A,\, 1 + \max(0, u))\bigr)^{p/2 - 1}\,du$,
agreeing with $(1 + s)^{p/2}$ on $[0, A]$ and affine of slope $\frac{p}{2}(1 + A)^{p/2 - 1}$ on
$[A, \infty)$. -/
def povznerTruncWeight (p A s : ℝ) : ℝ :=
  1 + ∫ u in (0 : ℝ)..s, (p / 2) * (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1)

lemma povznerTruncWeight_def (p A s : ℝ) :
    povznerTruncWeight p A s =
      1 + ∫ u in (0 : ℝ)..s, (p / 2) * (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1) := by
  rw [povznerTruncWeight]

private lemma povznerTruncWeight_eq_slope_integral (p A s : ℝ) :
    povznerTruncWeight p A s = 1 + ∫ u in (0 : ℝ)..s, povznerTruncSlope p A u := by
  rw [povznerTruncWeight]
  rfl

@[simp]
lemma povznerTruncWeight_zero (p A : ℝ) : povznerTruncWeight p A 0 = 1 := by
  rw [povznerTruncWeight]
  simp

private lemma hasDerivAt_povznerTruncWeight {p A : ℝ} (hA : 0 ≤ A) (s : ℝ) :
    HasDerivAt (povznerTruncWeight p A) (povznerTruncSlope p A s) s := by
  have hcont := continuous_povznerTruncSlope (p := p) hA
  have hint := hcont.intervalIntegrable (μ := volume) 0 s
  have hmeas := hcont.stronglyMeasurableAtFilter volume (𝓝 s)
  have hb := (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt).const_add 1
  convert hb using 1
  ext x
  exact povznerTruncWeight_eq_slope_integral p A x

private lemma contDiff_povznerTruncWeight {p A : ℝ} (hA : 0 ≤ A) :
    ContDiff ℝ 1 (povznerTruncWeight p A) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_povznerTruncWeight hA s).differentiableAt,
    fun h ↦ by simp at h, contDiff_zero.mpr ?_⟩
  have h_eq : deriv (povznerTruncWeight p A) = povznerTruncSlope p A :=
    funext fun s ↦ (hasDerivAt_povznerTruncWeight hA s).deriv
  rw [h_eq]
  exact continuous_povznerTruncSlope hA

private lemma convexOn_povznerTruncWeight {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) :
    ConvexOn ℝ univ (povznerTruncWeight p A) := by
  have hdiff := contDiff_povznerTruncWeight (p := p) hA
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    (hdiff.differentiable one_ne_zero).differentiableOn ?_
  have h_eq : deriv (povznerTruncWeight p A) = povznerTruncSlope p A :=
    funext fun s ↦ (hasDerivAt_povznerTruncWeight hA s).deriv
  rw [h_eq]
  exact (monotone_povznerTruncSlope hp hA).monotoneOn _

/-- On $[0, A]$, the truncated energy weight $\psi_{p, A}(s)$ agrees exactly with
$(1 + s)^{p/2}$. -/
theorem povznerTruncWeight_eq_rpow {p A s : ℝ} (hA : 0 ≤ A) (hs0 : 0 ≤ s) (hsA : s ≤ A) :
    povznerTruncWeight p A s = (1 + s) ^ (p / 2) := by
  rw [povznerTruncWeight_eq_slope_integral]
  have h_congr : (∫ u in (0 : ℝ)..s, povznerTruncSlope p A u) =
      ∫ u in (0 : ℝ)..s, (p / 2) * (1 + u) ^ (p / 2 - 1) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs0] at hu
    exact povznerTruncSlope_of_mem_Icc hu.1 (hu.2.trans hsA)
  rw [h_congr]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x ↦ (1 + x) ^ (p / 2)) ((p / 2) * (1 + u) ^ (p / 2 - 1)) u := by
    intro u hu
    rw [uIcc_of_le hs0] at hu
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    convert HasDerivAt.rpow_const h1 (Or.inl (by linarith [hu.1])) using 1
    ring
  have hint : IntervalIntegrable (fun u ↦ (p / 2) * (1 + u) ^ (p / 2 - 1)) volume 0 s :=
    ((continuous_povznerTruncSlope (p := p) hA).intervalIntegrable (μ := volume) 0 s).congr
      fun u hu ↦ by
        rw [uIoc_of_le hs0] at hu
        exact povznerTruncSlope_of_mem_Icc hu.1.le (hu.2.trans hsA)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma povznerTruncWeight_eq_affine_of_ge {p A s : ℝ} (hA : 0 ≤ A) (hs : A ≤ s) :
    povznerTruncWeight p A s =
      (1 + A) ^ (p / 2) + (p / 2) * (1 + A) ^ (p / 2 - 1) * (s - A) := by
  have hcont := continuous_povznerTruncSlope (p := p) hA
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 A) (hcont.intervalIntegrable (μ := volume) A s)
  have h0A : 1 + (∫ u in (0 : ℝ)..A, povznerTruncSlope p A u) = (1 + A) ^ (p / 2) := by
    rw [← povznerTruncWeight_eq_slope_integral]
    exact povznerTruncWeight_eq_rpow hA hA le_rfl
  have hAs : (∫ u in A..s, povznerTruncSlope p A u) =
      (p / 2) * (1 + A) ^ (p / 2 - 1) * (s - A) := by
    have h_c : (∫ u in A..s, povznerTruncSlope p A u) =
        ∫ _ in A..s, (p / 2) * (1 + A) ^ (p / 2 - 1) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs] at hu
      exact povznerTruncSlope_of_ge hA hu.1
    rw [h_c, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [povznerTruncWeight_eq_slope_integral, ← h_split, ← add_assoc, h0A, hAs]

/-- Lower bound $1 + s \le \psi_{p, A}(s)$ for $p > 2$, $A \ge 0$, and $s \ge 0$. -/
theorem one_add_le_povznerTruncWeight {p A s : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    1 + s ≤ povznerTruncWeight p A s := by
  rw [povznerTruncWeight_eq_slope_integral]
  have h_ge : ∀ u ∈ Icc (0 : ℝ) s, 1 ≤ povznerTruncSlope p A u := by
    intro u _
    unfold povznerTruncSlope
    have _h1 : 1 ≤ p / 2 := by linarith
    have h2 : 1 ≤ (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1) :=
      Real.one_le_rpow (one_le_min_one_add hA) (by linarith)
    nlinarith
  have h_int : s = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by simp
  have h_le : (∫ _ in (0 : ℝ)..s, (1 : ℝ)) ≤ ∫ u in (0 : ℝ)..s, povznerTruncSlope p A u :=
    intervalIntegral.integral_mono_on hs (intervalIntegrable_const (μ := volume))
      ((continuous_povznerTruncSlope hA).intervalIntegrable (μ := volume) 0 s) h_ge
  linarith

/-- Linear tail lower bound $(1 + A)^{p/2 - 1}(1 + s) \le \psi_{p, A}(s)$ for $p > 2$ and
$s \ge A \ge 0$. -/
theorem rpow_mul_one_add_le_povznerTruncWeight {p A s : ℝ} (hp : 2 < p) (hA : 0 ≤ A)
    (hs : A ≤ s) :
    (1 + A) ^ (p / 2 - 1) * (1 + s) ≤ povznerTruncWeight p A s := by
  rw [povznerTruncWeight_eq_affine_of_ge hA hs]
  have h_pow : (1 + A) ^ (p / 2) = (1 + A) ^ (p / 2 - 1) * (1 + A) := by
    conv_lhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
    exact Real.rpow_add_one (by positivity) (p / 2 - 1)
  have h_pos : 0 ≤ (1 + A) ^ (p / 2 - 1) * (s - A) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sub_nonneg.mpr hs)
  have hk1 : 1 ≤ p / 2 := by linarith
  rw [h_pow]
  calc
    (1 + A) ^ (p / 2 - 1) * (1 + s)
        = (1 + A) ^ (p / 2 - 1) * (1 + A) + 1 * ((1 + A) ^ (p / 2 - 1) * (s - A)) := by ring
    _ ≤ (1 + A) ^ (p / 2 - 1) * (1 + A) + (p / 2) * ((1 + A) ^ (p / 2 - 1) * (s - A)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hk1 h_pos) _
    _ = (1 + A) ^ (p / 2 - 1) * (1 + A) + (p / 2) * (1 + A) ^ (p / 2 - 1) * (s - A) := by ring

/-- Upper bound $\psi_{p, A}(s) \le (1 + s)^{p/2}$ for $p > 2$, $A \ge 0$, and $s \ge 0$. -/
theorem povznerTruncWeight_le_rpow {p A s : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    povznerTruncWeight p A s ≤ (1 + s) ^ (p / 2) := by
  have h_eq : (1 + s) ^ (p / 2) = 1 + ∫ u in (0 : ℝ)..s, (p / 2) * (1 + u) ^ (p / 2 - 1) := by
    have h0 := povznerTruncWeight_eq_rpow (p := p) (A := s) hs hs le_rfl
    rw [povznerTruncWeight_eq_slope_integral] at h0
    rw [← h0]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs] at hu
    exact povznerTruncSlope_of_mem_Icc (p := p) hu.1 hu.2
  rw [povznerTruncWeight_eq_slope_integral, h_eq]
  refine add_le_add_right ?_ 1
  refine intervalIntegral.integral_mono_on hs
    ((continuous_povznerTruncSlope hA).intervalIntegrable (μ := volume) 0 s) ?_ fun u hu ↦ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    exact continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
      fun x hx ↦ Or.inl (by linarith [hx.1]))
  · unfold povznerTruncSlope
    rw [max_eq_right hu.1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min (by linarith) (by linarith [hu.1]))
        (min_le_right _ _) (by linarith)) (by positivity)

/-- Monotonicity of $\psi_{p, A}(s)$ in the truncation threshold $A$. -/
theorem povznerTruncWeight_mono_left {p A₁ A₂ s : ℝ} (hp : 2 < p) (hA₁ : 0 ≤ A₁)
    (hA : A₁ ≤ A₂) (hs : 0 ≤ s) :
    povznerTruncWeight p A₁ s ≤ povznerTruncWeight p A₂ s := by
  rw [povznerTruncWeight_eq_slope_integral, povznerTruncWeight_eq_slope_integral]
  refine add_le_add_right (intervalIntegral.integral_mono_on hs
    ((continuous_povznerTruncSlope hA₁).intervalIntegrable (μ := volume) 0 s)
    ((continuous_povznerTruncSlope (hA₁.trans hA)).intervalIntegrable (μ := volume) 0 s)
    fun u _ ↦ ?_) 1
  unfold povznerTruncSlope
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow (min_one_add_pos hA₁).le
    (min_le_min_right _ (by linarith)) (by linarith)

/-- Pointwise convergence $\psi_{p, n + 1}(s) \to (1 + s)^{p/2}$ as $n \to \infty$ for $s \ge 0$. -/
theorem tendsto_povznerTruncWeight_atTop {p s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ povznerTruncWeight p ((n : ℝ) + 1) s) atTop (𝓝 ((1 + s) ^ (p / 2))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs_le : s ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  exact (povznerTruncWeight_eq_rpow (by positivity) hs hs_le).symm

/-- Energy-compensated bounded $C^1_b(\mathbb{R}^3)$ test function
$\tilde{\varphi}_{p, A}(v) = \psi_{p, A}(\|v\|^2) - \frac{p}{2}(1 + A)^{p/2 - 1}\|v\|^2$, which is
constant outside the closed ball of radius $\sqrt{A}$. -/
def povznerBoundedTest (p A : ℝ) (v : VelSpace3) : ℝ :=
  povznerTruncWeight p A (‖v‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖v‖ ^ 2

lemma povznerBoundedTest_def (p A : ℝ) (v : VelSpace3) :
    povznerBoundedTest p A v =
      povznerTruncWeight p A (‖v‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖v‖ ^ 2 := by
  rw [povznerBoundedTest]

private lemma povznerBoundedTest_of_norm_sq_ge {p A : ℝ} (hA : 0 ≤ A) {v : VelSpace3}
    (hv : A ≤ ‖v‖ ^ 2) :
    povznerBoundedTest p A v =
      (1 + A) ^ (p / 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * A := by
  rw [povznerBoundedTest_def, povznerTruncWeight_eq_affine_of_ge hA hv]
  ring

/-- For every $p \in \mathbb{R}$ and $A \ge 0$, the energy-compensated truncated weight
`povznerBoundedTest p A` belongs to $C^1_b(\mathbb{R}^3)$. -/
theorem isBoundedC1Vel_povznerBoundedTest {p A : ℝ} (hA : 0 ≤ A) :
    IsBoundedC1Vel (povznerBoundedTest p A) := by
  set β : ℝ := (p / 2) * (1 + A) ^ (p / 2 - 1)
  set c_inf : ℝ := (1 + A) ^ (p / 2) - β * A
  let χ : VelSpace3 → ℝ := fun v ↦ povznerBoundedTest p A v - c_inf
  have hχ_smooth : ContDiff ℝ 1 χ := by
    unfold χ povznerBoundedTest
    exact (((contDiff_povznerTruncWeight hA).comp (contDiff_norm_sq ℝ)).sub
      (contDiff_const.mul (contDiff_norm_sq ℝ))).sub contDiff_const
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : VelSpace3) (Real.sqrt A)) fun v hv ↦ ?_
    rw [Function.mem_support] at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h_gt
    push Not at h_gt
    have hsq : A ≤ ‖v‖ ^ 2 := by
      calc A = (Real.sqrt A) ^ 2 := (Real.sq_sqrt hA).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg A) h_gt.le 2
    exact hv (sub_eq_zero.mpr (povznerBoundedTest_of_norm_sq_ge hA hsq))
  obtain ⟨h_cd, ⟨M, _, hM⟩, ⟨L, hL0, hL⟩⟩ :=
    isBoundedC1Vel_of_contDiff_hasCompactSupport hχ_smooth hχ_supp
  have h_eq : povznerBoundedTest p A = fun v ↦ χ v + c_inf := by
    ext v; simp [χ]
  rw [h_eq, isBoundedC1Vel_iff]
  refine ⟨h_cd.add contDiff_const, ⟨M + |c_inf|, by positivity, fun v ↦ ?_⟩,
    ⟨L, hL0, fun v ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hM v) le_rfl)
  · have hfderiv : fderiv ℝ (fun w ↦ χ w + c_inf) v = fderiv ℝ χ v :=
      ((h_cd.differentiable one_ne_zero v).hasFDerivAt.add_const c_inf).fderiv
    rw [hfderiv]
    exact hL v

/-! ### 2. Smoothly capped $C^1_b(\mathbb{R}^3)$ lower-comparison weight -/

private def povznerCapSlope (p A s : ℝ) : ℝ :=
  (p / 2) * (1 + max 0 s) ^ (p / 2 - 1) * max 0 (min 1 (A - s))

private lemma continuous_povznerCapSlope (p A : ℝ) : Continuous (povznerCapSlope p A) := by
  unfold povznerCapSlope
  refine (continuous_const.mul (Continuous.rpow_const
    (continuous_const.add (continuous_const.max continuous_id)) fun s ↦ Or.inl ?_)).mul
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
  exact (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 s))).ne'

private def povznerCapWeight (p A s : ℝ) : ℝ :=
  1 + ∫ u in (0 : ℝ)..s, povznerCapSlope p A u

/-- Smoothly capped $C^1_b(\mathbb{R}^3)$ moment test function
$\chi_{p, A}(v) = 1 + \int_0^{\|v\|^2} \frac{p}{2}(1 + \max(0, u))^{p/2 - 1}
\max(0, \min(1, A - u))\,du$. -/
def povznerCapTest (p A : ℝ) (v : VelSpace3) : ℝ :=
  1 + ∫ u in (0 : ℝ)..(‖v‖ ^ 2),
    (p / 2) * (1 + max 0 u) ^ (p / 2 - 1) * max 0 (min 1 (A - u))

private lemma povznerCapTest_eq_capWeight (p A : ℝ) (v : VelSpace3) :
    povznerCapTest p A v = povznerCapWeight p A (‖v‖ ^ 2) := by
  rw [povznerCapTest]
  rfl

/-- For every $p \in \mathbb{R}$ and $A \ge 0$, `povznerCapTest p A` belongs to
$C^1_b(\mathbb{R}^3)$. -/
theorem isBoundedC1Vel_povznerCapTest {p A : ℝ} (hA : 0 ≤ A) :
    IsBoundedC1Vel (povznerCapTest p A) := by
  have hcont := continuous_povznerCapSlope p A
  have hderiv : ∀ s, HasDerivAt (povznerCapWeight p A) (povznerCapSlope p A s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt).const_add 1
  have hcd_w : ContDiff ℝ 1 (povznerCapWeight p A) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hderiv s).differentiableAt, fun h ↦ by simp at h, contDiff_zero.mpr ?_⟩
    have h_eq : deriv (povznerCapWeight p A) = povznerCapSlope p A :=
      funext fun s ↦ (hderiv s).deriv
    rw [h_eq]
    exact hcont
  set c_inf : ℝ := povznerCapWeight p A A
  let χ : VelSpace3 → ℝ := fun v ↦ povznerCapTest p A v - c_inf
  have hχ_cd : ContDiff ℝ 1 χ := by
    have h_eq : χ = fun v ↦ povznerCapWeight p A (‖v‖ ^ 2) - c_inf :=
      funext fun v ↦ by dsimp [χ]; rw [povznerCapTest_eq_capWeight]
    rw [h_eq]
    exact (hcd_w.comp (contDiff_norm_sq ℝ)).sub contDiff_const
  have h_const : ∀ s ≥ A, povznerCapWeight p A s = c_inf := by
    intro s hs
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 A) (hcont.intervalIntegrable (μ := volume) A s)
    have h_zero : (∫ u in A..s, povznerCapSlope p A u) = 0 := by
      rw [intervalIntegral.integral_of_le hs]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      unfold povznerCapSlope
      have hmin : min 1 (A - u) ≤ 0 := (min_le_right 1 (A - u)).trans (by linarith [hu.1])
      rw [max_eq_left hmin, mul_zero]
    dsimp only [povznerCapWeight, c_inf]
    rw [← h_adj, h_zero, add_zero]
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : VelSpace3) (Real.sqrt A)) fun v hv ↦ ?_
    rw [Function.mem_support] at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h_gt
    push Not at h_gt
    have hsq : A ≤ ‖v‖ ^ 2 := by
      calc A = (Real.sqrt A) ^ 2 := (Real.sq_sqrt hA).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg A) h_gt.le 2
    apply hv
    dsimp [χ]
    rw [povznerCapTest_eq_capWeight, h_const (‖v‖ ^ 2) hsq, sub_self]
  obtain ⟨h_cd, ⟨M, _, hM⟩, ⟨L, hL0, hL⟩⟩ :=
    isBoundedC1Vel_of_contDiff_hasCompactSupport hχ_cd hχ_supp
  have h_eq : povznerCapTest p A = fun v ↦ χ v + c_inf := by ext v; simp [χ]
  rw [h_eq, isBoundedC1Vel_iff]
  refine ⟨h_cd.add contDiff_const, ⟨M + |c_inf|, by positivity, fun v ↦ ?_⟩,
    ⟨L, hL0, fun v ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hM v) le_rfl)
  · have hf : fderiv ℝ (fun w ↦ χ w + c_inf) v = fderiv ℝ χ v :=
      ((h_cd.differentiable one_ne_zero v).hasFDerivAt.add_const c_inf).fderiv
    rw [hf]; exact hL v

private lemma povznerCapWeight_bounds {p A s : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    0 ≤ povznerCapWeight p A s ∧
      povznerCapWeight p A s ≤ min ((1 + s) ^ (p / 2)) ((1 + A) ^ (p / 2)) := by
  have hcont := continuous_povznerCapSlope p A
  have h_nn_slope : ∀ u, 0 ≤ povznerCapSlope p A u := fun u ↦ by
    unfold povznerCapSlope
    have h1 : 0 < 1 + max 0 u :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 u))
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1.le _)) (le_max_left _ _)
  have h_nn : 0 ≤ povznerCapWeight p A s := by
    rw [povznerCapWeight]
    have hi : 0 ≤ ∫ u in (0 : ℝ)..s, povznerCapSlope p A u :=
      intervalIntegral.integral_nonneg hs fun u _ ↦ h_nn_slope u
    linarith
  have h_le_trunc : povznerCapWeight p A s ≤ povznerTruncWeight p A (min s A) := by
    have hmin0 : 0 ≤ min s A := le_min hs hA
    have h_split : (∫ u in (0 : ℝ)..s, povznerCapSlope p A u) =
        ∫ u in (0 : ℝ)..(min s A), povznerCapSlope p A u := by
      rcases le_total s A with hsA | hAs
      · rw [min_eq_left hsA]
      · rw [min_eq_right hAs,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := volume) 0 A)
            (hcont.intervalIntegrable (μ := volume) A s)]
        have hz : (∫ u in A..s, povznerCapSlope p A u) = 0 := by
          rw [intervalIntegral.integral_of_le hAs]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
          unfold povznerCapSlope
          rw [max_eq_left ((min_le_right 1 (A - u)).trans (by linarith [hu.1])), mul_zero]
        rw [hz, add_zero]
    rw [povznerCapWeight, h_split, povznerTruncWeight_eq_slope_integral]
    refine add_le_add_right (intervalIntegral.integral_mono_on hmin0
      (hcont.intervalIntegrable (μ := volume) 0 (min s A))
      ((continuous_povznerTruncSlope hA).intervalIntegrable (μ := volume) 0 (min s A))
      fun u hu ↦ ?_) 1
    dsimp only [povznerCapSlope, povznerTruncSlope]
    have hmax_u : max 0 u = u := max_eq_right hu.1
    have hmin_u : min (1 + A) (1 + u) = 1 + u :=
      min_eq_right (by linarith [hu.2.trans (min_le_right s A)])
    rw [hmax_u, hmin_u]
    have hcap1 : max 0 (min 1 (A - u)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact mul_le_of_le_one_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hu.1]) _)) hcap1
  rw [povznerTruncWeight_eq_rpow hA (le_min hs hA) (min_le_right s A)] at h_le_trunc
  refine ⟨h_nn, le_min ?_ ?_⟩
  · exact h_le_trunc.trans (Real.rpow_le_rpow (by positivity)
      (by linarith [min_le_left s A]) (by positivity))
  · exact h_le_trunc.trans (Real.rpow_le_rpow (by positivity)
      (by linarith [min_le_right s A]) (by positivity))

private lemma povznerCapWeight_eq_rpow_of_le_sub_one {p A s : ℝ} (hs0 : 0 ≤ s)
    (hsA : s + 1 ≤ A) :
    povznerCapWeight p A s = (1 + s) ^ (p / 2) := by
  have hA : 0 ≤ A := by linarith
  rw [povznerCapWeight, ← povznerTruncWeight_eq_rpow hA hs0 (by linarith),
    povznerTruncWeight_eq_slope_integral]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hs0] at hu
  dsimp only [povznerCapSlope, povznerTruncSlope]
  have hmax_u : max 0 u = u := max_eq_right hu.1
  have hmin_A : min (1 + A) (1 + u) = 1 + u := min_eq_right (by linarith [hu.2])
  have hmin_1 : min 1 (A - u) = 1 := min_eq_left (by linarith [hu.2])
  rw [hmax_u, hmin_A, hmin_1, max_eq_right zero_le_one, mul_one]

/-- Pointwise bounds $0 \le \chi_{p, A}(v) \le \min(w_p(v), (1 + A)^{p/2})$ for $p > 2$ and
$A \ge 0$. -/
theorem povznerCapTest_bounds {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (v : VelSpace3) :
    0 ≤ povznerCapTest p A v ∧
      povznerCapTest p A v ≤ min (velPolyWeight p v) ((1 + A) ^ (p / 2)) := by
  rw [povznerCapTest_eq_capWeight, velPolyWeight_def]
  exact povznerCapWeight_bounds hp hA (sq_nonneg ‖v‖)

/-- Pointwise convergence $\chi_{p, n + 1}(v) \to w_p(v)$ as $n \to \infty$. -/
theorem tendsto_povznerCapTest_atTop (p : ℝ) (v : VelSpace3) :
    Tendsto (fun n : ℕ ↦ povznerCapTest p ((n : ℝ) + 1) v) atTop (𝓝 (velPolyWeight p v)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖v‖ ^ 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : ‖v‖ ^ 2 + 1 ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [povznerCapTest_eq_capWeight, velPolyWeight_def]
  exact (povznerCapWeight_eq_rpow_of_le_sub_one (sq_nonneg ‖v‖) hle).symm

/-! ### 3. Non-grazing midpoint convexity drop lower bound -/

private lemma rpow_sub_rpow_le_mvt_pos_aux {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    b ^ r - a ^ r ≤ r * b ^ (r - 1) * (b - a) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x ↦ x ^ r) (r * u ^ (r - 1)) u := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    simpa using HasDerivAt.rpow_const hid (Or.inl (lt_of_lt_of_le ha hu.1).ne')
  have hint : IntervalIntegrable (fun u ↦ r * u ^ (r - 1)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (lt_of_lt_of_le ha hu.1).ne')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  calc
    (∫ u in a..b, r * u ^ (r - 1))
        ≤ ∫ _ in a..b, r * b ^ (r - 1) := by
          refine intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (μ := volume))
            fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (ha.le.trans hu.1) hu.2 (by linarith)) (by linarith)
    _ = r * b ^ (r - 1) * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Convexity drop $\psi(x) + \psi(x_*) - \psi((1 - \tau)x + \tau x_*) -
\psi(\tau x + (1 - \tau)x_*)$. -/
def povznerMidpointDrop (p A x xStar τ : ℝ) : ℝ :=
  povznerTruncWeight p A x + povznerTruncWeight p A xStar -
    povznerTruncWeight p A ((1 - τ) * x + τ * xStar) -
    povznerTruncWeight p A (τ * x + (1 - τ) * xStar)

/-- Definitional unfolding of `povznerMidpointDrop`. -/
theorem povznerMidpointDrop_def (p A x xStar τ : ℝ) :
    povznerMidpointDrop p A x xStar τ =
      povznerTruncWeight p A x + povznerTruncWeight p A xStar -
        povznerTruncWeight p A ((1 - τ) * x + τ * xStar) -
        povznerTruncWeight p A (τ * x + (1 - τ) * xStar) := by
  rw [povznerMidpointDrop]

/-- Nonnegativity of `povznerMidpointDrop p A x xStar τ` for $p > 2$, $A \ge 0$, and
$\tau \in [0, 1]$. -/
theorem povznerMidpointDrop_nonneg {p A x xStar τ : ℝ} (hp : 2 < p) (hA : 0 ≤ A)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ povznerMidpointDrop p A x xStar τ := by
  have hconv := convexOn_povznerTruncWeight hp hA
  have h1 := hconv.2 (mem_univ x) (mem_univ xStar) (sub_nonneg.mpr hτ1) hτ0 (by ring)
  have h2 := hconv.2 (mem_univ x) (mem_univ xStar) hτ0 (sub_nonneg.mpr hτ1) (by ring)
  rw [povznerMidpointDrop]
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Strict convexity gap $\eta_p = 1 - ((3/4)^{p/2} + (1/4)^{p/2}) > 0$ for $p > 2$. -/
def povznerDropGap (p : ℝ) : ℝ :=
  1 - ((3 / 4 : ℝ) ^ (p / 2) + (1 / 4 : ℝ) ^ (p / 2))

/-- Definitional unfolding of `povznerDropGap`. -/
lemma povznerDropGap_def (p : ℝ) :
    povznerDropGap p = 1 - ((3 / 4 : ℝ) ^ (p / 2) + (1 / 4 : ℝ) ^ (p / 2)) := by
  rw [povznerDropGap]

lemma povznerDropGap_pos {p : ℝ} (hp : 2 < p) : 0 < povznerDropGap p := by
  rw [povznerDropGap]
  have h34 : (3 / 4 : ℝ) ^ (p / 2) < 3 / 4 := by
    calc (3 / 4 : ℝ) ^ (p / 2) < (3 / 4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
      _ = 3 / 4 := Real.rpow_one _
  have h14 : (1 / 4 : ℝ) ^ (p / 2) < 1 / 4 := by
    calc (1 / 4 : ℝ) ^ (p / 2) < (1 / 4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 4 := Real.rpow_one _
  linarith

/-- Energy-separation ratio $\varepsilon_p = \min(\frac{1}{16}, \frac{\eta_p}{2 p}) > 0$ for
$p > 2$. -/
def povznerDropRatio (p : ℝ) : ℝ :=
  min (1 / 16) (povznerDropGap p / (2 * p))

/-- Definitional unfolding of `povznerDropRatio`. -/
lemma povznerDropRatio_def (p : ℝ) :
    povznerDropRatio p = min (1 / 16) (povznerDropGap p / (2 * p)) := by
  rw [povznerDropRatio]

lemma povznerDropRatio_pos {p : ℝ} (hp : 2 < p) : 0 < povznerDropRatio p := by
  rw [povznerDropRatio]
  have hgap := povznerDropGap_pos hp
  exact lt_min (by norm_num) (div_pos hgap (by positivity))

lemma povznerDropRatio_le_sixteenth (p : ℝ) : povznerDropRatio p ≤ 1 / 16 :=
  min_le_left _ _

private lemma povznerMidpointDrop_mono_x {p A x₁ x₂ xStar τ : ℝ} (hp : 2 < p) (hA : 0 ≤ A)
    (hxS : xStar ≤ x₁) (hx : x₁ ≤ x₂) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    povznerMidpointDrop p A x₁ xStar τ ≤ povznerMidpointDrop p A x₂ xStar τ := by
  let Φ : ℝ → ℝ := fun u ↦ povznerMidpointDrop p A u xStar τ
  have hderiv : ∀ u ∈ uIcc x₁ x₂, HasDerivAt Φ
      (povznerTruncSlope p A u -
        (1 - τ) * povznerTruncSlope p A ((1 - τ) * u + τ * xStar) -
        τ * povznerTruncSlope p A (τ * u + (1 - τ) * xStar)) u := by
    intro u _
    have hd0 := hasDerivAt_povznerTruncWeight (p := p) hA u
    have hd1 : HasDerivAt (fun z ↦ povznerTruncWeight p A ((1 - τ) * z + τ * xStar))
        (povznerTruncSlope p A ((1 - τ) * u + τ * xStar) * (1 - τ)) u := by
      have hlin : HasDerivAt (fun z ↦ (1 - τ) * z + τ * xStar) (1 - τ) u := by
        simpa using ((hasDerivAt_id u).const_mul (1 - τ)).add_const (τ * xStar)
      exact (hasDerivAt_povznerTruncWeight hA _).comp u hlin
    have hd2 : HasDerivAt (fun z ↦ povznerTruncWeight p A (τ * z + (1 - τ) * xStar))
        (povznerTruncSlope p A (τ * u + (1 - τ) * xStar) * τ) u := by
      have hlin : HasDerivAt (fun z ↦ τ * z + (1 - τ) * xStar) τ u := by
        simpa using ((hasDerivAt_id u).const_mul τ).add_const ((1 - τ) * xStar)
      exact (hasDerivAt_povznerTruncWeight hA _).comp u hlin
    unfold Φ povznerMidpointDrop
    convert ((hd0.add_const (povznerTruncWeight p A xStar)).sub hd1).sub hd2 using 1
    ring
  have hcont_slope := continuous_povznerTruncSlope (p := p) hA
  have hint : IntervalIntegrable (fun u ↦
      povznerTruncSlope p A u -
        (1 - τ) * povznerTruncSlope p A ((1 - τ) * u + τ * xStar) -
        τ * povznerTruncSlope p A (τ * u + (1 - τ) * xStar)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h_nn : 0 ≤ ∫ u in x₁..x₂,
      (povznerTruncSlope p A u -
        (1 - τ) * povznerTruncSlope p A ((1 - τ) * u + τ * xStar) -
        τ * povznerTruncSlope p A (τ * u + (1 - τ) * xStar)) := by
    refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
    have hu_ge : xStar ≤ u := hxS.trans hu.1
    have h1 : povznerTruncSlope p A ((1 - τ) * u + τ * xStar) ≤ povznerTruncSlope p A u :=
      monotone_povznerTruncSlope hp hA (by nlinarith)
    have h2 : povznerTruncSlope p A (τ * u + (1 - τ) * xStar) ≤ povznerTruncSlope p A u :=
      monotone_povznerTruncSlope hp hA (by nlinarith)
    have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hτ1)
    have hm2 := mul_le_mul_of_nonneg_left h2 hτ0
    linarith
  change Φ x₁ ≤ Φ x₂
  linarith

/-- Coercive non-grazing lower bound: for $\tau \in [1/4, 3/4]$ and
$1 + \min(x, A) \ge (1 + x_*) / \varepsilon_p$, the truncated midpoint convexity drop dominates
$\frac{1}{2}\eta_p\,\chi_{p, A}(v)$ at $x = \|v\|^2$. -/
theorem povznerMidpointDrop_ge_cap {p A : ℝ} (hp : 2 < p) {v : VelSpace3} {xStar τ : ℝ}
    (hxStar0 : 0 ≤ xStar) (hτ_lo : 1 / 4 ≤ τ) (hτ_hi : τ ≤ 3 / 4)
    (hx_sep : 1 + xStar ≤ povznerDropRatio p * (1 + ‖v‖ ^ 2))
    (hA_sep : 1 + xStar ≤ povznerDropRatio p * (1 + A)) :
    (povznerDropGap p / 2) * povznerCapTest p A v ≤
      povznerMidpointDrop p A (‖v‖ ^ 2) xStar τ := by
  set x : ℝ := ‖v‖ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg ‖v‖
  have hε_pos : 0 < povznerDropRatio p := povznerDropRatio_pos hp
  have hε_16 : povznerDropRatio p ≤ 1 / 16 := povznerDropRatio_le_sixteenth p
  have hA0 : 0 ≤ A := by nlinarith
  set u : ℝ := min x A
  have hu0 : 0 ≤ u := le_min hx0 hA0
  have huA : u ≤ A := min_le_right x A
  have hu_sep : 1 + xStar ≤ povznerDropRatio p * (1 + u) := by
    dsimp [u]
    rcases min_choice x A with h | h <;> rw [h]
    · exact hx_sep
    · exact hA_sep
  have hxS_le_u : xStar ≤ u := by nlinarith
  have h_drop_mono : povznerMidpointDrop p A u xStar τ ≤ povznerMidpointDrop p A x xStar τ :=
    povznerMidpointDrop_mono_x hp hA0 hxS_le_u (min_le_left x A) (by linarith) (by linarith)
  have hc1_nn : 0 ≤ (1 - τ) * u + τ * xStar := by nlinarith
  have hc1_le : (1 - τ) * u + τ * xStar ≤ A := by nlinarith
  have hc2_nn : 0 ≤ τ * u + (1 - τ) * xStar := by nlinarith
  have hc2_le : τ * u + (1 - τ) * xStar ≤ A := by nlinarith
  have h_drop_u : povznerMidpointDrop p A u xStar τ =
      (1 + u) ^ (p / 2) + (1 + xStar) ^ (p / 2) -
        (1 + ((1 - τ) * u + τ * xStar)) ^ (p / 2) -
        (1 + (τ * u + (1 - τ) * xStar)) ^ (p / 2) := by
    rw [povznerMidpointDrop,
      povznerTruncWeight_eq_rpow hA0 hu0 huA,
      povznerTruncWeight_eq_rpow hA0 hxStar0 (hxS_le_u.trans huA),
      povznerTruncWeight_eq_rpow hA0 hc1_nn hc1_le,
      povznerTruncWeight_eq_rpow hA0 hc2_nn hc2_le]
  set θs : ℝ := povznerDropRatio p
  have h_arg1 : 1 + ((1 - τ) * u + τ * xStar) ≤ ((1 - τ) + θs) * (1 + u) := by nlinarith
  have h_arg2 : 1 + (τ * u + (1 - τ) * xStar) ≤ (τ + θs) * (1 + u) := by nlinarith
  have h_sum_rpow :
      ((1 - τ) + θs) ^ (p / 2) + (τ + θs) ^ (p / 2) ≤ 1 - povznerDropGap p / 2 := by
    have h_rpow_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ (p / 2)) :=
      convexOn_rpow (by linarith)
    set αt : ℝ := (3 / 4 - τ) * 2
    have hαt0 : 0 ≤ αt := by dsimp [αt]; linarith
    have hαt1 : 0 ≤ 1 - αt := by dsimp [αt]; linarith
    have hc1 := h_rpow_conv.2 (mem_Ici.mpr (by linarith [hε_pos] : 0 ≤ 3 / 4 + θs))
      (mem_Ici.mpr (by linarith [hε_pos] : 0 ≤ 1 / 4 + θs)) hαt0 hαt1 (by ring)
    have hc2 := h_rpow_conv.2 (mem_Ici.mpr (by linarith [hε_pos] : 0 ≤ 1 / 4 + θs))
      (mem_Ici.mpr (by linarith [hε_pos] : 0 ≤ 3 / 4 + θs)) hαt0 hαt1 (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have h_eq1 : αt * (3 / 4 + θs) + (1 - αt) * (1 / 4 + θs) = (1 - τ) + θs := by
      dsimp [αt]; ring
    have h_eq2 : αt * (1 / 4 + θs) + (1 - αt) * (3 / 4 + θs) = τ + θs := by
      dsimp [αt]; ring
    rw [h_eq1] at hc1
    rw [h_eq2] at hc2
    have _hF_le : ((1 - τ) + θs) ^ (p / 2) + (τ + θs) ^ (p / 2) ≤
        (3 / 4 + θs) ^ (p / 2) + (1 / 4 + θs) ^ (p / 2) := by linarith
    have h_mvt1 : (3 / 4 + θs) ^ (p / 2) - (3 / 4 : ℝ) ^ (p / 2) ≤ (p / 2) * θs := by
      calc
        (3 / 4 + θs) ^ (p / 2) - (3 / 4 : ℝ) ^ (p / 2)
            ≤ (p / 2) * (3 / 4 + θs) ^ (p / 2 - 1) * ((3 / 4 + θs) - 3 / 4) :=
              rpow_sub_rpow_le_mvt_pos_aux (by linarith) (by norm_num) (by linarith)
        _ ≤ (p / 2) * 1 * θs := by
              rw [add_sub_cancel_left]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
                hε_pos.le
              exact Real.rpow_le_one (by linarith) (by linarith [hε_16]) (by linarith)
        _ = (p / 2) * θs := by ring
    have h_mvt2 : (1 / 4 + θs) ^ (p / 2) - (1 / 4 : ℝ) ^ (p / 2) ≤ (p / 2) * θs := by
      calc
        (1 / 4 + θs) ^ (p / 2) - (1 / 4 : ℝ) ^ (p / 2)
            ≤ (p / 2) * (1 / 4 + θs) ^ (p / 2 - 1) * ((1 / 4 + θs) - 1 / 4) :=
              rpow_sub_rpow_le_mvt_pos_aux (by linarith) (by norm_num) (by linarith)
        _ ≤ (p / 2) * 1 * θs := by
              rw [add_sub_cancel_left]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
                hε_pos.le
              exact Real.rpow_le_one (by linarith) (by linarith [hε_16]) (by linarith)
        _ = (p / 2) * θs := by ring
    have hp_θs : p * θs ≤ povznerDropGap p / 2 := by
      have hle : θs ≤ povznerDropGap p / (2 * p) := min_le_right _ _
      calc p * θs ≤ p * (povznerDropGap p / (2 * p)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = povznerDropGap p / 2 := by field_simp [(by positivity : p ≠ 0)]
    have hgap_def : (3 / 4 : ℝ) ^ (p / 2) + (1 / 4 : ℝ) ^ (p / 2) = 1 - povznerDropGap p := by
      rw [povznerDropGap]; ring
    linarith
  have hp1_le : (1 + ((1 - τ) * u + τ * xStar)) ^ (p / 2) ≤
      ((1 - τ) + θs) ^ (p / 2) * (1 + u) ^ (p / 2) := by
    calc
      (1 + ((1 - τ) * u + τ * xStar)) ^ (p / 2)
          ≤ (((1 - τ) + θs) * (1 + u)) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity) h_arg1 (by positivity)
      _ = ((1 - τ) + θs) ^ (p / 2) * (1 + u) ^ (p / 2) :=
            Real.mul_rpow (by linarith) (by linarith)
  have hp2_le : (1 + (τ * u + (1 - τ) * xStar)) ^ (p / 2) ≤
      (τ + θs) ^ (p / 2) * (1 + u) ^ (p / 2) := by
    calc
      (1 + (τ * u + (1 - τ) * xStar)) ^ (p / 2)
          ≤ ((τ + θs) * (1 + u)) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity) h_arg2 (by positivity)
      _ = (τ + θs) ^ (p / 2) * (1 + u) ^ (p / 2) :=
            Real.mul_rpow (by linarith) (by linarith)
  have hxS_rpow_nn : 0 ≤ (1 + xStar) ^ (p / 2) := by positivity
  have hu_drop : (povznerDropGap p / 2) * (1 + u) ^ (p / 2) ≤
      povznerMidpointDrop p A u xStar τ := by
    rw [h_drop_u]
    have h_mul := mul_le_mul_of_nonneg_right h_sum_rpow (show 0 ≤ (1 + u) ^ (p / 2) by positivity)
    nlinarith
  have hcap_le : povznerCapTest p A v ≤ (1 + u) ^ (p / 2) := by
    have hb := (povznerCapTest_bounds hp hA0 v).2
    rw [velPolyWeight_def] at hb
    dsimp [u, x] at hb ⊢
    rcases min_choice (‖v‖ ^ 2) A with h | h
    · rw [h]; exact hb.trans (min_le_left _ _)
    · rw [h]; exact hb.trans (min_le_right _ _)
  have hgap_pos : 0 < povznerDropGap p / 2 := div_pos (povznerDropGap_pos hp) zero_lt_two
  exact (mul_le_mul_of_nonneg_left hcap_le hgap_pos.le).trans (hu_drop.trans h_drop_mono)

/-! ### 4. Post-collisional azimuthal energy decomposition and bounds -/

/-- Post-collisional azimuthal energy deviation
$\delta(v, v_*, \sigma) = \frac{\|v - v_*\|}{2}
\langle v + v_*, \sigma - \langle n, \sigma\rangle n\rangle$. -/
def povznerAzimuthalDev (v vStar σ : VelSpace3) : ℝ :=
  (‖v - vStar‖ / 2) * ⟪v + vStar, σ - ⟪relVelDir v vStar, σ⟫ • relVelDir v vStar⟫

/-- Definitional unfolding of `povznerAzimuthalDev`. -/
theorem povznerAzimuthalDev_def (v vStar σ : VelSpace3) :
    povznerAzimuthalDev v vStar σ =
      (‖v - vStar‖ / 2) * ⟪v + vStar, σ - ⟪relVelDir v vStar, σ⟫ • relVelDir v vStar⟫ := by
  rw [povznerAzimuthalDev]

/-- Decomposition of post-collisional squared speeds $\|v'\|^2$ and $\|v'_*\|^2$ into polar convex
combinations of $\|v\|^2$ and $\|v_*\|^2$ plus/minus `povznerAzimuthalDev`. -/
theorem norm_sigmaPostVel_sq_eq_mean_add_dev {v vStar : VelSpace3} (hv : v ≠ vStar)
    {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ‖ ^ 2 =
      ((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2 +
        ((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2 +
        povznerAzimuthalDev v vStar σ ∧
    ‖sigmaPostVelStar v vStar σ‖ ^ 2 =
      ((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2 +
        ((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2 -
        povznerAzimuthalDev v vStar σ := by
  set r : ℝ := ‖v - vStar‖
  set n : VelSpace3 := relVelDir v vStar
  set c : ℝ := ⟪n, σ⟫
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hrn : r • n = v - vStar := by
    dsimp only [r, n]
    rw [relVelDir_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have h_para : ‖v + vStar‖ ^ 2 + r ^ 2 = 2 * (‖v‖ ^ 2 + ‖vStar‖ ^ 2) := by
    have hp := parallelogram_law_with_norm ℝ v vStar
    dsimp only [r]
    linarith
  have h_in_diff : r * ⟪v + vStar, n⟫ = ‖v‖ ^ 2 - ‖vStar‖ ^ 2 := by
    calc r * ⟪v + vStar, n⟫ = ⟪v + vStar, r • n⟫ := (inner_smul_right _ _ _).symm
      _ = ⟪v + vStar, v - vStar⟫ := by rw [hrn]
      _ = ‖v‖ ^ 2 - ‖vStar‖ ^ 2 := by
          rw [inner_sub_right, inner_add_left, inner_add_left,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm vStar v]
          ring
  have h_in_σ : ⟪v + vStar, σ⟫ = c * ⟪v + vStar, n⟫ + ⟪v + vStar, σ - c • n⟫ := by
    have hsplit : σ = c • n + (σ - c • n) := by abel
    conv_lhs => rw [hsplit]
    rw [inner_add_right, inner_smul_right]
  have h1 : ‖sigmaPostVel v vStar σ‖ ^ 2 =
      ((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2 +
        povznerAzimuthalDev v vStar σ := by
    rw [sigmaPostVel_def, norm_add_sq_real, norm_smul, norm_smul, hσ, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹),
      Real.norm_of_nonneg (div_nonneg hr_pos.le zero_le_two),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    change ((2 : ℝ)⁻¹ * ‖v + vStar‖) ^ 2 + 2 * ((2 : ℝ)⁻¹ * ((r / 2) * ⟪v + vStar, σ⟫)) +
        (r / 2) ^ 2 = _
    rw [h_in_σ]
    unfold povznerAzimuthalDev
    change ((2 : ℝ)⁻¹ * ‖v + vStar‖) ^ 2 +
        2 * ((2 : ℝ)⁻¹ * ((r / 2) * (c * ⟪v + vStar, n⟫ + ⟪v + vStar, σ - c • n⟫))) +
        (r / 2) ^ 2 =
      ((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2 +
        (r / 2) * ⟪v + vStar, σ - c • n⟫
    linear_combination (1 / 4 : ℝ) * h_para + (c / 2) * h_in_diff
  refine ⟨h1, ?_⟩
  have hsum := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
  linarith

/-- Geometric Cauchy--Schwarz and polar-angle upper bounds on `|povznerAzimuthalDev v vStar σ|`. -/
theorem abs_povznerAzimuthalDev_bounds {v vStar : VelSpace3} (hv : v ≠ vStar)
    {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    |povznerAzimuthalDev v vStar σ| ≤
      2 * Real.sqrt (((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2) *
        Real.sqrt (((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2) ∧
    |povznerAzimuthalDev v vStar σ| ≤
      2 * Real.sqrt (((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2) *
        Real.sqrt (((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2) ∧
    |povznerAzimuthalDev v vStar σ| ≤
      Real.arccos ⟪relVelDir v vStar, σ⟫ * Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2) := by
  set r : ℝ := ‖v - vStar‖
  set n : VelSpace3 := relVelDir v vStar
  set c : ℝ := ⟪n, σ⟫
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hn : ‖n‖ = 1 := norm_relVelDir hv
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hrn : r • n = v - vStar := by
    dsimp only [r, n]
    rw [relVelDir_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hc_abs : |c| ≤ 1 := by
    calc |c| ≤ ‖n‖ * ‖σ‖ := abs_real_inner_le_norm n σ
      _ = 1 := by rw [hn, hσ, mul_one]
  have hc1 : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc2 : c ≤ 1 := (abs_le.mp hc_abs).2
  set σp : VelSpace3 := σ - c • n
  have hn_σp : ⟪n, σp⟫ = 0 := by
    dsimp only [σp, c]
    rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
  have hc_sn : ⟪σ, n⟫ = c := by rw [real_inner_comm n σ]
  have hσp_sq : ‖σp‖ ^ 2 = 1 - c ^ 2 := by
    dsimp only [σp]
    rw [norm_sub_sq_real, hσ, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
      inner_smul_right, hc_sn]
    ring
  set wp : VelSpace3 := v - ⟪n, v⟫ • n
  have hn_wp : ⟪n, wp⟫ = 0 := by
    dsimp only [wp]
    rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
  have hv_decomp : v = ⟪n, v⟫ • n + wp := by dsimp [wp]; abel
  have hvS_eq : vStar = v - r • n := by rw [hrn]; abel
  have hvS_decomp : vStar = (⟪n, v⟫ - r) • n + wp := by
    conv_lhs => rw [hvS_eq]
    dsimp only [wp]
    module
  have h_sum_decomp : v + vStar = (2 * ⟪n, v⟫ - r) • n + (2 : ℝ) • wp := by
    conv_lhs => rw [hvS_eq]
    dsimp only [wp]
    module
  have hdev_eq : povznerAzimuthalDev v vStar σ = r * ⟪wp, σp⟫ := by
    unfold povznerAzimuthalDev
    change (r / 2) * ⟪v + vStar, σp⟫ = r * ⟪wp, σp⟫
    rw [h_sum_decomp, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, hn_σp, mul_zero, zero_add]
    ring
  have hx_eq : ‖v‖ ^ 2 = ⟪n, v⟫ ^ 2 + ‖wp‖ ^ 2 := by
    conv_lhs => rw [hv_decomp]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
      inner_smul_left, hn_wp]
    simp only [conj_trivial, mul_zero]
    ring
  have hxS_eq : ‖vStar‖ ^ 2 = (⟪n, v⟫ - r) ^ 2 + ‖wp‖ ^ 2 := by
    conv_lhs => rw [hvS_decomp]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
      inner_smul_left, hn_wp]
    simp only [conj_trivial, mul_zero]
    ring
  have h_lagrange : r ^ 2 * ‖wp‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖vStar‖ ^ 2 := by
    rw [hx_eq, hxS_eq]
    have _h_diff : (⟪n, v⟫ ^ 2 + ‖wp‖ ^ 2) * ((⟪n, v⟫ - r) ^ 2 + ‖wp‖ ^ 2) -
        r ^ 2 * ‖wp‖ ^ 2 = (⟪n, v⟫ * (⟪n, v⟫ - r) + ‖wp‖ ^ 2) ^ 2 := by ring
    linarith [sq_nonneg (⟪n, v⟫ * (⟪n, v⟫ - r) + ‖wp‖ ^ 2)]
  have hdev_sq : (povznerAzimuthalDev v vStar σ) ^ 2 ≤
      ‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (1 - c ^ 2) := by
    rw [hdev_eq, mul_pow]
    have hcs : ⟪wp, σp⟫ ^ 2 ≤ ‖wp‖ ^ 2 * ‖σp‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm wp σp) 2
    calc
      r ^ 2 * ⟪wp, σp⟫ ^ 2 ≤ r ^ 2 * (‖wp‖ ^ 2 * ‖σp‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg r)
      _ = (r ^ 2 * ‖wp‖ ^ 2) * (1 - c ^ 2) := by rw [hσp_sq]; ring
      _ ≤ (‖v‖ ^ 2 * ‖vStar‖ ^ 2) * (1 - c ^ 2) :=
            mul_le_mul_of_nonneg_right h_lagrange (by nlinarith [hc1, hc2])
  have hdev_sqrt : |povznerAzimuthalDev v vStar σ| ≤
      Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (1 - c ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdev_sq
  refine ⟨?_, ?_, ?_⟩
  · refine hdev_sqrt.trans_eq ?_
    have h_eq : ‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (1 - c ^ 2) =
        4 * (((1 + c) / 2) * ‖v‖ ^ 2) * (((1 - c) / 2) * ‖vStar‖ ^ 2) := by ring
    rw [h_eq, Real.sqrt_mul (by nlinarith [hc1]),
      Real.sqrt_mul zero_le_four, Real.sqrt_eq_rpow 4]
    norm_num
  · refine hdev_sqrt.trans_eq ?_
    have h_eq : ‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (1 - c ^ 2) =
        4 * (((1 - c) / 2) * ‖v‖ ^ 2) * (((1 + c) / 2) * ‖vStar‖ ^ 2) := by ring
    rw [h_eq, Real.sqrt_mul (by nlinarith [hc2]),
      Real.sqrt_mul zero_le_four, Real.sqrt_eq_rpow 4]
    norm_num
  · have h_sin_sq : 1 - c ^ 2 ≤ (Real.arccos c) ^ 2 := by
      have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
      have hsq := Real.sin_sq_add_cos_sq (Real.arccos c)
      rw [hcos] at hsq
      have hsin_eq : 1 - c ^ 2 = (Real.sin (Real.arccos c)) ^ 2 := by linarith
      have habs : |Real.sin (Real.arccos c)| ≤ Real.arccos c :=
        (Real.abs_sin_le_abs (x := Real.arccos c)).trans_eq (abs_of_nonneg (Real.arccos_nonneg c))
      rw [hsin_eq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      |povznerAzimuthalDev v vStar σ|
          ≤ Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (1 - c ^ 2)) := hdev_sqrt
      _ ≤ Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2 * (Real.arccos c) ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_sin_sq (by positivity))
      _ = Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2) * Real.sqrt ((Real.arccos c) ^ 2) :=
            Real.sqrt_mul (by positivity) _
      _ = Real.arccos c * Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2) := by
            rw [Real.sqrt_sq (Real.arccos_nonneg c), mul_comm]

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
