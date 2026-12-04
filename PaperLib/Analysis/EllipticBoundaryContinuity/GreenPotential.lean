/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity
public import TauCeti.Analysis.PDE.GreenFunction.Ball

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic

/-!
# Unit-Ball Green Potentials of Finite Measures

This module develops the potential-theoretic properties of the Dirichlet Green potential
$$G_{B_1}\mu(x) = \int G_{B_1}(x, y)\,d\mu(y)$$
on the unit ball $B_1 \subset \mathbb{R}^n$ ($n \ge 3$) for finite Borel measures $\mu$ supported
in $\overline{B}_{1/4}$:

1. Extended-nonnegative kernels `newtonianKernelExt`, `ballGreenKernelExt`, and potentials
   `greenPotExt`, `greenPot`, together with smooth monotone approximants `smoothNewtonian` and
   `smoothBallGreen`.
2. Lower semicontinuity on $B_1$ (`lowerSemicontinuousOn_greenPotExt`,
   `lowerSemicontinuousOn_greenPot`) and Bochner integral representation when finite
   (`greenPot_eq_integral`).
3. Harmonicity away from a closed support $F \subseteq \overline{B}_{1/4}$
   (`harmonicOnNhd_greenPot_sdiff`) via Weyl's lemma.
4. Super-mean-value inequality on balls (`lintegral_ball_greenPotExt_le`) via the Yamabe bubble
   Laplacian identity and `mul_le_setIntegral_ball_of_laplacian_nonneg`.
5. Quantitative boundary decay of `ballGreenKernel` on the outer annulus $1/2 < \|x\| < 1$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open scoped Distributions NNReal ENNReal RealInnerProductSpace ContDiff

namespace TauCeti.PDE

/-! ### 1. Definitions, Monotonicity, and Measurability -/

section Definitions

/-- Extended-nonnegative Newtonian kernel taking value `⊤` at the origin. -/
def newtonianKernelExt (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal (newtonianKernel n x)

/-- Extended-nonnegative Dirichlet Green kernel of the unit ball taking value `⊤` on the
diagonal. -/
def ballGreenKernelExt (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (ballGreenKernel n x y)

/-- Extended-nonnegative unit-ball Green potential `∫⁻ y, ballGreenKernelExt n x y ∂μ`. -/
def greenPotExt (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ballGreenKernelExt n x y ∂μ

/-- Real-valued unit-ball Green potential `(greenPotExt n μ x).toReal`. -/
def greenPot (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (greenPotExt n μ x).toReal

/-- Dimension-dependent constant controlling outer decay of equilibrium Green potentials. -/
def equilibriumDecayConst (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (2 : ℝ) ^ (n - 2) *
    (dirichletCapacity volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      ⟨ball 0 2, isOpen_ball⟩).toReal

/-- Normalization constant `(n (n - 2) ω_n)⁻¹` of the Newtonian kernel in `ℝⁿ`. -/
def newtonConst (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

@[simp]
theorem newtonianKernelExt_zero (n : ℕ) :
    newtonianKernelExt n (0 : EuclideanSpace ℝ (Fin n)) = ⊤ := by
  simp [newtonianKernelExt]

@[simp]
theorem ballGreenKernelExt_self (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernelExt n x x = ⊤ := by
  simp [ballGreenKernelExt]

@[simp]
theorem greenPotExt_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    greenPotExt n 0 x = 0 := by
  simp [greenPotExt]

@[simp]
theorem greenPot_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    greenPot n 0 x = 0 := by
  simp [greenPot]

@[simp]
theorem newtonConst_eq (n : ℕ) :
    newtonConst n =
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ :=
  rfl

theorem equilibriumDecayConst_eq (n : ℕ) :
    equilibriumDecayConst n = newtonConst n * (2 : ℝ) ^ (n - 2) *
      (dirichletCapacity volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ⟨ball 0 2, isOpen_ball⟩).toReal :=
  rfl

theorem greenPot_nonneg (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ greenPot n μ x :=
  ENNReal.toReal_nonneg

theorem ballGreenKernelExt_comm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernelExt n x y = ballGreenKernelExt n y x := by
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [ballGreenKernelExt, h, h', ballGreenKernel_comm]

theorem greenPotExt_add_measure (n : ℕ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    greenPotExt n (μ₁ + μ₂) x = greenPotExt n μ₁ x + greenPotExt n μ₂ x := by
  simp [greenPotExt, lintegral_add_measure]

theorem greenPotExt_mono_measure {n : ℕ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : μ₁ ≤ μ₂) (x : EuclideanSpace ℝ (Fin n)) :
    greenPotExt n μ₁ x ≤ greenPotExt n μ₂ x :=
  lintegral_mono' h le_rfl

theorem greenPotExt_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    greenPotExt n μ x = ∫⁻ y, ballGreenKernelExt n x y ∂μ :=
  rfl

theorem greenPot_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    greenPot n μ x = (greenPotExt n μ x).toReal :=
  rfl

theorem ballGreenKernelExt_of_ne (n : ℕ) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ballGreenKernelExt n x y = ENNReal.ofReal (ballGreenKernel n x y) := by
  simp [ballGreenKernelExt, hxy]

theorem greenPot_mono_measure {n : ℕ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : μ₁ ≤ μ₂) {x : EuclideanSpace ℝ (Fin n)} (hfin : greenPotExt n μ₂ x < ⊤) :
    greenPot n μ₁ x ≤ greenPot n μ₂ x :=
  ENNReal.toReal_mono hfin.ne (greenPotExt_mono_measure h x)

theorem greenPot_add_measure {n : ℕ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : greenPotExt n μ₁ x ≠ ⊤) (h₂ : greenPotExt n μ₂ x ≠ ⊤) :
    greenPot n (μ₁ + μ₂) x = greenPot n μ₁ x + greenPot n μ₂ x := by
  simp [greenPot, greenPotExt_add_measure, ENNReal.toReal_add h₁ h₂]

private lemma sq_rpow_half_eq {r p : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (p / 2) = r ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1; push_cast; ring

theorem lsw_newtC_pos {n : ℕ} (hn : 3 ≤ n) : 0 < newtonConst n := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := volume_real_unitBall_pos n
  dsimp only [newtonConst]
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hω
  exact inv_pos.mpr hpos

theorem lsw_ballGreenCorr_nonneg {n : ℕ} (hn : 3 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ballGreenCorrector n x y := by
  rw [ballGreenCorrector_def]
  have h1 : 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
    (sq_nonneg (1 - ‖x‖ * ‖y‖)).trans (one_sub_norm_mul_norm_sq_le x y)
  exact mul_nonneg (lsw_newtC_pos hn).le (Real.rpow_nonneg h1 _)

theorem ballGreenKernel_nonneg {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    0 ≤ ballGreenKernel n x y :=
  (ballGreenKernel_pos (by omega) hx hy (Ne.symm hxy)).le

theorem ballGreenKernel_le_newtonianKernel {n : ℕ} (hn : 3 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x y ≤ newtonianKernel n (y - x) := by
  rw [ballGreenKernel_def]
  linarith [lsw_ballGreenCorr_nonneg hn x y]

theorem ballGreenKernelExt_le_newtonianKernelExt {n : ℕ} (hn : 3 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernelExt n x y ≤ newtonianKernelExt n (y - x) := by
  by_cases h : x = y
  · subst h; simp
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [ballGreenKernelExt, newtonianKernelExt, h, hsub, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (ballGreenKernel_le_newtonianKernel hn x y)

theorem measurable_newtonianKernel (n : ℕ) :
    Measurable (newtonianKernel n) := by
  have hfun : newtonianKernel n = fun x : EuclideanSpace ℝ (Fin n) ↦
      newtonConst n * ‖x‖ ^ (2 - (n : ℝ)) := by
    funext x; exact newtonianKernel_def n x
  rw [hfun]
  exact measurable_const.mul (continuous_norm.measurable.pow_const _)

theorem measurable_ballGreenCorrector (n : ℕ) :
    Measurable (Function.uncurry (ballGreenCorrector n)) := by
  have hfun : Function.uncurry (ballGreenCorrector n) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        newtonConst n *
          (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
    funext ⟨x, y⟩; exact ballGreenCorrector_def x y
  rw [hfun]
  have hpoly : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1 := by
    fun_prop
  exact measurable_const.mul (hpoly.measurable.pow_const _)

theorem measurable_ballGreenKernel (n : ℕ) :
    Measurable (Function.uncurry (ballGreenKernel n)) := by
  have hfun : Function.uncurry (ballGreenKernel n) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        newtonianKernel n (p.2 - p.1) - ballGreenCorrector n p.1 p.2 := by
    funext ⟨x, y⟩; exact ballGreenKernel_def x y
  rw [hfun]
  exact ((measurable_newtonianKernel n).comp (measurable_snd.sub measurable_fst)).sub
    (measurable_ballGreenCorrector n)

theorem measurable_ballGreenKernelExt (n : ℕ) :
    Measurable (Function.uncurry (ballGreenKernelExt n)) := by
  have hdiag : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 = p.2} := isClosed_diagonal.measurableSet
  exact Measurable.ite hdiag measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_ballGreenKernel n))

theorem measurable_newtonianKernelExt (n : ℕ) :
    Measurable (newtonianKernelExt n) :=
  Measurable.ite (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).measurableSet
    measurable_const (ENNReal.measurable_ofReal.comp (measurable_newtonianKernel n))

end Definitions

/-! ### 2. Smooth Monotone Approximants and Lower Semicontinuity -/

section SmoothApproximation

/-- Smooth regularized Newtonian kernel `c_n (t² + ‖z‖²)^{(2 - n)/2}`. -/
def smoothNewtonian (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  newtonConst n * (t ^ 2 + ‖z‖ ^ 2) ^ ((2 - (n : ℝ)) / 2)

/-- Smooth nonnegative approximant `max (smoothNewtonian n t (y - x) - ballGreenCorrector n x y) 0`
to `ballGreenKernel n x y`. -/
def smoothBallGreen (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (smoothNewtonian n t (y - x) - ballGreenCorrector n x y) 0

@[simp]
theorem smoothNewtonian_def (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    smoothNewtonian n t z = newtonConst n * (t ^ 2 + ‖z‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) :=
  rfl

@[simp]
theorem smoothBallGreen_def (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    smoothBallGreen n t x y = max (smoothNewtonian n t (y - x) - ballGreenCorrector n x y) 0 :=
  rfl

theorem smoothNewtonian_nonneg {n : ℕ} (hn : 3 ≤ n) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ smoothNewtonian n t z :=
  mul_nonneg (lsw_newtC_pos hn).le (Real.rpow_nonneg (by positivity) _)

theorem smoothNewtonian_le_of_le {n : ℕ} (hn : 3 ≤ n) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) (z : EuclideanSpace ℝ (Fin n)) :
    smoothNewtonian n t₂ z ≤ smoothNewtonian n t₁ z := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos₁ : 0 < t₁ ^ 2 + ‖z‖ ^ 2 := by positivity
  have hle : t₁ ^ 2 + ‖z‖ ^ 2 ≤ t₂ ^ 2 + ‖z‖ ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hpos₁ hle (by linarith)) (lsw_newtC_pos hn).le

theorem smoothNewtonian_le_zero {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    smoothNewtonian n t z ≤ smoothNewtonian n t 0 := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < t ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    simp only [norm_zero, zero_pow two_ne_zero, add_zero]
    positivity
  have hle : t ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ t ^ 2 + ‖z‖ ^ 2 := by
    simp
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)) (lsw_newtC_pos hn).le

theorem smoothBallGreen_le_smoothNewtonian {n : ℕ} (hn : 3 ≤ n) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    smoothBallGreen n t x y ≤ smoothNewtonian n t (y - x) := by
  refine max_le ?_ (smoothNewtonian_nonneg hn t (y - x))
  linarith [lsw_ballGreenCorr_nonneg hn x y]

theorem measurable_smoothBallGreen (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun y ↦ smoothBallGreen n t x y := by
  dsimp only [smoothBallGreen, smoothNewtonian]
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      newtonConst n * (t ^ 2 + ‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) :=
    measurable_const.mul ((measurable_const.add
      ((continuous_id.sub continuous_const).norm.pow 2).measurable).pow_const _)
  have h2 : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ballGreenCorrector n x y :=
    (measurable_ballGreenCorrector n).comp (measurable_const.prodMk measurable_id)
  exact (h1.sub h2).max measurable_const

theorem iSup_ofReal_smoothNewtonian {n : ℕ} (hn : 3 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⨆ k : ℕ, ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) z) =
      newtonianKernelExt n z := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : Monotone fun k : ℕ ↦
      ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) z) := by
    intro a b hab
    refine ENNReal.ofReal_le_ofReal (smoothNewtonian_le_of_le hn (by positivity) ?_ z)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  by_cases hz : z = 0
  · subst hz
    rw [newtonianKernelExt_zero]
    have hrewrite : ∀ k : ℕ,
        smoothNewtonian n (1 / ((k : ℝ) + 1)) (0 : EuclideanSpace ℝ (Fin n)) =
          newtonConst n * ((k : ℝ) + 1) ^ ((n : ℝ) - 2) := fun k ↦ by
      dsimp only [smoothNewtonian]
      rw [norm_zero, zero_pow two_ne_zero, add_zero, one_div, inv_pow,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have htend : Tendsto (fun k : ℕ ↦ smoothNewtonian n (1 / ((k : ℝ) + 1)) 0) atTop atTop := by
      simp_rw [hrewrite]
      exact ((tendsto_rpow_atTop (by linarith : 0 < (n : ℝ) - 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
        (lsw_newtC_pos hn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal_atTop.comp htend)
  · simp only [newtonianKernelExt, hz, ↓reduceIte]
    have hnorm : 0 < ‖z‖ ^ 2 := by positivity
    have hbase : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 + ‖z‖ ^ 2) atTop
        (𝓝 (‖z‖ ^ 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa using h0.add tendsto_const_nhds
    have htend : Tendsto (fun k : ℕ ↦ smoothNewtonian n (1 / ((k : ℝ) + 1)) z) atTop
        (𝓝 (newtonianKernel n z)) := by
      have h1 : Tendsto
          (fun k : ℕ ↦ newtonConst n * ((1 / ((k : ℝ) + 1)) ^ 2 + ‖z‖ ^ 2) ^ ((2 - (n : ℝ)) / 2))
          atTop (𝓝 (newtonConst n * (‖z‖ ^ 2) ^ ((2 - (n : ℝ)) / 2))) :=
        (hbase.rpow_const (p := (2 - (n : ℝ)) / 2) (Or.inl hnorm.ne')).const_mul (newtonConst n)
      have hlim : newtonConst n * (‖z‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) = newtonianKernel n z := by
        rw [newtonianKernel_def, newtonConst, sq_rpow_half_eq (norm_nonneg z)]
      exact hlim ▸ h1
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
      ((ENNReal.continuous_ofReal.tendsto _).comp htend)

theorem iSup_ofReal_smoothBallGreen {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ⨆ k : ℕ, ENNReal.ofReal (smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) =
      ballGreenKernelExt n x y := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : Monotone fun k : ℕ ↦
      ENNReal.ofReal (smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) := by
    intro a b hab
    refine ENNReal.ofReal_le_ofReal (max_le_max_right 0 (sub_le_sub_right ?_ _))
    exact smoothNewtonian_le_of_le hn (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)) _
  by_cases hxy : x = y
  · subst hxy
    rw [ballGreenKernelExt_self]
    have hrewrite : ∀ k : ℕ,
        smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - x) =
          newtonConst n * ((k : ℝ) + 1) ^ ((n : ℝ) - 2) := fun k ↦ by
      rw [sub_self]
      dsimp only [smoothNewtonian]
      rw [norm_zero, zero_pow two_ne_zero, add_zero, one_div, inv_pow,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have htend1 : Tendsto (fun k : ℕ ↦ smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - x) -
        ballGreenCorrector n x x) atTop atTop := by
      simp_rw [hrewrite, sub_eq_add_neg]
      exact (((tendsto_rpow_atTop (by linarith : 0 < (n : ℝ) - 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
        (lsw_newtC_pos hn)).atTop_add tendsto_const_nhds
    have htend2 : Tendsto (fun k : ℕ ↦ smoothBallGreen n (1 / ((k : ℝ) + 1)) x x) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_max_left _ _) htend1
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal_atTop.comp htend2)
  · simp only [ballGreenKernelExt, hxy, ↓reduceIte]
    have hnorm : 0 < ‖y - x‖ ^ 2 := by
      have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy); positivity
    have hbase : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 + ‖y - x‖ ^ 2) atTop
        (𝓝 (‖y - x‖ ^ 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa using h0.add tendsto_const_nhds
    have htend1 : Tendsto (fun k : ℕ ↦ smoothNewtonian n (1 / ((k : ℝ) + 1)) (y - x) -
        ballGreenCorrector n x y) atTop (𝓝 (ballGreenKernel n x y)) := by
      have h1 : Tendsto
          (fun k : ℕ ↦ newtonConst n *
              ((1 / ((k : ℝ) + 1)) ^ 2 + ‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
            ballGreenCorrector n x y)
          atTop (𝓝 (newtonConst n * (‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
            ballGreenCorrector n x y)) :=
        ((hbase.rpow_const (p := (2 - (n : ℝ)) / 2) (Or.inl hnorm.ne')).const_mul
          (newtonConst n)).sub tendsto_const_nhds
      have hlim : newtonConst n * (‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
          ballGreenCorrector n x y = ballGreenKernel n x y := by
        rw [ballGreenKernel_def, newtonianKernel_def, newtonConst,
          sq_rpow_half_eq (norm_nonneg _)]
      exact hlim ▸ h1
    have hnn := ballGreenKernel_nonneg hn hx hy hxy
    have htend2 : Tendsto (fun k : ℕ ↦ smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) atTop
        (𝓝 (ballGreenKernel n x y)) := by
      have hmax : Tendsto (fun k : ℕ ↦ max (smoothNewtonian n (1 / ((k : ℝ) + 1)) (y - x) -
          ballGreenCorrector n x y) (0 : ℝ)) atTop (𝓝 (max (ballGreenKernel n x y) (0 : ℝ))) :=
        htend1.max tendsto_const_nhds
      rwa [max_eq_left hnn] at hmax
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
      ((ENNReal.continuous_ofReal.tendsto _).comp htend2)

/-- Continuous smooth approximants to `greenPotExt n μ` on `ball 0 1`. -/
theorem continuousOn_integral_smoothBallGreen {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0)
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ ∫ y, smoothBallGreen n t x y ∂μ)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine continuousOn_of_dominated (bound := fun _ ↦ smoothNewtonian n t 0)
    (fun x _ ↦ (measurable_smoothBallGreen n t x).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · intro x _
    refine Eventually.of_forall fun y ↦ ?_
    have hnn : 0 ≤ smoothBallGreen n t x y := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    exact (smoothBallGreen_le_smoothNewtonian hn t x y).trans (smoothNewtonian_le_zero hn ht _)
  · filter_upwards [compl_mem_ae_iff.mpr hμ] with y hy
    intro x hx
    have hxy : ‖x‖ * ‖y‖ < 1 := by
      have hx' : ‖x‖ < 1 := by simpa using hx
      have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hy
      nlinarith [norm_nonneg x, norm_nonneg y]
    have h1 : ContinuousAt (fun z ↦ smoothNewtonian n t (y - z)) x := by
      dsimp only [smoothNewtonian]
      refine continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inl (by positivity)))
      fun_prop
    have h2 : ContinuousAt (fun z ↦ ballGreenCorrector n z y) x := by
      have heq : (fun z ↦ ballGreenCorrector n z y) = fun z ↦
          newtonConst n * (‖z‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
        funext z; exact ballGreenCorrector_def z y
      rw [heq]
      refine continuousAt_const.mul (ContinuousAt.rpow_const ?_
        (Or.inl (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy.ne).ne'))
      fun_prop
    have h3 : ContinuousAt (fun z ↦ smoothBallGreen n t z y) x :=
      Tendsto.max (h1.sub h2) continuousAt_const
    exact h3.continuousWithinAt

/-- Lower semicontinuity of `greenPotExt n μ` on the open unit ball for any finite measure
supported in `closedBall 0 (1 / 4)`. -/
theorem lowerSemicontinuousOn_greenPotExt {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0) :
    LowerSemicontinuousOn (greenPotExt n μ) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
    ∫⁻ y, ENNReal.ofReal (smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) ∂μ
  have hcont : ∀ k : ℕ, ContinuousOn (g k) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro k
    set t : ℝ := 1 / ((k : ℝ) + 1)
    have ht : 0 < t := by positivity
    have hcont_real := continuousOn_integral_smoothBallGreen hn hμ ht
    have heq_g : EqOn (g k) (fun x ↦ ENNReal.ofReal (∫ y, smoothBallGreen n t x y ∂μ))
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      intro x _
      dsimp only [g]
      have hint : Integrable (fun y ↦ smoothBallGreen n t x y) μ := by
        refine (integrable_const (smoothNewtonian n t 0)).mono'
          (measurable_smoothBallGreen n t x).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        have hnn : 0 ≤ smoothBallGreen n t x y := le_max_right _ _
        rw [Real.norm_of_nonneg hnn]
        exact (smoothBallGreen_le_smoothNewtonian hn t x y).trans (smoothNewtonian_le_zero hn ht _)
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_real).congr heq_g
  have heq : EqOn (greenPotExt n μ) (fun x ↦ ⨆ k : ℕ, g k x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    have hmeas : ∀ k : ℕ, Measurable fun y ↦
        ENNReal.ofReal (smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) :=
      fun k ↦ ENNReal.measurable_ofReal.comp (measurable_smoothBallGreen n _ x)
    have hmono : Monotone fun (k : ℕ) y ↦
        ENNReal.ofReal (smoothBallGreen n (1 / ((k : ℝ) + 1)) x y) := by
      intro a b hab y
      refine ENNReal.ofReal_le_ofReal (max_le_max_right 0 (sub_le_sub_right ?_ _))
      exact smoothNewtonian_le_of_le hn (by positivity)
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 1)) _
    change ∫⁻ y, ballGreenKernelExt n x y ∂μ = ⨆ k : ℕ, g k x
    rw [← lintegral_iSup hmeas hmono]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hμ] with y hy
    have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
    exact (iSup_ofReal_smoothBallGreen hn hx' hy').symm
  have hlsc : LowerSemicontinuousOn (fun x ↦ ⨆ k : ℕ, g k x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    lowerSemicontinuousOn_iSup fun k ↦ (hcont k).lowerSemicontinuousOn
  intro x hx a ha
  rw [heq hx] at ha
  filter_upwards [hlsc x hx a ha, self_mem_nhdsWithin] with z hz hzB
  rwa [heq hzB]

/-- Lower semicontinuity of the real-valued Green potential `greenPot n μ` on `ball 0 1` when
`greenPotExt n μ` is finite everywhere on `ball 0 1`. -/
theorem lowerSemicontinuousOn_greenPot {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0)
    (hfin : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ x < ⊤) :
    LowerSemicontinuousOn (greenPot n μ) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro x hx y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun z ↦ hy0.trans_le (greenPot_nonneg n μ z)
  · push Not at hy0
    have hlt : ENNReal.ofReal y < greenPotExt n μ x := by
      rwa [ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin x hx).ne]
    filter_upwards [lowerSemicontinuousOn_greenPotExt hn hμ x hx (ENNReal.ofReal y) hlt,
      self_mem_nhdsWithin] with z hz hzB
    exact (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin z hzB).ne).mp hz

/-- At any point `x ∈ ball 0 1` where `greenPotExt n μ x < ⊤`, the measure has no atom at `x`,
`ballGreenKernel n x` is `μ`-integrable, and `greenPot n μ x = ∫ y, ballGreenKernel n x y ∂μ`. -/
theorem greenPot_eq_integral {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hfin : greenPotExt n μ x < ⊤) :
    μ {x} = 0 ∧ Integrable (ballGreenKernel n x) μ ∧
      greenPot n μ x = ∫ y, ballGreenKernel n x y ∂μ := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  have hatom : μ {x} = 0 := by
    by_contra hne
    have htop : ⊤ ≤ greenPotExt n μ x := by
      calc (⊤ : ℝ≥0∞) = ⊤ * μ {x} := (ENNReal.top_mul hne).symm
        _ = ∫⁻ y in {x}, ballGreenKernelExt n x y ∂μ := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
              ballGreenKernelExt_self, smul_eq_mul, mul_comm]
        _ ≤ greenPotExt n μ x := setLIntegral_le_lintegral _ _
    exact hfin.not_ge htop
  have hne_ae : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simpa [not_not, eq_comm] using hatom
  have hnn_ae : ∀ᵐ y ∂μ, 0 ≤ ballGreenKernel n x y := by
    filter_upwards [compl_mem_ae_iff.mpr hμ, hne_ae] with y hy hxy
    have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
    exact ballGreenKernel_nonneg hn hx' hy' hxy
  have hker_ae : ballGreenKernelExt n x =ᵐ[μ] fun y ↦ ENNReal.ofReal (ballGreenKernel n x y) := by
    filter_upwards [hne_ae] with y hxy
    simp [ballGreenKernelExt, hxy]
  have hint : Integrable (ballGreenKernel n x) μ := by
    refine ⟨((measurable_ballGreenKernel n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn_ae]
    simpa only [greenPotExt, lintegral_congr_ae hker_ae] using hfin
  have heq : greenPot n μ x = ∫ y, ballGreenKernel n x y ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hint.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr_ae hker_ae)
  exact ⟨hatom, hint, heq⟩

/-- Pointwise convergence of the smooth integral approximants to `greenPot n μ x` whenever
`greenPotExt n μ x < ⊤`. -/
theorem tendsto_integral_smoothBallGreen {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hfin : greenPotExt n μ x < ⊤) :
    Tendsto (fun k : ℕ ↦ ∫ y, smoothBallGreen n (1 / ((k : ℝ) + 1)) x y ∂μ)
      atTop (𝓝 (greenPot n μ x)) := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  obtain ⟨hatom, hint, heq⟩ := greenPot_eq_integral hn hμ hx hfin
  rw [heq]
  have hne_ae : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]; simpa [not_not, eq_comm] using hatom
  refine tendsto_integral_of_dominated_convergence (ballGreenKernel n x)
    (fun k ↦ (measurable_smoothBallGreen n _ x).aestronglyMeasurable) hint ?_ ?_
  · intro k
    filter_upwards [compl_mem_ae_iff.mpr hμ, hne_ae] with y hy hxy
    have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
    have hnn : 0 ≤ smoothBallGreen n (1 / ((k : ℝ) + 1)) x y := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    refine max_le ?_ (ballGreenKernel_nonneg hn hx' hy' hxy)
    rw [ballGreenKernel_def]
    refine sub_le_sub_right ?_ _
    have hnorm : 0 < ‖y - x‖ ^ 2 := by
      have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy); positivity
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [smoothNewtonian_def, newtonianKernel_def, ← sq_rpow_half_eq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hnorm (by linarith [sq_nonneg (1 / ((k : ℝ) + 1))])
        (by linarith)) (lsw_newtC_pos hn).le
  · filter_upwards [compl_mem_ae_iff.mpr hμ, hne_ae] with y hy hxy
    have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
    have hnorm : 0 < ‖y - x‖ ^ 2 := by
      have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy); positivity
    have hbase : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 + ‖y - x‖ ^ 2) atTop
        (𝓝 (‖y - x‖ ^ 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa using h0.add tendsto_const_nhds
    have htend1 : Tendsto (fun k : ℕ ↦ smoothNewtonian n (1 / ((k : ℝ) + 1)) (y - x) -
        ballGreenCorrector n x y) atTop (𝓝 (ballGreenKernel n x y)) := by
      have h1 : Tendsto
          (fun k : ℕ ↦ newtonConst n *
              ((1 / ((k : ℝ) + 1)) ^ 2 + ‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
            ballGreenCorrector n x y)
          atTop (𝓝 (newtonConst n * (‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
            ballGreenCorrector n x y)) :=
        ((hbase.rpow_const (p := (2 - (n : ℝ)) / 2) (Or.inl hnorm.ne')).const_mul
          (newtonConst n)).sub tendsto_const_nhds
      have hlim : newtonConst n * (‖y - x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) -
          ballGreenCorrector n x y = ballGreenKernel n x y := by
        rw [ballGreenKernel_def, newtonianKernel_def, newtonConst,
          sq_rpow_half_eq (norm_nonneg _)]
      exact hlim ▸ h1
    have hmax : Tendsto (fun k : ℕ ↦ max (smoothNewtonian n (1 / ((k : ℝ) + 1)) (y - x) -
        ballGreenCorrector n x y) (0 : ℝ)) atTop (𝓝 (max (ballGreenKernel n x y) (0 : ℝ))) :=
      htend1.max tendsto_const_nhds
    rwa [max_eq_left (ballGreenKernel_nonneg hn hx' hy' hxy)] at hmax

end SmoothApproximation

/-! ### 3. Harmonicity Away from the Support -/

section HarmonicOutsideSupport

/-- For any finite measure `μ` supported in a closed set `F ⊆ closedBall 0 (1 / 4)`, the Green
potential `greenPot n μ` is harmonic on `ball 0 1 \ F`. -/
theorem harmonicOnNhd_greenPot_sdiff {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_closed : IsClosed F)
    (hF_sub : F ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
    (hμF : μ Fᶜ = 0) :
    HarmonicOnNhd (greenPot n μ) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ F) := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1 \ F, isOpen_ball.sdiff hF_closed⟩
  have hμ_ball : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hF_sub) hμF
  have haeF : ∀ᵐ y ∂μ, y ∈ F := by
    filter_upwards [compl_mem_ae_iff.mpr hμF] with y hy
    exact not_not.mp hy
  have hbd_away : ∀ {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}, 0 < r → x ∈ ball 0 1 →
      (∀ y ∈ F, r ≤ ‖y - x‖) →
      greenPotExt n μ x < ⊤ ∧ greenPot n μ x = ∫ y, ballGreenKernel n x y ∂μ := by
    intro x r hr hx hdist
    have hfin : greenPotExt n μ x < ⊤ := by
      have hle : greenPotExt n μ x ≤
          ENNReal.ofReal (newtonConst n * r ^ (2 - (n : ℝ))) * μ univ := by
        calc greenPotExt n μ x
            ≤ ∫⁻ _y, ENNReal.ofReal (newtonConst n * r ^ (2 - (n : ℝ))) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [haeF] with y hy
              have hxy : x ≠ y := by
                intro heq; subst heq
                have := hdist x hy; simp at this; linarith
              have h1 := ballGreenKernel_le_newtonianKernel hn x y
              have h2 : newtonianKernel n (y - x) ≤ newtonConst n * r ^ (2 - (n : ℝ)) := by
                rw [newtonianKernel_def]
                have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hr (hdist y hy) (by linarith))
                  (lsw_newtC_pos hn).le
              simpa [ballGreenKernelExt, hxy] using ENNReal.ofReal_le_ofReal (h1.trans h2)
          _ = ENNReal.ofReal (newtonConst n * r ^ (2 - (n : ℝ))) * μ univ := lintegral_const _
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))
    exact ⟨hfin, (greenPot_eq_integral hn hμ_ball hx hfin).2.2⟩
  have hcont : ContinuousOn (greenPot n μ) (U : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x₀ hx₀
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
    have hball_sub : ball x₀ (r / 2) ⊆ (U : Set _) :=
      (ball_subset_ball (by linarith)).trans hrU
    have hdist_ball : ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ F, r / 2 ≤ ‖y - x‖ := by
      intro x hx y hy
      have h1 : r ≤ dist y x₀ := by
        by_contra hlt; push Not at hlt
        exact (hrU (mem_ball.mpr hlt)).2 hy
      have h2 : dist x x₀ < r / 2 := mem_ball.mp hx
      have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      rw [dist_eq_norm y x] at htri
      linarith
    have hcont_ball : ContinuousOn (fun x ↦ ∫ y, ballGreenKernel n x y ∂μ) (ball x₀ (r / 2)) := by
      refine continuousOn_of_dominated
        (bound := fun _ ↦ newtonConst n * (r / 2) ^ (2 - (n : ℝ)))
        (fun x _ ↦ ((measurable_ballGreenKernel n).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ?_ (integrable_const _) ?_
      · intro x hx
        have hx' : ‖x‖ < 1 := by simpa using (hball_sub hx).1
        filter_upwards [haeF] with y hy
        have hdy : r / 2 ≤ ‖y - x‖ := hdist_ball x hx y hy
        have hxy : x ≠ y := by
          intro h; subst h; simp at hdy; linarith
        have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hF_sub hy : ‖y‖ ≤ 1 / 4) (by norm_num)
        rw [Real.norm_of_nonneg (ballGreenKernel_nonneg hn hx' hy' hxy)]
        have h1 := ballGreenKernel_le_newtonianKernel hn x y
        have h2 : newtonianKernel n (y - x) ≤ newtonConst n * (r / 2) ^ (2 - (n : ℝ)) := by
          rw [newtonianKernel_def]
          have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hdy (by linarith))
            (lsw_newtC_pos hn).le
        exact h1.trans h2
      · filter_upwards [haeF] with y hy
        intro x hx
        have hxU := hball_sub hx
        have hx' : ‖x‖ < 1 := by simpa using hxU.1
        have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hF_sub hy
        have hxy : y - x ≠ 0 := by
          intro h; exact hxU.2 (sub_eq_zero.mp h ▸ hy)
        have h1 : ContinuousAt (fun z ↦ newtonianKernel n (y - z)) x := by
          have heq : (fun z ↦ newtonianKernel n (y - z)) =
              fun z ↦ newtonConst n * ‖y - z‖ ^ (2 - (n : ℝ)) := by
            funext z; exact newtonianKernel_def n (y - z)
          rw [heq]
          refine continuousAt_const.mul
            (ContinuousAt.rpow_const ?_ (Or.inl (norm_ne_zero_iff.mpr hxy)))
          fun_prop
        have h2 : ContinuousAt (fun z ↦ ballGreenCorrector n z y) x := by
          have hmul : ‖x‖ * ‖y‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
          have heq : (fun z ↦ ballGreenCorrector n z y) = fun z ↦
              newtonConst n * (‖z‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
            funext z; exact ballGreenCorrector_def z y
          rw [heq]
          refine continuousAt_const.mul (ContinuousAt.rpow_const ?_
            (Or.inl (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hmul.ne).ne'))
          fun_prop
        have hsub : (fun z ↦ ballGreenKernel n z y) =
            fun z ↦ newtonianKernel n (y - z) - ballGreenCorrector n z y := by
          funext z; exact ballGreenKernel_def z y
        rw [hsub]
        exact (h1.sub h2).continuousWithinAt
    have heq_ball : EqOn (greenPot n μ) (fun x ↦ ∫ y, ballGreenKernel n x y ∂μ)
        (ball x₀ (r / 2)) :=
      fun x hx ↦ (hbd_away (by positivity) (hball_sub hx).1 (hdist_ball x hx)).2
    have hcont_at : ContinuousAt (greenPot n μ) x₀ :=
      (hcont_ball.congr heq_ball).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    exact hcont_at.continuousWithinAt
  refine (harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hcont).mpr
    (weaklyHarmonicOn_iff.mpr ⟨hcont.locallyIntegrableOn U.isOpen.measurableSet, ?_⟩)
  intro φ
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  let φB : 𝓓(B₁, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans sdiff_subset⟩
  have hK_cpt : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    φ.hasCompactSupport.isCompact
  have hK_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Fᶜ :=
    fun x hx ↦ (φ.tsupport_subset hx).2
  obtain ⟨r, hr, hrF⟩ := hK_cpt.exists_thickening_subset_open hF_closed.isOpen_compl hK_sub
  have hdist_K : ∀ x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ), ∀ y ∈ F, r ≤ ‖y - x‖ := by
    intro x hx y hy
    by_contra hlt; push Not at hlt
    have : y ∈ thickening r (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_eq_norm] using hlt⟩
    exact hrF this hy
  have hΔ_cont : Continuous (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
    (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ_supp : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    intro x hx
    have hts : tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
        tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro y hy
      by_contra hyn
      have hev : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hyn
      have : Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := by
        rw [(laplacian_congr_nhds hev).eq_of_nhds,
          show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          laplacian_const, Pi.zero_apply]
      exact hy this
    exact image_eq_zero_of_notMem_tsupport (fun hc ↦ hx (hts hc))
  have hΔ_int : Integrable (fun x ↦ |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x|) volume :=
    hΔ_cont.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦ by
        by_contra hxn; exact hx (by simp [hΔ_supp x hxn]))
  have hprod_int : Integrable
      (Function.uncurry fun x y ↦
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n x y)
      (volume.prod μ) := by
    let C : ℝ := newtonConst n * r ^ (2 - (n : ℝ))
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) p.1| * C) (volume.prod μ) :=
      hΔ_int.mul_prod (integrable_const C)
    refine hdom.mono' ?_ ?_
    · exact ((hΔ_cont.measurable.comp measurable_fst).mul
        (measurable_ballGreenKernel n)).aestronglyMeasurable
    · have hμF_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
          ∂(volume.prod μ), p.2 ∈ F :=
        Measure.quasiMeasurePreserving_snd.ae haeF
      filter_upwards [hμF_prod] with ⟨x, y⟩ hy
      change ‖Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n x y‖ ≤
        |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| * C
      by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · have hx' : ‖x‖ < 1 := by simpa using (φ.tsupport_subset hxK).1
        have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hF_sub hy : ‖y‖ ≤ 1 / 4) (by norm_num)
        have hdy : r ≤ ‖y - x‖ := hdist_K x hxK y hy
        have hxy : x ≠ y := by intro h; subst h; simp at hdy; linarith
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (ballGreenKernel_nonneg hn hx' hy' hxy)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 := ballGreenKernel_le_newtonianKernel hn x y
        have h2 : newtonianKernel n (y - x) ≤ C := by
          rw [newtonianKernel_def]
          have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr hdy (by linarith)) (lsw_newtC_pos hn).le
        exact h1.trans h2
      · rw [hΔ_supp x hxK, zero_mul, norm_zero, abs_zero, zero_mul]
  have hLHS : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • greenPot n μ x =
      ∫ x, ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n x y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, integral_const_mul]
    by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    · rw [(hbd_away hr (φ.tsupport_subset hxK).1 (hdist_K x hxK)).2]
    · simp [hΔ_supp x hxK]
  rw [hLHS, integral_integral_swap hprod_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [haeF] with y hy
  have hy1 : ‖y‖ ≤ 1 := le_trans (by simpa using hF_sub hy : ‖y‖ ≤ 1 / 4) (by norm_num)
  have hsymm : (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n x y) =
      fun x ↦ Δ (φB : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n y x := by
    funext x; rw [ballGreenKernel_comm]; rfl
  dsimp only [Pi.zero_apply]
  rw [hsymm, integral_laplacian_mul_ballGreenKernel (by omega) (by omega) hy1 φB]
  have hy0 : (φB : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hc ↦ (φ.tsupport_subset hc).2 hy
  rw [hy0, neg_zero]

end HarmonicOutsideSupport

/-! ### 4. Super-Mean-Value Inequality -/

section SuperMeanValue

/-- Super-mean-value inequality on balls for the extended Newtonian kernel. -/
theorem lintegral_ball_newtonianKernelExt_le {n : ℕ} (hn : 3 ≤ n)
    (x₀ y : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ∫⁻ x in ball x₀ δ, newtonianKernelExt n (x - y) ≤
      volume (ball x₀ δ) * newtonianKernelExt n (x₀ - y) := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmooth : ∀ t : ℝ, 0 < t →
      ∫⁻ x in ball x₀ δ, ENNReal.ofReal (smoothNewtonian n t (x - y)) ≤
        volume (ball x₀ δ) * ENNReal.ofReal (smoothNewtonian n t (x₀ - y)) := by
    intro t ht
    set k : ℝ := ((n : ℝ) - 2) / 2
    set c : ℝ := newtonConst n * (2 * t) ^ (-k)
    have hc : 0 < c := mul_pos (lsw_newtC_pos hn) (Real.rpow_pos_of_pos (by positivity) _)
    let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ((2 * t / (t ^ 2 + ‖x - y‖ ^ 2)) ^ k : ℝ)
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -smoothNewtonian n t (x - y)
    have hf_eq : f = (-c) • g := by
      funext x
      simp only [f, g, Pi.smul_apply, smul_eq_mul, neg_mul, neg_inj, smoothNewtonian_def, c]
      have hq : 0 < t ^ 2 + ‖x - y‖ ^ 2 := by positivity
      have hexp : (2 - (n : ℝ)) / 2 = -k := by dsimp only [k]; ring
      rw [hexp, Real.rpow_neg hq.le, Real.div_rpow (by positivity) hq.le, div_eq_mul_inv,
        mul_assoc, ← mul_assoc ((2 * t) ^ (-k)), ← Real.rpow_add (by positivity),
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hg_cd : ContDiff ℝ 2 g := by
      have hq : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin n) ↦ t ^ 2 + ‖x - y‖ ^ 2 :=
        contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
      have hdiv : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * t / (t ^ 2 + ‖x - y‖ ^ 2) :=
        contDiff_const.div hq fun x ↦ (by positivity : t ^ 2 + ‖x - y‖ ^ 2 ≠ 0)
      exact hdiv.rpow_const_of_ne fun x ↦ by positivity
    have hf_cd : ContDiff ℝ 2 f := by
      rw [hf_eq]
      exact contDiff_const.smul hg_cd
    have hΔ : ∀ x ∈ ball x₀ δ, 0 ≤ Δ f x := by
      intro x _
      rw [hf_eq, laplacian_smul (-c) hg_cd.contDiffAt, smul_eq_mul,
        TauCeti.Yamabe.laplacian_div_add_norm_sub_sq_rpow t k y x,
        finrank_euclideanSpace_fin]
      have hfactor : 4 * k * (k + 1) * ‖x - y‖ ^ 2 -
          2 * (n : ℝ) * k * (t ^ 2 + ‖x - y‖ ^ 2) = -(n : ℝ) * ((n : ℝ) - 2) * t ^ 2 := by
        dsimp only [k]; ring
      rw [hfactor]
      have hpos1 : 0 ≤ (2 * t) ^ k := Real.rpow_nonneg (by positivity) _
      have hpos2 : 0 ≤ (t ^ 2 + ‖x - y‖ ^ 2) ^ (-k - 2) := Real.rpow_nonneg (by positivity) _
      have hpos3 : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) * t ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg t)
      have hprod : 0 ≤ (2 * t) ^ k * (t ^ 2 + ‖x - y‖ ^ 2) ^ (-k - 2) *
          ((n : ℝ) * ((n : ℝ) - 2) * t ^ 2) :=
        mul_nonneg (mul_nonneg hpos1 hpos2) hpos3
      have heq : -c * ((2 * t) ^ k * (t ^ 2 + ‖x - y‖ ^ 2) ^ (-k - 2) *
          (-(n : ℝ) * ((n : ℝ) - 2) * t ^ 2)) =
          c * ((2 * t) ^ k * (t ^ 2 + ‖x - y‖ ^ 2) ^ (-k - 2) *
          ((n : ℝ) * ((n : ℝ) - 2) * t ^ 2)) := by ring
      rw [heq]
      exact mul_nonneg hc.le hprod
    have hmv := mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
      hf_cd.contDiffOn hf_cd.continuous.continuousOn hΔ
    have hreal : ∫ x in ball x₀ δ, smoothNewtonian n t (x - y) ≤
        volume.real (ball x₀ δ) * smoothNewtonian n t (x₀ - y) := by
      have hneg : ∫ x in ball x₀ δ, f x = -(∫ x in ball x₀ δ, smoothNewtonian n t (x - y)) := by
        simpa [f] using integral_neg (fun x ↦ smoothNewtonian n t (x - y))
      dsimp only [f] at hmv
      linarith
    have hint : IntegrableOn (fun x ↦ smoothNewtonian n t (x - y)) (ball x₀ δ) volume :=
      (hf_cd.continuous.neg.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ δ)).mono_set ball_subset_closedBall |>.congr_fun
        (fun x _ ↦ by simp [f]) measurableSet_ball
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ smoothNewtonian_nonneg hn t (x - y))]
    calc ENNReal.ofReal (∫ x in ball x₀ δ, smoothNewtonian n t (x - y))
        ≤ ENNReal.ofReal (volume.real (ball x₀ δ) * smoothNewtonian n t (x₀ - y)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = volume (ball x₀ δ) * ENNReal.ofReal (smoothNewtonian n t (x₀ - y)) := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
            ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hmeas : ∀ k : ℕ, Measurable fun x ↦
      ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - y)) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_const.add
        ((continuous_id.sub continuous_const).norm.pow 2).measurable).pow_const _))
  have hmono : Monotone fun (k : ℕ) x ↦
      ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - y)) := by
    intro a b hab x
    exact ENNReal.ofReal_le_ofReal (smoothNewtonian_le_of_le hn (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)) _)
  calc ∫⁻ x in ball x₀ δ, newtonianKernelExt n (x - y)
      = ∫⁻ x in ball x₀ δ, ⨆ k : ℕ,
          ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - y)) := by
        simp_rw [iSup_ofReal_smoothNewtonian hn]
    _ = ⨆ k : ℕ, ∫⁻ x in ball x₀ δ,
          ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x - y)) :=
        lintegral_iSup hmeas hmono
    _ ≤ ⨆ k : ℕ, volume (ball x₀ δ) *
          ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x₀ - y)) :=
        iSup_mono fun k ↦ hsmooth _ (by positivity)
    _ = volume (ball x₀ δ) * ⨆ k : ℕ,
          ENNReal.ofReal (smoothNewtonian n (1 / ((k : ℝ) + 1)) (x₀ - y)) :=
        (ENNReal.mul_iSup (a := volume (ball x₀ δ)) _).symm
    _ = volume (ball x₀ δ) * newtonianKernelExt n (x₀ - y) := by
        rw [iSup_ofReal_smoothNewtonian hn]

/-- Super-mean-value inequality on balls for `greenPotExt n μ`. -/
theorem lintegral_ball_greenPotExt_le {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hcl : closedBall x₀ δ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫⁻ x in ball x₀ δ, greenPotExt n μ x ≤ volume (ball x₀ δ) * greenPotExt n μ x₀ := by
  have hker : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ∫⁻ x in ball x₀ δ, ballGreenKernelExt n x y ≤
        volume (ball x₀ δ) * ballGreenKernelExt n x₀ y := by
    intro y hy
    have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
    have hsplit : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernelExt n (x - y) =
          ballGreenKernelExt n x y + ENNReal.ofReal (ballGreenCorrector n x y) := by
      intro x hx
      have hx' : ‖x‖ < 1 := by simpa using hx
      by_cases hxy : x = y
      · subst hxy; simp
      · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp only [newtonianKernelExt, ballGreenKernelExt, hsub, hxy, ↓reduceIte]
        rw [← ENNReal.ofReal_add (ballGreenKernel_nonneg hn hx' hy' hxy)
          (lsw_ballGreenCorr_nonneg hn x y), ballGreenKernel_def, sub_add_cancel,
          newtonianKernel_sub_comm]
    have hharm_c : HarmonicOnNhd (fun x ↦ ballGreenCorrector n x y)
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have heq : (fun x ↦ ballGreenCorrector n x y) = ballGreenCorrector n y := by
        funext x; exact ballGreenCorrector_comm x y
      rw [heq]
      exact harmonicOnNhd_ballGreenCorrector hy'.le
    have havg : ∫ x in ball x₀ δ, ballGreenCorrector n x y =
        volume.real (ball x₀ δ) * ballGreenCorrector n x₀ y := by
      have h1 := (hharm_c.mono hcl).setAverage_ball_eq (μ := volume) hδ
      rw [setAverage_eq, smul_eq_mul] at h1
      have hpos : 0 < volume.real (ball x₀ δ) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hδ).ne' measure_ball_lt_top.ne
      have := congrArg (volume.real (ball x₀ δ) * ·) h1
      simpa [mul_inv_cancel_left₀ hpos.ne'] using this
    have hint_c : IntegrableOn (fun x ↦ ballGreenCorrector n x y) (ball x₀ δ) volume :=
      ((hharm_c.mono hcl).contDiffOn.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ δ)).mono_set ball_subset_closedBall
    have hcorr_eq : ∫⁻ x in ball x₀ δ, ENNReal.ofReal (ballGreenCorrector n x y) =
        volume (ball x₀ δ) * ENNReal.ofReal (ballGreenCorrector n x₀ y) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_c
        (Eventually.of_forall fun x ↦ lsw_ballGreenCorr_nonneg hn x y),
        havg, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hcorr_ne : volume (ball x₀ δ) * ENNReal.ofReal (ballGreenCorrector n x₀ y) ≠ ⊤ :=
      ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
    have hnewt := lintegral_ball_newtonianKernelExt_le hn x₀ y δ
    have hLHS : ∫⁻ x in ball x₀ δ, newtonianKernelExt n (x - y) =
        (∫⁻ x in ball x₀ δ, ballGreenKernelExt n x y) +
          volume (ball x₀ δ) * ENNReal.ofReal (ballGreenCorrector n x₀ y) := by
      have hmeas_x : Measurable fun x ↦ ballGreenKernelExt n x y :=
        (measurable_ballGreenKernelExt n).comp (measurable_id.prodMk measurable_const)
      rw [← hcorr_eq, ← lintegral_add_left hmeas_x]
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦
        hsplit x (hcl (ball_subset_closedBall hx))
    have hRHS : volume (ball x₀ δ) * newtonianKernelExt n (x₀ - y) =
        volume (ball x₀ δ) * ballGreenKernelExt n x₀ y +
          volume (ball x₀ δ) * ENNReal.ofReal (ballGreenCorrector n x₀ y) := by
      rw [hsplit x₀ (hcl (mem_closedBall_self hδ.le)), mul_add]
    rw [hLHS, hRHS] at hnewt
    exact (ENNReal.add_le_add_iff_right hcorr_ne).mp hnewt
  have haeB : ∀ᵐ y ∂μ, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    filter_upwards [compl_mem_ae_iff.mpr hμ] with y hy
    exact not_not.mp hy
  calc ∫⁻ x in ball x₀ δ, greenPotExt n μ x
      = ∫⁻ y, (∫⁻ x in ball x₀ δ, ballGreenKernelExt n x y) ∂μ := by
        exact lintegral_lintegral_swap (measurable_ballGreenKernelExt n).aemeasurable
    _ ≤ ∫⁻ y, volume (ball x₀ δ) * ballGreenKernelExt n x₀ y ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [haeB] with y hy
        exact hker y hy
    _ = volume (ball x₀ δ) * greenPotExt n μ x₀ := lintegral_const_mul _
        ((measurable_ballGreenKernelExt n).comp (measurable_const.prodMk measurable_id))

end SuperMeanValue

/-! ### 5. Quantitative Boundary Decay on the Outer Annulus -/

section BoundaryDecay

/-- Quantitative upper bound `ballGreenKernel n x y ≤ C (1 - ‖x‖²)` on the outer annulus
`1 / 2 < ‖x‖ < 1` for `y ∈ closedBall 0 (1 / 4)`. -/
theorem ballGreenKernel_le_mul_one_sub_norm_sq {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx_lo : 1 / 2 < ‖x‖) (hx_hi : ‖x‖ < 1)
    (hy : ‖y‖ ≤ 1 / 4) :
    ballGreenKernel n x y ≤
      newtonConst n * ((n - 2 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 3) * 32 * (1 - ‖x‖ ^ 2) := by
  set a : ℝ := ‖y - x‖ ^ 2
  set b : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1
  have hnorm_lo : (1 : ℝ) / 4 ≤ ‖y - x‖ := by
    have h1 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h1
    linarith
  have ha_lo : (1 : ℝ) / 16 ≤ a := by dsimp only [a]; nlinarith
  have hdiff : b - a = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    dsimp only [a, b]
    rw [norm_sub_sq_real, real_inner_comm x y]
    ring
  have hdiff_nn : 0 ≤ b - a := by
    rw [hdiff]
    exact mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y])
  have hdiff_le : b - a ≤ 1 - ‖x‖ ^ 2 := by
    rw [hdiff]
    have hx_sq : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg ‖y‖]
  have hb_lo : (1 : ℝ) / 16 ≤ b := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set X : ℝ := (Real.sqrt a)⁻¹
  set Y : ℝ := (Real.sqrt b)⁻¹
  have hsq16 : (1 : ℝ) / 4 = Real.sqrt (1 / 16) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hsqa : (1 : ℝ) / 4 ≤ Real.sqrt a := by
    rw [hsq16]; exact Real.sqrt_le_sqrt ha_lo
  have hsqb : (1 : ℝ) / 4 ≤ Real.sqrt b := by
    rw [hsq16]; exact Real.sqrt_le_sqrt hb_lo
  have hY_pos : 0 < Y := inv_pos.mpr (by linarith)
  have hY_le_X : Y ≤ X := inv_anti₀ (by linarith) (Real.sqrt_le_sqrt (by linarith))
  have hX_le : X ≤ 4 := by
    dsimp only [X]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hXY_diff : X - Y ≤ 32 * (1 - ‖x‖ ^ 2) := by
    have hsq_sum : (1 : ℝ) / 2 ≤ Real.sqrt b + Real.sqrt a := by linarith
    have hprod_lo : (1 : ℝ) / 32 ≤ (Real.sqrt b + Real.sqrt a) * (Real.sqrt a * Real.sqrt b) := by
      have h1 : (1 : ℝ) / 16 ≤ Real.sqrt a * Real.sqrt b := by nlinarith
      nlinarith
    have hident : X - Y =
        (b - a) / ((Real.sqrt b + Real.sqrt a) * (Real.sqrt a * Real.sqrt b)) := by
      dsimp only [X, Y]
      have h1 : Real.sqrt a ≠ 0 := by linarith
      have h2 : Real.sqrt b ≠ 0 := by linarith
      have h3 : Real.sqrt b + Real.sqrt a ≠ 0 := by linarith
      have hsq_diff : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
        nlinarith [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
      field_simp [h1, h2, h3]
      linarith
    rw [hident, div_le_iff₀ (by linarith)]
    nlinarith
  set k : ℕ := n - 2
  have hk_pos : 1 ≤ k := by omega
  have hpow_diff : X ^ k - Y ^ k ≤ (k : ℝ) * (4 : ℝ) ^ (k - 1) * (X - Y) := by
    rw [← geom_sum₂_mul X Y k]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hY_le_X)
    calc ∑ i ∈ Finset.range k, X ^ i * Y ^ (k - 1 - i)
        ≤ ∑ _i ∈ Finset.range k, (4 : ℝ) ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hXi : X ^ i ≤ (4 : ℝ) ^ i := pow_le_pow_left₀ (by linarith) hX_le i
          have hYi : Y ^ (k - 1 - i) ≤ (4 : ℝ) ^ (k - 1 - i) :=
            pow_le_pow_left₀ hY_pos.le (hY_le_X.trans hX_le) _
          calc X ^ i * Y ^ (k - 1 - i)
              ≤ (4 : ℝ) ^ i * (4 : ℝ) ^ (k - 1 - i) :=
                mul_le_mul hXi hYi (pow_nonneg hY_pos.le _) (by positivity)
            _ = (4 : ℝ) ^ (i + (k - 1 - i)) := (pow_add 4 i _).symm
            _ = (4 : ℝ) ^ (k - 1) := by congr 1; omega
      _ = (k : ℝ) * (4 : ℝ) ^ (k - 1) := by simp
  have hG_eq : ballGreenKernel n x y = newtonConst n * (X ^ k - Y ^ k) := by
    have hpow_eq : ∀ u : ℝ, 0 < u → u ^ ((2 - (n : ℝ)) / 2) = ((Real.sqrt u)⁻¹) ^ k := by
      intro u hu
      have hcast : (2 - (n : ℝ)) / 2 = -((k : ℝ) / 2) := by
        have hk : (k : ℝ) = (n : ℝ) - 2 := by dsimp only [k]; rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      rw [hcast, Real.rpow_neg hu.le, inv_pow]
      congr 1
      have hsqrt : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
      calc u ^ ((k : ℝ) / 2) = ((Real.sqrt u) ^ 2) ^ ((k : ℝ) / 2) := by rw [hsqrt]
        _ = (Real.sqrt u) ^ (k : ℝ) := sq_rpow_half_eq (Real.sqrt_nonneg u)
        _ = (Real.sqrt u) ^ k := Real.rpow_natCast _ k
    rw [ballGreenKernel_def, newtonianKernel_def, ballGreenCorrector_def,
      ← sq_rpow_half_eq (norm_nonneg _), ← mul_sub]
    change newtonConst n * (a ^ ((2 - (n : ℝ)) / 2) - b ^ ((2 - (n : ℝ)) / 2)) = _
    rw [hpow_eq a ha_pos, hpow_eq b hb_pos]
  rw [hG_eq]
  have hk1 : k - 1 = n - 3 := by omega
  rw [hk1] at hpow_diff
  have h1 : X ^ k - Y ^ k ≤ (k : ℝ) * (4 : ℝ) ^ (n - 3) * (32 * (1 - ‖x‖ ^ 2)) :=
    hpow_diff.trans (mul_le_mul_of_nonneg_left hXY_diff (by positivity))
  have h2 := mul_le_mul_of_nonneg_left h1 (lsw_newtC_pos hn).le
  linarith

/-- For any finite measure `μ` supported in `closedBall 0 (1 / 4)`, the extended Green potential
`greenPotExt n μ` has finite `L¹` integral over the unit ball `ball 0 1`. -/
theorem lintegral_ball_greenPotExt_lt_top {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ x < ⊤ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hint_newt :
      IntegrableOn (newtonianKernel n) (ball (0 : EuclideanSpace ℝ (Fin n)) 2) volume :=
    ((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hC_lt : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2, newtonianKernelExt n z < ⊤ := by
    have hne : ∀ᵐ z ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2), z ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))
    have heq : (fun z ↦ newtonianKernelExt n z) =ᵐ[volume.restrict (ball 0 2)]
        fun z ↦ ENNReal.ofReal (newtonianKernel n z) := by
      filter_upwards [hne] with z hz
      simp [newtonianKernelExt, hz]
    have hnn : ∀ z : EuclideanSpace ℝ (Fin n), (0 : ℝ) ≤ newtonianKernel n z := fun z ↦ by
      by_cases hz : z = 0
      · rw [hz, newtonianKernel_zero]
      · exact (newtonianKernel_pos n hn hz).le
    rw [lintegral_congr_ae heq,
      ← ofReal_integral_eq_lintegral_ofReal hint_newt (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_lt_top
  have hker : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballGreenKernelExt n x y ≤
        ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2, newtonianKernelExt n z := by
    intro y hy
    have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hy
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballGreenKernelExt n x y
        ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernelExt n (y - x) :=
          lintegral_mono fun x ↦ ballGreenKernelExt_le_newtonianKernelExt hn x y
      _ = ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
            (fun x ↦ newtonianKernelExt n (y - x)) x :=
          (lintegral_indicator measurableSet_ball _).symm
      _ ≤ ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator (newtonianKernelExt n) (y - x) :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
            · have hx' : ‖x‖ < 1 := by simpa using hx
              have hyx : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
                rw [mem_ball_zero_iff]
                calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
                  _ < 2 := by linarith
              rw [indicator_of_mem hx, indicator_of_mem hyx]
            · rw [indicator_of_notMem hx]; exact bot_le
      _ = ∫⁻ z, (ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator (newtonianKernelExt n) z :=
          lintegral_sub_left_eq_self
            (fun z ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator (newtonianKernelExt n) z) y
      _ = ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2, newtonianKernelExt n z :=
          lintegral_indicator measurableSet_ball _
  have haeB : ∀ᵐ y ∂μ, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    filter_upwards [compl_mem_ae_iff.mpr hμ] with y hy
    exact not_not.mp hy
  calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ x
      = ∫⁻ y, (∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ballGreenKernelExt n x y) ∂μ :=
        lintegral_lintegral_swap (measurable_ballGreenKernelExt n).aemeasurable
    _ ≤ ∫⁻ _y, (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          newtonianKernelExt n z) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [haeB] with y hy
        exact hker y hy
    _ = (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          newtonianKernelExt n z) * μ univ := by
        rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top hC_lt (measure_lt_top μ univ)

end BoundaryDecay

end TauCeti.PDE

end
