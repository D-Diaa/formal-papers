/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Smooth Cutoffs, Polynomial Weights, Weighted Space-Time Norms, and Local Hölder Seminorms

Smooth one-dimensional and radial cutoffs, polynomial and general two-scale polynomial decay
weights, weighted space-time supremum and $C^1$ norms on arbitrary domains in normed spaces, and
local $\sigma$-Hölder seminorms on balls of radius $r > 0$, together with concrete evaluations on
$\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.VortexRing.IsSmoothCutoff`,
  `PaperLib.Analysis.PDE.VortexRing.smoothCutoff`,
  `PaperLib.Analysis.PDE.VortexRing.exists_smoothCutoff`,
  `PaperLib.Analysis.PDE.VortexRing.radialCutoff`,
  `PaperLib.Analysis.PDE.VortexRing.contDiff_radialCutoff`: smooth transition cutoffs on
  $\mathbb{R}$ and radial cutoffs on normed and real inner product spaces.
* `PaperLib.Analysis.PDE.VortexRing.polyWeight`,
  `PaperLib.Analysis.PDE.VortexRing.twoScalePolyWeight`: polynomial weights $(1 + \|x\|)^m$ and
  parameterized two-scale weights $(1 + \|x\|)^{m_1} \min(1, \varepsilon^p (1 + \|x\|)^{m_2})$.
* `PaperLib.Analysis.PDE.VortexRing.weightedSupNormOn`,
  `PaperLib.Analysis.PDE.VortexRing.weightedSupNorm`: weighted space-time supremum norms on
  arbitrary spatial domains $D \subseteq E$ and full-space polynomial-weighted supremum norms.
* `PaperLib.Analysis.PDE.VortexRing.localHolderSeminorm`: local $\sigma$-Hölder seminorm on open
  balls $B_r(y)$ in a normed group.
* `PaperLib.Analysis.PDE.VortexRing.weightedC1SupNormOn`: weighted $C^1$ space-time supremum norm
  combining $u$ and its spatial Fréchet derivative $D_x u$ on $D \times [0, T]$.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.VortexRing

open Metric Set Topology
open scoped ContDiff Pointwise

/-! ### 1. Smooth one-dimensional and radial cutoffs -/

section Cutoffs

/-- A smooth cutoff on $\mathbb{R}$ taking values in $[0, 1]$, equal to $1$ on $(-\infty, N]$ and
to $0$ on $[2 N, \infty)$. -/
def IsSmoothCutoff (N : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ (∀ s, η s ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s, s ≤ N → η s = 1) ∧ (∀ s, 2 * N ≤ s → η s = 0)

/-- Characterization of `IsSmoothCutoff`. -/
theorem isSmoothCutoff_iff (N : ℝ) (η : ℝ → ℝ) :
    IsSmoothCutoff N η ↔
      ContDiff ℝ ∞ η ∧ (∀ s, η s ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ s, s ≤ N → η s = 1) ∧ (∀ s, 2 * N ≤ s → η s = 0) := by
  rw [IsSmoothCutoff]

/-- Explicit smooth cutoff $\eta_N(s) = \chi((2 N - s) / N)$ built from `Real.smoothTransition`,
equal to $1$ for $s \le N$ and $0$ for $s \ge 2 N$ whenever $N > 0$. -/
def smoothCutoff (N : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((2 * N - s) / N)

/-- Functional unfolding of `smoothCutoff`. -/
theorem smoothCutoff_def (N : ℝ) :
    smoothCutoff N = fun s ↦ Real.smoothTransition ((2 * N - s) / N) := by
  ext s; rw [smoothCutoff]

/-- Pointwise evaluation of `smoothCutoff`. -/
@[simp]
theorem smoothCutoff_apply (N s : ℝ) :
    smoothCutoff N s = Real.smoothTransition ((2 * N - s) / N) := by
  rw [smoothCutoff]

/-- `smoothCutoff N` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_smoothCutoff (N : ℝ) : ContDiff ℝ ∞ (smoothCutoff N) := by
  rw [smoothCutoff_def]
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const N)

/-- Values of `smoothCutoff` lie in $[0, 1]$. -/
theorem smoothCutoff_mem_Icc (N s : ℝ) : smoothCutoff N s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Nonnegativity of `smoothCutoff`. -/
theorem smoothCutoff_nonneg (N s : ℝ) : 0 ≤ smoothCutoff N s :=
  (smoothCutoff_mem_Icc N s).1

/-- Upper bound `smoothCutoff N s ≤ 1`. -/
theorem smoothCutoff_le_one (N s : ℝ) : smoothCutoff N s ≤ 1 :=
  (smoothCutoff_mem_Icc N s).2

/-- `smoothCutoff N s = 1` for $s \le N$ when $N > 0$. -/
theorem smoothCutoff_eq_one_of_le {N s : ℝ} (hN : 0 < N) (hs : s ≤ N) :
    smoothCutoff N s = 1 := by
  rw [smoothCutoff_apply]
  exact Real.smoothTransition.one_of_one_le ((one_le_div hN).mpr (by linarith))

/-- `smoothCutoff N s = 0` for $2 N \le s$ when $N > 0$. -/
theorem smoothCutoff_eq_zero_of_ge {N s : ℝ} (hN : 0 < N) (hs : 2 * N ≤ s) :
    smoothCutoff N s = 0 := by
  rw [smoothCutoff_apply]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le)

/-- `smoothCutoff N` is antitone for $N \ge 0$. -/
theorem smoothCutoff_antitone {N : ℝ} (hN : 0 ≤ N) : Antitone (smoothCutoff N) := by
  intro s₁ s₂ hle
  rw [smoothCutoff_apply, smoothCutoff_apply]
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hN)

/-- `smoothCutoff N` satisfies `IsSmoothCutoff N` whenever $N > 0$. -/
theorem isSmoothCutoff_smoothCutoff {N : ℝ} (hN : 0 < N) :
    IsSmoothCutoff N (smoothCutoff N) :=
  ⟨contDiff_smoothCutoff N, smoothCutoff_mem_Icc N,
    fun _ hs ↦ smoothCutoff_eq_one_of_le hN hs,
    fun _ hs ↦ smoothCutoff_eq_zero_of_ge hN hs⟩

/-- Existence of a smooth cutoff function at every scale $N > 0$. -/
theorem exists_smoothCutoff {N : ℝ} (hN : 0 < N) : ∃ η : ℝ → ℝ, IsSmoothCutoff N η :=
  ⟨smoothCutoff N, isSmoothCutoff_smoothCutoff hN⟩

/-- Smooth radial cutoff on a normed group `E`, centered at $x_0$ with inner radius $R$, given by
$\zeta_{R, x_0}(x) = \eta_R(\|x - x_0\|)$. On `EuclideanSpace ℝ (Fin d)` this uses the Euclidean
distance. -/
def radialCutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ x : E) : ℝ :=
  smoothCutoff R ‖x - x₀‖

/-- Functional unfolding of `radialCutoff`. -/
theorem radialCutoff_def {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ : E) :
    radialCutoff R x₀ = fun x ↦ smoothCutoff R ‖x - x₀‖ := by
  ext x; rw [radialCutoff]

/-- Pointwise evaluation of `radialCutoff`. -/
@[simp]
theorem radialCutoff_apply {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ x : E) :
    radialCutoff R x₀ x = smoothCutoff R ‖x - x₀‖ := by
  rw [radialCutoff]

/-- Values of `radialCutoff` lie in $[0, 1]$. -/
theorem radialCutoff_mem_Icc {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ x : E) :
    radialCutoff R x₀ x ∈ Set.Icc (0 : ℝ) 1 :=
  smoothCutoff_mem_Icc R _

/-- Nonnegativity of `radialCutoff`. -/
theorem radialCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ x : E) :
    0 ≤ radialCutoff R x₀ x :=
  (radialCutoff_mem_Icc R x₀ x).1

/-- Upper bound `radialCutoff R x₀ x ≤ 1`. -/
theorem radialCutoff_le_one {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x₀ x : E) :
    radialCutoff R x₀ x ≤ 1 :=
  (radialCutoff_mem_Icc R x₀ x).2

/-- `radialCutoff R x₀ x = 1` whenever $\|x - x_0\| \le R$ and $R > 0$. -/
theorem radialCutoff_eq_one_of_norm_le {E : Type*} [NormedAddCommGroup E] {R : ℝ} {x₀ x : E}
    (hR : 0 < R) (hx : ‖x - x₀‖ ≤ R) : radialCutoff R x₀ x = 1 :=
  smoothCutoff_eq_one_of_le hR hx

/-- `radialCutoff R x₀ x = 0` whenever $2 R \le \|x - x_0\|$ and $R > 0$. -/
theorem radialCutoff_eq_zero_of_norm_ge {E : Type*} [NormedAddCommGroup E] {R : ℝ} {x₀ x : E}
    (hR : 0 < R) (hx : 2 * R ≤ ‖x - x₀‖) : radialCutoff R x₀ x = 0 :=
  smoothCutoff_eq_zero_of_ge hR hx

/-- `radialCutoff R x₀ x = 1` whenever $\mathrm{dist}(x, x_0) \le R$ and $R > 0$. -/
theorem radialCutoff_eq_one_of_dist_le {E : Type*} [NormedAddCommGroup E] {R : ℝ} {x₀ x : E}
    (hR : 0 < R) (hx : dist x x₀ ≤ R) : radialCutoff R x₀ x = 1 :=
  radialCutoff_eq_one_of_norm_le hR (by rwa [← dist_eq_norm])

/-- `radialCutoff R x₀ x = 0` whenever $2 R \le \mathrm{dist}(x, x_0)$ and $R > 0$. -/
theorem radialCutoff_eq_zero_of_dist_ge {E : Type*} [NormedAddCommGroup E] {R : ℝ} {x₀ x : E}
    (hR : 0 < R) (hx : 2 * R ≤ dist x x₀) : radialCutoff R x₀ x = 0 :=
  radialCutoff_eq_zero_of_norm_ge hR (by rwa [← dist_eq_norm])

/-- `radialCutoff R x₀` is $1$ on the closed ball $\overline{B}_R(x_0)$ when $R > 0$. -/
theorem radialCutoff_eq_one_of_mem_closedBall {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {x₀ x : E} (hR : 0 < R) (hx : x ∈ Metric.closedBall x₀ R) : radialCutoff R x₀ x = 1 :=
  radialCutoff_eq_one_of_dist_le hR (Metric.mem_closedBall.mp hx)

/-- `radialCutoff R x₀` vanishes outside the open ball $B_{2 R}(x_0)$ when $R > 0$. -/
theorem radialCutoff_eq_zero_of_notMem_ball {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {x₀ x : E} (hR : 0 < R) (hx : x ∉ Metric.ball x₀ (2 * R)) : radialCutoff R x₀ x = 0 :=
  radialCutoff_eq_zero_of_dist_ge hR (by simpa [Metric.mem_ball] using hx)

/-- The support of `radialCutoff R x₀` is contained in $B_{2 R}(x_0)$ when $R > 0$. -/
theorem support_radialCutoff_subset_ball {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    (hR : 0 < R) (x₀ : E) : Function.support (radialCutoff R x₀) ⊆ Metric.ball x₀ (2 * R) := by
  intro x hx
  by_contra hnot
  exact hx (radialCutoff_eq_zero_of_notMem_ball hR hnot)

/-- Away from the center $x_0$, `radialCutoff R x₀` is $C^\infty$ at every $x \ne x_0$ in any
real inner product space. -/
theorem contDiffAt_radialCutoff_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) {x₀ x : E} (hx : x ≠ x₀) : ContDiffAt ℝ ∞ (radialCutoff R x₀) x := by
  have hnorm : ContDiffAt ℝ ∞ (fun p : E ↦ ‖p - x₀‖) x :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const)
  rw [radialCutoff_def]
  exact (contDiff_smoothCutoff R).contDiffAt.comp x hnorm

/-- For every $R > 0$ and center $x_0$ in a real inner product space, `radialCutoff R x₀` is
globally $C^\infty$. -/
theorem contDiff_radialCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x₀ : E) : ContDiff ℝ ∞ (radialCutoff R x₀) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x x₀ with rfl | hx
  · have hopen : IsOpen {p : E | ‖p - x‖ < R} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hmem : x ∈ {p : E | ‖p - x‖ < R} := by simp [hR]
    have hev : radialCutoff R x =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact radialCutoff_eq_one_of_norm_le hR (le_of_lt hp)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiffAt_radialCutoff_of_ne R hx

end Cutoffs

/-! ### 2. Polynomial decay weights and two-scale polynomial weights -/

section Weights

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Polynomial weight $(1 + \|x\|)^m$ on a seminormed additive commutative group `E`. -/
def polyWeight (m : ℝ) (x : E) : ℝ := (1 + ‖x‖) ^ m

/-- Functional unfolding of `polyWeight`. -/
theorem polyWeight_def (m : ℝ) : polyWeight (E := E) m = fun x : E ↦ (1 + ‖x‖) ^ m := by
  ext x; rw [polyWeight]

/-- Pointwise evaluation of `polyWeight`. -/
@[simp]
theorem polyWeight_apply (m : ℝ) (x : E) : polyWeight m x = (1 + ‖x‖) ^ m := by
  rw [polyWeight]

/-- Positivity of `polyWeight`. -/
theorem polyWeight_pos (m : ℝ) (x : E) : 0 < polyWeight m x := by
  rw [polyWeight_apply]; exact Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) m

/-- Nonnegativity of `polyWeight`. -/
theorem polyWeight_nonneg (m : ℝ) (x : E) : 0 ≤ polyWeight m x := (polyWeight_pos m x).le

/-- Lower bound `1 ≤ polyWeight m x` for nonnegative exponents $m \ge 0$. -/
theorem one_le_polyWeight {m : ℝ} (hm : 0 ≤ m) (x : E) : 1 ≤ polyWeight m x := by
  rw [polyWeight_apply]
  exact Real.one_le_rpow (by linarith [norm_nonneg x]) hm

/-- Normalization at the origin: `polyWeight m 0 = 1`. -/
theorem polyWeight_zero (m : ℝ) : polyWeight m (0 : E) = 1 := by simp

/-- Zero-exponent normalization: `polyWeight 0 x = 1`. -/
theorem polyWeight_exponent_zero (x : E) : polyWeight (0 : ℝ) x = 1 := by simp

/-- Symmetry under negation: `polyWeight m (-x) = polyWeight m x`. -/
theorem polyWeight_neg (m : ℝ) (x : E) : polyWeight m (-x) = polyWeight m x := by
  simp [polyWeight_apply]

/-- Monotonicity of `polyWeight` in the exponent. -/
theorem polyWeight_mono {m₁ m₂ : ℝ} (h : m₁ ≤ m₂) (x : E) :
    polyWeight m₁ x ≤ polyWeight m₂ x := by
  rw [polyWeight_apply, polyWeight_apply]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) h

/-- Monotonicity of `polyWeight` in the norm for nonnegative exponents. -/
theorem polyWeight_mono_norm {m : ℝ} (hm : 0 ≤ m) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    polyWeight m x ≤ polyWeight m y := by
  rw [polyWeight_apply, polyWeight_apply]
  exact Real.rpow_le_rpow (by linarith [norm_nonneg x]) (by linarith) hm

/-- Additivity of exponents for `polyWeight`. -/
theorem polyWeight_add (m₁ m₂ : ℝ) (x : E) :
    polyWeight (m₁ + m₂) x = polyWeight m₁ x * polyWeight m₂ x := by
  rw [polyWeight_apply, polyWeight_apply, polyWeight_apply]
  exact Real.rpow_add (by linarith [norm_nonneg x]) m₁ m₂

/-- Negating the exponent inverts `polyWeight`. -/
theorem polyWeight_neg_exp (m : ℝ) (x : E) : polyWeight (-m) x = (polyWeight m x)⁻¹ := by
  rw [polyWeight_apply, polyWeight_apply, Real.rpow_neg (by linarith [norm_nonneg x])]

/-- Continuity of `polyWeight m`. -/
theorem continuous_polyWeight (m : ℝ) : Continuous (polyWeight (E := E) m) := by
  rw [polyWeight_def]
  exact Continuous.rpow (continuous_const.add continuous_norm) continuous_const
    (fun x ↦ Or.inl (by linarith [norm_nonneg x]))

/-- General two-scale polynomial weight
$(1 + \|x\|)^{m_1} \min\!\bigl(1,\, \varepsilon^p (1 + \|x\|)^{m_2}\bigr)$
parameterized by exponents $m_1, m_2, p \in \mathbb{R}$ and scale $\varepsilon \in \mathbb{R}$. -/
def twoScalePolyWeight (m₁ m₂ p ε : ℝ) (x : E) : ℝ :=
  polyWeight m₁ x * min 1 (ε ^ p * polyWeight m₂ x)

/-- Functional unfolding of `twoScalePolyWeight`. -/
theorem twoScalePolyWeight_def (m₁ m₂ p ε : ℝ) :
    twoScalePolyWeight (E := E) m₁ m₂ p ε =
      fun x : E ↦ polyWeight m₁ x * min 1 (ε ^ p * polyWeight m₂ x) := by
  ext x; rw [twoScalePolyWeight]

/-- Pointwise evaluation of `twoScalePolyWeight`. -/
@[simp]
theorem twoScalePolyWeight_apply (m₁ m₂ p ε : ℝ) (x : E) :
    twoScalePolyWeight m₁ m₂ p ε x = polyWeight m₁ x * min 1 (ε ^ p * polyWeight m₂ x) := by
  rw [twoScalePolyWeight]

/-- Strict positivity of `twoScalePolyWeight` for $\varepsilon > 0$. -/
theorem twoScalePolyWeight_pos (m₁ m₂ p : ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 < twoScalePolyWeight m₁ m₂ p ε x := by
  rw [twoScalePolyWeight_apply]
  exact mul_pos (polyWeight_pos m₁ x)
    (lt_min zero_lt_one (mul_pos (Real.rpow_pos_of_pos hε p) (polyWeight_pos m₂ x)))

/-- Nonnegativity of `twoScalePolyWeight` for $\varepsilon \ge 0$. -/
theorem twoScalePolyWeight_nonneg (m₁ m₂ p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ twoScalePolyWeight m₁ m₂ p ε x := by
  rw [twoScalePolyWeight_apply]
  exact mul_nonneg (polyWeight_nonneg m₁ x)
    (le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hε p) (polyWeight_nonneg m₂ x)))

/-- Upper bound by the outer polynomial weight `polyWeight m₁`. -/
theorem twoScalePolyWeight_le_polyWeight (m₁ m₂ p ε : ℝ) (x : E) :
    twoScalePolyWeight m₁ m₂ p ε x ≤ polyWeight m₁ x := by
  rw [twoScalePolyWeight_apply]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (min_le_left (1 : ℝ) (ε ^ p * polyWeight m₂ x)) (polyWeight_nonneg m₁ x)

/-- Upper bound by the scaled combined polynomial weight `ε ^ p * polyWeight (m₁ + m₂)`. -/
theorem twoScalePolyWeight_le_scaled_polyWeight (m₁ m₂ p ε : ℝ) (x : E) :
    twoScalePolyWeight m₁ m₂ p ε x ≤ ε ^ p * polyWeight (m₁ + m₂) x := by
  rw [twoScalePolyWeight_apply, polyWeight_add]
  calc polyWeight m₁ x * min 1 (ε ^ p * polyWeight m₂ x)
      ≤ polyWeight m₁ x * (ε ^ p * polyWeight m₂ x) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (polyWeight_nonneg m₁ x)
    _ = ε ^ p * (polyWeight m₁ x * polyWeight m₂ x) := by ring

/-- Monotonicity of `twoScalePolyWeight` in the first exponent $m_1$ when $\varepsilon \ge 0$. -/
theorem twoScalePolyWeight_mono_fst {m₁ m₁' : ℝ} (hm : m₁ ≤ m₁') (m₂ p : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (x : E) :
    twoScalePolyWeight m₁ m₂ p ε x ≤ twoScalePolyWeight m₁' m₂ p ε x := by
  rw [twoScalePolyWeight_apply, twoScalePolyWeight_apply]
  refine mul_le_mul_of_nonneg_right (polyWeight_mono hm x) ?_
  exact le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hε p) (polyWeight_nonneg m₂ x))

/-- Monotonicity of `twoScalePolyWeight` in the second exponent $m_2$ when $\varepsilon \ge 0$. -/
theorem twoScalePolyWeight_mono_snd (m₁ : ℝ) {m₂ m₂' : ℝ} (hm : m₂ ≤ m₂') (p : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (x : E) :
    twoScalePolyWeight m₁ m₂ p ε x ≤ twoScalePolyWeight m₁ m₂' p ε x := by
  rw [twoScalePolyWeight_apply, twoScalePolyWeight_apply]
  refine mul_le_mul_of_nonneg_left ?_ (polyWeight_nonneg m₁ x)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (polyWeight_mono hm x) (Real.rpow_nonneg hε p))

end Weights

/-! ### 3. Weighted space-time supremum norms -/

section WeightedSupNormOn

variable {E F : Type*} [SeminormedAddCommGroup F]

/-- Boundedness predicate for the weighted space-time supremum norm of `f : E → ℝ → F` on
`D × [0, T]` with weight `w : E → ℝ`. -/
def HasWeightedSupBoundOn (D : Set E) (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) : Prop :=
  ∃ C : ℝ, ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) T, w x * ‖f x t‖ ≤ C

/-- Characterization of `HasWeightedSupBoundOn` via `BddAbove`. -/
theorem hasWeightedSupBoundOn_iff_bddAbove (D : Set E) (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) :
    HasWeightedSupBoundOn D w T f ↔
      BddAbove {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖} := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun _ ⟨x, hx, t, ht, hr⟩ ↦ hr ▸ hC x hx t ht⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, fun x hx t ht ↦ hC ⟨x, hx, t, ht, rfl⟩⟩

/-- General weighted space-time supremum norm on a spatial domain `D : Set E` and time interval
`[0, T]` with spatial weight `w : E → ℝ`:
$$\|f\|_{w, D, T} = \sup\bigl\{w(x)\,\|f(x, t)\| : x \in D,\; t \in [0, T]\bigr\}.$$
Totalized to `0` when $D = \emptyset$, $T < 0$, or the weighted values are unbounded above. -/
def weightedSupNormOn (D : Set E) (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖}

/-- Definitional unfolding of `weightedSupNormOn`. -/
theorem weightedSupNormOn_def (D : Set E) (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) :
    weightedSupNormOn D w T f =
      sSup {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖} := by
  rw [weightedSupNormOn]

/-- On an empty spatial domain, `weightedSupNormOn` equals `0`. -/
@[simp]
theorem weightedSupNormOn_empty (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) :
    weightedSupNormOn (∅ : Set E) w T f = 0 := by
  simp [weightedSupNormOn_def]

/-- When $T < 0$, `[0, T]` is empty and `weightedSupNormOn` equals `0`. -/
theorem weightedSupNormOn_of_lt_zero (D : Set E) (w : E → ℝ) {T : ℝ} (hT : T < 0)
    (f : E → ℝ → F) : weightedSupNormOn D w T f = 0 := by
  have hset : {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x _ t ht _
    linarith [ht.1, ht.2]
  rw [weightedSupNormOn_def, hset, Real.sSup_empty]

/-- Nonnegativity of `weightedSupNormOn` for weights nonnegative on `D`. -/
theorem weightedSupNormOn_nonneg {D : Set E} {w : E → ℝ} (hw : ∀ x ∈ D, 0 ≤ w x) (T : ℝ)
    (f : E → ℝ → F) : 0 ≤ weightedSupNormOn D w T f :=
  Real.sSup_nonneg fun _ ⟨x, hx, _, _, hr⟩ ↦ hr ▸ mul_nonneg (hw x hx) (norm_nonneg _)

/-- The zero function has zero `weightedSupNormOn`. -/
@[simp]
theorem weightedSupNormOn_zero (D : Set E) (w : E → ℝ) (T : ℝ) :
    weightedSupNormOn D w T (fun _ _ ↦ (0 : F)) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, _, hr⟩ ↦ by simp [hr]) le_rfl)
    (Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ by simp [hr])

/-- Negation preserves `weightedSupNormOn`. -/
@[simp]
theorem weightedSupNormOn_neg (D : Set E) (w : E → ℝ) (T : ℝ) (f : E → ℝ → F) :
    weightedSupNormOn D w T (fun x t ↦ -f x t) = weightedSupNormOn D w T f := by
  unfold weightedSupNormOn; congr 1; ext r; simp [norm_neg]

/-- Positive homogeneity of `weightedSupNormOn` under real scalar multiplication. -/
theorem weightedSupNormOn_smul [NormedSpace ℝ F] (D : Set E) (w : E → ℝ) (T c : ℝ)
    (f : E → ℝ → F) :
    weightedSupNormOn D w T (fun x t ↦ c • f x t) = |c| * weightedSupNormOn D w T f := by
  unfold weightedSupNormOn
  have hset :
      {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖c • f x t‖} =
        |c| • {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖} := by
    ext r; simp only [Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨x, hx, t, ht, hr⟩ ↦ ⟨w x * ‖f x t‖, ⟨x, hx, t, ht, rfl⟩, by
        rw [hr, norm_smul, Real.norm_eq_abs]; ring⟩,
      fun ⟨_, ⟨x, hx, t, ht, rfl⟩, hr⟩ ↦ ⟨x, hx, t, ht, by
        rw [← hr, norm_smul, Real.norm_eq_abs]; ring⟩⟩
  rw [hset, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Pointwise lower bound by `weightedSupNormOn` under a uniform upper bound. -/
theorem le_weightedSupNormOn {D : Set E} {w : E → ℝ} {T : ℝ} {f : E → ℝ → F}
    (hbdd : HasWeightedSupBoundOn D w T f)
    {x : E} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    w x * ‖f x t‖ ≤ weightedSupNormOn D w T f := by
  refine le_csSup ?_ ⟨x, hx, t, ht, rfl⟩
  exact (hasWeightedSupBoundOn_iff_bddAbove D w T f).mp hbdd

/-- Uniform upper bound criterion for `weightedSupNormOn`. -/
theorem weightedSupNormOn_le {D : Set E} {w : E → ℝ} {T C : ℝ} {f : E → ℝ → F} (hC : 0 ≤ C)
    (hf : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) T, w x * ‖f x t‖ ≤ C) :
    weightedSupNormOn D w T f ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx, t, ht, hr⟩ ↦ hr ▸ hf x hx t ht) hC

/-- Triangle inequality for `weightedSupNormOn` on bounded pairs. -/
theorem weightedSupNormOn_add_le {D : Set E} {w : E → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) {T : ℝ} {f g : E → ℝ → F}
    (hf : HasWeightedSupBoundOn D w T f) (hg : HasWeightedSupBoundOn D w T g) :
    weightedSupNormOn D w T (fun x t ↦ f x t + g x t) ≤
      weightedSupNormOn D w T f + weightedSupNormOn D w T g := by
  refine weightedSupNormOn_le
    (add_nonneg (weightedSupNormOn_nonneg hw T f) (weightedSupNormOn_nonneg hw T g))
    fun x hx t ht ↦ ?_
  calc w x * ‖f x t + g x t‖
      ≤ w x * (‖f x t‖ + ‖g x t‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw x hx)
    _ = w x * ‖f x t‖ + w x * ‖g x t‖ := mul_add _ _ _
    _ ≤ weightedSupNormOn D w T f + weightedSupNormOn D w T g :=
        add_le_add (le_weightedSupNormOn hf hx ht) (le_weightedSupNormOn hg hx ht)

/-- Triangle inequality for differences under `weightedSupNormOn`. -/
theorem weightedSupNormOn_sub_le {D : Set E} {w : E → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) {T : ℝ} {f g : E → ℝ → F}
    (hf : HasWeightedSupBoundOn D w T f) (hg : HasWeightedSupBoundOn D w T g) :
    weightedSupNormOn D w T (fun x t ↦ f x t - g x t) ≤
      weightedSupNormOn D w T f + weightedSupNormOn D w T g := by
  have hg_neg : HasWeightedSupBoundOn D w T (fun x t ↦ -g x t) := by
    rcases hg with ⟨C, hC⟩
    exact ⟨C, fun x hx t ht ↦ by simpa [norm_neg] using hC x hx t ht⟩
  simpa only [sub_eq_add_neg, weightedSupNormOn_neg] using weightedSupNormOn_add_le hw hf hg_neg

/-- Monotonicity of `weightedSupNormOn` under domain inclusion. -/
theorem weightedSupNormOn_mono_domain {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂) {w : E → ℝ}
    (hw : ∀ x ∈ D₂, 0 ≤ w x) {T : ℝ} {f : E → ℝ → F}
    (hbdd : HasWeightedSupBoundOn D₂ w T f) :
    weightedSupNormOn D₁ w T f ≤ weightedSupNormOn D₂ w T f :=
  weightedSupNormOn_le (weightedSupNormOn_nonneg hw T f)
    fun _ hx _ ht ↦ le_weightedSupNormOn hbdd (hsub hx) ht

/-- Monotonicity of `weightedSupNormOn` under pointwise weight comparison. -/
theorem weightedSupNormOn_mono_weight {D : Set E} {w₁ w₂ : E → ℝ}
    (hw₂ : ∀ x ∈ D, 0 ≤ w₂ x) (hle : ∀ x ∈ D, w₁ x ≤ w₂ x) {T : ℝ} {f : E → ℝ → F}
    (hbdd : HasWeightedSupBoundOn D w₂ T f) :
    weightedSupNormOn D w₁ T f ≤ weightedSupNormOn D w₂ T f := by
  refine weightedSupNormOn_le (weightedSupNormOn_nonneg hw₂ T f) fun x hx t ht ↦ ?_
  exact (mul_le_mul_of_nonneg_right (hle x hx) (norm_nonneg _)).trans
    (le_weightedSupNormOn hbdd hx ht)

/-- Monotonicity of `weightedSupNormOn` in the time horizon $T$. -/
theorem weightedSupNormOn_mono_time (D : Set E) {w : E → ℝ} (hw : ∀ x ∈ D, 0 ≤ w x)
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {f : E → ℝ → F} (hbdd : HasWeightedSupBoundOn D w T₂ f) :
    weightedSupNormOn D w T₁ f ≤ weightedSupNormOn D w T₂ f :=
  weightedSupNormOn_le (weightedSupNormOn_nonneg hw T₂ f)
    fun _ hx _ ht ↦ le_weightedSupNormOn hbdd hx ⟨ht.1, ht.2.trans hT⟩

/-- Scaling the weight by a nonnegative constant $c \ge 0$ scales `weightedSupNormOn` by $c$. -/
theorem weightedSupNormOn_const_mul_weight (D : Set E) (w : E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (T : ℝ) (f : E → ℝ → F) :
    weightedSupNormOn D (fun x ↦ c * w x) T f = c * weightedSupNormOn D w T f := by
  unfold weightedSupNormOn
  have hset :
      {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = c * w x * ‖f x t‖} =
        c • {r : ℝ | ∃ x ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) T, r = w x * ‖f x t‖} := by
    ext r; simp only [Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨x, hx, t, ht, hr⟩ ↦ ⟨w x * ‖f x t‖, ⟨x, hx, t, ht, rfl⟩, by linarith⟩,
      fun ⟨_, ⟨x, hx, t, ht, rfl⟩, hr⟩ ↦ ⟨x, hx, t, ht, by linarith⟩⟩
  rw [hset, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

end WeightedSupNormOn

section WeightedSupNorm

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Global polynomial-weighted space-time supremum norm
$\sup_{y \in E,\, t \in [0, T]} (1 + \|y\|)^m \|f(y, t)\|$. -/
def weightedSupNorm (m T : ℝ) (f : E → ℝ → F) : ℝ :=
  weightedSupNormOn Set.univ (polyWeight m) T f

/-- Definitional unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def (m T : ℝ) (f : E → ℝ → F) :
    weightedSupNorm m T f = weightedSupNormOn Set.univ (polyWeight m) T f := by
  rw [weightedSupNorm]

/-- Nonnegativity of `weightedSupNorm`. -/
theorem weightedSupNorm_nonneg (m T : ℝ) (f : E → ℝ → F) : 0 ≤ weightedSupNorm m T f :=
  weightedSupNormOn_nonneg (fun y _ ↦ polyWeight_nonneg m y) T f

/-- Vanishing of `weightedSupNorm` on the zero function. -/
@[simp]
theorem weightedSupNorm_zero (m T : ℝ) :
    weightedSupNorm (E := E) (F := F) m T (fun _ _ ↦ 0) = 0 :=
  weightedSupNormOn_zero Set.univ (polyWeight m) T

/-- Negation invariance of `weightedSupNorm`. -/
@[simp]
theorem weightedSupNorm_neg (m T : ℝ) (f : E → ℝ → F) :
    weightedSupNorm m T (fun y t ↦ -f y t) = weightedSupNorm m T f :=
  weightedSupNormOn_neg Set.univ (polyWeight m) T f

/-- Positive homogeneity of `weightedSupNorm` under real scalar multiplication. -/
theorem weightedSupNorm_smul [NormedSpace ℝ F] (m T c : ℝ) (f : E → ℝ → F) :
    weightedSupNorm m T (fun y t ↦ c • f y t) = |c| * weightedSupNorm m T f :=
  weightedSupNormOn_smul Set.univ (polyWeight m) T c f

/-- Pointwise lower bound for `weightedSupNorm`. -/
theorem le_weightedSupNorm {m T : ℝ} {f : E → ℝ → F}
    (hbdd : ∃ C, ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m y * ‖f y t‖ ≤ C)
    (y : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    polyWeight m y * ‖f y t‖ ≤ weightedSupNorm m T f :=
  le_weightedSupNormOn
    (by rcases hbdd with ⟨C, hC⟩; exact ⟨C, fun y _ t ht ↦ hC y t ht⟩)
    (Set.mem_univ y) ht

/-- Uniform upper bound criterion for `weightedSupNorm`. -/
theorem weightedSupNorm_le {m T C : ℝ} {f : E → ℝ → F} (hC : 0 ≤ C)
    (hf : ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m y * ‖f y t‖ ≤ C) :
    weightedSupNorm m T f ≤ C :=
  weightedSupNormOn_le hC (fun y _ t ht ↦ hf y t ht)

/-- Triangle inequality for `weightedSupNorm`. -/
theorem weightedSupNorm_add_le {m T : ℝ} {f g : E → ℝ → F}
    (hf : ∃ C, ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m y * ‖f y t‖ ≤ C)
    (hg : ∃ C, ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m y * ‖g y t‖ ≤ C) :
    weightedSupNorm m T (fun y t ↦ f y t + g y t) ≤
      weightedSupNorm m T f + weightedSupNorm m T g :=
  weightedSupNormOn_add_le (fun y _ ↦ polyWeight_nonneg m y)
    (by rcases hf with ⟨C, hC⟩; exact ⟨C, fun y _ t ht ↦ hC y t ht⟩)
    (by rcases hg with ⟨C, hC⟩; exact ⟨C, fun y _ t ht ↦ hC y t ht⟩)

/-- Any domain-restricted polynomial-weighted supremum norm is bounded by `weightedSupNorm`. -/
theorem weightedSupNormOn_polyWeight_le_weightedSupNorm (D : Set E) {m T : ℝ} {f : E → ℝ → F}
    (hbdd : ∃ C, ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m y * ‖f y t‖ ≤ C) :
    weightedSupNormOn D (polyWeight m) T f ≤ weightedSupNorm m T f :=
  weightedSupNormOn_mono_domain (Set.subset_univ D) (fun y _ ↦ polyWeight_nonneg m y)
    (by rcases hbdd with ⟨C, hC⟩; exact ⟨C, fun y _ t ht ↦ hC y t ht⟩)

/-- Monotonicity of `weightedSupNorm` in the polynomial exponent $m$. -/
theorem weightedSupNorm_mono_exponent {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (T : ℝ) {f : E → ℝ → F}
    (hbdd : ∃ C, ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T, polyWeight m₂ y * ‖f y t‖ ≤ C) :
    weightedSupNorm m₁ T f ≤ weightedSupNorm m₂ T f :=
  weightedSupNormOn_mono_weight (fun y _ ↦ polyWeight_nonneg m₂ y)
    (fun y _ ↦ polyWeight_mono hm y)
    (by rcases hbdd with ⟨C, hC⟩; exact ⟨C, fun y _ t ht ↦ hC y t ht⟩)

/-- Two-scale polynomial-weighted supremum norm is bounded by the `polyWeight m₁` supremum norm. -/
theorem weightedSupNormOn_twoScalePolyWeight_le (D : Set E) {m₁ m₂ p ε T : ℝ} {f : E → ℝ → F}
    (hbdd : HasWeightedSupBoundOn D (polyWeight m₁) T f) :
    weightedSupNormOn D (twoScalePolyWeight m₁ m₂ p ε) T f ≤
      weightedSupNormOn D (polyWeight m₁) T f :=
  weightedSupNormOn_mono_weight (fun x _ ↦ polyWeight_nonneg m₁ x)
    (fun x _ ↦ twoScalePolyWeight_le_polyWeight m₁ m₂ p ε x) hbdd

/-- Two-scale polynomial-weighted supremum norm is bounded by
`ε ^ p * weightedSupNormOn D (polyWeight (m₁ + m₂)) T f` when $\varepsilon \ge 0$. -/
theorem weightedSupNormOn_twoScalePolyWeight_le_scaled (D : Set E) {m₁ m₂ p ε T : ℝ}
    (hε : 0 ≤ ε) {f : E → ℝ → F}
    (hbdd : HasWeightedSupBoundOn D (polyWeight (m₁ + m₂)) T f) :
    weightedSupNormOn D (twoScalePolyWeight m₁ m₂ p ε) T f ≤
      ε ^ p * weightedSupNormOn D (polyWeight (m₁ + m₂)) T f := by
  have hεp : 0 ≤ ε ^ p := Real.rpow_nonneg hε p
  have hbdd' : HasWeightedSupBoundOn D (fun x ↦ ε ^ p * polyWeight (m₁ + m₂) x) T f := by
    rcases hbdd with ⟨C, hC⟩
    refine ⟨ε ^ p * C, fun x hx t ht ↦ ?_⟩
    calc ε ^ p * polyWeight (m₁ + m₂) x * ‖f x t‖
        = ε ^ p * (polyWeight (m₁ + m₂) x * ‖f x t‖) := by ring
      _ ≤ ε ^ p * C := mul_le_mul_of_nonneg_left (hC x hx t ht) hεp
  calc weightedSupNormOn D (twoScalePolyWeight m₁ m₂ p ε) T f
      ≤ weightedSupNormOn D (fun x ↦ ε ^ p * polyWeight (m₁ + m₂) x) T f :=
        weightedSupNormOn_mono_weight
          (fun x _ ↦ mul_nonneg hεp (polyWeight_nonneg (m₁ + m₂) x))
          (fun x _ ↦ twoScalePolyWeight_le_scaled_polyWeight m₁ m₂ p ε x) hbdd'
    _ = ε ^ p * weightedSupNormOn D (polyWeight (m₁ + m₂)) T f :=
        weightedSupNormOn_const_mul_weight D (polyWeight (m₁ + m₂)) hεp T f

end WeightedSupNorm

/-! ### 4. Local Hölder seminorms -/

section LocalHolder

variable {E F : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Local $\sigma$-Hölder seminorm of `f : E → F` on the open ball $B_r(y)$ of radius $r$. -/
def localHolderSeminorm (σ r : ℝ) (f : E → F) (y : E) : ℝ :=
  sSup {q : ℝ | ∃ y₁ ∈ Metric.ball y r, ∃ y₂ ∈ Metric.ball y r,
    y₁ ≠ y₂ ∧ q = ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ}

/-- Definitional unfolding of `localHolderSeminorm`. -/
theorem localHolderSeminorm_def (σ r : ℝ) (f : E → F) (y : E) :
    localHolderSeminorm σ r f y =
      sSup {q : ℝ | ∃ y₁ ∈ Metric.ball y r, ∃ y₂ ∈ Metric.ball y r,
        y₁ ≠ y₂ ∧ q = ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ} := by
  rw [localHolderSeminorm]

/-- When the radius $r \le 0$, $B_r(y) = \emptyset$ and `localHolderSeminorm` equals `0`. -/
theorem localHolderSeminorm_of_nonpos_radius (σ : ℝ) {r : ℝ} (hr : r ≤ 0) (f : E → F) (y : E) :
    localHolderSeminorm σ r f y = 0 := by
  have hball : Metric.ball y r = ∅ := Metric.ball_eq_empty.mpr hr
  simp [localHolderSeminorm_def, hball]

/-- Nonnegativity of `localHolderSeminorm`. -/
theorem localHolderSeminorm_nonneg (σ r : ℝ) (f : E → F) (y : E) :
    0 ≤ localHolderSeminorm σ r f y := by
  rw [localHolderSeminorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hq⟩ ↦
    hq ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) σ)

/-- Constant functions have zero `localHolderSeminorm`. -/
@[simp]
theorem localHolderSeminorm_const (σ r : ℝ) (c : F) (y : E) :
    localHolderSeminorm σ r (fun _ ↦ c) y = 0 := by
  refine le_antisymm ?_ (localHolderSeminorm_nonneg σ r _ y)
  rw [localHolderSeminorm_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, hq⟩ ↦ by simp [hq]) le_rfl

/-- The zero function has zero `localHolderSeminorm`. -/
theorem localHolderSeminorm_zero (σ r : ℝ) (y : E) :
    localHolderSeminorm σ r (fun _ : E ↦ (0 : F)) y = 0 :=
  localHolderSeminorm_const σ r 0 y

/-- Negation invariance of `localHolderSeminorm`. -/
@[simp]
theorem localHolderSeminorm_neg (σ r : ℝ) (f : E → F) (y : E) :
    localHolderSeminorm σ r (fun p ↦ -f p) y = localHolderSeminorm σ r f y := by
  rw [localHolderSeminorm_def, localHolderSeminorm_def]
  congr 1; ext q
  constructor <;> rintro ⟨y₁, h₁, y₂, h₂, hne, rfl⟩ <;>
    exact ⟨y₁, h₁, y₂, h₂, hne, by rw [show -f y₁ - -f y₂ = -(f y₁ - f y₂) by abel, norm_neg]⟩

/-- Adding a constant leaves `localHolderSeminorm` unchanged. -/
theorem localHolderSeminorm_add_const (σ r : ℝ) (f : E → F) (c : F) (y : E) :
    localHolderSeminorm σ r (fun p ↦ f p + c) y = localHolderSeminorm σ r f y := by
  rw [localHolderSeminorm_def, localHolderSeminorm_def]
  congr 1; ext q
  constructor <;> rintro ⟨y₁, h₁, y₂, h₂, hne, rfl⟩ <;>
    exact ⟨y₁, h₁, y₂, h₂, hne, by simp [add_sub_add_right_eq_sub]⟩

/-- Positive homogeneity of `localHolderSeminorm` under real scalar multiplication. -/
theorem localHolderSeminorm_smul [NormedSpace ℝ F] (σ r c : ℝ) (f : E → F) (y : E) :
    localHolderSeminorm σ r (fun p ↦ c • f p) y = |c| * localHolderSeminorm σ r f y := by
  rw [localHolderSeminorm_def, localHolderSeminorm_def]
  have hset :
      {q : ℝ | ∃ y₁ ∈ Metric.ball y r, ∃ y₂ ∈ Metric.ball y r,
        y₁ ≠ y₂ ∧ q = ‖c • f y₁ - c • f y₂‖ / ‖y₁ - y₂‖ ^ σ} =
        |c| • {q : ℝ | ∃ y₁ ∈ Metric.ball y r, ∃ y₂ ∈ Metric.ball y r,
          y₁ ≠ y₂ ∧ q = ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ} := by
    ext q; simp only [Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨y₁, h₁, y₂, h₂, hne, hq⟩ ↦
        ⟨‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ, ⟨y₁, h₁, y₂, h₂, hne, rfl⟩, by
          rw [hq, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]⟩,
      fun ⟨_, ⟨y₁, h₁, y₂, h₂, hne, rfl⟩, hq⟩ ↦
        ⟨y₁, h₁, y₂, h₂, hne, by
          rw [← hq, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]⟩⟩
  rw [hset, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Pointwise difference-quotient lower bound for `localHolderSeminorm`. -/
theorem le_localHolderSeminorm {σ r : ℝ} {f : E → F} {y : E}
    (hbdd : ∃ C, ∀ y₁ ∈ Metric.ball y r, ∀ y₂ ∈ Metric.ball y r,
      y₁ ≠ y₂ → ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ C)
    {y₁ y₂ : E} (h₁ : y₁ ∈ Metric.ball y r) (h₂ : y₂ ∈ Metric.ball y r) (hne : y₁ ≠ y₂) :
    ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ localHolderSeminorm σ r f y := by
  rw [localHolderSeminorm_def]
  rcases hbdd with ⟨C, hC⟩
  exact le_csSup ⟨C, fun _ ⟨u₁, hu₁, u₂, hu₂, hne', hq⟩ ↦ hq ▸ hC u₁ hu₁ u₂ hu₂ hne'⟩
    ⟨y₁, h₁, y₂, h₂, hne, rfl⟩

/-- Uniform upper bound criterion for `localHolderSeminorm`. -/
theorem localHolderSeminorm_le {σ r C : ℝ} {f : E → F} {y : E} (hC : 0 ≤ C)
    (hf : ∀ y₁ ∈ Metric.ball y r, ∀ y₂ ∈ Metric.ball y r,
      y₁ ≠ y₂ → ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ C) :
    localHolderSeminorm σ r f y ≤ C := by
  rw [localHolderSeminorm_def]
  exact Real.sSup_le (fun _ ⟨y₁, h₁, y₂, h₂, hne, hq⟩ ↦ hq ▸ hf y₁ h₁ y₂ h₂ hne) hC

/-- Triangle inequality for `localHolderSeminorm` on locally $\sigma$-Hölder bounded pairs. -/
theorem localHolderSeminorm_add_le {σ r : ℝ} {f g : E → F} {y : E}
    (hf : ∃ C, ∀ y₁ ∈ Metric.ball y r, ∀ y₂ ∈ Metric.ball y r,
      y₁ ≠ y₂ → ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ C)
    (hg : ∃ C, ∀ y₁ ∈ Metric.ball y r, ∀ y₂ ∈ Metric.ball y r,
      y₁ ≠ y₂ → ‖g y₁ - g y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ C) :
    localHolderSeminorm σ r (fun p ↦ f p + g p) y ≤
      localHolderSeminorm σ r f y + localHolderSeminorm σ r g y := by
  refine localHolderSeminorm_le
    (add_nonneg (localHolderSeminorm_nonneg σ r f y) (localHolderSeminorm_nonneg σ r g y))
    fun y₁ h₁ y₂ h₂ hne ↦ ?_
  have hden : 0 ≤ ‖y₁ - y₂‖ ^ σ := Real.rpow_nonneg (norm_nonneg _) σ
  calc ‖(f y₁ + g y₁) - (f y₂ + g y₂)‖ / ‖y₁ - y₂‖ ^ σ
      = ‖(f y₁ - f y₂) + (g y₁ - g y₂)‖ / ‖y₁ - y₂‖ ^ σ := by
        rw [show (f y₁ + g y₁) - (f y₂ + g y₂) = (f y₁ - f y₂) + (g y₁ - g y₂) by abel]
    _ ≤ (‖f y₁ - f y₂‖ + ‖g y₁ - g y₂‖) / ‖y₁ - y₂‖ ^ σ :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hden
    _ = ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ + ‖g y₁ - g y₂‖ / ‖y₁ - y₂‖ ^ σ := add_div _ _ _
    _ ≤ localHolderSeminorm σ r f y + localHolderSeminorm σ r g y :=
        add_le_add (le_localHolderSeminorm hf h₁ h₂ hne) (le_localHolderSeminorm hg h₁ h₂ hne)

/-- Monotonicity of `localHolderSeminorm` in the ball radius $r$. -/
theorem localHolderSeminorm_mono_radius {σ r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {f : E → F} {y : E}
    (hbdd : ∃ C, ∀ y₁ ∈ Metric.ball y r₂, ∀ y₂ ∈ Metric.ball y r₂,
      y₁ ≠ y₂ → ‖f y₁ - f y₂‖ / ‖y₁ - y₂‖ ^ σ ≤ C) :
    localHolderSeminorm σ r₁ f y ≤ localHolderSeminorm σ r₂ f y :=
  localHolderSeminorm_le (localHolderSeminorm_nonneg σ r₂ f y) fun _ h₁ _ h₂ hne ↦
    le_localHolderSeminorm hbdd (Metric.ball_subset_ball hr h₁) (Metric.ball_subset_ball hr h₂) hne

end LocalHolder

/-! ### 5. Weighted $C^1$ space-time norms -/

section WeightedC1SupNormOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weighted $C^1$ space-time norm on a spatial domain `D : Set E` and time interval `[0, T]` with
zeroth-order weight `w₀` and gradient weight `w₁`:
$$\|u\|_{C^1(D; w_0, w_1, T)} = \|u\|_{w_0, D, T} + \|D_x u\|_{w_1, D, T}.$$ -/
def weightedC1SupNormOn (D : Set E) (w₀ w₁ : E → ℝ) (T : ℝ) (u : E → ℝ → F) : ℝ :=
  weightedSupNormOn D w₀ T u +
    weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x)

/-- Definitional unfolding of `weightedC1SupNormOn`. -/
theorem weightedC1SupNormOn_def (D : Set E) (w₀ w₁ : E → ℝ) (T : ℝ) (u : E → ℝ → F) :
    weightedC1SupNormOn D w₀ w₁ T u =
      weightedSupNormOn D w₀ T u +
        weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x) := by
  rw [weightedC1SupNormOn]

/-- Nonnegativity of `weightedC1SupNormOn` when both weights are nonnegative on `D`. -/
theorem weightedC1SupNormOn_nonneg {D : Set E} {w₀ w₁ : E → ℝ}
    (hw₀ : ∀ x ∈ D, 0 ≤ w₀ x) (hw₁ : ∀ x ∈ D, 0 ≤ w₁ x) (T : ℝ) (u : E → ℝ → F) :
    0 ≤ weightedC1SupNormOn D w₀ w₁ T u :=
  add_nonneg (weightedSupNormOn_nonneg hw₀ T u) (weightedSupNormOn_nonneg hw₁ T _)

/-- Domination of the zeroth-order weighted norm by `weightedC1SupNormOn`. -/
theorem weightedSupNormOn_le_weightedC1SupNormOn {D : Set E} (w₀ : E → ℝ) {w₁ : E → ℝ}
    (hw₁ : ∀ x ∈ D, 0 ≤ w₁ x) (T : ℝ) (u : E → ℝ → F) :
    weightedSupNormOn D w₀ T u ≤ weightedC1SupNormOn D w₀ w₁ T u :=
  le_add_of_nonneg_right (weightedSupNormOn_nonneg hw₁ T _)

/-- Domination of the derivative weighted norm by `weightedC1SupNormOn`. -/
theorem weightedSupNormOn_fderiv_le_weightedC1SupNormOn {D : Set E} {w₀ : E → ℝ}
    (hw₀ : ∀ x ∈ D, 0 ≤ w₀ x) (w₁ : E → ℝ) (T : ℝ) (u : E → ℝ → F) :
    weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x) ≤
      weightedC1SupNormOn D w₀ w₁ T u :=
  le_add_of_nonneg_left (weightedSupNormOn_nonneg hw₀ T u)

/-- Vanishing of `weightedC1SupNormOn` on the zero function. -/
@[simp]
theorem weightedC1SupNormOn_zero (D : Set E) (w₀ w₁ : E → ℝ) (T : ℝ) :
    weightedC1SupNormOn D w₀ w₁ T (fun _ _ ↦ (0 : F)) = 0 := by
  rw [weightedC1SupNormOn_def, weightedSupNormOn_zero, zero_add]
  have hfd : (fun (x : E) (_ : ℝ) ↦ fderiv ℝ (fun _ : E ↦ (0 : F)) x) = fun _ _ ↦ 0 := by
    ext x v; simp
  rw [hfd, weightedSupNormOn_zero]

/-- Negation invariance of `weightedC1SupNormOn`. -/
@[simp]
theorem weightedC1SupNormOn_neg (D : Set E) (w₀ w₁ : E → ℝ) (T : ℝ) (u : E → ℝ → F) :
    weightedC1SupNormOn D w₀ w₁ T (fun x t ↦ -u x t) = weightedC1SupNormOn D w₀ w₁ T u := by
  rw [weightedC1SupNormOn_def, weightedC1SupNormOn_def, weightedSupNormOn_neg]
  congr 1
  have hfd : (fun x t ↦ fderiv ℝ (fun p ↦ -u p t) x) =
      fun x t ↦ -(fderiv ℝ (fun p ↦ u p t) x) := by
    ext x t v
    exact congrArg (· v) (fderiv_fun_neg (𝕜 := ℝ) (f := fun p ↦ u p t) (x := x))
  rw [hfd, weightedSupNormOn_neg]

/-- Positive homogeneity of `weightedC1SupNormOn` under real scalar multiplication. -/
theorem weightedC1SupNormOn_smul (D : Set E) (w₀ w₁ : E → ℝ) (T c : ℝ) (u : E → ℝ → F) :
    weightedC1SupNormOn D w₀ w₁ T (fun x t ↦ c • u x t) =
      |c| * weightedC1SupNormOn D w₀ w₁ T u := by
  rw [weightedC1SupNormOn_def, weightedC1SupNormOn_def, weightedSupNormOn_smul]
  have hfd : (fun x t ↦ fderiv ℝ (fun p ↦ c • u p t) x) =
      fun x t ↦ c • fderiv ℝ (fun p ↦ u p t) x := by
    ext x t v
    exact DFunLike.congr_fun
      (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun p ↦ u p t) c) x) v
  rw [hfd, weightedSupNormOn_smul, mul_add]

/-- Triangle inequality for `weightedC1SupNormOn` on spatially differentiable bounded pairs. -/
theorem weightedC1SupNormOn_add_le {D : Set E} {w₀ w₁ : E → ℝ}
    (hw₀ : ∀ x ∈ D, 0 ≤ w₀ x) (hw₁ : ∀ x ∈ D, 0 ≤ w₁ x) {T : ℝ} {u v : E → ℝ → F}
    (hu_diff : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ (fun p ↦ u p t) x)
    (hv_diff : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ (fun p ↦ v p t) x)
    (hu₀ : HasWeightedSupBoundOn D w₀ T u) (hv₀ : HasWeightedSupBoundOn D w₀ T v)
    (hu₁ : HasWeightedSupBoundOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x))
    (hv₁ : HasWeightedSupBoundOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ v p t) x)) :
    weightedC1SupNormOn D w₀ w₁ T (fun x t ↦ u x t + v x t) ≤
      weightedC1SupNormOn D w₀ w₁ T u + weightedC1SupNormOn D w₀ w₁ T v := by
  have h0 : weightedSupNormOn D w₀ T (fun x t ↦ u x t + v x t) ≤
      weightedSupNormOn D w₀ T u + weightedSupNormOn D w₀ T v :=
    weightedSupNormOn_add_le hw₀ hu₀ hv₀
  have h1 : weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t + v p t) x) ≤
      weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x) +
        weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ v p t) x) := by
    refine weightedSupNormOn_le
      (add_nonneg (weightedSupNormOn_nonneg hw₁ T _) (weightedSupNormOn_nonneg hw₁ T _))
      fun x hx t ht ↦ ?_
    rw [fderiv_fun_add (hu_diff x hx t ht) (hv_diff x hx t ht)]
    calc w₁ x * ‖fderiv ℝ (fun p ↦ u p t) x + fderiv ℝ (fun p ↦ v p t) x‖
        ≤ w₁ x * (‖fderiv ℝ (fun p ↦ u p t) x‖ + ‖fderiv ℝ (fun p ↦ v p t) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw₁ x hx)
      _ = w₁ x * ‖fderiv ℝ (fun p ↦ u p t) x‖ + w₁ x * ‖fderiv ℝ (fun p ↦ v p t) x‖ :=
          mul_add _ _ _
      _ ≤ weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ u p t) x) +
            weightedSupNormOn D w₁ T (fun x t ↦ fderiv ℝ (fun p ↦ v p t) x) :=
          add_le_add (le_weightedSupNormOn hu₁ hx ht) (le_weightedSupNormOn hv₁ hx ht)
  rw [weightedC1SupNormOn_def, weightedC1SupNormOn_def, weightedC1SupNormOn_def]
  linarith

end WeightedC1SupNormOn

/-! ### 6. Concrete non-vacuity evaluations -/

section ConcreteEvaluations

/-- Concrete evaluation `smoothCutoff 1 0 = 1`. -/
theorem smoothCutoff_one_zero : smoothCutoff 1 0 = 1 :=
  smoothCutoff_eq_one_of_le zero_lt_one zero_le_one

/-- Concrete evaluation `smoothCutoff 1 2 = 0`. -/
theorem smoothCutoff_one_two : smoothCutoff 1 2 = 0 :=
  smoothCutoff_eq_zero_of_ge zero_lt_one (by norm_num)

/-- Concrete evaluation of `radialCutoff` at the center in `EuclideanSpace ℝ (Fin 2)`. -/
theorem radialCutoff_euclideanTwo_self :
    radialCutoff 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 :=
  radialCutoff_eq_one_of_norm_le zero_lt_one (by simp)

/-- Concrete evaluation of `radialCutoff` outside radius `2` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem radialCutoff_euclideanTwo_far :
    radialCutoff 1 (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • EuclideanSpace.single 0 1) = 0 := by
  refine radialCutoff_eq_zero_of_norm_ge zero_lt_one ?_
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

/-- Concrete evaluation of `weightedSupNorm` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem weightedSupNorm_inv_polyWeight :
    weightedSupNorm (E := EuclideanSpace ℝ (Fin 2)) 2 1 (fun y _ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) = 1 := by
  have hval : ∀ y : EuclideanSpace ℝ (Fin 2), polyWeight 2 y * ‖(1 + ‖y‖) ^ (-2 : ℝ)‖ = 1 :=
    fun y ↦ by
      have hpos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      rw [polyWeight_apply, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]
      norm_num
  refine le_antisymm (weightedSupNorm_le zero_le_one fun y _ _ ↦ (hval y).le) ?_
  simpa only [hval 0] using le_weightedSupNorm (m := 2) (T := 1)
    (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ fun _ : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ))
    ⟨1, fun y _ _ ↦ (hval y).le⟩ 0 ⟨le_rfl, zero_le_one⟩

/-- Concrete evaluation of `weightedSupNormOn` on the open half-plane in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem weightedSupNormOn_halfPlane_inv_polyWeight :
    weightedSupNormOn {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} (polyWeight 2) 1
      (fun x _ ↦ (1 + ‖x‖) ^ (-2 : ℝ)) = 1 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  have hval : ∀ x : EuclideanSpace ℝ (Fin 2), polyWeight 2 x * ‖(1 + ‖x‖) ^ (-2 : ℝ)‖ = 1 :=
    fun x ↦ by
      have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      rw [polyWeight_apply, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]
      norm_num
  refine le_antisymm (weightedSupNormOn_le zero_le_one fun x _ _ _ ↦ (hval x).le) ?_
  have hx0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ D := by simp [D]
  simpa only [hval (EuclideanSpace.single 0 1)] using le_weightedSupNormOn (D := D)
    (w := polyWeight 2) (T := 1)
    (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : ℝ ↦ (1 + ‖x‖) ^ (-2 : ℝ))
    ⟨1, fun x _ _ _ ↦ (hval x).le⟩ hx0 ⟨le_rfl, zero_le_one⟩

/-- Concrete evaluation of `localHolderSeminorm` for the identity map on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem localHolderSeminorm_id :
    localHolderSeminorm (E := EuclideanSpace ℝ (Fin 2)) 1 1 id 0 = 1 := by
  have hq : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ →
      ‖id y₁ - id y₂‖ / ‖y₁ - y₂‖ ^ (1 : ℝ) = 1 := fun y₁ y₂ hne ↦ by
    have hp : ‖y₁ - y₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    simp [Real.rpow_one, div_self hp]
  refine le_antisymm (localHolderSeminorm_le zero_le_one fun y₁ _ y₂ _ hne ↦ (hq y₁ y₂ hne).le) ?_
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  let p₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have h1 : p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp only [p₁, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single]
    norm_num
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ p₁ := by
    intro h
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [p₁] at hcoord
  simpa only [hq 0 p₁ hne] using le_localHolderSeminorm (σ := 1) (r := 1) (f := id)
    (y := (0 : EuclideanSpace ℝ (Fin 2))) ⟨1, fun y₁ _ y₂ _ hne' ↦ (hq y₁ y₂ hne').le⟩ h0 h1 hne

/-- Concrete evaluation of `weightedC1SupNormOn` on the constant function `1` over the open
half-plane in `EuclideanSpace ℝ (Fin 2)`. -/
theorem weightedC1SupNormOn_const_one :
    weightedC1SupNormOn {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
      (polyWeight 0) (polyWeight 1) 1 (fun _ _ ↦ (1 : ℝ)) = 1 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  rw [weightedC1SupNormOn_def]
  have h0 : weightedSupNormOn D (polyWeight 0) 1 (fun _ _ ↦ (1 : ℝ)) = 1 := by
    refine le_antisymm (weightedSupNormOn_le zero_le_one fun _ _ _ _ ↦ by simp) ?_
    have hx0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ D := by simp [D]
    simpa using le_weightedSupNormOn (D := D) (w := polyWeight 0) (T := 1)
      (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ fun _ : ℝ ↦ (1 : ℝ))
      ⟨1, fun _ _ _ _ ↦ by simp⟩ hx0 ⟨le_rfl, zero_le_one⟩
  have h1 : weightedSupNormOn D (polyWeight 1) 1
      (fun x _ ↦ fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x) = 0 := by
    have hfd : (fun (x : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
        fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x) = fun _ _ ↦ 0 := by
      ext x v; simp
    rw [hfd, weightedSupNormOn_zero]
  rw [h0, h1, add_zero]

end ConcreteEvaluations

end PaperLib.Analysis.PDE.VortexRing
