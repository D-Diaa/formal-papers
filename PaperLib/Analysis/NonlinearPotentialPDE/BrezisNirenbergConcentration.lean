/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Geometry.GeometricFlowsMinMax.MinMaxWidth
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.Variational.BanachMountainPass
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Aubin–Talenti Bubbles, Sub-Threshold Critical Palais–Smale Compactness, and Pohozaev Identities

This module develops variational and elliptic PDE foundations for critical Sobolev problems in
dimension `n ≥ 3` under standard Lean axioms, combining Aubin–Talenti extremal bubbles, the
Brezis–Nirenberg variational functional and Nehari identities, sub-threshold critical Palais–Smale
defect compactness with the Banach mountain-pass theorem, and the arbitrary-dimension Pohozaev
ball identity and non-existence theorem for `λ ≤ 0`.

## Main definitions

* `PaperLib.Analysis.NonlinearPotentialPDE.bestSobolevConst`: the sharp Aubin–Talenti Sobolev
  constant `S_n = π n (n - 2) (Γ(n / 2) / Γ(n))^(2 / n)` for `n ≥ 3` (totalized to `0` for
  `n < 3`).
* `PaperLib.Analysis.NonlinearPotentialPDE.aubinTalentiPrefactor`: dimensional bubble normalization
  `[n (n - 2)]^((n - 2) / 4)`.
* `PaperLib.Analysis.NonlinearPotentialPDE.aubinTalentiBubble`: the smooth positive radial extremal
  bubble `U_{ε, y}(x)` on `ℝ^n`.
* `PaperLib.Analysis.NonlinearPotentialPDE.brezisNirenbergFunctional`: the Brezis–Nirenberg
  Euler–Lagrange functional `I_λ` on `W^{1,2}_0(Ω)`.
* `PaperLib.Analysis.NonlinearPotentialPDE.IsWeakBrezisNirenbergPosSol`: nontrivial
  a.e.-nonnegative weak solution predicate for `-Δ u = λ u + u^(2^* - 1)` in `W^{1,2}_0(Ω)`.

## Main results

* `PaperLib.Analysis.NonlinearPotentialPDE.bestSobolevConst_four_sq`: exact four-dimensional
  evaluation `S_4^2 = (32 / 3) * π^2`.
* `PaperLib.Analysis.NonlinearPotentialPDE.aubinTalentiBubble_rescale`: critical
  `D^{1,2}_0(ℝ^n)`-isometric dilation invariance of `U_{ε, y}`.
* `PaperLib.Analysis.NonlinearPotentialPDE.neg_laplacian_aubinTalentiBubble`: every Aubin–Talenti
  bubble solves `-Δ U_{ε, y} = U_{ε, y}^(2^* - 1)` pointwise on `ℝ^n` (`n ≥ 3`).
* `PaperLib.Analysis.NonlinearPotentialPDE.IsWeakBrezisNirenbergPosSol.nehari_identity`: Nehari
  identity for weak solutions.
* `PaperLib.Analysis.NonlinearPotentialPDE.IsWeakBrezisNirenbergPosSol.brezisNirenbergFunctional_eq`
  (critical energy identity for weak solutions).
* `PaperLib.Analysis.NonlinearPotentialPDE.subthreshold_critical_defect_tendsto_zero` and
  `PaperLib.Analysis.NonlinearPotentialPDE.mountain_pass_critical_ps_compactness`: strong
  vanishing of critical Palais–Smale defects strictly below `(1 / n) * S_n^(n / 2)` coupled with
  the Ambrosetti–Rabinowitz Banach mountain-pass theorem.
* `PaperLib.Analysis.NonlinearPotentialPDE.pohozaev_ball_critical_identity` and
  `PaperLib.Analysis.NonlinearPotentialPDE.eq_zero_on_closedBall_of_pohozaev_nonpos`:
  arbitrary-dimension Pohozaev divergence identity on `B_R(0) ⊂ ℝ^n` and classical non-existence of
  nonnegative solutions for `λ ≤ 0`.

## References

* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. **11**
  (1976), 573–598. DOI: `10.4310/jdg/1214433725`.
* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. (4) **110** (1976),
  353–372. DOI: `10.1007/BF02418013`.
* H. Brezis and L. Nirenberg, *Positive solutions of nonlinear elliptic equations involving
  critical Sobolev exponents*, Comm. Pure Appl. Math. **36** (1983), no. 4, 437–477.
  DOI: `10.1002/cpa.3160360405`.
* S. I. Pohozaev, *Eigenfunctions of the equation Δ u + λ f(u) = 0*, Dokl. Akad. Nauk SSSR **165**
  (1965), 36–39.
* M. Willem, *Minimax Theorems*, Progress in Nonlinear Differential Equations and Their
  Applications, vol. 24, Birkhäuser, Boston, 1996. DOI: `10.1007/978-1-4612-4146-1`.

## Tags

Aubin–Talenti bubble, Brezis–Nirenberg equation, critical Sobolev exponent, Pohozaev identity,
Palais–Smale condition, mountain-pass theorem
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Best Sobolev Constant and Aubin–Talenti Extremal Bubbles -/

/-- The sharp Aubin–Talenti Sobolev constant
`S_n = π n (n - 2) (Γ(n / 2) / Γ(n))^(2 / n)` for `D^{1,2}_0(ℝ^n) ↪ L^{2^*}(ℝ^n)` (`n ≥ 3`),
totalized to `0` for `n < 3`. -/
def bestSobolevConst (n : ℕ) : ℝ :=
  if n < 3 then 0
  else Real.pi * (n : ℝ) * ((n : ℝ) - 2) *
    (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ)) ^ (2 / (n : ℝ))

/-- Below dimension `3`, `bestSobolevConst n` vanishes by convention. -/
@[simp]
theorem bestSobolevConst_of_lt_three {n : ℕ} (hn : n < 3) : bestSobolevConst n = 0 := by
  simp [bestSobolevConst, hn]

/-- Formula for `bestSobolevConst n` in dimensions `n ≥ 3`. -/
theorem bestSobolevConst_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    bestSobolevConst n =
      Real.pi * (n : ℝ) * ((n : ℝ) - 2) *
        (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ)) ^ (2 / (n : ℝ)) := by
  simp [bestSobolevConst, not_lt.mpr hn]

/-- Strict positivity of `bestSobolevConst n` for all `n ≥ 3`. -/
theorem bestSobolevConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < bestSobolevConst n := by
  rw [bestSobolevConst_of_three_le hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hn_pos)
  have hg2 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  exact mul_pos (mul_pos (mul_pos Real.pi_pos hn_pos) hn2_pos)
    (Real.rpow_pos_of_pos (div_pos hg1 hg2) _)

/-- Nonnegativity of `bestSobolevConst n` for all `n : ℕ`. -/
theorem bestSobolevConst_nonneg (n : ℕ) : 0 ≤ bestSobolevConst n := by
  by_cases hn : n < 3
  · simp [hn]
  · exact (bestSobolevConst_pos (not_lt.mp hn)).le

/-- Exact four-dimensional evaluation `S_4^2 = (32 / 3) * π^2`. -/
theorem bestSobolevConst_four_sq : bestSobolevConst 4 ^ 2 = 32 / 3 * Real.pi ^ 2 := by
  rw [bestSobolevConst_of_three_le (by decide : 3 ≤ 4)]
  have hg2 : Real.Gamma (((4 : ℕ) : ℝ) / 2) = 1 := by
    rw [show (((4 : ℕ) : ℝ) / 2) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg4 : Real.Gamma ((4 : ℕ) : ℝ) = 6 := by
    rw [show ((4 : ℕ) : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hg2, hg4]
  have hexp : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hexp, mul_pow, ← Real.rpow_natCast ((1 / 6 : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 6)]
  norm_num
  ring

/-- Dimensional normalization factor `(n (n - 2))^((n - 2) / 4)` of the Aubin–Talenti bubble,
totalized to `0` for `n < 3`. -/
def aubinTalentiPrefactor (n : ℕ) : ℝ :=
  if n < 3 then 0 else ((n : ℝ) * ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 4)

/-- Below dimension `3`, `aubinTalentiPrefactor n` vanishes by convention. -/
@[simp]
theorem aubinTalentiPrefactor_of_lt_three {n : ℕ} (hn : n < 3) :
    aubinTalentiPrefactor n = 0 := by
  simp [aubinTalentiPrefactor, hn]

/-- Formula for `aubinTalentiPrefactor n` in dimensions `n ≥ 3`. -/
theorem aubinTalentiPrefactor_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    aubinTalentiPrefactor n = ((n : ℝ) * ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 4) := by
  simp [aubinTalentiPrefactor, not_lt.mpr hn]

/-- Strict positivity of `aubinTalentiPrefactor n` for `n ≥ 3`. -/
theorem aubinTalentiPrefactor_pos {n : ℕ} (hn : 3 ≤ n) : 0 < aubinTalentiPrefactor n := by
  rw [aubinTalentiPrefactor_of_three_le hn]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (by nlinarith) _

/-- The Aubin–Talenti extremal bubble
`U_{ε, y}(x) = [n (n - 2)]^((n - 2) / 4) (ε / (ε^2 + ‖x - y‖^2))^((n - 2) / 2)` on `ℝ^n`
(`n ≥ 3`, `ε > 0`), totalized to `0` when `n < 3` or `ε ≤ 0`. -/
def aubinTalentiBubble (n : ℕ) (ε : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n < 3 ∨ ε ≤ 0 then 0
  else aubinTalentiPrefactor n * (ε / (ε ^ 2 + ‖x - y‖ ^ 2)) ^ (((n : ℝ) - 2) / 2)

/-- Formula for `aubinTalentiBubble` in the active regime `3 ≤ n` and `0 < ε`. -/
theorem aubinTalentiBubble_of_pos {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y x : EuclideanSpace ℝ (Fin n)) :
    aubinTalentiBubble n ε y x =
      aubinTalentiPrefactor n * (ε / (ε ^ 2 + ‖x - y‖ ^ 2)) ^ (((n : ℝ) - 2) / 2) := by
  simp [aubinTalentiBubble, not_lt.mpr hn, not_le.mpr hε]

/-- Below dimension `3`, `aubinTalentiBubble` vanishes identically. -/
@[simp]
theorem aubinTalentiBubble_of_lt_three {n : ℕ} (hn : n < 3) (ε : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : aubinTalentiBubble n ε y x = 0 := by
  simp [aubinTalentiBubble, hn]

/-- For nonpositive scale `ε ≤ 0`, `aubinTalentiBubble` vanishes identically. -/
@[simp]
theorem aubinTalentiBubble_of_nonpos (n : ℕ) {ε : ℝ} (hε : ε ≤ 0)
    (y x : EuclideanSpace ℝ (Fin n)) : aubinTalentiBubble n ε y x = 0 := by
  simp [aubinTalentiBubble, hε]

/-- Strict positivity of `aubinTalentiBubble n ε y x` for `3 ≤ n` and `0 < ε`. -/
theorem aubinTalentiBubble_pos {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y x : EuclideanSpace ℝ (Fin n)) : 0 < aubinTalentiBubble n ε y x := by
  rw [aubinTalentiBubble_of_pos hn hε]
  have hden : 0 < ε ^ 2 + ‖x - y‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
  exact mul_pos (aubinTalentiPrefactor_pos hn) (Real.rpow_pos_of_pos (div_pos hε hden) _)

/-- Nonnegativity of `aubinTalentiBubble` for all parameters. -/
theorem aubinTalentiBubble_nonneg (n : ℕ) (ε : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ aubinTalentiBubble n ε y x := by
  by_cases h : n < 3 ∨ ε ≤ 0
  · rcases h with hn | hε
    · simp [hn]
    · simp [hε]
  · push Not at h
    exact (aubinTalentiBubble_pos h.1 h.2 y x).le

/-- Peak value of `aubinTalentiBubble` at its center `x = y`. -/
theorem aubinTalentiBubble_center {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin n)) :
    aubinTalentiBubble n ε y y = aubinTalentiPrefactor n * ε ^ (-(((n : ℝ) - 2) / 2)) := by
  rw [aubinTalentiBubble_of_pos hn hε, sub_self, norm_zero]
  have hdiv : ε / (ε ^ 2 + (0 : ℝ) ^ 2) = ε⁻¹ := by field_simp [hε.ne']; ring
  rw [hdiv, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]

/-- Reflection symmetry of `aubinTalentiBubble` around its center `y`. -/
theorem aubinTalentiBubble_symm (n : ℕ) (ε : ℝ) (y z : EuclideanSpace ℝ (Fin n)) :
    aubinTalentiBubble n ε y (y - z) = aubinTalentiBubble n ε y (y + z) := by
  simp only [aubinTalentiBubble, sub_sub_cancel_left, add_sub_cancel_left, norm_neg]

/-- Simultaneous translation invariance of `aubinTalentiBubble`. -/
@[simp]
theorem aubinTalentiBubble_translate (n : ℕ) (ε : ℝ) (y x z : EuclideanSpace ℝ (Fin n)) :
    aubinTalentiBubble n ε (y + z) (x + z) = aubinTalentiBubble n ε y x := by
  simp only [aubinTalentiBubble, add_sub_add_right_eq_sub]

/-- Critical `D^{1,2}_0(ℝ^n)`-isometric dilation invariance of `aubinTalentiBubble`:
`U_{λ ε, y}(y + λ • (x - y)) = λ^(-(n - 2) / 2) U_{ε, y}(x)` for `λ > 0`, `ε > 0`, `n ≥ 3`. -/
theorem aubinTalentiBubble_rescale {n : ℕ} (hn : 3 ≤ n) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) (y x : EuclideanSpace ℝ (Fin n)) :
    aubinTalentiBubble n (lam * ε) y (y + lam • (x - y)) =
      lam ^ (-(((n : ℝ) - 2) / 2)) * aubinTalentiBubble n ε y x := by
  rw [aubinTalentiBubble_of_pos hn (mul_pos hlam hε), aubinTalentiBubble_of_pos hn hε,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le]
  have hden : 0 < ε ^ 2 + ‖x - y‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
  have hquot :
      lam * ε / ((lam * ε) ^ 2 + (lam * ‖x - y‖) ^ 2) =
        lam⁻¹ * (ε / (ε ^ 2 + ‖x - y‖ ^ 2)) := by
    have h1 : (lam * ε) ^ 2 + (lam * ‖x - y‖) ^ 2 = lam ^ 2 * (ε ^ 2 + ‖x - y‖ ^ 2) := by ring
    rw [h1]
    field_simp [hlam.ne', hden.ne']
  rw [hquot, Real.mul_rpow (inv_nonneg.mpr hlam.le) (div_pos hε hden).le,
    Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  ring

/-- Global `C^∞` smoothness of `aubinTalentiBubble n ε y` on `ℝ^n`. -/
theorem contDiff_aubinTalentiBubble (n : ℕ) (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (aubinTalentiBubble n ε y) := by
  by_cases h : n < 3 ∨ ε ≤ 0
  · have hzero : aubinTalentiBubble n ε y = fun _ ↦ 0 := funext fun x ↦ by
      rcases h with hn | hε
      · simp [hn]
      · simp [hε]
    rw [hzero]
    exact contDiff_const
  · push Not at h
    rcases h with ⟨hn, hε⟩
    have heq : aubinTalentiBubble n ε y = fun x ↦
        (aubinTalentiPrefactor n * ε ^ (((n : ℝ) - 2) / 2)) *
          (ε ^ 2 + ‖x - y‖ ^ 2) ^ (-(((n : ℝ) - 2) / 2)) := by
      ext x
      rw [aubinTalentiBubble_of_pos hn hε]
      have hden : 0 < ε ^ 2 + ‖x - y‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
      rw [Real.div_rpow hε.le hden.le, div_eq_mul_inv, Real.rpow_neg hden.le]
      ring
    rw [heq]
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x - y) :=
      contDiff_id.sub contDiff_const
    have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
    refine contDiff_const.mul ((contDiff_const.add hnorm).rpow_const_of_ne fun x ↦ ?_)
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)).ne'

/-- **Exact critical Yamabe–Lane–Emden PDE for Aubin–Talenti bubbles**: for every `n ≥ 3`,
`ε > 0`, and `y, x ∈ ℝ^n`, `-Δ U_{ε, y}(x) = U_{ε, y}(x)^(2^* - 1)`. -/
theorem neg_laplacian_aubinTalentiBubble {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y x : EuclideanSpace ℝ (Fin n)) :
    -Laplacian.laplacian (aubinTalentiBubble n ε y) x =
      aubinTalentiBubble n ε y x ^ (TauCeti.sobolevCriticalExp n - 1) := by
  set p : ℝ := -(((n : ℝ) - 2) / 2)
  set c : ℝ := aubinTalentiPrefactor n * ε ^ (((n : ℝ) - 2) / 2)
  set F : ℝ → ℝ := fun w ↦ c * w ^ p
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ε ^ 2 + ‖z - y‖ ^ 2
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hq_pos : ∀ z, 0 < q z := fun z ↦ add_pos_of_pos_of_nonneg hε2 (sq_nonneg _)
  have hbubble_eq : aubinTalentiBubble n ε y = F ∘ q := by
    ext z
    rw [aubinTalentiBubble_of_pos hn hε, Function.comp_apply]
    simp only [F, q, c, p]
    rw [Real.div_rpow hε.le (hq_pos z).le, div_eq_mul_inv, Real.rpow_neg (hq_pos z).le]
    ring
  have hF_d1 : ∀ w > (0 : ℝ), HasDerivAt F (c * p * w ^ (p - 1)) w := fun w hw ↦ by
    have hr := (hasDerivAt_id w).rpow_const (p := p) (Or.inl hw.ne')
    exact (hr.const_mul c).congr_deriv (by simp only [id_eq]; ring)
  have hF_d2 : HasDerivAt (deriv F) (c * p * (p - 1) * (q x) ^ (p - 2)) (q x) := by
    have hev : deriv F =ᶠ[𝓝 (q x)] fun w ↦ c * p * w ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds (hq_pos x)] with w hw
      exact (hF_d1 w hw).deriv
    have hr := (hasDerivAt_id (q x)).rpow_const (p := p - 1) (Or.inl (hq_pos x).ne')
    refine ((hr.const_mul (c * p)).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [id_eq]
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  have hF_cd : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne (hq_pos x).ne')
  have hq_cd : ContDiff ℝ 2 q := by
    have hsub : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y) :=
      contDiff_id.sub contDiff_const
    have hnorm : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
    exact contDiff_const.add hnorm
  have hgrad_q : ∇ q x = (2 : ℝ) • (x - y) := by
    have hnsq := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)
    have hq_fd : HasGradientAt q ((2 : ℝ) • (x - y)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasFDerivAt_const (ε ^ 2) x).add hnsq).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact hq_fd.gradient
  have hlap_q : Laplacian.laplacian q x = 2 * (n : ℝ) := by
    let g0 : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ε ^ 2 + ‖w‖ ^ 2
    have hshift : q = fun z ↦ g0 (z + -y) := by
      ext z; simp [q, g0, sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right g0 (-y)) x]
    let ρ0 : ℝ → ℝ := fun t ↦ ε ^ 2 + t
    have hρ0 : ContDiff ℝ 2 ρ0 := contDiff_const.add contDiff_id
    have hd1 : deriv ρ0 = fun _ ↦ 1 := funext fun t ↦ by
      simp [ρ0]
    have hd2 : deriv (deriv ρ0) = fun _ ↦ 0 := by rw [hd1]; ext; simp
    change Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin n) ↦ ρ0 (‖w‖ ^ 2)) (x + -y) = _
    rw [hρ0.laplacian_comp_norm_sq, hd2, hd1, finrank_euclideanSpace_fin]
    ring
  have hchain := hF_cd.laplacian_comp hq_cd.contDiffAt
  rw [hbubble_eq, hchain, hF_d2.deriv, (hF_d1 (q x) (hq_pos x)).deriv, hgrad_q, hlap_q,
    norm_smul, Real.norm_of_nonneg zero_le_two, Function.comp_apply]
  dsimp only [F]
  set w : ℝ := q x
  have hw : 0 < w := hq_pos x
  have hw1 : w ^ (p - 1) = w ^ p * w⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_neg_one]
  have hw2 : w ^ (p - 2) = w ^ p * (w⁻¹) ^ 2 := by
    rw [show p - 2 = p + (-1 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hw, Real.rpow_add hw,
      Real.rpow_neg_one]
    ring
  have hzx : (2 * ‖x - y‖) ^ 2 = 4 * (w - ε ^ 2) := by
    have : ‖x - y‖ ^ 2 = w - ε ^ 2 := by simp [w, q]
    nlinarith
  rw [hzx, hw1, hw2]
  have hlhs :
      -(c * p * (p - 1) * (w ^ p * w⁻¹ ^ 2) * (4 * (w - ε ^ 2)) +
          c * p * (w ^ p * w⁻¹) * (2 * (n : ℝ))) =
        c * ((n : ℝ) * ((n : ℝ) - 2) * ε ^ 2) * w ^ p * w⁻¹ ^ 2 := by
    simp only [p]
    field_simp [hw.ne']
    ring
  rw [hlhs]
  have hexp : TauCeti.sobolevCriticalExp n - 1 = ((n : ℝ) + 2) / ((n : ℝ) - 2) := by
    rw [TauCeti.sobolevCriticalExp_def]
    field_simp [hn2_pos.ne']
    ring
  have hc_pos : 0 < c := mul_pos (aubinTalentiPrefactor_pos hn) (Real.rpow_pos_of_pos hε _)
  rw [hexp, Real.mul_rpow hc_pos.le (Real.rpow_pos_of_pos hw p).le, ← Real.rpow_mul hw.le]
  have hc_pow : c ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) = c * ((n : ℝ) * ((n : ℝ) - 2) * ε ^ 2) := by
    have hsplit : ((n : ℝ) + 2) / ((n : ℝ) - 2) = 1 + 4 / ((n : ℝ) - 2) := by
      field_simp [hn2_pos.ne']
      ring
    rw [hsplit, Real.rpow_add hc_pos, Real.rpow_one]
    congr 1
    simp only [c, aubinTalentiPrefactor, not_lt.mpr hn, ↓reduceIte]
    have hnn : 0 < (n : ℝ) * ((n : ℝ) - 2) := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hnn.le _) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hnn.le, ← Real.rpow_mul hε.le,
      show ((n : ℝ) - 2) / 4 * (4 / ((n : ℝ) - 2)) = 1 by field_simp [hn2_pos.ne'],
      show ((n : ℝ) - 2) / 2 * (4 / ((n : ℝ) - 2)) = 2 by field_simp [hn2_pos.ne']; ring,
      Real.rpow_one, Real.rpow_two]
  have hw_pow : w ^ (p * (((n : ℝ) + 2) / ((n : ℝ) - 2))) = w ^ p * w⁻¹ ^ 2 := by
    have hew : p * (((n : ℝ) + 2) / ((n : ℝ) - 2)) = p - 2 := by
      simp only [p]; field_simp [hn2_pos.ne']; ring
    rw [hew, hw2]
  rw [hc_pow, hw_pow]
  ring

/-! ### 2. Brezis–Nirenberg Variational Functional, Mountain-Pass & Sub-Threshold PS Compactness -/

/-- The Brezis–Nirenberg critical Euler–Lagrange functional on `W^{1,2}_0(Ω)`:
`I_λ(u) = (1 / 2) ‖∇ u‖_{L^2(Ω)}^2 - (λ / 2) ‖u‖_{L^2(Ω)}^2 - (1 / 2^*) ∫_Ω (max(u, 0))^{2^*}`. -/
def brezisNirenbergFunctional {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : TauCeti.W1p0 volume Ω 2) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
    (lam / 2) * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
    (1 / TauCeti.sobolevCriticalExp n) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^ TauCeti.sobolevCriticalExp n

/-- Explicit formula for `brezisNirenbergFunctional`. -/
theorem brezisNirenbergFunctional_eq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : TauCeti.W1p0 volume Ω 2) :
    brezisNirenbergFunctional Ω lam u =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        (lam / 2) * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        (1 / TauCeti.sobolevCriticalExp n) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
              TauCeti.sobolevCriticalExp n := by
  rfl

/-- At `u = 0` (`n ≥ 3`), `brezisNirenbergFunctional Ω lam 0 = 0`. -/
@[simp]
theorem brezisNirenbergFunctional_zero {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    brezisNirenbergFunctional Ω lam 0 = 0 := by
  have h2star : 0 < TauCeti.sobolevCriticalExp n := by
    rw [TauCeti.sobolevCriticalExp_def]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  rw [brezisNirenbergFunctional, ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.valueL_apply, map_zero, map_zero, norm_zero, norm_zero]
  have hae :
      (fun x ↦
        (max ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x) 0) ^
          TauCeti.sobolevCriticalExp n) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      with x hx
    rw [hx, Pi.zero_apply, max_self, Real.zero_rpow h2star.ne']
  rw [integral_congr_ae hae, integral_zero]
  ring

/-- Predicate asserting that `u ∈ W^{1,2}_0(Ω)` is a nontrivial a.e.-nonnegative weak solution of
`-Δ u = λ u + u^{2^* - 1}` in `Ω`. -/
def IsWeakBrezisNirenbergPosSol {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    (u : TauCeti.W1p0 volume Ω 2) : Prop :=
  u ≠ 0 ∧
    (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) ∧
    IntegrableOn
      (fun x ↦
        (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^ TauCeti.sobolevCriticalExp n)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    ∀ v : TauCeti.W1p0 volume Ω 2,
      IntegrableOn
        (fun x ↦
          (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
              (TauCeti.sobolevCriticalExp n - 1) *
            TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        lam * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
                (TauCeti.sobolevCriticalExp n - 1) *
              TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x

/-- Logical characterization of `IsWeakBrezisNirenbergPosSol`. -/
theorem isWeakBrezisNirenbergPosSol_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam : ℝ}
    {u : TauCeti.W1p0 volume Ω 2} :
    IsWeakBrezisNirenbergPosSol Ω lam u ↔
      u ≠ 0 ∧ (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) ∧
        IntegrableOn (fun x ↦ (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
            TauCeti.sobolevCriticalExp n) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
        ∀ v : TauCeti.W1p0 volume Ω 2,
          IntegrableOn (fun x ↦ (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
              (TauCeti.sobolevCriticalExp n - 1) * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
            (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
              TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
            lam * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2),
                TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
                    (TauCeti.sobolevCriticalExp n - 1) *
                  TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  rfl

/-- Every positive weak Brezis–Nirenberg solution is nonzero. -/
theorem IsWeakBrezisNirenbergPosSol.ne_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} {u : TauCeti.W1p0 volume Ω 2} (hu : IsWeakBrezisNirenbergPosSol Ω lam u) :
    u ≠ 0 := by
  exact hu.1

/-- Every positive weak Brezis–Nirenberg solution is almost everywhere nonnegative on `Ω`. -/
theorem IsWeakBrezisNirenbergPosSol.ae_nonneg {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} {u : TauCeti.W1p0 volume Ω 2} (hu : IsWeakBrezisNirenbergPosSol Ω lam u) :
    0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) := by
  exact hu.2.1

/-- The zero function is never a positive weak Brezis–Nirenberg solution. -/
theorem not_isWeakBrezisNirenbergPosSol_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) : ¬ IsWeakBrezisNirenbergPosSol Ω lam 0 :=
  fun h ↦ h.ne_zero rfl

/-- **Nehari identity for weak Brezis–Nirenberg solutions**: testing the weak equation against
`v = u` (`n ≥ 3`) gives `‖∇ u‖_2^2 - λ ‖u‖_2^2 = ∫_Ω u_+^{2^*}`. -/
theorem IsWeakBrezisNirenbergPosSol.nehari_identity {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam : ℝ} {u : TauCeti.W1p0 volume Ω 2}
    (hu : IsWeakBrezisNirenbergPosSol Ω lam u) :
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        lam * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
          TauCeti.sobolevCriticalExp n := by
  have h2star : 1 < TauCeti.sobolevCriticalExp n := by
    rw [TauCeti.sobolevCriticalExp_def]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_lt_div (by linarith)]
    linarith
  have htest := (hu.2.2.2 u).2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at htest
  have hae :
      (fun x ↦
          (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
              (TauCeti.sobolevCriticalExp n - 1) *
            TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x)
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦
          (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
            TauCeti.sobolevCriticalExp n := by
    filter_upwards [hu.2.1] with x hx
    change 0 ≤ TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x at hx
    rw [max_eq_left hx]
    rcases eq_or_lt_of_le hx with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [integral_congr_ae hae] at htest
  linarith

/-- **Critical energy identity for weak Brezis–Nirenberg solutions**: for `n ≥ 3`, every solution
satisfies `I_λ(u) = (1 / n) * ∫_Ω u_+^{2^*}`. -/
theorem IsWeakBrezisNirenbergPosSol.brezisNirenbergFunctional_eq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam : ℝ} {u : TauCeti.W1p0 volume Ω 2}
    (hu : IsWeakBrezisNirenbergPosSol Ω lam u) :
    brezisNirenbergFunctional Ω lam u =
      (1 / (n : ℝ)) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^
            TauCeti.sobolevCriticalExp n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hneh := hu.nehari_identity hn
  rw [brezisNirenbergFunctional, TauCeti.sobolevCriticalExp_def]
  have hinv : 1 / (2 * (n : ℝ) / ((n : ℝ) - 2)) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    field_simp [hn_ne]
  rw [hinv]
  set Q := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (max (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) 0) ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
  have hhalf :
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
          (lam / 2) * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 = (1 / 2) * Q := by
    have hneh' :
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
          lam * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 = Q := by
      simpa [Q, TauCeti.sobolevCriticalExp_def] using hneh
    linarith
  rw [hhalf]
  field_simp [hn_ne]
  ring

/-- **Lions sub-threshold critical Palais–Smale defect convergence**: if `n ≥ 3`, `S > 0`,
`c < (1 / n) * S^(n / 2)`, `0 ≤ I_inf`, and sequences `a_k` and `b_k ≥ 0`
satisfy `a_k - b_k → 0`, `I_inf + a_k / 2 - b_k / 2^* → c`, and `S * b_k^(2 / 2^*) ≤ a_k`, then
`a_k → 0` and `b_k → 0`. -/
theorem subthreshold_critical_defect_tendsto_zero {n : ℕ} (hn : 3 ≤ n) {S c I_inf : ℝ}
    (hS : 0 < S) (hc : c < (1 / (n : ℝ)) * S ^ ((n : ℝ) / 2)) (hI : 0 ≤ I_inf)
    {a b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hdiff : Tendsto (fun k ↦ a k - b k) atTop (𝓝 0))
    (henergy : Tendsto
      (fun k ↦ I_inf + (1 / 2 : ℝ) * a k - (1 / TauCeti.sobolevCriticalExp n) * b k) atTop (𝓝 c))
    (hsob : ∀ k, S * (b k) ^ (2 / TauCeti.sobolevCriticalExp n) ≤ a k) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hexp_inv : 1 / TauCeti.sobolevCriticalExp n = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    rw [TauCeti.sobolevCriticalExp_def]; field_simp [hn_pos.ne']
  have hexp_two : 2 / TauCeti.sobolevCriticalExp n = ((n : ℝ) - 2) / (n : ℝ) := by
    rw [TauCeti.sobolevCriticalExp_def]; field_simp [hn_pos.ne']
  have hb_lim_form : ∀ k,
      (I_inf + (1 / 2 : ℝ) * a k - (1 / TauCeti.sobolevCriticalExp n) * b k) -
          (1 / 2 : ℝ) * (a k - b k) =
        I_inf + (1 / (n : ℝ)) * b k := fun k ↦ by
    rw [hexp_inv]; field_simp [hn_pos.ne']; ring
  have hb_energy : Tendsto (fun k ↦ I_inf + (1 / (n : ℝ)) * b k) atTop (𝓝 c) := by
    have hsub := henergy.sub (hdiff.const_mul (1 / 2 : ℝ))
    rw [mul_zero, sub_zero] at hsub
    exact hsub.congr hb_lim_form
  have hc_nn : 0 ≤ c :=
    ge_of_tendsto hb_energy (Eventually.of_forall fun k ↦ by positivity [hb_nn k])
  set c₁ : ℝ := (c + (1 / (n : ℝ)) * S ^ ((n : ℝ) / 2)) / 2
  have hc_lt_c1 : c < c₁ := by simp only [c₁]; linarith
  have hc1_lt : c₁ < (1 / (n : ℝ)) * S ^ ((n : ℝ) / 2) := by simp only [c₁]; linarith
  have hnc1_pos : 0 < (n : ℝ) * c₁ := mul_pos hn_pos (hc_nn.trans_lt hc_lt_c1)
  have hnc1_lt_S : (n : ℝ) * c₁ < S ^ ((n : ℝ) / 2) := by
    have hmul := mul_lt_mul_of_pos_left hc1_lt hn_pos
    field_simp [hn_pos.ne'] at hmul
    linarith
  have hpow_lt_S : ((n : ℝ) * c₁) ^ (2 / (n : ℝ)) < S := by
    have h1 := Real.rpow_lt_rpow hnc1_pos.le hnc1_lt_S (div_pos zero_lt_two hn_pos)
    rwa [← Real.rpow_mul hS.le,
      show (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], Real.rpow_one] at h1
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ε / 2) ((n : ℝ) * c₁ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hnc1_pos)
    set η₀ : ℝ := δ ^ (((n : ℝ) - 2) / (n : ℝ)) * (S - ((n : ℝ) * c₁) ^ (2 / (n : ℝ)))
    have hη₀_pos : 0 < η₀ :=
      mul_pos (Real.rpow_pos_of_pos hδ_pos _) (sub_pos.mpr hpow_lt_S)
    have hev1 : ∀ᶠ k in atTop, I_inf + (1 / (n : ℝ)) * b k < c₁ :=
      (tendsto_order.mp hb_energy).2 c₁ hc_lt_c1
    have hev2 : ∀ᶠ k in atTop, a k - b k < η₀ :=
      (tendsto_order.mp hdiff).2 η₀ hη₀_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hk1, hk2⟩ := hN k hk
    have hbk_lt_nc1 : b k < (n : ℝ) * c₁ := by
      have hle : (1 / (n : ℝ)) * b k < c₁ := by linarith
      have hm := mul_lt_mul_of_pos_left hle hn_pos
      field_simp [hn_pos.ne'] at hm
      linarith
    have hbk_lt_δ : b k < δ := by
      by_contra hge
      push Not at hge
      have hbk_pos : 0 < b k := hδ_pos.trans_le hge
      have hsob_k := hsob k
      rw [hexp_two] at hsob_k
      have hbk_split : b k = (b k) ^ (((n : ℝ) - 2) / (n : ℝ)) * (b k) ^ (2 / (n : ℝ)) := by
        rw [← Real.rpow_add hbk_pos,
          show ((n : ℝ) - 2) / (n : ℝ) + 2 / (n : ℝ) = 1 by field_simp [hn_pos.ne']; ring,
          Real.rpow_one]
      have hrem :
          (b k) ^ (((n : ℝ) - 2) / (n : ℝ)) * (S - (b k) ^ (2 / (n : ℝ))) ≤ a k - b k := by
        calc (b k) ^ (((n : ℝ) - 2) / (n : ℝ)) * (S - (b k) ^ (2 / (n : ℝ)))
            = S * (b k) ^ (((n : ℝ) - 2) / (n : ℝ)) - b k := by
                rw [mul_sub, mul_comm ((b k) ^ _) S, ← hbk_split]
          _ ≤ a k - b k := sub_le_sub_right hsob_k _
      have hp1 : δ ^ (((n : ℝ) - 2) / (n : ℝ)) ≤ (b k) ^ (((n : ℝ) - 2) / (n : ℝ)) :=
        Real.rpow_le_rpow hδ_pos.le hge (div_nonneg hn2_pos.le hn_pos.le)
      have hp2 : (b k) ^ (2 / (n : ℝ)) ≤ ((n : ℝ) * c₁) ^ (2 / (n : ℝ)) :=
        Real.rpow_le_rpow hbk_pos.le hbk_lt_nc1.le (div_nonneg zero_le_two hn_pos.le)
      have hη_le : η₀ ≤ a k - b k :=
        (mul_le_mul hp1 (sub_le_sub_left hp2 S) (sub_pos.mpr hpow_lt_S).le
          (Real.rpow_nonneg hbk_pos.le _)).trans hrem
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nn k)]
    exact hbk_lt_δ.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hsum : a = fun k ↦ (a k - b k) + b k := funext fun k ↦ by ring
    rw [hsum]
    simpa using hdiff.add hb_zero
  exact ⟨ha_zero, hb_zero⟩

-- Sharpness of the critical mountain-pass threshold `(1 / n) * S^(n / 2)`:
-- at `c = (1 / n) * S^(n / 2)`, the constant sequence `L = S^(n / 2) > 0` satisfies all
-- critical defect identities without converging to `0`.
example {n : ℕ} (hn : 3 ≤ n) {S : ℝ} (hS : 0 < S) :
    let L := S ^ ((n : ℝ) / 2)
    0 < L ∧
      (1 / 2 : ℝ) * L - (1 / TauCeti.sobolevCriticalExp n) * L = (1 / (n : ℝ)) * L ∧
      S * L ^ (2 / TauCeti.sobolevCriticalExp n) = L ∧
      ¬ Tendsto (fun _ : ℕ ↦ L) atTop (𝓝 0) := by
  intro L
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hS _
  refine ⟨hL_pos, ?_, ?_, ?_⟩
  · rw [TauCeti.sobolevCriticalExp_def]; field_simp [hn_pos.ne']; ring
  · simp only [L, TauCeti.sobolevCriticalExp_def]
    rw [← Real.rpow_mul hS.le,
      show (n : ℝ) / 2 * (2 / (2 * (n : ℝ) / ((n : ℝ) - 2))) = ((n : ℝ) - 2) / 2 by
        field_simp [hn_pos.ne'],
      ← Real.rpow_one_add' hS.le (by linarith)]
    congr 1; ring
  · intro hlim
    exact hL_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Ambrosetti–Rabinowitz Banach mountain-pass theorem and sub-threshold critical PS defect
compactness**. -/
theorem mountain_pass_critical_ps_compactness
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {x₀ x₁ : X} {r α : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖) (hα : max (φ x₀) (φ x₁) < α)
    (hsphere : ∀ x : X, ‖x - x₀‖ = r → α ≤ φ x)
    {n : ℕ} (hn : 3 ≤ n) {c I_inf : ℝ}
    (hc : c < (1 / (n : ℝ)) * (bestSobolevConst n) ^ ((n : ℝ) / 2)) (hI : 0 ≤ I_inf)
    {a b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hdiff : Tendsto (fun k ↦ a k - b k) atTop (𝓝 0))
    (henergy : Tendsto
      (fun k ↦ I_inf + (1 / 2 : ℝ) * a k - (1 / TauCeti.sobolevCriticalExp n) * b k) atTop (𝓝 c))
    (hsob : ∀ k, bestSobolevConst n * (b k) ^ (2 / TauCeti.sobolevCriticalExp n) ≤ a k) :
    (α ≤ TauCeti.mountainPassLevel φ x₀ x₁ ∧
      (∃ u : ℕ → X, TauCeti.IsPalaisSmaleSeqAt φ (TauCeti.mountainPassLevel φ x₀ x₁) u) ∧
      (TauCeti.IsPalaisSmaleAt φ (TauCeti.mountainPassLevel φ x₀ x₁) →
        ∃ x_star : X,
          φ x_star = TauCeti.mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0)) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have hps_ex := TauCeti.exists_isPalaisSmaleSeqAt_of_sphere_barrier_banach hφ hr₀ hr₁ hα hsphere
  refine ⟨⟨hps_ex.1, hps_ex.2, fun hps ↦ ?_⟩,
    subthreshold_critical_defect_tendsto_zero hn (bestSobolevConst_pos hn) hc hI hb_nn
      hdiff henergy hsob⟩
  obtain ⟨_, x_star, hx_val, hx_crit, _, _⟩ :=
    TauCeti.ambrosetti_rabinowitz_mountain_pass_banach hφ hr₀ hr₁ hα hsphere hps
  exact ⟨x_star, hx_val, hx_crit⟩

/-! ### 3. Arbitrary-Dimension Pohozaev Ball Identity and Non-Existence (`λ ≤ 0`) -/

private lemma hasDerivAt_abs_rpow_of_two_lt {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |s| ^ (p - 2) * s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ (-t) ^ p := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hd := ((hasDerivAt_id s).neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]
    rw [abs_of_neg hs, show -1 * p * (-s) ^ (p - 1) = -(p * ((-s) ^ (p - 2) * (-s))) by
      rw [← Real.rpow_add_one (neg_pos.mpr hs).ne', show p - 2 + 1 = p - 1 by ring]; ring]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero]
    simp only [Real.zero_rpow (by linarith : p ≠ 0), sub_zero, zero_add]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • |t| ^ p‖ ≤ |t| ^ (p - 1) := fun t ↦ by
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t = 0
      · subst ht; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hapos : 0 < |t| := abs_pos.mpr ht
        rw [show |t| ^ p = |t| * |t| ^ (p - 1) by
          rw [← Real.rpow_one_add' hapos.le (by linarith), show 1 + (p - 1) = p by ring],
          abs_of_nonneg (mul_nonneg (abs_nonneg t) (Real.rpow_nonneg (abs_nonneg t) _)),
          ← mul_assoc, inv_mul_cancel₀ hapos.ne', one_mul]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hbound hlim
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ t ^ p := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hd := (hasDerivAt_id s).rpow_const (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id_eq]
    rw [abs_of_pos hs, show 1 * p * s ^ (p - 1) = p * (s ^ (p - 2) * s) by
      rw [← Real.rpow_add_one hs.ne', show p - 2 + 1 = p - 1 by ring]; ring]
    ring

private lemma eq_zero_on_ball_of_setIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    [ProperSpace E] {R : ℝ} {g : E → ℝ} (hg_cont : ContinuousOn g (ball 0 R))
    (hg_nn : ∀ x ∈ ball (0 : E) R, 0 ≤ g x) (hg_int : IntegrableOn g (ball 0 R) μ)
    (hg_zero : ∫ x in ball (0 : E) R, g x ∂μ = 0) :
    ∀ x ∈ ball (0 : E) R, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne)
  have hcont_at : ContinuousAt g x := hg_cont.continuousAt (isOpen_ball.mem_nhds hx)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_at.eventually (isOpen_Ioi.mem_nhds (half_lt_self hpos))).and
      (isOpen_ball.mem_nhds hx))
  have hball_sub : ball x δ ⊆ ball 0 R := fun z hz ↦ (hδ_sub (mem_ball.mp hz)).2
  have hge_half : ∀ z ∈ ball x δ, g x / 2 ≤ g z :=
    fun z hz ↦ (mem_Ioi.mp (hδ_sub (mem_ball.mp hz)).1).le
  have hint_sub : IntegrableOn g (ball x δ) μ := hg_int.mono_set hball_sub
  have hzero_sub : ∫ z in ball x δ, g z ∂μ = 0 :=
    le_antisymm
      ((setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_ball hg_nn)
        hball_sub.eventuallySubset).trans_eq hg_zero)
      (setIntegral_nonneg measurableSet_ball fun z hz ↦ hg_nn z (hball_sub hz))
  have hfin_sub : μ (ball x δ) ≠ (⊤ : ℝ≥0∞) := isBounded_ball.measure_lt_top.ne
  have hconst_int : IntegrableOn (fun _ ↦ g x / 2) (ball x δ) μ :=
    integrableOn_const (hs := hfin_sub)
  have hpos_int : 0 < ∫ _z in ball x δ, (g x / 2) ∂μ := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos
      (isOpen_ball.measure_pos μ ⟨x, mem_ball_self hδ_pos⟩).ne' hfin_sub) (half_pos hpos)
  exact (hpos_int.trans_le
    (setIntegral_mono_on hconst_int hint_sub measurableSet_ball hge_half)).ne' hzero_sub

private lemma gradient_eq_radial_on_sphere {n : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R) (hu_diff : DifferentiableAt ℝ u y)
    (hu_bdry : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R, u z = 0) :
    gradient u y = ⟪gradient u y, R⁻¹ • y⟫_ℝ • (R⁻¹ • y) := by
  have hy_norm : ‖y‖ = R := by simpa using hy
  set ν : EuclideanSpace ℝ (Fin n) := R⁻¹ • y
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy_norm, inv_mul_cancel₀ hR.ne']
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪ν, τ⟫_ℝ = 0 → ⟪gradient u y, τ⟫_ℝ = 0 := by
    intro τ hτ
    by_cases hτ0 : τ = 0
    · simp [hτ0]
    · set s : ℝ := ‖τ‖
      have hs_pos : 0 < s := norm_pos_iff.mpr hτ0
      set e : EuclideanSpace ℝ (Fin n) := s⁻¹ • τ
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
      have hνe : ⟪ν, e⟫_ℝ = 0 := by rw [inner_smul_right, hτ, mul_zero]
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ (R * Real.cos θ) • ν + (R * Real.sin θ) • e
      have hγ_sphere : ∀ θ : ℝ, γ θ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R := fun θ ↦ by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖γ θ‖ ^ 2 = R ^ 2 := by
          have hn1 : ‖(R * Real.cos θ) • ν‖ = |R * Real.cos θ| := by
            rw [norm_smul, hν_norm, mul_one, Real.norm_eq_abs]
          have hn2 : ‖(R * Real.sin θ) • e‖ = |R * Real.sin θ| := by
            rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]
          change ‖(R * Real.cos θ) • ν + (R * Real.sin θ) • e‖ ^ 2 = R ^ 2
          rw [norm_add_sq_real, hn1, hn2, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right, hνe, mul_zero, mul_zero, mul_zero, add_zero]
          calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
              = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq
      have hγ0 : γ 0 = y := by
        simp only [γ, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, zero_smul, add_zero, ν]
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      have hγ_deriv : HasDerivAt γ (R • e) 0 := by
        have hc : HasDerivAt (fun θ ↦ R * Real.cos θ) 0 0 := by
          simpa using (Real.hasDerivAt_cos 0).const_mul R
        have hs' : HasDerivAt (fun θ ↦ R * Real.sin θ) R 0 := by
          simpa using (Real.hasDerivAt_sin 0).const_mul R
        have hsum := (hc.smul_const ν).add (hs'.smul_const e)
        rw [zero_smul, zero_add] at hsum
        exact hsum
      have huγ_zero : (u ∘ γ) = fun _ ↦ 0 := funext fun θ ↦ hu_bdry (γ θ) (hγ_sphere θ)
      have hu_diff_γ0 : DifferentiableAt ℝ u (γ 0) := hγ0.symm ▸ hu_diff
      have huγ_deriv : HasDerivAt (u ∘ γ) ((fderiv ℝ u (γ 0)) (R • e)) 0 :=
        hu_diff_γ0.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
      rw [hγ0, huγ_zero] at huγ_deriv
      have h0 : ⟪gradient u y, R • e⟫_ℝ = 0 := by
        rw [← InnerProductSpace.toDual_apply_apply, hu_diff.hasGradientAt.hasFDerivAt.fderiv.symm]
        exact huγ_deriv.unique (hasDerivAt_const 0 0)
      rw [inner_smul_right] at h0
      have he0 : ⟪gradient u y, e⟫_ℝ = 0 := (mul_eq_zero.mp h0).resolve_left hR.ne'
      have hτ_eq : τ = s • e := by simp [e, smul_smul, mul_inv_cancel₀ hs_pos.ne']
      rw [hτ_eq, inner_smul_right, he0, mul_zero]
  set w : EuclideanSpace ℝ (Fin n) := gradient u y - ⟪gradient u y, ν⟫_ℝ • ν
  have hw_orth : ⟪ν, w⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one,
      real_inner_comm ν, sub_self]
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    calc ⟪w, w⟫_ℝ = ⟪gradient u y, w⟫_ℝ - ⟪gradient u y, ν⟫_ℝ * ⟪ν, w⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left]; simp
      _ = 0 := by rw [horth w hw_orth, hw_orth, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)

/-- **Arbitrary-dimension Pohozaev critical identity on Euclidean balls**: for `n ≥ 3`, `R > 0`,
`λ ∈ ℝ`, and `u ∈ C^2(ℝ^n)` vanishing on `∂B_R(0)` and solving `-Δ u = λ u + |u|^(2^* - 2) u` on
`B_R(0)`,
`λ ∫_{B_R(0)} u(x)^2 dx = (R / 2) ∫_{∂B_R(0)} ⟪∇ u(y), R⁻¹ • y⟫^2 dH^{n-1}(y)`. -/
theorem pohozaev_ball_critical_identity {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bdry : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R, u y = 0)
    (hu_pde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      -Laplacian.laplacian u x = lam * u x + |u x| ^ (TauCeti.sobolevCriticalExp n - 2) * u x) :
    lam * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ^ 2) =
      (R / 2) * ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪gradient u y, R⁻¹ • y⟫_ℝ ^ 2 ∂μHE[n - 1] := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set p : ℝ := TauCeti.sobolevCriticalExp n
  have hp_gt2 : 2 < p := by
    simp only [p, TauCeti.sobolevCriticalExp_def]; rw [lt_div_iff₀ hn2_pos]; linarith
  have hp_pos : 0 < p := by linarith
  let f : ℝ → ℝ := fun s ↦ lam * s + |s| ^ (p - 2) * s
  let F₀ : ℝ → ℝ := fun s ↦ (lam / 2) * s ^ 2 + (1 / p) * |s| ^ p
  have hF₀_deriv : ∀ s : ℝ, HasDerivAt F₀ (f s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (lam / 2) * t ^ 2) (lam * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (lam / 2)).congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / p) * |t| ^ p) (|s| ^ (p - 2) * s) s :=
      ((hasDerivAt_abs_rpow_of_two_lt hp_gt2 s).const_mul (1 / p)).congr_deriv
        (by field_simp [hp_pos.ne'])
    exact h1.add h2
  have hf_cont : Continuous f :=
    (continuous_const.mul continuous_id).add
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id)
  have hF₀_cd : ContDiff ℝ 1 F₀ :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hF₀_deriv s).differentiableAt,
      by rw [show deriv F₀ = f from funext fun s ↦ (hF₀_deriv s).deriv]; exact hf_cont⟩
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    ⟪x, gradient u x⟫_ℝ • gradient u x -
      ((1 / 2 : ℝ) * ‖gradient u x‖ ^ 2) • x +
      F₀ (u x) • x +
      (((n : ℝ) - 2) / 2 * u x) • gradient u x
  have hgrad_cd : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num))
  have hu_cd1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hP_cd : ContDiff ℝ 1 P := by
    have h1 := (contDiff_id.inner ℝ hgrad_cd).smul hgrad_cd
    have hgsq : ContDiff ℝ 1 (fun x ↦ ‖gradient u x‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using hgrad_cd.inner ℝ hgrad_cd
    have h2 := ((contDiff_const (c := (1 / 2 : ℝ))).mul hgsq).smul contDiff_id
    have h3 := (hF₀_cd.comp hu_cd1).smul contDiff_id
    have h4 := ((contDiff_const (c := ((n : ℝ) - 2) / 2)).mul hu_cd1).smul hgrad_cd
    exact ((h1.sub h2).add h3).add h4
  have hdiv_P : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      fderivDivergence P x = lam * u x ^ 2 := by
    intro x hx
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
    have hgrad_coord : ∀ z : EuclideanSpace ℝ (Fin n), ∀ j : Fin n,
        gradient u z j = fderiv ℝ u z (e j) := fun z j ↦ by
      have hd : DifferentiableAt ℝ u z := (hu_cd1.differentiable one_ne_zero).differentiableAt
      have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e j))
        hd.hasGradientAt.hasFDerivAt.fderiv
      rw [InnerProductSpace.toDual_apply_apply] at heq
      rw [heq, PiLp.inner_apply]
      simp [e, PiLp.single_apply]
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    have hlap_x : Laplacian.laplacian u x =
        ∑ j : Fin n, fderiv ℝ (fun z ↦ gradient u z j) x (e j) := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hd_fd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply,
        show (fun z ↦ gradient u z j) = fun z ↦ fderiv ℝ u z (e j) from
          funext fun z ↦ hgrad_coord z j]
    have hsymm : ∀ j k : Fin n,
        fderiv ℝ (fun z ↦ gradient u z k) x (e j) =
          fderiv ℝ (fun z ↦ gradient u z j) x (e k) := fun j k ↦ by
      let ev : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        fun m ↦ ContinuousLinearMap.apply ℝ ℝ (e m)
      have hjk : fderiv ℝ (fun z ↦ gradient u z k) x (e j) =
          fderiv ℝ (fderiv ℝ u) x (e j) (e k) := by
        rw [show (fun z ↦ gradient u z k) = (ev k) ∘ (fderiv ℝ u) from
          funext fun z ↦ hgrad_coord z k]
        exact congrArg (fun L ↦ L (e j)) ((ev k).hasFDerivAt.comp x hd_fd.hasFDerivAt).fderiv
      have hkj : fderiv ℝ (fun z ↦ gradient u z j) x (e k) =
          fderiv ℝ (fderiv ℝ u) x (e k) (e j) := by
        rw [show (fun z ↦ gradient u z j) = (ev j) ∘ (fderiv ℝ u) from
          funext fun z ↦ hgrad_coord z j]
        exact congrArg (fun L ↦ L (e k)) ((ev j).hasFDerivAt.comp x hd_fd.hasFDerivAt).fderiv
      rw [hjk, hkj]
      exact hu.contDiffAt.isSymmSndFDerivAt (by simp) (e j) (e k)
    rw [fderivDivergence_apply]
    have hterm : ∀ j : Fin n,
        fderiv ℝ (fun z ↦ P z j) x (e j) =
          (gradient u x j) ^ 2 +
            (∑ k : Fin n, x k * fderiv ℝ (fun z ↦ gradient u z k) x (e j)) * gradient u x j +
            ⟪x, gradient u x⟫_ℝ * fderiv ℝ (fun z ↦ gradient u z j) x (e j) -
            ((1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 +
              (∑ k : Fin n, gradient u x k * fderiv ℝ (fun z ↦ gradient u z k) x (e j)) * x j) +
            (F₀ (u x) + f (u x) * gradient u x j * x j) +
            (((n : ℝ) - 2) / 2 * (gradient u x j) ^ 2 +
              ((n : ℝ) - 2) / 2 * u x * fderiv ℝ (fun z ↦ gradient u z j) x (e j)) := by
      intro j
      let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
      have hd_id_k : ∀ k : Fin n, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z k)
          (proj k) x := fun k ↦ (proj k).hasFDerivAt
      have hd_gk : ∀ k : Fin n, DifferentiableAt ℝ (fun z ↦ gradient u z k) x := fun k ↦
        (((proj k).contDiff.comp hgrad_cd).differentiable one_ne_zero).differentiableAt
      have hd_inner : HasFDerivAt (fun z ↦ ⟪z, gradient u z⟫_ℝ)
          (∑ k : Fin n, (gradient u x k • proj k +
            x k • fderiv ℝ (fun z ↦ gradient u z k) x)) x := by
        have hsum_d := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
          (hd_id_k k).mul (hd_gk k).hasFDerivAt
        refine (hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
        · rw [PiLp.inner_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [mul_comm]
        · ext v
          simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hd_gsq : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖gradient u z‖ ^ 2)
          (∑ k : Fin n, gradient u x k • fderiv ℝ (fun z ↦ gradient u z k) x) x := by
        have hsum_d := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
          (((hd_gk k).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ))
        refine (hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
        · rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        · ext v
          simp only [sum_apply, smul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
      have hd_u : HasFDerivAt u (fderiv ℝ u x) x :=
        (hu_cd1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have hd_F₀ : HasFDerivAt (fun z ↦ F₀ (u z)) (f (u x) • fderiv ℝ u x) x :=
        (hF₀_deriv (u x)).comp_hasFDerivAt x hd_u
      have hd_total : HasFDerivAt (fun z ↦ P z j) _ x :=
        ((((hd_inner.mul (hd_gk j).hasFDerivAt).sub (hd_gsq.mul (hd_id_k j))).add
          (hd_F₀.mul (hd_id_k j))).add
          ((hd_u.const_mul (((n : ℝ) - 2) / 2)).mul (hd_gk j).hasFDerivAt)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            dsimp only [P]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul])
      rw [hd_total.fderiv]
      have hej_self : proj j (e j) = 1 := by simp [proj, e]
      have hej_sum : (∑ k : Fin n, gradient u x k * proj k (e j)) = gradient u x j := by
        rw [Finset.sum_eq_single j]
        · simp [proj, e]
        · intro k _ hkj; simp [proj, e, Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, hej_sum, hej_self, ← hgrad_coord x j]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have hhess_cancel :
        (∑ j : Fin n,
          (∑ k : Fin n, x k * fderiv ℝ (fun z ↦ gradient u z k) x (e j)) * gradient u x j) =
        ∑ j : Fin n,
          (∑ k : Fin n, gradient u x k * fderiv ℝ (fun z ↦ gradient u z k) x (e j)) * x j := by
      calc (∑ j : Fin n,
            (∑ k : Fin n, x k * fderiv ℝ (fun z ↦ gradient u z k) x (e j)) * gradient u x j)
          = ∑ j : Fin n, ∑ k : Fin n,
              x k * gradient u x j * fderiv ℝ (fun z ↦ gradient u z k) x (e j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin n, ∑ j : Fin n,
              x k * gradient u x j * fderiv ℝ (fun z ↦ gradient u z j) x (e k) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j k]
        _ = ∑ k : Fin n,
              (∑ j : Fin n, gradient u x j * fderiv ℝ (fun z ↦ gradient u z j) x (e k)) * x k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hgsq_sum : (∑ j : Fin n, (gradient u x j) ^ 2) = ‖gradient u x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hxg_sum : (∑ j : Fin n, f (u x) * gradient u x j * x j) =
        f (u x) * ⟪x, gradient u x⟫_ℝ := by
      have h1 : ⟪x, gradient u x⟫_ℝ = ∑ j : Fin n, gradient u x j * x j := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hhess_cancel, hgsq_sum, hxg_sum,
      show (∑ j : Fin n, ⟪x, gradient u x⟫_ℝ * fderiv ℝ (fun z ↦ gradient u z j) x (e j)) =
        ⟪x, gradient u x⟫_ℝ * Laplacian.laplacian u x by rw [hlap_x, Finset.mul_sum],
      show (∑ j : Fin n, ((n : ℝ) - 2) / 2 * u x * fderiv ℝ (fun z ↦ gradient u z j) x (e j)) =
        ((n : ℝ) - 2) / 2 * u x * Laplacian.laplacian u x by rw [hlap_x, Finset.mul_sum],
      show (∑ _j : Fin n, (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2) =
        (n : ℝ) * ((1 / 2 : ℝ) * ‖gradient u x‖ ^ 2) by simp,
      show (∑ _j : Fin n, F₀ (u x)) = (n : ℝ) * F₀ (u x) by simp,
      show (∑ j : Fin n, ((n : ℝ) - 2) / 2 * (gradient u x j) ^ 2) =
        ((n : ℝ) - 2) / 2 * ‖gradient u x‖ ^ 2 by rw [← Finset.mul_sum, hgsq_sum]]
    have hpde_x : Laplacian.laplacian u x = -f (u x) := by
      have h := hu_pde x hx; simp only [f, p]; linarith
    rw [hpde_x]
    simp only [F₀, f, p, TauCeti.sobolevCriticalExp_def]
    have hu_pow : |u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2) - 2) * (u x * u x) =
        |u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) := by
      have hexp_pos : 0 < 2 * (n : ℝ) / ((n : ℝ) - 2) := div_pos (by positivity) hn2_pos
      rw [show u x * u x = |u x| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs, sq]]
      rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
          Real.zero_rpow hexp_pos.ne']
      · rw [← Real.rpow_add hpos, sub_add_cancel]
    have hcalc :
        (n : ℝ) * (lam / 2 * u x ^ 2 + 1 / (2 * (n : ℝ) / ((n : ℝ) - 2)) *
            |u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) -
          ((n : ℝ) - 2) / 2 * u x *
            (lam * u x + |u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2) - 2) * u x) =
          lam * u x ^ 2 := by
      have hrew :
          ((n : ℝ) - 2) / 2 * u x *
            (lam * u x + |u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2) - 2) * u x) =
          ((n : ℝ) - 2) / 2 * lam * u x ^ 2 +
            ((n : ℝ) - 2) / 2 * (|u x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2) - 2) * (u x * u x)) := by
        ring
      rw [hrew, hu_pow]; field_simp [hn_pos.ne']; ring
    linarith
  have hcont_div : Continuous (fderivDivergence P) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (((EuclideanSpace.proj j).contDiff.comp hP_cd).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hdiv_int : IntegrableOn (fderivDivergence P) (ball 0 R) volume :=
    hcont_div.continuousOn.integrableOn_compact (isCompact_closedBall 0 R) |>.mono_set
      ball_subset_closedBall
  have hgg := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hn1 0 hR
    hP_cd.continuous.continuousOn hP_cd.contDiffOn hdiv_int
  rw [setIntegral_congr_fun measurableSet_ball hdiv_P, integral_const_mul] at hgg
  have hbdry_eq :
      EqOn (fun y ↦ ⟪P y, ‖y - 0‖⁻¹ • (y - 0)⟫_ℝ)
        (fun y ↦ (R / 2) * ⟪gradient u y, R⁻¹ • y⟫_ℝ ^ 2) (sphere 0 R) := by
    intro y hy
    have hy_norm : ‖y‖ = R := by simpa using hy
    have huy : u y = 0 := hu_bdry y hy
    have hF0_zero : F₀ 0 = 0 := by
      simp [F₀, Real.zero_rpow hp_pos.ne']
    have hgrad_rad := gradient_eq_radial_on_sphere hR hy
      (hu_cd1.differentiable one_ne_zero).differentiableAt hu_bdry
    set ν : EuclideanSpace ℝ (Fin n) := R⁻¹ • y
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy_norm, inv_mul_cancel₀ hR.ne']
    have hy_as_ν : y = R • ν := by simp [ν, smul_smul, mul_inv_cancel₀ hR.ne']
    simp only [sub_zero, hy_norm]
    change ⟪P y, ν⟫_ℝ = (R / 2) * ⟪gradient u y, ν⟫_ℝ ^ 2
    simp only [P, huy, hF0_zero, zero_smul, add_zero, mul_zero]
    rw [hgrad_rad]
    set gν : ℝ := ⟪gradient u y, ν⟫_ℝ
    have h1 : ⟪y, gν • ν⟫_ℝ = R * gν := by
      rw [hy_as_ν, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]
      simp [mul_comm]
    have h2 : ‖gν • ν‖ ^ 2 = gν ^ 2 := by
      rw [norm_smul, hν_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : ⟪y, ν⟫_ℝ = R := by
      rw [hy_as_ν, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; simp
    rw [h1, h2]
    simp only [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, h3,
      conj_trivial, one_pow, mul_one]
    ring
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hbdry_eq, integral_const_mul] at hgg
  exact hgg

/-- **Pohozaev classical non-existence theorem on `B_R(0)` (`n ≥ 3`, `λ ≤ 0`)**: every nonnegative
solution `u ∈ C^2(ℝ^n)` of `-Δ u = λ u + u^(2^* - 1)` on `B_R(0)` vanishing on `∂B_R(0)` with
`λ ≤ 0` vanishes identically on `closedBall 0 R`. -/
theorem eq_zero_on_closedBall_of_pohozaev_nonpos {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {lam : ℝ} (hlam : lam ≤ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, 0 ≤ u x)
    (hu_bdry : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R, u y = 0)
    (hu_pde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      -Laplacian.laplacian u x = lam * u x + u x ^ (TauCeti.sobolevCriticalExp n - 1)) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hp_gt2 : 2 < TauCeti.sobolevCriticalExp n := by
    rw [TauCeti.sobolevCriticalExp_def, lt_div_iff₀ hn2_pos]; linarith
  have hpde_abs : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      -Laplacian.laplacian u x =
        lam * u x + |u x| ^ (TauCeti.sobolevCriticalExp n - 2) * u x := by
    intro x hx
    rw [hu_pde x hx]
    congr 1
    have hux := hu_nn x hx
    rw [abs_of_nonneg hux]
    rcases eq_or_lt_of_le hux with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hpos.ne',
        show TauCeti.sobolevCriticalExp n - 2 + 1 = TauCeti.sobolevCriticalExp n - 1 by ring]
  have hpoh := pohozaev_ball_critical_identity hn hR lam hu hu_bdry hpde_abs
  have hrhs_nn :
      0 ≤ (R / 2) * ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪gradient u y, R⁻¹ • y⟫_ℝ ^ 2 ∂μHE[n - 1] :=
    mul_nonneg (by positivity)
      (setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ sq_nonneg _)
  have hlhs_np : lam * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
  have hprod0 : (R / 2) * ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
      ⟪gradient u y, R⁻¹ • y⟫_ℝ ^ 2 ∂μHE[n - 1] = 0 := le_antisymm (hpoh ▸ hlhs_np) hrhs_nn
  have hboth_zero :
      lam * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ^ 2) = 0 ∧
        ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          ⟪gradient u y, R⁻¹ • y⟫_ℝ ^ 2 ∂μHE[n - 1] = 0 :=
    ⟨hpoh.trans hprod0, (mul_eq_zero.mp hprod0).resolve_left (by positivity)⟩
  have hball_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0 := by
    rcases lt_or_eq_of_le hlam with hlam_neg | rfl
    · have hint_sq : IntegrableOn (fun x ↦ u x ^ 2) (ball 0 R) volume :=
        (hu.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
          |>.mono_set ball_subset_closedBall
      have hsq0 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ^ 2 = 0 :=
        (mul_eq_zero.mp hboth_zero.1).resolve_left hlam_neg.ne
      intro x hx
      exact sq_eq_zero_iff.mp (eq_zero_on_ball_of_setIntegral_eq_zero
        (hu.continuous.pow 2).continuousOn (fun z _ ↦ sq_nonneg (u z)) hint_sq hsq0 x hx)
    · have hgg_ball := PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball hn1 0 hR
      have hfin_sph : IsFiniteMeasure
          ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 R)) := by
        have hf := (isGaussGreenBoundaryDomain_iff.mp hgg_ball).2.2.2.1
        rwa [PaperLib.MeasureTheory.ballGaussGreenBundle_def,
          frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne'] at hf
      have hgrad_cd : ContDiff ℝ 1 (gradient u) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
          (hu.fderiv_right (by norm_num))
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪gradient u y, R⁻¹ • y⟫_ℝ
      have hg_cont : Continuous g := hgrad_cd.continuous.inner (continuous_id.const_smul R⁻¹)
      have hg2_int : Integrable (fun y ↦ g y ^ 2)
          ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 R)) := by
        obtain ⟨C, hC⟩ :=
          (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
            (hg_cont.pow 2).continuousOn
        exact @Integrable.of_bound _ _ _ _
          ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 R)) hfin_sph
          (fun y ↦ g y ^ 2) (hg_cont.pow 2).aestronglyMeasurable C
          (ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun y hy ↦ hC y hy)
      have hg2_ae : (fun y ↦ g y ^ 2) =ᵐ[(μHE[n - 1] : Measure _).restrict (sphere 0 R)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg (g y)) hg2_int).mp
          hboth_zero.2
      have hg_int_zero : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R, g y ∂μHE[n - 1] = 0 := by
        rw [integral_congr_ae (hg2_ae.mono fun y hy ↦ sq_eq_zero_iff.mp hy), integral_zero]
      have hdiv_grad : fderivDivergence (gradient u) = Laplacian.laplacian u := by
        ext x
        have hd_fd : DifferentiableAt ℝ (fderiv ℝ u) x :=
          ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
        rw [fderivDivergence_apply,
          TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hd_fd]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let ej := EuclideanSpace.single j (1 : ℝ)
        rw [EuclideanSpace.basisFun_apply]
        have hg_j : (fun z ↦ gradient u z j) = fun z ↦ fderiv ℝ u z ej := funext fun z ↦ by
          have hd : DifferentiableAt ℝ u z :=
            ((hu.of_le (by norm_num)).differentiable one_ne_zero).differentiableAt
          have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L ej)
            hd.hasGradientAt.hasFDerivAt.fderiv
          rw [InnerProductSpace.toDual_apply_apply] at heq
          rw [heq, PiLp.inner_apply]
          simp [ej, PiLp.single_apply]
        rw [hg_j]
      have hcont_dg : Continuous (fderivDivergence (gradient u)) := by
        rw [fderivDivergence_def]
        refine continuous_finsetSum _ fun j _ ↦ ?_
        let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
        exact ((pj.contDiff.comp hgrad_cd).continuous_fderiv
          one_ne_zero).clm_apply continuous_const
      have hgg_grad := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hn1 0 hR
        hgrad_cd.continuous.continuousOn hgrad_cd.contDiffOn
        (hcont_dg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R) |>.mono_set
          ball_subset_closedBall)
      have hsph_eq : EqOn (fun y ↦ ⟪gradient u y, ‖y - 0‖⁻¹ • (y - 0)⟫_ℝ) g (sphere 0 R) := by
        intro y hy
        have hy_norm : ‖y‖ = R := by simpa using hy
        simp [g, hy_norm]
      rw [hdiv_grad, setIntegral_congr_fun isClosed_sphere.measurableSet hsph_eq,
        hg_int_zero] at hgg_grad
      have hpow_zero :
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            u x ^ (TauCeti.sobolevCriticalExp n - 1) = 0 := by
        have heq_ball : EqOn (fun x ↦ u x ^ (TauCeti.sobolevCriticalExp n - 1))
            (fun x ↦ -Laplacian.laplacian u x) (ball 0 R) := fun x hx ↦ by
          have h := hu_pde x hx; linarith
        rw [setIntegral_congr_fun measurableSet_ball heq_ball, integral_neg, hgg_grad, neg_zero]
      have hpow_cont : ContinuousOn (fun x ↦ u x ^ (TauCeti.sobolevCriticalExp n - 1))
          (closedBall 0 R) := by
        have hmax_cont : Continuous
            (fun x ↦ (max (u x) 0) ^ (TauCeti.sobolevCriticalExp n - 1)) :=
          (hu.continuous.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
        refine hmax_cont.continuousOn.congr fun x hx ↦ ?_
        dsimp only
        rcases lt_or_eq_of_le (mem_closedBall_iff_norm.mp hx) with hlt | heq
        · rw [max_eq_left (hu_nn x (by simpa using hlt))]
        · rw [hu_bdry x (by simpa using heq), max_self]
      have hpow_int : IntegrableOn (fun x ↦ u x ^ (TauCeti.sobolevCriticalExp n - 1))
          (ball 0 R) volume :=
        (hpow_cont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          ball_subset_closedBall
      intro x hx
      have h0 := eq_zero_on_ball_of_setIntegral_eq_zero (hpow_cont.mono ball_subset_closedBall)
        (fun z hz ↦ Real.rpow_nonneg (hu_nn z hz) _) hpow_int hpow_zero x hx
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hu_nn x hx) (Ne.symm hne)) _).ne' h0
  intro x hx
  rcases lt_or_eq_of_le (mem_closedBall_iff_norm.mp hx) with hlt | heq
  · exact hball_zero x (by simpa using hlt)
  · exact hu_bdry x (by simpa using heq)

-- Whole-space hypothesis-sharpness check on `ℝ^4`: without `u|_{∂B_1} = 0`,
-- the bubble `aubinTalentiBubble 4 1 0` is `C^∞`, strictly positive on `ℝ^4`, and solves
-- `-Δ u = u^3`.
example :
    let U := aubinTalentiBubble 4 1 0
    ContDiff ℝ (⊤ : ℕ∞) U ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), 0 < U x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), -Laplacian.laplacian U x = U x ^ 3) := by
  intro U
  refine ⟨contDiff_aubinTalentiBubble 4 1 0,
    fun x ↦ aubinTalentiBubble_pos (by decide) zero_lt_one 0 x, fun x ↦ ?_⟩
  have hpde := neg_laplacian_aubinTalentiBubble (by decide : 3 ≤ 4) zero_lt_one 0 x
  have hexp : TauCeti.sobolevCriticalExp 4 - 1 = ((3 : ℕ) : ℝ) := by
    rw [TauCeti.sobolevCriticalExp_def]; norm_num
  rw [hexp, Real.rpow_natCast] at hpde
  exact hpde

end PaperLib.Analysis.NonlinearPotentialPDE

end
