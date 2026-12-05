/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Order.Support
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Outgoing Helmholtz Fundamental Solution and Lippmann--Schwinger Formula

Develops the fundamental solution theory for the three-dimensional Helmholtz operator $\Delta + k^2$
on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with the outgoing Sommerfeld radiation convention
(under standard Lean axioms), following Colton--Kress, *Inverse Acoustic and Electromagnetic
Scattering Theory*, Sections 2.1--2.2, and Evans, *Partial Differential Equations*, Section 2.2.

## Main declarations

* `HelmholtzPDE.helmholtzGreen3D`: outgoing 3D Helmholtz Green kernel $\Phi_k(x, y)$.
* `HelmholtzPDE.laplacian_helmholtzGreen3D_add_sq_mul`: $(\Delta_x + k^2)\Phi_k = 0$ off diagonal.
* `HelmholtzPDE.integrableOn_norm_rpow_helmholtzGreen3D`,
  `HelmholtzPDE.exists_bound_integral_norm_rpow_helmholtzGreen3D`: $L^p$ ($p < 3$) bounds.
* `HelmholtzPDE.IsSommerfeldOutgoing3D`, `HelmholtzPDE.isSommerfeldOutgoing3D_helmholtzGreen3D`:
  3D Sommerfeld outgoing condition and verification for $\Phi_k(\cdot, y)$.
* `HelmholtzPDE.integral_laplacian_add_sq_mul_helmholtzGreen3D`,
  `HelmholtzPDE.lippmannSchwinger_eq_integral_helmholtzGreen3D`: fundamental solution and
  Lippmann--Schwinger representation.

## Formalization notes

None.
-/

public section
noncomputable section
namespace HelmholtzPDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Outgoing 3D Helmholtz fundamental solution $\Phi_k(x,y) = e^{ik\|x-y\|}G_3(x-y)$, totalized
to $0$ on the diagonal $x = y$ via `TauCeti.newtonianKernel 3`. -/
def helmholtzGreen3D (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) * (TauCeti.newtonianKernel 3 (x - y) : ℂ)

/-- Unfolding identity for `HelmholtzPDE.helmholtzGreen3D`. -/
theorem helmholtzGreen3D_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x y = Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) *
      (TauCeti.newtonianKernel 3 (x - y) : ℂ) := by rw [helmholtzGreen3D]

/-- Totalized diagonal value $\Phi_k(x, x) = 0$. -/
@[simp] theorem helmholtzGreen3D_self (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x x = 0 := by
  rw [helmholtzGreen3D_def, sub_self, TauCeti.newtonianKernel_zero, Complex.ofReal_zero, mul_zero]

/-- Symmetry of the three-dimensional Helmholtz Green kernel: $\Phi_k(x, y) = \Phi_k(y, x)$. -/
theorem helmholtzGreen3D_comm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x y = helmholtzGreen3D k y x := by
  rw [helmholtzGreen3D_def, helmholtzGreen3D_def, norm_sub_rev, TauCeti.newtonianKernel_sub_comm]

/-- Off-diagonal closed form $\Phi_k(x, y) = \frac{e^{i k \|x - y\|}}{4 \pi \|x - y\|}$. -/
theorem helmholtzGreen3D_eq_of_ne (k : ℝ) {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    helmholtzGreen3D k x y =
      Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  have hne : (‖x - y‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  rw [helmholtzGreen3D_def, TauCeti.newtonianKernel_three, Complex.ofReal_inv]
  push_cast; field_simp [hne, Real.pi_ne_zero]

private lemma helmholtzGreen3D_eq_div (k : ℝ) (x y : E3) : helmholtzGreen3D k x y =
    Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y <;> [subst hxy; exact helmholtzGreen3D_eq_of_ne k hxy]; simp

/-- Exact modulus identity $\|\Phi_k(x, y)\| = (4 \pi \|x - y\|)^{-1}$ for all $x, y$. -/
@[simp] theorem norm_helmholtzGreen3D (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖helmholtzGreen3D k x y‖ = (4 * Real.pi * ‖x - y‖)⁻¹ := by
  rw [helmholtzGreen3D_def, norm_mul, show Complex.I * (k : ℂ) * (‖x - y‖ : ℂ) =
    ↑(k * ‖x - y‖) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, TauCeti.newtonianKernel_three, Real.norm_of_nonneg (by positivity)]

/-- Pointwise modulus bound on `HelmholtzPDE.helmholtzGreen3D` from a positive distance bound. -/
theorem norm_helmholtzGreen3D_le_of_dist (k : ℝ) {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 0 < r) (hxy : r ≤ dist x y) : ‖helmholtzGreen3D k x y‖ ≤ (4 * Real.pi * r)⁻¹ := by
  rw [norm_helmholtzGreen3D, ← dist_eq_norm]; exact inv_anti₀ (by positivity) (by gcongr)

private def radialHelmholtz (k r : ℝ) : ℂ :=
  ((4 * Real.pi * r)⁻¹ : ℝ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))

private lemma helmholtzGreen3D_eq_radialHelmholtz (k : ℝ) (x y : E3) :
    helmholtzGreen3D k x y = radialHelmholtz k ‖x - y‖ := by
  rw [helmholtzGreen3D_eq_div, radialHelmholtz, div_eq_inv_mul]; push_cast; rfl

private lemma contDiffAt_radialHelmholtz {n : ℕ∞ω} (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n (radialHelmholtz k) r := by
  have hof : ContDiff ℝ n (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hof.contDiffAt.comp r ((contDiffAt_const.mul contDiffAt_id).inv
    (mul_ne_zero (by positivity) hr))).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt

private lemma hasDerivAt_radialHelmholtz (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialHelmholtz k) ((Complex.I * (k : ℂ) - (r : ℂ)⁻¹) * radialHelmholtz k r) r := by
  have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ))) r :=
    (by simpa using hof.const_mul (Complex.I * (k : ℂ)) :
      HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ)) _ r).cexp
  have hden : HasDerivAt (fun t : ℝ ↦ 4 * (Real.pi : ℂ) * (t : ℂ)) (4 * (Real.pi : ℂ)) r := by
    simpa using hof.const_mul (4 * (Real.pi : ℂ))
  have hne : (4 * (Real.pi : ℂ) * (r : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, hr]
  rw [show radialHelmholtz k = fun t : ℝ ↦
    Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (4 * (Real.pi : ℂ) * (t : ℂ)) by
    ext t; simp [radialHelmholtz, div_eq_inv_mul]]
  refine (hexp.div hden hne).congr_deriv ?_
  dsimp only [radialHelmholtz]; field_simp [hne, Complex.ofReal_ne_zero.mpr hr, Real.pi_ne_zero]

private lemma hasDerivAt_deriv_radialHelmholtz (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (radialHelmholtz k))
      ((-2 * (r : ℂ)⁻¹) * deriv (radialHelmholtz k) r - (k : ℂ) ^ 2 * radialHelmholtz k r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd_ev : deriv (radialHelmholtz k) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (Complex.I * (k : ℂ) - (t : ℂ)⁻¹) * radialHelmholtz k t :=
    (continuousAt_id.eventually_ne hr).mono fun _ ht ↦ (hasDerivAt_radialHelmholtz k ht).deriv
  have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have hinv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r :=
    (hof.inv hrC).congr_deriv (by field_simp [hrC])
  have hfac : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) - (t : ℂ)⁻¹) ((r : ℂ) ^ 2)⁻¹ r :=
    ((hasDerivAt_const r (Complex.I * (k : ℂ))).sub hinv).congr_deriv (by ring)
  have hrad := hasDerivAt_radialHelmholtz k hr
  refine ((hfac.mul hrad).congr_of_eventuallyEq hd_ev).congr_deriv ?_
  rw [hrad.deriv]; field_simp [hrC]; congr 1
  linear_combination (r : ℂ) ^ 2 * (k : ℂ) ^ 2 * Complex.I_sq

/-- Away from the diagonal $x = y$, $z \mapsto \Phi_k(z, y)$ is smooth of every order $n$. -/
theorem contDiffAt_helmholtzGreen3D {n : ℕ∞ω} (k : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z ↦ helmholtzGreen3D k z y) x := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm : ContDiffAt ℝ n (fun z : E3 ↦ ‖z - y‖) x :=
    (contDiffAt_norm ℝ hsub).comp x (contDiffAt_id.sub contDiffAt_const)
  simpa only [Function.comp_def, helmholtzGreen3D_eq_radialHelmholtz] using
    (contDiffAt_radialHelmholtz k (norm_ne_zero_iff.mpr hsub)).comp x hnorm

private lemma hasFDerivAt_helmholtzGreen3D (k : ℝ) {x y : E3} (hxy : x ≠ y) :
    HasFDerivAt (fun z ↦ helmholtzGreen3D k z y) ((‖x - y‖⁻¹ • innerSL ℝ (x - y)).smulRight
      ((Complex.I * (k : ℂ) - (‖x - y‖ : ℂ)⁻¹) * helmholtzGreen3D k x y)) x := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm : HasFDerivAt (fun z : E3 ↦ ‖z - y‖) (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x :=
    ((TauCeti.hasFDerivAt_norm_of_ne hsub).comp x
      ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by ext v; simp)
  have hrad := (hasDerivAt_radialHelmholtz k (norm_ne_zero_iff.mpr hsub)).hasFDerivAt
  rw [show (fun z ↦ helmholtzGreen3D k z y) = radialHelmholtz k ∘ fun z ↦ ‖z - y‖ from
    funext fun z ↦ helmholtzGreen3D_eq_radialHelmholtz k z y]
  refine (hrad.comp x hnorm).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    Complex.real_smul, ← helmholtzGreen3D_eq_radialHelmholtz]

/-- Directional Fréchet derivative formula for $z \mapsto \Phi_k(z, y)$ off the diagonal. -/
theorem fderiv_helmholtzGreen3D_apply (k : ℝ) {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z ↦ helmholtzGreen3D k z y) x v = (Complex.I * (k : ℂ) - (‖x - y‖ : ℂ)⁻¹) *
      ((‖x - y‖⁻¹ * ⟪x - y, v⟫_ℝ : ℝ) : ℂ) * helmholtzGreen3D k x y := by
  rw [(hasFDerivAt_helmholtzGreen3D k hxy).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.real_smul]; ring

private lemma laplacian_clm_radialHelmholtz (l : ℂ →L[ℝ] ℝ) (k : ℝ) {x y : E3} (hxy : x ≠ y) :
    l (Δ (fun z ↦ helmholtzGreen3D k z y) x) = -k ^ 2 * l (helmholtzGreen3D k x y) := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  set r := ‖x - y‖; have hr : r ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hd1_ev : deriv (l ∘ radialHelmholtz k) =ᶠ[𝓝 r] fun t ↦ l (deriv (radialHelmholtz k) t) := by
    filter_upwards [continuousAt_id.eventually_ne hr] with t ht
    rw [(hasDerivAt_radialHelmholtz (r := t) k ht).deriv]
    exact (l.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_radialHelmholtz (r := t) k ht)).deriv
  have hd2 : deriv (deriv (l ∘ radialHelmholtz k)) r =
      l ((-2 * (r : ℂ)⁻¹) * deriv (radialHelmholtz k) r - (k : ℂ) ^ 2 * radialHelmholtz k r) :=
    ((l.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_deriv_radialHelmholtz k hr)).congr_of_eventuallyEq hd1_ev).deriv
  have hrad := (l.contDiff.contDiffAt.comp r (contDiffAt_radialHelmholtz (n := 2) k hr) :
    ContDiffAt ℝ 2 (l ∘ radialHelmholtz k) r).laplacian_comp_norm hsub
  rw [finrank_euclideanSpace_fin] at hrad
  have hclm := (contDiffAt_helmholtzGreen3D (n := 2) k hxy).laplacian_CLM_comp_left (l := l)
  change Δ (fun z ↦ l (helmholtzGreen3D k z y)) x = l (Δ (fun z ↦ helmholtzGreen3D k z y) x) at hclm
  rw [← hclm, show (fun z : E3 ↦ l (helmholtzGreen3D k z y)) =
      fun z ↦ (fun w ↦ (l ∘ radialHelmholtz k) ‖w‖) (z + -y) by
      ext z; simp [sub_eq_add_neg, helmholtzGreen3D_eq_radialHelmholtz],
    congrFun (TauCeti.laplacian_comp_add_right (fun w ↦ (l ∘ radialHelmholtz k) ‖w‖) (-y)) x,
    (sub_eq_add_neg x y).symm, hrad, hd2, hd1_ev.eq_of_nhds, helmholtzGreen3D_eq_radialHelmholtz,
    show (-2 * (r : ℂ)⁻¹) * deriv (radialHelmholtz k) r =
      (-2 * r⁻¹ : ℝ) • deriv (radialHelmholtz k) r by simp [Complex.real_smul],
    show (k : ℂ) ^ 2 * radialHelmholtz k r = (k ^ 2 : ℝ) • radialHelmholtz k r by
      simp [Complex.real_smul, pow_two], map_sub, map_smul, map_smul]
  norm_num [smul_eq_mul]; field_simp [hr]; ring

/-- Off the diagonal $x \ne y$, $(\Delta_x + k^2)\Phi_k(x, y) = 0$. -/
theorem laplacian_helmholtzGreen3D_add_sq_mul (k : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    Δ (fun z ↦ helmholtzGreen3D k z y) x + (k : ℂ) ^ 2 * helmholtzGreen3D k x y = 0 := by
  have hre := laplacian_clm_radialHelmholtz Complex.reCLM k hxy
  have him := laplacian_clm_radialHelmholtz Complex.imCLM k hxy
  simp only [Complex.reCLM_apply] at hre; simp only [Complex.imCLM_apply] at him
  apply Complex.ext <;> simp [hre, him, pow_two]

private lemma measurable_helmholtzGreen3D (k : ℝ) (y : E3) :
    Measurable (fun z ↦ helmholtzGreen3D k z y) := by
  rw [funext fun z ↦ helmholtzGreen3D_eq_div k z y]; fun_prop

private lemma integrableOn_norm_rpow_helmholtzGreen3D_ball (k : ℝ) (x : E3) {p R : ℝ}
    (hp3 : p < 3) : IntegrableOn (fun y ↦ ‖helmholtzGreen3D k x y‖ ^ p) (ball x R) volume := by
  by_cases hR : R ≤ 0
  · rw [ball_eq_empty.mpr hR]; exact integrableOn_empty
  · push Not at hR
    have hrp : ∀ y : E3, ‖helmholtzGreen3D k x y‖ ^ p = (4 * Real.pi)⁻¹ ^ p * ‖y - x‖ ^ (-p) :=
      fun y ↦ by rw [norm_helmholtzGreen3D, norm_sub_rev, mul_inv_rev,
        Real.mul_rpow (inv_nonneg.mpr (norm_nonneg _)) (by positivity),
        Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _), mul_comm]
    rw [funext hrp, TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := x) (r := R)
      (f := fun t ↦ (4 * Real.pi)⁻¹ ^ p * t ^ (-p)), finrank_euclideanSpace_fin]
    have hi : IntegrableOn (fun t : ℝ ↦ (4 * Real.pi)⁻¹ ^ p * t ^ (2 - p)) (Ioo 0 R) :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := 2 - p)
        (by linarith)).1).mono_set Ioo_subset_Ioc_self).const_mul _
    refine hi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only; rw [smul_eq_mul, show (3 : ℕ) - 1 = 2 by rfl, ← Real.rpow_natCast t 2,
      Nat.cast_ofNat, ← mul_assoc, mul_comm (t ^ (2 : ℝ)), mul_assoc, ← Real.rpow_add ht.1,
      ← sub_eq_add_neg]

/-- For $p < 3$, $\|\Phi_k(x, \cdot)\|^p$ is integrable on bounded sets in $\mathbb{R}^3$. -/
theorem integrableOn_norm_rpow_helmholtzGreen3D (k : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {p : ℝ} (hp3 : p < 3) {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : Bornology.IsBounded s) :
    IntegrableOn (fun y ↦ ‖helmholtzGreen3D k x y‖ ^ p) s volume := by
  obtain ⟨R, _, hsR⟩ := hs.subset_ball_lt 0 x
  exact (integrableOn_norm_rpow_helmholtzGreen3D_ball k x hp3).mono_set hsR

/-- The outgoing 3D Helmholtz Green kernel is locally integrable on $\mathbb{R}^3$. -/
theorem locallyIntegrable_helmholtzGreen3D (k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    LocallyIntegrable (fun z ↦ helmholtzGreen3D k z y) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  refine ((integrableOn_norm_rpow_helmholtzGreen3D k y (by norm_num : (1 : ℝ) < 3)
    hK.isBounded).congr_fun (fun z _ ↦ Real.rpow_one _) hK.measurableSet).mono'
    (measurable_helmholtzGreen3D k y).aestronglyMeasurable ?_
  filter_upwards with z; rw [helmholtzGreen3D_comm]

/-- Uniform $L^p$ bound ($0 \le p < 3$) for $\Phi_k(x, \cdot)$ on any bounded set $s \subseteq
\mathbb{R}^3$, uniform over all poles $x \in \mathbb{R}^3$. -/
theorem exists_bound_integral_norm_rpow_helmholtzGreen3D (k : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp3 : p < 3) {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : Bornology.IsBounded s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫ y in s, ‖helmholtzGreen3D k x y‖ ^ p ≤ C := by
  obtain ⟨R, hR, hsR⟩ := hs.subset_ball_lt 0 0
  let I₀ : ℝ := ∫ z in ball (0 : E3) (3 * R), ‖helmholtzGreen3D k 0 z‖ ^ p
  let I₁ : ℝ := (4 * Real.pi * R)⁻¹ ^ p * volume.real (ball (0 : E3) R)
  refine ⟨max I₀ I₁, le_max_of_le_right (by positivity), fun x ↦ ?_⟩
  by_cases hdist : dist x 0 < 2 * R
  · have hsub : s ⊆ ball x (3 * R) := fun y hy ↦ by
      rw [mem_ball]; linarith [mem_ball.mp (hsR hy), dist_triangle y 0 x, dist_comm 0 x]
    have hle := setIntegral_mono_set (integrableOn_norm_rpow_helmholtzGreen3D_ball k x hp3)
      (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall hsub)
    have heq : (∫ y in ball x (3 * R), ‖helmholtzGreen3D k x y‖ ^ p) = I₀ := by
      rw [← (measurePreserving_add_left (volume : Measure E3) x).setIntegral_preimage_emb
        (measurableEmbedding_addLeft x), preimage_add_ball, sub_self]
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      rw [norm_helmholtzGreen3D, norm_helmholtzGreen3D, sub_add_cancel_left, zero_sub]
    exact hle.trans (heq ▸ le_max_left I₀ I₁)
  · have hbound : ∀ y ∈ s, ‖(‖helmholtzGreen3D k x y‖ ^ p : ℝ)‖ ≤ (4 * Real.pi * R)⁻¹ ^ p := by
      intro y hy; rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_helmholtzGreen3D_le_of_dist k hR
        (by linarith [not_lt.mp hdist, mem_ball.mp (hsR hy), dist_triangle x y 0])) hp0
    have hle_s : (∫ y in s, ‖helmholtzGreen3D k x y‖ ^ p) ≤
        (4 * Real.pi * R)⁻¹ ^ p * volume.real s :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_setIntegral_le_of_norm_le_const
        ((measure_mono hsR).trans_lt measure_ball_lt_top) hbound)
    exact (hle_s.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono hsR measure_ball_lt_top.ne) (by positivity))).trans (le_max_right I₀ I₁)

/-- The three-dimensional **Sommerfeld outgoing radiation condition** at wavenumber $k$. -/
def IsSommerfeldOutgoing3D (k : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  (∃ C R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → ‖x‖ * ‖v x‖ ≤ C) ∧
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * v x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0)

/-- Unfolding identity for `HelmholtzPDE.IsSommerfeldOutgoing3D`. -/
theorem isSommerfeldOutgoing3D_def (k : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsSommerfeldOutgoing3D k v =
      ((∃ C R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → ‖x‖ * ‖v x‖ ≤ C) ∧
        Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * v x‖)
          (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0)) := by rw [IsSommerfeldOutgoing3D]

/-- Logical equivalence unfolding `HelmholtzPDE.IsSommerfeldOutgoing3D`. -/
@[simp] theorem isSommerfeldOutgoing3D_iff (k : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsSommerfeldOutgoing3D k v ↔
      (∃ C R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → ‖x‖ * ‖v x‖ ≤ C) ∧
        Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * v x‖)
          (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) := by rw [IsSommerfeldOutgoing3D]

/-- Positive witness: the zero function satisfies the Sommerfeld outgoing condition. -/
theorem isSommerfeldOutgoing3D_zero (k : ℝ) :
    IsSommerfeldOutgoing3D k (0 : EuclideanSpace ℝ (Fin 3) → ℂ) :=
  ⟨⟨0, 0, fun _ _ ↦ by simp⟩, by simp⟩

/-- Negative witness: the constant function $1$ fails the Sommerfeld outgoing condition. -/
theorem not_isSommerfeldOutgoing3D_const_one (k : ℝ) :
    ¬ IsSommerfeldOutgoing3D k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℂ)) := by
  rintro ⟨⟨C, R, hCR⟩, -⟩
  let r : ℝ := max R 0 + |C| + 1; let x : E3 := EuclideanSpace.single 0 r
  have hx : ‖x‖ = r := by simp [x, PiLp.norm_single, abs_of_pos (by positivity : 0 < r)]
  have hle := hCR x (by rw [hx]; linarith [le_max_left R 0, abs_nonneg C])
  simp only [norm_one, mul_one, hx] at hle; linarith [le_max_right R 0, le_abs_self C]

/-- The outgoing Helmholtz Green kernel $x \mapsto \Phi_k(x, y)$ satisfies the three-dimensional
Sommerfeld outgoing radiation condition for every pole $y \in \mathbb{R}^3$. -/
theorem isSommerfeldOutgoing3D_helmholtzGreen3D (k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    IsSommerfeldOutgoing3D k (fun x ↦ helmholtzGreen3D k x y) := by
  refine ⟨⟨(2 * Real.pi)⁻¹, 2 * ‖y‖ + 1, fun x hx ↦ ?_⟩, ?_⟩
  · have hxpos : 0 < ‖x‖ := by linarith [norm_nonneg y]
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    rw [norm_helmholtzGreen3D, ← div_eq_mul_inv]
    exact (by gcongr : ‖x‖ / (4 * Real.pi * ‖x - y‖) ≤ ‖x‖ / (4 * Real.pi * (‖x‖ / 2))).trans_eq
      (by field_simp [hxpos.ne', Real.pi_ne_zero]; ring)
  · have hlim : Tendsto (fun x : E3 ↦ (4 * |k| * ‖y‖ + 2) / (2 * Real.pi) * ‖x‖⁻¹)
        (Filter.cocompact E3) (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := E3))).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * ‖y‖ + 1)] with x hx
    have hxpos : 0 < ‖x‖ := by linarith [norm_nonneg y]
    have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    have hxy_pos : 0 < ‖x - y‖ := by linarith
    rw [fderiv_helmholtzGreen3D_apply k (sub_ne_zero.mp (norm_pos_iff.mp hxy_pos))]
    set q : ℝ := ‖x - y‖⁻¹ * ⟪x - y, ‖x‖⁻¹ • x⟫_ℝ
    rw [show (Complex.I * (k : ℂ) - (‖x - y‖ : ℂ)⁻¹) * (q : ℂ) * helmholtzGreen3D k x y -
          Complex.I * (k : ℂ) * helmholtzGreen3D k x y =
        (Complex.I * (k : ℂ) * ((q - 1 : ℝ) : ℂ) - ((‖x - y‖⁻¹ * q : ℝ) : ℂ)) *
          helmholtzGreen3D k x y by push_cast; ring, norm_mul, norm_helmholtzGreen3D]
    have hq_abs : |q| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hxy_pos.le)]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (inv_nonneg.mpr hxy_pos.le)).trans_eq (by rw [norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne', mul_one,
          inv_mul_cancel₀ hxy_pos.ne'])
    have hq_sub : |q - 1| ≤ 2 * ‖y‖ / ‖x - y‖ := by
      have hnum_le : |⟪x - y, x⟫_ℝ - ‖x - y‖ * ‖x‖| ≤ 2 * ‖y‖ * ‖x‖ := by
        rw [show ⟪x - y, x⟫_ℝ - ‖x - y‖ * ‖x‖ = ‖x‖ * (‖x‖ - ‖x - y‖) - ⟪y, x⟫_ℝ by
          rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hxpos.le]
        linarith [mul_le_mul_of_nonneg_left (by simpa using abs_norm_sub_norm_le x (x - y) :
          |‖x‖ - ‖x - y‖| ≤ ‖y‖) hxpos.le, abs_real_inner_le_norm y x]
      rw [show q - 1 = (⟪x - y, x⟫_ℝ - ‖x - y‖ * ‖x‖) / (‖x - y‖ * ‖x‖) by
          simp only [q, inner_smul_right]; field_simp [hxy_pos.ne', hxpos.ne'],
        abs_div, abs_of_pos (mul_pos hxy_pos hxpos)]
      exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq
        (by field_simp [hxy_pos.ne', hxpos.ne'])
    have h1 : ‖x - y‖⁻¹ ≤ 2 * ‖x‖⁻¹ := by
      simpa [one_div, div_eq_mul_inv] using
        (div_le_div_iff₀ hxy_pos hxpos).mpr (by linarith : 1 * ‖x‖ ≤ 2 * ‖x - y‖)
    have hcoef : ‖Complex.I * (k : ℂ) * ((q - 1 : ℝ) : ℂ) - ((‖x - y‖⁻¹ * q : ℝ) : ℂ)‖ ≤
        (4 * |k| * ‖y‖ + 2) * ‖x‖⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hxy_pos.le)]
      calc |k| * |q - 1| + ‖x - y‖⁻¹ * |q|
        _ ≤ |k| * (2 * ‖y‖ / ‖x - y‖) + ‖x - y‖⁻¹ * 1 := by gcongr
        _ = (2 * |k| * ‖y‖ + 1) * ‖x - y‖⁻¹ := by ring
        _ ≤ (2 * |k| * ‖y‖ + 1) * (2 * ‖x‖⁻¹) := by gcongr
        _ = (4 * |k| * ‖y‖ + 2) * ‖x‖⁻¹ := by ring
    have hG : (4 * Real.pi * ‖x - y‖)⁻¹ ≤ (2 * Real.pi * ‖x‖)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos])
    exact (by gcongr : _ ≤ ‖x‖ * (((4 * |k| * ‖y‖ + 2) * ‖x‖⁻¹) * (2 * Real.pi * ‖x‖)⁻¹)).trans_eq
      (by field_simp [hxpos.ne', Real.pi_ne_zero])

private def greenBoundaryFlux (k : ℝ) (u : E3 → ℂ) (c x z : E3) : ℂ :=
  fderiv ℝ u z (‖z - c‖⁻¹ • (z - c)) * helmholtzGreen3D k z x -
    u z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z - c‖⁻¹ • (z - c))

private lemma muHE2_sphere_eq (c : E3) {r : ℝ} (hr : 0 < r) :
    (μHE[2] : Measure E3) (sphere c r) = ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere c hr
  rw [finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three] at h; norm_num at h
  rw [h, ← ENNReal.ofReal_pow hr.le, show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma muHE2_real_sphere_eq (c : E3) {r : ℝ} (hr : 0 < r) :
    (μHE[2] : Measure E3).real (sphere c r) = 4 * Real.pi * r ^ 2 := by
  rw [Measure.real_def, muHE2_sphere_eq c hr, ENNReal.toReal_ofReal (by positivity)]

private lemma isFiniteMeasure_sphere (c : E3) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((μHE[2] : Measure E3).restrict (sphere c r)) :=
  ⟨by rw [Measure.restrict_apply_univ, muHE2_sphere_eq c hr]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_sphere_of_continuousOn {f : E3 → ℂ} {c : E3} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere c r)) : IntegrableOn f (sphere c r) μHE[2] := by
  have := isFiniteMeasure_sphere c hr
  obtain ⟨B, hB⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hf
  refine (integrable_const B).mono' (hf.aestronglyMeasurable isClosed_sphere.measurableSet) ?_
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with z hz; exact hB z hz

private lemma tendsto_setIntegral_indicator {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {s : Set E3} {A : α → Set E3} (hA : ∀ i, MeasurableSet (A i))
    {g : E3 → ℂ} (hg : IntegrableOn g s volume)
    (hae : ∀ᵐ z ∂volume.restrict s, ∀ᶠ i in l, z ∈ A i) :
    Tendsto (fun i ↦ ∫ z in s ∩ A i, g z) l (𝓝 (∫ z in s, g z)) :=
  (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict s) (l := l)
    (F := fun i ↦ (A i).indicator g) (f := g) (bound := fun z ↦ ‖g z‖)
    (Eventually.of_forall fun i ↦ hg.aestronglyMeasurable.indicator (hA i))
    (Eventually.of_forall fun i ↦ ae_of_all _ fun z ↦ by by_cases hz : z ∈ A i <;> simp [hz])
    hg.norm (hae.mono fun z hz ↦ (tendsto_const_nhds (x := g z)).congr'
      (hz.mono fun _ hi ↦ (indicator_of_mem hi _).symm))).congr fun i ↦ by
    rw [setIntegral_indicator (hA i)]

private lemma greenSecondIdentity_ball_sdiff_ball (k : ℝ) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u)
    (x₀ x : E3) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hsub : closedBall x ε ⊆ ball x₀ R) :
    (∫ z in ball x₀ R \ ball x ε, (Δ u z + (k : ℂ) ^ 2 * u z) * helmholtzGreen3D k z x) =
      (∫ z in sphere x₀ R, greenBoundaryFlux k u x₀ x z ∂μHE[2]) -
      (∫ z in sphere x ε, greenBoundaryFlux k u x x z ∂μHE[2]) := by
  let e : Fin 3 → E3 := fun j ↦ EuclideanSpace.single j 1
  let Φ : E3 → ℂ := fun z ↦ helmholtzGreen3D k z x
  let G : Fin 3 → E3 → ℂ := fun j z ↦ fderiv ℝ u z (e j) * Φ z - u z * fderiv ℝ Φ z (e j)
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hG_cd : ∀ j : Fin 3, ∀ z ∈ (Set.univ : Set E3), z ≠ x → ContDiffAt ℝ 1 (G j) z :=
    fun j z _ hzx ↦ by
      have hΦ2 : ContDiffAt ℝ 2 Φ z := contDiffAt_helmholtzGreen3D k hzx
      exact ((hu1.contDiffAt.clm_apply contDiffAt_const).mul (hΦ2.of_le (by norm_num))).sub
        ((hu.of_le (by norm_num)).contDiffAt.mul
          ((hΦ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))
  have hval := (PaperLib.MeasureTheory.integral_sum_fderiv_single_sdiff_ball (by norm_num : 1 ≤ 3)
    isOpen_ball isBounded_ball isOpen_univ (subset_univ _)
    (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball (by norm_num : 1 ≤ 3) x₀ hR)
    hε hsub hG_cd).2.2.2
  have hdiv_eq : EqOn (fun z ↦ ∑ j : Fin 3, fderiv ℝ (G j) z (e j))
      (fun z ↦ (Δ u z + (k : ℂ) ^ 2 * u z) * Φ z) (ball x₀ R \ ball x ε) := fun z hz ↦ by
    have hzx : z ≠ x := fun h ↦ hz.2 (h ▸ mem_ball_self hε)
    have hΦ2 : ContDiffAt ℝ 2 Φ z := contDiffAt_helmholtzGreen3D k hzx
    have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z := hu1.differentiable one_ne_zero z
    have hdΦ_diff : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
      (hΦ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hterm : ∀ j : Fin 3, fderiv ℝ (G j) z (e j) =
        fderiv ℝ (fun w ↦ fderiv ℝ u w (e j)) z (e j) * Φ z -
          u z * fderiv ℝ (fun w ↦ fderiv ℝ Φ w (e j)) z (e j) := fun j ↦ by
      have hA := (hdu_diff.clm_apply (differentiableAt_const (e j))).hasFDerivAt
      have hB := (hdΦ_diff.clm_apply (differentiableAt_const (e j))).hasFDerivAt
      have hG_at : HasFDerivAt (G j) _ z :=
        (hA.mul (hΦ2.differentiableAt (by norm_num)).hasFDerivAt).sub
          (((hu.differentiable (by norm_num)) z).hasFDerivAt.mul hB)
      rw [hG_at.fderiv]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hb : ∀ j : Fin 3, EuclideanSpace.basisFun (Fin 3) ℝ j = e j :=
      fun j ↦ by simp [e, EuclideanSpace.basisFun_apply]
    rw [show (∑ j : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ u w (e j)) z (e j)) = Δ u z by
        simpa [hb] using (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
          (EuclideanSpace.basisFun (Fin 3) ℝ) hdu_diff).symm,
      show (∑ j : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ Φ w (e j)) z (e j)) = Δ Φ z by
        simpa [hb] using (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
          (EuclideanSpace.basisFun (Fin 3) ℝ) hdΦ_diff).symm,
      eq_neg_of_add_eq_zero_left (laplacian_helmholtzGreen3D_add_sq_mul k hzx)]; ring
  have hflux_eq : ∀ c z : E3,
      (∑ j : Fin 3, (‖z - c‖⁻¹ * (z j - c j)) • G j z) = greenBoundaryFlux k u c x z := fun c z ↦ by
    let ν : E3 := ‖z - c‖⁻¹ • (z - c)
    have hlin_sum : ∀ L : E3 →L[ℝ] ℂ, ∑ j : Fin 3, ν j • L (e j) = L ν := fun L ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ (map_smul L (ν j) (e j)).symm, ← map_sum,
        show ∑ j : Fin 3, ν j • e j = ν by
          simpa [e, EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr ν]
    simp_rw [show ∀ j : Fin 3, ‖z - c‖⁻¹ * (z j - c j) = ν j from
      fun j ↦ by simp [ν, PiLp.smul_apply, smul_eq_mul]]
    dsimp only [G, greenBoundaryFlux, Φ]; simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [show (∑ j : Fin 3, ν j • (fderiv ℝ u z (e j) * helmholtzGreen3D k z x)) =
          fderiv ℝ u z ν * helmholtzGreen3D k z x by
        rw [← hlin_sum (fderiv ℝ u z), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Complex.real_smul, Complex.real_smul, mul_assoc],
      show (∑ j : Fin 3, ν j • (u z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (e j))) =
          u z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z ν by
        rw [← hlin_sum (fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.real_smul, Complex.real_smul]; ring]
    dsimp only [ν]; rw [smul_sub]
  have hbd_out : EqOn
      (fun z ↦
        ∑ j : Fin 3, (PaperLib.MeasureTheory.ballGaussGreenBundle 3 x₀ R).outwardNormal z j • G j z)
      (greenBoundaryFlux k u x₀ x) (sphere x₀ R) := fun z _ ↦ by
    rw [PaperLib.MeasureTheory.ballGaussGreenBundle_outwardNormal]
    simp_rw [show ∀ j : Fin 3, (‖z - x₀‖⁻¹ • (z - x₀)) j = ‖z - x₀‖⁻¹ * (z j - x₀ j) from
      fun j ↦ by simp [PiLp.smul_apply, smul_eq_mul]]; exact hflux_eq x₀ z
  rw [← setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hdiv_eq, hval,
    PaperLib.MeasureTheory.ballGaussGreenBundle_boundaryMeasure, frontier_ball x₀ hR.ne',
    Measure.restrict_restrict_of_subset subset_rfl,
    setIntegral_congr_fun isClosed_sphere.measurableSet hbd_out,
    setIntegral_congr_fun isClosed_sphere.measurableSet (fun z _ ↦ hflux_eq x z)]

private lemma tendsto_innerSphere_helmholtzGreen3D (k : ℝ) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u)
    (x : E3) : Tendsto (fun ε : ℝ ↦ ∫ z in sphere x ε, greenBoundaryFlux k u x x z ∂μHE[2])
      (𝓝[>] 0) (𝓝 (u x)) := by
  let σ : Measure E3 := μHE[2]; have hσ_fin := isFiniteMeasure_sphere (0 : E3) zero_lt_one
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    (hu.continuous_fderiv (by norm_num)).continuousOn
  have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun ε : ℝ ↦ ∫ z in sphere x ε,
      fderiv ℝ u z (‖z - x‖⁻¹ • (z - x)) * helmholtzGreen3D k z x ∂σ) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hid0.const_mul (max M₁ 0))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hεpos : 0 < ε := hε.1
    have hbound : ∀ z ∈ sphere x ε,
        ‖fderiv ℝ u z (‖z - x‖⁻¹ • (z - x)) * helmholtzGreen3D k z x‖ ≤
          max M₁ 0 * (4 * Real.pi * ε)⁻¹ := fun z hz ↦ by
      have hzx : ‖z - x‖ = ε := mem_sphere_iff_norm.mp hz
      have hν : ‖‖z - x‖⁻¹ • (z - x)‖ = 1 := by
        rw [norm_smul, hzx, Real.norm_of_nonneg (inv_nonneg.mpr hεpos.le),
          inv_mul_cancel₀ hεpos.ne']
      have h1 : ‖fderiv ℝ u z (‖z - x‖⁻¹ • (z - x))‖ ≤ max M₁ 0 :=
        ((fderiv ℝ u z).le_opNorm _).trans (by rw [hν, mul_one]; exact (hM₁ z
          (by rw [mem_closedBall, dist_eq_norm, hzx]; exact hε.2.le)).trans (le_max_left _ _))
      rw [norm_mul, norm_helmholtzGreen3D, show (4 * Real.pi * ‖z - x‖)⁻¹ = (4 * Real.pi * ε)⁻¹
        by rw [hzx]]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hle := norm_setIntegral_le_of_norm_le_const
      (by rw [muHE2_sphere_eq x hεpos]; exact ENNReal.ofReal_lt_top) hbound
    rw [muHE2_real_sphere_eq x hεpos] at hle
    exact hle.trans_eq (by field_simp [Real.pi_ne_zero, hεpos.ne'])
  have hterm2 : Tendsto (fun ε : ℝ ↦ ∫ z in sphere x ε,
      u z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z - x‖⁻¹ • (z - x)) ∂σ)
      (𝓝[>] 0) (𝓝 (-u x)) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    let ψ : ℝ → ℂ := fun ε ↦ (Complex.I * (k : ℂ) * (ε : ℂ) - 1) *
      Complex.exp (Complex.I * (k : ℂ) * (ε : ℂ)) / (4 * (Real.pi : ℂ))
    have hunit_lim : Tendsto
        (fun ε : ℝ ↦ ∫ w in sphere (0 : E3) 1, (u (x + ε • w) * ψ ε) ∂σ) (𝓝[>] 0)
        (𝓝 (∫ _ in sphere (0 : E3) 1, (-u x / (4 * (Real.pi : ℂ))) ∂σ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := σ.restrict (sphere (0 : E3) 1)) (fun _ ↦ max M₀ 0 * ((|k| + 1) / (4 * Real.pi)))
        (Eventually.of_forall fun ε ↦
          ((hu.continuous.comp (by fun_prop) : Continuous fun w : E3 ↦ u (x + ε • w)).mul
            continuous_const).aestronglyMeasurable)
        (by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with w hw
          have hmem : x + ε • w ∈ closedBall x 1 := by
            rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε.1.le,
              mem_sphere_zero_iff_norm.mp hw, mul_one]; exact hε.2.le
          have hfac : ‖ψ ε‖ ≤ (|k| + 1) / (4 * Real.pi) := by
            dsimp [ψ]; rw [norm_div, norm_mul, show Complex.I * (k : ℂ) * (ε : ℂ) =
              ↑(k * ε) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
              show ‖(4 * (Real.pi : ℂ))‖ = 4 * Real.pi by
                norm_cast; exact Real.norm_of_nonneg (by positivity)]
            gcongr; exact (norm_sub_le _ _).trans (by
              simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hε.1, norm_one]; nlinarith [hε.2, abs_nonneg k])
          rw [norm_mul]
          exact mul_le_mul ((hM₀ _ hmem).trans (le_max_left _ _)) hfac (norm_nonneg _)
            (le_max_right _ _))
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with w _
          have hpt : Tendsto (fun ε : ℝ ↦ x + ε • w) (𝓝[>] 0) (𝓝 x) := by
            simpa using (tendsto_const_nhds (x := x)).add (hid0.smul (tendsto_const_nhds (x := w)))
          have hc_lim : Tendsto ψ (𝓝[>] 0) (𝓝 ((-1 : ℂ) / (4 * (Real.pi : ℂ)))) := by
            have hcont : Continuous ψ := by dsimp [ψ]; fun_prop
            simpa [ψ] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hmul := (hu.continuous.continuousAt.tendsto.comp hpt).mul hc_lim
          rwa [show u x * ((-1 : ℂ) / (4 * (Real.pi : ℂ))) = -u x / (4 * (Real.pi : ℂ)) by ring]
            at hmul)
    rw [show (∫ _ in sphere (0 : E3) 1, (-u x / (4 * (Real.pi : ℂ))) ∂σ) = -u x by
      rw [setIntegral_const, muHE2_real_sphere_eq 0 zero_lt_one, Complex.real_smul]
      push_cast; field_simp [Real.pi_ne_zero]] at hunit_lim
    refine hunit_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hεpos : 0 < ε := hε.1
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 x hεpos,
      Complex.real_smul, ← integral_const_mul]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun w hw ↦ ?_
    dsimp only [ψ]; have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hnorm : ‖(x + ε • w) - x‖ = ε := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεpos.le, hw1, mul_one]
    have hne : x + ε • w ≠ x := fun h ↦ by linarith [show ‖(x + ε • w) - x‖ = 0 by simp [h]]
    rw [fderiv_helmholtzGreen3D_apply k hne, helmholtzGreen3D_eq_of_ne k hne, hnorm,
      add_sub_cancel_left, inv_smul_smul₀ hεpos.ne', real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw1, one_pow, mul_one, inv_mul_cancel₀ hεpos.ne']
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hεpos.ne', Real.pi_ne_zero]
  have hdiff_lim : Tendsto (fun ε : ℝ ↦
      (∫ z in sphere x ε, fderiv ℝ u z (‖z - x‖⁻¹ • (z - x)) * helmholtzGreen3D k z x ∂σ) -
      (∫ z in sphere x ε,
        u z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z - x‖⁻¹ • (z - x)) ∂σ))
      (𝓝[>] 0) (𝓝 (u x)) := by simpa using hterm1.sub hterm2
  refine hdiff_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hzx_ne : ∀ z ∈ sphere x ε, z ≠ x := fun z hz h ↦ by subst h; simp at hz; linarith [hε.1]
  have hν_cont : ContinuousOn (fun z : E3 ↦ ‖z - x‖⁻¹ • (z - x)) (sphere x ε) := fun z hz ↦
    (((continuousAt_id.sub continuousAt_const).norm.inv₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hzx_ne z hz)))).smul
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hi1 := integrableOn_sphere_of_continuousOn hε.1
    (((hu.continuous_fderiv (by norm_num)).continuousOn.clm_apply hν_cont).mul fun z hz ↦
      (contDiffAt_helmholtzGreen3D (n := 1) k (hzx_ne z hz)).continuousAt.continuousWithinAt)
  have hi2 := integrableOn_sphere_of_continuousOn hε.1 (hu.continuous.continuousOn.mul
    ((ContinuousOn.clm_apply (fun z hz ↦
      (((contDiffAt_helmholtzGreen3D (n := 2) k (hzx_ne z hz)).fderiv_right (m := 1)
        (by norm_num)).continuousAt).continuousWithinAt) hν_cont)))
  exact (integral_sub hi1 hi2).symm

private lemma integral_ball_helmholtzGreen3D_eq_boundary (k : ℝ) {u : E3 → ℂ}
    (hu : ContDiff ℝ 2 u) (x₀ x : E3) {R : ℝ} (hx : x ∈ ball x₀ R) :
    (∫ z in ball x₀ R, (Δ u z + (k : ℂ) ^ 2 * u z) * helmholtzGreen3D k z x) =
      (∫ z in sphere x₀ R, greenBoundaryFlux k u x₀ x z ∂μHE[2]) - u x := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hgap : 0 < R - dist x x₀ := sub_pos.mpr (mem_ball.mp hx)
  have hcont_op : Continuous (fun z ↦ Δ u z + (k : ℂ) ^ 2 * u z) :=
    hu.continuous_laplacian.add (continuous_const.mul hu.continuous)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont_op.continuousOn
  have hint_ball : IntegrableOn
      (fun z ↦ (Δ u z + (k : ℂ) ^ 2 * u z) * helmholtzGreen3D k z x) (ball x₀ R) volume := by
    have h1 : IntegrableOn (fun z ↦ max M 0 * ‖helmholtzGreen3D k x z‖ ^ (1 : ℝ))
        (ball x₀ R) volume :=
      (integrableOn_norm_rpow_helmholtzGreen3D k x (by norm_num : (1 : ℝ) < 3)
        (isBounded_ball (x := x₀) (r := R))).const_mul (max M 0)
    have hdom : IntegrableOn (fun z ↦ max M 0 * ‖helmholtzGreen3D k x z‖) (ball x₀ R) volume :=
      h1.congr_fun (fun _ _ ↦ by simp) measurableSet_ball
    refine hdom.mono'
      (hcont_op.aestronglyMeasurable.mul (measurable_helmholtzGreen3D k x).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul, helmholtzGreen3D_comm k z x]
    exact mul_le_mul ((hM z (ball_subset_closedBall hz)).trans (le_max_left _ _))
      le_rfl (norm_nonneg _) (le_max_right _ _)
  have hlim_lhs := tendsto_setIntegral_indicator
    (fun ε : ℝ ↦ (measurableSet_ball (x := x) (ε := ε)).compl) hint_ball (by
      filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with z hzx
      filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hzx)] with ε hε
      rw [mem_compl_iff, mem_ball, not_lt]; exact hε.2.le)
  have hlim_rhs := tendsto_const_nhds.sub (tendsto_innerSphere_helmholtzGreen3D k hu x)
    (a := ∫ z in sphere x₀ R, greenBoundaryFlux k u x₀ x z ∂μHE[2])
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hgap] with ε hε
  exact (greenSecondIdentity_ball_sdiff_ball k hu x₀ x hR hε.1 fun z hz ↦ by
    rw [mem_ball]; linarith [mem_closedBall.mp hz, dist_triangle z x x₀, hε.2]).symm

/-- **Distributional fundamental solution identity for the 3D Helmholtz operator**:
for every $C^2$ compactly supported test function $\varphi : \mathbb{R}^3 \to \mathbb{C}$,
$\int_{\mathbb{R}^3} (\Delta \varphi(x) + k^2 \varphi(x)) \Phi_k(x, y)\,dx = -\varphi(y)$. -/
theorem integral_laplacian_add_sq_mul_helmholtzGreen3D (k : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, (Δ φ x + (k : ℂ) ^ 2 * φ x) * helmholtzGreen3D k x y = -φ y := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball 0
  let R : ℝ := max R₀ 0 + ‖y‖ + 1
  have hy_mem : y ∈ ball 0 R := by rw [mem_ball_zero_iff]; linarith [le_max_right R₀ 0]
  have hsupp_sub : tsupport φ ⊆ ball 0 R :=
    hR₀.trans (ball_subset_ball (by linarith [le_max_left R₀ 0, norm_nonneg y]))
  have hbd_zero : (∫ z in sphere (0 : E3) R, greenBoundaryFlux k φ 0 y z ∂μHE[2]) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hz_not : z ∉ tsupport φ := fun hm ↦ by
      linarith [mem_ball_zero_iff.mp (hsupp_sub hm), mem_sphere_zero_iff_norm.mp hz]
    simp [greenBoundaryFlux, image_eq_zero_of_notMem_tsupport hz_not,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hz_not (tsupport_fderiv_subset ℝ hm)]
  have hvol_eq : (∫ x, (Δ φ x + (k : ℂ) ^ 2 * φ x) * helmholtzGreen3D k x y) =
      ∫ x in ball 0 R, (Δ φ x + (k : ℂ) ^ 2 * φ x) * helmholtzGreen3D k x y := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx_not : x ∉ tsupport φ := fun hm ↦ hx (hsupp_sub hm)
    simp [image_eq_zero_of_notMem_tsupport hx_not,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (TauCeti.tsupport_laplacian_subset φ hm)]
  rw [hvol_eq, integral_ball_helmholtzGreen3D_eq_boundary k hφ 0 y hy_mem, hbd_zero, zero_sub]

private lemma tendsto_outerSphere_sommerfeld (k : ℝ) {v : E3 → ℂ}
    (hout : IsSommerfeldOutgoing3D k v) (x : E3) :
    Tendsto (fun R : ℝ ↦ ∫ z in sphere 0 R, greenBoundaryFlux k v 0 x z ∂μHE[2])
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨⟨Cv, Rv, hCv⟩, hrad_v⟩ := hout
  obtain ⟨⟨CΦ, RΦ, hCΦ⟩, hrad_Φ⟩ := isSommerfeldOutgoing3D_helmholtzGreen3D k x
  let C1 : ℝ := max Cv 0; let C2 : ℝ := max CΦ 0
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / (8 * Real.pi * (C2 + C1 + 1)); have hδ : 0 < δ := by positivity
  have hev_v := hrad_v.eventually (gt_mem_nhds hδ)
  have hev_Φ := hrad_Φ.eventually (gt_mem_nhds hδ)
  rw [← Metric.cobounded_eq_cocompact] at hev_v hev_Φ
  obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev_v
  obtain ⟨R2, -, hR2⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev_Φ
  let R_m : ℝ := max (max Rv RΦ) (max R1 R2)
  refine ⟨max 1 R_m + 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [le_max_left 1 R_m]
  have hRm : R_m ≤ R := by linarith [le_max_right 1 R_m]
  have hpt : ∀ z ∈ sphere (0 : E3) R,
      ‖greenBoundaryFlux k v 0 x z‖ ≤ (δ * C2 + C1 * δ) / R ^ 2 := fun z hz ↦ by
    have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz; have hmax_z : R_m ≤ ‖z‖ := hzR ▸ hRm
    have hv_norm : ‖v z‖ ≤ C1 / R := (le_div_iff₀ hR_pos).mpr (by rw [mul_comm, ← hzR]; exact
      (hCv z (((le_max_left Rv RΦ).trans (le_max_left _ _)).trans hmax_z)).trans (le_max_left _ _))
    have hΦ_norm : ‖helmholtzGreen3D k z x‖ ≤ C2 / R := (le_div_iff₀ hR_pos).mpr (by
      rw [mul_comm, ← hzR]; exact (hCΦ z (((le_max_right Rv RΦ).trans (le_max_left _ _)).trans
        hmax_z)).trans (le_max_left _ _))
    have hv_rad : ‖fderiv ℝ v z (‖z‖⁻¹ • z) - Complex.I * (k : ℂ) * v z‖ ≤ δ / R :=
      (le_div_iff₀ hR_pos).mpr (by rw [mul_comm, ← hzR]; exact
        (hR1 (((le_max_left R1 R2).trans (le_max_right _ _)).trans hmax_z)).le)
    have hΦ_rad : ‖fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z‖⁻¹ • z) -
        Complex.I * (k : ℂ) * helmholtzGreen3D k z x‖ ≤ δ / R :=
      (le_div_iff₀ hR_pos).mpr (by rw [mul_comm, ← hzR]; exact
        (hR2 (((le_max_right R1 R2).trans (le_max_right _ _)).trans hmax_z)).le)
    dsimp only [greenBoundaryFlux]; simp only [sub_zero]
    rw [show fderiv ℝ v z (‖z‖⁻¹ • z) * helmholtzGreen3D k z x -
          v z * fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z‖⁻¹ • z) =
        (fderiv ℝ v z (‖z‖⁻¹ • z) - Complex.I * (k : ℂ) * v z) * helmholtzGreen3D k z x -
          v z * (fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z‖⁻¹ • z) -
            Complex.I * (k : ℂ) * helmholtzGreen3D k z x) by ring]
    have htri := norm_sub_le
      ((fderiv ℝ v z (‖z‖⁻¹ • z) - Complex.I * (k : ℂ) * v z) * helmholtzGreen3D k z x)
      (v z * (fderiv ℝ (fun w ↦ helmholtzGreen3D k w x) z (‖z‖⁻¹ • z) -
        Complex.I * (k : ℂ) * helmholtzGreen3D k z x))
    rw [norm_mul, norm_mul] at htri
    exact htri.trans ((by gcongr : _ ≤ (δ / R) * (C2 / R) + (C1 / R) * (δ / R)).trans_eq
      (by field_simp [hR_pos.ne']))
  have hint_le := norm_setIntegral_le_of_norm_le_const (μ := μHE[2]) (s := sphere (0 : E3) R)
    (by rw [muHE2_sphere_eq 0 hR_pos]; exact ENNReal.ofReal_lt_top) hpt
  rw [muHE2_real_sphere_eq 0 hR_pos,
    show (δ * C2 + C1 * δ) / R ^ 2 * (4 * Real.pi * R ^ 2) = 4 * Real.pi * (C2 + C1) * δ by
      field_simp [hR_pos.ne']] at hint_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine hint_le.trans_lt ?_; dsimp [δ]
  rw [show 4 * Real.pi * (C2 + C1) * (ε / (8 * Real.pi * (C2 + C1 + 1))) =
      ε * (4 * Real.pi * (C2 + C1)) / (8 * Real.pi * (C2 + C1 + 1)) by ring,
    div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left
    (by nlinarith [Real.pi_pos, (show 0 ≤ C1 by positivity), (show 0 ≤ C2 by positivity)]) hε

/-- **Lippmann--Schwinger integral representation** in three dimensions: if $v \in C^2(\mathbb{R}^3,
\mathbb{C})$ satisfies the Sommerfeld outgoing condition at wavenumber $k \in \mathbb{R}$,
$(\Delta + k^2)v = -f$, and $y \mapsto \Phi_k(x, y) f(y)$ is globally integrable for every $x$,
then $v(x) = \int_{\mathbb{R}^3} \Phi_k(x, y) f(y)\,dy$. -/
theorem lippmannSchwinger_eq_integral_helmholtzGreen3D (k : ℝ)
    {v f : EuclideanSpace ℝ (Fin 3) → ℂ} (hv : ContDiff ℝ 2 v)
    (hout : IsSommerfeldOutgoing3D k v)
    (hint : ∀ x : EuclideanSpace ℝ (Fin 3), Integrable (fun y ↦ helmholtzGreen3D k x y * f y))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin 3), Δ v x + (k : ℂ) ^ 2 * v x = -f x) :
    ∀ x : EuclideanSpace ℝ (Fin 3), v x = ∫ y, helmholtzGreen3D k x y * f y := fun x ↦ by
  have hfun_eq : (fun y ↦ (Δ v y + (k : ℂ) ^ 2 * v y) * helmholtzGreen3D k y x) =
      fun y ↦ -(helmholtzGreen3D k x y * f y) := by
    ext y; rw [hpde y, helmholtzGreen3D_comm k y x]; ring
  have hint_neg : Integrable (fun y ↦ (Δ v y + (k : ℂ) ^ 2 * v y) * helmholtzGreen3D k y x) :=
    hfun_eq ▸ (hint x).neg
  let F_int := fun y ↦ (Δ v y + (k : ℂ) ^ 2 * v y) * helmholtzGreen3D k y x
  have hlim_vol := tendsto_setIntegral_indicator (s := univ)
    (fun R : ℝ ↦ measurableSet_ball (x := (0 : E3)) (ε := R)) hint_neg.integrableOn
    (ae_of_all _ fun y ↦ (eventually_gt_atTop ‖y‖).mono fun _ hR ↦ mem_ball_zero_iff.mpr hR)
  simp only [univ_inter, Measure.restrict_univ] at hlim_vol
  have hlim_rhs := (tendsto_outerSphere_sommerfeld k hout x).sub (tendsto_const_nhds (x := v x))
  have heq_lim : (∫ y, F_int y) = 0 - v x := by
    refine tendsto_nhds_unique hlim_vol (hlim_rhs.congr' ?_)
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    exact (integral_ball_helmholtzGreen3D_eq_boundary k hv 0 x (mem_ball_zero_iff.mpr hR)).symm
  dsimp only [F_int] at heq_lim
  rw [hfun_eq, integral_neg, zero_sub, neg_inj] at heq_lim; exact heq_lim.symm

/-- Compact-support specialization of the 3D Lippmann--Schwinger integral representation. -/
theorem lippmannSchwinger_eq_integral_helmholtzGreen3D_of_hasCompactSupport (k : ℝ)
    {v f : EuclideanSpace ℝ (Fin 3) → ℂ} (hv : ContDiff ℝ 2 v)
    (hout : IsSommerfeldOutgoing3D k v) (hfc : HasCompactSupport f)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin 3), Δ v x + (k : ℂ) ^ 2 * v x = -f x) :
    ∀ x : EuclideanSpace ℝ (Fin 3), v x = ∫ y, helmholtzGreen3D k x y * f y := by
  have hf_cont : Continuous f := by
    rw [show f = fun x ↦ -(Δ v x + (k : ℂ) ^ 2 * v x) from
      funext fun x ↦ by linear_combination hpde x]
    exact (hv.continuous_laplacian.add (continuous_const.mul hv.continuous)).neg
  refine lippmannSchwinger_eq_integral_helmholtzGreen3D k hv hout (fun x ↦ ?_) hpde
  have hloc : LocallyIntegrable (fun y ↦ helmholtzGreen3D k x y) volume := by
    rw [funext fun y ↦ helmholtzGreen3D_comm k x y]; exact locallyIntegrable_helmholtzGreen3D k x
  simpa only [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hf_cont hfc

end HelmholtzPDE
end
