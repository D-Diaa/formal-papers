/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Shifted Poisson-Wave Kernel and Spherical Helmholtz Kernel on Round Spheres

Constructs the fundamental solution `K_ε(x, y)` of `1 - ε² Δ_{Sⁿ}` on the unit round sphere
`Sⁿ = Metric.sphere (0 : E) 1` in an `(n + 1)`-dimensional real inner product space `E`
(`2 ≤ n`, `0 < ε`) via the Mehler–Dirichlet integral over the shifted Poisson kernel, and proves
its symmetry, geodesic radiality, off-diagonal `C^∞` smoothness, off-diagonal Helmholtz PDE, and
`L¹` integrability on `Sⁿ`.

## Main declarations

* `SphereHelmholtz.shiftedPoissonKernel`, `SphereHelmholtz.contMDiffAt_shiftedPoissonKernel`,
  `SphereHelmholtz.contDiff_shiftedPoissonKernel_right`,
  `SphereHelmholtz.laplaceBeltrami_shiftedPoissonKernel`.
* `SphereHelmholtz.helmholtzWeight`, `SphereHelmholtz.helmholtzKappa`,
  `SphereHelmholtz.helmholtzWeight_contDiff`, `SphereHelmholtz.helmholtzWeight_ode`,
  `SphereHelmholtz.abs_helmholtzWeight_le_exp`, `SphereHelmholtz.abs_helmholtzWeight_sub_one_le`.
* `SphereHelmholtz.helmholtzInnerSeq`, `SphereHelmholtz.hasDerivAt_helmholtzInnerSeq`,
  `SphereHelmholtz.contDiffOn_helmholtzInnerSeq`, `SphereHelmholtz.helmholtzInnerSeq_ode`.
* `SphereHelmholtz.helmholtzPrefactor`, `SphereHelmholtz.helmholtzRadialProfile`,
  `SphereHelmholtz.helmholtzKernel`, `SphereHelmholtz.helmholtzKernel_symm`,
  `SphereHelmholtz.helmholtzKernel_eq_of_sphereDist`,
  `SphereHelmholtz.contMDiffOn_helmholtzKernel_compl`,
  `SphereHelmholtz.laplaceBeltrami_helmholtzKernel`,
  `SphereHelmholtz.integrable_helmholtzKernel`.
* `SphereHelmholtz.laplaceBeltrami_shiftedPoissonKernel_sphereTwo_witness`,
  `SphereHelmholtz.helmholtzKernel_sphereTwo_witness`.
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set Filter Function
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace SphereHelmholtz

/-! ### Section 1: Shifted Poisson Kernel and Shifted Wave-Laplacian Identity -/

section ShiftedPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted Mehler–Poisson kernel `(cosh s - ⟪x, y⟫) ^ (-α)` on `S(E) × S(E) × ℝ`. -/
def shiftedPoissonKernel (α : ℝ) (y x : sphere (0 : E) 1) (s : ℝ) : ℝ :=
  (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-α)

/-- Unfolding formula for `shiftedPoissonKernel`. -/
theorem shiftedPoissonKernel_def (α : ℝ) (y x : sphere (0 : E) 1) (s : ℝ) :
    shiftedPoissonKernel α y x s = (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-α) := (rfl)

/-- Symmetry of `shiftedPoissonKernel` in its two spherical arguments. -/
theorem shiftedPoissonKernel_symm (α : ℝ) (x y : sphere (0 : E) 1) (s : ℝ) :
    shiftedPoissonKernel α y x s = shiftedPoissonKernel α x y s := by
  simp only [shiftedPoissonKernel_def, real_inner_comm]

/-- Evenness of `shiftedPoissonKernel` in the shift variable `s`. -/
@[simp] theorem shiftedPoissonKernel_neg (α : ℝ) (y x : sphere (0 : E) 1) (s : ℝ) :
    shiftedPoissonKernel α y x (-s) = shiftedPoissonKernel α y x s := by
  simp only [shiftedPoissonKernel_def, Real.cosh_neg]

private lemma abs_inner_le_one (x y : sphere (0 : E) 1) : |⟪(x : E), (y : E)⟫_ℝ| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (x : E) (y : E)

private lemma inner_lt_one_of_ne {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    ⟪(x : E), (y : E)⟫_ℝ < 1 :=
  ((abs_le.mp (abs_inner_le_one x y)).2).lt_of_ne fun heq ↦ hxy (Subtype.ext
    ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere y)).mp heq))

private lemma cosh_sub_inner_pos {x y : sphere (0 : E) 1} {s : ℝ} (h : x ≠ y ∨ s ≠ 0) :
    0 < Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ := by
  rcases h with hxy | hs
  · linarith [Real.one_le_cosh s, inner_lt_one_of_ne hxy]
  · linarith [Real.one_lt_cosh.mpr hs, (abs_le.mp (abs_inner_le_one x y)).2]

/-- Strict positivity of `shiftedPoissonKernel α y x s` whenever `x ≠ y` or `s ≠ 0`. -/
theorem shiftedPoissonKernel_pos (α : ℝ) {y x : sphere (0 : E) 1} {s : ℝ}
    (h : x ≠ y ∨ s ≠ 0) : 0 < shiftedPoissonKernel α y x s :=
  Real.rpow_pos_of_pos (cosh_sub_inner_pos h) _

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private lemma contMDiff_inner_coe (y : sphere (0 : E) 1) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ) := by
  rw [show (fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ) =
      (innerSL ℝ (y : E)) ∘ ((↑) : sphere (0 : E) 1 → E) from funext fun _ ↦ by
        simp [real_inner_comm]]
  exact ((innerSL ℝ (y : E)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

private lemma comp_inner_contMDiffAt {k : ℕ∞} {h : ℝ → ℝ} {y x : sphere (0 : E) 1}
    (hh : ContDiffAt ℝ k h ⟪(x : E), (y : E)⟫_ℝ) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ) k (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ) x :=
  hh.comp_contMDiffAt (f := fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ)
    ((contMDiff_inner_coe y x).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Off the diagonal (`x ≠ y`), `z ↦ shiftedPoissonKernel α y z s` is `C^∞` at `x`. -/
theorem contMDiffAt_shiftedPoissonKernel (α : ℝ) {y x : sphere (0 : E) 1} (hxy : x ≠ y)
    (s : ℝ) : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun z ↦ shiftedPoissonKernel α y z s) x :=
  comp_inner_contMDiffAt ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne
    (cosh_sub_inner_pos (Or.inl hxy)).ne')

/-- Away from the diagonal (`x ≠ y`), `s ↦ shiftedPoissonKernel α y x s` is `C^∞` on `ℝ`. -/
theorem contDiff_shiftedPoissonKernel_right (α : ℝ) {y x : sphere (0 : E) 1} (hxy : x ≠ y) :
    ContDiff ℝ ∞ (fun s ↦ shiftedPoissonKernel α y x s) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    (Real.contDiff_cosh.contDiffAt.sub contDiffAt_const).rpow_const_of_ne
      (cosh_sub_inner_pos (Or.inl hxy)).ne'

private lemma laplaceBeltrami_comp_inner {h : ℝ → ℝ} (y x : sphere (0 : E) 1)
    (hh : ContDiffAt ℝ 2 h ⟪(x : E), (y : E)⟫_ℝ) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ)
        x =
      deriv (deriv h) ⟪(x : E), (y : E)⟫_ℝ * (1 - ⟪(x : E), (y : E)⟫_ℝ ^ 2) -
        (n : ℝ) * ⟪(x : E), (y : E)⟫_ℝ * deriv h ⟪(x : E), (y : E)⟫_ℝ := by
  let g : sphere (0 : E) 1 → ℝ := fun q ↦ ⟪(y : E), (q : E)⟫_ℝ
  have hgx : g x = ⟪(x : E), (y : E)⟫_ℝ := real_inner_comm _ _
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g := by
    rw [show g = fun z : sphere (0 : E) 1 ↦ ⟪(z : E), (y : E)⟫_ℝ from
      funext fun _ ↦ real_inner_comm _ _]
    exact contMDiff_inner_coe y
  rw [show (fun z : sphere (0 : E) 1 ↦ h ⟪(z : E), (y : E)⟫_ℝ) = h ∘ g from
      funext fun _ ↦ by simp [g, real_inner_comm],
    TauCeti.Manifold.laplaceBeltrami_comp_of_contDiffAt (I := 𝓡 n) (by rwa [hgx])
      ((hg x).of_le (by simp)), hgx,
    PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere,
    TauCeti.norm_mgradient_inner_coe_sphere_sq, norm_eq_of_mem_sphere y, one_pow,
    real_inner_comm (y : E) (x : E)]
  ring

private lemma hasDerivAt_sub_rpow {c α t : ℝ} (hpos : 0 < c - t) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ (-α)) (α * (c - t) ^ (-α - 1)) t := by
  simpa [neg_one_mul, neg_neg] using
    ((hasDerivAt_id t).const_sub c).rpow_const (p := -α) (Or.inl hpos.ne')

private lemma hasDerivAt_cosh_sub_rpow {t α s : ℝ} (hpos : 0 < Real.cosh s - t) :
    HasDerivAt (fun u : ℝ ↦ (Real.cosh u - t) ^ (-α))
      (-α * Real.sinh s * (Real.cosh s - t) ^ (-α - 1)) s := by
  convert ((Real.hasDerivAt_cosh s).sub_const t).rpow_const (p := -α) (Or.inl hpos.ne') using 1
  ring

private lemma rpow_cosh_sub_laplace_alg {t s nr α : ℝ} (hs : 0 < Real.cosh s - t)
    (hn : nr = 2 * α + 1) :
    (1 - t ^ 2) * (α * (α + 1) * (Real.cosh s - t) ^ (-α - 2)) -
        nr * t * (α * (Real.cosh s - t) ^ (-α - 1)) =
      -(α * (α + 1) * Real.sinh s ^ 2 * (Real.cosh s - t) ^ (-α - 2) -
          α * Real.cosh s * (Real.cosh s - t) ^ (-α - 1)) +
        α ^ 2 * (Real.cosh s - t) ^ (-α) := by
  have hp0 : (Real.cosh s - t) ^ (-α) = (Real.cosh s - t) ^ 2 * (Real.cosh s - t) ^ (-α - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hs]; ring_nf
  have hp1 : (Real.cosh s - t) ^ (-α - 1) = (Real.cosh s - t) * (Real.cosh s - t) ^ (-α - 2) := by
    conv_lhs => rw [show -α - 1 = 1 + (-α - 2) by ring]
    rw [Real.rpow_add hs, Real.rpow_one]
  have hsh : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  rw [hp0, hp1, hsh, hn]; ring

/-- **Shifted spherical Laplacian identity for the Mehler–Poisson kernel.** For `α = (n - 1) / 2`,
`x ≠ y` on `Sⁿ`, and `s ∈ ℝ`, `(-Δ_{Sⁿ, x} + α²) u(s, x) = ∂_s² u(s, x)`. -/
theorem laplaceBeltrami_shiftedPoissonKernel {α : ℝ} (hα : α = ((n : ℝ) - 1) / 2)
    {y x : sphere (0 : E) 1} (hxy : x ≠ y) (s : ℝ) :
    -TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun z ↦ shiftedPoissonKernel α y z s) x +
        α ^ 2 * shiftedPoissonKernel α y x s =
      deriv (deriv (fun u ↦ shiftedPoissonKernel α y x u)) s := by
  let t : ℝ := ⟪(x : E), (y : E)⟫_ℝ
  have ht : t < 1 := inner_lt_one_of_ne hxy
  have hpos : ∀ q < 1, 0 < Real.cosh s - q := fun _ _ ↦ by linarith [Real.one_le_cosh s]
  have hpos_s : ∀ u : ℝ, 0 < Real.cosh u - t := fun u ↦ by linarith [Real.one_le_cosh u]
  let F : ℝ → ℝ := fun q ↦ (Real.cosh s - q) ^ (-α)
  have hd1 : ∀ q < 1, deriv F q = α * (Real.cosh s - q) ^ (-α - 1) :=
    fun q hq ↦ (hasDerivAt_sub_rpow (hpos q hq)).deriv
  have hd2 : deriv (deriv F) t = α * (α + 1) * (Real.cosh s - t) ^ (-α - 2) := by
    have hev : deriv F =ᶠ[𝓝 t] fun q ↦ α * (Real.cosh s - q) ^ (-(α + 1)) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.mpr ht)) fun q hq ↦ by
        change deriv F q = α * (Real.cosh s - q) ^ (-(α + 1))
        rw [hd1 q hq, show -α - 1 = -(α + 1) by ring]
    rw [hev.deriv_eq, ((hasDerivAt_sub_rpow (hpos t ht)).const_mul α).deriv,
      show -(α + 1) - 1 = -α - 2 by ring]; ring
  have hs2 : deriv (deriv (fun u ↦ shiftedPoissonKernel α y x u)) s =
      α * (α + 1) * Real.sinh s ^ 2 * (Real.cosh s - t) ^ (-α - 2) -
        α * Real.cosh s * (Real.cosh s - t) ^ (-α - 1) := by
    rw [show deriv (fun u : ℝ ↦ shiftedPoissonKernel α y x u) =
        fun u ↦ (-α * Real.sinh u) * (Real.cosh u - t) ^ (-(α + 1)) from funext fun u ↦ by
        dsimp [shiftedPoissonKernel]; rw [(hasDerivAt_cosh_sub_rpow (hpos_s u)).deriv]; ring_nf]
    have hd := (((Real.hasDerivAt_sinh s).const_mul (-α)).mul
      (hasDerivAt_cosh_sub_rpow (α := α + 1) (hpos_s s))).deriv
    change deriv (fun u ↦ -α * Real.sinh u * (Real.cosh u - t) ^ (-(α + 1))) s = _ at hd
    rw [hd, show -(α + 1) - 1 = -α - 2 by ring, show -(α + 1) = -α - 1 by ring]; ring
  have hF_cd : ContDiffAt ℝ 2 F t :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (p := -α) (hpos t ht).ne'
  have hΔ := laplaceBeltrami_comp_inner (n := n) (h := F) y x hF_cd
  change TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun z ↦ shiftedPoissonKernel α y z s) x = _ at hΔ
  rw [hd2, hd1 t ht] at hΔ
  have halg := rpow_cosh_sub_laplace_alg (hpos t ht) (by linarith : (n : ℝ) = 2 * α + 1)
  rw [hΔ, hs2, shiftedPoissonKernel_def]; linarith

end ShiftedPoisson

/-! ### Section 2: Even Helmholtz Weight `w_ε` and Exponential Growth Exponent `κ` -/

section Weight

/-- Even spectral weight `w_ε(s)` solving `w'' + (ε⁻² - α²) w = 0`, `w(0) = 1`, `w'(0) = 0`. -/
def helmholtzWeight (α ε s : ℝ) : ℝ :=
  if α ^ 2 ≤ ε⁻¹ ^ 2 then Real.cos (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2) * s)
  else Real.cosh (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) * s)

/-- Unfolding formula for `helmholtzWeight`. -/
theorem helmholtzWeight_def (α ε s : ℝ) :
    helmholtzWeight α ε s =
      if α ^ 2 ≤ ε⁻¹ ^ 2 then Real.cos (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2) * s)
      else Real.cosh (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) * s) := (rfl)

/-- Initial value `helmholtzWeight α ε 0 = 1`. -/
@[simp] theorem helmholtzWeight_zero (α ε : ℝ) : helmholtzWeight α ε 0 = 1 := by
  rw [helmholtzWeight_def]; split_ifs <;> simp

/-- Evenness `helmholtzWeight α ε (-s) = helmholtzWeight α ε s`. -/
@[simp] theorem helmholtzWeight_neg (α ε s : ℝ) :
    helmholtzWeight α ε (-s) = helmholtzWeight α ε s := by
  rw [helmholtzWeight_def, helmholtzWeight_def]; split_ifs <;> simp [mul_neg]

/-- Smoothness (`C^∞`) of `helmholtzWeight α ε` on `ℝ`. -/
theorem helmholtzWeight_contDiff (α ε : ℝ) : ContDiff ℝ ∞ (helmholtzWeight α ε) := by
  by_cases h : α ^ 2 ≤ ε⁻¹ ^ 2
  · rw [show helmholtzWeight α ε = fun s ↦ Real.cos (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2) * s) from
      funext fun _ ↦ ite_eq_left h]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · rw [show helmholtzWeight α ε = fun s ↦ Real.cosh (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) * s) from
      funext fun _ ↦ ite_eq_right h]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_helmholtzWeight (α ε s : ℝ) :
    HasDerivAt (helmholtzWeight α ε)
      (if α ^ 2 ≤ ε⁻¹ ^ 2 then
        -Real.sqrt (ε⁻¹ ^ 2 - α ^ 2) * Real.sin (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2) * s)
      else Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) * Real.sinh (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) * s)) s := by
  by_cases h : α ^ 2 ≤ ε⁻¹ ^ 2
  · set a := Real.sqrt (ε⁻¹ ^ 2 - α ^ 2)
    rw [ite_eq_left h, show helmholtzWeight α ε = fun t ↦ Real.cos (a * t) from
      funext fun _ ↦ ite_eq_left h]
    convert ((hasDerivAt_id' s).const_mul a).cos using 1
    ring
  · set a := Real.sqrt (α ^ 2 - ε⁻¹ ^ 2)
    rw [ite_eq_right h, show helmholtzWeight α ε = fun t ↦ Real.cosh (a * t) from
      funext fun _ ↦ ite_eq_right h]
    convert ((hasDerivAt_id' s).const_mul a).cosh using 1
    ring

/-- Vanishing initial derivative `deriv (helmholtzWeight α ε) 0 = 0`. -/
@[simp] theorem deriv_helmholtzWeight_zero (α ε : ℝ) : deriv (helmholtzWeight α ε) 0 = 0 := by
  rw [(hasDerivAt_helmholtzWeight α ε 0).deriv]; split_ifs <;> simp

/-- Second-order linear ODE satisfied by `helmholtzWeight`: `w''(s) + (ε⁻² - α²) w(s) = 0`. -/
theorem helmholtzWeight_ode (α ε s : ℝ) :
    deriv (deriv (helmholtzWeight α ε)) s + (ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε s = 0 := by
  by_cases h : α ^ 2 ≤ ε⁻¹ ^ 2
  · let a := Real.sqrt (ε⁻¹ ^ 2 - α ^ 2)
    have hd2 : HasDerivAt (fun t ↦ -a * Real.sin (a * t))
        (-a * (Real.cos (a * s) * (a * 1))) s :=
      (((hasDerivAt_id s).const_mul a).sin).const_mul (-a)
    rw [show deriv (helmholtzWeight α ε) = fun t ↦ -a * Real.sin (a * t) from funext fun t ↦ by
        rw [(hasDerivAt_helmholtzWeight α ε t).deriv, ite_eq_left h],
      hd2.deriv, helmholtzWeight_def, ite_eq_left h]
    have hsq : a ^ 2 = ε⁻¹ ^ 2 - α ^ 2 := Real.sq_sqrt (sub_nonneg.mpr h)
    calc -a * (Real.cos (a * s) * (a * 1)) + (ε⁻¹ ^ 2 - α ^ 2) * Real.cos (a * s)
        = (-(a ^ 2) + (ε⁻¹ ^ 2 - α ^ 2)) * Real.cos (a * s) := by ring
      _ = 0 := by rw [hsq]; ring
  · let a := Real.sqrt (α ^ 2 - ε⁻¹ ^ 2)
    have hd2 : HasDerivAt (fun t ↦ a * Real.sinh (a * t))
        (a * (Real.cosh (a * s) * (a * 1))) s :=
      (((hasDerivAt_id s).const_mul a).sinh).const_mul a
    rw [show deriv (helmholtzWeight α ε) = fun t ↦ a * Real.sinh (a * t) from funext fun t ↦ by
        rw [(hasDerivAt_helmholtzWeight α ε t).deriv, ite_eq_right h],
      hd2.deriv, helmholtzWeight_def, ite_eq_right h]
    have hsq : a ^ 2 = α ^ 2 - ε⁻¹ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (not_le.mp h).le)
    calc a * (Real.cosh (a * s) * (a * 1)) + (ε⁻¹ ^ 2 - α ^ 2) * Real.cosh (a * s)
        = (a ^ 2 + (ε⁻¹ ^ 2 - α ^ 2)) * Real.cosh (a * s) := by ring
      _ = 0 := by rw [hsq]; ring

/-- Exponential growth exponent `κ_{α, ε}` bounding `helmholtzWeight α ε`. -/
def helmholtzKappa (α ε : ℝ) : ℝ :=
  if α ^ 2 ≤ ε⁻¹ ^ 2 then 0 else Real.sqrt (α ^ 2 - ε⁻¹ ^ 2)

/-- Unfolding formula for `helmholtzKappa`. -/
theorem helmholtzKappa_def (α ε : ℝ) :
    helmholtzKappa α ε = if α ^ 2 ≤ ε⁻¹ ^ 2 then 0 else Real.sqrt (α ^ 2 - ε⁻¹ ^ 2) := (rfl)

/-- Nonnegativity `0 ≤ helmholtzKappa α ε`. -/
theorem helmholtzKappa_nonneg (α ε : ℝ) : 0 ≤ helmholtzKappa α ε := by
  rw [helmholtzKappa_def]; split_ifs <;> positivity

/-- Strict subcritical growth `helmholtzKappa α ε < α` for `0 < α` and `0 < ε`. -/
theorem helmholtzKappa_lt {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    helmholtzKappa α ε < α := by
  rw [helmholtzKappa_def]; split_ifs with h
  · exact hα
  · exact (Real.sqrt_lt_sqrt (sub_nonneg.mpr (not_le.mp h).le)
      (sub_lt_self _ (sq_pos_of_pos (inv_pos.mpr hε)))).trans_eq (Real.sqrt_sq hα.le)

private lemma abs_cosh_le_exp_abs (x : ℝ) : |Real.cosh x| ≤ Real.exp |x| := by
  rw [abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

private lemma abs_sinh_le_exp_abs (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  have h1 := Real.cosh_add_sinh (x := x); have h2 := Real.cosh_add_sinh (x := -x)
  rw [Real.cosh_neg, Real.sinh_neg] at h2
  rw [abs_le]; constructor <;> linarith [Real.exp_le_exp.mpr (le_abs_self x),
    Real.exp_le_exp.mpr (neg_le_abs x), Real.exp_pos x, Real.exp_pos (-x)]

/-- Pointwise exponential bound `|helmholtzWeight α ε s| ≤ exp (helmholtzKappa α ε * |s|)`. -/
theorem abs_helmholtzWeight_le_kappa (α ε s : ℝ) :
    |helmholtzWeight α ε s| ≤ Real.exp (helmholtzKappa α ε * |s|) := by
  by_cases h : α ^ 2 ≤ ε⁻¹ ^ 2
  · rw [helmholtzWeight_def, helmholtzKappa_def, ite_eq_left h, ite_eq_left h, zero_mul,
      Real.exp_zero]
    exact Real.abs_cos_le_one _
  · rw [helmholtzWeight_def, helmholtzKappa_def, ite_eq_right h, ite_eq_right h]
    exact (abs_cosh_le_exp_abs _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])

/-- Exponential growth bound `|w_ε(s)| ≤ exp (κ |s|)` with `0 ≤ κ < α` when `0 < α, ε`. -/
theorem abs_helmholtzWeight_le_exp {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < α ∧ ∀ s : ℝ, |helmholtzWeight α ε s| ≤ Real.exp (κ * |s|) :=
  ⟨helmholtzKappa α ε, helmholtzKappa_nonneg α ε, helmholtzKappa_lt hα hε,
    abs_helmholtzWeight_le_kappa α ε⟩

/-- Pointwise exponential growth bound on the first derivative `deriv (helmholtzWeight α ε)`. -/
theorem abs_deriv_helmholtzWeight_le_kappa (α ε s : ℝ) :
    |deriv (helmholtzWeight α ε) s| ≤
      max (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2)) (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2)) *
        Real.exp (helmholtzKappa α ε * |s|) := by
  rw [(hasDerivAt_helmholtzWeight α ε s).deriv]
  by_cases h : α ^ 2 ≤ ε⁻¹ ^ 2
  · rw [helmholtzKappa_def, ite_eq_left h, ite_eq_left h, zero_mul, Real.exp_zero, mul_one,
      abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans
      (le_max_left _ _)
  · rw [helmholtzKappa_def, ite_eq_right h, ite_eq_right h, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (le_max_right _ _) ((abs_sinh_le_exp_abs _).trans_eq
      (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])) (abs_nonneg _)
      (le_max_of_le_left (Real.sqrt_nonneg _))

/-- Quadratic bound `|w_ε(s) - 1| ≤ |ε⁻² - α²| exp(κ) s²` for `s ∈ [0, 1]`. -/
theorem abs_helmholtzWeight_sub_one_le (α ε : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |helmholtzWeight α ε s - 1| ≤
      |ε⁻¹ ^ 2 - α ^ 2| * Real.exp (helmholtzKappa α ε) * s ^ 2 := by
  let M₂ := |ε⁻¹ ^ 2 - α ^ 2| * Real.exp (helmholtzKappa α ε)
  have hdiff : Differentiable ℝ (helmholtzWeight α ε) :=
    (helmholtzWeight_contDiff α ε).differentiable (by simp)
  have hd_diff : Differentiable ℝ (deriv (helmholtzWeight α ε)) :=
    ((helmholtzWeight_contDiff α ε).of_le (by simp)).differentiable_deriv_two
  have hd_bd : ∀ u ∈ Icc (0 : ℝ) s, |deriv (helmholtzWeight α ε) u| ≤ M₂ * s := fun u hu ↦ by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv (helmholtzWeight α ε))
      (f' := fun v ↦ -(ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε v) (C := M₂) (a := 0) (b := u)
      (fun v _ ↦ by
        have hval : deriv (deriv (helmholtzWeight α ε)) v =
            -(ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε v := by linarith [helmholtzWeight_ode α ε v]
        exact (hval ▸ (hd_diff v).hasDerivAt).hasDerivWithinAt)
      (fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        have hwu := abs_helmholtzWeight_le_kappa α ε v
        rw [abs_of_nonneg hv.1] at hwu
        exact mul_le_mul_of_nonneg_left (hwu.trans (Real.exp_le_exp.mpr
          (by nlinarith [helmholtzKappa_nonneg α ε, hv.2.le, hu.2, hs1]))) (abs_nonneg _))
      u ⟨hu.1, le_rfl⟩
    rw [deriv_helmholtzWeight_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have hm2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := helmholtzWeight α ε)
    (f' := deriv (helmholtzWeight α ε)) (C := M₂ * s) (a := 0) (b := s)
    (fun v _ ↦ (hdiff v).hasDerivAt.hasDerivWithinAt)
    (fun v hv ↦ by rw [Real.norm_eq_abs]; exact hd_bd v ⟨hv.1, hv.2.le⟩) s ⟨hs0, le_rfl⟩
  rw [helmholtzWeight_zero, sub_zero, Real.norm_eq_abs] at hm2
  exact hm2.trans_eq (by ring)

end Weight

/-! ### Section 3: Parametric Integral Kernel Sequence on `(-∞, 1)` and 1D ODE -/

section InnerProfile

/-- Auxiliary Mehler–Dirichlet integral `I_m(t) = ∫_{s > 0} w_ε(s) (cosh s - t)^{-(α + m)} ds`. -/
def helmholtzInnerSeq (α ε : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + m))

/-- Unfolding formula for `helmholtzInnerSeq`. -/
theorem helmholtzInnerSeq_def (α ε : ℝ) (m : ℕ) (t : ℝ) :
    helmholtzInnerSeq α ε m t =
      ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + m)) := (rfl)

/-- Evaluation of `helmholtzInnerSeq α ε 0 t` without the `(0 : ℕ)` cast. -/
theorem helmholtzInnerSeq_zero_apply (α ε t : ℝ) :
    helmholtzInnerSeq α ε 0 t =
      ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * (Real.cosh s - t) ^ (-α) := by
  simp [helmholtzInnerSeq_def]

private lemma alpha_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma rpow_cosh_sub_le {b q t s : ℝ} (hb : b < 1) (hq : 0 ≤ q) (ht : t ≤ b) :
    (Real.cosh s - t) ^ (-q) ≤ ((1 - max 0 b) / 2) ^ (-q) * Real.exp (-q * s) := by
  have hb' : max 0 b < 1 := max_lt zero_lt_one hb
  have hc : 0 < (1 - max 0 b) / 2 := by linarith
  have hge : (1 - max 0 b) / 2 * Real.exp s ≤ Real.cosh s - t := by
    have h1 : 0 ≤ max 0 b * (Real.cosh s - 1) :=
      mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (Real.one_le_cosh s))
    have h2 : Real.exp s / 2 ≤ Real.cosh s := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
    have h3 : (1 - max 0 b) * (Real.exp s / 2) ≤ (1 - max 0 b) * Real.cosh s :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith [ht.trans (le_max_right 0 b)]
  calc (Real.cosh s - t) ^ (-q) ≤ (((1 - max 0 b) / 2) * Real.exp s) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.exp_pos s)) hge (neg_nonpos.mpr hq)
    _ = _ := by rw [Real.mul_rpow hc.le (Real.exp_pos s).le, ← Real.exp_mul, mul_comm s (-q)]

private lemma exp_mul_rpow_cosh_sub_le {b q k t s : ℝ} (hb : b < 1) (hq : 0 ≤ q) (ht : t ≤ b) :
    Real.exp (k * s) * (Real.cosh s - t) ^ (-q) ≤
      ((1 - max 0 b) / 2) ^ (-q) * Real.exp ((k - q) * s) :=
  (mul_le_mul_of_nonneg_left (rpow_cosh_sub_le hb hq ht (s := s)) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; ring_nf)

private lemma integrableOn_exp_of_bound {f : ℝ → ℝ} {a : ℝ} (C : ℝ) (ha : a < 0)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ s : ℝ, 0 < s → ‖f s‖ ≤ C * Real.exp (a * s)) : IntegrableOn f (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi ha 0).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hb s hs)

private lemma cont_rpow_cosh_sub {t q : ℝ} (ht : t < 1) :
    Continuous fun s : ℝ ↦ (Real.cosh s - t) ^ q :=
  (Real.continuous_cosh.sub continuous_const).rpow_const fun s ↦
    Or.inl (by dsimp only [Pi.sub_apply]; linarith [Real.one_le_cosh s])

/-- Integrability of the `m`-th Mehler–Dirichlet integrand on `(0, ∞)` and differentiation under
the integral sign `I_m'(t₀) = (α + m) I_{m + 1}(t₀)` for `t₀ < 1`. -/
theorem hasDerivAt_helmholtzInnerSeq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (m : ℕ)
    {t₀ : ℝ} (ht₀ : t₀ < 1) :
    IntegrableOn (fun s ↦ helmholtzWeight α ε s * (Real.cosh s - t₀) ^ (-(α + m))) (Ioi 0) ∧
      HasDerivAt (helmholtzInnerSeq α ε m)
        ((α + m) * helmholtzInnerSeq α ε (m + 1) t₀) t₀ := by
  let κ := helmholtzKappa α ε; have hκ := helmholtzKappa_lt hα hε
  let b := (t₀ + 1) / 2
  have hb : b < 1 := by dsimp [b]; linarith
  have htb : t₀ < b := by dsimp [b]; linarith
  let c := (1 - max 0 b) / 2
  have hc : 0 < c := by have : max 0 b < 1 := max_lt zero_lt_one hb; dsimp [c]; linarith
  let C' : ℝ := (α + m) * c ^ (-(α + (m + 1)))
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun s ↦ helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + m)))
      (volume.restrict (Ioi 0)) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.mpr ht₀)) fun _ ht ↦
      ((helmholtzWeight_contDiff α ε).continuous.mul (cont_rpow_cosh_sub ht)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun s ↦ (α + m) * helmholtzWeight α ε s * (Real.cosh s - t₀) ^ (-(α + (m + 1))))
      (volume.restrict (Ioi 0)) :=
    ((continuous_const.mul (helmholtzWeight_contDiff α ε).continuous).mul
      (cont_rpow_cosh_sub ht₀)).aestronglyMeasurable
  have hF_int : IntegrableOn (fun s ↦ helmholtzWeight α ε s * (Real.cosh s - t₀) ^ (-(α + m)))
      (Ioi 0) :=
    integrableOn_exp_of_bound (c ^ (-(α + m))) (by linarith : κ - α < 0) hF_meas.self_of_nhds
      fun s hs ↦ by
        have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hws
        have hp0 : 0 ≤ (Real.cosh s - t₀) ^ (-(α + m)) :=
          Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
        refine (mul_le_mul_of_nonneg_right hws hp0).trans
          ((exp_mul_rpow_cosh_sub_le (q := α + m) (k := κ) (s := s) hb (by positivity)
            htb.le).trans ?_)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hs.le, Nat.cast_nonneg (α := ℝ) m]))
          (Real.rpow_nonneg hc.le _)
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ t ∈ Iio b,
      ‖(α + m) * helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + (m + 1)))‖ ≤
        C' * Real.exp ((κ - α) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) t (ht : t < b)
    have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hws
    have hp0 : 0 ≤ (Real.cosh s - t) ^ (-(α + (m + 1))) :=
      Real.rpow_nonneg (by linarith [Real.one_le_cosh s, ht.trans hb]) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α + m),
      abs_of_nonneg hp0, mul_assoc (α + m)]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hws hp0).trans
      (exp_mul_rpow_cosh_sub_le (q := α + (m + 1)) (k := κ) (s := s) hb (by positivity) ht.le))
      (by positivity)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [hs.le, Nat.cast_nonneg (α := ℝ) (m + 1)]))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hc.le _))
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Iio.mem_nhds htb)
    hF_meas hF_int hF'_meas h_bound
    ((integrableOn_exp_mul_Ioi (by linarith : κ - α < 0) 0).const_mul C')
    (.of_forall fun s t ht ↦ by
      have hpos : 0 < Real.cosh s - t := by linarith [Real.one_le_cosh s, ht.trans hb]
      convert (hasDerivAt_sub_rpow (c := Real.cosh s) (α := α + m) hpos).const_mul
        (helmholtzWeight α ε s) using 1
      ring_nf)
  refine ⟨hF_int, ?_⟩
  have hderiv : (α + m) * helmholtzInnerSeq α ε (m + 1) t₀ =
      ∫ s in Ioi (0 : ℝ), (α + m) * helmholtzWeight α ε s *
        (Real.cosh s - t₀) ^ (-(α + (m + 1))) := by
    rw [helmholtzInnerSeq_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  exact hderiv.symm ▸ hkey.2

/-- Finite-order `C^k` regularity of `helmholtzInnerSeq α ε m` on `(-∞, 1)`. -/
theorem contDiffOn_helmholtzInnerSeq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ k m : ℕ, ContDiffOn ℝ k (helmholtzInnerSeq α ε m) (Iio 1) := by
  intro k; induction k with
  | zero =>
    intro m; rw [Nat.cast_zero, contDiffOn_zero]
    exact DifferentiableOn.continuousOn fun x hx ↦
      (hasDerivAt_helmholtzInnerSeq hα hε m hx).2.differentiableAt.differentiableWithinAt
  | succ k ih =>
    intro m; rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun t ht ↦ (hasDerivAt_helmholtzInnerSeq hα hε m ht).2.differentiableAt
        |>.differentiableWithinAt,
      fun hk ↦ by simp at hk, (contDiffOn_const.mul (ih (m + 1))).congr fun t ht ↦
        (hasDerivAt_helmholtzInnerSeq hα hε m ht).2.deriv⟩

/-- Smoothness (`C^∞`) of `helmholtzInnerSeq α ε 0` on `(-∞, 1)`. -/
theorem helmholtzInnerSeq_contDiffOn_infty {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (helmholtzInnerSeq α ε 0) (Iio 1) :=
  contDiffOn_infty.mpr fun k ↦ contDiffOn_helmholtzInnerSeq hα hε k 0

/-- First derivative formula `I_0'(t) = α I_1(t)` for `t < 1`. -/
theorem deriv_helmholtzInnerSeq_zero {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε) (ht : t < 1) :
    deriv (helmholtzInnerSeq α ε 0) t = α * helmholtzInnerSeq α ε 1 t := by
  simpa using (hasDerivAt_helmholtzInnerSeq hα hε 0 ht).2.deriv

/-- Second derivative formula `I_0''(t) = α (α + 1) I_2(t)` for `t < 1`. -/
theorem deriv_deriv_helmholtzInnerSeq_zero {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (ht : t < 1) :
    deriv (deriv (helmholtzInnerSeq α ε 0)) t = α * (α + 1) * helmholtzInnerSeq α ε 2 t := by
  have hev : deriv (helmholtzInnerSeq α ε 0) =ᶠ[𝓝 t] fun q ↦ α * helmholtzInnerSeq α ε 1 q :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.mpr ht)) fun q hq ↦
      deriv_helmholtzInnerSeq_zero hα hε hq
  rw [hev.deriv_eq, ((hasDerivAt_helmholtzInnerSeq hα hε 1 ht).2.const_mul α).deriv]; ring

/-- **Ultraspherical Helmholtz ODE for `I_0(t)`.** For `2 ≤ n`, `0 < ε`, and `t < 1`,
`(1 - t²) I_0''(t) - n t I_0'(t) = ε⁻² I_0(t)` at `α = (n - 1) / 2`. -/
theorem helmholtzInnerSeq_ode {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t < 1) :
    (1 - t ^ 2) * deriv (deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0)) t -
        (n : ℝ) * t * deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) t =
      ε⁻¹ ^ 2 * helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 t := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hn
  let κ := helmholtzKappa α ε; have hκα := helmholtzKappa_lt hα hε
  let b := (t + 1) / 2
  have hb : b < 1 := by dsimp [b]; linarith
  have htb : t ≤ b := by dsimp [b]; linarith
  let c := (1 - max 0 b) / 2
  have hpos : ∀ s : ℝ, 0 < Real.cosh s - t := fun s ↦ by linarith [Real.one_le_cosh s]
  let Cw := max (Real.sqrt (ε⁻¹ ^ 2 - α ^ 2)) (Real.sqrt (α ^ 2 - ε⁻¹ ^ 2))
  let u : ℝ → ℝ := fun s ↦ (Real.cosh s - t) ^ (-α)
  let u' : ℝ → ℝ := fun s ↦ -α * Real.sinh s * (Real.cosh s - t) ^ (-α - 1)
  let u'' : ℝ → ℝ := fun s ↦ α * (α + 1) * Real.sinh s ^ 2 * (Real.cosh s - t) ^ (-α - 2) -
    α * Real.cosh s * (Real.cosh s - t) ^ (-α - 1)
  have hu'_bd : ∀ s : ℝ, 0 ≤ s → |u' s| ≤ α * c ^ (-(α + 1)) * Real.exp (-α * s) := fun s hs ↦ by
    have hsh := (abs_sinh_le_exp_abs s).trans_eq (by rw [abs_of_nonneg hs])
    have hp0 := Real.rpow_nonneg (hpos s).le (-(α + 1))
    dsimp [u', c]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, show -α - 1 = -(α + 1) by ring,
      abs_of_nonneg hp0, mul_assoc α]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by simpa using hsh) hp0).trans
      (exp_mul_rpow_cosh_sub_le (k := 1) hb (by positivity) htb)) hα.le).trans_eq (by ring_nf)
  have hu''_bd : ∀ s : ℝ, 0 ≤ s → |u'' s| ≤
      (α * (α + 1) * c ^ (-(α + 2)) + α * c ^ (-(α + 1))) * Real.exp (-α * s) := fun s hs ↦ by
    have hsh := (abs_sinh_le_exp_abs s).trans_eq (by rw [abs_of_nonneg hs])
    have hch : Real.cosh s ≤ Real.exp (1 * s) := by
      rw [one_mul]; exact (le_abs_self _).trans ((abs_cosh_le_exp_abs s).trans_eq
        (by rw [abs_of_nonneg hs]))
    have hp2 := Real.rpow_nonneg (hpos s).le (-(α + 2))
    have hp1 := Real.rpow_nonneg (hpos s).le (-(α + 1))
    have t1 : |α * (α + 1) * Real.sinh s ^ 2 * (Real.cosh s - t) ^ (-α - 2)| ≤
        α * (α + 1) * c ^ (-(α + 2)) * Real.exp (-α * s) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α * (α + 1)), abs_sq,
        show -α - 2 = -(α + 2) by ring, abs_of_nonneg hp2, mul_assoc (α * (α + 1))]
      have hsq : Real.sinh s ^ 2 ≤ Real.exp (2 * s) :=
        (sq_abs (Real.sinh s) ▸ pow_le_pow_left₀ (abs_nonneg _) hsh 2).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hsq hp2).trans
        (exp_mul_rpow_cosh_sub_le (k := 2) hb (by positivity) htb))
        (mul_nonneg hα.le (by positivity))).trans_eq (by dsimp [c]; ring_nf)
    have t2 : |α * Real.cosh s * (Real.cosh s - t) ^ (-α - 1)| ≤
        α * c ^ (-(α + 1)) * Real.exp (-α * s) := by
      rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.cosh_pos s),
        show -α - 1 = -(α + 1) by ring, abs_of_nonneg hp1, mul_assoc α]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hch hp1).trans
        (exp_mul_rpow_cosh_sub_le (k := 1) hb (by positivity) htb)) hα.le).trans_eq
        (by dsimp [c]; ring_nf)
    exact (abs_sub _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  have hcont_u' : Continuous u' :=
    (continuous_const.mul Real.continuous_sinh).mul (cont_rpow_cosh_sub ht)
  have hcont_u'' : Continuous u'' :=
    ((continuous_const.mul (Real.continuous_sinh.pow 2)).mul (cont_rpow_cosh_sub ht)).sub
      ((continuous_const.mul Real.continuous_cosh).mul (cont_rpow_cosh_sub ht))
  have hcont_dw : Continuous (deriv (helmholtzWeight α ε)) :=
    ((helmholtzWeight_contDiff α ε).of_le (by simp)).continuous_deriv_one
  have hint_s2 : IntegrableOn (fun s ↦ helmholtzWeight α ε s * u'' s) (Ioi 0) :=
    integrableOn_exp_of_bound (α * (α + 1) * c ^ (-(α + 2)) + α * c ^ (-(α + 1)))
      (by linarith : κ - α < 0)
      ((helmholtzWeight_contDiff α ε).continuous.mul hcont_u'').aestronglyMeasurable
      fun s hs ↦ by
        have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hws
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hws (hu''_bd s hs.le) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; dsimp [κ]; ring_nf)
  have hint_dw : IntegrableOn (fun s ↦ deriv (helmholtzWeight α ε) s * u' s) (Ioi 0) :=
    integrableOn_exp_of_bound (Cw * (α * c ^ (-(α + 1)))) (by linarith : κ - α < 0)
      (hcont_dw.mul hcont_u').aestronglyMeasurable fun s hs ↦ by
        have hds := abs_deriv_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hds
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hds (hu'_bd s hs.le) (abs_nonneg _) (by positivity)).trans_eq
          (by rw [mul_assoc Cw, mul_left_comm (Real.exp (κ * s)), ← Real.exp_add]
              dsimp [κ]; ring_nf)
  have hint0 := (hasDerivAt_helmholtzInnerSeq hα hε 0 ht).1
  have hint_ode : IntegrableOn (fun s ↦ (-(ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε s) * u s)
      (Ioi 0) :=
    IntegrableOn.congr_fun (hint0.const_mul (-(ε⁻¹ ^ 2 - α ^ 2)))
      (fun s _ ↦ by dsimp [u]; simp only [Nat.cast_zero, add_zero]; ring) measurableSet_Ioi
  have hlim_exp : ∀ {f : ℝ → ℝ} {M : ℝ},
      (∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (-((α - κ) * s))) → Tendsto f atTop (𝓝 0) :=
    fun {f M} hbd ↦ by
      have htop : Tendsto (fun s : ℝ ↦ M * Real.exp (-((α - κ) * s))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ ↦ (α - κ) * s) atTop atTop :=
          tendsto_id.const_mul_atTop (by linarith : 0 < α - κ)
        simpa [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul M
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
          (.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono hbd))
  have hibp1 := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ ↦ ((helmholtzWeight_contDiff α ε).differentiable (by simp) s).hasDerivAt)
    (fun s _ ↦ by
      rw [show u' = fun x ↦ (-α * Real.sinh x) * (Real.cosh x - t) ^ (-(α + 1)) from
        funext fun x ↦ by dsimp [u']; rw [show -α - 1 = -(α + 1) by ring]]
      convert (((Real.hasDerivAt_sinh s).const_mul (-α)).mul
        (hasDerivAt_cosh_sub_rpow (α := α + 1) (hpos s))) using 1
      dsimp [u'']; rw [show -(α + 1) - 1 = -α - 2 by ring, show -(α + 1) = -α - 1 by ring]; ring)
    hint_s2 hint_dw
    ((by simp [u'] : (helmholtzWeight α ε * u') 0 = 0) ▸
      ((helmholtzWeight_contDiff α ε).continuous.mul hcont_u').continuousWithinAt.tendsto)
    (hlim_exp (M := α * c ^ (-(α + 1))) fun s hs ↦ by
      have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_nonneg hs] at hws
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact (mul_le_mul hws (hu'_bd s hs) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [mul_left_comm, ← Real.exp_add]; dsimp [κ]; ring_nf))
  have hibp2 := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ ↦ by
      have hd := (((helmholtzWeight_contDiff α ε).of_le
        (by simp)).differentiable_deriv_two s).hasDerivAt
      rwa [show deriv (deriv (helmholtzWeight α ε)) s =
        -(ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε s by linarith [helmholtzWeight_ode α ε s]] at hd)
    (fun s _ ↦ hasDerivAt_cosh_sub_rpow (hpos s))
    hint_dw hint_ode
    ((by simp : (deriv (helmholtzWeight α ε) * u) 0 = 0) ▸
      (hcont_dw.mul (cont_rpow_cosh_sub ht)).continuousWithinAt.tendsto)
    (hlim_exp (M := Cw * c ^ (-α)) fun s hs ↦ by
      have hds := abs_deriv_helmholtzWeight_le_kappa α ε s; rw [abs_of_nonneg hs] at hds
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpos s).le _)]
      exact (mul_le_mul hds (rpow_cosh_sub_le (q := α) hb hα.le htb)
        (Real.rpow_nonneg (hpos s).le _) (by positivity)).trans_eq
        (by rw [mul_assoc Cw, mul_left_comm (Real.exp (κ * s)), ← Real.exp_add]
            dsimp [κ, c]; ring_nf))
  have hibp : ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * u'' s =
      -(ε⁻¹ ^ 2 - α ^ 2) * helmholtzInnerSeq α ε 0 t := by
    rw [hibp1, sub_zero, zero_sub, show ∫ s in Ioi (0 : ℝ), deriv (helmholtzWeight α ε) s * u' s =
        0 - 0 - ∫ s in Ioi (0 : ℝ), (-(ε⁻¹ ^ 2 - α ^ 2) * helmholtzWeight α ε s) * u s from hibp2,
      sub_zero, zero_sub, neg_neg, helmholtzInnerSeq_zero_apply]
    dsimp [u]; simp_rw [mul_assoc]; exact integral_const_mul _ _
  have hint1 := (hasDerivAt_helmholtzInnerSeq hα hε 1 ht).1
  have hint2 := (hasDerivAt_helmholtzInnerSeq hα hε 2 ht).1
  rw [deriv_deriv_helmholtzInnerSeq_zero hα hε ht, deriv_helmholtzInnerSeq_zero hα hε ht]
  have heq1 : (1 - t ^ 2) * (α * (α + 1) * helmholtzInnerSeq α ε 2 t) -
      (n : ℝ) * t * (α * helmholtzInnerSeq α ε 1 t) =
      ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * (α ^ 2 * u s - u'' s) := by
    rw [helmholtzInnerSeq_def, helmholtzInnerSeq_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hint2.const_mul _).const_mul _) ((hint1.const_mul _).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have h1 := rpow_cosh_sub_laplace_alg (hpos s) (by dsimp [α]; linarith : (n : ℝ) = 2 * α + 1)
    push_cast
    calc (1 - t ^ 2) * (α * (α + 1) * (helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + 2)))) -
          (n : ℝ) * t * (α * (helmholtzWeight α ε s * (Real.cosh s - t) ^ (-(α + 1))))
        = helmholtzWeight α ε s * ((1 - t ^ 2) * (α * (α + 1) * (Real.cosh s - t) ^ (-α - 2)) -
            (n : ℝ) * t * (α * (Real.cosh s - t) ^ (-α - 1))) := by
          rw [show -(α + 2) = -α - 2 by ring, show -(α + 1) = -α - 1 by ring]; ring
      _ = helmholtzWeight α ε s * (α ^ 2 * u s - u'' s) := by rw [h1]; dsimp [u'', u]; ring
  have hsplit : ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * (α ^ 2 * u s - u'' s) =
      α ^ 2 * helmholtzInnerSeq α ε 0 t -
        ∫ s in Ioi (0 : ℝ), helmholtzWeight α ε s * u'' s := by
    have hu0 : IntegrableOn (fun s ↦ helmholtzWeight α ε s * u s) (Ioi 0) := by
      simpa [u] using hint0
    rw [show (fun s ↦ helmholtzWeight α ε s * (α ^ 2 * u s - u'' s)) =
        fun s ↦ α ^ 2 * (helmholtzWeight α ε s * u s) - helmholtzWeight α ε s * u'' s from
        funext fun _ ↦ by ring, integral_sub (hu0.const_mul _) hint_s2, integral_const_mul,
      helmholtzInnerSeq_zero_apply]
  change (1 - t ^ 2) * (α * (α + 1) * helmholtzInnerSeq α ε 2 t) -
      (n : ℝ) * t * (α * helmholtzInnerSeq α ε 1 t) = ε⁻¹ ^ 2 * helmholtzInnerSeq α ε 0 t
  rw [heq1, hsplit, hibp]; ring

end InnerProfile

/-! ### Section 4: Spherical Helmholtz Radial Profile, Kernel, PDE, and `L¹` Integrability -/

section KernelDefs

/-- Normalization prefactor `C_{n, ε} = (ε² (n - 1) 2^{(n - 3)/2} σ_n)⁻¹` of the spherical
Helmholtz kernel. -/
def helmholtzPrefactor (n : ℕ) (ε : ℝ) : ℝ :=
  (ε ^ 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) * TauCeti.roundSphereVolume n)⁻¹

/-- Unfolding formula for `helmholtzPrefactor`. -/
theorem helmholtzPrefactor_def (n : ℕ) (ε : ℝ) :
    helmholtzPrefactor n ε =
      (ε ^ 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) *
        TauCeti.roundSphereVolume n)⁻¹ := (rfl)

/-- Strict positivity of `helmholtzPrefactor n ε` for `2 ≤ n` and `0 < ε`. -/
theorem helmholtzPrefactor_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < helmholtzPrefactor n ε := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [alpha_pos hn]
  have hV := TauCeti.roundSphereVolume_pos n
  rw [helmholtzPrefactor_def]; positivity

/-- The spherical Helmholtz radial profile `k_ε(r)`, supported on `(0, π]`. -/
def helmholtzRadialProfile (n : ℕ) (ε r : ℝ) : ℝ :=
  Set.indicator (Ioc 0 Real.pi)
    (fun r ↦ (ε ^ 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) *
        TauCeti.roundSphereVolume n)⁻¹ *
      ∫ s in Ioi (0 : ℝ), helmholtzWeight (((n : ℝ) - 1) / 2) ε s *
        (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2))) r

/-- Unfolding formula for `helmholtzRadialProfile`. -/
theorem helmholtzRadialProfile_def (n : ℕ) (ε r : ℝ) :
    helmholtzRadialProfile n ε r =
      Set.indicator (Ioc 0 Real.pi)
        (fun r ↦ (ε ^ 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) *
            TauCeti.roundSphereVolume n)⁻¹ *
          ∫ s in Ioi (0 : ℝ), helmholtzWeight (((n : ℝ) - 1) / 2) ε s *
            (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2))) r := (rfl)

/-- Evaluation of `helmholtzRadialProfile n ε r` for `r ∈ (0, π]`. -/
theorem helmholtzRadialProfile_of_mem (n : ℕ) (ε : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 Real.pi) :
    helmholtzRadialProfile n ε r =
      (ε ^ 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) *
          TauCeti.roundSphereVolume n)⁻¹ *
        ∫ s in Ioi (0 : ℝ), helmholtzWeight (((n : ℝ) - 1) / 2) ε s *
          (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2)) :=
  Set.indicator_of_mem hr _

/-- Vanishing of `helmholtzRadialProfile n ε r` outside `(0, π]`. -/
@[simp] theorem helmholtzRadialProfile_of_notMem (n : ℕ) (ε : ℝ) {r : ℝ}
    (hr : r ∉ Ioc 0 Real.pi) : helmholtzRadialProfile n ε r = 0 :=
  Set.indicator_of_notMem hr _

/-- Representation of `helmholtzRadialProfile n ε r` on `(0, π]` in terms of `helmholtzPrefactor`
and `helmholtzInnerSeq`. -/
theorem helmholtzRadialProfile_eq_prefactor_mul_innerSeq (n : ℕ) (ε : ℝ) {r : ℝ}
    (hr : r ∈ Ioc 0 Real.pi) :
    helmholtzRadialProfile n ε r =
      helmholtzPrefactor n ε *
        helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 (Real.cos r) := by
  rw [helmholtzRadialProfile_of_mem n ε hr, helmholtzPrefactor_def, helmholtzInnerSeq_zero_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spherical Helmholtz kernel `K_ε(x, y) := k_ε(d(x, y))` on `S(E) × S(E)`. -/
def helmholtzKernel (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) : ℝ :=
  helmholtzRadialProfile n ε (TauCeti.sphereDist x y)

/-- Unfolding formula for `helmholtzKernel`. -/
theorem helmholtzKernel_def (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) :
    helmholtzKernel n ε x y = helmholtzRadialProfile n ε (TauCeti.sphereDist x y) := (rfl)

/-- Symmetry `helmholtzKernel n ε x y = helmholtzKernel n ε y x`. -/
theorem helmholtzKernel_symm (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) :
    helmholtzKernel n ε x y = helmholtzKernel n ε y x := by
  simp only [helmholtzKernel_def, TauCeti.sphereDist_symm]

/-- Geodesic radiality of `helmholtzKernel`: pairs at equal `TauCeti.sphereDist` have equal kernel
values. -/
theorem helmholtzKernel_eq_of_sphereDist (n : ℕ) (ε : ℝ) {x y x' y' : sphere (0 : E) 1}
    (h : TauCeti.sphereDist x y = TauCeti.sphereDist x' y') :
    helmholtzKernel n ε x y = helmholtzKernel n ε x' y' := by
  simp only [helmholtzKernel_def, h]

/-- Diagonal normalization `helmholtzKernel n ε y y = 0`. -/
@[simp] theorem helmholtzKernel_self (n : ℕ) (ε : ℝ) (y : sphere (0 : E) 1) :
    helmholtzKernel n ε y y = 0 := by simp [helmholtzKernel_def]

/-- Off-diagonal inner-product formula `K_ε(x, y) = C_{n, ε} I_0(⟪x, y⟫)` for `x ≠ y`. -/
theorem helmholtzKernel_eq_inner (n : ℕ) (ε : ℝ) {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    helmholtzKernel n ε x y =
      helmholtzPrefactor n ε *
        helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 ⟪(x : E), (y : E)⟫_ℝ := by
  rw [helmholtzKernel_def, helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε
    ⟨TauCeti.sphereDist_pos_iff.mpr hxy, TauCeti.sphereDist_le_pi x y⟩, TauCeti.cos_sphereDist]

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- Off the diagonal (`{y}ᶜ`), `x ↦ helmholtzKernel n ε x y` is `C^∞`. -/
theorem contMDiffOn_helmholtzKernel_compl (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun x ↦ helmholtzKernel n ε x y) {y}ᶜ := fun _ hx ↦
  (comp_inner_contMDiffAt (contDiffAt_const.mul
    ((helmholtzInnerSeq_contDiffOn_infty (alpha_pos hn) hε).contDiffAt
      (isOpen_Iio.mem_nhds (inner_lt_one_of_ne hx))))).contMDiffWithinAt.congr
    (fun _ hz ↦ helmholtzKernel_eq_inner n ε hz) (helmholtzKernel_eq_inner n ε hx)

/-- Off the diagonal (`x ≠ y`), `K_ε(·, y)` solves `(1 - ε² Δ_{Sⁿ}) K_ε(·, y) = 0`. -/
theorem laplaceBeltrami_helmholtzKernel (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) {x : sphere (0 : E) 1} (hxy : x ≠ y) :
    helmholtzKernel n ε x y -
        ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun z ↦ helmholtzKernel n ε z y) x =
      0 := by
  have hα := alpha_pos hn
  let t := ⟪(x : E), (y : E)⟫_ℝ
  let hfun : ℝ → ℝ := fun u ↦
    helmholtzPrefactor n ε * helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 u
  have hopen : IsOpen ({y}ᶜ : Set (sphere (0 : E) 1)) := isClosed_singleton.isOpen_compl
  have hev : (fun z ↦ helmholtzKernel n ε z y) =ᶠ[𝓝 x] (fun z ↦ hfun ⟪(z : E), (y : E)⟫_ℝ) :=
    Filter.mem_of_superset (hopen.mem_nhds hxy) fun z hz ↦ helmholtzKernel_eq_inner n ε hz
  have hlt : t < 1 := inner_lt_one_of_ne hxy
  have hh : ContDiffAt ℝ 2 hfun t :=
    (contDiffAt_const.mul ((helmholtzInnerSeq_contDiffOn_infty hα hε).contDiffAt
      (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)))).of_le (by simp)
  rw [TauCeti.Manifold.laplaceBeltrami_congr_of_eventuallyEq hev
    (((contMDiffOn_helmholtzKernel_compl hn hε y x hxy).contMDiffAt
      (hopen.mem_nhds hxy)).of_le (by simp))
    (comp_inner_contMDiffAt (k := 2) hh), laplaceBeltrami_comp_inner (n := n) y x hh]
  have hd1 : deriv hfun t =
      helmholtzPrefactor n ε * deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) t :=
    deriv_const_mul _ (hasDerivAt_helmholtzInnerSeq hα hε 0 hlt).2.differentiableAt
  have hd2 : deriv (deriv hfun) t =
      helmholtzPrefactor n ε * deriv (deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0)) t := by
    have hev' : deriv hfun =ᶠ[𝓝 t]
        fun u ↦ helmholtzPrefactor n ε * deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) u :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)) fun u hu ↦
        deriv_const_mul _ (hasDerivAt_helmholtzInnerSeq hα hε 0 hu).2.differentiableAt
    rw [hev'.deriv_eq, deriv_const_mul]
    exact (((contDiffOn_helmholtzInnerSeq hα hε 2 0).deriv_of_isOpen isOpen_Iio
      (m := 1) (by norm_num)).differentiableOn one_ne_zero t hlt).differentiableAt
      (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt))
  rw [helmholtzKernel_eq_inner n ε hxy, hd1, hd2]
  have hode := helmholtzInnerSeq_ode hn hε hlt; have hεne : ε ≠ 0 := hε.ne'
  calc _ = helmholtzPrefactor n ε * (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 t -
      ε ^ 2 * ((1 - t ^ 2) * deriv (deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0)) t -
        (n : ℝ) * t * deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) t)) := by ring
    _ = 0 := by rw [hode]; field_simp; ring

private lemma cosh_sub_one_ge_tail {s : ℝ} (hs : 1 ≤ s) :
    (1 / 10 : ℝ) * Real.exp s ≤ Real.cosh s - 1 := by
  have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have hexps : (5 / 2 : ℝ) ≤ Real.exp s := h25.trans (Real.exp_le_exp.mpr hs)
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]

private lemma one_sub_cos_ge_sq {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    (2 / Real.pi ^ 2) * r ^ 2 ≤ 1 - Real.cos r := by
  have hcos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
    have := Real.cos_two_mul (r / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [Real.sin_sq_add_cos_sq (r / 2)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / Real.pi) * (r / 2))
    (Real.mul_le_sin (x := r / 2) (by linarith) (by linarith)) 2
  have heq : 2 * ((2 / Real.pi) * (r / 2)) ^ 2 = (2 / Real.pi ^ 2) * r ^ 2 := by ring
  rw [hcos]; linarith

/-- Absolute integrability of `s ↦ |w_ε(s)| (cosh s - t)^{-α}` on `(0, ∞)` for `t < 1`. -/
theorem integrableOn_abs_helmholtzInner_rpow_lt {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t < 1) :
    IntegrableOn (fun s ↦ |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
        (Real.cosh s - t) ^ (-(((n : ℝ) - 1) / 2))) (Ioi 0) := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hn
  have hκα := helmholtzKappa_lt hα hε
  refine integrableOn_exp_of_bound (((1 - max 0 t) / 2) ^ (-α))
    (by linarith : helmholtzKappa α ε - α < 0)
    (((helmholtzWeight_contDiff α ε).continuous.abs).mul
      (cont_rpow_cosh_sub ht)).aestronglyMeasurable fun s hs ↦ ?_
  have hws := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs] at hws
  have hp0 := Real.rpow_nonneg (by linarith [Real.one_le_cosh s] : 0 ≤ Real.cosh s - t) (-α)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hp0]
  exact (mul_le_mul_of_nonneg_right hws hp0).trans (exp_mul_rpow_cosh_sub_le ht hα.le le_rfl)

/-- Uniform bound on `(sin r)^{n - 1} ∫_{s > 0} |w_ε(s)| (cosh s - cos r)^{-α} ds` over
`r ∈ (0, π)`. -/
theorem integrable_abs_helmholtzKernel_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) Real.pi,
      Real.sin r ^ (n - 1) * ∫ s in Ioi (0 : ℝ), |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
        (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2)) ≤ M := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα : 0 < α := alpha_pos hn
  let κ := helmholtzKappa α ε; have hκα := helmholtzKappa_lt hα hε
  let I_tail := (1 / 10 : ℝ) ^ (-α) * ∫ s in Ioi (1 : ℝ), Real.exp ((κ - α) * s)
  let I_head := Real.exp κ * (Real.pi ^ 2 / 2) ^ α
  have hIt_nn : 0 ≤ I_tail :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine ⟨I_tail + I_head, add_nonneg hIt_nn (by positivity), fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hrpi : r < Real.pi := hr.2
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr0.le hrpi.le
  have hcos_lt : Real.cos r < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr0.le, hrpi.le⟩ hr0
  have hint_all := integrableOn_abs_helmholtzInner_rpow_lt hn hε hcos_lt
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi zero_le_one)),
    mul_add, add_comm]
  refine add_le_add ?_ ?_
  · have hbound_tail : ∫ s in Ioi (1 : ℝ), |helmholtzWeight α ε s| *
        (Real.cosh s - Real.cos r) ^ (-α) ≤ I_tail := by
      dsimp [I_tail]; rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi zero_le_one))
        ((integrableOn_exp_mul_Ioi (by linarith : κ - α < 0) 1).const_mul _) measurableSet_Ioi
        fun s (hs : 1 < s) ↦ ?_
      have hws := abs_helmholtzWeight_le_kappa α ε s
      rw [abs_of_pos (zero_lt_one.trans hs)] at hws
      have hp : (Real.cosh s - Real.cos r) ^ (-α) ≤ (1 / 10 : ℝ) ^ (-α) * Real.exp (-α * s) :=
        (Real.rpow_le_rpow_of_nonpos (x := (1 / 10 : ℝ) * Real.exp s) (by positivity)
          (by linarith [cosh_sub_one_ge_tail hs.le, Real.cos_le_one r])
          (neg_nonpos.mpr hα.le)).trans_eq
          (by rw [Real.mul_rpow (by positivity) (Real.exp_pos s).le, ← Real.exp_mul, mul_comm s])
      exact (mul_le_mul hws hp (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)
        (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; dsimp [κ]; ring_nf)
    exact (mul_le_mul_of_nonneg_left hbound_tail (pow_nonneg hsin_nn _)).trans
      (mul_le_of_le_one_left hIt_nn (pow_le_one₀ hsin_nn (Real.sin_le_one r)))
  · have hconst : ∫ _ in Ioc (0 : ℝ) 1, Real.exp κ * (Real.pi ^ 2 / 2) ^ α * r ^ (-2 * α) =
        Real.exp κ * (Real.pi ^ 2 / 2) ^ α * r ^ (-2 * α) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
    have hbound_head : ∫ s in Ioc (0 : ℝ) 1, |helmholtzWeight α ε s| *
        (Real.cosh s - Real.cos r) ^ (-α) ≤
        Real.exp κ * (Real.pi ^ 2 / 2) ^ α * r ^ (-2 * α) := by
      rw [← hconst]
      refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_
      have hws : |helmholtzWeight α ε s| ≤ Real.exp κ := by
        have h := abs_helmholtzWeight_le_kappa α ε s; rw [abs_of_pos hs.1] at h
        exact h.trans (Real.exp_le_exp.mpr (by nlinarith [helmholtzKappa_nonneg α ε, hs.2]))
      have hp : (Real.cosh s - Real.cos r) ^ (-α) ≤ (Real.pi ^ 2 / 2) ^ α * r ^ (-2 * α) :=
        (Real.rpow_le_rpow_of_nonpos (x := (2 / Real.pi ^ 2) * r ^ 2) (by positivity)
          (by linarith [one_sub_cos_ge_sq hr0.le hrpi.le, Real.one_le_cosh s])
          (neg_nonpos.mpr hα.le)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (sq_nonneg r),
              show (2 / Real.pi ^ 2 : ℝ) = (Real.pi ^ 2 / 2)⁻¹ by field_simp,
              Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
              ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, Nat.cast_ofNat]
            ring_nf)
      exact (mul_le_mul hws hp (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)
        (Real.exp_pos _).le).trans_eq (by ring)
    calc Real.sin r ^ (n - 1) * ∫ s in Ioc (0 : ℝ) 1, _
        ≤ r ^ (n - 1) * (Real.exp κ * (Real.pi ^ 2 / 2) ^ α * r ^ (-2 * α)) :=
          mul_le_mul (pow_le_pow_left₀ hsin_nn (Real.sin_le hr0.le) _) hbound_head
            (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, Real.cos_le_one r]) _))
            (pow_nonneg hr0.le _)
      _ = I_head * (r ^ ((n - 1 : ℕ) : ℝ) * r ^ (-2 * α)) := by
          rw [Real.rpow_natCast]; dsimp [I_head]; ring
      _ = I_head := by
          have hexp : ((n - 1 : ℕ) : ℝ) + (-2 * α) = 0 := by
            have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n); dsimp [α]; push_cast at this ⊢
            linarith
          rw [← Real.rpow_add hr0, hexp, Real.rpow_zero, mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma ae_ne_sphere (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1), x ≠ z := by
  rw [ae_iff]; simpa using TauCeti.riemannianVolume_sphere_singleton (E := E) hn z

/-- Spherical `L¹` integrability of the majorant `x ↦ ∫_{s > 0} |w_ε(s)| (cosh s - ⟪x, y⟫)^{-α} ds`
away from `y`. -/
theorem integrable_abs_helmholtzInner_sphere (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦ Set.indicator ({y}ᶜ) (fun z ↦
      ∫ s in Ioi (0 : ℝ), |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
        (Real.cosh s - ⟪(z : E), (y : E)⟫_ℝ) ^ (-(((n : ℝ) - 1) / 2))) x)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  let g : ℝ → ℝ := Set.indicator (Ioo 0 Real.pi) fun r ↦
    ∫ s in Ioi (0 : ℝ), |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
      (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2))
  have hg_sm : StronglyMeasurable fun r ↦ Real.sin r ^ (n - 1) • g r := by
    have hsm : StronglyMeasurable fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
          (Real.cosh s - Real.cos r) ^ (-(((n : ℝ) - 1) / 2)) :=
      ((((helmholtzWeight_contDiff _ _).continuous.abs.measurable.comp measurable_fst).mul
        (((Real.continuous_cosh.measurable.comp measurable_fst).sub
          (Real.continuous_cos.measurable.comp measurable_snd)).pow_const _)).stronglyMeasurable
        |>.integral_prod_left')
    exact (Real.continuous_sin.measurable.pow_const _).stronglyMeasurable.smul
      (hsm.indicator measurableSet_Ioo)
  obtain ⟨M, -, hM⟩ := integrable_abs_helmholtzKernel_bound hn hε
  have hg_int : Integrable (fun x : sphere (0 : E) 1 ↦ g (TauCeti.sphereDist x y))
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    rw [TauCeti.integrable_comp_sphereDist_riemannianVolume_iff (by omega : 1 ≤ n) y]
    refine (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono'
      hg_sm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, smul_eq_mul]; dsimp [g]
    rw [indicator_of_mem hr, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le) _),
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (by linarith [Real.one_le_cosh s, Real.cos_le_one r]) _))]
    exact hM r hr
  refine hg_int.congr ?_
  filter_upwards [ae_ne_sphere (by omega) y, ae_ne_sphere (by omega) (-y)] with x hxy hxny
  have hlt : TauCeti.sphereDist x y < Real.pi :=
    (TauCeti.sphereDist_le_pi x y).lt_of_ne fun heq ↦ hxny (TauCeti.sphereDist_eq_pi_iff.mp heq)
  have hr_mem : TauCeti.sphereDist x y ∈ Ioo 0 Real.pi :=
    ⟨TauCeti.sphereDist_pos_iff.mpr hxy, hlt⟩
  have hx_mem : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hxy
  dsimp [g]
  rw [indicator_of_mem hr_mem, indicator_of_mem hx_mem, TauCeti.cos_sphereDist]

/-- For `2 ≤ n` and `0 < ε`, `x ↦ helmholtzKernel n ε x y` is `L¹`-integrable on `Sⁿ`. -/
theorem integrable_helmholtzKernel (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦ helmholtzKernel n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hC := (helmholtzPrefactor_pos hn hε).le
  have hint := (integrable_abs_helmholtzInner_sphere hn hε y).const_mul (helmholtzPrefactor n ε)
  have hae := ae_ne_sphere (E := E) (n := n) (by omega) y
  have hmeas : AEStronglyMeasurable (fun x ↦ helmholtzKernel n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have hsm : StronglyMeasurable (Set.indicator ({y}ᶜ) fun x : sphere (0 : E) 1 ↦
        helmholtzPrefactor n ε * ∫ s in Ioi (0 : ℝ), helmholtzWeight (((n : ℝ) - 1) / 2) ε s *
          (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-(((n : ℝ) - 1) / 2))) :=
      (measurable_const.mul ((((helmholtzWeight_contDiff _ _).continuous.measurable.comp
        measurable_fst).mul (((Real.continuous_cosh.measurable.comp measurable_fst).sub
          ((continuous_subtype_val.inner continuous_const).measurable.comp
            measurable_snd)).pow_const _)).stronglyMeasurable.integral_prod_left'.measurable)
        |>.stronglyMeasurable).indicator (measurableSet_singleton y).compl
    exact hsm.aestronglyMeasurable.congr (hae.mono fun x hx ↦ by
      have hx_mem : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hx
      dsimp only
      rw [indicator_of_mem hx_mem, helmholtzKernel_eq_inner n ε hx, helmholtzInnerSeq_zero_apply])
  refine hint.mono' hmeas ?_
  filter_upwards [hae] with x hx
  have hx_mem : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hx
  rw [helmholtzKernel_eq_inner n ε hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC,
    indicator_of_mem hx_mem]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [helmholtzInnerSeq_zero_apply]
  have heq : ∫ s in Ioi (0 : ℝ), ‖helmholtzWeight (((n : ℝ) - 1) / 2) ε s *
        (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-(((n : ℝ) - 1) / 2))‖ =
      ∫ s in Ioi (0 : ℝ), |helmholtzWeight (((n : ℝ) - 1) / 2) ε s| *
        (Real.cosh s - ⟪(x : E), (y : E)⟫_ℝ) ^ (-(((n : ℝ) - 1) / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      have hlt := inner_lt_one_of_ne hx
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)]
  rw [← Real.norm_eq_abs, ← heq]
  exact norm_integral_le_integral_norm _

/-- For `2 ≤ n` and `0 < ε`, `y ↦ helmholtzKernel n ε x y` is `L¹`-integrable on `Sⁿ`. -/
theorem integrable_helmholtzKernel_right (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (x : sphere (0 : E) 1) :
    Integrable (fun y : sphere (0 : E) 1 ↦ helmholtzKernel n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
  (integrable_helmholtzKernel hn hε x).congr (.of_forall fun y ↦ helmholtzKernel_symm n ε y x)

end KernelDefs

/-! ### Section 5: Concrete `S²` Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Concrete `S²` witness (`n = 2`, `α = 1 / 2`) for `laplaceBeltrami_shiftedPoissonKernel`. -/
theorem laplaceBeltrami_shiftedPoissonKernel_sphereTwo_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    (-TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun z ↦ shiftedPoissonKernel (1 / 2) e₀ z 0) e₁) +
        (1 / 2 : ℝ) ^ 2 * shiftedPoissonKernel (1 / 2) e₀ e₁ 0 =
      deriv (deriv (fun u ↦ shiftedPoissonKernel (1 / 2) e₀ e₁ u)) 0 := by
  intro e₀ e₁
  have hne : e₁ ≠ e₀ := fun h ↦ by
    have := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [e₀, e₁] at this
  exact laplaceBeltrami_shiftedPoissonKernel (by norm_num) hne 0

/-- Concrete `S²` witness (`n = 2`, `ε = 1`) for symmetry and off-diagonal Helmholtz PDE. -/
theorem helmholtzKernel_sphereTwo_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    helmholtzKernel 2 1 e₀ e₁ = helmholtzKernel 2 1 e₁ e₀ ∧
      helmholtzKernel 2 1 e₁ e₀ -
        1 ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun z ↦ helmholtzKernel 2 1 z e₀) e₁ =
          0 := by
  intro e₀ e₁
  have hne : e₁ ≠ e₀ := fun h ↦ by
    have := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [e₀, e₁] at this
  exact ⟨helmholtzKernel_symm 2 1 e₀ e₁,
    laplaceBeltrami_helmholtzKernel (by norm_num) one_pos e₀ hne⟩

end Witnesses

end SphereHelmholtz
end
