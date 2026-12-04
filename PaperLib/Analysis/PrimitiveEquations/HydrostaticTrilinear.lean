module

public import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

import PaperLib.Analysis.PrimitiveEquations.AnisotropicSobolev
import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Diagnostic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Diagnostic Vertical-Velocity Mixed-Norm Bounds and Cao–Titi Hydrostatic Trilinear Estimates

This module establishes vertical $L^\infty_z$ and sharp $\frac{1}{2}(b - a)^2$ $L^2_z$ bounds on
the diagnostic vertical velocity
$W_a[v](x, z) = -\int_a^z \mathrm{div}_h(v(\cdot, \zeta))(x)\,d\zeta$
together with the Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$ and planar-horizontal estimates
and dissipative Young $\varepsilon$-absorption bound for the vertical hydrostatic convective
trilinear form
\[
  \mathcal{B}_z(v, f, g)
  = \int_{\Omega_h} \Bigl(\int_{[a, b]} W_a[v](x, z)\,
      \bigl\langle \partial_z(f(x, \cdot))(z),\, g(x, z) \bigr\rangle\,dz\Bigr)\,d\mu_h(x).
\]

Whereas isotropic three-dimensional Sobolev embeddings fail on $\mathcal{B}_z(v, f, g)$ because
$W_a[v]$ already consumes one horizontal derivative of $v$, pairing the vertical $L^\infty_z$ bound
on $W_a[v]$ with the planar Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$ inequality
(`TauCeti.PDE.integral_sq_setIntegral_sq_le_gradient` and
`TauCeti.PDE.integral_sq_setIntegral_norm_sq_le`) controls $\mathcal{B}_z(v, f, g)$ purely in terms
of horizontal second-order dissipation of $v$, horizontal gradient dissipation of $g$, and vertical
gradient energy of $f$, without requiring any vertical derivative of $\mathrm{div}_h v$ or $g$.

## Main declarations

* `PDE.sq_diagnosticVertVel_le_sub_mul_setIntegral`,
  `PDE.sq_diagnosticVertVel_le_width_mul_setIntegral`: pointwise vertical Cauchy–Schwarz
  and uniform $L^\infty_z$ bounds on `TauCeti.PDE.diagnosticVertVel` over $[a, b]$.
* `PDE.setIntegral_sq_diagnosticVertVel_le_half_sq_mul`: sharp $\frac{1}{2}(b - a)^2$
  vertical $L^2_z$ bound on `TauCeti.PDE.diagnosticVertVel` over $[a, b]$.
* `PDE.setIntegral_sq_diagnosticVertVel_linear`,
  `PDE.setIntegral_sq_diagnosticVertVel_linear_pos`: exact evaluation
  $(\dim_{\mathbb{R}} E_h)^2 (b - a)^3 / 3$ and strict positivity of the vertical $L^2_z$ energy of
  `TauCeti.PDE.diagnosticVertVel` for the linear horizontal dilation field $v(y, z) = y$.
* `PDE.pow_four_abs_vertConvectiveForm_le`: general-dimension anisotropic $L^4_h L^2_z$
  trilinear bound on $|\mathcal{B}_z(v, f, g)|^4$ over $\Omega_h \times [a, b]$.
* `PDE.horizDivL2Norm`, `PDE.horizDivGradL2Norm`, `PDE.vertDerivL2Norm`,
  `PDE.fieldL2Norm`, `PDE.horizFDerivL2Norm`: slab $L^2(E_h \times [a, b])$ energy
  norms $D_0, D_1, Z, G_0, G_1$ entering the planar-horizontal Cao–Titi–Kukavica–Ziane bounds.
* `PDE.abs_vertConvectiveForm_le_two_mul_sqrt_gns`,
  `PDE.abs_vertConvectiveForm_le_two_mul_sqrt_gns_of_contDiff`: Cao–Titi–Kukavica–Ziane
  multiplicative trilinear bound
  $|\mathcal{B}_z(v, f, g)| \le 2\sqrt{G_{\mu_h}(b - a)}\,\sqrt{D_0 D_1}\,Z\,\sqrt{G_0 G_1}$ when
  $\dim_{\mathbb{R}} E_h = 2$, under minimal slicewise horizontal differentiability and under smooth
  ($C^2$ / $C^1$) regularity.
* `PDE.abs_vertConvectiveForm_le_eps_add`,
  `PDE.abs_vertConvectiveForm_le_eps_add_of_contDiff`: dissipative Young
  $\varepsilon$-absorption bound
  $|\mathcal{B}_z(v, f, g)| \le \varepsilon (D_1^2 + G_1^2) +
  \frac{G_{\mu_h}(b - a)}{2\varepsilon}\,D_0 G_0 Z^2$ for every $\varepsilon > 0$.
* `PDE.exists_contDiff_compactSupport_vertConvectiveForm_pos`,
  `PDE.exists_planar_contDiff_compactSupport_vertConvectiveForm_pos`: smooth compactly
  supported active non-vacuity witnesses with strictly positive $|\mathcal{B}_z(v, f, g)| > 0$.
-/

@[expose] public section

noncomputable section

namespace PDE

open TauCeti.PDE
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Interval Topology

/-! ### Part (a): Pointwise $L^\infty_z$ and sharp $L^2_z$ bounds on $W_a[v]$ -/

section DiagnosticBounds

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]

private lemma setIntegral_sub_left_Icc {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b, (z - a) = (b - a) ^ 2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let P : ℝ → ℝ := fun z ↦ (z - a) ^ 2 / 2
  have hP : ∀ z ∈ uIcc a b, HasDerivAt P (z - a) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2 / 2)
        (2 * (z - a) ^ (2 - 1) * 1 / 2) z :=
      (((hasDerivAt_id z).sub_const a).pow 2).div_const 2
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  dsimp [P]
  ring

private lemma continuousOn_diagnosticVertVel {a b : ℝ} (hab : a ≤ b) {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hd : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b)) :
    ContinuousOn (fun z ↦ diagnosticVertVel a v x z) (Icc a b) := by
  have hint_ab : IntegrableOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) [[a, b]] volume :=
    uIcc_of_le hab ▸ hd.integrableOn_Icc
  have hprim : ContinuousOn (fun z ↦ ∫ ζ in a..z, pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b) :=
    (intervalIntegral.continuousOn_primitive_interval hint_ab).mono (by rw [uIcc_of_le hab])
  exact (continuousOn_neg.comp hprim (mapsTo_univ _ _)).congr
    fun z _ ↦ diagnosticVertVel_def a v x z

/-- Pointwise depth-weighted Cauchy–Schwarz bound on the diagnostic vertical velocity: if
$\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $[a, b]$, then for every
$z \in [a, b]$,
\[
  \bigl\lvert W_a[v](x, z) \bigr\rvert^2
  \le (z - a) \int_{[a, b]} \bigl\lvert \mathrm{div}_h(v(\cdot, \zeta))(x) \bigr\rvert^2\,d\zeta.
\] -/
theorem sq_diagnosticVertVel_le_sub_mul_setIntegral {a b : ℝ} {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hd : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b))
    {z : ℝ} (hz : z ∈ Icc a b) :
    diagnosticVertVel a v x z ^ 2 ≤
      (z - a) * ∫ ζ in Icc a b, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 := by
  have haz_sub : Icc a z ⊆ Icc a b := Icc_subset_Icc_right hz.2
  have hd_az : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a z) := hd.mono haz_sub
  have hm_const : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc a z)) :=
    continuousOn_const.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
      Subset.rfl 2
  have hm_d : MemLp (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) 2 (volume.restrict (Icc a z)) :=
    hd_az.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hm_const hm_d
  simp only [one_mul, one_pow, setIntegral_const, Real.volume_real_Icc_of_le hz.1,
    smul_eq_mul, mul_one] at hCS
  have hW : diagnosticVertVel a v x z ^ 2 =
      (∫ ζ in Icc a z, pointwiseDiv (fun y ↦ v y ζ) x) ^ 2 := by
    rw [diagnosticVertVel_def, neg_sq, intervalIntegral.integral_of_le hz.1,
      ← integral_Icc_eq_integral_Ioc]
  have hmono : ∫ ζ in Icc a z, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 ≤
      ∫ ζ in Icc a b, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 :=
    setIntegral_mono_set ((hd.pow 2).integrableOn_Icc)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall haz_sub)
  have hza : 0 ≤ z - a := sub_nonneg.mpr hz.1
  calc diagnosticVertVel a v x z ^ 2
      = (∫ ζ in Icc a z, pointwiseDiv (fun y ↦ v y ζ) x) ^ 2 := hW
    _ ≤ (z - a) * ∫ ζ in Icc a z, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 := hCS
    _ ≤ (z - a) * ∫ ζ in Icc a b, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 := by gcongr

/-- Uniform vertical $L^\infty_z$ bound on the diagnostic vertical velocity: if
$\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ is continuous on $[a, b]$, then for every
$z \in [a, b]$,
\[
  \bigl\lvert W_a[v](x, z) \bigr\rvert^2
  \le (b - a) \int_{[a, b]} \bigl\lvert \mathrm{div}_h(v(\cdot, \zeta))(x) \bigr\rvert^2\,d\zeta.
\] -/
theorem sq_diagnosticVertVel_le_width_mul_setIntegral {a b : ℝ} {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hd : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b))
    {z : ℝ} (hz : z ∈ Icc a b) :
    diagnosticVertVel a v x z ^ 2 ≤
      (b - a) * ∫ ζ in Icc a b, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 := by
  have hint_nn : 0 ≤ ∫ ζ in Icc a b, pointwiseDiv (fun y ↦ v y ζ) x ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hzb : z - a ≤ b - a := sub_le_sub_right hz.2 a
  exact (sq_diagnosticVertVel_le_sub_mul_setIntegral hd hz).trans
    (mul_le_mul_of_nonneg_right hzb hint_nn)

/-- Sharp $\frac{1}{2}(b - a)^2$ vertical $L^2([a, b])$ bound on the diagnostic vertical velocity:
for $a \le b$ and $\zeta \mapsto \mathrm{div}_h(v(\cdot, \zeta))(x)$ continuous on $[a, b]$,
\[
  \int_{[a, b]} \bigl\lvert W_a[v](x, z) \bigr\rvert^2\,dz
  \le \frac{(b - a)^2}{2}
    \int_{[a, b]} \bigl\lvert \mathrm{div}_h(v(\cdot, z))(x) \bigr\rvert^2\,dz.
\] -/
theorem setIntegral_sq_diagnosticVertVel_le_half_sq_mul {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {x : Eₕ}
    (hd : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b)) :
    ∫ z in Icc a b, diagnosticVertVel a v x z ^ 2 ≤
      (b - a) ^ 2 / 2 * ∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2 := by
  let D : ℝ := ∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2
  have hW_cont : ContinuousOn (fun z ↦ diagnosticVertVel a v x z) (Icc a b) :=
    continuousOn_diagnosticVertVel hab hd
  have hmono : ∫ z in Icc a b, diagnosticVertVel a v x z ^ 2 ≤
      ∫ z in Icc a b, (z - a) * D :=
    setIntegral_mono_on ((hW_cont.pow 2).integrableOn_Icc)
      (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).integrableOn_Icc)
      measurableSet_Icc fun z hz ↦ sq_diagnosticVertVel_le_sub_mul_setIntegral hd hz
  calc ∫ z in Icc a b, diagnosticVertVel a v x z ^ 2
      ≤ ∫ z in Icc a b, (z - a) * D := hmono
    _ = (∫ z in Icc a b, (z - a)) * D := integral_mul_const D _
    _ = (b - a) ^ 2 / 2 * D := by rw [setIntegral_sub_left_Icc hab]

section LinearField

variable [FiniteDimensional ℝ Eₕ]

/-- Exact vertical $L^2([a, b])$ energy of the diagnostic vertical velocity for the linear
horizontal dilation field $v(y, z) = y$ when $a \le b$:
\[
  \int_{[a, b]} \bigl\lvert W_a[v](x, z) \bigr\rvert^2\,dz
  = \bigl(\dim_{\mathbb{R}} E_h\bigr)^2\,\frac{(b - a)^3}{3}.
\] -/
theorem setIntegral_sq_diagnosticVertVel_linear {a b : ℝ} (hab : a ≤ b) (x : Eₕ) :
    ∫ z in Icc a b, diagnosticVertVel a (fun y _ ↦ y) x z ^ 2 =
      (Module.finrank ℝ Eₕ : ℝ) ^ 2 * (b - a) ^ 3 / 3 := by
  have hdiv : pointwiseDiv (fun y : Eₕ ↦ y) x = (Module.finrank ℝ Eₕ : ℝ) := by
    rw [pointwiseDiv_apply, fderiv_fun_id, ContinuousLinearMap.coe_id, LinearMap.trace_id]
  have hW : ∀ z : ℝ, diagnosticVertVel a (fun y _ ↦ y) x z =
      -(Module.finrank ℝ Eₕ : ℝ) * (z - a) := fun z ↦ by
    rw [diagnosticVertVel_def, hdiv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpt : ∀ z : ℝ, diagnosticVertVel a (fun y _ ↦ y) x z ^ 2 =
      (Module.finrank ℝ Eₕ : ℝ) ^ 2 * (z - a) ^ 2 := fun z ↦ by
    rw [hW z]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let P : ℝ → ℝ := fun z ↦ (z - a) ^ 3 / 3
  have hP : ∀ z ∈ uIcc a b, HasDerivAt P ((z - a) ^ 2) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 3 / 3)
        (3 * (z - a) ^ (3 - 1) * 1 / 3) z :=
      (((hasDerivAt_id z).sub_const a).pow 3).div_const 3
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  dsimp [P]
  ring

/-- Strict positivity of the vertical $L^2([a, b])$ energy of `diagnosticVertVel` for the linear
horizontal field $v(y, z) = y$ whenever $a < b$ and $\dim_{\mathbb{R}} E_h \ge 1$ (`Nontrivial Eₕ`).
-/
theorem setIntegral_sq_diagnosticVertVel_linear_pos [Nontrivial Eₕ]
    {a b : ℝ} (hab : a < b) (x : Eₕ) :
    0 < ∫ z in Icc a b, diagnosticVertVel a (fun y _ ↦ y) x z ^ 2 := by
  rw [setIntegral_sq_diagnosticVertVel_linear hab.le x]
  have hdim : (0 : ℝ) < (Module.finrank ℝ Eₕ : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := Eₕ))
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

end LinearField

end DiagnosticBounds

/-! ### Part (b): General-dimension anisotropic $L^4_h L^2_z$ trilinear bound -/

section AnisotropicTrilinear

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma sq_setIntegral_diagnosticVertVel_inner_le {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F} {x : Eₕ}
    (hd : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b))
    (hfz : ContinuousOn (fun z ↦ deriv (f x) z) (Icc a b))
    (hg : ContinuousOn (g x) (Icc a b)) :
    (∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ) ^ 2 ≤
      (b - a) * (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) *
        (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) * ∫ z in Icc a b, ‖g x z‖ ^ 2 := by
  let U2 : ℝ := ∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2
  let Y2 : ℝ := ∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2
  let V2 : ℝ := ∫ z in Icc a b, ‖g x z‖ ^ 2
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hU2_nn : 0 ≤ U2 := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hW_cont : ContinuousOn (fun z ↦ diagnosticVertVel a v x z) (Icc a b) :=
    continuousOn_diagnosticVertVel hab hd
  have hW_le : ∀ z ∈ Icc a b, |diagnosticVertVel a v x z| ≤ Real.sqrt ((b - a) * U2) := by
    intro z hz
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_diagnosticVertVel_le_width_mul_setIntegral hd hz)
  have hpt_le : ∀ z ∈ Icc a b,
      |diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ| ≤
        Real.sqrt ((b - a) * U2) * (‖deriv (f x) z‖ * ‖g x z‖) := by
    intro z hz
    rw [abs_mul]
    exact mul_le_mul (hW_le z hz) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have hint_lhs : IntegrableOn
      (fun z ↦ |diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ|) (Icc a b) :=
    ((hW_cont.mul (hfz.inner hg)).abs).integrableOn_Icc
  have hint_fg : IntegrableOn (fun z ↦ ‖deriv (f x) z‖ * ‖g x z‖) (Icc a b) :=
    (hfz.norm.mul hg.norm).integrableOn_Icc
  have habs_int : |∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ| ≤
      Real.sqrt ((b - a) * U2) * ∫ z in Icc a b, ‖deriv (f x) z‖ * ‖g x z‖ := by
    calc |∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ|
        ≤ ∫ z in Icc a b, |diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z in Icc a b, Real.sqrt ((b - a) * U2) * (‖deriv (f x) z‖ * ‖g x z‖) :=
          setIntegral_mono_on hint_lhs (hint_fg.const_mul _) measurableSet_Icc hpt_le
      _ = Real.sqrt ((b - a) * U2) * ∫ z in Icc a b, ‖deriv (f x) z‖ * ‖g x z‖ :=
          integral_const_mul _ _
  have hCS_fg : (∫ z in Icc a b, ‖deriv (f x) z‖ * ‖g x z‖) ^ 2 ≤ Y2 * V2 :=
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (hfz.norm.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2)
      (hg.norm.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2)
  calc (∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ) ^ 2
      = |∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (Real.sqrt ((b - a) * U2) * ∫ z in Icc a b, ‖deriv (f x) z‖ * ‖g x z‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    _ = ((b - a) * U2) * (∫ z in Icc a b, ‖deriv (f x) z‖ * ‖g x z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hba_nn hU2_nn)]
    _ ≤ ((b - a) * U2) * (Y2 * V2) := by gcongr
    _ = (b - a) * U2 * Y2 * V2 := by ring

/-- General-dimension anisotropic $L^4_h L^2_z$ trilinear bound on the vertical hydrostatic
convective form $\mathcal{B}_z(v, f, g)$: on a finite-dimensional real inner product space $E_h$
with Borel $\sigma$-algebra and additive Haar measure $\mu_h$, for $\Omega_h \subseteq E_h$,
$a \le b$, and jointly continuous $\mathrm{div}_h(v(\cdot, z))(x)$, $\partial_z(f(x, \cdot))(z)$,
and $g(x, z)$ vanishing horizontally outside a compact set $K \subseteq \Omega_h$ for
$z \in [a, b]$,
\begin{align*}
  \bigl\lvert \mathcal{B}_z(v, f, g) \bigr\rvert^4
  &\le (b - a)^2\,
    \Bigl(\int_{\Omega_h} \Bigl(\int_{[a, b]}
      \lvert\mathrm{div}_h(v(\cdot, z))(x)\rvert^2\,dz\Bigr)^2\,d\mu_h(x)\Bigr) \\
  &\quad \times
    \Bigl(\int_{\Omega_h} \Bigl(\int_{[a, b]}
      \|\partial_z(f(x, \cdot))(z)\|^2\,dz\Bigr)\,d\mu_h(x)\Bigr)^2
    \Bigl(\int_{\Omega_h} \Bigl(\int_{[a, b]} \|g(x, z)\|^2\,dz\Bigr)^2\,d\mu_h(x)\Bigr).
\end{align*} -/
theorem pow_four_abs_vertConvectiveForm_le
    [FiniteDimensional ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]
    (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
    {Ωₕ : Set Eₕ} {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hd_cont : Continuous (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1))
    (hfz_cont : Continuous (fun p : Eₕ × ℝ ↦ deriv (f p.1) p.2))
    (hg_cont : Continuous g.uncurry)
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧ K ⊆ Ωₕ ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0) :
    |vertConvectiveForm μₕ Ωₕ a b v f g| ^ 4 ≤
      (b - a) ^ 2 *
        (∫ x in Ωₕ, (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) ^ 2 ∂μₕ) *
        (∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ) ^ 2 *
        ∫ x in Ωₕ, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ := by
  obtain ⟨K, hK, _, hKsupp⟩ := hsupp
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  let U2 : Eₕ → ℝ := fun x ↦ ∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2
  let Y2 : Eₕ → ℝ := fun x ↦ ∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2
  let V2 : Eₕ → ℝ := fun x ↦ ∫ z in Icc a b, ‖g x z‖ ^ 2
  let U : Eₕ → ℝ := fun x ↦ Real.sqrt (U2 x)
  let Y : Eₕ → ℝ := fun x ↦ Real.sqrt (Y2 x)
  let V : Eₕ → ℝ := fun x ↦ Real.sqrt (V2 x)
  have hU2_cont : Continuous U2 := by
    refine continuous_parametric_integral_of_continuous
      (f := fun x z ↦ pointwiseDiv (fun y ↦ v y z) x ^ 2) ?_ isCompact_Icc
    exact hd_cont.pow 2
  have hY2_cont : Continuous Y2 := by
    refine continuous_parametric_integral_of_continuous
      (f := fun x z ↦ ‖deriv (f x) z‖ ^ 2) ?_ isCompact_Icc
    exact hfz_cont.norm.pow 2
  have hV2_cont : Continuous V2 := by
    refine continuous_parametric_integral_of_continuous
      (f := fun x z ↦ ‖g x z‖ ^ 2) ?_ isCompact_Icc
    exact hg_cont.norm.pow 2
  have hU2_zero : ∀ x ∉ K, U2 x = 0 := fun x hxK ↦
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [(hKsupp x hxK z hz).1]
      simp
  have hY2_zero : ∀ x ∉ K, Y2 x = 0 := fun x hxK ↦
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [(hKsupp x hxK z hz).2.1]
      simp
  have hV2_zero : ∀ x ∉ K, V2 x = 0 := fun x hxK ↦
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [(hKsupp x hxK z hz).2.2]
      simp
  have hU2_supp : HasCompactSupport U2 :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxK ↦ hx (hU2_zero x hxK)
  have hY2_supp : HasCompactSupport Y2 :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxK ↦ hx (hY2_zero x hxK)
  have hV2_supp : HasCompactSupport V2 :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxK ↦ hx (hV2_zero x hxK)
  have hU_cont : Continuous U := hU2_cont.sqrt
  have hY_cont : Continuous Y := hY2_cont.sqrt
  have hV_cont : Continuous V := hV2_cont.sqrt
  have hY_supp : HasCompactSupport Y := hY2_supp.comp_left (g := Real.sqrt) Real.sqrt_zero
  have hUV_supp : HasCompactSupport (fun x ↦ U x * V x) :=
    (hU2_supp.comp_left (g := Real.sqrt) Real.sqrt_zero).mul_right
  let Φ : Eₕ → ℝ := fun x ↦
    ∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ
  have hΦ_abs_le : ∀ x, |Φ x| ≤ Real.sqrt (b - a) * (Y x * (U x * V x)) := by
    intro x
    have hdx : ContinuousOn (fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x) (Icc a b) :=
      (hd_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hfzx : ContinuousOn (fun z ↦ deriv (f x) z) (Icc a b) :=
      (hfz_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hgx : ContinuousOn (g x) (Icc a b) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hsq := sq_setIntegral_diagnosticVertVel_inner_le (v := v) (f := f) (g := g) (x := x)
      hab hdx hfzx hgx
    have hU2_nn : 0 ≤ U2 x := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hY2_nn : 0 ≤ Y2 x := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hV2_nn : 0 ≤ V2 x := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hrhs_sq : (Real.sqrt (b - a) * (Y x * (U x * V x))) ^ 2 =
        (b - a) * U2 x * Y2 x * V2 x := by
      dsimp [U, Y, V]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hba_nn, Real.sq_sqrt hY2_nn,
        Real.sq_sqrt hU2_nn, Real.sq_sqrt hV2_nn]
      ring
    have habs_sq : |Φ x| ^ 2 ≤ (Real.sqrt (b - a) * (Y x * (U x * V x))) ^ 2 := by
      rw [sq_abs]
      exact hsq.trans_eq hrhs_sq.symm
    exact le_of_sq_le_sq habs_sq (by positivity)
  have hB_eq : vertConvectiveForm μₕ Ωₕ a b v f g = ∫ x in Ωₕ, Φ x ∂μₕ :=
    vertConvectiveForm_def μₕ Ωₕ a b v f g
  have hint_rhs : Integrable (fun x ↦ Real.sqrt (b - a) * (Y x * (U x * V x))) μₕ :=
    ((hY_cont.mul (hU_cont.mul hV_cont)).integrable_of_hasCompactSupport
      hY_supp.mul_right).const_mul _
  have hB_abs_le : |vertConvectiveForm μₕ Ωₕ a b v f g| ≤
      Real.sqrt (b - a) * ∫ x in Ωₕ, Y x * (U x * V x) ∂μₕ := by
    rw [hB_eq]
    calc |∫ x in Ωₕ, Φ x ∂μₕ|
        ≤ ∫ x in Ωₕ, |Φ x| ∂μₕ := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ωₕ, Real.sqrt (b - a) * (Y x * (U x * V x)) ∂μₕ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            hint_rhs.integrableOn (Eventually.of_forall hΦ_abs_le)
      _ = Real.sqrt (b - a) * ∫ x in Ωₕ, Y x * (U x * V x) ∂μₕ := integral_const_mul _ _
  have hmY : MemLp Y 2 (μₕ.restrict Ωₕ) :=
    (hY_cont.memLp_of_hasCompactSupport (μ := μₕ) hY_supp).restrict Ωₕ
  have hmUV : MemLp (fun x ↦ U x * V x) 2 (μₕ.restrict Ωₕ) :=
    ((hU_cont.mul hV_cont).memLp_of_hasCompactSupport (μ := μₕ) hUV_supp).restrict Ωₕ
  have hmU2 : MemLp U2 2 (μₕ.restrict Ωₕ) :=
    (hU2_cont.memLp_of_hasCompactSupport (μ := μₕ) hU2_supp).restrict Ωₕ
  have hmV2 : MemLp V2 2 (μₕ.restrict Ωₕ) :=
    (hV2_cont.memLp_of_hasCompactSupport (μ := μₕ) hV2_supp).restrict Ωₕ
  have hCS1 : (∫ x in Ωₕ, Y x * (U x * V x) ∂μₕ) ^ 2 ≤
      (∫ x in Ωₕ, Y2 x ∂μₕ) * ∫ x in Ωₕ, U2 x * V2 x ∂μₕ := by
    have h1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmY hmUV
    have hYsq : ∀ x, Y x ^ 2 = Y2 x := fun x ↦
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    have hUVsq : ∀ x, (U x * V x) ^ 2 = U2 x * V2 x := fun x ↦ by
      rw [mul_pow,
        Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    simpa only [hYsq, hUVsq] using h1
  have hCS2 : (∫ x in Ωₕ, U2 x * V2 x ∂μₕ) ^ 2 ≤
      (∫ x in Ωₕ, U2 x ^ 2 ∂μₕ) * ∫ x in Ωₕ, V2 x ^ 2 ∂μₕ :=
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmU2 hmV2
  have hB2_le : |vertConvectiveForm μₕ Ωₕ a b v f g| ^ 2 ≤
      (b - a) * (∫ x in Ωₕ, Y2 x ∂μₕ) * ∫ x in Ωₕ, U2 x * V2 x ∂μₕ := by
    calc |vertConvectiveForm μₕ Ωₕ a b v f g| ^ 2
        ≤ (Real.sqrt (b - a) * ∫ x in Ωₕ, Y x * (U x * V x) ∂μₕ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hB_abs_le 2
      _ = (b - a) * (∫ x in Ωₕ, Y x * (U x * V x) ∂μₕ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hba_nn]
      _ ≤ (b - a) * ((∫ x in Ωₕ, Y2 x ∂μₕ) * ∫ x in Ωₕ, U2 x * V2 x ∂μₕ) := by gcongr
      _ = (b - a) * (∫ x in Ωₕ, Y2 x ∂μₕ) * ∫ x in Ωₕ, U2 x * V2 x ∂μₕ := by ring
  have hY2_int_nn : 0 ≤ ∫ x in Ωₕ, Y2 x ∂μₕ :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  calc |vertConvectiveForm μₕ Ωₕ a b v f g| ^ 4
      = (|vertConvectiveForm μₕ Ωₕ a b v f g| ^ 2) ^ 2 := by ring
    _ ≤ ((b - a) * (∫ x in Ωₕ, Y2 x ∂μₕ) * ∫ x in Ωₕ, U2 x * V2 x ∂μₕ) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hB2_le 2
    _ = (b - a) ^ 2 * (∫ x in Ωₕ, Y2 x ∂μₕ) ^ 2 * (∫ x in Ωₕ, U2 x * V2 x ∂μₕ) ^ 2 := by ring
    _ ≤ (b - a) ^ 2 * (∫ x in Ωₕ, Y2 x ∂μₕ) ^ 2 *
          ((∫ x in Ωₕ, U2 x ^ 2 ∂μₕ) * ∫ x in Ωₕ, V2 x ^ 2 ∂μₕ) := by gcongr
    _ = (b - a) ^ 2 * (∫ x in Ωₕ, U2 x ^ 2 ∂μₕ) *
          (∫ x in Ωₕ, Y2 x ∂μₕ) ^ 2 * ∫ x in Ωₕ, V2 x ^ 2 ∂μₕ := by ring

end AnisotropicTrilinear

/-! ### Slab $L^2(E_h \times [a, b])$ energy norms $D_0, D_1, Z, G_0, G_1$ -/

section SlabNorms

/-- Slab $L^2(E_h \times [a, b])$ norm
$D_0 = \bigl(\int_{E_h}\int_{[a, b]} \lvert\mathrm{div}_h(v(\cdot, z))(x)\rvert^2\,dz\,
d\mu_h(x)\bigr)^{1/2}$ of the horizontal divergence of $v$. -/
def horizDivL2Norm {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [MeasurableSpace Eₕ] (μₕ : Measure Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) : ℝ :=
  Real.sqrt (∫ x, (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) ∂μₕ)

/-- Evaluation formula for `horizDivL2Norm`. -/
@[simp, grind =]
theorem horizDivL2Norm_apply {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [MeasurableSpace Eₕ] (μₕ : Measure Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) :
    horizDivL2Norm μₕ a b v =
      Real.sqrt (∫ x, (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) ∂μₕ) := rfl

/-- Slab $L^2(E_h \times [a, b])$ norm
$D_1 = \bigl(\int_{E_h}\int_{[a, b]} \|\nabla_h(\mathrm{div}_h(v(\cdot, z)))(x)\|^2\,dz\,
d\mu_h(x)\bigr)^{1/2}$ of the horizontal gradient of $\mathrm{div}_h v$. -/
def horizDivGradL2Norm {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [CompleteSpace Eₕ] [MeasurableSpace Eₕ] (μₕ : Measure Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) : ℝ :=
  Real.sqrt (∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ)

/-- Evaluation formula for `horizDivGradL2Norm`. -/
@[simp, grind =]
theorem horizDivGradL2Norm_apply {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [CompleteSpace Eₕ] [MeasurableSpace Eₕ] (μₕ : Measure Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) :
    horizDivGradL2Norm μₕ a b v =
      Real.sqrt (∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ) :=
  rfl

/-- Slab $L^2(E_h \times [a, b])$ norm
$Z = \bigl(\int_{E_h}\int_{[a, b]} \|\partial_z(f(x, \cdot))(z)\|^2\,dz\,d\mu_h(x)\bigr)^{1/2}$ of
the vertical derivative $\partial_z f$. -/
def vertDerivL2Norm {Eₕ F : Type*} [MeasurableSpace Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μₕ : Measure Eₕ) (a b : ℝ) (f : Eₕ → ℝ → F) : ℝ :=
  Real.sqrt (∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ)

/-- Evaluation formula for `vertDerivL2Norm`. -/
@[simp, grind =]
theorem vertDerivL2Norm_apply {Eₕ F : Type*} [MeasurableSpace Eₕ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μₕ : Measure Eₕ) (a b : ℝ) (f : Eₕ → ℝ → F) :
    vertDerivL2Norm μₕ a b f =
      Real.sqrt (∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ) := rfl

/-- Slab $L^2(E_h \times [a, b])$ norm
$G_0 = \bigl(\int_{E_h}\int_{[a, b]} \|g(x, z)\|^2\,dz\,d\mu_h(x)\bigr)^{1/2}$ of a field
$g : E_h \to \mathbb{R} \to F$. -/
def fieldL2Norm {Eₕ F : Type*} [MeasurableSpace Eₕ] [NormedAddCommGroup F]
    (μₕ : Measure Eₕ) (a b : ℝ) (g : Eₕ → ℝ → F) : ℝ :=
  Real.sqrt (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ)

/-- Evaluation formula for `fieldL2Norm`. -/
@[simp, grind =]
theorem fieldL2Norm_apply {Eₕ F : Type*} [MeasurableSpace Eₕ] [NormedAddCommGroup F]
    (μₕ : Measure Eₕ) (a b : ℝ) (g : Eₕ → ℝ → F) :
    fieldL2Norm μₕ a b g =
      Real.sqrt (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ) := rfl

/-- Slab $L^2(E_h \times [a, b])$ norm
$G_1 = \bigl(\int_{E_h}\int_{[a, b]} \|D_h(g(\cdot, z))(x)\|^2\,dz\,d\mu_h(x)\bigr)^{1/2}$ of the
horizontal Fréchet derivative $D_h g$. -/
def horizFDerivL2Norm {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
    [MeasurableSpace Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μₕ : Measure Eₕ) (a b : ℝ) (g : Eₕ → ℝ → F) : ℝ :=
  Real.sqrt (∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ)

/-- Evaluation formula for `horizFDerivL2Norm`. -/
@[simp, grind =]
theorem horizFDerivL2Norm_apply {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
    [MeasurableSpace Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μₕ : Measure Eₕ) (a b : ℝ) (g : Eₕ → ℝ → F) :
    horizFDerivL2Norm μₕ a b g =
      Real.sqrt (∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ) := rfl

end SlabNorms

/-! ### Part (c): Planar-horizontal Cao–Titi–Kukavica–Ziane bound & dissipative absorption -/

section SmoothUnliftedHelpers

private lemma contDiff_one_pointwiseDiv_uncurry {Eₕ : Type*}
    [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
    {v : Eₕ → ℝ → Eₕ} (hv : ContDiff ℝ 2 v.uncurry) :
    ContDiff ℝ 1 (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1) := by
  have h1 : ContDiff ℝ 1 (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ v y p.2) p.1) := by
    have h := (hv.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 1)
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h
  have h2 : ContDiff ℝ 1
      (fun p : Eₕ × ℝ ↦ TauCeti.traceCLM ℝ Eₕ (fderiv ℝ (fun y ↦ v y p.2) p.1)) :=
    (TauCeti.traceCLM ℝ Eₕ).contDiff.comp h1
  simpa only [TauCeti.traceCLM_apply, pointwiseDiv_apply] using h2

private lemma continuous_fderiv_horiz_of_contDiff_one {Eₕ G : Type*}
    [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Eₕ → ℝ → G} (hg : ContDiff ℝ 1 g.uncurry) :
    (∀ z, Differentiable ℝ (fun x ↦ g x z)) ∧
      Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1) :=
  ⟨fun _ ↦ (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero,
    continuous_fderiv_horiz hg⟩

end SmoothUnliftedHelpers

section PlanarTrilinearAndAbsorption

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Cao–Titi–Kukavica–Ziane planar-horizontal multiplicative trilinear bound on the vertical
hydrostatic convective form $\mathcal{B}_z(v, f, g)$ when $\dim_{\mathbb{R}} E_h = 2$:
\[
  \bigl\lvert \mathcal{B}_z(v, f, g) \bigr\rvert
  \le 2\,\sqrt{G_{\mu_h}(b - a)}\,\sqrt{D_0\,D_1}\,Z\,\sqrt{G_0\,G_1},
\]
where $G_{\mu_h}$ is `lintegralPowLePowLIntegralFDerivConst μₕ 2` and $D_0, D_1, Z, G_0, G_1$ are
the slab $L^2(E_h \times [a, b])$ energy norms `horizDivL2Norm`, `horizDivGradL2Norm`,
`vertDerivL2Norm`, `fieldL2Norm`, and `horizFDerivL2Norm`. -/
theorem abs_vertConvectiveForm_le_two_mul_sqrt_gns
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hd_cont : Continuous (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1))
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ pointwiseDiv (fun y ↦ v y z) x))
    (hd_grad_cont : Continuous (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1))
    (hfz_cont : Continuous (fun p : Eₕ × ℝ ↦ deriv (f p.1) p.2))
    (hg_cont : Continuous g.uncurry)
    (hg_diff : ∀ z, Differentiable ℝ (fun x ↦ g x z))
    (hg_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0) :
    |vertConvectiveForm μₕ univ a b v f g| ≤
      2 * Real.sqrt ((lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a)) *
        Real.sqrt (horizDivL2Norm μₕ a b v * horizDivGradL2Norm μₕ a b v) *
        vertDerivL2Norm μₕ a b f *
        Real.sqrt (fieldL2Norm μₕ a b g * horizFDerivL2Norm μₕ a b g) := by
  obtain ⟨K, hK, hKsupp⟩ := hsupp
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ)
  have hG_nn : 0 ≤ G := NNReal.coe_nonneg _
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  let d : Eₕ → ℝ → ℝ := fun x z ↦ pointwiseDiv (fun y ↦ v y z) x
  have hd_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ d x p.2) p.1) := by
    simpa only [Function.comp_def, toDual_gradient, d] using
      (toDual ℝ Eₕ).continuous.comp hd_grad_cont
  have hd_uncurry_cont : Continuous d.uncurry := hd_cont
  have hd_lady := integral_sq_setIntegral_sq_le_gradient μₕ hab hE hd_uncurry_cont hd_diff
    hd_fderiv_cont ⟨K, hK, fun x hxK z hz ↦ (hKsupp x hxK z hz).1⟩
  have hg_lady := integral_sq_setIntegral_norm_sq_le μₕ hab hE hg_cont hg_diff hg_fderiv_cont
    ⟨K, hK, fun x hxK z hz ↦ (hKsupp x hxK z hz).2.2⟩
  have hpow4 := pow_four_abs_vertConvectiveForm_le μₕ (Ωₕ := univ) hab hd_cont hfz_cont hg_cont
    ⟨K, hK, subset_univ K, hKsupp⟩
  simp only [Measure.restrict_univ] at hpow4
  let I_d0 : ℝ := ∫ x, (∫ z in Icc a b, d x z ^ 2) ∂μₕ
  let I_d1 : ℝ := ∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ d y z) x‖ ^ 2) ∂μₕ
  let I_z : ℝ := ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ
  let I_g0 : ℝ := ∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ
  let I_g1 : ℝ := ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ
  have hI_d0 : 0 ≤ I_d0 := integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ sq_nonneg _
  have hI_d1 : 0 ≤ I_d1 := integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ sq_nonneg _
  have hI_z : 0 ≤ I_z := integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ sq_nonneg _
  have hI_g0 : 0 ≤ I_g0 := integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ sq_nonneg _
  have hI_g1 : 0 ≤ I_g1 := integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ sq_nonneg _
  have hU4_nn : 0 ≤ ∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hD0_sq : horizDivL2Norm μₕ a b v ^ 2 = I_d0 := Real.sq_sqrt hI_d0
  have hD1_sq : horizDivGradL2Norm μₕ a b v ^ 2 = I_d1 := Real.sq_sqrt hI_d1
  have hZ_sq : vertDerivL2Norm μₕ a b f ^ 2 = I_z := Real.sq_sqrt hI_z
  have hG0_sq : fieldL2Norm μₕ a b g ^ 2 = I_g0 := Real.sq_sqrt hI_g0
  have hG1_sq : horizFDerivL2Norm μₕ a b g ^ 2 = I_g1 := Real.sq_sqrt hI_g1
  have hD0_nn : 0 ≤ horizDivL2Norm μₕ a b v := Real.sqrt_nonneg _
  have hD1_nn : 0 ≤ horizDivGradL2Norm μₕ a b v := Real.sqrt_nonneg _
  have hZ_nn : 0 ≤ vertDerivL2Norm μₕ a b f := Real.sqrt_nonneg _
  have hG0_nn : 0 ≤ fieldL2Norm μₕ a b g := Real.sqrt_nonneg _
  have hG1_nn : 0 ≤ horizFDerivL2Norm μₕ a b g := Real.sqrt_nonneg _
  let R : ℝ := 2 * Real.sqrt (G * (b - a)) *
    Real.sqrt (horizDivL2Norm μₕ a b v * horizDivGradL2Norm μₕ a b v) *
    vertDerivL2Norm μₕ a b f *
    Real.sqrt (fieldL2Norm μₕ a b g * horizFDerivL2Norm μₕ a b g)
  have hR_nn : 0 ≤ R := by positivity
  have hR4 : R ^ 4 = 16 * G ^ 2 * (b - a) ^ 2 * I_d0 * I_d1 * I_z ^ 2 * I_g0 * I_g1 := by
    have hsq_p4 : ∀ {t : ℝ}, 0 ≤ t → Real.sqrt t ^ 4 = t ^ 2 := fun {t} ht ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht]
    dsimp only [R]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq_p4 (mul_nonneg hG_nn hba_nn),
      hsq_p4 (mul_nonneg hD0_nn hD1_nn), hsq_p4 (mul_nonneg hG0_nn hG1_nn),
      mul_pow, mul_pow, mul_pow, hD0_sq, hD1_sq, hG0_sq, hG1_sq,
      show vertDerivL2Norm μₕ a b f ^ 4 = (vertDerivL2Norm μₕ a b f ^ 2) ^ 2 by ring, hZ_sq]
    ring
  have h4_bound : |vertConvectiveForm μₕ univ a b v f g| ^ 4 ≤ R ^ 4 := by
    rw [hR4]
    calc |vertConvectiveForm μₕ univ a b v f g| ^ 4
        ≤ (b - a) ^ 2 * (∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ) *
            I_z ^ 2 * ∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ := hpow4
      _ ≤ (b - a) ^ 2 * (4 * G * I_d0 * I_d1) * I_z ^ 2 * (4 * G * I_g0 * I_g1) := by
          gcongr
      _ = 16 * G ^ 2 * (b - a) ^ 2 * I_d0 * I_d1 * I_z ^ 2 * I_g0 * I_g1 := by ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hR_nn (by norm_num : 4 ≠ 0)).mp h4_bound

/-- Dissipative Young $\varepsilon$-absorption bound on the vertical hydrostatic convective form
when $\dim_{\mathbb{R}} E_h = 2$: for every $\varepsilon > 0$,
\[
  \bigl\lvert \mathcal{B}_z(v, f, g) \bigr\rvert
  \le \varepsilon\,\bigl(D_1^2 + G_1^2\bigr)
    + \frac{G_{\mu_h}(b - a)}{2\,\varepsilon}\,D_0\,G_0\,Z^2.
\] -/
theorem abs_vertConvectiveForm_le_eps_add
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hd_cont : Continuous (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1))
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ pointwiseDiv (fun y ↦ v y z) x))
    (hd_grad_cont : Continuous (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1))
    (hfz_cont : Continuous (fun p : Eₕ × ℝ ↦ deriv (f p.1) p.2))
    (hg_cont : Continuous g.uncurry)
    (hg_diff : ∀ z, Differentiable ℝ (fun x ↦ g x z))
    (hg_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    |vertConvectiveForm μₕ univ a b v f g| ≤
      ε * ((∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ) +
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ) +
      (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a) / (2 * ε) *
        horizDivL2Norm μₕ a b v * fieldL2Norm μₕ a b g *
        ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ := by
  have hmul := abs_vertConvectiveForm_le_two_mul_sqrt_gns μₕ hE hab hd_cont hd_diff hd_grad_cont
    hfz_cont hg_cont hg_diff hg_fderiv_cont hsupp
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ)
  have hG_nn : 0 ≤ G := NNReal.coe_nonneg _
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  let D₀ := horizDivL2Norm μₕ a b v
  let D₁ := horizDivGradL2Norm μₕ a b v
  let Z := vertDerivL2Norm μₕ a b f
  let G₀ := fieldL2Norm μₕ a b g
  let G₁ := horizFDerivL2Norm μₕ a b g
  have hD₀ : 0 ≤ D₀ := Real.sqrt_nonneg _
  have hD₁ : 0 ≤ D₁ := Real.sqrt_nonneg _
  have hG₀ : 0 ≤ G₀ := Real.sqrt_nonneg _
  have hG₁ : 0 ≤ G₁ := Real.sqrt_nonneg _
  have hD₁_sq : D₁ ^ 2 =
      ∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ sq_nonneg _)
  have hG₁_sq : G₁ ^ 2 = ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ sq_nonneg _)
  have hZ_sq : Z ^ 2 = ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ sq_nonneg _)
  let X : ℝ := Real.sqrt (G * (b - a)) * Real.sqrt (D₀ * G₀) * Z
  let Y : ℝ := Real.sqrt (D₁ * G₁)
  have hrearr :
      2 * Real.sqrt (G * (b - a)) * Real.sqrt (D₀ * D₁) * Z * Real.sqrt (G₀ * G₁) = 2 * X * Y := by
    dsimp only [X, Y]
    rw [Real.sqrt_mul hD₀, Real.sqrt_mul hG₀, Real.sqrt_mul hD₀, Real.sqrt_mul hD₁]
    ring
  have hX_sq : X ^ 2 = G * (b - a) * D₀ * G₀ * Z ^ 2 := by
    dsimp only [X]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hG_nn hba_nn),
      Real.sq_sqrt (mul_nonneg hD₀ hG₀)]
    ring
  have hY_sq : Y ^ 2 = D₁ * G₁ := Real.sq_sqrt (mul_nonneg hD₁ hG₁)
  have hyoung : 2 * X * Y ≤ 2 * ε * Y ^ 2 + X ^ 2 / (2 * ε) := by
    have h2ε : 0 < 2 * ε := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ h2ε]
    nlinarith [sq_nonneg (2 * ε * Y - X)]
  have hamgm : 2 * (D₁ * G₁) ≤ D₁ ^ 2 + G₁ ^ 2 := by
    nlinarith [sq_nonneg (D₁ - G₁)]
  calc |vertConvectiveForm μₕ univ a b v f g|
      ≤ 2 * Real.sqrt (G * (b - a)) * Real.sqrt (D₀ * D₁) * Z * Real.sqrt (G₀ * G₁) := hmul
    _ = 2 * X * Y := hrearr
    _ ≤ 2 * ε * Y ^ 2 + X ^ 2 / (2 * ε) := hyoung
    _ = ε * (2 * (D₁ * G₁)) + G * (b - a) / (2 * ε) * D₀ * G₀ * Z ^ 2 := by
        rw [hY_sq, hX_sq]
        ring
    _ ≤ ε * (D₁ ^ 2 + G₁ ^ 2) + G * (b - a) / (2 * ε) * D₀ * G₀ * Z ^ 2 := by gcongr
    _ = ε * ((∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ) +
          ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ) +
        G * (b - a) / (2 * ε) * D₀ * G₀ *
          ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ := by
        rw [hD₁_sq, hG₁_sq, hZ_sq]

/-- Smooth ($C^2$ velocity, $C^1$ advected and test fields) specialization of
`abs_vertConvectiveForm_le_two_mul_sqrt_gns` when $\dim_{\mathbb{R}} E_h = 2$. -/
theorem abs_vertConvectiveForm_le_two_mul_sqrt_gns_of_contDiff
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hv : ContDiff ℝ 2 v.uncurry) (hf : ContDiff ℝ 1 f.uncurry) (hg : ContDiff ℝ 1 g.uncurry)
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0) :
    |vertConvectiveForm μₕ univ a b v f g| ≤
      2 * Real.sqrt ((lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a)) *
        Real.sqrt (horizDivL2Norm μₕ a b v * horizDivGradL2Norm μₕ a b v) *
        vertDerivL2Norm μₕ a b f *
        Real.sqrt (fieldL2Norm μₕ a b g * horizFDerivL2Norm μₕ a b g) := by
  have hd_c1 := contDiff_one_pointwiseDiv_uncurry hv
  obtain ⟨hd_diff, hd_fderiv_cont⟩ := continuous_fderiv_horiz_of_contDiff_one
    (g := fun x z ↦ pointwiseDiv (fun y ↦ v y z) x) hd_c1
  have hd_grad_cont : Continuous
      (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1) :=
    (toDual ℝ Eₕ).symm.continuous.comp hd_fderiv_cont
  obtain ⟨hg_diff, hg_fderiv_cont⟩ := continuous_fderiv_horiz_of_contDiff_one hg
  exact abs_vertConvectiveForm_le_two_mul_sqrt_gns μₕ hE hab hd_c1.continuous hd_diff
    hd_grad_cont (continuous_deriv_vert hf) hg.continuous hg_diff
    hg_fderiv_cont hsupp

/-- Smooth ($C^2$ velocity, $C^1$ advected and test fields) specialization of the dissipative Young
$\varepsilon$-absorption bound `abs_vertConvectiveForm_le_eps_add` when
$\dim_{\mathbb{R}} E_h = 2$. -/
theorem abs_vertConvectiveForm_le_eps_add_of_contDiff
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hv : ContDiff ℝ 2 v.uncurry) (hf : ContDiff ℝ 1 f.uncurry) (hg : ContDiff ℝ 1 g.uncurry)
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    |vertConvectiveForm μₕ univ a b v f g| ≤
      ε * ((∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ) +
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ) +
      (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a) / (2 * ε) *
        horizDivL2Norm μₕ a b v * fieldL2Norm μₕ a b g *
        ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ := by
  have hd_c1 := contDiff_one_pointwiseDiv_uncurry hv
  obtain ⟨hd_diff, hd_fderiv_cont⟩ := continuous_fderiv_horiz_of_contDiff_one
    (g := fun x z ↦ pointwiseDiv (fun y ↦ v y z) x) hd_c1
  have hd_grad_cont : Continuous
      (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1) :=
    (toDual ℝ Eₕ).symm.continuous.comp hd_fderiv_cont
  obtain ⟨hg_diff, hg_fderiv_cont⟩ := continuous_fderiv_horiz_of_contDiff_one hg
  exact abs_vertConvectiveForm_le_eps_add μₕ hE hab hd_c1.continuous hd_diff
    hd_grad_cont (continuous_deriv_vert hf) hg.continuous hg_diff
    hg_fderiv_cont hsupp hε

/-- Fully unfolded integral-form statement of `abs_vertConvectiveForm_le_two_mul_sqrt_gns` with
explicit `let`-bound slab $L^2(E_h \times [a, b])$ norms $D_0, D_1, Z, G_0, G_1$. -/
theorem abs_vertConvectiveForm_le_two_mul_sqrt_gns_explicit
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hd_cont : Continuous (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1))
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ pointwiseDiv (fun y ↦ v y z) x))
    (hd_grad_cont : Continuous (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1))
    (hfz_cont : Continuous (fun p : Eₕ × ℝ ↦ deriv (f p.1) p.2))
    (hg_cont : Continuous g.uncurry)
    (hg_diff : ∀ z, Differentiable ℝ (fun x ↦ g x z))
    (hg_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0) :
    let D₀ := Real.sqrt (∫ x, (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) ∂μₕ)
    let D₁ := Real.sqrt
      (∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ)
    let Z := Real.sqrt (∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ)
    let G₀ := Real.sqrt (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ)
    let G₁ := Real.sqrt (∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ)
    |vertConvectiveForm μₕ univ a b v f g| ≤
      2 * Real.sqrt ((lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a)) *
        Real.sqrt (D₀ * D₁) * Z * Real.sqrt (G₀ * G₁) := by
  simpa only [horizDivL2Norm_apply, horizDivGradL2Norm_apply, vertDerivL2Norm_apply,
    fieldL2Norm_apply, horizFDerivL2Norm_apply] using
    abs_vertConvectiveForm_le_two_mul_sqrt_gns μₕ hE hab hd_cont hd_diff hd_grad_cont hfz_cont
      hg_cont hg_diff hg_fderiv_cont hsupp

/-- Fully unfolded integral-form statement of the dissipative Young $\varepsilon$-absorption bound
`abs_vertConvectiveForm_le_eps_add` when $\dim_{\mathbb{R}} E_h = 2$. -/
theorem abs_vertConvectiveForm_le_eps_add_explicit
    (hE : Module.finrank ℝ Eₕ = 2) {a b : ℝ} (hab : a ≤ b)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hd_cont : Continuous (fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1))
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ pointwiseDiv (fun y ↦ v y z) x))
    (hd_grad_cont : Continuous (fun p : Eₕ × ℝ ↦ ∇ (fun x ↦ pointwiseDiv (fun y ↦ v y p.2) x) p.1))
    (hfz_cont : Continuous (fun p : Eₕ × ℝ ↦ deriv (f p.1) p.2))
    (hg_cont : Continuous g.uncurry)
    (hg_diff : ∀ z, Differentiable ℝ (fun x ↦ g x z))
    (hg_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧
      ∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    |vertConvectiveForm μₕ univ a b v f g| ≤
      ε * ((∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ pointwiseDiv (fun w ↦ v w z) y) x‖ ^ 2) ∂μₕ) +
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ) +
      (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * (b - a) / (2 * ε) *
        Real.sqrt (∫ x, (∫ z in Icc a b, pointwiseDiv (fun y ↦ v y z) x ^ 2) ∂μₕ) *
        Real.sqrt (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖deriv (f x) z‖ ^ 2) ∂μₕ := by
  simpa only [horizDivL2Norm_apply, fieldL2Norm_apply] using
    abs_vertConvectiveForm_le_eps_add μₕ hE hab hd_cont hd_diff hd_grad_cont hfz_cont hg_cont
      hg_diff hg_fderiv_cont hsupp hε

end PlanarTrilinearAndAbsorption

/-! ### Active non-vacuity witnesses for the hydrostatic trilinear bounds -/

section NonVacuityWitnesses

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Active smooth compactly supported non-vacuity witness on any nontrivial finite-dimensional real
inner product space $E_h$ with additive Haar measure $\mu_h$, nontrivial real inner product space
$F$, and slab $a < b$: there exist smooth ($C^\infty$) fields $v : E_h \to \mathbb{R} \to E_h$ and
$f, g : E_h \to \mathbb{R} \to F$ horizontally supported in a compact ball $K \subseteq E_h$ across
$[a, b]$ (so that $v$, $f$, $g$, $\mathrm{div}_h v$, and $\partial_z f$ all vanish outside $K$ on
$[a, b]$) with $\mathcal{B}_z(v, f, g) > 0$. -/
theorem exists_contDiff_compactSupport_vertConvectiveForm_pos [Nontrivial Eₕ] [Nontrivial F]
    {a b : ℝ} (hab : a < b) :
    ∃ (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) (K : Set Eₕ),
      ContDiff ℝ ∞ v.uncurry ∧
      ContDiff ℝ ∞ f.uncurry ∧
      ContDiff ℝ ∞ g.uncurry ∧
      IsCompact K ∧
      (∀ x ∉ K, ∀ z ∈ Icc a b,
        v x z = 0 ∧ f x z = 0 ∧ g x z = 0 ∧
          pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0) ∧
      0 < vertConvectiveForm μₕ univ a b v f g ∧
      0 < |vertConvectiveForm μₕ univ a b v f g| := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : Eₕ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : ContDiffBump (0 : Eₕ) := ⟨2, 3, zero_lt_two, by norm_num⟩
  let K : Set Eₕ := closedBall (0 : Eₕ) 3
  have hK : IsCompact K := isCompact_closedBall 0 3
  let v : Eₕ → ℝ → Eₕ := fun x _ ↦ -η x • x
  let f : Eₕ → ℝ → F := fun x z ↦ ((z - a) * χ x) • e₀
  let g : Eₕ → ℝ → F := fun x _ ↦ χ x • e₀
  have hv_cd : ContDiff ℝ ∞ v.uncurry := by
    change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦ -(η p.1) • p.1)
    exact (η.contDiff.comp contDiff_fst).neg.smul contDiff_fst
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦ ((p.2 - a) * χ p.1) • e₀)
    exact ((contDiff_snd.sub contDiff_const).mul (χ.contDiff.comp contDiff_fst)).smul contDiff_const
  have hg_cd : ContDiff ℝ ∞ g.uncurry := by
    change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦ χ p.1 • e₀)
    exact (χ.contDiff.comp contDiff_fst).smul contDiff_const
  have hχ_zero_2 : ∀ x ∉ ball (0 : Eₕ) 2, χ x = 0 := fun x hx ↦ by
    apply Function.notMem_support.mp
    rwa [χ.support_eq]
  have hχ_zero : ∀ x ∉ K, χ x = 0 := fun x hxK ↦
    hχ_zero_2 x fun hx2 ↦ hxK (closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3)
      (ball_subset_closedBall hx2))
  have hη_zero : ∀ x ∉ K, η x = 0 := fun x hxK ↦ by
    apply Function.notMem_support.mp
    rw [η.support_eq]
    exact fun h ↦ hxK (ball_subset_closedBall h)
  have hdf : ∀ x z, deriv (f x) z = χ x • e₀ := fun x z ↦ by
    have hd : HasDerivAt (f x) ((1 * χ x) • e₀) z :=
      (((hasDerivAt_id z).sub_const a).mul_const (χ x)).smul_const e₀
    rw [one_mul] at hd
    exact hd.deriv
  have hsupp : ∀ x ∉ K, ∀ z ∈ Icc a b,
      v x z = 0 ∧ f x z = 0 ∧ g x z = 0 ∧
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 := by
    intro x hxK z _
    have hχ0 := hχ_zero x hxK
    have hη0 := hη_zero x hxK
    have hv0 : v x z = 0 := by simp [v, hη0]
    have hf0 : f x z = 0 := by simp [f, hχ0]
    have hg0 : g x z = 0 := by simp [g, hχ0]
    have hdf0 : deriv (f x) z = 0 := by simp [hdf, hχ0]
    have hdiv0 : pointwiseDiv (fun y ↦ v y z) x = 0 := by
      have hev : (fun y ↦ v y z) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          simp [v, hη_zero y hy]
      rw [pointwiseDiv_apply, hev.fderiv_eq, fderiv_zero]
      simp
    exact ⟨hv0, hf0, hg0, hdiv0, hdf0⟩
  have hdiv_ball2 : ∀ x ∈ ball (0 : Eₕ) 2, ∀ z : ℝ,
      pointwiseDiv (fun y ↦ v y z) x = -(Module.finrank ℝ Eₕ : ℝ) := by
    intro x hx2 z
    have hev : (fun y ↦ v y z) =ᶠ[𝓝 x] fun y ↦ -y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx2) fun y hy ↦ by
        have h1 : η y = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hy)
        simp [v, h1]
    have hneg_fd : fderiv ℝ (fun y : Eₕ ↦ -y) x = -ContinuousLinearMap.id ℝ Eₕ :=
      (hasFDerivAt_id x).neg.fderiv
    rw [pointwiseDiv_apply, hev.fderiv_eq, hneg_fd,
      ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.coe_id, map_neg, LinearMap.trace_id]
  have hW_ball2 : ∀ x ∈ ball (0 : Eₕ) 2, ∀ z : ℝ,
      diagnosticVertVel a v x z = (Module.finrank ℝ Eₕ : ℝ) * (z - a) := by
    intro x hx2 z
    rw [diagnosticVertVel_def]
    simp_rw [hdiv_ball2 x hx2]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hinner_fg : ∀ x z, ⟪deriv (f x) z, g x z⟫_ℝ = χ x ^ 2 * ‖e₀‖ ^ 2 := fun x z ↦ by
    rw [hdf, show g x z = χ x • e₀ from rfl, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hint_z : ∀ x, ∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ =
      ((Module.finrank ℝ Eₕ : ℝ) * (b - a) ^ 2 / 2 * ‖e₀‖ ^ 2) * χ x ^ 2 := by
    intro x
    by_cases hx2 : x ∈ ball (0 : Eₕ) 2
    · have hpt : ∀ z : ℝ, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ =
          (z - a) * ((Module.finrank ℝ Eₕ : ℝ) * ‖e₀‖ ^ 2 * χ x ^ 2) := fun z ↦ by
        rw [hW_ball2 x hx2 z, hinner_fg]
        ring
      simp_rw [hpt]
      rw [integral_mul_const, setIntegral_sub_left_Icc hab.le]
      ring
    · have h0 := hχ_zero_2 x hx2
      simp [hinner_fg, h0]
  have hpos : 0 < vertConvectiveForm μₕ univ a b v f g := by
    rw [vertConvectiveForm_def, setIntegral_univ]
    simp_rw [hint_z]
    rw [integral_const_mul]
    have hdim_pos : (0 : ℝ) < (Module.finrank ℝ Eₕ : ℝ) :=
      Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := Eₕ))
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have he₀_pos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₀)
    have hχ2_cont : Continuous fun x ↦ χ x ^ 2 := χ.continuous.pow 2
    have hχ2_cs : HasCompactSupport fun x ↦ χ x ^ 2 :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
        by_contra fun hxK ↦ hx (by simp [hχ_zero x hxK])
    have hχ2_int : Integrable (fun x ↦ χ x ^ 2) μₕ :=
      hχ2_cont.integrable_of_hasCompactSupport hχ2_cs
    have hχ2_pos : 0 < ∫ x, χ x ^ 2 ∂μₕ := by
      refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hχ2_int).mpr ?_
      have hball_sub : ball (0 : Eₕ) 1 ⊆ Function.support (fun x ↦ χ x ^ 2) := by
        intro x hx
        rw [Function.mem_support]
        have h1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp [h1]
      exact (isOpen_ball.measure_pos μₕ (nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono hball_sub)
    positivity
  exact ⟨v, f, g, K, hv_cd, hf_cd, hg_cd, hK, hsupp, hpos, abs_pos.mpr hpos.ne'⟩

/-- Planar-horizontal ($\dim_{\mathbb{R}} E_h = 2$) active non-vacuity witness satisfying all
hypotheses of `abs_vertConvectiveForm_le_two_mul_sqrt_gns` and `abs_vertConvectiveForm_le_eps_add`
with strictly positive $|\mathcal{B}_z(v, f, g)| > 0$ and strictly positive slab $L^2$ norms
$D_0, D_1, Z, G_0, G_1 > 0$. -/
theorem exists_planar_contDiff_compactSupport_vertConvectiveForm_pos [Nontrivial F]
    {a b : ℝ} (hab : a < b) (hE : Module.finrank ℝ Eₕ = 2) :
    ∃ (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) (K : Set Eₕ),
      ContDiff ℝ ∞ v.uncurry ∧
      ContDiff ℝ ∞ f.uncurry ∧
      ContDiff ℝ ∞ g.uncurry ∧
      IsCompact K ∧
      (∀ x ∉ K, ∀ z ∈ Icc a b,
        pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0) ∧
      0 < |vertConvectiveForm μₕ univ a b v f g| ∧
      0 < horizDivL2Norm μₕ a b v ∧
      0 < horizDivGradL2Norm μₕ a b v ∧
      0 < vertDerivL2Norm μₕ a b f ∧
      0 < fieldL2Norm μₕ a b g ∧
      0 < horizFDerivL2Norm μₕ a b g := by
  have hnt : Nontrivial Eₕ :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Eₕ)
  obtain ⟨v, f, g, K, hv, hf, hg, hK, hsupp_full, _, habs_pos⟩ :=
    exists_contDiff_compactSupport_vertConvectiveForm_pos μₕ (F := F) hab
  have hsupp : ∀ x ∉ K, ∀ z ∈ Icc a b,
      pointwiseDiv (fun y ↦ v y z) x = 0 ∧ deriv (f x) z = 0 ∧ g x z = 0 :=
    fun x hxK z hz ↦ ⟨(hsupp_full x hxK z hz).2.2.2.1, (hsupp_full x hxK z hz).2.2.2.2,
      (hsupp_full x hxK z hz).2.2.1⟩
  have hbound := abs_vertConvectiveForm_le_two_mul_sqrt_gns_of_contDiff μₕ hE hab.le
    (hv.of_le (by simp)) (hf.of_le (by simp)) (hg.of_le (by simp)) ⟨K, hK, hsupp⟩
  have hpos_of_ne : ∀ {r : ℝ}, 0 ≤ r → r ≠ 0 → 0 < r := fun hr hne ↦ lt_of_le_of_ne hr hne.symm
  have hD0_pos : 0 < horizDivL2Norm μₕ a b v := by
    refine hpos_of_ne (Real.sqrt_nonneg _) fun h0 ↦ ?_
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero, zero_mul, zero_mul] at hbound
    exact not_lt_of_ge hbound habs_pos
  have hD1_pos : 0 < horizDivGradL2Norm μₕ a b v := by
    refine hpos_of_ne (Real.sqrt_nonneg _) fun h0 ↦ ?_
    rw [h0, mul_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_mul] at hbound
    exact not_lt_of_ge hbound habs_pos
  have hZ_pos : 0 < vertDerivL2Norm μₕ a b f := by
    refine hpos_of_ne (Real.sqrt_nonneg _) fun h0 ↦ ?_
    rw [h0, mul_zero, zero_mul] at hbound
    exact not_lt_of_ge hbound habs_pos
  have hG0_pos : 0 < fieldL2Norm μₕ a b g := by
    refine hpos_of_ne (Real.sqrt_nonneg _) fun h0 ↦ ?_
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at hbound
    exact not_lt_of_ge hbound habs_pos
  have hG1_pos : 0 < horizFDerivL2Norm μₕ a b g := by
    refine hpos_of_ne (Real.sqrt_nonneg _) fun h0 ↦ ?_
    rw [h0, mul_zero, Real.sqrt_zero, mul_zero] at hbound
    exact not_lt_of_ge hbound habs_pos
  exact ⟨v, f, g, K, hv, hf, hg, hK, hsupp, habs_pos,
    hD0_pos, hD1_pos, hZ_pos, hG0_pos, hG1_pos⟩

end NonVacuityWitnesses

end PDE
