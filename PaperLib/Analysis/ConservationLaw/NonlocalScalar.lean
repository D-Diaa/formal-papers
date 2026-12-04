module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.PDE.ConservationLaw

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.ODE.NonautonomousFlow

/-!
# Nonlocal and Local Scalar Conservation Laws with Anisotropic Kernels

This module defines canonical spaces, anisotropic interaction kernels, spatial convolutions,
$W^{2,\infty}$ and $W^{3,\infty}_{\mathrm{loc}}$ regularity predicates, and classical solution
predicates for the one-dimensional nonlocal scalar conservation law
$$\partial_t u_\varepsilon(t, x) +
\partial_x\bigl(V_1\bigl((V_2(u_\varepsilon) * \eta_\varepsilon)(t, x)\bigr)\,
u_\varepsilon(t, x)\bigr) = 0, \qquad u_\varepsilon(0, x) = u^0(x),$$
and its local counterpart
$$\partial_t u(t, x) + \partial_x\bigl((V_1 \circ V_2)(u(t, x))\,u(t, x)\bigr) = 0,
\qquad u(0, x) = u^0(x),$$
built on `MeasureTheory.convolution` and `TauCeti.PDE.IsClassicalConservationSolution`.

## Main declarations

* `ConservationLaw.rescaledKernel`: rescaled kernel $\eta_\varepsilon(x) = \varepsilon^{-1}
  \eta(x / \varepsilon)$.
* `ConservationLaw.IsAnisotropicKernel`: anisotropic kernel condition requiring
  $\eta \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$, $\mathrm{supp}(\eta) \subset (-\infty, 0]$,
  $\int_{\mathbb{R}} \eta = 1$, $\eta \ge 0$, and monotonicity on $(-\infty, 0]$.
* `ConservationLaw.HasFiniteFirstMoment` and `ConservationLaw.firstMoment`: first-moment
  integrability $\int_{\mathbb{R}} |x|\,\eta(x)\,dx < \infty$ and its value.
* `ConservationLaw.spatialConv`: spatial convolution via `MeasureTheory.convolution`.
* `ConservationLaw.MemW2InftyReal`, `ConservationLaw.MemW3InftyLocReal`,
  `ConservationLaw.HasW2InftyBounds`, `ConservationLaw.MemW2InftySpacetime`: $W^{2,\infty}$ and
  $W^{3,\infty}_{\mathrm{loc}}$ regularity predicates on $\mathbb{R}$ and
  $[0, T] \times \mathbb{R}$.
* `ConservationLaw.initialDataInf`, `ConservationLaw.initialDataSup`,
  `ConservationLaw.nonlocalSignLower`, `ConservationLaw.nonlocalSignUpper`: initial-data
  range $[\inf u^0, \sup u^0]$ and combined sign interval $[\lambda_{\min}, \lambda_{\max}]$.
* `ConservationLaw.IsNonlocalConservationSolution` and
  `ConservationLaw.IsLocalConservationSolution`: classical $W^{2,\infty}([0, T] \times \mathbb{R})$
  solution predicates.
* `ConservationLaw.IsLocalConservationSolution.mem_Icc_of_memW2Infty`: maximum principle
  $u(t, x) \in [\inf u^0, \sup u^0]$ for classical $W^{2,\infty}$ local conservation law
  solutions, proved along backward characteristics via `ODE.nonautFlow`.
* `ConservationLaw.expKernel`: the exponential anisotropic kernel
  $\eta_{\exp}(x) = e^x \mathbf{1}_{(-\infty, 0]}(x)$.
-/

public section

noncomputable section

namespace ConservationLaw

open MeasureTheory Set Filter Topology Function
open scoped Convolution

/-! ### Rescaled kernels and anisotropic kernel conditions -/

/-- The $\varepsilon$-rescaled kernel
$\eta_\varepsilon(x) = \varepsilon^{-1} \eta(x / \varepsilon)$ for $\varepsilon > 0$. -/
def rescaledKernel (η : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * η (x / ε)

/-- Unfolding formula for `rescaledKernel`. -/
theorem rescaledKernel_def (η : ℝ → ℝ) (ε x : ℝ) :
    rescaledKernel η ε x = ε⁻¹ * η (x / ε) := by rfl

/-- Evaluation formula for `rescaledKernel`. -/
@[simp, grind =]
theorem rescaledKernel_apply (η : ℝ → ℝ) (ε x : ℝ) :
    rescaledKernel η ε x = ε⁻¹ * η (x / ε) := by rfl

/-- Nonnegativity of `rescaledKernel` for $\varepsilon > 0$ and $\eta \ge 0$. -/
theorem rescaledKernel_nonneg {η : ℝ → ℝ} (hη : ∀ x, 0 ≤ η x) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ rescaledKernel η ε x :=
  mul_nonneg (inv_nonneg.mpr hε.le) (hη _)

/-- Vanishing of `rescaledKernel` on $(0, \infty)$ when $\eta$ vanishes on $(0, \infty)$ and
$\varepsilon > 0$. -/
theorem rescaledKernel_eq_zero_of_pos {η : ℝ → ℝ} (hsupp : ∀ x > 0, η x = 0)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 < x) :
    rescaledKernel η ε x = 0 := by
  simp [rescaledKernel_apply, hsupp (x / ε) (div_pos hx hε)]

/-- Monotonicity of `rescaledKernel` on $(-\infty, 0]$ when $\eta$ is monotone on $(-\infty, 0]$
and $\varepsilon > 0$. -/
theorem monotoneOn_rescaledKernel {η : ℝ → ℝ} (hmono : MonotoneOn η (Iic 0))
    {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (rescaledKernel η ε) (Iic 0) := by
  intro x hx y hy hxy
  simp only [rescaledKernel_apply]
  refine mul_le_mul_of_nonneg_left (hmono ?_ ?_ (div_le_div_of_nonneg_right hxy hε.le))
    (inv_nonneg.mpr hε.le)
  · exact div_nonpos_of_nonpos_of_nonneg hx hε.le
  · exact div_nonpos_of_nonpos_of_nonneg hy hε.le

/-- Integrability of `rescaledKernel` for integrable $\eta$ and $\varepsilon \neq 0$. -/
theorem integrable_rescaledKernel {η : ℝ → ℝ} (hη : Integrable η volume)
    {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (rescaledKernel η ε) volume := by
  have hcomp : Integrable (fun x ↦ η (x * ε⁻¹)) volume :=
    hη.comp_mul_right' (inv_ne_zero hε)
  have hmul : Integrable (fun x ↦ ε⁻¹ * η (x * ε⁻¹)) volume :=
    hcomp.const_mul ε⁻¹
  have heq : (fun x ↦ ε⁻¹ * η (x * ε⁻¹)) = rescaledKernel η ε := by
    ext x; simp [rescaledKernel_apply, div_eq_mul_inv]
  rwa [heq] at hmul

/-- Unit mass preservation
$\int_{\mathbb{R}} \eta_\varepsilon(x)\,dx = \int_{\mathbb{R}} \eta(z)\,dz$
for $\varepsilon > 0$. -/
theorem integral_rescaledKernel {η : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x, rescaledKernel η ε x = ∫ z, η z := by
  have h : ∫ x, η (x * ε⁻¹) = |ε⁻¹⁻¹| • ∫ z, η z :=
    Measure.integral_comp_mul_right η ε⁻¹
  have heq : (fun x ↦ rescaledKernel η ε x) = fun x ↦ ε⁻¹ * η (x * ε⁻¹) := by
    ext x; simp [rescaledKernel_apply, div_eq_mul_inv]
  rw [heq, integral_const_mul, h, smul_eq_mul, inv_inv, abs_of_pos hε]
  field_simp [hε.ne']

/-- Anisotropic kernel condition: $\eta \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$,
$\mathrm{supp}(\eta) \subset (-\infty, 0]$, $\int_{\mathbb{R}} \eta(x)\,dx = 1$,
$\eta \ge 0$, and $\eta$ is non-decreasing on $(-\infty, 0]$. -/
structure IsAnisotropicKernel (η : ℝ → ℝ) : Prop where
  /-- $\eta \in L^1(\mathbb{R})$. -/
  integrable : Integrable η volume
  /-- $\eta \in L^\infty(\mathbb{R})$ (pointwise bound). -/
  bounded : ∃ M : ℝ, ∀ x : ℝ, |η x| ≤ M
  /-- Support contained in $\mathbb{R}_- = (-\infty, 0]$. -/
  support_nonpos : ∀ x : ℝ, 0 < x → η x = 0
  /-- Normalization $\int_{\mathbb{R}} \eta(x)\,dx = 1$. -/
  integral_eq_one : ∫ x, η x = 1
  /-- Nonnegativity $\eta \ge 0$. -/
  nonneg : ∀ x : ℝ, 0 ≤ η x
  /-- Monotonicity: $\eta$ is non-decreasing on $(-\infty, 0]$. -/
  monotoneOn_nonpos : MonotoneOn η (Iic 0)

/-- Finite first moment $\int_{\mathbb{R}} |x|\,\eta(x)\,dx < \infty$. -/
def HasFiniteFirstMoment (η : ℝ → ℝ) : Prop :=
  Integrable (fun x ↦ |x| * η x) volume

/-- Characterization of `HasFiniteFirstMoment`. -/
@[simp, grind =]
theorem hasFiniteFirstMoment_iff (η : ℝ → ℝ) :
    HasFiniteFirstMoment η ↔ Integrable (fun x ↦ |x| * η x) volume := Iff.rfl

/-- The first moment $M_1(\eta) = \int_{\mathbb{R}} |x|\,\eta(x)\,dx$. -/
def firstMoment (η : ℝ → ℝ) : ℝ :=
  ∫ x, |x| * η x

/-- Unfolding formula for `firstMoment`. -/
theorem firstMoment_def (η : ℝ → ℝ) :
    firstMoment η = ∫ x, |x| * η x := by rfl

/-- Nonnegativity of `firstMoment` for nonnegative kernels. -/
theorem firstMoment_nonneg {η : ℝ → ℝ} (hη : ∀ x, 0 ≤ η x) :
    0 ≤ firstMoment η :=
  integral_nonneg fun x ↦ mul_nonneg (abs_nonneg x) (hη x)

/-- Spatial convolution $(u * k)(t, x) = \int_{\mathbb{R}} u(t, y)\,k(x - y)\,dy$ built on
`MeasureTheory.convolution`. -/
def spatialConv (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (MeasureTheory.convolution (fun y ↦ u (t, y)) k (ContinuousLinearMap.mul ℝ ℝ) volume) x

/-- Pointwise integral expansion of `spatialConv`. -/
theorem spatialConv_def (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (t x : ℝ) :
    spatialConv u k t x = ∫ y, u (t, y) * k (x - y) := by rfl

/-- Evaluation formula for `spatialConv`. -/
@[simp, grind =]
theorem spatialConv_apply (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (t x : ℝ) :
    spatialConv u k t x = ∫ y, u (t, y) * k (x - y) := by rfl

/-! ### Sobolev $W^{2,\infty}$ and $W^{3,\infty}_{\mathrm{loc}}$ regularity predicates -/

/-- Membership in $W^{2,\infty}(\mathbb{R})$ (classical $C^{1,1}_b(\mathbb{R})$): $u_0$ is
differentiable on $\mathbb{R}$ with bounded $u_0$, bounded $u_0'$, and globally Lipschitz $u_0'$.
-/
structure MemW2InftyReal (u₀ : ℝ → ℝ) : Prop where
  /-- Global differentiability on $\mathbb{R}$. -/
  differentiable : Differentiable ℝ u₀
  /-- Uniform bounds on $|u_0|$, $|u_0'|$, and the Lipschitz constant of $u_0'$. -/
  hasBounds : ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    (∀ x : ℝ, |u₀ x| ≤ M₀) ∧
    (∀ x : ℝ, |deriv u₀ x| ≤ M₁) ∧
    (∀ x y : ℝ, |deriv u₀ y - deriv u₀ x| ≤ M₂ * |y - x|)

/-- Continuity of a function in $W^{2,\infty}(\mathbb{R})$. -/
theorem MemW2InftyReal.continuous {u₀ : ℝ → ℝ} (h : MemW2InftyReal u₀) : Continuous u₀ :=
  h.differentiable.continuous

/-- `range u₀` is bounded below for $u_0 \in W^{2,\infty}(\mathbb{R})$. -/
theorem MemW2InftyReal.bddBelow_range {u₀ : ℝ → ℝ} (h : MemW2InftyReal u₀) :
    BddBelow (range u₀) := by
  obtain ⟨M₀, _, _, _, _, _, hM₀, _, _⟩ := h.hasBounds
  exact ⟨-M₀, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hM₀ x)).1⟩

/-- `range u₀` is bounded above for $u_0 \in W^{2,\infty}(\mathbb{R})$. -/
theorem MemW2InftyReal.bddAbove_range {u₀ : ℝ → ℝ} (h : MemW2InftyReal u₀) :
    BddAbove (range u₀) := by
  obtain ⟨M₀, _, _, _, _, _, hM₀, _, _⟩ := h.hasBounds
  exact ⟨M₀, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hM₀ x)).2⟩

/-- Constant functions belong to $W^{2,\infty}(\mathbb{R})$. -/
theorem memW2InftyReal_const (c : ℝ) : MemW2InftyReal (fun _ ↦ c) where
  differentiable := differentiable_const c
  hasBounds := ⟨|c|, 0, 0, abs_nonneg c, le_rfl, le_rfl,
    fun _ ↦ le_rfl,
    fun _ ↦ by simp [deriv_const],
    fun _ _ ↦ by simp [deriv_const]⟩

/-- Membership in $W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$ (classical $C^{2,1}_{\mathrm{loc}}$):
$V$ is twice continuously differentiable on $\mathbb{R}$ and $V''$ is Lipschitz on every closed
interval $[a, b]$. -/
structure MemW3InftyLocReal (V : ℝ → ℝ) : Prop where
  /-- $C^2$ regularity on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 2 V
  /-- Local Lipschitz continuity of $V''$ on every compact interval $[a, b]$. -/
  locallyLipschitz_deriv2 : ∀ a b : ℝ, ∃ L : ℝ, 0 ≤ L ∧
    ∀ ξ ∈ Icc a b, ∀ ξ' ∈ Icc a b,
      |deriv (deriv V) ξ - deriv (deriv V) ξ'| ≤ L * |ξ - ξ'|

/-- Every $C^3(\mathbb{R})$ function belongs to $W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem memW3InftyLocReal_of_contDiff_three {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    MemW3InftyLocReal V where
  contDiff := hV.of_le (by norm_num)
  locallyLipschitz_deriv2 := fun a b ↦ by
    have hd2 : ContDiff ℝ 1 (deriv (deriv V)) := by
      have hd1 : ContDiff ℝ 2 (deriv V) := hV.deriv' (n := 2)
      exact hd1.deriv' (n := 1)
    have hd3_cont : Continuous (deriv (deriv (deriv V))) := hd2.continuous_deriv le_rfl
    have hd2_diff : Differentiable ℝ (deriv (deriv V)) := hd2.differentiable one_ne_zero
    by_cases hab : a ≤ b
    · have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
      obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
        (continuous_abs.comp hd3_cont).continuousOn
      refine ⟨|deriv (deriv (deriv V)) ξ₀|, abs_nonneg _, fun ξ hξ ξ' hξ' ↦ ?_⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv (deriv V)) (f' := deriv (deriv (deriv V)))
          (fun z _ ↦ hd2_diff.differentiableAt.hasDerivAt.hasDerivWithinAt)
          (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hmax hz)
          (convex_Icc a b) hξ' hξ
    · refine ⟨0, le_rfl, fun ξ hξ ↦ ?_⟩
      exact absurd (hξ.1.trans hξ.2) hab

/-- Global differentiability of $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem MemW3InftyLocReal.differentiable {V : ℝ → ℝ} (hV : MemW3InftyLocReal V) :
    Differentiable ℝ V :=
  hV.contDiff.differentiable (by norm_num)

/-- Global differentiability of $V'$ for $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem MemW3InftyLocReal.differentiable_deriv {V : ℝ → ℝ} (hV : MemW3InftyLocReal V) :
    Differentiable ℝ (deriv V) :=
  (hV.contDiff.deriv' (n := 1)).differentiable one_ne_zero

/-- Continuity of $V'$ for $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem MemW3InftyLocReal.continuous_deriv {V : ℝ → ℝ} (hV : MemW3InftyLocReal V) :
    Continuous (deriv V) :=
  hV.differentiable_deriv.continuous

/-- Continuity of $V''$ for $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$. -/
theorem MemW3InftyLocReal.continuous_deriv2 {V : ℝ → ℝ} (hV : MemW3InftyLocReal V) :
    Continuous (deriv (deriv V)) :=
  (hV.contDiff.deriv' (n := 1)).continuous_deriv le_rfl

/-- On any compact interval $[a, b]$, a function $V \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$
admits uniform nonnegative bounds $(B_0, B_1, B_2, B_3)$ on $|V|$, $|V'|$, $|V''|$, and the
Lipschitz constant of $V''$. -/
theorem MemW3InftyLocReal.exists_bounds_on {V : ℝ → ℝ} (hV : MemW3InftyLocReal V) (a b : ℝ) :
    ∃ B₀ B₁ B₂ B₃ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      (∀ ξ ∈ Icc a b, |V ξ| ≤ B₀) ∧
      (∀ ξ ∈ Icc a b, |deriv V ξ| ≤ B₁) ∧
      (∀ ξ ∈ Icc a b, |deriv (deriv V) ξ| ≤ B₂) ∧
      (∀ ξ ∈ Icc a b, ∀ ξ' ∈ Icc a b,
        |deriv (deriv V) ξ - deriv (deriv V) ξ'| ≤ B₃ * |ξ - ξ'|) := by
  obtain ⟨B₃, hB₃_nn, hB₃⟩ := hV.locallyLipschitz_deriv2 a b
  by_cases hab : a ≤ b
  · have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
    obtain ⟨ξ₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp hV.differentiable.continuous).continuousOn
    obtain ⟨ξ₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp hV.continuous_deriv).continuousOn
    obtain ⟨ξ₂, _, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp hV.continuous_deriv2).continuousOn
    exact ⟨|V ξ₀|, |deriv V ξ₁|, |deriv (deriv V) ξ₂|, B₃,
      abs_nonneg _, abs_nonneg _, abs_nonneg _, hB₃_nn,
      fun ξ hξ ↦ hmax₀ hξ, fun ξ hξ ↦ hmax₁ hξ, fun ξ hξ ↦ hmax₂ hξ, hB₃⟩
  · refine ⟨0, 0, 0, B₃, le_rfl, le_rfl, le_rfl, hB₃_nn, ?_, ?_, ?_, hB₃⟩
    · intro ξ hξ; exact absurd (hξ.1.trans hξ.2) hab
    · intro ξ hξ; exact absurd (hξ.1.trans hξ.2) hab
    · intro ξ hξ; exact absurd (hξ.1.trans hξ.2) hab

/-- Quantitative $W^{2,\infty}([0, T] \times \mathbb{R})$ bounds $(M_0, M_1, M_2)$ on
$|u|$, $|\partial_t u|$, $|\partial_x u|$, and all second-order partial difference quotients
($\partial_{xx} u$, $\partial_{tt} u$, $\partial_{tx} u$, $\partial_{xt} u$). -/
structure HasW2InftyBounds (T : ℝ) (u : ℝ × ℝ → ℝ) (M₀ M₁ M₂ : ℝ) : Prop where
  /-- Nonnegativity of $M_0$. -/
  M₀_nonneg : 0 ≤ M₀
  /-- Nonnegativity of $M_1$. -/
  M₁_nonneg : 0 ≤ M₁
  /-- Nonnegativity of $M_2$. -/
  M₂_nonneg : 0 ≤ M₂
  /-- Uniform $L^\infty$ bound on $u$. -/
  val_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u (t, x)| ≤ M₀
  /-- Uniform $L^\infty$ bound on $\partial_t u$. -/
  timeDeriv_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |deriv (fun s ↦ u (s, x)) t| ≤ M₁
  /-- Uniform $L^\infty$ bound on $\partial_x u$. -/
  spaceDeriv_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u (t, y)) x| ≤ M₁
  /-- Spatial Lipschitz bound on $\partial_x u$ (representing $\|\partial_{xx} u\|_\infty \le M_2$).
  -/
  spaceDeriv_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ,
    |deriv (fun z ↦ u (t, z)) y - deriv (fun z ↦ u (t, z)) x| ≤ M₂ * |y - x|
  /-- Temporal Lipschitz bound on $\partial_t u$ (representing
  $\|\partial_{tt} u\|_\infty \le M_2$). -/
  timeDeriv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x : ℝ,
    |deriv (fun s ↦ u (s, x)) t₂ - deriv (fun s ↦ u (s, x)) t₁| ≤ M₂ * |t₂ - t₁|
  /-- Spatial Lipschitz bound on $\partial_t u$ (representing
  $\|\partial_{tx} u\|_\infty \le M_2$). -/
  timeDeriv_spaceLip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ,
    |deriv (fun s ↦ u (s, y)) t - deriv (fun s ↦ u (s, x)) t| ≤ M₂ * |y - x|
  /-- Temporal Lipschitz bound on $\partial_x u$ (representing
  $\|\partial_{xt} u\|_\infty \le M_2$). -/
  spaceDeriv_timeLip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x : ℝ,
    |deriv (fun y ↦ u (t₂, y)) x - deriv (fun y ↦ u (t₁, y)) x| ≤ M₂ * |t₂ - t₁|

/-- Membership in $W^{2,\infty}([0, T] \times \mathbb{R})$ for a classical time-space function
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$: continuity on $[0, T] \times \mathbb{R}$,
temporal and spatial differentiability, continuity of $\partial_t u$ and $\partial_x u$ on
$[0, T] \times \mathbb{R}$, and uniform bounds `HasW2InftyBounds T u M₀ M₁ M₂`. -/
structure MemW2InftySpacetime (T : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  /-- Continuity on $[0, T] \times \mathbb{R}$. -/
  continuousOn : ContinuousOn u (Icc 0 T ×ˢ univ)
  /-- Temporal differentiability on $[0, T] \times \mathbb{R}$. -/
  differentiableAt_time : ∀ t ∈ Icc 0 T, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, x)) t
  /-- Spatial differentiability on $[0, T] \times \mathbb{R}$. -/
  differentiableAt_space : ∀ t ∈ Icc 0 T, ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ u (t, y)) x
  /-- Continuity of $\partial_t u$ on $[0, T] \times \mathbb{R}$. -/
  continuousOn_timeDeriv :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u (s, q.2)) q.1) (Icc 0 T ×ˢ univ)
  /-- Continuity of $\partial_x u$ on $[0, T] \times \mathbb{R}$. -/
  continuousOn_spaceDeriv :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u (q.1, y)) q.2) (Icc 0 T ×ˢ univ)
  /-- Existence of uniform spacetime $W^{2,\infty}$ bounds $(M_0, M_1, M_2)$. -/
  hasBounds : ∃ M₀ M₁ M₂ : ℝ, HasW2InftyBounds T u M₀ M₁ M₂

/-- Restriction of `MemW2InftySpacetime` to a smaller time horizon $[0, T_1] \subseteq [0, T_2]$. -/
theorem MemW2InftySpacetime.mono {T₁ T₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemW2InftySpacetime T₂ u) (hT : T₁ ≤ T₂) :
    MemW2InftySpacetime T₁ u := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  have hprod : Icc 0 T₁ ×ˢ (univ : Set ℝ) ⊆ Icc 0 T₂ ×ˢ univ := prod_mono hsub Subset.rfl
  obtain ⟨M₀, M₁, M₂, hb⟩ := hu.hasBounds
  exact
    { continuousOn := hu.continuousOn.mono hprod
      differentiableAt_time := fun t ht x ↦ hu.differentiableAt_time t (hsub ht) x
      differentiableAt_space := fun t ht x ↦ hu.differentiableAt_space t (hsub ht) x
      continuousOn_timeDeriv := hu.continuousOn_timeDeriv.mono hprod
      continuousOn_spaceDeriv := hu.continuousOn_spaceDeriv.mono hprod
      hasBounds := ⟨M₀, M₁, M₂,
        { M₀_nonneg := hb.M₀_nonneg
          M₁_nonneg := hb.M₁_nonneg
          M₂_nonneg := hb.M₂_nonneg
          val_le := fun t ht x ↦ hb.val_le t (hsub ht) x
          timeDeriv_le := fun t ht x ↦ hb.timeDeriv_le t (hsub ht) x
          spaceDeriv_le := fun t ht x ↦ hb.spaceDeriv_le t (hsub ht) x
          spaceDeriv_lip := fun t ht x y ↦ hb.spaceDeriv_lip t (hsub ht) x y
          timeDeriv_lip := fun t₁ ht₁ t₂ ht₂ x ↦
            hb.timeDeriv_lip t₁ (hsub ht₁) t₂ (hsub ht₂) x
          timeDeriv_spaceLip := fun t ht x y ↦ hb.timeDeriv_spaceLip t (hsub ht) x y
          spaceDeriv_timeLip := fun t₁ ht₁ t₂ ht₂ x ↦
            hb.spaceDeriv_timeLip t₁ (hsub ht₁) t₂ (hsub ht₂) x }⟩ }

/-- Constant functions belong to $W^{2,\infty}([0, T] \times \mathbb{R})$. -/
theorem memW2InftySpacetime_const (T c : ℝ) : MemW2InftySpacetime T (fun _ ↦ c) where
  continuousOn := continuousOn_const
  differentiableAt_time := fun _ _ _ ↦ differentiableAt_const c
  differentiableAt_space := fun _ _ _ ↦ differentiableAt_const c
  continuousOn_timeDeriv := by
    have h0 : (fun q : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ c) q.1) = fun _ ↦ 0 := by
      ext q; exact deriv_const q.1 c
    rw [h0]; exact continuousOn_const
  continuousOn_spaceDeriv := by
    have h0 : (fun q : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ c) q.2) = fun _ ↦ 0 := by
      ext q; exact deriv_const q.2 c
    rw [h0]; exact continuousOn_const
  hasBounds := ⟨|c|, 0, 0,
    { M₀_nonneg := abs_nonneg c
      M₁_nonneg := le_rfl
      M₂_nonneg := le_rfl
      val_le := fun _ _ _ ↦ le_rfl
      timeDeriv_le := fun _ _ _ ↦ by simp [deriv_const]
      spaceDeriv_le := fun _ _ _ ↦ by simp [deriv_const]
      spaceDeriv_lip := fun _ _ _ _ ↦ by simp [deriv_const]
      timeDeriv_lip := fun _ _ _ _ _ ↦ by simp [deriv_const]
      timeDeriv_spaceLip := fun _ _ _ _ ↦ by simp [deriv_const]
      spaceDeriv_timeLip := fun _ _ _ _ _ ↦ by simp [deriv_const] }⟩

/-! ### Initial-data range and combined sign interval $[\lambda_{\min}, \lambda_{\max}]$ -/

/-- Infimum $\inf_{x \in \mathbb{R}} u^0(x)$ of the initial datum. -/
def initialDataInf (u₀ : ℝ → ℝ) : ℝ :=
  sInf (range u₀)

/-- Supremum $\sup_{x \in \mathbb{R}} u^0(x)$ of the initial datum. -/
def initialDataSup (u₀ : ℝ → ℝ) : ℝ :=
  sSup (range u₀)

/-- Unfolding formula for `initialDataInf`. -/
theorem initialDataInf_def (u₀ : ℝ → ℝ) : initialDataInf u₀ = sInf (range u₀) := by rfl

/-- Unfolding formula for `initialDataSup`. -/
theorem initialDataSup_def (u₀ : ℝ → ℝ) : initialDataSup u₀ = sSup (range u₀) := by rfl

/-- Pointwise lower bound $\inf u^0 \le u^0(x)$ for $u^0 \in W^{2,\infty}(\mathbb{R})$. -/
theorem initialDataInf_le {u₀ : ℝ → ℝ} (hu₀ : MemW2InftyReal u₀) (x : ℝ) :
    initialDataInf u₀ ≤ u₀ x :=
  csInf_le hu₀.bddBelow_range ⟨x, rfl⟩

/-- Pointwise upper bound $u^0(x) \le \sup u^0$ for $u^0 \in W^{2,\infty}(\mathbb{R})$. -/
theorem le_initialDataSup {u₀ : ℝ → ℝ} (hu₀ : MemW2InftyReal u₀) (x : ℝ) :
    u₀ x ≤ initialDataSup u₀ :=
  le_csSup hu₀.bddAbove_range ⟨x, rfl⟩

/-- Ordering $\inf u^0 \le \sup u^0$ for $u^0 \in W^{2,\infty}(\mathbb{R})$. -/
theorem initialDataInf_le_initialDataSup {u₀ : ℝ → ℝ} (hu₀ : MemW2InftyReal u₀) :
    initialDataInf u₀ ≤ initialDataSup u₀ :=
  (initialDataInf_le hu₀ 0).trans (le_initialDataSup hu₀ 0)

/-- Nonnegativity of $\inf u^0$ when $u^0 \ge 0$. -/
theorem initialDataInf_nonneg_of_nonneg {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) :
    0 ≤ initialDataInf u₀ :=
  le_csInf ⟨u₀ 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hu₀_nn x)

/-- Lower endpoint
$\lambda_{\min} = \min\bigl(\inf u^0, \inf_{r \in [\inf u^0, \sup u^0]} V_2(r)\bigr)$
of the monotonicity interval for $V_1'$ and $V_2'$. -/
def nonlocalSignLower (V₂ u₀ : ℝ → ℝ) : ℝ :=
  min (initialDataInf u₀) (sInf (V₂ '' Icc (initialDataInf u₀) (initialDataSup u₀)))

/-- Upper endpoint
$\lambda_{\max} = \max\bigl(\sup u^0, \sup_{r \in [\inf u^0, \sup u^0]} V_2(r)\bigr)$
of the monotonicity interval for $V_1'$ and $V_2'$. -/
def nonlocalSignUpper (V₂ u₀ : ℝ → ℝ) : ℝ :=
  max (initialDataSup u₀) (sSup (V₂ '' Icc (initialDataInf u₀) (initialDataSup u₀)))

/-- Unfolding formula for `nonlocalSignLower`. -/
theorem nonlocalSignLower_def (V₂ u₀ : ℝ → ℝ) :
    nonlocalSignLower V₂ u₀ =
      min (initialDataInf u₀) (sInf (V₂ '' Icc (initialDataInf u₀) (initialDataSup u₀))) := by rfl

/-- Unfolding formula for `nonlocalSignUpper`. -/
theorem nonlocalSignUpper_def (V₂ u₀ : ℝ → ℝ) :
    nonlocalSignUpper V₂ u₀ =
      max (initialDataSup u₀) (sSup (V₂ '' Icc (initialDataInf u₀) (initialDataSup u₀))) := by rfl

/-- The initial-data range $[\inf u^0, \sup u^0]$ is contained in
$[\lambda_{\min}, \lambda_{\max}]$. -/
theorem Icc_initialData_subset_nonlocalSign (V₂ u₀ : ℝ → ℝ) :
    Icc (initialDataInf u₀) (initialDataSup u₀) ⊆
      Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀) :=
  Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)

/-- For continuous $V_2$, $V_2$ maps $[\inf u^0, \sup u^0]$ into
$[\lambda_{\min}, \lambda_{\max}]$. -/
theorem mem_nonlocalSign_of_mem_initialData {V₂ u₀ : ℝ → ℝ}
    (hV₂ : Continuous V₂)
    {ξ : ℝ} (hξ : ξ ∈ Icc (initialDataInf u₀) (initialDataSup u₀)) :
    V₂ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀) := by
  have hcomp : IsCompact (V₂ '' Icc (initialDataInf u₀) (initialDataSup u₀)) :=
    isCompact_Icc.image hV₂
  refine ⟨(min_le_right _ _).trans (csInf_le hcomp.bddBelow ⟨ξ, hξ, rfl⟩),
    (le_csSup hcomp.bddAbove ⟨ξ, hξ, rfl⟩).trans (le_max_right _ _)⟩

/-- For constant initial data $u^0 \equiv c$, `initialDataInf` equals $c$. -/
@[simp]
theorem initialDataInf_const (c : ℝ) : initialDataInf (fun _ : ℝ ↦ c) = c := by
  rw [initialDataInf_def, range_const, csInf_singleton]

/-- For constant initial data $u^0 \equiv c$, `initialDataSup` equals $c$. -/
@[simp]
theorem initialDataSup_const (c : ℝ) : initialDataSup (fun _ : ℝ ↦ c) = c := by
  rw [initialDataSup_def, range_const, csSup_singleton]

/-! ### Classical solution predicates for nonlocal and local conservation laws -/

/-- Classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solution of the nonlocal scalar
conservation law
$$\partial_t u_\varepsilon(t, x) +
\partial_x\bigl(V_1\bigl((V_2(u_\varepsilon) * \eta_\varepsilon)(t, x)\bigr)\,
u_\varepsilon(t, x)\bigr) = 0, \qquad u_\varepsilon(0, x) = u^0(x)$$
on $[0, T] \times \mathbb{R}$. -/
def IsNonlocalConservationSolution (V₁ V₂ : ℝ → ℝ) (η : ℝ → ℝ) (ε : ℝ)
    (u₀ : ℝ → ℝ) (T : ℝ) (uε : ℝ × ℝ → ℝ) : Prop :=
  MemW2InftySpacetime T uε ∧
    (∀ x : ℝ, uε (0, x) = u₀ x) ∧
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      DifferentiableAt ℝ
        (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
          uε (t, y)) x ∧
      deriv (fun s ↦ uε (s, x)) t +
        deriv (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
          uε (t, y)) x = 0

/-- Characterization of `IsNonlocalConservationSolution`. -/
theorem isNonlocalConservationSolution_iff (V₁ V₂ η : ℝ → ℝ) (ε : ℝ)
    (u₀ : ℝ → ℝ) (T : ℝ) (uε : ℝ × ℝ → ℝ) :
    IsNonlocalConservationSolution V₁ V₂ η ε u₀ T uε ↔
      MemW2InftySpacetime T uε ∧
        (∀ x : ℝ, uε (0, x) = u₀ x) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ,
          DifferentiableAt ℝ
            (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
              uε (t, y)) x ∧
          deriv (fun s ↦ uε (s, x)) t +
            deriv (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
              uε (t, y)) x = 0 := Iff.rfl

/-- Classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solution of the local scalar conservation law
$$\partial_t u(t, x) + \partial_x\bigl((V_1 \circ V_2)(u(t, x))\,u(t, x)\bigr) = 0,
\qquad u(0, x) = u^0(x)$$
on $[0, T] \times \mathbb{R}$, built on `TauCeti.PDE.IsClassicalConservationSolution`. -/
def IsLocalConservationSolution (V₁ V₂ : ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  MemW2InftySpacetime T u ∧
    (∀ x : ℝ, u (0, x) = u₀ x) ∧
    TauCeti.PDE.IsClassicalConservationSolution (fun v ↦ V₁ (V₂ v) * v) (Icc 0 T) univ u

/-- Characterization of `IsLocalConservationSolution`. -/
theorem isLocalConservationSolution_iff (V₁ V₂ u₀ : ℝ → ℝ) (T : ℝ) (u : ℝ × ℝ → ℝ) :
    IsLocalConservationSolution V₁ V₂ u₀ T u ↔
      MemW2InftySpacetime T u ∧
        (∀ x : ℝ, u (0, x) = u₀ x) ∧
        TauCeti.PDE.IsClassicalConservationSolution (fun v ↦ V₁ (V₂ v) * v) (Icc 0 T) univ u :=
  Iff.rfl

/-- Restriction of a classical local solution to a smaller time horizon
$[0, T_1] \subseteq [0, T_2]$. -/
theorem IsLocalConservationSolution.mono {V₁ V₂ u₀ : ℝ → ℝ} {T₁ T₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsLocalConservationSolution V₁ V₂ u₀ T₂ u) (hT : T₁ ≤ T₂) :
    IsLocalConservationSolution V₁ V₂ u₀ T₁ u :=
  ⟨hu.1.mono hT, hu.2.1, hu.2.2.mono (Icc_subset_Icc_right hT) Subset.rfl⟩

/-! ### Maximum principle for classical $W^{2,\infty}$ local conservation law solutions -/

/-- Chain rule for $s \mapsto u(s, \gamma(s))$ at an interior time $s \in (0, T)$ when
$u \in W^{2,\infty}([0, T] \times \mathbb{R})$ and $\gamma$ is differentiable at $s$. -/
private theorem hasDerivAt_comp_char {T : ℝ} {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {s v : ℝ}
    (hu : MemW2InftySpacetime T u) (hs : s ∈ Ioo 0 T) (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun τ ↦ u (τ, γ τ))
      (deriv (fun τ ↦ u (τ, γ s)) s + deriv (fun y ↦ u (s, y)) (γ s) * v) s := by
  have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have htime : HasDerivAt (fun τ ↦ u (τ, γ s)) (deriv (fun τ ↦ u (τ, γ s)) s) s :=
    (hu.differentiableAt_time s hs_Icc (γ s)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at htime hγ ⊢
  have hsub : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h⁻¹ • (u (s + h, γ (s + h)) - u (s, γ s)) =
        h⁻¹ • (u (s + h, γ s) - u (s, γ s)) +
          h⁻¹ • (u (s + h, γ (s + h)) - u (s + h, γ s)) := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    simp only [smul_eq_mul]; ring
  refine Tendsto.congr' (hsub.mono fun _ h ↦ h.symm) ?_
  refine htime.add ?_
  have hIoo_nhds : Ioo 0 T ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  have hspatial : Tendsto (fun h : ℝ ↦ h⁻¹ • (u (s + h, γ (s + h)) - u (s + h, γ s)))
      (𝓝[≠] 0) (𝓝 (deriv (fun y ↦ u (s, y)) (γ s) * v)) := by
    have hcont_ux : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u (q.1, y)) q.2) (s, γ s) :=
      hu.continuousOn_spaceDeriv.continuousAt
        (Filter.mem_of_superset (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hs, trivial⟩)
          (prod_mono Ioo_subset_Icc_self Subset.rfl))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hγ_tend : Tendsto (fun h : ℝ ↦ γ (s + h)) (𝓝[≠] 0) (𝓝 (γ s)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h * (h⁻¹ • (γ (s + h) - γ s))) (𝓝[≠] 0) (𝓝 (0 * v)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hγ
      rw [zero_mul] at h0
      have heq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), γ (s + h) = γ s + h * (h⁻¹ • (γ (s + h) - γ s)) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        simp only [smul_eq_mul]
        field_simp [hh]; ring
      simpa using (tendsto_const_nhds.add h0).congr' (heq.mono fun _ h ↦ h.symm)
    let δ₁ : ℝ := ε / (2 * (|v| + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_ux δ₁ hδ₁
    have h_s_mem : ∀ᶠ h in 𝓝[≠] (0 : ℝ), s + h ∈ Ioo 0 T := by
      have htend : Tendsto (fun h : ℝ ↦ s + h) (𝓝[≠] 0) (𝓝 s) := by
        have hc : Continuous (fun h : ℝ ↦ s + h) := continuous_const.add continuous_id
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (0 : ℝ))
      exact htend.eventually hIoo_nhds
    have h_h_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < r := by
      have : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_abs.tendsto (0 : ℝ))
      exact this.eventually (gt_mem_nhds hr_pos)
    have h_γ_near : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |γ (s + h) - γ s| < r := by
      have hc : Continuous (fun y : ℝ ↦ |y - γ s|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      have htend : Tendsto (fun h : ℝ ↦ |γ (s + h) - γ s|) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Function.comp_def] using (hc.tendsto (γ s)).comp hγ_tend
      exact htend.eventually (gt_mem_nhds hr_pos)
    have h_slope_near : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        |h⁻¹ * (γ (s + h) - γ s) - v| <
          min 1 (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) := by
      have hmin : 0 < min 1 (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) :=
        lt_min zero_lt_one (by positivity)
      exact (Metric.tendsto_nhds.mp hγ _ hmin).mono fun h hh ↦ by
        simpa [Real.dist_eq, smul_eq_mul] using hh
    filter_upwards [self_mem_nhdsWithin, h_s_mem, h_h_small, h_γ_near, h_slope_near] with
      h (hh : h ≠ 0) hs_h hh_r hγ_r hslope
    have hs_h_Icc : s + h ∈ Icc 0 T := Ioo_subset_Icc_self hs_h
    have hslope_1 : |h⁻¹ * (γ (s + h) - γ s) - v| < 1 := lt_of_lt_of_le hslope (min_le_left _ _)
    have hslope_2 : |h⁻¹ * (γ (s + h) - γ s) - v| <
        ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1)) :=
      lt_of_lt_of_le hslope (min_le_right _ _)
    have hslope_bdd : |h⁻¹ * (γ (s + h) - γ s)| ≤ |v| + 1 := by
      have := abs_sub_abs_le_abs_sub (h⁻¹ * (γ (s + h) - γ s)) v
      linarith
    have hex_mvt : ∃ ξ : ℝ, |ξ - γ s| ≤ |γ (s + h) - γ s| ∧
        u (s + h, γ (s + h)) - u (s + h, γ s) =
          deriv (fun y ↦ u (s + h, y)) ξ * (γ (s + h) - γ s) := by
      rcases lt_trichotomy (γ s) (γ (s + h)) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun y ↦ u (s + h, y)) hlt
          (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).differentiableWithinAt)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
          linarith [hξ.2]
        · have hne : γ (s + h) - γ s ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hne] at hmvt
          linarith
      · exact ⟨γ s, by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun y ↦ u (s + h, y)) hgt
          (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).differentiableWithinAt)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hξ.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
          linarith [hξ.1]
        · have hne : γ s - γ (s + h) ≠ 0 := sub_ne_zero.mpr hgt.ne'
          field_simp [hne] at hmvt
          linarith
    obtain ⟨ξ, hξ_dist, hmvt⟩ := hex_mvt
    have hdist_q : dist (s + h, ξ) (s, γ s) < r := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hh_r)
        (lt_of_le_of_lt (by simpa [Real.dist_eq] using hξ_dist) hγ_r)
    have hux_close : |deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)| < δ₁ := by
      simpa [Real.dist_eq] using hr hdist_q
    rw [Real.dist_eq, smul_eq_mul, hmvt]
    have hsplit : h⁻¹ * (deriv (fun y ↦ u (s + h, y)) ξ * (γ (s + h) - γ s)) -
        deriv (fun y ↦ u (s, y)) (γ s) * v =
        (deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
          (h⁻¹ * (γ (s + h) - γ s)) +
        deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v) := by ring
    rw [hsplit]
    have h1 : |(deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
        (h⁻¹ * (γ (s + h) - γ s))| < ε / 2 := by
      rw [abs_mul]
      calc |deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)| *
              |h⁻¹ * (γ (s + h) - γ s)|
          ≤ |deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)| * (|v| + 1) :=
            mul_le_mul_of_nonneg_left hslope_bdd (abs_nonneg _)
        _ < δ₁ * (|v| + 1) := mul_lt_mul_of_pos_right hux_close (by positivity)
        _ = ε / 2 := by dsimp [δ₁]; field_simp [show |v| + 1 ≠ 0 by positivity]
    have h2 : |deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v)| < ε / 2 := by
      rw [abs_mul]
      calc |deriv (fun y ↦ u (s, y)) (γ s)| * |h⁻¹ * (γ (s + h) - γ s) - v|
          ≤ (|deriv (fun y ↦ u (s, y)) (γ s)| + 1) * |h⁻¹ * (γ (s + h) - γ s) - v| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|deriv (fun y ↦ u (s, y)) (γ s)| + 1) *
              (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) :=
            mul_lt_mul_of_pos_left hslope_2 (by positivity)
        _ = ε / 2 := by field_simp [show |deriv (fun y ↦ u (s, y)) (γ s)| + 1 ≠ 0 by positivity]
    calc |(deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
            (h⁻¹ * (γ (s + h) - γ s)) +
            deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v)|
        ≤ |(deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
            (h⁻¹ * (γ (s + h) - γ s))| +
          |deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact hspatial

/-- **Maximum principle for classical $W^{2,\infty}$ local conservation law solutions**:
if $u$ is a classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solution of
$\partial_t u + \partial_x((V_1 \circ V_2)(u)\,u) = 0$ with initial data
$u^0 \in W^{2,\infty}(\mathbb{R})$ and $V_1, V_2 \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$,
then for every $(t, x) \in [0, T] \times \mathbb{R}$,
$$\inf u^0 \le u(t, x) \le \sup u^0.$$ -/
theorem IsLocalConservationSolution.mem_Icc_of_memW2Infty
    {V₁ V₂ u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀) (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hu : IsLocalConservationSolution V₁ V₂ u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    u (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.2.1 x]
    exact ⟨initialDataInf_le hu₀ x, le_initialDataSup hu₀ x⟩
  have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht.2
  let f : ℝ → ℝ := fun v ↦ V₁ (V₂ v) * v
  have hf_cd : ContDiff ℝ 2 f := (hV₁.contDiff.comp hV₂.contDiff).mul contDiff_id
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  have hf'_cd : ContDiff ℝ 1 (deriv f) := hf_cd.deriv' (n := 1)
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_cd.differentiable one_ne_zero
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_cd.continuous_deriv le_rfl
  obtain ⟨M₀, M₁, _, hb⟩ := hu.1.hasBounds
  have hne_M₀ : (Icc (-M₀) M₀).Nonempty := ⟨0, neg_nonpos.mpr hb.M₀_nonneg, hb.M₀_nonneg⟩
  obtain ⟨ξ₀, _, hmax_f''⟩ := isCompact_Icc.exists_isMaxOn hne_M₀
    (continuous_abs.comp hf''_cont).continuousOn
  let Lf' : ℝ := |deriv (deriv f) ξ₀|
  have hLf'_nn : 0 ≤ Lf' := abs_nonneg _
  have hf'_lip : ∀ a ∈ Icc (-M₀) M₀, ∀ b ∈ Icc (-M₀) M₀,
      |deriv f a - deriv f b| ≤ Lf' * |a - b| := by
    intro a ha b hb_mem
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv f) (f' := deriv (deriv f))
        (fun z _ ↦ hf'_diff.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hmax_f'' hz)
        (convex_Icc (-M₀) M₀) hb_mem ha
  let F : ℝ → ℝ → ℝ := fun s y ↦ deriv f (u (s, y))
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ) :=
    hf'_diff.continuous.comp_continuousOn hu.1.continuousOn
  have hF_lip : ∀ s ∈ Icc 0 T, ∀ y z : ℝ, ‖F s y - F s z‖ ≤ (Lf' * M₁) * ‖y - z‖ := by
    intro s hs y z
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have huy : u (s, y) ∈ Icc (-M₀) M₀ := abs_le.mp (hb.val_le s hs y)
    have huz : u (s, z) ∈ Icc (-M₀) M₀ := abs_le.mp (hb.val_le s hs z)
    have hu_lip : |u (s, y) - u (s, z)| ≤ M₁ * |y - z| := by
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun w ↦ u (s, w)) (f' := fun w ↦ deriv (fun w' ↦ u (s, w')) w)
          (fun w _ ↦ (hu.1.differentiableAt_space s hs w).hasDerivAt.hasDerivWithinAt)
          (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hb.spaceDeriv_le s hs w)
          convex_univ (mem_univ z) (mem_univ y)
    calc |deriv f (u (s, y)) - deriv f (u (s, z))|
        ≤ Lf' * |u (s, y) - u (s, z)| := hf'_lip _ huy _ huz
      _ ≤ Lf' * (M₁ * |y - z|) := mul_le_mul_of_nonneg_left hu_lip hLf'_nn
      _ = (Lf' * M₁) * |y - z| := by ring
  let γ : ℝ → ℝ := ODE.nonautFlow F 0 T t x
  have hγ_init : γ t = x := ODE.nonautFlow_init F ht x
  have hγ_cont : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow ht hF_cont hF_lip x
  have hqsol : TauCeti.PDE.IsQuasilinearTransportSolution f (Icc 0 T) univ u :=
    (TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution hf_diff
      (fun s hs y _ ↦ hu.1.differentiableAt_space s hs y)).mp hu.2.2
  have hφ_cont : ContinuousOn (fun s ↦ u (s, γ s)) (Icc 0 t) :=
    (hu.1.continuousOn.comp (continuousOn_id.prodMk hγ_cont)
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono (Icc_subset_Icc_right ht.2)
  have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ ↦ u (τ, γ τ)) 0 s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hγ_d : HasDerivAt γ (F s (γ s)) s :=
      ODE.hasDerivAt_nonautFlow ht hF_cont hF_lip x hsT
    have hd := hasDerivAt_comp_char hu.1 hsT hγ_d
    have hpde := (TauCeti.PDE.isQuasilinearTransportSolution_iff.mp hqsol s
      (Ioo_subset_Icc_self hsT) (γ s) (mem_univ _)).2.2.2
    have hzero : deriv (fun τ ↦ u (τ, γ s)) s +
        deriv (fun y ↦ u (s, y)) (γ s) * F s (γ s) = 0 := by
      dsimp only [F]
      linarith
    rwa [hzero] at hd
  have hconst : u (t, γ t) = u (0, γ 0) := by
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ u (τ, γ τ)) (fun _ ↦ 0)
      ht_pos hφ_cont (fun s hs ↦ hφ_deriv s hs)
    have h0 : (u (t, γ t) - u (0, γ 0)) / (t - 0) = 0 := hslope.symm
    rw [sub_zero, div_eq_zero_iff] at h0
    rcases h0 with hdiff | ht0
    · exact hne (sub_eq_zero.mp hdiff)
    · exact ht_pos.ne' ht0
  rw [hγ_init, hu.2.1 (γ 0)] at hconst
  rw [hconst]
  exact ⟨initialDataInf_le hu₀ (γ 0), le_initialDataSup hu₀ (γ 0)⟩

/-! ### Exponential anisotropic kernel and constant-state witnesses -/

/-- The exponential anisotropic kernel $\eta_{\exp}(x) = e^x \mathbf{1}_{(-\infty, 0]}(x)$. -/
def expKernel : ℝ → ℝ :=
  (Iic 0).indicator Real.exp

/-- Unfolding formula for `expKernel`. -/
theorem expKernel_def : expKernel = (Iic 0).indicator Real.exp := by rfl

/-- The exponential kernel `expKernel` satisfies the anisotropic kernel condition. -/
theorem isAnisotropicKernel_expKernel : IsAnisotropicKernel expKernel where
  integrable := (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  bounded := ⟨1, fun x ↦ by
    by_cases hx : x ≤ 0
    · simp [expKernel, indicator_of_mem (mem_Iic.mpr hx), abs_of_pos (Real.exp_pos x),
        Real.exp_le_one_iff.mpr hx]
    · simp [expKernel, indicator_of_notMem (by simp [hx] : x ∉ Iic (0 : ℝ))]⟩
  support_nonpos := fun x hx ↦ indicator_of_notMem (notMem_Iic.mpr hx) Real.exp
  integral_eq_one := by
    rw [expKernel, integral_indicator measurableSet_Iic, integral_exp_Iic_zero]
  nonneg := fun x ↦ indicator_nonneg (fun y _ ↦ (Real.exp_pos y).le) x
  monotoneOn_nonpos := fun x hx y hy hxy ↦ by
    simp only [expKernel, indicator_of_mem hx, indicator_of_mem hy]
    exact Real.exp_le_exp.mpr hxy

/-- The exponential kernel `expKernel` has finite first moment. -/
theorem hasFiniteFirstMoment_expKernel : HasFiniteFirstMoment expKernel := by
  have hint : IntegrableOn (fun z : ℝ ↦ 2 * Real.exp ((1 / 2) * z)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul 2
  have hdom : Integrable (fun x : ℝ ↦ (Iic 0).indicator (fun z ↦ 2 * Real.exp ((1 / 2) * z)) x)
      volume :=
    hint.integrable_indicator measurableSet_Iic
  refine hdom.mono' ?_ ?_
  · exact (continuous_abs.aestronglyMeasurable).mul
      isAnisotropicKernel_expKernel.integrable.aestronglyMeasurable
  · filter_upwards with x
    by_cases hx : x ≤ 0
    · simp only [expKernel, indicator_of_mem (mem_Iic.mpr hx), Real.norm_eq_abs, abs_mul,
        abs_abs, abs_of_pos (Real.exp_pos x)]
      have hlin : -x ≤ 2 * Real.exp (-x / 2) := by
        have h1 : -x / 2 + 1 ≤ Real.exp (-x / 2) := Real.add_one_le_exp (-x / 2)
        linarith
      calc |x| * Real.exp x = (-x) * Real.exp x := by rw [abs_of_nonpos hx]
        _ ≤ (2 * Real.exp (-x / 2)) * Real.exp x :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos x).le
        _ = 2 * Real.exp ((1 / 2) * x) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    · simp [expKernel, indicator_of_notMem (by simp [hx] : x ∉ Iic (0 : ℝ))]

/-- Constant functions are global classical solutions of the local conservation law. -/
theorem isLocalConservationSolution_const (V₁ V₂ : ℝ → ℝ) (c T : ℝ) :
    IsLocalConservationSolution V₁ V₂ (fun _ ↦ c) T (fun _ ↦ c) := by
  refine ⟨memW2InftySpacetime_const T c, fun _ ↦ rfl,
    TauCeti.PDE.isClassicalConservationSolution_iff.mpr ?_⟩
  intro t _ x _
  have ht : HasDerivAt (fun _ : ℝ ↦ c) 0 t := hasDerivAt_const t c
  have hx : HasDerivAt (fun _ : ℝ ↦ V₁ (V₂ c) * c) 0 x := hasDerivAt_const x _
  exact ⟨ht.differentiableAt, hx.differentiableAt, by simp [ht.deriv, hx.deriv]⟩

/-- Constant functions are global classical solutions of the nonlocal conservation law for every
anisotropic kernel $\eta$ and $\varepsilon > 0$. -/
theorem isNonlocalConservationSolution_const (V₁ V₂ : ℝ → ℝ) {η : ℝ → ℝ}
    (hη : IsAnisotropicKernel η) {ε : ℝ} (hε : 0 < ε) (c T : ℝ) :
    IsNonlocalConservationSolution V₁ V₂ η ε (fun _ ↦ c) T (fun _ ↦ c) := by
  refine ⟨memW2InftySpacetime_const T c, fun _ ↦ rfl, fun t _ x ↦ ?_⟩
  have hconv : ∀ y : ℝ,
      spatialConv (fun _ ↦ V₂ c) (rescaledKernel η ε) t y = V₂ c := by
    intro y
    rw [spatialConv_apply, integral_const_mul]
    have hsub : ∫ z, rescaledKernel η ε (y - z) = ∫ w, rescaledKernel η ε w := by
      simpa using integral_sub_left_eq_self (rescaledKernel η ε) volume y
    rw [hsub, integral_rescaledKernel hε, hη.integral_eq_one, mul_one]
  have hflux : (fun y ↦ V₁ (spatialConv (fun _ ↦ V₂ c) (rescaledKernel η ε) t y) * c) =
      fun _ ↦ V₁ (V₂ c) * c := by
    ext y; rw [hconv y]
  rw [hflux]
  exact ⟨differentiableAt_const _, by simp [deriv_const]⟩

end ConservationLaw

end
