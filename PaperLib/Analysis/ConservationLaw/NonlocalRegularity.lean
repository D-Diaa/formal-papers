module

public import PaperLib.Analysis.ConservationLaw.NonlocalScalar
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ConservationLaw.AnisotropicKernelCalc
import PaperLib.Analysis.ConservationLaw.CharacteristicFlowCalc
import PaperLib.Analysis.ConservationLaw.LinearTransportFlow
import PaperLib.Analysis.ConservationLaw.NonlocalPicard
import PaperLib.Analysis.ConservationLaw.VelocityCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform $W^{2,\infty}$ Regularity and Existence for Nonlocal Scalar Conservation Laws

This module proves global existence, uniform $W^{2,\infty}([0, T] \times \mathbb{R})$ regularity
bounds independent of the kernel derivative $\eta'$ (depending on $\eta$ solely through an
$L^\infty$ bound $M_\eta \ge \|\eta\|_\infty$), and the exact maximum principle
$u_\varepsilon(t, x) \in [\inf u^0, \sup u^0]$ for the one-dimensional nonlocal scalar
conservation law
$$\partial_t u_\varepsilon(t, x) +
\partial_x\bigl(V_1\bigl((V_2(u_\varepsilon) * \eta_\varepsilon)(t, x)\bigr)\,
u_\varepsilon(t, x)\bigr) = 0, \qquad u_\varepsilon(0, x) = u^0(x),$$
under standard Lean axioms.

The proof combines:
1. A two-stage time-weighted $C^{1,1}_x$ invariant-ball induction for the smooth-cutoff nonlocal
   Picard iterates $v_n = \Phi_{\mathrm{sm}}^n(u^0)$ using the Stieltjes second-derivative
   calculus of `PaperLib.Analysis.ConservationLaw.AnisotropicKernelCalc` and the weighted
   spatial Lipschitz estimates of `PaperLib.Analysis.ConservationLaw.LinearTransportFlow`;
2. Identification of the smooth-cutoff Picard fixed point with the clamped-velocity fixed point
   via `ConservationLaw.nonlocalPicard_mem_Icc`, `ConservationLaw.nonlocalPicardStep_congr_vel`,
   and `ConservationLaw.eq_of_fixedPoint_nonlocalPicard`, followed by the Landau–Kolmogorov
   uniform-limit differentiation lemma `ConservationLaw.hasDerivAt_of_uniform_limit_c11`;
3. Two-sided linear time extension `ConservationLaw.extendTimeLinear`, PDE verification along
   characteristics via `ConservationLaw.hasDerivWithinAt_linearTransportSol_time`, and explicit
   $\eta$-independent estimates for all seven bounds of `ConservationLaw.HasW2InftyBounds`.

## Main declarations

* `ConservationLaw.exists_nonlocal_w2Infty_solution_uniform`: uniform
  $W^{2,\infty}([0, T] \times \mathbb{R})$ existence, $\eta'$-independent bounds
  `HasW2InftyBounds T uε M₀ M₁ M₂`, and exact $[\inf u^0, \sup u^0]$ maximum principle for all
  anisotropic kernels $\eta$ with $\|\eta\|_\infty \le M_\eta$.
* `ConservationLaw.exists_nonlocal_w2Infty_solution`: single-kernel existence and maximum
  principle corollary.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter Function MeasureTheory Set Topology

/-! ### 1. Private calculus and algebraic helpers -/

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ ξ : ℝ, |deriv f ξ| ≤ C)
    (x y : ℝ) : |f y - f x| ≤ C * |y - x| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f)
      (fun z _ ↦ (hf z).hasDerivAt.hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hderiv z)
      convex_univ (mem_univ x) (mem_univ y)

private lemma abs_sub_le_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b C : ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hbdd : ∀ t ∈ Icc a b, |f' t| ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    |f t₂ - f t₁| ≤ C * |t₂ - t₁| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hbdd z hz)
      (convex_Icc a b) ht₁ ht₂

private lemma abs_deriv_le_of_lip {f : ℝ → ℝ} {d C x : ℝ}
    (hd : HasDerivAt f d x) (hlip : ∀ y z, |f y - f z| ≤ C * |y - z|) :
    |d| ≤ C := by
  have htend : Tendsto (fun h : ℝ ↦ |h⁻¹ • (f (x + h) - f x)|) (𝓝[≠] 0) (𝓝 |d|) :=
    continuous_abs.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [smul_eq_mul, abs_mul, abs_inv]
  have h1 : |f (x + h) - f x| ≤ C * |h| := by
    simpa [add_sub_cancel_left] using hlip (x + h) x
  calc |h|⁻¹ * |f (x + h) - f x|
      ≤ |h|⁻¹ * (C * |h|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
    _ = C := by field_simp [abs_ne_zero.mpr hh]

private lemma abs_mul_sub_mul_le' {p₁ p₂ q₁ q₂ P Q : ℝ}
    (hp₂ : |p₂| ≤ P) (hq₁ : |q₁| ≤ Q) :
    |p₁ * q₁ - p₂ * q₂| ≤ |p₁ - p₂| * Q + P * |q₁ - q₂| := by
  have heq : p₁ * q₁ - p₂ * q₂ = (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) := by ring
  rw [heq]
  calc |(p₁ - p₂) * q₁ + p₂ * (q₁ - q₂)|
      ≤ |(p₁ - p₂) * q₁| + |p₂ * (q₁ - q₂)| := abs_add_le _ _
    _ = |p₁ - p₂| * |q₁| + |p₂| * |q₁ - q₂| := by rw [abs_mul, abs_mul]
    _ ≤ |p₁ - p₂| * Q + P * |q₁ - q₂| :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hp₂ (abs_nonneg _))

private lemma abs_sq_sub_sq_le' {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ 2 - b ^ 2| ≤ 2 * M * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  have hsum : |a + b| ≤ 2 * M :=
    (abs_add_le a b).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma integral_exp_mul_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.exp (μ * τ) ≤ Real.exp (μ * t) / μ := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ Real.exp (μ * s) / μ) (Real.exp (μ * τ)) τ := fun τ _ ↦ by
    have h1 := ((hasDerivAt_id τ).const_mul μ).exp.div_const μ
    simpa [mul_div_cancel_right₀ _ hμ.ne'] using h1
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (μ * τ)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
  have hpos : 0 < 1 / μ := one_div_pos.mpr hμ
  linarith

private lemma continuous_slice {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦ u (s, z)) :=
  continuousOn_univ.mp
    (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun z _ ↦ ⟨hs, mem_univ z⟩)

private lemma continuous_of_lip {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |f y - f x| ≤ L * |y - x|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    change |f x - f y| ≤ L * |x - y|
    simpa [abs_sub_comm] using hlip y x).continuous

/-! ### 2. Nonlocal velocity, divergence, and second-derivative field calculus -/

/-- Spatial derivative of `nonlocalDiv`:
$$c[u](s, y) = V_1''(w(y))\,(w'(y))^2 + V_1'(w(y))\,w''(y),
  \qquad w(y) = (V_2(u(s, \cdot)) * \eta_\varepsilon)(y).$$ -/
private def nonlocalDivDeriv (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) (s y : ℝ) : ℝ :=
  let w := anisoConv η ε (fun z ↦ V₂ (u (s, z)))
  deriv (deriv V₁) (w y) * (deriv w y) ^ 2 + deriv V₁ (w y) * deriv (deriv w) y

private lemma continuousOn_nonlocalVel' {V₁ V₂ η : ℝ → ℝ} {ε T B₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (nonlocalVel V₁ V₂ η ε u)) (Icc 0 T ×ˢ univ) := by
  have hw := continuousOn_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  exact (hV₁.continuous.comp_continuousOn hw).congr fun q _ ↦ by
    simp [uncurry, nonlocalVel_apply]

private lemma continuousOn_nonlocalDiv' {V₁ V₂ η : ℝ → ℝ} {ε T B₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (nonlocalDiv V₁ V₂ η ε u)) (Icc 0 T ×ˢ univ) := by
  have hw := continuousOn_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  have hdw := continuousOn_deriv_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  exact ((hV₁.continuous_deriv.comp_continuousOn hw).mul hdw).congr fun q _ ↦ by
    simp [uncurry, nonlocalDiv_apply]

private lemma hasDerivAt_nonlocalVel' {V₁ V₂ η : ℝ → ℝ} {ε T B₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    HasDerivAt (nonlocalVel V₁ V₂ η ε u s) (nonlocalDiv V₁ V₂ η ε u s y) y := by
  have hf_cont : Continuous (fun z ↦ V₂ (u (s, z))) :=
    hV₂_cont.comp (continuous_slice hu_cont hs)
  have hw_hd := hasDerivAt_anisoConv hη hε hf_cont (fun _ ↦ hV₂_bdd _) y
  have hw_hd' : HasDerivAt (anisoConv η ε (fun z ↦ V₂ (u (s, z))))
      (deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y) y :=
    hw_hd.differentiableAt.hasDerivAt
  have hcomp := (hV₁.differentiable (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y)).hasDerivAt.comp
    y hw_hd'
  simpa only [Function.comp_def, nonlocalVel_def, nonlocalDiv_apply] using hcomp

private lemma abs_nonlocalDiv_le' {V₁ V₂ η : ℝ → ℝ} {ε M_η T A₁ B₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    |nonlocalDiv V₁ V₂ η ε u s y| ≤ A₁ * (2 * B₀ * (M_η / ε)) := by
  have hf_cont : Continuous (fun z ↦ V₂ (u (s, z))) :=
    hV₂_cont.comp (continuous_slice hu_cont hs)
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hA₁ 0)
  rw [nonlocalDiv_apply, abs_mul]
  exact mul_le_mul (hA₁ _) (abs_deriv_anisoConv_le hη hε hMη hf_cont (fun _ ↦ hV₂_bdd _) y)
    (abs_nonneg _) hA₁_nn

private lemma abs_nonlocalVel_sub_le' {V₁ V₂ η : ℝ → ℝ} {ε M_η T A₁ B₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) (y z : ℝ) :
    |nonlocalVel V₁ V₂ η ε u s y - nonlocalVel V₁ V₂ η ε u s z| ≤
      A₁ * (2 * B₀ * (M_η / ε)) * |y - z| := by
  have hderiv : ∀ w, HasDerivAt (nonlocalVel V₁ V₂ η ε u s) (nonlocalDiv V₁ V₂ η ε u s w) w :=
    hasDerivAt_nonlocalVel' hV₁ hV₂_cont hV₂_bdd hη hε hu_cont hs
  have hbdd : ∀ w, |nonlocalDiv V₁ V₂ η ε u s w| ≤ A₁ * (2 * B₀ * (M_η / ε)) :=
    abs_nonlocalDiv_le' hA₁ hV₂_cont hV₂_bdd hη hMη hε hu_cont hs
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hderiv w).hasDerivWithinAt)
      (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hbdd w)
      convex_univ (mem_univ z) (mem_univ y)

private lemma abs_nonlocalDiv_sub_le' {V₁ V₂ η : ℝ → ℝ} {ε M_η T A₁ A₂ B₀ B₁ L : ℝ}
    {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₀)
    (hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hu_lip : ∀ x y, |u (s, y) - u (s, x)| ≤ L * |y - x|) (x y : ℝ) :
    |nonlocalDiv V₁ V₂ η ε u s y - nonlocalDiv V₁ V₂ η ε u s x| ≤
      (A₂ * (2 * B₀ * (M_η / ε)) ^ 2 + A₁ * (2 * B₁ * (M_η / ε)) * L) * |y - x| := by
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hA₁ 0)
  have hA₂_nn : 0 ≤ A₂ := (abs_nonneg _).trans (hA₂ 0)
  have hB₁_nn : 0 ≤ B₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  set f : ℝ → ℝ := fun z ↦ V₂ (u (s, z))
  have hf_cont : Continuous f := hV₂_cont.comp (continuous_slice hu_cont hs)
  have hf_bdd : ∀ z, |f z| ≤ B₀ := fun z ↦ hV₂_bdd _
  have hf_lip : ∀ z w, |f z - f w| ≤ (B₁ * L) * |z - w| := fun z w ↦ by
    calc |V₂ (u (s, z)) - V₂ (u (s, w))|
        ≤ B₁ * |u (s, z) - u (s, w)| := hV₂_lip _ _
      _ ≤ B₁ * (L * |z - w|) := mul_le_mul_of_nonneg_left (hu_lip w z) hB₁_nn
      _ = (B₁ * L) * |z - w| := by ring
  set w : ℝ → ℝ := anisoConv η ε f
  have hw_diff : Differentiable ℝ w := fun z ↦
    (hasDerivAt_anisoConv hη hε hf_cont hf_bdd z).differentiableAt
  have hw_deriv_le : ∀ z, |deriv w z| ≤ 2 * B₀ * (M_η / ε) :=
    abs_deriv_anisoConv_le hη hε hMη hf_cont hf_bdd
  have hw_lip : |w y - w x| ≤ (2 * B₀ * (M_η / ε)) * |y - x| :=
    abs_sub_le_of_abs_deriv_le hw_diff hw_deriv_le x y
  have hV₁'_lip : |deriv V₁ (w y) - deriv V₁ (w x)| ≤ A₂ * |w y - w x| :=
    abs_sub_le_of_abs_deriv_le hV₁.differentiable_deriv hA₂ (w x) (w y)
  have hdw_lip : |deriv w y - deriv w x| ≤ 2 * (B₁ * L) * (M_η / ε) * |y - x| :=
    abs_deriv_anisoConv_lip hη hε hMη hf_cont hf_bdd hf_lip x y
  rw [nonlocalDiv_apply, nonlocalDiv_apply]
  have h1 : |deriv V₁ (w y) - deriv V₁ (w x)| ≤ A₂ * (2 * B₀ * (M_η / ε)) * |y - x| :=
    hV₁'_lip.trans ((mul_le_mul_of_nonneg_left hw_lip hA₂_nn).trans_eq (by ring))
  have hR_nn : 0 ≤ 2 * B₀ * (M_η / ε) := (abs_nonneg _).trans (hw_deriv_le 0)
  calc |deriv V₁ (w y) * deriv w y - deriv V₁ (w x) * deriv w x|
      ≤ |deriv V₁ (w y) - deriv V₁ (w x)| * (2 * B₀ * (M_η / ε)) +
          A₁ * |deriv w y - deriv w x| :=
        abs_mul_sub_mul_le' (hA₁ (w x)) (hw_deriv_le y)
    _ ≤ (A₂ * (2 * B₀ * (M_η / ε)) * |y - x|) * (2 * B₀ * (M_η / ε)) +
          A₁ * (2 * (B₁ * L) * (M_η / ε) * |y - x|) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hR_nn) (mul_le_mul_of_nonneg_left hdw_lip hA₁_nn)
    _ = (A₂ * (2 * B₀ * (M_η / ε)) ^ 2 + A₁ * (2 * B₁ * (M_η / ε)) * L) * |y - x| := by ring

private lemma deriv_comp_slice {V₂ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {s : ℝ}
    (hV₂ : MemW3InftyGlobal V₂) (hu_diff : Differentiable ℝ (fun z ↦ u (s, z))) (z : ℝ) :
    HasDerivAt (fun y ↦ V₂ (u (s, y)))
      (deriv V₂ (u (s, z)) * deriv (fun y ↦ u (s, y)) z) z :=
  (hV₂.differentiable (u (s, z))).hasDerivAt.comp z (hu_diff z).hasDerivAt

private lemma slice_comp_c1_bounds {V₂ : ℝ → ℝ} {T B₁ S₁ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₂ : MemW3InftyGlobal V₂) (hB₁ : ∀ r, |deriv V₂ r| ≤ B₁)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ u (s, z)))
    (hu_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ))
    (hu_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ u (s, y)) z| ≤ S₁)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Differentiable ℝ (fun z ↦ V₂ (u (s, z))) ∧
    deriv (fun z ↦ V₂ (u (s, z))) = (fun z ↦ deriv V₂ (u (s, z)) * deriv (fun w ↦ u (s, w)) z) ∧
    Continuous (deriv (fun z ↦ V₂ (u (s, z)))) ∧
    (∀ z, |deriv (fun y ↦ V₂ (u (s, y))) z| ≤ B₁ * S₁) := by
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hf_diff : Differentiable ℝ (fun z ↦ V₂ (u (s, z))) := fun z ↦
    (deriv_comp_slice hV₂ (hu_diff s hs) z).differentiableAt
  have hf_deriv_eq : deriv (fun z ↦ V₂ (u (s, z))) =
      fun z ↦ deriv V₂ (u (s, z)) * deriv (fun w ↦ u (s, w)) z := by
    ext z; exact (deriv_comp_slice hV₂ (hu_diff s hs) z).deriv
  have hf'_cont : Continuous (deriv (fun z ↦ V₂ (u (s, z)))) := by
    rw [hf_deriv_eq]
    exact (hV₂.continuous_deriv.comp (continuous_slice hu_cont hs)).mul
      (continuous_slice hu_dx_cont hs)
  have hf'_bdd : ∀ z, |deriv (fun y ↦ V₂ (u (s, y))) z| ≤ B₁ * S₁ := fun z ↦ by
    rw [hf_deriv_eq, abs_mul]
    exact mul_le_mul (hB₁ _) (hu_dx_bdd s hs z) (abs_nonneg _) hB₁_nn
  exact ⟨hf_diff, hf_deriv_eq, hf'_cont, hf'_bdd⟩

private lemma hasDerivAt_nonlocalDiv' {V₁ V₂ η : ℝ → ℝ} {ε T B₀ B₁ S₁ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂ : MemW3InftyGlobal V₂)
    (hB₀ : ∀ r, |V₂ r| ≤ B₀) (hB₁ : ∀ r, |deriv V₂ r| ≤ B₁)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ u (s, z)))
    (hu_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ))
    (hu_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ u (s, y)) z| ≤ S₁)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    HasDerivAt (nonlocalDiv V₁ V₂ η ε u s) (nonlocalDivDeriv V₁ V₂ η ε u s y) y := by
  obtain ⟨hf_diff, _, hf'_cont, hf'_bdd⟩ :=
    slice_comp_c1_bounds hV₂ hB₁ hu_cont hu_diff hu_dx_cont hu_dx_bdd hs
  set w : ℝ → ℝ := anisoConv η ε (fun z ↦ V₂ (u (s, z)))
  have hw_hd : HasDerivAt w (deriv w y) y :=
    (hasDerivAt_anisoConv hη hε hf_diff.continuous (fun _ ↦ hB₀ _) y).differentiableAt.hasDerivAt
  have hdw_hd : HasDerivAt (deriv w) (deriv (deriv w) y) y :=
    (hasDerivAt_deriv_anisoConv hη hε hf_diff hf'_cont (fun _ ↦ hB₀ _) hf'_bdd
      y).differentiableAt.hasDerivAt
  have hV₁'_hd : HasDerivAt (fun z ↦ deriv V₁ (w z))
      (deriv (deriv V₁) (w y) * deriv w y) y :=
    (hV₁.differentiable_deriv (w y)).hasDerivAt.comp y hw_hd
  have hfun : nonlocalDiv V₁ V₂ η ε u s = fun z ↦ deriv V₁ (w z) * deriv w z := by
    ext z; exact nonlocalDiv_apply V₁ V₂ η ε u s z
  rw [hfun]
  exact (hV₁'_hd.mul hdw_hd).congr_deriv (by simp only [nonlocalDivDeriv]; ring)

private lemma continuousOn_nonlocalDivDeriv {V₁ V₂ η : ℝ → ℝ} {ε T B₀ B₁ S₁ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂ : MemW3InftyGlobal V₂)
    (hB₀ : ∀ r, |V₂ r| ≤ B₀) (hB₁ : ∀ r, |deriv V₂ r| ≤ B₁)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ u (s, z)))
    (hu_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ))
    (hu_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ u (s, y)) z| ≤ S₁) :
    ContinuousOn (uncurry (nonlocalDivDeriv V₁ V₂ η ε u)) (Icc 0 T ×ˢ univ) := by
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  set F : ℝ × ℝ → ℝ := fun q ↦ V₂ (u q)
  have hF_cont : ContinuousOn F (Icc 0 T ×ˢ univ) := hV₂.continuous.comp_continuousOn hu_cont
  have hF_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ F (s, z)) := fun s hs z ↦
    (deriv_comp_slice hV₂ (hu_diff s hs) z).differentiableAt
  have hF_dx_eq : ∀ q ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      deriv (fun z ↦ F (q.1, z)) q.2 =
        deriv V₂ (u q) * deriv (fun z ↦ u (q.1, z)) q.2 := fun q hq ↦
    (deriv_comp_slice hV₂ (hu_diff q.1 hq.1) q.2).deriv
  have hF_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ F (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ) :=
    ((hV₂.continuous_deriv.comp_continuousOn hu_cont).mul hu_dx_cont).congr hF_dx_eq
  have hF_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ F (s, y)) z| ≤ B₁ * S₁ := fun s hs z ↦ by
    rw [hF_dx_eq (s, z) ⟨hs, mem_univ _⟩, abs_mul]
    exact mul_le_mul (hB₁ _) (hu_dx_bdd s hs z) (abs_nonneg _) hB₁_nn
  have hw := continuousOn_spatialConv_rescaled hη hε hF_cont (fun _ _ _ ↦ hB₀ _)
  have hdw := continuousOn_deriv_spatialConv_rescaled hη hε hF_cont (fun _ _ _ ↦ hB₀ _)
  have hd2w := continuousOn_deriv2_spatialConv_rescaled hη hε (fun _ _ _ ↦ hB₀ _)
    hF_diff hF_dx_cont hF_dx_bdd
  exact (((hV₁.continuous_deriv2.comp_continuousOn hw).mul (hdw.pow 2)).add
    ((hV₁.continuous_deriv.comp_continuousOn hw).mul hd2w)).congr fun q _ ↦ by
      simp [uncurry, nonlocalDivDeriv, F]

private lemma abs_nonlocalDivDeriv_le {V₁ V₂ η : ℝ → ℝ} {ε M_η T A₁ A₂ B₀ B₁ S₁ : ℝ}
    {u : ℝ × ℝ → ℝ}
    (hV₂ : MemW3InftyGlobal V₂)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hB₀ : ∀ r, |V₂ r| ≤ B₀) (hB₁ : ∀ r, |deriv V₂ r| ≤ B₁)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ u (s, z)))
    (hu_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ))
    (hu_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ u (s, y)) z| ≤ S₁)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    |nonlocalDivDeriv V₁ V₂ η ε u s y| ≤
      A₂ * (2 * B₀ * (M_η / ε)) ^ 2 + A₁ * (2 * (B₁ * S₁) * (M_η / ε)) := by
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hA₁ 0)
  have hA₂_nn : 0 ≤ A₂ := (abs_nonneg _).trans (hA₂ 0)
  obtain ⟨hf_diff, _, hf'_cont, hf'_bdd⟩ :=
    slice_comp_c1_bounds hV₂ hB₁ hu_cont hu_diff hu_dx_cont hu_dx_bdd hs
  set w : ℝ → ℝ := anisoConv η ε (fun z ↦ V₂ (u (s, z)))
  have hdw := abs_deriv_anisoConv_le hη hε hMη hf_diff.continuous (fun _ ↦ hB₀ _) y
  have hd2w := abs_deriv2_anisoConv_le hη hε hMη hf_diff hf'_cont (fun _ ↦ hB₀ _) hf'_bdd y
  have hsq : |(deriv w y) ^ 2| ≤ (2 * B₀ * (M_η / ε)) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdw 2
  dsimp only [nonlocalDivDeriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hA₂ _) hsq (abs_nonneg _) hA₂_nn
  · rw [abs_mul]
    exact mul_le_mul (hA₁ _) hd2w (abs_nonneg _) hA₁_nn

private lemma abs_nonlocalDivDeriv_sub_le {V₁ V₂ η : ℝ → ℝ}
    {ε M_η T A₁ A₂ A₃ B₀ B₁ B₂ S₁ L₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂ : MemW3InftyGlobal V₂)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁)
    (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hA₃ : ∀ ξ ξ', |deriv (deriv V₁) ξ - deriv (deriv V₁) ξ'| ≤ A₃ * |ξ - ξ'|)
    (hB₀ : ∀ r, |V₂ r| ≤ B₀)
    (hB₁ : ∀ r, |deriv V₂ r| ≤ B₁)
    (hB₂ : ∀ r, |deriv (deriv V₂) r| ≤ B₂)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ s ∈ Icc 0 T, Differentiable ℝ (fun z ↦ u (s, z)))
    (hu_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ))
    (hu_dx_bdd : ∀ s ∈ Icc 0 T, ∀ z, |deriv (fun y ↦ u (s, y)) z| ≤ S₁)
    {s : ℝ} (hs : s ∈ Icc 0 T)
    (hu_dx_lip : ∀ x y, |deriv (fun z ↦ u (s, z)) y - deriv (fun z ↦ u (s, z)) x| ≤ L₂ * |y - x|)
    (x y : ℝ) :
    |nonlocalDivDeriv V₁ V₂ η ε u s y - nonlocalDivDeriv V₁ V₂ η ε u s x| ≤
      ((A₃ * (2 * B₀ * (M_η / ε)) ^ 3 +
          3 * A₂ * (2 * B₀ * (M_η / ε)) * (2 * (B₁ * S₁) * (M_η / ε)) +
          A₁ * (2 * (B₂ * S₁ ^ 2) * (M_η / ε))) +
        (A₁ * (2 * B₁ * (M_η / ε))) * L₂) * |y - x| := by
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hA₁ 0)
  have hA₂_nn : 0 ≤ A₂ := (abs_nonneg _).trans (hA₂ 0)
  have hA₃_nn : 0 ≤ A₃ := by
    simpa using (abs_nonneg (deriv (deriv V₁) 1 - deriv (deriv V₁) 0)).trans (hA₃ 1 0)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hS₁_nn : 0 ≤ S₁ := (abs_nonneg _).trans (hu_dx_bdd s hs 0)
  set R : ℝ := M_η / ε
  set P₀ : ℝ := 2 * B₀ * R
  set P₁ : ℝ := 2 * (B₁ * S₁) * R
  set f : ℝ → ℝ := fun z ↦ V₂ (u (s, z))
  obtain ⟨hf_diff, hf_deriv_eq, hf'_cont, hf'_bdd⟩ :=
    slice_comp_c1_bounds hV₂ hB₁ hu_cont hu_diff hu_dx_cont hu_dx_bdd hs
  have hu_lip : ∀ z z', |u (s, z') - u (s, z)| ≤ S₁ * |z' - z| :=
    abs_sub_le_of_abs_deriv_le (hu_diff s hs) (hu_dx_bdd s hs)
  have hf'_lip : ∀ z z', |deriv f z - deriv f z'| ≤ (B₂ * S₁ ^ 2 + B₁ * L₂) * |z - z'| := by
    intro z z'
    rw [hf_deriv_eq]
    have h1 : |deriv V₂ (u (s, z)) - deriv V₂ (u (s, z'))| ≤ B₂ * S₁ * |z - z'| := by
      have hV₂' := abs_sub_le_of_abs_deriv_le hV₂.differentiable_deriv hB₂ (u (s, z')) (u (s, z))
      exact hV₂'.trans ((mul_le_mul_of_nonneg_left (hu_lip z' z) hB₂_nn).trans_eq (by ring))
    calc |deriv V₂ (u (s, z)) * deriv (fun w ↦ u (s, w)) z -
            deriv V₂ (u (s, z')) * deriv (fun w ↦ u (s, w)) z'|
        ≤ |deriv V₂ (u (s, z)) - deriv V₂ (u (s, z'))| * S₁ +
            B₁ * |deriv (fun w ↦ u (s, w)) z - deriv (fun w ↦ u (s, w)) z'| :=
          abs_mul_sub_mul_le' (hB₁ (u (s, z'))) (hu_dx_bdd s hs z)
      _ ≤ (B₂ * S₁ * |z - z'|) * S₁ + B₁ * (L₂ * |z - z'|) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS₁_nn)
            (mul_le_mul_of_nonneg_left (hu_dx_lip z' z) hB₁_nn)
      _ = (B₂ * S₁ ^ 2 + B₁ * L₂) * |z - z'| := by ring
  set w : ℝ → ℝ := anisoConv η ε f
  have hw_diff : Differentiable ℝ w := fun z ↦
    (hasDerivAt_anisoConv hη hε hf_diff.continuous (fun _ ↦ hB₀ _) z).differentiableAt
  have hdw_bdd : ∀ z, |deriv w z| ≤ P₀ := abs_deriv_anisoConv_le hη hε hMη hf_diff.continuous
    (fun _ ↦ hB₀ _)
  have hP₀_nn : 0 ≤ P₀ := (abs_nonneg _).trans (hdw_bdd 0)
  have hw_lip : |w y - w x| ≤ P₀ * |y - x| := abs_sub_le_of_abs_deriv_le hw_diff hdw_bdd x y
  have hdw_diff : Differentiable ℝ (deriv w) := fun z ↦
    (hasDerivAt_deriv_anisoConv hη hε hf_diff hf'_cont (fun _ ↦ hB₀ _) hf'_bdd z).differentiableAt
  have hd2w_bdd : ∀ z, |deriv (deriv w) z| ≤ P₁ :=
    abs_deriv2_anisoConv_le hη hε hMη hf_diff hf'_cont (fun _ ↦ hB₀ _) hf'_bdd
  have hP₁_nn : 0 ≤ P₁ := (abs_nonneg _).trans (hd2w_bdd 0)
  have hdw_lip : |deriv w y - deriv w x| ≤ P₁ * |y - x| :=
    abs_sub_le_of_abs_deriv_le hdw_diff hd2w_bdd x y
  have hd2w_lip : |deriv (deriv w) y - deriv (deriv w) x| ≤
      2 * (B₂ * S₁ ^ 2 + B₁ * L₂) * R * |y - x| :=
    abs_deriv2_anisoConv_lip hη hε hMη hf_diff hf'_cont (fun _ ↦ hB₀ _) hf'_bdd hf'_lip x y
  have hT1 : |deriv (deriv V₁) (w y) * (deriv w y) ^ 2 -
      deriv (deriv V₁) (w x) * (deriv w x) ^ 2| ≤
      (A₃ * P₀ ^ 3 + 2 * A₂ * P₀ * P₁) * |y - x| := by
    have hsq_bdd : |(deriv w y) ^ 2| ≤ P₀ ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdw_bdd y) 2
    have hV₁''_lip : |deriv (deriv V₁) (w y) - deriv (deriv V₁) (w x)| ≤ A₃ * P₀ * |y - x| :=
      (hA₃ (w y) (w x)).trans ((mul_le_mul_of_nonneg_left hw_lip hA₃_nn).trans_eq (by ring))
    have hsq_lip : |(deriv w y) ^ 2 - (deriv w x) ^ 2| ≤ 2 * P₀ * P₁ * |y - x| :=
      (abs_sq_sub_sq_le' (hdw_bdd y) (hdw_bdd x)).trans
        ((mul_le_mul_of_nonneg_left hdw_lip (by positivity)).trans_eq (by ring))
    calc _ ≤ |deriv (deriv V₁) (w y) - deriv (deriv V₁) (w x)| * P₀ ^ 2 +
            A₂ * |(deriv w y) ^ 2 - (deriv w x) ^ 2| :=
          abs_mul_sub_mul_le' (hA₂ (w x)) hsq_bdd
      _ ≤ (A₃ * P₀ * |y - x|) * P₀ ^ 2 + A₂ * (2 * P₀ * P₁ * |y - x|) :=
          add_le_add (mul_le_mul_of_nonneg_right hV₁''_lip (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hsq_lip hA₂_nn)
      _ = (A₃ * P₀ ^ 3 + 2 * A₂ * P₀ * P₁) * |y - x| := by ring
  have hT2 : |deriv V₁ (w y) * deriv (deriv w) y - deriv V₁ (w x) * deriv (deriv w) x| ≤
      (A₂ * P₀ * P₁ + A₁ * (2 * (B₂ * S₁ ^ 2 + B₁ * L₂) * R)) * |y - x| := by
    have hV₁'_lip : |deriv V₁ (w y) - deriv V₁ (w x)| ≤ A₂ * P₀ * |y - x| :=
      (abs_sub_le_of_abs_deriv_le hV₁.differentiable_deriv hA₂ (w x) (w y)).trans
        ((mul_le_mul_of_nonneg_left hw_lip hA₂_nn).trans_eq (by ring))
    calc _ ≤ |deriv V₁ (w y) - deriv V₁ (w x)| * P₁ +
            A₁ * |deriv (deriv w) y - deriv (deriv w) x| :=
          abs_mul_sub_mul_le' (hA₁ (w x)) (hd2w_bdd y)
      _ ≤ (A₂ * P₀ * |y - x|) * P₁ + A₁ * (2 * (B₂ * S₁ ^ 2 + B₁ * L₂) * R * |y - x|) :=
          add_le_add (mul_le_mul_of_nonneg_right hV₁'_lip hP₁_nn)
            (mul_le_mul_of_nonneg_left hd2w_lip hA₁_nn)
      _ = (A₂ * P₀ * P₁ + A₁ * (2 * (B₂ * S₁ ^ 2 + B₁ * L₂) * R)) * |y - x| := by ring
  dsimp only [nonlocalDivDeriv]
  have hsplit : (deriv (deriv V₁) (w y) * (deriv w y) ^ 2 + deriv V₁ (w y) * deriv (deriv w) y) -
      (deriv (deriv V₁) (w x) * (deriv w x) ^ 2 + deriv V₁ (w x) * deriv (deriv w) x) =
      (deriv (deriv V₁) (w y) * (deriv w y) ^ 2 - deriv (deriv V₁) (w x) * (deriv w x) ^ 2) +
      (deriv V₁ (w y) * deriv (deriv w) y - deriv V₁ (w x) * deriv (deriv w) x) := by ring
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hT1 hT2)).trans_eq (by dsimp [P₀, P₁, R]; ring)

/-! ### 3. Smooth-cutoff Picard `C^{1,1}_x` invariant-ball induction -/

/-- Explicit $\eta$-independent $C^{1,1}_x$ invariant-ball bounds $(S_1, S_2)$ for the
smooth-cutoff nonlocal Picard iteration: for every anisotropic kernel $\eta$ with
$|\eta| \le M_\eta$, every Picard iterate $v_n$ is continuous and spatially $C^{1,1}$ on
$[0, T] \times \mathbb{R}$ with $|\partial_x v_n| \le S_1$ and
$\mathrm{Lip}_x(\partial_x v_n) \le S_2$. -/
private theorem smooth_picard_iterates_c11_uniform
    {V₁ V₂ u₀ : ℝ → ℝ} {T ε M_η : ℝ}
    (hu₀ : MemW2InftyReal u₀) (hV₁ : MemW3InftyGlobal V₁) (hV₂ : MemW3InftyGlobal V₂)
    (hT : 0 < T) (hε : 0 < ε) (hM_η : 0 ≤ M_η) :
    ∃ S₁ S₂ : ℝ, 0 ≤ S₁ ∧ 0 ≤ S₂ ∧
      ∀ η : ℝ → ℝ, IsAnisotropicKernel η → (∀ x : ℝ, |η x| ≤ M_η) →
        ∀ n : ℕ,
          let vn := (nonlocalPicardStep V₁ V₂ η ε u₀ T)^[n] (fun q : ℝ × ℝ ↦ u₀ q.2)
          ContinuousOn vn (Icc 0 T ×ˢ univ) ∧
          (∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ vn (t, y))) ∧
          ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ vn (q.1, y)) q.2) (Icc 0 T ×ˢ univ) ∧
          (∀ t ∈ Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ vn (t, y)) x| ≤ S₁) ∧
          (∀ t ∈ Icc 0 T, ∀ x y : ℝ,
            |deriv (fun z ↦ vn (t, z)) y - deriv (fun z ↦ vn (t, z)) x| ≤ S₂ * |y - x|) := by
  obtain ⟨M₀, M₁, M₂, hM₀_nn, hM₁_nn, hM₂_nn, hu₀_bdd, hu₀_deriv_bdd, hu₀_deriv_lip⟩ :=
    hu₀.hasBounds
  have hu₀_lip : ∀ y z, |u₀ y - u₀ z| ≤ M₁ * |y - z| := fun y z ↦
    abs_sub_le_of_abs_deriv_le hu₀.differentiable hu₀_deriv_bdd z y
  obtain ⟨A₀, A₁, A₂, A₃, hA₀_nn, hA₁_nn, hA₂_nn, hA₃_nn, hA₀, hA₁, hA₂, hA₃⟩ := hV₁.hasBounds
  obtain ⟨B₀, B₁, B₂, _, hB₀_nn, hB₁_nn, hB₂_nn, _, hB₀, hB₁, hB₂, _⟩ := hV₂.hasBounds
  have hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₁ * |r₁ - r₂| := fun r₁ r₂ ↦
    abs_sub_le_of_abs_deriv_le hV₂.differentiable hB₁ r₂ r₁
  set R : ℝ := M_η / ε
  have hR_nn : 0 ≤ R := div_nonneg hM_η hε.le
  set C_b : ℝ := A₁ * (2 * B₀ * R)
  set c₁ : ℝ := A₂ * (2 * B₀ * R) ^ 2
  set c₂ : ℝ := A₁ * (2 * B₁ * R)
  have hCb_nn : 0 ≤ C_b := by positivity
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  set K₁ : ℝ := max M₁ (2 * (M₁ * Real.exp (2 * C_b * T) +
    M₀ * Real.exp (2 * C_b * T) * c₁ * T) + 1)
  set μ₁ : ℝ := 2 * M₀ * Real.exp (2 * C_b * T) * c₂ + 1
  have hK₁_nn : 0 ≤ K₁ := hM₁_nn.trans (le_max_left _ _)
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; positivity
  set S₁ : ℝ := K₁ * Real.exp (μ₁ * T)
  have hS₁_nn : 0 ≤ S₁ := by positivity
  set C_c : ℝ := A₂ * (2 * B₀ * R) ^ 2 + A₁ * (2 * (B₁ * S₁) * R)
  set D₁ : ℝ := A₃ * (2 * B₀ * R) ^ 3 + 3 * A₂ * (2 * B₀ * R) * (2 * (B₁ * S₁) * R) +
    A₁ * (2 * (B₂ * S₁ ^ 2) * R)
  set D₂ : ℝ := A₁ * (2 * B₁ * R)
  have hCc_nn : 0 ≤ C_c := by positivity
  have hD₁_nn : 0 ≤ D₁ := by positivity
  have hD₂_nn : 0 ≤ D₂ := by positivity
  set G₀ : ℝ := (M₂ + 3 * M₁ * T * C_c + 2 * M₀ * T ^ 2 * C_c ^ 2) * Real.exp (3 * C_b * T) +
    M₀ * Real.exp (3 * C_b * T) * D₁ * T
  set K₂ : ℝ := max M₂ (2 * G₀ + 1)
  set μ₂ : ℝ := 2 * M₀ * Real.exp (3 * C_b * T) * D₂ + 1
  have hK₂_nn : 0 ≤ K₂ := hM₂_nn.trans (le_max_left _ _)
  have hμ₂_pos : 0 < μ₂ := by dsimp [μ₂]; positivity
  set S₂ : ℝ := K₂ * Real.exp (μ₂ * T)
  have hS₂_nn : 0 ≤ S₂ := by positivity
  refine ⟨S₁, S₂, hS₁_nn, hS₂_nn, fun η hη hMη ↦ ?_⟩
  let Φ : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := nonlocalPicardStep V₁ V₂ η ε u₀ T
  let Inv : (ℝ × ℝ → ℝ) → Prop := fun v ↦
    ContinuousOn v (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ v (t, y))) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ v (q.1, y)) q.2) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ v (t, y)) x| ≤ K₁ * Real.exp (μ₁ * t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x y : ℝ,
      |deriv (fun z ↦ v (t, z)) y - deriv (fun z ↦ v (t, z)) x| ≤
        K₂ * Real.exp (μ₂ * t) * |y - x|)
  have hbase : Inv (fun q : ℝ × ℝ ↦ u₀ q.2) := by
    refine ⟨(hu₀.continuous.comp continuous_snd).continuousOn,
      fun _ _ ↦ hu₀.differentiable,
      ((continuous_of_lip hM₂_nn hu₀_deriv_lip).comp continuous_snd).continuousOn,
      fun t ht x ↦ ?_, fun t ht x y ↦ ?_⟩
    · have hexp : 1 ≤ Real.exp (μ₁ * t) := Real.one_le_exp (mul_nonneg hμ₁_pos.le ht.1)
      exact (hu₀_deriv_bdd x).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hK₁_nn hexp))
    · have hexp : 1 ≤ Real.exp (μ₂ * t) := Real.one_le_exp (mul_nonneg hμ₂_pos.le ht.1)
      have hK₂_le : M₂ ≤ K₂ * Real.exp (μ₂ * t) :=
        (le_max_left _ _).trans (le_mul_of_one_le_right hK₂_nn hexp)
      exact (hu₀_deriv_lip x y).trans (mul_le_mul_of_nonneg_right hK₂_le (abs_nonneg _))
  have hstep : ∀ v, Inv v → Inv (Φ v) := by
    intro v ⟨hv_cont, hv_diff, hv_dx_cont, hv_dx_w, hv_dx_lip_w⟩
    have hv_dx_S₁ : ∀ t ∈ Icc 0 T, ∀ x, |deriv (fun y ↦ v (t, y)) x| ≤ S₁ := fun t ht x ↦
      (hv_dx_w t ht x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ₁_pos.le)) hK₁_nn)
    have hv_lip_w : ∀ t ∈ Icc 0 T, ∀ x y,
        |v (t, y) - v (t, x)| ≤ K₁ * Real.exp (μ₁ * t) * |y - x| := fun t ht ↦
      abs_sub_le_of_abs_deriv_le (hv_diff t ht) (hv_dx_w t ht)
    set a := nonlocalVel V₁ V₂ η ε v
    set b := nonlocalDiv V₁ V₂ η ε v
    set c := nonlocalDivDeriv V₁ V₂ η ε v
    have ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ) :=
      continuousOn_nonlocalVel' hV₁ hV₂.continuous hB₀ hη hε hv_cont
    have ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ A₀ := fun _ _ _ ↦ by
      dsimp only [a]; rw [nonlocalVel_apply]; exact hA₀ _
    have ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y := fun τ hτ y ↦
      hasDerivAt_nonlocalVel' hV₁ hV₂.continuous hB₀ hη hε hv_cont hτ y
    have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ y z ↦
      abs_nonlocalVel_sub_le' hV₁ hA₁ hV₂.continuous hB₀ hη hMη hε hv_cont hτ y z
    have hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ) :=
      continuousOn_nonlocalDiv' hV₁ hV₂.continuous hB₀ hη hε hv_cont
    have hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b := fun τ hτ y ↦
      abs_nonlocalDiv_le' hA₁ hV₂.continuous hB₀ hη hMη hε hv_cont hτ y
    have hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y := fun τ hτ y ↦
      hasDerivAt_nonlocalDiv' hV₁ hV₂ hB₀ hB₁ hη hε hv_cont hv_diff hv_dx_cont hv_dx_S₁ hτ y
    have hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ) :=
      continuousOn_nonlocalDivDeriv hV₁ hV₂ hB₀ hB₁ hη hε hv_cont hv_diff hv_dx_cont hv_dx_S₁
    have hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c := fun τ hτ y ↦
      abs_nonlocalDivDeriv_le hV₂ hA₁ hA₂ hB₀ hB₁ hη hMη hε hv_cont hv_diff hv_dx_cont hv_dx_S₁
        hτ y
    have hΦ_eq : Φ v = linearTransportSol u₀ a b T := nonlocalPicardStep_def V₁ V₂ η ε u₀ T v
    have hΦ_cont : ContinuousOn (Φ v) (Icc 0 T ×ˢ univ) := by
      rw [hΦ_eq]
      exact continuousOn_linearTransportSol hA₀_nn hCb_nn hu₀.continuous ha_cont ha_bdd ha_lip
        hb_cont
    have hΦ_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ Φ v (t, y)) := fun t ht x ↦ by
      rw [hΦ_eq]
      exact (hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
        hc_cont hc_bdd ht x).differentiableAt
    have hΦ_dx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ Φ v (q.1, y)) q.2)
        (Icc 0 T ×ˢ univ) := by
      rw [hΦ_eq]
      exact continuousOn_deriv_linearTransportSol_space hu₀ ha_cont ha_bdd ha_deriv hb_cont hb_bdd
        hb_deriv hc_cont hc_bdd
    have hΦ_dx_w : ∀ t ∈ Icc 0 T, ∀ x, |deriv (fun y ↦ Φ v (t, y)) x| ≤ K₁ * Real.exp (μ₁ * t) := by
      intro t ht x
      let L_b : ℝ → ℝ := fun τ ↦ c₁ + c₂ * (K₁ * Real.exp (μ₁ * τ))
      have hLb_cont : ContinuousOn L_b (Icc 0 T) :=
        (continuous_const.add (continuous_const.mul
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))))).continuousOn
      have hLb_nn : ∀ τ ∈ Icc 0 T, 0 ≤ L_b τ := fun τ _ ↦ by dsimp [L_b]; positivity
      have hb_lip_w : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b τ * |y - z| := fun τ hτ y z ↦
        abs_nonlocalDiv_sub_le' hV₁ hA₁ hA₂ hV₂.continuous hB₀ hV₂_lip hη hMη hε hv_cont
          hτ (hv_lip_w τ hτ) z y
      have hint_Lb : ∫ τ in (0 : ℝ)..t, L_b τ ≤ c₁ * T + c₂ * K₁ * (Real.exp (μ₁ * t) / μ₁) := by
        have hi1 : IntervalIntegrable (fun _ : ℝ ↦ c₁) volume 0 t := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun τ ↦ c₂ * (K₁ * Real.exp (μ₁ * τ))) volume 0 t :=
          (continuous_const.mul (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
        have heq_int : ∫ τ in (0 : ℝ)..t, L_b τ =
            t * c₁ + (c₂ * K₁) * ∫ τ in (0 : ℝ)..t, Real.exp (μ₁ * τ) := by
          dsimp [L_b]
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero]
          have hpull : (fun τ ↦ c₂ * (K₁ * Real.exp (μ₁ * τ))) =
              fun τ ↦ (c₂ * K₁) * Real.exp (μ₁ * τ) := by ext τ; ring
          rw [hpull, intervalIntegral.integral_const_mul]
        rw [heq_int]
        have ht1 : t * c₁ ≤ c₁ * T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hc₁_nn
        have ht2 := mul_le_mul_of_nonneg_left (integral_exp_mul_le hμ₁_pos t)
          (mul_nonneg hc₂_nn hK₁_nn)
        linarith
      have hlip_Φ : ∀ y z, |Φ v (t, y) - Φ v (t, z)| ≤ (K₁ * Real.exp (μ₁ * t)) * |y - z| := by
        intro y z
        rw [hΦ_eq]
        have hsp := abs_linearTransportSol_space_lip_weighted hu₀_bdd hu₀_lip ha_cont ha_lip
          hb_cont hb_bdd hLb_cont hLb_nn hb_lip_w ht z y
        have hcoef : M₁ * Real.exp (2 * C_b * T) +
            M₀ * Real.exp (2 * C_b * T) * ∫ τ in (0 : ℝ)..t, L_b τ ≤
            K₁ * Real.exp (μ₁ * t) := by
          have hexp_ge : 1 ≤ Real.exp (μ₁ * t) := Real.one_le_exp (mul_nonneg hμ₁_pos.le ht.1)
          have h1 : M₁ * Real.exp (2 * C_b * T) + M₀ * Real.exp (2 * C_b * T) * c₁ * T ≤
              K₁ / 2 := by
            have hle := le_max_right M₁ (2 * (M₁ * Real.exp (2 * C_b * T) +
              M₀ * Real.exp (2 * C_b * T) * c₁ * T) + 1)
            linarith
          have h2 : M₀ * Real.exp (2 * C_b * T) * (c₂ * K₁ * (Real.exp (μ₁ * t) / μ₁)) ≤
              (K₁ / 2) * Real.exp (μ₁ * t) := by
            have hfrac : M₀ * Real.exp (2 * C_b * T) * c₂ / μ₁ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hμ₁_pos (by norm_num : (0 : ℝ) < 2)]
              dsimp [μ₁]; linarith
            have hmul := mul_le_mul_of_nonneg_right hfrac
              (mul_nonneg hK₁_nn (Real.exp_pos (μ₁ * t)).le)
            exact hmul.trans_eq' (by ring) |>.trans_eq (by ring)
          have hbound := mul_le_mul_of_nonneg_left hint_Lb (by positivity :
            0 ≤ M₀ * Real.exp (2 * C_b * T))
          have hhalf : K₁ / 2 ≤ (K₁ / 2) * Real.exp (μ₁ * t) :=
            le_mul_of_one_le_right (by linarith) hexp_ge
          linarith
        exact hsp.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
      exact abs_deriv_le_of_lip (hΦ_diff t ht x).hasDerivAt hlip_Φ
    have hΦ_dx_lip_w : ∀ t ∈ Icc 0 T, ∀ x y,
        |deriv (fun z ↦ Φ v (t, z)) y - deriv (fun z ↦ Φ v (t, z)) x| ≤
          K₂ * Real.exp (μ₂ * t) * |y - x| := by
      intro t ht x y
      rw [hΦ_eq]
      let L_c : ℝ → ℝ := fun τ ↦ D₁ + D₂ * (K₂ * Real.exp (μ₂ * τ))
      have hLc_cont : ContinuousOn L_c (Icc 0 T) :=
        (continuous_const.add (continuous_const.mul
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))))).continuousOn
      have hLc_nn : ∀ τ ∈ Icc 0 T, 0 ≤ L_c τ := fun τ _ ↦ by dsimp [L_c]; positivity
      have hc_lip_w : ∀ τ ∈ Icc 0 T, ∀ z w, |c τ z - c τ w| ≤ L_c τ * |z - w| := fun τ hτ z w ↦
        abs_nonlocalDivDeriv_sub_le hV₁ hV₂ hA₁ hA₂ hA₃ hB₀ hB₁ hB₂ hη hMη hε
          hv_cont hv_diff hv_dx_cont hv_dx_S₁ hτ (hv_dx_lip_w τ hτ) w z
      have hint_Lc : ∫ τ in (0 : ℝ)..t, L_c τ ≤ D₁ * T + D₂ * K₂ * (Real.exp (μ₂ * t) / μ₂) := by
        have hi1 : IntervalIntegrable (fun _ : ℝ ↦ D₁) volume 0 t := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun τ ↦ D₂ * (K₂ * Real.exp (μ₂ * τ))) volume 0 t :=
          (continuous_const.mul (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
        have heq_int : ∫ τ in (0 : ℝ)..t, L_c τ =
            t * D₁ + (D₂ * K₂) * ∫ τ in (0 : ℝ)..t, Real.exp (μ₂ * τ) := by
          dsimp [L_c]
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero]
          have hpull : (fun τ ↦ D₂ * (K₂ * Real.exp (μ₂ * τ))) =
              fun τ ↦ (D₂ * K₂) * Real.exp (μ₂ * τ) := by ext τ; ring
          rw [hpull, intervalIntegral.integral_const_mul]
        rw [heq_int]
        have ht1 : t * D₁ ≤ D₁ * T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hD₁_nn
        have ht2 := mul_le_mul_of_nonneg_left (integral_exp_mul_le hμ₂_pos t)
          (mul_nonneg hD₂_nn hK₂_nn)
        linarith
      have hsp := abs_deriv_linearTransportSol_space_lip_weighted hu₀.differentiable hu₀_bdd
        hu₀_deriv_bdd hu₀_deriv_lip ha_cont ha_deriv hb_cont hb_bdd hb_deriv hc_cont hc_bdd
        hLc_cont hLc_nn hc_lip_w ht x y
      have hcoef : (M₂ + 3 * M₁ * T * C_c + 2 * M₀ * T ^ 2 * C_c ^ 2) * Real.exp (3 * C_b * T) +
          M₀ * Real.exp (3 * C_b * T) * ∫ τ in (0 : ℝ)..t, L_c τ ≤
          K₂ * Real.exp (μ₂ * t) := by
        have hexp_ge : 1 ≤ Real.exp (μ₂ * t) := Real.one_le_exp (mul_nonneg hμ₂_pos.le ht.1)
        have h1 : G₀ ≤ K₂ / 2 := by
          have hle := le_max_right M₂ (2 * G₀ + 1)
          linarith
        have h2 : M₀ * Real.exp (3 * C_b * T) * (D₂ * K₂ * (Real.exp (μ₂ * t) / μ₂)) ≤
            (K₂ / 2) * Real.exp (μ₂ * t) := by
          have hfrac : M₀ * Real.exp (3 * C_b * T) * D₂ / μ₂ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hμ₂_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [μ₂]; linarith
          have hmul := mul_le_mul_of_nonneg_right hfrac
            (mul_nonneg hK₂_nn (Real.exp_pos (μ₂ * t)).le)
          exact hmul.trans_eq' (by ring) |>.trans_eq (by ring)
        have hbound := mul_le_mul_of_nonneg_left hint_Lc (by positivity :
          0 ≤ M₀ * Real.exp (3 * C_b * T))
        have hhalf : K₂ / 2 ≤ (K₂ / 2) * Real.exp (μ₂ * t) :=
          le_mul_of_one_le_right (by linarith) hexp_ge
        dsimp [G₀] at h1
        linarith
      exact hsp.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
    exact ⟨hΦ_cont, hΦ_diff, hΦ_dx_cont, hΦ_dx_w, hΦ_dx_lip_w⟩
  intro n
  have hInv : Inv (Φ^[n] (fun q : ℝ × ℝ ↦ u₀ q.2)) := by
    induction n with
    | zero => simpa using hbase
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  rcases hInv with ⟨hc, hd, hdc, hb1, hb2⟩
  refine ⟨hc, hd, hdc, fun t ht x ↦ (hb1 t ht x).trans ?_, fun t ht x y ↦ (hb2 t ht x y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ₁_pos.le)) hK₁_nn
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ₂_pos.le)) hK₂_nn)
      (abs_nonneg _)

/-! ### 4. Uniform $W^{2,\infty}$ existence and maximum principle -/

/-- **Uniform $W^{2,\infty}([0, T] \times \mathbb{R})$ existence, $\eta'$-independent regularity
bounds, and maximum principle**: for nonnegative $u_0 \in W^{2,\infty}(\mathbb{R})$, locally
$W^{3,\infty}$ velocities $V_1, V_2$ with $V_1' \ge 0$ and $V_2' \le 0$ on
$[\lambda_{\min}, \lambda_{\max}]$, $T > 0$, $\varepsilon > 0$, and $M_\eta \ge 0$, there exist
uniform bounds $(M_0, M_1, M_2)$ depending only on $(V_1, V_2, u_0, T, \varepsilon, M_\eta)$
such that for every anisotropic kernel $\eta$ satisfying $\|\eta\|_\infty \le M_\eta$, the
one-dimensional nonlocal scalar conservation law admits a classical
$W^{2,\infty}([0, T] \times \mathbb{R})$ solution $u_\varepsilon$ satisfying
`HasW2InftyBounds T uε M₀ M₁ M₂` and the exact maximum principle
$u_\varepsilon(t, x) \in [\inf u_0, \sup u_0]$ on $[0, T] \times \mathbb{R}$. -/
theorem exists_nonlocal_w2Infty_solution_uniform
    {V₁ V₂ u₀ : ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hV₁_nonneg : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      0 ≤ deriv V₁ ξ)
    (hV₂_nonpos : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      deriv V₂ ξ ≤ 0)
    {T ε M_η : ℝ} (hT : 0 < T) (hε : 0 < ε) (hM_η : 0 ≤ M_η) :
    ∃ M₀ M₁ M₂ : ℝ,
      ∀ η : ℝ → ℝ, IsAnisotropicKernel η → (∀ x : ℝ, |η x| ≤ M_η) →
        ∃ uε : ℝ × ℝ → ℝ,
          IsNonlocalConservationSolution V₁ V₂ η ε u₀ T uε ∧
          HasW2InftyBounds T uε M₀ M₁ M₂ ∧
          (∀ t ∈ Icc 0 T, ∀ x : ℝ, uε (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀)) := by
  let a₀ : ℝ := initialDataInf u₀
  let b₀ : ℝ := initialDataSup u₀
  let l_min : ℝ := nonlocalSignLower V₂ u₀
  let l_max : ℝ := nonlocalSignUpper V₂ u₀
  have hab : a₀ ≤ b₀ := initialDataInf_le_initialDataSup hu₀
  let V₁_sm : ℝ → ℝ := smoothVelocityCutoff V₁ l_min l_max
  let V₂_sm : ℝ → ℝ := smoothVelocityCutoff V₂ a₀ b₀
  let V₂_cl : ℝ → ℝ := clampVelocity V₂ a₀ b₀
  have hV₁_sm : MemW3InftyGlobal V₁_sm := smoothVelocityCutoff_memW3InftyGlobal hV₁ l_min l_max
  have hV₂_sm : MemW3InftyGlobal V₂_sm := smoothVelocityCutoff_memW3InftyGlobal hV₂ a₀ b₀
  obtain ⟨M₀_u, M₁_u, M₂_u, hM₀u_nn, hM₁u_nn, hM₂u_nn, hu₀_bdd, hu₀_deriv_bdd, hu₀_deriv_lip⟩ :=
    hu₀.hasBounds
  obtain ⟨A₀, A₁, A₂, A₃, hA₀_nn, hA₁_nn, hA₂_nn, hA₃_nn, hA₀, hA₁, hA₂, hA₃⟩ := hV₁_sm.hasBounds
  obtain ⟨B₀, B₁, B₂, _, hB₀_nn, hB₁_nn, hB₂_nn, _, hB₀, hB₁, hB₂, _⟩ := hV₂_sm.hasBounds
  obtain ⟨B₂₀_cl, B₂₁_cl, _, _, _, hB₂₁cl_nn, _, _, hV₂_bdd_Icc, hV₂'_bdd_Icc, _, _⟩ :=
    hV₂.exists_bounds_on a₀ b₀
  have hV₂_cl_cont : Continuous V₂_cl :=
    continuous_clampVelocity hV₂.differentiable.continuous a₀ b₀
  have hV₂_cl_bdd : ∀ r, |V₂_cl r| ≤ B₂₀_cl := abs_clampVelocity_le hab hV₂_bdd_Icc
  have hV₂_cl_lip : ∀ r₁ r₂, |V₂_cl r₁ - V₂_cl r₂| ≤ B₂₁_cl * |r₁ - r₂| :=
    abs_clampVelocity_sub_le hab hV₂.differentiable hB₂₁cl_nn hV₂'_bdd_Icc
  have hV₂_sm_lip : ∀ r₁ r₂, |V₂_sm r₁ - V₂_sm r₂| ≤ B₁ * |r₁ - r₂| := fun r₁ r₂ ↦
    abs_sub_le_of_abs_deriv_le hV₂_sm.differentiable hB₁ r₂ r₁
  obtain ⟨S₁, S₂, hS₁_nn, hS₂_nn, hiter⟩ :=
    smooth_picard_iterates_c11_uniform hu₀ hV₁_sm hV₂_sm hT hε hM_η
  set R : ℝ := M_η / ε
  have hR_nn : 0 ≤ R := div_nonneg hM_η hε.le
  set C_b : ℝ := A₁ * (2 * B₀ * R)
  set C_c : ℝ := A₂ * (2 * B₀ * R) ^ 2 + A₁ * (2 * (B₁ * S₁) * R)
  set L_c : ℝ := (A₃ * (2 * B₀ * R) ^ 3 + 3 * A₂ * (2 * B₀ * R) * (2 * (B₁ * S₁) * R) +
    A₁ * (2 * (B₂ * S₁ ^ 2) * R)) + (A₁ * (2 * B₁ * R)) * S₂
  set T₁ : ℝ := A₀ * S₁ + C_b * M₀_u
  set L_xt : ℝ :=
    M₂_u * A₀ * Real.exp (3 * C_b * T) +
      (2 * M₁_u * Real.exp (2 * C_b * T) + 2 * M₀_u * T * C_c * Real.exp (2 * C_b * T)) *
        (C_b + T * C_c * A₀ * Real.exp (C_b * T)) +
      M₁_u * A₀ * T * C_c * Real.exp (3 * C_b * T) +
      M₀_u * C_c * Real.exp (2 * C_b * T) +
      M₀_u * T * L_c * A₀ * Real.exp (3 * C_b * T)
  set L_tx : ℝ := 2 * C_b * S₁ + A₀ * S₂ + C_c * M₀_u
  set L_at : ℝ := A₁ * B₁ * T₁
  set L_bt : ℝ := A₂ * (B₁ * T₁) * (2 * B₀ * R) + A₁ * (2 * (B₁ * T₁) * R)
  set L_tt : ℝ := L_at * S₁ + A₀ * L_xt + L_bt * M₀_u + C_b * T₁
  set M₁_fin : ℝ := max S₁ T₁
  set M₂_fin : ℝ := max (max S₂ L_xt) (max L_tx L_tt)
  have hCb_nn : 0 ≤ C_b := by positivity
  have hCc_nn : 0 ≤ C_c := by positivity
  have hLc_nn : 0 ≤ L_c := by positivity
  have hT₁_nn : 0 ≤ T₁ := by positivity
  have hM₁fin_nn : 0 ≤ M₁_fin := hS₁_nn.trans (le_max_left _ _)
  have hM₂fin_nn : 0 ≤ M₂_fin := (hS₂_nn.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨M₀_u, M₁_fin, M₂_fin, fun η hη hMη ↦ ?_⟩
  -- Step 1: Clamped fixed point satisfies the maximum principle and is a smooth Picard fixed point
  obtain ⟨u_cl, B_cl, L_cl, _, _, hu_cl_cont, hu_cl_bdd, _, hfix_cl, _⟩ :=
    exists_fixedPoint_nonlocalPicard hu₀ hV₁_sm hV₂_cl_cont hV₂_cl_bdd hV₂_cl_lip hη hT hε
  have hu_cl_mem : ∀ t ∈ Icc 0 T, ∀ x, u_cl (t, x) ∈ Icc a₀ b₀ :=
    nonlocalPicard_mem_Icc hu₀ hu₀_nn hV₁ hV₂ hV₁_nonneg hV₂_nonpos hη hT hε hu_cl_cont hfix_cl
  have hfix_cl_sm : ∀ t ∈ Icc 0 T, ∀ x,
      nonlocalPicardStep V₁_sm V₂_sm η ε u₀ T u_cl (t, x) = u_cl (t, x) := by
    intro t ht x
    have hV₂_eq : ∀ τ ∈ Icc 0 T, (fun z ↦ V₂_cl (u_cl (τ, z))) = fun z ↦ V₂_sm (u_cl (τ, z)) := by
      intro τ hτ; ext z
      have hm := hu_cl_mem τ hτ z
      dsimp only [V₂_cl, V₂_sm]
      rw [clampVelocity_eq_of_mem hm, smoothVelocityCutoff_eq_on hm]
    have hstep_eq := nonlocalPicardStep_congr_vel (V₁' := V₁_sm) (V₂' := V₂_sm) (u₂ := u_cl)
      (u₀ := u₀)
      (continuousOn_nonlocalVel' hV₁_sm hV₂_cl_cont hV₂_cl_bdd hη hε hu_cl_cont)
      (fun τ hτ y z ↦ abs_nonlocalVel_sub_le' hV₁_sm hA₁ hV₂_cl_cont hV₂_cl_bdd hη hMη hε
        hu_cl_cont hτ y z)
      (fun τ hτ y ↦ by rw [nonlocalVel_apply, nonlocalVel_apply, hV₂_eq τ hτ])
      (fun τ hτ y ↦ by rw [nonlocalDiv_apply, nonlocalDiv_apply, hV₂_eq τ hτ])
      ht x
    rw [← hstep_eq, hfix_cl t ht x]
  -- Step 2: Smooth Picard fixed point coincides with `u_cl` and inherits `C^{1,1}_x` via uniform
  -- limit
  obtain ⟨u_sm, B_sm, L_sm, _, _, hu_sm_cont, hu_sm_bdd, hu_sm_lip, hfix_sm, hunif_sm⟩ :=
    exists_fixedPoint_nonlocalPicard hu₀ hV₁_sm hV₂_sm.continuous hB₀ hV₂_sm_lip hη hT hε
  have hu_eq : ∀ t ∈ Icc 0 T, ∀ x, u_sm (t, x) = u_cl (t, x) :=
    eq_of_fixedPoint_nonlocalPicard hu₀ hV₁_sm hV₂_sm.continuous hB₀ hV₂_sm_lip hη hT hε
      hu_sm_cont ⟨B_sm, hu_sm_bdd⟩ ⟨L_sm, hu_sm_lip⟩ hfix_sm
      hu_cl_cont ⟨B_cl, hu_cl_bdd⟩ hfix_cl_sm
  have hu_sm_mem : ∀ t ∈ Icc 0 T, ∀ x, u_sm (t, x) ∈ Icc a₀ b₀ := fun t ht x ↦ by
    rw [hu_eq t ht x]; exact hu_cl_mem t ht x
  have hu_sm_abs : ∀ t ∈ Icc 0 T, ∀ x, |u_sm (t, x)| ≤ M₀_u := fun t ht x ↦ by
    have hm := hu_sm_mem t ht x
    have ha_ge : -M₀_u ≤ a₀ := by
      dsimp only [a₀]; rw [initialDataInf_def]
      exact le_csInf ⟨u₀ 0, 0, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hu₀_bdd z)).1)
    have hb_le : b₀ ≤ M₀_u := by
      dsimp only [b₀]; rw [initialDataSup_def]
      exact csSup_le ⟨u₀ 0, 0, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hu₀_bdd z)).2)
    exact abs_le.mpr ⟨ha_ge.trans hm.1, hm.2.trans hb_le⟩
  have hiter_η := hiter η hη hMη
  obtain ⟨hu_sm_diff, hu_sm_dx_cont, hu_sm_dx_bdd, hu_sm_dx_lip⟩ :=
    hasDerivAt_of_uniform_limit_c11 hS₂_nn
      (fun n ↦ (hiter_η n).2.1) (fun n ↦ (hiter_η n).2.2.1)
      (fun n ↦ (hiter_η n).2.2.2.1) (fun n ↦ (hiter_η n).2.2.2.2) hunif_sm
  -- Step 3: Field regularity for `u_sm`, time derivative, and linear time extension
  set a := nonlocalVel V₁_sm V₂_sm η ε u_sm
  set b := nonlocalDiv V₁_sm V₂_sm η ε u_sm
  set c := nonlocalDivDeriv V₁_sm V₂_sm η ε u_sm
  have hfix_lt : ∀ t ∈ Icc 0 T, ∀ x, linearTransportSol u₀ a b T (t, x) = u_sm (t, x) :=
    fun t ht x ↦ by rw [← nonlocalPicardStep_apply]; exact hfix_sm t ht x
  have ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ) :=
    continuousOn_nonlocalVel' hV₁_sm hV₂_sm.continuous hB₀ hη hε hu_sm_cont
  have ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ A₀ := fun _ _ _ ↦ by
    dsimp only [a]; rw [nonlocalVel_apply]; exact hA₀ _
  have ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y := fun τ hτ y ↦
    hasDerivAt_nonlocalVel' hV₁_sm hV₂_sm.continuous hB₀ hη hε hu_sm_cont hτ y
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ y z ↦
    abs_nonlocalVel_sub_le' hV₁_sm hA₁ hV₂_sm.continuous hB₀ hη hMη hε hu_sm_cont hτ y z
  have hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ) :=
    continuousOn_nonlocalDiv' hV₁_sm hV₂_sm.continuous hB₀ hη hε hu_sm_cont
  have hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b := fun τ hτ y ↦
    abs_nonlocalDiv_le' hA₁ hV₂_sm.continuous hB₀ hη hMη hε hu_sm_cont hτ y
  have hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y := fun τ hτ y ↦
    hasDerivAt_nonlocalDiv' hV₁_sm hV₂_sm hB₀ hB₁ hη hε hu_sm_cont hu_sm_diff hu_sm_dx_cont
      hu_sm_dx_bdd hτ y
  have hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ) :=
    continuousOn_nonlocalDivDeriv hV₁_sm hV₂_sm hB₀ hB₁ hη hε hu_sm_cont hu_sm_diff
      hu_sm_dx_cont hu_sm_dx_bdd
  have hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c := fun τ hτ y ↦
    abs_nonlocalDivDeriv_le hV₂_sm hA₁ hA₂ hB₀ hB₁ hη hMη hε hu_sm_cont hu_sm_diff
      hu_sm_dx_cont hu_sm_dx_bdd hτ y
  have hc_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |c τ y - c τ z| ≤ L_c * |y - z| := fun τ hτ y z ↦
    abs_nonlocalDivDeriv_sub_le hV₁_sm hV₂_sm hA₁ hA₂ hA₃ hB₀ hB₁ hB₂ hη hMη hε hu_sm_cont
      hu_sm_diff hu_sm_dx_cont hu_sm_dx_bdd hτ (hu_sm_dx_lip τ hτ) z y
  let ut : ℝ × ℝ → ℝ := fun q ↦
    -(a q.1 q.2 * deriv (fun y ↦ u_sm (q.1, y)) q.2 + b q.1 q.2 * u_sm q)
  have hu_sm_tderiv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ u_sm (s, x)) (ut (t, x)) (Icc 0 T) t := by
    intro t ht x
    have hlt := hasDerivWithinAt_linearTransportSol_time hT.le hu₀ ha_cont ha_bdd ha_deriv
      hb_cont hb_bdd hb_deriv hc_cont hc_bdd ht x
    have hslice_eq : (fun y ↦ linearTransportSol u₀ a b T (t, y)) = fun y ↦ u_sm (t, y) := by
      ext y; exact hfix_lt t ht y
    have hcongr := hlt.congr (fun s hs ↦ (hfix_lt s hs x).symm) (hfix_lt t ht x).symm
    simpa only [ut, hslice_eq, hfix_lt t ht x] using hcongr
  let uε : ℝ × ℝ → ℝ := extendTimeLinear T u_sm ut
  have huε_eq : ∀ t ∈ Icc 0 T, ∀ x : ℝ, uε (t, x) = u_sm (t, x) := fun t ht x ↦
    extendTimeLinear_eq_of_mem ht x
  have huε_tderiv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (fun s ↦ uε (s, x)) (ut (t, x)) t :=
    fun t ht x ↦ hasDerivAt_extendTimeLinear hT hu_sm_tderiv ht x
  have huε_dx_eq : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun y ↦ uε (t, y)) x = deriv (fun y ↦ u_sm (t, y)) x := fun t ht x ↦ by
    have hfun : (fun y ↦ uε (t, y)) = fun y ↦ u_sm (t, y) := by ext y; exact huε_eq t ht y
    rw [hfun]
  have huε_dt_eq : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ uε (s, x)) t = ut (t, x) := fun t ht x ↦ (huε_tderiv t ht x).deriv
  -- Step 4: Verify all seven bounds of `HasW2InftyBounds T uε M₀_u M₁_fin M₂_fin`
  have hut_bdd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |ut (t, x)| ≤ T₁ := fun t ht x ↦ by
    dsimp only [ut]
    rw [abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (ha_bdd t ht x) (hu_sm_dx_bdd t ht x) (abs_nonneg _) hA₀_nn
    · rw [abs_mul]
      exact mul_le_mul (hb_bdd t ht x) (hu_sm_abs t ht x) (abs_nonneg _) hCb_nn
  have hu_sm_dx_timeLip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun y ↦ u_sm (t₂, y)) x - deriv (fun y ↦ u_sm (t₁, y)) x| ≤ L_xt * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂ x
    have h1 : (fun y ↦ linearTransportSol u₀ a b T (t₁, y)) = fun y ↦ u_sm (t₁, y) := by
      ext y; exact hfix_lt t₁ ht₁ y
    have h2 : (fun y ↦ linearTransportSol u₀ a b T (t₂, y)) = fun y ↦ u_sm (t₂, y) := by
      ext y; exact hfix_lt t₂ ht₂ y
    have htl := abs_deriv_linearTransportSol_time_lip hu₀.differentiable hu₀_bdd hu₀_deriv_bdd
      hu₀_deriv_lip ha_cont ha_bdd ha_deriv hb_cont hb_bdd hb_deriv hc_cont hc_bdd hc_lip
      ht₁ ht₂ x
    rwa [h1, h2] at htl
  have hut_spaceLip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |ut (t, y) - ut (t, x)| ≤ L_tx * |y - x| := by
    intro t ht x y
    have hsp_u : |u_sm (t, y) - u_sm (t, x)| ≤ S₁ * |y - x| :=
      abs_sub_le_of_abs_deriv_le (hu_sm_diff t ht) (hu_sm_dx_bdd t ht) x y
    have hsp_b : |b t y - b t x| ≤ C_c * |y - x| := by
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hb_deriv t ht w).hasDerivWithinAt)
          (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hc_bdd t ht w)
          convex_univ (mem_univ x) (mem_univ y)
    have h1 : |a t y * deriv (fun z ↦ u_sm (t, z)) y - a t x * deriv (fun z ↦ u_sm (t, z)) x| ≤
        (C_b * S₁ + A₀ * S₂) * |y - x| := by
      calc _ ≤ |a t y - a t x| * S₁ +
              A₀ * |deriv (fun z ↦ u_sm (t, z)) y - deriv (fun z ↦ u_sm (t, z)) x| :=
            abs_mul_sub_mul_le' (ha_bdd t ht x) (hu_sm_dx_bdd t ht y)
        _ ≤ (C_b * |y - x|) * S₁ + A₀ * (S₂ * |y - x|) :=
            add_le_add (mul_le_mul_of_nonneg_right (ha_lip t ht y x) hS₁_nn)
              (mul_le_mul_of_nonneg_left (hu_sm_dx_lip t ht x y) hA₀_nn)
        _ = (C_b * S₁ + A₀ * S₂) * |y - x| := by ring
    have h2 : |b t y * u_sm (t, y) - b t x * u_sm (t, x)| ≤
        (C_c * M₀_u + C_b * S₁) * |y - x| := by
      calc _ ≤ |b t y - b t x| * M₀_u + C_b * |u_sm (t, y) - u_sm (t, x)| :=
            abs_mul_sub_mul_le' (hb_bdd t ht x) (hu_sm_abs t ht y)
        _ ≤ (C_c * |y - x|) * M₀_u + C_b * (S₁ * |y - x|) :=
            add_le_add (mul_le_mul_of_nonneg_right hsp_b hM₀u_nn)
              (mul_le_mul_of_nonneg_left hsp_u hCb_nn)
        _ = (C_c * M₀_u + C_b * S₁) * |y - x| := by ring
    dsimp only [ut]
    have hcomb : -(a t y * deriv (fun z ↦ u_sm (t, z)) y + b t y * u_sm (t, y)) -
        -(a t x * deriv (fun z ↦ u_sm (t, z)) x + b t x * u_sm (t, x)) =
        -((a t y * deriv (fun z ↦ u_sm (t, z)) y - a t x * deriv (fun z ↦ u_sm (t, z)) x) +
          (b t y * u_sm (t, y) - b t x * u_sm (t, x))) := by ring
    rw [hcomb, abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [L_tx]; ring)
  have hut_timeLip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x : ℝ,
      |ut (t₂, x) - ut (t₁, x)| ≤ L_tt * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂ x
    have hu_t : ∀ y, |u_sm (t₂, y) - u_sm (t₁, y)| ≤ T₁ * |t₂ - t₁| := fun y ↦
      abs_sub_le_of_hasDerivWithinAt_Icc (fun s hs ↦ hu_sm_tderiv s hs y)
        (fun s hs ↦ hut_bdd s hs y) ht₁ ht₂
    have hV₂_t : ∀ y, |V₂_sm (u_sm (t₂, y)) - V₂_sm (u_sm (t₁, y))| ≤ (B₁ * T₁) * |t₂ - t₁| :=
      fun y ↦ (hV₂_sm_lip _ _).trans ((mul_le_mul_of_nonneg_left (hu_t y) hB₁_nn).trans_eq
        (by ring))
    set f₁ : ℝ → ℝ := fun z ↦ V₂_sm (u_sm (t₁, z))
    set f₂ : ℝ → ℝ := fun z ↦ V₂_sm (u_sm (t₂, z))
    have hf₁_cont : Continuous f₁ := hV₂_sm.continuous.comp (continuous_slice hu_sm_cont ht₁)
    have hf₂_cont : Continuous f₂ := hV₂_sm.continuous.comp (continuous_slice hu_sm_cont ht₂)
    have hw_t : |anisoConv η ε f₂ x - anisoConv η ε f₁ x| ≤ (B₁ * T₁) * |t₂ - t₁| :=
      abs_anisoConv_sub_le hη hε hf₂_cont hf₁_cont (fun _ ↦ hB₀ _) (fun _ ↦ hB₀ _) hV₂_t x
    have hdw_t : |deriv (anisoConv η ε f₂) x - deriv (anisoConv η ε f₁) x| ≤
        2 * (B₁ * T₁) * R * |t₂ - t₁| := by
      have h := abs_deriv_anisoConv_sub_le hη hε hMη hf₂_cont hf₁_cont (fun _ ↦ hB₀ _)
        (fun _ ↦ hB₀ _) hV₂_t x
      exact h.trans_eq (by dsimp [R]; ring)
    have ha_t : |a t₂ x - a t₁ x| ≤ L_at * |t₂ - t₁| := by
      dsimp only [a]; rw [nonlocalVel_apply, nonlocalVel_apply]
      have hV₁_lip := abs_sub_le_of_abs_deriv_le hV₁_sm.differentiable hA₁
        (anisoConv η ε f₁ x) (anisoConv η ε f₂ x)
      exact hV₁_lip.trans ((mul_le_mul_of_nonneg_left hw_t hA₁_nn).trans_eq (by dsimp [L_at]; ring))
    have hb_t : |b t₂ x - b t₁ x| ≤ L_bt * |t₂ - t₁| := by
      have hdw2 := abs_deriv_anisoConv_le hη hε hMη hf₂_cont (fun _ ↦ hB₀ _) x
      have hV₁'_t : |deriv V₁_sm (anisoConv η ε f₂ x) - deriv V₁_sm (anisoConv η ε f₁ x)| ≤
          A₂ * (B₁ * T₁) * |t₂ - t₁| :=
        (abs_sub_le_of_abs_deriv_le hV₁_sm.differentiable_deriv hA₂ _ _).trans
          ((mul_le_mul_of_nonneg_left hw_t hA₂_nn).trans_eq (by ring))
      have hR_bdd : 0 ≤ 2 * B₀ * R := by positivity
      dsimp only [b]; rw [nonlocalDiv_apply, nonlocalDiv_apply]
      calc |deriv V₁_sm (anisoConv η ε f₂ x) * deriv (anisoConv η ε f₂) x -
              deriv V₁_sm (anisoConv η ε f₁ x) * deriv (anisoConv η ε f₁) x|
          ≤ |deriv V₁_sm (anisoConv η ε f₂ x) - deriv V₁_sm (anisoConv η ε f₁ x)| * (2 * B₀ * R) +
              A₁ * |deriv (anisoConv η ε f₂) x - deriv (anisoConv η ε f₁) x| :=
            abs_mul_sub_mul_le' (hA₁ _) hdw2
        _ ≤ (A₂ * (B₁ * T₁) * |t₂ - t₁|) * (2 * B₀ * R) +
              A₁ * (2 * (B₁ * T₁) * R * |t₂ - t₁|) :=
            add_le_add (mul_le_mul_of_nonneg_right hV₁'_t hR_bdd)
              (mul_le_mul_of_nonneg_left hdw_t hA₁_nn)
        _ = L_bt * |t₂ - t₁| := by dsimp [L_bt]; ring
    have h1 : |a t₂ x * deriv (fun z ↦ u_sm (t₂, z)) x - a t₁ x * deriv (fun z ↦ u_sm (t₁, z)) x| ≤
        (L_at * S₁ + A₀ * L_xt) * |t₂ - t₁| := by
      calc _ ≤ |a t₂ x - a t₁ x| * S₁ +
              A₀ * |deriv (fun z ↦ u_sm (t₂, z)) x - deriv (fun z ↦ u_sm (t₁, z)) x| :=
            abs_mul_sub_mul_le' (ha_bdd t₁ ht₁ x) (hu_sm_dx_bdd t₂ ht₂ x)
        _ ≤ (L_at * |t₂ - t₁|) * S₁ + A₀ * (L_xt * |t₂ - t₁|) :=
            add_le_add (mul_le_mul_of_nonneg_right ha_t hS₁_nn)
              (mul_le_mul_of_nonneg_left (hu_sm_dx_timeLip t₁ ht₁ t₂ ht₂ x) hA₀_nn)
        _ = (L_at * S₁ + A₀ * L_xt) * |t₂ - t₁| := by ring
    have h2 : |b t₂ x * u_sm (t₂, x) - b t₁ x * u_sm (t₁, x)| ≤
        (L_bt * M₀_u + C_b * T₁) * |t₂ - t₁| := by
      calc _ ≤ |b t₂ x - b t₁ x| * M₀_u + C_b * |u_sm (t₂, x) - u_sm (t₁, x)| :=
            abs_mul_sub_mul_le' (hb_bdd t₁ ht₁ x) (hu_sm_abs t₂ ht₂ x)
        _ ≤ (L_bt * |t₂ - t₁|) * M₀_u + C_b * (T₁ * |t₂ - t₁|) :=
            add_le_add (mul_le_mul_of_nonneg_right hb_t hM₀u_nn)
              (mul_le_mul_of_nonneg_left (hu_t x) hCb_nn)
        _ = (L_bt * M₀_u + C_b * T₁) * |t₂ - t₁| := by ring
    dsimp only [ut]
    have hcomb : -(a t₂ x * deriv (fun z ↦ u_sm (t₂, z)) x + b t₂ x * u_sm (t₂, x)) -
        -(a t₁ x * deriv (fun z ↦ u_sm (t₁, z)) x + b t₁ x * u_sm (t₁, x)) =
        -((a t₂ x * deriv (fun z ↦ u_sm (t₂, z)) x - a t₁ x * deriv (fun z ↦ u_sm (t₁, z)) x) +
          (b t₂ x * u_sm (t₂, x) - b t₁ x * u_sm (t₁, x))) := by ring
    rw [hcomb, abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [L_tt]; ring)
  have hbounds : HasW2InftyBounds T uε M₀_u M₁_fin M₂_fin :=
    { M₀_nonneg := hM₀u_nn
      M₁_nonneg := hM₁fin_nn
      M₂_nonneg := hM₂fin_nn
      val_le := fun t ht x ↦ by rw [huε_eq t ht x]; exact hu_sm_abs t ht x
      timeDeriv_le := fun t ht x ↦ by
        rw [huε_dt_eq t ht x]; exact (hut_bdd t ht x).trans (le_max_right _ _)
      spaceDeriv_le := fun t ht x ↦ by
        rw [huε_dx_eq t ht x]; exact (hu_sm_dx_bdd t ht x).trans (le_max_left _ _)
      spaceDeriv_lip := fun t ht x y ↦ by
        rw [huε_dx_eq t ht y, huε_dx_eq t ht x]
        exact (hu_sm_dx_lip t ht x y).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _))
      timeDeriv_lip := fun t₁ ht₁ t₂ ht₂ x ↦ by
        rw [huε_dt_eq t₂ ht₂ x, huε_dt_eq t₁ ht₁ x]
        exact (hut_timeLip t₁ ht₁ t₂ ht₂ x).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
      timeDeriv_spaceLip := fun t ht x y ↦ by
        rw [huε_dt_eq t ht y, huε_dt_eq t ht x]
        exact (hut_spaceLip t ht x y).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
      spaceDeriv_timeLip := fun t₁ ht₁ t₂ ht₂ x ↦ by
        rw [huε_dx_eq t₂ ht₂ x, huε_dx_eq t₁ ht₁ x]
        exact (hu_sm_dx_timeLip t₁ ht₁ t₂ ht₂ x).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _)) }
  -- Step 5: Assemble `MemW2InftySpacetime`, initial condition, PDE, and maximum principle
  have hut_cont : ContinuousOn ut (Icc 0 T ×ˢ univ) :=
    ((ha_cont.mul hu_sm_dx_cont).add (hb_cont.mul hu_sm_cont)).neg
  have huε_mem_w2 : MemW2InftySpacetime T uε :=
    { continuousOn := hu_sm_cont.congr fun q hq ↦ huε_eq q.1 hq.1 q.2
      differentiableAt_time := fun t ht x ↦ (huε_tderiv t ht x).differentiableAt
      differentiableAt_space := fun t ht x ↦ by
        have hfun : (fun y ↦ uε (t, y)) = fun y ↦ u_sm (t, y) := by ext y; exact huε_eq t ht y
        rw [hfun]; exact hu_sm_diff t ht x
      continuousOn_timeDeriv := hut_cont.congr fun q hq ↦ huε_dt_eq q.1 hq.1 q.2
      continuousOn_spaceDeriv := hu_sm_dx_cont.congr fun q hq ↦ huε_dx_eq q.1 hq.1 q.2
      hasBounds := ⟨M₀_u, M₁_fin, M₂_fin, hbounds⟩ }
  have huε_init : ∀ x : ℝ, uε (0, x) = u₀ x := fun x ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [huε_eq 0 h0 x, ← hfix_sm 0 h0 x, nonlocalPicardStep_zero _ _ _ _ _ hT.le]
  have huε_pde : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      DifferentiableAt ℝ
        (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) * uε (t, y)) x ∧
      deriv (fun s ↦ uε (s, x)) t +
        deriv (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
          uε (t, y)) x = 0 := by
    intro t ht x
    have hV₂_slice : (fun z ↦ V₂ (uε (t, z))) = fun z ↦ V₂_sm (u_sm (t, z)) := by
      ext z
      dsimp only [V₂_sm]
      rw [huε_eq t ht z, smoothVelocityCutoff_eq_on (hu_sm_mem t ht z)]
    have hconv_mem : ∀ y, anisoConv η ε (fun z ↦ V₂_sm (u_sm (t, z))) y ∈ Icc l_min l_max :=
      fun y ↦ anisoConv_mem_Icc hη hε
        (hV₂_sm.continuous.comp (continuous_slice hu_sm_cont ht))
        (fun z ↦ by
          dsimp only [Function.comp_apply, V₂_sm]
          rw [smoothVelocityCutoff_eq_on (hu_sm_mem t ht z)]
          exact mem_nonlocalSign_of_mem_initialData hV₂.differentiable.continuous
            (hu_sm_mem t ht z)) y
    have hflux_eq : (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (uε q)) (rescaledKernel η ε) t y) *
        uε (t, y)) = fun y ↦ a t y * u_sm (t, y) := by
      ext y
      dsimp only [a, V₁_sm]
      rw [spatialConv_eq_anisoConv, hV₂_slice, huε_eq t ht y, nonlocalVel_apply,
        smoothVelocityCutoff_eq_on (hconv_mem y)]
    have hflux_hd : HasDerivAt (fun y ↦ a t y * u_sm (t, y))
        (b t x * u_sm (t, x) + a t x * deriv (fun y ↦ u_sm (t, y)) x) x :=
      (ha_deriv t ht x).mul (hu_sm_diff t ht x).hasDerivAt
    rw [hflux_eq]
    refine ⟨hflux_hd.differentiableAt, ?_⟩
    rw [huε_dt_eq t ht x, hflux_hd.deriv]
    dsimp only [ut]
    ring
  refine ⟨uε, ?_, hbounds, fun t ht x ↦ by rw [huε_eq t ht x]; exact hu_sm_mem t ht x⟩
  exact (isNonlocalConservationSolution_iff V₁ V₂ η ε u₀ T uε).mpr ⟨huε_mem_w2, huε_init, huε_pde⟩

/-- Single-kernel corollary of `exists_nonlocal_w2Infty_solution_uniform`: existence of a classical
$W^{2,\infty}([0, T] \times \mathbb{R})$ solution satisfying the $[\inf u_0, \sup u_0]$ maximum
principle for any given anisotropic kernel $\eta$. -/
theorem exists_nonlocal_w2Infty_solution
    {V₁ V₂ η u₀ : ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hV₁_nonneg : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      0 ≤ deriv V₁ ξ)
    (hV₂_nonpos : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      deriv V₂ ξ ≤ 0)
    (hη : IsAnisotropicKernel η)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ uε : ℝ × ℝ → ℝ,
      IsNonlocalConservationSolution V₁ V₂ η ε u₀ T uε ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, uε (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀)) := by
  obtain ⟨M_η, hMη⟩ := hη.bounded
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  obtain ⟨_, _, _, hunif⟩ :=
    exists_nonlocal_w2Infty_solution_uniform hu₀ hu₀_nn hV₁ hV₂ hV₁_nonneg hV₂_nonpos hT hε hM_η_nn
  obtain ⟨uε, hsol, _, hmem⟩ := hunif η hη hMη
  exact ⟨uε, hsol, hmem⟩

end ConservationLaw

end
