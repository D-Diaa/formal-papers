module

public import PaperLib.Analysis.ConservationLaw.AnisotropicKernelCalc
public import PaperLib.Analysis.ConservationLaw.CharacteristicFlowCalc
public import PaperLib.Analysis.ConservationLaw.NonlocalScalar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Representation and Classical Uniqueness for Nonlocal Scalar Conservation Laws

This module proves the characteristic representation formula and uniqueness of classical
$W^{2,\infty}([0, T] \times \mathbb{R})$ solutions of the one-dimensional nonlocal scalar
conservation law
$$\partial_t u_\varepsilon(t, x) +
\partial_x\bigl(V_1\bigl((V_2(u_\varepsilon) * \eta_\varepsilon)(t, x)\bigr)\,
u_\varepsilon(t, x)\bigr) = 0, \qquad u_\varepsilon(0, x) = u^0(x),$$
where $V_1, V_2 \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$, $\eta$ is an anisotropic
interaction kernel (`ConservationLaw.IsAnisotropicKernel`), and $T, \varepsilon > 0$.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ConservationLaw.IsNonlocalConservationSolution.eq_char_representation`: exact characteristic
  representation $u(t, x) = u^0(\xi(0; t, x))\,J(t, x)$ for any classical
  $W^{2,\infty}([0, T] \times \mathbb{R})$ solution along the backward characteristic flow
  `ConservationLaw.charFlow` and Jacobian `ConservationLaw.charJacobian`.
* `ConservationLaw.IsNonlocalConservationSolution.eqOn`: uniqueness of classical
  $W^{2,\infty}([0, T] \times \mathbb{R})$ solutions sharing the same initial datum $u^0$,
  proved via a Grönwall estimate on $D(t) = \sup_{x \in \mathbb{R}} |u_1(t, x) - u_2(t, x)|$.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

/-! ### 1. Mean-value and regularity helpers for nonlocal characteristic fields -/

/-- Mean-value Lipschitz bound on a closed interval `[a, b]` from a derivative bound. -/
private lemma abs_lip_of_deriv_le_on_Icc {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Differentiable ℝ f) (hC : ∀ ξ ∈ Icc a b, |deriv f ξ| ≤ C)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Icc a b) (hξ₂ : ξ₂ ∈ Icc a b) :
    |f ξ₁ - f ξ₂| ≤ C * |ξ₁ - ξ₂| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f)
      (fun z _ ↦ (hf z).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hC z hz)
      (convex_Icc a b) hξ₂ hξ₁

/-- Global Lipschitz bound on `ℝ` from a uniformly bounded derivative. -/
private lemma abs_lip_of_hasDerivAt_le {f f' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ y, HasDerivAt f (f' y) y) (hbdd : ∀ y, |f' y| ≤ C) (y z : ℝ) :
    |f y - f z| ≤ C * |y - z| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hderiv w).hasDerivWithinAt)
      (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hbdd w)
      convex_univ (mem_univ z) (mem_univ y)

/-- Temporal Lipschitz bound on `[0, T]` from `MemW2InftySpacetime` and `HasW2InftyBounds`. -/
private lemma abs_time_sub_le_of_bounds {T M₀ M₁ M₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemW2InftySpacetime T u) (hb : HasW2InftyBounds T u M₀ M₁ M₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x : ℝ) :
    |u (t₂, x) - u (t₁, x)| ≤ M₁ * |t₂ - t₁| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ u (s, x)) (f' := fun s ↦ deriv (fun τ ↦ u (τ, x)) s)
      (fun s hs ↦ (hu.differentiableAt_time s hs x).hasDerivAt.hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hb.timeDeriv_le s hs x)
      (convex_Icc 0 T) ht₁ ht₂

/-- Spatial Lipschitz bound on `[0, T]` from `MemW2InftySpacetime` and `HasW2InftyBounds`. -/
private lemma abs_space_sub_le_of_bounds {T M₀ M₁ M₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemW2InftySpacetime T u) (hb : HasW2InftyBounds T u M₀ M₁ M₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y z : ℝ) :
    |u (t, y) - u (t, z)| ≤ M₁ * |y - z| :=
  abs_lip_of_hasDerivAt_le (fun w ↦ (hu.differentiableAt_space t ht w).hasDerivAt)
    (hb.spaceDeriv_le t ht) y z

/-- Slice continuity of a jointly continuous function on `[0, T] × ℝ`. -/
private lemma continuous_slice {T : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun y ↦ g (t, y)) :=
  continuousOn_univ.mp
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn fun w _ ↦ ⟨ht, mem_univ w⟩)

/-- Bundled regularity and quantitative bounds for the nonlocal velocity field `a` and divergence
field `b` induced by a `W^{2,\infty}` function `u`. -/
private structure NonlocalFieldProps (V₁ V₂ η : ℝ → ℝ) (ε T : ℝ) (u : ℝ × ℝ → ℝ)
    (B₂₀ B₁₁ B₁₂ M_η B₂₁ M₁ : ℝ) : Prop where
  a_cont : ContinuousOn
    (uncurry fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y)) (Icc 0 T ×ˢ univ)
  b_cont : ContinuousOn
    (uncurry fun s y ↦
      deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
        deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y)
    (Icc 0 T ×ˢ univ)
  a_hasDerivAt : ∀ s ∈ Icc 0 T, ∀ y,
    HasDerivAt (fun z ↦ V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) z))
      (deriv V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) y) *
        deriv (anisoConv η ε (fun w ↦ V₂ (u (s, w)))) y) y
  W_le : ∀ s ∈ Icc 0 T, ∀ y, |anisoConv η ε (fun z ↦ V₂ (u (s, z))) y| ≤ B₂₀
  dW_le : ∀ s ∈ Icc 0 T, ∀ y,
    |deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y| ≤ 2 * B₂₀ * (M_η / ε)
  b_le : ∀ s ∈ Icc 0 T, ∀ y,
    |deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
      deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y| ≤ B₁₁ * (2 * B₂₀ * (M_η / ε))
  a_lip : ∀ s ∈ Icc 0 T, ∀ y z,
    |V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) y) -
      V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) z)| ≤
      (B₁₁ * (2 * B₂₀ * (M_η / ε))) * |y - z|
  b_lip : ∀ s ∈ Icc 0 T, ∀ y z,
    |deriv V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) y) *
        deriv (anisoConv η ε (fun w ↦ V₂ (u (s, w)))) y -
      deriv V₁ (anisoConv η ε (fun w ↦ V₂ (u (s, w))) z) *
        deriv (anisoConv η ε (fun w ↦ V₂ (u (s, w)))) z| ≤
      (B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε))) * |y - z|

/-- Establishes continuity, differentiability, uniform bounds, and spatial Lipschitz bounds for
the nonlocal velocity and divergence fields associated with `u ∈ W^{2,\infty}([0, T] × ℝ)`. -/
private lemma nonlocalFieldProps_of_bounds {V₁ V₂ η : ℝ → ℝ} {ε T M₀ M₁ M₂ B₂₀ B₂₁ B₁₁ B₁₂ M_η : ℝ}
    {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε)
    (hu : MemW2InftySpacetime T u) (hb : HasW2InftyBounds T u M₀ M₁ M₂)
    (hM_η : ∀ x, |η x| ≤ M_η)
    (hB₂₀_nn : 0 ≤ B₂₀) (hB₂₁_nn : 0 ≤ B₂₁) (hB₁₁_nn : 0 ≤ B₁₁) (hB₁₂_nn : 0 ≤ B₁₂)
    (hV₂_le : ∀ ξ ∈ Icc (-M₀) M₀, |V₂ ξ| ≤ B₂₀)
    (hV₂'_le : ∀ ξ ∈ Icc (-M₀) M₀, |deriv V₂ ξ| ≤ B₂₁)
    (hV₁'_le : ∀ ξ ∈ Icc (-B₂₀) B₂₀, |deriv V₁ ξ| ≤ B₁₁)
    (hV₁''_le : ∀ ξ ∈ Icc (-B₂₀) B₂₀, |deriv (deriv V₁) ξ| ≤ B₁₂) :
    NonlocalFieldProps V₁ V₂ η ε T u B₂₀ B₁₁ B₁₂ M_η B₂₁ M₁ := by
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hM_η 0)
  have hK_nn : 0 ≤ M_η / ε := div_nonneg hM_η_nn hε.le
  let g : ℝ × ℝ → ℝ := fun q ↦ V₂ (u q)
  have hg_cont : ContinuousOn g (Icc 0 T ×ˢ univ) :=
    hV₂.differentiable.continuous.comp_continuousOn hu.continuousOn
  have hg_bdd : ∀ s ∈ Icc 0 T, ∀ z, |g (s, z)| ≤ B₂₀ := fun s hs z ↦
    hV₂_le (u (s, z)) (abs_le.mp (hb.val_le s hs z))
  have hg_slice : ∀ s ∈ Icc 0 T, Continuous (fun z ↦ g (s, z)) := fun s hs ↦
    continuous_slice hg_cont hs
  have hg_lip : ∀ s ∈ Icc 0 T, ∀ y z, |g (s, y) - g (s, z)| ≤ (B₂₁ * M₁) * |y - z| := by
    intro s hs y z
    calc |V₂ (u (s, y)) - V₂ (u (s, z))|
        ≤ B₂₁ * |u (s, y) - u (s, z)| :=
          abs_lip_of_deriv_le_on_Icc hV₂.differentiable hV₂'_le
            (abs_le.mp (hb.val_le s hs y)) (abs_le.mp (hb.val_le s hs z))
      _ ≤ B₂₁ * (M₁ * |y - z|) :=
          mul_le_mul_of_nonneg_left (abs_space_sub_le_of_bounds hu hb hs y z) hB₂₁_nn
      _ = (B₂₁ * M₁) * |y - z| := by ring
  have hW_cont : ContinuousOn (fun q : ℝ × ℝ ↦ anisoConv η ε (fun z ↦ g (q.1, z)) q.2)
      (Icc 0 T ×ˢ univ) :=
    continuousOn_spatialConv_rescaled hη hε hg_cont hg_bdd
  have hdW_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (anisoConv η ε (fun z ↦ g (q.1, z))) q.2)
      (Icc 0 T ×ˢ univ) :=
    continuousOn_deriv_spatialConv_rescaled hη hε hg_cont hg_bdd
  have hW_le : ∀ s ∈ Icc 0 T, ∀ y, |anisoConv η ε (fun z ↦ g (s, z)) y| ≤ B₂₀ := fun s hs y ↦
    abs_anisoConv_le hη hε (hg_slice s hs) (hg_bdd s hs) y
  have hdW_le : ∀ s ∈ Icc 0 T, ∀ y,
      |deriv (anisoConv η ε (fun z ↦ g (s, z))) y| ≤ 2 * B₂₀ * (M_η / ε) := fun s hs y ↦
    abs_deriv_anisoConv_le hη hε hM_η (hg_slice s hs) (hg_bdd s hs) y
  have ha_hasDeriv : ∀ s ∈ Icc 0 T, ∀ y,
      HasDerivAt (fun z ↦ V₁ (anisoConv η ε (fun w ↦ g (s, w)) z))
        (deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) y) *
          deriv (anisoConv η ε (fun w ↦ g (s, w))) y) y := by
    intro s hs y
    have hWd : HasDerivAt (anisoConv η ε (fun w ↦ g (s, w)))
        (deriv (anisoConv η ε (fun w ↦ g (s, w))) y) y :=
      (hasDerivAt_anisoConv hη hε (hg_slice s hs) (hg_bdd s hs) y).differentiableAt.hasDerivAt
    exact (hV₁.differentiable (anisoConv η ε (fun w ↦ g (s, w)) y)).hasDerivAt.comp y hWd
  have hb_le : ∀ s ∈ Icc 0 T, ∀ y,
      |deriv V₁ (anisoConv η ε (fun z ↦ g (s, z)) y) *
        deriv (anisoConv η ε (fun z ↦ g (s, z))) y| ≤ B₁₁ * (2 * B₂₀ * (M_η / ε)) := by
    intro s hs y
    rw [abs_mul]
    exact mul_le_mul (hV₁'_le _ (abs_le.mp (hW_le s hs y))) (hdW_le s hs y)
      (abs_nonneg _) hB₁₁_nn
  refine
    { a_cont := hV₁.differentiable.continuous.comp_continuousOn hW_cont
      b_cont := (hV₁.continuous_deriv.comp_continuousOn hW_cont).mul hdW_cont
      a_hasDerivAt := ha_hasDeriv
      W_le := hW_le
      dW_le := hdW_le
      b_le := hb_le
      a_lip := fun s hs y z ↦
        abs_lip_of_hasDerivAt_le (ha_hasDeriv s hs) (hb_le s hs) y z
      b_lip := fun s hs y z ↦ ?_ }
  have hW_lip : |anisoConv η ε (fun w ↦ g (s, w)) y - anisoConv η ε (fun w ↦ g (s, w)) z| ≤
      (2 * B₂₀ * (M_η / ε)) * |y - z| :=
    abs_lip_of_hasDerivAt_le
      (fun w ↦ (hasDerivAt_anisoConv hη hε (hg_slice s hs)
        (hg_bdd s hs) w).differentiableAt.hasDerivAt)
      (hdW_le s hs) y z
  have hdW_lip : |deriv (anisoConv η ε (fun w ↦ g (s, w))) y -
      deriv (anisoConv η ε (fun w ↦ g (s, w))) z| ≤ 2 * (B₂₁ * M₁) * (M_η / ε) * |y - z| := by
    simpa [abs_sub_comm] using
      abs_deriv_anisoConv_lip hη hε hM_η (hg_slice s hs) (hg_bdd s hs) (hg_lip s hs) z y
  have hsplit :
      deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) y) * deriv (anisoConv η ε (fun w ↦ g (s, w))) y -
      deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z) * deriv (anisoConv η ε (fun w ↦ g (s, w))) z =
      (deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) y) -
        deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z)) *
        deriv (anisoConv η ε (fun w ↦ g (s, w))) y +
      deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z) *
        (deriv (anisoConv η ε (fun w ↦ g (s, w))) y -
          deriv (anisoConv η ε (fun w ↦ g (s, w))) z) := by ring
  rw [hsplit]
  have h1 : |(deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) y) -
        deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z)) *
        deriv (anisoConv η ε (fun w ↦ g (s, w))) y| ≤
      B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 * |y - z| := by
    rw [abs_mul]
    have hV1'_diff : |deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) y) -
        deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z)| ≤
        B₁₂ * ((2 * B₂₀ * (M_η / ε)) * |y - z|) :=
      (abs_lip_of_deriv_le_on_Icc hV₁.differentiable_deriv hV₁''_le
        (abs_le.mp (hW_le s hs y)) (abs_le.mp (hW_le s hs z))).trans
        (mul_le_mul_of_nonneg_left hW_lip hB₁₂_nn)
    calc _ ≤ (B₁₂ * ((2 * B₂₀ * (M_η / ε)) * |y - z|)) * (2 * B₂₀ * (M_η / ε)) :=
          mul_le_mul hV1'_diff (hdW_le s hs y) (abs_nonneg _) (by positivity)
      _ = B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 * |y - z| := by ring
  have h2 : |deriv V₁ (anisoConv η ε (fun w ↦ g (s, w)) z) *
        (deriv (anisoConv η ε (fun w ↦ g (s, w))) y -
          deriv (anisoConv η ε (fun w ↦ g (s, w))) z)| ≤
      B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε)) * |y - z| := by
    rw [abs_mul]
    calc _ ≤ B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε) * |y - z|) :=
          mul_le_mul (hV₁'_le _ (abs_le.mp (hW_le s hs z))) hdW_lip (abs_nonneg _) hB₁₁_nn
      _ = B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε)) * |y - z| := by ring
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 * |y - z| +
        B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε)) * |y - z| := add_le_add h1 h2
    _ = (B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε))) * |y - z| := by
        ring

/-! ### 2. Characteristic representation of classical nonlocal solutions -/

/-- **Characteristic representation formula** for classical $W^{2,\infty}([0, T] \times \mathbb{R})$
solutions of the nonlocal scalar conservation law: for every $(t, x) \in [0, T] \times \mathbb{R}$,
$$u(t, x) = u^0\bigl(\xi_a(0; t, x)\bigr)\,J_{a,b}(t, x),$$
where $a(s, y) = V_1\bigl((V_2(u(s, \cdot)) * \eta_\varepsilon)(y)\bigr)$ and
$b(s, y) = \partial_y a(s, y) = V_1'\bigl((V_2(u(s, \cdot)) * \eta_\varepsilon)(y)\bigr)\,
\partial_y (V_2(u(s, \cdot)) * \eta_\varepsilon)(y)$. -/
theorem IsNonlocalConservationSolution.eq_char_representation
    {V₁ V₂ η u₀ : ℝ → ℝ} {T ε : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hη : IsAnisotropicKernel η) (hT : 0 < T) (hε : 0 < ε)
    (hu : IsNonlocalConservationSolution V₁ V₂ η ε u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    u (t, x) =
      u₀ (charFlow (fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y)) T 0 t x) *
        charJacobian
          (fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y))
          (fun s y ↦ deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
            deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y) T t x := by
  obtain ⟨hu_w2, hu_init, hu_pde⟩ := (isNonlocalConservationSolution_iff ..).mp hu
  let a : ℝ → ℝ → ℝ := fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y)
  let b : ℝ → ℝ → ℝ := fun s y ↦
    deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
      deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y
  change u (t, x) = u₀ (charFlow a T 0 t x) * charJacobian a b T t x
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [charFlow_self a ht x, charJacobian_zero, mul_one, hu_init x]
  obtain ⟨M₀, M₁, M₂, hb⟩ := hu_w2.hasBounds
  obtain ⟨M_η, hM_η⟩ := hη.bounded
  obtain ⟨B₂₀, B₂₁, _, _, hB₂₀_nn, hB₂₁_nn, _, _, hV₂_le, hV₂'_le, _, _⟩ :=
    hV₂.exists_bounds_on (-M₀) M₀
  obtain ⟨_, B₁₁, B₁₂, _, _, hB₁₁_nn, hB₁₂_nn, _, _, hV₁'_le, hV₁''_le, _⟩ :=
    hV₁.exists_bounds_on (-B₂₀) B₂₀
  have hfp := nonlocalFieldProps_of_bounds hV₁ hV₂ hη hε hu_w2 hb hM_η
    hB₂₀_nn hB₂₁_nn hB₁₁_nn hB₁₂_nn hV₂_le hV₂'_le hV₁'_le hV₁''_le
  have ha_lip_norm : ∀ s ∈ Icc 0 T, ∀ y z,
      ‖a s y - a s z‖ ≤ (B₁₁ * (2 * B₂₀ * (M_η / ε))) * ‖y - z‖ := fun s hs y z ↦ by
    simpa only [Real.norm_eq_abs] using hfp.a_lip s hs y z
  let γ : ℝ → ℝ := fun τ ↦ charFlow a T τ t x
  have hγ_eq : γ = ODE.nonautFlow a 0 T t x := by
    ext τ; exact charFlow_apply a T τ t x
  have hγ_init : γ t = x := charFlow_self a ht x
  have hγ_cont : ContinuousOn γ (Icc 0 T) := by
    rw [hγ_eq]
    exact ODE.continuousOn_nonautFlow ht hfp.a_cont ha_lip_norm x
  have hbγ_cont : ContinuousOn (fun s ↦ b s (γ s)) (Icc 0 T) :=
    hfp.b_cont.comp (continuousOn_id.prodMk hγ_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  let g : ℝ → ℝ := fun s ↦ b (projIcc 0 T hT.le s) (γ (projIcc 0 T hT.le s))
  have hg_cont : Continuous g :=
    hbγ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
      fun s ↦ (projIcc 0 T hT.le s).2
  let E : ℝ → ℝ := fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, g s)
  let φ : ℝ → ℝ := fun τ ↦ u (τ, γ τ) * E τ
  have hE_cont : Continuous E :=
    continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun c d ↦ hg_cont.intervalIntegrable c d) 0)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((hu_w2.continuousOn.comp (continuousOn_id.prodMk hγ_cont)
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono (Icc_subset_Icc_right ht.2)).mul hE_cont.continuousOn
  have hφ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt φ 0 τ := by
    intro τ hτ
    have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩
    have hτ_Icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτT
    have hγ_d : HasDerivAt γ (a τ (γ τ)) τ := by
      rw [hγ_eq]
      exact ODE.hasDerivAt_nonautFlow ht hfp.a_cont ha_lip_norm x hτT
    have huγ_d : HasDerivAt (fun s ↦ u (s, γ s))
        (deriv (fun s ↦ u (s, γ τ)) τ + deriv (fun y ↦ u (τ, y)) (γ τ) * a τ (γ τ)) τ :=
      hasDerivAt_comp_char_w2 hu_w2 hτT hγ_d
    have hE_d : HasDerivAt E (E τ * b τ (γ τ)) τ := by
      have hp : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (b τ (γ τ)) τ := by
        simpa only [g, projIcc_of_mem hT.le hτ_Icc] using
          (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
      simpa only [E] using hp.exp
    have hpde_raw := (hu_pde τ hτ_Icc (γ τ)).2
    have hflux_eq : (fun y ↦ V₁ (spatialConv (fun q ↦ V₂ (u q)) (rescaledKernel η ε) τ y) *
        u (τ, y)) = fun y ↦ a τ y * u (τ, y) := by
      ext y; simp only [a, spatialConv_eq_anisoConv]
    rw [hflux_eq] at hpde_raw
    have hflux_d : HasDerivAt (fun y ↦ a τ y * u (τ, y))
        (b τ (γ τ) * u (τ, γ τ) + a τ (γ τ) * deriv (fun y ↦ u (τ, y)) (γ τ)) (γ τ) :=
      (hfp.a_hasDerivAt τ hτ_Icc (γ τ)).mul (hu_w2.differentiableAt_space τ hτ_Icc (γ τ)).hasDerivAt
    rw [hflux_d.deriv] at hpde_raw
    convert huγ_d.mul hE_d using 1
    linear_combination -E τ * hpde_raw
  have hconst : φ t = φ 0 := by
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ ht_pos hφ_cont
      (fun τ hτ ↦ (hφ_deriv τ hτ).differentiableAt.differentiableWithinAt)
    rw [(hφ_deriv c hc).deriv] at hslope
    have h0 : (φ t - φ 0) / (t - 0) = 0 := hslope.symm
    rw [sub_zero, div_eq_zero_iff] at h0
    rcases h0 with hdiff | ht0
    · exact hne (sub_eq_zero.mp hdiff)
    · exact ht_pos.ne' ht0
  have hint_eq : ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..t, b s (γ s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hs)]
  have hφ0 : φ 0 = u₀ (γ 0) := by
    simp [φ, E, hu_init]
  have hφt : φ t = u (t, x) * Real.exp (∫ s in (0 : ℝ)..t, b s (γ s)) := by
    simp [φ, E, hγ_init, hint_eq]
  rw [hφt, hφ0] at hconst
  calc u (t, x)
      = (u (t, x) * Real.exp (∫ s in (0 : ℝ)..t, b s (γ s))) *
          Real.exp (-∫ s in (0 : ℝ)..t, b s (γ s)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = u₀ (charFlow a T 0 t x) * charJacobian a b T t x := by
        rw [hconst, charJacobian_apply]

/-! ### 3. Uniqueness of classical $W^{2,\infty}$ nonlocal solutions -/

/-- Uniform spatial supremum $D(t) = \sup_{x \in \mathbb{R}} |u_1(t, x) - u_2(t, x)|$ is
nonnegative, dominates $|u_1(t, x) - u_2(t, x)|$, and is continuous on $[0, T]$. -/
private lemma diffSup_properties {T M₀ M₁ M₂ : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : MemW2InftySpacetime T u₁) (hu₂ : MemW2InftySpacetime T u₂)
    (hb₁ : HasW2InftyBounds T u₁ M₀ M₁ M₂) (hb₂ : HasW2InftyBounds T u₂ M₀ M₁ M₂) :
    let D : ℝ → ℝ := fun t ↦ sSup (range fun x : ℝ ↦ |u₁ (t, x) - u₂ (t, x)|)
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |u₁ (t, x) - u₂ (t, x)| ≤ D t) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ D t) ∧
    ContinuousOn D (Icc 0 T) := by
  intro D
  have hbdd : ∀ t ∈ Icc 0 T, BddAbove (range fun x : ℝ ↦ |u₁ (t, x) - u₂ (t, x)|) := by
    intro t ht
    refine ⟨2 * M₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc |u₁ (t, x) - u₂ (t, x)| ≤ |u₁ (t, x)| + |u₂ (t, x)| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hb₁.val_le t ht x) (hb₂.val_le t ht x)
      _ = 2 * M₀ := by ring
  have hle : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u₁ (t, x) - u₂ (t, x)| ≤ D t := fun t ht x ↦
    le_csSup (hbdd t ht) ⟨x, rfl⟩
  have hnn : ∀ t ∈ Icc 0 T, 0 ≤ D t := fun t ht ↦
    (abs_nonneg _).trans (hle t ht 0)
  have hlip_one : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, D t₂ - D t₁ ≤ (2 * M₁) * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hsup : D t₂ ≤ D t₁ + (2 * M₁) * |t₂ - t₁| := by
      refine csSup_le ⟨|u₁ (t₂, 0) - u₂ (t₂, 0)|, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩
      have h1 := abs_time_sub_le_of_bounds hu₁ hb₁ ht₁ ht₂ x
      have h2 := abs_time_sub_le_of_bounds hu₂ hb₂ ht₁ ht₂ x
      have htri : |u₁ (t₂, x) - u₂ (t₂, x)| ≤
          |u₁ (t₁, x) - u₂ (t₁, x)| + |u₁ (t₂, x) - u₁ (t₁, x)| + |u₂ (t₂, x) - u₂ (t₁, x)| := by
        have heq : u₁ (t₂, x) - u₂ (t₂, x) =
            ((u₁ (t₁, x) - u₂ (t₁, x)) + (u₁ (t₂, x) - u₁ (t₁, x))) -
              (u₂ (t₂, x) - u₂ (t₁, x)) := by ring
        rw [heq]
        calc _ ≤ |(u₁ (t₁, x) - u₂ (t₁, x)) + (u₁ (t₂, x) - u₁ (t₁, x))| +
              |u₂ (t₂, x) - u₂ (t₁, x)| := abs_sub _ _
          _ ≤ |u₁ (t₁, x) - u₂ (t₁, x)| + |u₁ (t₂, x) - u₁ (t₁, x)| +
              |u₂ (t₂, x) - u₂ (t₁, x)| := add_le_add (abs_add_le _ _) le_rfl
      linarith [hle t₁ ht₁ x]
    linarith
  have hcont : ContinuousOn D (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ δ hδ
    have hden_pos : 0 < 2 * M₁ + 1 := by linarith [hb₁.M₁_nonneg]
    refine ⟨δ / (2 * M₁ + 1), by positivity, fun t₂ ht₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have habs : |D t₂ - D t₁| ≤ (2 * M₁) * |t₂ - t₁| := by
      have hsym := hlip_one t₂ ht₂ t₁ ht₁
      rw [abs_sub_comm] at hsym
      rw [abs_le]
      exact ⟨by linarith, hlip_one t₁ ht₁ t₂ ht₂⟩
    calc |D t₂ - D t₁| ≤ (2 * M₁) * |t₂ - t₁| := habs
      _ ≤ (2 * M₁ + 1) * |t₂ - t₁| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (2 * M₁ + 1) * (δ / (2 * M₁ + 1)) := mul_lt_mul_of_pos_left hdist hden_pos
      _ = δ := mul_div_cancel₀ δ hden_pos.ne'
  exact ⟨hle, hnn, hcont⟩

/-- Pointwise perturbation bounds on the nonlocal velocity and divergence fields `a₁ - a₂` and
`b₁ - b₂` in terms of `D s`. -/
private lemma nonlocal_field_diff_bounds {V₁ V₂ η : ℝ → ℝ} {ε T M₀ M₁ M₂ B₂₀ B₂₁ B₁₁ B₁₂ M_η : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ} {D : ℝ → ℝ}
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε)
    (hu₁ : MemW2InftySpacetime T u₁) (hu₂ : MemW2InftySpacetime T u₂)
    (hb₁ : HasW2InftyBounds T u₁ M₀ M₁ M₂) (hb₂ : HasW2InftyBounds T u₂ M₀ M₁ M₂)
    (hM_η : ∀ x, |η x| ≤ M_η)
    (hB₂₁_nn : 0 ≤ B₂₁) (hB₁₁_nn : 0 ≤ B₁₁) (hB₁₂_nn : 0 ≤ B₁₂)
    (hV₂_le : ∀ ξ ∈ Icc (-M₀) M₀, |V₂ ξ| ≤ B₂₀)
    (hV₂'_le : ∀ ξ ∈ Icc (-M₀) M₀, |deriv V₂ ξ| ≤ B₂₁)
    (hV₁'_le : ∀ ξ ∈ Icc (-B₂₀) B₂₀, |deriv V₁ ξ| ≤ B₁₁)
    (hV₁''_le : ∀ ξ ∈ Icc (-B₂₀) B₂₀, |deriv (deriv V₁) ξ| ≤ B₁₂)
    (hfp₁ : NonlocalFieldProps V₁ V₂ η ε T u₁ B₂₀ B₁₁ B₁₂ M_η B₂₁ M₁)
    (hfp₂ : NonlocalFieldProps V₁ V₂ η ε T u₂ B₂₀ B₁₁ B₁₂ M_η B₂₁ M₁)
    (hD : ∀ s ∈ Icc 0 T, ∀ z, |u₁ (s, z) - u₂ (s, z)| ≤ D s)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    |V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) -
      V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)| ≤ (B₁₁ * B₂₁) * D s ∧
    |deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) *
        deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y -
      deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y) *
        deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y| ≤
      (B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ + B₁₁ * (2 * B₂₁ * (M_η / ε))) * D s := by
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hM_η 0)
  have hK_nn : 0 ≤ M_η / ε := div_nonneg hM_η_nn hε.le
  have hf₁_cont : Continuous (fun z ↦ V₂ (u₁ (s, z))) :=
    hV₂.differentiable.continuous.comp (continuous_slice hu₁.continuousOn hs)
  have hf₂_cont : Continuous (fun z ↦ V₂ (u₂ (s, z))) :=
    hV₂.differentiable.continuous.comp (continuous_slice hu₂.continuousOn hs)
  have hf₁_bdd : ∀ z, |V₂ (u₁ (s, z))| ≤ B₂₀ := fun z ↦
    hV₂_le _ (abs_le.mp (hb₁.val_le s hs z))
  have hf₂_bdd : ∀ z, |V₂ (u₂ (s, z))| ≤ B₂₀ := fun z ↦
    hV₂_le _ (abs_le.mp (hb₂.val_le s hs z))
  have hf_diff : ∀ z, |V₂ (u₁ (s, z)) - V₂ (u₂ (s, z))| ≤ B₂₁ * D s := fun z ↦
    (abs_lip_of_deriv_le_on_Icc hV₂.differentiable hV₂'_le
      (abs_le.mp (hb₁.val_le s hs z)) (abs_le.mp (hb₂.val_le s hs z))).trans
      (mul_le_mul_of_nonneg_left (hD s hs z) hB₂₁_nn)
  have hW_diff : |anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y -
      anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y| ≤ B₂₁ * D s :=
    abs_anisoConv_sub_le hη hε hf₁_cont hf₂_cont hf₁_bdd hf₂_bdd hf_diff y
  have hdW_diff : |deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y -
      deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y| ≤ 2 * (B₂₁ * D s) * (M_η / ε) :=
    abs_deriv_anisoConv_sub_le hη hε hM_η hf₁_cont hf₂_cont hf₁_bdd hf₂_bdd hf_diff y
  constructor
  · calc |V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) -
            V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)|
        ≤ B₁₁ * |anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y -
            anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y| :=
          abs_lip_of_deriv_le_on_Icc hV₁.differentiable hV₁'_le
            (abs_le.mp (hfp₁.W_le s hs y)) (abs_le.mp (hfp₂.W_le s hs y))
      _ ≤ B₁₁ * (B₂₁ * D s) := mul_le_mul_of_nonneg_left hW_diff hB₁₁_nn
      _ = (B₁₁ * B₂₁) * D s := by ring
  · have hD_nn : 0 ≤ D s := (abs_nonneg _).trans (hD s hs 0)
    have hsplit :
        deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) *
          deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y -
        deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y) *
          deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y =
        (deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) -
          deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)) *
          deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y +
        deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y) *
          (deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y -
            deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y) := by ring
    rw [hsplit]
    have h1 : |(deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) -
          deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)) *
          deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y| ≤
        B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ * D s := by
      rw [abs_mul]
      have hV1'_d : |deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) -
          deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)| ≤ B₁₂ * (B₂₁ * D s) :=
        (abs_lip_of_deriv_le_on_Icc hV₁.differentiable_deriv hV₁''_le
          (abs_le.mp (hfp₁.W_le s hs y)) (abs_le.mp (hfp₂.W_le s hs y))).trans
          (mul_le_mul_of_nonneg_left hW_diff hB₁₂_nn)
      calc _ ≤ (B₁₂ * (B₂₁ * D s)) * (2 * B₂₀ * (M_η / ε)) :=
            mul_le_mul hV1'_d (hfp₁.dW_le s hs y) (abs_nonneg _) (by positivity)
        _ = B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ * D s := by ring
    have h2 : |deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y) *
          (deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y -
            deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y)| ≤
        B₁₁ * (2 * B₂₁ * (M_η / ε)) * D s := by
      rw [abs_mul]
      calc _ ≤ B₁₁ * (2 * (B₂₁ * D s) * (M_η / ε)) :=
            mul_le_mul (hV₁'_le _ (abs_le.mp (hfp₂.W_le s hs y))) hdW_diff (abs_nonneg _) hB₁₁_nn
        _ = B₁₁ * (2 * B₂₁ * (M_η / ε)) * D s := by ring
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ * D s +
          B₁₁ * (2 * B₂₁ * (M_η / ε)) * D s := add_le_add h1 h2
      _ = (B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ + B₁₁ * (2 * B₂₁ * (M_η / ε))) * D s := by ring

/-- Weakens `HasW2InftyBounds` to larger uniform constants `(M₀', M₁', M₂')`. -/
private lemma hasW2InftyBounds_mono {T M₀ M₁ M₂ M₀' M₁' M₂' : ℝ} {u : ℝ × ℝ → ℝ}
    (hb : HasW2InftyBounds T u M₀ M₁ M₂) (h0 : M₀ ≤ M₀') (h1 : M₁ ≤ M₁') (h2 : M₂ ≤ M₂') :
    HasW2InftyBounds T u M₀' M₁' M₂' where
  M₀_nonneg := hb.M₀_nonneg.trans h0
  M₁_nonneg := hb.M₁_nonneg.trans h1
  M₂_nonneg := hb.M₂_nonneg.trans h2
  val_le := fun t ht x ↦ (hb.val_le t ht x).trans h0
  timeDeriv_le := fun t ht x ↦ (hb.timeDeriv_le t ht x).trans h1
  spaceDeriv_le := fun t ht x ↦ (hb.spaceDeriv_le t ht x).trans h1
  spaceDeriv_lip := fun t ht x y ↦
    (hb.spaceDeriv_lip t ht x y).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  timeDeriv_lip := fun t₁ ht₁ t₂ ht₂ x ↦
    (hb.timeDeriv_lip t₁ ht₁ t₂ ht₂ x).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  timeDeriv_spaceLip := fun t ht x y ↦
    (hb.timeDeriv_spaceLip t ht x y).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  spaceDeriv_timeLip := fun t₁ ht₁ t₂ ht₂ x ↦
    (hb.spaceDeriv_timeLip t₁ ht₁ t₂ ht₂ x).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- **Uniqueness of classical $W^{2,\infty}([0, T] \times \mathbb{R})$ nonlocal solutions**: if
$u_1, u_2$ are classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solutions of the nonlocal scalar
conservation law with the same initial datum $u^0$, then $u_1(t, x) = u_2(t, x)$ for all
$(t, x) \in [0, T] \times \mathbb{R}$. -/
theorem IsNonlocalConservationSolution.eqOn
    {V₁ V₂ η u₀ : ℝ → ℝ} {T ε : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hη : IsAnisotropicKernel η) (hT : 0 < T) (hε : 0 < ε)
    (hu₁ : IsNonlocalConservationSolution V₁ V₂ η ε u₀ T u₁)
    (hu₂ : IsNonlocalConservationSolution V₁ V₂ η ε u₀ T u₂) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u₁ (t, x) = u₂ (t, x) := by
  obtain ⟨hu₁_w2, hu₁_init, _⟩ := (isNonlocalConservationSolution_iff ..).mp hu₁
  obtain ⟨hu₂_w2, _, _⟩ := (isNonlocalConservationSolution_iff ..).mp hu₂
  obtain ⟨M₀₁, M₁₁, M₂₁, hb₁_raw⟩ := hu₁_w2.hasBounds
  obtain ⟨M₀₂, M₁₂, M₂₂, hb₂_raw⟩ := hu₂_w2.hasBounds
  let M₀ : ℝ := max M₀₁ M₀₂
  let M₁ : ℝ := max M₁₁ M₁₂
  let M₂ : ℝ := max M₂₁ M₂₂
  have hb₁ : HasW2InftyBounds T u₁ M₀ M₁ M₂ :=
    hasW2InftyBounds_mono hb₁_raw (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  have hb₂ : HasW2InftyBounds T u₂ M₀ M₁ M₂ :=
    hasW2InftyBounds_mono hb₂_raw (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M_η, hM_η⟩ := hη.bounded
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hM_η 0)
  have hK_nn : 0 ≤ M_η / ε := div_nonneg hM_η_nn hε.le
  obtain ⟨B₂₀, B₂₁, _, _, hB₂₀_nn, hB₂₁_nn, _, _, hV₂_le, hV₂'_le, _, _⟩ :=
    hV₂.exists_bounds_on (-M₀) M₀
  obtain ⟨_, B₁₁, B₁₂, _, _, hB₁₁_nn, hB₁₂_nn, _, _, hV₁'_le, hV₁''_le, _⟩ :=
    hV₁.exists_bounds_on (-B₂₀) B₂₀
  have hfp₁ := nonlocalFieldProps_of_bounds hV₁ hV₂ hη hε hu₁_w2 hb₁ hM_η
    hB₂₀_nn hB₂₁_nn hB₁₁_nn hB₁₂_nn hV₂_le hV₂'_le hV₁'_le hV₁''_le
  have hfp₂ := nonlocalFieldProps_of_bounds hV₁ hV₂ hη hε hu₂_w2 hb₂ hM_η
    hB₂₀_nn hB₂₁_nn hB₁₁_nn hB₁₂_nn hV₂_le hV₂'_le hV₁'_le hV₁''_le
  let D : ℝ → ℝ := fun t ↦ sSup (range fun x : ℝ ↦ |u₁ (t, x) - u₂ (t, x)|)
  obtain ⟨hD_le, hD_nn, hD_cont⟩ := diffSup_properties hu₁_w2 hu₂_w2 hb₁ hb₂
  let a₁ : ℝ → ℝ → ℝ := fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y)
  let a₂ : ℝ → ℝ → ℝ := fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y)
  let b₁ : ℝ → ℝ → ℝ := fun s y ↦
    deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y) *
      deriv (anisoConv η ε (fun z ↦ V₂ (u₁ (s, z)))) y
  let b₂ : ℝ → ℝ → ℝ := fun s y ↦
    deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y) *
      deriv (anisoConv η ε (fun z ↦ V₂ (u₂ (s, z)))) y
  let C_b : ℝ := B₁₁ * (2 * B₂₀ * (M_η / ε))
  let L_b : ℝ := B₁₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + B₁₁ * (2 * (B₂₁ * M₁) * (M_η / ε))
  let C_a : ℝ := B₁₁ * B₂₁
  let C_d : ℝ := B₁₂ * (2 * B₂₀ * (M_η / ε)) * B₂₁ + B₁₁ * (2 * B₂₁ * (M_η / ε))
  have hCb_nn : 0 ≤ C_b := by positivity
  have hLb_nn : 0 ≤ L_b := by have := hb₁.M₁_nonneg; positivity
  have hCa_nn : 0 ≤ C_a := by positivity
  have hCd_nn : 0 ≤ C_d := by positivity
  let K_ξ : ℝ := Real.exp (C_b * T) * C_a
  let K_I : ℝ := L_b * K_ξ * T + C_d
  let C : ℝ := M₁ * Real.exp (C_b * T) * K_ξ + M₀ * Real.exp (C_b * T) * K_I
  have hKξ_nn : 0 ≤ K_ξ := by positivity
  have hKI_nn : 0 ≤ K_I := by positivity
  have hC_nn : 0 ≤ C := by have := hb₁.M₀_nonneg; have := hb₁.M₁_nonneg; positivity
  have hD_gronwall : ∀ t ∈ Icc 0 T, D t ≤ C * ∫ s in (0 : ℝ)..t, D s := by
    intro t ht
    refine csSup_le ⟨|u₁ (t, 0) - u₂ (t, 0)|, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    let ξ₁ : ℝ → ℝ := fun τ ↦ charFlow a₁ T τ t x
    let ξ₂ : ℝ → ℝ := fun τ ↦ charFlow a₂ T τ t x
    let I₁ : ℝ := ∫ τ in (0 : ℝ)..t, b₁ τ (ξ₁ τ)
    let I₂ : ℝ := ∫ τ in (0 : ℝ)..t, b₂ τ (ξ₂ τ)
    let J₁ : ℝ := charJacobian a₁ b₁ T t x
    let J₂ : ℝ := charJacobian a₂ b₂ T t x
    have hID_nn : 0 ≤ ∫ s in (0 : ℝ)..t, D s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hD_nn s ⟨hs.1, hs.2.trans ht.2⟩
    have ha_diff : ∀ s ∈ Icc 0 T, ∀ y, |a₁ s y - a₂ s y| ≤ C_a * D s := fun s hs y ↦
      (nonlocal_field_diff_bounds hV₁ hV₂ hη hε hu₁_w2 hu₂_w2 hb₁ hb₂ hM_η
        hB₂₁_nn hB₁₁_nn hB₁₂_nn hV₂_le hV₂'_le hV₁'_le hV₁''_le
        hfp₁ hfp₂ hD_le hs y).1
    have hb_diff : ∀ s ∈ Icc 0 T, ∀ y, |b₁ s y - b₂ s y| ≤ C_d * D s := fun s hs y ↦
      (nonlocal_field_diff_bounds hV₁ hV₂ hη hε hu₁_w2 hu₂_w2 hb₁ hb₂ hM_η
        hB₂₁_nn hB₁₁_nn hB₁₂_nn hV₂_le hV₂'_le hV₁'_le hV₁''_le
        hfp₁ hfp₂ hD_le hs y).2
    have hξ_diff : ∀ τ ∈ Icc 0 t, |ξ₁ τ - ξ₂ τ| ≤ K_ξ * ∫ s in (0 : ℝ)..t, D s := by
      intro τ hτ
      have hflow := abs_charFlow_field_sub_le (d := fun s ↦ C_a * D s) hCb_nn
        hfp₁.a_cont hfp₁.a_lip hfp₂.a_cont hfp₂.a_lip
        (continuousOn_const.mul hD_cont) (fun s hs ↦ mul_nonneg hCa_nn (hD_nn s hs))
        ha_diff ht hτ x
      have hexp_le : Real.exp (C_b * (t - τ)) ≤ Real.exp (C_b * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1, ht.2]) hCb_nn)
      have hint_mono : ∫ s in τ..t, D s ≤ ∫ s in (0 : ℝ)..t, D s := by
        have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := τ) (c := t)
          ((hD_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hτ_Icc)).intervalIntegrable (μ := volume))
          ((hD_cont.mono (uIcc_subset_Icc hτ_Icc ht)).intervalIntegrable (μ := volume))
        have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..τ, D s :=
          intervalIntegral.integral_nonneg hτ.1 fun s hs ↦ hD_nn s ⟨hs.1, hs.2.trans hτ_Icc.2⟩
        linarith
      have hmul_int : ∫ s in τ..t, C_a * D s ≤ C_a * ∫ s in (0 : ℝ)..t, D s := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hint_mono hCa_nn
      calc |ξ₁ τ - ξ₂ τ|
          ≤ Real.exp (C_b * (t - τ)) * ∫ s in τ..t, C_a * D s := hflow
        _ ≤ Real.exp (C_b * T) * (C_a * ∫ s in (0 : ℝ)..t, D s) :=
            mul_le_mul hexp_le hmul_int
              (intervalIntegral.integral_nonneg hτ.2 fun s hs ↦
                mul_nonneg hCa_nn (hD_nn s ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩))
              (Real.exp_pos _).le
        _ = K_ξ * ∫ s in (0 : ℝ)..t, D s := by ring
    have ha₁_lip_norm : ∀ s ∈ Icc 0 T, ∀ y z, ‖a₁ s y - a₁ s z‖ ≤ C_b * ‖y - z‖ :=
      fun s hs y z ↦ by simpa only [Real.norm_eq_abs] using hfp₁.a_lip s hs y z
    have ha₂_lip_norm : ∀ s ∈ Icc 0 T, ∀ y z, ‖a₂ s y - a₂ s z‖ ≤ C_b * ‖y - z‖ :=
      fun s hs y z ↦ by simpa only [Real.norm_eq_abs] using hfp₂.a_lip s hs y z
    have hξ₁_eq : ξ₁ = ODE.nonautFlow a₁ 0 T t x := by
      ext τ; exact charFlow_apply a₁ T τ t x
    have hξ₂_eq : ξ₂ = ODE.nonautFlow a₂ 0 T t x := by
      ext τ; exact charFlow_apply a₂ T τ t x
    have hξ₁_cont : ContinuousOn ξ₁ (Icc 0 T) := by
      rw [hξ₁_eq]
      exact ODE.continuousOn_nonautFlow ht hfp₁.a_cont ha₁_lip_norm x
    have hξ₂_cont : ContinuousOn ξ₂ (Icc 0 T) := by
      rw [hξ₂_eq]
      exact ODE.continuousOn_nonautFlow ht hfp₂.a_cont ha₂_lip_norm x
    have hb₁ξ₁_cont : ContinuousOn (fun τ ↦ b₁ τ (ξ₁ τ)) (Icc 0 T) :=
      hfp₁.b_cont.comp (continuousOn_id.prodMk hξ₁_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hb₂ξ₂_cont : ContinuousOn (fun τ ↦ b₂ τ (ξ₂ τ)) (Icc 0 T) :=
      hfp₂.b_cont.comp (continuousOn_id.prodMk hξ₂_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hI₁_le : |I₁| ≤ C_b * T := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun τ ↦ b₁ τ (ξ₁ τ)) (C := C_b) fun τ hτ ↦ by
          rw [Real.norm_eq_abs]
          exact hfp₁.b_le τ (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht (uIoc_subset_uIcc hτ)) _
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left ht.2 hCb_nn)
    have hI₂_le : |I₂| ≤ C_b * T := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun τ ↦ b₂ τ (ξ₂ τ)) (C := C_b) fun τ hτ ↦ by
          rw [Real.norm_eq_abs]
          exact hfp₂.b_le τ (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht (uIoc_subset_uIcc hτ)) _
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left ht.2 hCb_nn)
    have hI_diff : |I₁ - I₂| ≤ K_I * ∫ s in (0 : ℝ)..t, D s := by
      have hsub : I₁ - I₂ = ∫ τ in (0 : ℝ)..t, (b₁ τ (ξ₁ τ) - b₂ τ (ξ₂ τ)) := by
        rw [← intervalIntegral.integral_sub
          ((hb₁ξ₁_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable (μ := volume))
          ((hb₂ξ₂_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable (μ := volume))]
      rw [hsub]
      let g_bd : ℝ → ℝ := fun τ ↦ L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s) + C_d * D τ
      have hmul_cont : ContinuousOn (fun τ ↦ C_d * D τ) (Icc 0 T) :=
        continuousOn_const.mul hD_cont
      have hg_bd_cont : ContinuousOn g_bd (Icc 0 T) :=
        continuousOn_const.add hmul_cont
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t) ht.1
        (Filter.Eventually.of_forall fun τ hτ ↦ by
          have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
          rw [Real.norm_eq_abs]
          calc |b₁ τ (ξ₁ τ) - b₂ τ (ξ₂ τ)|
              = |(b₁ τ (ξ₁ τ) - b₁ τ (ξ₂ τ)) + (b₁ τ (ξ₂ τ) - b₂ τ (ξ₂ τ))| := by ring_nf
            _ ≤ |b₁ τ (ξ₁ τ) - b₁ τ (ξ₂ τ)| + |b₁ τ (ξ₂ τ) - b₂ τ (ξ₂ τ)| := abs_add_le _ _
            _ ≤ L_b * |ξ₁ τ - ξ₂ τ| + C_d * D τ :=
                add_le_add (hfp₁.b_lip τ hτ_Icc _ _) (hb_diff τ hτ_Icc _)
            _ ≤ L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s) + C_d * D τ :=
                add_le_add (mul_le_mul_of_nonneg_left (hξ_diff τ ⟨hτ.1.le, hτ.2⟩) hLb_nn) le_rfl)
        ((hg_bd_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable (μ := volume))
      rw [Real.norm_eq_abs] at hnorm
      have hint_eval : ∫ τ in (0 : ℝ)..t, g_bd τ =
          (L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s)) * t + C_d * ∫ τ in (0 : ℝ)..t, D τ := by
        dsimp only [g_bd]
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hmul_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable (μ :=
              volume)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t,
          intervalIntegral.integral_const_mul]
      calc |∫ τ in (0 : ℝ)..t, (b₁ τ (ξ₁ τ) - b₂ τ (ξ₂ τ))|
          ≤ (L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s)) * t + C_d * ∫ τ in (0 : ℝ)..t, D τ := by
            rwa [hint_eval] at hnorm
        _ ≤ (L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s)) * T + C_d * ∫ τ in (0 : ℝ)..t, D τ := by
            have hprod_nn : 0 ≤ L_b * (K_ξ * ∫ s in (0 : ℝ)..t, D s) := by positivity
            exact add_le_add (mul_le_mul_of_nonneg_left ht.2 hprod_nn) le_rfl
        _ = K_I * ∫ s in (0 : ℝ)..t, D s := by dsimp only [K_I]; ring
    have hJ₁_le : |J₁| ≤ Real.exp (C_b * T) := by
      dsimp only [J₁]
      rw [charJacobian_apply, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hI₁_le).1])
    have hJ_diff : |J₁ - J₂| ≤ Real.exp (C_b * T) * (K_I * ∫ s in (0 : ℝ)..t, D s) := by
      have hexp_lip : |Real.exp (-I₁) - Real.exp (-I₂)| ≤
          Real.exp (C_b * T) * |(-I₁) - (-I₂)| :=
        abs_lip_of_deriv_le_on_Icc Real.differentiable_exp
          (fun z hz ↦ by
            rw [Real.deriv_exp, abs_of_pos (Real.exp_pos z)]
            exact Real.exp_le_exp.mpr hz.2)
          (abs_le.mp (by rwa [abs_neg])) (abs_le.mp (by rwa [abs_neg]))
      have hneg_eq : |(-I₁) - (-I₂)| = |I₁ - I₂| := by
        rw [show (-I₁) - (-I₂) = -(I₁ - I₂) by ring, abs_neg]
      rw [hneg_eq] at hexp_lip
      dsimp only [J₁, J₂]
      rw [charJacobian_apply, charJacobian_apply]
      exact hexp_lip.trans (mul_le_mul_of_nonneg_left hI_diff (Real.exp_pos _).le)
    have hu₀_le : |u₀ (ξ₂ 0)| ≤ M₀ := by
      rw [← hu₁_init (ξ₂ 0)]
      exact hb₁.val_le 0 ⟨le_rfl, hT.le⟩ (ξ₂ 0)
    have hu₀_lip : |u₀ (ξ₁ 0) - u₀ (ξ₂ 0)| ≤ M₁ * |ξ₁ 0 - ξ₂ 0| := by
      rw [← hu₁_init (ξ₁ 0), ← hu₁_init (ξ₂ 0)]
      exact abs_space_sub_le_of_bounds hu₁_w2 hb₁ ⟨le_rfl, hT.le⟩ (ξ₁ 0) (ξ₂ 0)
    have hrep₁ := hu₁.eq_char_representation hV₁ hV₂ hη hT hε ht x
    have hrep₂ := hu₂.eq_char_representation hV₁ hV₂ hη hT hε ht x
    change u₁ (t, x) = u₀ (ξ₁ 0) * J₁ at hrep₁
    change u₂ (t, x) = u₀ (ξ₂ 0) * J₂ at hrep₂
    dsimp only
    rw [hrep₁, hrep₂,
      show u₀ (ξ₁ 0) * J₁ - u₀ (ξ₂ 0) * J₂ =
        (u₀ (ξ₁ 0) - u₀ (ξ₂ 0)) * J₁ + u₀ (ξ₂ 0) * (J₁ - J₂) by ring]
    have hterm1 : |(u₀ (ξ₁ 0) - u₀ (ξ₂ 0)) * J₁| ≤
        M₁ * Real.exp (C_b * T) * K_ξ * ∫ s in (0 : ℝ)..t, D s := by
      rw [abs_mul]
      have hu0_bd : |u₀ (ξ₁ 0) - u₀ (ξ₂ 0)| ≤ M₁ * (K_ξ * ∫ s in (0 : ℝ)..t, D s) :=
        hu₀_lip.trans (mul_le_mul_of_nonneg_left (hξ_diff 0 ⟨le_rfl, ht.1⟩) hb₁.M₁_nonneg)
      calc _ ≤ (M₁ * (K_ξ * ∫ s in (0 : ℝ)..t, D s)) * Real.exp (C_b * T) :=
            mul_le_mul hu0_bd hJ₁_le (abs_nonneg _) (by have := hb₁.M₁_nonneg; positivity)
        _ = M₁ * Real.exp (C_b * T) * K_ξ * ∫ s in (0 : ℝ)..t, D s := by ring
    have hterm2 : |u₀ (ξ₂ 0) * (J₁ - J₂)| ≤
        M₀ * Real.exp (C_b * T) * K_I * ∫ s in (0 : ℝ)..t, D s := by
      rw [abs_mul]
      calc _ ≤ M₀ * (Real.exp (C_b * T) * (K_I * ∫ s in (0 : ℝ)..t, D s)) :=
            mul_le_mul hu₀_le hJ_diff (abs_nonneg _) hb₁.M₀_nonneg
        _ = M₀ * Real.exp (C_b * T) * K_I * ∫ s in (0 : ℝ)..t, D s := by ring
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (M₁ * Real.exp (C_b * T) * K_ξ * ∫ s in (0 : ℝ)..t, D s) +
          (M₀ * Real.exp (C_b * T) * K_I * ∫ s in (0 : ℝ)..t, D s) := add_le_add hterm1 hterm2
      _ = C * ∫ s in (0 : ℝ)..t, D s := by dsimp only [C]; ring
  have hD_zero : ∀ t ∈ Icc 0 T, D t = 0 :=
    integral_gronwall_zero hT.le hC_nn hD_cont hD_nn hD_gronwall
  intro t ht x
  have hle0 : |u₁ (t, x) - u₂ (t, x)| ≤ 0 := (hD_le t ht x).trans (hD_zero t ht).le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end ConservationLaw
