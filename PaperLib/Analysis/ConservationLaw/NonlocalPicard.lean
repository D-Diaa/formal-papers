module

public import PaperLib.Analysis.ConservationLaw.AnisotropicKernelCalc
public import PaperLib.Analysis.ConservationLaw.LinearTransportFlow
public import PaperLib.Analysis.ConservationLaw.NonlocalScalar
public import PaperLib.Analysis.ConservationLaw.VelocityCutoff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.ConservationLaw.CharacteristicFlowCalc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Global Bielecki Picard Fixed-Point Theory and Maximum Principle for Nonlocal Transport

This module establishes the global existence, uniqueness, and exact characteristic maximum
principle for the nonlocal transport Picard operator associated with the one-dimensional
anisotropic scalar conservation law
$$\partial_t u + \partial_x\bigl(V_1\bigl((V_2(u) * \eta_\varepsilon)(t, x)\bigr)\,u\bigr) = 0,
  \qquad u(0, x) = u_0(x),$$
on $[0, T] \times \mathbb{R}$.

Given a continuous profile $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the nonlocal
velocity field $a[u](s, y) = V_1((V_2(u(s, \cdot)) * \eta_\varepsilon)(y))$ and its spatial
divergence $b[u](s, y) = V_1'((V_2(u(s, \cdot)) * \eta_\varepsilon)(y))\,\partial_y
(V_2(u(s, \cdot)) * \eta_\varepsilon)(y)$ define the Picard step
`ConservationLaw.nonlocalPicardStep` via the linear characteristic transport solver
`ConservationLaw.linearTransportSol`.

Using a time-weighted invariant Lipschitz ball and a Bielecki exponential weight
$e^{-\lambda t}$, the Picard iteration converges uniformly on $[0, T] \times \mathbb{R}$ to a
unique bounded, continuous, spatially Lipschitz fixed point. When $V_1$ is smoothly cut off on
$[\lambda_{\min}, \lambda_{\max}]$ and $V_2$ is clamped to $[\inf u_0, \sup u_0]$ with
$V_1' \ge 0$ and $V_2' \le 0$, an exact mean-value-theorem barrier along backward characteristics
forces every continuous fixed point to remain inside $[\inf u_0, \sup u_0]$. All proofs use
standard Lean axioms.

## Main declarations

* `ConservationLaw.nonlocalVel`, `ConservationLaw.nonlocalDiv`,
  `ConservationLaw.nonlocalPicardStep`: nonlocal transport velocity, spatial divergence, and
  characteristic Picard operator with `_def` and `@[simp, grind =]` `_apply` API lemmas.
* `ConservationLaw.nonlocalPicardStep_zero`: initial-value evaluation at $t = 0$.
* `ConservationLaw.nonlocalPicardStep_congr_vel`: congruence of the Picard step when velocities
  and divergences agree on $[0, T] \times \mathbb{R}$.
* `ConservationLaw.exists_fixedPoint_nonlocalPicard`: global existence of a bounded, continuous,
  spatially Lipschitz fixed point and uniform convergence of Picard iterates on
  $[0, T] \times \mathbb{R}$.
* `ConservationLaw.eq_of_fixedPoint_nonlocalPicard`: global uniqueness of bounded continuous
  spatially Lipschitz fixed points on $[0, T] \times \mathbb{R}$.
* `ConservationLaw.nonlocalPicard_mem_Icc`: exact characteristic MVT maximum principle
  $u(t, x) \in [\inf u_0, \sup u_0]$ for fixed points of the cut-off / clamped nonlocal Picard
  operator.
-/

public section

noncomputable section

namespace ConservationLaw

open MeasureTheory Set Filter Topology Function

/-! ### 1. Nonlocal velocity, divergence, and Picard step operator -/

/-- Nonlocal transport velocity
$a[u](s, y) = V_1\bigl((V_2(u(s, \cdot)) * \eta_\varepsilon)(y)\bigr)$. -/
def nonlocalVel (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) (s y : ℝ) : ℝ :=
  V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y)

/-- Unfolding formula for `nonlocalVel`. -/
theorem nonlocalVel_def (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) :
    nonlocalVel V₁ V₂ η ε u = fun s y ↦ V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) := by
  rfl

/-- Evaluation formula for `nonlocalVel`. -/
@[simp, grind =]
theorem nonlocalVel_apply (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) (s y : ℝ) :
    nonlocalVel V₁ V₂ η ε u s y = V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) := by
  rfl

/-- Spatial divergence of the nonlocal transport velocity:
$b[u](s, y) = V_1'\bigl((V_2(u(s, \cdot)) * \eta_\varepsilon)(y)\bigr)\,
\partial_y (V_2(u(s, \cdot)) * \eta_\varepsilon)(y)$. -/
def nonlocalDiv (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) (s y : ℝ) : ℝ :=
  deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
    deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y

/-- Unfolding formula for `nonlocalDiv`. -/
theorem nonlocalDiv_def (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) :
    nonlocalDiv V₁ V₂ η ε u = fun s y ↦
      deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
        deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y := by
  rfl

/-- Evaluation formula for `nonlocalDiv`. -/
@[simp, grind =]
theorem nonlocalDiv_apply (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) (s y : ℝ) :
    nonlocalDiv V₁ V₂ η ε u s y =
      deriv V₁ (anisoConv η ε (fun z ↦ V₂ (u (s, z))) y) *
        deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y := by
  rfl

/-- Characteristic Picard iteration step for the nonlocal transport equation on $[0, T] \times
\mathbb{R}$. -/
def nonlocalPicardStep (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u₀ : ℝ → ℝ) (T : ℝ)
    (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  linearTransportSol u₀ (nonlocalVel V₁ V₂ η ε u) (nonlocalDiv V₁ V₂ η ε u) T

/-- Unfolding formula for `nonlocalPicardStep`. -/
theorem nonlocalPicardStep_def (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u₀ : ℝ → ℝ) (T : ℝ)
    (u : ℝ × ℝ → ℝ) :
    nonlocalPicardStep V₁ V₂ η ε u₀ T u =
      linearTransportSol u₀ (nonlocalVel V₁ V₂ η ε u) (nonlocalDiv V₁ V₂ η ε u) T := by
  rfl

/-- Evaluation formula for `nonlocalPicardStep`. -/
@[simp, grind =]
theorem nonlocalPicardStep_apply (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u₀ : ℝ → ℝ) (T : ℝ)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    nonlocalPicardStep V₁ V₂ η ε u₀ T u q =
      linearTransportSol u₀ (nonlocalVel V₁ V₂ η ε u) (nonlocalDiv V₁ V₂ η ε u) T q := by
  rfl

/-- Initial condition `(nonlocalPicardStep ... u) (0, x) = u₀ x` for $T \ge 0$. -/
theorem nonlocalPicardStep_zero (V₁ V₂ η : ℝ → ℝ) (ε : ℝ) (u₀ : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (u : ℝ × ℝ → ℝ) (x : ℝ) :
    nonlocalPicardStep V₁ V₂ η ε u₀ T u (0, x) = u₀ x := by
  rw [nonlocalPicardStep_apply, linearTransportSol_zero _ _ _ hT]

/-! ### 2. Congruence lemma for `nonlocalPicardStep` -/

/-- If two nonlocal velocity and divergence fields agree on $[0, T] \times \mathbb{R}$ and the
first velocity field is continuous and spatially Lipschitz on $[0, T] \times \mathbb{R}$, then
the corresponding Picard steps agree pointwise on $[0, T] \times \mathbb{R}$. -/
theorem nonlocalPicardStep_congr_vel
    {V₁ V₂ V₁' V₂' η u₀ : ℝ → ℝ} {ε T C_b : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (ha₁_cont : ContinuousOn (uncurry (nonlocalVel V₁ V₂ η ε u₁)) (Icc 0 T ×ˢ univ))
    (ha₁_lip : ∀ τ ∈ Icc 0 T, ∀ y z,
      |nonlocalVel V₁ V₂ η ε u₁ τ y - nonlocalVel V₁ V₂ η ε u₁ τ z| ≤ C_b * |y - z|)
    (heq_a : ∀ τ ∈ Icc 0 T, ∀ y,
      nonlocalVel V₁ V₂ η ε u₁ τ y = nonlocalVel V₁' V₂' η ε u₂ τ y)
    (heq_b : ∀ τ ∈ Icc 0 T, ∀ y,
      nonlocalDiv V₁ V₂ η ε u₁ τ y = nonlocalDiv V₁' V₂' η ε u₂ τ y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    nonlocalPicardStep V₁ V₂ η ε u₀ T u₁ (t, x) =
      nonlocalPicardStep V₁' V₂' η ε u₀ T u₂ (t, x) := by
  set a₁ := nonlocalVel V₁ V₂ η ε u₁
  set a₂ := nonlocalVel V₁' V₂' η ε u₂
  set b₁ := nonlocalDiv V₁ V₂ η ε u₁
  set b₂ := nonlocalDiv V₁' V₂' η ε u₂
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hCb : 0 ≤ C_b := by
    simpa using (abs_nonneg (a₁ 0 1 - a₁ 0 0)).trans (ha₁_lip 0 h0T 1 0)
  have ha₂_cont : ContinuousOn (uncurry a₂) (Icc 0 T ×ˢ univ) :=
    ha₁_cont.congr fun q hq ↦ (heq_a q.1 hq.1 q.2).symm
  have ha₂_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a₂ τ y - a₂ τ z| ≤ C_b * |y - z| := by
    intro τ hτ y z
    rw [← heq_a τ hτ y, ← heq_a τ hτ z]
    exact ha₁_lip τ hτ y z
  have hflow : ∀ s ∈ Icc 0 t, charFlow a₁ T s t x = charFlow a₂ T s t x := fun s hs ↦ by
    have hle := abs_charFlow_field_sub_le (d := fun _ ↦ (0 : ℝ)) hCb
      ha₁_cont ha₁_lip ha₂_cont ha₂_lip continuousOn_const (fun _ _ ↦ le_rfl)
      (fun τ hτ y ↦ by rw [heq_a τ hτ y, sub_self, abs_zero]) ht hs x
    rw [intervalIntegral.integral_zero, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  rw [nonlocalPicardStep_apply, nonlocalPicardStep_apply,
    linearTransportSol_apply, linearTransportSol_apply,
    charJacobian_apply, charJacobian_apply]
  have h0 : charFlow a₁ T 0 t x = charFlow a₂ T 0 t x := hflow 0 ⟨le_rfl, ht.1⟩
  have hint : ∫ τ in (0 : ℝ)..t, b₁ τ (charFlow a₁ T τ t x) =
      ∫ τ in (0 : ℝ)..t, b₂ τ (charFlow a₂ T τ t x) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht.1] at hτ
      rw [hflow τ hτ, heq_b τ ⟨hτ.1, hτ.2.trans ht.2⟩]
  rw [h0, hint]

/-! ### 3. Private analytic estimates for nonlocal fields and Bielecki contraction -/

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ ξ : ℝ, |deriv f ξ| ≤ C)
    (x y : ℝ) : |f y - f x| ≤ C * |y - x| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f)
      (fun z _ ↦ (hf z).hasDerivAt.hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hderiv z)
      convex_univ (mem_univ x) (mem_univ y)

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

private lemma continuous_slice {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦ u (s, z)) :=
  continuousOn_univ.mp
    (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun z _ ↦ ⟨hs, mem_univ z⟩)

private lemma continuousOn_nonlocalVel {V₁ V₂ η : ℝ → ℝ} {ε T B₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (nonlocalVel V₁ V₂ η ε u)) (Icc 0 T ×ˢ univ) := by
  have hw := continuousOn_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  exact (hV₁.continuous.comp_continuousOn hw).congr fun q _ ↦ by
    simp [uncurry, nonlocalVel_apply]

private lemma continuousOn_nonlocalDiv {V₁ V₂ η : ℝ → ℝ} {ε T B₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (nonlocalDiv V₁ V₂ η ε u)) (Icc 0 T ×ˢ univ) := by
  have hw := continuousOn_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  have hdw := continuousOn_deriv_spatialConv_rescaled hη hε
    (hV₂_cont.comp_continuousOn hu_cont) (fun _ _ _ ↦ hV₂_bdd _)
  exact ((hV₁.continuous_deriv.comp_continuousOn hw).mul hdw).congr fun q _ ↦ by
    simp [uncurry, nonlocalDiv_apply]

private lemma hasDerivAt_nonlocalVel {V₁ V₂ η : ℝ → ℝ} {ε T B₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε) (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    HasDerivAt (nonlocalVel V₁ V₂ η ε u s) (nonlocalDiv V₁ V₂ η ε u s y) y := by
  have hf_cont : Continuous (fun z ↦ V₂ (u (s, z))) :=
    hV₂_cont.comp (continuous_slice hu_cont hs)
  have hw_hd := hasDerivAt_anisoConv hη hε hf_cont (fun _ ↦ hV₂_bdd _) y
  have hw_hd' : HasDerivAt (anisoConv η ε (fun z ↦ V₂ (u (s, z))))
      (deriv (anisoConv η ε (fun z ↦ V₂ (u (s, z)))) y) y := by
    rw [hw_hd.deriv]; exact hw_hd
  have hcomp := (hV₁.differentiable _).hasDerivAt.comp y hw_hd'
  simpa [Function.comp_def, nonlocalVel_def, nonlocalDiv_apply] using hcomp

private lemma abs_nonlocalDiv_le {V₁ V₂ η : ℝ → ℝ} {ε T A₁ B₂₀ M_η : ℝ} {u : ℝ × ℝ → ℝ}
    (hA₁_nn : 0 ≤ A₁) (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    |nonlocalDiv V₁ V₂ η ε u s y| ≤ A₁ * (2 * B₂₀ * (M_η / ε)) := by
  have hf_cont : Continuous (fun z ↦ V₂ (u (s, z))) :=
    hV₂_cont.comp (continuous_slice hu_cont hs)
  rw [nonlocalDiv_apply, abs_mul]
  exact mul_le_mul (hA₁ _) (abs_deriv_anisoConv_le hη hε hMη hf_cont (fun _ ↦ hV₂_bdd _) y)
    (abs_nonneg _) hA₁_nn

private lemma abs_nonlocalVel_sub_le {V₁ V₂ η : ℝ → ℝ} {ε T A₁ B₂₀ M_η : ℝ} {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hA₁_nn : 0 ≤ A₁) (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) (x y : ℝ) :
    |nonlocalVel V₁ V₂ η ε u s y - nonlocalVel V₁ V₂ η ε u s x| ≤
      A₁ * (2 * B₂₀ * (M_η / ε)) * |y - x| := by
  refine abs_sub_le_of_abs_deriv_le
    (fun z ↦ (hasDerivAt_nonlocalVel hV₁ hV₂_cont hV₂_bdd hη hε hu_cont hs z).differentiableAt)
    (fun z ↦ ?_) x y
  rw [(hasDerivAt_nonlocalVel hV₁ hV₂_cont hV₂_bdd hη hε hu_cont hs z).deriv]
  exact abs_nonlocalDiv_le hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu_cont hs z

private lemma abs_nonlocalDiv_space_lip {V₁ V₂ η : ℝ → ℝ} {ε T A₁ A₂ B₂₀ B₂₁ M_η L_s : ℝ}
    {u : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (hu_lip : ∀ y z, |u (s, y) - u (s, z)| ≤ L_s * |y - z|)
    (x y : ℝ) :
    |nonlocalDiv V₁ V₂ η ε u s y - nonlocalDiv V₁ V₂ η ε u s x| ≤
      (A₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + A₁ * (2 * B₂₁ * (M_η / ε)) * L_s) * |y - x| := by
  have hB₂₀ : 0 ≤ B₂₀ := (abs_nonneg (V₂ 0)).trans (hV₂_bdd 0)
  have hB₂₁ : 0 ≤ B₂₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  have hMη_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  have hK : 0 ≤ 2 * B₂₀ * (M_η / ε) := by positivity
  let f : ℝ → ℝ := fun z ↦ V₂ (u (s, z))
  have hf_cont : Continuous f := hV₂_cont.comp (continuous_slice hu_cont hs)
  have hf_bdd : ∀ z, |f z| ≤ B₂₀ := fun _ ↦ hV₂_bdd _
  have hf_lip : ∀ z₁ z₂, |f z₁ - f z₂| ≤ (B₂₁ * L_s) * |z₁ - z₂| := fun z₁ z₂ ↦ by
    calc |V₂ (u (s, z₁)) - V₂ (u (s, z₂))|
        ≤ B₂₁ * |u (s, z₁) - u (s, z₂)| := hV₂_lip _ _
      _ ≤ B₂₁ * (L_s * |z₁ - z₂|) := mul_le_mul_of_nonneg_left (hu_lip z₁ z₂) hB₂₁
      _ = (B₂₁ * L_s) * |z₁ - z₂| := by ring
  have hw_lip : |anisoConv η ε f y - anisoConv η ε f x| ≤ (2 * B₂₀ * (M_η / ε)) * |y - x| :=
    abs_sub_le_of_abs_deriv_le
      (fun z ↦ (hasDerivAt_anisoConv hη hε hf_cont hf_bdd z).differentiableAt)
      (fun z ↦ abs_deriv_anisoConv_le hη hε hMη hf_cont hf_bdd z) x y
  have hV₁'_lip : |deriv V₁ (anisoConv η ε f y) - deriv V₁ (anisoConv η ε f x)| ≤
      A₂ * (2 * B₂₀ * (M_η / ε)) * |y - x| := by
    calc |deriv V₁ (anisoConv η ε f y) - deriv V₁ (anisoConv η ε f x)|
        ≤ A₂ * |anisoConv η ε f y - anisoConv η ε f x| :=
          abs_sub_le_of_abs_deriv_le hV₁.differentiable_deriv hA₂ _ _
      _ ≤ A₂ * ((2 * B₂₀ * (M_η / ε)) * |y - x|) := mul_le_mul_of_nonneg_left hw_lip hA₂_nn
      _ = A₂ * (2 * B₂₀ * (M_η / ε)) * |y - x| := by ring
  have hdw_lip : |deriv (anisoConv η ε f) y - deriv (anisoConv η ε f) x| ≤
      2 * (B₂₁ * L_s) * (M_η / ε) * |y - x| :=
    abs_deriv_anisoConv_lip hη hε hMη hf_cont hf_bdd hf_lip x y
  calc |nonlocalDiv V₁ V₂ η ε u s y - nonlocalDiv V₁ V₂ η ε u s x|
      ≤ |deriv V₁ (anisoConv η ε f y) - deriv V₁ (anisoConv η ε f x)| *
          (2 * B₂₀ * (M_η / ε)) +
        A₁ * |deriv (anisoConv η ε f) y - deriv (anisoConv η ε f) x| :=
        abs_mul_sub_mul_le' (hA₁ (anisoConv η ε f x))
          (abs_deriv_anisoConv_le hη hε hMη hf_cont hf_bdd y)
    _ ≤ (A₂ * (2 * B₂₀ * (M_η / ε)) * |y - x|) * (2 * B₂₀ * (M_η / ε)) +
        A₁ * (2 * (B₂₁ * L_s) * (M_η / ε) * |y - x|) :=
        add_le_add (mul_le_mul_of_nonneg_right hV₁'_lip hK)
          (mul_le_mul_of_nonneg_left hdw_lip hA₁_nn)
    _ = (A₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + A₁ * (2 * B₂₁ * (M_η / ε)) * L_s) * |y - x| := by
        ring

private lemma abs_nonlocalVel_diff_le {V₁ V₂ η : ℝ → ℝ} {ε T A₁ B₂₀ B₂₁ D : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hA₁_nn : 0 ≤ A₁) (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η) (hε : 0 < ε)
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T ×ˢ univ))
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (hD : ∀ z, |u₁ (s, z) - u₂ (s, z)| ≤ D) (y : ℝ) :
    |nonlocalVel V₁ V₂ η ε u₁ s y - nonlocalVel V₁ V₂ η ε u₂ s y| ≤ A₁ * B₂₁ * D := by
  have hB₂₁ : 0 ≤ B₂₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  have hf₁ : Continuous (fun z ↦ V₂ (u₁ (s, z))) := hV₂_cont.comp (continuous_slice hu₁_cont hs)
  have hf₂ : Continuous (fun z ↦ V₂ (u₂ (s, z))) := hV₂_cont.comp (continuous_slice hu₂_cont hs)
  have hdiff : ∀ z, |V₂ (u₁ (s, z)) - V₂ (u₂ (s, z))| ≤ B₂₁ * D := fun z ↦
    (hV₂_lip _ _).trans (mul_le_mul_of_nonneg_left (hD z) hB₂₁)
  have hw := abs_anisoConv_sub_le hη hε hf₁ hf₂ (fun _ ↦ hV₂_bdd _) (fun _ ↦ hV₂_bdd _) hdiff y
  calc |nonlocalVel V₁ V₂ η ε u₁ s y - nonlocalVel V₁ V₂ η ε u₂ s y|
      ≤ A₁ * |anisoConv η ε (fun z ↦ V₂ (u₁ (s, z))) y -
          anisoConv η ε (fun z ↦ V₂ (u₂ (s, z))) y| :=
        abs_sub_le_of_abs_deriv_le hV₁.differentiable hA₁ _ _
    _ ≤ A₁ * (B₂₁ * D) := mul_le_mul_of_nonneg_left hw hA₁_nn
    _ = A₁ * B₂₁ * D := by ring

private lemma abs_nonlocalDiv_diff_le {V₁ V₂ η : ℝ → ℝ} {ε T A₁ A₂ B₂₀ B₂₁ M_η D : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hV₁ : MemW3InftyGlobal V₁) (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η) (hε : 0 < ε)
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T ×ˢ univ))
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) (hD : ∀ z, |u₁ (s, z) - u₂ (s, z)| ≤ D) (y : ℝ) :
    |nonlocalDiv V₁ V₂ η ε u₁ s y - nonlocalDiv V₁ V₂ η ε u₂ s y| ≤
      (A₂ * B₂₁ * (2 * B₂₀ * (M_η / ε)) + A₁ * (2 * B₂₁ * (M_η / ε))) * D := by
  have hB₂₀ : 0 ≤ B₂₀ := (abs_nonneg (V₂ 0)).trans (hV₂_bdd 0)
  have hB₂₁ : 0 ≤ B₂₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  have hMη_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  have hK : 0 ≤ 2 * B₂₀ * (M_η / ε) := by positivity
  let f₁ : ℝ → ℝ := fun z ↦ V₂ (u₁ (s, z))
  let f₂ : ℝ → ℝ := fun z ↦ V₂ (u₂ (s, z))
  have hf₁ : Continuous f₁ := hV₂_cont.comp (continuous_slice hu₁_cont hs)
  have hf₂ : Continuous f₂ := hV₂_cont.comp (continuous_slice hu₂_cont hs)
  have hdiff : ∀ z, |f₁ z - f₂ z| ≤ B₂₁ * D := fun z ↦
    (hV₂_lip _ _).trans (mul_le_mul_of_nonneg_left (hD z) hB₂₁)
  have hw := abs_anisoConv_sub_le hη hε hf₁ hf₂ (fun _ ↦ hV₂_bdd _) (fun _ ↦ hV₂_bdd _) hdiff y
  have hdw := abs_deriv_anisoConv_sub_le hη hε hMη hf₁ hf₂
    (fun _ ↦ hV₂_bdd _) (fun _ ↦ hV₂_bdd _) hdiff y
  have hV₁' : |deriv V₁ (anisoConv η ε f₁ y) - deriv V₁ (anisoConv η ε f₂ y)| ≤
      A₂ * (B₂₁ * D) :=
    (abs_sub_le_of_abs_deriv_le hV₁.differentiable_deriv hA₂ _ _).trans
      (mul_le_mul_of_nonneg_left hw hA₂_nn)
  calc |nonlocalDiv V₁ V₂ η ε u₁ s y - nonlocalDiv V₁ V₂ η ε u₂ s y|
      ≤ |deriv V₁ (anisoConv η ε f₁ y) - deriv V₁ (anisoConv η ε f₂ y)| *
          (2 * B₂₀ * (M_η / ε)) +
        A₁ * |deriv (anisoConv η ε f₁) y - deriv (anisoConv η ε f₂) y| :=
        abs_mul_sub_mul_le' (hA₁ (anisoConv η ε f₂ y))
          (abs_deriv_anisoConv_le hη hε hMη hf₁ (fun _ ↦ hV₂_bdd _) y)
    _ ≤ (A₂ * (B₂₁ * D)) * (2 * B₂₀ * (M_η / ε)) +
        A₁ * (2 * (B₂₁ * D) * (M_η / ε)) :=
        add_le_add (mul_le_mul_of_nonneg_right hV₁' hK)
          (mul_le_mul_of_nonneg_left hdw hA₁_nn)
    _ = (A₂ * B₂₁ * (2 * B₂₀ * (M_η / ε)) + A₁ * (2 * B₂₁ * (M_η / ε))) * D := by ring

private lemma integral_exp_mul_le {lam t : ℝ} (hlam : 0 < lam) :
    ∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) ≤ Real.exp (lam * t) / lam := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ Real.exp (lam * s) / lam) (Real.exp (lam * τ)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * s) lam τ := by
      simpa using (hasDerivAt_id τ).const_mul lam
    have h2 : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * τ) * lam) τ :=
      h1.exp
    have h3 := h2.div_const lam
    simpa [mul_div_cancel_right₀ _ hlam.ne'] using h3
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
  have hpos : 0 < 1 / lam := div_pos one_pos hlam
  linarith

/-- Bielecki contraction estimate for `nonlocalPicardStep` on $[0, T] \times \mathbb{R}$. -/
private lemma bielecki_contraction_step
    {V₁ V₂ η u₀ : ℝ → ℝ} {ε T M₀ M₁ A₁ A₂ B₂₀ B₂₁ M_η L₁ : ℝ}
    (hT : 0 < T) (hε : 0 < ε)
    (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁)
    (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀) (hu₀_lip : ∀ y z, |u₀ y - u₀ z| ≤ M₁ * |y - z|)
    (hV₁ : MemW3InftyGlobal V₁) (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂)
    (hA₁ : ∀ ξ, |deriv V₁ ξ| ≤ A₁) (hA₂ : ∀ ξ, |deriv (deriv V₁) ξ| ≤ A₂)
    (hV₂_cont : Continuous V₂) (hV₂_bdd : ∀ r, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η) (hMη : ∀ x, |η x| ≤ M_η)
    (hL₁_nn : 0 ≤ L₁) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ {u₁ u₂ : ℝ × ℝ → ℝ} {Δ : ℝ},
        ContinuousOn u₁ (Icc 0 T ×ˢ univ) →
        ContinuousOn u₂ (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc 0 T, ∀ x y, |u₁ (s, y) - u₁ (s, x)| ≤ L₁ * |y - x|) →
        0 ≤ Δ →
        (∀ s ∈ Icc 0 T, ∀ x, |u₁ (s, x) - u₂ (s, x)| ≤ Δ * Real.exp (lam * s)) →
        ∀ t ∈ Icc 0 T, ∀ x,
          |nonlocalPicardStep V₁ V₂ η ε u₀ T u₁ (t, x) -
            nonlocalPicardStep V₁ V₂ η ε u₀ T u₂ (t, x)| ≤
            (1 / 2 : ℝ) * Δ * Real.exp (lam * t) := by
  have hB₂₀ : 0 ≤ B₂₀ := (abs_nonneg (V₂ 0)).trans (hV₂_bdd 0)
  have hB₂₁ : 0 ≤ B₂₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  have hMη_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  let C_b : ℝ := A₁ * (2 * B₂₀ * (M_η / ε))
  let L_b : ℝ := A₂ * (2 * B₂₀ * (M_η / ε)) ^ 2 + A₁ * (2 * B₂₁ * (M_η / ε)) * L₁
  let K_a : ℝ := A₁ * B₂₁
  let K_b : ℝ := A₂ * B₂₁ * (2 * B₂₀ * (M_η / ε)) + A₁ * (2 * B₂₁ * (M_η / ε))
  let K_tot : ℝ := M₁ * Real.exp (2 * C_b * T) * K_a +
    M₀ * Real.exp (C_b * T) * (T * L_b * Real.exp (C_b * T) * K_a + K_b)
  have hKa_nn : 0 ≤ K_a := by positivity
  have hKb_nn : 0 ≤ K_b := by positivity
  have hLb_nn : 0 ≤ L_b := by positivity
  have hKtot_nn : 0 ≤ K_tot := by positivity
  let lam : ℝ := 2 * K_tot + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  refine ⟨lam, hlam_pos, fun {u₁ u₂ Δ} hu₁_cont hu₂_cont hu₁_lip hΔ hdiff t ht x ↦ ?_⟩
  let d_a : ℝ → ℝ := fun τ ↦ K_a * (Δ * Real.exp (lam * τ))
  let d_b : ℝ → ℝ := fun τ ↦ K_b * (Δ * Real.exp (lam * τ))
  have hsub := abs_linearTransportSol_field_sub_le
    (d_a := d_a) (d_b := d_b) (C_b := C_b) (C₂ := C_b) (L_b := L_b)
    hu₀_bdd hu₀_lip
    (continuousOn_nonlocalVel hV₁ hV₂_cont hV₂_bdd hη hε hu₁_cont)
    (fun τ hτ y z ↦ abs_nonlocalVel_sub_le hV₁ hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu₁_cont
      hτ z y)
    (continuousOn_nonlocalVel hV₁ hV₂_cont hV₂_bdd hη hε hu₂_cont)
    (fun τ hτ y z ↦ abs_nonlocalVel_sub_le hV₁ hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu₂_cont
      hτ z y)
    (continuousOn_nonlocalDiv hV₁ hV₂_cont hV₂_bdd hη hε hu₁_cont)
    (fun τ hτ y ↦ abs_nonlocalDiv_le hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu₁_cont hτ y)
    (fun τ hτ y z ↦ abs_nonlocalDiv_space_lip hV₁ hA₁_nn hA₂_nn hA₁ hA₂ hV₂_cont hV₂_bdd
      hV₂_lip hη hMη hε hu₁_cont hτ (fun a b ↦ hu₁_lip τ hτ b a) z y)
    (continuousOn_nonlocalDiv hV₁ hV₂_cont hV₂_bdd hη hε hu₂_cont)
    (fun τ hτ y ↦ abs_nonlocalDiv_le hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu₂_cont hτ y)
    ((continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn)
    (fun τ _ ↦ by dsimp [d_a]; positivity)
    (fun τ hτ y ↦ by
      simpa [d_a, K_a, mul_assoc] using abs_nonlocalVel_diff_le hV₁ hA₁_nn hA₁ hV₂_cont hV₂_bdd
        hV₂_lip hη hε hu₁_cont hu₂_cont hτ (hdiff τ hτ) y)
    ((continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn)
    (fun τ hτ y ↦ by
      simpa [d_b, K_b, mul_assoc] using abs_nonlocalDiv_diff_le hV₁ hA₁_nn hA₂_nn hA₁ hA₂
        hV₂_cont hV₂_bdd hV₂_lip hη hMη hε hu₁_cont hu₂_cont hτ (hdiff τ hτ) y)
    ht x
  have hI_exp := integral_exp_mul_le (t := t) hlam_pos
  have hI_a : ∫ τ in (0 : ℝ)..t, d_a τ ≤ K_a * Δ * (Real.exp (lam * t) / lam) := by
    have heq : (fun τ ↦ d_a τ) = fun τ ↦ (K_a * Δ) * Real.exp (lam * τ) := by
      ext τ; dsimp [d_a]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI_exp (mul_nonneg hKa_nn hΔ)
  have hI_b : ∫ τ in (0 : ℝ)..t, d_b τ ≤ K_b * Δ * (Real.exp (lam * t) / lam) := by
    have heq : (fun τ ↦ d_b τ) = fun τ ↦ (K_b * Δ) * Real.exp (lam * τ) := by
      ext τ; dsimp [d_b]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI_exp (mul_nonneg hKb_nn hΔ)
  have hKdiv : K_tot / lam ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [lam]; linarith
  calc |nonlocalPicardStep V₁ V₂ η ε u₀ T u₁ (t, x) -
        nonlocalPicardStep V₁ V₂ η ε u₀ T u₂ (t, x)|
      ≤ M₁ * Real.exp (2 * C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
        M₀ * Real.exp (C_b * T) *
          (T * L_b * Real.exp (C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
            ∫ τ in (0 : ℝ)..t, d_b τ) := hsub
    _ ≤ M₁ * Real.exp (2 * C_b * T) * (K_a * Δ * (Real.exp (lam * t) / lam)) +
        M₀ * Real.exp (C_b * T) *
          (T * L_b * Real.exp (C_b * T) * (K_a * Δ * (Real.exp (lam * t) / lam)) +
            K_b * Δ * (Real.exp (lam * t) / lam)) := by
        gcongr
    _ = (K_tot / lam) * (Δ * Real.exp (lam * t)) := by
        dsimp [K_tot]; ring
    _ ≤ (1 / 2 : ℝ) * (Δ * Real.exp (lam * t)) :=
        mul_le_mul_of_nonneg_right hKdiv (by positivity)
    _ = (1 / 2 : ℝ) * Δ * Real.exp (lam * t) := by ring

private lemma geometric_telescope_bound {f : ℕ → ℝ} {C : ℝ}
    (hstep : ∀ n : ℕ, |f (n + 1) - f n| ≤ C * (1 / 2 : ℝ) ^ n) (n k : ℕ) :
    |f (n + k) - f n| ≤ 2 * C * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc |f (n + (k + 1)) - f n|
        = |(f (n + k + 1) - f (n + k)) + (f (n + k) - f n)| := by
          congr 1; ring_nf
      _ ≤ |f (n + k + 1) - f (n + k)| + |f (n + k) - f n| := abs_add_le _ _
      _ ≤ C * (1 / 2 : ℝ) ^ (n + k) +
          2 * C * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) :=
          add_le_add (hstep (n + k)) ih
      _ = 2 * C * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [pow_add, pow_succ]; ring

/-! ### 4. Global Bielecki Picard fixed-point existence and uniqueness -/

/-- **Global Bielecki Picard fixed-point existence**: for $u_0 \in W^{2,\infty}(\mathbb{R})$,
$V_1 \in W^{3,\infty}(\mathbb{R})$, bounded globally Lipschitz continuous $V_2$, anisotropic
kernel $\eta$, $T > 0$, and $\varepsilon > 0$, the Picard iterates
$u^{(n)} = \Phi^n(u_0)$ of `nonlocalPicardStep` converge uniformly on $[0, T] \times \mathbb{R}$
to a continuous, uniformly bounded, uniformly spatially Lipschitz fixed point $u$ of
`nonlocalPicardStep`. -/
theorem exists_fixedPoint_nonlocalPicard
    {V₁ V₂ η u₀ : ℝ → ℝ} {ε T B₂₀ B₂₁ : ℝ}
    (hu₀ : MemW2InftyReal u₀)
    (hV₁ : MemW3InftyGlobal V₁)
    (hV₂_cont : Continuous V₂)
    (hV₂_bdd : ∀ r : ℝ, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂ : ℝ, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η)
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ u : ℝ × ℝ → ℝ, ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ContinuousOn u (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, |u (t, x)| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, y) - u (t, x)| ≤ L * |y - x|) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, nonlocalPicardStep V₁ V₂ η ε u₀ T u (t, x) = u (t, x)) ∧
      (∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
        |((nonlocalPicardStep V₁ V₂ η ε u₀ T)^[n] (fun q : ℝ × ℝ ↦ u₀ q.2)) (t, x) -
          u (t, x)| ≤ δ) := by
  obtain ⟨M₀, M₁, _, hM₀_nn, hM₁_nn, _, hu₀_bdd, hu₀_deriv_bdd, _⟩ := hu₀.hasBounds
  have hu₀_lip : ∀ x y : ℝ, |u₀ y - u₀ x| ≤ M₁ * |y - x| :=
    abs_sub_le_of_abs_deriv_le hu₀.differentiable hu₀_deriv_bdd
  obtain ⟨A₀, A₁, A₂, _, hA₀_nn, hA₁_nn, hA₂_nn, _, hA₀, hA₁, hA₂, _⟩ := hV₁.hasBounds
  obtain ⟨M_η, hMη⟩ := hη.bounded
  have hB₂₀ : 0 ≤ B₂₀ := (abs_nonneg (V₂ 0)).trans (hV₂_bdd 0)
  have hB₂₁ : 0 ≤ B₂₁ := by simpa using (abs_nonneg (V₂ 1 - V₂ 0)).trans (hV₂_lip 1 0)
  have hMη_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  let C_b : ℝ := A₁ * (2 * B₂₀ * (M_η / ε))
  let c₁ : ℝ := A₂ * (2 * B₂₀ * (M_η / ε)) ^ 2
  let c₂ : ℝ := A₁ * (2 * B₂₁ * (M_η / ε))
  have hCb_nn : 0 ≤ C_b := by positivity
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let B : ℝ := M₀ * Real.exp (C_b * T)
  let L₀ : ℝ :=
    max M₁ (2 * (M₁ * Real.exp (2 * C_b * T) + M₀ * Real.exp (2 * C_b * T) * c₁ * T) + 1)
  let μ : ℝ := 2 * M₀ * Real.exp (2 * C_b * T) * c₂ + 1
  have hB_nn : 0 ≤ B := by positivity
  have hL₀_nn : 0 ≤ L₀ := hM₁_nn.trans (le_max_left _ _)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  let Φ : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := nonlocalPicardStep V₁ V₂ η ε u₀ T
  let un : ℕ → ℝ × ℝ → ℝ := fun n ↦ Φ^[n] (fun q : ℝ × ℝ ↦ u₀ q.2)
  -- Step 1: Invariance of the time-weighted Lipschitz ball under Φ
  have hinv : ∀ u : ℝ × ℝ → ℝ,
      ContinuousOn u (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ x y, |u (t, y) - u (t, x)| ≤ L₀ * Real.exp (μ * t) * |y - x|) →
      ContinuousOn (Φ u) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ x, |Φ u (t, x)| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ x y,
        |Φ u (t, y) - Φ u (t, x)| ≤ L₀ * Real.exp (μ * t) * |y - x|) := by
    intro u hu_cont hu_lip
    have ha_cont := continuousOn_nonlocalVel hV₁ hV₂_cont hV₂_bdd hη hε hu_cont
    have hb_cont := continuousOn_nonlocalDiv hV₁ hV₂_cont hV₂_bdd hη hε hu_cont
    have ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |nonlocalVel V₁ V₂ η ε u τ y| ≤ A₀ :=
      fun _ _ _ ↦ hA₀ _
    have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z,
        |nonlocalVel V₁ V₂ η ε u τ y - nonlocalVel V₁ V₂ η ε u τ z| ≤ C_b * |y - z| :=
      fun τ hτ y z ↦ abs_nonlocalVel_sub_le hV₁ hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu_cont
        hτ z y
    have hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |nonlocalDiv V₁ V₂ η ε u τ y| ≤ C_b :=
      fun τ hτ y ↦ abs_nonlocalDiv_le hA₁_nn hA₁ hV₂_cont hV₂_bdd hη hMη hε hu_cont hτ y
    refine ⟨continuousOn_linearTransportSol hA₀_nn hCb_nn hu₀.continuous ha_cont ha_bdd ha_lip
        hb_cont,
      fun t ht x ↦ abs_linearTransportSol_le hu₀_bdd hb_bdd ht x,
      fun t ht x y ↦ ?_⟩
    let L_b : ℝ → ℝ := fun τ ↦ c₁ + c₂ * (L₀ * Real.exp (μ * τ))
    have hlip_step := abs_linearTransportSol_space_lip_weighted (L_b := L_b)
      hu₀_bdd (fun y₁ y₂ ↦ hu₀_lip y₂ y₁) ha_cont ha_lip hb_cont hb_bdd
      ((continuous_const.add (continuous_const.mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))))).continuousOn)
      (fun τ _ ↦ by dsimp [L_b]; positivity)
      (fun τ hτ y₁ y₂ ↦ abs_nonlocalDiv_space_lip hV₁ hA₁_nn hA₂_nn hA₁ hA₂ hV₂_cont hV₂_bdd
        hV₂_lip hη hMη hε hu_cont hτ (fun a b ↦ hu_lip τ hτ b a) y₂ y₁)
      ht x y
    have hint_Lb : ∫ τ in (0 : ℝ)..t, L_b τ ≤
        c₁ * T + c₂ * L₀ * (Real.exp (μ * t) / μ) := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₁) volume 0 t := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun τ ↦ c₂ * (L₀ * Real.exp (μ * τ))) volume 0 t :=
        (continuous_const.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
      have heq : (fun τ ↦ c₂ * (L₀ * Real.exp (μ * τ))) =
          fun τ ↦ (c₂ * L₀) * Real.exp (μ * τ) := by ext τ; ring
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, heq, intervalIntegral.integral_const_mul]
      have hle1 : t * c₁ ≤ c₁ * T := by
        rw [mul_comm t c₁]
        exact mul_le_mul_of_nonneg_left ht.2 hc₁_nn
      have hle2 : c₂ * L₀ * (∫ τ in (0 : ℝ)..t, Real.exp (μ * τ)) ≤
          c₂ * L₀ * (Real.exp (μ * t) / μ) :=
        mul_le_mul_of_nonneg_left (integral_exp_mul_le hμ_pos) (mul_nonneg hc₂_nn hL₀_nn)
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (μ * t) := Real.one_le_exp (mul_nonneg hμ_pos.le ht.1)
    have hcoeff1 : M₁ * Real.exp (2 * C_b * T) +
        M₀ * Real.exp (2 * C_b * T) * (c₁ * T) ≤ (L₀ / 2) * Real.exp (μ * t) := by
      have hbase : M₁ * Real.exp (2 * C_b * T) +
          M₀ * Real.exp (2 * C_b * T) * (c₁ * T) ≤ L₀ / 2 := by
        have hle := le_max_right M₁
          (2 * (M₁ * Real.exp (2 * C_b * T) + M₀ * Real.exp (2 * C_b * T) * c₁ * T) + 1)
        dsimp [L₀] at *
        linarith
      calc M₁ * Real.exp (2 * C_b * T) + M₀ * Real.exp (2 * C_b * T) * (c₁ * T)
          ≤ L₀ / 2 := hbase
        _ = (L₀ / 2) * 1 := by ring
        _ ≤ (L₀ / 2) * Real.exp (μ * t) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    have hcoeff2 : M₀ * Real.exp (2 * C_b * T) * (c₂ * L₀ * (Real.exp (μ * t) / μ)) ≤
        (L₀ / 2) * Real.exp (μ * t) := by
      have hfrac : M₀ * Real.exp (2 * C_b * T) * c₂ / μ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hμ_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [μ]; linarith
      calc M₀ * Real.exp (2 * C_b * T) * (c₂ * L₀ * (Real.exp (μ * t) / μ))
          = (M₀ * Real.exp (2 * C_b * T) * c₂ / μ) * (L₀ * Real.exp (μ * t)) := by ring
        _ ≤ (1 / 2 : ℝ) * (L₀ * Real.exp (μ * t)) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (L₀ / 2) * Real.exp (μ * t) := by ring
    refine hlip_step.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc M₁ * Real.exp (2 * C_b * T) +
          M₀ * Real.exp (2 * C_b * T) * ∫ τ in (0 : ℝ)..t, L_b τ
        ≤ M₁ * Real.exp (2 * C_b * T) +
          M₀ * Real.exp (2 * C_b * T) * (c₁ * T + c₂ * L₀ * (Real.exp (μ * t) / μ)) := by
          gcongr
      _ = (M₁ * Real.exp (2 * C_b * T) + M₀ * Real.exp (2 * C_b * T) * (c₁ * T)) +
          M₀ * Real.exp (2 * C_b * T) * (c₂ * L₀ * (Real.exp (μ * t) / μ)) := by ring
      _ ≤ (L₀ / 2) * Real.exp (μ * t) + (L₀ / 2) * Real.exp (μ * t) :=
          add_le_add hcoeff1 hcoeff2
      _ = L₀ * Real.exp (μ * t) := by ring
  -- Step 2: Every Picard iterate un n stays in the invariant ball
  have hun_in : ∀ n : ℕ,
      ContinuousOn (un n) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ x, |un n (t, x)| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ x y,
        |un n (t, y) - un n (t, x)| ≤ L₀ * Real.exp (μ * t) * |y - x|) := by
    intro n
    induction n with
    | zero =>
      refine ⟨(hu₀.continuous.comp continuous_snd).continuousOn,
        fun t _ x ↦ (hu₀_bdd x).trans (by
          calc M₀ = M₀ * 1 := (mul_one M₀).symm
            _ ≤ M₀ * Real.exp (C_b * T) :=
                mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hM₀_nn),
        fun t ht x y ↦ (hu₀_lip x y).trans (mul_le_mul_of_nonneg_right (by
          calc M₁ ≤ L₀ := le_max_left _ _
            _ = L₀ * 1 := (mul_one L₀).symm
            _ ≤ L₀ * Real.exp (μ * t) :=
                mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hμ_pos.le ht.1)) hL₀_nn)
          (abs_nonneg _))⟩
    | succ n ih =>
      have hsucc : un (n + 1) = Φ (un n) := by
        dsimp [un]; exact Function.iterate_succ_apply' Φ n _
      rw [hsucc]
      exact hinv (un n) ih.1 ih.2.2
  let L : ℝ := L₀ * Real.exp (μ * T)
  have hL_nn : 0 ≤ L := by positivity
  have hun_lip : ∀ n, ∀ t ∈ Icc 0 T, ∀ x y, |un n (t, y) - un n (t, x)| ≤ L * |y - x| :=
    fun n t ht x y ↦ ((hun_in n).2.2 t ht x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ_pos.le))
        hL₀_nn)
      (abs_nonneg _))
  -- Step 3: Bielecki geometric contraction for un (n + 1) - un n
  obtain ⟨lam, hlam_pos, hcontr⟩ := bielecki_contraction_step hT hε hM₀_nn hM₁_nn hu₀_bdd
    (fun y z ↦ hu₀_lip z y) hV₁ hA₁_nn hA₂_nn hA₁ hA₂ hV₂_cont hV₂_bdd hV₂_lip hη hMη hL_nn
  have hstep_bielecki : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x,
      |un (n + 1) (t, x) - un n (t, x)| ≤
        ((1 / 2 : ℝ) ^ n * (2 * B)) * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      calc |un 1 (t, x) - un 0 (t, x)|
          ≤ |un 1 (t, x)| + |un 0 (t, x)| := abs_sub _ _
        _ ≤ B + B := add_le_add ((hun_in 1).2.1 t ht x) ((hun_in 0).2.1 t ht x)
        _ = (1 / 2 : ℝ) ^ 0 * (2 * B) * 1 := by ring
        _ ≤ (1 / 2 : ℝ) ^ 0 * (2 * B) * Real.exp (lam * t) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hlam_pos.le ht.1))
              (by positivity)
    | succ n ih =>
      intro t ht x
      have h1 : un (n + 2) (t, x) = Φ (un (n + 1)) (t, x) :=
        congrFun (Function.iterate_succ_apply' Φ (n + 1) _) (t, x)
      have h2 : un (n + 1) (t, x) = Φ (un n) (t, x) :=
        congrFun (Function.iterate_succ_apply' Φ n _) (t, x)
      rw [h1, h2]
      have hle := hcontr (hun_in (n + 1)).1 (hun_in n).1 (hun_lip (n + 1)) (by positivity) ih t ht x
      refine hle.trans_eq ?_
      rw [pow_succ]; ring
  let C_u : ℝ := 2 * B * Real.exp (lam * T)
  have hCu_nn : 0 ≤ C_u := by positivity
  have hstep_unif : ∀ n : ℕ, ∀ q ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      |un (n + 1) q - un n q| ≤ C_u * (1 / 2 : ℝ) ^ n := by
    intro n ⟨t, x⟩ hq
    calc |un (n + 1) (t, x) - un n (t, x)|
        ≤ ((1 / 2 : ℝ) ^ n * (2 * B)) * Real.exp (lam * t) := hstep_bielecki n t hq.1 x
      _ ≤ ((1 / 2 : ℝ) ^ n * (2 * B)) * Real.exp (lam * T) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.1.2 hlam_pos.le)) (by positivity)
      _ = C_u * (1 / 2 : ℝ) ^ n := by dsimp [C_u]; ring
  have hcauchy_bound : ∀ n m : ℕ, n ≤ m → ∀ q ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      |un m q - un n q| ≤ 2 * C_u * (1 / 2 : ℝ) ^ n := by
    intro n m hnm q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have htele := geometric_telescope_bound (f := fun j ↦ un j q)
      (fun j ↦ hstep_unif j q hq) n k
    refine htele.trans ?_
    have h1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith
    calc 2 * C_u * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k)
        ≤ 2 * C_u * (1 / 2 : ℝ) ^ n * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C_u * (1 / 2 : ℝ) ^ n := mul_one _
  -- Step 4: Pointwise and uniform limit u on [0, T] × ℝ
  let u : ℝ × ℝ → ℝ := fun q ↦ limUnder atTop (fun n ↦ un n q)
  have htend_geom : Tendsto (fun n : ℕ ↦ 2 * C_u * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C_u)
  have htend_pt : ∀ q ∈ Icc 0 T ×ˢ (univ : Set ℝ), Tendsto (fun n ↦ un n q) atTop (𝓝 (u q)) := by
    intro q hq
    have hcauchy : CauchySeq (fun n ↦ un n q) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_geom) δ hδ
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hle | hle
      · calc |un m q - un n q| ≤ 2 * C_u * (1 / 2 : ℝ) ^ n := hcauchy_bound n m hle q hq
          _ ≤ 2 * C_u * (1 / 2 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) (by norm_num) hn) (by positivity)
          _ < δ := by
              have h := hN N le_rfl
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
              exact h
      · rw [abs_sub_comm]
        calc |un n q - un m q| ≤ 2 * C_u * (1 / 2 : ℝ) ^ m := hcauchy_bound m n hle q hq
          _ ≤ 2 * C_u * (1 / 2 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) (by norm_num) hm) (by positivity)
          _ < δ := by
              have h := hN N le_rfl
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
              exact h
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have herr_bound : ∀ n : ℕ, ∀ q ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      |un n q - u q| ≤ 2 * C_u * (1 / 2 : ℝ) ^ n := by
    intro n q hq
    rw [abs_sub_comm]
    have ht : Tendsto (fun m ↦ |un m q - un n q|) atTop (𝓝 |u q - un n q|) :=
      ((htend_pt q hq).sub tendsto_const_nhds).abs
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hcauchy_bound n m hm q hq
  have hunif : TendstoUniformlyOn un u atTop (Icc 0 T ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_geom) δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn q hq
    rw [Real.dist_eq, abs_sub_comm]
    calc |un n q - u q| ≤ 2 * C_u * (1 / 2 : ℝ) ^ n := herr_bound n q hq
      _ < δ := by
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
          exact h
  have hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ) :=
    hunif.continuousOn (Filter.Eventually.of_forall fun n ↦ (hun_in n).1).frequently
  have hu_bdd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u (t, x)| ≤ B := fun t ht x ↦
    le_of_tendsto (htend_pt (t, x) ⟨ht, mem_univ x⟩).abs
      (Filter.Eventually.of_forall fun n ↦ (hun_in n).2.1 t ht x)
  have hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, y) - u (t, x)| ≤ L * |y - x| := fun t ht x y ↦
    le_of_tendsto (((htend_pt (t, y) ⟨ht, mem_univ y⟩).sub
      (htend_pt (t, x) ⟨ht, mem_univ x⟩)).abs)
      (Filter.Eventually.of_forall fun n ↦ hun_lip n t ht x y)
  -- Step 5: Fixed-point equation Φ u = u on [0, T] × ℝ
  have hfix : ∀ t ∈ Icc 0 T, ∀ x : ℝ, Φ u (t, x) = u (t, x) := by
    intro t ht x
    have hbound : ∀ n : ℕ, |Φ u (t, x) - u (t, x)| ≤
        (C_u * Real.exp (lam * T) + C_u) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hdiff_n : ∀ s ∈ Icc 0 T, ∀ z,
          |u (s, z) - un n (s, z)| ≤ (2 * C_u * (1 / 2 : ℝ) ^ n) * Real.exp (lam * s) := by
        intro s hs z
        rw [abs_sub_comm]
        calc |un n (s, z) - u (s, z)|
            ≤ (2 * C_u * (1 / 2 : ℝ) ^ n) * 1 := by
              rw [mul_one]; exact herr_bound n (s, z) ⟨hs, mem_univ z⟩
          _ ≤ (2 * C_u * (1 / 2 : ℝ) ^ n) * Real.exp (lam * s) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hlam_pos.le hs.1))
                (by positivity)
      have h1 : |Φ u (t, x) - un (n + 1) (t, x)| ≤
          C_u * Real.exp (lam * T) * (1 / 2 : ℝ) ^ n := by
        have hsucc : un (n + 1) = Φ (un n) := by
          dsimp [un]; exact Function.iterate_succ_apply' Φ n _
        rw [hsucc]
        have hle := hcontr hu_cont (hun_in n).1 hu_lip (by positivity) hdiff_n t ht x
        calc |Φ u (t, x) - Φ (un n) (t, x)|
            ≤ (1 / 2 : ℝ) * (2 * C_u * (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := hle
          _ ≤ (1 / 2 : ℝ) * (2 * C_u * (1 / 2 : ℝ) ^ n) * Real.exp (lam * T) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le))
                (by positivity)
          _ = C_u * Real.exp (lam * T) * (1 / 2 : ℝ) ^ n := by ring
      have h2 : |un (n + 1) (t, x) - u (t, x)| ≤ C_u * (1 / 2 : ℝ) ^ n := by
        refine (herr_bound (n + 1) (t, x) ⟨ht, mem_univ x⟩).trans_eq ?_
        rw [pow_succ]; ring
      calc |Φ u (t, x) - u (t, x)|
          = |(Φ u (t, x) - un (n + 1) (t, x)) + (un (n + 1) (t, x) - u (t, x))| := by
            congr 1; ring
        _ ≤ |Φ u (t, x) - un (n + 1) (t, x)| + |un (n + 1) (t, x) - u (t, x)| := abs_add_le _ _
        _ ≤ C_u * Real.exp (lam * T) * (1 / 2 : ℝ) ^ n + C_u * (1 / 2 : ℝ) ^ n :=
            add_le_add h1 h2
        _ = (C_u * Real.exp (lam * T) + C_u) * (1 / 2 : ℝ) ^ n := by ring
    have hzero : Tendsto (fun n : ℕ ↦ (C_u * Real.exp (lam * T) + C_u) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C_u * Real.exp (lam * T) + C_u)
    have hle0 : |Φ u (t, x) - u (t, x)| ≤ 0 :=
      ge_of_tendsto hzero (Filter.Eventually.of_forall hbound)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  refine ⟨u, B, L, hB_nn, hL_nn, hu_cont, hu_bdd, hu_lip, hfix, fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_geom) δ hδ
  refine ⟨N, fun n hn t ht x ↦ ?_⟩
  refine (herr_bound n (t, x) ⟨ht, mem_univ x⟩).trans ?_
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  exact h.le

/-- **Global uniqueness of nonlocal Picard fixed points**: any two continuous, uniformly bounded
fixed points of `nonlocalPicardStep` on $[0, T] \times \mathbb{R}$, at least one of which is
uniformly spatially Lipschitz, coincide pointwise on $[0, T] \times \mathbb{R}$. -/
theorem eq_of_fixedPoint_nonlocalPicard
    {V₁ V₂ η u₀ : ℝ → ℝ} {ε T B₂₀ B₂₁ : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀)
    (hV₁ : MemW3InftyGlobal V₁)
    (hV₂_cont : Continuous V₂)
    (hV₂_bdd : ∀ r : ℝ, |V₂ r| ≤ B₂₀)
    (hV₂_lip : ∀ r₁ r₂ : ℝ, |V₂ r₁ - V₂ r₂| ≤ B₂₁ * |r₁ - r₂|)
    (hη : IsAnisotropicKernel η)
    (hT : 0 < T) (hε : 0 < ε)
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T ×ˢ univ))
    (hu₁_bdd : ∃ B₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u₁ (t, x)| ≤ B₁)
    (hu₁_lip : ∃ L₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u₁ (t, y) - u₁ (t, x)| ≤ L₁ * |y - x|)
    (hfix₁ : ∀ t ∈ Icc 0 T, ∀ x : ℝ, nonlocalPicardStep V₁ V₂ η ε u₀ T u₁ (t, x) = u₁ (t, x))
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T ×ˢ univ))
    (hu₂_bdd : ∃ B₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u₂ (t, x)| ≤ B₂)
    (hfix₂ : ∀ t ∈ Icc 0 T, ∀ x : ℝ, nonlocalPicardStep V₁ V₂ η ε u₀ T u₂ (t, x) = u₂ (t, x)) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u₁ (t, x) = u₂ (t, x) := by
  obtain ⟨M₀, M₁, _, hM₀_nn, hM₁_nn, _, hu₀_bdd, hu₀_deriv_bdd, _⟩ := hu₀.hasBounds
  have hu₀_lip : ∀ y z : ℝ, |u₀ y - u₀ z| ≤ M₁ * |y - z| := fun y z ↦
    abs_sub_le_of_abs_deriv_le hu₀.differentiable hu₀_deriv_bdd z y
  obtain ⟨_, A₁, A₂, _, _, hA₁_nn, hA₂_nn, _, _, hA₁, hA₂, _⟩ := hV₁.hasBounds
  obtain ⟨M_η, hMη⟩ := hη.bounded
  obtain ⟨B₁, hB₁⟩ := hu₁_bdd
  obtain ⟨B₂, hB₂⟩ := hu₂_bdd
  obtain ⟨L₁, hL₁⟩ := hu₁_lip
  have hL₁_nn : 0 ≤ L₁ := by
    simpa using (abs_nonneg (u₁ (0, 1) - u₁ (0, 0))).trans (hL₁ 0 ⟨le_rfl, hT.le⟩ 0 1)
  obtain ⟨lam, hlam_pos, hcontr⟩ := bielecki_contraction_step hT hε hM₀_nn hM₁_nn hu₀_bdd hu₀_lip
    hV₁ hA₁_nn hA₂_nn hA₁ hA₂ hV₂_cont hV₂_bdd hV₂_lip hη hMη hL₁_nn
  let f : Icc (0 : ℝ) T × ℝ → ℝ :=
    fun p ↦ Real.exp (-lam * p.1.1) * |u₁ (p.1.1, p.2) - u₂ (p.1.1, p.2)|
  have hS_ne : (range f).Nonempty := ⟨f (⟨0, ⟨le_rfl, hT.le⟩⟩, 0), ⟨_, rfl⟩⟩
  have hS_bdd : BddAbove (range f) := by
    refine ⟨B₁ + B₂, ?_⟩
    rintro _ ⟨⟨⟨s, hs⟩, y⟩, rfl⟩
    have hexp_le : Real.exp (-lam * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hlam_pos])
    have habs : |u₁ (s, y) - u₂ (s, y)| ≤ B₁ + B₂ :=
      (abs_sub _ _).trans (add_le_add (hB₁ s hs y) (hB₂ s hs y))
    calc Real.exp (-lam * s) * |u₁ (s, y) - u₂ (s, y)|
        ≤ 1 * (B₁ + B₂) :=
          mul_le_mul hexp_le habs (abs_nonneg _) zero_le_one
      _ = B₁ + B₂ := one_mul _
  let Δ : ℝ := sSup (range f)
  have hΔ_nn : 0 ≤ Δ := by
    have h0 : 0 ≤ f (⟨0, ⟨le_rfl, hT.le⟩⟩, 0) := by dsimp [f]; positivity
    exact h0.trans (le_csSup hS_bdd ⟨_, rfl⟩)
  have hdiff : ∀ s ∈ Icc 0 T, ∀ y, |u₁ (s, y) - u₂ (s, y)| ≤ Δ * Real.exp (lam * s) := by
    intro s hs y
    have hle : Real.exp (-lam * s) * |u₁ (s, y) - u₂ (s, y)| ≤ Δ :=
      le_csSup hS_bdd ⟨(⟨s, hs⟩, y), rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (lam * s)).le
    have hcancel : Real.exp (-lam * s) * |u₁ (s, y) - u₂ (s, y)| * Real.exp (lam * s) =
        |u₁ (s, y) - u₂ (s, y)| := by
      rw [mul_right_comm, ← Real.exp_add, show -lam * s + lam * s = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  have hΔ_half : Δ ≤ (1 / 2 : ℝ) * Δ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨⟨⟨s, hs⟩, y⟩, rfl⟩
    have hstep := hcontr hu₁_cont hu₂_cont hL₁ hΔ_nn hdiff s hs y
    rw [hfix₁ s hs y, hfix₂ s hs y] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-lam * s)).le
    have hcancel : Real.exp (-lam * s) * ((1 / 2 : ℝ) * Δ * Real.exp (lam * s)) =
        (1 / 2 : ℝ) * Δ := by
      rw [show Real.exp (-lam * s) * ((1 / 2 : ℝ) * Δ * Real.exp (lam * s)) =
          (1 / 2 : ℝ) * Δ * (Real.exp (-lam * s) * Real.exp (lam * s)) by ring,
        ← Real.exp_add, show -lam * s + lam * s = 0 by ring, Real.exp_zero, mul_one]
    exact hmul.trans_eq hcancel
  have hΔ_eq0 : Δ = 0 := by linarith
  intro t ht x
  have hle := hdiff t ht x
  rw [hΔ_eq0, zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-! ### 5. Exact characteristic MVT maximum principle -/

/-- **Exact characteristic MVT maximum principle**: for nonnegative $u_0 \in W^{2,\infty}$,
locally $W^{3,\infty}$ velocities $V_1, V_2$ with $V_1' \ge 0$ and $V_2' \le 0$ on
$[\lambda_{\min}, \lambda_{\max}]$, and anisotropic kernel $\eta$, every continuous fixed point
$u$ of the cut-off / clamped nonlocal Picard operator satisfies
$u(t, x) \in [\inf u_0, \sup u_0]$ for all $(t, x) \in [0, T] \times \mathbb{R}$. -/
theorem nonlocalPicard_mem_Icc
    {V₁ V₂ η u₀ : ℝ → ℝ} {ε T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀)
    (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    (hV₁ : MemW3InftyLocReal V₁)
    (hV₂ : MemW3InftyLocReal V₂)
    (hV₁_nonneg : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀), 0 ≤ deriv V₁ ξ)
    (hV₂_nonpos : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀), deriv V₂ ξ ≤ 0)
    (hη : IsAnisotropicKernel η)
    (hT : 0 < T) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hfix : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      nonlocalPicardStep
        (smoothVelocityCutoff V₁ (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀))
        (clampVelocity V₂ (initialDataInf u₀) (initialDataSup u₀))
        η ε u₀ T u (t, x) = u (t, x)) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀) := by
  let a₀ : ℝ := initialDataInf u₀
  let b₀ : ℝ := initialDataSup u₀
  let l_min : ℝ := nonlocalSignLower V₂ u₀
  let l_max : ℝ := nonlocalSignUpper V₂ u₀
  let V₁_sm : ℝ → ℝ := smoothVelocityCutoff V₁ l_min l_max
  let V₂_cl : ℝ → ℝ := clampVelocity V₂ a₀ b₀
  have hab : a₀ ≤ b₀ := initialDataInf_le_initialDataSup hu₀
  have hV₁_sm : MemW3InftyGlobal V₁_sm := smoothVelocityCutoff_memW3InftyGlobal hV₁ l_min l_max
  obtain ⟨A₀, A₁, _, _, hA₀_nn, hA₁_nn, _, _, hA₀, hA₁, _, _⟩ := hV₁_sm.hasBounds
  obtain ⟨B₂₀, _, _, _, _, _, _, _, hV₂_bdd_Icc, _, _, _⟩ := hV₂.exists_bounds_on a₀ b₀
  obtain ⟨M_η, hMη⟩ := hη.bounded
  have hB₂₀_nn : 0 ≤ B₂₀ := (abs_nonneg (V₂ a₀)).trans (hV₂_bdd_Icc a₀ ⟨le_rfl, hab⟩)
  have hMη_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hMη 0)
  have hV₂_cont : Continuous V₂ := hV₂.differentiable.continuous
  have hV₂_cl_cont : Continuous V₂_cl := continuous_clampVelocity hV₂_cont a₀ b₀
  have hV₂_cl_bdd : ∀ r, |V₂_cl r| ≤ B₂₀ := abs_clampVelocity_le hab hV₂_bdd_Icc
  have hV₂_cl_anti : Antitone V₂_cl :=
    antitone_clampVelocity hab hV₂.differentiable
      (fun ξ hξ ↦ hV₂_nonpos ξ (Icc_initialData_subset_nonlocalSign V₂ u₀ hξ))
  let a : ℝ → ℝ → ℝ := nonlocalVel V₁_sm V₂_cl η ε u
  let b : ℝ → ℝ → ℝ := nonlocalDiv V₁_sm V₂_cl η ε u
  let C_b : ℝ := A₁ * (2 * B₂₀ * (M_η / ε))
  have hCb_nn : 0 ≤ C_b := by positivity
  have ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ) :=
    continuousOn_nonlocalVel hV₁_sm hV₂_cl_cont hV₂_cl_bdd hη hε hu_cont
  have hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ) :=
    continuousOn_nonlocalDiv hV₁_sm hV₂_cl_cont hV₂_cl_bdd hη hε hu_cont
  have ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ A₀ := fun _ _ _ ↦ hA₀ _
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| :=
    fun τ hτ y z ↦ abs_nonlocalVel_sub_le hV₁_sm hA₁_nn hA₁ hV₂_cl_cont hV₂_cl_bdd hη hMη hε
      hu_cont hτ z y
  -- Sign of deriv V₁_sm at the convolved profile
  have hV₁'_nn : ∀ τ ∈ Icc 0 T, ∀ y,
      0 ≤ deriv V₁_sm (anisoConv η ε (fun z ↦ V₂_cl (u (τ, z))) y) := by
    intro τ hτ y
    have hf_cont : Continuous (fun z ↦ V₂_cl (u (τ, z))) :=
      hV₂_cl_cont.comp (continuous_slice hu_cont hτ)
    have hf_mem : ∀ z, V₂_cl (u (τ, z)) ∈ Icc l_min l_max := fun z ↦ by
      dsimp only [V₂_cl]
      obtain ⟨ξ, hξ, hEq⟩ := clampVelocity_mem_image (V := V₂) hab (u (τ, z))
      rw [← hEq]
      exact mem_nonlocalSign_of_mem_initialData hV₂_cont hξ
    have hw_mem := anisoConv_mem_Icc hη hε hf_cont hf_mem y
    rw [deriv_smoothVelocityCutoff_eq_on hw_mem]
    exact hV₁_nonneg _ hw_mem
  -- Sign of b(τ, y) when u(τ, y) ≥ b₀ or u(τ, y) ≤ a₀
  have hb_nonneg_of_ge : ∀ τ ∈ Icc 0 T, ∀ y, b₀ ≤ u (τ, y) → 0 ≤ b τ y := by
    intro τ hτ y hy
    have hf_cont : Continuous (fun z ↦ V₂_cl (u (τ, z))) :=
      hV₂_cl_cont.comp (continuous_slice hu_cont hτ)
    have hval_y : V₂_cl (u (τ, y)) = V₂_cl b₀ := by
      dsimp only [V₂_cl]
      rw [clampVelocity_apply, min_eq_left hy, max_eq_right hab,
        clampVelocity_eq_of_mem ⟨hab, le_rfl⟩]
    have hge_all : ∀ z, V₂_cl (u (τ, y)) ≤ V₂_cl (u (τ, z)) := fun z ↦ by
      rw [hval_y]
      have hclamp_eq : V₂_cl (u (τ, z)) = V₂_cl (max a₀ (min b₀ (u (τ, z)))) := by
        dsimp only [V₂_cl]
        rw [clampVelocity_eq_of_mem ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
          clampVelocity_apply]
      rw [hclamp_eq]
      exact hV₂_cl_anti (max_le hab (min_le_left _ _))
    have hdw_nn : 0 ≤ deriv (anisoConv η ε (fun z ↦ V₂_cl (u (τ, z)))) y := by
      rw [(hasDerivAt_anisoConv hη hε hf_cont (fun _ ↦ hV₂_cl_bdd _) y).deriv]
      exact integral_nonneg fun s ↦ sub_nonneg.mpr (hge_all (y + s))
    exact mul_nonneg (hV₁'_nn τ hτ y) hdw_nn
  have hb_nonpos_of_le : ∀ τ ∈ Icc 0 T, ∀ y, u (τ, y) ≤ a₀ → b τ y ≤ 0 := by
    intro τ hτ y hy
    have hf_cont : Continuous (fun z ↦ V₂_cl (u (τ, z))) :=
      hV₂_cl_cont.comp (continuous_slice hu_cont hτ)
    have hval_y : V₂_cl (u (τ, y)) = V₂_cl a₀ := by
      dsimp only [V₂_cl]
      rw [clampVelocity_apply, min_eq_right (hy.trans hab), max_eq_left hy,
        clampVelocity_eq_of_mem ⟨le_rfl, hab⟩]
    have hle_all : ∀ z, V₂_cl (u (τ, z)) ≤ V₂_cl (u (τ, y)) := fun z ↦ by
      rw [hval_y]
      have hclamp_eq : V₂_cl (u (τ, z)) = V₂_cl (max a₀ (min b₀ (u (τ, z)))) := by
        dsimp only [V₂_cl]
        rw [clampVelocity_eq_of_mem ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
          clampVelocity_apply]
      rw [hclamp_eq]
      exact hV₂_cl_anti (le_max_left _ _)
    have hdw_np : deriv (anisoConv η ε (fun z ↦ V₂_cl (u (τ, z)))) y ≤ 0 := by
      rw [(hasDerivAt_anisoConv hη hε hf_cont (fun _ ↦ hV₂_cl_bdd _) y).deriv]
      exact integral_nonpos fun s ↦ sub_nonpos.mpr (hle_all (y + s))
    exact mul_nonpos_of_nonneg_of_nonpos (hV₁'_nn τ hτ y) hdw_np
  -- Fix (t, x) ∈ [0, T] × ℝ and track u along the backward characteristic γ
  intro t ht x
  let γ : ℝ → ℝ := fun τ ↦ charFlow a T τ t x
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    (continuousOn_charFlow hA₀_nn hCb_nn ha_cont ha_bdd ha_lip).comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      fun τ hτ ↦ ⟨hτ, ht, mem_univ x⟩
  let g : ℝ → ℝ := fun s ↦ b (projIcc 0 T hT.le s) (γ (projIcc 0 T hT.le s))
  have hg_cont : Continuous g := by
    have hproj : Continuous (fun s : ℝ ↦ ((projIcc 0 T hT.le s : ℝ),
        γ (projIcc 0 T hT.le s))) :=
      continuous_subtype_val.comp continuous_projIcc |>.prodMk
        (hγ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc 0 T hT.le s).2)
    exact hb_cont.comp_continuous hproj fun s ↦ ⟨(projIcc 0 T hT.le s).2, mem_univ _⟩
  let ψ : ℝ → ℝ := fun τ ↦ u₀ (γ 0) * Real.exp (-∫ s in (0 : ℝ)..τ, g s)
  have hψ_deriv : ∀ τ : ℝ, HasDerivAt ψ (-g τ * ψ τ) τ := fun τ ↦ by
    have hint_hd : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g τ) τ :=
      (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
    have hexp_hd : HasDerivAt (fun r ↦ Real.exp (-∫ s in (0 : ℝ)..r, g s))
        (Real.exp (-∫ s in (0 : ℝ)..τ, g s) * (-g τ)) τ :=
      hint_hd.neg.exp
    have hmul := hexp_hd.const_mul (u₀ (γ 0))
    refine hmul.congr_deriv ?_
    dsimp [ψ]; ring
  have hψ_cont : Continuous ψ := Differentiable.continuous fun τ ↦ (hψ_deriv τ).differentiableAt
  have hψ_nn : ∀ τ : ℝ, 0 ≤ ψ τ := fun τ ↦
    mul_nonneg (hu₀_nn (γ 0)) (Real.exp_pos _).le
  have hψ_eq_u : ∀ τ ∈ Icc 0 T, ψ τ = u (τ, γ τ) := fun τ hτ ↦ by
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hint_eq : ∫ s in (0 : ℝ)..τ, g s = ∫ s in (0 : ℝ)..τ, b s (γ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := uIcc_subset_Icc h0T hτ hs
        dsimp [g]
        rw [projIcc_of_mem hT.le hs_Icc]
    rw [← hfix τ hτ (γ τ), nonlocalPicardStep_apply,
      linearTransportSol_comp_charFlow ha_cont ha_lip ht hτ x]
    dsimp [ψ]
    rw [hint_eq]
  have hψ_0 : ψ 0 = u₀ (γ 0) := by
    dsimp [ψ]; rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
  have hψ_t : ψ t = u (t, x) := by
    rw [hψ_eq_u t ht]
    dsimp [γ]
    rw [charFlow_self a ht x]
  rw [← hψ_t]
  constructor
  · -- Lower bound: a₀ ≤ ψ t
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {τ ∈ Icc 0 t | a₀ ≤ ψ τ}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by rw [hψ_0]; exact initialDataInf_le hu₀ _⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hτ ↦ hτ.1.2⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Ici.preimage hψ_cont)
    let τ₀ : ℝ := sSup S
    have hτ₀_mem : τ₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_mem.1.2 fun hEq ↦ by
      linarith [hEq ▸ hτ₀_mem.2]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun τ ↦ -g τ * ψ τ) hτ₀_lt
      hψ_cont.continuousOn (fun τ _ ↦ hψ_deriv τ)
    have hc_Icc : c ∈ Icc 0 T := ⟨hτ₀_mem.1.1.trans hc.1.le, hc.2.le.trans ht.2⟩
    have hc_lt : ψ c < a₀ := by
      by_contra hge
      push Not at hge
      have hcS : c ∈ S := ⟨⟨hc_Icc.1, hc.2.le⟩, hge⟩
      linarith [le_csSup hS_bdd hcS, hc.1]
    have hg_eq : g c = b c (γ c) := by dsimp [g]; rw [projIcc_of_mem hT.le hc_Icc]
    have hb_np : b c (γ c) ≤ 0 :=
      hb_nonpos_of_le c hc_Icc (γ c) (by rw [← hψ_eq_u c hc_Icc]; exact hc_lt.le)
    have hderiv_nn : 0 ≤ -g c * ψ c := by
      rw [hg_eq]
      exact mul_nonneg (neg_nonneg.mpr hb_np) (hψ_nn c)
    have hslope_neg : (ψ t - ψ τ₀) / (t - τ₀) < 0 :=
      div_neg_of_neg_of_pos (by linarith [hτ₀_mem.2]) (sub_pos.mpr hτ₀_lt)
    linarith
  · -- Upper bound: ψ t ≤ b₀
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {τ ∈ Icc 0 t | ψ τ ≤ b₀}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by rw [hψ_0]; exact le_initialDataSup hu₀ _⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hτ ↦ hτ.1.2⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Iic.preimage hψ_cont)
    let τ₀ : ℝ := sSup S
    have hτ₀_mem : τ₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_mem.1.2 fun hEq ↦ by
      linarith [hEq ▸ hτ₀_mem.2]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun τ ↦ -g τ * ψ τ) hτ₀_lt
      hψ_cont.continuousOn (fun τ _ ↦ hψ_deriv τ)
    have hc_Icc : c ∈ Icc 0 T := ⟨hτ₀_mem.1.1.trans hc.1.le, hc.2.le.trans ht.2⟩
    have hc_gt : b₀ < ψ c := by
      by_contra hle
      push Not at hle
      have hcS : c ∈ S := ⟨⟨hc_Icc.1, hc.2.le⟩, hle⟩
      linarith [le_csSup hS_bdd hcS, hc.1]
    have hg_eq : g c = b c (γ c) := by dsimp [g]; rw [projIcc_of_mem hT.le hc_Icc]
    have hb_nn : 0 ≤ b c (γ c) :=
      hb_nonneg_of_ge c hc_Icc (γ c) (by rw [← hψ_eq_u c hc_Icc]; exact hc_gt.le)
    have hderiv_np : -g c * ψ c ≤ 0 := by
      rw [hg_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb_nn) (hψ_nn c)
    have hslope_pos : 0 < (ψ t - ψ τ₀) / (t - τ₀) :=
      div_pos (by linarith [hτ₀_mem.2]) (sub_pos.mpr hτ₀_lt)
    linarith

end ConservationLaw
