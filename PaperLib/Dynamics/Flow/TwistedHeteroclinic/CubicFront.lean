/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Integrable Cubic Bistable Allen–Cahn Front and Hypothesis-Sharpness Counterexamples

This module provides concrete non-degenerate realizations and hypothesis-sharpness
counterexamples for `PaperLib.Dynamics.Flow.TwistedHeteroclinic`:

1. **Integrable cubic bistable Allen–Cahn front (`PaperLib.Dynamics.Flow.cubicFrontProfile`,
   `PaperLib.Dynamics.Flow.cubicThreeDimField`)**: $q_*(\xi) = \tanh(\xi/\sqrt{2})$ solves
   $\ddot{q}_* = q_*^3 - q_*$ with $\dot{q}_* > 0$, yields a genuine planar heteroclinic
   connection and a genuine 3D $0$-front (`Dynamics.IsNFrontBetween` with $N = 0$ across
   $\Sigma_f = \{q = 0\}$ and $\Sigma_b = \{q = 2\}$), instantiates Abel's planar fast adjoint and
   the universal translational zero eigenmode at $\lambda = 0$, and satisfies the exact
   directional $D$-Melnikov integral
   $M_{\Phi_{\mathrm{cubic}}}^{\mathrm{dir}}(0, (0, 0), (1, 0), q_*) = -2\sqrt{2}/3 < 0$.
2. **Sharpness of $\varepsilon > 0$
   (`PaperLib.Dynamics.Flow.cubic_fastSlow_zero_no_heteroclinic`)**:
   at $\varepsilon = 0$, the cubic fast–slow system admits no heteroclinic connection between the
   equilibria $(-1, 0, 1)$ and $(1, 0, -1)$ in distinct slow layers.
3. **Sharpness of Shilnikov dominance $\beta_1 \beta_2 > 1$
   (`PaperLib.Dynamics.Flow.sandstedeEta_one_and_half_sharpness`)**: vanishing at
   $\beta_1 = \beta_2 = 1$ and strictly negative, strictly increasing exponents at
   $\beta_1 = \beta_2 = 1/2$.
4. **Sharpness of the negative Evans-integral sign
   (`PaperLib.Dynamics.Flow.cubicSignReversedMassOp`,
   `PaperLib.Dynamics.Flow.isBoundedGenEigenpair_three_halves_cubic`)**: along the cubic
   heteroclinic orbit $\gamma_*(\xi) = (q_*(\xi), \dot{q}_*(\xi), 0)$ of
   $v(q, s, u) = (s, q^3 - q, -u)$, the sign-reversed mass operator
   $\mathcal{B}_-(y_0, y_1, y_2) = (0, -y_0, 0)$ has strictly positive Evans integral
   $+2\sqrt{2}/3 > 0$ and admits a genuine right-half-plane unstable eigenvalue $\lambda = 3/2 > 0$
   with explicit bounded $C^\infty$ eigenmode
   $Y_+(\xi) = \iota_{\mathbb{C}}(\phi_+(\xi), \dot{\phi}_+(\xi), 0)$, where
   $\phi_+(\xi) = \tanh(\xi/\sqrt{2}) / \cosh(\xi/\sqrt{2})$.

## Main definitions

* `PaperLib.Dynamics.Flow.cubicFrontProfile`, `PaperLib.Dynamics.Flow.cubicSechProfile`,
  `PaperLib.Dynamics.Flow.cubicPlanarPhi`, `PaperLib.Dynamics.Flow.cubicSlowPsi`: cubic front and
  secant profiles and cubic fast–slow nonlinearities.
* `PaperLib.Dynamics.Flow.cubicThreeDimField`, `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`,
  `PaperLib.Dynamics.Flow.cubicAdjoint3D`: three-dimensional cubic vector field, heteroclinic
  orbit, and bounded adjoint variational mode.
* `PaperLib.Dynamics.Flow.cubicSignReversedMassOp`,
  `PaperLib.Dynamics.Flow.cubicUnstableScalarMode`,
  `PaperLib.Dynamics.Flow.cubicUnstableEigenmode`: sign-reversed mass operator and explicit
  unstable eigenmode at $\lambda = 3/2$.

## Main results

* `PaperLib.Dynamics.Flow.integrable_and_integral_deriv_cubicFrontProfile_sq`: Lebesgue
  integrability and exact improper $L^2$ velocity integral $\int_{\mathbb{R}} \dot{q}_*^2 =
  2\sqrt{2}/3$.
* `PaperLib.Dynamics.Flow.isHeteroclinicConnectionOn_cubicFront_planar`,
  `PaperLib.Dynamics.Flow.isAdjointVariationalSol_cubicFront_planar`,
  `PaperLib.Dynamics.Flow.fastMelnikovD_cubicFront_eq`: planar heteroclinic orbit, Abel adjoint
  variational solution, and $D$-Melnikov evaluation.
* `PaperLib.Dynamics.Flow.isHeteroclinicConnectionOn_cubicFront3D`,
  `PaperLib.Dynamics.Flow.isNFrontBetween_zero_cubicFront3D`,
  `PaperLib.Dynamics.Flow.isBoundedGenEigenpair_zero_cubicFront3D`,
  `PaperLib.Dynamics.Flow.isAdjointVariationalSol_cubicAdjoint3D`: 3D heteroclinic orbit,
  $0$-front crossing, translational zero eigenmode, and 3D adjoint solution.
* `PaperLib.Dynamics.Flow.cubic_fastSlow_zero_no_heteroclinic`,
  `PaperLib.Dynamics.Flow.sandstedeEta_one_and_half_sharpness`,
  `PaperLib.Dynamics.Flow.cubicSignReversedMassOp_evans_integral_pos`,
  `PaperLib.Dynamics.Flow.isBoundedGenEigenpair_three_halves_cubic`: sharpness counterexamples for
  $\varepsilon > 0$, Shilnikov dominance, and the negative Evans-integral sign.

## References

* B. Sandstede, *Stability of N-fronts bifurcating from a twisted heteroclinic loop and an
  application to the FitzHugh-Nagumo equation* (1998), SIAM J. Math. Anal. 29(1), 183–207,
  Sections 1–4.
* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations* (1979),
  J. Differential Equations 31(1), 53–98, Sections 1–3.
* C. K. R. T. Jones, *Geometric singular perturbation theory* (1995), in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. 1609, Springer, pp. 44–118, Sections 1–4.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Texts in Applied Mathematics 5, Springer, New York,
  Chapters 4 and 8, doi:10.1007/978-1-4612-0937-9, ISBN 978-1-4612-8693-6.
* [M. E. Taylor, *Partial Differential Equations I. Basic Theory*][taylorPDE1] (2011), 2nd ed.,
  Applied Mathematical Sciences 115, Springer, New York, Chapters 1 and 2,
  doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapter 7, ISBN 0-07-100276-6.

## Tags

Allen-Cahn front, twisted heteroclinic loop, fast-slow system, Melnikov integral, Evans function
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Dynamics.Flow

open _root_.Dynamics

/-! ### Hyperbolic calculus and improper integrals for the cubic front -/

section HyperbolicCalculus

/-- The integrable Allen–Cahn front profile $q_*(\xi) = \tanh(\xi / \sqrt{2})$. -/
noncomputable def cubicFrontProfile (ξ : ℝ) : ℝ :=
  Real.tanh (ξ / Real.sqrt 2)

/-- Definitional equality for `PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma cubicFrontProfile_def (ξ : ℝ) :
    cubicFrontProfile ξ = Real.tanh (ξ / Real.sqrt 2) := by rfl

/-- Value $q_*(0) = 0$ of `PaperLib.Dynamics.Flow.cubicFrontProfile` at the origin. -/
@[simp, grind =]
theorem cubicFrontProfile_zero : cubicFrontProfile 0 = 0 := by
  simp [cubicFrontProfile]

/-- Auxiliary sech profile $S_*(\xi) = (\cosh(\xi / \sqrt{2}))^{-1}$. -/
noncomputable def cubicSechProfile (ξ : ℝ) : ℝ :=
  (Real.cosh (ξ / Real.sqrt 2))⁻¹

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicSechProfile`. -/
@[grind =]
theorem cubicSechProfile_apply (ξ : ℝ) :
    cubicSechProfile ξ = (Real.cosh (ξ / Real.sqrt 2))⁻¹ := by rfl

/-- Value $S_*(0) = 1$ of `PaperLib.Dynamics.Flow.cubicSechProfile` at the origin. -/
@[simp, grind =]
theorem cubicSechProfile_zero : cubicSechProfile 0 = 1 := by
  simp [cubicSechProfile]

/-- Strict positivity $0 < S_*(\xi)$ of `PaperLib.Dynamics.Flow.cubicSechProfile`. -/
lemma cubicSechProfile_pos (ξ : ℝ) : 0 < cubicSechProfile ξ :=
  inv_pos.mpr (Real.cosh_pos _)

/-- Upper bound $S_*(\xi) \le 1$ on `PaperLib.Dynamics.Flow.cubicSechProfile`. -/
lemma cubicSechProfile_le_one (ξ : ℝ) : cubicSechProfile ξ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh _)

/-- Strict unit bound $|q_*(\xi)| < 1$ on `PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma abs_cubicFrontProfile_lt_one (ξ : ℝ) : |cubicFrontProfile ξ| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Fundamental hyperbolic identity $q_*(\xi)^2 + S_*(\xi)^2 = 1$. -/
lemma cubicFrontProfile_sq_add_sech_sq (ξ : ℝ) :
    cubicFrontProfile ξ ^ 2 + cubicSechProfile ξ ^ 2 = 1 := by
  rw [cubicFrontProfile_def, cubicSechProfile_apply]
  have h := Real.one_sub_tanh_sq (ξ / Real.sqrt 2)
  rw [one_div, ← inv_pow] at h
  linarith

/-- Smoothness ($C^\infty$) of `PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
@[fun_prop]
theorem contDiff_cubicFrontProfile : ContDiff ℝ ⊤ cubicFrontProfile :=
  Real.contDiff_tanh.comp (contDiff_id.div_const (Real.sqrt 2))

/-- Smoothness ($C^\infty$) of `PaperLib.Dynamics.Flow.cubicSechProfile`. -/
@[fun_prop]
theorem contDiff_cubicSechProfile : ContDiff ℝ ⊤ cubicSechProfile :=
  (Real.contDiff_cosh.comp (contDiff_id.div_const (Real.sqrt 2))).inv
    fun _ ↦ (Real.cosh_pos _).ne'

/-- Pointwise derivative $\dot{q}_*(\xi) = S_*(\xi)^2 / \sqrt{2}$ of
`PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma hasDerivAt_cubicFrontProfile (ξ : ℝ) :
    HasDerivAt cubicFrontProfile (cubicSechProfile ξ ^ 2 / Real.sqrt 2) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt 2) (1 / Real.sqrt 2) ξ := by
    simpa using (hasDerivAt_id ξ).div_const (Real.sqrt 2)
  have hc := (Real.hasDerivAt_tanh (ξ / Real.sqrt 2)).scomp ξ hlin
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [cubicSechProfile_apply, smul_eq_mul]
  ring

/-- Derivative formula $\dot{q}_*(\xi) = S_*(\xi)^2 / \sqrt{2}$ for
`PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma deriv_cubicFrontProfile (ξ : ℝ) :
    deriv cubicFrontProfile ξ = cubicSechProfile ξ ^ 2 / Real.sqrt 2 :=
  (hasDerivAt_cubicFrontProfile ξ).deriv

/-- Derivative formula $\dot{q}_*(\xi) = (1 - q_*(\xi)^2) / \sqrt{2}$ for
`PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma deriv_cubicFrontProfile_eq_sub_sq (ξ : ℝ) :
    deriv cubicFrontProfile ξ = (1 - cubicFrontProfile ξ ^ 2) / Real.sqrt 2 := by
  rw [deriv_cubicFrontProfile, ← cubicFrontProfile_sq_add_sech_sq ξ]
  ring

/-- Strict monotonicity derivative bound $\dot{q}_*(\xi) > 0$. -/
lemma deriv_cubicFrontProfile_pos (ξ : ℝ) : 0 < deriv cubicFrontProfile ξ := by
  rw [deriv_cubicFrontProfile]
  exact div_pos (sq_pos_of_pos (cubicSechProfile_pos ξ)) (Real.sqrt_pos.mpr two_pos)

/-- Pointwise derivative $\dot{S}_*(\xi) = -q_*(\xi) S_*(\xi) / \sqrt{2}$ of
`PaperLib.Dynamics.Flow.cubicSechProfile`. -/
lemma hasDerivAt_cubicSechProfile (ξ : ℝ) :
    HasDerivAt cubicSechProfile
      (-cubicFrontProfile ξ * cubicSechProfile ξ / Real.sqrt 2) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt 2) (1 / Real.sqrt 2) ξ := by
    simpa using (hasDerivAt_id ξ).div_const (Real.sqrt 2)
  have hinv := (Real.hasDerivAt_inv_cosh (ξ / Real.sqrt 2)).scomp ξ hlin
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [cubicFrontProfile_def, cubicSechProfile_apply, smul_eq_mul]
  ring

/-- Second derivative relation $\ddot{q}_*(\xi) = q_*(\xi)^3 - q_*(\xi)$ for
`PaperLib.Dynamics.Flow.cubicFrontProfile`. -/
lemma hasDerivAt_deriv_cubicFrontProfile (ξ : ℝ) :
    HasDerivAt (deriv cubicFrontProfile)
      (cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ) ξ := by
  have hsq : HasDerivAt (fun t ↦ cubicSechProfile t ^ 2 / Real.sqrt 2)
      (cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ) ξ := by
    have hd := ((hasDerivAt_cubicSechProfile ξ).pow 2).div_const (Real.sqrt 2)
    refine hd.congr_deriv ?_
    have hsq_eq : cubicSechProfile ξ ^ 2 = 1 - cubicFrontProfile ξ ^ 2 := by
      linarith [cubicFrontProfile_sq_add_sech_sq ξ]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    simp only [Nat.cast_ofNat]
    field_simp [hs_ne]
    rw [hs2]
    calc -(2 * cubicSechProfile ξ ^ (2 - 1) * cubicFrontProfile ξ * cubicSechProfile ξ)
        = -2 * cubicFrontProfile ξ * cubicSechProfile ξ ^ 2 := by ring
      _ = -2 * cubicFrontProfile ξ * (1 - cubicFrontProfile ξ ^ 2) := by rw [hsq_eq]
      _ = cubicFrontProfile ξ * 2 * (cubicFrontProfile ξ ^ 2 - 1) := by ring
  exact hsq.congr_of_eventuallyEq (Eventually.of_forall deriv_cubicFrontProfile)

/-- Second derivative identity $\ddot{q}_*(\xi) = q_*(\xi)^3 - q_*(\xi)$. -/
lemma deriv_deriv_cubicFrontProfile (ξ : ℝ) :
    deriv (deriv cubicFrontProfile) ξ = cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ :=
  (hasDerivAt_deriv_cubicFrontProfile ξ).deriv

/-- Forward limit $\lim_{\xi \to +\infty} q_*(\xi) = 1$. -/
lemma tendsto_cubicFrontProfile_atTop : Tendsto cubicFrontProfile atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp
    (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr two_pos))

/-- Backward limit $\lim_{\xi \to -\infty} q_*(\xi) = -1$. -/
lemma tendsto_cubicFrontProfile_atBot : Tendsto cubicFrontProfile atBot (𝓝 (-1)) :=
  Real.tendsto_tanh_atBot.comp
    (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr two_pos))

/-- Forward velocity limit $\lim_{\xi \to +\infty} \dot{q}_*(\xi) = 0$. -/
lemma tendsto_deriv_cubicFrontProfile_atTop :
    Tendsto (deriv cubicFrontProfile) atTop (𝓝 0) := by
  have heq : deriv cubicFrontProfile =
      fun ξ ↦ (1 - cubicFrontProfile ξ ^ 2) / Real.sqrt 2 :=
    funext deriv_cubicFrontProfile_eq_sub_sq
  rw [heq]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_cubicFrontProfile_atTop.pow 2)).div_const (Real.sqrt 2)
  simpa using hlim

/-- Backward velocity limit $\lim_{\xi \to -\infty} \dot{q}_*(\xi) = 0$. -/
lemma tendsto_deriv_cubicFrontProfile_atBot :
    Tendsto (deriv cubicFrontProfile) atBot (𝓝 0) := by
  have heq : deriv cubicFrontProfile =
      fun ξ ↦ (1 - cubicFrontProfile ξ ^ 2) / Real.sqrt 2 :=
    funext deriv_cubicFrontProfile_eq_sub_sq
  rw [heq]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_cubicFrontProfile_atBot.pow 2)).div_const (Real.sqrt 2)
  simpa using hlim

/-- Antiderivative $F_*(\xi) = \frac{1}{\sqrt{2}}\bigl(q_*(\xi) - \frac{1}{3} q_*(\xi)^3\bigr)$ of
$\dot{q}_*(\xi)^2$. -/
private noncomputable def cubicSpeedSqPrimitive (ξ : ℝ) : ℝ :=
  (cubicFrontProfile ξ - cubicFrontProfile ξ ^ 3 / 3) / Real.sqrt 2

private lemma hasDerivAt_cubicSpeedSqPrimitive (ξ : ℝ) :
    HasDerivAt cubicSpeedSqPrimitive (deriv cubicFrontProfile ξ ^ 2) ξ := by
  have hq := hasDerivAt_cubicFrontProfile ξ
  have hd := (hq.sub ((hq.pow 3).div_const 3)).div_const (Real.sqrt 2)
  refine hd.congr_deriv ?_
  rw [deriv_cubicFrontProfile]
  have hq_sq : cubicFrontProfile ξ ^ 2 = 1 - cubicSechProfile ξ ^ 2 := by
    linarith [cubicFrontProfile_sq_add_sech_sq ξ]
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  simp only [Nat.cast_ofNat]
  field_simp [hs_ne]
  calc cubicSechProfile ξ ^ 2 * (1 - cubicFrontProfile ξ ^ (3 - 1))
      = cubicSechProfile ξ ^ 2 * (1 - cubicFrontProfile ξ ^ 2) := by ring
    _ = cubicSechProfile ξ ^ 2 * (1 - (1 - cubicSechProfile ξ ^ 2)) := by rw [hq_sq]
    _ = cubicSechProfile ξ ^ 4 := by ring

/-- Exact improper $L^2$ norm squared $\int_{\mathbb{R}} \dot{q}_*(\xi)^2 \, \mathrm{d}\xi =
\frac{2\sqrt{2}}{3}$ of the cubic front velocity, together with Lebesgue integrability on
$\mathbb{R}$. -/
theorem integrable_and_integral_deriv_cubicFrontProfile_sq :
    Integrable (fun ξ ↦ deriv cubicFrontProfile ξ ^ 2) ∧
      ∫ ξ : ℝ, deriv cubicFrontProfile ξ ^ 2 = 2 * Real.sqrt 2 / 3 := by
  -- Step 1: Record the basepoint value and asymptotic limits of `cubicSpeedSqPrimitive`.
  have hpos : ∀ ξ : ℝ, 0 ≤ deriv cubicFrontProfile ξ ^ 2 := fun ξ ↦ sq_nonneg _
  have hzero : cubicSpeedSqPrimitive 0 = 0 := by
    simp [cubicSpeedSqPrimitive]
  have htop_lim : Tendsto cubicSpeedSqPrimitive atTop
      (𝓝 (((1 : ℝ) - (1 : ℝ) ^ 3 / 3) / Real.sqrt 2)) :=
    (tendsto_cubicFrontProfile_atTop.sub
      ((tendsto_cubicFrontProfile_atTop.pow 3).div_const 3)).div_const (Real.sqrt 2)
  have hbot_lim : Tendsto cubicSpeedSqPrimitive atBot
      (𝓝 (((-1 : ℝ) - (-1 : ℝ) ^ 3 / 3) / Real.sqrt 2)) :=
    (tendsto_cubicFrontProfile_atBot.sub
      ((tendsto_cubicFrontProfile_atBot.pow 3).div_const 3)).div_const (Real.sqrt 2)
  -- Step 2: Evaluate the improper integral on `(0, +∞)`.
  have hint_Ioi : IntegrableOn (fun ξ ↦ deriv cubicFrontProfile ξ ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun ξ _ ↦ hasDerivAt_cubicSpeedSqPrimitive ξ) (fun ξ _ ↦ hpos ξ) htop_lim
  have heq_Ioi : ∫ ξ in Ioi (0 : ℝ), deriv cubicFrontProfile ξ ^ 2 =
      ((1 : ℝ) - (1 : ℝ) ^ 3 / 3) / Real.sqrt 2 - cubicSpeedSqPrimitive 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun ξ _ ↦ hasDerivAt_cubicSpeedSqPrimitive ξ) hint_Ioi htop_lim
  -- Step 3: Reflect across `0` to establish integrability and evaluate on `(-∞, 0]`.
  let fSq : ℝ → ℝ := fun ξ ↦ deriv cubicFrontProfile ξ ^ 2
  let G : ℝ → ℝ := fun ξ ↦ -cubicSpeedSqPrimitive (-ξ)
  have hG_deriv : ∀ ξ : ℝ, HasDerivAt G ((fSq ∘ Neg.neg) ξ) ξ := fun ξ ↦ by
    have hd := ((hasDerivAt_cubicSpeedSqPrimitive (-ξ)).scomp ξ (hasDerivAt_id ξ).neg).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp [fSq]
  have hG_top : Tendsto G atTop
      (𝓝 (-(((-1 : ℝ) - (-1 : ℝ) ^ 3 / 3) / Real.sqrt 2))) :=
    (hbot_lim.comp tendsto_neg_atTop_atBot).neg
  have hint_G_Ioi : IntegrableOn (fSq ∘ Neg.neg) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun ξ _ ↦ hG_deriv ξ) (fun ξ _ ↦ sq_nonneg _) hG_top
  have hint_Iic : IntegrableOn fSq (Iic 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    have hint_Ici : IntegrableOn (fSq ∘ Neg.neg) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr hint_G_Ioi
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp
      (by rwa [hpre])
  have heq_Iic : ∫ ξ in Iic (0 : ℝ), deriv cubicFrontProfile ξ ^ 2 =
      cubicSpeedSqPrimitive 0 - ((-1 : ℝ) - (-1 : ℝ) ^ 3 / 3) / Real.sqrt 2 :=
    integral_Iic_of_hasDerivAt_of_tendsto'
      (fun ξ _ ↦ hasDerivAt_cubicSpeedSqPrimitive ξ) hint_Iic hbot_lim
  -- Step 4: Combine both half-line integrals on `Iic 0 ∪ Ioi 0 = univ`.
  have hint_all : Integrable (fun ξ ↦ deriv cubicFrontProfile ξ ^ 2) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
    heq_Iic, heq_Ioi, hzero]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hs_ne]
  rw [hs2]
  ring

end HyperbolicCalculus

/-! ### Integrable cubic bistable Allen–Cahn front -/

section CubicFront

/-- Cubic bistable fast reaction nonlinearity $\Phi_{\mathrm{cubic}}(q, s, u, D, \mu) =
D s + q^3 - q + u$. -/
def cubicPlanarPhi (q s u D _μ : ℝ) : ℝ :=
  D * s + q ^ 3 - q + u

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicPlanarPhi`. -/
@[grind =]
theorem cubicPlanarPhi_apply (q s u D μ : ℝ) :
    cubicPlanarPhi q s u D μ = D * s + q ^ 3 - q + u := by rfl

/-- Linear slow reaction $\Psi_{\mathrm{cubic}}(q, u, D, \mu) = \mu - q - u$. -/
def cubicSlowPsi (q u _D μ : ℝ) : ℝ :=
  μ - q - u

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicSlowPsi`. -/
@[grind =]
theorem cubicSlowPsi_apply (q u D μ : ℝ) :
    cubicSlowPsi q u D μ = μ - q - u := by rfl

private lemma tendsto_toLp_two {l : Filter ℝ} {f₀ f₁ : ℝ → ℝ} {a₀ a₁ : ℝ}
    (h₀ : Tendsto f₀ l (𝓝 a₀)) (h₁ : Tendsto f₁ l (𝓝 a₁)) :
    Tendsto (fun ξ : ℝ ↦ (!₂[f₀ ξ, f₁ ξ] : EuclideanSpace ℝ (Fin 2))) l (𝓝 !₂[a₀, a₁]) := by
  have hpi : Tendsto (fun ξ : ℝ ↦ (![f₀ ξ, f₁ ξ] : Fin 2 → ℝ)) l (𝓝 ![a₀, a₁]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hpi

private lemma tendsto_toLp_three {l : Filter ℝ} {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (h₀ : Tendsto f₀ l (𝓝 a₀)) (h₁ : Tendsto f₁ l (𝓝 a₁)) (h₂ : Tendsto f₂ l (𝓝 a₂)) :
    Tendsto (fun ξ : ℝ ↦ (!₂[f₀ ξ, f₁ ξ, f₂ ξ] : EuclideanSpace ℝ (Fin 3))) l
      (𝓝 !₂[a₀, a₁, a₂]) := by
  have hpi : Tendsto (fun ξ : ℝ ↦ (![f₀ ξ, f₁ ξ, f₂ ξ] : Fin 3 → ℝ)) l (𝓝 ![a₀, a₁, a₂]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi

/-- **Planar Cubic Heteroclinic Connection**: $q_*(\xi) = \tanh(\xi/\sqrt{2})$ lifts to a
genuine heteroclinic connection $\xi \mapsto (q_*(\xi), \dot{q}_*(\xi))$ of
`PaperLib.Dynamics.planarFastVecField (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0)` from $(-1, 0)$ to
$(1, 0)$ in $\mathbb{R}^2$. -/
theorem isHeteroclinicConnectionOn_cubicFront_planar :
    IsHeteroclinicConnectionOn
      (planarFastVecField (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0)) Set.univ
      !₂[-1, 0] !₂[1, 0] (planarPhaseCurve cubicFrontProfile) := by
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, fun ξ ↦ ?_⟩, ?_, ?_⟩
  · intro heq
    have : (-1 : ℝ) = 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    norm_num at this
  · have h0 : HasDerivAt cubicFrontProfile (deriv cubicFrontProfile ξ) ξ :=
      (hasDerivAt_cubicFrontProfile ξ).congr_deriv (deriv_cubicFrontProfile ξ).symm
    have h1 : HasDerivAt (deriv cubicFrontProfile)
        (cubicPlanarPhi (cubicFrontProfile ξ) (deriv cubicFrontProfile ξ) 0 0 0) ξ :=
      (hasDerivAt_deriv_cubicFrontProfile ξ).congr_deriv
        (by rw [cubicPlanarPhi_apply]; ring)
    let L₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv cubicFrontProfile ξ)
    let L₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (cubicPlanarPhi (cubicFrontProfile ξ) (deriv cubicFrontProfile ξ) 0 0 0)
    have hpi : HasFDerivAt (fun t : ℝ ↦ (![cubicFrontProfile t, deriv cubicFrontProfile t] :
        Fin 2 → ℝ)) (ContinuousLinearMap.pi ![L₀, L₁]) ξ := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
    have hd := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp ξ
      hpi).hasDerivAt
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i; fin_cases i <;> simp [L₀, L₁]
  · exact tendsto_toLp_two tendsto_cubicFrontProfile_atBot tendsto_deriv_cubicFrontProfile_atBot
  · exact tendsto_toLp_two tendsto_cubicFrontProfile_atTop tendsto_deriv_cubicFrontProfile_atTop

/-- **Planar Cubic Abel Adjoint**:
`PaperLib.Dynamics.abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile` is
nonzero, equals $(\ddot{q}_*, -\dot{q}_*)$, and solves `Dynamics.IsAdjointVariationalSol` along the
cubic fast front. -/
theorem isAdjointVariationalSol_cubicFront_planar :
    IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ
          (planarFastVecField (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0))
          (planarPhaseCurve cubicFrontProfile ξ))
        (abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile) ∧
      abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile ≠ 0 ∧
      ∀ ξ : ℝ,
        abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile ξ =
          !₂[deriv (deriv cubicFrontProfile) ξ, -deriv cubicFrontProfile ξ] := by
  have hΦ_cd : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ cubicPlanarPhi r.1 r.2 0 0 0) := by
    have heq : (fun r : ℝ × ℝ ↦ cubicPlanarPhi r.1 r.2 0 0 0) =
        fun r : ℝ × ℝ ↦ r.1 ^ 3 - r.1 := funext fun r ↦ by rw [cubicPlanarPhi_apply]; ring
    rw [heq]
    exact (contDiff_fst.pow 3).sub contDiff_fst
  have hq1 : ∀ ξ : ℝ, HasDerivAt cubicFrontProfile (deriv cubicFrontProfile ξ) ξ :=
    fun ξ ↦ (hasDerivAt_cubicFrontProfile ξ).congr_deriv (deriv_cubicFrontProfile ξ).symm
  have hq2 : ∀ ξ : ℝ, HasDerivAt (deriv cubicFrontProfile)
      (cubicPlanarPhi (cubicFrontProfile ξ) (deriv cubicFrontProfile ξ) 0 0 0) ξ :=
    fun ξ ↦ (hasDerivAt_deriv_cubicFrontProfile ξ).congr_deriv (by rw [cubicPlanarPhi_apply]; ring)
  have hadj := (isAdjointVariationalSol_abelFastAdjoint
    (F := fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) hΦ_cd hq1 hq2).1
  have hdamp := dampedFastAdjoint_eq_abelFastAdjoint
    (F := fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) (cDamp := 0)
    (h := fun q₀ ↦ q₀ - q₀ ^ 3)
    (fun q₀ s₀ ↦ by rw [cubicPlanarPhi_apply]; ring) cubicFrontProfile
  have hval : ∀ ξ : ℝ,
      abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile ξ =
        !₂[deriv (deriv cubicFrontProfile) ξ, -deriv cubicFrontProfile ξ] := fun ξ ↦ by
    rw [← hdamp]
    simp [dampedFastAdjoint_def]
  have hne :
      abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile ≠ 0 := by
    intro h0
    have hc :
        abelFastAdjoint (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0) cubicFrontProfile 0 1 = 0 := by
      simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (congr_fun h0 0)
    rw [hval 0] at hc
    have hpos := deriv_cubicFrontProfile_pos 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at hc
    linarith
  exact ⟨hadj, hne, hval⟩

/-- **Exact Cubic Fast $D$-Melnikov Integral**:
$M_{\Phi_{\mathrm{cubic}}}^{\mathrm{dir}}(0, (0, 0), (1, 0), q_*) = -\frac{2\sqrt{2}}{3} < 0$. -/
theorem fastMelnikovD_cubicFront_eq :
    fastMelnikovDir (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ cubicPlanarPhi q₀ s₀ u ω.1 ω.2)
        0 (0, 0) (1, 0) cubicFrontProfile = -2 * Real.sqrt 2 / 3 ∧
      fastMelnikovDir (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ cubicPlanarPhi q₀ s₀ u ω.1 ω.2)
        0 (0, 0) (1, 0) cubicFrontProfile < 0 := by
  have heq :
      fastMelnikovDir (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ cubicPlanarPhi q₀ s₀ u ω.1 ω.2)
          0 (0, 0) (1, 0) cubicFrontProfile =
        -∫ ξ : ℝ, deriv cubicFrontProfile ξ ^ 2 := by
    rw [fastMelnikovDir_def, fastMelnikovIntegral_eq_neg_integral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hE :
        abelIntegratingFactor (fun q₀ s₀ ↦ cubicPlanarPhi q₀ s₀ 0 0 0)
          cubicFrontProfile ξ = 1 := by
      have h0 : ∀ τ : ℝ,
          deriv (fun s ↦ cubicPlanarPhi (cubicFrontProfile τ) s 0 0 0)
            (deriv cubicFrontProfile τ) = 0 := fun τ ↦ by
        have hconst : (fun s ↦ cubicPlanarPhi (cubicFrontProfile τ) s 0 0 0) =
            fun _ ↦ cubicFrontProfile τ ^ 3 - cubicFrontProfile τ :=
          funext fun s ↦ by simp [cubicPlanarPhi_apply]
        rw [hconst, deriv_const]
      simp [abelIntegratingFactor_def, h0]
    have hD : deriv (fun t : ℝ ↦
        cubicPlanarPhi (cubicFrontProfile ξ) (deriv cubicFrontProfile ξ) 0
          (((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ)).1
          (((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ)).2) 0 =
        deriv cubicFrontProfile ξ := by
      have heq_fun : (fun t : ℝ ↦
          cubicPlanarPhi (cubicFrontProfile ξ) (deriv cubicFrontProfile ξ) 0
            (((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ)).1
            (((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ)).2) =
          fun t : ℝ ↦ t * deriv cubicFrontProfile ξ +
            cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ + 0 := by
        ext t
        simp [cubicPlanarPhi_apply]
      rw [heq_fun]
      have hd : HasDerivAt (fun D' : ℝ ↦
          D' * deriv cubicFrontProfile ξ + cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ + 0)
          (deriv cubicFrontProfile ξ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (deriv cubicFrontProfile ξ)).add_const
          (cubicFrontProfile ξ ^ 3)).sub_const (cubicFrontProfile ξ)
      exact hd.deriv
    rw [hE, hD]
    ring
  rw [heq, integrable_and_integral_deriv_cubicFrontProfile_sq.2]
  refine ⟨by ring, ?_⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

/-- Three-dimensional cubic bistable vector field $v_{\mathrm{cubic}}(q, s, u) = (s, q^3 - q,
-u)$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cubicThreeDimField (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1, x 0 ^ 3 - x 0, -x 2]

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
@[grind =]
theorem cubicThreeDimField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cubicThreeDimField x = !₂[x 1, x 0 ^ 3 - x 0, -x 2] := by rfl

/-- Zeroth coordinate evaluation of `PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
@[simp, grind =]
theorem cubicThreeDimField_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cubicThreeDimField x 0 = x 1 := by rfl

/-- First coordinate evaluation of `PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
@[simp, grind =]
theorem cubicThreeDimField_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cubicThreeDimField x 1 = x 0 ^ 3 - x 0 := by rfl

/-- Second coordinate evaluation of `PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
@[simp, grind =]
theorem cubicThreeDimField_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    cubicThreeDimField x 2 = -x 2 := by rfl

/-- Three-dimensional heteroclinic front orbit $\gamma_*(\xi) = (q_*(\xi), \dot{q}_*(\xi), 0)$ of
`PaperLib.Dynamics.Flow.cubicThreeDimField` from $(-1, 0, 0)$ to $(1, 0, 0)$. -/
noncomputable def cubicFrontOrbit3D (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cubicFrontProfile ξ, deriv cubicFrontProfile ξ, 0]

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`. -/
@[grind =]
theorem cubicFrontOrbit3D_apply (ξ : ℝ) :
    cubicFrontOrbit3D ξ = !₂[cubicFrontProfile ξ, deriv cubicFrontProfile ξ, 0] := by rfl

/-- Bounded adjoint variational mode $\psi_*(\xi) = (\ddot{q}_*(\xi), -\dot{q}_*(\xi), 0)$ along
`PaperLib.Dynamics.Flow.cubicFrontOrbit3D`. -/
noncomputable def cubicAdjoint3D (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[deriv (deriv cubicFrontProfile) ξ, -deriv cubicFrontProfile ξ, 0]

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicAdjoint3D`. -/
@[grind =]
theorem cubicAdjoint3D_apply (ξ : ℝ) :
    cubicAdjoint3D ξ =
      !₂[deriv (deriv cubicFrontProfile) ξ, -deriv cubicFrontProfile ξ, 0] := by rfl

private lemma hasFDerivAt_toLp_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} {f₀' f₁' f₂' : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ f₀' x) (h₁ : HasFDerivAt f₁ f₁' x) (h₂ : HasFDerivAt f₂ f₂' x) :
    HasFDerivAt (fun y : E ↦ (!₂[f₀ y, f₁ y, f₂ y] : EuclideanSpace ℝ (Fin 3)))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![f₀', f₁', f₂'])) x := by
  have hpi : HasFDerivAt (fun y : E ↦ (![f₀ y, f₁ y, f₂ y] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![f₀', f₁', f₂']) x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi

private lemma hasDerivAt_toLp_three {g₀ g₁ g₂ : ℝ → ℝ} {g₀' g₁' g₂' ξ : ℝ}
    (h₀ : HasDerivAt g₀ g₀' ξ) (h₁ : HasDerivAt g₁ g₁' ξ) (h₂ : HasDerivAt g₂ g₂' ξ) :
    HasDerivAt (fun t : ℝ ↦ (!₂[g₀ t, g₁ t, g₂ t] : EuclideanSpace ℝ (Fin 3)))
      !₂[g₀', g₁', g₂'] ξ := by
  have hd := (hasFDerivAt_toLp_three h₀.hasFDerivAt h₁.hasFDerivAt h₂.hasFDerivAt).hasDerivAt
  refine hd.congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- Smoothness ($C^\infty$) of `PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
@[fun_prop]
lemma contDiff_cubicThreeDimField : ContDiff ℝ ⊤ cubicThreeDimField := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hpi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (![p₁ x, p₀ x ^ 3 - p₀ x, -p₂ x] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact p₁.contDiff
    · exact (p₀.contDiff.pow 3).sub p₀.contDiff
    · exact p₂.contDiff.neg
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-- Fréchet differential $\mathrm{d}v_{\mathrm{cubic}}(x)w = (w_1, (3 x_0^2 - 1) w_0, -w_2)$ of
`PaperLib.Dynamics.Flow.cubicThreeDimField`. -/
lemma fderiv_cubicThreeDimField_apply (x w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ cubicThreeDimField x w =
      !₂[w 1, (3 * x 0 ^ 2 - 1) * w 0, -w 2] := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) p₁ x :=
    p₁.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have h₂ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 2) (-p₂) x :=
    p₂.hasFDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcube : HasDerivAt (fun r : ℝ ↦ r ^ 3 - r) (3 * x 0 ^ 2 - 1) (x 0) := by
    have hd := ((hasDerivAt_id (x 0)).pow 3).sub (hasDerivAt_id (x 0))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    ring
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (3 * x 0 ^ 2 - 1)).comp p₀
  have h₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 - y 0) L₁ x := by
    have hc := hcube.hasFDerivAt.comp x p₀.hasFDerivAt
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hF : fderiv ℝ cubicThreeDimField x =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![p₁, L₁, -p₂])) :=
    ((hasFDerivAt_toLp_three h₀ h₁ h₂).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).fderiv
  rw [hF]
  ext i; fin_cases i
  · simp [p₁]
  · simp [L₁, p₀, mul_comm]
  · simp [p₂]

/-- Integral-curve derivative relation $\dot{\gamma}_*(\xi) = v_{\mathrm{cubic}}(\gamma_*(\xi))$
for `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`. -/
lemma hasDerivAt_cubicFrontOrbit3D (ξ : ℝ) :
    HasDerivAt cubicFrontOrbit3D (cubicThreeDimField (cubicFrontOrbit3D ξ)) ξ := by
  have h0 := (hasDerivAt_cubicFrontProfile ξ).congr_deriv (deriv_cubicFrontProfile ξ).symm
  have h1 := hasDerivAt_deriv_cubicFrontProfile ξ
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-0) ξ := by simpa using hasDerivAt_const ξ (0 : ℝ)
  exact hasDerivAt_toLp_three h0 h1 h2

/-- Explicit derivative formula $\dot{\gamma}_*(\xi) = (\dot{q}_*(\xi), q_*(\xi)^3 - q_*(\xi), 0)$
for `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`. -/
lemma deriv_cubicFrontOrbit3D (ξ : ℝ) :
    deriv cubicFrontOrbit3D ξ =
      !₂[deriv cubicFrontProfile ξ, cubicFrontProfile ξ ^ 3 - cubicFrontProfile ξ, 0] := by
  rw [(hasDerivAt_cubicFrontOrbit3D ξ).deriv]
  ext i; fin_cases i <;> simp [cubicFrontOrbit3D_apply]

/-- **3D Cubic Heteroclinic Connection**: `PaperLib.Dynamics.Flow.cubicFrontOrbit3D` is a genuine
heteroclinic connection of `PaperLib.Dynamics.Flow.cubicThreeDimField` on `Set.univ` from
$(-1, 0, 0)$ to $(1, 0, 0)$. -/
theorem isHeteroclinicConnectionOn_cubicFront3D :
    IsHeteroclinicConnectionOn cubicThreeDimField Set.univ
      !₂[-1, 0, 0] !₂[1, 0, 0] cubicFrontOrbit3D := by
  refine ⟨trivial, trivial, ?_, ⟨fun _ ↦ trivial, hasDerivAt_cubicFrontOrbit3D⟩, ?_, ?_⟩
  · intro heq
    have : (-1 : ℝ) = 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
    norm_num at this
  · exact tendsto_toLp_three tendsto_cubicFrontProfile_atBot
      tendsto_deriv_cubicFrontProfile_atBot tendsto_const_nhds
  · exact tendsto_toLp_three tendsto_cubicFrontProfile_atTop
      tendsto_deriv_cubicFrontProfile_atTop tendsto_const_nhds

/-- **3D Cubic 0-Front Crossing**: `PaperLib.Dynamics.Flow.cubicFrontOrbit3D` instantiates
`Dynamics.IsNFrontBetween` at $N = 0$ between $(-1, 0, 0)$ and $(1, 0, 0)$ relative to the
orthogonal Poincaré sections $\Sigma_f = \Sigma^{\perp}(0, e_0)$ ($\{x \mid x_0 = 0\}$, crossed
uniquely at $\xi = 0$) and $\Sigma_b = \Sigma^{\perp}(2 e_0, e_0)$ ($\{x \mid x_0 = 2\}$, never
crossed since $|q_*| < 1$). -/
theorem isNFrontBetween_zero_cubicFront3D :
    IsNFrontBetween cubicThreeDimField Set.univ !₂[-1, 0, 0] !₂[1, 0, 0]
      (orthoSection !₂[0, 0, 0] !₂[1, 0, 0])
      (orthoSection !₂[2, 0, 0] !₂[1, 0, 0])
      0 cubicFrontOrbit3D ![0] := by
  refine ⟨isHeteroclinicConnectionOn_cubicFront3D, ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · intro i j hij
    fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hij)
  · rw [mem_orthoSection_iff, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicFrontOrbit3D_apply,
      PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      have htanh : Real.tanh (ξ / Real.sqrt 2) = 0 := by
        simpa [cubicFrontProfile_def] using h
      have hdiv0 : ξ / Real.sqrt 2 = 0 :=
        Real.tanh_strictMono.injective (by simpa using htanh)
      have hξ0 : ξ = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (Real.sqrt_pos.mpr two_pos).ne'
      exact ⟨0, Even.zero, hξ0⟩
    · rintro ⟨j, _, rfl⟩
      fin_cases j
      simp
  · rw [mem_orthoSection_iff, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicFrontOrbit3D_apply,
      PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      have hlt : cubicFrontProfile ξ < 1 := (abs_lt.mp (abs_cubicFrontProfile_lt_one ξ)).2
      linarith
    · rintro ⟨j, hj, _⟩
      fin_cases j
      exact False.elim (Nat.not_odd_zero hj)

/-- **3D Translational Zero-Eigenmode**: along `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`, the
complexified velocity $\iota_{\mathbb{C}} \circ \dot{\gamma}_*$ is a bounded $C^1$ generalized
eigenmode at $\lambda = 0$ for every operator family $\mathcal{B}$. -/
theorem isBoundedGenEigenpair_zero_cubicFront3D
    (B : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsBoundedGenEigenpair (fun ξ ↦ fderiv ℝ cubicThreeDimField (cubicFrontOrbit3D ξ)) B 0
      (realToComplexThree ∘ deriv cubicFrontOrbit3D) :=
  isHeteroclinicConnectionOn_cubicFront3D.isBoundedGenEigenpair_zero_deriv isOpen_univ
    (contDiff_cubicThreeDimField.contDiffOn.of_le (by simp)) B

/-- `PaperLib.Dynamics.Flow.cubicAdjoint3D` is nonzero and solves `Dynamics.IsAdjointVariationalSol`
along `PaperLib.Dynamics.Flow.cubicFrontOrbit3D`. -/
theorem isAdjointVariationalSol_cubicAdjoint3D :
    IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ cubicThreeDimField (cubicFrontOrbit3D ξ)) cubicAdjoint3D ∧
      cubicAdjoint3D ≠ 0 := by
  refine ⟨⟨fun ξ ↦ !₂[(3 * cubicFrontProfile ξ ^ 2 - 1) * deriv cubicFrontProfile ξ,
    -deriv (deriv cubicFrontProfile) ξ, 0], fun ξ ↦ ?_, fun ξ w ↦ ?_⟩, ?_⟩
  · have hddq_deriv : HasDerivAt (deriv (deriv cubicFrontProfile))
        ((3 * cubicFrontProfile ξ ^ 2 - 1) * deriv cubicFrontProfile ξ) ξ := by
      have hcube : HasDerivAt (fun t ↦ cubicFrontProfile t ^ 3 - cubicFrontProfile t)
          ((3 * cubicFrontProfile ξ ^ 2 - 1) * deriv cubicFrontProfile ξ) ξ := by
        have hq := (hasDerivAt_cubicFrontProfile ξ).congr_deriv
          (deriv_cubicFrontProfile ξ).symm
        refine ((hq.pow 3).sub hq).congr_deriv ?_
        simp only [Nat.cast_ofNat]
        ring
      exact hcube.congr_of_eventuallyEq (Eventually.of_forall deriv_deriv_cubicFrontProfile)
    have hneg_dq : HasDerivAt (fun t ↦ -deriv cubicFrontProfile t)
        (-deriv (deriv cubicFrontProfile) ξ) ξ := by
      rw [deriv_deriv_cubicFrontProfile]
      exact (hasDerivAt_deriv_cubicFrontProfile ξ).neg
    exact hasDerivAt_toLp_three hddq_deriv hneg_dq (hasDerivAt_const ξ 0)
  · rw [fderiv_cubicThreeDimField_apply (cubicFrontOrbit3D ξ) w]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicAdjoint3D_apply,
      cubicFrontOrbit3D_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · intro h0
    have hc : cubicAdjoint3D 0 1 = 0 := by
      simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (congr_fun h0 0)
    have hpos := deriv_cubicFrontProfile_pos 0
    simp only [cubicAdjoint3D_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      neg_eq_zero] at hc
    linarith

end CubicFront

/-! ### Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1 ($\varepsilon = 0$ Singular Disconnection)**: at $\varepsilon =
0$, the cubic fast–slow system admits no heteroclinic connection between $(-1, 0, 1)$ and
$(1, 0, -1)$. -/
theorem cubic_fastSlow_zero_no_heteroclinic (D μ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsHeteroclinicConnectionOn
      (fastSlowVecField
        (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ cubicPlanarPhi q₀ s₀ u ω.1 ω.2)
        (fun q₀ u (ω : ℝ × ℝ) ↦ cubicSlowPsi q₀ u ω.1 ω.2) (D, μ) 0) Set.univ
      !₂[-1, 0, 1] !₂[1, 0, -1] γ := by
  apply not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow
  norm_num

/-- **Sharpness Counterexample 2 (Failure of Shilnikov Dominance $\beta_1 \beta_2 > 1$)**: at the
threshold $\beta_1 = \beta_2 = 1$, all Sandstede exponents vanish identically; below the threshold
($\beta_1 = \beta_2 = 1/2$, so $\beta_1 \beta_2 = 1/4 < 1$), $\eta(1/2, 1/2, 2, 0) = -9/8 <
-3/4 = \eta(1/2, 1/2, 2, 1) < 0 = \eta(1/2, 1/2, 2, 2)$ are strictly negative and strictly
*increasing* rather than positive and strictly decreasing. -/
theorem sandstedeEta_one_and_half_sharpness :
    (∀ N k : ℕ, sandstedeEta 1 1 N k = 0) ∧
      sandstedeEta (1 / 2) (1 / 2) 2 0 = -9 / 8 ∧
      sandstedeEta (1 / 2) (1 / 2) 2 1 = -3 / 4 ∧
      sandstedeEta (1 / 2) (1 / 2) 2 0 < sandstedeEta (1 / 2) (1 / 2) 2 1 ∧
      sandstedeEta (1 / 2) (1 / 2) 2 1 < 0 := by
  refine ⟨fun N k ↦ le_antisymm
    (sandstedeEta_nonpos_of_mul_le_one zero_le_one (by norm_num) N k)
    (sandstedeEta_nonneg zero_le_one (by norm_num) N k), ?_, ?_, ?_, ?_⟩
  · rw [sandstedeEta_of_lt _ _ (by omega), sandstedeEta_of_lt _ _ (by omega),
      sandstedeEta_self]
    norm_num
  · rw [sandstedeEta_of_lt _ _ (by omega), sandstedeEta_self]
    norm_num
  · rw [sandstedeEta_of_lt _ _ (by omega), sandstedeEta_of_lt _ _ (by omega),
      sandstedeEta_self]
    norm_num
  · rw [sandstedeEta_of_lt _ _ (by omega), sandstedeEta_self]
    norm_num

/-- Sign-reversed mass operator $\mathcal{B}_-(y_0, y_1, y_2) = (0, -y_0, 0)$ on
`EuclideanSpace ℝ (Fin 3)`, corresponding to reaction-diffusion linearization with the opposite
spectral sign convention. -/
noncomputable def cubicSignReversedMassOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ !₂[0, -y 0, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp
        · simp only [Fin.isValue, PiLp.add_apply, Fin.mk_one,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        · simp
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp }

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicSignReversedMassOp`. -/
@[grind =]
theorem cubicSignReversedMassOp_apply (y : EuclideanSpace ℝ (Fin 3)) :
    cubicSignReversedMassOp y = !₂[0, -y 0, 0] := by rfl

/-- Zeroth coordinate evaluation of `PaperLib.Dynamics.Flow.cubicSignReversedMassOp`. -/
@[simp, grind =]
theorem cubicSignReversedMassOp_apply_zero (y : EuclideanSpace ℝ (Fin 3)) :
    cubicSignReversedMassOp y 0 = 0 := by rfl

/-- First coordinate evaluation of `PaperLib.Dynamics.Flow.cubicSignReversedMassOp`. -/
@[simp, grind =]
theorem cubicSignReversedMassOp_apply_one (y : EuclideanSpace ℝ (Fin 3)) :
    cubicSignReversedMassOp y 1 = -y 0 := by rfl

/-- Second coordinate evaluation of `PaperLib.Dynamics.Flow.cubicSignReversedMassOp`. -/
@[simp, grind =]
theorem cubicSignReversedMassOp_apply_two (y : EuclideanSpace ℝ (Fin 3)) :
    cubicSignReversedMassOp y 2 = 0 := by rfl

/-- **Sharpness Counterexample 3a (Positive Evans Integral under Sign-Reversed Mass Operator)**:
along `PaperLib.Dynamics.Flow.cubicFrontOrbit3D` and `PaperLib.Dynamics.Flow.cubicAdjoint3D`, the
Evans integral of `PaperLib.Dynamics.Flow.cubicSignReversedMassOp` equals
$+\frac{2\sqrt{2}}{3} > 0$, violating hypothesis `(E2)` of `Dynamics.IsSandstedeStableMassOperator`.
-/
theorem cubicSignReversedMassOp_evans_integral_pos :
    Integrable (fun ξ ↦
        ⟪cubicAdjoint3D ξ, cubicSignReversedMassOp (deriv cubicFrontOrbit3D ξ)⟫) ∧
      ∫ ξ : ℝ, ⟪cubicAdjoint3D ξ, cubicSignReversedMassOp (deriv cubicFrontOrbit3D ξ)⟫ =
        2 * Real.sqrt 2 / 3 ∧
      0 < ∫ ξ : ℝ, ⟪cubicAdjoint3D ξ, cubicSignReversedMassOp (deriv cubicFrontOrbit3D ξ)⟫ := by
  have hpt : (fun ξ : ℝ ↦
      ⟪cubicAdjoint3D ξ, cubicSignReversedMassOp (deriv cubicFrontOrbit3D ξ)⟫) =
      fun ξ : ℝ ↦ deriv cubicFrontProfile ξ ^ 2 := by
    ext ξ
    rw [deriv_cubicFrontOrbit3D ξ, cubicSignReversedMassOp_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicAdjoint3D_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hpt]
  rcases integrable_and_integral_deriv_cubicFrontProfile_sq with ⟨hint, hval⟩
  refine ⟨hint, hval, ?_⟩
  rw [hval]
  positivity

/-- Scalar profile $\phi_+(\xi) = \tanh(\xi/\sqrt{2}) / \cosh(\xi/\sqrt{2})$ of the unstable
Schrödinger eigenmode for $-\partial_\xi^2 + (3\tanh^2(\xi/\sqrt{2}) - 1)$ at $\lambda = 3/2$. -/
noncomputable def cubicUnstableScalarMode (ξ : ℝ) : ℝ :=
  cubicFrontProfile ξ * cubicSechProfile ξ

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicUnstableScalarMode`. -/
@[grind =]
theorem cubicUnstableScalarMode_apply (ξ : ℝ) :
    cubicUnstableScalarMode ξ = cubicFrontProfile ξ * cubicSechProfile ξ := by rfl

/-- Explicit complexified 3D eigenmode
$Y_+(\xi) = \iota_{\mathbb{C}}(\phi_+(\xi), \dot{\phi}_+(\xi), 0)$ at the unstable right-half-plane
eigenvalue $\lambda = 3/2 > 0$. -/
noncomputable def cubicUnstableEigenmode (ξ : ℝ) : Fin 3 → ℂ :=
  realToComplexThree !₂[cubicUnstableScalarMode ξ, deriv cubicUnstableScalarMode ξ, 0]

/-- Evaluation formula for `PaperLib.Dynamics.Flow.cubicUnstableEigenmode`. -/
@[grind =]
theorem cubicUnstableEigenmode_apply (ξ : ℝ) :
    cubicUnstableEigenmode ξ =
      realToComplexThree !₂[cubicUnstableScalarMode ξ, deriv cubicUnstableScalarMode ξ, 0] := by
  rfl

/-- Smoothness ($C^\infty$) of `PaperLib.Dynamics.Flow.cubicUnstableScalarMode`. -/
@[fun_prop]
theorem contDiff_cubicUnstableScalarMode : ContDiff ℝ ⊤ cubicUnstableScalarMode :=
  contDiff_cubicFrontProfile.mul contDiff_cubicSechProfile

private lemma hasDerivAt_cubicUnstableScalarMode (ξ : ℝ) :
    HasDerivAt cubicUnstableScalarMode
      ((2 * cubicSechProfile ξ ^ 3 - cubicSechProfile ξ) / Real.sqrt 2) ξ := by
  have hm := (hasDerivAt_cubicFrontProfile ξ).mul (hasDerivAt_cubicSechProfile ξ)
  refine hm.congr_deriv ?_
  have hq_sq : cubicFrontProfile ξ ^ 2 = 1 - cubicSechProfile ξ ^ 2 := by
    linarith [cubicFrontProfile_sq_add_sech_sq ξ]
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hs_ne]
  calc cubicSechProfile ξ * (cubicSechProfile ξ ^ 2 + -cubicFrontProfile ξ ^ 2)
      = cubicSechProfile ξ * (cubicSechProfile ξ ^ 2 - (1 - cubicSechProfile ξ ^ 2)) := by
        rw [hq_sq]; ring
    _ = cubicSechProfile ξ * (cubicSechProfile ξ ^ 2 * 2 - 1) := by ring

private lemma deriv_cubicUnstableScalarMode (ξ : ℝ) :
    deriv cubicUnstableScalarMode ξ =
      (2 * cubicSechProfile ξ ^ 3 - cubicSechProfile ξ) / Real.sqrt 2 :=
  (hasDerivAt_cubicUnstableScalarMode ξ).deriv

private lemma hasDerivAt_deriv_cubicUnstableScalarMode (ξ : ℝ) :
    HasDerivAt (deriv cubicUnstableScalarMode)
      ((3 * cubicFrontProfile ξ ^ 2 - 5 / 2) * cubicUnstableScalarMode ξ) ξ := by
  have hd_rhs : HasDerivAt
      (fun t ↦ (2 * cubicSechProfile t ^ 3 - cubicSechProfile t) / Real.sqrt 2)
      ((3 * cubicFrontProfile ξ ^ 2 - 5 / 2) * cubicUnstableScalarMode ξ) ξ := by
    have hS := hasDerivAt_cubicSechProfile ξ
    have hd := (((hS.pow 3).const_mul 2).sub hS).div_const (Real.sqrt 2)
    refine hd.congr_deriv ?_
    simp only [cubicUnstableScalarMode_apply, Nat.cast_ofNat]
    have hS_sq : cubicSechProfile ξ ^ 2 = 1 - cubicFrontProfile ξ ^ 2 := by
      linarith [cubicFrontProfile_sq_add_sech_sq ξ]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs_ne]
    rw [hs2]
    calc 2 * cubicFrontProfile ξ * cubicSechProfile ξ *
          (-(2 * 3 * cubicSechProfile ξ ^ (3 - 1)) - -1)
        = 2 * cubicFrontProfile ξ * cubicSechProfile ξ *
          (-6 * cubicSechProfile ξ ^ 2 + 1) := by ring
      _ = 2 * cubicFrontProfile ξ * cubicSechProfile ξ *
          (-6 * (1 - cubicFrontProfile ξ ^ 2) + 1) := by rw [hS_sq]
      _ = cubicFrontProfile ξ * cubicSechProfile ξ * 2 *
          (2 * 3 * cubicFrontProfile ξ ^ 2 - 5) := by ring
  exact hd_rhs.congr_of_eventuallyEq (Eventually.of_forall deriv_cubicUnstableScalarMode)

/-- Continuous differentiability ($C^1$) of `PaperLib.Dynamics.Flow.cubicUnstableEigenmode`. -/
@[fun_prop]
theorem contDiff_cubicUnstableEigenmode : ContDiff ℝ 1 cubicUnstableEigenmode := by
  have hφ_cd2 : ContDiff ℝ (1 + 1) cubicUnstableScalarMode :=
    contDiff_cubicUnstableScalarMode.of_le (by simp)
  have hdφ_cd1 : ContDiff ℝ 1 (deriv cubicUnstableScalarMode) :=
    (contDiff_succ_iff_deriv.mp hφ_cd2).2.2
  have hpi : ContDiff ℝ 1 (fun t : ℝ ↦
      (![cubicUnstableScalarMode t, deriv cubicUnstableScalarMode t, 0] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_cubicUnstableScalarMode.of_le (by simp)
    · exact hdφ_cd1
    · exact contDiff_const
  have hreal_vec : ContDiff ℝ 1 (fun t : ℝ ↦
      (!₂[cubicUnstableScalarMode t, deriv cubicUnstableScalarMode t, 0] :
        EuclideanSpace ℝ (Fin 3))) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi
  exact realToComplexThreeCLM.contDiff.comp hreal_vec

private lemma norm_cubicUnstableEigenmode_le (ξ : ℝ) : ‖cubicUnstableEigenmode ξ‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · change ‖cubicUnstableEigenmode ξ 0‖ ≤ 2
    have hval : cubicUnstableEigenmode ξ 0 = ((cubicUnstableScalarMode ξ : ℝ) : ℂ) := rfl
    rw [hval, Complex.norm_real, Real.norm_eq_abs, cubicUnstableScalarMode_apply, abs_mul]
    have h1 : |cubicFrontProfile ξ| ≤ 1 := (abs_cubicFrontProfile_lt_one ξ).le
    have h2 : |cubicSechProfile ξ| ≤ 1 := by
      rw [abs_of_pos (cubicSechProfile_pos ξ)]
      exact cubicSechProfile_le_one ξ
    nlinarith [abs_nonneg (cubicFrontProfile ξ), abs_nonneg (cubicSechProfile ξ)]
  · change ‖cubicUnstableEigenmode ξ 1‖ ≤ 2
    have hval : cubicUnstableEigenmode ξ 1 =
        ((deriv cubicUnstableScalarMode ξ : ℝ) : ℂ) := rfl
    rw [hval, Complex.norm_real, Real.norm_eq_abs, deriv_cubicUnstableScalarMode, abs_div]
    have hS0 : 0 ≤ cubicSechProfile ξ := (cubicSechProfile_pos ξ).le
    have hS1 : cubicSechProfile ξ ≤ 1 := cubicSechProfile_le_one ξ
    have hS3 : cubicSechProfile ξ ^ 3 ≤ 1 := pow_le_one₀ hS0 hS1
    have hS3_0 : 0 ≤ cubicSechProfile ξ ^ 3 := pow_nonneg hS0 3
    have habs_num : |2 * cubicSechProfile ξ ^ 3 - cubicSechProfile ξ| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hs_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  · change ‖cubicUnstableEigenmode ξ 2‖ ≤ 2
    have hval : cubicUnstableEigenmode ξ 2 = 0 := by simp [cubicUnstableEigenmode_apply]
    rw [hval]
    norm_num

/-- **Sharpness Counterexample 3b (Genuine Right-Half-Plane Instability at $\lambda = 3/2 > 0$)**:
when the negative Evans-integral condition is violated by
`PaperLib.Dynamics.Flow.cubicSignReversedMassOp`, the linearized generalized eigenvalue problem
along `PaperLib.Dynamics.Flow.cubicFrontOrbit3D` admits a strictly positive unstable eigenvalue
$\lambda = 3/2 \in \mathbb{C}$ ($\mathrm{Re}(3/2) = 3/2 > 0$) with explicit bounded $C^1$ eigenmode
`PaperLib.Dynamics.Flow.cubicUnstableEigenmode`. -/
theorem isBoundedGenEigenpair_three_halves_cubic :
    (0 : ℝ) < ((3 / 2 : ℂ)).re ∧
      IsBoundedGenEigenpair
        (fun ξ ↦ fderiv ℝ cubicThreeDimField (cubicFrontOrbit3D ξ))
        (fun _ ↦ cubicSignReversedMassOp) (3 / 2 : ℂ) cubicUnstableEigenmode := by
  refine ⟨by norm_num, contDiff_cubicUnstableEigenmode, ?_, ?_, fun ξ ↦ ?_⟩
  -- Step 1: Show `cubicUnstableEigenmode 0 1 = (1 / √2 : ℂ) ≠ 0`.
  · intro h0
    have hc : cubicUnstableEigenmode 0 (1 : Fin 3) = 0 :=
      congr_fun (congr_fun h0 0) (1 : Fin 3)
    simp only [cubicUnstableEigenmode_apply, realToComplexThree_apply, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_eq_zero,
      deriv_cubicUnstableScalarMode, cubicSechProfile_zero, one_pow, mul_one] at hc
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have : (1 : ℝ) / Real.sqrt 2 = 0 := by linarith
    exact (div_pos one_pos hs_pos).ne' this
  -- Step 2: Bound the range via the uniform pointwise bound `‖cubicUnstableEigenmode ξ‖ ≤ 2`.
  · rw [Metric.isBounded_range_iff]
    refine ⟨4, fun ξ₁ ξ₂ ↦ ?_⟩
    calc dist (cubicUnstableEigenmode ξ₁) (cubicUnstableEigenmode ξ₂)
        = ‖cubicUnstableEigenmode ξ₁ - cubicUnstableEigenmode ξ₂‖ := dist_eq_norm _ _
      _ ≤ ‖cubicUnstableEigenmode ξ₁‖ + ‖cubicUnstableEigenmode ξ₂‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add (norm_cubicUnstableEigenmode_le ξ₁)
          (norm_cubicUnstableEigenmode_le ξ₂)
      _ = 4 := by norm_num
  -- Step 3: Verify the generalized eigenvalue ODE `Ẏ = (dv)ᶜ Y + (3/2) B₋ᶜ Y` pointwise.
  · let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      !₂[cubicUnstableScalarMode t, deriv cubicUnstableScalarMode t, 0]
    have hy_deriv : HasDerivAt y
        !₂[deriv cubicUnstableScalarMode ξ,
          (3 * cubicFrontProfile ξ ^ 2 - 5 / 2) * cubicUnstableScalarMode ξ, 0] ξ := by
      have h0 := (hasDerivAt_cubicUnstableScalarMode ξ).congr_deriv
        (deriv_cubicUnstableScalarMode ξ).symm
      exact hasDerivAt_toLp_three h0 (hasDerivAt_deriv_cubicUnstableScalarMode ξ)
        (hasDerivAt_const ξ 0)
    have hY_deriv : HasDerivAt (realToComplexThreeCLM ∘ y)
        (realToComplexThreeCLM !₂[deriv cubicUnstableScalarMode ξ,
          (3 * cubicFrontProfile ξ ^ 2 - 5 / 2) * cubicUnstableScalarMode ξ, 0]) ξ :=
      realToComplexThreeCLM.hasFDerivAt.comp_hasDerivAt ξ hy_deriv
    refine (hY_deriv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i
    change (realToComplexThree !₂[deriv cubicUnstableScalarMode ξ,
        (3 * cubicFrontProfile ξ ^ 2 - 5 / 2) * cubicUnstableScalarMode ξ, 0]) i =
      complexifyThree (fderiv ℝ cubicThreeDimField (cubicFrontOrbit3D ξ))
          (realToComplexThree (y ξ)) i +
        (3 / 2 : ℂ) * complexifyThree cubicSignReversedMassOp (realToComplexThree (y ξ)) i
    rw [complexifyThree_realToComplexThree, complexifyThree_realToComplexThree,
      fderiv_cubicThreeDimField_apply (cubicFrontOrbit3D ξ) (y ξ),
      cubicSignReversedMassOp_apply]
    fin_cases i
    · simp [y]
    · simp only [y, cubicFrontOrbit3D_apply, realToComplexThree_apply, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      ring
    · simp [y]

end SharpnessCounterexamples

/-! ### Joint non-vacuity witness for singular fast–slow twisted loops -/

section SingularLoopWitness

private theorem fastSlowSingularLoop_witness :
    ∃ (Φ : ℝ → ℝ → ℝ → (ℝ × ℝ) → ℝ) (Ψ : ℝ → ℝ → (ℝ × ℝ) → ℝ)
      (Udom : Set ℝ) (W : Set (ℝ × ℝ)) (p₀ : ℝ × ℝ)
      (u₁ u₂ a₁ b₁ a₂ b₂ : ℝ) (κ₁ κ₂ qf qb : ℝ → ℝ),
      IsFastSlowSingularLoop Φ Ψ Udom W p₀ u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb ∧
      fastMelnikovDet Φ u₁ u₂ p₀ (1, 0) (0, 1) qf qb ≠ 0 ∧
      0 < fastMelnikovU Φ u₁ p₀ qf ∧
      fastMelnikovU Φ u₂ p₀ qb < 0 := by
  let wPhi : ℝ → ℝ → ℝ → (ℝ × ℝ) → ℝ := fun q s u ω ↦
    q ^ 3 - q + (1 - q ^ 2) ^ 2 * (ω.fst + ω.snd * u + 1 - u ^ 2) * s
  let wPsi : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun q u _ ↦ -(q + u)
  let qf : ℝ → ℝ := cubicFrontProfile
  let qb : ℝ → ℝ := fun ξ ↦ -cubicFrontProfile ξ
  refine ⟨wPhi, wPsi, Set.univ, Set.univ, (0, 0), 1, -1, -2, 2, -2, 2,
    fun _ ↦ -1, fun _ ↦ 1, qf, qb, ?_⟩
  have hPhi_cd : ContDiffOn ℝ ⊤
      (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ wPhi r.fst r.snd.fst r.snd.snd.fst r.snd.snd.snd)
      (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := by
    have hq : ContDiff ℝ ⊤ (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ r.fst) := contDiff_fst
    have hs : ContDiff ℝ ⊤ (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ r.snd.fst) :=
      contDiff_fst.comp contDiff_snd
    have hu : ContDiff ℝ ⊤ (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ r.snd.snd.fst) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hD : ContDiff ℝ ⊤ (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ r.snd.snd.snd.fst) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hμ : ContDiff ℝ ⊤ (fun r : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ r.snd.snd.snd.snd) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact (((hq.pow 3).sub hq).add
      ((((contDiff_const.sub (hq.pow 2)).pow 2).mul
        (((hD.add (hμ.mul hu)).add contDiff_const).sub (hu.pow 2))).mul hs)).contDiffOn
  have hPsi_cd : ContDiffOn ℝ ⊤
      (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ wPsi r.fst r.snd.fst r.snd.snd)
      (Set.univ ×ˢ (Set.univ ×ˢ Set.univ)) :=
    ((contDiff_fst.add (contDiff_fst.comp contDiff_snd)).neg).contDiffOn
  have hdqb : ∀ ξ : ℝ, deriv qb ξ = -deriv cubicFrontProfile ξ := fun ξ ↦
    (((hasDerivAt_cubicFrontProfile ξ).congr_deriv (deriv_cubicFrontProfile ξ).symm).neg).deriv
  have hddqb : ∀ ξ : ℝ, deriv (deriv qb) ξ = -(qf ξ ^ 3 - qf ξ) := fun ξ ↦ by
    have hfun : deriv qb = fun t ↦ -deriv cubicFrontProfile t := funext hdqb
    rw [hfun]
    exact (hasDerivAt_deriv_cubicFrontProfile ξ).neg.deriv
  have hE : ∀ (u : ℝ) (hu : u = 1 ∨ u = -1) (q : ℝ → ℝ) (ξ : ℝ),
      abelIntegratingFactor (fun q₀ s₀ ↦ wPhi q₀ s₀ u (0, 0)) q ξ = 1 := by
    intro u hu q ξ
    have h0 : ∀ τ : ℝ, deriv (fun s ↦ wPhi (q τ) s u (0, 0)) (deriv q τ) = 0 := fun τ ↦ by
      have hconst : (fun s ↦ wPhi (q τ) s u (0, 0)) = fun _ ↦ q τ ^ 3 - q τ := by
        ext s
        rcases hu with rfl | rfl <;> simp [wPhi]
      rw [hconst, deriv_const]
    simp [abelIntegratingFactor_def, h0]
  have hDir10 : ∀ (u : ℝ) (hu : u = 1 ∨ u = -1) (q : ℝ → ℝ) (ξ : ℝ),
      deriv (fun t : ℝ ↦ wPhi (q ξ) (deriv q ξ) u ((0, 0) + t • (1, 0))) 0 =
        (1 - q ξ ^ 2) ^ 2 * deriv q ξ := by
    intro u hu q ξ
    have heq : (fun t : ℝ ↦ wPhi (q ξ) (deriv q ξ) u ((0, 0) + t • (1, 0))) =
        fun t : ℝ ↦ (q ξ ^ 3 - q ξ) + t * ((1 - q ξ ^ 2) ^ 2 * deriv q ξ) := by
      ext t
      rcases hu with rfl | rfl <;> simp [wPhi] <;> ring
    rw [heq]
    simp
  have hDir01 : ∀ (u : ℝ) (hu : u = 1 ∨ u = -1) (q : ℝ → ℝ) (ξ : ℝ),
      deriv (fun t : ℝ ↦ wPhi (q ξ) (deriv q ξ) u ((0, 0) + t • (0, 1))) 0 =
        u * (1 - q ξ ^ 2) ^ 2 * deriv q ξ := by
    intro u hu q ξ
    have heq : (fun t : ℝ ↦ wPhi (q ξ) (deriv q ξ) u ((0, 0) + t • (0, 1))) =
        fun t : ℝ ↦ (q ξ ^ 3 - q ξ) + t * (u * (1 - q ξ ^ 2) ^ 2 * deriv q ξ) := by
      ext t
      rcases hu with rfl | rfl <;> simp [wPhi] <;> ring
    rw [heq]
    simp
  have hDirU : ∀ (u : ℝ) (q : ℝ → ℝ) (ξ : ℝ),
      deriv (fun u' : ℝ ↦ wPhi (q ξ) (deriv q ξ) u' (0, 0)) u =
        -2 * u * (1 - q ξ ^ 2) ^ 2 * deriv q ξ := by
    intro u q ξ
    have heq : (fun u' : ℝ ↦ wPhi (q ξ) (deriv q ξ) u' (0, 0)) =
        fun u' : ℝ ↦ (q ξ ^ 3 - q ξ) + (1 - q ξ ^ 2) ^ 2 * deriv q ξ * (1 - u' ^ 2) := by
      ext u'
      simp [wPhi]
      ring
    rw [heq]
    have hd : HasDerivAt (fun u' : ℝ ↦ 1 - u' ^ 2) (-(2 * u)) u := by
      have hsub := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)
      refine hsub.congr_deriv ?_
      simp [Nat.cast_ofNat]
    have hfull := (hd.const_mul ((1 - q ξ ^ 2) ^ 2 * deriv q ξ)).const_add (q ξ ^ 3 - q ξ)
    refine hfull.deriv.trans ?_
    ring
  let g : ℝ → ℝ := fun ξ ↦ (1 - qf ξ ^ 2) ^ 2 * deriv qf ξ ^ 2
  have hg_nn : ∀ ξ : ℝ, 0 ≤ g ξ := fun ξ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_cont : Continuous g := by
    have hdqf_eq : deriv qf = fun ξ ↦ (1 - qf ξ ^ 2) / Real.sqrt 2 :=
      funext deriv_cubicFrontProfile_eq_sub_sq
    have hqf_cont : Continuous qf := contDiff_cubicFrontProfile.continuous
    have hdqf_cont : Continuous (deriv qf) := by
      rw [hdqf_eq]
      fun_prop
    exact ((continuous_const.sub (hqf_cont.pow 2)).pow 2).mul (hdqf_cont.pow 2)
  have hg_int : Integrable g := by
    obtain ⟨hint_sq, _⟩ := integrable_and_integral_deriv_cubicFrontProfile_sq
    refine hint_sq.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    have hlt := abs_lt.mp (abs_cubicFrontProfile_lt_one ξ)
    have hsq_le : qf ξ ^ 2 ≤ 1 := by nlinarith
    have hq_nn : 0 ≤ qf ξ ^ 2 := sq_nonneg _
    have hfac : (1 - qf ξ ^ 2) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_of_nonneg (hg_nn ξ)]
    exact mul_le_of_le_one_left (sq_nonneg _) hfac
  have hg_pos : 0 < ∫ ξ : ℝ, g ξ := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int]
    refine hg_cont.isOpen_support.measure_pos volume ⟨0, ?_⟩
    have hd0 : deriv qf 0 ≠ 0 := (deriv_cubicFrontProfile_pos 0).ne'
    simp [g, qf, cubicFrontProfile_zero, hd0]
  have hmf10 : fastMelnikovDir wPhi 1 (0, 0) (1, 0) qf = -∫ ξ : ℝ, g ξ := by
    rw [fastMelnikovDir_def, fastMelnikovIntegral_eq_neg_integral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hE 1 (Or.inl rfl) qf ξ, hDir10 1 (Or.inl rfl) qf ξ]
    simp only [g, one_mul]
    ring
  have hmf01 : fastMelnikovDir wPhi 1 (0, 0) (0, 1) qf = -∫ ξ : ℝ, g ξ := by
    rw [fastMelnikovDir_def, fastMelnikovIntegral_eq_neg_integral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hE 1 (Or.inl rfl) qf ξ, hDir01 1 (Or.inl rfl) qf ξ]
    simp only [g, one_mul]
    ring
  have hmb10 : fastMelnikovDir wPhi (-1) (0, 0) (1, 0) qb = -∫ ξ : ℝ, g ξ := by
    rw [fastMelnikovDir_def, fastMelnikovIntegral_eq_neg_integral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hE (-1) (Or.inr rfl) qb ξ, hDir10 (-1) (Or.inr rfl) qb ξ, hdqb ξ]
    simp only [g, qb, qf]
    ring
  have hmb01 : fastMelnikovDir wPhi (-1) (0, 0) (0, 1) qb = ∫ ξ : ℝ, g ξ := by
    rw [fastMelnikovDir_def, fastMelnikovIntegral_eq_neg_integral]
    have hint_neg :
        (fun ξ : ℝ ↦ abelIntegratingFactor (fun q₀ s₀ ↦ wPhi q₀ s₀ (-1) (0, 0)) qb ξ *
          deriv qb ξ * deriv (fun t : ℝ ↦ wPhi (qb ξ) (deriv qb ξ) (-1) ((0, 0) + t • (0, 1))) 0) =
          fun ξ : ℝ ↦ -g ξ := funext fun ξ ↦ by
      rw [hE (-1) (Or.inr rfl) qb ξ, hDir01 (-1) (Or.inr rfl) qb ξ, hdqb ξ]
      simp only [g, qb, qf]
      ring
    rw [hint_neg, integral_neg, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨isOpen_univ, isOpen_univ, trivial, hPhi_cd, hPsi_cd, by norm_num, by norm_num,
      by norm_num, Set.subset_univ _, by norm_num, by norm_num, Set.subset_univ _,
      contDiffOn_const, contDiffOn_const, fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      contDiff_cubicFrontProfile, contDiff_cubicFrontProfile.neg,
      deriv_cubicFrontProfile_pos, fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_,
      tendsto_cubicFrontProfile_atBot, tendsto_deriv_cubicFrontProfile_atBot,
      tendsto_cubicFrontProfile_atTop, tendsto_deriv_cubicFrontProfile_atTop,
      ?_, ?_, ?_, ?_⟩
    · intro u _
      refine ⟨by simp [wPhi]; norm_num, ?_⟩
      have heq : (fun q : ℝ ↦ wPhi q 0 u (0, 0)) = fun q : ℝ ↦ q ^ 3 - q := by
        ext q; simp [wPhi]
      rw [heq]
      have hd : HasDerivAt (fun q : ℝ ↦ q ^ 3 - q) (2 : ℝ) (-1) := by
        have hsub := ((hasDerivAt_id (-1 : ℝ)).pow 3).sub (hasDerivAt_id (-1 : ℝ))
        refine hsub.congr_deriv ?_
        norm_num
      rw [hd.deriv]
      norm_num
    · intro u _
      refine ⟨by simp [wPhi], ?_⟩
      have heq : (fun q : ℝ ↦ wPhi q 0 u (0, 0)) = fun q : ℝ ↦ q ^ 3 - q := by
        ext q; simp [wPhi]
      rw [heq]
      have hd : HasDerivAt (fun q : ℝ ↦ q ^ 3 - q) (2 : ℝ) 1 := by
        have hsub := ((hasDerivAt_id (1 : ℝ)).pow 3).sub (hasDerivAt_id (1 : ℝ))
        refine hsub.congr_deriv ?_
        norm_num
      rw [hd.deriv]
      norm_num
    · intro p _
      exact ⟨by simp [wPhi]; norm_num, by simp [wPsi], by simp [wPhi], by simp [wPsi]⟩
    · have heq : (fun u : ℝ ↦ wPsi (-1) u (0, 0)) = fun u : ℝ ↦ -(-1 + u) := rfl
      rw [heq]
      have hd : HasDerivAt (fun u : ℝ ↦ -(-1 + u)) (-1 : ℝ) 1 := by
        have h := ((hasDerivAt_const (1 : ℝ) (-1 : ℝ)).add (hasDerivAt_id (1 : ℝ))).neg
        refine h.congr_deriv ?_
        norm_num
      rw [hd.deriv]
      norm_num
    · have heq : (fun u : ℝ ↦ wPsi 1 u (0, 0)) = fun u : ℝ ↦ -(1 + u) := rfl
      rw [heq]
      have hd : HasDerivAt (fun u : ℝ ↦ -(1 + u)) (-1 : ℝ) (-1) := by
        have h := ((hasDerivAt_const (-1 : ℝ) (1 : ℝ)).add (hasDerivAt_id (-1 : ℝ))).neg
        refine h.congr_deriv ?_
        norm_num
      rw [hd.deriv]
      norm_num
    · intro u hu
      dsimp only [wPsi]
      linarith [hu.2]
    · intro u hu
      dsimp only [wPsi]
      linarith [hu.1]
    · rw [hdqb ξ]
      exact neg_lt_zero.mpr (deriv_cubicFrontProfile_pos ξ)
    · rw [(hasDerivAt_deriv_cubicFrontProfile ξ).deriv]
      simp [wPhi, qf]
    · rw [hddqb ξ]
      simp [wPhi, qb, qf]
      ring
    · simpa [qb] using tendsto_cubicFrontProfile_atBot.neg
    · have hfun : deriv qb = fun t ↦ -deriv cubicFrontProfile t := funext hdqb
      rw [hfun]
      simpa using tendsto_deriv_cubicFrontProfile_atBot.neg
    · simpa [qb] using tendsto_cubicFrontProfile_atTop.neg
    · have hfun : deriv qb = fun t ↦ -deriv cubicFrontProfile t := funext hdqb
      rw [hfun]
      simpa using tendsto_deriv_cubicFrontProfile_atTop.neg
  · rw [fastMelnikovDet_def, hmf10, hmf01, hmb10, hmb01]
    nlinarith [hg_pos]
  · rw [fastMelnikovU_def, fastMelnikovIntegral_eq_neg_integral]
    have hint_eq :
        (fun ξ : ℝ ↦ abelIntegratingFactor (fun q₀ s₀ ↦ wPhi q₀ s₀ 1 (0, 0)) qf ξ *
          deriv qf ξ * deriv (fun u' : ℝ ↦ wPhi (qf ξ) (deriv qf ξ) u' (0, 0)) 1) =
          fun ξ : ℝ ↦ (-2 : ℝ) * g ξ := funext fun ξ ↦ by
      rw [hE 1 (Or.inl rfl) qf ξ, hDirU 1 qf ξ]
      simp only [g]
      ring
    rw [hint_eq, integral_const_mul]
    linarith [hg_pos]
  · rw [fastMelnikovU_def, fastMelnikovIntegral_eq_neg_integral]
    have hint_eq :
        (fun ξ : ℝ ↦ abelIntegratingFactor (fun q₀ s₀ ↦ wPhi q₀ s₀ (-1) (0, 0)) qb ξ *
          deriv qb ξ * deriv (fun u' : ℝ ↦ wPhi (qb ξ) (deriv qb ξ) u' (0, 0)) (-1)) =
          fun ξ : ℝ ↦ (2 : ℝ) * g ξ := funext fun ξ ↦ by
      rw [hE (-1) (Or.inr rfl) qb ξ, hDirU (-1) qb ξ, hdqb ξ]
      simp only [g, qb, qf]
      ring
    rw [hint_eq, integral_const_mul]
    linarith [hg_pos]

end SingularLoopWitness

end PaperLib.Dynamics.Flow
