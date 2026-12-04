/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.CollisionInvariant
public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannVelocityAvg
public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityAveraging
public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityDispersion
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Boltzmann and Landau Collision Operators, Linearized Coercivity, and Vlasov–Maxwell Kinetics

Foundational kinetic carriers, collision operators, conservation laws, entropy dissipation,
linearized spectral-gap and hypocoercivity structures, grazing-limit anisotropic Landau collision
operators, and relativistic Vlasov–Maxwell electrodynamics proved under standard Lean axioms,
unifying and extending `BoltzmannCollision`, `PDE.CollisionInvariant`, `BoltzmannVelocityAvg`,
`VelocityAveraging`, `VelocityDispersion`, and `VlasovPoisson`:

1. **Power-law / Maxwell-molecule kernels and bilinear Boltzmann operator `Q(f, g)`**:
   `powerLawBoltzmannKernel`, `maxwellMoleculeKernel`, admissibility of bounded measurable
   Maxwell-molecule cross-sections (`isBoltzmannCollisionKernel_maxwellMoleculeKernel`),
   `boltzmannBilinearGainOp`, `boltzmannBilinearLossOp`, `boltzmannBilinearOp`,
   `boltzmannSymBilinearOp`, polarization, and Maxwellian detailed-balance vanishing.
2. **Linearized Boltzmann operator, Dirichlet form, Arkeryd–Cercignani kernel, and spectral gap**:
   `linearizedBoltzmannOp`, `linearizedBoltzmannDirichlet`, exact linearization from
   `boltzmannBilinearOp`, Cauchy–Schwarz, characterization of the Dirichlet nullspace as the
   $(d + 2)$-dimensional quadratic collision-invariant span for $d \ge 2$
   (`linearizedBoltzmannDirichlet_self_eq_zero_iff_ae_eq_quadratic`), `IsMicroscopicPerturbation`,
   `HasLinearizedSpectralGap`, exponential decay, and `hypocoerciveTwistedLyapunov`.
3. **Anisotropic grazing-limit Landau collision matrix, operator, and $H$-theorem**:
   `landauKernelMatrix` $\Pi_\gamma(z) = \lVert z\rVert^{\gamma + 2} I - \lVert z\rVert^\gamma
   z \otimes z$, symmetry, Cauchy–Schwarz deficiency, positive semidefiniteness, kernel along
   relative velocity and quadratic collision invariants, trace $(d - 1)\lVert z\rVert^{\gamma + 2}$,
   `landauDiffusionMatrix`, `landauCollisionFlux`, `landauCollisionOp`,
   `landauCollisionDissipation`, Maxwellian equilibria, and nonnegative Landau dissipation.
4. **Relativistic Vlasov–Maxwell system, Liouville theorem, Poynting balance, and averaging**:
   3D vector calculus (`euclidCross3`, `euclidDiv3`, `euclidCurl3`), `relativisticLorentzForce`,
   magnetic workless orthogonality, momentum-space Liouville incompressibility, subluminal current
   bound $\lVert J\rVert \le \rho$, `IsClassicalVlasovMaxwellOn`, characteristic constancy, local
   Poynting energy balance, and relativistic Lions–Perthame $L^{(d + 1) / d}$ / 3D $L^{4 / 3}$
   velocity-averaging density bounds.

## Main declarations

* Bilinear Boltzmann & kernels: `KineticTransport.powerLawBoltzmannKernel`,
  `KineticTransport.maxwellMoleculeKernel`,
  `KineticTransport.isBoltzmannCollisionKernel_maxwellMoleculeKernel`,
  `KineticTransport.boltzmannBilinearOp`, `KineticTransport.boltzmannSymBilinearOp`,
  `KineticTransport.boltzmannCollisionOp_add_eq`,
  `KineticTransport.boltzmannBilinearOp_globalMaxwellian`.
* Linearized Boltzmann & hypocoercivity: `KineticTransport.linearizedBoltzmannOp`,
  `KineticTransport.linearizedBoltzmannDirichlet`,
  `KineticTransport.mul_linearizedBoltzmannOp_eq_neg_bilinear`,
  `KineticTransport.sq_linearizedBoltzmannDirichlet_le`,
  `KineticTransport.linearizedBoltzmannDirichlet_self_eq_zero_iff_ae_eq_quadratic`,
  `KineticTransport.HasLinearizedSpectralGap`, `KineticTransport.spectralGap_exponential_decay`,
  `KineticTransport.hypocoerciveTwistedLyapunov_equiv`.
* Anisotropic Landau operator: `KineticTransport.landauKernelMatrix`,
  `KineticTransport.inner_landauKernelMatrix_self`, `KineticTransport.trace_landauKernelMatrix`,
  `KineticTransport.landauDiffusionMatrix`, `KineticTransport.landauCollisionFlux`,
  `KineticTransport.landauCollisionOp`, `KineticTransport.landauCollisionDissipation`,
  `KineticTransport.landauCollisionOp_globalMaxwellian`,
  `KineticTransport.landauCollisionDissipation_nonneg`.
* Relativistic Vlasov–Maxwell & averaging: `KineticTransport.euclidCross3`,
  `KineticTransport.euclidDiv3`, `KineticTransport.euclidCurl3`,
  `KineticTransport.relativisticLorentzForce`,
  `KineticTransport.euclidDiv3_relativisticLorentzForce_eq_zero`,
  `KineticTransport.IsClassicalVlasovMaxwellOn`,
  `KineticTransport.hasDerivAt_emEnergyDensity_add_div_poynting`,
  `KineticTransport.eLpNorm_velocityDensity_le_of_lorentzFactor`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient RealInnerProductSpace Topology

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x) + (f₃ x + f₄ x) ∂μ) =
      (∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h34 : Integrable (fun x ↦ f₃ x + f₄ x) μ := h₃.add h₄
  rw [integral_add h12 h34, integral_add h₁ h₂, integral_add h₃ h₄]

/-! ### 1. Power-Law / Maxwell-Molecule Kernels and Bilinear Boltzmann Collision Operator -/

section BilinearBoltzmann

/-- Power-law Boltzmann collision kernel $B_{\gamma, b}(z, \omega) = \lVert z\rVert^\gamma
b(\lvert\langle z, \omega\rangle\rvert / \lVert z\rVert)$ for $z \neq 0$, totalized by $0$ on the
zero-relative-velocity diagonal $z = 0$. -/
def powerLawBoltzmannKernel {d : ℕ} (γ : ℝ) (b : ℝ → ℝ) (z ω : Ed(d)) : ℝ :=
  if z = 0 then 0 else ‖z‖ ^ γ * b (|inner ℝ z ω| / ‖z‖)

lemma powerLawBoltzmannKernel_def {d : ℕ} (γ : ℝ) (b : ℝ → ℝ) (z ω : Ed(d)) :
    powerLawBoltzmannKernel γ b z ω =
      if z = 0 then 0 else ‖z‖ ^ γ * b (|inner ℝ z ω| / ‖z‖) := rfl

@[simp]
lemma powerLawBoltzmannKernel_zero_left {d : ℕ} (γ : ℝ) (b : ℝ → ℝ) (ω : Ed(d)) :
    powerLawBoltzmannKernel γ b 0 ω = 0 := by simp [powerLawBoltzmannKernel]

/-- Maxwell-molecule Boltzmann collision kernel ($\gamma = 0$), depending only on the unsigned
deflection cosine $\lvert\langle z, \omega\rangle\rvert / \lVert z\rVert$ for $z \neq 0$. -/
def maxwellMoleculeKernel {d : ℕ} (b : ℝ → ℝ) (z ω : Ed(d)) : ℝ := powerLawBoltzmannKernel 0 b z ω

lemma maxwellMoleculeKernel_def {d : ℕ} (b : ℝ → ℝ) (z ω : Ed(d)) :
    maxwellMoleculeKernel b z ω = powerLawBoltzmannKernel 0 b z ω := rfl

/-- Pointwise nonnegativity of `powerLawBoltzmannKernel` for nonnegative angular cross-sections. -/
theorem powerLawBoltzmannKernel_nonneg {d : ℕ} (γ : ℝ) {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ u → 0 ≤ b u)
    (z ω : Ed(d)) : 0 ≤ powerLawBoltzmannKernel γ b z ω := by
  rw [powerLawBoltzmannKernel_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ)
      (hb _ (div_nonneg (abs_nonneg _) (norm_nonneg z)))

/-- Evenness of `powerLawBoltzmannKernel` in relative velocity $z$. -/
theorem powerLawBoltzmannKernel_neg_left {d : ℕ} (γ : ℝ) (b : ℝ → ℝ) (z ω : Ed(d)) :
    powerLawBoltzmannKernel γ b (-z) ω = powerLawBoltzmannKernel γ b z ω := by
  simp [powerLawBoltzmannKernel_def, inner_neg_left]

/-- Invariance of `powerLawBoltzmannKernel` under maps preserving $\lVert z\rVert$ and
$\lvert\langle z, \omega\rangle\rvert$. -/
theorem powerLawBoltzmannKernel_eq_of_norm_eq {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    {z₁ z₂ ω₁ ω₂ : Ed(d)} (hz : ‖z₁‖ = ‖z₂‖) (hinn : |inner ℝ z₁ ω₁| = |inner ℝ z₂ ω₂|) :
    powerLawBoltzmannKernel γ b z₁ ω₁ = powerLawBoltzmannKernel γ b z₂ ω₂ := by
  rw [powerLawBoltzmannKernel_def, powerLawBoltzmannKernel_def]
  by_cases h1 : z₁ = 0
  · simp [h1, norm_eq_zero.mp (hz.symm.trans (norm_eq_zero.mpr h1))]
  · have h2 : z₂ ≠ 0 := fun h0 ↦ h1 (norm_eq_zero.mp (hz.trans (norm_eq_zero.mpr h0)))
    simp [h1, h2, hz, hinn]

/-- Every Borel-measurable, nonnegative, bounded Maxwell-molecule cross-section $0 \le b \le M$
defines an admissible DiPerna–Lions collision kernel `MeasureTheory.IsBoltzmannCollisionKernel`. -/
theorem isBoltzmannCollisionKernel_maxwellMoleculeKernel {d : ℕ} {b : ℝ → ℝ} {M : ℝ}
    (hb_meas : Measurable b) (hb_nn : ∀ u, 0 ≤ b u) (hb_bdd : ∀ u, b u ≤ M) :
    IsBoltzmannCollisionKernel (maxwellMoleculeKernel (d := d) b) := by
  have hM0 : 0 ≤ M := (hb_nn 0).trans (hb_bdd 0)
  have hmeas : Measurable (uncurry (maxwellMoleculeKernel (d := d) b)) := by
    refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
    exact (continuous_fst.norm.measurable.pow_const 0).mul
      (hb_meas.comp (((continuous_fst.inner continuous_snd).abs.measurable).div
        continuous_fst.norm.measurable))
  have hpt_bdd : ∀ z ω : Ed(d), maxwellMoleculeKernel b z ω ≤ M := fun z ω ↦ by
    rw [maxwellMoleculeKernel_def, powerLawBoltzmannKernel_def]; split_ifs
    · exact hM0
    · simpa [Real.rpow_zero] using hb_bdd _
  have hpt_nn : ∀ z ω : Ed(d), 0 ≤ maxwellMoleculeKernel b z ω :=
    powerLawBoltzmannKernel_nonneg 0 (fun u _ ↦ hb_nn u)
  let C_sph : ℝ := (sphereSurfaceMeasure d univ).toReal
  have hang_bdd : ∀ z : Ed(d),
      |boltzmannAngularIntegral (maxwellMoleculeKernel b) z| ≤ M * C_sph := fun z ↦ by
    have hint : Integrable (maxwellMoleculeKernel b z) (sphereSurfaceMeasure d) :=
      (integrable_const M).mono'
        (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hpt_nn z ω)]; exact hpt_bdd z ω)
    rw [boltzmannAngularIntegral_apply, abs_of_nonneg (integral_nonneg fun ω ↦ hpt_nn z ω)]
    exact (integral_mono hint (integrable_const M) (hpt_bdd z)).trans_eq
      (by simp [C_sph, Measure.real, mul_comm])
  have hang_meas : AEStronglyMeasurable
      (boltzmannAngularIntegral (maxwellMoleculeKernel (d := d) b)) volume :=
    hmeas.aestronglyMeasurable.integral_prod_right'
  refine ⟨hmeas, hpt_nn,
    fun z₁ z₂ ω₁ ω₂ _ _ hz hinn ↦ powerLawBoltzmannKernel_eq_of_norm_eq 0 b hz hinn,
    Eventually.of_forall fun z ↦ (integrable_const M).mono'
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hpt_nn z ω)]; exact hpt_bdd z ω),
    fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
      (integrableOn_const (C := M * C_sph) (hs := measure_closedBall_lt_top.ne)).mono'
        hang_meas.restrict (Eventually.of_forall fun z ↦ hang_bdd z)⟩,
    fun R hR ↦ ?_⟩
  let K_R : ℝ := (M * C_sph) * (volume (closedBall (0 : Ed(d)) R)).toReal
  refine squeeze_zero_norm' (a := fun z : Ed(d) ↦ (1 + ‖z‖ ^ 2)⁻¹ * K_R)
    (Eventually.of_forall fun z ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hvol_eq : volume (closedBall z R) = volume (closedBall (0 : Ed(d)) R) := by
      rw [(volume : Measure Ed(d)).addHaar_closedBall' z hR.le,
        (volume : Measure Ed(d)).addHaar_closedBall' (0 : Ed(d)) hR.le]
    calc |∫ w in closedBall z R, boltzmannAngularIntegral (maxwellMoleculeKernel b) w|
        ≤ ∫ w in closedBall z R, |boltzmannAngularIntegral (maxwellMoleculeKernel b) w| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _w in closedBall z R, M * C_sph := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
            fun w _ ↦ hang_bdd w
          exact (integrableOn_const (C := M * C_sph) (hs := measure_closedBall_lt_top.ne)).mono'
            hang_meas.norm.restrict (Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact hang_bdd w)
      _ = K_R := by simp [K_R, Measure.real, hvol_eq, mul_comm]
  · have hinv : Tendsto (fun z : Ed(d) ↦ (1 + ‖z‖ ^ 2)⁻¹) (Bornology.cobounded Ed(d)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop))
    simpa [zero_mul] using hinv.mul_const K_R

/-- Bilinear Boltzmann gain operator
$Q^+(f, g)(v) = \int_{\mathbb{R}^d} \int_{\mathbb{S}^{d-1}} B(v - v_*, \omega) f(v') g(v_*')\,
d\omega\,dv_*$. -/
def boltzmannBilinearGainOp {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  ∫ vStar, ∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
    g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d

lemma boltzmannBilinearGainOp_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearGainOp B f g v = ∫ vStar, ∫ ω,
      B (v - vStar) ω * f (elasticPostVel v vStar ω) *
        g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d := rfl

/-- Bilinear Boltzmann loss operator
$Q^-(f, g)(v) = f(v) \int_{\mathbb{R}^d} A(v - v_*) g(v_*)\,dv_*$. -/
def boltzmannBilinearLossOp {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar

lemma boltzmannBilinearLossOp_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearLossOp B f g v =
      f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar := rfl

/-- Asymmetric bilinear Boltzmann collision operator $Q(f, g) = Q^+(f, g) - Q^-(f, g)$. -/
def boltzmannBilinearOp {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  boltzmannBilinearGainOp B f g v - boltzmannBilinearLossOp B f g v

lemma boltzmannBilinearOp_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearOp B f g v =
      boltzmannBilinearGainOp B f g v - boltzmannBilinearLossOp B f g v := rfl

/-- Symmetrized bilinear Boltzmann collision operator
$Q_{\mathrm{sym}}(f, g) = \frac{1}{2}(Q(f, g) + Q(g, f))$. -/
def boltzmannSymBilinearOp {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  (1 / 2 : ℝ) * (boltzmannBilinearOp B f g v + boltzmannBilinearOp B g f v)

lemma boltzmannSymBilinearOp_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannSymBilinearOp B f g v =
      (1 / 2 : ℝ) * (boltzmannBilinearOp B f g v + boltzmannBilinearOp B g f v) := rfl

lemma boltzmannBilinearGainOp_self {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearGainOp B f f v = boltzmannGainOp B f v := by
  rw [boltzmannBilinearGainOp_def, boltzmannGainOp_apply]

lemma boltzmannBilinearLossOp_self {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearLossOp B f f v = boltzmannLossOp B f v := by
  rw [boltzmannBilinearLossOp_def, boltzmannLossOp_apply]

/-- On the diagonal $g = f$, `boltzmannBilinearOp` coincides with `boltzmannCollisionOp`. -/
theorem boltzmannBilinearOp_self {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearOp B f f v = boltzmannCollisionOp B f v := by
  rw [boltzmannBilinearOp_def, boltzmannCollisionOp_apply, boltzmannBilinearGainOp_self,
    boltzmannBilinearLossOp_self]

/-- On the diagonal $g = f$, `boltzmannSymBilinearOp` coincides with `boltzmannCollisionOp`. -/
theorem boltzmannSymBilinearOp_self {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannSymBilinearOp B f f v = boltzmannCollisionOp B f v := by
  rw [boltzmannSymBilinearOp_def, boltzmannBilinearOp_self]; ring

/-- Symmetry $Q_{\mathrm{sym}}(f, g) = Q_{\mathrm{sym}}(g, f)$ of `boltzmannSymBilinearOp`. -/
theorem boltzmannSymBilinearOp_comm {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannSymBilinearOp B f g v = boltzmannSymBilinearOp B g f v := by
  simp only [boltzmannSymBilinearOp_def, add_comm]

@[simp]
lemma boltzmannBilinearOp_zero_left {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (g : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearOp B 0 g v = 0 := by
  simp [boltzmannBilinearOp_def, boltzmannBilinearGainOp_def, boltzmannBilinearLossOp_def]

@[simp]
lemma boltzmannBilinearOp_zero_right {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    boltzmannBilinearOp B f 0 v = 0 := by
  simp [boltzmannBilinearOp_def, boltzmannBilinearGainOp_def, boltzmannBilinearLossOp_def]

/-- **Polarization identity** $Q(f + g, f + g)(v) = Q(f, f)(v) + Q(g, g)(v) +
2 Q_{\mathrm{sym}}(f, g)(v)$ under fiberwise gain and loss integrability at $v$. -/
theorem boltzmannCollisionOp_add_eq {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) {f g : Ed(d) → ℝ} {v : Ed(d)}
    (h_ff : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω * f (elasticPostVel v vStar ω) *
      f (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d))
    (h_fg : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω * f (elasticPostVel v vStar ω) *
      g (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d))
    (h_gf : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω * g (elasticPostVel v vStar ω) *
      f (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d))
    (h_gg : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω * g (elasticPostVel v vStar ω) *
      g (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d))
    (hG_ff : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
      f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) volume)
    (hG_fg : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
      g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) volume)
    (hG_gf : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω * g (elasticPostVel v vStar ω) *
      f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) volume)
    (hG_gg : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω * g (elasticPostVel v vStar ω) *
      g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) volume)
    (hL_f : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * f vStar) volume)
    (hL_g : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * g vStar) volume) :
    boltzmannCollisionOp B (f + g) v = boltzmannCollisionOp B f v + boltzmannCollisionOp B g v +
      2 * boltzmannSymBilinearOp B f g v := by
  have hgain_inner : ∀ vStar : Ed(d),
      (∫ ω, B (v - vStar) ω * (f + g) (elasticPostVel v vStar ω) *
          (f + g) (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) =
        ((∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
            f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) +
          (∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
            g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d)) +
          ((∫ ω, B (v - vStar) ω * g (elasticPostVel v vStar ω) *
              f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) +
            (∫ ω, B (v - vStar) ω * g (elasticPostVel v vStar ω) *
              g (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d)) := fun vStar ↦ by
    have hexp : (fun ω ↦ B (v - vStar) ω * (f + g) (elasticPostVel v vStar ω) *
          (f + g) (elasticPostVelStar v vStar ω)) =
        fun ω ↦ (B (v - vStar) ω * f (elasticPostVel v vStar ω) *
            f (elasticPostVelStar v vStar ω) +
          B (v - vStar) ω * f (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω)) +
          (B (v - vStar) ω * g (elasticPostVel v vStar ω) * f (elasticPostVelStar v vStar ω) +
            B (v - vStar) ω * g (elasticPostVel v vStar ω) *
              g (elasticPostVelStar v vStar ω)) := by ext ω; simp only [Pi.add_apply]; ring
    rw [hexp]; exact integral_add4 (h_ff vStar) (h_fg vStar) (h_gf vStar) (h_gg vStar)
  have hgain : boltzmannGainOp B (f + g) v =
      (boltzmannGainOp B f v + boltzmannBilinearGainOp B f g v) +
        (boltzmannBilinearGainOp B g f v + boltzmannGainOp B g v) := by
    rw [boltzmannGainOp_apply]; simp_rw [hgain_inner]
    exact integral_add4 hG_ff hG_fg hG_gf hG_gg
  have hloss : boltzmannLossOp B (f + g) v = boltzmannLossOp B f v + boltzmannBilinearLossOp B f g v
      + boltzmannBilinearLossOp B g f v + boltzmannLossOp B g v := by
    simp only [boltzmannLossOp_apply, boltzmannBilinearLossOp_def, Pi.add_apply]
    have hsum : (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * (f vStar + g vStar)) =
        fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * f vStar +
          boltzmannAngularIntegral B (v - vStar) * g vStar := funext fun _ ↦ mul_add _ _ _
    rw [hsum, integral_add hL_f hL_g]; ring
  rw [boltzmannCollisionOp_apply, hgain, hloss, boltzmannCollisionOp_apply,
    boltzmannCollisionOp_apply, boltzmannSymBilinearOp_def, boltzmannBilinearOp_def,
    boltzmannBilinearOp_def]; ring

/-- Co-drifting isothermal global Maxwellians satisfy detailed balance and annihilate
`boltzmannBilinearOp` pointwise for every kernel $B$. -/
theorem boltzmannBilinearOp_globalMaxwellian {d : ℕ} (B : Ed(d) → Ed(d) → ℝ)
    (ρ₁ ρ₂ : ℝ) (u : Ed(d)) (T : ℝ) (v : Ed(d)) :
    boltzmannBilinearOp B (globalMaxwellian ρ₁ u T) (globalMaxwellian ρ₂ u T) v = 0 := by
  have hs : ∀ ρ w, globalMaxwellian ρ u T w = ρ * globalMaxwellian 1 u T w := fun ρ w ↦ by
    simp only [globalMaxwellian_apply]; ring
  have hae : ∀ vStar : Ed(d),
      (fun ω ↦ B (v - vStar) ω * globalMaxwellian ρ₁ u T (elasticPostVel v vStar ω) *
          globalMaxwellian ρ₂ u T (elasticPostVelStar v vStar ω)) =ᵐ[sphereSurfaceMeasure d]
        fun ω ↦ globalMaxwellian ρ₁ u T v *
          (B (v - vStar) ω * globalMaxwellian ρ₂ u T vStar) := fun vStar ↦ by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
    have h1 := globalMaxwellian_mul_elasticPostVel 1 u T v vStar hω
    rw [hs ρ₁, hs ρ₂, hs ρ₁ v, hs ρ₂ vStar]
    linear_combination B (v - vStar) ω * ρ₁ * ρ₂ * h1
  rw [boltzmannBilinearOp_def, boltzmannBilinearGainOp_def, boltzmannBilinearLossOp_def]
  simp_rw [boltzmannAngularIntegral_apply, fun vStar ↦ integral_congr_ae (hae vStar),
    integral_const_mul, integral_mul_const]
  exact sub_self _

end BilinearBoltzmann

/-! ### 2. Linearized Boltzmann Operator, Dirichlet Form, Nullspace, and Spectral Gap -/

section LinearizedBoltzmann

/-- Collisional finite-difference operator
$\Delta_{\mathrm{coll}} h(v, v_*, \omega) = h(v) + h(v_*) - h(v') - h(v_*')$. -/
def collisionDelta {d : ℕ} (h : Ed(d) → ℝ) (v vStar ω : Ed(d)) : ℝ :=
  h v + h vStar - h (elasticPostVel v vStar ω) - h (elasticPostVelStar v vStar ω)

lemma collisionDelta_def {d : ℕ} (h : Ed(d) → ℝ) (v vStar ω : Ed(d)) :
    collisionDelta h v vStar ω =
      h v + h vStar - h (elasticPostVel v vStar ω) - h (elasticPostVelStar v vStar ω) := rfl

lemma collisionDelta_eq_zero_of_isCollisionInvariant {d : ℕ} {h : Ed(d) → ℝ}
    (hh : PaperLib.Analysis.PDE.IsCollisionInvariant h) (v vStar : Ed(d)) {ω : Ed(d)}
    (hω : ‖ω‖ = 1) :
    collisionDelta h v vStar ω = 0 := by
  rw [collisionDelta_def]; linarith [hh.apply v vStar hω]

/-- Linearized Boltzmann collision operator around an equilibrium $M$:
$(\mathcal{L}_{B, M} h)(v) = \int_{\mathbb{R}^d} \int_{\mathbb{S}^{d-1}} B(v - v_*, \omega) M(v_*)
(h(v) + h(v_*) - h(v') - h(v_*'))\,d\omega\,dv_*$. -/
def linearizedBoltzmannOp {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M h : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  ∫ vStar, ∫ ω, B (v - vStar) ω * M vStar * collisionDelta h v vStar ω ∂sphereSurfaceMeasure d

lemma linearizedBoltzmannOp_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M h : Ed(d) → ℝ) (v : Ed(d)) :
    linearizedBoltzmannOp B M h v =
      ∫ vStar, ∫ ω, B (v - vStar) ω * M vStar * collisionDelta h v vStar ω
        ∂sphereSurfaceMeasure d := rfl

@[simp]
lemma linearizedBoltzmannOp_zero {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M : Ed(d) → ℝ) (v : Ed(d)) :
    linearizedBoltzmannOp B M 0 v = 0 := by
  simp [linearizedBoltzmannOp_def, collisionDelta_def]

/-- Pointwise vanishing $\mathcal{L}_{B, M} \varphi = 0$ on every pointwise collision invariant
$\varphi$ (in particular $1$, $v_i$, and $\lVert v\rVert^2$). -/
theorem linearizedBoltzmannOp_eq_zero_of_isCollisionInvariant {d : ℕ} (B : Ed(d) → Ed(d) → ℝ)
    (M : Ed(d) → ℝ) {φ : Ed(d) → ℝ} (hφ : PaperLib.Analysis.PDE.IsCollisionInvariant φ)
    (v : Ed(d)) :
    linearizedBoltzmannOp B M φ v = 0 := by
  rw [linearizedBoltzmannOp_def]
  have hinner : ∀ vStar : Ed(d),
      (∫ ω, B (v - vStar) ω * M vStar * collisionDelta φ v vStar ω ∂sphereSurfaceMeasure d) = 0 :=
    fun vStar ↦ by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
      rw [collisionDelta_eq_zero_of_isCollisionInvariant hφ v vStar hω, mul_zero]
  simp_rw [hinner, integral_zero]

/-- **Exact linearization identity**: for $M = \mathcal{M}_{\rho, u, T}$ and $f_1 = M h$,
$M(v) (\mathcal{L}_{B, M} h)(v) = -(Q(M, M h)(v) + Q(M h, M)(v))$ under fiberwise integrability. -/
theorem mul_linearizedBoltzmannOp_eq_neg_bilinear {d : ℕ} (B : Ed(d) → Ed(d) → ℝ)
    (ρ : ℝ) (u : Ed(d)) (T : ℝ) {h : Ed(d) → ℝ} {v : Ed(d)}
    (h_omega_B : ∀ vStar, Integrable (B (v - vStar)) (sphereSurfaceMeasure d))
    (h_omega_1 : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω *
      globalMaxwellian ρ u T (elasticPostVel v vStar ω) *
      (globalMaxwellian ρ u T (elasticPostVelStar v vStar ω) *
        h (elasticPostVelStar v vStar ω))) (sphereSurfaceMeasure d))
    (h_omega_2 : ∀ vStar, Integrable (fun ω ↦ B (v - vStar) ω *
      (globalMaxwellian ρ u T (elasticPostVel v vStar ω) * h (elasticPostVel v vStar ω)) *
      globalMaxwellian ρ u T (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d))
    (h_v_M : Integrable (fun vStar ↦
      boltzmannAngularIntegral B (v - vStar) * globalMaxwellian ρ u T vStar) volume)
    (h_v_Mh : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) *
      (globalMaxwellian ρ u T vStar * h vStar)) volume)
    (h_v_G1 : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω *
      globalMaxwellian ρ u T (elasticPostVel v vStar ω) *
      (globalMaxwellian ρ u T (elasticPostVelStar v vStar ω) *
        h (elasticPostVelStar v vStar ω)) ∂sphereSurfaceMeasure d) volume)
    (h_v_G2 : Integrable (fun vStar ↦ ∫ ω, B (v - vStar) ω *
      (globalMaxwellian ρ u T (elasticPostVel v vStar ω) * h (elasticPostVel v vStar ω)) *
      globalMaxwellian ρ u T (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) volume) :
    let M := globalMaxwellian ρ u T
    M v * linearizedBoltzmannOp B M h v =
      -(boltzmannBilinearOp B M (fun w ↦ M w * h w) v +
        boltzmannBilinearOp B (fun w ↦ M w * h w) M v) := by
  intro M; rw [linearizedBoltzmannOp_def, ← integral_const_mul]
  have hslice : ∀ vStar : Ed(d),
      M v * (∫ ω, B (v - vStar) ω * M vStar * collisionDelta h v vStar ω
          ∂sphereSurfaceMeasure d) =
        ((M v * h v) * (boltzmannAngularIntegral B (v - vStar) * M vStar) +
          M v * (boltzmannAngularIntegral B (v - vStar) * (M vStar * h vStar))) -
          ((∫ ω, B (v - vStar) ω * M (elasticPostVel v vStar ω) *
              (M (elasticPostVelStar v vStar ω) * h (elasticPostVelStar v vStar ω))
              ∂sphereSurfaceMeasure d) +
            (∫ ω, B (v - vStar) ω * (M (elasticPostVel v vStar ω) * h (elasticPostVel v vStar ω)) *
              M (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d)) := fun vStar ↦ by
    rw [← integral_const_mul]
    have hae : (fun ω ↦ M v * (B (v - vStar) ω * M vStar * collisionDelta h v vStar ω))
        =ᵐ[sphereSurfaceMeasure d]
        fun ω ↦ (B (v - vStar) ω * (M v * M vStar * (h v + h vStar))) -
          (B (v - vStar) ω * M (elasticPostVel v vStar ω) *
              (M (elasticPostVelStar v vStar ω) * h (elasticPostVelStar v vStar ω)) +
            B (v - vStar) ω * (M (elasticPostVel v vStar ω) * h (elasticPostVel v vStar ω)) *
              M (elasticPostVelStar v vStar ω)) := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
      rw [collisionDelta_def]
      linear_combination B (v - vStar) ω * (h (elasticPostVel v vStar ω) +
        h (elasticPostVelStar v vStar ω)) * globalMaxwellian_mul_elasticPostVel ρ u T v vStar hω
    have hi_l : Integrable (fun ω ↦ B (v - vStar) ω * (M v * M vStar * (h v + h vStar)))
        (sphereSurfaceMeasure d) := (h_omega_B vStar).mul_const _
    have hi_r : Integrable (fun ω ↦
        B (v - vStar) ω * M (elasticPostVel v vStar ω) *
            (M (elasticPostVelStar v vStar ω) * h (elasticPostVelStar v vStar ω)) +
          B (v - vStar) ω * (M (elasticPostVel v vStar ω) * h (elasticPostVel v vStar ω)) *
            M (elasticPostVelStar v vStar ω)) (sphereSurfaceMeasure d) :=
      (h_omega_1 vStar).add (h_omega_2 vStar)
    rw [integral_congr_ae hae, integral_sub hi_l hi_r,
      integral_add (h_omega_1 vStar) (h_omega_2 vStar), integral_mul_const,
      ← boltzmannAngularIntegral_apply]; ring
  simp_rw [hslice]
  have hv_l1 := h_v_M.const_mul (M v * h v)
  have hv_l2 := h_v_Mh.const_mul (M v)
  have hv_l : Integrable (fun a ↦ (M v * h v) * (boltzmannAngularIntegral B (v - a) * M a) +
      M v * (boltzmannAngularIntegral B (v - a) * (M a * h a))) volume := hv_l1.add hv_l2
  have hv_r : Integrable (fun a ↦
      (∫ ω, B (v - a) ω * M (elasticPostVel v a ω) *
          (M (elasticPostVelStar v a ω) * h (elasticPostVelStar v a ω)) ∂sphereSurfaceMeasure d) +
        (∫ ω, B (v - a) ω * (M (elasticPostVel v a ω) * h (elasticPostVel v a ω)) *
          M (elasticPostVelStar v a ω) ∂sphereSurfaceMeasure d)) volume := h_v_G1.add h_v_G2
  rw [integral_sub hv_l hv_r, integral_add hv_l1 hv_l2, integral_add h_v_G1 h_v_G2,
    integral_const_mul, integral_const_mul]
  simp only [boltzmannBilinearOp_def, boltzmannBilinearGainOp_def, boltzmannBilinearLossOp_def]
  ring

/-- Symmetric Dirichlet quadratic form of the linearized Boltzmann operator in $L^2(M\,dv)$:
$\mathcal{E}_{B, M}(h_1, h_2) = \frac{1}{4}\iint_{\mathbb{R}^{2d}}\int_{\mathbb{S}^{d-1}}
B(v - v_*, \omega) M(v) M(v_*)\,\Delta_{\mathrm{coll}} h_1\,\Delta_{\mathrm{coll}} h_2\,
d\omega\,dv_*\,dv$. -/
def linearizedBoltzmannDirichlet {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M h₁ h₂ : Ed(d) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ q : (Ed(d) × Ed(d)) × Ed(d),
    B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
      collisionDelta h₁ q.1.1 q.1.2 q.2 * collisionDelta h₂ q.1.1 q.1.2 q.2
    ∂((volume.prod volume).prod (sphereSurfaceMeasure d))

lemma linearizedBoltzmannDirichlet_def {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M h₁ h₂ : Ed(d) → ℝ) :
    linearizedBoltzmannDirichlet B M h₁ h₂ =
      (1 / 4 : ℝ) * ∫ q : (Ed(d) × Ed(d)) × Ed(d),
        B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
          collisionDelta h₁ q.1.1 q.1.2 q.2 * collisionDelta h₂ q.1.1 q.1.2 q.2
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := rfl

/-- Symmetry $\mathcal{E}_{B, M}(h_1, h_2) = \mathcal{E}_{B, M}(h_2, h_1)$. -/
theorem linearizedBoltzmannDirichlet_comm {d : ℕ} (B : Ed(d) → Ed(d) → ℝ)
    (M h₁ h₂ : Ed(d) → ℝ) :
    linearizedBoltzmannDirichlet B M h₁ h₂ = linearizedBoltzmannDirichlet B M h₂ h₁ := by
  simp only [linearizedBoltzmannDirichlet_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Nonnegativity $\mathcal{E}_{B, M}(h, h) \ge 0$ for nonnegative kernel $B \ge 0$ and weight
$M \ge 0$. -/
theorem linearizedBoltzmannDirichlet_self_nonneg {d : ℕ} {B : Ed(d) → Ed(d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) {M : Ed(d) → ℝ} (hM : ∀ v, 0 ≤ M v) (h : Ed(d) → ℝ) :
    0 ≤ linearizedBoltzmannDirichlet B M h h := by
  rw [linearizedBoltzmannDirichlet_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun q ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hBM : 0 ≤ B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 :=
    mul_nonneg (mul_nonneg (hB _ _) (hM _)) (hM _)
  nlinarith [sq_nonneg (collisionDelta h q.1.1 q.1.2 q.2)]

/-- Vanishing of `linearizedBoltzmannDirichlet` whenever the first argument is an almost-everywhere
collision invariant. -/
theorem linearizedBoltzmannDirichlet_eq_zero_of_isAeCollisionInvariant {d : ℕ}
    (B : Ed(d) → Ed(d) → ℝ) (M : Ed(d) → ℝ) {φ : Ed(d) → ℝ}
    (hφ : PaperLib.Analysis.PDE.IsAeCollisionInvariant φ) (h : Ed(d) → ℝ) :
    linearizedBoltzmannDirichlet B M φ h = 0 := by
  rw [linearizedBoltzmannDirichlet_def]
  suffices hint : (∫ q : (Ed(d) × Ed(d)) × Ed(d),
      B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
        collisionDelta φ q.1.1 q.1.2 q.2 * collisionDelta h q.1.1 q.1.2 q.2
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = 0 by rw [hint, mul_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [PaperLib.Analysis.PDE.isAeCollisionInvariant_iff.mp hφ] with q hq
  have hd : collisionDelta φ q.1.1 q.1.2 q.2 = 0 := by rw [collisionDelta_def]; linarith
  rw [hd]; ring

/-- **Cauchy–Schwarz inequality** for `linearizedBoltzmannDirichlet`:
$\mathcal{E}_{B, M}(h_1, h_2)^2 \le \mathcal{E}_{B, M}(h_1, h_1)\,\mathcal{E}_{B, M}(h_2, h_2)$. -/
theorem sq_linearizedBoltzmannDirichlet_le {d : ℕ} {B : Ed(d) → Ed(d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) {M : Ed(d) → ℝ} (hM : ∀ v, 0 ≤ M v) {h₁ h₂ : Ed(d) → ℝ}
    (hint₁ : Integrable (fun q : (Ed(d) × Ed(d)) × Ed(d) ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 *
      M q.1.2 * (collisionDelta h₁ q.1.1 q.1.2 q.2) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hint₂ : Integrable (fun q : (Ed(d) × Ed(d)) × Ed(d) ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 *
      M q.1.2 * (collisionDelta h₂ q.1.1 q.1.2 q.2) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hint₁₂ : Integrable (fun q : (Ed(d) × Ed(d)) × Ed(d) ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 *
      M q.1.2 * collisionDelta h₁ q.1.1 q.1.2 q.2 * collisionDelta h₂ q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (linearizedBoltzmannDirichlet B M h₁ h₂) ^ 2 ≤
      linearizedBoltzmannDirichlet B M h₁ h₁ * linearizedBoltzmannDirichlet B M h₂ h₂ := by
  let μ : Measure ((Ed(d) × Ed(d)) × Ed(d)) :=
    ((volume : Measure Ed(d)).prod (volume : Measure Ed(d))).prod (sphereSurfaceMeasure d)
  let w : (Ed(d) × Ed(d)) × Ed(d) → ℝ := fun q ↦
    Real.sqrt (B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2)
  have hw_sq : ∀ q, (w q) ^ 2 = B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 := fun q ↦
    Real.sq_sqrt (mul_nonneg (mul_nonneg (hB _ _) (hM _)) (hM _))
  let a : (Ed(d) × Ed(d)) × Ed(d) → ℝ := fun q ↦ w q * collisionDelta h₁ q.1.1 q.1.2 q.2
  let b : (Ed(d) × Ed(d)) × Ed(d) → ℝ := fun q ↦ w q * collisionDelta h₂ q.1.1 q.1.2 q.2
  have ha_sq : (fun q ↦ (a q) ^ 2) = fun q ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
      collisionDelta h₁ q.1.1 q.1.2 q.2 * collisionDelta h₁ q.1.1 q.1.2 q.2 := by
    ext q; dsimp only [a]; rw [mul_pow, hw_sq]; ring
  have hb_sq : (fun q ↦ (b q) ^ 2) = fun q ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
      collisionDelta h₂ q.1.1 q.1.2 q.2 * collisionDelta h₂ q.1.1 q.1.2 q.2 := by
    ext q; dsimp only [b]; rw [mul_pow, hw_sq]; ring
  have hab : (fun q ↦ a q * b q) = fun q ↦ B (q.1.1 - q.1.2) q.2 * M q.1.1 * M q.1.2 *
      collisionDelta h₁ q.1.1 q.1.2 q.2 * collisionDelta h₂ q.1.1 q.1.2 q.2 := by
    ext q; dsimp only [a, b]
    linear_combination collisionDelta h₁ q.1.1 q.1.2 q.2 *
      collisionDelta h₂ q.1.1 q.1.2 q.2 * ((sq (w q)).symm.trans (hw_sq q))
  have hcs := MeasureTheory.sq_integral_mul_le (μ := μ) (a := a) (b := b)
    (by rw [ha_sq]; exact hint₁.congr (Eventually.of_forall fun _ ↦ by ring))
    (by rw [hb_sq]; exact hint₂.congr (Eventually.of_forall fun _ ↦ by ring))
    (by rw [hab]; exact hint₁₂)
  rw [ha_sq, hb_sq, hab] at hcs; simp only [linearizedBoltzmannDirichlet_def]
  change ((1 / 4 : ℝ) * ∫ q, _ ∂μ) ^ 2 ≤ ((1 / 4 : ℝ) * ∫ q, _ ∂μ) * ((1 / 4 : ℝ) * ∫ q, _ ∂μ)
  nlinarith [hcs]

/-- **Hilbert–Arkeryd–Cercignani Linearized Nullspace Theorem**: in dimension $d \ge 2$, for a
global Maxwellian $M = \mathcal{M}_{\rho, u, T}$ ($\rho, T > 0$), a collision kernel $B > 0$ off
$v = v_*$ on $\mathbb{S}^{d-1}$, and locally integrable $h$ with integrable Dirichlet integrand,
$\mathcal{E}_{B, M}(h, h) = 0$ iff $h(v) = a + \langle b, v\rangle + c \lVert v\rVert^2$ a.e. -/
theorem linearizedBoltzmannDirichlet_self_eq_zero_iff_ae_eq_quadratic {d : ℕ} (hd : 2 ≤ d)
    {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : Ed(d)) {B : Ed(d) → Ed(d) → ℝ}
    (hB_nn : ∀ z ω, 0 ≤ B z ω) (hB_pos : ∀ z ω, z ≠ 0 → ‖ω‖ = 1 → 0 < B z ω)
    {h : Ed(d) → ℝ} (hh_loc : LocallyIntegrable h volume)
    (hint : Integrable (fun q : (Ed(d) × Ed(d)) × Ed(d) ↦
      B (q.1.1 - q.1.2) q.2 * globalMaxwellian ρ u T q.1.1 * globalMaxwellian ρ u T q.1.2 *
        collisionDelta h q.1.1 q.1.2 q.2 * collisionDelta h q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    linearizedBoltzmannDirichlet B (globalMaxwellian ρ u T) h h = 0 ↔
      ∃ (a : ℝ) (b : Ed(d)) (c : ℝ), h =ᵐ[volume] fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 := by
  rw [← PaperLib.Analysis.PDE.isAeCollisionInvariant_iff_ae_eq_quadratic hd hh_loc]
  constructor
  · intro hzero
    let μ : Measure ((Ed(d) × Ed(d)) × Ed(d)) :=
      ((volume : Measure Ed(d)).prod (volume : Measure Ed(d))).prod (sphereSurfaceMeasure d)
    rw [linearizedBoltzmannDirichlet_def, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0),
      integral_eq_zero_iff_of_nonneg (fun q ↦ by
        dsimp only [Pi.zero_apply]
        have hBM : 0 ≤ B (q.1.1 - q.1.2) q.2 * globalMaxwellian ρ u T q.1.1 *
            globalMaxwellian ρ u T q.1.2 :=
          mul_nonneg (mul_nonneg (hB_nn _ _) (globalMaxwellian_pos hρ hT u q.1.1).le)
            (globalMaxwellian_pos hρ hT u q.1.2).le
        nlinarith [sq_nonneg (collisionDelta h q.1.1 q.1.2 q.2)]) hint] at hzero
    have h_sphere : ∀ᵐ q : (Ed(d) × Ed(d)) × Ed(d) ∂μ, ‖q.2‖ = 1 := by
      rw [ae_iff, show {q : (Ed(d) × Ed(d)) × Ed(d) | ¬‖q.2‖ = 1} =
          univ ×ˢ {ω : Ed(d) | ‖ω‖ ≠ 1} by ext q; simp,
        Measure.prod_prod,
        show sphereSurfaceMeasure d {ω : Ed(d) | ‖ω‖ ≠ 1} = 0 from
          ae_iff.mp (ae_norm_eq_one_sphereSurfaceMeasure (d := d)), mul_zero]
    rw [PaperLib.Analysis.PDE.isAeCollisionInvariant_iff]
    filter_upwards [hzero, h_sphere] with q hq hω
    by_cases hdiag : q.1.1 = q.1.2
    · simp [hdiag, elasticPostVel_apply, elasticPostVelStar_apply]
    · have hpos : 0 < B (q.1.1 - q.1.2) q.2 * globalMaxwellian ρ u T q.1.1 *
          globalMaxwellian ρ u T q.1.2 :=
        mul_pos (mul_pos (hB_pos _ _ (sub_ne_zero.mpr hdiag) hω)
          (globalMaxwellian_pos hρ hT u q.1.1)) (globalMaxwellian_pos hρ hT u q.1.2)
      dsimp only [Pi.zero_apply] at hq
      have hcd : collisionDelta h q.1.1 q.1.2 q.2 = 0 := by
        rcases mul_eq_zero.mp hq with hq1 | hcd
        · rcases mul_eq_zero.mp hq1 with hq0 | hcd
          · exact absurd hq0 hpos.ne'
          · exact hcd
        · exact hcd
      rw [collisionDelta_def] at hcd; linarith
  · exact fun hae ↦ linearizedBoltzmannDirichlet_eq_zero_of_isAeCollisionInvariant B _ hae h

/-- Microscopic orthogonality condition in $L^2(M\,dv)$: vanishing $M$-weighted mass, momentum,
and kinetic energy moments. -/
def IsMicroscopicPerturbation {d : ℕ} (M h : Ed(d) → ℝ) : Prop :=
  (∫ v, M v * h v = 0) ∧ (∀ i : Fin d, ∫ v, v i * (M v * h v) = 0) ∧
    (∫ v, ‖v‖ ^ 2 * (M v * h v) = 0)

@[simp, grind =]
lemma isMicroscopicPerturbation_iff {d : ℕ} {M h : Ed(d) → ℝ} :
    IsMicroscopicPerturbation M h ↔
      (∫ v, M v * h v = 0) ∧ (∀ i : Fin d, ∫ v, v i * (M v * h v) = 0) ∧
        (∫ v, ‖v‖ ^ 2 * (M v * h v) = 0) := Iff.rfl

lemma isMicroscopicPerturbation_zero {d : ℕ} (M : Ed(d) → ℝ) :
    IsMicroscopicPerturbation M 0 := by simp [IsMicroscopicPerturbation]

/-- Spectral-gap coercivity of `linearizedBoltzmannDirichlet` with constant $\kappa > 0$ on
square-integrable microscopic perturbations in $L^2(M\,dv)$. -/
def HasLinearizedSpectralGap {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) (M : Ed(d) → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ h : Ed(d) → ℝ, Integrable (fun v ↦ M v * (h v) ^ 2) volume →
    IsMicroscopicPerturbation M h →
      κ * (∫ v, M v * (h v) ^ 2) ≤ linearizedBoltzmannDirichlet B M h h

@[simp, grind =]
lemma hasLinearizedSpectralGap_iff {d : ℕ} {B : Ed(d) → Ed(d) → ℝ} {M : Ed(d) → ℝ} {κ : ℝ} :
    HasLinearizedSpectralGap B M κ ↔
      0 < κ ∧ ∀ h : Ed(d) → ℝ, Integrable (fun v ↦ M v * (h v) ^ 2) volume →
        IsMicroscopicPerturbation M h →
          κ * (∫ v, M v * (h v) ^ 2) ≤ linearizedBoltzmannDirichlet B M h h := Iff.rfl

/-- **Sharpness of microscopic orthogonality**: for any equilibrium $M$ with strictly positive
mass $\int M > 0$, the hydrodynamic mode $h \equiv 1$ violates spectral-gap coercivity
$\kappa \int M h^2 \le \mathcal{E}_{B, M}(h, h)$ for every $\kappa > 0$. -/
theorem not_spectralGap_coercive_on_const_one {d : ℕ} (B : Ed(d) → Ed(d) → ℝ) {M : Ed(d) → ℝ}
    (hM_pos : 0 < ∫ v, M v) {κ : ℝ} (hκ : 0 < κ) :
    ¬ (κ * (∫ v, M v * (1 : ℝ) ^ 2) ≤
        linearizedBoltzmannDirichlet B M (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hdir : linearizedBoltzmannDirichlet B M (fun _ ↦ 1) (fun _ ↦ 1) = 0 :=
    linearizedBoltzmannDirichlet_eq_zero_of_isAeCollisionInvariant B M
      (PaperLib.Analysis.PDE.isCollisionInvariant_const 1).isAeCollisionInvariant _
  rw [hdir, not_le]; simpa using mul_pos hκ hM_pos

/-- **Exponential $L^2(M\,dv)$ relaxation under a linearized spectral gap**: if $E(t) = \int M(v)
h(t, v)^2\,dv$ is differentiable on $[0, \infty)$ with $E'(t) \le -2\,\mathcal{E}_{B, M}(h_t, h_t)$
and each $h_t$ lies in the microscopic complement, then $E(t) \le e^{-2\kappa t} E(0)$ for all
$t \ge 0$. -/
theorem spectralGap_exponential_decay {d : ℕ} {B : Ed(d) → Ed(d) → ℝ} {M : Ed(d) → ℝ}
    {κ : ℝ} (hgap : HasLinearizedSpectralGap B M κ) {h : ℝ → Ed(d) → ℝ} {E E' : ℝ → ℝ}
    (hE_eq : ∀ t ≥ (0 : ℝ), E t = ∫ v, M v * (h t v) ^ 2)
    (h_int : ∀ t ≥ (0 : ℝ), Integrable (fun v ↦ M v * (h t v) ^ 2) volume)
    (h_micro : ∀ t ≥ (0 : ℝ), IsMicroscopicPerturbation M (h t))
    (hE_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt E (E' t) (Ici 0) t)
    (hE_diss : ∀ t ≥ (0 : ℝ), E' t ≤ -2 * linearizedBoltzmannDirichlet B M (h t) (h t))
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ Real.exp (-2 * κ * t) * E 0 := by
  let G : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * E s
  have hG_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt G (Real.exp (2 * κ * s) * (2 * κ * E s + E' s)) (Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * κ * r))
        (Real.exp (2 * κ * s) * (2 * κ * 1)) (Ici 0) s :=
      (((hasDerivAt_id s).const_mul (2 * κ)).exp).hasDerivWithinAt
    convert hexp.mul (hE_deriv s hs) using 1; ring
  have hG_nonpos : ∀ s ∈ Ici (0 : ℝ), Real.exp (2 * κ * s) * (2 * κ * E s + E' s) ≤ 0 :=
    fun s hs ↦ by
      have hcoerc := hgap.2 (h s) (h_int s hs) (h_micro s hs)
      have hd := hE_diss s hs
      rw [← hE_eq s hs] at hcoerc
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti : AntitoneOn G (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hG_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hG_nonpos s (interior_subset hs))
  have hle : G t ≤ G 0 := hanti self_mem_Ici ht ht
  dsimp only [G] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  calc E t = Real.exp (-2 * κ * t) * (Real.exp (2 * κ * t) * E t) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-2 * κ * t) * E 0 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Villani twisted hypocoercive $H^1$ Lyapunov functional
$\mathcal{H}_\varepsilon(a, b, c) = a^2 + b^2 + c^2 + 2\varepsilon\,b\,c$ for norm amplitudes
$a = \lVert h\rVert$, $b = \lVert \nabla_x h\rVert$, $c = \lVert \nabla_v h\rVert$ and coupling
parameter $\varepsilon \in (-1, 1)$. -/
def hypocoerciveTwistedLyapunov (ε a b c : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 + 2 * ε * b * c

lemma hypocoerciveTwistedLyapunov_def (ε a b c : ℝ) :
    hypocoerciveTwistedLyapunov ε a b c = a ^ 2 + b ^ 2 + c ^ 2 + 2 * ε * b * c := rfl

/-- Coercive norm equivalence $0 < 1 - \lvert\varepsilon\rvert$ and
$(1 - \lvert\varepsilon\rvert)(a^2 + b^2 + c^2) \le \mathcal{H}_\varepsilon(a, b, c) \le
(1 + \lvert\varepsilon\rvert)(a^2 + b^2 + c^2)$ for every $\lvert\varepsilon\rvert < 1$. -/
theorem hypocoerciveTwistedLyapunov_equiv {ε : ℝ} (hε : |ε| < 1) (a b c : ℝ) :
    0 < 1 - |ε| ∧
      (1 - |ε|) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ hypocoerciveTwistedLyapunov ε a b c ∧
      hypocoerciveTwistedLyapunov ε a b c ≤ (1 + |ε|) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [hypocoerciveTwistedLyapunov_def]
  have h1 : -|ε| * (b ^ 2 + c ^ 2) ≤ 2 * ε * b * c := by
    rcases le_total 0 (b * c) with hbc | hbc
    · nlinarith [neg_abs_le ε, sq_nonneg (b - c), abs_nonneg ε]
    · nlinarith [le_abs_self ε, sq_nonneg (b + c), abs_nonneg ε]
  have h2 : 2 * ε * b * c ≤ |ε| * (b ^ 2 + c ^ 2) := by
    rcases le_total 0 (b * c) with hbc | hbc
    · nlinarith [le_abs_self ε, sq_nonneg (b - c), abs_nonneg ε]
    · nlinarith [neg_abs_le ε, sq_nonneg (b + c), abs_nonneg ε]
  exact ⟨sub_pos.mpr hε, by nlinarith [sq_nonneg a, abs_nonneg ε],
    by nlinarith [sq_nonneg a, abs_nonneg ε]⟩

end LinearizedBoltzmann

/-! ### 3. Grazing-Limit Anisotropic Landau Collision Matrix, Operator, and $H$-Theorem -/

section AnisotropicLandau

/-- Anisotropic Landau collision projection matrix
$\Pi_\gamma(z) = \lVert z\rVert^{\gamma + 2} I - \lVert z\rVert^\gamma (z \otimes z)$ on
$\mathbb{R}^d$ for potential exponent $\gamma \in \mathbb{R}$ (covering hard potentials
$0 < \gamma \le 1$, Maxwell molecules $\gamma = 0$, soft potentials $-d < \gamma < 0$, and
3D Coulomb $\gamma = -3$), totalized by $0$ at $z = 0$. -/
def landauKernelMatrix {d : ℕ} (γ : ℝ) (z : Ed(d)) : Ed(d) →L[ℝ] Ed(d) :=
  if z = 0 then 0
  else ‖z‖ ^ (γ + 2) • ContinuousLinearMap.id ℝ Ed(d) -
    ‖z‖ ^ γ • (innerSL ℝ z).smulRight z

lemma landauKernelMatrix_def {d : ℕ} (γ : ℝ) (z : Ed(d)) :
    landauKernelMatrix γ z =
      if z = 0 then 0
      else ‖z‖ ^ (γ + 2) • ContinuousLinearMap.id ℝ Ed(d) -
        ‖z‖ ^ γ • (innerSL ℝ z).smulRight z := rfl

@[simp]
lemma landauKernelMatrix_zero {d : ℕ} (γ : ℝ) :
    landauKernelMatrix γ (0 : Ed(d)) = 0 := by simp [landauKernelMatrix_def]

lemma landauKernelMatrix_apply_of_ne_zero {d : ℕ} (γ : ℝ) {z : Ed(d)} (hz : z ≠ 0) (ξ : Ed(d)) :
    landauKernelMatrix γ z ξ = ‖z‖ ^ (γ + 2) • ξ - (‖z‖ ^ γ * inner ℝ z ξ) • z := by
  simp [landauKernelMatrix_def, hz, mul_smul]

/-- Evenness $\Pi_\gamma(-z) = \Pi_\gamma(z)$ of the Landau projection matrix. -/
@[simp]
theorem landauKernelMatrix_neg {d : ℕ} (γ : ℝ) (z : Ed(d)) :
    landauKernelMatrix γ (-z) = landauKernelMatrix γ z := by
  by_cases hz : z = 0
  · simp [hz]
  · ext ξ
    rw [landauKernelMatrix_apply_of_ne_zero γ (neg_ne_zero.mpr hz),
      landauKernelMatrix_apply_of_ne_zero γ hz]
    simp [inner_neg_left, smul_neg]

/-- Symmetry $\langle \Pi_\gamma(z)\xi, \eta\rangle = \langle \xi, \Pi_\gamma(z)\eta\rangle$ for
all $\gamma \in \mathbb{R}$ and $z, \xi, \eta \in \mathbb{R}^d$. -/
theorem inner_landauKernelMatrix_symm {d : ℕ} (γ : ℝ) (z ξ η : Ed(d)) :
    inner ℝ (landauKernelMatrix γ z ξ) η = inner ℝ ξ (landauKernelMatrix γ z η) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [landauKernelMatrix_apply_of_ne_zero γ hz, landauKernelMatrix_apply_of_ne_zero γ hz,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm ξ z]; ring

/-- **Cauchy–Schwarz deficiency identity**: for $z \neq 0$,
$\langle \Pi_\gamma(z)\xi, \xi\rangle = \lVert z\rVert^\gamma (\lVert z\rVert^2 \lVert \xi\rVert^2
- \langle z, \xi\rangle^2)$. -/
theorem inner_landauKernelMatrix_self {d : ℕ} (γ : ℝ) {z : Ed(d)} (hz : z ≠ 0) (ξ : Ed(d)) :
    inner ℝ (landauKernelMatrix γ z ξ) ξ =
      ‖z‖ ^ γ * (‖z‖ ^ 2 * ‖ξ‖ ^ 2 - (inner ℝ z ξ) ^ 2) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [landauKernelMatrix_apply_of_ne_zero γ hz, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, Real.rpow_add hpos, Real.rpow_two]; ring

/-- Positive semidefiniteness $\langle \Pi_\gamma(z)\xi, \xi\rangle \ge 0$ for all
$\gamma \in \mathbb{R}$ and $z, \xi \in \mathbb{R}^d$. -/
theorem inner_landauKernelMatrix_self_nonneg {d : ℕ} (γ : ℝ) (z ξ : Ed(d)) :
    0 ≤ inner ℝ (landauKernelMatrix γ z ξ) ξ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [inner_landauKernelMatrix_self γ hz]
    have hsq : (inner ℝ z ξ) ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ) (sub_nonneg.mpr hsq)

/-- Nullspace along the relative velocity vector: $\Pi_\gamma(z) z = 0$. -/
@[simp]
theorem landauKernelMatrix_self {d : ℕ} (γ : ℝ) (z : Ed(d)) :
    landauKernelMatrix γ z z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [landauKernelMatrix_apply_of_ne_zero γ hz, real_inner_self_eq_norm_sq,
      ← Real.rpow_two, ← Real.rpow_add hpos, sub_self]

/-- Action of $\Pi_\gamma(z)$ on vectors $\xi \perp z$: for $z \neq 0$ and
$\langle z, \xi\rangle = 0$, $\Pi_\gamma(z)\xi = \lVert z\rVert^{\gamma + 2} \xi$. -/
theorem landauKernelMatrix_of_inner_eq_zero {d : ℕ} (γ : ℝ) {z ξ : Ed(d)} (hz : z ≠ 0)
    (hperp : inner ℝ z ξ = 0) :
    landauKernelMatrix γ z ξ = ‖z‖ ^ (γ + 2) • ξ := by
  rw [landauKernelMatrix_apply_of_ne_zero γ hz, hperp, mul_zero, zero_smul, sub_zero]

/-- **Trace identity** $\mathrm{tr}\,\Pi_\gamma(z) = (d - 1)\lVert z\rVert^{\gamma + 2}$ for
$z \neq 0$ (and $0$ at $z = 0$). -/
theorem trace_landauKernelMatrix {d : ℕ} (γ : ℝ) (z : Ed(d)) :
    LinearMap.trace ℝ Ed(d) (landauKernelMatrix γ z).toLinearMap =
      if z = 0 then 0 else ((d : ℝ) - 1) * ‖z‖ ^ (γ + 2) := by
  split_ifs with hz
  · simp [hz]
  · let b := stdOrthonormalBasis ℝ Ed(d)
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    have hdiag : ∀ i,
        (LinearMap.toMatrix b.toBasis b.toBasis (landauKernelMatrix γ z).toLinearMap).diag i =
          ‖z‖ ^ (γ + 2) - ‖z‖ ^ γ * (inner ℝ z (b i)) ^ 2 := fun i ↦ by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      change inner ℝ (b i) (landauKernelMatrix γ z (b i)) = _
      rw [landauKernelMatrix_apply_of_ne_zero γ hz, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, b.inner_eq_one i, mul_one, real_inner_comm (b i) z]; ring
    simp_rw [hdiag]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hparseval : (∑ i, (inner ℝ z (b i)) ^ 2) = ‖z‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right z
    have hfin : Module.finrank ℝ Ed(d) = d := finrank_euclideanSpace_fin
    rw [hparseval, hfin, ← Real.rpow_two, ← Real.rpow_add hpos]; ring

/-- **Grazing-limit differential collision invariant property**: for every quadratic collision
invariant $\varphi(v) = a + \langle b, v\rangle + c\lVert v\rVert^2$, the gradient difference
$\nabla\varphi(v) - \nabla\varphi(v_*) = 2c(v - v_*)$ lies in $\ker \Pi_\gamma(v - v_*)$. -/
theorem landauKernelMatrix_grad_quadratic_sub_eq_zero {d : ℕ} (γ a c : ℝ) (b v vStar : Ed(d)) :
    let φ : Ed(d) → ℝ := fun w ↦ a + inner ℝ b w + c * ‖w‖ ^ 2
    landauKernelMatrix γ (v - vStar) (gradient φ v - gradient φ vStar) = 0 := by
  intro φ
  have hgrad : ∀ w : Ed(d), gradient φ w = b + (2 * c) • w := fun w ↦ by
    have h1 : HasFDerivAt (fun x : Ed(d) ↦ a + inner ℝ b x) (innerSL ℝ b) w :=
      ((innerSL ℝ b).hasFDerivAt).const_add a
    have h2 : HasFDerivAt (fun x : Ed(d) ↦ c * ‖x‖ ^ 2) (c • (2 : ℕ) • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul c
    have hsum : HasGradientAt φ (b + (2 * c) • w) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (h1.add h2).congr_fderiv ?_
      ext ξ
      simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
        smul_eq_mul, toDual_apply_apply, inner_add_left, real_inner_smul_left]
      ring
    exact hsum.gradient
  rw [hgrad v, hgrad vStar,
    show (b + (2 * c) • v) - (b + (2 * c) • vStar) = (2 * c) • (v - vStar) by module,
    map_smul, landauKernelMatrix_self, smul_zero]

/-- Anisotropic Landau diffusion tensor
$A_\gamma[f](v) = \int_{\mathbb{R}^d} f(v_*)\,\Pi_\gamma(v - v_*)\,dv_*$. -/
def landauDiffusionMatrix {d : ℕ} (γ : ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) : Ed(d) →L[ℝ] Ed(d) :=
  ∫ vStar, f vStar • landauKernelMatrix γ (v - vStar)

lemma landauDiffusionMatrix_def {d : ℕ} (γ : ℝ) (f : Ed(d) → ℝ) (v : Ed(d)) :
    landauDiffusionMatrix γ f v = ∫ vStar, f vStar • landauKernelMatrix γ (v - vStar) := rfl

@[simp]
lemma landauDiffusionMatrix_zero {d : ℕ} (γ : ℝ) (v : Ed(d)) :
    landauDiffusionMatrix γ 0 v = 0 := by simp [landauDiffusionMatrix_def]

/-- Positive semidefiniteness $\langle A_\gamma[f](v)\xi, \xi\rangle \ge 0$ for any nonnegative
profile $f \ge 0$ with Bochner-integrable diffusion matrix integrand at $v$. -/
theorem inner_landauDiffusionMatrix_self_nonneg {d : ℕ} (γ : ℝ) {f : Ed(d) → ℝ}
    (hf_nn : ∀ w, 0 ≤ f w) {v : Ed(d)}
    (hint : Integrable (fun vStar ↦ f vStar • landauKernelMatrix γ (v - vStar)) volume)
    (ξ : Ed(d)) :
    0 ≤ inner ℝ (landauDiffusionMatrix γ f v ξ) ξ := by
  let L : (Ed(d) →L[ℝ] Ed(d)) →L[ℝ] ℝ :=
    (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ Ed(d) ξ)
  have hcomm : L (landauDiffusionMatrix γ f v) =
      ∫ vStar, L (f vStar • landauKernelMatrix γ (v - vStar)) :=
    (L.integral_comp_comm hint).symm
  rw [real_inner_comm, show inner ℝ ξ (landauDiffusionMatrix γ f v ξ) =
    L (landauDiffusionMatrix γ f v) from rfl, hcomm]
  refine integral_nonneg fun vStar ↦ ?_
  change 0 ≤ inner ℝ ξ (f vStar • landauKernelMatrix γ (v - vStar) ξ)
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_nonneg (hf_nn vStar) (inner_landauKernelMatrix_self_nonneg γ (v - vStar) ξ)

/-- Bilinear Landau collisional flux
$J_\gamma(f, g)(v) = \int_{\mathbb{R}^d} \Pi_\gamma(v - v_*)\bigl(f(v_*)\nabla g(v) -
g(v)\nabla f(v_*)\bigr)\,dv_*$. -/
def landauCollisionFlux {d : ℕ} (γ : ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : Ed(d) :=
  ∫ vStar, landauKernelMatrix γ (v - vStar) (f vStar • gradient g v - g v • gradient f vStar)

lemma landauCollisionFlux_def {d : ℕ} (γ : ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    landauCollisionFlux γ f g v =
      ∫ vStar, landauKernelMatrix γ (v - vStar)
        (f vStar • gradient g v - g v • gradient f vStar) := rfl

/-- Full anisotropic bilinear Landau collision operator
$Q_{L, \gamma}(f, g)(v) = \mathrm{div}_v J_\gamma(f, g)(v) =
\mathrm{tr}\bigl(D_v J_\gamma(f, g)(v)\bigr)$. -/
def landauCollisionOp {d : ℕ} (γ : ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) : ℝ :=
  LinearMap.trace ℝ Ed(d) (fderiv ℝ (landauCollisionFlux γ f g) v).toLinearMap

lemma landauCollisionOp_def {d : ℕ} (γ : ℝ) (f g : Ed(d) → ℝ) (v : Ed(d)) :
    landauCollisionOp γ f g v =
      LinearMap.trace ℝ Ed(d) (fderiv ℝ (landauCollisionFlux γ f g) v).toLinearMap := rfl

private lemma gradient_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : Ed(d)) (T : ℝ) (v : Ed(d)) :
    gradient (globalMaxwellian ρ u T) v = (-(T⁻¹ * globalMaxwellian ρ u T v)) • (v - u) := by
  have hsq : HasFDerivAt (fun x : Ed(d) ↦ ‖x - u‖ ^ 2) ((2 : ℕ) • innerSL ℝ (v - u)) v :=
    TauCeti.hasFDerivAt_norm_sq_sub u v
  have harg : HasFDerivAt (fun x : Ed(d) ↦ -‖x - u‖ ^ 2 / (2 * T))
      ((-T⁻¹) • innerSL ℝ (v - u)) v := by
    have h1 : HasFDerivAt (fun x : Ed(d) ↦ -(2 * T)⁻¹ * ‖x - u‖ ^ 2)
        ((-T⁻¹) • innerSL ℝ (v - u)) v := by
      refine (hsq.const_mul (-(2 * T)⁻¹)).congr_fderiv ?_
      ext ξ
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
      by_cases hT : T = 0
      · simp [hT]
      · field_simp [hT]
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hexp : HasFDerivAt (fun x : Ed(d) ↦ Real.exp (-‖x - u‖ ^ 2 / (2 * T)))
      (Real.exp (-‖v - u‖ ^ 2 / (2 * T)) • ((-T⁻¹) • innerSL ℝ (v - u))) v :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt v harg
  have hfull : HasGradientAt (globalMaxwellian ρ u T)
      ((-(T⁻¹ * globalMaxwellian ρ u T v)) • (v - u)) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hm : HasFDerivAt (globalMaxwellian ρ u T) _ v :=
      (hexp.const_mul (ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ globalMaxwellian_apply ρ u T x)
    refine hm.congr_fderiv ?_
    ext ξ
    simp only [toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply,
      smul_eq_mul, globalMaxwellian_apply]
    ring
  exact hfull.gradient

/-- Every pair of co-drifting isothermal global Maxwellians $\mathcal{M}_{\rho_1, u, T},
\mathcal{M}_{\rho_2, u, T}$ has identically zero Landau collision flux. -/
theorem landauCollisionFlux_globalMaxwellian {d : ℕ} (γ ρ₁ ρ₂ : ℝ) (u : Ed(d)) (T : ℝ)
    (v : Ed(d)) :
    landauCollisionFlux γ (globalMaxwellian ρ₁ u T) (globalMaxwellian ρ₂ u T) v = 0 := by
  rw [landauCollisionFlux_def]
  have hzero : ∀ vStar : Ed(d),
      landauKernelMatrix γ (v - vStar)
        (globalMaxwellian ρ₁ u T vStar • gradient (globalMaxwellian ρ₂ u T) v -
          globalMaxwellian ρ₂ u T v • gradient (globalMaxwellian ρ₁ u T) vStar) = 0 :=
    fun vStar ↦ by
      rw [gradient_globalMaxwellian, gradient_globalMaxwellian]
      have hvec : globalMaxwellian ρ₁ u T vStar •
            ((-(T⁻¹ * globalMaxwellian ρ₂ u T v)) • (v - u)) -
          globalMaxwellian ρ₂ u T v • ((-(T⁻¹ * globalMaxwellian ρ₁ u T vStar)) • (vStar - u)) =
          (-(T⁻¹ * globalMaxwellian ρ₁ u T vStar * globalMaxwellian ρ₂ u T v)) • (v - vStar) := by
        module
      rw [hvec, map_smul, landauKernelMatrix_self, smul_zero]
  simp_rw [hzero, integral_zero]

/-- Global Maxwellians are pointwise stationary equilibria of the full anisotropic Landau collision
operator: $Q_{L, \gamma}(\mathcal{M}_{\rho_1, u, T}, \mathcal{M}_{\rho_2, u, T})(v) = 0$. -/
theorem landauCollisionOp_globalMaxwellian {d : ℕ} (γ ρ₁ ρ₂ : ℝ) (u : Ed(d)) (T : ℝ)
    (v : Ed(d)) :
    landauCollisionOp γ (globalMaxwellian ρ₁ u T) (globalMaxwellian ρ₂ u T) v = 0 := by
  rw [landauCollisionOp_def,
    show landauCollisionFlux γ (globalMaxwellian ρ₁ u T) (globalMaxwellian ρ₂ u T) = 0 from
      funext (landauCollisionFlux_globalMaxwellian γ ρ₁ ρ₂ u T)]
  simp

/-- Anisotropic Landau entropy dissipation functional
$D_{L, \gamma}(f) = \frac{1}{2}\iint_{\mathbb{R}^{2d}} f(v) f(v_*)
\bigl\langle \Pi_\gamma(v - v_*)(f(v)^{-1}\nabla f(v) - f(v_*)^{-1}\nabla f(v_*)),
f(v)^{-1}\nabla f(v) - f(v_*)^{-1}\nabla f(v_*)\bigr\rangle\,dv_*\,dv$. -/
def landauCollisionDissipation {d : ℕ} (γ : ℝ) (f : Ed(d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : Ed(d) × Ed(d),
    f p.1 * f p.2 *
      inner ℝ (landauKernelMatrix γ (p.1 - p.2)
        ((f p.1)⁻¹ • gradient f p.1 - (f p.2)⁻¹ • gradient f p.2))
        ((f p.1)⁻¹ • gradient f p.1 - (f p.2)⁻¹ • gradient f p.2)

lemma landauCollisionDissipation_def {d : ℕ} (γ : ℝ) (f : Ed(d) → ℝ) :
    landauCollisionDissipation γ f =
      (1 / 2 : ℝ) * ∫ p : Ed(d) × Ed(d),
        f p.1 * f p.2 *
          inner ℝ (landauKernelMatrix γ (p.1 - p.2)
            ((f p.1)⁻¹ • gradient f p.1 - (f p.2)⁻¹ • gradient f p.2))
            ((f p.1)⁻¹ • gradient f p.1 - (f p.2)⁻¹ • gradient f p.2) := rfl

/-- **Landau $H$-theorem inequality**: $D_{L, \gamma}(f) \ge 0$ for every nonnegative velocity
distribution $f \ge 0$ and every potential exponent $\gamma \in \mathbb{R}$. -/
theorem landauCollisionDissipation_nonneg {d : ℕ} (γ : ℝ) {f : Ed(d) → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ landauCollisionDissipation γ f := by
  rw [landauCollisionDissipation_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun p ↦
    mul_nonneg (mul_nonneg (hf p.1) (hf p.2)) (inner_landauKernelMatrix_self_nonneg γ _ _))

/-- Vanishing of Landau entropy dissipation on every positive global Maxwellian equilibrium. -/
theorem landauCollisionDissipation_globalMaxwellian {d : ℕ} (γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Ed(d)) :
    landauCollisionDissipation γ (globalMaxwellian ρ u T) = 0 := by
  rw [landauCollisionDissipation_def]
  have hzero : ∀ p : Ed(d) × Ed(d),
      landauKernelMatrix γ (p.1 - p.2)
        ((globalMaxwellian ρ u T p.1)⁻¹ • gradient (globalMaxwellian ρ u T) p.1 -
          (globalMaxwellian ρ u T p.2)⁻¹ • gradient (globalMaxwellian ρ u T) p.2) = 0 :=
    fun p ↦ by
      have hM1 : globalMaxwellian ρ u T p.1 ≠ 0 := (globalMaxwellian_pos hρ hT u p.1).ne'
      have hM2 : globalMaxwellian ρ u T p.2 ≠ 0 := (globalMaxwellian_pos hρ hT u p.2).ne'
      rw [gradient_globalMaxwellian, gradient_globalMaxwellian, smul_smul, smul_smul]
      have hc1 : (globalMaxwellian ρ u T p.1)⁻¹ * -(T⁻¹ * globalMaxwellian ρ u T p.1) = -T⁻¹ := by
        field_simp [hM1]
      have hc2 : (globalMaxwellian ρ u T p.2)⁻¹ * -(T⁻¹ * globalMaxwellian ρ u T p.2) = -T⁻¹ := by
        field_simp [hM2]
      rw [hc1, hc2, show (-T⁻¹) • (p.1 - u) - (-T⁻¹) • (p.2 - u) = (-T⁻¹) • (p.1 - p.2) by module,
        map_smul, landauKernelMatrix_self, smul_zero]
  simp_rw [hzero, inner_zero_left, mul_zero, integral_zero, mul_zero]

end AnisotropicLandau

/-! ### 4. Relativistic Vlasov–Maxwell System, Liouville Theorem, Poynting Balance & Averaging -/

section RelativisticVlasovMaxwell

/-- Three-dimensional Euclidean phase-space vector carrier $\mathbb{R}^3$. -/
abbrev Ed3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Right-handed Euclidean cross product $u \times w$ on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross3 (u w : Ed3) : Ed3 :=
  WithLp.toLp 2 ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

lemma euclidCross3_def (u w : Ed3) :
    euclidCross3 u w =
      WithLp.toLp 2 ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] := rfl

@[simp]
lemma euclidCross3_self (u : Ed3) : euclidCross3 u u = 0 := by
  ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring

lemma inner_euclidCross3_left (u w : Ed3) : inner ℝ (euclidCross3 u w) u = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [euclidCross3_def]; ring

lemma inner_euclidCross3_right (u w : Ed3) : inner ℝ (euclidCross3 u w) w = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [euclidCross3_def]; ring

/-- **Lagrange's vector identity** $\lVert u \times w\rVert^2 + \langle u, w\rangle^2 =
\lVert u\rVert^2 \lVert w\rVert^2$ on $\mathbb{R}^3$. -/
theorem norm_sq_euclidCross3_add_inner_sq (u w : Ed3) :
    ‖euclidCross3 u w‖ ^ 2 + (inner ℝ u w) ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, star_trivial, euclidCross3_def,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem norm_euclidCross3_le (u w : Ed3) : ‖euclidCross3 u w‖ ≤ ‖u‖ * ‖w‖ := by
  have hsq : ‖euclidCross3 u w‖ ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, ← norm_sq_euclidCross3_add_inner_sq u w]
    linarith [sq_nonneg (inner ℝ u w)]
  nlinarith [norm_nonneg (euclidCross3 u w), mul_nonneg (norm_nonneg u) (norm_nonneg w)]

private def euclidCross3LeftCLM (B : Ed3) : Ed3 →L[ℝ] Ed3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ euclidCross3 u B
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring }

/-- Coordinate-free divergence $\mathrm{div}\,F(x) = \sum_{i=0}^2 \langle DF(x)(e_i), e_i\rangle$
on $\mathbb{R}^3$. -/
def euclidDiv3 (F : Ed3 → Ed3) (x : Ed3) : ℝ :=
  ∑ i : Fin 3, inner ℝ (fderiv ℝ F x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)

lemma euclidDiv3_def (F : Ed3 → Ed3) (x : Ed3) :
    euclidDiv3 F x =
      ∑ i : Fin 3,
        inner ℝ (fderiv ℝ F x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := rfl

/-- Three-dimensional curl operator $\mathrm{curl}\,F(x) = \nabla \times F(x)$ on $\mathbb{R}^3$. -/
def euclidCurl3 (F : Ed3 → Ed3) (x : Ed3) : Ed3 :=
  WithLp.toLp 2
    ![inner ℝ (fderiv ℝ F x (EuclideanSpace.single 1 1)) (EuclideanSpace.single 2 1) -
        inner ℝ (fderiv ℝ F x (EuclideanSpace.single 2 1)) (EuclideanSpace.single 1 1),
      inner ℝ (fderiv ℝ F x (EuclideanSpace.single 2 1)) (EuclideanSpace.single 0 1) -
        inner ℝ (fderiv ℝ F x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 2 1),
      inner ℝ (fderiv ℝ F x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 1 1) -
        inner ℝ (fderiv ℝ F x (EuclideanSpace.single 1 1)) (EuclideanSpace.single 0 1)]

lemma euclidCurl3_def (F : Ed3 → Ed3) (x : Ed3) :
    euclidCurl3 F x =
      WithLp.toLp 2
        ![inner ℝ (fderiv ℝ F x (EuclideanSpace.single 1 1)) (EuclideanSpace.single 2 1) -
            inner ℝ (fderiv ℝ F x (EuclideanSpace.single 2 1)) (EuclideanSpace.single 1 1),
          inner ℝ (fderiv ℝ F x (EuclideanSpace.single 2 1)) (EuclideanSpace.single 0 1) -
            inner ℝ (fderiv ℝ F x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 2 1),
          inner ℝ (fderiv ℝ F x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 1 1) -
            inner ℝ (fderiv ℝ F x (EuclideanSpace.single 1 1)) (EuclideanSpace.single 0 1)] := rfl

@[simp]
lemma euclidDiv3_zero (x : Ed3) : euclidDiv3 (0 : Ed3 → Ed3) x = 0 := by simp [euclidDiv3_def]

@[simp]
lemma euclidCurl3_zero (x : Ed3) : euclidCurl3 (0 : Ed3 → Ed3) x = 0 := by
  ext i; fin_cases i <;> simp [euclidCurl3_def]

/-- **Vector calculus identity $\mathrm{div}(\mathrm{curl}\,A) = 0$** for $C^2$ vector potentials
$A \colon \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem euclidDiv3_euclidCurl3_eq_zero {A : Ed3 → Ed3} {x : Ed3} (hA : ContDiffAt ℝ 2 A x) :
    euclidDiv3 (euclidCurl3 A) x = 0 := by
  let e : Fin 3 → Ed3 := fun i ↦ EuclideanSpace.single i 1
  have hfd : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ A x := hA.isSymmSndFDerivAt (by simp)
  let p : Fin 3 → Fin 3 → Ed3 → ℝ := fun i j y ↦ inner ℝ (fderiv ℝ A y (e i)) (e j)
  have hp_deriv : ∀ i j, HasFDerivAt (p i j)
      (((innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ Ed3 (e i))).comp
        (fderiv ℝ (fderiv ℝ A) x)) x := fun i j ↦
    (((innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ Ed3 (e i))).hasFDerivAt.comp x
      hfd.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        dsimp only [p, Function.comp_apply]; simp [real_inner_comm])
  have hcurl_fd : HasFDerivAt (euclidCurl3 A) _ x :=
    ((((hp_deriv 1 2).sub (hp_deriv 2 1)).smul_const (e 0)
      |>.add (((hp_deriv 2 0).sub (hp_deriv 0 2)).smul_const (e 1))
      |>.add (((hp_deriv 0 1).sub (hp_deriv 1 0)).smul_const (e 2))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        ext k; fin_cases k <;> simp [euclidCurl3_def, p, e])
  rw [euclidDiv3_def, hcurl_fd.fderiv, Fin.sum_univ_three]
  have hs01 := hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hs02 := hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have hs12 := hsymm.eq (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, e, EuclideanSpace.inner_single_left,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero]
  rw [hs01, hs02, hs12]; ring

/-- **Poynting divergence identity**
$\mathrm{div}(E \times B)(x) = \langle B(x), \mathrm{curl}\,E(x)\rangle -
\langle E(x), \mathrm{curl}\,B(x)\rangle$ for differentiable fields $E, B \colon \mathbb{R}^3 \to
\mathbb{R}^3$. -/
theorem euclidDiv3_cross_eq {E B : Ed3 → Ed3} {x : Ed3}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    euclidDiv3 (fun y ↦ euclidCross3 (E y) (B y)) x =
      inner ℝ (B x) (euclidCurl3 E x) - inner ℝ (E x) (euclidCurl3 B x) := by
  let e : Fin 3 → Ed3 := fun i ↦ EuclideanSpace.single i 1
  let cE : Fin 3 → Ed3 → ℝ := fun i y ↦ inner ℝ (e i) (E y)
  let cB : Fin 3 → Ed3 → ℝ := fun i y ↦ inner ℝ (e i) (B y)
  have hcE : ∀ i, HasFDerivAt (cE i) ((innerSL ℝ (e i)).comp (fderiv ℝ E x)) x := fun i ↦
    (innerSL ℝ (e i)).hasFDerivAt.comp x hE.hasFDerivAt
  have hcB : ∀ i, HasFDerivAt (cB i) ((innerSL ℝ (e i)).comp (fderiv ℝ B x)) x := fun i ↦
    (innerSL ℝ (e i)).hasFDerivAt.comp x hB.hasFDerivAt
  have hfd : HasFDerivAt (fun y ↦ euclidCross3 (E y) (B y)) _ x :=
    (((((hcE 1).mul (hcB 2)).sub ((hcE 2).mul (hcB 1))).smul_const (e 0)
      |>.add ((((hcE 2).mul (hcB 0)).sub ((hcE 0).mul (hcB 2))).smul_const (e 1))
      |>.add ((((hcE 0).mul (hcB 1)).sub ((hcE 1).mul (hcB 0))).smul_const (e 2))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        ext k; fin_cases k <;> simp [euclidCross3_def, cE, cB, e, EuclideanSpace.inner_single_left])
  rw [euclidDiv3_def, hfd.fderiv, Fin.sum_univ_three]
  rw [EuclideanSpace.inner_eq_star_dotProduct (B x), EuclideanSpace.inner_eq_star_dotProduct (E x),
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [cE, cB, euclidCurl3_def, e, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  ring

/-- Relativistic Lorentz force $F_{\mathrm{Lor}}(E, B, p) = E + \hat{v}(p) \times B$ on
$\mathbb{R}^3$, where $\hat{v}(p) = (1 + \lVert p\rVert^2)^{-1/2} p$ is
`MeasureTheory.relativisticVelocity`. -/
def relativisticLorentzForce (E B p : Ed3) : Ed3 := E + euclidCross3 (relativisticVelocity p) B

lemma relativisticLorentzForce_def (E B p : Ed3) :
    relativisticLorentzForce E B p = E + euclidCross3 (relativisticVelocity p) B := rfl

@[simp]
lemma relativisticLorentzForce_zero (p : Ed3) : relativisticLorentzForce 0 0 p = 0 := by
  ext i; fin_cases i <;> simp [relativisticLorentzForce_def, euclidCross3_def]

/-- **Magnetic workless orthogonality**: the magnetic Lorentz component $\hat{v}(p) \times B$ does
zero work along $\hat{v}(p)$, so $\langle E + \hat{v}(p) \times B, \hat{v}(p)\rangle =
\langle E, \hat{v}(p)\rangle$. -/
theorem inner_relativisticLorentzForce_relativisticVelocity (E B p : Ed3) :
    inner ℝ (relativisticLorentzForce E B p) (relativisticVelocity p) =
      inner ℝ E (relativisticVelocity p) := by
  rw [relativisticLorentzForce_def, inner_add_left, inner_euclidCross3_left, add_zero]

/-- **Momentum-space Liouville incompressibility**: for fixed $E, B \in \mathbb{R}^3$, the
relativistic Lorentz force $p \mapsto E + \hat{v}(p) \times B$ is identically divergence-free on
$\mathbb{R}^3_p$. -/
theorem euclidDiv3_relativisticLorentzForce_eq_zero (E B p : Ed3) :
    euclidDiv3 (relativisticLorentzForce E B) p = 0 := by
  have hcomp : HasFDerivAt (relativisticLorentzForce E B)
      ((euclidCross3LeftCLM B).comp
        ((1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ Ed3 -
          (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ)) • (innerSL ℝ p).smulRight p)) p := by
    have h1 := (euclidCross3LeftCLM B).hasFDerivAt.comp p (hasFDerivAt_relativisticVelocity p)
    exact (h1.const_add E).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [euclidDiv3_def, hcomp.fderiv, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  change inner ℝ (euclidCross3 _ B) (EuclideanSpace.single 0 1) +
      inner ℝ (euclidCross3 _ B) (EuclideanSpace.single 1 1) +
      inner ℝ (euclidCross3 _ B) (EuclideanSpace.single 2 1) = 0
  simp only [EuclideanSpace.inner_single_right, euclidCross3_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
    Fin.isValue]
  simp; ring

/-- Macroscopic charge density $\rho_{\mathrm{VM}}(t, x) = \int_{\mathbb{R}^3} f(t, x, p)\,dp$. -/
def vlasovMaxwellChargeDensity (f : ℝ → Ed3 → Ed3 → ℝ) (t : ℝ) (x : Ed3) : ℝ := ∫ p : Ed3, f t x p

lemma vlasovMaxwellChargeDensity_def (f : ℝ → Ed3 → Ed3 → ℝ) (t : ℝ) (x : Ed3) :
    vlasovMaxwellChargeDensity f t x = ∫ p : Ed3, f t x p := rfl

/-- Relativistic electric current $J_{\mathrm{VM}}(t, x) = \int_{\mathbb{R}^3} \hat{v}(p) f\,dp$. -/
def vlasovMaxwellCurrentDensity (f : ℝ → Ed3 → Ed3 → ℝ) (t : ℝ) (x : Ed3) : Ed3 :=
  ∫ p : Ed3, f t x p • relativisticVelocity p

lemma vlasovMaxwellCurrentDensity_def (f : ℝ → Ed3 → Ed3 → ℝ) (t : ℝ) (x : Ed3) :
    vlasovMaxwellCurrentDensity f t x = ∫ p : Ed3, f t x p • relativisticVelocity p := rfl

/-- **Subluminal current bound**: for $f(t, x, \cdot) \ge 0$ integrable,
$\lVert J_{\mathrm{VM}}(t, x)\rVert \le \rho_{\mathrm{VM}}(t, x)$. -/
theorem norm_vlasovMaxwellCurrentDensity_le {f : ℝ → Ed3 → Ed3 → ℝ} {t : ℝ} {x : Ed3}
    (hf_nn : ∀ p, 0 ≤ f t x p) (hf_int : Integrable (f t x) volume) :
    ‖vlasovMaxwellCurrentDensity f t x‖ ≤ vlasovMaxwellChargeDensity f t x := by
  rw [vlasovMaxwellCurrentDensity_def, vlasovMaxwellChargeDensity_def]
  have hrel_c : Continuous (relativisticVelocity (E := Ed3)) :=
    differentiable_relativisticVelocity.continuous
  have hle : ∀ p, ‖f t x p • relativisticVelocity p‖ ≤ f t x p := fun p ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hf_nn p)]
    exact mul_le_of_le_one_right (hf_nn p) (norm_relativisticVelocity_lt_one p).le
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hf_int hle)
  exact hf_int.mono' (hf_int.1.smul hrel_c.aestronglyMeasurable).norm
    (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle p)

/-- Relativistic Vlasov–Maxwell characteristic $(X, P)$ on $I$ anchored at $(\tau, x, p)$. -/
def IsVlasovMaxwellCharacteristicOn (E B : ℝ → Ed3 → Ed3) (I : Set ℝ) (τ : ℝ) (x p : Ed3)
    (X P : ℝ → Ed3) : Prop :=
  X τ = x ∧ P τ = p ∧ (∀ t ∈ I, HasDerivWithinAt X (relativisticVelocity (P t)) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt P (relativisticLorentzForce (E t (X t)) (B t (X t)) (P t)) I t)

@[simp, grind =]
lemma isVlasovMaxwellCharacteristicOn_iff {E B : ℝ → Ed3 → Ed3} {I : Set ℝ} {τ : ℝ}
    {x p : Ed3} {X P : ℝ → Ed3} :
    IsVlasovMaxwellCharacteristicOn E B I τ x p X P ↔
      X τ = x ∧ P τ = p ∧ (∀ t ∈ I, HasDerivWithinAt X (relativisticVelocity (P t)) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt P
          (relativisticLorentzForce (E t (X t)) (B t (X t)) (P t)) I t) := Iff.rfl

/-- Pointwise relativistic Vlasov transport operator
$\partial_t f + D_x f(\cdot)(\hat{v}(p)) + D_p f(\cdot)(E(t, x) + \hat{v}(p) \times B(t, x))$. -/
def vlasovMaxwellTransportEval (E B : ℝ → Ed3 → Ed3) (f : ℝ → Ed3 → Ed3 → ℝ) (t : ℝ)
    (x p : Ed3) : ℝ :=
  deriv (fun s ↦ f s x p) t + fderiv ℝ (fun y ↦ f t y p) x (relativisticVelocity p) +
    fderiv ℝ (fun q ↦ f t x q) p (relativisticLorentzForce (E t x) (B t x) p)

lemma vlasovMaxwellTransportEval_def (E B : ℝ → Ed3 → Ed3) (f : ℝ → Ed3 → Ed3 → ℝ)
    (t : ℝ) (x p : Ed3) :
    vlasovMaxwellTransportEval E B f t x p =
      deriv (fun s ↦ f s x p) t + fderiv ℝ (fun y ↦ f t y p) x (relativisticVelocity p) +
        fderiv ℝ (fun q ↦ f t x q) p (relativisticLorentzForce (E t x) (B t x) p) := rfl

/-- Chain rule along a relativistic Vlasov–Maxwell characteristic trajectory on $I$. -/
theorem hasDerivWithinAt_along_vlasovMaxwellCharacteristic {E B : ℝ → Ed3 → Ed3} {I : Set ℝ}
    {τ s : ℝ} {x p : Ed3} {X P : ℝ → Ed3} {f : ℝ → Ed3 → Ed3 → ℝ}
    (hchar : IsVlasovMaxwellCharacteristicOn E B I τ x p X P) (hs : s ∈ I)
    (hf : DifferentiableAt ℝ (fun q : ℝ × Ed3 × Ed3 ↦ f q.1 q.2.1 q.2.2) (s, X s, P s)) :
    HasDerivWithinAt (fun r ↦ f r (X r) (P r))
      (vlasovMaxwellTransportEval E B f s (X s) (P s)) I s := by
  obtain ⟨_, _, hdX, hdP⟩ := isVlasovMaxwellCharacteristicOn_iff.mp hchar
  have hF := hf.hasFDerivAt
  let L := fderiv ℝ (fun q : ℝ × Ed3 × Ed3 ↦ f q.1 q.2.1 q.2.2) (s, X s, P s)
  have hdt : deriv (fun r ↦ f r (X s) (P s)) s = L (1, 0, 0) := by
    have hc := HasFDerivAt.comp (f := fun r : ℝ ↦ (r, X s, P s)) s hF
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) (X s, P s) s))
    change HasFDerivAt (fun r ↦ f r (X s) (P s)) _ s at hc
    rw [hc.hasDerivAt.deriv]; simp [L]; rfl
  have hdx : ∀ w, fderiv ℝ (fun y ↦ f s y (P s)) (X s) w = L (0, w, 0) := fun w ↦ by
    have hc := HasFDerivAt.comp (f := fun y : Ed3 ↦ (s, y, P s)) (X s) hF
      ((hasFDerivAt_const (𝕜 := ℝ) s (X s)).prodMk (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (P s)))
    change HasFDerivAt (fun y ↦ f s y (P s)) _ (X s) at hc; rw [hc.fderiv]; simp [L]
  have hdp : ∀ w, fderiv ℝ (fun q ↦ f s (X s) q) (P s) w = L (0, 0, w) := fun w ↦ by
    have hc := HasFDerivAt.comp (f := fun q : Ed3 ↦ (s, X s, q)) (P s) hF
      ((hasFDerivAt_const (𝕜 := ℝ) s (P s)).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (P s)))
    change HasFDerivAt (fun q ↦ f s (X s) q) _ (P s) at hc; rw [hc.fderiv]; simp [L]
  have hcomp := (HasFDerivAt.comp_hasFDerivWithinAt (f := fun r : ℝ ↦ (r, X r, P r)) s hF
    ((hasDerivWithinAt_id s I).hasFDerivWithinAt.prodMk
      ((hdX s hs).hasFDerivWithinAt.prodMk (hdP s hs).hasFDerivWithinAt))).hasDerivWithinAt
  change HasDerivWithinAt (fun r ↦ f r (X r) (P r)) _ I s at hcomp
  refine hcomp.congr_deriv ?_
  rw [vlasovMaxwellTransportEval_def, hdt, hdx, hdp]
  change (L.comp _) 1 = L (1, 0, 0) + L (0, relativisticVelocity (P s), 0) +
    L (0, 0, relativisticLorentzForce (E s (X s)) (B s (X s)) (P s))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [show ((1 : ℝ), relativisticVelocity (P s),
        relativisticLorentzForce (E s (X s)) (B s (X s)) (P s)) =
      (1, 0, 0) + (0, relativisticVelocity (P s), 0) +
        (0, 0, relativisticLorentzForce (E s (X s)) (B s (X s)) (P s)) by ext <;> simp,
    map_add, map_add]

/-- Constancy of $f$ along relativistic Vlasov–Maxwell characteristics on a convex interval. -/
theorem eq_along_vlasovMaxwellCharacteristic {E B : ℝ → Ed3 → Ed3} {I : Set ℝ}
    (hI : Convex ℝ I) {τ s₁ s₂ : ℝ} {x p : Ed3} {X P : ℝ → Ed3} {f : ℝ → Ed3 → Ed3 → ℝ}
    (hchar : IsVlasovMaxwellCharacteristicOn E B I τ x p X P)
    (hf : ∀ s ∈ I, DifferentiableAt ℝ (fun q : ℝ × Ed3 × Ed3 ↦ f q.1 q.2.1 q.2.2) (s, X s, P s))
    (hvm : ∀ s ∈ I, vlasovMaxwellTransportEval E B f s (X s) (P s) = 0)
    (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) : f s₁ (X s₁) (P s₁) = f s₂ (X s₂) (P s₂) := by
  have hlip := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ f r (X r) (P r)) (C := 0)
    (fun s hs ↦ (hasDerivWithinAt_along_vlasovMaxwellCharacteristic hchar hs (hf s hs)).congr_deriv
      (hvm s hs)) (fun _ _ ↦ by simp) hs₂ hs₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip; exact hlip

/-- Classical $C^1$ solution $(f, E, B)$ of the relativistic Vlasov–Maxwell system on $I$. -/
def IsClassicalVlasovMaxwellOn (f : ℝ → Ed3 → Ed3 → ℝ) (E B : ℝ → Ed3 → Ed3) (I : Set ℝ) : Prop :=
  0 ∈ I ∧ Convex ℝ I ∧ (∀ t ∈ I, ∀ x p, 0 ≤ f t x p) ∧ (∀ t ∈ I, ∀ x, Integrable (f t x) volume) ∧
    (∀ t ∈ I, ∀ x p, DifferentiableAt ℝ (fun q : ℝ × Ed3 × Ed3 ↦ f q.1 q.2.1 q.2.2) (t, x, p)) ∧
    (∀ t ∈ I, ∀ x, DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (B t) x) ∧
    (∀ t ∈ I, ∀ x, DifferentiableWithinAt ℝ (fun s ↦ E s x) I t ∧
      DifferentiableWithinAt ℝ (fun s ↦ B s x) I t) ∧
    (∀ t ∈ I, ∀ x p, vlasovMaxwellTransportEval E B f t x p = 0) ∧
    (∀ t ∈ I, ∀ x, derivWithin (fun s ↦ E s x) I t - euclidCurl3 (B t) x =
      -vlasovMaxwellCurrentDensity f t x) ∧
    (∀ t ∈ I, ∀ x, derivWithin (fun s ↦ B s x) I t + euclidCurl3 (E t) x = 0) ∧
    (∀ t ∈ I, ∀ x, euclidDiv3 (E t) x = vlasovMaxwellChargeDensity f t x) ∧
    (∀ t ∈ I, ∀ x, euclidDiv3 (B t) x = 0)

@[simp, grind =]
lemma isClassicalVlasovMaxwellOn_iff {f : ℝ → Ed3 → Ed3 → ℝ} {E B : ℝ → Ed3 → Ed3} {I : Set ℝ} :
    IsClassicalVlasovMaxwellOn f E B I ↔
      0 ∈ I ∧ Convex ℝ I ∧ (∀ t ∈ I, ∀ x p, 0 ≤ f t x p) ∧
        (∀ t ∈ I, ∀ x, Integrable (f t x) volume) ∧
        (∀ t ∈ I, ∀ x p, DifferentiableAt ℝ (fun q : ℝ × Ed3 × Ed3 ↦ f q.1 q.2.1 q.2.2) (t, x, p)) ∧
        (∀ t ∈ I, ∀ x, DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (B t) x) ∧
        (∀ t ∈ I, ∀ x, DifferentiableWithinAt ℝ (fun s ↦ E s x) I t ∧
          DifferentiableWithinAt ℝ (fun s ↦ B s x) I t) ∧
        (∀ t ∈ I, ∀ x p, vlasovMaxwellTransportEval E B f t x p = 0) ∧
        (∀ t ∈ I, ∀ x, derivWithin (fun s ↦ E s x) I t - euclidCurl3 (B t) x =
          -vlasovMaxwellCurrentDensity f t x) ∧
        (∀ t ∈ I, ∀ x, derivWithin (fun s ↦ B s x) I t + euclidCurl3 (E t) x = 0) ∧
        (∀ t ∈ I, ∀ x, euclidDiv3 (E t) x = vlasovMaxwellChargeDensity f t x) ∧
        (∀ t ∈ I, ∀ x, euclidDiv3 (B t) x = 0) := Iff.rfl

/-- Magnetostatic equilibrium witness $(0, 0, B_0)$ for `IsClassicalVlasovMaxwellOn`. -/
theorem isClassicalVlasovMaxwellOn_magnetostatic (B₀ : Ed3) :
    IsClassicalVlasovMaxwellOn 0 0 (fun _ _ ↦ B₀) (Ici 0) := by
  have hB_curl : ∀ x, euclidCurl3 (fun _ : Ed3 ↦ B₀) x = 0 := fun x ↦ by
    ext i; fin_cases i <;> simp [euclidCurl3_def]
  refine ⟨self_mem_Ici, convex_Ici 0, fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ integrable_zero _ _ _,
    fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ _ ↦ ⟨differentiableAt_const 0, differentiableAt_const B₀⟩,
    fun _ _ _ ↦ ⟨differentiableWithinAt_const 0, differentiableWithinAt_const B₀⟩,
    fun _ _ _ _ ↦ by simp [vlasovMaxwellTransportEval_def],
    fun _ _ x ↦ by simp [hB_curl x, vlasovMaxwellCurrentDensity_def], fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp [vlasovMaxwellChargeDensity_def], fun _ _ _ ↦ by simp [euclidDiv3_def]⟩

/-- Non-tautology witness: $E(t, x) = x$ with $f \equiv 0$ violates Gauss's law. -/
theorem not_isClassicalVlasovMaxwellOn_linear_electric :
    ¬ IsClassicalVlasovMaxwellOn 0 (fun _ x ↦ x) 0 (Ici 0) := by
  intro h
  have hgauss := h.2.2.2.2.2.2.2.2.2.2.1 0 self_mem_Ici 0
  have hdiv : euclidDiv3 (fun x : Ed3 ↦ x) 0 = 3 := by
    rw [euclidDiv3_def, fderiv_fun_id, Fin.sum_univ_three]; simp; norm_num
  have hrho : vlasovMaxwellChargeDensity 0 0 0 = 0 := by simp [vlasovMaxwellChargeDensity_def]
  linarith

/-- Electromagnetic energy density $e_{\mathrm{EM}}(E, B) = \frac{1}{2}(\lVert E\rVert^2 +
\lVert B\rVert^2)$. -/
def emEnergyDensity (E B : Ed3) : ℝ := (1 / 2 : ℝ) * (‖E‖ ^ 2 + ‖B‖ ^ 2)

lemma emEnergyDensity_def (E B : Ed3) :
    emEnergyDensity E B = (1 / 2 : ℝ) * (‖E‖ ^ 2 + ‖B‖ ^ 2) := rfl

/-- **Local Poynting electromagnetic energy conservation law**: under Ampère–Maxwell and Faraday,
$\partial_t e_{\mathrm{EM}}(E, B) + \mathrm{div}(E \times B) = -\langle E, J\rangle$. -/
theorem hasDerivAt_emEnergyDensity_add_div_poynting {E B : ℝ → Ed3 → Ed3} {E_t B_t J : Ed3}
    {t : ℝ} {x : Ed3} (hEt : HasDerivAt (fun s ↦ E s x) E_t t)
    (hBt : HasDerivAt (fun s ↦ B s x) B_t t) (hEx : DifferentiableAt ℝ (E t) x)
    (hBx : DifferentiableAt ℝ (B t) x) (hamp : E_t - euclidCurl3 (B t) x = -J)
    (hfar : B_t + euclidCurl3 (E t) x = 0) :
    HasDerivAt (fun s ↦ emEnergyDensity (E s x) (B s x))
      (-euclidDiv3 (fun y ↦ euclidCross3 (E t y) (B t y)) x - inner ℝ (E t x) J) t := by
  have hE_sq : HasDerivAt (fun s ↦ ‖E s x‖ ^ 2) (2 * inner ℝ (E t x) E_t) t := by
    simpa [real_inner_self_eq_norm_sq, real_inner_comm E_t (E t x), two_mul] using hEt.inner ℝ hEt
  have hB_sq : HasDerivAt (fun s ↦ ‖B s x‖ ^ 2) (2 * inner ℝ (B t x) B_t) t := by
    simpa [real_inner_self_eq_norm_sq, real_inner_comm B_t (B t x), two_mul] using hBt.inner ℝ hBt
  have hsum := (hE_sq.add hB_sq).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ emEnergyDensity (E s x) (B s x)) _ t at hsum
  refine hsum.congr_deriv ?_
  have hEt_eq : E_t = euclidCurl3 (B t) x - J := eq_sub_iff_add_eq.mpr (by
    calc E_t + J = (E_t - euclidCurl3 (B t) x) + euclidCurl3 (B t) x + J := by abel
      _ = -J + euclidCurl3 (B t) x + J := by rw [hamp]
      _ = euclidCurl3 (B t) x := by abel)
  rw [euclidDiv3_cross_eq hEx hBx, hEt_eq, eq_neg_of_add_eq_zero_left hfar, inner_sub_right,
    inner_neg_right]; ring

/-- **Relativistic $L^{(d + 1) / d}$ Lions–Perthame velocity-averaging bound** on $(X, \mu_X) \times
(V, \mu_V)$ controlled by $L^\infty$ and `lorentzFactor` $\sqrt{1 + \lVert v\rVert^2}$. -/
theorem eLpNorm_velocityDensity_le_of_lorentzFactor {X V F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μX : Measure X} (μV : Measure V) [μV.IsAddHaarMeasure] {f : X × V → F}
    (hf : AEStronglyMeasurable f (μX.prod μV)) (hftop : eLpNorm f ∞ (μX.prod μV) ≠ ∞) :
    let d : ℝ := Module.finrank ℝ V
    eLpNorm (velocityDensity μV f) (ENNReal.ofReal ((d + 1) / d)) μX ≤
      ENNReal.ofReal (lionsPerthameConst d) *
        ENNReal.ofReal (μV.real (closedBall 0 1)) ^ (1 / (d + 1)) *
        eLpNorm f ∞ (μX.prod μV) ^ (1 / (d + 1)) *
        (∫⁻ z, ENNReal.ofReal (lorentzFactor z.2) * ‖f z‖ₑ ∂(μX.prod μV)) ^ (d / (d + 1)) := by
  intro d
  have hw := hasSublevelGrowth_enorm_rpow μV zero_lt_one
  rw [div_one] at hw
  refine (hw.eLpNorm_velocityDensity_le hf hftop).trans ?_
  gcongr with z
  have hnorm_le : ‖z.2‖ ≤ lorentzFactor z.2 := by
    calc ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z.2)).symm
      _ ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = lorentzFactor z.2 := (lorentzFactor_def z.2).symm
  rw [ENNReal.rpow_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- **Three-dimensional $L^{4 / 3}$ relativistic Vlasov–Maxwell density bound**: on
$\mathbb{R}^3_v$, phase-space $L^\infty$ and relativistic energy $\sqrt{1 + \lVert p\rVert^2}$
bounds control the macroscopic velocity density in $L^{4 / 3}(\mu_X)$. -/
theorem eLpNorm_velocityDensity_four_thirds_le_of_lorentzFactor {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μX : Measure X} {f : X × Ed3 → F}
    (hf : AEStronglyMeasurable f (μX.prod volume)) (hftop : eLpNorm f ∞ (μX.prod volume) ≠ ∞) :
    eLpNorm (velocityDensity volume f) (ENNReal.ofReal (4 / 3)) μX ≤
      ENNReal.ofReal (lionsPerthameConst 3) *
        ENNReal.ofReal ((volume : Measure Ed3).real (closedBall 0 1)) ^ ((1 : ℝ) / 4) *
        eLpNorm f ∞ (μX.prod volume) ^ ((1 : ℝ) / 4) *
        (∫⁻ z, ENNReal.ofReal (lorentzFactor z.2) * ‖f z‖ₑ ∂(μX.prod volume)) ^
          ((3 : ℝ) / 4) := by
  have h := eLpNorm_velocityDensity_le_of_lorentzFactor (volume : Measure Ed3) hf hftop
  dsimp only at h
  have hfin : Module.finrank ℝ Ed3 = 3 := finrank_euclideanSpace_fin
  rw [hfin] at h; norm_num at h ⊢; exact h

end RelativisticVlasovMaxwell

end KineticTransport
