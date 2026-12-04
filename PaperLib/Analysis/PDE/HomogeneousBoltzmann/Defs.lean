/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Kinematics, Moment Spaces, and Weak Formulation

Foundational carriers and predicates for the spatially homogeneous Boltzmann equation
$$\partial_t f = Q_B(f, f), \qquad f(0, \cdot) = f_0$$
on three-dimensional Euclidean velocity space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) in the
$\sigma$-representation over the unit sphere `Metric.sphere (0 : VelSpace3) 1` equipped with the
canonical surface measure `(volume : Measure VelSpace3).toSphere`.

## Main definitions

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.velPolyWeight`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.MemWeightedVelL1`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.weightedVelL1Norm`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.velKineticEnergy`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.velBoltzmannEntropy`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.HasFiniteVelEntropy`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.gaussianMaxwellian`: polynomial moment spaces
  $L^1_p(\mathbb{R}^3)$, kinetic energy, Boltzmann $H$-functional, and Gaussian Maxwellian.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaPostVel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaPostVelStar`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.relVelDir`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaFactorizedKernel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.hardSphereAngularConst`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.hardSphereKernel3D`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsCutoffHardPotentialKernel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsNonCutoffHardPotentialKernel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsUniformCoerciveKernel`: binary elastic collision
  kinematics and cutoff, non-cutoff, and uniformly coercive hard-potential kernel classes.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsBoundedC1Vel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsBoundedC1TimeVel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionKernel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionForm`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsWeakHomogBoltzmannSol`: $C^1_b$ test spaces,
  spherical weak collision pairing, and weak solution predicate.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsContWeightedVelL1`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsLInftyWeightedVelL1`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.PreservesVelKineticEnergy`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.HasNonincreasingVelEntropy`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsEnergyPreservingCutoffSol`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsEnergyPreservingHardSphereSol`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.IsConservativeNonCutoffSol`: time-dependent weighted
  spaces and guarded conservative solution classes.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Polynomial velocity weights, moment spaces, energy, and Boltzmann entropy -/

/-- Three-dimensional Euclidean velocity space $\mathbb{R}^3$. -/
abbrev VelSpace3 : Type := EuclideanSpace ℝ (Fin 3)

private lemma one_le_one_add_norm_sq_vel (v : VelSpace3) : 1 ≤ 1 + ‖v‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg ‖v‖)

private lemma one_add_norm_sq_pos_vel (v : VelSpace3) : 0 < 1 + ‖v‖ ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm_sq_vel v)

/-- Polynomial velocity weight $w_p(v) = (1 + \|v\|^2)^{p/2}$ on $\mathbb{R}^3$. -/
def velPolyWeight (p : ℝ) (v : VelSpace3) : ℝ :=
  (1 + ‖v‖ ^ 2) ^ (p / 2)

lemma velPolyWeight_def (p : ℝ) (v : VelSpace3) :
    velPolyWeight p v = (1 + ‖v‖ ^ 2) ^ (p / 2) := by rfl

lemma velPolyWeight_pos (p : ℝ) (v : VelSpace3) : 0 < velPolyWeight p v :=
  Real.rpow_pos_of_pos (one_add_norm_sq_pos_vel v) (p / 2)

lemma velPolyWeight_nonneg (p : ℝ) (v : VelSpace3) : 0 ≤ velPolyWeight p v :=
  (velPolyWeight_pos p v).le

@[simp]
lemma velPolyWeight_zero (v : VelSpace3) : velPolyWeight 0 v = 1 := by
  simp [velPolyWeight_def]

@[simp]
lemma velPolyWeight_two (v : VelSpace3) : velPolyWeight 2 v = 1 + ‖v‖ ^ 2 := by
  rw [velPolyWeight_def]
  norm_num

@[simp]
lemma velPolyWeight_at_zero (p : ℝ) : velPolyWeight p 0 = 1 := by
  simp [velPolyWeight_def]

/-- Monotonicity of polynomial velocity weights in the exponent $p \le q$. -/
theorem velPolyWeight_mono {p q : ℝ} (hpq : p ≤ q) (v : VelSpace3) :
    velPolyWeight p v ≤ velPolyWeight q v :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_sq_vel v)
    (div_le_div_of_nonneg_right hpq zero_le_two)

lemma one_le_velPolyWeight {p : ℝ} (hp : 0 ≤ p) (v : VelSpace3) : 1 ≤ velPolyWeight p v :=
  Real.one_le_rpow (one_le_one_add_norm_sq_vel v) (div_nonneg hp zero_le_two)

lemma norm_sq_le_velPolyWeight_two (v : VelSpace3) : ‖v‖ ^ 2 ≤ velPolyWeight 2 v := by
  rw [velPolyWeight_two]
  linarith

lemma continuous_velPolyWeight (p : ℝ) : Continuous (velPolyWeight p) := by
  unfold velPolyWeight
  exact Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
    (fun v ↦ Or.inl (one_add_norm_sq_pos_vel v).ne')

lemma measurable_velPolyWeight (p : ℝ) : Measurable (velPolyWeight p) :=
  (continuous_velPolyWeight p).measurable

/-- Membership in the weighted Lebesgue space $L^1_p(\mathbb{R}^3)$: integrability of
$v \mapsto f(v)(1 + \|v\|^2)^{p/2}$ on $\mathbb{R}^3$. -/
def MemWeightedVelL1 (p : ℝ) (f : VelSpace3 → ℝ) : Prop :=
  Integrable (fun v ↦ f v * velPolyWeight p v)

lemma memWeightedVelL1_iff (p : ℝ) (f : VelSpace3 → ℝ) :
    MemWeightedVelL1 p f ↔ Integrable (fun v ↦ f v * velPolyWeight p v) := Iff.rfl

@[simp]
lemma memWeightedVelL1_zero (p : ℝ) : MemWeightedVelL1 p 0 := by
  simp [memWeightedVelL1_iff]

/-- Weighted norm $\|f\|_{L^1_p} = \int_{\mathbb{R}^3} |f(v)|(1 + \|v\|^2)^{p/2}\,dv$. -/
def weightedVelL1Norm (p : ℝ) (f : VelSpace3 → ℝ) : ℝ :=
  ∫ v, |f v| * velPolyWeight p v

lemma weightedVelL1Norm_def (p : ℝ) (f : VelSpace3 → ℝ) :
    weightedVelL1Norm p f = ∫ v, |f v| * velPolyWeight p v := by rfl

@[simp]
lemma weightedVelL1Norm_zero (p : ℝ) : weightedVelL1Norm p 0 = 0 := by
  simp [weightedVelL1Norm_def]

lemma weightedVelL1Norm_nonneg (p : ℝ) (f : VelSpace3 → ℝ) : 0 ≤ weightedVelL1Norm p f :=
  integral_nonneg fun v ↦ mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg p v)

lemma MemWeightedVelL1.integrable_abs {p : ℝ} {f : VelSpace3 → ℝ} (hf : MemWeightedVelL1 p f) :
    Integrable (fun v ↦ |f v| * velPolyWeight p v) := by
  refine hf.abs.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos (velPolyWeight_pos p v)]

lemma MemWeightedVelL1.aestronglyMeasurable {p : ℝ} {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 p f) : AEStronglyMeasurable f volume := by
  have h_inv : Continuous (fun v ↦ (velPolyWeight p v)⁻¹) :=
    (continuous_velPolyWeight p).inv₀ fun v ↦ (velPolyWeight_pos p v).ne'
  refine (hf.1.mul h_inv.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  exact mul_inv_cancel_right₀ (velPolyWeight_pos p v).ne' (f v)

/-- Monotonicity $L^1_q(\mathbb{R}^3) \subseteq L^1_p(\mathbb{R}^3)$ for $p \le q$. -/
theorem MemWeightedVelL1.of_le {p q : ℝ} (hpq : p ≤ q) {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 q f) : MemWeightedVelL1 p f := by
  rw [memWeightedVelL1_iff]
  refine hf.integrable_abs.mono
    (hf.aestronglyMeasurable.mul (measurable_velPolyWeight p).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (velPolyWeight_pos p v),
    abs_of_pos (velPolyWeight_pos q v)]
  exact mul_le_mul_of_nonneg_left (velPolyWeight_mono hpq v) (abs_nonneg _)

/-- Monotonicity $\|f\|_{L^1_p} \le \|f\|_{L^1_q}$ for $p \le q$ and $f \in L^1_q(\mathbb{R}^3)$. -/
theorem weightedVelL1Norm_le_of_le {p q : ℝ} (hpq : p ≤ q) {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 q f) : weightedVelL1Norm p f ≤ weightedVelL1Norm q f := by
  refine integral_mono (hf.of_le hpq).integrable_abs hf.integrable_abs fun v ↦ ?_
  exact mul_le_mul_of_nonneg_left (velPolyWeight_mono hpq v) (abs_nonneg _)

lemma MemWeightedVelL1.integrable {p : ℝ} (hp : 0 ≤ p) {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 p f) : Integrable f := by
  simpa [memWeightedVelL1_iff] using hf.of_le hp

lemma MemWeightedVelL1.integrable_mul_norm_sq {p : ℝ} (hp : 2 ≤ p) {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 p f) : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) := by
  have hf2 := hf.of_le hp
  refine hf2.integrable_abs.mono
    ((continuous_norm.pow 2).aestronglyMeasurable.mul hf2.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg ‖v‖),
    abs_of_pos (velPolyWeight_pos 2 v), mul_comm (‖v‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_velPolyWeight_two v) (abs_nonneg _)

/-- Kinetic energy functional $E(f) = \int_{\mathbb{R}^3} \|v\|^2 f(v)\,dv$. -/
def velKineticEnergy (f : VelSpace3 → ℝ) : ℝ :=
  ∫ v, ‖v‖ ^ 2 * f v

lemma velKineticEnergy_def (f : VelSpace3 → ℝ) :
    velKineticEnergy f = ∫ v, ‖v‖ ^ 2 * f v := by rfl

@[simp]
lemma velKineticEnergy_zero : velKineticEnergy 0 = 0 := by
  simp [velKineticEnergy_def]

/-- Kinetic energy is bounded in magnitude by $\|f\|_{L^1_2}$ for $f \in L^1_2(\mathbb{R}^3)$. -/
theorem abs_velKineticEnergy_le {f : VelSpace3 → ℝ} (hf : MemWeightedVelL1 2 f) :
    |velKineticEnergy f| ≤ weightedVelL1Norm 2 f := by
  rw [velKineticEnergy_def, weightedVelL1Norm_def]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hf.integrable_mul_norm_sq le_rfl).abs hf.integrable_abs fun v ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_velPolyWeight_two v) (abs_nonneg _)

/-- Boltzmann $H$-functional $H(f) = \int_{\mathbb{R}^3} f(v) \ln|f(v)|\,dv$ (agreeing with
$f(v)\ln f(v)$ for $f \ge 0$, with $0 \ln 0 = 0$). -/
def velBoltzmannEntropy (f : VelSpace3 → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v)

lemma velBoltzmannEntropy_def (f : VelSpace3 → ℝ) :
    velBoltzmannEntropy f = ∫ v, f v * Real.log (f v) := by rfl

@[simp]
lemma velBoltzmannEntropy_zero : velBoltzmannEntropy 0 = 0 := by
  simp [velBoltzmannEntropy_def]

/-- Finite Boltzmann entropy predicate: Lebesgue integrability of $v \mapsto f(v)\ln f(v)$. -/
def HasFiniteVelEntropy (f : VelSpace3 → ℝ) : Prop :=
  Integrable (fun v ↦ f v * Real.log (f v))

lemma hasFiniteVelEntropy_iff (f : VelSpace3 → ℝ) :
    HasFiniteVelEntropy f ↔ Integrable (fun v ↦ f v * Real.log (f v)) := Iff.rfl

@[simp]
lemma hasFiniteVelEntropy_zero : HasFiniteVelEntropy 0 := by
  simp [hasFiniteVelEntropy_iff]

/-- Standard unnormalized Gaussian Maxwellian $M(v) = \exp(-\|v\|^2)$ on $\mathbb{R}^3$. -/
def gaussianMaxwellian (v : VelSpace3) : ℝ :=
  Real.exp (-‖v‖ ^ 2)

lemma gaussianMaxwellian_def (v : VelSpace3) :
    gaussianMaxwellian v = Real.exp (-‖v‖ ^ 2) := by rfl

lemma gaussianMaxwellian_pos (v : VelSpace3) : 0 < gaussianMaxwellian v :=
  Real.exp_pos _

lemma gaussianMaxwellian_nonneg (v : VelSpace3) : 0 ≤ gaussianMaxwellian v :=
  (gaussianMaxwellian_pos v).le

@[simp]
lemma gaussianMaxwellian_zero : gaussianMaxwellian 0 = 1 := by
  simp [gaussianMaxwellian_def]

lemma continuous_gaussianMaxwellian : Continuous gaussianMaxwellian := by
  unfold gaussianMaxwellian
  fun_prop

/-! ### 2. Elastic binary collision kinematics and factorized hard-potential kernels -/

/-- Post-collisional velocity $v' = \frac{v + v_*}{2} + \frac{\|v - v_*\|}{2}\sigma$ in the
$\sigma$-representation on $\mathbb{R}^3$. -/
def sigmaPostVel (v vStar σ : VelSpace3) : VelSpace3 :=
  (2 : ℝ)⁻¹ • (v + vStar) + (‖v - vStar‖ / 2) • σ

/-- Post-collisional partner velocity $v'_* = \frac{v + v_*}{2} - \frac{\|v - v_*\|}{2}\sigma$. -/
def sigmaPostVelStar (v vStar σ : VelSpace3) : VelSpace3 :=
  (2 : ℝ)⁻¹ • (v + vStar) - (‖v - vStar‖ / 2) • σ

lemma sigmaPostVel_def (v vStar σ : VelSpace3) :
    sigmaPostVel v vStar σ = (2 : ℝ)⁻¹ • (v + vStar) + (‖v - vStar‖ / 2) • σ := by rfl

lemma sigmaPostVelStar_def (v vStar σ : VelSpace3) :
    sigmaPostVelStar v vStar σ = (2 : ℝ)⁻¹ • (v + vStar) - (‖v - vStar‖ / 2) • σ := by rfl

@[simp]
lemma sigmaPostVel_self (v σ : VelSpace3) : sigmaPostVel v v σ = v := by
  simp only [sigmaPostVel, sub_self, norm_zero, zero_div, zero_smul, add_zero, ← two_smul ℝ v,
    smul_smul]
  norm_num

@[simp]
lemma sigmaPostVelStar_self (v σ : VelSpace3) : sigmaPostVelStar v v σ = v := by
  simp only [sigmaPostVelStar, sub_self, norm_zero, zero_div, zero_smul, sub_zero, ← two_smul ℝ v,
    smul_smul]
  norm_num

@[simp]
lemma sigmaPostVel_neg_sigma (v vStar σ : VelSpace3) :
    sigmaPostVel v vStar (-σ) = sigmaPostVelStar v vStar σ := by
  simp only [sigmaPostVel, sigmaPostVelStar, smul_neg, sub_eq_add_neg]

@[simp]
lemma sigmaPostVelStar_neg_sigma (v vStar σ : VelSpace3) :
    sigmaPostVelStar v vStar (-σ) = sigmaPostVel v vStar σ := by
  simp only [sigmaPostVel, sigmaPostVelStar, smul_neg, sub_neg_eq_add]

lemma sigmaPostVel_swap (v vStar σ : VelSpace3) :
    sigmaPostVel vStar v σ = sigmaPostVel v vStar σ := by
  simp only [sigmaPostVel, add_comm vStar v, norm_sub_rev]

/-- Conservation of linear momentum: $v' + v'_* = v + v_*$. -/
@[simp]
theorem sigmaPostVel_add_sigmaPostVelStar (v vStar σ : VelSpace3) :
    sigmaPostVel v vStar σ + sigmaPostVelStar v vStar σ = v + vStar := by
  simp only [sigmaPostVel, sigmaPostVelStar]
  abel_nf
  rw [two_smul, ← add_smul]
  norm_num

@[simp]
lemma sigmaPostVel_sub_sigmaPostVelStar (v vStar σ : VelSpace3) :
    sigmaPostVel v vStar σ - sigmaPostVelStar v vStar σ = ‖v - vStar‖ • σ := by
  simp only [sigmaPostVel, sigmaPostVelStar]
  abel_nf
  rw [two_smul, ← add_smul, add_halves]

/-- Conservation of relative speed $\|v' - v'_*\| = \|v - v_*\|$ for $\|\sigma\| = 1$. -/
theorem norm_sigmaPostVel_sub_sigmaPostVelStar (v vStar : VelSpace3) {σ : VelSpace3}
    (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ - sigmaPostVelStar v vStar σ‖ = ‖v - vStar‖ := by
  rw [sigmaPostVel_sub_sigmaPostVelStar, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ,
    mul_one]

/-- Conservation of microscopic kinetic energy $\|v'\|^2 + \|v'_*\|^2 = \|v\|^2 + \|v_*\|^2$ for
$\|\sigma\| = 1$. -/
theorem norm_sigmaPostVel_sq_add_sq_unit (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ‖ ^ 2 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 =
      ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  set a : VelSpace3 := (2 : ℝ)⁻¹ • (v + vStar)
  set b : VelSpace3 := (‖v - vStar‖ / 2) • σ
  have hpara₁ := parallelogram_law_with_norm ℝ a b
  have hpara₂ := parallelogram_law_with_norm ℝ v vStar
  have ha : ‖a‖ ^ 2 = (4 : ℝ)⁻¹ * ‖v + vStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hb : ‖b‖ ^ 2 = (4 : ℝ)⁻¹ * ‖v - vStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)), hσ]
    ring
  change ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = ‖v‖ ^ 2 + ‖vStar‖ ^ 2
  linear_combination hpara₁ + 2 * ha + 2 * hb + hpara₂ / 2

/-- Unit relative velocity direction $n(v, v_*) = \|v - v_*\|^{-1}(v - v_*)$ (vanishing on the
diagonal $v = v_*$). -/
def relVelDir (v vStar : VelSpace3) : VelSpace3 :=
  ‖v - vStar‖⁻¹ • (v - vStar)

lemma relVelDir_def (v vStar : VelSpace3) :
    relVelDir v vStar = ‖v - vStar‖⁻¹ • (v - vStar) := by rfl

@[simp]
lemma relVelDir_self (v : VelSpace3) : relVelDir v v = 0 := by
  simp [relVelDir]

lemma relVelDir_swap (v vStar : VelSpace3) : relVelDir vStar v = -relVelDir v vStar := by
  rw [relVelDir, relVelDir, norm_sub_rev, ← neg_sub v vStar, smul_neg]

lemma norm_relVelDir {v vStar : VelSpace3} (h : v ≠ vStar) : ‖relVelDir v vStar‖ = 1 := by
  rw [relVelDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

/-- Factorized Boltzmann collision kernel $B_{\gamma, b}(r, u) = r^\gamma b(u)$. -/
def sigmaFactorizedKernel (γ : ℝ) (b : ℝ → ℝ) (r u : ℝ) : ℝ :=
  r ^ γ * b u

lemma sigmaFactorizedKernel_def (γ : ℝ) (b : ℝ → ℝ) (r u : ℝ) :
    sigmaFactorizedKernel γ b r u = r ^ γ * b u := by rfl

/-- Constant angular cross-section $b_{\mathrm{hs}}(u) = \frac{1}{4}$ for hard spheres. -/
def hardSphereAngularConst : ℝ → ℝ :=
  fun _ ↦ (1 / 4 : ℝ)

lemma hardSphereAngularConst_apply (u : ℝ) : hardSphereAngularConst u = (1 / 4 : ℝ) := by rfl

/-- Hard-sphere Boltzmann collision kernel $B_{\mathrm{hs}}(r, u) = \frac{1}{4} r$. -/
def hardSphereKernel3D (r _u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * r

lemma hardSphereKernel3D_def (r u : ℝ) : hardSphereKernel3D r u = (1 / 4 : ℝ) * r := by rfl

/-- Cutoff hard-potential kernel class ($\gamma \in (0, 1]$, Grad's angular cutoff, and strict
non-degeneracy $\int_0^\pi (1 - \cos^2\theta) b(\cos\theta)\sin\theta\,d\theta > 0$). -/
@[expose] def IsCutoffHardPotentialKernel (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ Measurable b ∧ (∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ b u) ∧
    IntegrableOn (fun θ : ℝ ↦ b (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume ∧
    0 < ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ

lemma isCutoffHardPotentialKernel_iff (γ : ℝ) (b : ℝ → ℝ) :
    IsCutoffHardPotentialKernel γ b ↔
      0 < γ ∧ γ ≤ 1 ∧ Measurable b ∧ (∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ b u) ∧
        IntegrableOn (fun θ : ℝ ↦ b (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume ∧
        0 < ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ :=
  Iff.rfl

/-- Non-cutoff hard-potential kernel class with moderate first-order grazing singularity
($\gamma \in (0, 1]$ and $\theta b(\cos\theta)\sin\theta \in L^1(0, \pi)$). -/
@[expose] def IsNonCutoffHardPotentialKernel (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ Measurable b ∧ (∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ b u) ∧
    IntegrableOn (fun θ : ℝ ↦ θ * b (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume

lemma isNonCutoffHardPotentialKernel_iff (γ : ℝ) (b : ℝ → ℝ) :
    IsNonCutoffHardPotentialKernel γ b ↔
      0 < γ ∧ γ ≤ 1 ∧ Measurable b ∧ (∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ b u) ∧
        IntegrableOn (fun θ : ℝ ↦ θ * b (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume :=
  Iff.rfl

/-- $(\gamma_0, c_0, \kappa_0)$-uniformly coercive hard-potential kernel class for Povzner moment
propagation. -/
@[expose] def IsUniformCoerciveKernel (γ₀ c₀ κ₀ γ : ℝ) (b : ℝ → ℝ) : Prop :=
  IsNonCutoffHardPotentialKernel γ b ∧ γ₀ ≤ γ ∧
    (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ ≤ c₀) ∧
    κ₀ ≤ ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), b (Real.cos θ) * Real.sin θ

lemma isUniformCoerciveKernel_iff (γ₀ c₀ κ₀ γ : ℝ) (b : ℝ → ℝ) :
    IsUniformCoerciveKernel γ₀ c₀ κ₀ γ b ↔
      IsNonCutoffHardPotentialKernel γ b ∧ γ₀ ≤ γ ∧
        (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ ≤ c₀) ∧
        κ₀ ≤ ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), b (Real.cos θ) * Real.sin θ :=
  Iff.rfl

/-! ### 3. Bounded $C^1$ test spaces, spherical weak collision form, and weak solutions -/

/-- Velocity test function space $C^1_b(\mathbb{R}^3)$. -/
@[expose] def IsBoundedC1Vel (φ : VelSpace3 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ (∃ M ≥ (0 : ℝ), ∀ v, |φ v| ≤ M) ∧ (∃ L ≥ (0 : ℝ), ∀ v, ‖fderiv ℝ φ v‖ ≤ L)

lemma isBoundedC1Vel_iff (φ : VelSpace3 → ℝ) :
    IsBoundedC1Vel φ ↔
      ContDiff ℝ 1 φ ∧ (∃ M ≥ (0 : ℝ), ∀ v, |φ v| ≤ M) ∧
        (∃ L ≥ (0 : ℝ), ∀ v, ‖fderiv ℝ φ v‖ ≤ L) := Iff.rfl

/-- Time-velocity test function space $C^1_b([0, \infty) \times \mathbb{R}^3)$. -/
@[expose] def IsBoundedC1TimeVel (ψ : ℝ → VelSpace3 → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), IsBoundedC1Vel (ψ t)) ∧
    (∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, |ψ t v| ≤ M) ∧
    (∃ L ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, ‖fderiv ℝ (ψ t) v‖ ≤ L) ∧
    (∀ v, DifferentiableOn ℝ (fun t ↦ ψ t v) (Ici 0)) ∧
    ContinuousOn (fun p : ℝ × VelSpace3 ↦ deriv (fun τ ↦ ψ τ p.2) p.1) (Ici 0 ×ˢ univ) ∧
    (∃ D ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, |deriv (fun τ ↦ ψ τ v) t| ≤ D)

lemma isBoundedC1TimeVel_iff (ψ : ℝ → VelSpace3 → ℝ) :
    IsBoundedC1TimeVel ψ ↔
      (∀ t ≥ (0 : ℝ), IsBoundedC1Vel (ψ t)) ∧
        (∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, |ψ t v| ≤ M) ∧
        (∃ L ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, ‖fderiv ℝ (ψ t) v‖ ≤ L) ∧
        (∀ v, DifferentiableOn ℝ (fun t ↦ ψ t v) (Ici 0)) ∧
        ContinuousOn (fun p : ℝ × VelSpace3 ↦ deriv (fun τ ↦ ψ τ p.2) p.1) (Ici 0 ×ˢ univ) ∧
        (∃ D ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v, |deriv (fun τ ↦ ψ τ v) t| ≤ D) := Iff.rfl

/-- Spherical weak collision kernel
$K_{B, \varphi}(v, v_*) = \int_{S^2} B(\|v - v_*\|, \langle n, \sigma\rangle)
(\varphi(v') - \varphi(v))\,d\sigma$. -/
def sigmaWeakCollisionKernel (B : ℝ → ℝ → ℝ) (φ : VelSpace3 → ℝ) (v vStar : VelSpace3) : ℝ :=
  ∫ σ : Metric.sphere (0 : VelSpace3) 1,
    B ‖v - vStar‖ ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
      (φ (sigmaPostVel v vStar (σ : VelSpace3)) - φ v)
    ∂(volume : Measure VelSpace3).toSphere

lemma sigmaWeakCollisionKernel_def (B : ℝ → ℝ → ℝ) (φ : VelSpace3 → ℝ) (v vStar : VelSpace3) :
    sigmaWeakCollisionKernel B φ v vStar =
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        B ‖v - vStar‖ ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
          (φ (sigmaPostVel v vStar (σ : VelSpace3)) - φ v)
        ∂(volume : Measure VelSpace3).toSphere := by rfl

@[simp]
lemma sigmaWeakCollisionKernel_self (B : ℝ → ℝ → ℝ) (φ : VelSpace3 → ℝ) (v : VelSpace3) :
    sigmaWeakCollisionKernel B φ v v = 0 := by
  simp [sigmaWeakCollisionKernel_def]

@[simp]
lemma sigmaWeakCollisionKernel_const (B : ℝ → ℝ → ℝ) (c : ℝ) (v vStar : VelSpace3) :
    sigmaWeakCollisionKernel B (fun _ ↦ c) v vStar = 0 := by
  simp [sigmaWeakCollisionKernel_def]

/-- Weak collision pairing
$\langle Q_B(u, u), \varphi\rangle = \int_{\mathbb{R}^3}\int_{\mathbb{R}^3}
K_{B, \varphi}(v, v_*) u(v) u(v_*)\,dv_*\,dv$. -/
def sigmaWeakCollisionForm (B : ℝ → ℝ → ℝ) (u : VelSpace3 → ℝ) (φ : VelSpace3 → ℝ) : ℝ :=
  ∫ v, ∫ vStar, sigmaWeakCollisionKernel B φ v vStar * u v * u vStar

lemma sigmaWeakCollisionForm_def (B : ℝ → ℝ → ℝ) (u : VelSpace3 → ℝ) (φ : VelSpace3 → ℝ) :
    sigmaWeakCollisionForm B u φ =
      ∫ v, ∫ vStar, sigmaWeakCollisionKernel B φ v vStar * u v * u vStar := by rfl

@[simp]
lemma sigmaWeakCollisionForm_zero_left (B : ℝ → ℝ → ℝ) (φ : VelSpace3 → ℝ) :
    sigmaWeakCollisionForm B 0 φ = 0 := by
  simp [sigmaWeakCollisionForm_def]

@[simp]
lemma sigmaWeakCollisionForm_const_right (B : ℝ → ℝ → ℝ) (u : VelSpace3 → ℝ) (c : ℝ) :
    sigmaWeakCollisionForm B u (fun _ ↦ c) = 0 := by
  simp [sigmaWeakCollisionForm_def]

/-- Weak solution predicate for the spatially homogeneous Boltzmann equation
$\partial_t f = Q_B(f, f)$ on $[0, \infty) \times \mathbb{R}^3$ tested against
$\psi \in C^1_b([0, \infty) \times \mathbb{R}^3)$. -/
@[expose] def IsWeakHomogBoltzmannSol (B : ℝ → ℝ → ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) : Prop :=
  ∀ ψ : ℝ → VelSpace3 → ℝ, IsBoundedC1TimeVel ψ → ∀ t ≥ (0 : ℝ),
    (∀ τ ∈ Icc (0 : ℝ) t, Integrable (fun v ↦ deriv (fun r ↦ ψ r v) τ * f τ v)) ∧
      IntervalIntegrable (fun τ ↦ ∫ v, deriv (fun r ↦ ψ r v) τ * f τ v) volume 0 t ∧
      IntervalIntegrable (fun τ ↦ sigmaWeakCollisionForm B (f τ) (ψ τ)) volume 0 t ∧
      (∫ v, ψ t v * f t v) - (∫ v, ψ 0 v * f₀ v) =
        (∫ τ in (0 : ℝ)..t, ∫ v, deriv (fun r ↦ ψ r v) τ * f τ v) +
          ∫ τ in (0 : ℝ)..t, sigmaWeakCollisionForm B (f τ) (ψ τ)

lemma isWeakHomogBoltzmannSol_iff (B : ℝ → ℝ → ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) :
    IsWeakHomogBoltzmannSol B f₀ f ↔
      ∀ ψ : ℝ → VelSpace3 → ℝ, IsBoundedC1TimeVel ψ → ∀ t ≥ (0 : ℝ),
        (∀ τ ∈ Icc (0 : ℝ) t, Integrable (fun v ↦ deriv (fun r ↦ ψ r v) τ * f τ v)) ∧
          IntervalIntegrable (fun τ ↦ ∫ v, deriv (fun r ↦ ψ r v) τ * f τ v) volume 0 t ∧
          IntervalIntegrable (fun τ ↦ sigmaWeakCollisionForm B (f τ) (ψ τ)) volume 0 t ∧
          (∫ v, ψ t v * f t v) - (∫ v, ψ 0 v * f₀ v) =
            (∫ τ in (0 : ℝ)..t, ∫ v, deriv (fun r ↦ ψ r v) τ * f τ v) +
              ∫ τ in (0 : ℝ)..t, sigmaWeakCollisionForm B (f τ) (ψ τ) := Iff.rfl

/-! ### 4. Time-dependent moment spaces and guarded conservative solution classes -/

/-- Membership in $C([0, \infty); L^1_p(\mathbb{R}^3))$. -/
@[expose] def IsContWeightedVelL1 (p : ℝ) (f : ℝ → VelSpace3 → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t)) ∧
    ∀ t₀ ≥ (0 : ℝ),
      Tendsto (fun t ↦ weightedVelL1Norm p (fun v ↦ f t v - f t₀ v))
        (𝓝[Ici (0 : ℝ)] t₀) (𝓝 0)

lemma isContWeightedVelL1_iff (p : ℝ) (f : ℝ → VelSpace3 → ℝ) :
    IsContWeightedVelL1 p f ↔
      (∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t)) ∧
        ∀ t₀ ≥ (0 : ℝ),
          Tendsto (fun t ↦ weightedVelL1Norm p (fun v ↦ f t v - f t₀ v))
            (𝓝[Ici (0 : ℝ)] t₀) (𝓝 0) := Iff.rfl

/-- Membership in $L^\infty([0, \infty); L^1_p(\mathbb{R}^3))$. -/
@[expose] def IsLInftyWeightedVelL1 (p : ℝ) (f : ℝ → VelSpace3 → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t) ∧ weightedVelL1Norm p (f t) ≤ C

lemma isLInftyWeightedVelL1_iff (p : ℝ) (f : ℝ → VelSpace3 → ℝ) :
    IsLInftyWeightedVelL1 p f ↔
      ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t) ∧ weightedVelL1Norm p (f t) ≤ C :=
  Iff.rfl

lemma IsLInftyWeightedVelL1.of_le {p q : ℝ} (hpq : p ≤ q) {f : ℝ → VelSpace3 → ℝ}
    (hf : IsLInftyWeightedVelL1 q f) : IsLInftyWeightedVelL1 p f := by
  obtain ⟨C, hC0, hC⟩ := hf
  exact ⟨C, hC0, fun t ht ↦
    ⟨(hC t ht).1.of_le hpq, (weightedVelL1Norm_le_of_le hpq (hC t ht).1).trans (hC t ht).2⟩⟩

/-- Guarded kinetic-energy conservation: both $\|v\|^2 f_0(v)$ and $\|v\|^2 f(t, v)$ ($t \ge 0$)
are Lebesgue integrable on $\mathbb{R}^3$, and $E(f(t)) = E(f_0)$ for every $t \ge 0$. -/
@[expose] def PreservesVelKineticEnergy (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) : Prop :=
  Integrable (fun v ↦ ‖v‖ ^ 2 * f₀ v) ∧
    ∀ t ≥ (0 : ℝ), Integrable (fun v ↦ ‖v‖ ^ 2 * f t v) ∧
      velKineticEnergy (f t) = velKineticEnergy f₀

lemma preservesVelKineticEnergy_iff (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) :
    PreservesVelKineticEnergy f₀ f ↔
      Integrable (fun v ↦ ‖v‖ ^ 2 * f₀ v) ∧
        ∀ t ≥ (0 : ℝ), Integrable (fun v ↦ ‖v‖ ^ 2 * f t v) ∧
          velKineticEnergy (f t) = velKineticEnergy f₀ := Iff.rfl

/-- Guarded Boltzmann entropy monotonicity: both $f_0$ and $f(t)$ ($t \ge 0$) have finite
Boltzmann entropy, and $H(f(t)) \le H(f_0)$ for every $t \ge 0$. -/
@[expose] def HasNonincreasingVelEntropy (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) : Prop :=
  HasFiniteVelEntropy f₀ ∧
    ∀ t ≥ (0 : ℝ), HasFiniteVelEntropy (f t) ∧ velBoltzmannEntropy (f t) ≤ velBoltzmannEntropy f₀

lemma hasNonincreasingVelEntropy_iff (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) :
    HasNonincreasingVelEntropy f₀ f ↔
      HasFiniteVelEntropy f₀ ∧
        ∀ t ≥ (0 : ℝ), HasFiniteVelEntropy (f t) ∧
          velBoltzmannEntropy (f t) ≤ velBoltzmannEntropy f₀ := Iff.rfl

/-- Energy-preserving cutoff solution class in $C([0, \infty); L^1_2(\mathbb{R}^3))$ for a
factorized kernel $B_{\gamma, b}$. -/
@[expose] def IsEnergyPreservingCutoffSol (γ : ℝ) (b : ℝ → ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
    IsContWeightedVelL1 2 f ∧
    IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
    PreservesVelKineticEnergy f₀ f

lemma isEnergyPreservingCutoffSol_iff (γ : ℝ) (b : ℝ → ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) :
    IsEnergyPreservingCutoffSol γ b f₀ f ↔
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsContWeightedVelL1 2 f ∧
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
        PreservesVelKineticEnergy f₀ f := Iff.rfl

/-- Energy-preserving hard-sphere solution class in $C([0, \infty); L^1_2(\mathbb{R}^3))$. -/
@[expose] def IsEnergyPreservingHardSphereSol (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
    IsContWeightedVelL1 2 f ∧
    IsWeakHomogBoltzmannSol hardSphereKernel3D f₀ f ∧
    PreservesVelKineticEnergy f₀ f

lemma isEnergyPreservingHardSphereSol_iff (f₀ : VelSpace3 → ℝ) (f : ℝ → VelSpace3 → ℝ) :
    IsEnergyPreservingHardSphereSol f₀ f ↔
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsContWeightedVelL1 2 f ∧
        IsWeakHomogBoltzmannSol hardSphereKernel3D f₀ f ∧
        PreservesVelKineticEnergy f₀ f := Iff.rfl

/-- Conservative non-cutoff weak solution class in $L^\infty([0, \infty); L^1_q(\mathbb{R}^3))$. -/
@[expose] def IsConservativeNonCutoffSol (γ : ℝ) (b : ℝ → ℝ) (q : ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
    IsLInftyWeightedVelL1 q f ∧
    IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
    PreservesVelKineticEnergy f₀ f ∧
    HasNonincreasingVelEntropy f₀ f

lemma isConservativeNonCutoffSol_iff (γ : ℝ) (b : ℝ → ℝ) (q : ℝ) (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) :
    IsConservativeNonCutoffSol γ b q f₀ f ↔
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsLInftyWeightedVelL1 q f ∧
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
        PreservesVelKineticEnergy f₀ f ∧
        HasNonincreasingVelEntropy f₀ f := Iff.rfl

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
