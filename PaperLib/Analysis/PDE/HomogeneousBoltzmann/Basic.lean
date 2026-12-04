/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Conservation Laws, Zonal Integration, and Sharpness

Foundational results under standard Lean axioms for the spatially homogeneous Boltzmann equation
on $\mathbb{R}^3$ (`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`):

1. Gaussian Maxwellian moment, mass, kinetic-energy, and entropy benchmarks, plus a.e. vanishing
   under zero kinetic energy (`\label{prop:hb-moment-basic}`).
2. Elastic collision deviation estimate, inclusion of cutoff hard-potential kernels in the
   non-cutoff class, hard-sphere kernel admissibility, and zonal spherical integration on $S^2$
   (`\label{lem:hb-kernel-props}`).
3. Initial-trace identification, exact mass conservation, and zero-datum uniqueness without assuming
   kinetic-energy conservation (`\label{prop:hb-mass-zero}`).
4. Sharpness counterexamples demonstrating the necessity of $f \ge 0$ a.e. for energy uniqueness
   and the necessity of $f_0 \in L^1_2(\mathbb{R}^3)$ for finite kinetic energy even when
   $f_0 \in L^1_{11/9}(\mathbb{R}^3)$ has finite Boltzmann entropy (`\label{prop:hb-sharpness}`).

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.ae_eq_zero_of_nonneg_of_velKineticEnergy_eq_zero`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.memWeightedVelL1_gaussianMaxwellian`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_gaussianMaxwellian_eq`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.velKineticEnergy_gaussianMaxwellian_pos`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.hasFiniteVelEntropy_gaussianMaxwellian`:
  moment/entropy properties of $M$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.norm_sigmaPostVel_sub_left_le`,
  `IsCutoffHardPotentialKernel.toIsNonCutoffHardPotentialKernel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isCutoffHardPotentialKernel_hardSphere`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isUniformCoerciveKernel_hardSphere`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionKernel_hardSphere_eq`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integrable_and_integral_toSphere_zonal`:
  kernel admissibility, deviation bounds, and zonal integration on $S^2$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_mul_zero_eq_of_isWeakHomogBoltzmannSol`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.ae_eq_at_zero_of_isWeakHomogBoltzmannSol`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_eq_of_isWeakHomogBoltzmannSol`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.ae_eq_zero_of_isWeakHomogBoltzmannSol_zero`:
  initial trace, mass conservation, and zero-datum uniqueness.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.exists_signed_velKineticEnergy_eq_zero_not_ae_zero`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.invNineFourthsVelProfile`,
  `exists_pos_memWeightedVelL1_hasFiniteVelEntropy_not_integrable_norm_sq`:
  sharpness counterexamples.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff Convolution

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Gaussian Maxwellian benchmarks and zero-energy vanishing -/

/-- Any a.e. nonnegative profile $f \in L^1_2(\mathbb{R}^3)$ with $E(f) = 0$ vanishes almost
everywhere on $\mathbb{R}^3$. -/
theorem ae_eq_zero_of_nonneg_of_velKineticEnergy_eq_zero {f : VelSpace3 → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_mom : MemWeightedVelL1 2 f) (hf_kin : velKineticEnergy f = 0) :
    f =ᵐ[volume] 0 := by
  have h_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) := hf_mom.integrable_mul_norm_sq le_rfl
  have h_nn : 0 ≤ᵐ[volume] fun v ↦ ‖v‖ ^ 2 * f v :=
    hf_nn.mono fun v hv ↦ mul_nonneg (sq_nonneg ‖v‖) hv
  rw [velKineticEnergy_def] at hf_kin
  have h_mul_zero : (fun v ↦ ‖v‖ ^ 2 * f v) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_nn h_int).mp hf_kin
  have h_ne_zero : ∀ᵐ v : VelSpace3 ∂volume, v ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h_mul_zero, h_ne_zero] with v hv_eq hv_ne
  exact (mul_eq_zero.mp hv_eq).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))

lemma integrable_exp_neg_mul_norm_sq_vel {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : VelSpace3 ↦ Real.exp (-b * ‖v‖ ^ 2)) := by
  have hc : Integrable (fun v : VelSpace3 ↦
      Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + 0 * ⟪(0 : VelSpace3), v⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (by simpa using hb) 0 (0 : VelSpace3)
  refine hc.re.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have h_eq : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * ⟪(0 : VelSpace3), v⟫) =
      ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h_eq]
  exact Complex.exp_ofReal_re _

private lemma one_add_norm_sq_pow_le_exp_vel (k : ℕ) (hk : 1 ≤ k) (v : VelSpace3) :
    (1 + ‖v‖ ^ 2) ^ k ≤ ((2 : ℝ) * k) ^ k * Real.exp (‖v‖ ^ 2 / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have h_step : 1 + ‖v‖ ^ 2 ≤ (2 * (k : ℝ)) * Real.exp (‖v‖ ^ 2 / (2 * k)) := by
    calc
      1 + ‖v‖ ^ 2 ≤ 2 * (k : ℝ) + ‖v‖ ^ 2 := by linarith
      _ = (2 * (k : ℝ)) * (‖v‖ ^ 2 / (2 * k) + 1) := by field_simp; ring
      _ ≤ (2 * (k : ℝ)) * Real.exp (‖v‖ ^ 2 / (2 * k)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc
    (1 + ‖v‖ ^ 2) ^ k ≤ ((2 * (k : ℝ)) * Real.exp (‖v‖ ^ 2 / (2 * k))) ^ k :=
      pow_le_pow_left₀ (by positivity) h_step k
    _ = (2 * (k : ℝ)) ^ k * (Real.exp (‖v‖ ^ 2 / (2 * k))) ^ k := mul_pow _ _ k
    _ = ((2 : ℝ) * k) ^ k * Real.exp (‖v‖ ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 2
      field_simp

/-- The standard Gaussian Maxwellian $M(v) = \exp(-\|v\|^2)$ belongs to $L^1_p(\mathbb{R}^3)$ for
every $p \in \mathbb{R}$. -/
theorem memWeightedVelL1_gaussianMaxwellian (p : ℝ) : MemWeightedVelL1 p gaussianMaxwellian := by
  rw [memWeightedVelL1_iff]
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (p / 2))
  have hk1 : 1 ≤ k := Nat.one_le_cast.mp (le_trans (le_max_left 1 (p / 2)) hk)
  have hpk : p ≤ 2 * (k : ℝ) := by
    have : p / 2 ≤ k := le_trans (le_max_right 1 (p / 2)) hk
    linarith
  have h_dom : Integrable (fun v : VelSpace3 ↦
      ((2 : ℝ) * k) ^ k * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq_vel (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine h_dom.mono'
    ((continuous_gaussianMaxwellian.mul (continuous_velPolyWeight p)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (gaussianMaxwellian_pos v) (velPolyWeight_pos p v))]
  calc
    gaussianMaxwellian v * velPolyWeight p v
      ≤ gaussianMaxwellian v * velPolyWeight (2 * k) v :=
        mul_le_mul_of_nonneg_left (velPolyWeight_mono hpk v) (gaussianMaxwellian_nonneg v)
    _ = (1 + ‖v‖ ^ 2) ^ k * Real.exp (-‖v‖ ^ 2) := by
        rw [gaussianMaxwellian_def, velPolyWeight_def, mul_div_cancel_left₀ (k : ℝ) two_ne_zero,
          Real.rpow_natCast, mul_comm]
    _ ≤ ((2 : ℝ) * k) ^ k * Real.exp (‖v‖ ^ 2 / 2) * Real.exp (-‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (one_add_norm_sq_pow_le_exp_vel k hk1 v) (Real.exp_pos _).le
    _ = ((2 : ℝ) * k) ^ k * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Exact Gaussian mass identity $\int_{\mathbb{R}^3} \exp(-\|v\|^2)\,dv = \pi^{3/2}$. -/
theorem integral_gaussianMaxwellian_eq :
    ∫ v : VelSpace3, gaussianMaxwellian v = Real.pi ^ ((3 : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := VelSpace3) one_pos
  simpa [gaussianMaxwellian_def] using h

/-- Strict positivity of the mass of the Gaussian Maxwellian. -/
theorem integral_gaussianMaxwellian_pos : 0 < ∫ v : VelSpace3, gaussianMaxwellian v := by
  rw [integral_gaussianMaxwellian_eq]
  exact Real.rpow_pos_of_pos Real.pi_pos _

/-- Strict positivity of the weighted $L^1_p(\mathbb{R}^3)$ norm of the Gaussian Maxwellian. -/
theorem weightedVelL1Norm_gaussianMaxwellian_pos (p : ℝ) :
    0 < weightedVelL1Norm p gaussianMaxwellian := by
  rw [weightedVelL1Norm_def, integral_pos_iff_support_of_nonneg
    (fun v ↦ mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg p v))
    (memWeightedVelL1_gaussianMaxwellian p).integrable_abs]
  have h_supp : Function.support (fun v ↦ |gaussianMaxwellian v| * velPolyWeight p v) = univ := by
    ext v
    simp [(gaussianMaxwellian_pos v).ne', (velPolyWeight_pos p v).ne']
  rw [h_supp]
  exact isOpen_univ.measure_pos volume univ_nonempty

/-- Strict positivity of the kinetic energy of the Gaussian Maxwellian. -/
theorem velKineticEnergy_gaussianMaxwellian_pos : 0 < velKineticEnergy gaussianMaxwellian := by
  rw [velKineticEnergy_def]
  have h_int : Integrable (fun v ↦ ‖v‖ ^ 2 * gaussianMaxwellian v) :=
    (memWeightedVelL1_gaussianMaxwellian 2).integrable_mul_norm_sq le_rfl
  rw [integral_pos_iff_support_of_nonneg
    (fun v ↦ mul_nonneg (sq_nonneg ‖v‖) (gaussianMaxwellian_nonneg v)) h_int]
  have h_open : IsOpen (Function.support (fun v : VelSpace3 ↦ ‖v‖ ^ 2 * gaussianMaxwellian v)) :=
    isOpen_ne_fun ((continuous_norm.pow 2).mul continuous_gaussianMaxwellian) continuous_const
  refine h_open.measure_pos volume ⟨EuclideanSpace.single 0 1, ?_⟩
  simp [Function.mem_support, (gaussianMaxwellian_pos _).ne']

/-- The Gaussian Maxwellian has finite Boltzmann entropy on $\mathbb{R}^3$. -/
theorem hasFiniteVelEntropy_gaussianMaxwellian : HasFiniteVelEntropy gaussianMaxwellian := by
  rw [hasFiniteVelEntropy_iff]
  refine ((memWeightedVelL1_gaussianMaxwellian 2).integrable_mul_norm_sq le_rfl).neg.congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [gaussianMaxwellian_def, Real.log_exp]
  ring

/-! ### 2. Collision deviation bound, kernel admissibility, and zonal spherical integration -/

/-- Deviation bound $\|v' - v\| \le \frac{1}{2}\|v - v_*\|\arccos\langle n(v, v_*), \sigma\rangle$
for $\sigma \in S^2$. -/
theorem norm_sigmaPostVel_sub_left_le (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ - v‖ ≤ (‖v - vStar‖ / 2) * Real.arccos ⟪relVelDir v vStar, σ⟫ := by
  by_cases hv : v = vStar
  · subst hv
    simp
  · set r : ℝ := ‖v - vStar‖
    set n : VelSpace3 := relVelDir v vStar
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    have hn : ‖n‖ = 1 := norm_relVelDir hv
    have hrn : r • n = v - vStar := by
      dsimp only [r, n]
      rw [relVelDir_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have h_diff : sigmaPostVel v vStar σ - v = (r / 2) • (σ - n) := by
      rw [sigmaPostVel_def]
      calc
        (2 : ℝ)⁻¹ • (v + vStar) + (r / 2) • σ - v
          = (r / 2) • σ - (2 : ℝ)⁻¹ • (v - vStar) := by module
        _ = (r / 2) • σ - (2 : ℝ)⁻¹ • (r • n) := by rw [hrn]
        _ = (r / 2) • (σ - n) := by rw [smul_smul, smul_sub]; ring_nf
    set c : ℝ := ⟪n, σ⟫
    have hc_abs : |c| ≤ 1 := by
      calc |c| ≤ ‖n‖ * ‖σ‖ := abs_real_inner_le_norm n σ
        _ = 1 := by rw [hn, hσ, mul_one]
    set θ : ℝ := Real.arccos c
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
    have hcos : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
    have h_norm_sq : ‖σ - n‖ ^ 2 ≤ θ ^ 2 := by
      have h_exp : ‖σ - n‖ ^ 2 = 2 * (1 - Real.cos θ) := by
        rw [norm_sub_sq_real, hσ, hn, real_inner_comm n σ, show ⟪n, σ⟫ = c from rfl, ← hcos]
        ring
      have h_trig : 2 * (1 - Real.cos θ) = (2 * Real.sin (θ / 2)) ^ 2 := by
        have h2 := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        have hsq := Real.sin_sq_add_cos_sq (θ / 2)
        nlinarith
      have h_sin : |2 * Real.sin (θ / 2)| ≤ θ := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hhalf : |Real.sin (θ / 2)| ≤ θ / 2 :=
          Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (div_nonneg hθ0 zero_le_two))
        linarith
      rw [h_exp, h_trig, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h_sin 2
    have h_norm : ‖σ - n‖ ≤ θ := by
      nlinarith [sq_nonneg ‖σ - n‖, sq_nonneg θ]
    rw [h_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h_norm (by positivity)

lemma image_cos_Ioo_pi : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    · simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  · intro hu
    refine ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩,
      Real.cos_arccos hu.1.le hu.2.le⟩

/-- Every cutoff hard-potential kernel $(\gamma, b)$ is also a non-cutoff hard-potential kernel. -/
theorem IsCutoffHardPotentialKernel.toIsNonCutoffHardPotentialKernel {γ : ℝ} {b : ℝ → ℝ}
    (h : IsCutoffHardPotentialKernel γ b) : IsNonCutoffHardPotentialKernel γ b := by
  obtain ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int, _⟩ := h
  refine ⟨hγ0, hγ1, hb_meas, hb_nn, ?_⟩
  have h_dom : IntegrableOn (fun θ : ℝ ↦ Real.pi * (b (Real.cos θ) * Real.sin θ))
      (Ioo 0 Real.pi) volume := hb_int.const_mul Real.pi
  have h_meas_θ : Measurable (fun θ : ℝ ↦ θ * b (Real.cos θ) * Real.sin θ) :=
    (measurable_id.mul (hb_meas.comp Real.continuous_cos.measurable)).mul
      Real.continuous_sin.measurable
  refine h_dom.mono' h_meas_θ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos_mem : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
    rw [← image_cos_Ioo_pi]
    exact ⟨θ, hθ, rfl⟩
  have hb_pos : 0 ≤ b (Real.cos θ) := hb_nn _ hcos_mem
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hθ.1.le hb_pos) hsin.le)]
  calc
    θ * b (Real.cos θ) * Real.sin θ = θ * (b (Real.cos θ) * Real.sin θ) := by ring
    _ ≤ Real.pi * (b (Real.cos θ) * Real.sin θ) :=
      mul_le_mul_of_nonneg_right hθ.2.le (mul_nonneg hb_pos hsin.le)

/-- Exact hard-sphere non-degeneracy integral
$\int_0^\pi (1 - \cos^2\theta)\frac{1}{4}\sin\theta\,d\theta = \frac{1}{3}$. -/
theorem integral_hardSphere_cutoff_nondeg :
    ∫ θ in (0 : ℝ)..Real.pi,
      (1 - Real.cos θ ^ 2) * hardSphereAngularConst (Real.cos θ) * Real.sin θ = 1 / 3 := by
  let F : ℝ → ℝ := fun θ ↦ -(1 / 4 : ℝ) * Real.cos θ + (1 / 12 : ℝ) * Real.cos θ ^ 3
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - Real.cos θ ^ 2) * hardSphereAngularConst (Real.cos θ) * Real.sin θ) θ := by
    intro θ _
    have hc := Real.hasDerivAt_cos θ
    have h1 : HasDerivAt (fun x ↦ -(1 / 4 : ℝ) * Real.cos x) ((1 / 4 : ℝ) * Real.sin θ) θ := by
      simpa using hc.const_mul (-(1 / 4 : ℝ))
    have h2 : HasDerivAt (fun x ↦ (1 / 12 : ℝ) * Real.cos x ^ 3)
        (-(1 / 4 : ℝ) * Real.cos θ ^ 2 * Real.sin θ) θ := by
      convert (hc.pow 3).const_mul (1 / 12 : ℝ) using 1
      ring
    simp only [hardSphereAngularConst_apply]
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ (1 - Real.cos θ ^ 2) * hardSphereAngularConst (Real.cos θ) * Real.sin θ)
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    simp only [hardSphereAngularConst_apply]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  norm_num

/-- Exact hard-sphere first grazing moment
$\int_0^\pi \theta\,\frac{1}{4}\sin\theta\,d\theta = \frac{\pi}{4}$. -/
theorem integral_hardSphere_first_moment :
    ∫ θ in (0 : ℝ)..Real.pi,
      θ * hardSphereAngularConst (Real.cos θ) * Real.sin θ = Real.pi / 4 := by
  let F : ℝ → ℝ := fun θ ↦ (1 / 4 : ℝ) * (Real.sin θ - θ * Real.cos θ)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (θ * hardSphereAngularConst (Real.cos θ) * Real.sin θ) θ := by
    intro θ _
    have h1 := Real.hasDerivAt_sin θ
    have h2 := (hasDerivAt_id' θ).mul (Real.hasDerivAt_cos θ)
    have h3 : HasDerivAt (fun x ↦ Real.sin x - x * Real.cos x)
        (Real.cos θ - (1 * Real.cos θ + θ * -Real.sin θ)) θ := h1.sub h2
    simp only [hardSphereAngularConst_apply]
    convert h3.const_mul (1 / 4 : ℝ) using 1
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ θ * hardSphereAngularConst (Real.cos θ) * Real.sin θ) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    simp only [hardSphereAngularConst_apply]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  ring

/-- Exact hard-sphere non-grazing coercivity integral
$\int_{\pi/3}^{2\pi/3} \frac{1}{4}\sin\theta\,d\theta = \frac{1}{4}$. -/
theorem integral_hardSphere_coercivity :
    ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
      hardSphereAngularConst (Real.cos θ) * Real.sin θ = 1 / 4 := by
  let F : ℝ → ℝ := fun θ ↦ -(1 / 4 : ℝ) * Real.cos θ
  have hderiv : ∀ θ ∈ uIcc (Real.pi / 3) (2 * Real.pi / 3),
      HasDerivAt F (hardSphereAngularConst (Real.cos θ) * Real.sin θ) θ := by
    intro θ _
    simp only [hardSphereAngularConst_apply]
    convert (Real.hasDerivAt_cos θ).const_mul (-(1 / 4 : ℝ)) using 1
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ hardSphereAngularConst (Real.cos θ) * Real.sin θ)
      volume (Real.pi / 3) (2 * Real.pi / 3) := by
    apply Continuous.intervalIntegrable
    simp only [hardSphereAngularConst_apply]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  simp only [F, hcos2, Real.cos_pi_div_three]
  norm_num

/-- The hard-sphere pair $(1, 1/4)$ is a cutoff hard-potential kernel. -/
theorem isCutoffHardPotentialKernel_hardSphere :
    IsCutoffHardPotentialKernel 1 hardSphereAngularConst := by
  refine ⟨zero_lt_one, le_rfl, ?_,
    fun _ _ ↦ by rw [hardSphereAngularConst_apply]; norm_num, ?_, ?_⟩
  · rw [show hardSphereAngularConst = fun _ ↦ (1 / 4 : ℝ) from
      funext hardSphereAngularConst_apply]
    exact measurable_const
  · have hcont : Continuous (fun θ : ℝ ↦ hardSphereAngularConst (Real.cos θ) * Real.sin θ) := by
      simp only [hardSphereAngularConst_apply]
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · rw [integral_hardSphere_cutoff_nondeg]
    norm_num

/-- The hard-sphere pair $(1, 1/4)$ belongs to the $(1, \pi/4, 1/4)$-uniformly coercive
hard-potential class. -/
theorem isUniformCoerciveKernel_hardSphere :
    IsUniformCoerciveKernel 1 (Real.pi / 4) (1 / 4) 1 hardSphereAngularConst :=
  ⟨isCutoffHardPotentialKernel_hardSphere.toIsNonCutoffHardPotentialKernel, le_rfl,
    integral_hardSphere_first_moment.le, integral_hardSphere_coercivity.ge⟩

/-- Agreement of the factorized hard-sphere weak collision kernel with `hardSphereKernel3D`. -/
@[simp]
theorem sigmaWeakCollisionKernel_hardSphere_eq (φ : VelSpace3 → ℝ) (v vStar : VelSpace3) :
    sigmaWeakCollisionKernel (sigmaFactorizedKernel 1 hardSphereAngularConst) φ v vStar =
      sigmaWeakCollisionKernel hardSphereKernel3D φ v vStar := by
  simp only [sigmaWeakCollisionKernel_def, sigmaFactorizedKernel_def, Real.rpow_one,
    hardSphereAngularConst_apply, hardSphereKernel3D_def, mul_comm (‖v - vStar‖) (1 / 4 : ℝ)]

/-- Agreement of the factorized hard-sphere weak collision form with `hardSphereKernel3D`. -/
@[simp]
theorem sigmaWeakCollisionForm_hardSphere_eq (u φ : VelSpace3 → ℝ) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel 1 hardSphereAngularConst) u φ =
      sigmaWeakCollisionForm hardSphereKernel3D u φ := by
  simp only [sigmaWeakCollisionForm_def, sigmaWeakCollisionKernel_hardSphere_eq]

/-- Equivalence between `IsEnergyPreservingCutoffSol 1 hardSphereAngularConst` and
`IsEnergyPreservingHardSphereSol`. -/
theorem isEnergyPreservingCutoffSol_hardSphere_iff (f₀ : VelSpace3 → ℝ)
    (f : ℝ → VelSpace3 → ℝ) :
    IsEnergyPreservingCutoffSol 1 hardSphereAngularConst f₀ f ↔
      IsEnergyPreservingHardSphereSol f₀ f := by
  simp only [isEnergyPreservingCutoffSol_iff, isEnergyPreservingHardSphereSol_iff,
    isWeakHomogBoltzmannSol_iff, sigmaWeakCollisionForm_hardSphere_eq]

lemma toSphere_velSpace3_univ :
    (volume : Measure VelSpace3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma map_inner_toSphere_velSpace3 {n : VelSpace3} (hn : ‖n‖ = 1) :
    ((volume : Measure VelSpace3).toSphere).map (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        ⟪n, (σ : VelSpace3)⟫) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  have hdim : 2 ≤ Module.finrank ℝ VelSpace3 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hunif := TauCeti.Probability.map_inner_uniformSphereMeasure hdim n
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show ((3 : ℝ) - 1) / 2 = 1 by norm_num, TauCeti.Probability.betaMeasure_one_one, hn] at hunif
  have haff : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) =
      (fun x : ℝ ↦ (-1 : ℝ) + ((1 : ℝ) - (-1)) * x) := by
    ext x; ring
  rw [haff, TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1),
    TauCeti.Probability.uniformMeasure_eq_smul, show (1 : ℝ) - (-1) = 2 by norm_num,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hunif
  have h_scale : (volume : Measure VelSpace3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure VelSpace3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, toSphere_velSpace3_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_lt_top.ne,
      one_smul]
  rw [h_scale, Measure.map_smul, hunif, smul_smul]
  · congr 1
    rw [← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · exact (continuous_const.inner continuous_subtype_val).aemeasurable

/-- Zonal spherical integration formula on $S^2 \subseteq \mathbb{R}^3$: for every unit vector
$n \in \mathbb{R}^3$ ($\|n\| = 1$) and measurable $g \colon \mathbb{R} \to \mathbb{R}$ with
$\theta \mapsto g(\cos\theta)\sin\theta$ integrable on $(0, \pi)$, the spherical integrand
$\sigma \mapsto g(\langle n, \sigma\rangle)$ is integrable on $S^2$ and
$\int_{S^2} g(\langle n, \sigma\rangle)\,d\sigma =
2\pi \int_0^\pi g(\cos\theta)\sin\theta\,d\theta$. -/
theorem integrable_and_integral_toSphere_zonal {n : VelSpace3} (hn : ‖n‖ = 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume) :
    Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ g ⟪n, (σ : VelSpace3)⟫)
        (volume : Measure VelSpace3).toSphere ∧
      ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
          ∂(volume : Measure VelSpace3).toSphere =
        2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ := by
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 Real.pi) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    (Real.strictAntiOn_cos.mono fun _ (hθ : _ ∈ Ioo (0 : ℝ) Real.pi) ↦ ⟨hθ.1.le, hθ.2.le⟩).injOn
  have h_abs_eq : EqOn (fun θ : ℝ ↦ |-Real.sin θ| • g (Real.cos θ))
      (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) := by
    intro θ hθ
    dsimp only
    rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2), smul_eq_mul, mul_comm]
  have hg_Ioo : IntegrableOn g (Ioo (-1 : ℝ) 1) volume := by
    rw [← image_cos_Ioo_pi,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact hg_int.congr_fun h_abs_eq.symm measurableSet_Ioo
  have h_proj_meas : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫) :=
    continuous_const.inner continuous_subtype_val |>.measurable
  have h_map := map_inner_toSphere_velSpace3 hn
  have hg_map : Integrable g (((volume : Measure VelSpace3).toSphere).map
      (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫)) := by
    rw [h_map]
    exact hg_Ioo.integrable.smul_measure ENNReal.ofReal_lt_top.ne
  refine ⟨hg_map.comp_measurable h_proj_meas, ?_⟩
  rw [← integral_map h_proj_meas.aemeasurable hg_meas.aestronglyMeasurable, h_map,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← image_cos_Ioo_pi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo h_abs_eq,
    intervalIntegral.integral_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-! ### 3. Initial trace, mass conservation, and zero-datum uniqueness -/

lemma IsBoundedC1Vel.lipschitz_of_fderiv_bound {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ)
    {L : ℝ} (hL : ∀ v, ‖fderiv ℝ φ v‖ ≤ L) (x y : VelSpace3) :
    |φ x - φ y| ≤ L * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ ↦ hφ.1.differentiable one_ne_zero v) (fun v _ ↦ hL v) (mem_univ y) (mem_univ x)

lemma isBoundedC1Vel_const (c : ℝ) : IsBoundedC1Vel (fun _ : VelSpace3 ↦ c) :=
  ⟨contDiff_const, ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩

lemma isBoundedC1Vel_of_contDiff_hasCompactSupport {φ : VelSpace3 → ℝ}
    (h_smooth : ContDiff ℝ 1 φ) (h_supp : HasCompactSupport φ) : IsBoundedC1Vel φ := by
  obtain ⟨M, hM⟩ := h_supp.exists_bound_of_continuousOn h_smooth.continuous.continuousOn
  obtain ⟨L, hL⟩ := (h_supp.fderiv ℝ).exists_bound_of_continuousOn
    (h_smooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨h_smooth, ⟨max 0 M, le_max_left _ _, fun v ↦ ?_⟩, ⟨max 0 L, le_max_left _ _, fun v ↦ ?_⟩⟩
  · by_cases hv : v ∈ tsupport φ
    · exact (by simpa [Real.norm_eq_abs] using hM v hv : |φ v| ≤ M).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact le_max_left _ _
  · by_cases hv : v ∈ tsupport (fderiv ℝ φ)
    · exact (hL v hv).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hv, norm_zero]; exact le_max_left _ _

lemma isBoundedC1TimeVel_of_vel {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    IsBoundedC1TimeVel (fun _ v ↦ φ v) := by
  obtain ⟨M, hM0, hM⟩ := hφ.2.1
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  exact ⟨fun _ _ ↦ hφ, ⟨M, hM0, fun _ _ v ↦ hM v⟩, ⟨L, hL0, fun _ _ v ↦ hL v⟩,
    fun _ ↦ differentiableOn_const _, by simpa only [deriv_const] using continuousOn_const,
    ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩⟩

/-- Testing a weak solution against a time-independent test function
$\varphi \in C^1_b(\mathbb{R}^3)$. -/
theorem IsWeakHomogBoltzmannSol.eval_time_independent {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf : IsWeakHomogBoltzmannSol B f₀ f)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ ↦ sigmaWeakCollisionForm B (f τ) φ) volume 0 t ∧
      (∫ v, φ v * f t v) - (∫ v, φ v * f₀ v) =
        ∫ τ in (0 : ℝ)..t, sigmaWeakCollisionForm B (f τ) φ := by
  obtain ⟨_, _, h_int, h_eq⟩ := hf (fun _ v ↦ φ v) (isBoundedC1TimeVel_of_vel hφ) t ht
  simp only [deriv_const, zero_mul, integral_zero, intervalIntegral.integral_zero, zero_add] at h_eq
  exact ⟨h_int, h_eq⟩

/-- Initial-trace pairing identity: for every $\varphi \in C^1_b(\mathbb{R}^3)$,
$\int_{\mathbb{R}^3} \varphi(v) f(0, v)\,dv = \int_{\mathbb{R}^3} \varphi(v) f_0(v)\,dv$. -/
theorem integral_mul_zero_eq_of_isWeakHomogBoltzmannSol {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf : IsWeakHomogBoltzmannSol B f₀ f)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    ∫ v, φ v * f 0 v = ∫ v, φ v * f₀ v := by
  have h := (hf.eval_time_independent hφ le_rfl).2
  rw [intervalIntegral.integral_same] at h
  exact sub_eq_zero.mp h

private lemma abs_normed_bump_conv_le_one_vel (φ : ContDiffBump (0 : VelSpace3))
    {g : VelSpace3 → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ v, |g v| ≤ 1)
    (v : VelSpace3) :
    |(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) v| ≤ 1 := by
  have h_meas_sub : AEStronglyMeasurable (fun y : VelSpace3 ↦ g (v - y)) volume :=
    hg_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume v)
  have h_int_conv : Integrable (fun y : VelSpace3 ↦ φ.normed volume y * g (v - y)) := by
    simpa only [mul_comm] using (φ.integrable_normed (μ := volume)).bdd_mul h_meas_sub
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bdd (v - y))
  have h_conv_eq :
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) v =
        ∫ y, φ.normed volume y * g (v - y) := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [h_conv_eq]
  calc
    |∫ y, φ.normed volume y * g (v - y)|
        ≤ ∫ y, |φ.normed volume y * g (v - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, φ.normed volume y := by
        refine integral_mono h_int_conv.abs (φ.integrable_normed (μ := volume)) fun y ↦ ?_
        have hφ_nn : 0 ≤ φ.normed volume y := φ.nonneg_normed (μ := volume) y
        rw [abs_mul, abs_of_nonneg hφ_nn]
        exact mul_le_of_le_one_right hφ_nn (hg_bdd (v - y))
    _ = 1 := φ.integral_normed (μ := volume)

/-- Almost-everywhere initial-trace identification: if $f$ is a weak solution with initial datum
$f_0 \in L^1(\mathbb{R}^3)$ and $f(0) \in L^1(\mathbb{R}^3)$, then $f(0) = f_0$ almost everywhere
on $\mathbb{R}^3$. -/
theorem ae_eq_at_zero_of_isWeakHomogBoltzmannSol {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf : IsWeakHomogBoltzmannSol B f₀ f)
    (hf₀_int : Integrable f₀) (hf0_int : Integrable (f 0)) :
    f 0 =ᵐ[volume] f₀ := by
  let d : VelSpace3 → ℝ := fun v ↦ f 0 v - f₀ v
  have hd_int : Integrable d := hf0_int.sub hf₀_int
  have hd_orth : ∀ φ : VelSpace3 → ℝ, IsBoundedC1Vel φ → ∫ v, φ v * d v = 0 := by
    intro φ hφ
    obtain ⟨M, _, hM⟩ := hφ.2.1
    have h1 : Integrable (fun v ↦ φ v * f 0 v) :=
      hf0_int.bdd_mul hφ.1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
    have h2 : Integrable (fun v ↦ φ v * f₀ v) :=
      hf₀_int.bdd_mul hφ.1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
    have h_sub : (fun v ↦ φ v * d v) = fun v ↦ φ v * f 0 v - φ v * f₀ v := by
      ext v; dsimp only [d]; ring
    rw [h_sub, integral_sub h1 h2, integral_mul_zero_eq_of_isWeakHomogBoltzmannSol hf hφ, sub_self]
  have h_ball_zero : ∀ R : ℝ, ∫ v in Metric.closedBall (0 : VelSpace3) R, |d v| = 0 := by
    intro R
    let sgn : ℝ → ℝ := fun x ↦ if 0 ≤ x then (1 : ℝ) else -1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    let sR : VelSpace3 → ℝ := (Metric.closedBall (0 : VelSpace3) R).indicator (sgn ∘ d)
    have hsR_meas : AEStronglyMeasurable sR volume :=
      (hsgn_meas.comp_aemeasurable hd_int.aemeasurable).aestronglyMeasurable.indicator
        measurableSet_closedBall
    have hsR_bdd : ∀ v, |sR v| ≤ 1 := by
      intro v
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · simp only [sR, indicator_of_mem hv, Function.comp_apply, sgn]; split_ifs <;> norm_num
      · simp [sR, indicator_of_notMem hv]
    have hsR_int : Integrable sR volume := by
      have h_ind : Integrable ((Metric.closedBall (0 : VelSpace3) R).indicator (fun _ ↦ (1 : ℝ))) :=
        (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : VelSpace3))
          (r := R)).ne).integrable_indicator measurableSet_closedBall
      refine h_ind.mono' hsR_meas (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · rw [indicator_of_mem hv]; exact hsR_bdd v
      · simp [sR, indicator_of_notMem hv]
    have hsR_supp : HasCompactSupport sR :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : VelSpace3) R)
        support_indicator_subset
    let β : ℕ → ContDiffBump (0 : VelSpace3) := fun n ↦
      ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩
    let ψ : ℕ → VelSpace3 → ℝ := fun n ↦
      ((β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] sR)
    have hψ_c1 : ∀ n, IsBoundedC1Vel (ψ n) := fun n ↦
      isBoundedC1Vel_of_contDiff_hasCompactSupport
        ((β n).hasCompactSupport_normed.contDiff_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) ((β n).contDiff_normed (n := 1))
          hsR_int.locallyIntegrable)
        ((β n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsR_supp)
    have hψ_bdd : ∀ n v, |ψ n v| ≤ 1 :=
      fun n v ↦ abs_normed_bump_conv_le_one_vel (β n) hsR_meas hsR_bdd v
    have hψ_ae : ∀ᵐ v ∂volume, Tendsto (fun n ↦ ψ n v) atTop (𝓝 (sR v)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        (by simpa [β] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (Filter.Eventually.of_forall fun n ↦ by
          dsimp only [β]
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hn.ne']; exact le_rfl)
        hsR_int.locallyIntegrable
    have h_lim : Tendsto (fun n ↦ ∫ v, ψ n v * d v) atTop (𝓝 (∫ v, sR v * d v)) :=
      tendsto_integral_of_dominated_convergence (fun v ↦ |d v|)
        (fun n ↦ (hψ_c1 n).1.continuous.aestronglyMeasurable.mul hd_int.aestronglyMeasurable)
        hd_int.abs
        (fun n ↦ Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n v))
        (hψ_ae.mono fun v hv ↦ hv.mul_const (d v))
    have h_target : (∫ v, sR v * d v) = ∫ v in Metric.closedBall (0 : VelSpace3) R, |d v| := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext v
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · simp only [sR, indicator_of_mem hv, Function.comp_apply, sgn]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; ring
      · simp [sR, indicator_of_notMem hv]
    rw [← h_target]
    exact tendsto_nhds_unique h_lim
      (tendsto_const_nhds.congr fun n ↦ (hd_orth (ψ n) (hψ_c1 n)).symm)
  have h_abs_zero : ∫ v, |d v| = 0 := by
    have h_union : (⋃ n : ℕ, Metric.closedBall (0 : VelSpace3) (n : ℝ)) = univ := by
      ext v
      simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖v‖
    have h_tendsto : Tendsto (fun n : ℕ ↦ ∫ v in Metric.closedBall (0 : VelSpace3) (n : ℝ), |d v|)
        atTop (𝓝 (∫ v in univ, |d v|)) := by
      rw [← h_union]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_closedBall)
        (fun m n hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
        hd_int.abs.integrableOn
    rw [← setIntegral_univ]
    exact tendsto_nhds_unique h_tendsto (tendsto_const_nhds.congr fun n ↦ (h_ball_zero n).symm)
  have hd_ae : d =ᵐ[volume] 0 := by
    have h_abs_ae : (fun v ↦ |d v|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦ abs_nonneg _)
        hd_int.abs).mp h_abs_zero
    exact h_abs_ae.mono fun v hv ↦ abs_eq_zero.mp hv
  exact hd_ae.mono fun v hv ↦ sub_eq_zero.mp hv

/-- Exact mass conservation: for every collision kernel $B$, weak solution $f$ with initial datum
$f_0$, and $t \ge 0$, $\int_{\mathbb{R}^3} f(t, v)\,dv = \int_{\mathbb{R}^3} f_0(v)\,dv$. -/
theorem integral_eq_of_isWeakHomogBoltzmannSol {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf : IsWeakHomogBoltzmannSol B f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v, f t v = ∫ v, f₀ v := by
  have h := (hf.eval_time_independent (isBoundedC1Vel_const 1) ht).2
  simp only [one_mul, sigmaWeakCollisionForm_const_right, intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h

/-- Zero-datum uniqueness without assuming kinetic-energy conservation: if $f_0 = 0$ a.e., then any
nonnegative weak solution $f$ with $f(t) \in L^1(\mathbb{R}^3)$ for all $t \ge 0$ satisfies
$f(t) = 0$ a.e. for all $t \ge 0$. -/
theorem ae_eq_zero_of_isWeakHomogBoltzmannSol_zero {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf₀_zero : f₀ =ᵐ[volume] 0)
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) (hf_int : ∀ t ≥ (0 : ℝ), Integrable (f t))
    (hf_sol : IsWeakHomogBoltzmannSol B f₀ f) :
    ∀ t ≥ (0 : ℝ), f t =ᵐ[volume] 0 := by
  intro t ht
  have h_mass : ∫ v, f t v = 0 := by
    rw [integral_eq_of_isWeakHomogBoltzmannSol hf_sol ht, integral_congr_ae hf₀_zero]
    simp
  exact (integral_eq_zero_iff_of_nonneg_ae (hf_nn t ht) (hf_int t ht)).mp h_mass

/-! ### 4. Sharpness counterexamples for nonnegativity and finite second moments -/

private lemma memWeightedVelL1_indicator_of_subset_ball {s : Set VelSpace3} {R : ℝ}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Metric.ball (0 : VelSpace3) R) (p : ℝ) :
    MemWeightedVelL1 p (s.indicator (fun _ : VelSpace3 ↦ (1 : ℝ))) := by
  rw [memWeightedVelL1_iff]
  have hs_fin : volume s ≠ ⊤ := ((measure_mono hs_sub).trans_lt measure_ball_lt_top).ne
  have h_int : Integrable (s.indicator (fun _ : VelSpace3 ↦ (1 : ℝ))) :=
    (integrableOn_const hs_fin).integrable_indicator hs_meas
  set M : ℝ := max 1 ((1 + R ^ 2) ^ (p / 2))
  have h_eq : (fun v : VelSpace3 ↦ s.indicator (fun _ ↦ (1 : ℝ)) v * velPolyWeight p v) =
      fun v ↦ (s.indicator (velPolyWeight p) v) * s.indicator (fun _ ↦ (1 : ℝ)) v := by
    ext v; by_cases hv : v ∈ s <;> simp [hv]
  rw [h_eq]
  refine h_int.bdd_mul (c := M)
    ((measurable_velPolyWeight p).indicator hs_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hv : v ∈ s
  · rw [indicator_of_mem hv, abs_of_pos (velPolyWeight_pos p v)]
    rcases le_total 0 p with hp0 | hp0
    · have hvR : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs_sub hv
      have h_sq : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hvR.le 2
      have h_w : velPolyWeight p v ≤ (1 + R ^ 2) ^ (p / 2) := by
        rw [velPolyWeight_def]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (div_nonneg hp0 zero_le_two)
      exact h_w.trans (le_max_right _ _)
    · exact (by simpa using velPolyWeight_mono hp0 v : velPolyWeight p v ≤ 1).trans
        (le_max_left _ _)
  · rw [indicator_of_notMem hv, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- Sharpness of nonnegativity for kinetic-energy uniqueness: there exists a compactly supported
signed profile $g \in \bigcap_{p \in \mathbb{R}} L^1_p(\mathbb{R}^3)$ with $E(g) = 0$,
$\int_{\mathbb{R}^3} |g(v)|\,dv > 0$, and $\neg (g =_{\mathrm{a.e.}} 0)$. -/
theorem exists_signed_velKineticEnergy_eq_zero_not_ae_zero :
    ∃ g : VelSpace3 → ℝ,
      HasCompactSupport g ∧
        (∀ p : ℝ, MemWeightedVelL1 p g) ∧
        velKineticEnergy g = 0 ∧
        0 < ∫ v, |g v| ∧
        ¬ (g =ᵐ[volume] 0) := by
  set B₁ : Set VelSpace3 := Metric.ball (0 : VelSpace3) 1
  set B₂ : Set VelSpace3 := Metric.ball (0 : VelSpace3) 2 \ Metric.ball (0 : VelSpace3) 1
  have hB₁_meas : MeasurableSet B₁ := measurableSet_ball
  have hB₂_meas : MeasurableSet B₂ := measurableSet_ball.diff measurableSet_ball
  have hB₁_sub : B₁ ⊆ Metric.ball (0 : VelSpace3) 2 := Metric.ball_subset_ball one_le_two
  have hB₂_sub : B₂ ⊆ Metric.ball (0 : VelSpace3) 2 := sdiff_subset
  set g₁ : VelSpace3 → ℝ := B₁.indicator (fun _ ↦ (1 : ℝ))
  set g₂ : VelSpace3 → ℝ := B₂.indicator (fun _ ↦ (1 : ℝ))
  have hg₁_mem : ∀ p : ℝ, MemWeightedVelL1 p g₁ :=
    memWeightedVelL1_indicator_of_subset_ball hB₁_meas hB₁_sub
  have hg₂_mem : ∀ p : ℝ, MemWeightedVelL1 p g₂ :=
    memWeightedVelL1_indicator_of_subset_ball hB₂_meas hB₂_sub
  set E₁ : ℝ := velKineticEnergy g₁
  set E₂ : ℝ := velKineticEnergy g₂
  have _hE₁_pos : 0 < E₁ := by
    rw [show E₁ = ∫ v, ‖v‖ ^ 2 * g₁ v from velKineticEnergy_def g₁,
      integral_pos_iff_support_of_nonneg
        (fun v ↦ mul_nonneg (sq_nonneg ‖v‖) (indicator_nonneg (fun _ _ ↦ zero_le_one) v))
        ((hg₁_mem 2).integrable_mul_norm_sq le_rfl)]
    set v₁ : VelSpace3 := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hv₁_norm : ‖v₁‖ = 1 / 2 := by simp [v₁]
    have h_sub : Metric.ball v₁ (1 / 4 : ℝ) ⊆ Function.support (fun v ↦ ‖v‖ ^ 2 * g₁ v) := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv_lt : ‖v‖ < 1 := by
        have htri : ‖v‖ ≤ ‖v - v₁‖ + ‖v₁‖ := by simpa using norm_add_le (v - v₁) v₁
        linarith
      have hv_pos : 0 < ‖v‖ := by
        have htri : ‖v₁‖ - ‖v‖ ≤ ‖v - v₁‖ := by
          have := norm_sub_norm_le v₁ v; rwa [norm_sub_rev] at this
        linarith
      have hv_B₁ : v ∈ B₁ := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hv_lt
      simp only [Function.mem_support, g₁, indicator_of_mem hv_B₁, mul_one]
      exact pow_ne_zero 2 hv_pos.ne'
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
      (measure_mono h_sub)
  have hE₂_pos : 0 < E₂ := by
    rw [show E₂ = ∫ v, ‖v‖ ^ 2 * g₂ v from velKineticEnergy_def g₂,
      integral_pos_iff_support_of_nonneg
        (fun v ↦ mul_nonneg (sq_nonneg ‖v‖) (indicator_nonneg (fun _ _ ↦ zero_le_one) v))
        ((hg₂_mem 2).integrable_mul_norm_sq le_rfl)]
    set v₂ : VelSpace3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    have hv₂_norm : ‖v₂‖ = 3 / 2 := by simp [v₂]
    have h_sub : Metric.ball v₂ (1 / 4 : ℝ) ⊆ Function.support (fun v ↦ ‖v‖ ^ 2 * g₂ v) := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv_lt : ‖v‖ < 2 := by
        have htri : ‖v‖ ≤ ‖v - v₂‖ + ‖v₂‖ := by simpa using norm_add_le (v - v₂) v₂
        linarith
      have hv_ge : 1 ≤ ‖v‖ := by
        have htri : ‖v₂‖ - ‖v‖ ≤ ‖v - v₂‖ := by
          have := norm_sub_norm_le v₂ v; rwa [norm_sub_rev] at this
        linarith
      have hv_B₂ : v ∈ B₂ := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hv_lt, by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hv_ge⟩
      simp only [Function.mem_support, g₂, indicator_of_mem hv_B₂, mul_one]
      exact pow_ne_zero 2 (by linarith)
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
      (measure_mono h_sub)
  set g : VelSpace3 → ℝ := E₂ • g₁ - E₁ • g₂
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : VelSpace3) 2) ?_
    intro v hv
    simp only [Function.mem_support, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
    by_contra hv_out
    have hv_not_ball : v ∉ Metric.ball (0 : VelSpace3) 2 :=
      fun h ↦ hv_out (Metric.ball_subset_closedBall h)
    have hv1 : v ∉ B₁ := fun h ↦ hv_not_ball (hB₁_sub h)
    have hv2 : v ∉ B₂ := fun h ↦ hv_not_ball (hB₂_sub h)
    simp [g₁, g₂, hv1, hv2] at hv
  have hg_mem : ∀ p : ℝ, MemWeightedVelL1 p g := by
    intro p
    have h1 : Integrable (fun v ↦ g₁ v * velPolyWeight p v) :=
      (memWeightedVelL1_iff p g₁).mp (hg₁_mem p)
    have h2 : Integrable (fun v ↦ g₂ v * velPolyWeight p v) :=
      (memWeightedVelL1_iff p g₂).mp (hg₂_mem p)
    rw [memWeightedVelL1_iff]
    refine ((h1.const_mul E₂).sub (h2.const_mul E₁)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg_kin : velKineticEnergy g = 0 := by
    rw [velKineticEnergy_def]
    have h_int₁ : Integrable (fun v ↦ E₂ * (‖v‖ ^ 2 * g₁ v)) :=
      ((hg₁_mem 2).integrable_mul_norm_sq le_rfl).const_mul E₂
    have h_int₂ : Integrable (fun v ↦ E₁ * (‖v‖ ^ 2 * g₂ v)) :=
      ((hg₂_mem 2).integrable_mul_norm_sq le_rfl).const_mul E₁
    have h_eq : (fun v ↦ ‖v‖ ^ 2 * g v) =
        fun v ↦ E₂ * (‖v‖ ^ 2 * g₁ v) - E₁ * (‖v‖ ^ 2 * g₂ v) := by
      ext v; simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq, integral_sub h_int₁ h_int₂, integral_const_mul, integral_const_mul,
      ← velKineticEnergy_def g₁, ← velKineticEnergy_def g₂]
    change E₂ * E₁ - E₁ * E₂ = 0
    ring
  have hg_L1_pos : 0 < ∫ v, |g v| := by
    have h_int_abs : Integrable (fun v ↦ |g v|) := ((hg_mem 0).integrable le_rfl).abs
    have h_vol_pos : 0 < volume.real B₁ :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
        (measure_ball_lt_top (μ := volume) (x := (0 : VelSpace3)) (r := 1)).ne
    have h_lower : E₂ * volume.real B₁ ≤ ∫ v, |g v| := by
      calc
        E₂ * volume.real B₁ = ∫ _ in B₁, E₂ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ = ∫ v in B₁, |g v| := by
          refine setIntegral_congr_fun hB₁_meas fun v hv ↦ ?_
          have hv2 : v ∉ B₂ := fun h ↦ h.2 hv
          simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g₁, g₂,
            indicator_of_mem hv, indicator_of_notMem hv2, mul_one, mul_zero, sub_zero,
            abs_of_pos hE₂_pos]
        _ ≤ ∫ v, |g v| :=
          setIntegral_le_integral h_int_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact lt_of_lt_of_le (mul_pos hE₂_pos h_vol_pos) h_lower
  have hg_not_ae : ¬ (g =ᵐ[volume] 0) := by
    intro h_ae
    have h_zero : ∫ v, |g v| = 0 := by
      rw [← integral_zero (μ := volume) (α := VelSpace3) (G := ℝ)]
      exact integral_congr_ae (h_ae.mono fun v hv ↦ by simp [hv])
    linarith
  exact ⟨g, hg_supp, hg_mem, hg_kin, hg_L1_pos, hg_not_ae⟩

/-- Algebraic decay benchmark profile $f_0(v) = (1 + \|v\|^2)^{-9/4}$ on $\mathbb{R}^3$. -/
def invNineFourthsVelProfile (v : VelSpace3) : ℝ :=
  (1 + ‖v‖ ^ 2) ^ (-(9 / 4 : ℝ))

lemma invNineFourthsVelProfile_def (v : VelSpace3) :
    invNineFourthsVelProfile v = (1 + ‖v‖ ^ 2) ^ (-(9 / 4 : ℝ)) := by rfl

lemma invNineFourthsVelProfile_pos (v : VelSpace3) : 0 < invNineFourthsVelProfile v :=
  Real.rpow_pos_of_pos (by positivity) _

lemma memWeightedVelL1_invNineFourthsVelProfile {q : ℝ} (hq : q < 3 / 2) :
    MemWeightedVelL1 q invNineFourthsVelProfile := by
  rw [memWeightedVelL1_iff]
  have hdim : (Module.finrank ℝ VelSpace3 : ℝ) < 9 / 2 - q := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := VelSpace3) (μ := volume) hdim).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [invNineFourthsVelProfile]
  rw [velPolyWeight_def, ← Real.rpow_add (by positivity)]
  congr 1
  ring

lemma hasFiniteVelEntropy_invNineFourthsVelProfile :
    HasFiniteVelEntropy invNineFourthsVelProfile := by
  rw [hasFiniteVelEntropy_iff]
  have hdim : (Module.finrank ℝ VelSpace3 : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have h_dom : Integrable (fun v : VelSpace3 ↦ 9 * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (E := VelSpace3) (μ := volume) hdim).const_mul 9
  have h_cont : Continuous (fun v : VelSpace3 ↦
      invNineFourthsVelProfile v * Real.log (invNineFourthsVelProfile v)) := by
    have h_pos_cont : Continuous invNineFourthsVelProfile :=
      Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
        (fun _ ↦ Or.inl (by positivity))
    exact h_pos_cont.mul (h_pos_cont.log fun v ↦ (invNineFourthsVelProfile_pos v).ne')
  refine h_dom.mono' h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [invNineFourthsVelProfile]
  set b : ℝ := 1 + ‖v‖ ^ 2
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (sq_nonneg ‖v‖)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  rw [Real.log_rpow hb_pos, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hb_pos _), abs_of_neg (by norm_num : -(9 / 4 : ℝ) < 0),
    neg_neg, abs_of_nonneg (Real.log_nonneg hb1)]
  have h_log_le : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have hx_pos : 0 < b ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hb_pos _
    have h1 := Real.log_le_sub_one_of_pos hx_pos
    rw [Real.log_rpow hb_pos] at h1
    linarith
  calc
    b ^ (-(9 / 4 : ℝ)) * (9 / 4 * Real.log b)
      ≤ b ^ (-(9 / 4 : ℝ)) * (9 / 4 * (4 * b ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_le (by norm_num))
          (Real.rpow_pos_of_pos hb_pos _).le
    _ = 9 * (b ^ (-(9 / 4 : ℝ)) * b ^ (1 / 4 : ℝ)) := by ring
    _ = 9 * b ^ (-(4 : ℝ) / 2) := by
        rw [← Real.rpow_add hb_pos]
        congr 2; norm_num

lemma not_memWeightedVelL1_two_invNineFourthsVelProfile :
    ¬ MemWeightedVelL1 2 invNineFourthsVelProfile := by
  intro hf2
  rw [memWeightedVelL1_iff] at hf2
  have h_eq : (fun v : VelSpace3 ↦ invNineFourthsVelProfile v * velPolyWeight 2 v) =
      fun v ↦ (1 + ‖v‖ ^ 2) ^ (-(5 / 4 : ℝ)) := by
    ext v
    have hb_pos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    rw [invNineFourthsVelProfile, velPolyWeight_two,
      show (1 + ‖v‖ ^ 2) ^ (-(9 / 4 : ℝ)) * (1 + ‖v‖ ^ 2) =
        (1 + ‖v‖ ^ 2) ^ (-(9 / 4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hb_pos]
    congr 1; norm_num
  rw [h_eq] at hf2
  have h_ball_pos : 0 < volume.real (Metric.ball (0 : VelSpace3) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : VelSpace3)) (r := 1)).ne
  set c : ℝ := volume.real (Metric.ball (0 : VelSpace3) 1)
  set c₂ : ℝ := (2 : ℝ) ^ (-(5 / 2 : ℝ)) * c
  have hc₂_pos : 0 < c₂ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h_ball_pos
  set I : ℝ := ∫ v : VelSpace3, (1 + ‖v‖ ^ 2) ^ (-(5 / 4 : ℝ))
  set M : ℝ := (|I| + 1) / c₂
  have hM_pos : 0 < M := div_pos (by positivity) hc₂_pos
  set R : ℝ := max 1 (M ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h_ball_vol : volume.real (Metric.ball (0 : VelSpace3) R) = R ^ 3 * c := by
    rw [Measure.real, Measure.addHaar_ball_of_pos volume (0 : VelSpace3) hR_pos,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have h_lower : c₂ * √R ≤ I := by
    have h_const_val : ((2 * R) ^ 2) ^ (-(5 / 4 : ℝ)) * (R ^ 3 * c) = c₂ * √R := by
      have h2R_pos : 0 < 2 * R := by positivity
      rw [← Real.rpow_natCast (2 * R) 2, Nat.cast_ofNat, ← Real.rpow_mul h2R_pos.le,
        show (2 : ℝ) * -(5 / 4 : ℝ) = -(5 / 2 : ℝ) by norm_num,
        Real.mul_rpow zero_le_two hR_pos.le,
        show R ^ 3 = R ^ (3 : ℝ) by norm_cast,
        show (2 : ℝ) ^ (-(5 / 2 : ℝ)) * R ^ (-(5 / 2 : ℝ)) * (R ^ (3 : ℝ) * c) =
          c₂ * (R ^ (-(5 / 2 : ℝ)) * R ^ (3 : ℝ)) by dsimp only [c₂]; ring,
        ← Real.rpow_add hR_pos, show -(5 / 2 : ℝ) + 3 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    calc
      c₂ * √R = ((2 * R) ^ 2) ^ (-(5 / 4 : ℝ)) * (R ^ 3 * c) := h_const_val.symm
      _ = ∫ _ in Metric.ball (0 : VelSpace3) R, ((2 * R) ^ 2) ^ (-(5 / 4 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, h_ball_vol, mul_comm]
      _ ≤ ∫ v in Metric.ball (0 : VelSpace3) R, (1 + ‖v‖ ^ 2) ^ (-(5 / 4 : ℝ)) := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hf2.integrableOn measurableSet_ball fun v hv ↦ ?_
          rw [Metric.mem_ball, dist_zero_right] at hv
          have h_sq : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv.le 2
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
      _ ≤ I := setIntegral_le_integral hf2 (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hM_le : M ≤ √R := by
    calc M = √(M ^ 2) := (Real.sqrt_sq hM_pos.le).symm
      _ ≤ √R := Real.sqrt_le_sqrt (le_max_right _ _)
  have h_gt : |I| + 1 ≤ c₂ * √R := by
    calc |I| + 1 = c₂ * M := by dsimp only [M]; field_simp [hc₂_pos.ne']
      _ ≤ c₂ * √R := mul_le_mul_of_nonneg_left hM_le hc₂_pos.le
  linarith [le_abs_self I]

lemma not_integrable_norm_sq_mul_invNineFourthsVelProfile :
    ¬ Integrable (fun v : VelSpace3 ↦ ‖v‖ ^ 2 * invNineFourthsVelProfile v) := by
  intro h_sq
  have h0 : Integrable invNineFourthsVelProfile :=
    (memWeightedVelL1_invNineFourthsVelProfile (q := 0) (by norm_num)).integrable le_rfl
  apply not_memWeightedVelL1_two_invNineFourthsVelProfile
  rw [memWeightedVelL1_iff]
  refine (h0.add h_sq).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [velPolyWeight_two]
  ring

/-- Sharpness of $f_0 \in L^1_2(\mathbb{R}^3)$ for kinetic-energy conservation: there exists a
strictly positive profile $f_0 \in \bigcap_{q < 3/2} L^1_q(\mathbb{R}^3)$ (in particular
$f_0 \in L^1_{11/9}(\mathbb{R}^3)$) with finite Boltzmann entropy such that
$f_0 \notin L^1_2(\mathbb{R}^3)$, $v \mapsto \|v\|^2 f_0(v)$ is not integrable on $\mathbb{R}^3$,
and no trajectory $f$ preserves kinetic energy relative to $f_0$. -/
theorem exists_pos_memWeightedVelL1_hasFiniteVelEntropy_not_integrable_norm_sq :
    ∃ f₀ : VelSpace3 → ℝ,
      (∀ v, 0 < f₀ v) ∧
        (∀ q < (3 / 2 : ℝ), MemWeightedVelL1 q f₀) ∧
        MemWeightedVelL1 (11 / 9) f₀ ∧
        HasFiniteVelEntropy f₀ ∧
        ¬ MemWeightedVelL1 2 f₀ ∧
        ¬ Integrable (fun v ↦ ‖v‖ ^ 2 * f₀ v) ∧
        ∀ f : ℝ → VelSpace3 → ℝ, ¬ PreservesVelKineticEnergy f₀ f :=
  ⟨invNineFourthsVelProfile,
    invNineFourthsVelProfile_pos,
    fun _ hq ↦ memWeightedVelL1_invNineFourthsVelProfile hq,
    memWeightedVelL1_invNineFourthsVelProfile (by norm_num),
    hasFiniteVelEntropy_invNineFourthsVelProfile,
    not_memWeightedVelL1_two_invNineFourthsVelProfile,
    not_integrable_norm_sq_mul_invNineFourthsVelProfile,
    fun _ hf ↦ not_integrable_norm_sq_mul_invNineFourthsVelProfile hf.1⟩

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
