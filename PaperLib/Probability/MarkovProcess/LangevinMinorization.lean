module

public import PaperLib.Probability.Diffusion.EulerMaruyamaLangevin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Uniform Small-Set Minorization for Euler--Maruyama ULA Kernels

This module establishes a uniform-in-$N$ Doeblin small-set minorization for iterated
Unadjusted Langevin Algorithm (ULA) Markov kernels on $\mathbb{R}^d$ with globally $L$-Lipschitz
drift `g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` under standard Lean axioms,
building on the canonical one-step transition density `ProbabilityTheory.ulaDensity` from
`PaperLib.Probability.Diffusion.EulerMaruyamaLangevin`:

1. **Gaussian identification, bridge factorization, and Girsanov ratio**
   (`PaperLib.ProbabilityTheory.multivariateGaussian_eq_withDensity_ulaDensity`,
   `PaperLib.ProbabilityTheory.ulaDensity_zero_mul_ulaDensity_zero`,
   `PaperLib.ProbabilityTheory.ulaDensity_eq_zero_mul_exp`): identification of
   `multivariateGaussian (x - h • g x) ((2 * h) • 1)` with `ulaDensity d g h x`, one-step
   Gaussian completing-the-square bridge identity, and exact one-step Girsanov density ratio
   relative to zero drift.
2. **Recursive transition density lower bound**
   (`PaperLib.ProbabilityTheory.ulaDensityLowerBound`,
   `PaperLib.ProbabilityTheory.withDensity_ulaDensityLowerBound_le_kernel_pow`):
   inductive one-variable Jensen lower bound on the $m$-step kernel $(\kappa_h)^m(x, \cdot)$ for
   any kernel with step-$h$ transition density `ulaDensity d g h`, for every $m \ge 1$ and $h > 0$.
3. **Uniform-in-$N$ density lower bound and small-set minorization**
   (`PaperLib.ProbabilityTheory.withDensity_uniform_le_kernel_pow`,
   `PaperLib.ProbabilityTheory.exists_minorization_ulaKernel_pow_of_withDensity`):
   specialization at $m = N + 1$, $h = 1/(N+1)$ yielding an $N$-independent transition density
   lower bound and a uniform Doeblin minorization on every closed ball `Metric.closedBall xStar R₀`.
-/

public section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gaussian identification, bridge identity, and Girsanov ratio for `ulaDensity` -/

section DensityAndBridge

/-- Identification of the isotropic Gaussian `multivariateGaussian (x - h • g x) ((2 * h) • 1)`
with the canonical Lebesgue density `ulaDensity d g h x` for $0 < h$. -/
theorem multivariateGaussian_eq_withDensity_ulaDensity {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian (x - h • g x) ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensity d g h x y)) := by
  have h2h : 0 < 2 * h := by positivity
  have hpos : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul h2h
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hpos (x - h • g x)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, ulaDensity_def]
  refine congrArg ENNReal.ofReal ?_
  have hdet : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (2 * h) ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hinv : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ h2h.ne', one_smul]
  have hsub : y - (x - h • g x) = y - x + h • g x := by abel
  have hquad : ⟪y - (x - h • g x),
      ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (y - (x - h • g x))⟫_ℝ =
      (2 * h)⁻¹ * ‖y - x + h • g x‖ ^ 2 := by
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (y - x + h • g x) =
        y - x + h • g x := by
      simp [Matrix.toEuclideanLin]
    rw [hinv, hsub, map_smul, LinearMap.smul_apply, hone,
      inner_smul_right, real_inner_self_eq_norm_sq]
  dsimp only
  rw [Fintype.card_fin, hdet, hquad]
  congr 1
  · rw [← Real.rpow_natCast (2 * h) d, ← Real.rpow_mul h2h.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 from by ring,
      ← Real.mul_rpow (by positivity) h2h.le]
    congr 1; ring
  · congr 1; field_simp; ring

/-- One-step Gaussian completing-the-square identity for the zero-drift ULA heat kernel density
$\phi_{2t}(y - x) = (4\pi t)^{-d/2} \exp(-\|y - x\|^2 / (4t))$. -/
theorem ulaDensity_zero_mul_ulaDensity_zero {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (x y z : EuclideanSpace ℝ (Fin d)) :
    ulaDensity d (fun _ ↦ 0) t₁ x z * ulaDensity d (fun _ ↦ 0) t₂ z y =
      ulaDensity d (fun _ ↦ 0) (t₁ + t₂) x y *
        ulaDensity d (fun _ ↦ 0) (t₁ * t₂ / (t₁ + t₂))
          ((t₂ / (t₁ + t₂)) • x + (t₁ / (t₁ + t₂)) • y) z := by
  have ht12 : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  have hts : 0 < t₁ * t₂ / (t₁ + t₂) := div_pos (mul_pos ht₁ ht₂) ht12
  simp only [ulaDensity_def, smul_zero, add_zero]
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  · rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  · congr 1
    set u : EuclideanSpace ℝ (Fin d) := z - x
    set v : EuclideanSpace ℝ (Fin d) := y - z
    have hyx : y - x = u + v := by simp only [u, v]; abel
    have hzm : z - ((t₂ / (t₁ + t₂)) • x + (t₁ / (t₁ + t₂)) • y) =
        (t₁ + t₂)⁻¹ • (t₂ • u - t₁ • v) := by
      ext i; simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
    have hnorm_m :
        ‖z - ((t₂ / (t₁ + t₂)) • x + (t₁ / (t₁ + t₂)) • y)‖ ^ 2 =
          (t₁ + t₂)⁻¹ ^ 2 * ‖t₂ • u - t₁ • v‖ ^ 2 := by
      rw [hzm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht12), mul_pow]
    rw [hyx, hnorm_m, norm_add_sq_real u v, norm_sub_sq_real (t₂ • u) (t₁ • v),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₂, abs_of_pos ht₁,
      inner_smul_left, inner_smul_right, conj_trivial]
    field_simp
    ring

/-- One-step Girsanov density ratio factoring `ulaDensity d g h x y` relative to the
zero-drift Gaussian density `ulaDensity d (fun _ ↦ 0) h x y`. -/
theorem ulaDensity_eq_zero_mul_exp {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ulaDensity d g h x y =
      ulaDensity d (fun _ ↦ 0) h x y *
        Real.exp (-(1 / 2 : ℝ) * ⟪g x, y - x⟫_ℝ - (h / 4) * ‖g x‖ ^ 2) := by
  simp only [ulaDensity_def, smul_zero, add_zero]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hh, inner_smul_right,
    real_inner_comm (y - x) (g x)]
  field_simp
  ring

private lemma jensen_exp_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Integrable f ρ)
    (hexp : Integrable (fun z ↦ Real.exp (f z)) ρ) :
    Real.exp (∫ z, f z ∂ρ) ≤ ∫ z, Real.exp (f z) ∂ρ := by
  set M : ℝ := ∫ z, f z ∂ρ
  have hpt : ∀ z : α, Real.exp M * (1 + (f z - M)) ≤ Real.exp (f z) := fun z ↦ by
    have h1 := Real.add_one_le_exp (f z - M)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg M)
    rw [← Real.exp_add, add_sub_cancel] at h2
    linarith
  have hsub_int : Integrable (fun z ↦ f z - M) ρ := hf.sub (integrable_const M)
  have hint_lhs : Integrable (fun z ↦ Real.exp M * (1 + (f z - M))) ρ :=
    ((integrable_const (1 : ℝ)).add hsub_int).const_mul (Real.exp M)
  have hmono := integral_mono hint_lhs hexp hpt
  have hlhs_eq : (∫ z, Real.exp M * (1 + (f z - M)) ∂ρ) = Real.exp M := by
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hsub_int,
      integral_sub hf (integrable_const M)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, M, sub_self, add_zero, mul_one]
  linarith

private lemma gaussian_bridge_integrals {d : ℕ} {t : ℝ} (ht : 0 < t)
    (μ x y v : EuclideanSpace ℝ (Fin d)) :
    let ρ : Measure (EuclideanSpace ℝ (Fin d)) :=
      multivariateGaussian μ ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ))
    Integrable (fun z ↦ ⟪v, z - x⟫_ℝ) ρ ∧
    Integrable (fun z ↦ ‖y - z‖ ^ 2) ρ ∧
    (∫ z, ⟪v, z - x⟫_ℝ ∂ρ) = ⟪v, μ - x⟫_ℝ ∧
    (∫ z, ‖y - z‖ ^ 2 ∂ρ) = ‖y - μ‖ ^ 2 + 2 * (d : ℝ) * t := by
  intro ρ
  let γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ μ + Real.sqrt (2 * t) • WithLp.toLp 2 w
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_meas : AEMeasurable φ γ := hφ_cont.measurable.aemeasurable
  have hρ_map : ρ = γ.map φ := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d))
      (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
      μ (Real.sqrt (2 * t))
    have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    simp only [smul_zero, add_zero, hsq] at hmap
    rw [show ρ = multivariateGaussian μ ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) from rfl,
      ← hmap, TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d)),
      Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
    rfl
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1)
  have hcoord1 : ∀ i : Fin d, Integrable (fun w : Fin d → ℝ ↦ w i) γ := fun i ↦
    ((memLp_id_gaussianReal (1 : ℝ≥0)).comp_measurePreserving (hmp i)).integrable le_rfl
  have hcoord2 : ∀ i : Fin d, Integrable (fun w : Fin d → ℝ ↦ w i ^ 2) γ := fun i ↦
    ((memLp_id_gaussianReal (2 : ℝ≥0)).comp_measurePreserving (hmp i)).integrable_sq
  have hint_inner_γ : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun w : Fin d → ℝ ↦ ⟪u, WithLp.toLp 2 w⟫_ℝ) γ ∧
      (∫ w : Fin d → ℝ, ⟪u, WithLp.toLp 2 w⟫_ℝ ∂γ) = 0 := fun u ↦ by
    have heq : (fun w : Fin d → ℝ ↦ ⟪u, WithLp.toLp 2 w⟫_ℝ) =
        fun w ↦ ∑ i : Fin d, w i * u i := funext fun w ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [heq]
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hcoord1 i).mul_const (u i), ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord1 i).mul_const (u i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_mul_const]
    have hi0 : (∫ w : Fin d → ℝ, w i ∂γ) = 0 := by
      have h := integral_map (μ := γ) (hmp i).measurable.aemeasurable
        (f := fun r : ℝ ↦ r) (by fun_prop)
      rw [(hmp i).map_eq] at h
      simpa [integral_id_gaussianReal] using h.symm
    rw [hi0, zero_mul]
  have hint_norm2_γ : Integrable (fun w : Fin d → ℝ ↦ ‖WithLp.toLp 2 w‖ ^ 2) γ ∧
      (∫ w : Fin d → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 ∂γ) = (d : ℝ) := by
    have heq : (fun w : Fin d → ℝ ↦ ‖WithLp.toLp 2 w‖ ^ 2) =
        fun w ↦ ∑ i : Fin d, w i ^ 2 := funext fun w ↦ by
      simp [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hcoord2 i, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord2 i]
    have hi2 : ∀ i : Fin d, (∫ w : Fin d → ℝ, w i ^ 2 ∂γ) = 1 := fun i ↦ by
      have h := integral_map (μ := γ) (hmp i).measurable.aemeasurable
        (f := fun r : ℝ ↦ r ^ 2) (by fun_prop)
      rw [(hmp i).map_eq] at h
      have hsq : (∫ r : ℝ, r ^ 2 ∂gaussianReal (0 : ℝ) 1) = 1 := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal (0 : ℝ) (1 : ℝ≥0)
      simpa only [Function.eval] using h.symm.trans hsq
    simp [hi2]
  have hlin_eq : (fun w : Fin d → ℝ ↦ ⟪v, φ w - x⟫_ℝ) =
      fun w ↦ ⟪v, μ - x⟫_ℝ + Real.sqrt (2 * t) * ⟪v, WithLp.toLp 2 w⟫_ℝ := funext fun w ↦ by
    simp only [φ]
    rw [show μ + Real.sqrt (2 * t) • WithLp.toLp 2 w - x =
        (μ - x) + Real.sqrt (2 * t) • WithLp.toLp 2 w from by abel,
      inner_add_right, inner_smul_right]
  have hint_lin_γ : Integrable (fun w : Fin d → ℝ ↦ ⟪v, φ w - x⟫_ℝ) γ := by
    rw [hlin_eq]
    exact (integrable_const _).add ((hint_inner_γ v).1.const_mul _)
  have hint_lin : Integrable (fun z ↦ ⟪v, z - x⟫_ℝ) ρ := by
    rw [hρ_map, integrable_map_measure (by fun_prop) hφ_meas]
    exact hint_lin_γ
  have hI_lin : (∫ z, ⟪v, z - x⟫_ℝ ∂ρ) = ⟪v, μ - x⟫_ℝ := by
    rw [hρ_map, integral_map hφ_meas (by fun_prop), hlin_eq,
      integral_add (integrable_const _) ((hint_inner_γ v).1.const_mul _),
      integral_const_mul, (hint_inner_γ v).2, integral_const, probReal_univ, one_smul]
    ring
  have hsq_eq : (fun w : Fin d → ℝ ↦ ‖y - φ w‖ ^ 2) =
      fun w ↦ ‖y - μ‖ ^ 2 - (2 * Real.sqrt (2 * t)) * ⟪y - μ, WithLp.toLp 2 w⟫_ℝ +
        (2 * t) * ‖WithLp.toLp 2 w‖ ^ 2 := funext fun w ↦ by
    simp only [φ]
    rw [show y - (μ + Real.sqrt (2 * t) • WithLp.toLp 2 w) =
        (y - μ) - Real.sqrt (2 * t) • WithLp.toLp 2 w from by abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsub_int : Integrable (fun w : Fin d → ℝ ↦
      ‖y - μ‖ ^ 2 - (2 * Real.sqrt (2 * t)) * ⟪y - μ, WithLp.toLp 2 w⟫_ℝ) γ :=
    (integrable_const _).sub ((hint_inner_γ (y - μ)).1.const_mul _)
  have hint_sq_γ : Integrable (fun w : Fin d → ℝ ↦ ‖y - φ w‖ ^ 2) γ := by
    rw [hsq_eq]
    exact hsub_int.add (hint_norm2_γ.1.const_mul _)
  have hint_sq : Integrable (fun z ↦ ‖y - z‖ ^ 2) ρ := by
    rw [hρ_map, integrable_map_measure (by fun_prop) hφ_meas]
    exact hint_sq_γ
  have hI_sq : (∫ z, ‖y - z‖ ^ 2 ∂ρ) = ‖y - μ‖ ^ 2 + 2 * (d : ℝ) * t := by
    rw [hρ_map, integral_map hφ_meas (by fun_prop), hsq_eq,
      integral_add hsub_int (hint_norm2_γ.1.const_mul _),
      integral_sub (integrable_const _) ((hint_inner_γ (y - μ)).1.const_mul _),
      integral_const_mul, integral_const_mul, (hint_inner_γ (y - μ)).2, hint_norm2_γ.2,
      integral_const, probReal_univ, one_smul]
    ring
  exact ⟨hint_lin, hint_sq, hI_lin, hI_sq⟩

end DensityAndBridge

/-! ### 2. Recursive transition density lower bound for iterated ULA kernels -/

section RecursiveDensityBound

/-- Explicit quantitative lower bound for the $m$-step ULA transition density with drift `g`,
Lipschitz constant `L`, and step size `h`:
$$
\phi_{2 m h}(y - x) \exp\!\left(
  -\tfrac{1}{2}\langle g(y), y - x\rangle
  - \left(\tfrac{L}{2} + \tfrac{m h L^2}{2}\right)\|y - x\|^2
  - \tfrac{m h}{2}\|g(y)\|^2
  - d m h L - d (m h)^2 L^2
\right).
$$ -/
noncomputable def ulaDensityLowerBound (d : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0) (m : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ulaDensity d (fun _ ↦ 0) ((m : ℝ) * h) x y *
    Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ
      - (((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) * ‖y - x‖ ^ 2
        + ((m : ℝ) / 2) * h * ‖g y‖ ^ 2
        + ((d : ℝ) * (m : ℝ) * h * (L : ℝ) + (d : ℝ) * ((m : ℝ) * h) ^ 2 * (L : ℝ) ^ 2)))

/-- Definitional expansion of `ProbabilityTheory.ulaDensityLowerBound`. -/
lemma ulaDensityLowerBound_def (d : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0) (m : ℕ) (h : ℝ) :
    ulaDensityLowerBound d g L m h = fun x y ↦
      ulaDensity d (fun _ ↦ 0) ((m : ℝ) * h) x y *
        Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ
          - (((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) * ‖y - x‖ ^ 2
            + ((m : ℝ) / 2) * h * ‖g y‖ ^ 2
            + ((d : ℝ) * (m : ℝ) * h * (L : ℝ) +
                (d : ℝ) * ((m : ℝ) * h) ^ 2 * (L : ℝ) ^ 2))) := by
  rfl

/-- Strict positivity of `ProbabilityTheory.ulaDensityLowerBound` for $m \ge 1$ and $h > 0$. -/
lemma ulaDensityLowerBound_pos {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0) {m : ℕ} (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < ulaDensityLowerBound d g L m h x y := by
  rw [ulaDensityLowerBound_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact mul_pos (ulaDensity_pos _ (mul_pos hm_pos hh) x y) (Real.exp_pos _)

private lemma measurable_ulaDensityLowerBound {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (L : ℝ≥0)
    (m : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (ulaDensityLowerBound d g L m h)) := by
  have hcont : Continuous (Function.uncurry (ulaDensityLowerBound d g L m h)) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ulaDensity d (fun _ ↦ 0) ((m : ℝ) * h) p.1 p.2) := by
      simp only [ulaDensity_def, smul_zero, add_zero]; fun_prop
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪g p.2, p.2 - p.1⟫_ℝ
          - (((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) * ‖p.2 - p.1‖ ^ 2
            + ((m : ℝ) / 2) * h * ‖g p.2‖ ^ 2
            + ((d : ℝ) * (m : ℝ) * h * (L : ℝ) +
                (d : ℝ) * ((m : ℝ) * h) ^ 2 * (L : ℝ) ^ 2)))) := by
      fun_prop
    exact h1.mul h2
  exact hcont.measurable

private lemma lip_sq_drift_bound {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖g x‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * ‖y - x‖ ^ 2 + 2 * ‖g y‖ ^ 2 := by
  have hdiff : ‖g x - g y‖ ≤ (L : ℝ) * ‖y - x‖ := by
    have := hlip.dist_le_mul x y
    simpa only [dist_eq_norm, norm_sub_rev x y] using this
  have htri : ‖g x‖ ≤ ‖g x - g y‖ + ‖g y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g x - g y) (g y)
  have h1 : ‖g x‖ ^ 2 ≤ (‖g x - g y‖ + ‖g y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : ‖g x - g y‖ ^ 2 ≤ ((L : ℝ) * ‖y - x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  nlinarith [sq_nonneg (‖g x - g y‖ - ‖g y‖)]

private lemma ulaDensityLowerBound_one_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    ulaDensityLowerBound d g L 1 h x y ≤ ulaDensity d g h x y := by
  rw [ulaDensityLowerBound_def, ulaDensity_eq_zero_mul_exp g hh x y]
  simp only [Nat.cast_one, one_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (ulaDensity_nonneg _ hh.le x y)
  have hinner : ⟪g x, y - x⟫_ℝ = ⟪g y, y - x⟫_ℝ + ⟪g x - g y, y - x⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hdiff : ‖g x - g y‖ ≤ (L : ℝ) * ‖y - x‖ := by
    have := hlip.dist_le_mul x y
    simpa only [dist_eq_norm, norm_sub_rev x y] using this
  have hcs : ⟪g x - g y, y - x⟫_ℝ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
    calc ⟪g x - g y, y - x⟫_ℝ
        ≤ ‖g x - g y‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = (L : ℝ) * ‖y - x‖ ^ 2 := by ring
  have hgx := lip_sq_drift_bound hlip x y
  have hc_nn : 0 ≤ (d : ℝ) * h * (L : ℝ) + (d : ℝ) * h ^ 2 * (L : ℝ) ^ 2 := by positivity
  rw [hinner]
  nlinarith

private lemma ulaDensityLowerBound_step_lintegral {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (ulaDensityLowerBound d g L (m + 1) h x y) ≤
      ∫⁻ z, ENNReal.ofReal (ulaDensity d g h x z * ulaDensityLowerBound d g L m h z y)
        := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have ht2 : 0 < (m : ℝ) * h := mul_pos hm_pos hh
  have hts : 0 < (m : ℝ) / ((m : ℝ) + 1) * h := mul_pos (div_pos hm_pos hm1_pos) hh
  set a_m : ℝ := (L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2
  set b_m : ℝ := (m : ℝ) / 2
  set c_m : ℝ := (d : ℝ) * (m : ℝ) * h * (L : ℝ) + (d : ℝ) * ((m : ℝ) * h) ^ 2 * (L : ℝ) ^ 2
  set tStar : ℝ := (m : ℝ) / ((m : ℝ) + 1) * h
  set μ : EuclideanSpace ℝ (Fin d) :=
    ((m : ℝ) / ((m : ℝ) + 1)) • x + (1 / ((m : ℝ) + 1)) • y
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian μ ((2 * tStar) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (1 / 2 : ℝ) * ⟪g x - g y, z - x⟫_ℝ + (h / 4) * ‖g x‖ ^ 2 +
      (a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2 + c_m)
  have hbridge_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      ulaDensity d g h x z * ulaDensityLowerBound d g L m h z y =
        (ulaDensity d (fun _ ↦ 0) (((m + 1 : ℕ) : ℝ) * h) x y *
          Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ)) *
          (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) := fun z ↦ by
    rw [ulaDensity_eq_zero_mul_exp g hh x z, ulaDensityLowerBound_def]
    have hmul := ulaDensity_zero_mul_ulaDensity_zero hh ht2 x y z
    have ht_sum : h + (m : ℝ) * h = ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have ht_star_eq : h * ((m : ℝ) * h) / (h + (m : ℝ) * h) = tStar := by
      simp only [tStar]; field_simp; ring
    have hμ_eq : ((m : ℝ) * h / (h + (m : ℝ) * h)) • x +
        (h / (h + (m : ℝ) * h)) • y = μ := by
      simp only [μ]
      congr 1 <;> congr 1 <;> (field_simp; ring)
    rw [ht_star_eq, hμ_eq, ht_sum] at hmul
    have hexp_eq :
        -(1 / 2 : ℝ) * ⟪g x, z - x⟫_ℝ - (h / 4) * ‖g x‖ ^ 2 +
          (-(1 / 2 : ℝ) * ⟪g y, y - z⟫_ℝ -
            (a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2 + c_m)) =
        -(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ + (-u z) := by
      have hsplit : ⟪g x, z - x⟫_ℝ + ⟪g y, y - z⟫_ℝ =
          ⟪g y, y - x⟫_ℝ + ⟪g x - g y, z - x⟫_ℝ := by
        have h1 : ⟪g x, z - x⟫_ℝ = ⟪g y, z - x⟫_ℝ + ⟪g x - g y, z - x⟫_ℝ := by
          rw [← inner_add_left, add_sub_cancel]
        have h2 : ⟪g y, z - x⟫_ℝ + ⟪g y, y - z⟫_ℝ = ⟪g y, y - x⟫_ℝ := by
          rw [← inner_add_right, show (z - x) + (y - z) = y - x from by abel]
        linarith
      simp only [u]
      linarith
    calc ulaDensity d (fun _ ↦ 0) h x z *
          Real.exp (-(1 / 2 : ℝ) * ⟪g x, z - x⟫_ℝ - (h / 4) * ‖g x‖ ^ 2) *
          (ulaDensity d (fun _ ↦ 0) ((m : ℝ) * h) z y *
            Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - z⟫_ℝ -
              (a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2 + c_m)))
        = (ulaDensity d (fun _ ↦ 0) h x z *
            ulaDensity d (fun _ ↦ 0) ((m : ℝ) * h) z y) *
            Real.exp (-(1 / 2 : ℝ) * ⟪g x, z - x⟫_ℝ - (h / 4) * ‖g x‖ ^ 2 +
              (-(1 / 2 : ℝ) * ⟪g y, y - z⟫_ℝ -
                (a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2 + c_m))) := by
          rw [Real.exp_add]; ring
      _ = (ulaDensity d (fun _ ↦ 0) (((m + 1 : ℕ) : ℝ) * h) x y *
            ulaDensity d (fun _ ↦ 0) tStar μ z) *
            (Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ) * Real.exp (-u z)) := by
          rw [hmul, hexp_eq, Real.exp_add]
      _ = _ := by ring
  have hneg_u_le : ∀ z : EuclideanSpace ℝ (Fin d), -u z ≤ (3 * (L : ℝ) / 4) * ‖y - x‖ ^ 2 := by
    intro z
    have hdiff : ‖g x - g y‖ ≤ (L : ℝ) * ‖y - x‖ := by
      have := hlip.dist_le_mul x y
      simpa only [dist_eq_norm, norm_sub_rev x y] using this
    have htri : ‖z - x‖ ≤ ‖y - z‖ + ‖y - x‖ := by
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ = ‖y - z‖ + ‖y - x‖ := by rw [norm_sub_rev]
    have hcs : -(1 / 2 : ℝ) * ⟪g x - g y, z - x⟫_ℝ ≤
        (L : ℝ) / 2 * ‖y - x‖ * (‖y - z‖ + ‖y - x‖) := by
      have h1 : |⟪g x - g y, z - x⟫_ℝ| ≤ ‖g x - g y‖ * ‖z - x‖ := abs_real_inner_le_norm _ _
      have h2 : ‖g x - g y‖ * ‖z - x‖ ≤ ((L : ℝ) * ‖y - x‖) * (‖y - z‖ + ‖y - x‖) :=
        mul_le_mul hdiff htri (norm_nonneg _) (by positivity)
      have h3 := neg_le_abs (⟪g x - g y, z - x⟫_ℝ)
      linarith
    have hyoung : (L : ℝ) / 2 * ‖y - x‖ * ‖y - z‖ ≤
        (L : ℝ) / 4 * ‖y - z‖ ^ 2 + (L : ℝ) / 4 * ‖y - x‖ ^ 2 := by
      have hsq : 0 ≤ (L : ℝ) / 4 * (‖y - z‖ - ‖y - x‖) ^ 2 := by positivity
      linarith
    have ham_ge : (L : ℝ) / 4 ≤ a_m := by
      have : 0 ≤ (m : ℝ) * h * (L : ℝ) ^ 2 / 2 := by positivity
      have : 0 ≤ (L : ℝ) := L.coe_nonneg
      simp only [a_m]; linarith
    have hnn1 : 0 ≤ (h / 4) * ‖g x‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ b_m * h * ‖g y‖ ^ 2 := by positivity
    have hnn3 : 0 ≤ c_m := by positivity
    have hquad : (L : ℝ) / 4 * ‖y - z‖ ^ 2 ≤ a_m * ‖y - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ham_ge (sq_nonneg _)
    simp only [u]
    nlinarith
  have hbg := gaussian_bridge_integrals hts μ x y (g x - g y)
  have hint_u : Integrable u ρ := by
    have h1 := hbg.1.const_mul (1 / 2 : ℝ)
    have h2 := hbg.2.1.const_mul a_m
    exact ((h1.add (integrable_const _)).add
      ((h2.add (integrable_const _)).add (integrable_const _)))
  have hint_exp : Integrable (fun z ↦ Real.exp (-u z)) ρ := by
    refine (integrable_const (Real.exp ((3 * (L : ℝ) / 4) * ‖y - x‖ ^ 2))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (hneg_u_le z)
  have hμ_sub_x : μ - x = (1 / ((m : ℝ) + 1)) • (y - x) := by
    ext i; simp only [μ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  have hy_sub_μ : y - μ = ((m : ℝ) / ((m : ℝ) + 1)) • (y - x) := by
    ext i; simp only [μ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  have hIu_eq : (∫ z, u z ∂ρ) =
      (1 / (2 * ((m : ℝ) + 1))) * ⟪g x - g y, y - x⟫_ℝ + (h / 4) * ‖g x‖ ^ 2 +
        (a_m * (((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * ‖y - x‖ ^ 2 + 2 * (d : ℝ) * tStar) +
          b_m * h * ‖g y‖ ^ 2 + c_m) := by
    have h1 := hbg.1.const_mul (1 / 2 : ℝ)
    have h2 := hbg.2.1.const_mul a_m
    have h3 : Integrable (fun z ↦ a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2) ρ :=
      h2.add (integrable_const _)
    have h4 : Integrable (fun z ↦ (1 / 2 : ℝ) * ⟪g x - g y, z - x⟫_ℝ + (h / 4) * ‖g x‖ ^ 2) ρ :=
      h1.add (integrable_const _)
    have h5 : Integrable (fun z ↦ a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2 + c_m) ρ :=
      h3.add (integrable_const _)
    change (∫ z, ((1 / 2 : ℝ) * ⟪g x - g y, z - x⟫_ℝ + (h / 4) * ‖g x‖ ^ 2) +
        ((a_m * ‖y - z‖ ^ 2 + b_m * h * ‖g y‖ ^ 2) + c_m) ∂ρ) = _
    rw [integral_add h4 h5,
      integral_add h1 (integrable_const _),
      integral_add h3 (integrable_const _),
      integral_add h2 (integrable_const _),
      integral_const_mul (1 / 2 : ℝ), integral_const_mul a_m, hbg.2.2.1, hbg.2.2.2]
    simp only [integral_const, probReal_univ, one_smul, hμ_sub_x, hy_sub_μ,
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hm_pos hm1_pos), mul_pow]
    field_simp
  set F_next : ℝ :=
    ((L : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * h * (L : ℝ) ^ 2 / 2) * ‖y - x‖ ^ 2 +
      (((m + 1 : ℕ) : ℝ) / 2) * h * ‖g y‖ ^ 2 +
      ((d : ℝ) * ((m + 1 : ℕ) : ℝ) * h * (L : ℝ) +
        (d : ℝ) * (((m + 1 : ℕ) : ℝ) * h) ^ 2 * (L : ℝ) ^ 2)
  have hIu_le : (∫ z, u z ∂ρ) ≤ F_next := by
    rw [hIu_eq]
    have hdiff : ‖g x - g y‖ ≤ (L : ℝ) * ‖y - x‖ := by
      have := hlip.dist_le_mul x y
      simpa only [dist_eq_norm, norm_sub_rev x y] using this
    have hcs : ⟪g x - g y, y - x⟫_ℝ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
      calc ⟪g x - g y, y - x⟫_ℝ
          ≤ ‖g x - g y‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ ≤ ((L : ℝ) * ‖y - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
        _ = (L : ℝ) * ‖y - x‖ ^ 2 := by ring
    have hlin_le : (1 / (2 * ((m : ℝ) + 1))) * ⟪g x - g y, y - x⟫_ℝ ≤
        ((L : ℝ) / (2 * ((m : ℝ) + 1))) * ‖y - x‖ ^ 2 := by
      have hpos : 0 ≤ 1 / (2 * ((m : ℝ) + 1)) := by positivity
      calc (1 / (2 * ((m : ℝ) + 1))) * ⟪g x - g y, y - x⟫_ℝ
          ≤ (1 / (2 * ((m : ℝ) + 1))) * ((L : ℝ) * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hpos
        _ = ((L : ℝ) / (2 * ((m : ℝ) + 1))) * ‖y - x‖ ^ 2 := by ring
    have hgx := lip_sq_drift_bound hlip x y
    have ha_le : a_m * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 + (L : ℝ) / (2 * ((m : ℝ) + 1)) +
        h * (L : ℝ) ^ 2 / 2 ≤ (L : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * h * (L : ℝ) ^ 2 / 2 := by
      simp only [a_m, Nat.cast_add, Nat.cast_one]
      have hL_nn : 0 ≤ (L : ℝ) := L.coe_nonneg
      have hm1_sq : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      rw [← sub_nonneg]
      have hident :
          ((L : ℝ) / 2 + ((m : ℝ) + 1) * h * (L : ℝ) ^ 2 / 2) -
            (((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 +
              (L : ℝ) / (2 * ((m : ℝ) + 1)) + h * (L : ℝ) ^ 2 / 2) =
          ((L : ℝ) * (m : ℝ) + h * (L : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 + (m : ℝ))) /
            (2 * ((m : ℝ) + 1) ^ 2) := by
        field_simp; ring
      rw [hident]; positivity
    have hc_le : c_m + a_m * (2 * (d : ℝ) * tStar) ≤
        (d : ℝ) * ((m + 1 : ℕ) : ℝ) * h * (L : ℝ) +
          (d : ℝ) * (((m + 1 : ℕ) : ℝ) * h) ^ 2 * (L : ℝ) ^ 2 := by
      simp only [a_m, c_m, tStar, Nat.cast_add, Nat.cast_one]
      have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1_pos).mpr (by linarith)
      have ha_nn : 0 ≤ (L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2 := by positivity
      have hstep1 : ((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) *
          (2 * (d : ℝ) * ((m : ℝ) / ((m : ℝ) + 1) * h)) ≤
          ((L : ℝ) / 2 + (m : ℝ) * h * (L : ℝ) ^ 2 / 2) * (2 * (d : ℝ) * h) := by
        have h1 : 2 * (d : ℝ) * ((m : ℝ) / ((m : ℝ) + 1) * h) ≤ 2 * (d : ℝ) * h := by
          have : (m : ℝ) / ((m : ℝ) + 1) * h ≤ 1 * h := mul_le_mul_of_nonneg_right hfrac hh.le
          have hd_nn : 0 ≤ 2 * (d : ℝ) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_left h1 ha_nn
      have hstep2 : 0 ≤ (d : ℝ) * ((m : ℝ) + 1) * h ^ 2 * (L : ℝ) ^ 2 := by positivity
      nlinarith
    have hb_eq : b_m * h + (h / 2) = (((m + 1 : ℕ) : ℝ) / 2) * h := by
      simp only [b_m, Nat.cast_add, Nat.cast_one]; ring
    have hnorm_le := mul_le_mul_of_nonneg_right ha_le (sq_nonneg ‖y - x‖)
    simp only [F_next]
    nlinarith
  have hjensen : Real.exp (-F_next) ≤ ∫ z, Real.exp (-u z) ∂ρ := by
    calc Real.exp (-F_next)
        ≤ Real.exp (-(∫ z, u z ∂ρ)) := Real.exp_le_exp.mpr (neg_le_neg hIu_le)
      _ = Real.exp (∫ z, -u z ∂ρ) := by rw [integral_neg]
      _ ≤ ∫ z, Real.exp (-u z) ∂ρ := jensen_exp_le hint_u.neg hint_exp
  have hm_bridge : Measurable (fun z ↦ ENNReal.ofReal
      (ulaDensity d (fun _ ↦ 0) tStar μ z)) :=
    ((measurable_ulaDensity measurable_const tStar).comp
      (Measurable.prodMk measurable_const measurable_id)).ennreal_ofReal
  have hm_exp : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (-u z))) :=
    (show Continuous (fun z ↦ Real.exp (-u z)) by fun_prop).measurable.ennreal_ofReal
  have hρ_dens : ρ = volume.withDensity
      (fun z ↦ ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z)) := by
    have h := multivariateGaussian_eq_withDensity_ulaDensity
      (d := d) (fun _ ↦ 0) hts μ
    simpa only [smul_zero, sub_zero] using h
  have hlint_bridge :
      ENNReal.ofReal (Real.exp (-F_next)) ≤
        ∫⁻ z, ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) := by
    calc ENNReal.ofReal (Real.exp (-F_next))
        ≤ ENNReal.ofReal (∫ z, Real.exp (-u z) ∂ρ) := ENNReal.ofReal_le_ofReal hjensen
      _ = ∫⁻ z, ENNReal.ofReal (Real.exp (-u z)) ∂ρ :=
          ofReal_integral_eq_lintegral_ofReal hint_exp
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      _ = ∫⁻ z, ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z) *
            ENNReal.ofReal (Real.exp (-u z)) := by
          rw [hρ_dens, lintegral_withDensity_eq_lintegral_mul volume hm_bridge hm_exp]
          rfl
      _ = ∫⁻ z, ENNReal.ofReal
            (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) := by
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_mul (ulaDensity_nonneg _ hts.le μ z)]
  set P : ℝ := ulaDensity d (fun _ ↦ 0) (((m + 1 : ℕ) : ℝ) * h) x y *
    Real.exp (-(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ)
  have hP_nn : 0 ≤ P :=
    mul_nonneg (ulaDensity_nonneg _ (by positivity) x y) (Real.exp_nonneg _)
  have hlb_eq : ulaDensityLowerBound d g L (m + 1) h x y = P * Real.exp (-F_next) := by
    rw [ulaDensityLowerBound_def]
    simp only [P, F_next]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    congr 2
  have hm_integrand : Measurable (fun z ↦
      ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z))) := by
    have hcont : Continuous (fun z ↦
        ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) := by
      simp only [ulaDensity_def, smul_zero, add_zero, u]; fun_prop
    exact hcont.measurable.ennreal_ofReal
  calc ENNReal.ofReal (ulaDensityLowerBound d g L (m + 1) h x y)
      = ENNReal.ofReal P * ENNReal.ofReal (Real.exp (-F_next)) := by
        rw [hlb_eq, ENNReal.ofReal_mul hP_nn]
    _ ≤ ENNReal.ofReal P *
          ∫⁻ z, ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) :=
        by gcongr
    _ = ∫⁻ z, ENNReal.ofReal P *
          ENNReal.ofReal (ulaDensity d (fun _ ↦ 0) tStar μ z * Real.exp (-u z)) :=
        (lintegral_const_mul _ hm_integrand).symm
    _ = ∫⁻ z, ENNReal.ofReal
          (ulaDensity d g h x z * ulaDensityLowerBound d g L m h z y) := by
        refine lintegral_congr fun z ↦ ?_
        rw [← ENNReal.ofReal_mul hP_nn, hbridge_eq z]

private lemma measurable_ulaDensity_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z ↦ ENNReal.ofReal (ulaDensity d g h x z)) := by
  have hcont : Continuous (fun z ↦ ulaDensity d g h x z) := by
    simp only [ulaDensity_def]; fun_prop
  exact hcont.measurable.ennreal_ofReal

private lemma measurable_ulaDensityLowerBound_apply {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (L : ℝ≥0)
    (m : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ ENNReal.ofReal (ulaDensityLowerBound d g L m h z y)) := by
  have hcont : Continuous (fun y ↦ ulaDensityLowerBound d g L m h z y) := by
    simp only [ulaDensityLowerBound_def, ulaDensity_def, smul_zero, add_zero]; fun_prop
  exact hcont.measurable.ennreal_ofReal

private lemma measurable_ula_prod_lb {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (L : ℝ≥0)
    (m : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry fun z y ↦
      ENNReal.ofReal (ulaDensity d g h x z * ulaDensityLowerBound d g L m h z y)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ulaDensity d g h x p.1) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ulaDensity d g h x p.1) := by
      simp only [ulaDensity_def]; fun_prop
    exact hcont.measurable
  exact (h1.mul (measurable_ulaDensityLowerBound hg L m h)).ennreal_ofReal

/-- Inductive transition density lower bound for the $m$-step iterate `κ ^ m` of any kernel
`κ` whose one-step transition density is `ulaDensity d g h`, for every globally
$L$-Lipschitz drift `g`, every $m \ge 1$, and every step size $h > 0$. -/
theorem withDensity_ulaDensityLowerBound_le_kernel_pow {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {h : ℝ} (hh : 0 < h)
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hκ : ∀ x : EuclideanSpace ℝ (Fin d),
      κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensity d g h x y)))
    {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin d)) :
    volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensityLowerBound d g L m h x y)) ≤
      (κ ^ m) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k generalizing x with
  | zero =>
    simp only [zero_add, pow_one, hκ x]
    exact withDensity_mono (Filter.Eventually.of_forall fun y ↦
      ENNReal.ofReal_le_ofReal (ulaDensityLowerBound_one_le hlip hh x y))
  | succ k ih =>
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [withDensity_apply _ hs]
    have hpow : (κ ^ (k + 1 + 1)) x s = ∫⁻ z, (κ ^ (k + 1)) z s ∂κ x := by
      have h1 : k + 1 + 1 = 1 + (k + 1) := by omega
      rw [h1, Kernel.pow_add_apply_eq_lintegral _ 1 (k + 1) x hs, pow_one]
    rw [hpow]
    have hm_ula := measurable_ulaDensity_apply g h x
    have hm_lb_unc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ulaDensityLowerBound d g L (k + 1) h p.1 p.2)) :=
      (measurable_ulaDensityLowerBound hlip.continuous L (k + 1) h).ennreal_ofReal
    have hm_inner : Measurable (fun z ↦
        ∫⁻ y in s, ENNReal.ofReal (ulaDensityLowerBound d g L (k + 1) h z y)) :=
      hm_lb_unc.lintegral_prod_right'
    have hm_prod := measurable_ula_prod_lb hlip.continuous L (k + 1) h x
    calc ∫⁻ y in s, ENNReal.ofReal (ulaDensityLowerBound d g L (k + 1 + 1) h x y)
        ≤ ∫⁻ y in s, ∫⁻ z, ENNReal.ofReal
            (ulaDensity d g h x z * ulaDensityLowerBound d g L (k + 1) h z y) :=
          setLIntegral_mono' hs fun y _ ↦
            ulaDensityLowerBound_step_lintegral hlip (Nat.succ_le_succ (Nat.zero_le k)) hh x y
      _ = ∫⁻ z, ∫⁻ y in s, ENNReal.ofReal
            (ulaDensity d g h x z * ulaDensityLowerBound d g L (k + 1) h z y) :=
          (MeasureTheory.lintegral_lintegral_swap hm_prod.aemeasurable).symm
      _ = ∫⁻ z, ENNReal.ofReal (ulaDensity d g h x z) *
            ∫⁻ y in s, ENNReal.ofReal (ulaDensityLowerBound d g L (k + 1) h z y) := by
          refine lintegral_congr fun z ↦ ?_
          rw [← lintegral_const_mul _
            (measurable_ulaDensityLowerBound_apply hlip.continuous L (k + 1) h z)]
          refine lintegral_congr fun y ↦ ?_
          exact ENNReal.ofReal_mul (ulaDensity_nonneg g hh.le x z)
      _ = ∫⁻ z, (∫⁻ y in s, ENNReal.ofReal (ulaDensityLowerBound d g L (k + 1) h z y)) ∂κ x := by
          rw [hκ x, lintegral_withDensity_eq_lintegral_mul volume hm_ula hm_inner]
          rfl
      _ ≤ ∫⁻ z, (κ ^ (k + 1)) z s ∂κ x := by
          refine lintegral_mono fun z ↦ ?_
          have hz := ih z (Nat.succ_le_succ (Nat.zero_le k))
          rw [← withDensity_apply _ hs]
          exact Measure.le_iff'.mp hz s

end RecursiveDensityBound

/-! ### 3. Uniform-in-N density lower bound and small-set Doeblin minorization -/

section UniformMinorization

/-- Uniform-in-$N$ transition density lower bound for `(κ ^ (N + 1)) x` at unit horizon
$(N + 1) \cdot h = 1$ when `κ` has ULA transition density at step size $h = 1 / (N + 1)$. -/
theorem withDensity_uniform_le_kernel_pow {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (N : ℕ) {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hκ : ∀ x : EuclideanSpace ℝ (Fin d),
      κ x = volume.withDensity (fun y ↦
        ENNReal.ofReal (ulaDensity d g (1 / ((N + 1 : ℕ) : ℝ)) x y)))
    (x : EuclideanSpace ℝ (Fin d)) :
    volume.withDensity (fun y ↦ ENNReal.ofReal
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / 4 - (1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ -
          ((L : ℝ) + (L : ℝ) ^ 2) / 2 * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖g y‖ ^ 2 -
          (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2)))) ≤
      (κ ^ (N + 1)) x := by
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < 1 / ((N + 1 : ℕ) : ℝ) := div_pos zero_lt_one hN1_pos
  have hmh : ((N + 1 : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) = 1 := by field_simp
  refine (withDensity_mono (Filter.Eventually.of_forall fun y ↦ ENNReal.ofReal_le_ofReal ?_)).trans
    (withDensity_ulaDensityLowerBound_le_kernel_pow hlip hh_pos hκ
      (Nat.succ_le_succ (Nat.zero_le N)) x)
  rw [ulaDensityLowerBound_def, ulaDensity_def]
  simp only [smul_zero, add_zero, Nat.succ_eq_add_one, hmh, mul_one]
  rw [mul_assoc ((4 * Real.pi) ^ (-(d : ℝ) / 2)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
  have hcs : -(1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ ≤ -(1 / 2 : ℝ) * ⟪g y, y - x⟫_ℝ := by
    have := real_inner_le_norm (g y) (y - x)
    linarith
  have hbh : ((N + 1 : ℕ) : ℝ) / 2 * (1 / ((N + 1 : ℕ) : ℝ)) = 1 / 2 := by field_simp
  have hdh : (d : ℝ) * ((N + 1 : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) = (d : ℝ) := by
    rw [mul_assoc, hmh, mul_one]
  rw [hbh, hdh]
  linarith

/-- Uniform-in-$N$ Doeblin small-set minorization for any family `κ : ℝ → Kernel (Euc d) (Euc d)`
of ULA transition kernels with step-$h$ Lebesgue density `ulaDensity d g h` on any closed
ball `Metric.closedBall xStar R₀` ($R_0 \ge 0$,
  $d > 0$) for any globally $L$-Lipschitz drift `g`. -/
theorem exists_minorization_ulaKernel_pow_of_withDensity {d : ℕ} (hd : 0 < d)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {κ : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hκ : ∀ {h : ℝ}, 0 < h → ∀ x : EuclideanSpace ℝ (Fin d),
      κ h x = volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensity d g h x y)))
    (xStar : EuclideanSpace ℝ (Fin d)) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ (α : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      0 < α ∧ IsProbabilityMeasure ν ∧
      ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)), x ∈ Metric.closedBall xStar R₀ →
        ENNReal.ofReal α • ν ≤ (κ (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar 1
  have hB₁_meas : MeasurableSet B₁ := Metric.isClosed_closedBall.measurableSet
  have hvol_pos : 0 < volume B₁ := Metric.measure_closedBall_pos volume xStar zero_lt_one
  have hvol_lt : volume B₁ < ⊤ := MeasureTheory.measure_closedBall_lt_top
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume B₁)⁻¹ • volume.restrict B₁
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne⟩
  set M_x : ℝ := R₀ + 1
  set M_g : ℝ := ‖g xStar‖ + (L : ℝ)
  set c₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    Real.exp (-M_x ^ 2 / 4 - (1 / 2 : ℝ) * M_g * M_x -
      ((L : ℝ) + (L : ℝ) ^ 2) / 2 * M_x ^ 2 - (1 / 2 : ℝ) * M_g ^ 2 -
      (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hvol_real_pos : 0 < (volume B₁).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hα_pos : 0 < c₀ * (volume B₁).toReal := mul_pos hc₀_pos hvol_real_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨c₀ * (volume B₁).toReal, ν, hα_pos, hν_prob, fun N x hx ↦ ?_⟩
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have hdist_x : ‖x - xStar‖ ≤ R₀ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hc₀_le : ∀ y ∈ B₁, c₀ ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / 4 - (1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ -
          ((L : ℝ) + (L : ℝ) ^ 2) / 2 * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖g y‖ ^ 2 -
          (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2)) := fun y hy ↦ by
    have hdist_y : ‖y - xStar‖ ≤ 1 := by
      simpa only [B₁, Metric.mem_closedBall, dist_eq_norm] using hy
    have hyx_le : ‖y - x‖ ≤ M_x := by
      calc ‖y - x‖ = ‖(y - xStar) - (x - xStar)‖ := by congr 1; abel
        _ ≤ ‖y - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
        _ ≤ 1 + R₀ := add_le_add hdist_y hdist_x
        _ = M_x := by simp only [M_x]; ring
    have hgy_le : ‖g y‖ ≤ M_g := by
      have hlip_y : ‖g y - g xStar‖ ≤ (L : ℝ) * ‖y - xStar‖ := by
        simpa only [dist_eq_norm] using hlip.dist_le_mul y xStar
      calc ‖g y‖ = ‖(g y - g xStar) + g xStar‖ := by congr 1; abel
        _ ≤ ‖g y - g xStar‖ + ‖g xStar‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * 1 + ‖g xStar‖ := by
            have := mul_le_mul_of_nonneg_left hdist_y L.coe_nonneg
            linarith
        _ = M_g := by simp only [M_g]; ring
    have hyx_sq : ‖y - x‖ ^ 2 ≤ M_x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx_le 2
    have hgy_sq : ‖g y‖ ^ 2 ≤ M_g ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgy_le 2
    have hprod : ‖g y‖ * ‖y - x‖ ≤ M_g * M_x :=
      mul_le_mul hgy_le hyx_le (norm_nonneg _) (by positivity)
    have hcoeff_nn : 0 ≤ ((L : ℝ) + (L : ℝ) ^ 2) / 2 := by positivity
    have hMx_pos : 0 ≤ M_x := by linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
    nlinarith [hd_pos, hMx_pos]
  have hsmul_eq : (ENNReal.ofReal (c₀ * (volume B₁).toReal) • ν) s =
      ENNReal.ofReal c₀ * volume (s ∩ B₁) := by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    rw [ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_toReal hvol_lt.ne, mul_assoc,
      ← mul_assoc (volume B₁), ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne, one_mul]
  rw [hsmul_eq]
  have hh_pos : 0 < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  calc ENNReal.ofReal c₀ * volume (s ∩ B₁)
      = ∫⁻ _ in s ∩ B₁, ENNReal.ofReal c₀ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in s ∩ B₁, ENNReal.ofReal
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / 4 - (1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ -
              ((L : ℝ) + (L : ℝ) ^ 2) / 2 * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖g y‖ ^ 2 -
              (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2))) :=
        setLIntegral_mono' (hs.inter hB₁_meas) fun y hy ↦ ENNReal.ofReal_le_ofReal (hc₀_le y hy.2)
    _ ≤ ∫⁻ y in s, ENNReal.ofReal
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / 4 - (1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ -
              ((L : ℝ) + (L : ℝ) ^ 2) / 2 * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖g y‖ ^ 2 -
              (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2))) :=
        lintegral_mono_set inter_subset_left
    _ = (volume.withDensity (fun y ↦ ENNReal.ofReal
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / 4 - (1 / 2 : ℝ) * ‖g y‖ * ‖y - x‖ -
              ((L : ℝ) + (L : ℝ) ^ 2) / 2 * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖g y‖ ^ 2 -
              (d : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2))))) s := (withDensity_apply _ hs).symm
    _ ≤ (κ (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x s :=
        Measure.le_iff'.mp (withDensity_uniform_le_kernel_pow hlip N (hκ hh_pos) x) s

end UniformMinorization

end PaperLib.ProbabilityTheory
