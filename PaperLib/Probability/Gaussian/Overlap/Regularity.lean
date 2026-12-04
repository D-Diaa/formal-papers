module

public import PaperLib.Probability.Gaussian.Overlap.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Distributions.Fernique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Monotonicity and Quadratic-Constant Lipschitz Regularity of Gaussian Overlap Correlations

This module proves that for every finite index set $\iota$ and every $L$-Lipschitz observable
$A : \mathbb{R}^\iota \to \mathbb{R}^N$ ($L \ge 0$), the Gaussian overlap correlation functionals
$\Gamma_f$ (for scalar $L$-Lipschitz $f : \mathbb{R}^\iota \to \mathbb{R}$) and $\chi_A$ (for
vector $L$-Lipschitz $A : \mathbb{R}^\iota \to \mathbb{R}^N$) satisfy the two-sided increment
bound $0 \le \chi_A(\tau_1) - \chi_A(\tau_2) \le L^2 (\tau_2 - \tau_1)$ for all
$0 \le \tau_1 \le \tau_2 \le 1$, and are therefore non-increasing, $L^2$-Lipschitz, continuous,
and nonnegative on $[0, 1]$.

The proof avoids infinite-dimensional Hermite chaos and Rademacher's theorem by combining:
1. A three-Gaussian half-angle rotational factorization giving $\psi_h(\theta) \ge 0$ for bounded
   continuous $h$ and $\theta \in [0, \pi / 2]$.
2. Coordinatewise Gaussian integration by parts and rotational differentiation yielding
   $\psi_f'(\theta) = -\sin\theta \sum_{i \in \iota} \psi_{\partial_i f}(\theta)$ for bounded
   $C^1$ functions with bounded Fréchet derivative.
3. Smooth Lipschitz-preserving mollification
   (`LipschitzOnWith.exists_contDiff_lipschitzWith_mem_Icc_dist_lt`)
   and symmetric truncation with dominated convergence.

## Main results

- `PaperLib.ProbabilityTheory.integral_mul_rot_eq_integral_sq_integral`: three-Gaussian half-angle
  conditional-square factorization proving nonnegativity of rotational Gaussian correlations.
- `PaperLib.ProbabilityTheory.integral_coord_mul_eq_integral_partial_stdGaussian`: coordinatewise
  Gaussian integration by parts on `EuclideanSpace ℝ ι`.
- `PaperLib.ProbabilityTheory.hasDerivAt_rotCorr_stdGaussian`: exact rotational derivative
  $\psi_f'(\theta) = -\sin\theta \sum_{i \in \iota} \psi_{\partial_i f}(\theta)$.
- `PaperLib.ProbabilityTheory.gaussianOverlapCorr_sub_mem_Icc`: two-sided increment bound
  $0 \le \Gamma_f(\tau_1) - \Gamma_f(\tau_2) \le L^2 (\tau_2 - \tau_1)$ for scalar $L$-Lipschitz
  observables.
- `PaperLib.ProbabilityTheory.antitoneOn_gaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.lipschitzOnWith_gaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.continuousOn_gaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.gaussianOverlapCorr_nonneg`: scalar monotonicity, $L^2$-Lipschitzness,
  continuity, and nonnegativity on $[0, 1]$.
- `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_sub_mem_Icc`,
  `PaperLib.ProbabilityTheory.antitoneOn_normalizedGaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.lipschitzOnWith_normalizedGaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.continuousOn_normalizedGaussianOverlapCorr`,
  `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_nonneg`: vector counterparts for
  $\chi_A$.

## References

* F. Guerra and F. L. Toninelli, *The Thermodynamic Limit in Mean Field Spin Glass Models*,
  Comm. Math. Phys. 230 (2002), 71–79, DOI: 10.1007/s00220-002-0699-y.
* M. Talagrand, *Construction of pure states in mean field models for spin glasses*,
  Probab. Theory Related Fields 148 (2009), 601–643, DOI: 10.1007/s00440-009-0242-6.
* D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer (2013),
  DOI: 10.1007/978-1-4614-6289-7.
* S. Chatterjee, *Superconcentration and Related Topics*, Springer (2014),
  DOI: 10.1007/978-3-319-03886-5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Three-Gaussian half-angle factorization and nonnegativity -/

section HalfAngleNonneg

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma map_rotation_stdGaussian (θ : ℝ) :
    ((stdGaussian F).prod (stdGaussian F)).map (ContinuousLinearMap.rotation θ : F × F → F × F) =
      (stdGaussian F).prod (stdGaussian F) := by
  have hmean : (∫ x : F, x ∂stdGaussian F) = 0 := by simp
  exact IsGaussian.map_rotation_eq_self (μ := stdGaussian F) hmean θ

/-- **Three-Gaussian half-angle conditional-square factorization**: for every finite-dimensional
real inner product space $F$, every bounded continuous $h : F \to \mathbb{R}$, and every
$\theta \in [0, \pi / 2]$, with $\alpha = \sqrt{\cos\theta}$ and $\beta = \sqrt{1 - \cos\theta}$,
$$\int_{F \times F} h(x) h(\cos\theta \cdot x + \sin\theta \cdot y)\,d(\gamma_F \otimes \gamma_F)
  = \int_F \left(\int_F h(\alpha z + \beta w)\,d\gamma_F(w)\right)^2 d\gamma_F(z).$$ -/
theorem integral_mul_rot_eq_integral_sq_integral {h : F → ℝ} (hh_cont : Continuous h)
    {M : ℝ} (hh_bdd : ∀ x : F, |h x| ≤ M) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    ∫ p : F × F, h p.1 * h (Real.cos θ • p.1 + Real.sin θ • p.2)
        ∂((stdGaussian F).prod (stdGaussian F)) =
      ∫ z : F, (∫ w : F, h (Real.sqrt (Real.cos θ) • z +
          Real.sqrt (1 - Real.cos θ) • w) ∂stdGaussian F) ^ 2 ∂stdGaussian F := by
  let γ := stdGaussian F
  let α : ℝ := Real.sqrt (Real.cos θ)
  let β : ℝ := Real.sqrt (1 - Real.cos θ)
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hhalf_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hcos_half_sq : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith [hcos_half_sq]
  have hβ_eq : β = Real.sqrt 2 * Real.sin (θ / 2) := by
    have hsq : (Real.sqrt 2 * Real.sin (θ / 2)) ^ 2 = 1 - Real.cos θ := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsin_half_sq]; ring
    dsimp only [β]
    rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hsin_half_nn)]
  let a : ℝ := α / Real.cos (θ / 2)
  let b : ℝ := Real.sin (θ / 2) / Real.cos (θ / 2)
  have ha_nn : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) hhalf_pos.le
  have hb_nn : 0 ≤ b := div_nonneg hsin_half_nn hhalf_pos.le
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b, α]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hcos_nn, hsin_half_sq, hcos_half_sq]
    have hpos : (1 + Real.cos θ) / 2 ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have ha_le1 : a ≤ 1 := by nlinarith [hab_sq, sq_nonneg b]
  let φ : ℝ := Real.arccos a
  have hcosφ : Real.cos φ = a := Real.cos_arccos (by linarith) ha_le1
  have hsinφ : Real.sin φ = b := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith [hab_sq], Real.sqrt_sq hb_nn]
  let s2 : ℝ := Real.sqrt 2 / 2
  have hcos_pi4 : Real.cos (Real.pi / 4) = s2 := Real.cos_pi_div_four
  have hsin_pi4 : Real.sin (Real.pi / 4) = s2 := Real.sin_pi_div_four
  let step1 : F × (F × F) → F × (F × F) :=
    Prod.map id (ContinuousLinearMap.rotation (Real.pi / 4) : F × F → F × F)
  let step2 : F × (F × F) → F × F := fun t ↦
    (Real.cos φ • t.1 + Real.sin φ • t.2.1, t.2.2)
  let step3 : F × F → F × F := ContinuousLinearMap.rotation (-(θ / 2))
  let Φ : F × (F × F) → F × F := step3 ∘ step2 ∘ step1
  have hmp1 : MeasurePreserving step1 (γ.prod (γ.prod γ)) (γ.prod (γ.prod γ)) :=
    (MeasurePreserving.id γ).prod
      ⟨(ContinuousLinearMap.rotation (Real.pi / 4)).continuous.measurable,
        map_rotation_stdGaussian (Real.pi / 4)⟩
  have hmp2 : MeasurePreserving step2 (γ.prod (γ.prod γ)) (γ.prod γ) := by
    let rotφ : F × F → F := fun p ↦ Real.cos φ • p.1 + Real.sin φ • p.2
    have hrotφ_mp : MeasurePreserving rotφ (γ.prod γ) γ := by
      refine ⟨(continuous_const.smul continuous_fst).add
        (continuous_const.smul continuous_snd) |>.measurable, ?_⟩
      have hcomp : rotφ = Prod.fst ∘ (ContinuousLinearMap.rotation φ : F × F → F × F) := by
        funext p; simp [rotφ, ContinuousLinearMap.rotation_apply]
      rw [hcomp,
        ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation φ).continuous.measurable,
        map_rotation_stdGaussian φ, Measure.map_fst_prod]
      simp [γ]
    have hstep2_eq : step2 =
        (Prod.map rotφ id) ∘ (MeasurableEquiv.prodAssoc (α := F) (β := F) (γ := F)).symm := by
      funext ⟨z, w₁, w₂⟩; rfl
    rw [hstep2_eq]
    exact (hrotφ_mp.prod (MeasurePreserving.id γ)).comp
      (MeasureTheory.measurePreserving_prodAssoc γ γ γ).symm
  have hmp3 : MeasurePreserving step3 (γ.prod γ) (γ.prod γ) :=
    ⟨(ContinuousLinearMap.rotation (-(θ / 2))).continuous.measurable,
      map_rotation_stdGaussian (-(θ / 2))⟩
  have hmpΦ : MeasurePreserving Φ (γ.prod (γ.prod γ)) (γ.prod γ) := (hmp3.comp hmp2).comp hmp1
  have hΦ_eq (z w₁ w₂ : F) :
      (Φ (z, (w₁, w₂))).1 = α • z + β • w₁ ∧
      Real.cos θ • (Φ (z, (w₁, w₂))).1 + Real.sin θ • (Φ (z, (w₁, w₂))).2 = α • z + β • w₂ := by
    have h1 : Real.cos (θ / 2) * a = α := mul_div_cancel₀ α hhalf_pos.ne'
    have h2 : Real.cos (θ / 2) * b = Real.sin (θ / 2) := mul_div_cancel₀ _ hhalf_pos.ne'
    have h3 : 2 * Real.sin (θ / 2) * s2 = β := by
      rw [hβ_eq]; dsimp only [s2]; ring
    have hcos_double : Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2) =
        Real.cos (θ / 2) := by
      have h := Real.cos_sub θ (θ / 2)
      rw [show θ - θ / 2 = θ / 2 by ring] at h
      linarith
    have hsin_double : -(Real.cos θ * Real.sin (θ / 2)) + Real.sin θ * Real.cos (θ / 2) =
        Real.sin (θ / 2) := by
      have h := Real.sin_sub θ (θ / 2)
      rw [show θ - θ / 2 = θ / 2 by ring] at h
      linarith
    let u : F := s2 • w₁ + s2 • w₂
    let v : F := -(s2 • w₁) + s2 • w₂
    let q : F := a • z + b • u
    have hΦq : Φ (z, (w₁, w₂)) =
        (Real.cos (θ / 2) • q - Real.sin (θ / 2) • v,
         Real.sin (θ / 2) • q + Real.cos (θ / 2) • v) := by
      simp only [Φ, step1, step2, step3, Function.comp_apply, Prod.map_apply, id_eq,
        ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, neg_smul, hcos_pi4,
        hsin_pi4, hcosφ, hsinφ, sub_eq_add_neg, neg_neg, u, v, q]
    have hcq : Real.cos (θ / 2) • q = α • z + Real.sin (θ / 2) • u := by
      simp only [q, smul_add, smul_smul, h1, h2]
    have hsub_uv : Real.sin (θ / 2) • u - Real.sin (θ / 2) • v = β • w₁ := by
      rw [← smul_sub]
      have huv : u - v = (2 * s2) • w₁ := by
        dsimp only [u, v]
        rw [two_mul, add_smul]
        abel
      rw [huv, smul_smul, show Real.sin (θ / 2) * (2 * s2) = β by linarith [h3]]
    have hadd_uv : Real.sin (θ / 2) • u + Real.sin (θ / 2) • v = β • w₂ := by
      rw [← smul_add]
      have huv : u + v = (2 * s2) • w₂ := by
        dsimp only [u, v]
        rw [two_mul, add_smul]
        abel
      rw [huv, smul_smul, show Real.sin (θ / 2) * (2 * s2) = β by linarith [h3]]
    constructor
    · rw [hΦq, hcq, add_sub_assoc, hsub_uv]
    · rw [hΦq]
      have hlin : Real.cos θ • (Real.cos (θ / 2) • q - Real.sin (θ / 2) • v) +
          Real.sin θ • (Real.sin (θ / 2) • q + Real.cos (θ / 2) • v) =
          (Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2)) • q +
          (-(Real.cos θ * Real.sin (θ / 2)) + Real.sin θ * Real.cos (θ / 2)) • v := by
        simp only [smul_sub, smul_add, add_smul, smul_smul, neg_smul]
        abel
      rw [hlin, hcos_double, hsin_double, hcq, add_assoc, hadd_uv]
  have hF_cont : Continuous (fun p : F × F ↦ h p.1 * h (Real.cos θ • p.1 + Real.sin θ • p.2)) :=
    (hh_cont.comp continuous_fst).mul
      (hh_cont.comp
        ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)))
  have hΦ0 : ∫ p : F × F, h p.1 * h (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(γ.prod γ) =
      ∫ t : F × (F × F), h (Φ t).1 * h (Real.cos θ • (Φ t).1 + Real.sin θ • (Φ t).2)
        ∂(γ.prod (γ.prod γ)) := by
    have hmap := integral_map (μ := γ.prod (γ.prod γ)) hmpΦ.measurable.aemeasurable
      hF_cont.aestronglyMeasurable
    rw [hmpΦ.map_eq] at hmap
    exact hmap
  change ∫ p : F × F, h p.1 * h (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(γ.prod γ) =
    ∫ z : F, (∫ w : F, h (α • z + β • w) ∂γ) ^ 2 ∂γ
  rw [hΦ0]
  have hrew : (fun t : F × (F × F) ↦
      h (Φ t).1 * h (Real.cos θ • (Φ t).1 + Real.sin θ • (Φ t).2)) =
      fun t ↦ h (α • t.1 + β • t.2.1) * h (α • t.1 + β • t.2.2) := by
    funext ⟨z, w₁, w₂⟩
    obtain ⟨he1, he2⟩ := hΦ_eq z w₁ w₂
    dsimp only
    rw [he2, he1]
  rw [hrew]
  have hcont_prod : Continuous (fun t : F × (F × F) ↦
      h (α • t.1 + β • t.2.1) * h (α • t.1 + β • t.2.2)) :=
    (hh_cont.comp ((continuous_const.smul continuous_fst).add
      (continuous_const.smul (continuous_fst.comp continuous_snd)))).mul
      (hh_cont.comp ((continuous_const.smul continuous_fst).add
        (continuous_const.smul (continuous_snd.comp continuous_snd))))
  have hint_prod : Integrable (fun t : F × (F × F) ↦
      h (α • t.1 + β • t.2.1) * h (α • t.1 + β • t.2.2)) (γ.prod (γ.prod γ)) := by
    have hM0' : 0 ≤ M := (abs_nonneg (h 0)).trans (hh_bdd 0)
    refine Integrable.of_bound hcont_prod.aestronglyMeasurable (M * M) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hh_bdd _) (hh_bdd _) (abs_nonneg _) hM0'
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [integral_prod_mul (μ := γ) (ν := γ) (f := fun w ↦ h (α • z + β • w))
    (g := fun w ↦ h (α • z + β • w)), sq]

/-- Nonnegativity of rotational Gaussian correlations for bounded continuous observables on
$[0, \pi / 2]$. -/
theorem integral_mul_rot_nonneg {h : F → ℝ} (hh_cont : Continuous h)
    {M : ℝ} (hh_bdd : ∀ x : F, |h x| ≤ M) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ ∫ p : F × F, h p.1 * h (Real.cos θ • p.1 + Real.sin θ • p.2)
      ∂((stdGaussian F).prod (stdGaussian F)) := by
  rw [integral_mul_rot_eq_integral_sq_integral hh_cont hh_bdd hθ]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end HalfAngleNonneg

/-! ### Coordinatewise Gaussian IBP and rotational derivative -/

section RotationalIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_euclideanSingle_one (i : ι) :
    ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- Coordinatewise Gaussian integration by parts on `EuclideanSpace ℝ ι`: for a bounded $C^1$
function $u : \mathbb{R}^\iota \to \mathbb{R}$ with bounded Fréchet derivative,
$\int z_i u(z)\,d\gamma_\iota(z) = \int \partial_i u(z)\,d\gamma_\iota(z)$. -/
theorem integral_coord_mul_eq_integral_partial_stdGaussian {u : EuclideanSpace ℝ ι → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {M B : ℝ}
    (hu_bdd : ∀ z : EuclideanSpace ℝ ι, |u z| ≤ M)
    (hdu_bdd : ∀ z : EuclideanSpace ℝ ι, ‖fderiv ℝ u z‖ ≤ B) (i : ι) :
    ∫ z : EuclideanSpace ℝ ι, z i * u z ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ z : EuclideanSpace ℝ ι, fderiv ℝ u z (EuclideanSpace.single i 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  let μπ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let toL : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hcont_toL : Continuous toL := PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)
  have hcont_lhs : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i * u z) :=
    (PiLp.continuous_apply 2 _ i).mul hu_c1.continuous
  have hcont_rhs : Continuous (fun z : EuclideanSpace ℝ ι ↦
      fderiv ℝ u z (EuclideanSpace.single i 1)) :=
    (hu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← map_pi_eq_stdGaussian (ι := ι),
    integral_map hcont_toL.measurable.aemeasurable hcont_lhs.aestronglyMeasurable,
    integral_map hcont_toL.measurable.aemeasurable hcont_rhs.aestronglyMeasurable]
  have hint_lhs : Integrable (fun f : ι → ℝ ↦ toL f i * u (toL f)) μπ := by
    have hcoord : Integrable (fun f : ι → ℝ ↦ |f i|) μπ :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine (hcoord.const_mul M).mono'
      (hcont_lhs.comp hcont_toL).aestronglyMeasurable
      (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hu_bdd _) (abs_nonneg _)
  have hint_rhs : Integrable (fun f : ι → ℝ ↦
      fderiv ℝ u (toL f) (EuclideanSpace.single i 1)) μπ := by
    refine (integrable_const B).mono'
      (hcont_rhs.comp hcont_toL).aestronglyMeasurable
      (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ u (toL f) (EuclideanSpace.single i 1)|
        = ‖fderiv ℝ u (toL f) (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u (toL f)‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * 1 := by
          rw [norm_euclideanSingle_one]
          exact mul_le_mul_of_nonneg_right (hdu_bdd _) zero_le_one
      _ = B := mul_one B
  rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i hint_lhs,
    ← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
  let slice : ℝ → ℝ := fun s ↦ u (toL (Function.update f i s))
  have hcurve (s : ℝ) : HasDerivAt (fun t : ℝ ↦ toL (Function.update f i t))
      (EuclideanSpace.single i 1) s := by
    have hrew : (fun t : ℝ ↦ toL (Function.update f i t)) =
        fun t ↦ toL (Function.update f i 0) + t • EuclideanSpace.single i 1 := by
      funext t; ext j
      by_cases hj : j = i
      · subst hj; simp [toL]
      · simp [toL, hj]
    rw [hrew]
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i 1)).const_add
      (toL (Function.update f i 0))
  have hslice_deriv (s : ℝ) : HasDerivAt slice
      (fderiv ℝ u (toL (Function.update f i s)) (EuclideanSpace.single i 1)) s :=
    (hu_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hcurve s)
  have hslice_diff : Differentiable ℝ slice := fun s ↦ (hslice_deriv s).differentiableAt
  have hderiv_eq : deriv slice = fun s ↦
      fderiv ℝ u (toL (Function.update f i s)) (EuclideanSpace.single i 1) :=
    funext fun s ↦ (hslice_deriv s).deriv
  have hxf : Integrable (fun s : ℝ ↦ s * slice s) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (continuous_id.mul hslice_diff.continuous).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hu_bdd _) (abs_nonneg _)
  have hcurve_cont : Continuous (fun t : ℝ ↦ toL (Function.update f i t)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hcurve s).continuousAt
  have hdf : Integrable (deriv slice) (gaussianReal 0 1) := by
    rw [hderiv_eq]
    refine (integrable_const B).mono' (hcont_rhs.comp hcurve_cont).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ u (toL (Function.update f i s)) (EuclideanSpace.single i 1)|
        = ‖fderiv ℝ u (toL (Function.update f i s)) (EuclideanSpace.single i 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u (toL (Function.update f i s))‖ *
            ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by
          rw [norm_euclideanSingle_one, mul_one]; exact hdu_bdd _
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 1 slice hslice_diff (by simpa only [sub_zero] using hxf) hdf
  simp only [sub_zero, NNReal.coe_one, one_mul, hderiv_eq] at hibp
  simpa only [toL, WithLp.ofLp_toLp, Function.update_self, slice] using hibp

/-- **Exact rotational derivative of $\psi_f(\theta)$**: for a bounded $C^1$ observable
$f : \mathbb{R}^\iota \to \mathbb{R}$ with bounded Fréchet derivative, the function
$\psi_f(\theta) = \int f(x) f(\cos\theta\,x + \sin\theta\,y)\,d(\gamma_\iota \otimes \gamma_\iota)$
is differentiable at every $\theta \in \mathbb{R}$ with derivative
$$-\sin\theta \sum_{i \in \iota} \int \partial_i f(x)\,\partial_i f(\cos\theta\,x + \sin\theta\,y)
  \,d(\gamma_\iota \otimes \gamma_\iota).$$ -/
theorem hasDerivAt_rotCorr_stdGaussian {f : EuclideanSpace ℝ ι → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    {M L : ℝ} (hf_bdd : ∀ z : EuclideanSpace ℝ ι, |f z| ≤ M)
    (hdf_bdd : ∀ z : EuclideanSpace ℝ ι, ‖fderiv ℝ f z‖ ≤ L) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * f (Real.cos t • p.1 + Real.sin t • p.2)
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
      (-(Real.sin θ) * ∑ i : ι,
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
            fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2) (EuclideanSpace.single i 1)
          ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
      θ := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hdf_bdd 0)
  have hcont_fc : Continuous f := hf_c1.continuous
  have hcont_df : Continuous (fderiv ℝ f) := hf_c1.continuous_fderiv one_ne_zero
  let F : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun t p ↦ f p.1 * f (Real.cos t • p.1 + Real.sin t • p.2)
  let F' : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun t p ↦
    f p.1 * fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)
      (-(Real.sin t • p.1) + Real.cos t • p.2)
  let bound : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦ M * L * (‖p.1‖ + ‖p.2‖)
  have hbound_int : Integrable bound (γ.prod γ) := by
    have h1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1‖) (γ.prod γ) :=
      (IsGaussian.integrable_id (μ := γ)).norm.comp_fst γ
    have h2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖) (γ.prod γ) :=
      (IsGaussian.integrable_id (μ := γ)).norm.comp_snd γ
    exact (h1.add h2).const_mul (M * L)
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) (γ.prod γ) := by
    have hc : Continuous (F t) := by unfold F; fun_prop
    exact hc.aestronglyMeasurable
  have hF_int : Integrable (F θ) (γ.prod γ) :=
    Integrable.of_bound (hF_meas θ) (M * M) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bdd _) (hf_bdd _) (abs_nonneg _) hM0)
  have hF'_meas : AEStronglyMeasurable (F' θ) (γ.prod γ) := by
    have hc : Continuous (F' θ) := by unfold F'; fun_prop
    exact hc.aestronglyMeasurable
  have hF_deriv (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ) :
      HasDerivAt (fun s ↦ F s p) (F' t p) t := by
    have hγd : HasDerivAt (fun s : ℝ ↦ Real.cos s • p.1 + Real.sin s • p.2)
        (-(Real.sin t • p.1) + Real.cos t • p.2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos s • p.1) (-(Real.sin t) • p.1) t :=
        (Real.hasDerivAt_cos t).smul_const p.1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin s • p.2) (Real.cos t • p.2) t :=
        (Real.hasDerivAt_sin t).smul_const p.2
      simpa only [neg_smul] using HasDerivAt.fun_add h1 h2
    exact ((hf_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hγd).const_mul
      (f p.1)
  have hF'_bound (t : ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ‖F' t p‖ ≤ bound p := by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |f p.1| ≤ M := hf_bdd p.1
    have h2 : |fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)
        (-(Real.sin t • p.1) + Real.cos t • p.2)| ≤ L * (‖p.1‖ + ‖p.2‖) := by
      calc |fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)
              (-(Real.sin t • p.1) + Real.cos t • p.2)|
          = ‖fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)
              (-(Real.sin t • p.1) + Real.cos t • p.2)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)‖ *
              ‖-(Real.sin t • p.1) + Real.cos t • p.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * (‖p.1‖ + ‖p.2‖) := by
            refine mul_le_mul (hdf_bdd _) ?_ (norm_nonneg _) hL0
            refine (norm_add_le _ _).trans ?_
            rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t))
              (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t))
    calc |f p.1| * |fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2)
            (-(Real.sin t • p.1) + Real.cos t • p.2)|
        ≤ M * (L * (‖p.1‖ + ‖p.2‖)) := mul_le_mul h1 h2 (abs_nonneg _) hM0
      _ = bound p := by ring
  have hd_raw : HasDerivAt (fun t ↦ ∫ p, F t p ∂(γ.prod γ)) (∫ p, F' θ p ∂(γ.prod γ)) θ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun p t _ ↦ hF'_bound t p) hbound_int
      (ae_of_all _ fun p t _ ↦ hF_deriv p t)).2
  refine hd_raw.congr_deriv ?_
  have hrot_eq : ∫ p, F' θ p ∂(γ.prod γ) =
      ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * fderiv ℝ f q.1 q.2 ∂(γ.prod γ) := by
    have hcont_G : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * fderiv ℝ f q.1 q.2) := by fun_prop
    have hmap_rot := integral_map (μ := γ.prod γ)
      (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable
      hcont_G.aestronglyMeasurable
    dsimp only [γ] at hmap_rot ⊢
    rw [map_rotation_stdGaussian (F := EuclideanSpace ℝ ι) θ] at hmap_rot
    rw [hmap_rot]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hinv : Real.cos θ • (Real.cos θ • p.1 + Real.sin θ • p.2) -
        Real.sin θ • (-(Real.sin θ • p.1) + Real.cos θ • p.2) = p.1 := by
      have hsc : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hcs : Real.cos θ * Real.sin θ - Real.sin θ * Real.cos θ = 0 := by ring
      calc Real.cos θ • (Real.cos θ • p.1 + Real.sin θ • p.2) -
            Real.sin θ • (-(Real.sin θ • p.1) + Real.cos θ • p.2)
          = (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • p.1 +
            (Real.cos θ * Real.sin θ - Real.sin θ * Real.cos θ) • p.2 := by
              simp only [smul_add, smul_neg, smul_smul, add_smul, sub_smul]
              abel
        _ = p.1 := by rw [hsc, one_smul, hcs, zero_smul, add_zero]
    simp only [F', ContinuousLinearMap.rotation_apply, neg_smul, hinv]
  rw [hrot_eq]
  have hexpand : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      f (Real.cos θ • q.1 - Real.sin θ • q.2) * fderiv ℝ f q.1 q.2) =
      fun q ↦ ∑ i : ι, fderiv ℝ f q.1 (EuclideanSpace.single i 1) *
        (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)) := by
    funext q
    have hq2 : fderiv ℝ f q.1 q.2 =
        ∑ i : ι, q.2 i * fderiv ℝ f q.1 (EuclideanSpace.single i 1) := by
      have hv : q.2 = ∑ i : ι, q.2 i • EuclideanSpace.single i 1 := by
        ext j
        simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hq2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand]
  have hint_term (i : ι) : Integrable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fderiv ℝ f q.1 (EuclideanSpace.single i 1) *
        (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))) (γ.prod γ) := by
    have hnorm2 : Integrable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖q.2‖)
        (γ.prod γ) :=
      (IsGaussian.integrable_id (μ := γ)).norm.comp_snd γ
    have hcont_i : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        fderiv ℝ f q.1 (EuclideanSpace.single i 1) *
          (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))) := by
      refine (Continuous.clm_apply (hcont_df.comp continuous_fst) continuous_const).mul ?_
      exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul (by fun_prop)
    refine (hnorm2.const_mul (L * M)).mono' hcont_i.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |fderiv ℝ f q.1 (EuclideanSpace.single i 1)| ≤ L := by
      calc |fderiv ℝ f q.1 (EuclideanSpace.single i 1)|
          = ‖fderiv ℝ f q.1 (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f q.1‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L := by rw [norm_euclideanSingle_one, mul_one]; exact hdf_bdd _
    have h2 : |q.2 i| ≤ ‖q.2‖ := PiLp.norm_apply_le q.2 i
    have h3 : |f (Real.cos θ • q.1 - Real.sin θ • q.2)| ≤ M := hf_bdd _
    calc |fderiv ℝ f q.1 (EuclideanSpace.single i 1)| *
          (|q.2 i| * |f (Real.cos θ • q.1 - Real.sin θ • q.2)|)
        ≤ L * (‖q.2‖ * M) :=
          mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)) (by positivity) hL0
      _ = L * M * ‖q.2‖ := by ring
  rw [integral_finsetSum _ fun i _ ↦ hint_term i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_prod _ (hint_term i)]
  have hinner (x : EuclideanSpace ℝ ι) :
      ∫ y : EuclideanSpace ℝ ι, fderiv ℝ f x (EuclideanSpace.single i 1) *
          (y i * f (Real.cos θ • x - Real.sin θ • y)) ∂γ =
        -(Real.sin θ) * ∫ y : EuclideanSpace ℝ ι, fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) (EuclideanSpace.single i 1) ∂γ := by
    rw [integral_const_mul, integral_const_mul]
    let u : EuclideanSpace ℝ ι → ℝ := fun y ↦ f (Real.cos θ • x - Real.sin θ • y)
    have hu_aff : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ ι ↦ Real.cos θ • x - Real.sin θ • y) := by
      fun_prop
    have hu_c1 : ContDiff ℝ 1 u := hf_c1.comp hu_aff
    have hu_fderiv (y : EuclideanSpace ℝ ι) : fderiv ℝ u y =
        (fderiv ℝ f (Real.cos θ • x - Real.sin θ • y)).comp
          (-(Real.sin θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.cos θ • x - Real.sin θ • z)
          (-(Real.sin θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) y := by
        have ha : HasFDerivAt (fun _ : EuclideanSpace ℝ ι ↦ Real.cos θ • x)
            (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) y :=
          hasFDerivAt_const (𝕜 := ℝ) (Real.cos θ • x) y
        have hb : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.sin θ • z)
            (Real.sin θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
          (hasFDerivAt_id y).const_smul (Real.sin θ)
        simpa only [zero_sub] using HasFDerivAt.fun_sub ha hb
      exact ((hf_c1.differentiable one_ne_zero _).hasFDerivAt.comp y h1).fderiv
    have hdu_bdd (y : EuclideanSpace ℝ ι) : ‖fderiv ℝ u y‖ ≤ L := by
      rw [hu_fderiv y]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      calc ‖fderiv ℝ f (Real.cos θ • x - Real.sin θ • y)‖ *
            (|Real.sin θ| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖)
          ≤ L * (1 * 1) :=
            mul_le_mul (hdf_bdd _)
              (mul_le_mul (Real.abs_sin_le_one θ) (ContinuousLinearMap.norm_id_le)
                (norm_nonneg _) zero_le_one)
              (by positivity) hL0
        _ = L := by ring
    have hibp := integral_coord_mul_eq_integral_partial_stdGaussian hu_c1
      (fun y ↦ hf_bdd _) hdu_bdd i
    have hpart (y : EuclideanSpace ℝ ι) : fderiv ℝ u y (EuclideanSpace.single i 1) =
        -(Real.sin θ) *
          fderiv ℝ f (Real.cos θ • x - Real.sin θ • y) (EuclideanSpace.single i 1) := by
      rw [hu_fderiv y]
      simp [smul_eq_mul]
    simp_rw [hpart, integral_const_mul] at hibp
    have hneg_map : γ.map (fun y : EuclideanSpace ℝ ι ↦ -y) = γ :=
      IsGaussian.map_neg_eq_self γ (by simp [γ])
    have hcont_p : Continuous (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) (EuclideanSpace.single i 1)) := by fun_prop
    have hneg_int : ∫ y : EuclideanSpace ℝ ι,
        fderiv ℝ f (Real.cos θ • x - Real.sin θ • y) (EuclideanSpace.single i 1) ∂γ =
        ∫ y : EuclideanSpace ℝ ι,
          fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) (EuclideanSpace.single i 1) ∂γ := by
      have hm := integral_map (μ := γ) continuous_neg.measurable.aemeasurable
        hcont_p.aestronglyMeasurable
      rw [hneg_map] at hm
      rw [hm]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [smul_neg, sub_eq_add_neg]
    dsimp only [γ] at hibp hneg_int ⊢
    rw [hibp, hneg_int]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  have hint_prod2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
        fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2) (EuclideanSpace.single i 1))
      (γ.prod γ) := by
    have hcont_p2 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2) (EuclideanSpace.single i 1)) := by
      fun_prop
    refine Integrable.of_bound hcont_p2.aestronglyMeasurable (L * L) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb (z : EuclideanSpace ℝ ι) : |fderiv ℝ f z (EuclideanSpace.single i 1)| ≤ L := by
      calc |fderiv ℝ f z (EuclideanSpace.single i 1)|
          = ‖fderiv ℝ f z (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f z‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L := by rw [norm_euclideanSingle_one, mul_one]; exact hdf_bdd _
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hL0
  exact (integral_prod _ hint_prod2).symm

end RotationalIBP

/-! ### Three-stage proof of monotonicity and $L^2$-Lipschitz regularity -/

section MonotonicityAndLipschitz

variable {ι : Type*} [Fintype ι]

/-- Stage 1: two-sided increment bound for bounded $C^1$ $L$-Lipschitz scalar observables. -/
private lemma gaussianOverlapCorr_sub_mem_Icc_of_contDiff_bdd {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_lip : LipschitzWith L f)
    {M : ℝ} (hf_bdd : ∀ x : EuclideanSpace ℝ ι, |f x| ≤ M)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  classical
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hcont_df : Continuous (fderiv ℝ f) := hf_c1.continuous_fderiv one_ne_zero
  have hdf_bdd : ∀ z : EuclideanSpace ℝ ι, ‖fderiv ℝ f z‖ ≤ (L : ℝ) := fun z ↦
    norm_fderiv_le_of_lipschitz ℝ hf_lip
  let ψ : ℝ → ℝ := fun t ↦
    ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      f p.1 * f (Real.cos t • p.1 + Real.sin t • p.2) ∂(γ.prod γ)
  let J : ℝ → ℝ := fun t ↦
    ∑ i : ι, ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
        fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1) ∂(γ.prod γ)
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (-(Real.sin t) * J t) t :=
    hasDerivAt_rotCorr_stdGaussian hf_c1 hf_bdd hdf_bdd t
  have hJ_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ J t := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦
        fderiv ℝ f z (EuclideanSpace.single i 1)) := hcont_df.clm_apply continuous_const
    have hi_bdd (z : EuclideanSpace ℝ ι) :
        |fderiv ℝ f z (EuclideanSpace.single i 1)| ≤ (L : ℝ) := by
      calc |fderiv ℝ f z (EuclideanSpace.single i 1)|
          = ‖fderiv ℝ f z (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f z‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L : ℝ) := by rw [norm_euclideanSingle_one, mul_one]; exact hdf_bdd z
    exact integral_mul_rot_nonneg hi_cont hi_bdd ht
  have hJ_le (t : ℝ) : J t ≤ (L : ℝ) ^ 2 := by
    have hint_i (i : ι) : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1))
        (γ.prod γ) := by
      have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
            fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1)) := by
        fun_prop
      refine Integrable.of_bound hcont.aestronglyMeasurable ((L : ℝ) * (L : ℝ))
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb (z : EuclideanSpace ℝ ι) :
          |fderiv ℝ f z (EuclideanSpace.single i 1)| ≤ (L : ℝ) := by
        calc |fderiv ℝ f z (EuclideanSpace.single i 1)|
            = ‖fderiv ℝ f z (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ f z‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (L : ℝ) := by rw [norm_euclideanSingle_one, mul_one]; exact hdf_bdd z
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) L.coe_nonneg
    rw [show J t = ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1)
        ∂(γ.prod γ) from (integral_finsetSum _ fun i _ ↦ hint_i i).symm]
    have hpt (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
        ∑ i : ι, fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1) ≤
        (L : ℝ) ^ 2 := by
      let grad (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
        WithLp.toLp 2 fun i ↦ fderiv ℝ f z (EuclideanSpace.single i 1)
      have hgrad_norm (z : EuclideanSpace ℝ ι) : ‖grad z‖ ≤ (L : ℝ) := by
        have hsq : ‖grad z‖ ^ 2 ≤ (L : ℝ) * ‖grad z‖ := by
          have h1 : ‖grad z‖ ^ 2 = fderiv ℝ f z (grad z) := by
            have hdecomp : grad z = ∑ i : ι, (grad z i) • EuclideanSpace.single i 1 := by
              ext j; simp [EuclideanSpace.single, Pi.single_apply]
            calc ‖grad z‖ ^ 2
                = ∑ i : ι, (grad z i) ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Real.norm_eq_abs, sq_abs]
              _ = ∑ i : ι, grad z i * fderiv ℝ f z (EuclideanSpace.single i 1) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp only [grad, sq]
              _ = fderiv ℝ f z (∑ i : ι, grad z i • EuclideanSpace.single i 1) := by
                    rw [map_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
              _ = fderiv ℝ f z (grad z) := by rw [← hdecomp]
          rw [h1]
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdf_bdd z) (norm_nonneg _))))
        rcases eq_or_lt_of_le (norm_nonneg (grad z)) with h0 | hpos
        · rw [← h0]; exact L.coe_nonneg
        · nlinarith
      have hinner : ∑ i : ι, fderiv ℝ f p.1 (EuclideanSpace.single i 1) *
          fderiv ℝ f (Real.cos t • p.1 + Real.sin t • p.2) (EuclideanSpace.single i 1) =
          ⟪grad p.1, grad (Real.cos t • p.1 + Real.sin t • p.2)⟫ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [grad, RCLike.inner_apply, mul_comm]
      rw [hinner]
      calc ⟪grad p.1, grad (Real.cos t • p.1 + Real.sin t • p.2)⟫
          ≤ ‖grad p.1‖ * ‖grad (Real.cos t • p.1 + Real.sin t • p.2)‖ := real_inner_le_norm _ _
        _ ≤ (L : ℝ) * (L : ℝ) :=
            mul_le_mul (hgrad_norm _) (hgrad_norm _) (norm_nonneg _) L.coe_nonneg
        _ = (L : ℝ) ^ 2 := (sq _).symm
    have hconst : ∫ _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ((L : ℝ) ^ 2) ∂(γ.prod γ) =
        (L : ℝ) ^ 2 := by simp [γ]
    rw [← hconst]
    exact integral_mono (integrable_finsetSum _ fun i _ ↦ hint_i i) (integrable_const _) hpt
  have hanti : AntitoneOn ψ (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht_icc.1, by linarith [ht_icc.2, Real.pi_pos]⟩
    have hJ0 : 0 ≤ J t := hJ_nonneg ht_icc
    nlinarith
  let g : ℝ → ℝ := fun t ↦ ψ t + (L : ℝ) ^ 2 * (1 - Real.cos t)
  have hg_deriv (t : ℝ) : HasDerivAt g (Real.sin t * ((L : ℝ) ^ 2 - J t)) t := by
    have h1 := (hψ_deriv t).add
      (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul ((L : ℝ) ^ 2))
    refine h1.congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht_icc.1, by linarith [ht_icc.2, Real.pi_pos]⟩
    exact mul_nonneg hsin_nn (sub_nonneg.mpr (hJ_le t))
  let θ₁ : ℝ := Real.arccos (1 - τ₁)
  let θ₂ : ℝ := Real.arccos (1 - τ₂)
  have hθ₁_mem : θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by linarith)⟩
  have hθ₂_mem : θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by linarith)⟩
  have hθ₁₂ : θ₁ ≤ θ₂ := Real.arccos_le_arccos (by linarith)
  have hψ_eq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ψ (Real.arccos (1 - τ)) = gaussianOverlapCorr f τ := by
    rw [gaussianOverlapCorr_def]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm (f _), gaussianCorrInterp_eq_cos_sin hτ]
  have hτ₁_icc : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨hτ₁, hτ₁₂.trans hτ₂⟩
  have hτ₂_icc : τ₂ ∈ Icc (0 : ℝ) 1 := ⟨hτ₁.trans hτ₁₂, hτ₂⟩
  have hcos₁ : Real.cos θ₁ = 1 - τ₁ := Real.cos_arccos (by linarith) (by linarith)
  have hcos₂ : Real.cos θ₂ = 1 - τ₂ := Real.cos_arccos (by linarith) (by linarith)
  have hge0 : 0 ≤ gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ := by
    rw [← hψ_eq τ₁ hτ₁_icc, ← hψ_eq τ₂ hτ₂_icc]
    linarith [hanti hθ₁_mem hθ₂_mem hθ₁₂]
  have hle : gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ ≤ (L : ℝ) ^ 2 * (τ₂ - τ₁) := by
    have hgm := hmono hθ₁_mem hθ₂_mem hθ₁₂
    dsimp only [g] at hgm
    rw [hψ_eq τ₁ hτ₁_icc, hψ_eq τ₂ hτ₂_icc, hcos₁, hcos₂] at hgm
    linarith
  exact ⟨hge0, hle⟩

/-- Stage 2: two-sided increment bound for bounded $L$-Lipschitz scalar observables via smooth
mollification. -/
private lemma gaussianOverlapCorr_sub_mem_Icc_of_bdd {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf_lip : LipschitzWith L f)
    {R : ℝ} (hR : 0 ≤ R) (hf_bdd : ∀ x : EuclideanSpace ℝ ι, |f x| ≤ R)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have happrox : ∀ ε > 0,
      -ε < gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ ∧
      gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ < (L : ℝ) ^ 2 * (τ₂ - τ₁) + ε := by
    intro ε hε
    let δ : ℝ := ε / (4 * R + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have h4Rδ : 4 * R * δ < ε := by
      rw [show 4 * R * δ = (4 * R / (4 * R + 1)) * ε by dsimp only [δ]; ring]
      have hfrac : 4 * R / (4 * R + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    obtain ⟨g, hg_smooth, hg_lip, hg_icc, hg_dist⟩ :=
      (hf_lip.lipschitzOnWith (s := Set.univ)).exists_contDiff_lipschitzWith_mem_Icc_dist_lt
        (a := -R) (b := R) (by linarith) (fun x _ ↦ abs_le.mp (hf_bdd x)) hδ
    have hg_bdd (x : EuclideanSpace ℝ ι) : |g x| ≤ R := abs_le.mpr (hg_icc x)
    have hdiff (τ : ℝ) : |gaussianOverlapCorr g τ - gaussianOverlapCorr f τ| ≤ 2 * R * δ := by
      rw [gaussianOverlapCorr_def, gaussianOverlapCorr_def,
        ← integral_sub (integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hg_lip τ)
          (integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hf_lip τ)]
      refine (abs_integral_le_integral_abs).trans ?_
      have hconst : ∫ _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, (2 * R * δ) ∂(γ.prod γ) =
          2 * R * δ := by simp [γ]
      rw [← hconst]
      refine integral_mono
        (((integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hg_lip τ).sub
          (integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hf_lip τ)).abs)
        (integrable_const _) fun p ↦ ?_
      dsimp only [Pi.abs_apply, Pi.sub_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      let z := gaussianCorrInterp τ p.1 p.2
      have h1 : |g p.1 - f p.1| ≤ δ := by
        simpa [Real.dist_eq] using (hg_dist p.1 (mem_univ _)).le
      have h2 : |g z - f z| ≤ δ := by
        simpa [Real.dist_eq] using (hg_dist z (mem_univ _)).le
      have hsplit : g z * g p.1 - f z * f p.1 =
          (g p.1 - f p.1) * g z + f p.1 * (g z - f z) := by ring
      rw [hsplit]
      calc |(g p.1 - f p.1) * g z + f p.1 * (g z - f z)|
          ≤ |(g p.1 - f p.1) * g z| + |f p.1 * (g z - f z)| := abs_add_le _ _
        _ = |g p.1 - f p.1| * |g z| + |f p.1| * |g z - f z| := by rw [abs_mul, abs_mul]
        _ ≤ δ * R + R * δ := add_le_add
            (mul_le_mul h1 (hg_bdd z) (abs_nonneg _) hδ.le)
            (mul_le_mul (hf_bdd p.1) h2 (abs_nonneg _) hR)
        _ = 2 * R * δ := by ring
    have hg_inc := gaussianOverlapCorr_sub_mem_Icc_of_contDiff_bdd
      (hg_smooth.of_le (by simp)) hg_lip hg_bdd hτ₁ hτ₁₂ hτ₂
    have hd1 := abs_le.mp (hdiff τ₁)
    have hd2 := abs_le.mp (hdiff τ₂)
    exact ⟨by linarith [hg_inc.1, h4Rδ], by linarith [hg_inc.2, h4Rδ]⟩
  constructor
  · by_contra hlt
    push Not at hlt
    have h := (happrox (-(gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂)) (by linarith)).1
    linarith
  · by_contra hgt
    push Not at hgt
    have h := (happrox (gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ -
        (L : ℝ) ^ 2 * (τ₂ - τ₁)) (by linarith)).2
    linarith

/-- **Two-sided increment bound for scalar $L$-Lipschitz observables**: for every finite index set
$\iota$, $L \ge 0$, $L$-Lipschitz $f : \mathbb{R}^\iota \to \mathbb{R}$, and
$0 \le \tau_1 \le \tau_2 \le 1$,
$$0 \le \Gamma_f(\tau_1) - \Gamma_f(\tau_2) \le L^2 (\tau_2 - \tau_1).$$ -/
theorem gaussianOverlapCorr_sub_mem_Icc {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf_lip : LipschitzWith L f) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let clamp : ℕ → ℝ → ℝ := fun n u ↦ max (-(n : ℝ)) (min (n : ℝ) u)
  have hclamp_lip (n : ℕ) : LipschitzWith 1 (clamp n) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp]
    rw [abs_le]
    have hstep (a b : ℝ) :
        max (-(n : ℝ)) (min (n : ℝ) a) - max (-(n : ℝ)) (min (n : ℝ) b) ≤ |a - b| := by
      rw [sub_le_iff_le_add, max_le_iff]
      refine ⟨(le_max_left _ _).trans (by linarith [abs_nonneg (a - b)]), ?_⟩
      rcases le_total (n : ℝ) b with hnb | hnb
      · rw [min_eq_left hnb]
        exact (min_le_left _ _).trans ((le_max_right _ _).trans (by linarith [abs_nonneg (a - b)]))
      · rcases le_total (-(n : ℝ)) b with hnb' | hnb'
        · rw [min_eq_right hnb, max_eq_right hnb']
          exact (min_le_right _ _).trans (by linarith [le_abs_self (a - b)])
        · have hm : -(n : ℝ) ≤ max (-(n : ℝ)) (min (n : ℝ) b) := le_max_left _ _
          exact (min_le_right _ _).trans (by linarith [le_abs_self (a - b), hm])
    exact ⟨by have := hstep v u; rw [abs_sub_comm] at this; linarith, hstep u v⟩
  let fn : ℕ → EuclideanSpace ℝ ι → ℝ := fun n x ↦ clamp n (f x)
  have hfn_lip (n : ℕ) : LipschitzWith L (fn n) := by
    have hcomp := (hclamp_lip n).comp hf_lip
    simpa only [one_mul, Function.comp_def] using hcomp
  have hfn_bdd (n : ℕ) (x : EuclideanSpace ℝ ι) : |fn n x| ≤ (n : ℝ) := by
    refine abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hfn_le_abs (n : ℕ) (x : EuclideanSpace ℝ ι) : |fn n x| ≤ |f x| := by
    dsimp only [fn, clamp]
    refine abs_le.mpr ⟨?_, ?_⟩
    · refine le_max_iff.mpr ?_
      rcases le_total (f x) (n : ℝ) with h1 | h1
      · right; rw [min_eq_right h1]; exact neg_abs_le (f x)
      · left; linarith [le_abs_self (f x)]
    · refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg (f x)]) ?_
      exact (min_le_right _ _).trans (le_abs_self (f x))
  have hfn_tendsto (x : EuclideanSpace ℝ ι) : Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (f x)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f x|) fun n hn ↦ ?_
    have hle : |f x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have habs := abs_le.mp hle
    dsimp only [fn, clamp]
    rw [min_eq_right habs.2, max_eq_right habs.1]
  have hcorr_tendsto (τ : ℝ) :
      Tendsto (fun n : ℕ ↦ gaussianOverlapCorr (fn n) τ) atTop (𝓝 (gaussianOverlapCorr f τ)) := by
    simp_rw [gaussianOverlapCorr_def, RCLike.inner_apply, conj_trivial]
    have hdom : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        |f (gaussianCorrInterp τ p.1 p.2) * f p.1|) (γ.prod γ) :=
      (integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hf_lip τ).norm.congr
        (ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs, RCLike.inner_apply])
    refine tendsto_integral_of_dominated_convergence
      (bound := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        |f (gaussianCorrInterp τ p.1 p.2) * f p.1|)
      (fun n ↦ (((hfn_lip n).continuous.comp (continuous_gaussianCorrInterp τ)).mul
        ((hfn_lip n).continuous.comp continuous_fst)).aestronglyMeasurable)
      hdom (fun n ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hfn_le_abs n _) (hfn_le_abs n _) (abs_nonneg _) (abs_nonneg _)
    · exact (hfn_tendsto (gaussianCorrInterp τ p.1 p.2)).mul (hfn_tendsto p.1)
  have hseq (n : ℕ) : gaussianOverlapCorr (fn n) τ₁ - gaussianOverlapCorr (fn n) τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) :=
    gaussianOverlapCorr_sub_mem_Icc_of_bdd (hfn_lip n) (Nat.cast_nonneg n) (hfn_bdd n)
      hτ₁ hτ₁₂ hτ₂
  have hlim : Tendsto (fun n : ℕ ↦ gaussianOverlapCorr (fn n) τ₁ - gaussianOverlapCorr (fn n) τ₂)
      atTop (𝓝 (gaussianOverlapCorr f τ₁ - gaussianOverlapCorr f τ₂)) :=
    (hcorr_tendsto τ₁).sub (hcorr_tendsto τ₂)
  exact ⟨ge_of_tendsto' hlim fun n ↦ (hseq n).1, le_of_tendsto' hlim fun n ↦ (hseq n).2⟩

/-- Monotonicity of $\Gamma_f$ on $[0, 1]$ for every Lipschitz scalar observable. -/
theorem antitoneOn_gaussianOverlapCorr {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith L f) :
    AntitoneOn (gaussianOverlapCorr f) (Icc (0 : ℝ) 1) := fun τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ ↦ by
  linarith [(gaussianOverlapCorr_sub_mem_Icc hf hτ₁.1 hτ₁₂ hτ₂.2).1]

/-- $L^2$-Lipschitz regularity of $\Gamma_f$ on $[0, 1]$ for every $L$-Lipschitz scalar
observable. -/
theorem lipschitzOnWith_gaussianOverlapCorr {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith L f) :
    LipschitzOnWith (L ^ 2) (gaussianOverlapCorr f) (Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_pow]
  rcases le_total τ₁ τ₂ with hle | hle
  · have h := gaussianOverlapCorr_sub_mem_Icc hf hτ₁.1 hle hτ₂.2
    rw [abs_of_nonneg h.1, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact h.2
  · have h := gaussianOverlapCorr_sub_mem_Icc hf hτ₂.1 hle hτ₁.2
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.2

/-- Continuity of $\Gamma_f$ on $[0, 1]$ for every Lipschitz scalar observable. -/
theorem continuousOn_gaussianOverlapCorr {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith L f) :
    ContinuousOn (gaussianOverlapCorr f) (Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_gaussianOverlapCorr hf).continuousOn

/-- Nonnegativity of $\Gamma_f(\tau)$ on $[0, 1]$ for every Lipschitz scalar observable. -/
theorem gaussianOverlapCorr_nonneg {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith L f) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ gaussianOverlapCorr f τ := by
  have h1 : gaussianOverlapCorr f 1 ≤ gaussianOverlapCorr f τ :=
    antitoneOn_gaussianOverlapCorr hf hτ ⟨zero_le_one, le_rfl⟩ hτ.2
  rw [gaussianOverlapCorr_one_real] at h1
  exact (sq_nonneg _).trans h1

/-- **Two-sided increment bound for vector $L$-Lipschitz observables**: for every
$N \in \mathbb{N}$, $L \ge 0$, $L$-Lipschitz $A : \mathbb{R}^\iota \to \mathbb{R}^N$, and
$0 \le \tau_1 \le \tau_2 \le 1$,
$$0 \le \Gamma_A(\tau_1) - \Gamma_A(\tau_2) \le N L^2 (\tau_2 - \tau_1).$$ -/
theorem gaussianOverlapCorr_vec_sub_mem_Icc {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    gaussianOverlapCorr A τ₁ - gaussianOverlapCorr A τ₂ ∈
      Icc (0 : ℝ) ((N : ℝ) * (L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  rw [gaussianOverlapCorr_eq_sum_coords hA τ₁, gaussianOverlapCorr_eq_sum_coords hA τ₂,
    ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun k _ ↦
      (gaussianOverlapCorr_sub_mem_Icc (lipschitzWith_coord hA k) hτ₁ hτ₁₂ hτ₂).1
  · calc ∑ k : Fin N, (gaussianOverlapCorr (fun x ↦ A x k) τ₁ -
          gaussianOverlapCorr (fun x ↦ A x k) τ₂)
        ≤ ∑ _k : Fin N, ((L : ℝ) ^ 2 * (τ₂ - τ₁)) :=
          Finset.sum_le_sum fun k _ ↦
            (gaussianOverlapCorr_sub_mem_Icc (lipschitzWith_coord hA k) hτ₁ hτ₁₂ hτ₂).2
      _ = (N : ℝ) * (L : ℝ) ^ 2 * (τ₂ - τ₁) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Two-sided increment bound for the normalized overlap correlation $\chi_A$**: for every
$N \in \mathbb{N}$, $L \ge 0$, $L$-Lipschitz $A : \mathbb{R}^\iota \to \mathbb{R}^N$, and
$0 \le \tau_1 \le \tau_2 \le 1$,
$$0 \le \chi_A(\tau_1) - \chi_A(\tau_2) \le L^2 (\tau_2 - \tau_1).$$ -/
theorem normalizedGaussianOverlapCorr_sub_mem_Icc {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    normalizedGaussianOverlapCorr A τ₁ - normalizedGaussianOverlapCorr A τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [normalizedGaussianOverlapCorr_zero_dim, sub_self, mem_Icc, le_refl, true_and]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ₁₂)
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hvec := gaussianOverlapCorr_vec_sub_mem_Icc hA hτ₁ hτ₁₂ hτ₂
    rw [normalizedGaussianOverlapCorr_def, normalizedGaussianOverlapCorr_def, ← mul_sub]
    constructor
    · exact mul_nonneg (inv_pos.mpr hNpos).le hvec.1
    · calc (N : ℝ)⁻¹ * (gaussianOverlapCorr A τ₁ - gaussianOverlapCorr A τ₂)
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (L : ℝ) ^ 2 * (τ₂ - τ₁)) :=
            mul_le_mul_of_nonneg_left hvec.2 (inv_pos.mpr hNpos).le
        _ = (L : ℝ) ^ 2 * (τ₂ - τ₁) := by field_simp [hNpos.ne']

/-- Monotonicity of $\chi_A$ on $[0, 1]$ for every Lipschitz vector observable. -/
theorem antitoneOn_normalizedGaussianOverlapCorr {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A) :
    AntitoneOn (normalizedGaussianOverlapCorr A) (Icc (0 : ℝ) 1) :=
  fun τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ ↦ by
    linarith [(normalizedGaussianOverlapCorr_sub_mem_Icc hA hτ₁.1 hτ₁₂ hτ₂.2).1]

/-- $L^2$-Lipschitz regularity of $\chi_A$ on $[0, 1]$ for every $L$-Lipschitz vector
observable. -/
theorem lipschitzOnWith_normalizedGaussianOverlapCorr {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A) :
    LipschitzOnWith (L ^ 2) (normalizedGaussianOverlapCorr A) (Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_pow]
  rcases le_total τ₁ τ₂ with hle | hle
  · have h := normalizedGaussianOverlapCorr_sub_mem_Icc hA hτ₁.1 hle hτ₂.2
    rw [abs_of_nonneg h.1, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact h.2
  · have h := normalizedGaussianOverlapCorr_sub_mem_Icc hA hτ₂.1 hle hτ₁.2
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.2

/-- Continuity of $\chi_A$ on $[0, 1]$ for every Lipschitz vector observable. -/
theorem continuousOn_normalizedGaussianOverlapCorr {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A) :
    ContinuousOn (normalizedGaussianOverlapCorr A) (Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_normalizedGaussianOverlapCorr hA).continuousOn

/-- Nonnegativity of $\chi_A(\tau)$ on $[0, 1]$ for every Lipschitz vector observable. -/
theorem normalizedGaussianOverlapCorr_nonneg {N : ℕ} {L : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ normalizedGaussianOverlapCorr A τ := by
  rw [normalizedGaussianOverlapCorr_eq_sum_coords hA τ]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ gaussianOverlapCorr_nonneg (lipschitzWith_coord hA k) hτ)

end MonotonicityAndLipschitz

end PaperLib.ProbabilityTheory
