module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTruncatedOp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact Dirichlet Form Identity, Duhamel Comparison, and Tilted $L^{2m}$ Energy Bounds

This file proves the energy and perturbation estimates for bounded-rate symmetric jump kernels:

1. Exact Dirichlet form identity `ProbabilityTheory.neg_integral_mul_kernelGenOp_eq` and
   $L^\infty$ Duhamel comparison `ProbabilityTheory.abs_integral_mul_kernelSemigroup_sub_le`.
2. Algebraic $L^{2m}$ tilted energy inequality `ProbabilityTheory.tilted_evenPow_quad_ge`,
   differentiable $L^{2m}$ tilted dissipation `ProbabilityTheory.hasDerivAt_integral_tilted_pow_le`,
   and the Gronwall $L^{2m}$ estimate `ProbabilityTheory.integral_tilted_pow_le_exp_mul`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Exact Dirichlet Form Identity and Duhamel Perturbation Bound -/

section DirichletAndDuhamel

variable {d : ℕ}

/-- Exact Dirichlet form identity on $\mathbb{R}^d$:
$-\int g(x)\,(L h)(x)\,dx = \frac{1}{2}\iint (g(x) - g(y))(h(x) - h(y)) K(x, y)\,dy\,dx$. -/
theorem neg_integral_mul_kernelGenOp_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ M₂) (hh_int : Integrable h volume) :
    -(∫ x, g x * kernelGenOp K h x) =
      (1 / 2 : ℝ) * ∫ x, ∫ y, (g x - g y) * (h x - h y) * K x y := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (h 0)).trans (hh_bdd 0)
  have hgh_meas : Measurable (fun x ↦ g x * h x) := hg_meas.mul hh_meas
  have hgh_int : Integrable (fun x ↦ g x * h x) volume :=
    (hg_int.norm.mul_const M₂).mono' hgh_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hh_bdd x) (abs_nonneg _))
  have hgh_bdd : ∀ x, |g x * h x| ≤ M₁ * M₂ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hg_bdd x) (hh_bdd x) (abs_nonneg _) hM₁
  have h1_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g p.1 * h p.1) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
    integrable_prod_mul_kernel hK hgh_meas hgh_int (measurable_const (a := (1 : ℝ)))
      (M := 1) (fun _ ↦ by norm_num)
  have h2_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 * (K p.1 p.2 * h p.2)) (volume.prod volume) :=
    integrable_prod_mul_kernel hK hg_meas hg_int hh_meas hh_bdd
  have h3_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h p.1 * (K p.1 p.2 * g p.2)) (volume.prod volume) :=
    integrable_prod_mul_kernel hK hh_meas hh_int hg_meas hg_bdd
  have h4_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g p.2 * h p.2) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) := by
    have hsw := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr h1_prod
    refine hsw.congr (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y]
  have h1_int : Integrable (fun x ↦ ∫ y, g x * h x * K x y) volume := by
    refine (h1_prod.integral_prod_left).congr (ae_of_all _ fun x ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have h2_int : Integrable (fun x ↦ ∫ y, g x * h y * K x y) volume := by
    refine (h2_prod.integral_prod_left).congr (ae_of_all _ fun x ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have h3_int : Integrable (fun x ↦ ∫ y, g y * h x * K x y) volume := by
    refine (h3_prod.integral_prod_left).congr (ae_of_all _ fun x ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have h4_int : Integrable (fun x ↦ ∫ y, g y * h y * K x y) volume := by
    refine (h4_prod.integral_prod_left).congr (ae_of_all _ fun x ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have hexp : ∀ x, ∫ y, (g x - g y) * (h x - h y) * K x y =
      (∫ y, g x * h x * K x y) - (∫ y, g x * h y * K x y) -
        (∫ y, g y * h x * K x y) + (∫ y, g y * h y * K x y) := fun x ↦ by
    have ha : Integrable (fun y ↦ g x * h x * K x y) volume :=
      (hK.integrable x).const_mul (g x * h x)
    have hb : Integrable (fun y ↦ g x * h y * K x y) volume := by
      have h := (integrable_kernel_mul_of_bdd hK hh_meas hh_bdd x).const_mul (g x)
      exact h.congr (ae_of_all _ fun y ↦ by ring)
    have hc : Integrable (fun y ↦ g y * h x * K x y) volume := by
      have h := (integrable_kernel_mul_of_bdd hK hg_meas hg_bdd x).const_mul (h x)
      exact h.congr (ae_of_all _ fun y ↦ by ring)
    have hd : Integrable (fun y ↦ g y * h y * K x y) volume := by
      have h := integrable_kernel_mul_of_bdd hK hgh_meas hgh_bdd x
      exact h.congr (ae_of_all _ fun y ↦ by ring)
    have hfun : (fun y ↦ (g x - g y) * (h x - h y) * K x y) =
        fun y ↦ ((g x * h x * K x y - g x * h y * K x y) - g y * h x * K x y) +
          g y * h y * K x y := by ext y; ring
    have hab : Integrable (fun y ↦ g x * h x * K x y - g x * h y * K x y) volume := ha.sub hb
    have habc : Integrable
        (fun y ↦ g x * h x * K x y - g x * h y * K x y - g y * h x * K x y) volume := hab.sub hc
    rw [hfun, integral_add habc hd, integral_sub hab hc, integral_sub ha hb]
  simp_rw [hexp]
  have h12 : Integrable
      (fun x ↦ (∫ y, g x * h x * K x y) - ∫ y, g x * h y * K x y) volume := h1_int.sub h2_int
  have h123 : Integrable
      (fun x ↦ (∫ y, g x * h x * K x y) - (∫ y, g x * h y * K x y) -
        ∫ y, g y * h x * K x y) volume := h12.sub h3_int
  rw [integral_add h123 h4_int, integral_sub h12 h3_int, integral_sub h1_int h2_int]
  have e1 : ∫ x, ∫ y, g x * h x * K x y = ∫ x, g x * (kernelRate K x * h x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_const_mul, kernelRate_def]; ring
  have e4 : ∫ x, ∫ y, g y * h y * K x y = ∫ x, g x * (kernelRate K x * h x) := by
    have h4' : (fun x ↦ ∫ y, g y * h y * K x y) =
        fun x ↦ ∫ y, (g y * h y) * (K x y * (1 : ℝ)) := by
      ext x; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
    rw [h4', integral_integral_swap h4_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h5 : (fun x ↦ (g y * h y) * (K x y * (1 : ℝ))) = fun x ↦ (g y * h y) * K y x := by
      ext x; rw [hK.symm x y]; ring
    rw [h5, integral_const_mul, kernelRate_def]; ring
  have e2 : ∫ x, ∫ y, g x * h y * K x y = ∫ x, g x * ∫ y, K x y * h y := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have h5 : (fun y ↦ g x * h y * K x y) = fun y ↦ g x * (K x y * h y) := by ext y; ring
    rw [h5, integral_const_mul]
  have e3 : ∫ x, ∫ y, g y * h x * K x y = ∫ x, g x * ∫ y, K x y * h y := by
    have h5 : (fun x ↦ ∫ y, g y * h x * K x y) = fun x ↦ h x * ∫ y, K x y * g y := by
      ext x
      have h6 : (fun y ↦ g y * h x * K x y) = fun y ↦ h x * (K x y * g y) := by ext y; ring
      rw [h6, integral_const_mul]
    rw [h5, integral_mul_kernel_swap hK hh_meas hh_bdd hh_int hg_meas hg_bdd]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; ring
  rw [e1, e2, e3, e4]
  have hsub : ∫ x, g x * kernelGenOp K h x =
      (∫ x, g x * ∫ y, K x y * h y) - ∫ x, g x * (kernelRate K x * h x) := by
    have hfun : (fun x ↦ g x * kernelGenOp K h x) =
        fun x ↦ g x * (∫ y, K x y * h y) - g x * (kernelRate K x * h x) := by
      ext x; rw [kernelGenOp_def]; ring
    have ha : Integrable (fun x ↦ g x * ∫ y, K x y * h y) volume := by
      rw [← show (fun x ↦ ∫ y, g x * h y * K x y) = fun x ↦ g x * ∫ y, K x y * h y from
        funext fun x ↦ by
          have : (fun y ↦ g x * h y * K x y) = fun y ↦ g x * (K x y * h y) := by ext y; ring
          rw [this, integral_const_mul]]
      exact h2_int
    have hb : Integrable (fun x ↦ g x * (kernelRate K x * h x)) volume := by
      rw [← show (fun x ↦ ∫ y, g x * h x * K x y) = fun x ↦ g x * (kernelRate K x * h x) from
        funext fun x ↦ by rw [integral_const_mul]; rw [kernelRate_def]; ring]
      exact h1_int
    rw [hfun, integral_sub ha hb]
  rw [hsub]; ring

/-- Duhamel $L^\infty$ perturbation comparison between two bounded-rate symmetric jump kernels
$K_1 \le K_2$ whose total jump rate difference is uniformly bounded by $\delta_{\mathrm{rate}}$. -/
theorem abs_integral_mul_kernelSemigroup_sub_le
    {K₁ K₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ₁ Λ₂ δ_rate M₁ M₂ : ℝ}
    (hK₁ : IsBoundedSymmetricKernel K₁ Λ₁) (hK₂ : IsBoundedSymmetricKernel K₂ Λ₂)
    (hle : ∀ x y, K₁ x y ≤ K₂ x y) (hdiff : ∀ x, ∫ y, (K₂ x y - K₁ x y) ≤ δ_rate)
    {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₂) {t : ℝ} (ht : 0 ≤ t) :
    |∫ x, g x * (kernelSemigroup K₂ Λ₂ t f x - kernelSemigroup K₁ Λ₁ t f x)| ≤
      2 * δ_rate * t * M₂ * ∫ x, |g x| := by
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hδ : 0 ≤ δ_rate :=
    (integral_nonneg fun y ↦ sub_nonneg.mpr (hle 0 y)).trans (hdiff 0)
  let φ : ℝ → ℝ := fun s ↦
    ∫ x, kernelSemigroup K₁ Λ₁ (t - s) g x * kernelSemigroup K₂ Λ₂ s f x
  have hφ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivAt φ (∫ x, kernelSemigroup K₁ Λ₁ (t - s) g x *
        (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)) s := fun s hs ↦ by
    let R : ℝ := t + 1
    have hR : 0 ≤ R := by dsimp only [R]; linarith
    obtain ⟨hH_meas, hH_nn, hH_bdd, hH_int, _⟩ :=
      kernelMajorant_props hK₁ hR hg_meas hg_bdd hg_int
    have hQH_int : Integrable (kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g)) volume :=
      (integrable_kernelStepOp_and_le hK₁ hH_meas
        (fun x ↦ by rw [abs_of_nonneg (hH_nn x)]; exact hH_bdd x) hH_int).1
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
      kernelSemigroup K₁ Λ₁ (t - r) g x * kernelSemigroup K₂ Λ₂ r f x
    let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
      -(kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - r) g) x) * kernelSemigroup K₂ Λ₂ r f x +
        kernelSemigroup K₁ Λ₁ (t - r) g x * kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ r f) x
    let C_bd : ℝ :=
      Λ₁ * Real.exp (Λ₁ * R) * (Real.exp (2 * Λ₂ * R) * M₂) +
        Real.exp (Λ₁ * R) * (2 * Λ₂ * (Real.exp (2 * Λ₂ * R) * M₂))
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      C_bd * (kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g) x + kernelMajorant K₁ Λ₁ R g x)
    have hbound_int : Integrable bound volume := (hQH_int.add hH_int).const_mul C_bd
    have hr_abs : ∀ r ∈ Metric.ball s 1, |r| ≤ R ∧ |t - r| ≤ R := fun r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      dsimp only [R]
      constructor <;> rw [abs_le] <;> constructor <;> linarith [hs.1, hs.2]
    have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) volume :=
      Eventually.of_forall fun r ↦
        ((measurable_kernelSemigroup hK₁ hg_meas (t - r)).mul
          (measurable_kernelSemigroup hK₂ hf_meas r)).aestronglyMeasurable
    have hF_int : Integrable (F s) volume :=
      ((integrable_kernelSemigroup_and_le hK₁ hg_meas hg_bdd hg_int (sub_nonneg.mpr hs.2)).1.norm
          |>.mul_const M₂).mono'
        ((measurable_kernelSemigroup hK₁ hg_meas (t - s)).mul
          (measurable_kernelSemigroup hK₂ hf_meas s)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelSemigroup_le hK₂ hf_meas hf_bdd hs.1 x) (abs_nonneg _))
    have hF'_meas : AEStronglyMeasurable (F' s) volume :=
      ((((measurable_kernelGenOp hK₁ (measurable_kernelSemigroup hK₁ hg_meas (t - s))).neg.mul
          (measurable_kernelSemigroup hK₂ hf_meas s)).add
        ((measurable_kernelSemigroup hK₁ hg_meas (t - s)).mul
          (measurable_kernelGenOp hK₂
            (measurable_kernelSemigroup hK₂ hf_meas s))))).aestronglyMeasurable
    have hF'_bd : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball s 1, ‖F' r x‖ ≤ bound x :=
      ae_of_all _ fun x r hr ↦ by
        obtain ⟨hrR, htrR⟩ := hr_abs r hr
        have hP2 : |kernelSemigroup K₂ Λ₂ r f x| ≤ Real.exp (2 * Λ₂ * R) * M₂ :=
          (abs_kernelSemigroup_le_exp hK₂ hf_meas hf_bdd r x).trans
            (mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [hK₂.rate_pos])) hM₂)
        have hL2 : |kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ r f) x| ≤
            2 * Λ₂ * (Real.exp (2 * Λ₂ * R) * M₂) :=
          abs_kernelGenOp_le hK₂ (measurable_kernelSemigroup hK₂ hf_meas r)
            (fun y ↦ (abs_kernelSemigroup_le_exp hK₂ hf_meas hf_bdd r y).trans
              (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith [hK₂.rate_pos])) hM₂)) x
        have hP1 := abs_kernelSemigroup_le_majorant hK₁ hg_meas hg_bdd htrR x
        have hL1 := abs_kernelGenOp_kernelSemigroup_le_majorant hK₁ hg_meas hg_bdd hg_int htrR x
        have hQH_nn : 0 ≤ kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g) x :=
          kernelStepOp_nonneg hK₁ hH_nn x
        dsimp only [F', bound, C_bd]
        rw [Real.norm_eq_abs]
        calc |-(kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - r) g) x) *
                kernelSemigroup K₂ Λ₂ r f x +
              kernelSemigroup K₁ Λ₁ (t - r) g x *
                kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ r f) x|
            ≤ |kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - r) g) x| *
                |kernelSemigroup K₂ Λ₂ r f x| +
              |kernelSemigroup K₁ Λ₁ (t - r) g x| *
                |kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ r f) x| := by
              refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_neg, abs_mul]
          _ ≤ Λ₁ * Real.exp (Λ₁ * R) *
                (kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g) x + kernelMajorant K₁ Λ₁ R g x) *
                (Real.exp (2 * Λ₂ * R) * M₂) +
              Real.exp (Λ₁ * R) * kernelMajorant K₁ Λ₁ R g x *
                (2 * Λ₂ * (Real.exp (2 * Λ₂ * R) * M₂)) := by
              have hΛ₁ := hK₁.rate_pos
              have hΛ₂ := hK₂.rate_pos
              have hQH_nn := kernelStepOp_nonneg hK₁ hH_nn x
              have hH_nn_x := hH_nn x
              exact add_le_add (mul_le_mul hL1 hP2 (abs_nonneg _) (by positivity))
                (mul_le_mul hP1 hL2 (abs_nonneg _) (by positivity))
          _ ≤ (Λ₁ * Real.exp (Λ₁ * R) * (Real.exp (2 * Λ₂ * R) * M₂) +
                Real.exp (Λ₁ * R) * (2 * Λ₂ * (Real.exp (2 * Λ₂ * R) * M₂))) *
                (kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g) x + kernelMajorant K₁ Λ₁ R g x) := by
              have hextra : 0 ≤ Real.exp (Λ₁ * R) * (2 * Λ₂ * (Real.exp (2 * Λ₂ * R) * M₂)) *
                  kernelStepOp K₁ Λ₁ (kernelMajorant K₁ Λ₁ R g) x := by
                have := hK₂.rate_pos; positivity
              linarith
    have hdiff_pt : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball s 1, HasDerivAt (F · x) (F' r x) r :=
      ae_of_all _ fun x r _ ↦ by
        have h1 : HasDerivAt (fun u ↦ kernelSemigroup K₁ Λ₁ (t - u) g x)
            (-(kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - r) g) x)) r := by
          have hc := (hasDerivAt_kernelSemigroup hK₁ hg_meas hg_bdd (t - r) x).comp r
            ((hasDerivAt_const r t).sub (hasDerivAt_id' r))
          simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hc
        have h2 := hasDerivAt_kernelSemigroup hK₂ hf_meas hf_bdd r x
        exact h1.mul h2
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s zero_lt_one) hF_meas hF_int hF'_meas hF'_bd hbound_int hdiff_pt).2
    refine hd.congr_deriv ?_
    have hP1s_meas := measurable_kernelSemigroup hK₁ hg_meas (t - s)
    have hP1s_bdd := abs_kernelSemigroup_le hK₁ hg_meas hg_bdd (sub_nonneg.mpr hs.2)
    have hP1s_int := (integrable_kernelSemigroup_and_le hK₁ hg_meas hg_bdd hg_int
      (sub_nonneg.mpr hs.2)).1
    have hP2s_meas := measurable_kernelSemigroup hK₂ hf_meas s
    have hP2s_bdd := abs_kernelSemigroup_le hK₂ hf_meas hf_bdd hs.1
    have hL1_int : Integrable (fun x ↦
        kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - s) g) x *
          kernelSemigroup K₂ Λ₂ s f x) volume :=
      ((integrable_kernelGenOp_and_le hK₁ hP1s_meas hP1s_bdd hP1s_int).1.norm.mul_const M₂).mono'
        ((measurable_kernelGenOp hK₁ hP1s_meas).mul hP2s_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hP2s_bdd x) (abs_nonneg _))
    have hL2_int : Integrable (fun x ↦
        kernelSemigroup K₁ Λ₁ (t - s) g x *
          kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x) volume :=
      (hP1s_int.norm.mul_const (2 * Λ₂ * M₂)).mono'
        (hP1s_meas.mul (measurable_kernelGenOp hK₂ hP2s_meas)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelGenOp_le hK₂ hP2s_meas hP2s_bdd x) (abs_nonneg _))
    have hL1'_int : Integrable (fun x ↦
        kernelSemigroup K₁ Λ₁ (t - s) g x *
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x) volume :=
      (hP1s_int.norm.mul_const (2 * Λ₁ * M₂)).mono'
        (hP1s_meas.mul (measurable_kernelGenOp hK₁ hP2s_meas)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelGenOp_le hK₁ hP2s_meas hP2s_bdd x) (abs_nonneg _))
    have hF'_eq : ∫ x, F' s x =
        -(∫ x, kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - s) g) x *
          kernelSemigroup K₂ Λ₂ s f x) +
        ∫ x, kernelSemigroup K₁ Λ₁ (t - s) g x *
          kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x := by
      have hfun : (fun x ↦ F' s x) = fun x ↦
          kernelSemigroup K₁ Λ₁ (t - s) g x *
            kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₁ Λ₁ (t - s) g) x *
            kernelSemigroup K₂ Λ₂ s f x := by
        ext x; dsimp only [F']; ring
      rw [hfun, integral_sub hL2_int hL1_int]; ring
    rw [hF'_eq, ← integral_mul_kernelGenOp_eq hK₁ hP1s_meas hP1s_bdd hP1s_int hP2s_meas hP2s_bdd]
    have hsub_eq : (fun x ↦ kernelSemigroup K₁ Λ₁ (t - s) g x *
        (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)) =
        fun x ↦ kernelSemigroup K₁ Λ₁ (t - s) g x * kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelSemigroup K₁ Λ₁ (t - s) g x * kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x := by
      ext x; ring
    rw [hsub_eq, integral_sub hL2_int hL1'_int]; ring
  have hderiv_le : ∀ s ∈ Icc 0 t,
      ‖∫ x, kernelSemigroup K₁ Λ₁ (t - s) g x *
        (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)‖ ≤
      2 * δ_rate * M₂ * ∫ x, |g x| := fun s hs ↦ by
    have hP1s_meas := measurable_kernelSemigroup hK₁ hg_meas (t - s)
    have hP1s_int := (integrable_kernelSemigroup_and_le hK₁ hg_meas hg_bdd hg_int
      (sub_nonneg.mpr hs.2)).1
    have hP1s_l1 := (integrable_kernelSemigroup_and_le hK₁ hg_meas hg_bdd hg_int
      (sub_nonneg.mpr hs.2)).2
    have hP2s_meas := measurable_kernelSemigroup hK₂ hf_meas s
    have hP2s_bdd := abs_kernelSemigroup_le hK₂ hf_meas hf_bdd hs.1
    have hpt_diff : ∀ x,
        |kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x| ≤ 2 * δ_rate * M₂ := fun x ↦ by
      simp only [kernelGenOp_def, kernelRate_def]
      have h1 : (∫ y, K₂ x y * kernelSemigroup K₂ Λ₂ s f y) -
          (∫ y, K₁ x y * kernelSemigroup K₂ Λ₂ s f y) =
          ∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y := by
        rw [← integral_sub (integrable_kernel_mul_of_bdd hK₂ hP2s_meas hP2s_bdd x)
          (integrable_kernel_mul_of_bdd hK₁ hP2s_meas hP2s_bdd x)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
      have h2 : (∫ y, K₂ x y) - (∫ y, K₁ x y) = ∫ y, (K₂ x y - K₁ x y) :=
        (integral_sub (hK₂.integrable x) (hK₁.integrable x)).symm
      have hre : ((∫ y, K₂ x y * kernelSemigroup K₂ Λ₂ s f y) -
            (∫ y, K₂ x y) * kernelSemigroup K₂ Λ₂ s f x) -
          ((∫ y, K₁ x y * kernelSemigroup K₂ Λ₂ s f y) -
            (∫ y, K₁ x y) * kernelSemigroup K₂ Λ₂ s f x) =
          (∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y) -
            (∫ y, (K₂ x y - K₁ x y)) * kernelSemigroup K₂ Λ₂ s f x := by
        rw [← h1, ← h2]; ring
      rw [hre]
      have ha : |∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y| ≤ δ_rate * M₂ := by
        calc |∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y|
            ≤ ∫ y, |(K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, (K₂ x y - K₁ x y) * M₂ := by
              have hint_sub : Integrable (fun y ↦ (K₂ x y - K₁ x y) *
                  kernelSemigroup K₂ Λ₂ s f y) volume := by
                have h := (integrable_kernel_mul_of_bdd hK₂ hP2s_meas hP2s_bdd x).sub
                  (integrable_kernel_mul_of_bdd hK₁ hP2s_meas hP2s_bdd x)
                exact h.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
              refine integral_mono hint_sub.abs
                (((hK₂.integrable x).sub (hK₁.integrable x)).mul_const M₂)
                fun y ↦ ?_
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hle x y))]
              exact mul_le_mul_of_nonneg_left (hP2s_bdd y) (sub_nonneg.mpr (hle x y))
          _ = (∫ y, (K₂ x y - K₁ x y)) * M₂ := integral_mul_const _ _
          _ ≤ δ_rate * M₂ := mul_le_mul_of_nonneg_right (hdiff x) hM₂
      have hb : |(∫ y, (K₂ x y - K₁ x y)) * kernelSemigroup K₂ Λ₂ s f x| ≤ δ_rate * M₂ := by
        rw [abs_mul, abs_of_nonneg (integral_nonneg fun y ↦ sub_nonneg.mpr (hle x y))]
        exact mul_le_mul (hdiff x) (hP2s_bdd x) (abs_nonneg _) hδ
      calc |(∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y) -
            (∫ y, (K₂ x y - K₁ x y)) * kernelSemigroup K₂ Λ₂ s f x|
          ≤ |∫ y, (K₂ x y - K₁ x y) * kernelSemigroup K₂ Λ₂ s f y| +
              |(∫ y, (K₂ x y - K₁ x y)) * kernelSemigroup K₂ Λ₂ s f x| := abs_sub _ _
        _ ≤ δ_rate * M₂ + δ_rate * M₂ := add_le_add ha hb
        _ = 2 * δ_rate * M₂ := by ring
    have hint_diff : Integrable (fun x ↦ kernelSemigroup K₁ Λ₁ (t - s) g x *
        (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
          kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)) volume :=
      (hP1s_int.norm.mul_const (2 * δ_rate * M₂)).mono'
        (hP1s_meas.mul ((measurable_kernelGenOp hK₂ hP2s_meas).sub
          (measurable_kernelGenOp hK₁ hP2s_meas))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hpt_diff x) (abs_nonneg _))
    rw [Real.norm_eq_abs]
    calc |∫ x, kernelSemigroup K₁ Λ₁ (t - s) g x *
            (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
              kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)|
        ≤ ∫ x, |kernelSemigroup K₁ Λ₁ (t - s) g x *
            (kernelGenOp K₂ (kernelSemigroup K₂ Λ₂ s f) x -
              kernelGenOp K₁ (kernelSemigroup K₂ Λ₂ s f) x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * δ_rate * M₂) * |kernelSemigroup K₁ Λ₁ (t - s) g x| := by
          refine integral_mono hint_diff.abs (hP1s_int.abs.const_mul _) fun x ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpt_diff x) (abs_nonneg _)
      _ = (2 * δ_rate * M₂) * ∫ x, |kernelSemigroup K₁ Λ₁ (t - s) g x| := integral_const_mul _ _
      _ ≤ 2 * δ_rate * M₂ * ∫ x, |g x| := mul_le_mul_of_nonneg_left hP1s_l1 (by positivity)
  have hmvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt) hderiv_le ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmvt
  have hφt : φ t = ∫ x, g x * kernelSemigroup K₂ Λ₂ t f x := by
    dsimp only [φ]; simp only [sub_self, kernelSemigroup_zero]
  have hφ0 : φ 0 = ∫ x, g x * kernelSemigroup K₁ Λ₁ t f x := by
    dsimp only [φ]; simp only [sub_zero, kernelSemigroup_zero]
    exact (integral_mul_kernelSemigroup_eq hK₁ hg_meas hg_bdd hg_int hf_meas hf_bdd ht).symm
  have hsub_int : ∫ x, g x * (kernelSemigroup K₂ Λ₂ t f x - kernelSemigroup K₁ Λ₁ t f x) =
      φ t - φ 0 := by
    rw [hφt, hφ0]
    have h1 : (fun x ↦ g x * (kernelSemigroup K₂ Λ₂ t f x - kernelSemigroup K₁ Λ₁ t f x)) =
        fun x ↦ g x * kernelSemigroup K₂ Λ₂ t f x - g x * kernelSemigroup K₁ Λ₁ t f x := by
      ext x; ring
    have ha : Integrable (fun x ↦ g x * kernelSemigroup K₂ Λ₂ t f x) volume :=
      (hg_int.norm.mul_const M₂).mono'
        (hg_meas.mul (measurable_kernelSemigroup hK₂ hf_meas t)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_kernelSemigroup_le hK₂ hf_meas hf_bdd ht x)
            (abs_nonneg _))
    have hb : Integrable (fun x ↦ g x * kernelSemigroup K₁ Λ₁ t f x) volume :=
      (hg_int.norm.mul_const M₂).mono'
        (hg_meas.mul (measurable_kernelSemigroup hK₁ hf_meas t)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_kernelSemigroup_le hK₁ hf_meas hf_bdd ht x)
            (abs_nonneg _))
    rw [h1, integral_sub ha hb]
  rw [hsub_int]
  calc |φ t - φ 0| ≤ 2 * δ_rate * M₂ * (∫ x, |g x|) * t := hmvt
    _ = 2 * δ_rate * t * M₂ * ∫ x, |g x| := by ring

end DirichletAndDuhamel

/-! ### 2. Algebraic $L^{2m}$ Tilted Energy Inequality and Gronwall Estimate -/

section TiltedEnergy

variable {d : ℕ}

/-- Elementary algebraic $L^{2m}$ tilted Dirichlet form inequality: for every integer $m \ge 1$,
$a, b \ge 0$, and $\psi_x, \psi_y \in \mathbb{R}$,
$$2m\,(e^{\psi_x} a^{2m-1} - e^{\psi_y} b^{2m-1})(e^{-\psi_x} a - e^{-\psi_y} b)
  \ge (a^m - b^m)^2 - (2m)^2 \sinh^2(\psi_x - \psi_y)\,(a^{2m} + b^{2m}).$$ -/
theorem tilted_evenPow_quad_ge {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ψx ψy : ℝ) :
    (a ^ m - b ^ m) ^ 2 - (2 * (m : ℝ)) ^ 2 * Real.sinh (ψx - ψy) ^ 2 *
        (a ^ (2 * m) + b ^ (2 * m)) ≤
      2 * (m : ℝ) * (Real.exp ψx * a ^ (2 * m - 1) - Real.exp ψy * b ^ (2 * m - 1)) *
        (Real.exp (-ψx) * a - Real.exp (-ψy) * b) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_sub : 2 * m - 1 + 1 = 2 * m := by omega
  have h1 : (a ^ m - b ^ m) ^ 2 ≤ (m : ℝ) * (a ^ (2 * m - 1) - b ^ (2 * m - 1)) * (a - b) := by
    have hgm := geom_sum₂_mul a b m
    have hgp := geom_sum₂_mul a b (2 * m - 1)
    have hcs : (∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) ^ 2 ≤
        (m : ℝ) * ∑ i ∈ Finset.range m, (a ^ i * b ^ (m - 1 - i)) ^ 2 := by
      simpa only [Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun i ↦ a ^ i * b ^ (m - 1 - i))
    have hsub_sum : ∑ i ∈ Finset.range m, (a ^ i * b ^ (m - 1 - i)) ^ 2 ≤
        ∑ j ∈ Finset.range (2 * m - 1), a ^ j * b ^ (2 * m - 1 - 1 - j) := by
      have hterm : ∀ i ∈ Finset.range m,
          (a ^ i * b ^ (m - 1 - i)) ^ 2 = a ^ (2 * i) * b ^ (2 * m - 1 - 1 - 2 * i) := by
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        have hexp : 2 * (m - 1 - i) = 2 * m - 1 - 1 - 2 * i := by omega
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2, mul_comm (m - 1 - i) 2, hexp]
      rw [Finset.sum_congr rfl hterm]
      have hinj : ∀ i₁ ∈ Finset.range m, ∀ i₂ ∈ Finset.range m, 2 * i₁ = 2 * i₂ → i₁ = i₂ :=
        fun _ _ _ _ h ↦ by omega
      have hmaps : ∀ i ∈ Finset.range m, 2 * i ∈ Finset.range (2 * m - 1) := fun i hi ↦ by
        rw [Finset.mem_range] at hi ⊢; omega
      have hImg : (Finset.range m).image (fun i ↦ 2 * i) ⊆ Finset.range (2 * m - 1) := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact hmaps i hi
      calc ∑ i ∈ Finset.range m, a ^ (2 * i) * b ^ (2 * m - 1 - 1 - 2 * i)
          = ∑ j ∈ (Finset.range m).image (fun i ↦ 2 * i), a ^ j * b ^ (2 * m - 1 - 1 - j) :=
            (Finset.sum_image (f := fun j ↦ a ^ j * b ^ (2 * m - 1 - 1 - j)) hinj).symm
        _ ≤ ∑ j ∈ Finset.range (2 * m - 1), a ^ j * b ^ (2 * m - 1 - 1 - j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hImg fun _ _ _ ↦ by positivity
    calc (a ^ m - b ^ m) ^ 2
        = ((∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) * (a - b)) ^ 2 := by rw [hgm]
      _ = (∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) ^ 2 * (a - b) ^ 2 := mul_pow _ _ 2
      _ ≤ ((m : ℝ) * ∑ i ∈ Finset.range m, (a ^ i * b ^ (m - 1 - i)) ^ 2) * (a - b) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
      _ ≤ ((m : ℝ) * ∑ j ∈ Finset.range (2 * m - 1), a ^ j * b ^ (2 * m - 1 - 1 - j)) *
            (a - b) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_sum hm_pos.le) (sq_nonneg _)
      _ = (m : ℝ) * ((∑ j ∈ Finset.range (2 * m - 1), a ^ j * b ^ (2 * m - 1 - 1 - j)) *
            (a - b)) * (a - b) := by ring
      _ = (m : ℝ) * (a ^ (2 * m - 1) - b ^ (2 * m - 1)) * (a - b) := by rw [hgp]
  let Δ : ℝ := ψx - ψy
  have hexp_pos : Real.exp ψx * Real.exp (-ψy) = Real.cosh Δ + Real.sinh Δ := by
    rw [← Real.exp_add, Real.cosh_add_sinh, ← sub_eq_add_neg]
  have hexp_neg : Real.exp ψy * Real.exp (-ψx) = Real.cosh Δ - Real.sinh Δ := by
    rw [← Real.exp_add, Real.cosh_sub_sinh]; congr 1; dsimp only [Δ]; ring
  have hident : (Real.exp ψx * a ^ (2 * m - 1) - Real.exp ψy * b ^ (2 * m - 1)) *
      (Real.exp (-ψx) * a - Real.exp (-ψy) * b) =
      (a ^ (2 * m - 1) - b ^ (2 * m - 1)) * (a - b) -
        (Real.cosh Δ - 1) * (a ^ (2 * m - 1) * b + a * b ^ (2 * m - 1)) -
        Real.sinh Δ * (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)) := by
    have ha_pow : a ^ (2 * m - 1) * a = a ^ (2 * m) := by rw [← pow_succ, hp_sub]
    have hb_pow : b ^ (2 * m - 1) * b = b ^ (2 * m) := by rw [← pow_succ, hp_sub]
    have hx1 : Real.exp ψx * Real.exp (-ψx) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hy1 : Real.exp ψy * Real.exp (-ψy) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp ψx * a ^ (2 * m - 1) - Real.exp ψy * b ^ (2 * m - 1)) *
            (Real.exp (-ψx) * a - Real.exp (-ψy) * b)
        = (Real.exp ψx * Real.exp (-ψx)) * (a ^ (2 * m - 1) * a) +
            (Real.exp ψy * Real.exp (-ψy)) * (b ^ (2 * m - 1) * b) -
            (Real.exp ψx * Real.exp (-ψy)) * (a ^ (2 * m - 1) * b) -
            (Real.exp ψy * Real.exp (-ψx)) * (a * b ^ (2 * m - 1)) := by ring
      _ = a ^ (2 * m - 1) * a + b ^ (2 * m - 1) * b -
            (Real.cosh Δ + Real.sinh Δ) * (a ^ (2 * m - 1) * b) -
            (Real.cosh Δ - Real.sinh Δ) * (a * b ^ (2 * m - 1)) := by
          rw [hx1, hy1, hexp_pos, hexp_neg, one_mul, one_mul]
      _ = (a ^ (2 * m - 1) - b ^ (2 * m - 1)) * (a - b) -
            (Real.cosh Δ - 1) * (a ^ (2 * m - 1) * b + a * b ^ (2 * m - 1)) -
            Real.sinh Δ * (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)) := by ring
  have hcosh_le : Real.cosh Δ - 1 ≤ (1 / 2 : ℝ) * Real.sinh Δ ^ 2 := by
    have hcsq := Real.cosh_sq_sub_sinh_sq Δ
    have hc1 : 1 ≤ Real.cosh Δ := by
      have hc_pos := Real.cosh_pos Δ
      nlinarith [sq_nonneg (Real.sinh Δ)]
    nlinarith
  have hcross_le : a ^ (2 * m - 1) * b + a * b ^ (2 * m - 1) ≤ a ^ (2 * m) + b ^ (2 * m) := by
    have hmono : 0 ≤ (a ^ (2 * m - 1) - b ^ (2 * m - 1)) * (a - b) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _)) (sub_nonpos.mpr hab)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _)) (sub_nonneg.mpr hba)
    have ha_pow : a ^ (2 * m - 1) * a = a ^ (2 * m) := by rw [← pow_succ, hp_sub]
    have hb_pow : b ^ (2 * m - 1) * b = b ^ (2 * m) := by rw [← pow_succ, hp_sub]
    nlinarith
  have hdiff_abs : |a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)| ≤
      |a ^ m - b ^ m| * (a ^ m + b ^ m) := by
    have hpow2 : a ^ (2 * m) - b ^ (2 * m) = (a ^ m - b ^ m) * (a ^ m + b ^ m) := by
      have ha2 : a ^ (2 * m) = (a ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      have hb2 : b ^ (2 * m) = (b ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [ha2, hb2]; ring
    have ha_pow : a ^ (2 * m - 1) * a = a ^ (2 * m) := by rw [← pow_succ, hp_sub]
    have hb_pow : b ^ (2 * m - 1) * b = b ^ (2 * m) := by rw [← pow_succ, hp_sub]
    have hsum_nn : 0 ≤ a ^ m + b ^ m := by positivity
    rw [← abs_of_nonneg hsum_nn, ← abs_mul, ← hpow2]
    rcases le_total a b with hab | hba
    · have h1le : a ^ (2 * m - 1) * b ≤ a * b ^ (2 * m - 1) := by
        have hp2 : 2 * m - 1 = 1 + (2 * m - 2) := by omega
        rw [hp2, pow_add, pow_add, pow_one, pow_one]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (2 * m - 2)) (mul_nonneg ha hb)
        linarith
      have h2le : a ^ (2 * m) ≤ b ^ (2 * m) := pow_le_pow_left₀ ha hab _
      rw [abs_of_nonpos (sub_nonpos.mpr h1le), abs_of_nonpos (sub_nonpos.mpr h2le)]
      have hfac : (b ^ (2 * m) - a ^ (2 * m)) - (a * b ^ (2 * m - 1) - a ^ (2 * m - 1) * b) =
          (b - a) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) := by
        calc (b ^ (2 * m) - a ^ (2 * m)) - (a * b ^ (2 * m - 1) - a ^ (2 * m - 1) * b)
            = (b ^ (2 * m - 1) * b - a ^ (2 * m - 1) * a) -
                (a * b ^ (2 * m - 1) - a ^ (2 * m - 1) * b) := by rw [ha_pow, hb_pow]
          _ = (b - a) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) := by ring
      have hnn : 0 ≤ (b - a) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) :=
        mul_nonneg (sub_nonneg.mpr hab) (by positivity)
      linarith
    · have h1ge : a * b ^ (2 * m - 1) ≤ a ^ (2 * m - 1) * b := by
        have hp2 : 2 * m - 1 = 1 + (2 * m - 2) := by omega
        rw [hp2, pow_add, pow_add, pow_one, pow_one]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba (2 * m - 2)) (mul_nonneg ha hb)
        linarith
      have h2ge : b ^ (2 * m) ≤ a ^ (2 * m) := pow_le_pow_left₀ hb hba _
      rw [abs_of_nonneg (sub_nonneg.mpr h1ge), abs_of_nonneg (sub_nonneg.mpr h2ge)]
      have hfac : (a ^ (2 * m) - b ^ (2 * m)) - (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)) =
          (a - b) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) := by
        calc (a ^ (2 * m) - b ^ (2 * m)) - (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1))
            = (a ^ (2 * m - 1) * a - b ^ (2 * m - 1) * b) -
                (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)) := by rw [ha_pow, hb_pow]
          _ = (a - b) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) := by ring
      have hnn : 0 ≤ (a - b) * (a ^ (2 * m - 1) + b ^ (2 * m - 1)) :=
        mul_nonneg (sub_nonneg.mpr hba) (by positivity)
      linarith
  have hterm2 : 2 * (m : ℝ) * (Real.cosh Δ - 1) * (a ^ (2 * m - 1) * b + a * b ^ (2 * m - 1)) ≤
      (m : ℝ) * Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)) := by
    have h0 := mul_le_mul hcosh_le hcross_le (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    linarith
  have hterm3 : 2 * (m : ℝ) * (Real.sinh Δ * (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1))) ≤
      (a ^ m - b ^ m) ^ 2 + 2 * (m : ℝ) ^ 2 * Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)) := by
    have hha : (a ^ m + b ^ m) ^ 2 ≤ 2 * (a ^ (2 * m) + b ^ (2 * m)) := by
      have ha2 : a ^ (2 * m) = (a ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      have hb2 : b ^ (2 * m) = (b ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [ha2, hb2]; nlinarith [sq_nonneg (a ^ m - b ^ m)]
    have hamgm : 2 * (m : ℝ) * (|Real.sinh Δ| * (|a ^ m - b ^ m| * (a ^ m + b ^ m))) ≤
        (a ^ m - b ^ m) ^ 2 + (m : ℝ) ^ 2 * Real.sinh Δ ^ 2 * (a ^ m + b ^ m) ^ 2 := by
      have hsq : 0 ≤ (|a ^ m - b ^ m| - (m : ℝ) * |Real.sinh Δ| * (a ^ m + b ^ m)) ^ 2 :=
        sq_nonneg _
      have h1 : |a ^ m - b ^ m| ^ 2 = (a ^ m - b ^ m) ^ 2 := sq_abs _
      have h2 : |Real.sinh Δ| ^ 2 = Real.sinh Δ ^ 2 := sq_abs _
      have hexp : (|a ^ m - b ^ m| - (m : ℝ) * |Real.sinh Δ| * (a ^ m + b ^ m)) ^ 2 =
          (a ^ m - b ^ m) ^ 2 -
            2 * (m : ℝ) * (|Real.sinh Δ| * (|a ^ m - b ^ m| * (a ^ m + b ^ m))) +
            (m : ℝ) ^ 2 * Real.sinh Δ ^ 2 * (a ^ m + b ^ m) ^ 2 := by
        linear_combination h1 + (m : ℝ) ^ 2 * (a ^ m + b ^ m) ^ 2 * h2
      linarith
    have hle1 : Real.sinh Δ * (a ^ (2 * m - 1) * b - a * b ^ (2 * m - 1)) ≤
        |Real.sinh Δ| * (|a ^ m - b ^ m| * (a ^ m + b ^ m)) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg _)
    have hle2 := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    have hle3 := mul_le_mul_of_nonneg_left hha
      (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Real.sinh Δ ^ 2)
    linarith
  have hm_sq : (m : ℝ) * Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)) +
      2 * (m : ℝ) ^ 2 * Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)) ≤
      (2 * (m : ℝ)) ^ 2 * Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)) := by
    have hcoeff : (m : ℝ) + 2 * (m : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : (0 : ℝ) ≤ Real.sinh Δ ^ 2 * (a ^ (2 * m) + b ^ (2 * m)))
    linarith
  rw [mul_assoc (2 * (m : ℝ)), hident]
  linarith

/-- Differentiable $L^{2m}$ tilted energy inequality for the uniformized semigroup
$u_s(x) = e^{\psi(x)} P_s(e^{-\psi} f)(x)$. -/
theorem hasDerivAt_integral_tilted_pow_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M L_ψ Γ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ x, |ψ x| ≤ L_ψ)
    (hΓ : ∀ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * K x y ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
      Real.exp (ψ x) * kernelSemigroup K Λ r (fun y ↦ Real.exp (-ψ y) * f y) x
    ∃ D : ℝ, HasDerivAt (fun r ↦ ∫ x, u r x ^ (2 * m)) D s ∧
      D ≤ -(1 / 2 : ℝ) * (∫ x, ∫ y, (u s x ^ m - u s y ^ m) ^ 2 * K x y) +
        (2 * (m : ℝ)) ^ 2 * Γ * ∫ x, u s x ^ (2 * m) := by
  intro u
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hL : 0 ≤ L_ψ := (abs_nonneg (ψ 0)).trans (hψ_bdd 0)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-ψ y) * f y
  have hg_meas : Measurable g := (hψ_meas.neg.exp).mul hf_meas
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg (Real.exp_pos _).le (hf_nn y)
  have hψ_exp_le : ∀ x, Real.exp (ψ x) ≤ Real.exp L_ψ := fun x ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ_bdd x))
  have hψ_nexp_le : ∀ x, Real.exp (-ψ x) ≤ Real.exp L_ψ := fun x ↦
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ_bdd x))
  have hg_bdd : ∀ y, |g y| ≤ Real.exp L_ψ * M := fun y ↦ by
    dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hψ_nexp_le y) (hf_bdd y) (abs_nonneg _) (Real.exp_pos _).le
  have hg_int : Integrable g volume :=
    (hf_int.norm.const_mul (Real.exp L_ψ)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        dsimp only [g]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hψ_nexp_le y) (abs_nonneg _))
  let R : ℝ := s + 1
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  obtain ⟨hH_meas, hH_nn, hH_bdd, hH_int, _⟩ := kernelMajorant_props hK hR hg_meas hg_bdd hg_int
  have hQH_int : Integrable (kernelStepOp K Λ (kernelMajorant K Λ R g)) volume :=
    (integrable_kernelStepOp_and_le hK hH_meas
      (fun x ↦ by rw [abs_of_nonneg (hH_nn x)]; exact hH_bdd x) hH_int).1
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦ u r x ^ (2 * m)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    (2 * (m : ℝ)) * u r x ^ (2 * m - 1) *
      (Real.exp (ψ x) * kernelGenOp K (kernelSemigroup K Λ r g) x)
  let U_max : ℝ := Real.exp L_ψ * (Real.exp (2 * Λ * R) * (Real.exp L_ψ * M))
  let C_bd : ℝ := (2 * (m : ℝ)) * U_max ^ (2 * m - 1) * Real.exp L_ψ * (Λ * Real.exp (Λ * R))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    C_bd * (kernelStepOp K Λ (kernelMajorant K Λ R g) x + kernelMajorant K Λ R g x)
  have hbound_int : Integrable bound volume := (hQH_int.add hH_int).const_mul C_bd
  have hu_meas : ∀ r, Measurable (u r) := fun r ↦
    (hψ_meas.exp).mul (measurable_kernelSemigroup hK hg_meas r)
  have hus_nn : ∀ x, 0 ≤ u s x := fun x ↦
    mul_nonneg (Real.exp_pos _).le (kernelSemigroup_nonneg hK hg_nn hs x)
  have hus_bdd : ∀ x, |u s x| ≤ Real.exp L_ψ * (Real.exp L_ψ * M) := fun x ↦ by
    dsimp only [u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hψ_exp_le x) (abs_kernelSemigroup_le hK hg_meas hg_bdd hs x)
      (abs_nonneg _) (Real.exp_pos _).le
  have hus_int : Integrable (u s) volume :=
    ((integrable_kernelSemigroup_and_le hK hg_meas hg_bdd hg_int hs).1.norm.const_mul
        (Real.exp L_ψ)).mono' (hu_meas s).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [u]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hψ_exp_le x) (abs_nonneg _))
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) volume :=
    Eventually.of_forall fun r ↦ ((hu_meas r).pow_const (2 * m)).aestronglyMeasurable
  have hF_int : Integrable (F s) volume := by
    have hpow : 2 * m = 1 + (2 * m - 1) := by omega
    refine (hus_int.norm.const_mul ((Real.exp L_ψ * (Real.exp L_ψ * M)) ^ (2 * m - 1))).mono'
      ((hu_meas s).pow_const (2 * m)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    conv_lhs => rw [hpow, pow_add, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hus_bdd x) (2 * m - 1)) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    ((measurable_const.mul ((hu_meas s).pow_const (2 * m - 1))).mul
      (hψ_meas.exp.mul (measurable_kernelGenOp hK
        (measurable_kernelSemigroup hK hg_meas s)))).aestronglyMeasurable
  have hF'_bd : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball s 1, ‖F' r x‖ ≤ bound x :=
    ae_of_all _ fun x r hr ↦ by
      have hrR : |r| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
        dsimp only [R]; rw [abs_le]; constructor <;> linarith
      have hur_le : |u r x| ≤ U_max := by
        dsimp only [u, U_max]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hψ_exp_le x) ?_ (abs_nonneg _) (Real.exp_pos _).le
        exact (abs_kernelSemigroup_le_exp hK hg_meas hg_bdd r x).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [hK.rate_pos])) (by positivity))
      have hL_le := abs_kernelGenOp_kernelSemigroup_le_majorant hK hg_meas hg_bdd hg_int hrR x
      have hQH_nn : 0 ≤ kernelStepOp K Λ (kernelMajorant K Λ R g) x :=
        kernelStepOp_nonneg hK hH_nn x
      have hΛ := hK.rate_pos
      have hH_nn_x := hH_nn x
      dsimp only [F', bound, C_bd]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast m, abs_of_pos (Real.exp_pos _)]
      have h1 : |u r x| ^ (2 * m - 1) ≤ U_max ^ (2 * m - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hur_le _
      have h2 := mul_le_mul
        (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)))
        (mul_le_mul (hψ_exp_le x) hL_le (abs_nonneg _) (Real.exp_pos _).le)
        (by positivity) (by positivity)
      exact h2.trans_eq (by ring)
  have hdiff_pt : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball s 1, HasDerivAt (F · x) (F' r x) r :=
    ae_of_all _ fun x r _ ↦ by
      have hu_d : HasDerivAt (fun t ↦ u t x)
          (Real.exp (ψ x) * kernelGenOp K (kernelSemigroup K Λ r g) x) r :=
        (hasDerivAt_kernelSemigroup hK hg_meas hg_bdd r x).const_mul (Real.exp (ψ x))
      have hpow := hu_d.pow (2 * m)
      refine hpow.congr_deriv ?_
      dsimp only [F']; push_cast; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one) hF_meas hF_int hF'_meas hF'_bd hbound_int hdiff_pt).2
  refine ⟨∫ x, F' s x, hd, ?_⟩
  let w₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (ψ x) * u s x ^ (2 * m - 1)
  let w₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ kernelSemigroup K Λ s g x
  have hw₁_meas : Measurable w₁ := hψ_meas.exp.mul ((hu_meas s).pow_const (2 * m - 1))
  have hw₁_bdd : ∀ x, |w₁ x| ≤ Real.exp L_ψ * (Real.exp L_ψ * (Real.exp L_ψ * M)) ^ (2 * m - 1) :=
    fun x ↦ by
      dsimp only [w₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      exact mul_le_mul (hψ_exp_le x) (pow_le_pow_left₀ (abs_nonneg _) (hus_bdd x) _)
        (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have hw₁_int : Integrable w₁ volume := by
    have hpow : 2 * m - 1 = 1 + (2 * m - 2) := by omega
    refine (hus_int.norm.const_mul
        (Real.exp L_ψ * (Real.exp L_ψ * (Real.exp L_ψ * M)) ^ (2 * m - 2))).mono'
      hw₁_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [w₁]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
      hpow, pow_add, pow_one]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hus_bdd x) (2 * m - 2)
    have h2 := mul_le_mul (hψ_exp_le x) h1 (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (u s x))
    linarith
  have hw₂_meas : Measurable w₂ := measurable_kernelSemigroup hK hg_meas s
  have hw₂_bdd : ∀ x, |w₂ x| ≤ Real.exp L_ψ * M := abs_kernelSemigroup_le hK hg_meas hg_bdd hs
  have hw₂_int : Integrable w₂ volume :=
    (integrable_kernelSemigroup_and_le hK hg_meas hg_bdd hg_int hs).1
  have hw₂_eq : ∀ x, w₂ x = Real.exp (-ψ x) * u s x := fun x ↦ by
    dsimp only [w₂, u]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hF'_rew : ∫ x, F' s x = -(1 / 2 : ℝ) *
      ∫ x, ∫ y, (2 * (m : ℝ) * (w₁ x - w₁ y) * (w₂ x - w₂ y)) * K x y := by
    have h1 : (fun x ↦ F' s x) = fun x ↦ (2 * (m : ℝ)) * (w₁ x * kernelGenOp K w₂ x) := by
      ext x; dsimp only [F', w₁, w₂]; ring
    rw [h1, integral_const_mul]
    have hneg := neg_integral_mul_kernelGenOp_eq hK hw₁_meas hw₁_bdd hw₁_int
      hw₂_meas hw₂_bdd hw₂_int
    have h2 : ∫ x, w₁ x * kernelGenOp K w₂ x =
        -(1 / 2 : ℝ) * ∫ x, ∫ y, (w₁ x - w₁ y) * (w₂ x - w₂ y) * K x y := by linarith
    rw [h2]
    have h3 : (2 * (m : ℝ)) * (-(1 / 2 : ℝ) * ∫ x, ∫ y, (w₁ x - w₁ y) * (w₂ x - w₂ y) * K x y) =
        -(1 / 2 : ℝ) * ∫ x, (2 * (m : ℝ)) * ∫ y, (w₁ x - w₁ y) * (w₂ x - w₂ y) * K x y := by
      rw [integral_const_mul]; ring
    rw [h3]; congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; ring
  have hQ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (2 * (m : ℝ) * (w₁ p.1 - w₁ p.2) * (w₂ p.1 - w₂ p.2)) * K p.1 p.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (2 * (m : ℝ) * (w₁ p.1 - w₁ p.2) * (w₂ p.1 - w₂ p.2)) * K p.1 p.2)
        (volume.prod volume) :=
      (((measurable_const.mul ((hw₁_meas.comp measurable_fst).sub
        (hw₁_meas.comp measurable_snd))).mul
        ((hw₂_meas.comp measurable_fst).sub (hw₂_meas.comp measurable_snd))).mul
        hK.measurable).aestronglyMeasurable
    let M₁ := Real.exp L_ψ * (Real.exp L_ψ * (Real.exp L_ψ * M)) ^ (2 * m - 1)
    let M₂ := Real.exp L_ψ * M
    have hp1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |w₁ p.1| * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
      integrable_prod_mul_kernel hK (continuous_abs.measurable.comp hw₁_meas) hw₁_int.abs
        (measurable_const (a := (1 : ℝ))) (M := 1)
        (fun _ ↦ by norm_num)
    have hp2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |w₁ p.2| * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) := by
      have hsw := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp1
      exact hsw.congr (ae_of_all _ fun ⟨x, y⟩ ↦ by
        simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
    refine ((hp1.add hp2).const_mul (4 * (m : ℝ) * M₂)).mono' hmeas (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (hK.nonneg x y)]
    have hw1s : |w₁ x - w₁ y| ≤ |w₁ x| + |w₁ y| := abs_sub _ _
    have hw2s : |w₂ x - w₂ y| ≤ 2 * M₂ :=
      (abs_sub _ _).trans (by linarith [hw₂_bdd x, hw₂_bdd y])
    have hmul := mul_le_mul hw1s hw2s (abs_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    have hmul3 := mul_le_mul_of_nonneg_right hmul2 (hK.nonneg x y)
    exact (by ring : 2 * (m : ℝ) * |w₁ x - w₁ y| * |w₂ x - w₂ y| * K x y =
      2 * (m : ℝ) * (|w₁ x - w₁ y| * |w₂ x - w₂ y|) * K x y) ▸ hmul3.trans_eq (by ring)
  have hE_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u s p.1 ^ m - u s p.2 ^ m) ^ 2 * K p.1 p.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u s p.1 ^ m - u s p.2 ^ m) ^ 2 * K p.1 p.2) (volume.prod volume) :=
      ((((((hu_meas s).pow_const m).comp measurable_fst).sub
        (((hu_meas s).pow_const m).comp measurable_snd)).pow_const 2).mul
        hK.measurable).aestronglyMeasurable
    have hp1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u s p.1 ^ (2 * m)) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
      integrable_prod_mul_kernel hK ((hu_meas s).pow_const (2 * m)) hF_int
        (measurable_const (a := (1 : ℝ)))
        (M := 1) (fun _ ↦ by norm_num)
    have hp2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u s p.2 ^ (2 * m)) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) := by
      have hsw := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp1
      exact hsw.congr (ae_of_all _ fun ⟨x, y⟩ ↦ by
        simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
    refine ((hp1.add hp2).const_mul 2).mono' hmeas (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hK.nonneg x y)]
    have hsq : (u s x ^ m - u s y ^ m) ^ 2 ≤ 2 * (u s x ^ (2 * m) + u s y ^ (2 * m)) := by
      have hx : u s x ^ (2 * m) = (u s x ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      have hy : u s y ^ (2 * m) = (u s y ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hx, hy]; nlinarith [sq_nonneg (u s x ^ m + u s y ^ m)]
    exact (mul_le_mul_of_nonneg_right hsq (hK.nonneg x y)).trans_eq (by ring)
  have hS_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sinh (ψ p.1 - ψ p.2) ^ 2 * (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m)) * K p.1 p.2)
      (volume.prod volume) := by
    have hsinh_bdd : ∀ x y, Real.sinh (ψ x - ψ y) ^ 2 ≤ Real.sinh (2 * L_ψ) ^ 2 := fun x y ↦ by
      have h1 : |ψ x - ψ y| ≤ 2 * L_ψ :=
        (abs_sub _ _).trans (by linarith [hψ_bdd x, hψ_bdd y])
      have h2 : |Real.sinh (ψ x - ψ y)| ≤ Real.sinh (2 * L_ψ) := by
        have hsinh_mono : ∀ {a b : ℝ}, a ≤ b → Real.sinh a ≤ Real.sinh b := fun {a b} hab ↦ by
          rw [Real.sinh_eq, Real.sinh_eq]
          linarith [Real.exp_le_exp.mpr hab, Real.exp_le_exp.mpr (neg_le_neg hab)]
        rw [abs_le]
        have h1' := abs_le.mp h1
        exact ⟨by rw [← Real.sinh_neg]; exact hsinh_mono h1'.1, hsinh_mono h1'.2⟩
      rw [← sq_abs (Real.sinh (ψ x - ψ y))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.sinh (ψ p.1 - ψ p.2) ^ 2 * (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m)) * K p.1 p.2)
        (volume.prod volume) :=
      ((((Real.continuous_sinh.measurable.comp ((hψ_meas.comp measurable_fst).sub
        (hψ_meas.comp measurable_snd))).pow_const 2).mul
        ((((hu_meas s).pow_const (2 * m)).comp measurable_fst).add
          (((hu_meas s).pow_const (2 * m)).comp measurable_snd))).mul
        hK.measurable).aestronglyMeasurable
    have hp1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u s p.1 ^ (2 * m)) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
      integrable_prod_mul_kernel hK ((hu_meas s).pow_const (2 * m)) hF_int
        (measurable_const (a := (1 : ℝ)))
        (M := 1) (fun _ ↦ by norm_num)
    have hp2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u s p.2 ^ (2 * m)) * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) := by
      have hsw := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp1
      exact hsw.congr (ae_of_all _ fun ⟨x, y⟩ ↦ by
        simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
    refine ((hp1.add hp2).const_mul (Real.sinh (2 * L_ψ) ^ 2)).mono' hmeas
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (add_nonneg (pow_nonneg (hus_nn x) _) (pow_nonneg (hus_nn y) _)),
      abs_of_nonneg (hK.nonneg x y)]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsinh_bdd x y)
        (add_nonneg (pow_nonneg (hus_nn x) (2 * m)) (pow_nonneg (hus_nn y) (2 * m))))
      (hK.nonneg x y)
    exact hmul.trans_eq (by ring)
  have hQ_ge : ∫ x, ∫ y, ((u s x ^ m - u s y ^ m) ^ 2 -
        (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ x - ψ y) ^ 2 *
          (u s x ^ (2 * m) + u s y ^ (2 * m))) * K x y ≤
      ∫ x, ∫ y, (2 * (m : ℝ) * (w₁ x - w₁ y) * (w₂ x - w₂ y)) * K x y := by
    have hL_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((u s p.1 ^ m - u s p.2 ^ m) ^ 2 -
          (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
            (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m))) * K p.1 p.2) (volume.prod volume) := by
      have hsub := hE_prod.sub (hS_prod.const_mul ((2 * (m : ℝ)) ^ 2))
      exact hsub.congr (ae_of_all _ fun ⟨x, y⟩ ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [← integral_prod _ hL_prod, ← integral_prod _ hQ_prod]
    refine integral_mono hL_prod hQ_prod fun ⟨x, y⟩ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg x y)
    rw [hw₂_eq x, hw₂_eq y]
    exact tilted_evenPow_quad_ge hm (hus_nn x) (hus_nn y) (ψ x) (ψ y)
  have hL_split : ∫ x, ∫ y, ((u s x ^ m - u s y ^ m) ^ 2 -
        (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ x - ψ y) ^ 2 *
          (u s x ^ (2 * m) + u s y ^ (2 * m))) * K x y =
      (∫ x, ∫ y, (u s x ^ m - u s y ^ m) ^ 2 * K x y) -
        (2 * (m : ℝ)) ^ 2 * ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 *
          (u s x ^ (2 * m) + u s y ^ (2 * m)) * K x y := by
    have h1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ((u s p.1 ^ m - u s p.2 ^ m) ^ 2 -
          (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
            (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m))) * K p.1 p.2 ∂(volume.prod volume) =
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (u s p.1 ^ m - u s p.2 ^ m) ^ 2 * K p.1 p.2 ∂(volume.prod volume)) -
          (2 * (m : ℝ)) ^ 2 * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
              (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m)) * K p.1 p.2 ∂(volume.prod volume) := by
      have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ((u s p.1 ^ m - u s p.2 ^ m) ^ 2 -
            (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
              (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m))) * K p.1 p.2) =
          fun p ↦ (u s p.1 ^ m - u s p.2 ^ m) ^ 2 * K p.1 p.2 -
            (2 * (m : ℝ)) ^ 2 * (Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
              (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m)) * K p.1 p.2) := by
        ext ⟨x, y⟩; ring
      rw [hfun, integral_sub hE_prod (hS_prod.const_mul _), integral_const_mul]
    rw [integral_prod _ hE_prod, integral_prod _ hS_prod] at h1
    have hL_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((u s p.1 ^ m - u s p.2 ^ m) ^ 2 -
          (2 * (m : ℝ)) ^ 2 * Real.sinh (ψ p.1 - ψ p.2) ^ 2 *
            (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m))) * K p.1 p.2) (volume.prod volume) :=
      (hE_prod.sub (hS_prod.const_mul ((2 * (m : ℝ)) ^ 2))).congr
        (ae_of_all _ fun ⟨x, y⟩ ↦ by dsimp only [Pi.sub_apply]; ring)
    rwa [integral_prod _ hL_prod] at h1
  have hS_le : ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 *
      (u s x ^ (2 * m) + u s y ^ (2 * m)) * K x y ≤ 2 * Γ * ∫ x, u s x ^ (2 * m) := by
    have hS1_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sinh (ψ p.1 - ψ p.2) ^ 2 * u s p.1 ^ (2 * m) * K p.1 p.2) (volume.prod volume) := by
      refine hS_prod.mono'
        ((((Real.continuous_sinh.measurable.comp ((hψ_meas.comp measurable_fst).sub
          (hψ_meas.comp measurable_snd))).pow_const 2).mul
          (((hu_meas s).pow_const (2 * m)).comp measurable_fst)).mul
          hK.measurable).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hus_nn x) _))
          (hK.nonneg x y))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (hus_nn y) _))
          (sq_nonneg _)) (hK.nonneg x y)
    have hS2_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sinh (ψ p.1 - ψ p.2) ^ 2 * u s p.2 ^ (2 * m) * K p.1 p.2) (volume.prod volume) := by
      have hsw := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hS1_prod
      refine hsw.congr (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y]
      have hsin : Real.sinh (ψ y - ψ x) ^ 2 = Real.sinh (ψ x - ψ y) ^ 2 := by
        rw [← neg_sub (ψ x), Real.sinh_neg, neg_sq]
      rw [hsin]
    have hsplit : ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 *
        (u s x ^ (2 * m) + u s y ^ (2 * m)) * K x y =
        2 * ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * u s x ^ (2 * m) * K x y := by
      rw [← integral_prod _ hS_prod]
      have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.sinh (ψ p.1 - ψ p.2) ^ 2 * (u s p.1 ^ (2 * m) + u s p.2 ^ (2 * m)) * K p.1 p.2) =
          fun p ↦ Real.sinh (ψ p.1 - ψ p.2) ^ 2 * u s p.1 ^ (2 * m) * K p.1 p.2 +
            Real.sinh (ψ p.1 - ψ p.2) ^ 2 * u s p.2 ^ (2 * m) * K p.1 p.2 := by
        ext ⟨x, y⟩; ring
      have hswap2 := integral_integral_swap
        (f := fun x y ↦ Real.sinh (ψ x - ψ y) ^ 2 * u s y ^ (2 * m) * K x y) hS2_prod
      rw [hfun, integral_add hS1_prod hS2_prod, integral_prod _ hS1_prod,
        integral_prod _ hS2_prod, hswap2]
      have heq2 : ∫ y, ∫ x, Real.sinh (ψ x - ψ y) ^ 2 * u s y ^ (2 * m) * K x y =
          ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * u s x ^ (2 * m) * K x y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [hK.symm x y]
        have hsin : Real.sinh (ψ x - ψ y) ^ 2 = Real.sinh (ψ y - ψ x) ^ 2 := by
          rw [← neg_sub (ψ y), Real.sinh_neg, neg_sq]
        rw [hsin]
      rw [heq2]; ring
    rw [hsplit]
    have hinner : ∫ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * u s x ^ (2 * m) * K x y ≤
        Γ * ∫ x, u s x ^ (2 * m) := by
      have heq : (fun x ↦ ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * u s x ^ (2 * m) * K x y) =
          fun x ↦ u s x ^ (2 * m) * ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * K x y := by
        ext x
        have h1 : (fun y ↦ Real.sinh (ψ x - ψ y) ^ 2 * u s x ^ (2 * m) * K x y) =
            fun y ↦ u s x ^ (2 * m) * (Real.sinh (ψ x - ψ y) ^ 2 * K x y) := by ext y; ring
        rw [h1, integral_const_mul]
      rw [heq, ← integral_const_mul]
      refine integral_mono (heq ▸ hS1_prod.integral_prod_left) (hF_int.const_mul Γ) fun x ↦ ?_
      have := mul_le_mul_of_nonneg_left (hΓ x) (pow_nonneg (hus_nn x) (2 * m))
      linarith
    linarith
  rw [hF'_rew]
  rw [hL_split] at hQ_ge
  nlinarith

/-- Gronwall $L^{2m}$ tilted energy bound:
$\int u_t^{2m} \le e^{(2m)^2 \Gamma (t - s)} \int u_s^{2m}$ for $0 \le s \le t$. -/
theorem integral_tilted_pow_le_exp_mul
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M L_ψ Γ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ x, |ψ x| ≤ L_ψ)
    (hΓ : ∀ x, ∫ y, Real.sinh (ψ x - ψ y) ^ 2 * K x y ≤ Γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume)
    {m : ℕ} (hm : 1 ≤ m) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
      Real.exp (ψ x) * kernelSemigroup K Λ r (fun y ↦ Real.exp (-ψ y) * f y) x
    ∫ x, u t x ^ (2 * m) ≤
      Real.exp ((2 * (m : ℝ)) ^ 2 * Γ * (t - s)) * ∫ x, u s x ^ (2 * m) := by
  intro u
  let c : ℝ := (2 * (m : ℝ)) ^ 2 * Γ
  let h : ℝ → ℝ := fun r ↦ Real.exp (-(c * r)) * ∫ x, u r x ^ (2 * m)
  have hh_deriv : ∀ r ≥ 0, ∃ D, HasDerivAt h D r ∧ D ≤ 0 := fun r hr ↦ by
    obtain ⟨D, hD, hD_le⟩ := hasDerivAt_integral_tilted_pow_le hK hψ_meas hψ_bdd hΓ
      hf_meas hf_nn hf_bdd hf_int hm hr
    have hexp : HasDerivAt (fun q ↦ Real.exp (-(c * q))) (-c * Real.exp (-(c * r))) r := by
      have h0 : HasDerivAt (fun q ↦ (-c) * q) (-c) r := by
        simpa only [mul_one] using (hasDerivAt_id' r).const_mul (-c)
      have h1 : HasDerivAt (fun q ↦ -(c * q)) (-c) r :=
        h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by ring)
      simpa only [mul_comm] using h1.exp
    refine ⟨-c * Real.exp (-(c * r)) * (∫ x, u r x ^ (2 * m)) + Real.exp (-(c * r)) * D,
      hexp.mul hD, ?_⟩
    have he_nn : 0 ≤ ∫ x, ∫ y, (u r x ^ m - u r y ^ m) ^ 2 * K x y :=
      integral_nonneg fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (sq_nonneg _) (hK.nonneg x y)
    have hD_le' : D ≤ c * ∫ x, u r x ^ (2 * m) := by dsimp only [c]; linarith
    have h1 : -c * Real.exp (-(c * r)) * (∫ x, u r x ^ (2 * m)) +
        Real.exp (-(c * r)) * D =
        Real.exp (-(c * r)) * (D - c * ∫ x, u r x ^ (2 * m)) := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hD_le')
  have hanti : AntitoneOn h (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro r hr
      obtain ⟨_, hD, _⟩ := hh_deriv r hr
      exact hD.continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨_, hD, _⟩ := hh_deriv r (interior_subset hr)
      exact hD.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨D, hD, hD_le⟩ := hh_deriv r (interior_subset hr)
      rwa [hD.deriv]
  have hst_le := hanti hs (hs.trans hst) hst
  dsimp only [h] at hst_le
  have hmul := mul_le_mul_of_nonneg_left hst_le (Real.exp_pos (c * t)).le
  calc ∫ x, u t x ^ (2 * m)
      = Real.exp (c * t) * (Real.exp (-(c * t)) * ∫ x, u t x ^ (2 * m)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * t) * (Real.exp (-(c * s)) * ∫ x, u s x ^ (2 * m)) := hmul
    _ = Real.exp (c * (t - s)) * ∫ x, u s x ^ (2 * m) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end TiltedEnergy

end ProbabilityTheory

end
