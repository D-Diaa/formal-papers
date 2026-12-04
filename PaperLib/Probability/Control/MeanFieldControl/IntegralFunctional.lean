module

public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
public import PaperLib.Probability.Control.MeanFieldControl.LionsHessian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lions Regularity of Linear and Quadratic Integral Functionals and Witnesses

This module proves explicit $\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ and
$C^{1,2}_{\mathrm{b,loc}}([0, T] \times \mathcal{P}_2(\mathbb{R}^d))$ Lions differentiability
theorems for the linear expectation functional `wassersteinIntegral` and the negated squared
expectation functional `wassersteinQuadratic`, together with concrete positive and negative
witnesses:

1. **Linear integral functionals (`isLionsC2On_wassersteinIntegral`)**: for any
   $\varphi \in C^2(\mathbb{R}^d; \mathbb{R})$ with continuous bounded Hessian,
   $L_\varphi(\mu) = \int \varphi\,\mathrm{d}\mu$ belongs to
   $\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ with
   $\partial_\mu L_\varphi(\mu; x) = \nabla\varphi(x)$,
   $\partial_x\partial_\mu L_\varphi(\mu; x) = \nabla^2\varphi(x)$, and
   $\partial_\mu^2 L_\varphi(\mu; x, y) = 0$.
2. **Negated quadratic integral functionals (`isLionsC2On_wassersteinQuadratic`,
   `isLionsTimeC12LocOn_wassersteinQuadratic`)**: $Q_\varphi(\mu) = -L_\varphi(\mu)^2$ belongs to
   $\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ with $\partial_\mu Q_\varphi(\mu; x) =
   -2 L_\varphi(\mu)\nabla\varphi(x)$, $\partial_x\partial_\mu Q_\varphi(\mu; x) =
   -2 L_\varphi(\mu)\nabla^2\varphi(x)$, and $\partial_\mu^2 Q_\varphi(\mu; x, y) =
   -2\nabla\varphi(x)\nabla\varphi(y)^\top$; if in addition $\nabla\varphi$ is bounded,
   $(t, \mu) \mapsto Q_\varphi(\mu)$ belongs to $C^{1,2}_{\mathrm{b,loc}}([0, T] \times
   \mathcal{P}_2(\mathbb{R}^d))$.
3. **Domain-authentic positive and negative witnesses**:
   `isLionsTimeC12LocOn_logCosh_quadratic` establishes $C^{1,2}_{\mathrm{b,loc}}$ regularity for
   $\varphi(x) = \log(\cosh x_0) + 1$ in dimension $d = 1$, while
   `not_hasLionsDerivOnSpace_abs_coord` proves that $\mu \mapsto \int |x_0|\,\mathrm{d}\mu(x)$
   is not Lions differentiable on any probability space in positive dimension.

## Main declarations

- `PaperLib.ProbabilityTheory.isLionsC2On_wassersteinIntegral`,
  `PaperLib.ProbabilityTheory.isLionsC2On_wassersteinQuadratic`,
  `PaperLib.ProbabilityTheory.isLionsTimeC12LocOn_wassersteinQuadratic`.
- `PaperLib.ProbabilityTheory.isLionsTimeC12LocOn_logCosh_quadratic`,
  `PaperLib.ProbabilityTheory.not_hasLionsDerivOnSpace_abs_coord`.

## References

- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I:
  Mean Field FBSDEs, Control, and Games*, Probability Theory and Stochastic Modelling 83,
  Springer, 2018 (doi:10.1007/978-3-319-58920-6).
- R. Buckdahn, J. Li, S. Peng, and C. Rainer, "Mean-field stochastic differential equations and
  associated PDEs," *The Annals of Probability* 45(2):824–878, 2017 (doi:10.1214/15-aop1076).
- R. Carmona and F. Delarue, "Forward-backward stochastic differential equations and controlled
  McKean–Vlasov dynamics," *The Annals of Probability* 43(5):2647–2700, 2015
  (doi:10.1214/14-aop946).
- J.-F. Chassagneux, D. Crisan, and F. Delarue, *A Probabilistic Approach to Classical Solutions of
  the Master Equation for Large Population Equilibria*, Memoirs of the AMS 1379, 2022
  (doi:10.1090/memo/1379).
- A. Bensoussan, J. Frehse, and P. Yam, *Mean Field Games and Mean Field Type Control Theory*,
  SpringerBriefs in Mathematics, Springer, 2013 (doi:10.1007/978-1-4614-8508-7).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "P₂(" d ")" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "M(" d ")" => Matrix (Fin d) (Fin d) ℝ

section IntegralFunctionals

private lemma norm_grad_le_of_hessian_bound {d : ℕ}
    {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂)
    (x : E(d)) : ‖grad x‖ ≤ ‖grad 0‖ + M₂ * ‖x‖ := by
  have hdiff : ‖grad x - grad 0‖ ≤ M₂ * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ ↦ (hgrad_hess y).hasFDerivWithinAt) (fun y _ ↦ hM₂ y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero] at hdiff
  linarith [norm_sub_norm_le (grad x) (grad 0), hdiff]

private lemma taylor_remainder_le_of_hessian_bound {d : ℕ} {φ : E(d) → ℝ}
    {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hgrad_cont : Continuous grad)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂)
    (x h : E(d)) :
    |φ (x + h) - φ x - ⟪grad x, h⟫| ≤ (M₂ / 2) * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (x + t • h) - φ x - t * ⟪grad x, h⟫
  let g' : ℝ → ℝ := fun t ↦ ⟪grad (x + t • h) - grad x, h⟫
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h1 := (hφ_grad (x + t • h)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪grad x, h⟫) ⟪grad x, h⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪grad x, h⟫
    refine ((h1.sub_const (φ x)).sub h2).congr_deriv ?_
    simp only [g', innerSL_apply_apply, inner_sub_left]
  have hg'_cont : Continuous g' :=
    ((hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).inner continuous_const
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ (M₂ * ‖h‖ ^ 2) * t := fun t ht ↦ by
    have hmean : ‖grad (x + t • h) - grad x‖ ≤ M₂ * ‖t • h‖ := by
      simpa [add_sub_cancel_left] using
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ ↦ (hgrad_hess y).hasFDerivWithinAt) (fun y _ ↦ hM₂ y)
          convex_univ (Set.mem_univ x) (Set.mem_univ (x + t • h))
    rw [norm_smul, Real.norm_of_nonneg ht.1] at hmean
    calc |⟪grad (x + t • h) - grad x, h⟫|
        ≤ ‖grad (x + t • h) - grad x‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (M₂ * (t * ‖h‖)) * ‖h‖ := mul_le_mul_of_nonneg_right hmean (norm_nonneg h)
      _ = (M₂ * ‖h‖ ^ 2) * t := by ring
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      hg'_cont.continuousOn.intervalIntegrable).symm
  have hdiff : φ (x + h) - φ x - ⟪grad x, h⟫ = g 1 - g 0 := by simp [g]
  rw [hdiff, hftc, intervalIntegral.integral_of_le zero_le_one]
  calc |∫ t in Set.Ioc (0 : ℝ) 1, g' t|
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |g' t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (M₂ * ‖h‖ ^ 2) * t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hg'_bound t (Set.Ioc_subset_Icc_self ht)
    _ = (M₂ / 2) * ‖h‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_id]
        ring

private lemma sub_le_taylor_quad_bound {d : ℕ} {φ : E(d) → ℝ}
    {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hgrad_cont : Continuous grad)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂)
    (x y : E(d)) :
    |φ x - φ y| ≤ (‖grad 0‖ + M₂ * ‖y‖) * ‖x - y‖ + (M₂ / 2) * ‖x - y‖ ^ 2 := by
  have htay := taylor_remainder_le_of_hessian_bound hφ_grad hgrad_hess hgrad_cont hM₂ y (x - y)
  rw [add_sub_cancel] at htay
  have hgrad_y : ‖grad y‖ ≤ ‖grad 0‖ + M₂ * ‖y‖ := norm_grad_le_of_hessian_bound hgrad_hess hM₂ y
  calc |φ x - φ y|
      = |(φ x - φ y - ⟪grad y, x - y⟫) + ⟪grad y, x - y⟫| := by ring_nf
    _ ≤ |φ x - φ y - ⟪grad y, x - y⟫| + |⟪grad y, x - y⟫| := abs_add_le _ _
    _ ≤ (M₂ / 2) * ‖x - y‖ ^ 2 + ‖grad y‖ * ‖x - y‖ :=
        add_le_add htay (abs_real_inner_le_norm _ _)
    _ ≤ (M₂ / 2) * ‖x - y‖ ^ 2 + (‖grad 0‖ + M₂ * ‖y‖) * ‖x - y‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hgrad_y (norm_nonneg _)) _
    _ = (‖grad 0‖ + M₂ * ‖y‖) * ‖x - y‖ + (M₂ / 2) * ‖x - y‖ ^ 2 := add_comm _ _

private lemma memLp_grad_comp_of_hessian_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hM₂_nn : 0 ≤ M₂)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hgrad_cont : Continuous grad)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂)
    {X : Ω → E(d)} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ grad (X ω)) 2 P := by
  refine ((memLp_const ‖grad 0‖).add (hX.norm.const_mul M₂)).mono'
    (hgrad_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  have h0 := norm_grad_le_of_hessian_bound hgrad_hess hM₂ (X ω)
  have hpos : 0 ≤ ‖grad 0‖ + M₂ * ‖X ω‖ := by positivity
  simpa [Real.norm_of_nonneg hpos] using h0

private lemma integrable_comp_of_hessian_bound {d : ℕ} {φ : E(d) → ℝ}
    {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hφ_cont : Continuous φ) (hgrad_cont : Continuous grad)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂)
    (μ : P₂(d)) :
    Integrable φ ((μ : ProbabilityMeasure E(d)) : Measure E(d)) := by
  have hnorm_memLp := memLp_norm_of_wassersteinSpace μ
  have hnorm1 : Integrable (fun x : E(d) ↦ ‖x‖) ((μ : ProbabilityMeasure E(d)) : Measure E(d)) :=
    (hnorm_memLp.mono_exponent one_le_two).integrable le_rfl
  have hnorm2 : Integrable (fun x : E(d) ↦ ‖x‖ ^ 2)
      ((μ : ProbabilityMeasure E(d)) : Measure E(d)) := by
    simpa [Real.rpow_two] using hnorm_memLp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine (((integrable_const |φ 0|).add (hnorm1.const_mul ‖grad 0‖)).add
    (hnorm2.const_mul (M₂ / 2))).mono' hφ_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hsub := sub_le_taylor_quad_bound hφ_grad hgrad_hess hgrad_cont hM₂ x 0
  rw [sub_zero, norm_zero, mul_zero, add_zero] at hsub
  change |φ x| ≤ |φ 0| + ‖grad 0‖ * ‖x‖ + M₂ / 2 * ‖x‖ ^ 2
  linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]

private lemma continuous_wassersteinIntegral_of_hessian_bound {d : ℕ} {φ : E(d) → ℝ}
    {grad : E(d) → E(d)} {hess : E(d) → M(d)} {M₂ : ℝ}
    (hM₂_nn : 0 ≤ M₂)
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hφ_cont : Continuous φ) (hgrad_cont : Continuous grad)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂) :
    Continuous (fun μ : P₂(d) ↦ wassersteinIntegral μ φ) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hgrad_memLp : MemLp (fun y : E(d) ↦ ‖grad 0‖ + M₂ * ‖y‖) 2
      ((μ : ProbabilityMeasure E(d)) : Measure E(d)) :=
    (memLp_const ‖grad 0‖).add ((memLp_norm_of_wassersteinSpace μ).const_mul M₂)
  set A : ℝ := ‖hgrad_memLp.toLp (fun y : E(d) ↦ ‖grad 0‖ + M₂ * ‖y‖)‖
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hW_bound : ∀ ν : P₂(d),
      |wassersteinIntegral ν φ - wassersteinIntegral μ φ| ≤
        A * dist ν μ + (M₂ / 2) * dist ν μ ^ 2 := by
    intro ν
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν μ
    set δ : ℝ := min 1 (ε / (A + M₂ * (dist ν μ + 1) + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1
      (ENNReal.lt_add_right hne (ENNReal.ofReal_pos.2 hδ_pos).ne')
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hf1 : Integrable (fun z : E(d) × E(d) ↦ φ z.1) π :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable
        (integrable_comp_of_hessian_bound hφ_grad hgrad_hess hφ_cont hgrad_cont hM₂ ν)
    have hf2 : Integrable (fun z : E(d) × E(d) ↦ φ z.2) π :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable
        (integrable_comp_of_hessian_bound hφ_grad hgrad_hess hφ_cont hgrad_cont hM₂ μ)
    have hdiff : wassersteinIntegral ν φ - wassersteinIntegral μ φ =
        ∫ z, (φ z.1 - φ z.2) ∂π := by
      rw [integral_sub hf1 hf2, wassersteinIntegral_apply, wassersteinIntegral_apply,
        hπ.integral_comp_fst hφ_cont.aestronglyMeasurable,
        hπ.integral_comp_snd hφ_cont.aestronglyMeasurable]
    have hmeas_norm : AEStronglyMeasurable (fun z : E(d) × E(d) ↦ ‖z.1 - z.2‖) π :=
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hEq := eLpNorm_congr_eNorm_ae (p := 2) hmeas_norm measurable_edist.aestronglyMeasurable
      (.of_forall fun z : E(d) × E(d) ↦ by simp [eDist_eq_eNorm_sub])
    have hdist_lp2 : MemLp (fun z : E(d) × E(d) ↦ ‖z.1 - z.2‖) 2 π := by
      rw [memLp_iff, hEq]; exact lt_of_lt_of_le hπlt le_top
    have hG_lp2 : MemLp (fun z : E(d) × E(d) ↦ ‖grad 0‖ + M₂ * ‖z.2‖) 2 π :=
      hgrad_memLp.comp_measurePreserving hπ.measurePreserving_snd
    have h_l2_sq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ (dist ν μ + δ) ^ 2 := by
      have hr : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π =
          (eLpNorm (fun z : E(d) × E(d) ↦ ‖z.1 - z.2‖) 2 π).toReal ^ 2 := by
        rw [hdist_lp2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (norm_nonneg _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
        simp
      rw [hr]
      have htop : TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure E(d)) : Measure E(d))
          ((μ : ProbabilityMeasure E(d)) : Measure E(d)) + ENNReal.ofReal δ ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩
      have h1 : (eLpNorm (fun z : E(d) × E(d) ↦ ‖z.1 - z.2‖) 2 π).toReal ≤ dist ν μ + δ := by
        rw [hEq, TauCeti.WassersteinSpace.dist_def, ← ENNReal.toReal_ofReal hδ_pos.le,
          ← ENNReal.toReal_add hne ENNReal.ofReal_ne_top]
        exact ENNReal.toReal_mono htop hπlt.le
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    have h_l2_dist : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) ^ (1 / 2 : ℝ) ≤ dist ν μ + δ := by
      calc (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) ^ (1 / 2 : ℝ)
          ≤ ((dist ν μ + δ) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) h_l2_sq (by norm_num)
        _ = dist ν μ + δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have h_G_norm : (∫ z, (‖grad 0‖ + M₂ * ‖z.2‖) ^ 2 ∂π) ^ (1 / 2 : ℝ) = A := by
      have hA_eq : A = (∫ y, (‖grad 0‖ + M₂ * ‖y‖) ^ 2 ∂
          ((μ : ProbabilityMeasure E(d)) : Measure E(d))) ^ (1 / 2 : ℝ) := by
        dsimp only [A]
        rw [Lp.norm_toLp,
          hgrad_memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div]
        congr 1
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        have hpos : 0 ≤ ‖grad 0‖ + M₂ * ‖y‖ := by positivity
        change ‖‖grad 0‖ + M₂ * ‖y‖‖ ^ 2 = (‖grad 0‖ + M₂ * ‖y‖) ^ 2
        rw [Real.norm_of_nonneg hpos]
      have hG_meas : AEStronglyMeasurable (fun y : E(d) ↦ (‖grad 0‖ + M₂ * ‖y‖) ^ 2)
          ((μ : ProbabilityMeasure E(d)) : Measure E(d)) :=
        ((continuous_const.add (continuous_const.mul continuous_norm)).pow 2).aestronglyMeasurable
      have hsnd := hπ.integral_comp_snd hG_meas
      rw [hA_eq]
      exact congrArg (· ^ (1 / 2 : ℝ)) hsnd
    have h_cs : ∫ z : E(d) × E(d), (‖grad 0‖ + M₂ * ‖z.2‖) * ‖z.1 - z.2‖ ∂π ≤
        A * (dist ν μ + δ) := by
      have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (μ := π) (f := fun z : E(d) × E(d) ↦ ‖grad 0‖ + M₂ * ‖z.2‖)
        (g := fun z : E(d) × E(d) ↦ ‖z.1 - z.2‖)
        (.of_forall fun z ↦ by change (0 : ℝ) ≤ ‖grad 0‖ + M₂ * ‖z.2‖; positivity)
        (.of_forall fun z ↦ norm_nonneg _)
        (by simpa [ENNReal.ofReal_ofNat] using hG_lp2)
        (by simpa [ENNReal.ofReal_ofNat] using hdist_lp2)
      simp only [Real.rpow_two] at hmul
      rw [h_G_norm] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left h_l2_dist hA_nn)
    have hint_mul : Integrable (fun z : E(d) × E(d) ↦
        (‖grad 0‖ + M₂ * ‖z.2‖) * ‖z.1 - z.2‖) π := hG_lp2.integrable_mul hdist_lp2
    have hint_sq : Integrable (fun z : E(d) × E(d) ↦ (M₂ / 2) * ‖z.1 - z.2‖ ^ 2) π :=
      hdist_lp2.integrable_sq.const_mul (M₂ / 2)
    have hint_rhs : Integrable (fun z : E(d) × E(d) ↦
        (‖grad 0‖ + M₂ * ‖z.2‖) * ‖z.1 - z.2‖ + (M₂ / 2) * ‖z.1 - z.2‖ ^ 2) π :=
      hint_mul.add hint_sq
    have h_int_bound : |wassersteinIntegral ν φ - wassersteinIntegral μ φ| ≤
        A * (dist ν μ + δ) + (M₂ / 2) * (dist ν μ + δ) ^ 2 := by
      rw [hdiff]
      calc |∫ z, (φ z.1 - φ z.2) ∂π|
          ≤ ∫ z, |φ z.1 - φ z.2| ∂π := abs_integral_le_integral_abs
        _ ≤ ∫ z, ((‖grad 0‖ + M₂ * ‖z.2‖) * ‖z.1 - z.2‖ + (M₂ / 2) * ‖z.1 - z.2‖ ^ 2) ∂π :=
            integral_mono (hf1.sub hf2).abs hint_rhs fun z ↦
              sub_le_taylor_quad_bound hφ_grad hgrad_hess hgrad_cont hM₂ z.1 z.2
        _ = (∫ z, (‖grad 0‖ + M₂ * ‖z.2‖) * ‖z.1 - z.2‖ ∂π) +
              (M₂ / 2) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
            rw [integral_add hint_mul hint_sq, integral_const_mul]
        _ ≤ A * (dist ν μ + δ) + (M₂ / 2) * (dist ν μ + δ) ^ 2 :=
            add_le_add h_cs (mul_le_mul_of_nonneg_left h_l2_sq (by positivity))
    have hδ_le_1 : δ ≤ 1 := min_le_left _ _
    have hδ_err : (A + M₂ * (dist ν μ + 1) + 1) * δ ≤ ε := by
      have hdiv := min_le_right 1 (ε / (A + M₂ * (dist ν μ + 1) + 1))
      change δ ≤ ε / (A + M₂ * (dist ν μ + 1) + 1) at hdiv
      exact (le_div_iff₀' (by positivity : 0 < A + M₂ * (dist ν μ + 1) + 1)).1 hdiv
    have hcoeff_le : A + M₂ * dist ν μ + (M₂ / 2) * δ ≤ A + M₂ * (dist ν μ + 1) + 1 := by
      nlinarith
    have hdelta_mul : (A + M₂ * dist ν μ + (M₂ / 2) * δ) * δ ≤
        (A + M₂ * (dist ν μ + 1) + 1) * δ :=
      mul_le_mul_of_nonneg_right hcoeff_le hδ_pos.le
    nlinarith
  have hzero : Tendsto (fun ν : P₂(d) ↦ A * dist ν μ + (M₂ / 2) * dist ν μ ^ 2)
      (𝓝 μ) (𝓝 0) := by
    have ht : Tendsto (fun ν : P₂(d) ↦ dist ν μ) (𝓝 μ) (𝓝 0) := by
      simpa using (continuous_id.dist (continuous_const (y := μ))).tendsto μ
    simpa using (ht.const_mul A).add ((ht.pow 2).const_mul (M₂ / 2))
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ by simpa [Real.norm_eq_abs] using hW_bound ν)
      hzero)

/-- **Linear expectation functional Lions regularity**: for any $C^2$ function
$\varphi : \mathbb{R}^d \to \mathbb{R}$ with continuous bounded Hessian `hess`,
$L_\varphi(\mu) = \int \varphi\,\mathrm{d}\mu$ belongs to
$\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ with
$\partial_\mu L_\varphi(\mu; x) = \nabla\varphi(x)$,
$\partial_x \partial_\mu L_\varphi(\mu; x) = \nabla^2\varphi(x)$, and
$\partial_\mu^2 L_\varphi(\mu; x, y) = 0$. -/
theorem isLionsC2On_wassersteinIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {φ : E(d) → ℝ} {grad : E(d) → E(d)} {hess : E(d) → M(d)}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hhess_cont : Continuous hess)
    {M₂ : ℝ}
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsC2On P (fun μ : P₂(d) ↦ wassersteinIntegral μ φ)
      (fun _ x ↦ grad x) (fun _ x ↦ hess x) (fun _ _ _ ↦ 0) := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hφ_grad x).continuousAt
  have hgrad_cont : Continuous grad :=
    continuous_iff_continuousAt.2 fun x ↦ (hgrad_hess x).continuousAt
  have hL_c1 : IsLionsC1On P (fun μ : P₂(d) ↦ wassersteinIntegral μ φ) (fun _ x ↦ grad x) := by
    refine ⟨continuous_wassersteinIntegral_of_hessian_bound hM₂_nn hφ_grad hgrad_hess hφ_cont
      hgrad_cont hM₂, hgrad_cont.comp continuous_snd, fun θ ↦ ?_⟩
    have hmem : MemLp (fun ω ↦ grad (θ ω)) 2 P :=
      memLp_grad_comp_of_hessian_bound hM₂_nn hgrad_hess hgrad_cont hM₂ (Lp.memLp θ)
    refine ⟨hmem, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ η : Lp E(d) 2 P,
        ‖wassersteinLift P (fun μ ↦ wassersteinIntegral μ φ) (θ + η) -
          wassersteinLift P (fun μ ↦ wassersteinIntegral μ φ) θ -
          innerSL ℝ (hmem.toLp _) η‖ ≤ (M₂ / 2) * ‖η‖ ^ 2 := by
      intro η
      simp only [wassersteinLift_apply]
      have hI1 : wassersteinIntegral (wassersteinLawOfLp P (θ + η)) φ =
          ∫ ω, φ (θ ω + η ω) ∂P := by
        rw [wassersteinIntegral_wassersteinLawOfLp P (θ + η) hφ_cont.aestronglyMeasurable]
        exact integral_congr_ae ((Lp.coeFn_add θ η).mono fun ω hω ↦ by
          change φ ((θ + η) ω) = φ (θ ω + η ω); rw [hω]; rfl)
      have hI0 : wassersteinIntegral (wassersteinLawOfLp P θ) φ = ∫ ω, φ (θ ω) ∂P :=
        wassersteinIntegral_wassersteinLawOfLp P θ hφ_cont.aestronglyMeasurable
      have hIin : innerSL ℝ (hmem.toLp _) η = ∫ ω, ⟪grad (θ ω), η ω⟫ ∂P := by
        rw [innerSL_apply_apply, L2.inner_def]
        exact integral_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hi1' : Integrable (fun ω ↦ φ (θ ω + η ω)) P := by
        have hi1 : Integrable (fun ω ↦ φ ((θ + η) ω)) P := by
          have := integrable_comp_of_hessian_bound hφ_grad hgrad_hess hφ_cont hgrad_cont hM₂
            (wassersteinLawOfLp P (θ + η))
          rw [wassersteinLawOfLp_toMeasure] at this
          exact (integrable_map_measure hφ_cont.aestronglyMeasurable
            (Lp.aestronglyMeasurable (θ + η)).aemeasurable).1 this
        exact hi1.congr ((Lp.coeFn_add θ η).mono fun ω hω ↦ by
          change φ ((θ + η) ω) = φ (θ ω + η ω); rw [hω]; rfl)
      have hi0 : Integrable (fun ω ↦ φ (θ ω)) P := by
        have := integrable_comp_of_hessian_bound hφ_grad hgrad_hess hφ_cont hgrad_cont hM₂
          (wassersteinLawOfLp P θ)
        rw [wassersteinLawOfLp_toMeasure] at this
        exact (integrable_map_measure hφ_cont.aestronglyMeasurable
          (Lp.aestronglyMeasurable θ).aemeasurable).1 this
      have hint_in : Integrable (fun ω ↦ ⟪grad (θ ω), η ω⟫) P :=
        (L2.integrable_inner (hmem.toLp _) η).congr
          (hmem.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hint_sub : Integrable (fun ω ↦ φ (θ ω + η ω) - φ (θ ω) - ⟪grad (θ ω), η ω⟫) P :=
        (hi1'.sub hi0).sub hint_in
      have hint_sq : Integrable (fun ω ↦ (M₂ / 2) * ‖η ω‖ ^ 2) P :=
        (Lp.memLp η).norm.integrable_sq.const_mul (M₂ / 2)
      have h_sq_eq : ∫ ω, ‖η ω‖ ^ 2 ∂P = ‖η‖ ^ 2 := by
        rw [Lp.norm_def,
          (Lp.memLp η).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
        simp
      have hint_12 : (∫ ω, φ (θ ω + η ω) ∂P) - ∫ ω, φ (θ ω) ∂P -
          ∫ ω, ⟪grad (θ ω), η ω⟫ ∂P =
          ∫ ω, (φ (θ ω + η ω) - φ (θ ω) - ⟪grad (θ ω), η ω⟫) ∂P := by
        rw [← integral_sub hi1' hi0]
        exact (integral_sub (hi1'.sub hi0) hint_in).symm
      rw [hI1, hI0, hIin, hint_12, Real.norm_eq_abs]
      calc |∫ ω, (φ (θ ω + η ω) - φ (θ ω) - ⟪grad (θ ω), η ω⟫) ∂P|
          ≤ ∫ ω, |φ (θ ω + η ω) - φ (θ ω) - ⟪grad (θ ω), η ω⟫| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, (M₂ / 2) * ‖η ω‖ ^ 2 ∂P :=
            integral_mono hint_sub.abs hint_sq fun ω ↦
              taylor_remainder_le_of_hessian_bound hφ_grad hgrad_hess hgrad_cont hM₂ (θ ω) (η ω)
        _ = (M₂ / 2) * ‖η‖ ^ 2 := by rw [integral_const_mul, h_sq_eq]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball : Metric.ball (0 : Lp E(d) 2 P) (c / (M₂ / 2 + 1)) ∈ 𝓝 (0 : Lp E(d) 2 P) :=
      Metric.ball_mem_nhds 0 (div_pos hc (by positivity))
    filter_upwards [hball] with η hη
    rw [Metric.mem_ball, dist_zero_right] at hη
    have hc_le : (M₂ / 2) * ‖η‖ ≤ c := by
      have hlt : ‖η‖ < c / (M₂ / 2 + 1) := hη
      have hpos : 0 < M₂ / 2 + 1 := by positivity
      calc (M₂ / 2) * ‖η‖ ≤ (M₂ / 2 + 1) * ‖η‖ := by nlinarith [norm_nonneg η]
        _ ≤ (M₂ / 2 + 1) * (c / (M₂ / 2 + 1)) := mul_le_mul_of_nonneg_left hlt.le hpos.le
        _ = c := mul_div_cancel₀ _ hpos.ne'
    calc ‖wassersteinLift P (fun μ ↦ wassersteinIntegral μ φ) (θ + η) -
            wassersteinLift P (fun μ ↦ wassersteinIntegral μ φ) θ -
            innerSL ℝ (hmem.toLp _) η‖
        ≤ (M₂ / 2) * ‖η‖ ^ 2 := hbound η
      _ = ((M₂ / 2) * ‖η‖) * ‖η‖ := by ring
      _ ≤ c * ‖η‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg η)
  refine ⟨hL_c1, fun i x ↦ ⟨continuous_const, continuous_const, ?_⟩, fun _ x ↦ hgrad_hess x,
    hhess_cont.comp continuous_snd, continuous_const⟩
  have hconst := hasLionsDerivOnSpace_const P (E := E(d)) (grad x i)
  refine fun θ ↦ ?_
  obtain ⟨hmemc, hfdc⟩ := hconst θ
  have hzero : (fun _ : Ω ↦ WithLp.toLp 2 (fun j : Fin d ↦ (0 : M(d)) i j)) =
      (fun _ : Ω ↦ (0 : E(d))) := by
    ext _ j; rfl
  simp only [hzero]
  exact ⟨hmemc, hfdc⟩

/-- **Negated quadratic functional Lions regularity**: for any $C^2$ function
$\varphi : \mathbb{R}^d \to \mathbb{R}$ with continuous bounded Hessian `hess`,
$Q_\varphi(\mu) = -(\int \varphi\,\mathrm{d}\mu)^2$ belongs to
$\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^d))$ with explicit derivatives
$\partial_\mu Q_\varphi(\mu; x) = -2 L_\varphi(\mu)\nabla\varphi(x)$,
$\partial_x \partial_\mu Q_\varphi(\mu; x) = -2 L_\varphi(\mu)\nabla^2\varphi(x)$, and
$\partial_\mu^2 Q_\varphi(\mu; x, y) = -2\nabla\varphi(x)\nabla\varphi(y)^\top$. -/
theorem isLionsC2On_wassersteinQuadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {φ : E(d) → ℝ} {grad : E(d) → E(d)} {hess : E(d) → M(d)}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hhess_cont : Continuous hess)
    {M₂ : ℝ}
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsC2On P (wassersteinQuadratic φ)
      (fun μ x ↦ (-2 * wassersteinIntegral μ φ) • grad x)
      (fun μ x ↦ (-2 * wassersteinIntegral μ φ) • hess x)
      (fun _ x y ↦ Matrix.of fun i j ↦ -2 * grad x i * grad y j) := by
  have hL := isLionsC2On_wassersteinIntegral P hφ_grad hgrad_hess hhess_cont hM₂
  have hL_c1 : IsLionsC1On P (fun μ : P₂(d) ↦ wassersteinIntegral μ φ) (fun _ x ↦ grad x) := hL.1
  have hL_cont : Continuous (fun μ : P₂(d) ↦ wassersteinIntegral μ φ) := hL_c1.1
  have hgrad_cont : Continuous grad :=
    continuous_iff_continuousAt.2 fun x ↦ (hgrad_hess x).continuousAt
  have hQ_deriv : HasLionsDerivOnSpace P (wassersteinQuadratic φ)
      (fun μ x ↦ (-2 * wassersteinIntegral μ φ) • grad x) := by
    have hmul := (hL_c1.2.2.mul hL_c1.2.2).neg
    refine fun θ ↦ ?_
    obtain ⟨hmem, hfd⟩ := hmul θ
    have heq_fn : (fun ω ↦ -(wassersteinIntegral (wassersteinLawOfLp P θ) φ • grad (θ ω) +
        wassersteinIntegral (wassersteinLawOfLp P θ) φ • grad (θ ω))) =
        fun ω ↦ (-2 * wassersteinIntegral (wassersteinLawOfLp P θ) φ) • grad (θ ω) := by
      ext ω i
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hmem' : MemLp (fun ω ↦ (-2 * wassersteinIntegral (wassersteinLawOfLp P θ) φ) •
        grad (θ ω)) 2 P := heq_fn ▸ hmem
    refine ⟨hmem', ?_⟩
    have hfd' : HasFDerivAt (wassersteinLift P (wassersteinQuadratic φ))
        (innerSL ℝ (hmem.toLp _)) θ := by
      refine hfd.congr_of_eventuallyEq (.of_forall fun θ' ↦ ?_)
      simp only [wassersteinLift_apply, wassersteinQuadratic_apply, sq]
    refine hfd'.congr_fderiv ?_
    congr 1
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, hmem'.coeFn_toLp] with ω h1 h2
    exact h1.trans ((congrFun heq_fn ω).trans h2.symm)
  have hQ_c1 : IsLionsC1On P (wassersteinQuadratic φ)
      (fun μ x ↦ (-2 * wassersteinIntegral μ φ) • grad x) := by
    refine ⟨(hL_cont.pow 2).neg, ?_, hQ_deriv⟩
    exact ((continuous_const.mul (hL_cont.comp continuous_fst)).smul
      (hgrad_cont.comp continuous_snd))
  refine ⟨hQ_c1, ?_, ?_, ?_, ?_⟩
  · intro i x
    have hc_deriv : HasLionsDerivOnSpace P
        (fun μ : P₂(d) ↦ (-2 * grad x i) * wassersteinIntegral μ φ)
        (fun _ y ↦ (-2 * grad x i) • grad y) :=
      hL_c1.2.2.const_mul (-2 * grad x i)
    have heq_f : (fun μ : P₂(d) ↦ ((-2 * wassersteinIntegral μ φ) • grad x) i) =
        fun μ : P₂(d) ↦ (-2 * grad x i) * wassersteinIntegral μ φ := by
      ext μ; simp [PiLp.smul_apply, smul_eq_mul]; ring
    have heq_df : (fun (μ : P₂(d)) (y : E(d)) ↦ WithLp.toLp 2 fun j : Fin d ↦
        (Matrix.of fun i' j' ↦ -2 * grad x i' * grad y j') i j) =
        fun (_ : P₂(d)) (y : E(d)) ↦ (-2 * grad x i) • grad y := by
      ext _ y j; simp [PiLp.smul_apply, smul_eq_mul]
    rw [heq_f, heq_df]
    refine ⟨continuous_const.mul hL_cont, ?_, hc_deriv⟩
    exact (continuous_const (y := (-2 * grad x i))).smul (hgrad_cont.comp continuous_snd)
  · intro μ x
    have hlin : (Matrix.toEuclideanLin
        ((-2 * wassersteinIntegral μ φ) • hess x)).toContinuousLinearMap =
        (-2 * wassersteinIntegral μ φ) •
          (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap := by
      ext v i
      simp only [FunLike.coe_smul, LinearMap.coe_toContinuousLinearMap',
        Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    exact (hgrad_hess x).const_smul (-2 * wassersteinIntegral μ φ)
  · exact (continuous_const.mul (hL_cont.comp continuous_fst)).smul
      (hhess_cont.comp continuous_snd)
  · exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
        (hgrad_cont.comp (continuous_fst.comp continuous_snd)))).mul
        ((EuclideanSpace.proj j).continuous.comp
          (hgrad_cont.comp (continuous_snd.comp continuous_snd)))

/-- **Parabolic $C^{1,2}_{\mathrm{b,loc}}$ regularity of time-independent quadratic functionals**:
when in addition $\sup_x \lVert \nabla\varphi(x)\rVert \le M_1$, the time-independent functional
$(t, \mu) \mapsto Q_\varphi(\mu)$ belongs to
$C^{1,2}_{\mathrm{b,loc}}([0, T] \times \mathcal{P}_2(\mathbb{R}^d))$ for every $T \ge 0$. -/
theorem isLionsTimeC12LocOn_wassersteinQuadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) {d : ℕ}
    {φ : E(d) → ℝ} {grad : E(d) → E(d)} {hess : E(d) → M(d)}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hhess_cont : Continuous hess)
    {M₁ M₂ : ℝ}
    (hM₁ : ∀ x, ‖grad x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsTimeC12LocOn P T
      (fun _ μ ↦ wassersteinQuadratic φ μ) (fun _ _ ↦ 0)
      (fun _ μ x ↦ (-2 * wassersteinIntegral μ φ) • grad x)
      (fun _ μ x ↦ (-2 * wassersteinIntegral μ φ) • hess x)
      (fun _ _ x y ↦ Matrix.of fun i j ↦ -2 * grad x i * grad y j) := by
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂_entry : ∀ x i j, |hess x i j| ≤ M₂ := fun x i j ↦ by
    let ej : E(d) := EuclideanSpace.single j 1
    have hmul : (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap ej i = hess x i j := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    have hcoord : |hess x i j| ≤ ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap ej‖ := by
      rw [← hmul]
      exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)
    have hej : ‖ej‖ = 1 := by simp [ej]
    exact hcoord.trans (((Matrix.toEuclideanLin (hess x)).toContinuousLinearMap.le_opNorm ej).trans
      (by rw [hej, mul_one]; exact hM₂ x))
  have hQc2 := isLionsC2On_wassersteinQuadratic P hφ_grad hgrad_hess hhess_cont hM₂
  have hQ_cont := hQc2.1.1
  refine ⟨⟨hQ_cont.comp continuous_snd |>.continuousOn,
    fun _ _ ↦ hQc2, fun _ _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt,
    continuousOn_const, hQc2.1.2.1.comp continuous_snd |>.continuousOn,
    hQc2.2.2.2.1.comp continuous_snd |>.continuousOn,
    hQc2.2.2.2.2.comp continuous_snd |>.continuousOn⟩, ?_⟩
  intro μ₀
  refine ⟨Metric.ball μ₀ 1, Metric.ball_mem_nhds μ₀ zero_lt_one, ?_⟩
  have hL_bdd : ∀ μ ∈ Metric.ball μ₀ 1,
      |wassersteinIntegral μ φ| ≤ |wassersteinIntegral μ₀ φ| + M₁ := by
    intro μ hμ
    have hLip : LipschitzWith ⟨M₁, hM₁_nn⟩ (fun ν : P₂(d) ↦ wassersteinIntegral ν φ) := by
      refine lipschitzWith_wassersteinIntegral (K := ⟨M₁, hM₁_nn⟩) (LipschitzWith.of_dist_le_mul ?_)
      intro x y
      change |φ x - φ y| ≤ M₁ * ‖x - y‖
      have hop : ∀ z : E(d), ‖innerSL ℝ (grad z)‖ ≤ M₁ := fun z ↦
        ContinuousLinearMap.opNorm_le_bound _ hM₁_nn fun v ↦ by
          simpa [innerSL_apply_apply, Real.norm_eq_abs] using
            (abs_real_inner_le_norm (grad z) v).trans
              (mul_le_mul_of_nonneg_right (hM₁ z) (norm_nonneg v))
      simpa [Real.norm_eq_abs, dist_eq_norm] using
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hφ_grad z).hasFDerivWithinAt) (fun z _ ↦ hop z)
          convex_univ (Set.mem_univ y) (Set.mem_univ x)
    have hd : |wassersteinIntegral μ φ - wassersteinIntegral μ₀ φ| ≤ M₁ * dist μ μ₀ := by
      have h0 : dist (wassersteinIntegral μ φ) (wassersteinIntegral μ₀ φ) ≤
          (⟨M₁, hM₁_nn⟩ : ℝ≥0) * dist μ μ₀ := hLip.dist_le_mul μ μ₀
      simpa [Real.dist_eq] using h0
    have hdist : dist μ μ₀ ≤ 1 := (Metric.mem_ball.1 hμ).le
    calc |wassersteinIntegral μ φ|
        ≤ |wassersteinIntegral μ₀ φ| + |wassersteinIntegral μ φ - wassersteinIntegral μ₀ φ| := by
          linarith [abs_sub_abs_le_abs_sub (wassersteinIntegral μ φ) (wassersteinIntegral μ₀ φ)]
      _ ≤ |wassersteinIntegral μ₀ φ| + M₁ * dist μ μ₀ := add_le_add le_rfl hd
      _ ≤ |wassersteinIntegral μ₀ φ| + M₁ * 1 := by nlinarith
      _ = |wassersteinIntegral μ₀ φ| + M₁ := by ring
  set B := 2 * (|wassersteinIntegral μ₀ φ| + M₁)
  refine ⟨max (B * M₁) (max (B * M₂) (2 * M₁ ^ 2)), fun μ hμ t _ x y i j ↦ ?_⟩
  have hL_μ := hL_bdd μ hμ
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨by change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity, ?_, ?_, ?_⟩
  · calc ‖(-2 * wassersteinIntegral μ φ) • grad x‖
        = 2 * |wassersteinIntegral μ φ| * ‖grad x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ B * M₁ := mul_le_mul (by linarith) (hM₁ x) (norm_nonneg _) hB_nn
      _ ≤ max (B * M₁) (max (B * M₂) (2 * M₁ ^ 2)) := le_max_left _ _
  · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |wassersteinIntegral μ φ| * |hess x i j|
        ≤ B * M₂ := mul_le_mul (by linarith) (hM₂_entry x i j) (abs_nonneg _) hB_nn
      _ ≤ max (B * M₁) (max (B * M₂) (2 * M₁ ^ 2)) :=
          (le_max_left _ _).trans (le_max_right _ _)
  · simp only [Matrix.of_apply, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hxi : |grad x i| ≤ M₁ :=
      (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ i).trans (hM₁ x))
    have hyj : |grad y j| ≤ M₁ :=
      (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ j).trans (hM₁ y))
    calc 2 * |grad x i| * |grad y j|
        ≤ 2 * M₁ * M₁ := mul_le_mul (mul_le_mul_of_nonneg_left hxi (by norm_num)) hyj
          (abs_nonneg _) (by positivity)
      _ = 2 * M₁ ^ 2 := by ring
      _ ≤ max (B * M₁) (max (B * M₂) (2 * M₁ ^ 2)) :=
          (le_max_right _ _).trans (le_max_right _ _)

/-- **Positive witness**: for $\varphi(x) = \log(\cosh x_0) + 1$ on $\mathbb{R}^1$, the
time-independent negated quadratic functional
$v(t, \mu) = -(\int (\log(\cosh x_0) + 1)\,\mathrm{d}\mu)^2$ belongs to
`IsLionsTimeC12LocOn P T`. -/
theorem isLionsTimeC12LocOn_logCosh_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) :
    IsLionsTimeC12LocOn P T
      (fun _ μ ↦ wassersteinQuadratic (fun x : E(1) ↦ Real.log (Real.cosh (x 0)) + 1) μ)
      (fun _ _ ↦ 0)
      (fun _ μ x ↦ (-2 * wassersteinIntegral μ
        (fun z : E(1) ↦ Real.log (Real.cosh (z 0)) + 1)) •
          WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.tanh (x 0)))
      (fun _ μ x ↦ (-2 * wassersteinIntegral μ
        (fun z : E(1) ↦ Real.log (Real.cosh (z 0)) + 1)) •
          Matrix.of fun _ _ : Fin 1 ↦ (Real.cosh (x 0))⁻¹ ^ 2)
      (fun _ _ x y ↦ Matrix.of fun _ _ : Fin 1 ↦
        -2 * Real.tanh (x 0) * Real.tanh (y 0)) := by
  let φ : E(1) → ℝ := fun x ↦ Real.log (Real.cosh (x 0)) + 1
  let grad : E(1) → E(1) := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.tanh (x 0)
  let hess : E(1) → M(1) := fun x ↦ Matrix.of fun _ _ : Fin 1 ↦ (Real.cosh (x 0))⁻¹ ^ 2
  have hproj : ∀ x : E(1), HasFDerivAt (fun z : E(1) ↦ z 0)
      (EuclideanSpace.proj (0 : Fin 1) : E(1) →L[ℝ] ℝ) x := fun x ↦
    (EuclideanSpace.proj (0 : Fin 1) : E(1) →L[ℝ] ℝ).hasFDerivAt
  have hφ_grad : ∀ x : E(1), HasFDerivAt φ (innerSL ℝ (grad x)) x := fun x ↦ by
    have hlog := ((Real.hasDerivAt_cosh (x 0)).log (Real.cosh_pos (x 0)).ne').add_const (1 : ℝ)
    rw [← Real.tanh_eq_sinh_div_cosh] at hlog
    have hcomp := hlog.comp_hasFDerivAt x (hproj x)
    refine hcomp.congr_fderiv ?_
    ext v
    simp [grad, innerSL_apply_apply, PiLp.inner_apply, mul_comm]
  have hgrad_hess : ∀ x : E(1),
      HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x := fun x ↦ by
    have htanh : HasDerivAt Real.tanh ((Real.cosh (x 0))⁻¹ ^ 2) (x 0) := by
      have hdiv := (Real.hasDerivAt_sinh (x 0)).div (Real.hasDerivAt_cosh (x 0))
        (Real.cosh_pos (x 0)).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh :=
        funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at hdiv
      refine hdiv.congr_deriv ?_
      have hcs : Real.cosh (x 0) * Real.cosh (x 0) - Real.sinh (x 0) * Real.sinh (x 0) = 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (x 0), sq (Real.cosh (x 0)), sq (Real.sinh (x 0))]
      rw [hcs, inv_pow, one_div]
    have hcoord := htanh.comp_hasFDerivAt x (hproj x)
    have hpi := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun _ ↦ hcoord)
    refine hpi.congr_fderiv ?_
    ext v i
    fin_cases i
    simp [hess, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hhess_cont : Continuous hess := by
    refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
    exact ((Real.continuous_cosh.comp (EuclideanSpace.proj (0 : Fin 1)).continuous).inv₀
      fun x ↦ (Real.cosh_pos (x 0)).ne').pow 2
  have hM₁ : ∀ x : E(1), ‖grad x‖ ≤ 1 := fun x ↦ by
    have ht_lt : |Real.tanh (x 0)| < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
        div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq, abs_lt]
      constructor <;> linarith [Real.exp_pos (x 0), Real.exp_pos (-(x 0))]
    rw [EuclideanSpace.norm_eq]
    simpa [grad, Real.norm_eq_abs, sq_abs] using ht_lt.le
  have hM₂_entry : ∀ (x : E(1)) (i j : Fin 1), |hess x i j| ≤ 1 := fun x i j ↦ by
    have hpos : 0 < (Real.cosh (x 0))⁻¹ ^ 2 := pow_pos (inv_pos.2 (Real.cosh_pos _)) 2
    have hle1 : (Real.cosh (x 0))⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh (x 0)),
        inv_nonneg.2 (Real.cosh_pos (x 0)).le]
    simpa [hess, abs_of_pos hpos] using hle1
  have hM₂ : ∀ x : E(1), ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap‖ ≤ 1 := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv_eq : ‖(Matrix.toEuclideanLin (hess x)).toContinuousLinearMap v‖ =
        |((hess x) 0 0) * v 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Real.norm_eq_abs,
        Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hv_norm : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v 0)
    rw [hv_eq, abs_mul, one_mul]
    exact (mul_le_mul_of_nonneg_right (hM₂_entry x 0 0) (abs_nonneg _)).trans
      (by simpa using hv_norm)
  have hmain := isLionsTimeC12LocOn_wassersteinQuadratic P T hφ_grad hgrad_hess hhess_cont hM₁ hM₂
  simpa [φ, grad, hess] using hmain

/-- **Negative witness**: the linear expectation of `|x 0|` is not Lions differentiable
on any probability space `(Ω, P)` in positive dimension `0 < d`. -/
theorem not_hasLionsDerivOnSpace_abs_coord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) :
    ¬ ∃ df : P₂(d) → E(d) → E(d),
      HasLionsDerivOnSpace P (fun μ : P₂(d) ↦ wassersteinIntegral μ (fun x : E(d) ↦ |x ⟨0, hd⟩|))
        df := by
  rintro ⟨df, hdf⟩
  let e₀ : E(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have heq : (fun ε : ℝ ↦
      wassersteinLift P (fun μ : P₂(d) ↦ wassersteinIntegral μ (fun x : E(d) ↦ |x ⟨0, hd⟩|))
        ((0 : Lp E(d) 2 P) + ε • (memLp_const e₀).toLp _)) = fun ε : ℝ ↦ |ε| := by
    ext ε
    simp only [wassersteinLift_apply, zero_add]
    have hae : (((ε • (memLp_const e₀).toLp _) : Lp E(d) 2 P) : Ω → E(d)) =ᵐ[P]
        fun _ ↦ ε • e₀ := by
      filter_upwards [Lp.coeFn_smul ε ((memLp_const e₀).toLp _),
        (memLp_const e₀).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, h2]
    have hcont : Continuous (fun x : E(d) ↦ |x ⟨0, hd⟩|) :=
      continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, hd⟩).continuous
    rw [wassersteinIntegral_wassersteinLawOfLp P _ hcont.aestronglyMeasurable]
    have hint_ae : ∫ ω, |((ε • (memLp_const e₀).toLp _) : Lp E(d) 2 P) ω ⟨0, hd⟩| ∂P =
        ∫ _ : Ω, |(ε • e₀) ⟨0, hd⟩| ∂P :=
      integral_congr_ae (hae.mono fun ω hω ↦ by
        change |(((ε • (memLp_const e₀).toLp _) : Lp E(d) 2 P) : Ω → E(d)) ω ⟨0, hd⟩| =
          |(ε • e₀) ⟨0, hd⟩|
        rw [hω])
    rw [hint_ae]
    simp [e₀, PiLp.smul_apply, smul_eq_mul]
  have hl_pos : HasDerivWithinAt (fun ε : ℝ ↦
      wassersteinLift P (fun μ : P₂(d) ↦ wassersteinIntegral μ (fun x : E(d) ↦ |x ⟨0, hd⟩|))
        ((0 : Lp E(d) 2 P) + ε • (memLp_const e₀).toLp _)) 1 (Set.Ici 0) 0 := by
    rw [heq]
    exact (hasDerivAt_id 0).hasDerivWithinAt.congr (fun ε hε ↦ abs_of_nonneg hε) (by simp)
  have hl_full :=
    (hdf.hasDerivAt_add_smul_zero 0 ((memLp_const e₀).toLp _)).hasDerivWithinAt (s := Set.univ)
  have hl_neg : HasDerivWithinAt (fun ε : ℝ ↦
      wassersteinLift P (fun μ : P₂(d) ↦ wassersteinIntegral μ (fun x : E(d) ↦ |x ⟨0, hd⟩|))
        ((0 : Lp E(d) 2 P) + ε • (memLp_const e₀).toLp _)) (-1) (Set.Iic 0) 0 := by
    rw [heq]
    exact (hasDerivAt_id 0).neg.hasDerivWithinAt.congr (fun ε hε ↦ abs_of_nonpos hε) (by simp)
  have hpos_eq : (1 : ℝ) = ∫ ω, ⟪df (wassersteinLawOfLp P 0) ((0 : Lp E(d) 2 P) ω),
      ((memLp_const e₀).toLp _ : Lp E(d) 2 P) ω⟫ ∂P := by
    simpa using (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hl_pos (hl_full.mono (Set.subset_univ _))
  have hneg_eq : (-1 : ℝ) = ∫ ω, ⟪df (wassersteinLawOfLp P 0) ((0 : Lp E(d) 2 P) ω),
      ((memLp_const e₀).toLp _ : Lp E(d) 2 P) ω⟫ ∂P := by
    simpa using (uniqueDiffWithinAt_Iic (0 : ℝ)).eq hl_neg (hl_full.mono (Set.subset_univ _))
  linarith

end IntegralFunctionals

end PaperLib.ProbabilityTheory
