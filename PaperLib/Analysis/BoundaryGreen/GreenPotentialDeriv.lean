module

public import PaperLib.Analysis.BoundaryGreen.GreenKernelKelvin

import PaperLib.Analysis.BoundaryGreen.WeightedGreenBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Pointwise Fréchet Differentiability and Singular Gradient Bounds for Dirichlet Green Potentials

This module establishes differentiation under the integral sign and the singular boundary-weighted
gradient bound for the Dirichlet Green potential operator
$\mathcal{G}_\Omega[g](x) = \int_\Omega G_\Omega(x, y) g(y)\,dy$ on a bounded $C^2$ domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) for nonnegative continuous sources $g$ with
$g\,\mathrm{dist}(\cdot, \partial\Omega)^{1 - \beta'} \in L^1(\Omega)$ ($\beta' \in (0, 1)$).

## Main declarations

* `TauCeti.PDE.IsC2Domain.hasFDerivAt_dirichletGreenOp_of_nonneg_continuousOn`: pointwise Fréchet
  differentiability of $\mathcal{G}_\Omega[g]$ at every $x_0 \in \Omega$ and the pointwise
  singular gradient bound
  $$
  \|\nabla(\mathcal{G}_\Omega[g])(x_0)\| \le
    C_{\mathrm{grad}} \int_\Omega \frac{g(y)\,\rho(y)^{1 - \beta'}}{\|x_0 - y\|^{N - \beta'}}\,dy.
  $$
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti.PDE

open PaperLib.PDE

private lemma nontrivial_euclideanSpace_fderiv {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma integrableOn_sub_norm_rpow_of_lt {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} {S : Set (EuclideanSpace ℝ (Fin N))}
    {α R : ℝ} (hα : -(N : ℝ) < α) (hR : 0 < R) (hS : ∀ y ∈ S, ‖z - y‖ < R) :
    IntegrableOn (fun y ↦ ‖z - y‖ ^ α) S volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fderiv hN
  have hcomp : IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α)
      ((fun y ↦ z - y) '' S) volume :=
    (integrableOn_ball_norm_rpow_of_gt_neg_dim hN hα hR).mono_set
      (by rintro _ ⟨y, hy, rfl⟩; exact mem_ball_zero_iff.mpr (hS y hy))
  exact ((Measure.measurePreserving_sub_left volume z).integrableOn_comp_preimage
    (Homeomorph.subLeft z).measurableEmbedding).mpr hcomp
    |>.mono_set (Set.subset_preimage_image _ _)

private lemma aestronglyMeasurable_fderiv_boundaryGreenKernel_left {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) :
    AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀)
      (volume.restrict Ω) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fderiv hN
  obtain ⟨_, _, h_grad⟩ := IsC2Domain.exists_boundaryGreenKernel_gradient_bound hΩ
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have h_comp_meas : ∀ i : Fin N, AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ (b i))
      (volume.restrict Ω) := by
    intro i
    let e_i : EuclideanSpace ℝ (Fin N) := b i
    let step : ℕ → ℝ := fun k ↦ r₀ / (2 * ((k : ℝ) + 1))
    have hstep_pos : ∀ k : ℕ, 0 < step k := fun k ↦ by dsimp [step]; positivity
    have hstep_tend : Tendsto step atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    have hpt_mem : ∀ k : ℕ, x₀ + step k • e_i ∈ Ω := fun k ↦ by
      apply hball₀
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hstep_pos k), b.norm_eq_one i, mul_one]
      dsimp [step]; exact div_lt_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    let dq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦
      (step k)⁻¹ * (boundaryGreenKernel N Ω (x₀ + step k • e_i) y -
        boundaryGreenKernel N Ω x₀ y)
    have hdq_meas : ∀ k : ℕ, AEStronglyMeasurable (dq k) (volume.restrict Ω) := fun k ↦
      ((integrableOn_boundaryGreenKernel_one hΩ (hpt_mem k)).aestronglyMeasurable.sub
        (integrableOn_boundaryGreenKernel_one hΩ hx₀).aestronglyMeasurable).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas ?_
    have hae_x0 : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ x₀ := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    filter_upwards [hae_x0] with y hyx hyΩ
    have hpt0 : x₀ + (0 : ℝ) • e_i = x₀ := by simp
    have hfder0 : HasFDerivAt (fun w ↦ boundaryGreenKernel N Ω w y)
        (fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) (x₀ + (0 : ℝ) • e_i) := by
      simpa using (h_grad hx₀ hyΩ (Ne.symm hyx)).1.hasFDerivAt
    have hcomp := hfder0.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).smul_const e_i).const_add x₀)
    have hline : Tendsto (fun t : ℝ ↦ t⁻¹ * (boundaryGreenKernel N Ω (x₀ + t • e_i) y -
        boundaryGreenKernel N Ω x₀ y)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ e_i)) := by
      simpa [slope_def_field, div_eq_mul_inv] using hcomp.tendsto_slope_zero
    exact hline.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hstep_tend, Eventually.of_forall fun k ↦ (hstep_pos k).ne'⟩)
  have h_decomp : (fun y ↦ fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) =
      fun y ↦ ∑ i : Fin N, (fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ (b i)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (b i)) := by
    ext y v; simp only [sum_apply, smul_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, InnerProductSpace.toDual_apply_apply,
      OrthonormalBasis.repr_apply_apply, real_inner_comm]
  rw [h_decomp]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (h_comp_meas i).smul_const (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (b i))

private lemma integrableOn_abs_fundamentalSolution_ball {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ |fundamentalSolution N v|)
      (Metric.ball 0 R) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fderiv hN
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
  · subst hN1
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ |fundamentalSolution 1 v|) := by
      simp only [fundamentalSolution_one]; fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  · subst hN2
    refine ((integrableOn_ball_norm_rpow_of_gt_neg_dim (N := 2) (by norm_num)
      (α := -1) (by norm_num) hR).const_mul (1 / (2 * Real.pi))).mono'
      ((measurable_fundamentalSolution 2).norm).aestronglyMeasurable ?_
    · have hae0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := by
        rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [hae0] with v hv0 hv
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hnorm_lt1 : ‖v‖ < 1 := (mem_ball_zero_iff.mp hv).trans hR1
      rw [Real.norm_eq_abs, abs_abs, fundamentalSolution_two, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), Real.rpow_neg_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_le]; constructor
      · linarith [Real.one_sub_inv_le_log_of_pos hnorm_pos]
      · have h1 := Real.log_le_sub_one_of_pos hnorm_pos
        have h2 : 1 ≤ ‖v‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hnorm_lt1.le
        linarith
  · have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      TauCeti.volume_real_unitBall_pos N
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    let c : ℝ := ((N : ℝ) * ((N : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
    refine ((integrableOn_ball_norm_rpow_of_gt_neg_dim hN
      (α := 2 - (N : ℝ)) (by linarith) hR).const_mul c).mono'
      ((measurable_fundamentalSolution N).norm).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    have hcoeff_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hvol_pos.le
    rw [Real.norm_eq_abs, abs_abs, fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hcoeff_nn),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)]

private lemma fundamentalSolution_grad_norm_le {N : ℕ} (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ≠ 0) :
    ‖fderiv ℝ (fundamentalSolution N) v‖ ≤
      (1 / TauCeti.roundSphereVolume (N - 1)) * ‖v‖ ^ (1 - (N : ℝ)) := by
  rw [norm_fderiv_fundamentalSolution hN hv, div_eq_mul_inv, mul_inv, one_mul, one_div,
    ← Real.rpow_natCast ‖v‖ (N - 1), ← Real.rpow_neg (norm_nonneg v),
    Nat.cast_sub hN, Nat.cast_one, neg_sub]

private lemma fderiv_fundamentalSolution_sub_const {N : ℕ} (hN : 1 ≤ N)
    {z y : EuclideanSpace ℝ (Fin N)} (hzy : z ≠ y) :
    fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) z =
      fderiv ℝ (fundamentalSolution N) (z - y) := by
  have h_id_sub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ w - y)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).sub_const y
  rw [show (fun w ↦ fundamentalSolution N (w - y)) =
        (fundamentalSolution N) ∘ fun w ↦ w - y from rfl,
    fderiv_comp z
      ((contDiffAt_fundamentalSolution hN (sub_ne_zero.mpr hzy) (k := 2)).differentiableAt
        (by norm_num)) h_id_sub.differentiableAt,
    h_id_sub.fderiv, ContinuousLinearMap.comp_id]

private lemma hasFDerivAt_near_fundamentalSolutionOp {N : ℕ} (hN : 1 ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r M_g : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hMg_pos : 0 < M_g)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : ContinuousOn g (Metric.closedBall x₀ (2 * r)))
    (hg_nn : ∀ y ∈ Metric.closedBall x₀ (2 * r), 0 ≤ g y)
    (hg_bdd : ∀ y ∈ Metric.closedBall x₀ (2 * r), g y ≤ M_g) :
    HasFDerivAt
      (fun z ↦ ∫ y in Metric.ball x₀ (2 * r), fundamentalSolution N (z - y) * g y)
      (∫ y in Metric.ball x₀ (2 * r),
        (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀) x₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fderiv hN
  let B_near : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (2 * r)
  have hBnear_meas : MeasurableSet B_near := measurableSet_ball
  let S_vol : ℝ := TauCeti.roundSphereVolume (N - 1)
  have hS_pos : 0 < S_vol := TauCeti.roundSphereVolume_pos (N - 1)
  let C_Γ : ℝ := 1 / S_vol
  have hCΓ_pos : 0 < C_Γ := by positivity
  have h_fund_grad_n : ∀ {v : EuclideanSpace ℝ (Fin N)}, v ≠ 0 →
      ‖fderiv ℝ (fundamentalSolution N) v‖ ≤ C_Γ * ‖v‖ ^ (1 - (N : ℝ)) :=
    fun hv ↦ fundamentalSolution_grad_norm_le hN hv
  have hst_neg : ∀ x < 0, deriv Real.smoothTransition x = 0 := fun x hx ↦ by
    have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (gt_mem_nhds hx).mono fun y hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const']
  have hst_nonpos : ∀ x ≤ 0, deriv Real.smoothTransition x = 0 := fun x hx ↦
    closure_minimal (fun t ht ↦ hst_neg t ht)
      (isClosed_eq ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
        continuous_const) (by rw [closure_Iio]; exact hx)
  have hst_gt1 : ∀ x, 1 < x → deriv Real.smoothTransition x = 0 := fun x hx ↦ by
    have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      (lt_mem_nhds hx).mono fun y hy ↦ Real.smoothTransition.one_of_one_le hy.le
    rw [hev.deriv_eq, deriv_const']
  have hst_ge1 : ∀ x, 1 ≤ x → deriv Real.smoothTransition x = 0 := fun x hx ↦
    closure_minimal (fun t ht ↦ hst_gt1 t ht)
      (isClosed_eq ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
        continuous_const) (by rw [closure_Ioi]; exact hx)
  obtain ⟨M_st₀, hM_st₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  let M_st : ℝ := max M_st₀ 0
  have hM_st_nn : 0 ≤ M_st := le_max_right _ _
  have hM_st : ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ M_st := fun x ↦ by
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [hst_neg x hx0, norm_zero]; exact hM_st_nn
    · rcases lt_or_ge 1 x with hx1 | hx1
      · rw [hst_gt1 x hx1, norm_zero]; exact hM_st_nn
      · exact (hM_st₀ x ⟨hx0, hx1⟩).trans (le_max_left _ _)
  let δ_seq : ℕ → ℝ := fun m ↦ r / (2 * ((m : ℝ) + 2))
  have hδ_pos : ∀ m : ℕ, 0 < δ_seq m := fun m ↦ by dsimp [δ_seq]; positivity
  have hδ_lt_r : ∀ m : ℕ, 2 * δ_seq m < r := fun m ↦ by
    dsimp [δ_seq]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [hr, Nat.cast_nonneg (α := ℝ) m]
  have hδ_tend : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  let χ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun m v ↦ Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m)
  let K_reg : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m v ↦ χ m v * fundamentalSolution N v
  have hχ_zero : ∀ m v, ‖v‖ ≤ δ_seq m → χ m v = 0 := fun m v hv ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (hδ_pos m).le)
  have hχ_one : ∀ m v, 2 * δ_seq m ≤ ‖v‖ → χ m v = 1 := fun m v hv ↦
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (hδ_pos m)]; linarith)
  have hχ_bounds : ∀ m v, 0 ≤ χ m v ∧ χ m v ≤ 1 := fun m v ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ_fderiv : ∀ m {v : EuclideanSpace ℝ (Fin N)}, v ≠ 0 →
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ (‖w‖ - δ_seq m) / δ_seq m)
        ((δ_seq m)⁻¹ • fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v) v := by
    intro m v hv
    simpa [div_eq_mul_inv, mul_comm] using
      (((contDiffAt_norm ℝ (n := 1) hv).differentiableAt (by norm_num)).hasFDerivAt.sub_const
        (δ_seq m)).const_mul (δ_seq m)⁻¹
  have hχ_fderiv : ∀ m {v : EuclideanSpace ℝ (Fin N)}, v ≠ 0 →
      HasFDerivAt (χ m)
        (deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) •
          ((δ_seq m)⁻¹ • fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v)) v :=
    fun m {v} hv ↦
      (((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt
        (by norm_num)).hasDerivAt).comp_hasFDerivAt v (hφ_fderiv m hv)
  have hK_diff : ∀ m v, DifferentiableAt ℝ (K_reg m) v := by
    intro m v
    rcases lt_or_ge ‖v‖ (δ_seq m) with hlt | hge
    · have hev : K_reg m =ᶠ[𝓝 v] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds v (sub_pos.mpr hlt)] with w hw
        have hw_norm : ‖w‖ < δ_seq m := by
          have := Metric.mem_ball.mp hw
          linarith [norm_sub_norm_le w v, dist_eq_norm w v]
        simp [K_reg, hχ_zero m w hw_norm.le]
      exact hev.differentiableAt_iff.mpr (differentiableAt_const 0)
    · have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp ((hδ_pos m).trans_le hge).ne'
      exact (hχ_fderiv m hv_ne).differentiableAt.mul
        ((contDiffAt_fundamentalSolution hN hv_ne (k := 2)).differentiableAt (by norm_num))
  let w_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun m z ↦ ∫ y in B_near, K_reg m (z - y) * g y
  let L_seq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun m z ↦ ∫ y in B_near, (g y) • fderiv ℝ (K_reg m) (z - y)
  let w_lim : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z ↦ ∫ y in B_near, fundamentalSolution N (z - y) * g y
  let L_lim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun z ↦ ∫ y in B_near, (g y) • fderiv ℝ (fundamentalSolution N) (z - y)
  let C_fund_aux : ℝ := max 1 (max (3 * r)
    (1 / (2 * Real.pi) + (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹))
  let C_K : ℝ := C_Γ + 2 * M_st * C_fund_aux
  have hCK_pos : 0 < C_K := by
    have : 0 ≤ 2 * M_st * C_fund_aux := by positivity
    linarith
  have hK_fderiv_eq_of_ge : ∀ m {v : EuclideanSpace ℝ (Fin N)}, 2 * δ_seq m ≤ ‖v‖ →
      fderiv ℝ (K_reg m) v = fderiv ℝ (fundamentalSolution N) v := by
    intro m v hge2
    have hv : v ≠ 0 := norm_ne_zero_iff.mp ((mul_pos two_pos (hδ_pos m)).trans_le hge2).ne'
    rcases lt_or_eq_of_le hge2 with hlt | heq
    · have hev : K_reg m =ᶠ[𝓝 v] fundamentalSolution N := by
        filter_upwards [Metric.ball_mem_nhds v (sub_pos.mpr hlt)] with w hw
        have hw_n : 2 * δ_seq m < ‖w‖ := by
          have := Metric.mem_ball.mp hw
          linarith [norm_sub_norm_le v w, dist_eq_norm v w, dist_comm w v]
        simp [K_reg, hχ_one m w hw_n.le]
      exact hev.fderiv_eq
    · have hd0 : deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) = 0 := by
        rw [← heq]
        exact hst_ge1 _ (by rw [le_div_iff₀ (hδ_pos m), one_mul]; linarith [hδ_pos m])
      have hprod := (hχ_fderiv m hv).mul
        ((contDiffAt_fundamentalSolution hN hv (k := 2)).differentiableAt
          (by norm_num)).hasFDerivAt
      change HasFDerivAt (K_reg m) _ v at hprod
      rw [hprod.fderiv, hχ_one m v heq.le, hd0, one_smul, zero_smul, smul_zero, add_zero]
  have hK_grad_le : ∀ m {v : EuclideanSpace ℝ (Fin N)}, v ≠ 0 →
      ‖fderiv ℝ (K_reg m) v‖ ≤ C_K * (‖v‖ ^ (1 - (N : ℝ)) + ‖v‖ ^ (1 / 2 - (N : ℝ))) := by
    intro m v hv
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h_fund_n := h_fund_grad_n hv
    have hrpow_sum_nn : 0 ≤ ‖v‖ ^ (1 - (N : ℝ)) + ‖v‖ ^ (1 / 2 - (N : ℝ)) := by positivity
    rcases le_or_gt ‖v‖ (δ_seq m) with hle1 | hgt1
    · rcases lt_or_eq_of_le hle1 with hlt | heq
      · have hev : K_reg m =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds v (sub_pos.mpr hlt)] with w hw
          have hw_n : ‖w‖ < δ_seq m := by
            have := Metric.mem_ball.mp hw
            linarith [norm_sub_norm_le w v, dist_eq_norm w v]
          simp [K_reg, hχ_zero m w hw_n.le]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        exact mul_nonneg hCK_pos.le hrpow_sum_nn
      · have hd0 : deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) = 0 := by
          rw [heq, sub_self, zero_div]; exact hst_nonpos _ le_rfl
        have hprod := (hχ_fderiv m hv).mul
          ((contDiffAt_fundamentalSolution hN hv (k := 2)).differentiableAt
            (by norm_num)).hasFDerivAt
        change HasFDerivAt (K_reg m) _ v at hprod
        rw [hprod.fderiv, hχ_zero m v heq.le, hd0, zero_smul, zero_smul, smul_zero, add_zero,
          norm_zero]
        exact mul_nonneg hCK_pos.le hrpow_sum_nn
    · rcases le_or_gt (2 * δ_seq m) ‖v‖ with hge2 | hlt2
      · rw [hK_fderiv_eq_of_ge m hge2]
        have hle_sum : ‖v‖ ^ (1 - (N : ℝ)) ≤ ‖v‖ ^ (1 - (N : ℝ)) + ‖v‖ ^ (1 / 2 - (N : ℝ)) :=
          le_add_of_nonneg_right (Real.rpow_nonneg hnorm_pos.le _)
        calc ‖fderiv ℝ (fundamentalSolution N) v‖
            ≤ C_Γ * ‖v‖ ^ (1 - (N : ℝ)) := h_fund_n
          _ ≤ C_K * ‖v‖ ^ (1 - (N : ℝ)) := mul_le_mul_of_nonneg_right
              (by dsimp [C_K]; linarith [show 0 ≤ 2 * M_st * C_fund_aux by positivity])
              (Real.rpow_nonneg hnorm_pos.le _)
          _ ≤ C_K * (‖v‖ ^ (1 - (N : ℝ)) + ‖v‖ ^ (1 / 2 - (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hle_sum hCK_pos.le
      · have hv_lt1 : ‖v‖ < 1 := by linarith [hδ_lt_r m]
        have hχ_at := hχ_fderiv m hv
        have hΓ_at := ((contDiffAt_fundamentalSolution hN hv (k := 2)).differentiableAt
          (by norm_num)).hasFDerivAt
        have hprod := hχ_at.mul hΓ_at
        change HasFDerivAt (K_reg m) _ v at hprod
        have hnorm_fderiv_norm : ‖fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
          have hnorm0 : HasFDerivAt (norm : EuclideanSpace ℝ (Fin N) → ℝ)
              (fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v) (v + (0 : ℝ) • w) := by
            simpa using ((contDiffAt_norm ℝ (n := 1) hv).differentiableAt
              (by norm_num)).hasFDerivAt
          have hcomp := hnorm0.comp_hasDerivAt (0 : ℝ)
            (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v)
          rw [one_mul]
          refine le_of_tendsto (by simpa only [one_smul] using hcomp.tendsto_slope_zero.norm)
            (Eventually.of_forall fun t ↦ ?_)
          simp only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul,
            abs_inv, Real.norm_eq_abs]
          rw [← div_eq_inv_mul]
          exact div_le_of_le_mul₀ (abs_nonneg t) (norm_nonneg w)
            ((abs_norm_sub_norm_le (v + t • w) v).trans (by simp [norm_smul, mul_comm]))
        have hχ_grad_le : ‖fderiv ℝ (χ m) v‖ ≤ 2 * M_st * ‖v‖⁻¹ := by
          rw [hχ_at.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hδ_pos m))]
          have h1 : |deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m)| ≤ M_st := by
            simpa [Real.norm_eq_abs] using hM_st ((‖v‖ - δ_seq m) / δ_seq m)
          have h2 : (δ_seq m)⁻¹ ≤ 2 * ‖v‖⁻¹ := by
            rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (hδ_pos m) hnorm_pos]; linarith
          calc |deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m)| *
                  ((δ_seq m)⁻¹ * ‖fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v‖)
              ≤ M_st * ((2 * ‖v‖⁻¹) * 1) :=
                mul_le_mul h1 (mul_le_mul h2 hnorm_fderiv_norm (norm_nonneg _) (by positivity))
                  (by positivity) hM_st_nn
            _ = 2 * M_st * ‖v‖⁻¹ := by ring
        have hΓ_mul_inv_le : |fundamentalSolution N v| * ‖v‖⁻¹ ≤
            C_fund_aux * ‖v‖ ^ (1 / 2 - (N : ℝ)) := by
          rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
          · subst hN1
            rw [fundamentalSolution_one, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_norm, Nat.cast_one]
            have h1 : (1 / 2 : ℝ) * (‖v‖ * ‖v‖⁻¹) = 1 / 2 := by
              rw [mul_inv_cancel₀ hnorm_pos.ne', mul_one]
            have h2 : (1 / 2 : ℝ) ≤ C_fund_aux := le_trans (by norm_num) (le_max_left _ _)
            have hrpow1 : (1 : ℝ) ≤ ‖v‖ ^ (1 / 2 - (1 : ℝ)) := by
              rw [← Real.rpow_zero ‖v‖]
              exact Real.rpow_le_rpow_of_exponent_ge hnorm_pos hv_lt1.le (by norm_num)
            calc (1 / 2 : ℝ) * ‖v‖ * ‖v‖⁻¹ = (1 / 2 : ℝ) * (‖v‖ * ‖v‖⁻¹) := by ring
              _ = 1 / 2 := h1
              _ ≤ C_fund_aux * 1 := by linarith
              _ ≤ C_fund_aux * ‖v‖ ^ (1 / 2 - (1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrpow1 (by positivity)
          · subst hN2
            rw [fundamentalSolution_two, abs_mul, abs_neg,
              abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), Nat.cast_ofNat]
            have hlog_le : |Real.log ‖v‖| ≤ 2 * ‖v‖ ^ (-(1 / 2 : ℝ)) := by
              rw [abs_of_nonpos (Real.log_nonpos hnorm_pos.le hv_lt1.le)]
              have hlr : Real.log (‖v‖ ^ (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) * Real.log ‖v‖ :=
                Real.log_rpow hnorm_pos _
              have hls := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnorm_pos (-(1 / 2 : ℝ)))
              linarith
            have h1 : 1 / Real.pi ≤ C_fund_aux := by
              have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
              exact ((div_le_one (by positivity)).mpr hpi1).trans (le_max_left _ _)
            have hrpow_comb : ‖v‖ ^ (-(1 / 2 : ℝ)) * ‖v‖⁻¹ = ‖v‖ ^ (1 / 2 - (2 : ℝ)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hnorm_pos]; congr 1; ring
            calc 1 / (2 * Real.pi) * |Real.log ‖v‖| * ‖v‖⁻¹
                ≤ 1 / (2 * Real.pi) * (2 * ‖v‖ ^ (-(1 / 2 : ℝ))) * ‖v‖⁻¹ := by
                  gcongr
              _ = (1 / Real.pi) * (‖v‖ ^ (-(1 / 2 : ℝ)) * ‖v‖⁻¹) := by ring
              _ ≤ C_fund_aux * (‖v‖ ^ (-(1 / 2 : ℝ)) * ‖v‖⁻¹) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = C_fund_aux * ‖v‖ ^ (1 / 2 - (2 : ℝ)) := by rw [hrpow_comb]
          · have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
            have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
              TauCeti.volume_real_unitBall_pos N
            rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (by positivity)),
              abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
            have hcoeff_le : ((N : ℝ) * ((N : ℝ) - 2) *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ ≤
                (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ := by
              rw [inv_le_inv₀ (by positivity) hvol_pos]
              calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
                  = 1 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
                    (one_mul _).symm
                _ ≤ (N : ℝ) * ((N : ℝ) - 2) *
                      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
                    mul_le_mul_of_nonneg_right (by nlinarith) hvol_pos.le
            have h1 : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ ≤
                C_fund_aux := by
              have hpi_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
              exact (by linarith : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ ≤
                1 / (2 * Real.pi) +
                  (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹).trans
                ((le_max_right _ _).trans (le_max_right _ _))
            have hrpow_comb : ‖v‖ ^ (2 - (N : ℝ)) * ‖v‖⁻¹ = ‖v‖ ^ (1 - (N : ℝ)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hnorm_pos]; congr 1; ring
            have hrpow_le : ‖v‖ ^ (1 - (N : ℝ)) ≤ ‖v‖ ^ (1 / 2 - (N : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hnorm_pos hv_lt1.le (by linarith)
            calc ((N : ℝ) * ((N : ℝ) - 2) *
                    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
                  ‖v‖ ^ (2 - (N : ℝ)) * ‖v‖⁻¹
                ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
                    (‖v‖ ^ (2 - (N : ℝ)) * ‖v‖⁻¹) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
              _ ≤ C_fund_aux * (‖v‖ ^ (2 - (N : ℝ)) * ‖v‖⁻¹) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = C_fund_aux * ‖v‖ ^ (1 - (N : ℝ)) := by rw [hrpow_comb]
              _ ≤ C_fund_aux * ‖v‖ ^ (1 / 2 - (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        have h_leibniz : ‖fderiv ℝ (K_reg m) v‖ ≤
            (χ m v) * ‖fderiv ℝ (fundamentalSolution N) v‖ +
              ‖fderiv ℝ (χ m) v‖ * |fundamentalSolution N v| := by
          rw [hprod.fderiv, hχ_at.fderiv]
          calc ‖χ m v • fderiv ℝ (fundamentalSolution N) v +
                  fundamentalSolution N v •
                    (deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) •
                      ((δ_seq m)⁻¹ • fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v))‖
              ≤ ‖χ m v • fderiv ℝ (fundamentalSolution N) v‖ +
                  ‖fundamentalSolution N v •
                    (deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) •
                      ((δ_seq m)⁻¹ • fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v))‖ :=
                norm_add_le _ _
            _ = (χ m v) * ‖fderiv ℝ (fundamentalSolution N) v‖ +
                  ‖deriv Real.smoothTransition ((‖v‖ - δ_seq m) / δ_seq m) •
                    ((δ_seq m)⁻¹ • fderiv ℝ (norm : EuclideanSpace ℝ (Fin N) → ℝ) v)‖ *
                    |fundamentalSolution N v| := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (hχ_bounds m v).1, mul_comm |fundamentalSolution N v|]
        calc ‖fderiv ℝ (K_reg m) v‖
            ≤ 1 * (C_Γ * ‖v‖ ^ (1 - (N : ℝ))) +
                (2 * M_st * ‖v‖⁻¹) * |fundamentalSolution N v| :=
              h_leibniz.trans (add_le_add
                (mul_le_mul (hχ_bounds m v).2 h_fund_n (norm_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_right hχ_grad_le (abs_nonneg _)))
          _ = C_Γ * ‖v‖ ^ (1 - (N : ℝ)) + 2 * M_st * (|fundamentalSolution N v| * ‖v‖⁻¹) := by
              ring
          _ ≤ C_Γ * ‖v‖ ^ (1 - (N : ℝ)) +
                2 * M_st * (C_fund_aux * ‖v‖ ^ (1 / 2 - (N : ℝ))) :=
              add_le_add_right
                (mul_le_mul_of_nonneg_left hΓ_mul_inv_le (mul_nonneg two_pos.le hM_st_nn)) _
          _ ≤ C_K * (‖v‖ ^ (1 - (N : ℝ)) + ‖v‖ ^ (1 / 2 - (N : ℝ))) := by
              dsimp [C_K]
              have h1 : 0 ≤ ‖v‖ ^ (1 - (N : ℝ)) := Real.rpow_nonneg hnorm_pos.le _
              have h2 : 0 ≤ ‖v‖ ^ (1 / 2 - (N : ℝ)) := Real.rpow_nonneg hnorm_pos.le _
              have h3 : 0 ≤ 2 * M_st * C_fund_aux := by positivity
              nlinarith
  have hKm_grad_cont : ∀ m : ℕ, Continuous (fderiv ℝ (K_reg m)) := by
    intro m
    rw [continuous_iff_continuousAt]; intro v
    rcases lt_or_ge ‖v‖ (δ_seq m) with hlt | hge
    · have hev : fderiv ℝ (K_reg m) =ᶠ[𝓝 v] 0 := by
        filter_upwards [Metric.ball_mem_nhds v (sub_pos.mpr hlt)] with w hw
        have hw_n : ‖w‖ < δ_seq m := by
          have := Metric.mem_ball.mp hw; linarith [norm_sub_norm_le w v, dist_eq_norm w v]
        have hev0 : K_reg m =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hw_n)] with u hu
          have hu_n : ‖u‖ < δ_seq m := by
            have := Metric.mem_ball.mp hu; linarith [norm_sub_norm_le u w, dist_eq_norm u w]
          simp [K_reg, hχ_zero m u hu_n.le]
        exact hev0.fderiv_eq.trans (by simp [fderiv_const_apply])
      exact continuousAt_const.congr hev.symm
    · have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp ((hδ_pos m).trans_le hge).ne'
      have hcd_v : ContDiffAt ℝ 2 (K_reg m) v :=
        ((Real.smoothTransition.contDiff.contDiffAt (n := 2)).comp v
          (((contDiffAt_norm ℝ hv_ne).sub contDiffAt_const).div_const _)).mul
          (contDiffAt_fundamentalSolution hN hv_ne (k := 2))
      exact hcd_v.continuousAt_fderiv (by norm_num)
  have hg_near_cont : ContinuousOn g B_near := hg_cont.mono ball_subset_closedBall
  have h_wseq_diff : ∀ (m : ℕ) (z : EuclideanSpace ℝ (Fin N)), z ∈ Metric.ball x₀ r →
      HasFDerivAt (w_seq m) (L_seq m z) z := by
    intro m z hz
    let M_Km : ℝ := C_K * ((δ_seq m) ^ (1 - (N : ℝ)) + (δ_seq m) ^ (1 / 2 - (N : ℝ)))
    have hKm_cont : Continuous (K_reg m) :=
      continuous_iff_continuousAt.mpr fun v ↦ (hK_diff m v).continuousAt
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun w y ↦ (g y) • fderiv ℝ (K_reg m) (w - y))
      (Metric.isOpen_ball.mem_nhds hz)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w _ ↦
        ((hKm_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (hg_near_cont.aestronglyMeasurable hBnear_meas)))
      ((hKm_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hg_cont
        |>.integrableOn_compact (isCompact_closedBall x₀ (2 * r))
        |>.mono_set ball_subset_closedBall)
      (((hg_near_cont.aestronglyMeasurable hBnear_meas).smul
        (((hKm_grad_cont m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)))
      ?_ (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M_Km * M_g)) ?_
    · filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _ w _
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn y (ball_subset_closedBall hyB)), mul_comm]
      have hKm_bd : ‖fderiv ℝ (K_reg m) (w - y)‖ ≤ M_Km := by
        rcases le_or_gt ‖w - y‖ (δ_seq m) with hle | hgt
        · rcases lt_or_eq_of_le hle with hlt | heq
          · have hev0 : K_reg m =ᶠ[𝓝 (w - y)] fun _ ↦ (0 : ℝ) := by
              filter_upwards [Metric.ball_mem_nhds (w - y) (sub_pos.mpr hlt)] with u hu
              have hu_n : ‖u‖ < δ_seq m := by
                have := Metric.mem_ball.mp hu
                linarith [norm_sub_norm_le u (w - y), dist_eq_norm u (w - y)]
              simp [K_reg, hχ_zero m u hu_n.le]
            rw [hev0.fderiv_eq]
            simp only [fderiv_const_apply, norm_zero]
            exact mul_nonneg hCK_pos.le (by positivity)
          · have hwy_ne : w - y ≠ 0 := norm_ne_zero_iff.mp (heq ▸ (hδ_pos m).ne')
            calc ‖fderiv ℝ (K_reg m) (w - y)‖
                ≤ C_K * (‖w - y‖ ^ (1 - (N : ℝ)) + ‖w - y‖ ^ (1 / 2 - (N : ℝ))) :=
                  hK_grad_le m hwy_ne
              _ = M_Km := by dsimp [M_Km]; rw [heq]
        · have hwy_ne : w - y ≠ 0 := norm_ne_zero_iff.mp ((hδ_pos m).trans hgt).ne'
          have hN_cast : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          calc ‖fderiv ℝ (K_reg m) (w - y)‖
              ≤ C_K * (‖w - y‖ ^ (1 - (N : ℝ)) + ‖w - y‖ ^ (1 / 2 - (N : ℝ))) :=
                hK_grad_le m hwy_ne
            _ ≤ C_K * ((δ_seq m) ^ (1 - (N : ℝ)) + (δ_seq m) ^ (1 / 2 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (Real.rpow_le_rpow_of_nonpos (hδ_pos m) hgt.le (by linarith))
                  (Real.rpow_le_rpow_of_nonpos (hδ_pos m) hgt.le (by linarith))) hCK_pos.le
      exact mul_le_mul hKm_bd (hg_bdd y (ball_subset_closedBall hyB))
        (hg_nn y (ball_subset_closedBall hyB)) (mul_nonneg hCK_pos.le (by positivity))
    · filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _ w _
      have h_id_sub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ u - y)
          (ContinuousLinearMap.id ℝ _) w := (hasFDerivAt_id w).sub_const y
      have hcomp := (hK_diff m (w - y)).hasFDerivAt.comp w h_id_sub
      rw [ContinuousLinearMap.comp_id] at hcomp
      simpa [mul_comm] using hcomp.const_mul (g y)
  have h_wseq_tend : ∀ z ∈ Metric.ball x₀ r,
      Tendsto (fun m ↦ w_seq m z) atTop (𝓝 (w_lim z)) := by
    intro z hz
    have h_dom_fund : IntegrableOn (fun y ↦ M_g * |fundamentalSolution N (z - y)|)
        B_near volume := by
      have hcomp : IntegrableOn (fun v ↦ |fundamentalSolution N v|)
          ((fun y ↦ z - y) '' B_near) volume :=
        (integrableOn_abs_fundamentalSolution_ball hN (R := 3 * r)
          (by positivity) (by linarith)).mono_set
          (by
            rintro _ ⟨y, hy, rfl⟩
            rw [mem_ball_zero_iff, ← dist_eq_norm]
            have hzy : dist z y ≤ dist z x₀ + dist x₀ y := dist_triangle z x₀ y
            have hzx : dist z x₀ < r := mem_ball.mp hz
            have hxy : dist x₀ y < 2 * r := by rw [dist_comm]; exact mem_ball.mp hy
            linarith)
      have hpre := ((Measure.measurePreserving_sub_left volume z).integrableOn_comp_preimage
        (Homeomorph.subLeft z).measurableEmbedding).mpr hcomp
      exact (hpre.mono_set (Set.subset_preimage_image _ _)).const_mul M_g
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ M_g * |fundamentalSolution N (z - y)|)
      (fun m ↦ ((continuous_iff_continuousAt.mpr fun v ↦ (hK_diff m v).continuousAt).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (hg_near_cont.aestronglyMeasurable hBnear_meas))
      h_dom_fund (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _
      dsimp [K_reg]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (hχ_bounds m (z - y)).1,
        abs_of_nonneg (hg_nn y (ball_subset_closedBall hyB)), mul_comm]
      calc g y * (χ m (z - y) * |fundamentalSolution N (z - y)|)
          ≤ M_g * (1 * |fundamentalSolution N (z - y)|) :=
            mul_le_mul (hg_bdd y (ball_subset_closedBall hyB))
              (mul_le_mul_of_nonneg_right (hχ_bounds m (z - y)).2 (abs_nonneg _))
              (mul_nonneg (hχ_bounds m (z - y)).1 (abs_nonneg _)) hMg_pos.le
        _ = M_g * |fundamentalSolution N (z - y)| := by ring
    · have hae_z : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ z := by rw [ae_iff]; simp
      rw [ae_restrict_iff' hBnear_meas]
      filter_upwards [hae_z] with y hyz hyB
      have hnorm_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hδ_tend (‖z - y‖ / 3) (by positivity)
      filter_upwards [eventually_ge_atTop M₀] with m hm
      have hδ_small : δ_seq m < ‖z - y‖ / 3 := by
        simpa [Real.dist_eq, abs_of_pos (hδ_pos m)] using hM₀ m hm
      simp [K_reg, hχ_one m (z - y) (by linarith)]
  have h_Lseq_unif : TendstoUniformlyOn L_seq L_lim atTop (Metric.ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Filter.eventually_atTop]
    let err_seq : ℕ → ℝ := fun m ↦
      M_g * (C_K + C_Γ) * (S_vol * (2 * δ_seq m) + 2 * S_vol * (2 * δ_seq m) ^ (1 / 2 : ℝ))
    have herr_nn : ∀ m, 0 ≤ err_seq m := fun m ↦ by dsimp [err_seq]; positivity
    have herr_tend : Tendsto err_seq atTop (𝓝 0) := by
      have h2δ : Tendsto (fun m ↦ 2 * δ_seq m) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hδ_tend
      have h2δ_half : Tendsto (fun m ↦ (2 * δ_seq m) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        rw [← Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        exact h2δ.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hsum : Tendsto
          (fun m ↦ S_vol * (2 * δ_seq m) + 2 * S_vol * (2 * δ_seq m) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul h2δ).add (tendsto_const_nhds.mul h2δ_half)
      simpa [err_seq] using tendsto_const_nhds.mul hsum
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp herr_tend ε hε
    refine ⟨M₀, fun m hm z hz ↦ ?_⟩
    have herr_lt : err_seq m < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (herr_nn m)] using hM₀ m hm
    have h_Lseq_int : IntegrableOn (fun y ↦ (g y) • fderiv ℝ (K_reg m) (z - y))
        B_near volume :=
      (hg_cont.smul ((hKm_grad_cont m).comp
        (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact
        (isCompact_closedBall x₀ (2 * r)) |>.mono_set ball_subset_closedBall
    have h_Llim_int : IntegrableOn
        (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (z - y)) B_near volume := by
      have hae_z : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ z := by rw [ae_iff]; simp
      have h_meas_L : AEStronglyMeasurable
          (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (z - y))
          (volume.restrict B_near) := by
        have h_cont_compl : ContinuousOn
            (fun y ↦ fderiv ℝ (fundamentalSolution N) (z - y)) (B_near \ {z}) :=
          ((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn_fderiv_of_isOpen
            isOpen_compl_singleton (by norm_num)).comp
            (continuous_const.sub continuous_id).continuousOn
            fun _ hy ↦ sub_ne_zero.mpr (Ne.symm hy.2)
        have h_ind : AEStronglyMeasurable
            ((B_near \ {z}).indicator (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (z - y)))
            (volume.restrict B_near) :=
          (aestronglyMeasurable_indicator_iff (hBnear_meas.diff (measurableSet_singleton z))).mpr
            (((hg_near_cont.mono sdiff_subset).smul h_cont_compl).aestronglyMeasurable
              (hBnear_meas.diff (measurableSet_singleton z)))
        refine h_ind.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
        filter_upwards [hae_z] with y hyz hyB
        rw [Set.indicator_of_mem (show y ∈ B_near \ {z} from ⟨hyB, hyz⟩)]
      have h_dom_L : IntegrableOn
          (fun y ↦ (M_g * C_Γ) * ‖z - y‖ ^ (1 - (N : ℝ))) B_near volume :=
        (integrableOn_sub_norm_rpow_of_lt hN (R := 3 * r) (by linarith) (by positivity)
          fun y hy ↦ by
            rw [← dist_eq_norm]
            have hxy : dist x₀ y < 2 * r := by rw [dist_comm]; exact mem_ball.mp hy
            linarith [dist_triangle z x₀ y, mem_ball.mp hz]).const_mul (M_g * C_Γ)
      refine h_dom_L.mono' h_meas_L ?_
      rw [ae_restrict_iff' hBnear_meas]; filter_upwards [hae_z] with y hyz hyB
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn y (ball_subset_closedBall hyB)), mul_comm]
      calc ‖fderiv ℝ (fundamentalSolution N) (z - y)‖ * g y
          ≤ (C_Γ * ‖z - y‖ ^ (1 - (N : ℝ))) * M_g :=
            mul_le_mul (h_fund_grad_n (sub_ne_zero.mpr (Ne.symm hyz)))
              (hg_bdd y (ball_subset_closedBall hyB))
              (hg_nn y (ball_subset_closedBall hyB)) (by positivity)
        _ = (M_g * C_Γ) * ‖z - y‖ ^ (1 - (N : ℝ)) := by ring
    let B_sing : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball z (2 * δ_seq m)
    have h_img_sing : (fun y ↦ z - y) '' B_sing =
        Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * δ_seq m) := by
      ext v; constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact mem_ball.mp hy
      · intro hv
        refine ⟨z - v, ?_, sub_sub_cancel z v⟩
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_ball_zero_iff.mp hv
    have h_sing_dom1 : IntegrableOn (fun y ↦ ‖z - y‖ ^ (1 - (N : ℝ))) B_sing volume :=
      integrableOn_sub_norm_rpow_of_lt hN (R := 2 * δ_seq m) (by linarith) (by positivity)
        fun y hy ↦ by rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hy
    have h_sing_dom2 : IntegrableOn (fun y ↦ ‖z - y‖ ^ (1 / 2 - (N : ℝ))) B_sing volume :=
      integrableOn_sub_norm_rpow_of_lt hN (R := 2 * δ_seq m) (by linarith) (by positivity)
        fun y hy ↦ by rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hy
    have h_sing_dom : IntegrableOn
        (fun y ↦ (M_g * (C_K + C_Γ)) *
          (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ)))) B_sing volume :=
      (h_sing_dom1.add h_sing_dom2).const_mul _
    have h_diff_bound : ‖L_lim z - L_seq m z‖ ≤
        ∫ y in B_sing, (M_g * (C_K + C_Γ)) *
          (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ))) := by
      have hae_z : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ z := by rw [ae_iff]; simp
      dsimp [L_lim, L_seq]; rw [← integral_sub h_Llim_int h_Lseq_int]
      calc ‖∫ y in B_near, ((g y) • fderiv ℝ (fundamentalSolution N) (z - y) -
              (g y) • fderiv ℝ (K_reg m) (z - y))‖
          ≤ ∫ y in B_near, ‖(g y) • fderiv ℝ (fundamentalSolution N) (z - y) -
              (g y) • fderiv ℝ (K_reg m) (z - y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in B_near, B_sing.indicator
              (fun w ↦ (M_g * (C_K + C_Γ)) *
                (‖z - w‖ ^ (1 - (N : ℝ)) + ‖z - w‖ ^ (1 / 2 - (N : ℝ)))) y := by
            refine integral_mono_ae (h_Llim_int.sub h_Lseq_int).norm
              (h_sing_dom.integrable_indicator measurableSet_ball).restrict ?_
            rw [Filter.EventuallyLE, ae_restrict_iff' hBnear_meas]
            filter_upwards [hae_z] with y hyz hyB
            by_cases hyS : y ∈ B_sing
            · rw [indicator_of_mem hyS]
              have hzy_ne : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
              have hle_sum : ‖z - y‖ ^ (1 - (N : ℝ)) ≤
                  ‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ)) :=
                le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
              calc ‖(g y) • fderiv ℝ (fundamentalSolution N) (z - y) -
                      (g y) • fderiv ℝ (K_reg m) (z - y)‖
                  ≤ ‖(g y) • fderiv ℝ (fundamentalSolution N) (z - y)‖ +
                      ‖(g y) • fderiv ℝ (K_reg m) (z - y)‖ := norm_sub_le _ _
                _ = g y * ‖fderiv ℝ (fundamentalSolution N) (z - y)‖ +
                      g y * ‖fderiv ℝ (K_reg m) (z - y)‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs,
                      abs_of_nonneg (hg_nn y (ball_subset_closedBall hyB))]
                _ ≤ M_g * (C_Γ * (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ)))) +
                      M_g * (C_K * (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ)))) :=
                    add_le_add
                      (mul_le_mul (hg_bdd y (ball_subset_closedBall hyB))
                        ((h_fund_grad_n hzy_ne).trans
                          (mul_le_mul_of_nonneg_left hle_sum hCΓ_pos.le))
                        (norm_nonneg _) hMg_pos.le)
                      (mul_le_mul (hg_bdd y (ball_subset_closedBall hyB))
                        (hK_grad_le m hzy_ne) (norm_nonneg _) hMg_pos.le)
                _ = (M_g * (C_K + C_Γ)) *
                      (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ))) := by ring
            · rw [indicator_of_notMem hyS]
              have hzy_ge : 2 * δ_seq m ≤ ‖z - y‖ := by
                have hnot := mem_ball.not.mp hyS
                rw [not_lt, dist_comm, dist_eq_norm] at hnot; exact hnot
              rw [hK_fderiv_eq_of_ge m hzy_ge, sub_self, norm_zero]
        _ ≤ ∫ y in B_sing, (M_g * (C_K + C_Γ)) *
              (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ))) := by
            rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
            exact setIntegral_mono_set h_sing_dom
              (ae_of_all _ fun y ↦ by positivity) inter_subset_left.eventuallySubset
    have h_sing_eval : ∫ y in B_sing, (M_g * (C_K + C_Γ)) *
          (‖z - y‖ ^ (1 - (N : ℝ)) + ‖z - y‖ ^ (1 / 2 - (N : ℝ))) = err_seq m := by
      rw [integral_const_mul, integral_add h_sing_dom1 h_sing_dom2]
      have h_pre_sing : ∀ α : ℝ, ∫ y in B_sing, ‖z - y‖ ^ α =
          ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * δ_seq m), ‖v‖ ^ α := fun α ↦ by
        rw [← h_img_sing]
        exact ((Measure.measurePreserving_sub_left volume z).setIntegral_image_emb
          (Homeomorph.subLeft z).measurableEmbedding
          (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α) B_sing).symm
      rw [h_pre_sing _, h_pre_sing _,
        setIntegral_ball_norm_rpow_of_gt_neg_dim hN (α := 1 - (N : ℝ))
          (by linarith) (by positivity),
        setIntegral_ball_norm_rpow_of_gt_neg_dim hN (α := 1 / 2 - (N : ℝ))
          (by linarith) (by positivity)]
      have hexp1 : 1 - (N : ℝ) + (N : ℝ) = 1 := by ring
      have hexp2 : 1 / 2 - (N : ℝ) + (N : ℝ) = 1 / 2 := by ring
      rw [hexp1, hexp2, Real.rpow_one, div_one]
      dsimp [err_seq, S_vol]; ring
    rw [dist_eq_norm]
    exact h_diff_bound.trans_lt (h_sing_eval ▸ herr_lt)
  have h_wlim_fderiv := hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h_Lseq_unif
    (fun m z hz ↦ h_wseq_diff m z hz) (fun z hz ↦ h_wseq_tend z hz) (Metric.mem_ball_self hr)
  have h_Llim_eq : L_lim x₀ =
      ∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀ := by
    dsimp [L_lim]
    have hae0 : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ x₀ := by rw [ae_iff]; simp
    refine setIntegral_congr_ae hBnear_meas ?_
    filter_upwards [hae0] with y hyx _
    rw [fderiv_fundamentalSolution_sub_const hN (Ne.symm hyx)]
  rwa [h_Llim_eq] at h_wlim_fderiv

/-- **Differentiation under the integral sign for weighted `L¹` sources**:
on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), if `β' ∈ (0, 1)`, `g` is continuous and nonnegative
on `Ω`, and `g * boundaryDist Ω ^ (1 - β')` is integrable on `Ω`, then at every `x₀ ∈ Ω` the
integrand `y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀` is Bochner integrable
on `Ω`, `dirichletGreenOp N Ω g` is Fréchet differentiable at `x₀` with derivative equal to its
Bochner integral, and `‖∇ (dirichletGreenOp N Ω g) x₀‖` satisfies the singular kernel bound. -/
theorem IsC2Domain.hasFDerivAt_dirichletGreenOp_of_nonneg_continuousOn {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' : ℝ} (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_nn : ∀ y ∈ Ω, 0 ≤ g y)
    (hg_int : IntegrableOn (fun y ↦ g y * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) :
    ∃ C_grad > 0,
      IntegrableOn
        (fun y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) Ω volume ∧
      HasFDerivAt (dirichletGreenOp N Ω g)
        (∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) x₀ ∧
      ‖∇ (dirichletGreenOp N Ω g) x₀‖ ≤
        C_grad * ∫ y in Ω,
          g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β') := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fderiv hN
  obtain ⟨C₁, hC₁_pos, h_grad⟩ := IsC2Domain.exists_boundaryGreenKernel_gradient_bound hΩ
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
  let r : ℝ := min (r₀ / 4) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr1 : r ≤ 1 / 4 := min_le_right _ _
  have hcb3_sub : Metric.closedBall x₀ (3 * r) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 4) (1 / 4)])).trans hball₀
  have hcb2_sub : Metric.closedBall x₀ (2 * r) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb3_sub
  have hd_ge_r : ∀ y ∈ Metric.closedBall x₀ (2 * r), r ≤ Metric.boundaryDist Ω y := fun y hy ↦ by
    by_contra hlt; push Not at hlt
    rw [Metric.boundaryDist_def, Metric.infDist_lt_iff hΩ.compl_nonempty] at hlt
    obtain ⟨w, hw_notΩ, hdw⟩ := hlt
    have hyx : dist y x₀ ≤ 2 * r := mem_closedBall.mp hy
    exact hw_notΩ (hcb3_sub (mem_closedBall.mpr
      (by linarith [dist_triangle w y x₀, dist_comm w y])))
  obtain ⟨M_g₀, hM_g₀⟩ :=
    (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn (hg_cont.mono hcb2_sub)
  let M_g : ℝ := max M_g₀ 0 + 1
  have hMg_pos : 0 < M_g := by dsimp [M_g]; positivity
  have hg_bdd : ∀ y ∈ Metric.closedBall x₀ (2 * r), g y ≤ M_g := fun y hy ↦ by
    have h := hM_g₀ y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y (hcb2_sub hy))] at h
    dsimp [M_g]; linarith [le_max_left M_g₀ 0]
  have h_ae_ne : ∀ z ∈ Ω, ∀ᵐ y ∂volume.restrict Ω, y ≠ z := fun z _ ↦ by
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    exact (ae_iff.mpr (by simp only [ne_eq, not_not, ofPred_eq_eq_singleton,
      measure_singleton])).mono fun _ hy _ ↦ hy
  have h_dom_x₀ : IntegrableOn
      (fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')))
      Ω volume := by
    have h_meas : AEStronglyMeasurable
        (fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')))
        (volume.restrict Ω) := by
      rw [show (fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x₀ - y‖ ^ ((N : ℝ) - β'))) = fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') *
            (‖x₀ - y‖ ^ ((N : ℝ) - β'))⁻¹) by ext y; simp [div_eq_mul_inv]]
      exact ((hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet).mul
        ((Metric.continuous_boundaryDist Ω).measurable.pow_const _).aestronglyMeasurable |>.mul
        ((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv.aestronglyMeasurable)
        |>.const_mul C₁
    let B_far : Set (EuclideanSpace ℝ (Fin N)) := Ω \ Metric.ball x₀ (2 * r)
    let B_near : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (2 * r)
    have h_far_int : IntegrableOn
        (fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')))
        B_far volume := by
      refine (IntegrableOn.mono_set
        (hg_int.const_mul (C₁ / r ^ ((N : ℝ) - β'))) sdiff_subset).mono'
        (h_meas.mono_set sdiff_subset) ?_
      filter_upwards [ae_restrict_mem (hΩ.isOpen.measurableSet.diff measurableSet_ball)] with y hy
      have hy_dist : 2 * r ≤ ‖x₀ - y‖ := by
        simpa [dist_comm, dist_eq_norm] using mem_ball.not.mp hy.2
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hrpow_ge : r ^ ((N : ℝ) - β') ≤ ‖x₀ - y‖ ^ ((N : ℝ) - β') :=
        Real.rpow_le_rpow hr.le (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₁_pos.le (div_nonneg
        (mul_nonneg (hg_nn y hy.1) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
        (Real.rpow_nonneg (norm_nonneg _) _)))]
      calc C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β'))
          ≤ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / r ^ ((N : ℝ) - β')) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
              (mul_nonneg (hg_nn y hy.1) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
              (Real.rpow_pos_of_pos hr _) hrpow_ge) hC₁_pos.le
        _ = (C₁ / r ^ ((N : ℝ) - β')) * (g y * Metric.boundaryDist Ω y ^ (1 - β')) := by ring
    have h_near_int : IntegrableOn
        (fun y ↦ C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')))
        B_near volume := by
      let D_dom : ℝ := Metric.diam Ω + 1
      have hD_dom_pos : 0 < D_dom := by dsimp [D_dom]; linarith [Metric.diam_nonneg (s := Ω)]
      have h_ball_rpow : IntegrableOn
          (fun y ↦ (C₁ * M_g * D_dom ^ (1 - β')) * ‖x₀ - y‖ ^ (β' - (N : ℝ)))
          B_near volume :=
        (integrableOn_sub_norm_rpow_of_lt hN (α := β' - (N : ℝ)) (R := 2 * r)
          (by linarith) (by positivity) fun y hy ↦ by
            rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hy).const_mul _
      refine h_ball_rpow.mono' (h_meas.mono_set (ball_subset_closedBall.trans hcb2_sub)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ hy] with y hy _
      have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hy)
      have hdy_le : Metric.boundaryDist Ω y ≤ D_dom :=
        (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hyΩ).trans
          (by dsimp [D_dom]; linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₁_pos.le (div_nonneg
        (mul_nonneg (hg_nn y hyΩ) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
        (Real.rpow_nonneg (norm_nonneg _) _)))]
      rcases eq_or_ne x₀ y with rfl | hxy
      · have hNb : (N : ℝ) - β' ≠ 0 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        simp only [sub_self, norm_zero, ge_iff_le, Real.zero_rpow hNb, div_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le hMg_pos.le)
          (Real.rpow_nonneg hD_dom_pos.le _)) (Real.rpow_nonneg le_rfl _)
      · have hr_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        calc C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β'))
            ≤ C₁ * (M_g * D_dom ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul (hg_bdd y (ball_subset_closedBall hy))
                  (Real.rpow_le_rpow (Metric.boundaryDist_nonneg Ω y) hdy_le (by linarith))
                  (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) hMg_pos.le)
                (Real.rpow_pos_of_pos hr_pos _).le) hC₁_pos.le
          _ = (C₁ * M_g * D_dom ^ (1 - β')) * ‖x₀ - y‖ ^ (β' - (N : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hr_pos.le, neg_sub]; ring
    exact (h_far_int.union h_near_int).mono_set fun y hy ↦
      if hyB : y ∈ B_near then Or.inr hyB else Or.inl ⟨hy, hyB⟩
  have h_deriv_int : IntegrableOn
      (fun y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) Ω volume := by
    refine h_dom_x₀.mono'
      ((hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet).smul
        (aestronglyMeasurable_fderiv_boundaryGreenKernel_left hΩ hx₀)) ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_ae_ne x₀ hx₀] with y hyΩ hyx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nn y hyΩ)]
    calc g y * ‖fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀‖
        ≤ g y * (C₁ * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')) :=
          mul_le_mul_of_nonneg_left ((h_grad hx₀ hyΩ (Ne.symm hyx)).2.2 hβ'0 hβ'1) (hg_nn y hyΩ)
      _ = C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')) := by ring
  obtain ⟨C_ker, hC_ker_pos, h_ker_bd⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_kelvin_rpow_bound hΩ hβ'0 hβ'1
  let B_far : Set (EuclideanSpace ℝ (Fin N)) := Ω \ Metric.ball x₀ (2 * r)
  let B_near : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (2 * r)
  have h_disj : Disjoint B_far B_near := disjoint_sdiff_self_left
  have h_union : B_far ∪ B_near = Ω := sdiff_union_of_subset (ball_subset_closedBall.trans hcb2_sub)
  have hBfar_meas : MeasurableSet B_far := hΩ.isOpen.measurableSet.diff measurableSet_ball
  have hBnear_meas : MeasurableSet B_near := measurableSet_ball
  have h_all_int : ∀ z ∈ Metric.ball x₀ r,
      IntegrableOn (fun y ↦ boundaryGreenKernel N Ω z y * g y) Ω volume := by
    intro z hz
    have hzΩ : z ∈ Ω :=
      hcb2_sub (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
    have h_meas_z : AEStronglyMeasurable (fun y ↦ boundaryGreenKernel N Ω z y * g y)
        (volume.restrict Ω) :=
      (integrableOn_boundaryGreenKernel_one hΩ hzΩ).aestronglyMeasurable.mul
        (hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet)
    have h_far_z : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω z y * g y) B_far volume := by
      refine (IntegrableOn.mono_set
        (hg_int.const_mul (C_ker / r ^ ((N : ℝ) - β'))) sdiff_subset).mono'
        (h_meas_z.mono_set sdiff_subset) ?_
      filter_upwards [ae_restrict_mem hBfar_meas,
        ae_restrict_of_forall_mem hBfar_meas fun y hy ↦ hy] with y hy _
      have hy_dist : 2 * r ≤ ‖x₀ - y‖ := by
        simpa [dist_comm, dist_eq_norm] using mem_ball.not.mp hy.2
      have hzx : ‖z - x₀‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hz
      have hzy_ge : r ≤ ‖z - y‖ := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x₀ z y
        rw [norm_sub_rev x₀ z] at htri; linarith
      have hzy_ne : z ≠ y := fun h ↦ by subst h; simp at hzy_ge; linarith
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (boundaryGreenKernel_nonneg hΩ z y) (hg_nn y hy.1))]
      have hrpow_ge : r ^ ((N : ℝ) - β') ≤ ‖z - y‖ ^ ((N : ℝ) - β') :=
        Real.rpow_le_rpow hr.le hzy_ge (by linarith)
      calc boundaryGreenKernel N Ω z y * g y
          ≤ (C_ker * (Metric.boundaryDist Ω y ^ (1 - β') / ‖z - y‖ ^ ((N : ℝ) - β'))) * g y :=
            mul_le_mul_of_nonneg_right (h_ker_bd hzΩ hy.1 hzy_ne) (hg_nn y hy.1)
        _ ≤ (C_ker * (Metric.boundaryDist Ω y ^ (1 - β') / r ^ ((N : ℝ) - β'))) * g y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _)
                (Real.rpow_pos_of_pos hr _) hrpow_ge) hC_ker_pos.le) (hg_nn y hy.1)
        _ = (C_ker / r ^ ((N : ℝ) - β')) * (g y * Metric.boundaryDist Ω y ^ (1 - β')) := by ring
    have h_near_z : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω z y * g y) B_near volume := by
      refine ((integrableOn_boundaryGreenKernel_one hΩ hzΩ).mono_set
        (ball_subset_closedBall.trans hcb2_sub)).const_mul M_g |>.mono'
        (h_meas_z.mono_set (ball_subset_closedBall.trans hcb2_sub)) ?_
      filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hy _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (boundaryGreenKernel_nonneg hΩ z y)
        (hg_nn y (hcb2_sub (ball_subset_closedBall hy)))), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bdd y (ball_subset_closedBall hy))
        (boundaryGreenKernel_nonneg hΩ z y)
    exact (h_far_z.union h_near_z).mono_set fun y hy ↦
      if hyB : y ∈ B_near then Or.inr hyB else Or.inl ⟨hy, hyB⟩
  -- Part A: far region `y ∈ Ω \ ball x₀ (2 * r)` where `‖z - y‖ ≥ r > 0`.
  have h_far_fderiv : HasFDerivAt
      (fun z ↦ ∫ y in B_far, boundaryGreenKernel N Ω z y * g y)
      (∫ y in B_far, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) x₀ := by
    let F_far : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z y ↦ boundaryGreenKernel N Ω z y * g y
    let F'_far : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →
        EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      fun z y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) z
    let bound_far : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (C₁ / r ^ ((N : ℝ) - β')) * (g y * Metric.boundaryDist Ω y ^ (1 - β'))
    have hbound_int : Integrable bound_far (volume.restrict B_far) :=
      IntegrableOn.mono_set (hg_int.const_mul (C₁ / r ^ ((N : ℝ) - β'))) sdiff_subset
    have h_meas_far : ∀ᶠ z in 𝓝 x₀, AEStronglyMeasurable (F_far z) (volume.restrict B_far) := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with z hz
      exact ((h_all_int z hz).mono_set sdiff_subset).aestronglyMeasurable
    have h_far_sep : ∀ y ∈ B_far, ∀ z ∈ Metric.ball x₀ r, z ∈ Ω ∧ z ≠ y ∧ r ≤ ‖z - y‖ := by
      intro y hy z hz
      have hy_dist : 2 * r ≤ ‖x₀ - y‖ := by
        simpa [dist_comm, dist_eq_norm] using mem_ball.not.mp hy.2
      have hzx : ‖z - x₀‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hz
      have hzy_ge : r ≤ ‖z - y‖ := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x₀ z y
        rw [norm_sub_rev x₀ z] at htri; linarith
      exact ⟨hcb2_sub (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)),
        fun h ↦ by subst h; simp at hzy_ge; linarith, hzy_ge⟩
    have h_bound_cond : ∀ᵐ y ∂volume.restrict B_far, ∀ z ∈ Metric.ball x₀ r,
        ‖F'_far z y‖ ≤ bound_far y := by
      filter_upwards [ae_restrict_mem hBfar_meas,
        ae_restrict_of_forall_mem hBfar_meas fun y hy ↦ hy] with y hy _ z hz
      obtain ⟨hzΩ, hzy_ne, hzy_ge⟩ := h_far_sep y hy z hz
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hrpow_ge : r ^ ((N : ℝ) - β') ≤ ‖z - y‖ ^ ((N : ℝ) - β') :=
        Real.rpow_le_rpow hr.le hzy_ge (by linarith)
      dsimp [F'_far, bound_far]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nn y hy.1)]
      calc g y * ‖fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) z‖
          ≤ g y * (C₁ * Metric.boundaryDist Ω y ^ (1 - β') / ‖z - y‖ ^ ((N : ℝ) - β')) :=
            mul_le_mul_of_nonneg_left ((h_grad hzΩ hy.1 hzy_ne).2.2 hβ'0 hβ'1) (hg_nn y hy.1)
        _ ≤ g y * (C₁ * Metric.boundaryDist Ω y ^ (1 - β') / r ^ ((N : ℝ) - β')) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
              (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
              (Real.rpow_pos_of_pos hr _) hrpow_ge) (hg_nn y hy.1)
        _ = (C₁ / r ^ ((N : ℝ) - β')) * (g y * Metric.boundaryDist Ω y ^ (1 - β')) := by ring
    have h_diff_cond : ∀ᵐ y ∂volume.restrict B_far, ∀ z ∈ Metric.ball x₀ r,
        HasFDerivAt (fun w ↦ F_far w y) (F'_far z y) z := by
      filter_upwards [ae_restrict_mem hBfar_meas,
        ae_restrict_of_forall_mem hBfar_meas fun y hy ↦ hy] with y hy _ z hz
      obtain ⟨hzΩ, hzy_ne, _⟩ := h_far_sep y hy z hz
      simpa [F_far, F'_far, mul_comm] using
        ((h_grad hzΩ hy.1 hzy_ne).1.hasFDerivAt).const_mul (g y)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
      h_meas_far ((h_all_int x₀ (Metric.mem_ball_self hr)).mono_set sdiff_subset)
      ((h_deriv_int.mono_set sdiff_subset).aestronglyMeasurable)
      h_bound_cond hbound_int h_diff_cond
  -- Part B: harmonic corrector on `B_near = ball x₀ (2 * r)` where `dist(y, ∂Ω) ≥ r > 0`.
  let M_fund : ℝ := max 1 (max (Metric.diam Ω + 1)
    (|Real.log r| + |Real.log (Metric.diam Ω + 1)| +
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * r ^ (2 - (N : ℝ)) + 1))
  have hM_fund_pos : 0 < M_fund := zero_lt_one.trans_le (le_max_left _ _)
  have h_fund_bd : ∀ {y ζ : EuclideanSpace ℝ (Fin N)},
      y ∈ B_near → ζ ∈ frontier Ω → |fundamentalSolution N (y - ζ)| ≤ M_fund := by
    intro y ζ hyB hζ_fr
    have hy_cb : y ∈ Metric.closedBall x₀ (2 * r) := ball_subset_closedBall hyB
    have hdy_ge : r ≤ Metric.boundaryDist Ω y := hd_ge_r y hy_cb
    have hζ_notΩ : ζ ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hζ_fr).2
    have hdist_ge : r ≤ ‖y - ζ‖ := by
      rw [← dist_eq_norm]
      exact hdy_ge.trans (Metric.boundaryDist_le_dist_of_notMem hζ_notΩ)
    have hdist_le : ‖y - ζ‖ ≤ Metric.diam Ω + 1 := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure (hcb2_sub hy_cb))
        hζ_fr.1).trans (by rw [Metric.diam_closure]; linarith)
    rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
    · subst hN1
      rw [fundamentalSolution_one, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_norm]
      have h1 : Metric.diam Ω + 1 ≤ M_fund := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    · subst hN2
      rw [fundamentalSolution_two, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      have hlog_abs : |Real.log ‖y - ζ‖| ≤
          |Real.log r| + |Real.log (Metric.diam Ω + 1)| := by
        rw [abs_le]; constructor
        · have h1 : Real.log r ≤ Real.log ‖y - ζ‖ := Real.log_le_log hr hdist_ge
          linarith [neg_abs_le (Real.log r), abs_nonneg (Real.log (Metric.diam Ω + 1))]
        · have h1 : Real.log ‖y - ζ‖ ≤ Real.log (Metric.diam Ω + 1) :=
            Real.log_le_log (hr.trans_le hdist_ge) hdist_le
          linarith [le_abs_self (Real.log (Metric.diam Ω + 1)), abs_nonneg (Real.log r)]
      have h1 : |Real.log r| + |Real.log (Metric.diam Ω + 1)| ≤ M_fund := by
        have hvol_nn : 0 ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ *
            r ^ (2 - (2 : ℝ)) := by positivity
        have : |Real.log r| + |Real.log (Metric.diam Ω + 1)| ≤
            |Real.log r| + |Real.log (Metric.diam Ω + 1)| +
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ *
                r ^ (2 - (2 : ℝ)) + 1 := by linarith
        exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hpi : 1 / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
      nlinarith [abs_nonneg (Real.log ‖y - ζ‖)]
    · have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
      have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
        TauCeti.volume_real_unitBall_pos N
      rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by positivity)),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hcoeff_le : ((N : ℝ) * ((N : ℝ) - 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ ≤
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hvol_pos]
        have hN_prod : (1 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 2) := by nlinarith
        calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
            = 1 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := (one_mul _).symm
          _ ≤ ((N : ℝ) * ((N : ℝ) - 2)) *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
              mul_le_mul_of_nonneg_right hN_prod hvol_pos.le
      have hrpow_le : ‖y - ζ‖ ^ (2 - (N : ℝ)) ≤ r ^ (2 - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr hdist_ge (by linarith)
      have h1 : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          r ^ (2 - (N : ℝ)) ≤ M_fund := by
        have : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
            r ^ (2 - (N : ℝ)) ≤ |Real.log r| + |Real.log (Metric.diam Ω + 1)| +
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
                r ^ (2 - (N : ℝ)) + 1 := by
          linarith [abs_nonneg (Real.log r), abs_nonneg (Real.log (Metric.diam Ω + 1))]
        exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ((N : ℝ) * ((N : ℝ) - 2) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
            ‖y - ζ‖ ^ (2 - (N : ℝ))
          ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
              r ^ (2 - (N : ℝ)) :=
            mul_le_mul hcoeff_le hrpow_le (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ ≤ M_fund := h1
  have h_corr_max : ∀ {y w : EuclideanSpace ℝ (Fin N)},
      y ∈ B_near → w ∈ Ω → |boundaryGreenCorrector N Ω y w| ≤ M_fund := by
    intro y w hyB hwΩ
    have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
    have hint_eq : interior (closure Ω) = Ω := hΩ.interior_closure_eq
    have hfr_eq : frontier (closure Ω) = frontier Ω := by
      rw [frontier, closure_closure, hint_eq, frontier, hΩ.isOpen.interior_eq]
    have hh_harm := harmonicOnNhd_boundaryGreenCorrector hΩ hyΩ
    have hh_cont := continuousOn_boundaryGreenCorrector hΩ hyΩ
    rw [abs_le]; constructor
    · have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hΩ.isCompact_closure
        (f := (fun _ ↦ -M_fund) - boundaryGreenCorrector N Ω y)
        ((continuousOn_const (c := -M_fund)).sub hh_cont)
        (fun z hz ↦ (contDiffAt_const.sub ((hh_harm z (hint_eq ▸ hz)).1)).contDiffWithinAt)
        (fun z hz ↦ by
          simp [contDiffAt_const.laplacian_sub (hh_harm z (hint_eq ▸ hz)).1, laplacian_const,
            (hh_harm z (hint_eq ▸ hz)).2.self_of_nhds])
        (m := 0) (fun ζ hζ ↦ by
          have hζ' : ζ ∈ frontier Ω := hfr_eq ▸ hζ
          dsimp only [Pi.sub_apply]
          rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hyΩ hζ']
          linarith [(abs_le.mp (h_fund_bd hyB hζ')).1])
        (subset_closure hwΩ)
      dsimp only [Pi.sub_apply] at hle; linarith
    · have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hΩ.isCompact_closure
        (f := boundaryGreenCorrector N Ω y - fun _ ↦ M_fund)
        (hh_cont.sub (continuousOn_const (c := M_fund)))
        (fun z hz ↦ (((hh_harm z (hint_eq ▸ hz)).1).sub contDiffAt_const).contDiffWithinAt)
        (fun z hz ↦ by
          simp [(hh_harm z (hint_eq ▸ hz)).1.laplacian_sub contDiffAt_const, laplacian_const,
            (hh_harm z (hint_eq ▸ hz)).2.self_of_nhds])
        (m := 0) (fun ζ hζ ↦ by
          have hζ' : ζ ∈ frontier Ω := hfr_eq ▸ hζ
          dsimp only [Pi.sub_apply]
          rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hyΩ hζ']
          linarith [(abs_le.mp (h_fund_bd hyB hζ')).2])
        (subset_closure hwΩ)
      dsimp only [Pi.sub_apply] at hle; linarith
  have h_corr_grad_bd : ∀ {y z : EuclideanSpace ℝ (Fin N)},
      y ∈ B_near → z ∈ Metric.ball x₀ r →
      ‖fderiv ℝ (boundaryGreenCorrector N Ω y) z‖ ≤ 2 ^ N * N * M_fund / (r / 2) := by
    intro y z hyB hz
    have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
    have hball_sub : Metric.ball z (2 * (r / 2)) ⊆ Ω := fun w hw ↦ by
      apply hcb2_sub; rw [Metric.mem_closedBall]
      linarith [mem_ball.mp hw, mem_ball.mp hz, dist_triangle w z x₀]
    exact norm_fderiv_harmonicOnNhd_le_of_norm_le
      ((harmonicOnNhd_boundaryGreenCorrector hΩ hyΩ).mono hball_sub) (half_pos hr)
      fun w hw ↦ h_corr_max hyB (hball_sub hw)
  have h_corr_fderiv_x0 : ∀ {y : EuclideanSpace ℝ (Fin N)}, y ∈ B_near → y ≠ x₀ →
      (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀ =
      (g y) • fderiv ℝ (fundamentalSolution N) (x₀ - y) -
        (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ := by
    intro y hyB hyx
    have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
    have hev : (fun w ↦ boundaryGreenCorrector N Ω y w) =ᶠ[𝓝 x₀]
        fun w ↦ fundamentalSolution N (w - y) - boundaryGreenKernel N Ω w y := by
      have hopen : IsOpen (Ω \ {y}) := hΩ.isOpen.sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨hx₀, Ne.symm hyx⟩] with w ⟨hwΩ, hwy⟩
      rw [boundaryGreenKernel_symm hΩ w y,
        boundaryGreenKernel_eq_sub hyΩ hwΩ (Ne.symm hwy),
        fundamentalSolution_sub_comm y w]; ring
    have h_id_sub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ w - y)
        (ContinuousLinearMap.id ℝ _) x₀ := (hasFDerivAt_id x₀).sub_const y
    have h_comp : HasFDerivAt (fun w ↦ fundamentalSolution N (w - y))
        (fderiv ℝ (fundamentalSolution N) (x₀ - y)) x₀ := by
      have h1 := (((contDiffAt_fundamentalSolution hN
        (sub_ne_zero.mpr (Ne.symm hyx)) (k := 2)).differentiableAt
        (by norm_num)).hasFDerivAt).comp x₀ h_id_sub
      rwa [ContinuousLinearMap.comp_id] at h1
    have h_diff_sub :
        fderiv ℝ (fun w ↦ fundamentalSolution N (w - y) - boundaryGreenKernel N Ω w y) x₀ =
        fderiv ℝ (fundamentalSolution N) (x₀ - y) -
          fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ :=
      (h_comp.sub (h_grad hx₀ hyΩ (Ne.symm hyx)).1.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, h_diff_sub, smul_sub]
  have h_corr_fderiv : HasFDerivAt
      (fun z ↦ ∫ y in B_near, boundaryGreenCorrector N Ω y z * g y)
      (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀) x₀ := by
    let C_corr : ℝ := 2 ^ N * N * M_fund / (r / 2)
    have h_meas_z : ∀ z ∈ Metric.ball x₀ r,
        AEStronglyMeasurable (fun y ↦ boundaryGreenCorrector N Ω y z * g y)
          (volume.restrict B_near) := by
      intro z hz
      have hzΩ : z ∈ Ω :=
        hcb2_sub (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
      have h_eq : EqOn (fun y ↦ boundaryGreenCorrector N Ω y z)
          (fun y ↦ fundamentalSolution N (z - y) - boundaryGreenKernel N Ω z y)
          (B_near \ {z}) := fun y ⟨hyB, hyz⟩ ↦ by
        dsimp only
        have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
        have hyz' : y ≠ z := hyz
        have hG1 := boundaryGreenKernel_eq_sub hyΩ hzΩ hyz'
        have hG2 := boundaryGreenKernel_eq_sub hzΩ hyΩ (Ne.symm hyz')
        have hGs := boundaryGreenKernel_symm hΩ y z
        have hΓs := fundamentalSolution_sub_comm y z
        linarith
      have h_meas_diff : AEStronglyMeasurable
          (fun y ↦ fundamentalSolution N (z - y) - boundaryGreenKernel N Ω z y)
          (volume.restrict B_near) :=
        (((measurable_fundamentalSolution N).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable).sub
          ((integrableOn_boundaryGreenKernel_one hΩ hzΩ).mono_set
            (ball_subset_closedBall.trans hcb2_sub)).aestronglyMeasurable
      have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ z := by rw [ae_iff]; simp
      have h_ae_eq : (fun y ↦ boundaryGreenCorrector N Ω y z) =ᵐ[volume.restrict B_near]
          fun y ↦ fundamentalSolution N (z - y) - boundaryGreenKernel N Ω z y := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
        filter_upwards [hae_ne] with y hyz hyB; exact h_eq ⟨hyB, hyz⟩
      exact (h_meas_diff.congr h_ae_eq.symm).mul
        ((hg_cont.mono (ball_subset_closedBall.trans hcb2_sub)).aestronglyMeasurable hBnear_meas)
    have h_int_z : ∀ z ∈ Metric.ball x₀ r,
        IntegrableOn (fun y ↦ boundaryGreenCorrector N Ω y z * g y) B_near volume := by
      intro z hz
      refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M_fund * M_g)).mono'
        (h_meas_z z hz) ?_
      filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hg_nn y (hcb2_sub (ball_subset_closedBall hyB)))]
      exact mul_le_mul (h_corr_max hyB (hcb2_sub (ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hz)))) (hg_bdd y (ball_subset_closedBall hyB))
        (hg_nn y (hcb2_sub (ball_subset_closedBall hyB))) hM_fund_pos.le
    have h_meas_f'0 : AEStronglyMeasurable
        (fun y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀)
        (volume.restrict B_near) := by
      have h_eq : EqOn (fun y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀)
          (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (x₀ - y) -
            (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀)
          (B_near \ {x₀}) := fun y ⟨hyB, hyx⟩ ↦ h_corr_fderiv_x0 hyB hyx
      have h_fderiv_fund_cont : ContinuousOn
          (fun y ↦ fderiv ℝ (fundamentalSolution N) (x₀ - y)) (B_near \ {x₀}) :=
        ((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn_fderiv_of_isOpen
          isOpen_compl_singleton (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousOn
          fun _ hy ↦ sub_ne_zero.mpr (Ne.symm hy.2)
      have h_ind_meas : AEStronglyMeasurable
          ((B_near \ {x₀}).indicator
            (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (x₀ - y) -
              (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀))
          (volume.restrict B_near) :=
        (aestronglyMeasurable_indicator_iff
          (hBnear_meas.diff (measurableSet_singleton x₀))).mpr
          (((((hg_cont.mono (ball_subset_closedBall.trans hcb2_sub)).mono sdiff_subset).smul
            h_fderiv_fund_cont).aestronglyMeasurable
              (hBnear_meas.diff (measurableSet_singleton x₀))).sub
            ((h_deriv_int.mono_set
              (ball_subset_closedBall.trans hcb2_sub)).aestronglyMeasurable.restrict))
      refine h_ind_meas.congr ?_
      have hae_ne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ x₀ := by rw [ae_iff]; simp
      rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
      filter_upwards [hae_ne0] with y hyx hyB
      rw [Set.indicator_of_mem (show y ∈ B_near \ {x₀} from ⟨hyB, hyx⟩)]
      exact (h_eq ⟨hyB, hyx⟩).symm
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) z)
      (Metric.ball_mem_nhds x₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) h_meas_z)
      (h_int_z x₀ (Metric.mem_ball_self hr)) h_meas_f'0 ?_
      (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C_corr * M_g)) ?_
    · filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _ z hz
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn y (hcb2_sub (ball_subset_closedBall hyB))), mul_comm]
      exact mul_le_mul (h_corr_grad_bd hyB hz) (hg_bdd y (ball_subset_closedBall hyB))
        (hg_nn y (hcb2_sub (ball_subset_closedBall hyB))) (by positivity)
    · filter_upwards [ae_restrict_mem hBnear_meas,
        ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _ z hz
      have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
      have hdiff := ((harmonicOnNhd_boundaryGreenCorrector hΩ hyΩ z
        (hcb2_sub (ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hz)))).1.differentiableAt
        (by norm_num)).hasFDerivAt
      simpa [mul_comm] using hdiff.const_mul (g y)
  let C_Γ : ℝ := 1 / TauCeti.roundSphereVolume (N - 1)
  have h_fund_grad_n : ∀ {v : EuclideanSpace ℝ (Fin N)}, v ≠ 0 →
      ‖fderiv ℝ (fundamentalSolution N) v‖ ≤ C_Γ * ‖v‖ ^ (1 - (N : ℝ)) :=
    fun hv ↦ fundamentalSolution_grad_norm_le hN hv
  let h_fderiv_fund_eq : ∀ {z y : EuclideanSpace ℝ (Fin N)}, z ≠ y →
      fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) z =
        fderiv ℝ (fundamentalSolution N) (z - y) :=
    fun hzy ↦ fderiv_fundamentalSolution_sub_const hN hzy
  -- Part C: truncated fundamental solution potential on `B_near` and uniform derivative limit.
  have h_fund_fderiv : HasFDerivAt
      (fun z ↦ ∫ y in B_near, fundamentalSolution N (z - y) * g y)
      (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀) x₀ :=
    hasFDerivAt_near_fundamentalSolutionOp hN hr hr1 hMg_pos
      (hg_cont.mono hcb2_sub) (fun y hy ↦ hg_nn y (hcb2_sub hy)) hg_bdd
  -- Combine Parts A, B, C on `Metric.ball x₀ r`.
  have hg_near_cont : ContinuousOn g B_near :=
    hg_cont.mono (ball_subset_closedBall.trans hcb2_sub)
  have h_sum_fderiv : HasFDerivAt
      (fun z ↦ (∫ y in B_far, boundaryGreenKernel N Ω z y * g y) +
        (∫ y in B_near, fundamentalSolution N (z - y) * g y) -
        (∫ y in B_near, boundaryGreenCorrector N Ω y z * g y))
      ((∫ y in B_far, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) +
        (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀) -
        (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀)) x₀ :=
    (h_far_fderiv.add h_fund_fderiv).sub h_corr_fderiv
  have h_op_eq : dirichletGreenOp N Ω g =ᶠ[𝓝 x₀]
      fun z ↦ (∫ y in B_far, boundaryGreenKernel N Ω z y * g y) +
        (∫ y in B_near, fundamentalSolution N (z - y) * g y) -
        (∫ y in B_near, boundaryGreenCorrector N Ω y z * g y) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with z hz
    have hzΩ : z ∈ Ω :=
      hcb2_sub (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
    have h_split_Ω : (∫ y in Ω, boundaryGreenKernel N Ω z y * g y) =
        (∫ y in B_far, boundaryGreenKernel N Ω z y * g y) +
        ∫ y in B_near, boundaryGreenKernel N Ω z y * g y := by
      have hu := setIntegral_union h_disj hBnear_meas
        ((h_all_int z hz).mono_set sdiff_subset)
        ((h_all_int z hz).mono_set (ball_subset_closedBall.trans hcb2_sub))
      rwa [h_union] at hu
    rw [dirichletGreenOp_apply, h_split_Ω]
    have h_ae_z : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ z := by rw [ae_iff]; simp
    have h_corr_symm_z : ∀ {y : EuclideanSpace ℝ (Fin N)}, y ∈ B_near → y ≠ z →
        boundaryGreenCorrector N Ω y z = boundaryGreenCorrector N Ω z y := by
      intro y hyB hyz
      have hyΩ : y ∈ Ω := hcb2_sub (ball_subset_closedBall hyB)
      have h1 := boundaryGreenKernel_eq_sub hyΩ hzΩ hyz
      have h2 := boundaryGreenKernel_eq_sub hzΩ hyΩ (Ne.symm hyz)
      rw [boundaryGreenKernel_symm hΩ y z, fundamentalSolution_sub_comm y z] at h1
      linarith
    have h_near_split : (∫ y in B_near, boundaryGreenKernel N Ω z y * g y) =
        (∫ y in B_near, fundamentalSolution N (z - y) * g y) -
        (∫ y in B_near, boundaryGreenCorrector N Ω y z * g y) := by
      have h_near_pt : ∀ {y : EuclideanSpace ℝ (Fin N)}, y ∈ B_near → y ≠ z →
          boundaryGreenKernel N Ω z y * g y =
          fundamentalSolution N (z - y) * g y - boundaryGreenCorrector N Ω y z * g y := by
        intro y hyB hyz
        rw [h_corr_symm_z hyB hyz,
          boundaryGreenKernel_eq_sub hzΩ (hcb2_sub (ball_subset_closedBall hyB))
            (Ne.symm hyz)]; ring
      have h_int_corr : IntegrableOn (fun y ↦ boundaryGreenCorrector N Ω y z * g y)
          B_near volume := by
        refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M_fund * M_g)).mono' ?_ ?_
        · have h_ae : (fun y ↦ boundaryGreenCorrector N Ω y z) =ᵐ[volume.restrict B_near]
              fun y ↦ fundamentalSolution N (z - y) - boundaryGreenKernel N Ω z y := by
            rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
            filter_upwards [h_ae_z] with y hyz hyB
            rw [h_corr_symm_z hyB hyz,
              boundaryGreenKernel_eq_sub hzΩ (hcb2_sub (ball_subset_closedBall hyB))
                (Ne.symm hyz)]; ring
          exact (((((measurable_fundamentalSolution N).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable).sub
            ((integrableOn_boundaryGreenKernel_one hΩ hzΩ).mono_set
              (ball_subset_closedBall.trans hcb2_sub)).aestronglyMeasurable).congr h_ae.symm).mul
            (hg_near_cont.aestronglyMeasurable hBnear_meas)
        · filter_upwards [ae_restrict_mem hBnear_meas,
            ae_restrict_of_forall_mem hBnear_meas fun y hy ↦ hy] with y hyB _
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hg_nn y (hcb2_sub (ball_subset_closedBall hyB)))]
          exact mul_le_mul (h_corr_max hyB hzΩ) (hg_bdd y (ball_subset_closedBall hyB))
            (hg_nn y (hcb2_sub (ball_subset_closedBall hyB))) hM_fund_pos.le
      have h_int_fund : IntegrableOn (fun y ↦ fundamentalSolution N (z - y) * g y)
          B_near volume :=
        (((h_all_int z hz).mono_set
          (ball_subset_closedBall.trans hcb2_sub)).add h_int_corr).congr (by
            rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
            filter_upwards [h_ae_z] with y hyz hyB
            rw [Pi.add_apply, h_near_pt hyB hyz]; ring)
      rw [← integral_sub h_int_fund h_int_corr]
      refine setIntegral_congr_ae hBnear_meas ?_
      filter_upwards [h_ae_z] with y hyz hyB; exact h_near_pt hyB hyz
    linarith
  have h_deriv_sum :
      (∫ y in B_far, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) +
      (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀) -
      (∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀) =
      ∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ := by
    have h_ae_x0 : ∀ᵐ y : EuclideanSpace ℝ (Fin N), y ≠ x₀ := by rw [ae_iff]; simp
    have h_split_d :
        (∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) =
        (∫ y in B_far, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) +
        ∫ y in B_near, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀ := by
      have hu := setIntegral_union h_disj hBnear_meas
        (h_deriv_int.mono_set sdiff_subset)
        (h_deriv_int.mono_set (ball_subset_closedBall.trans hcb2_sub))
      rwa [h_union] at hu
    rw [h_split_d]
    have h_int_f1 : IntegrableOn
        (fun y ↦ (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀)
        B_near volume := by
      have h_meas : AEStronglyMeasurable
          (fun y ↦ (g y) • fderiv ℝ (fun w ↦ fundamentalSolution N (w - y)) x₀)
          (volume.restrict B_near) := by
        have h_cont : ContinuousOn
            (fun y ↦ fderiv ℝ (fundamentalSolution N) (x₀ - y)) (B_near \ {x₀}) :=
          ((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn_fderiv_of_isOpen
            isOpen_compl_singleton (by norm_num)).comp
            (continuous_const.sub continuous_id).continuousOn
            fun _ hy ↦ sub_ne_zero.mpr (Ne.symm hy.2)
        have h_ind_meas : AEStronglyMeasurable
            ((B_near \ {x₀}).indicator
              (fun y ↦ (g y) • fderiv ℝ (fundamentalSolution N) (x₀ - y)))
            (volume.restrict B_near) :=
          (aestronglyMeasurable_indicator_iff
            (hBnear_meas.diff (measurableSet_singleton x₀))).mpr
            (((hg_near_cont.mono sdiff_subset).smul h_cont).aestronglyMeasurable
              (hBnear_meas.diff (measurableSet_singleton x₀)))
        refine h_ind_meas.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
        filter_upwards [h_ae_x0] with y hyx hyB
        rw [Set.indicator_of_mem (show y ∈ B_near \ {x₀} from ⟨hyB, hyx⟩),
          h_fderiv_fund_eq (Ne.symm hyx)]
      have h_dom : IntegrableOn (fun y ↦ (M_g * C_Γ) * ‖x₀ - y‖ ^ (1 - (N : ℝ))) B_near volume :=
        (integrableOn_sub_norm_rpow_of_lt hN (α := 1 - (N : ℝ)) (R := 2 * r)
          (by linarith) (by positivity) fun y hy ↦ by
            rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hy).const_mul (M_g * C_Γ)
      refine h_dom.mono' h_meas ?_
      rw [ae_restrict_iff' hBnear_meas]; filter_upwards [h_ae_x0] with y hyx hyB
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn y (hcb2_sub (ball_subset_closedBall hyB))), mul_comm,
        h_fderiv_fund_eq (Ne.symm hyx)]
      calc ‖fderiv ℝ (fundamentalSolution N) (x₀ - y)‖ * g y
          ≤ (C_Γ * ‖x₀ - y‖ ^ (1 - (N : ℝ))) * M_g :=
            mul_le_mul (h_fund_grad_n (sub_ne_zero.mpr (Ne.symm hyx)))
              (hg_bdd y (ball_subset_closedBall hyB))
              (hg_nn y (hcb2_sub (ball_subset_closedBall hyB)))
              (mul_nonneg (div_pos zero_lt_one (TauCeti.roundSphereVolume_pos (N - 1))).le
                (Real.rpow_nonneg (norm_nonneg _) _))
        _ = M_g * C_Γ * ‖x₀ - y‖ ^ (1 - (N : ℝ)) := by ring
    have h_int_f2 : IntegrableOn
        (fun y ↦ (g y) • fderiv ℝ (fun w ↦ boundaryGreenCorrector N Ω y w) x₀)
        B_near volume :=
      (h_int_f1.sub (h_deriv_int.mono_set (ball_subset_closedBall.trans hcb2_sub))).congr (by
        rw [Filter.EventuallyEq, ae_restrict_iff' hBnear_meas]
        filter_upwards [h_ae_x0] with y hyx hyB
        rw [Pi.sub_apply, h_fderiv_fund_eq (Ne.symm hyx)]; exact (h_corr_fderiv_x0 hyB hyx).symm)
    rw [add_sub_assoc, ← integral_sub h_int_f1 h_int_f2]; congr 1
    refine setIntegral_congr_ae hBnear_meas ?_
    filter_upwards [h_ae_x0] with y hyx hyB
    rw [h_corr_fderiv_x0 hyB hyx, h_fderiv_fund_eq (Ne.symm hyx)]; abel
  have h_final_fderiv : HasFDerivAt (dirichletGreenOp N Ω g)
      (∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀) x₀ := by
    rw [← h_deriv_sum]; exact h_sum_fderiv.congr_of_eventuallyEq h_op_eq
  refine ⟨C₁, hC₁_pos, h_deriv_int, h_final_fderiv, ?_⟩
  rw [gradient, h_final_fderiv.fderiv, LinearIsometryEquiv.norm_map]
  calc ‖∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀‖
      ≤ ∫ y in Ω, ‖(g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x₀ - y‖ ^ ((N : ℝ) - β')) := by
        refine integral_mono_ae h_deriv_int.norm h_dom_x₀ ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_ae_ne x₀ hx₀] with y hyΩ hyx
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nn y hyΩ)]
        calc g y * ‖fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x₀‖
            ≤ g y * (C₁ * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')) :=
              mul_le_mul_of_nonneg_left ((h_grad hx₀ hyΩ (Ne.symm hyx)).2.2 hβ'0 hβ'1) (hg_nn y hyΩ)
          _ = C₁ * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x₀ - y‖ ^ ((N : ℝ) - β')) := by ring
    _ = C₁ * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x₀ - y‖ ^ ((N : ℝ) - β') := integral_const_mul _ _

end TauCeti.PDE
