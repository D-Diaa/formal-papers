module

public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceForm

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Truncated Jump Dirichlet Form and Local Ball-Averaging Nash Inequality

Defines the range-truncated and tail jump kernels and forms (`truncatedJumpKernel`,
`tailJumpKernel`, `truncatedJumpForm`, `tailJumpForm`) and establishes a uniform local
ball-averaging Nash inequality with dimension $\nu = 2d/\alpha$ and constant $C_{\mathrm{N}}$
independent of the truncation radius $\rho > 0$ for the shifted truncated jump Dirichlet form
$\frac{1}{2}\mathcal{E}^{(\rho)}(u, u) + (\min(1, \rho))^{-\alpha}\|u\|_{L^2}^2$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Nat

namespace ProbabilityTheory

/-! ### 1. Truncated and Tail Jump Forms and Ball-Averaging Nash Inequality -/

section TruncatedFormAndNash

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Jump kernel truncated to jumps of length $\|x - y\| \le \rho$. -/
noncomputable def truncatedJumpKernel (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x - y‖ ≤ ρ then stableLikeJumpKernel β α ψ κ x y else 0

/-- Tail jump kernel supported on jumps of length $\|x - y\| > \rho$. -/
noncomputable def tailJumpKernel (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ρ < ‖x - y‖ then stableLikeJumpKernel β α ψ κ x y else 0

/-- Truncated nonlocal bilinear form $\mathcal{E}^{(\rho)}(u, v)$ for jumps $\|x - y\| \le \rho$. -/
noncomputable def truncatedJumpForm (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (u q.1 - u q.2) * (v q.1 - v q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2
    ∂(volume.prod volume)

/-- Tail nonlocal bilinear form $\mathcal{E}_{>\rho}(u, v)$ for jumps $\|x - y\| > \rho$. -/
noncomputable def tailJumpForm (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (u q.1 - u q.2) * (v q.1 - v q.2) * tailJumpKernel β α ψ κ ρ q.1 q.2
    ∂(volume.prod volume)

lemma truncatedJumpKernel_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedJumpKernel β α ψ κ ρ x y =
      if ‖x - y‖ ≤ ρ then stableLikeJumpKernel β α ψ κ x y else 0 := rfl

lemma tailJumpKernel_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    tailJumpKernel β α ψ κ ρ x y =
      if ρ < ‖x - y‖ then stableLikeJumpKernel β α ψ κ x y else 0 := rfl

lemma truncatedJumpForm_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncatedJumpForm β α ψ κ ρ u v =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u q.1 - u q.2) * (v q.1 - v q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2
        ∂(volume.prod volume) := rfl

lemma tailJumpForm_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    tailJumpForm β α ψ κ ρ u v =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u q.1 - u q.2) * (v q.1 - v q.2) * tailJumpKernel β α ψ κ ρ q.1 q.2
        ∂(volume.prod volume) := rfl

@[simp] lemma truncatedJumpKernel_add_tailJumpKernel (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedJumpKernel β α ψ κ ρ x y + tailJumpKernel β α ψ κ ρ x y =
      stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [truncatedJumpKernel, tailJumpKernel]
  split_ifs with h1 h2
  · linarith
  · ring
  · ring
  · linarith

lemma truncatedJumpKernel_symm (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedJumpKernel β α ψ κ ρ x y = truncatedJumpKernel β α ψ κ ρ y x := by
  dsimp only [truncatedJumpKernel]
  rw [norm_sub_rev, stableLikeJumpKernel_symm hκ.symm]

lemma tailJumpKernel_symm (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    tailJumpKernel β α ψ κ ρ x y = tailJumpKernel β α ψ κ ρ y x := by
  dsimp only [tailJumpKernel]
  rw [norm_sub_rev, stableLikeJumpKernel_symm hκ.symm]

lemma truncatedJumpKernel_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncatedJumpKernel β α ψ κ ρ x y := by
  dsimp only [truncatedJumpKernel]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hψ hκ x y
  · exact le_rfl

lemma tailJumpKernel_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tailJumpKernel β α ψ κ ρ x y := by
  dsimp only [tailJumpKernel]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hψ hκ x y
  · exact le_rfl

lemma truncatedJumpKernel_le_full (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedJumpKernel β α ψ κ ρ x y ≤ stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [truncatedJumpKernel]
  split_ifs
  · exact le_rfl
  · exact stableLikeJumpKernel_nonneg hψ hκ x y

lemma tailJumpKernel_le_full (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    tailJumpKernel β α ψ κ ρ x y ≤ stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [tailJumpKernel]
  split_ifs
  · exact le_rfl
  · exact stableLikeJumpKernel_nonneg hψ hκ x y

lemma measurable_truncatedJumpKernel (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) :
    Measurable (Function.uncurry (truncatedJumpKernel β α ψ κ ρ)) := by
  have hmeas_set : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖q.1 - q.2‖ ≤ ρ} :=
    isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const |>.measurableSet
  exact Measurable.ite hmeas_set (measurable_uncurry_stableLikeJumpKernel hψ hκ) measurable_const

lemma measurable_tailJumpKernel (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) :
    Measurable (Function.uncurry (tailJumpKernel β α ψ κ ρ)) := by
  have hmeas_set : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ρ < ‖q.1 - q.2‖} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm |>.measurableSet
  exact Measurable.ite hmeas_set (measurable_uncurry_stableLikeJumpKernel hψ hκ) measurable_const

lemma truncatedJumpForm_self_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ truncatedJumpForm β α ψ κ ρ u u := by
  dsimp only [truncatedJumpForm]
  exact integral_nonneg fun q ↦
    mul_nonneg (mul_self_nonneg _) (truncatedJumpKernel_nonneg hψ hκ ρ q.1 q.2)

lemma truncatedJumpForm_add_tailJumpForm (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    truncatedJumpForm β α ψ κ ρ u v + tailJumpForm β α ψ κ ρ u v =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v := by
  have hfull_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    have h1 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hu hv
    simpa [univ_prod_univ, integrableOn_univ] using h1
  have hmeas_uv : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2)) :=
    ((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).mul
      ((hv.1.comp measurable_fst).sub (hv.1.comp measurable_snd))
  have htr_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)
      (volume.prod volume) := by
    refine hfull_int.norm.mono'
      (hmeas_uv.mul (measurable_truncatedJumpKernel hψ hκ ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    simp_rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (truncatedJumpKernel_nonneg hψ hκ ρ q.1 q.2),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)]
    exact mul_le_mul_of_nonneg_left (truncatedJumpKernel_le_full hψ hκ ρ q.1 q.2)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have htl_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * tailJumpKernel β α ψ κ ρ q.1 q.2)
      (volume.prod volume) := by
    refine hfull_int.norm.mono'
      (hmeas_uv.mul (measurable_tailJumpKernel hψ hκ ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    simp_rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (tailJumpKernel_nonneg hψ hκ ρ q.1 q.2),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)]
    exact mul_le_mul_of_nonneg_left (tailJumpKernel_le_full hψ hκ ρ q.1 q.2)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [truncatedJumpForm, tailJumpForm, ← integral_add htr_int htl_int,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hv, univ_prod_univ,
    Measure.restrict_univ]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  rw [← mul_add, truncatedJumpKernel_add_tailJumpKernel]

lemma truncatedJumpForm_self_le_full (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    truncatedJumpForm β α ψ κ ρ u u ≤ nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  rw [← truncatedJumpForm_add_tailJumpForm hψ hκ ρ hu hu]
  have htl_nn : 0 ≤ tailJumpForm β α ψ κ ρ u u :=
    integral_nonneg fun q ↦ mul_nonneg (mul_self_nonneg _) (tailJumpKernel_nonneg hψ hκ ρ q.1 q.2)
  linarith

/-- Volume scaling of open Euclidean balls:
`volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball 0 1)` for `r > 0`. -/
lemma measureReal_ball_eq_pow_mul_unit (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  cases d with
  | zero => omega
  | succ n =>
    have h1 := Measure.addHaar_ball
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) x hr.le
    rw [finrank_euclideanSpace_fin] at h1
    rw [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rfl

/-- Strict positivity of the unit ball measure in `EuclideanSpace ℝ (Fin d)`. -/
private lemma measureReal_unitBall_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    (measure_ball_lt_top.ne)

/-- Ball average `u_r(x) = |B(0, r)|⁻¹ ∫_{B(x, r)} u(y) dy`. -/
private noncomputable def ballAvg (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ * ∫ y in Metric.ball x r, u y

/-- Uniform $L^2$ control of `ballAvg r u` by $r^{-d} \|u\|_{L^1}^2$. -/
private lemma integral_sq_ballAvg_le (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_int : Integrable u volume) :
    Integrable (fun x ↦ ballAvg r u x ^ 2) volume ∧
      ∫ x, ballAvg r u x ^ 2 ≤
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * r ^ (-(d : ℝ)) *
          (∫ x, |u x|) ^ 2 := by
  set V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hV_eq : V = r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_ball_eq_pow_mul_unit hd 0 hr
  have hV_pos : 0 < V := by
    rw [hV_eq]; exact mul_pos (pow_pos hr d) measureReal_unitBall_pos
  have hI1_nn : 0 ≤ ∫ x, |u x| := integral_nonneg fun _ ↦ abs_nonneg _
  -- Rewrite `ballAvg r u x` as `V⁻¹ * ∫ h in B(0, r), u (x + h)`.
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
      ballAvg r u x = V⁻¹ * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, u (x + h) := by
    intro x
    dsimp only [ballAvg, V]
    congr 1
    have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' Metric.ball x r =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      ext h; simp [Metric.mem_ball, dist_eq_norm]
    have hmp : MeasurePreserving (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) volume volume :=
      measurePreserving_add_left volume x
    rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x) u (Metric.ball x r)]
  -- Measurability of `ballAvg r u`.
  have hmeas_pair : Measurable (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
      u (x + h)) := hu_meas.comp (measurable_fst.add measurable_snd)
  have hmeas_avg : Measurable (ballAvg r u) := by
    have heq : ballAvg r u = fun x ↦ V⁻¹ * ∫ h in Metric.ball 0 r, u (x + h) := funext hshift
    rw [heq]
    exact measurable_const.mul hmeas_pair.stronglyMeasurable.integral_prod_right.measurable
  -- Pointwise sup bound `|ballAvg r u x| ≤ V⁻¹ * ∫ |u|`.
  have hsup : ∀ x : EuclideanSpace ℝ (Fin d), |ballAvg r u x| ≤ V⁻¹ * ∫ y, |u y| := fun x ↦ by
    dsimp only [ballAvg, V]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
    calc |∫ y in Metric.ball x r, u y|
        ≤ ∫ y in Metric.ball x r, |u y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := u)
      _ ≤ ∫ y, |u y| := setIntegral_le_integral hu_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  -- Joint integrability of `(x, h) ↦ |u (x + h)|` on `ℝ^d × B(0, r)` for Tonelli `L¹` bound.
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |u (q.1 + q.2)|) (volume.prod (volume.restrict (Metric.ball 0 r))) := by
    rw [integrable_prod_iff' (f := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |u (q.1 + q.2)|) (continuous_abs.measurable.comp hmeas_pair).aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun h ↦ ?_
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + h) volume volume :=
        measurePreserving_add_right volume h
      exact hmp.integrable_comp_emb (measurableEmbedding_addRight h) |>.mpr hu_int.abs
    · have hconst : (fun h : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖|u (x + h)|‖) =
          fun _ ↦ ∫ x, |u x| := by
        ext h
        simp_rw [Real.norm_eq_abs, abs_abs]
        exact integral_add_right_eq_self (fun x ↦ |u x|) h
      rw [hconst]
      exact integrableOn_const measure_ball_lt_top.ne
  have habs_int : Integrable (fun x ↦ |ballAvg r u x|) volume := by
    have hdom : Integrable (fun x ↦ V⁻¹ * ∫ h in Metric.ball 0 r, |u (x + h)|) volume :=
      hprod_int.integral_prod_left.const_mul V⁻¹
    refine hdom.mono' (continuous_abs.measurable.comp hmeas_avg).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, hshift x, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := fun h : EuclideanSpace ℝ (Fin d) ↦ u (x + h))
  have hl1_le : ∫ x, |ballAvg r u x| ≤ ∫ x, |u x| := by
    have hdom : Integrable (fun x ↦ V⁻¹ * ∫ h in Metric.ball 0 r, |u (x + h)|) volume :=
      hprod_int.integral_prod_left.const_mul V⁻¹
    calc ∫ x, |ballAvg r u x|
        ≤ ∫ x, V⁻¹ * ∫ h in Metric.ball 0 r, |u (x + h)| := by
          refine integral_mono habs_int hdom fun x ↦ ?_
          rw [hshift x, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun h : EuclideanSpace ℝ (Fin d) ↦ u (x + h))
      _ = V⁻¹ * ∫ x, ∫ h in Metric.ball 0 r, |u (x + h)| := integral_const_mul _ _
      _ = V⁻¹ * ∫ h in Metric.ball 0 r, ∫ x, |u (x + h)| := by
          rw [integral_integral_swap hprod_int]
      _ = V⁻¹ * ∫ _h : EuclideanSpace ℝ (Fin d) in Metric.ball 0 r, ∫ x, |u x| := by
          congr 1; refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
          exact integral_add_right_eq_self (fun x ↦ |u x|) h
      _ = V⁻¹ * (V * ∫ x, |u x|) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = ∫ x, |u x| := by field_simp [hV_pos.ne']
  have hsq_int : Integrable (fun x ↦ ballAvg r u x ^ 2) volume := by
    refine (habs_int.const_mul (V⁻¹ * ∫ y, |u y|)).mono'
      (hmeas_avg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hsup x) (abs_nonneg _)
  refine ⟨hsq_int, ?_⟩
  have hbound_sq : ∫ x, ballAvg r u x ^ 2 ≤ V⁻¹ * (∫ x, |u x|) ^ 2 := by
    calc ∫ x, ballAvg r u x ^ 2
        ≤ ∫ x, (V⁻¹ * ∫ y, |u y|) * |ballAvg r u x| := by
          refine integral_mono hsq_int (habs_int.const_mul _) fun x ↦ ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hsup x) (abs_nonneg _)
      _ = (V⁻¹ * ∫ y, |u y|) * ∫ x, |ballAvg r u x| := integral_const_mul _ _
      _ ≤ (V⁻¹ * ∫ y, |u y|) * ∫ x, |u x| :=
          mul_le_mul_of_nonneg_left hl1_le (mul_nonneg (inv_nonneg.mpr hV_pos.le) hI1_nn)
      _ = V⁻¹ * (∫ x, |u x|) ^ 2 := by ring
  refine hbound_sq.trans_eq ?_
  rw [hV_eq, mul_inv, Real.rpow_neg hr.le, Real.rpow_natCast]
  ring

/-- Local $L^2$ difference control `∫ (u - ballAvg r u)² ≤ (L₃ / ω_d) r^α ℰ^{(ρ)}(u, u)`
for `0 < r ≤ min 1 ρ`. -/
private lemma integral_sq_sub_ballAvg_le {L₃ L₄ ρ_κ : ℝ} (hd : 1 ≤ d)
    (hα_pos : 0 < α) (hψ : HasTemperingProfile β ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_κ κ)
    {ρ r : ℝ} (hr_pos : 0 < r) (hr_le1 : r ≤ 1) (hr_leρ : r ≤ ρ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu2 : MemLp u 2 volume) (hu_int : Integrable u volume) :
    ∫ x, (u x - ballAvg r u x) ^ 2 ≤
      (L₃ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * r ^ α *
        truncatedJumpForm β α ψ κ ρ u u := by
  set V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV_eq : V = r ^ d * ω := measureReal_ball_eq_pow_mul_unit hd 0 hr_pos
  have hω_pos : 0 < ω := measureReal_unitBall_pos
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos (pow_pos hr_pos d) hω_pos
  have hfull_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hu.2
  have htr_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * truncatedJumpKernel β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    refine hfull_int.mono'
      ((((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).pow_const 2).mul
        (measurable_truncatedJumpKernel hψ hκ.hasEllipticHolderJumpCoeff ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (truncatedJumpKernel_nonneg hψ hκ.hasEllipticHolderJumpCoeff ρ q.1 q.2))]
    exact mul_le_mul_of_nonneg_left
      (truncatedJumpKernel_le_full hψ hκ.hasEllipticHolderJumpCoeff ρ q.1 q.2) (sq_nonneg _)
  -- Lower bound `L₃⁻¹ * r ^ (-d - α) ≤ truncatedJumpKernel ρ x y` for `y ∈ B(x, r) \ {x}`.
  have hker_lb : ∀ x y : EuclideanSpace ℝ (Fin d), y ∈ Metric.ball x r → x ≠ y →
      L₃⁻¹ * r ^ (-(d : ℝ) - α) ≤ truncatedJumpKernel β α ψ κ ρ x y := by
    intro x y hy hne
    have hd_lt : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd_le1 : ‖x - y‖ ≤ 1 := hd_lt.le.trans hr_le1
    have hd_leρ : ‖x - y‖ ≤ ρ := hd_lt.le.trans hr_leρ
    dsimp only [truncatedJumpKernel]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd_leρ h]
    rw [stableLikeJumpKernel_apply]
    have hrad : stableLikeRadialProfile β d α ψ ‖x - y‖ = ‖x - y‖ ^ (-(d : ℝ) - α) := by
      by_cases htop : β = ⊤
      · subst htop
        exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hd_pos, hd_le1⟩
      · rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hd_pos,
          hψ.eq_one_of_mem_Ioc ⟨hd_pos, hd_le1⟩, inv_one, mul_one]
    rw [hrad]
    have hrpow : r ^ (-(d : ℝ) - α) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) :=
      Real.rpow_le_rpow_of_nonpos hd_pos hd_lt.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact mul_le_mul (hκ.lower_le x y) hrpow (Real.rpow_nonneg hr_pos.le _) (hκ.nonneg x y)
  -- For a.e. `x`, `y ↦ (u x - u y)² * truncatedJumpKernel ρ x y` is integrable on `ℝ^d`.
  have htr_fib := htr_int.prod_right_ae
  -- Pointwise bound `(u x - ballAvg r u x)² ≤ (L₃ / ω) r^α ∫ (u x - u y)² J_ρ(x, y)` a.e.
  have hpt_ae : ∀ᵐ x ∂volume, (u x - ballAvg r u x) ^ 2 ≤
      (L₃ / ω) * r ^ α * ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y := by
    filter_upwards [htr_fib] with x hx_int
    have hB_eq : volume.real (Metric.ball x r) = V := by
      rw [measureReal_ball_eq_pow_mul_unit hd x hr_pos, hV_eq]
    have hdiff_eq : u x - ballAvg r u x = V⁻¹ * ∫ y in Metric.ball x r, (u x - u y) := by
      have h1 : ∫ _y in Metric.ball x r, u x = V * u x := by
        rw [setIntegral_const, hB_eq, smul_eq_mul]
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hu_int.integrableOn, h1]
      change u x - V⁻¹ * ∫ y in Metric.ball x r, u y =
        V⁻¹ * (V * u x - ∫ y in Metric.ball x r, u y)
      field_simp [hV_pos.ne']
    -- Check `y ↦ (u x - u y)²` is integrable on `B(x, r)` by dominating with `J_ρ`.
    have hcoeff_pos : 0 < L₃ * r ^ ((d : ℝ) + α) :=
      mul_pos hκ.L₃_pos (Real.rpow_pos_of_pos hr_pos _)
    have hsq_dom : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
        (u x - u y) ^ 2 ≤
          L₃ * r ^ ((d : ℝ) + α) * ((u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y) := by
      have hne_ae : ∀ᵐ y ∂volume, y ≠ x := by
        cases d with
        | zero => omega
        | succ n =>
          rw [ae_iff]
          simp
      filter_upwards [ae_restrict_of_ae hne_ae, ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with y hy_ne hy_B
      have hlb := hker_lb x y hy_B hy_ne.symm
      have hcancel : L₃ * r ^ ((d : ℝ) + α) * (L₃⁻¹ * r ^ (-(d : ℝ) - α)) = 1 := by
        have hr1 : r ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) = 1 := by
          rw [← Real.rpow_add hr_pos, show ((d : ℝ) + α) + (-(d : ℝ) - α) = 0 by ring,
            Real.rpow_zero]
        calc L₃ * r ^ ((d : ℝ) + α) * (L₃⁻¹ * r ^ (-(d : ℝ) - α))
            = (L₃ * L₃⁻¹) * (r ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hκ.L₃_pos.ne', hr1, mul_one]
      calc (u x - u y) ^ 2
          = (u x - u y) ^ 2 * (L₃ * r ^ ((d : ℝ) + α) * (L₃⁻¹ * r ^ (-(d : ℝ) - α))) := by
            rw [hcancel, mul_one]
        _ = L₃ * r ^ ((d : ℝ) + α) * ((u x - u y) ^ 2 * (L₃⁻¹ * r ^ (-(d : ℝ) - α))) := by ring
        _ ≤ L₃ * r ^ ((d : ℝ) + α) * ((u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb (sq_nonneg _)) hcoeff_pos.le
    have hsq_int_B : IntegrableOn (fun y ↦ (u x - u y) ^ 2) (Metric.ball x r) volume := by
      refine (hx_int.integrableOn.const_mul (L₃ * r ^ ((d : ℝ) + α))).mono'
        (((measurable_const.sub hu.1).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards [hsq_dom] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy
    have hmem2 : MemLp (fun y ↦ u x - u y) 2 (volume.restrict (Metric.ball x r)) :=
      (memLp_two_iff_integrable_sq (measurable_const.sub hu.1).aestronglyMeasurable).mpr hsq_int_B
    have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hmem2
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, hB_eq] at hcs
    have hsub_sq : (u x - ballAvg r u x) ^ 2 ≤ V⁻¹ * ∫ y in Metric.ball x r, (u x - u y) ^ 2 := by
      rw [hdiff_eq, mul_pow]
      calc (V⁻¹) ^ 2 * (∫ y in Metric.ball x r, (u x - u y)) ^ 2
          ≤ (V⁻¹) ^ 2 * (V * ∫ y in Metric.ball x r, (u x - u y) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = V⁻¹ * ∫ y in Metric.ball x r, (u x - u y) ^ 2 := by field_simp [hV_pos.ne']
    have hint_mono : ∫ y in Metric.ball x r, (u x - u y) ^ 2 ≤
        L₃ * r ^ ((d : ℝ) + α) * ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y := by
      calc ∫ y in Metric.ball x r, (u x - u y) ^ 2
          ≤ ∫ y in Metric.ball x r,
              L₃ * r ^ ((d : ℝ) + α) * ((u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y) :=
            integral_mono_ae hsq_int_B (hx_int.integrableOn.const_mul _) hsq_dom
        _ = L₃ * r ^ ((d : ℝ) + α) *
              ∫ y in Metric.ball x r, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y :=
            integral_const_mul _ _
        _ ≤ L₃ * r ^ ((d : ℝ) + α) *
              ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y := by
            refine mul_le_mul_of_nonneg_left ?_ hcoeff_pos.le
            exact setIntegral_le_integral hx_int
              (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _)
                (truncatedJumpKernel_nonneg hψ hκ.hasEllipticHolderJumpCoeff ρ x y))
    calc (u x - ballAvg r u x) ^ 2
        ≤ V⁻¹ * (L₃ * r ^ ((d : ℝ) + α) *
            ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y) :=
          hsub_sq.trans (mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hV_pos.le))
      _ = (L₃ / ω) * r ^ α * ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y := by
          rw [hV_eq, Real.rpow_add hr_pos, Real.rpow_natCast]
          have hrd : r ^ d ≠ 0 := (pow_pos hr_pos d).ne'
          field_simp [hω_pos.ne', hrd]
  -- Integrate the a.e. bound over `x`.
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mp hu2
  have havg2_int := (integral_sq_ballAvg_le hd hr_pos hu.1 hu_int).1
  have hsub2_int : Integrable (fun x ↦ (u x - ballAvg r u x) ^ 2) volume := by
    have hdom : Integrable (fun x ↦ 2 * u x ^ 2 + 2 * ballAvg r u x ^ 2) volume :=
      (hu2_int.const_mul 2).add (havg2_int.const_mul 2)
    have hmeas_avg : Measurable (ballAvg r u) := by
      have hshift : ballAvg r u = fun x ↦
          V⁻¹ * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, u (x + h) := by
        ext x; dsimp only [ballAvg, V]; congr 1
        have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' Metric.ball x r =
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          ext h; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hpre, (measurePreserving_add_left volume x).setIntegral_preimage_emb
          (measurableEmbedding_addLeft x) u (Metric.ball x r)]
      rw [hshift]
      have hm : Measurable
          (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦ u (x + h)) :=
        hu.1.comp (measurable_fst.add measurable_snd)
      exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right.measurable
    refine hdom.mono' ((hu.1.sub hmeas_avg).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u x + ballAvg r u x)]
  have hrhs_int : Integrable (fun x ↦ (L₃ / ω) * r ^ α *
      ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y) volume :=
    htr_int.integral_prod_left.const_mul _
  calc ∫ x, (u x - ballAvg r u x) ^ 2
      ≤ ∫ x, (L₃ / ω) * r ^ α * ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y :=
        integral_mono_ae hsub2_int hrhs_int hpt_ae
    _ = (L₃ / ω) * r ^ α * ∫ x, ∫ y, (u x - u y) ^ 2 * truncatedJumpKernel β α ψ κ ρ x y :=
        integral_const_mul _ _
    _ = (L₃ / ω) * r ^ α * truncatedJumpForm β α ψ κ ρ u u := by
        rw [truncatedJumpForm, ← integral_prod _ htr_int]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only; rw [sq]

/-- Elementary optimization: if $I_2 \le A r^\alpha + B r^{-d}$ for every $r > 0$ with
$I_2, A, B \ge 0$, $d \ge 1$, $\alpha > 0$, then
$I_2^{1 + \alpha/d} \le 2^{1 + \alpha/d} A B^{\alpha / d}$. -/
private lemma rpow_le_of_forall_radius {d : ℕ} (hd : 1 ≤ d) {α I₂ A B : ℝ}
    (hα : 0 < α) (hI₂ : 0 ≤ I₂) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ r > 0, I₂ ≤ A * r ^ α + B * r ^ (-(d : ℝ))) :
    I₂ ^ (1 + α / (d : ℝ)) ≤ (2 : ℝ) ^ (1 + α / (d : ℝ)) * A * B ^ (α / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases eq_or_lt_of_le hI₂ with rfl | hI₂_pos
  · rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (by positivity) hA) (Real.rpow_nonneg hB _)
  · have hA_pos : 0 < A := by
      by_contra hA0
      have hAeq : A = 0 := le_antisymm (not_lt.mp hA0) hA
      have hlim : Tendsto (fun r : ℝ ↦ B * r ^ (-(d : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop hd_pos).const_mul B
      have hle0 : I₂ ≤ 0 := ge_of_tendsto hlim (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ by
        have := h r hr; rwa [hAeq, zero_mul, zero_add] at this)
      linarith
    have hB_pos : 0 < B := by
      by_contra hB0
      have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB
      have hlim : Tendsto (fun r : ℝ ↦ A * r ^ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ r ^ α) (nhdsWithin 0 (Ioi 0)) (nhds ((0 : ℝ) ^ α)) :=
          ((Real.continuous_rpow_const hα.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa [Real.zero_rpow hα.ne'] using h0.const_mul A
      have hle0 : I₂ ≤ 0 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr ↦ by
        have := h r hr; rwa [hBeq, zero_mul, add_zero] at this)
      linarith
    set r : ℝ := (B / A) ^ (1 / ((d : ℝ) + α))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
    have hda_pos : 0 < (d : ℝ) + α := by positivity
    have hterm1 : A * r ^ α = A ^ ((d : ℝ) / ((d : ℝ) + α)) * B ^ (α / ((d : ℝ) + α)) := by
      dsimp only [r]
      rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le,
        show 1 / ((d : ℝ) + α) * α = α / ((d : ℝ) + α) by ring,
        Real.div_rpow hB_pos.le hA_pos.le,
        show A * (B ^ (α / ((d : ℝ) + α)) / A ^ (α / ((d : ℝ) + α))) =
          (A * A ^ (-(α / ((d : ℝ) + α)))) * B ^ (α / ((d : ℝ) + α)) by
            rw [Real.rpow_neg hA_pos.le]; ring]
      congr 1
      nth_rw 1 [← Real.rpow_one A]
      rw [← Real.rpow_add hA_pos]
      congr 1; field_simp [hda_pos.ne']; ring
    have hterm2 : B * r ^ (-(d : ℝ)) = A ^ ((d : ℝ) / ((d : ℝ) + α)) * B ^ (α / ((d : ℝ) + α)) := by
      dsimp only [r]
      rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le,
        show 1 / ((d : ℝ) + α) * -(d : ℝ) = -((d : ℝ) / ((d : ℝ) + α)) by ring,
        Real.rpow_neg (div_pos hB_pos hA_pos).le, Real.div_rpow hB_pos.le hA_pos.le, inv_div,
        show B * (A ^ ((d : ℝ) / ((d : ℝ) + α)) / B ^ ((d : ℝ) / ((d : ℝ) + α))) =
          A ^ ((d : ℝ) / ((d : ℝ) + α)) * (B * B ^ (-((d : ℝ) / ((d : ℝ) + α)))) by
            rw [Real.rpow_neg hB_pos.le]; ring]
      congr 1
      nth_rw 1 [← Real.rpow_one B]
      rw [← Real.rpow_add hB_pos]
      congr 1; field_simp [hda_pos.ne']; ring
    have hI2_le : I₂ ≤ 2 * (A ^ ((d : ℝ) / ((d : ℝ) + α)) * B ^ (α / ((d : ℝ) + α))) := by
      have hr_est := h r hr_pos
      rw [hterm1, hterm2] at hr_est
      linarith
    have hexp_pos : 0 < 1 + α / (d : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow hI₂ hI2_le hexp_pos.le
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le]
    have heA : (d : ℝ) / ((d : ℝ) + α) * (1 + α / (d : ℝ)) = 1 := by
      field_simp [hd_pos.ne', hda_pos.ne']
    have heB : α / ((d : ℝ) + α) * (1 + α / (d : ℝ)) = α / (d : ℝ) := by
      field_simp [hd_pos.ne', hda_pos.ne']
    rw [heA, heB, Real.rpow_one, mul_assoc]

/-- **Uniform Local Ball-Averaging Nash Inequality for Truncated Jump Forms**:
There exists $C_{\mathrm{N}} > 0$ depending only on $(d, \alpha, \kappa)$ (independent of the
truncation radius $\rho > 0$) such that for every $\rho > 0$ and every
$u \in \mathcal{F}(\mathbb{R}^d) \cap L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$,
$$\Bigl(\int u^2\Bigr)^{1 + \alpha/d} \le C_{\mathrm{N}}\Bigl(\frac{1}{2}\mathcal{E}^{(\rho)}(u, u)
+ (\min(1, \rho))^{-\alpha}\int u^2\Bigr)\Bigl(\int |u|\Bigr)^{2\alpha/d}.$$ -/
theorem exists_nashConst_truncatedJumpForm (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_N > 0, ∀ {ρ : ℝ}, 0 < ρ →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        MemLp u 2 volume → Integrable u volume →
        (∫ x, u x ^ 2) ^ (1 + α / (d : ℝ)) ≤
          C_N * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u +
              (min 1 ρ) ^ (-α) * ∫ x, u x ^ 2) *
            (∫ x, |u x|) ^ (2 * α / (d : ℝ)) := by
  have hd : 1 ≤ d := hadm.one_le_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := hadm.alpha_pos
  have hψ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := measureReal_unitBall_pos
  set C₁ : ℝ := max (4 * L₃ / ω) 1
  set C₂ : ℝ := 2 / ω
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂_pos : 0 < C₂ := div_pos two_pos hω_pos
  refine ⟨(2 : ℝ) ^ (1 + α / (d : ℝ)) * C₁ * C₂ ^ (α / (d : ℝ)), by positivity, ?_⟩
  intro ρ hρ u hu hu2 hu_int
  set ρ₀ : ℝ := min 1 ρ
  have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one hρ
  set I₂ : ℝ := ∫ x, u x ^ 2
  set I₁ : ℝ := ∫ x, |u x|
  set E_s : ℝ := (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u + ρ₀ ^ (-α) * I₂
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have htr_nn : 0 ≤ truncatedJumpForm β α ψ κ ρ u u :=
    truncatedJumpForm_self_nonneg hψ hκ.hasEllipticHolderJumpCoeff ρ u
  have hEs_nn : 0 ≤ E_s := add_nonneg (by positivity) (mul_nonneg (by positivity) hI₂_nn)
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mp hu2
  have hrad : ∀ r > 0, I₂ ≤ (C₁ * E_s) * r ^ α + (C₂ * I₁ ^ 2) * r ^ (-(d : ℝ)) := by
    intro r hr
    by_cases hle : r ≤ ρ₀
    · have hr_le1 : r ≤ 1 := hle.trans (min_le_left _ _)
      have hr_leρ : r ≤ ρ := hle.trans (min_le_right _ _)
      have havg := integral_sq_ballAvg_le hd hr hu.1 hu_int
      have hdiff := integral_sq_sub_ballAvg_le hd hα_pos hψ hκ hr hr_le1 hr_leρ hu hu2 hu_int
      have hsub2_int : Integrable (fun x ↦ (u x - ballAvg r u x) ^ 2) volume := by
        have hdom : Integrable (fun x ↦ 2 * u x ^ 2 + 2 * ballAvg r u x ^ 2) volume :=
          (hu2_int.const_mul 2).add (havg.1.const_mul 2)
        have hmeas_avg : Measurable (ballAvg r u) := by
          have hV_eq : ∀ x, ballAvg r u x =
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
                ∫ h in Metric.ball 0 r, u (x + h) := fun x ↦ by
            dsimp only [ballAvg]; congr 1
            have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' Metric.ball x r =
                Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
              ext h; simp [Metric.mem_ball, dist_eq_norm]
            rw [← hpre, (measurePreserving_add_left volume x).setIntegral_preimage_emb
              (measurableEmbedding_addLeft x) u (Metric.ball x r)]
          rw [show ballAvg r u = fun x ↦
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
                ∫ h in Metric.ball 0 r, u (x + h) from funext hV_eq]
          have hm : Measurable
              (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦ u (x + h)) :=
            hu.1.comp (measurable_fst.add measurable_snd)
          exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right.measurable
        refine hdom.mono' ((hu.1.sub hmeas_avg).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (u x + ballAvg r u x)]
      have htri : I₂ ≤
          (2 * ∫ x, (u x - ballAvg r u x) ^ 2) + (2 * ∫ x, ballAvg r u x ^ 2) := by
        have h1 : I₂ ≤ ∫ x, (2 * (u x - ballAvg r u x) ^ 2 + 2 * ballAvg r u x ^ 2) :=
          integral_mono hu2_int ((hsub2_int.const_mul 2).add (havg.1.const_mul 2)) fun x ↦ by
            nlinarith [sq_nonneg (u x - 2 * ballAvg r u x)]
        rwa [integral_add (hsub2_int.const_mul 2) (havg.1.const_mul 2),
          integral_const_mul, integral_const_mul] at h1
      have hpart1 : 2 * ∫ x, (u x - ballAvg r u x) ^ 2 ≤ (C₁ * E_s) * r ^ α := by
        have h1 : 2 * ((L₃ / ω) * r ^ α * truncatedJumpForm β α ψ κ ρ u u) =
            (4 * L₃ / ω) * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u) * r ^ α := by ring
        have h2 : (4 * L₃ / ω) * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u) ≤ C₁ * E_s := by
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC₁_pos.le
          dsimp only [E_s]
          linarith [mul_nonneg (Real.rpow_nonneg hρ₀_pos.le (-α)) hI₂_nn]
        calc 2 * ∫ x, (u x - ballAvg r u x) ^ 2
            ≤ 2 * ((L₃ / ω) * r ^ α * truncatedJumpForm β α ψ κ ρ u u) :=
              mul_le_mul_of_nonneg_left hdiff zero_le_two
          _ = (4 * L₃ / ω) * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u) * r ^ α := h1
          _ ≤ (C₁ * E_s) * r ^ α :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr.le _)
      have hpart2 : 2 * ∫ x, ballAvg r u x ^ 2 ≤ (C₂ * I₁ ^ 2) * r ^ (-(d : ℝ)) := by
        calc 2 * ∫ x, ballAvg r u x ^ 2
            ≤ 2 * (ω⁻¹ * r ^ (-(d : ℝ)) * I₁ ^ 2) :=
              mul_le_mul_of_nonneg_left havg.2 zero_le_two
          _ = (C₂ * I₁ ^ 2) * r ^ (-(d : ℝ)) := by dsimp only [C₂]; ring
      linarith
    · push Not at hle
      have hrpow : ρ₀ ^ α ≤ r ^ α := Real.rpow_le_rpow hρ₀_pos.le hle.le hα_pos.le
      have hcancel : ρ₀ ^ (-α) * ρ₀ ^ α = 1 := by
        rw [← Real.rpow_add hρ₀_pos, neg_add_cancel, Real.rpow_zero]
      have h1 : I₂ ≤ E_s * r ^ α := by
        calc I₂ = (ρ₀ ^ (-α) * I₂) * ρ₀ ^ α := by rw [mul_comm, ← mul_assoc, mul_comm (ρ₀ ^ α),
              hcancel, one_mul]
          _ ≤ E_s * ρ₀ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp only [E_s]; linarith) (Real.rpow_nonneg hρ₀_pos.le _)
          _ ≤ E_s * r ^ α := mul_le_mul_of_nonneg_left hrpow hEs_nn
      have h2 : E_s * r ^ α ≤ (C₁ * E_s) * r ^ α :=
        mul_le_mul_of_nonneg_right
          ((one_mul E_s).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hEs_nn))
          (Real.rpow_nonneg hr.le _)
      have h3 : 0 ≤ (C₂ * I₁ ^ 2) * r ^ (-(d : ℝ)) := by positivity
      linarith
  have hopt := rpow_le_of_forall_radius hd hα_pos hI₂_nn (mul_nonneg hC₁_pos.le hEs_nn)
    (mul_nonneg hC₂_pos.le (sq_nonneg I₁)) hrad
  refine hopt.trans_eq ?_
  rw [Real.mul_rpow hC₂_pos.le (sq_nonneg I₁), ← Real.rpow_natCast I₁ 2,
    ← Real.rpow_mul hI₁_nn, show (2 : ℕ) * (α / (d : ℝ)) = 2 * α / (d : ℝ) by push_cast; ring]
  ring

/-- Global shifted Nash inequality for the full whole-space Dirichlet form
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, u) + \int u^2$. -/
theorem exists_nashConst_fullJumpForm (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_N > 0, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      MemLp u 2 volume → Integrable u volume →
      (∫ x, u x ^ 2) ^ (1 + α / (d : ℝ)) ≤
        C_N * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u + ∫ x, u x ^ 2) *
          (∫ x, |u x|) ^ (2 * α / (d : ℝ)) := by
  obtain ⟨C_N, hCN, hNash⟩ := exists_nashConst_truncatedJumpForm hadm
  refine ⟨C_N, hCN, fun u hu hu2 hu_int ↦ ?_⟩
  have h1 := hNash zero_lt_one u hu hu2 hu_int
  rw [min_self, Real.one_rpow, one_mul] at h1
  refine h1.trans ?_
  have hle := truncatedJumpForm_self_le_full hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff 1 hu
  have hI1_nn : 0 ≤ (∫ x, |u x|) ^ (2 * α / (d : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hCN.le) hI1_nn

end TruncatedFormAndNash

end ProbabilityTheory
