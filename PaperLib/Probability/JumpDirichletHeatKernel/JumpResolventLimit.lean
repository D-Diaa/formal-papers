module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelResolvent
import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormDensity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Whole-Space Variational Resolvent and Truncated Resolvent Limit

This file establishes:

1. Whole-space Dirichlet quotient upper bound on $L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$
   (`ProbabilityTheory.inv_mul_integral_mul_sub_subMarkovOp_univ_le_dirichletForm`) and variational
   optimality of `subMarkovResolventLp` (`ProbabilityTheory.subMarkovResolventLp_univ_variational`).
2. Strong $L^2(\mathbb{R}^d)$ convergence of the truncated-kernel resolvents `kernelResolvent` as
   $\varepsilon \downarrow 0$ via monotone variational Cauchy sequences and monotone convergence
   (`ProbabilityTheory.tendsto_kernelResolvent_truncJumpKernel`,
   `ProbabilityTheory.tendsto_integral_mul_kernelResolvent_truncJumpKernel`).
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory


/-! ### 1. Whole-Space Variational Characterization of `subMarkovResolventLp` -/

section WholeSpaceVariational

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma abs_integral_mul_le_sqrt_L2 {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hcs := abs_real_inner_le_norm (hu.toLp u) (hv.toLp v)
  have hinner : inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := by
    rw [inner_eq_integral_L2]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx]
  have hnu : ‖hu.toLp u‖ = Real.sqrt (∫ x, u x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_L2]
    congr 1; exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hnv : ‖hv.toLp v‖ = Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_L2]
    congr 1; exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rwa [hinner, hnu, hnv] at hcs

/-- Extension of the Dirichlet quotient upper bound from $C_c^{\mathrm{Lip}}(\mathbb{R}^d)$ to the
entire ambient Dirichlet domain $L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem inv_mul_integral_mul_sub_subMarkovOp_univ_le_dirichletForm
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_l2 : MemLp w 2 volume)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) {h : ℝ} (hh : 0 < h) :
    h⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x) ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hPh_cont : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g 2 volume →
      |(∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x)) -
        (∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x))| ≤
        2 * Real.sqrt (∫ x, (w x - g x) ^ 2) *
          (Real.sqrt (∫ x, w x ^ 2) + Real.sqrt (∫ x, g x ^ 2)) := fun {g} hg_l2 ↦ by
    have hPw_l2 : MemLp (subMarkovOp Set.univ p h w volume) 2 volume := by
      simpa only [Measure.restrict_univ] using
        (memLp_two_subMarkovOp_and_le hp h (by simpa only [Measure.restrict_univ] using hw_l2)).1
    have hPg_l2 : MemLp (subMarkovOp Set.univ p h g volume) 2 volume := by
      simpa only [Measure.restrict_univ] using
        (memLp_two_subMarkovOp_and_le hp h (by simpa only [Measure.restrict_univ] using hg_l2)).1
    have hdiff : (∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x)) -
        (∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x)) =
        ∫ x, (w x - g x) * ((w x - subMarkovOp Set.univ p h w volume x) +
          (g x - subMarkovOp Set.univ p h g volume x)) := by
      have hsym : ∫ x, g x * subMarkovOp Set.univ p h w volume x =
          ∫ x, w x * subMarkovOp Set.univ p h g volume x := by
        have h1 := integral_mul_subMarkovOp_eq hp h
          (by simpa only [Measure.restrict_univ] using hg_l2)
          (by simpa only [Measure.restrict_univ] using hw_l2)
        simpa only [Measure.restrict_univ, mul_comm] using h1
      have hww : Integrable (fun x ↦ w x * w x) volume := hw_l2.integrable_mul hw_l2
      have hgg : Integrable (fun x ↦ g x * g x) volume := hg_l2.integrable_mul hg_l2
      have hwPw : Integrable (fun x ↦ w x * subMarkovOp Set.univ p h w volume x) volume :=
        hw_l2.integrable_mul hPw_l2
      have hgPg : Integrable (fun x ↦ g x * subMarkovOp Set.univ p h g volume x) volume :=
        hg_l2.integrable_mul hPg_l2
      have hwPg : Integrable (fun x ↦ w x * subMarkovOp Set.univ p h g volume x) volume :=
        hw_l2.integrable_mul hPg_l2
      have hgPw : Integrable (fun x ↦ g x * subMarkovOp Set.univ p h w volume x) volume :=
        hg_l2.integrable_mul hPw_l2
      have hL1 : ∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x) =
          (∫ x, w x * w x) - ∫ x, w x * subMarkovOp Set.univ p h w volume x := by
        rw [show (fun x ↦ w x * (w x - subMarkovOp Set.univ p h w volume x)) =
          fun x ↦ w x * w x - w x * subMarkovOp Set.univ p h w volume x by ext x; ring]
        exact integral_sub hww hwPw
      have hL2 : ∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x) =
          (∫ x, g x * g x) - ∫ x, g x * subMarkovOp Set.univ p h g volume x := by
        rw [show (fun x ↦ g x * (g x - subMarkovOp Set.univ p h g volume x)) =
          fun x ↦ g x * g x - g x * subMarkovOp Set.univ p h g volume x by ext x; ring]
        exact integral_sub hgg hgPg
      have hR : ∫ x, (w x - g x) * ((w x - subMarkovOp Set.univ p h w volume x) +
          (g x - subMarkovOp Set.univ p h g volume x)) =
          ((∫ x, w x * w x) - ∫ x, g x * g x) -
            ((∫ x, w x * subMarkovOp Set.univ p h w volume x) -
              ∫ x, g x * subMarkovOp Set.univ p h g volume x) +
            ((∫ x, g x * subMarkovOp Set.univ p h w volume x) -
              ∫ x, w x * subMarkovOp Set.univ p h g volume x) := by
        have hfun : (fun x ↦ (w x - g x) * ((w x - subMarkovOp Set.univ p h w volume x) +
            (g x - subMarkovOp Set.univ p h g volume x))) =
            fun x ↦ ((w x * w x - g x * g x) -
              (w x * subMarkovOp Set.univ p h w volume x -
                g x * subMarkovOp Set.univ p h g volume x)) +
              (g x * subMarkovOp Set.univ p h w volume x -
                w x * subMarkovOp Set.univ p h g volume x) := by ext x; ring
        have ha : Integrable (fun x ↦ w x * w x - g x * g x) volume := hww.sub hgg
        have hb : Integrable (fun x ↦ w x * subMarkovOp Set.univ p h w volume x -
            g x * subMarkovOp Set.univ p h g volume x) volume := hwPw.sub hgPg
        have hc : Integrable (fun x ↦ g x * subMarkovOp Set.univ p h w volume x -
            w x * subMarkovOp Set.univ p h g volume x) volume := hgPw.sub hwPg
        have hab : Integrable (fun x ↦ (w x * w x - g x * g x) -
            (w x * subMarkovOp Set.univ p h w volume x -
              g x * subMarkovOp Set.univ p h g volume x)) volume := ha.sub hb
        rw [hfun, integral_add hab hc, integral_sub ha hb, integral_sub hww hgg,
          integral_sub hwPw hgPg, integral_sub hgPw hwPg]
      linarith
    rw [hdiff]
    have hcs : |∫ x, (w x - g x) * ((w x - subMarkovOp Set.univ p h w volume x) +
        (g x - subMarkovOp Set.univ p h g volume x))| ≤
        Real.sqrt (∫ x, (w x - g x) ^ 2) *
          Real.sqrt (∫ x, ((w x - subMarkovOp Set.univ p h w volume x) +
            (g x - subMarkovOp Set.univ p h g volume x)) ^ 2) := by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        abs_integral_mul_le_sqrt_L2 (hw_l2.sub hg_l2) ((hw_l2.sub hPw_l2).add (hg_l2.sub hPg_l2))
    refine hcs.trans ?_
    have hnorm_sum : Real.sqrt (∫ x, ((w x - subMarkovOp Set.univ p h w volume x) +
        (g x - subMarkovOp Set.univ p h g volume x)) ^ 2) ≤
        2 * (Real.sqrt (∫ x, w x ^ 2) + Real.sqrt (∫ x, g x ^ 2)) := by
      have h1 : ‖(hw_l2.sub hPw_l2).toLp _ + (hg_l2.sub hPg_l2).toLp _‖ ≤
          ‖hw_l2.toLp w‖ + ‖hPw_l2.toLp _‖ + (‖hg_l2.toLp g‖ + ‖hPg_l2.toLp _‖) := by
        calc ‖(hw_l2.sub hPw_l2).toLp _ + (hg_l2.sub hPg_l2).toLp _‖
            ≤ ‖(hw_l2.sub hPw_l2).toLp _‖ + ‖(hg_l2.sub hPg_l2).toLp _‖ := norm_add_le _ _
          _ = ‖hw_l2.toLp w - hPw_l2.toLp _‖ + ‖hg_l2.toLp g - hPg_l2.toLp _‖ := by
              rw [MemLp.toLp_sub, MemLp.toLp_sub]
          _ ≤ (‖hw_l2.toLp w‖ + ‖hPw_l2.toLp _‖) + (‖hg_l2.toLp g‖ + ‖hPg_l2.toLp _‖) :=
              add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      have hL : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 volume),
          ‖hv.toLp v‖ = Real.sqrt (∫ x, v x ^ 2) := fun {v} hv ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (hv.toLp v)), norm_sq_eq_integral_L2]
        congr 1; exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      have hPw_le : ‖hPw_l2.toLp _‖ ≤ ‖hw_l2.toLp w‖ := by
        rw [hL hPw_l2, hL hw_l2]
        exact Real.sqrt_le_sqrt <| by
          simpa only [Measure.restrict_univ] using
            (memLp_two_subMarkovOp_and_le hp h
              (by simpa only [Measure.restrict_univ] using hw_l2)).2
      have hPg_le : ‖hPg_l2.toLp _‖ ≤ ‖hg_l2.toLp g‖ := by
        rw [hL hPg_l2, hL hg_l2]
        exact Real.sqrt_le_sqrt <| by
          simpa only [Measure.restrict_univ] using
            (memLp_two_subMarkovOp_and_le hp h
              (by simpa only [Measure.restrict_univ] using hg_l2)).2
      have hlhs : Real.sqrt (∫ x, ((w x - subMarkovOp Set.univ p h w volume x) +
          (g x - subMarkovOp Set.univ p h g volume x)) ^ 2) =
          ‖(hw_l2.sub hPw_l2).toLp _ + (hg_l2.sub hPg_l2).toLp _‖ := by
        rw [← MemLp.toLp_add, hL ((hw_l2.sub hPw_l2).add (hg_l2.sub hPg_l2))]
        simp only [Pi.sub_apply, Pi.add_apply]
      rw [hlhs]
      linarith [hL hw_l2, hL hg_l2]
    have hmul := mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg (∫ x, (w x - g x) ^ 2))
    linarith only [hmul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hE_nn : 0 ≤ nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w :=
    nonlocalEuclideanDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff Set.univ w
  let M_w : ℝ := Real.sqrt (∫ x, w x ^ 2) + 1
  have hM_w : 0 < M_w := by positivity
  let E_w : ℝ := Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w) + 1
  have hE_w : 0 < E_w := by positivity
  let δ : ℝ := ε / (8 * E_w ^ 2)
  have hδ : 0 < δ := by positivity
  let η : ℝ := min 1 (min ((ε * h / (16 * M_w)) ^ 2) (ε / (4 * (1 + δ⁻¹))))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  obtain ⟨K, g, hg_supp, hg_lip, hg_dom, hg_l2_diff, hg_E_diff⟩ :=
    exists_lipschitz_hasCompactSupport_l2_and_dirichlet_sub_le hsys.admissible hw_l2 hw_dom hη
  have hg_l2 : MemLp g 2 volume := hg_lip.continuous.memLp_of_hasCompactSupport hg_supp
  have hg_quot : h⁻¹ * ∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x) ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g := by
    have h1 := hsys.inv_mul_integral_mul_sub_subMarkovOp_le_dirichletForm isOpen_univ
      hg_supp hg_lip (subset_univ _) hh
    simpa only [Measure.restrict_univ, hsys.killedFamily.pD_univ] using h1
  have hdiff_sqrt : Real.sqrt (∫ x, (w x - g x) ^ 2) ≤ ε * h / (16 * M_w) := by
    have h1 : ∫ x, (w x - g x) ^ 2 ≤ (ε * h / (16 * M_w)) ^ 2 :=
      hg_l2_diff.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc Real.sqrt (∫ x, (w x - g x) ^ 2)
        ≤ Real.sqrt ((ε * h / (16 * M_w)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε * h / (16 * M_w) := Real.sqrt_sq (by positivity)
  have hg_norm_le : Real.sqrt (∫ x, g x ^ 2) ≤ M_w := by
    have htri : ‖hg_l2.toLp g‖ ≤ ‖hw_l2.toLp w‖ + ‖(hw_l2.sub hg_l2).toLp _‖ := by
      have : hg_l2.toLp g = hw_l2.toLp w - (hw_l2.sub hg_l2).toLp _ := by
        rw [MemLp.toLp_sub hw_l2 hg_l2]; abel
      rw [this]; exact norm_sub_le _ _
    have hL : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 volume),
        ‖hv.toLp v‖ = Real.sqrt (∫ x, v x ^ 2) := fun {v} hv ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (hv.toLp v)), norm_sq_eq_integral_L2]
      congr 1; exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL hg_l2, hL hw_l2, hL (hw_l2.sub hg_l2)] at htri
    simp only [Pi.sub_apply] at htri
    have hle1 : Real.sqrt (∫ x, (w x - g x) ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (hg_l2_diff.trans (min_le_left _ _))).trans (by simp)
    dsimp only [M_w]; linarith only [htri, hle1]
  have hquot_diff : h⁻¹ * ((∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x)) -
      (∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x))) ≤ ε / 2 := by
    have h1 := (le_abs_self _).trans (hPh_cont hg_l2)
    have h2 : 2 * Real.sqrt (∫ x, (w x - g x) ^ 2) *
        (Real.sqrt (∫ x, w x ^ 2) + Real.sqrt (∫ x, g x ^ 2)) ≤
        2 * (ε * h / (16 * M_w)) * (2 * M_w) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_sqrt (by norm_num))
        (by dsimp only [M_w] at hg_norm_le ⊢; linarith)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    have h3 : 2 * (ε * h / (16 * M_w)) * (2 * M_w) = ε * h / 4 := by
      field_simp [hM_w.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (inv_nonneg.mpr hh.le)
    have h5 : h⁻¹ * (ε * h / 4) = ε / 4 := by field_simp [hh.ne']
    linarith
  have hE_diff : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w + ε / 2 := by
    have hJ_nn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
    have hEg_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hg_dom, univ_prod_univ,
        Measure.restrict_univ]
    have hEw_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hw_dom, univ_prod_univ,
        Measure.restrict_univ]
    have hdwg_dom : (fun x ↦ w x - g x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      refine ⟨hw_dom.1.sub hg_dom.1, ?_⟩
      have hJ_meas := measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff
      refine ((hw_dom.2.add hg_dom.2).const_mul 2).mono'
        (((((hw_dom.1.sub hg_dom.1).comp measurable_fst).sub
          ((hw_dom.1.sub hg_dom.1).comp measurable_snd)).pow_const 2).mul
          hJ_meas).aestronglyMeasurable
        (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn x y))]
      dsimp only [Pi.add_apply]
      have hsq : ((w x - g x) - (w y - g y)) ^ 2 ≤ 2 * (w x - w y) ^ 2 + 2 * (g x - g y) ^ 2 := by
        nlinarith [sq_nonneg ((w x - w y) + (g x - g y))]
      exact (mul_le_mul_of_nonneg_right hsq (hJ_nn x y)).trans_eq (by ring)
    have hEd_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ w x - g x) (fun x ↦ w x - g x) =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hdwg_dom, univ_prod_univ,
        Measure.restrict_univ]
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 ≤
          (1 + δ) * ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) +
            (1 + δ⁻¹) * (((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 *
              stableLikeJumpKernel β α ψ κ z.1 z.2) := fun z ↦ by
      have hsq : (g z.1 - g z.2) ^ 2 ≤ (1 + δ) * (w z.1 - w z.2) ^ 2 +
          (1 + δ⁻¹) * ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 := by
        have h1 : 0 ≤ (δ * (w z.1 - w z.2) + ((w z.1 - g z.1) - (w z.2 - g z.2))) ^ 2 :=
          sq_nonneg _
        have h2 : δ * (g z.1 - g z.2) ^ 2 ≤ δ * ((1 + δ) * (w z.1 - w z.2) ^ 2 +
            (1 + δ⁻¹) * ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2) := by
          have hinv : δ * (1 + δ⁻¹) = δ + 1 := by field_simp [hδ.ne']
          have hexp : δ * ((1 + δ) * (w z.1 - w z.2) ^ 2 +
              (1 + δ⁻¹) * ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2) -
              δ * (g z.1 - g z.2) ^ 2 =
              (δ * (w z.1 - w z.2) + ((w z.1 - g z.1) - (w z.2 - g z.2))) ^ 2 := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, hinv]; ring
          linarith only [h1, hexp]
        exact le_of_mul_le_mul_left h2 hδ
      exact (mul_le_mul_of_nonneg_right hsq (hJ_nn z.1 z.2)).trans_eq (by ring)
    have hEg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hg_dom.2
    have hEw_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hw_dom.2
    have hEd_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hdwg_dom.2
    have hEg_le : nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g ≤
        (1 + δ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
          (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ w x - g x) (fun x ↦ w x - g x) := by
      rw [hEg_eq, hEw_eq, hEd_eq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hEw_int.const_mul _) (hEd_int.const_mul _)]
      exact integral_mono hEg_int ((hEw_int.const_mul _).add (hEd_int.const_mul _)) hpt
    have hE_le_Ew2 : nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w ≤ E_w ^ 2 := by
      dsimp only [E_w]
      nlinarith [Real.sq_sqrt hE_nn,
        Real.sqrt_nonneg (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w)]
    have hterm_a : δ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w ≤ ε / 8 := by
      calc δ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w
          ≤ δ * E_w ^ 2 := mul_le_mul_of_nonneg_left hE_le_Ew2 hδ.le
        _ = ε / 8 := by dsimp only [δ]; field_simp [hE_w.ne']
    have hη_E : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ w x - g x) (fun x ↦ w x - g x) ≤ ε / (4 * (1 + δ⁻¹)) :=
      hg_E_diff.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hterm_b : (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ w x - g x) (fun x ↦ w x - g x) ≤ ε / 4 := by
      have hpos : 0 < 1 + δ⁻¹ := by positivity
      calc (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (fun x ↦ w x - g x) (fun x ↦ w x - g x)
          ≤ (1 + δ⁻¹) * (ε / (4 * (1 + δ⁻¹))) := mul_le_mul_of_nonneg_left hη_E hpos.le
        _ = ε / 4 := by field_simp [hpos.ne']
    linarith
  have hrew : h⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x) =
      h⁻¹ * ((∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x)) -
        (∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x))) +
        h⁻¹ * ∫ x, g x * (g x - subMarkovOp Set.univ p h g volume x) := by ring
  linarith

/-- Variational optimality of the whole-space Bochner $L^2$ resolvent $u = R_\lambda f$ on
$L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem subMarkovResolventLp_univ_variational
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      u =ᵐ[volume] ⇑(subMarkovResolventLp hsys isOpen_univ lam
        (by simpa only [Measure.restrict_univ] using hf : MemLp f 2 (volume.restrict Set.univ))) ∧
      Measurable u ∧ MemLp u 2 volume ∧
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, MemLp w 2 volume →
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        lam * (∫ x, (w x - u x) ^ 2) ≤
          (lam * (∫ x, w x ^ 2) +
              (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w -
              2 * ∫ x, f x * w x) -
            (lam * (∫ x, u x ^ 2) +
              (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u -
              2 * ∫ x, f x * u x) := by
  have hf_res : MemLp f 2 (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hf
  let u_lp := subMarkovResolventLp hsys isOpen_univ lam hf_res
  let u : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable u_lp).mk u_lp
  have hu_ae : u =ᵐ[volume] ⇑u_lp := by
    have h := (Lp.aestronglyMeasurable u_lp).ae_eq_mk.symm
    simpa only [Measure.restrict_univ] using h
  have hu_meas : Measurable u := (Lp.aestronglyMeasurable u_lp).stronglyMeasurable_mk.measurable
  have hu_l2 : MemLp u 2 volume := by
    have h : MemLp (⇑u_lp : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
      simpa only [Measure.restrict_univ] using Lp.memLp u_lp
    exact h.ae_eq hu_ae.symm
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hquot_lim : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp w 2 volume →
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x, w x * (u x - subMarkovOp Set.univ p h u volume x))
        (nhdsWithin 0 (Ioi 0))
        (nhds ((∫ x, w x * f x) - lam * ∫ x, w x * u x)) := fun {w} hw ↦ by
    have h1 := tendsto_quotient_subMarkovResolventLp hsys isOpen_univ hlam hf_res
      (by simpa only [Measure.restrict_univ] using hw)
    simp only [Measure.restrict_univ, hsys.killedFamily.pD_univ] at h1
    have hrhs : (∫ x, w x * f x) - lam * ∫ x, w x * ⇑u_lp x =
        (∫ x, w x * f x) - lam * ∫ x, w x * u x := by
      congr 2; exact integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hrhs] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    congr 1
    refine integral_congr_ae (hu_ae.mono fun x hx ↦ ?_)
    dsimp only
    have hPu_eq : subMarkovOp Set.univ p h (⇑u_lp) volume x =
        subMarkovOp Set.univ p h u volume x :=
      subMarkovOp_congr_ae hh (by simpa only [Measure.restrict_univ] using hu_ae.symm) x
    rw [hx, hPu_eq]
  have hself_lim := hquot_lim hu_l2
  have hself_nn : 0 ≤ (∫ x, u x * f x) - lam * ∫ x, u x * u x :=
    ge_of_tendsto hself_lim (eventually_nhdsWithin_of_forall fun h hh ↦
      mul_nonneg (inv_nonneg.mpr hh.le) <| by
        simpa only [Measure.restrict_univ] using
          integral_mul_sub_subMarkovOp_nonneg hp hh
            (by simpa only [Measure.restrict_univ] using hu_l2))
  have hdom_all : ∀ δ > 0, u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u ≤
        2 * (((∫ x, u x * f x) - lam * ∫ x, u x * u x) + δ) := fun δ hδ ↦ by
    refine mem_dirichletDomain_and_form_le_of_quotient_le hsys hu_meas hu_l2 (by linarith) ?_
    have hev := (hself_lim.eventually (gt_mem_nhds (by linarith :
      (∫ x, u x * f x) - lam * ∫ x, u x * u x <
        ((∫ x, u x * f x) - lam * ∫ x, u x * u x) + δ)))
    exact hev.mono fun _ h ↦ h.le
  have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (hdom_all 1 zero_lt_one).1
  have hu_energy_le : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u ≤
      (∫ x, f x * u x) - lam * ∫ x, u x ^ 2 := by
    have hle : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u ≤
        2 * ((∫ x, u x * f x) - lam * ∫ x, u x * u x) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := (hdom_all (ε / 2) (by positivity)).2
      linarith
    have h1 : ∫ x, u x * f x = ∫ x, f x * u x :=
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have h2 : ∫ x, u x * u x = ∫ x, u x ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ (sq _).symm)
    rw [h1, h2] at hle
    linarith only [hle]
  refine ⟨u, hu_ae, hu_meas, hu_l2, hu_dom, fun w hw_l2 hw_dom ↦ ?_⟩
  have hbilin : ∀ {h : ℝ}, 0 < h →
      0 ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
        h⁻¹ * (∫ x, u x * (u x - subMarkovOp Set.univ p h u volume x)) -
        2 * (h⁻¹ * ∫ x, w x * (u x - subMarkovOp Set.univ p h u volume x)) := fun {h} hh ↦ by
    have hwu_l2 : MemLp (fun y ↦ w y - u y) 2 (volume.restrict Set.univ) :=
      (hw_l2.sub hu_l2).restrict Set.univ
    have hnn : 0 ≤ h⁻¹ * ∫ x, (w x - u x) *
        ((w x - u x) - subMarkovOp Set.univ p h (fun y ↦ w y - u y) volume x) :=
      mul_nonneg (inv_nonneg.mpr hh.le) <| by
        simpa only [Measure.restrict_univ] using
          integral_mul_sub_subMarkovOp_nonneg hp hh hwu_l2
    have hPw_l2 : MemLp (subMarkovOp Set.univ p h w volume) 2 volume := by
      simpa only [Measure.restrict_univ] using
        (memLp_two_subMarkovOp_and_le hp h (by simpa only [Measure.restrict_univ] using hw_l2)).1
    have hPu_l2 : MemLp (subMarkovOp Set.univ p h u volume) 2 volume := by
      simpa only [Measure.restrict_univ] using
        (memLp_two_subMarkovOp_and_le hp h (by simpa only [Measure.restrict_univ] using hu_l2)).1
    have hPsub : ∀ x, subMarkovOp Set.univ p h (fun y ↦ w y - u y) volume x =
        subMarkovOp Set.univ p h w volume x - subMarkovOp Set.univ p h u volume x := fun x ↦
      subMarkovOp_sub (D := Set.univ) (p := p) (μ := volume) h x
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two hh x
          (by simpa only [Measure.restrict_univ] using hw_l2))
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two hh x
          (by simpa only [Measure.restrict_univ] using hu_l2))
    have hsym : ∫ x, u x * subMarkovOp Set.univ p h w volume x =
        ∫ x, w x * subMarkovOp Set.univ p h u volume x := by
      have h1 := integral_mul_subMarkovOp_eq hp h
        (by simpa only [Measure.restrict_univ] using hu_l2)
        (by simpa only [Measure.restrict_univ] using hw_l2)
      simpa only [Measure.restrict_univ, mul_comm] using h1
    have hexp : ∫ x, (w x - u x) *
        ((w x - u x) - subMarkovOp Set.univ p h (fun y ↦ w y - u y) volume x) =
        (∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x)) +
        (∫ x, u x * (u x - subMarkovOp Set.univ p h u volume x)) -
        2 * ∫ x, w x * (u x - subMarkovOp Set.univ p h u volume x) := by
      simp_rw [hPsub]
      have h1 : Integrable (fun x ↦ w x * (w x - subMarkovOp Set.univ p h w volume x)) volume :=
        hw_l2.integrable_mul (hw_l2.sub hPw_l2)
      have h2 : Integrable (fun x ↦ u x * (u x - subMarkovOp Set.univ p h u volume x)) volume :=
        hu_l2.integrable_mul (hu_l2.sub hPu_l2)
      have h3 : Integrable (fun x ↦ w x * (u x - subMarkovOp Set.univ p h u volume x)) volume :=
        hw_l2.integrable_mul (hu_l2.sub hPu_l2)
      have h4 : Integrable (fun x ↦ u x * (w x - subMarkovOp Set.univ p h w volume x)) volume :=
        hu_l2.integrable_mul (hw_l2.sub hPw_l2)
      have h34 : ∫ x, u x * (w x - subMarkovOp Set.univ p h w volume x) =
          ∫ x, w x * (u x - subMarkovOp Set.univ p h u volume x) := by
        have ha : (fun x ↦ u x * (w x - subMarkovOp Set.univ p h w volume x)) =
            fun x ↦ u x * w x - u x * subMarkovOp Set.univ p h w volume x := by ext x; ring
        have hb : (fun x ↦ w x * (u x - subMarkovOp Set.univ p h u volume x)) =
            fun x ↦ w x * u x - w x * subMarkovOp Set.univ p h u volume x := by ext x; ring
        have huw : Integrable (fun x ↦ u x * w x) volume := hu_l2.integrable_mul hw_l2
        have huPw : Integrable (fun x ↦ u x * subMarkovOp Set.univ p h w volume x) volume :=
          hu_l2.integrable_mul hPw_l2
        have hwu : Integrable (fun x ↦ w x * u x) volume := hw_l2.integrable_mul hu_l2
        have hwPu : Integrable (fun x ↦ w x * subMarkovOp Set.univ p h u volume x) volume :=
          hw_l2.integrable_mul hPu_l2
        rw [ha, hb, integral_sub huw huPw, integral_sub hwu hwPu, hsym]
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      have hfun : (fun x ↦ (w x - u x) *
          ((w x - u x) - (subMarkovOp Set.univ p h w volume x -
            subMarkovOp Set.univ p h u volume x))) =
          fun x ↦ (w x * (w x - subMarkovOp Set.univ p h w volume x) +
            u x * (u x - subMarkovOp Set.univ p h u volume x)) -
            (w x * (u x - subMarkovOp Set.univ p h u volume x) +
              u x * (w x - subMarkovOp Set.univ p h w volume x)) := by ext x; ring
      have h12 : Integrable (fun x ↦ w x * (w x - subMarkovOp Set.univ p h w volume x) +
          u x * (u x - subMarkovOp Set.univ p h u volume x)) volume := h1.add h2
      have h34' : Integrable (fun x ↦ w x * (u x - subMarkovOp Set.univ p h u volume x) +
          u x * (w x - subMarkovOp Set.univ p h w volume x)) volume := h3.add h4
      rw [hfun, integral_sub h12 h34', integral_add h1 h2, integral_add h3 h4, h34]; ring
    have hw_ub := inv_mul_integral_mul_sub_subMarkovOp_univ_le_dirichletForm hsys hw_l2 hw_dom hh
    rw [hexp] at hnn
    linarith
  have hlim_rhs : Tendsto (fun h : ℝ ↦
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
          h⁻¹ * (∫ x, u x * (u x - subMarkovOp Set.univ p h u volume x)) -
          2 * (h⁻¹ * ∫ x, w x * (u x - subMarkovOp Set.univ p h u volume x)))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
        ((∫ x, u x * f x) - lam * ∫ x, u x * u x) -
        2 * ((∫ x, w x * f x) - lam * ∫ x, w x * u x))) :=
    (tendsto_const_nhds.add hself_lim).sub ((hquot_lim hw_l2).const_mul 2)
  have hlim_nn := ge_of_tendsto hlim_rhs (eventually_nhdsWithin_of_forall fun h hh ↦ hbilin hh)
  have hL2_exp : ∫ x, (w x - u x) ^ 2 =
      (∫ x, w x ^ 2) - 2 * (∫ x, w x * u x) + ∫ x, u x ^ 2 := by
    have hw2 := (memLp_two_iff_integrable_sq hw_l2.aestronglyMeasurable).mp hw_l2
    have hu2 := (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
    have hwu : Integrable (fun x ↦ w x * u x) volume := hw_l2.integrable_mul hu_l2
    have h12 : Integrable (fun x ↦ w x ^ 2 - 2 * (w x * u x)) volume :=
      hw2.sub (hwu.const_mul 2)
    have hfun : (fun x ↦ (w x - u x) ^ 2) = fun x ↦ (w x ^ 2 - 2 * (w x * u x)) + u x ^ 2 := by
      ext x; ring
    rw [hfun, integral_add h12 hu2, integral_sub hw2 (hwu.const_mul 2), integral_const_mul]
  have hf_u : ∫ x, u x * f x = ∫ x, f x * u x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hf_w : ∫ x, w x * f x = ∫ x, f x * w x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hu_sq : ∫ x, u x * u x = ∫ x, u x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ (sq _).symm)
  rw [hf_u, hf_w, hu_sq] at hlim_nn
  rw [hL2_exp]
  linarith

end WholeSpaceVariational

/-! ### 2. Strong $L^2$ Resolvent Convergence for Truncated Jump Kernels -/

section TruncatedResolventLimit

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma memLp_two_of_bdd_integrable {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr ?_
  refine (hf_int.norm.const_mul M).mono' (hf_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _)

private lemma integral_sq_sub_mul_kernel_le {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hK : IsBoundedSymmetricKernel K Λ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v) (hv_l2 : MemLp v 2 volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v z.1 - v z.2) ^ 2 * K z.1 z.2) (volume.prod volume) ∧
      ∫ x, ∫ y, (v x - v y) ^ 2 * K x y ≤ 4 * Λ * ∫ x, v x ^ 2 := by
  have hv2 : Integrable (fun x ↦ v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mp hv_l2
  have hp1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ))) (volume.prod volume) :=
    integrable_prod_mul_kernel hK (hv_meas.pow_const 2) hv2
      (measurable_const (a := (1 : ℝ))) (M := 1) (fun _ ↦ by norm_num)
  have hp2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v z.2 ^ 2 * (K z.1 z.2 * (1 : ℝ))) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp1).congr
      (ae_of_all _ fun ⟨x, y⟩ ↦ by simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v z.1 - v z.2) ^ 2 * K z.1 z.2) (volume.prod volume) := by
    refine ((hp1.add hp2).const_mul 2).mono'
      ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
        hK.measurable).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hK.nonneg x y))]
    have h1 : (v x - v y) ^ 2 ≤ 2 * (v x ^ 2 + v y ^ 2) := by nlinarith [sq_nonneg (v x + v y)]
    exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)
  refine ⟨hint, ?_⟩
  have h1_int : ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ)) ∂(volume.prod volume) ≤ Λ * ∫ x, v x ^ 2 := by
    rw [integral_prod _ hp1, ← integral_const_mul]
    refine integral_mono hp1.integral_prod_left (hv2.const_mul Λ) fun x ↦ ?_
    simp only [mul_one, integral_const_mul]
    calc v x ^ 2 * ∫ y, K x y ≤ v x ^ 2 * Λ :=
          mul_le_mul_of_nonneg_left (hK.integral_le x) (sq_nonneg _)
      _ = Λ * v x ^ 2 := mul_comm _ _
  have h2_int : ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      v z.2 ^ 2 * (K z.1 z.2 * (1 : ℝ)) ∂(volume.prod volume) =
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ)) ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hp2, integral_prod _ hp1]
    exact integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [hK.symm x y]))
  rw [← integral_prod _ hint]
  calc ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (v z.1 - v z.2) ^ 2 * K z.1 z.2 ∂(volume.prod volume)
      ≤ ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        2 * (v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ)) +
          v z.2 ^ 2 * (K z.1 z.2 * (1 : ℝ))) ∂(volume.prod volume) := by
        refine integral_mono hint ((hp1.add hp2).const_mul 2) fun ⟨x, y⟩ ↦ ?_
        have h1 : (v x - v y) ^ 2 ≤ 2 * (v x ^ 2 + v y ^ 2) := by nlinarith [sq_nonneg (v x + v y)]
        exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)
    _ = 2 * ((∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ)) ∂(volume.prod volume)) +
          (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v z.2 ^ 2 * (K z.1 z.2 * (1 : ℝ)) ∂(volume.prod volume))) := by
        rw [integral_const_mul, integral_add hp1 hp2]
    _ ≤ 4 * Λ * ∫ x, v x ^ 2 := by rw [h2_int]; linarith

/-- Monotone-convergence passage from uniform truncated-kernel energy bounds along
$\varepsilon_n = (n + 1)^{-1}$ to membership and energy bound in the full Dirichlet form. -/
private lemma mem_dirichletDomain_and_form_le_of_truncJumpKernel_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {C_J B : ℝ}
    (hK : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v) (hv_l2 : MemLp v 2 volume)
    (hB : ∀ n : ℕ, ∫ x, ∫ y,
      (v x - v y) ^ 2 * truncJumpKernel β α ψ κ ((n : ℝ) + 1)⁻¹ x y ≤ B) :
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤ B := by
  let ε_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n ↦ by dsimp only [ε_seq]; positivity
  have hε_anti : Antitone ε_seq := fun m n hmn ↦ by
    dsimp only [ε_seq]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hB_nn : 0 ≤ B := le_trans
    (integral_nonneg fun x ↦ integral_nonneg fun y ↦
      mul_nonneg (sq_nonneg _) ((hK (ε_seq 0) (hε_pos 0)).nonneg x y))
    (hB 0)
  have hMCT : ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
          ∂(volume.prod volume) ≤
      ENNReal.ofReal B := by
    let g_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun n z ↦ ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * truncJumpKernel β α ψ κ (ε_seq n) z.1 z.2)
    have hg_meas : ∀ n, Measurable (g_seq n) := fun n ↦
      ENNReal.measurable_ofReal.comp
        ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
          (hK (ε_seq n) (hε_pos n)).measurable)
    have hg_mono : Monotone g_seq := fun m n hmn z ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (truncJumpKernel_anti hadm (hε_anti hmn) z.1 z.2) (sq_nonneg _))
    have hsup_eq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)) =
        fun z ↦ ⨆ n, g_seq n z := by
      ext ⟨x, y⟩
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (truncJumpKernel_le_jumpKernel hadm (ε_seq n) x y) (sq_nonneg _)))
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hnorm_pos
        have hlt : ε_seq n < ‖x - y‖ := by
          dsimp only [ε_seq]; rwa [one_div] at hn
        have hK_eq : truncJumpKernel β α ψ κ (ε_seq n) x y = stableLikeJumpKernel β α ψ κ x y := by
          rw [truncJumpKernel_def, ite_eq_left_iff]; exact fun h ↦ absurd hlt h
        rw [← hK_eq]
        exact le_iSup (fun m ↦ g_seq m (x, y)) n
    rw [hsup_eq, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun n ↦ ?_
    have hint_n := (integral_sq_sub_mul_kernel_le (hK (ε_seq n) (hε_pos n)) hv_meas hv_l2).1
    have hnn_n : 0 ≤ᵐ[volume.prod volume]
        fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v z.1 - v z.2) ^ 2 * truncJumpKernel β α ψ κ (ε_seq n) z.1 z.2 :=
      ae_of_all _ fun ⟨x, y⟩ ↦ mul_nonneg (sq_nonneg _) ((hK (ε_seq n) (hε_pos n)).nonneg x y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n, integral_prod _ hint_n]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine ⟨hv_meas, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff
    refine ⟨((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
      hJ_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖(v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2‖ₑ ∂(volume.prod volume) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
            ∂(volume.prod volume) := by
      refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
      rw [Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _)
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y))]
    rw [heq]
    exact hMCT.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hv_dom, ?_⟩
  have hint_v : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
    simpa only [univ_prod_univ, integrableOn_univ] using hv_dom.2
  have hnn_v : 0 ≤ᵐ[volume.prod volume]
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 :=
    ae_of_all _ fun ⟨x, y⟩ ↦ mul_nonneg (sq_nonneg _)
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y)
  have hform_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v =
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv_dom, univ_prod_univ,
      Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_v hnn_v, ← hform_eq] at hMCT
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hMCT

/-- Strong $L^2(\mathbb{R}^d)$ convergence of the truncated-kernel resolvents
$R_\lambda^{K_\varepsilon} f \to R_\lambda f$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_kernelResolvent_truncJumpKernel
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {C_J lam M : ℝ}
    (hlam : 0 < lam)
    (hK : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume) :
    let hf_res : MemLp f 2 (volume.restrict Set.univ) := by
      simpa only [Measure.restrict_univ] using memLp_two_of_bdd_integrable hf_meas hf_bdd hf_int
    Tendsto (fun ε : ℝ ↦ ∫ x,
        (kernelResolvent (truncJumpKernel β α ψ κ ε) (C_J / stableLikeScale β α ε) lam f x -
          ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  intro hf_res
  have hf_l2 : MemLp f 2 volume := memLp_two_of_bdd_integrable hf_meas hf_bdd hf_int
  have hadm := hsys.admissible
  let K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ε ↦ truncJumpKernel β α ψ κ ε
  let Λ : ℝ → ℝ := fun ε ↦ C_J / stableLikeScale β α ε
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε ↦ kernelResolvent (K ε) (Λ ε) lam f
  let Jε : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun ε w ↦
    lam * (∫ x, w x ^ 2) + (1 / 2 : ℝ) * (∫ x, ∫ y, (w x - w y) ^ 2 * K ε x y) -
      2 * ∫ x, f x * w x
  let Jfull : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun w ↦
    lam * (∫ x, w x ^ 2) + (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w -
      2 * ∫ x, f x * w x
  have hu_props : ∀ {ε : ℝ}, 0 < ε → Measurable (u ε) ∧ MemLp (u ε) 2 volume := fun {ε} hε ↦ by
    obtain ⟨hm, hbdd, hint, _⟩ := kernelResolvent_props (hK ε hε) hlam hf_meas hf_bdd hf_int
    exact ⟨hm, memLp_two_of_bdd_integrable hm hbdd hint⟩
  have hJε_mono : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable w → MemLp w 2 volume → Jε ε₂ w ≤ Jε ε₁ w := fun {ε₁ ε₂} hε₁ hle {w} hwm hwl2 ↦ by
    have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
    have h1 := (integral_sq_sub_mul_kernel_le (hK ε₁ hε₁) hwm hwl2).1
    have h2 := (integral_sq_sub_mul_kernel_le (hK ε₂ hε₂) hwm hwl2).1
    have hineq : ∫ x, ∫ y, (w x - w y) ^ 2 * K ε₂ x y ≤
        ∫ x, ∫ y, (w x - w y) ^ 2 * K ε₁ x y := by
      rw [← integral_prod _ h2, ← integral_prod _ h1]
      exact integral_mono h2 h1 fun ⟨x, y⟩ ↦
        mul_le_mul_of_nonneg_left (truncJumpKernel_anti hadm hle x y) (sq_nonneg _)
    dsimp only [Jε]; linarith
  have hJε_le_full : ∀ {ε : ℝ}, 0 < ε → ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable w → MemLp w 2 volume →
      w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      Jε ε w ≤ Jfull w := fun {ε} hε {w} hwm hwl2 hw_dom ↦ by
    have h1 := (integral_sq_sub_mul_kernel_le (hK ε hε) hwm hwl2).1
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hw_dom.2
    have hineq : ∫ x, ∫ y, (w x - w y) ^ 2 * K ε x y ≤
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w := by
      rw [← integral_prod _ h1, nonlocalEuclideanDirichletForm_self_eq_integral_prod hw_dom,
        univ_prod_univ, Measure.restrict_univ]
      exact integral_mono h1 h2 fun ⟨x, y⟩ ↦
        mul_le_mul_of_nonneg_left (truncJumpKernel_le_jumpKernel hadm ε x y) (sq_nonneg _)
    dsimp only [Jε, Jfull]; linarith
  have hvar : ∀ {ε : ℝ}, 0 < ε → ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable w → MemLp w 2 volume →
      lam * (∫ x, (w x - u ε x) ^ 2) ≤ Jε ε w - Jε ε (u ε) := fun {ε} hε {w} hwm hwl2 ↦ by
    have heq := kernelResolvent_variational_eq (hK ε hε) hlam hf_meas hf_bdd hf_int hwm hwl2
    have hnn : 0 ≤ ∫ x, ∫ y, ((w x - u ε x) - (w y - u ε y)) ^ 2 * K ε x y :=
      integral_nonneg fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (sq_nonneg _) ((hK ε hε).nonneg x y)
    dsimp only [Jε, u, K, Λ] at heq ⊢
    linarith
  obtain ⟨u_star, hu_ae, hu_meas, hu_l2, hu_dom, hu_var⟩ :=
    subMarkovResolventLp_univ_variational hsys hlam hf_l2
  have hdiff_star : ∀ {ε : ℝ}, 0 < ε →
      lam * (∫ x, (u_star x - u ε x) ^ 2) ≤ Jfull u_star - Jε ε (u ε) := fun {ε} hε ↦
    (hvar hε hu_meas hu_l2).trans (sub_le_sub_right (hJε_le_full hε hu_meas hu_l2 hu_dom) _)
  have ha_anti : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ →
      lam * (∫ x, (u ε₁ x - u ε₂ x) ^ 2) ≤ Jε ε₁ (u ε₁) - Jε ε₂ (u ε₂) :=
    fun {ε₁ ε₂} hε₁ hle ↦ by
      have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
      have h1 := hvar hε₂ (hu_props hε₁).1 (hu_props hε₁).2
      have h2 := hJε_mono hε₁ hle (hu_props hε₁).1 (hu_props hε₁).2
      linarith
  let ε_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ by dsimp only [ε_seq]; positivity
  have hε_anti : Antitone ε_seq := fun m n hmn ↦ by
    dsimp only [ε_seq]
    exact inv_anti₀ (by positivity) (by gcongr)
  let a_seq : ℕ → ℝ := fun n ↦ Jε (ε_seq n) (u (ε_seq n))
  have ha_mono : Monotone a_seq := fun m n hmn ↦ by
    have h1 := ha_anti (hε_pos n) (hε_anti hmn)
    have hnn : 0 ≤ lam * ∫ x, (u (ε_seq n) x - u (ε_seq m) x) ^ 2 :=
      mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [a_seq]; linarith
  have ha_bdd : BddAbove (Set.range a_seq) := ⟨Jfull u_star, by
    rintro _ ⟨n, rfl⟩
    have h1 := hdiff_star (hε_pos n)
    have hnn : 0 ≤ lam * ∫ x, (u_star x - u (ε_seq n) x) ^ 2 :=
      mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [a_seq]; linarith⟩
  let A : ℝ := ⨆ n, a_seq n
  have ha_lim : Tendsto a_seq atTop (nhds A) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hA_le : A ≤ Jfull u_star := ciSup_le fun n ↦ by
    have h1 := hdiff_star (hε_pos n)
    have hnn : 0 ≤ lam * ∫ x, (u_star x - u (ε_seq n) x) ^ 2 :=
      mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [a_seq]; linarith
  let U_seq : ℕ → EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
    fun n ↦ (hu_props (hε_pos n)).2.toLp (u (ε_seq n))
  have hU_dist : ∀ {m n : ℕ}, m ≤ n →
      ‖U_seq n - U_seq m‖ ^ 2 ≤ (a_seq n - a_seq m) / lam := fun {m n} hmn ↦ by
    rw [norm_sq_eq_integral_L2]
    have hcoe : ⇑(U_seq n - U_seq m) =ᵐ[volume] fun x ↦ u (ε_seq n) x - u (ε_seq m) x := by
      filter_upwards [Lp.coeFn_sub (U_seq n) (U_seq m),
        (hu_props (hε_pos n)).2.coeFn_toLp, (hu_props (hε_pos m)).2.coeFn_toLp] with x hs hn hm
      rw [hs, Pi.sub_apply, hn, hm]
    have heq : ∫ x, ⇑(U_seq n - U_seq m) x ^ 2 = ∫ x, (u (ε_seq n) x - u (ε_seq m) x) ^ 2 :=
      integral_congr_ae (hcoe.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq, le_div_iff₀ hlam]
    linarith [ha_anti (hε_pos n) (hε_anti hmn)]
  have hU_cauchy : CauchySeq U_seq := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have ha_cauchy := ha_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at ha_cauchy
    obtain ⟨N, hN⟩ := ha_cauchy (lam * (δ / 2) ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖U_seq m - U_seq n‖ ^ 2 ≤ (δ / 2) ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]
        have h1 := hU_dist hmn
        have h2 : a_seq n - a_seq m < lam * (δ / 2) ^ 2 := by
          have := hN n hn m hm
          rw [Real.dist_eq] at this
          exact (le_abs_self _).trans_lt this
        have h3 : (a_seq n - a_seq m) / lam ≤ (δ / 2) ^ 2 :=
          (div_le_iff₀ hlam).mpr (by linarith)
        exact h1.trans h3
      · have h1 := hU_dist hnm
        have h2 : a_seq m - a_seq n < lam * (δ / 2) ^ 2 := by
          have := hN m hm n hn
          rw [Real.dist_eq] at this
          exact (le_abs_self _).trans_lt this
        have h3 : (a_seq m - a_seq n) / lam ≤ (δ / 2) ^ 2 :=
          (div_le_iff₀ hlam).mpr (by linarith)
        exact h1.trans h3
    have hle : ‖U_seq m - U_seq n‖ ≤ δ / 2 := by
      nlinarith [norm_nonneg (U_seq m - U_seq n)]
    linarith
  obtain ⟨V_lp, hV_lim⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  let v : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable V_lp).mk V_lp
  have hv_ae : v =ᵐ[volume] ⇑V_lp := (Lp.aestronglyMeasurable V_lp).ae_eq_mk.symm
  have hv_meas : Measurable v := (Lp.aestronglyMeasurable V_lp).stronglyMeasurable_mk.measurable
  have hv_l2 : MemLp v 2 volume := (Lp.memLp V_lp).ae_eq hv_ae.symm
  have hv_diff_lim : Tendsto (fun m : ℕ ↦ ∫ x, (v x - u (ε_seq m) x) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ‖V_lp - U_seq m‖ ^ 2) atTop (nhds 0) := by
      have hnorm : Tendsto (fun m : ℕ ↦ ‖U_seq m - V_lp‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hV_lim
      have hsq : Tendsto (fun m : ℕ ↦ ‖U_seq m - V_lp‖ ^ 2) atTop (nhds (0 ^ 2)) :=
        hnorm.pow 2
      simpa only [zero_pow two_ne_zero, norm_sub_rev] using hsq
    refine h1.congr fun m ↦ ?_
    rw [norm_sq_eq_integral_L2]
    have hcoe : ⇑(V_lp - U_seq m) =ᵐ[volume] fun x ↦ v x - u (ε_seq m) x := by
      filter_upwards [Lp.coeFn_sub V_lp (U_seq m), hv_ae,
        (hu_props (hε_pos m)).2.coeFn_toLp] with x hs hvx hux
      rw [hs, Pi.sub_apply, ← hvx, hux]
    exact integral_congr_ae (hcoe.mono fun x hx ↦ by dsimp only; rw [hx])
  have hv_sq_lim : Tendsto (fun m : ℕ ↦ ∫ x, u (ε_seq m) x ^ 2) atTop (nhds (∫ x, v x ^ 2)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ‖U_seq m‖ ^ 2) atTop (nhds (‖V_lp‖ ^ 2)) :=
      (hV_lim.norm).pow 2
    have hV_sq : ‖V_lp‖ ^ 2 = ∫ x, v x ^ 2 := by
      rw [norm_sq_eq_integral_L2]
      exact integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hV_sq] at h1
    refine h1.congr fun m ↦ ?_
    rw [norm_sq_eq_integral_L2]
    exact integral_congr_ae ((hu_props (hε_pos m)).2.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hv_inner_lim : Tendsto (fun m : ℕ ↦ ∫ x, f x * u (ε_seq m) x) atTop
      (nhds (∫ x, f x * v x)) := by
    have h1 : Tendsto (fun m : ℕ ↦ inner ℝ (hf_l2.toLp f) (U_seq m)) atTop
        (nhds (inner ℝ (hf_l2.toLp f) V_lp)) :=
      ((innerSL ℝ (hf_l2.toLp f)).continuous.tendsto V_lp).comp hV_lim
    have hV_in : inner ℝ (hf_l2.toLp f) V_lp = ∫ x, f x * v x := by
      rw [inner_eq_integral_L2]
      refine integral_congr_ae ?_
      filter_upwards [hf_l2.coeFn_toLp, hv_ae] with x hfx hvx
      rw [hfx, ← hvx]
    rw [hV_in] at h1
    refine h1.congr fun m ↦ ?_
    rw [inner_eq_integral_L2]
    refine integral_congr_ae ?_
    filter_upwards [hf_l2.coeFn_toLp, (hu_props (hε_pos m)).2.coeFn_toLp] with x hfx hux
    rw [hfx, hux]
  have hv_trunc_le : ∀ n : ℕ,
      (1 / 2 : ℝ) * (∫ x, ∫ y, (v x - v y) ^ 2 * K (ε_seq n) x y) ≤
        A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x := fun n ↦ by
    have hEn_v := integral_sq_sub_mul_kernel_le (hK (ε_seq n) (hε_pos n)) hv_meas hv_l2
    have hdelta : ∀ δ > 0, (1 / 2 : ℝ) * (∫ x, ∫ y, (v x - v y) ^ 2 * K (ε_seq n) x y) ≤
        (1 + δ) * (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x) := fun δ hδ ↦ by
      have hbd : ∀ m ≥ n,
          (1 / 2 : ℝ) * (∫ x, ∫ y, (v x - v y) ^ 2 * K (ε_seq n) x y) ≤
            (1 + δ) * (a_seq m - lam * (∫ x, u (ε_seq m) x ^ 2) +
              2 * ∫ x, f x * u (ε_seq m) x) +
            (1 + δ⁻¹) * (2 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2) := fun m hmn ↦ by
        have hEn_um := integral_sq_sub_mul_kernel_le (hK (ε_seq n) (hε_pos n))
          (hu_props (hε_pos m)).1 (hu_props (hε_pos m)).2
        have hEm_um := integral_sq_sub_mul_kernel_le (hK (ε_seq m) (hε_pos m))
          (hu_props (hε_pos m)).1 (hu_props (hε_pos m)).2
        have hEn_diff := integral_sq_sub_mul_kernel_le (hK (ε_seq n) (hε_pos n))
          (hv_meas.sub (hu_props (hε_pos m)).1) (hv_l2.sub (hu_props (hε_pos m)).2)
        have htri_E : ∫ x, ∫ y, (v x - v y) ^ 2 * K (ε_seq n) x y ≤
            (1 + δ) * (∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq n) x y) +
            (1 + δ⁻¹) * (∫ x, ∫ y, ((v - u (ε_seq m)) x - (v - u (ε_seq m)) y) ^ 2 *
              K (ε_seq n) x y) := by
          rw [← integral_prod _ hEn_v.1, ← integral_prod _ hEn_um.1, ← integral_prod _ hEn_diff.1,
            ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hEn_um.1.const_mul _) (hEn_diff.1.const_mul _)]
          refine integral_mono hEn_v.1 ((hEn_um.1.const_mul _).add (hEn_diff.1.const_mul _))
            fun ⟨x, y⟩ ↦ ?_
          simp only [Pi.sub_apply]
          have hsq : (v x - v y) ^ 2 ≤ (1 + δ) * (u (ε_seq m) x - u (ε_seq m) y) ^ 2 +
              (1 + δ⁻¹) * ((v x - u (ε_seq m) x) - (v y - u (ε_seq m) y)) ^ 2 := by
            have h1 : 0 ≤ (δ * (u (ε_seq m) x - u (ε_seq m) y) -
                ((v x - u (ε_seq m) x) - (v y - u (ε_seq m) y))) ^ 2 := sq_nonneg _
            have h2 : δ * (v x - v y) ^ 2 ≤
                δ * ((1 + δ) * (u (ε_seq m) x - u (ε_seq m) y) ^ 2 +
                  (1 + δ⁻¹) * ((v x - u (ε_seq m) x) - (v y - u (ε_seq m) y)) ^ 2) := by
              have hinv : δ * (1 + δ⁻¹) = δ + 1 := by field_simp [hδ.ne']
              have hexp : δ * ((1 + δ) * (u (ε_seq m) x - u (ε_seq m) y) ^ 2 +
                  (1 + δ⁻¹) * ((v x - u (ε_seq m) x) - (v y - u (ε_seq m) y)) ^ 2) -
                  δ * (v x - v y) ^ 2 =
                  (δ * (u (ε_seq m) x - u (ε_seq m) y) -
                    ((v x - u (ε_seq m) x) - (v y - u (ε_seq m) y))) ^ 2 := by
                rw [mul_add, ← mul_assoc, ← mul_assoc, hinv]; ring
              linarith only [h1, hexp]
            exact le_of_mul_le_mul_left h2 hδ
          exact (mul_le_mul_of_nonneg_right hsq
            ((hK (ε_seq n) (hε_pos n)).nonneg x y)).trans_eq (by ring)
        have hmono_E : ∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq n) x y ≤
            ∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq m) x y := by
          rw [← integral_prod _ hEn_um.1, ← integral_prod _ hEm_um.1]
          exact integral_mono hEn_um.1 hEm_um.1 fun ⟨x, y⟩ ↦
            mul_le_mul_of_nonneg_left (truncJumpKernel_anti hadm (hε_anti hmn) x y) (sq_nonneg _)
        have hEm_eq : (1 / 2 : ℝ) *
              (∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq m) x y) =
            a_seq m - lam * (∫ x, u (ε_seq m) x ^ 2) + 2 * ∫ x, f x * u (ε_seq m) x := by
          dsimp only [a_seq, Jε]; ring
        have hdiff_bd : ∫ x, ∫ y, ((v - u (ε_seq m)) x - (v - u (ε_seq m)) y) ^ 2 *
              K (ε_seq n) x y ≤
            4 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2 := by
          simpa only [Pi.sub_apply] using hEn_diff.2
        have hpos1 : (0 : ℝ) ≤ 1 + δ := by positivity
        have hpos2 : (0 : ℝ) ≤ 1 + δ⁻¹ := by positivity
        have hmul1 := mul_le_mul_of_nonneg_left hmono_E hpos1
        have hmul2 := mul_le_mul_of_nonneg_left hdiff_bd hpos2
        have hstep : (1 / 2 : ℝ) * (∫ x, ∫ y, (v x - v y) ^ 2 * K (ε_seq n) x y) ≤
            (1 / 2 : ℝ) * ((1 + δ) *
              (∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq m) x y)) +
            (1 / 2 : ℝ) * ((1 + δ⁻¹) *
              (4 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2)) := by
          linarith only [htri_E, hmul1, hmul2]
        have heq1 : (1 / 2 : ℝ) * ((1 + δ) *
              (∫ x, ∫ y, (u (ε_seq m) x - u (ε_seq m) y) ^ 2 * K (ε_seq m) x y)) =
            (1 + δ) * (a_seq m - lam * (∫ x, u (ε_seq m) x ^ 2) +
              2 * ∫ x, f x * u (ε_seq m) x) := by
          rw [← hEm_eq]; ring
        have heq2 : (1 / 2 : ℝ) * ((1 + δ⁻¹) *
              (4 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2)) =
            (1 + δ⁻¹) * (2 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2) := by ring
        linarith only [hstep, heq1, heq2]
      have hlim_rhs : Tendsto (fun m : ℕ ↦
            (1 + δ) * (a_seq m - lam * (∫ x, u (ε_seq m) x ^ 2) +
              2 * ∫ x, f x * u (ε_seq m) x) +
            (1 + δ⁻¹) * (2 * Λ (ε_seq n) * ∫ x, (v x - u (ε_seq m) x) ^ 2))
          atTop (nhds ((1 + δ) * (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x) +
            (1 + δ⁻¹) * (2 * Λ (ε_seq n) * 0))) :=
        (((ha_lim.sub (hv_sq_lim.const_mul lam)).add (hv_inner_lim.const_mul 2)).const_mul _).add
          ((hv_diff_lim.const_mul (2 * Λ (ε_seq n))).const_mul _)
      rw [mul_zero, mul_zero, add_zero] at hlim_rhs
      exact ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨n, hbd⟩)
    have hlim_d : Tendsto (fun δ : ℝ ↦
        (1 + δ) * (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x))
        (nhdsWithin 0 (Ioi 0))
        (nhds (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x)) := by
      have h1 : Tendsto (fun δ : ℝ ↦ (1 : ℝ) + δ) (nhdsWithin 0 (Ioi 0)) (nhds ((1 : ℝ) + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      have h2 := h1.mul_const (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x)
      simpa only [add_zero, one_mul] using h2
    exact ge_of_tendsto hlim_d (eventually_nhdsWithin_of_forall fun δ hδ ↦ hdelta δ hδ)
  obtain ⟨hv_dom, hv_form_le⟩ := mem_dirichletDomain_and_form_le_of_truncJumpKernel_le hadm hK
    hv_meas hv_l2 (B := 2 * (A - lam * (∫ x, v x ^ 2) + 2 * ∫ x, f x * v x))
    fun n ↦ by linarith only [hv_trunc_le n]
  have hJv_le_A : Jfull v ≤ A := by
    dsimp only [Jfull]; linarith only [hv_form_le]
  have hA_eq : A = Jfull u_star := by
    have h1 := hu_var v hv_l2 hv_dom
    have hnn : 0 ≤ lam * ∫ x, (v x - u_star x) ^ 2 :=
      mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
    change lam * ∫ x, (v x - u_star x) ^ 2 ≤ Jfull v - Jfull u_star at h1
    linarith only [h1, hnn, hJv_le_A, hA_le]
  rw [Metric.tendsto_nhds]
  intro η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  have ha_lim' : Tendsto a_seq atTop (nhds (Jfull u_star)) := hA_eq ▸ ha_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_lim') (lam * η) (by positivity)
  refine ⟨ε_seq N, hε_pos N, fun ε hε_dist (hε_pos' : 0 < ε) ↦ ?_⟩
  have hε_lt : ε < ε_seq N := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos'] at hε_dist; exact hε_dist
  have h1 := hdiff_star hε_pos'
  have h2 : a_seq N ≤ Jε ε (u ε) := by
    have h3 := ha_anti hε_pos' hε_lt.le
    have hnn : 0 ≤ lam * ∫ x, (u ε x - u (ε_seq N) x) ^ 2 :=
      mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
    change lam * ∫ x, (u ε x - u (ε_seq N) x) ^ 2 ≤ Jε ε (u ε) - a_seq N at h3
    linarith only [h3, hnn]
  have h3 : Jfull u_star - a_seq N < lam * η := by
    have := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  have h4 : ∫ x, (u_star x - u ε x) ^ 2 < η := by
    have hmul : lam * ∫ x, (u_star x - u ε x) ^ 2 < lam * η := by linarith only [h1, h2, h3]
    exact lt_of_mul_lt_mul_left hmul hlam.le
  have heq_ae : ∫ x, (u ε x - ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) ^ 2 =
      ∫ x, (u_star x - u ε x) ^ 2 := by
    refine integral_congr_ae (hu_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [← hx]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), heq_ae]
  exact h4

/-- Convergence of $L^2(\mathbb{R}^d)$ inner products of the truncated-kernel resolvents
$\langle g, R_\lambda^{K_\varepsilon} f \rangle \to \langle g, R_\lambda f \rangle$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_integral_mul_kernelResolvent_truncJumpKernel
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {C_J lam M : ℝ}
    (hlam : 0 < lam)
    (hK : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume)
    (hg_l2 : MemLp g 2 volume) :
    let hf_res : MemLp f 2 (volume.restrict Set.univ) := by
      simpa only [Measure.restrict_univ] using memLp_two_of_bdd_integrable hf_meas hf_bdd hf_int
    Tendsto (fun ε : ℝ ↦ ∫ x, g x *
        kernelResolvent (truncJumpKernel β α ψ κ ε) (C_J / stableLikeScale β α ε) lam f x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x, g x * ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x)) := by
  intro hf_res
  have hsq_lim := tendsto_kernelResolvent_truncJumpKernel hsys hlam hK hf_meas hf_bdd hf_int
  have hres_l2 : MemLp (⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res)) 2 volume := by
    simpa only [Measure.restrict_univ] using
      Lp.memLp (subMarkovResolventLp hsys isOpen_univ lam hf_res)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun ε : ℝ ↦ Real.sqrt (∫ x, g x ^ 2) *
      Real.sqrt (∫ x, (kernelResolvent (truncJumpKernel β α ψ κ ε)
        (C_J / stableLikeScale β α ε) lam f x -
        ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp hsq_lim).const_mul
      (Real.sqrt (∫ x, g x ^ 2))
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
  obtain ⟨hm, hbdd, hint, _⟩ := kernelResolvent_props (hK ε hε) hlam hf_meas hf_bdd hf_int
  have hu_l2 : MemLp (kernelResolvent (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε) lam f) 2 volume :=
    memLp_two_of_bdd_integrable hm hbdd hint
  rw [Real.norm_eq_abs]
  have hsub : (∫ x, g x * kernelResolvent (truncJumpKernel β α ψ κ ε)
        (C_J / stableLikeScale β α ε) lam f x) -
      (∫ x, g x * ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) =
      ∫ x, g x * (kernelResolvent (truncJumpKernel β α ψ κ ε)
        (C_J / stableLikeScale β α ε) lam f x -
        ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) := by
    have h1 : Integrable (fun x ↦ g x * kernelResolvent (truncJumpKernel β α ψ κ ε)
        (C_J / stableLikeScale β α ε) lam f x) volume := hg_l2.integrable_mul hu_l2
    have h2 : Integrable (fun x ↦ g x *
        ⇑(subMarkovResolventLp hsys isOpen_univ lam hf_res) x) volume :=
      hg_l2.integrable_mul hres_l2
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsub]
  exact abs_integral_mul_le_sqrt_L2 hg_l2 (hu_l2.sub hres_l2)

end TruncatedResolventLimit

end ProbabilityTheory

end
