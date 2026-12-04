module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpBallProxy
import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormDensity

/-!
# Small-Time Ball Survival Lower Bound

This file proves the uniform scale-invariant small-time ball survival lower bound
(`ProbabilityTheory.exists_smallTime_ball_survival_ge_half`): there exists a constant $c_1 > 0$
such that for all $r > 0$, all $t \in (0, c_1 \Phi_{\beta,\alpha}(r)]$, all $y_0 \in \mathbb{R}^d$,
and all $x \in B(y_0, r/2)$,
$$\frac{1}{2} \le \mathrm{survivalProb}\,(p_{B(y_0, r)})\,B(y_0, r)\,t\,x.$$

Using the continuous-time dyadic Trotter survival proxy `ballSurvLim` from `JumpBallProxy`,
we prove variational resolvent identification showing $\int_B v(t) = \int_B P_t^B \mathbf{1}_B$
for all $t > 0$ via `tendsto_of_antitone_of_tendsto_laplace`, and then upgrade the resulting a.e.
bound to every point of $B(y_0, r/2)$ using continuity of `survivalProb` on bounded open balls.
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

section BallSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### Ball Dirichlet Quotient Extension and Variational Resolvent Identification -/

/-- Extension of the Dirichlet quotient upper bound from $C_c^{\mathrm{Lip}}(B(y_0, r))$ to every
$w \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ vanishing a.e. outside $B(y_0, r)$. -/
private lemma inv_mul_integral_mul_sub_subMarkovOp_ball_le_dirichletForm
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_l2 : MemLp w 2 volume)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_zero : ∀ᵐ x ∂volume, x ∉ Metric.ball y₀ r → w x = 0) {h : ℝ} (hh : 0 < h) :
    h⁻¹ * ∫ x in Metric.ball y₀ r, w x *
        (w x - subMarkovOp (Metric.ball y₀ r) (pD (Metric.ball y₀ r)) h w volume x) ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  have hB : IsOpen B := Metric.isOpen_ball
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hw_B : MemLp w 2 (volume.restrict B) := hw_l2.restrict B
  have hPh_cont : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g 2 (volume.restrict B) →
      |(∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x)) -
        (∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x))| ≤
        2 * Real.sqrt (∫ x in B, (w x - g x) ^ 2) *
          (Real.sqrt (∫ x in B, w x ^ 2) + Real.sqrt (∫ x in B, g x ^ 2)) := fun {g} hg_B ↦ by
    have hPw_B : MemLp (subMarkovOp B (pD B) h w volume) 2 (volume.restrict B) :=
      (memLp_two_subMarkovOp_and_le hpB h hw_B).1
    have hPg_B : MemLp (subMarkovOp B (pD B) h g volume) 2 (volume.restrict B) :=
      (memLp_two_subMarkovOp_and_le hpB h hg_B).1
    have hdiff : (∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x)) -
        (∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x)) =
        ∫ x in B, (w x - g x) * ((w x - subMarkovOp B (pD B) h w volume x) +
          (g x - subMarkovOp B (pD B) h g volume x)) := by
      have hsym : ∫ x in B, g x * subMarkovOp B (pD B) h w volume x =
          ∫ x in B, w x * subMarkovOp B (pD B) h g volume x := by
        simpa only [mul_comm] using integral_mul_subMarkovOp_eq hpB h hg_B hw_B
      have hww : IntegrableOn (fun x ↦ w x * w x) B volume := hw_B.integrable_mul hw_B
      have hgg : IntegrableOn (fun x ↦ g x * g x) B volume := hg_B.integrable_mul hg_B
      have hwPw : IntegrableOn (fun x ↦ w x * subMarkovOp B (pD B) h w volume x) B volume :=
        hw_B.integrable_mul hPw_B
      have hgPg : IntegrableOn (fun x ↦ g x * subMarkovOp B (pD B) h g volume x) B volume :=
        hg_B.integrable_mul hPg_B
      have hwPg : IntegrableOn (fun x ↦ w x * subMarkovOp B (pD B) h g volume x) B volume :=
        hw_B.integrable_mul hPg_B
      have hgPw : IntegrableOn (fun x ↦ g x * subMarkovOp B (pD B) h w volume x) B volume :=
        hg_B.integrable_mul hPw_B
      have hL1 : ∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x) =
          (∫ x in B, w x * w x) - ∫ x in B, w x * subMarkovOp B (pD B) h w volume x := by
        rw [show (fun x ↦ w x * (w x - subMarkovOp B (pD B) h w volume x)) =
          fun x ↦ w x * w x - w x * subMarkovOp B (pD B) h w volume x by ext x; ring]
        exact integral_sub hww hwPw
      have hL2 : ∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x) =
          (∫ x in B, g x * g x) - ∫ x in B, g x * subMarkovOp B (pD B) h g volume x := by
        rw [show (fun x ↦ g x * (g x - subMarkovOp B (pD B) h g volume x)) =
          fun x ↦ g x * g x - g x * subMarkovOp B (pD B) h g volume x by ext x; ring]
        exact integral_sub hgg hgPg
      have hR : ∫ x in B, (w x - g x) * ((w x - subMarkovOp B (pD B) h w volume x) +
          (g x - subMarkovOp B (pD B) h g volume x)) =
          ((∫ x in B, w x * w x) - ∫ x in B, g x * g x) -
            ((∫ x in B, w x * subMarkovOp B (pD B) h w volume x) -
              ∫ x in B, g x * subMarkovOp B (pD B) h g volume x) +
            ((∫ x in B, g x * subMarkovOp B (pD B) h w volume x) -
              ∫ x in B, w x * subMarkovOp B (pD B) h g volume x) := by
        have hfun : (fun x ↦ (w x - g x) * ((w x - subMarkovOp B (pD B) h w volume x) +
            (g x - subMarkovOp B (pD B) h g volume x))) =
            fun x ↦ ((w x * w x - g x * g x) -
              (w x * subMarkovOp B (pD B) h w volume x -
                g x * subMarkovOp B (pD B) h g volume x)) +
              (g x * subMarkovOp B (pD B) h w volume x -
                w x * subMarkovOp B (pD B) h g volume x) := by ext x; ring
        have h1 : IntegrableOn (fun x ↦ w x * w x - g x * g x) B volume := hww.sub hgg
        have h2 : IntegrableOn (fun x ↦ w x * subMarkovOp B (pD B) h w volume x -
            g x * subMarkovOp B (pD B) h g volume x) B volume := hwPw.sub hgPg
        have h3 : IntegrableOn (fun x ↦ g x * subMarkovOp B (pD B) h w volume x -
            w x * subMarkovOp B (pD B) h g volume x) B volume := hgPw.sub hwPg
        have h12 : IntegrableOn (fun x ↦ (w x * w x - g x * g x) -
            (w x * subMarkovOp B (pD B) h w volume x -
              g x * subMarkovOp B (pD B) h g volume x)) B volume := h1.sub h2
        rw [hfun, integral_add h12 h3, integral_sub h1 h2, integral_sub hww hgg,
          integral_sub hwPw hgPg, integral_sub hgPw hwPg]
      linarith
    rw [hdiff]
    have hcs : |∫ x in B, (w x - g x) * ((w x - subMarkovOp B (pD B) h w volume x) +
        (g x - subMarkovOp B (pD B) h g volume x))| ≤
        Real.sqrt (∫ x in B, (w x - g x) ^ 2) *
          Real.sqrt (∫ x in B, ((w x - subMarkovOp B (pD B) h w volume x) +
            (g x - subMarkovOp B (pD B) h g volume x)) ^ 2) := by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        abs_integral_mul_le_sqrt_L2 (hw_B.sub hg_B) ((hw_B.sub hPw_B).add (hg_B.sub hPg_B))
    refine hcs.trans ?_
    have hnorm_sum : Real.sqrt (∫ x in B, ((w x - subMarkovOp B (pD B) h w volume x) +
        (g x - subMarkovOp B (pD B) h g volume x)) ^ 2) ≤
        2 * (Real.sqrt (∫ x in B, w x ^ 2) + Real.sqrt (∫ x in B, g x ^ 2)) := by
      have h1 : ‖(hw_B.sub hPw_B).toLp _ + (hg_B.sub hPg_B).toLp _‖ ≤
          ‖hw_B.toLp w‖ + ‖hPw_B.toLp _‖ + (‖hg_B.toLp g‖ + ‖hPg_B.toLp _‖) :=
        (norm_add_le _ _).trans (by
          rw [MemLp.toLp_sub hw_B hPw_B, MemLp.toLp_sub hg_B hPg_B]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      have hL : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 (volume.restrict B)),
          ‖hv.toLp v‖ = Real.sqrt (∫ x in B, v x ^ 2) := fun {v} hv ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (hv.toLp v)), norm_sq_eq_integral_L2]
        congr 1; exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      have hPw_le : ‖hPw_B.toLp _‖ ≤ ‖hw_B.toLp w‖ := by
        rw [hL hPw_B, hL hw_B]
        exact Real.sqrt_le_sqrt (memLp_two_subMarkovOp_and_le hpB h hw_B).2
      have hPg_le : ‖hPg_B.toLp _‖ ≤ ‖hg_B.toLp g‖ := by
        rw [hL hPg_B, hL hg_B]
        exact Real.sqrt_le_sqrt (memLp_two_subMarkovOp_and_le hpB h hg_B).2
      have hlhs : Real.sqrt (∫ x in B, ((w x - subMarkovOp B (pD B) h w volume x) +
          (g x - subMarkovOp B (pD B) h g volume x)) ^ 2) =
          ‖(hw_B.sub hPw_B).toLp _ + (hg_B.sub hPg_B).toLp _‖ := by
        rw [← MemLp.toLp_add, hL ((hw_B.sub hPw_B).add (hg_B.sub hPg_B))]
        simp only [Pi.sub_apply, Pi.add_apply]
      rw [hlhs]; linarith [hL hw_B, hL hg_B]
    have hmul := mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg (∫ x in B, (w x - g x) ^ 2))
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
  obtain ⟨K, g, hg_supp, hg_lip, hg_in_B, hg_dom, hg_l2_diff, hg_E_diff⟩ :=
    exists_lipschitz_hasCompactSupport_tsupport_subset_ball_l2_and_dirichlet_sub_le
      hsys.admissible hr hw_l2 hw_dom hw_zero hη
  have hg_l2 : MemLp g 2 volume := hg_lip.continuous.memLp_of_hasCompactSupport hg_supp
  have hg_B : MemLp g 2 (volume.restrict B) := hg_l2.restrict B
  have hg_quot : h⁻¹ * ∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x) ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g :=
    hsys.inv_mul_integral_mul_sub_subMarkovOp_le_dirichletForm hB hg_supp hg_lip hg_in_B hh
  have hdiff_B : ∫ x in B, (w x - g x) ^ 2 ≤ ∫ x, (w x - g x) ^ 2 := by
    have hsq := (memLp_two_iff_integrable_sq (hw_l2.sub hg_l2).aestronglyMeasurable).mp
      (hw_l2.sub hg_l2)
    have h1 := setIntegral_mono_set hsq.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
      (Eventually.of_forall (subset_univ B))
    rwa [Measure.restrict_univ] at h1
  have hdiff_sqrt : Real.sqrt (∫ x in B, (w x - g x) ^ 2) ≤ ε * h / (16 * M_w) := by
    have h1 : ∫ x in B, (w x - g x) ^ 2 ≤ (ε * h / (16 * M_w)) ^ 2 :=
      hdiff_B.trans (hg_l2_diff.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc Real.sqrt (∫ x in B, (w x - g x) ^ 2)
        ≤ Real.sqrt ((ε * h / (16 * M_w)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε * h / (16 * M_w) := Real.sqrt_sq (by positivity)
  have hwB_le : Real.sqrt (∫ x in B, w x ^ 2) ≤ M_w := by
    have h1 : ∫ x in B, w x ^ 2 ≤ ∫ x, w x ^ 2 := by
      have hsq := (memLp_two_iff_integrable_sq hw_l2.aestronglyMeasurable).mp hw_l2
      have h2 := setIntegral_mono_set hsq.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
        (Eventually.of_forall (subset_univ B))
      rwa [Measure.restrict_univ] at h2
    exact (Real.sqrt_le_sqrt h1).trans (by dsimp only [M_w]; linarith)
  have hgB_le : Real.sqrt (∫ x in B, g x ^ 2) ≤ M_w := by
    have h1 : ∫ x in B, g x ^ 2 ≤ ∫ x, g x ^ 2 := by
      have hsq := (memLp_two_iff_integrable_sq hg_l2.aestronglyMeasurable).mp hg_l2
      have h2 := setIntegral_mono_set hsq.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
        (Eventually.of_forall (subset_univ B))
      rwa [Measure.restrict_univ] at h2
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
    have hsub1 : Real.sqrt (∫ x, (w x - g x) ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (hg_l2_diff.trans (min_le_left _ _))).trans_eq Real.sqrt_one
    exact (Real.sqrt_le_sqrt h1).trans (by dsimp only [M_w]; linarith)
  have hQ_diff : h⁻¹ * ((∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x)) -
      (∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x))) ≤ ε / 2 := by
    have h1 := (le_abs_self _).trans (hPh_cont hg_B)
    have h2 : 2 * Real.sqrt (∫ x in B, (w x - g x) ^ 2) *
          (Real.sqrt (∫ x in B, w x ^ 2) + Real.sqrt (∫ x in B, g x ^ 2)) ≤
        2 * (ε * h / (16 * M_w)) * (2 * M_w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiff_sqrt (by norm_num))
        (by linarith) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    have h3 : h⁻¹ * (2 * (ε * h / (16 * M_w)) * (2 * M_w)) = ε / 4 := by
      field_simp [hh.ne', hM_w.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hh.le)
    linarith
  have hE_g_le : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g g ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w + ε / 2 := by
    have hJ_nn : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        0 ≤ stableLikeJumpKernel β α ψ κ z.1 z.2 := fun z ↦
      stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff z.1 z.2
    have hsub_dom : (fun x ↦ w x - g x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      rw [mem_nonlocalEuclideanDirichletDomain_iff, univ_prod_univ, integrableOn_univ]
      refine ⟨hw_dom.1.sub hg_dom.1, ?_⟩
      have hwi := hw_dom.2
      have hgi := hg_dom.2
      rw [univ_prod_univ, integrableOn_univ] at hwi hgi
      refine ((hwi.add hgi).const_mul 2).mono'
        (((((hw_dom.1.sub hg_dom.1).comp measurable_fst).sub
          ((hw_dom.1.sub hg_dom.1).comp measurable_snd)).pow_const 2).mul
          (measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
            hsys.admissible.hasEllipticHolderJumpCoeff)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn z))]
      have hsq : ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 ≤
          2 * ((w z.1 - w z.2) ^ 2 + (g z.1 - g z.2) ^ 2) := by
        nlinarith [sq_nonneg ((w z.1 - w z.2) + (g z.1 - g z.2))]
      calc ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2
          ≤ 2 * ((w z.1 - w z.2) ^ 2 + (g z.1 - g z.2) ^ 2) *
              stableLikeJumpKernel β α ψ κ z.1 z.2 := mul_le_mul_of_nonneg_right hsq (hJ_nn z)
        _ = 2 * ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 +
              (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) := by ring
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 ≤
        (1 + δ) * ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) +
        (1 + δ⁻¹) * (((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2) := fun z ↦ by
      have hab : (g z.1 - g z.2) ^ 2 ≤ (1 + δ) * (w z.1 - w z.2) ^ 2 +
          (1 + δ⁻¹) * ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 := by
        let a : ℝ := w z.1 - w z.2
        let b : ℝ := (w z.1 - g z.1) - (w z.2 - g z.2)
        have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
        have hsdi : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hsd]
        have hprod : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
        have hsq : 0 ≤ δ * a ^ 2 + 2 * (a * b) + δ⁻¹ * b ^ 2 := by
          have h0 := sq_nonneg (Real.sqrt δ * a + (Real.sqrt δ)⁻¹ * b)
          have hexp : (Real.sqrt δ * a + (Real.sqrt δ)⁻¹ * b) ^ 2 =
              Real.sqrt δ ^ 2 * a ^ 2 + 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (a * b) +
                (Real.sqrt δ)⁻¹ ^ 2 * b ^ 2 := by ring
          rw [hexp, hsd, hsdi, hprod] at h0
          linarith
        have hlin : g z.1 - g z.2 = a - b := by dsimp only [a, b]; ring
        rw [hlin]
        change (a - b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2
        have hdiff : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a - b) ^ 2 =
            δ * a ^ 2 + 2 * (a * b) + δ⁻¹ * b ^ 2 := by ring
        linarith
      calc (g z.1 - g z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2
          ≤ ((1 + δ) * (w z.1 - w z.2) ^ 2 +
              (1 + δ⁻¹) * ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2) *
              stableLikeJumpKernel β α ψ κ z.1 z.2 := mul_le_mul_of_nonneg_right hab (hJ_nn z)
        _ = _ := by ring
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hg_dom,
      nonlocalEuclideanDirichletForm_self_eq_integral_prod hw_dom, univ_prod_univ,
      Measure.restrict_univ]
    have hE_diff_eq : ∫ z, ((w z.1 - g z.1) - (w z.2 - g z.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ w x - g x) (fun x ↦ w x - g x) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hsub_dom, univ_prod_univ,
        Measure.restrict_univ]
    have hwi := hw_dom.2
    have hgi := hg_dom.2
    have hsi := hsub_dom.2
    rw [univ_prod_univ, integrableOn_univ] at hwi hgi hsi
    have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + δ) * ((w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) := hwi.const_mul (1 + δ)
    have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + δ⁻¹) * (((w q.1 - g q.1) - (w q.2 - g q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) := hsi.const_mul (1 + δ⁻¹)
    have h12 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + δ) * ((w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
          (1 + δ⁻¹) * (((w q.1 - g q.1) - (w q.2 - g q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) := h1.add h2
    have hint_le := integral_mono hgi h12 hpt
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hE_diff_eq] at hint_le
    have hEw_ge : nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w ≤ E_w ^ 2 := by
      have h1 : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w) ≤ E_w := by
        dsimp only [E_w]; linarith
      calc nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w
          = Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w) ^ 2 :=
            (Real.sq_sqrt hE_nn).symm
        _ ≤ E_w ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hδE : δ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w ≤ ε / 8 := by
      calc δ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w
          ≤ δ * E_w ^ 2 := mul_le_mul_of_nonneg_left hEw_ge hδ.le
        _ = ε / 8 := by dsimp only [δ]; field_simp [hE_w.ne']
    have hη_bd : (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ w x - g x) (fun x ↦ w x - g x) ≤ ε / 4 := by
      have h1 : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ w x - g x) (fun x ↦ w x - g x) ≤ ε / (4 * (1 + δ⁻¹)) :=
        hg_E_diff.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpos : 0 < 1 + δ⁻¹ := by positivity
      calc (1 + δ⁻¹) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (fun x ↦ w x - g x) (fun x ↦ w x - g x)
          ≤ (1 + δ⁻¹) * (ε / (4 * (1 + δ⁻¹))) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ε / 4 := by field_simp [hpos.ne']
    have hEw_eq : ∫ z, (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2
          ∂(volume.prod volume) = nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hw_dom, univ_prod_univ,
        Measure.restrict_univ]
    rw [hEw_eq] at hint_le ⊢
    linarith
  have hrew : h⁻¹ * ∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x) =
      h⁻¹ * ((∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x)) -
        (∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x))) +
        h⁻¹ * ∫ x in B, g x * (g x - subMarkovOp B (pD B) h g volume x) := by ring
  linarith

/-- Identification of the continuous-time dyadic Trotter survival proxy with the killed ball
survival probability: $\int_B v_B(t, x)\,dx = \int_B \mathrm{survivalProb}\,(p_B)\,B\,t\,x\,dx$
for every $t > 0$. -/
private lemma integral_ballSurvLim_eq_integral_survivalProb
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in Metric.ball y₀ r, ballSurvLim p (Metric.ball y₀ r) t x =
      ∫ x in Metric.ball y₀ r,
        survivalProb (pD (Metric.ball y₀ r)) (Metric.ball y₀ r) t x volume := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  have hB : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hB.measurableSet
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hprops := ballSurvLim_props hp hBm
  have hfin_B : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBfin]⟩
  have h1_B : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict B) :=
    memLp_const 1
  -- Step 1: For every λ > 0, ∫_B R_λ^{v} 1_B = ∫_B R_λ^B 1_B
  have hlap_eq : ∀ lam : ℝ, 0 < lam →
      ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * (∫ x in B, ballSurvLim p B s x) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) *
          (∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x) := fun lam hlam ↦ by
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ballSurvLim p B s x
    have hu_meas : Measurable u :=
      (((Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_fst).neg)).mul
        hprops.1).stronglyMeasurable.integral_prod_left.measurable)
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x)
    have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s))) (Ioi 0) volume := by
      have h1 := integrableOn_exp_mul_Ioi (show -lam < 0 by linarith) 0
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only; congr 1; ring
    have hexp_val : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) = lam⁻¹ := by
      have h1 := integral_exp_mul_Ioi (show -lam < 0 by linarith) 0
      rw [mul_zero, Real.exp_zero] at h1
      rw [show (-1 : ℝ) / -lam = lam⁻¹ by field_simp [hlam.ne']] at h1
      refine (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans h1
      congr 1; ring
    have hu_le : ∀ x, u x ≤ lam⁻¹ := fun x ↦ by
      rw [← hexp_val]
      refine setIntegral_mono_on
        (hexp_int.mono' (((Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).neg)).mul
          (hprops.1.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
          (ae_of_all _ fun s ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x))]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 s x)))
        hexp_int measurableSet_Ioi fun s _ ↦
          mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 s x)
    have hu_zero : ∀ x ∉ B, u x = 0 := fun x hx ↦ by
      dsimp only [u]
      simp_rw [hprops.2.2.2.1 _ x hx, mul_zero, integral_zero]
    let w : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator u
    have hw_eq_u : w = u := funext fun x ↦ by
      dsimp only [w]
      by_cases hx : x ∈ B
      · exact Set.indicator_of_mem hx u
      · rw [Set.indicator_of_notMem hx, hu_zero x hx]
    have hw_int : Integrable w volume := by
      refine ((integrable_indicator_iff hBm).mpr
        ((integrableOn_const hBfin.ne (C := (1 : ℝ))).const_mul lam⁻¹)).mono'
        (hu_meas.indicator hBm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      dsimp only [w]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_of_nonneg (hu_nn x),
          mul_one]
        exact hu_le x
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
    have hw_bdd : ∀ x, |w x| ≤ lam⁻¹ := fun x ↦ by
      rw [hw_eq_u, abs_of_nonneg (hu_nn x)]; exact hu_le x
    have hw_l2 : MemLp w 2 volume := memLp_two_of_bdd_integrable (hw_eq_u ▸ hu_meas) hw_bdd hw_int
    have hw_B : MemLp w 2 (volume.restrict B) := hw_l2.restrict B
    -- Key dyadic-step pointwise upper bound on u(x) - P_h w(x)
    have hstep_pt : ∀ m : ℕ, ∀ x ∈ B,
        let h : ℝ := (2 : ℝ)⁻¹ ^ m
        u x - subMarkovOp Set.univ p h w volume x ≤
          -(lam * h) * u x + h * Real.exp (lam * h) := fun m x hx ↦ by
      intro h
      have hh : 0 < h := by dsimp only [h]; positivity
      have hprod_int : Integrable (Function.uncurry fun s y ↦
          Real.exp (-(lam * s)) * (p h x y * ballSurvLim p B s y))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
        have hdom : Integrable (Function.uncurry fun s y ↦ Real.exp (-(lam * s)) * p h x y)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) :=
          hexp_int.mul_prod ((hp.integrableOn_slice hh x).mono_set (subset_univ B))
        refine hdom.mono' (((Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_fst).neg)).mul
          (((hp.measurable_slice hh x).comp measurable_snd).mul hprops.1))).aestronglyMeasurable
          (ae_of_all _ fun ⟨s, y⟩ ↦ ?_)
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (hp.nonneg hh x y) (hprops.2.1 s y)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hp.nonneg hh x y) (hprops.2.2.1 s y)) (Real.exp_pos _).le
      have hPh_ge : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ballSurvLim p B (s + h) x ≤
          subMarkovOp Set.univ p h w volume x := by
        have h1 : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ballSurvLim p B (s + h) x ≤
            ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) *
              (∫ y in B, p h x y * ballSurvLim p B s y) := by
          have hint_L : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * ballSurvLim p B (s + h) x)
              (Ioi 0) volume :=
            hexp_int.mono' (((Real.continuous_exp.measurable.comp
              ((measurable_const.mul measurable_id).neg)).mul
              (hprops.1.comp ((measurable_id.add measurable_const).prodMk
                measurable_const)))).aestronglyMeasurable
              (ae_of_all _ fun s ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 _ x))]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 _ x))
          have hint_R : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) *
              (∫ y in B, p h x y * ballSurvLim p B s y)) (Ioi 0) volume :=
            (hprod_int.integral_prod_left).congr (ae_of_all _ fun s ↦ by
              dsimp only [Function.uncurry]; rw [integral_const_mul])
          refine setIntegral_mono_on hint_L hint_R measurableSet_Ioi fun s hs ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hsh := ballSurvLim_shift_le_ballStep hp hBm (le_of_lt hs) m x
          rwa [ballStep_of_pos p B hh, Set.indicator_of_mem hx] at hsh
        refine h1.trans ?_
        have hswap := integral_integral_swap hprod_int
        have hlhs : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) *
              (∫ y in B, p h x y * ballSurvLim p B s y) =
            ∫ s in Ioi (0 : ℝ), ∫ y in B,
              Real.exp (-(lam * s)) * (p h x y * ballSurvLim p B s y) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (integral_const_mul _ _).symm
        rw [hlhs, hswap]
        have hrhs : ∫ y in B, ∫ s in Ioi (0 : ℝ),
              Real.exp (-(lam * s)) * (p h x y * ballSurvLim p B s y) =
            ∫ y in B, p h x y * u y := by
          refine setIntegral_congr_fun hBm fun y _ ↦ ?_
          have hf : (fun s ↦ Real.exp (-(lam * s)) * (p h x y * ballSurvLim p B s y)) =
              fun s ↦ p h x y * (Real.exp (-(lam * s)) * ballSurvLim p B s y) :=
            funext fun s ↦ by ring
          rw [hf, integral_const_mul]
        rw [hrhs, subMarkovOp_of_pos Set.univ p hh, Measure.restrict_univ]
        have hweq : (fun y ↦ p h x y * w y) = B.indicator (fun y ↦ p h x y * u y) := by
          ext y; dsimp only [w]
          by_cases hy : y ∈ B
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
        rw [hweq, integral_indicator hBm]
      -- Change variable s' = s + h on the LHS
      have hshift_eq : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ballSurvLim p B (s + h) x =
          Real.exp (lam * h) * (u x - ∫ s in Ioc (0 : ℝ) h,
            Real.exp (-(lam * s)) * ballSurvLim p B s x) := by
        have hsub : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ballSurvLim p B (s + h) x =
            Real.exp (lam * h) * ∫ s in Ioi h, Real.exp (-(lam * s)) * ballSurvLim p B s x := by
          rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
            ← integral_indicator measurableSet_Ioi,
            ← integral_add_right_eq_self (fun s ↦ (Ioi h).indicator
              (fun t ↦ Real.exp (lam * h) * (Real.exp (-(lam * t)) * ballSurvLim p B t x)) s) h]
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          dsimp only
          by_cases hs : 0 < s
          · have hsh : h < s + h := by linarith
            rw [Set.indicator_of_mem (show s ∈ Ioi 0 from hs),
              Set.indicator_of_mem (show s + h ∈ Ioi h from hsh), ← mul_assoc, ← Real.exp_add]
            congr 2; ring
          · have hsh : ¬(h < s + h) := by linarith
            rw [Set.indicator_of_notMem (show s ∉ Ioi 0 from hs),
              Set.indicator_of_notMem (show s + h ∉ Ioi h from hsh)]
        rw [hsub]
        congr 1
        have hint_u : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * ballSurvLim p B s x)
            (Ioi 0) volume :=
          hexp_int.mono' (((Real.continuous_exp.measurable.comp
            ((measurable_const.mul measurable_id).neg)).mul
            (hprops.1.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
            (ae_of_all _ fun s ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x))]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 s x))
        have hunion : Ioc (0 : ℝ) h ∪ Ioi h = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hh.le
        have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Set.Ioc_disjoint_Ioi_same
        have hsplit := setIntegral_union hdisj measurableSet_Ioi
          (hint_u.mono_set (Set.Ioc_subset_Ioi_self))
          (hint_u.mono_set (Set.Ioi_subset_Ioi hh.le))
        rw [hunion] at hsplit
        dsimp only [u]; linarith
      have hhead_le : ∫ s in Ioc (0 : ℝ) h,
          Real.exp (-(lam * s)) * ballSurvLim p B s x ≤ h := by
        have hIoc_fin : volume (Ioc (0 : ℝ) h) ≠ ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
        have hint_head : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * ballSurvLim p B s x)
            (Ioc 0 h) volume :=
          (integrableOn_const hIoc_fin (C := (1 : ℝ))).mono'
            (((Real.continuous_exp.measurable.comp
              ((measurable_const.mul measurable_id).neg)).mul
              (hprops.1.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x))]
              calc Real.exp (-(lam * s)) * ballSurvLim p B s x
                  ≤ Real.exp (-(lam * s)) * 1 :=
                    mul_le_mul_of_nonneg_left (hprops.2.2.1 s x) (Real.exp_pos _).le
                _ = Real.exp (-(lam * s)) := mul_one _
                _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
        have h1 := setIntegral_mono_on hint_head
          (integrableOn_const hIoc_fin (C := (1 : ℝ)))
          measurableSet_Ioc fun s hs ↦ by
            calc Real.exp (-(lam * s)) * ballSurvLim p B s x
                ≤ Real.exp (-(lam * s)) * 1 :=
                  mul_le_mul_of_nonneg_left (hprops.2.2.1 s x) (Real.exp_pos _).le
              _ = Real.exp (-(lam * s)) := mul_one _
              _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        refine h1.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hh.le, sub_zero]
      have hexp_ge : lam * h ≤ Real.exp (lam * h) - 1 := by
        linarith [Real.add_one_le_exp (lam * h)]
      have hux_nn : 0 ≤ u x := hu_nn x
      nlinarith [hPh_ge, hshift_eq, hhead_le, hexp_ge, Real.exp_pos (lam * h)]
    -- Integrate the dyadic step bound over B and let m → ∞ to get quotient bound for all t' > 0
    have hquot_all : ∀ s > 0,
        s⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p s w volume x) ≤
          (∫ x in B, u x) - lam * ∫ x in B, u x ^ 2 := fun s hs ↦ by
      have hdyad_bd : ∀ m : ℕ,
          let h : ℝ := (2 : ℝ)⁻¹ ^ m
          h⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x) ≤
            Real.exp (lam * h) * (∫ x in B, u x) - lam * ∫ x in B, u x ^ 2 := fun m ↦ by
        intro h
        have hh : 0 < h := by dsimp only [h]; positivity
        have hPw_l2 : MemLp (subMarkovOp Set.univ p h w volume) 2 volume := by
          simpa only [Measure.restrict_univ] using
            (memLp_two_subMarkovOp_and_le hp h
              (by simpa only [Measure.restrict_univ] using hw_l2)).1
        have hint_L : Integrable (fun x ↦ w x * (w x - subMarkovOp Set.univ p h w volume x))
            volume := hw_l2.integrable_mul (hw_l2.sub hPw_l2)
        have hcut : ∫ x, w x * (w x - subMarkovOp Set.univ p h w volume x) =
            ∫ x in B, u x * (u x - subMarkovOp Set.univ p h w volume x) := by
          have heq : (fun x ↦ w x * (w x - subMarkovOp Set.univ p h w volume x)) =
              B.indicator (fun x ↦ u x * (u x - subMarkovOp Set.univ p h w volume x)) := by
            ext x; dsimp only [w]
            by_cases hx : x ∈ B
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
          rw [heq, integral_indicator hBm]
        rw [hcut]
        have hu_int_B : IntegrableOn u B volume := by
          have h1 := hw_int.integrableOn (s := B)
          rwa [hw_eq_u] at h1
        have hu2_int_B : IntegrableOn (fun x ↦ u x ^ 2) B volume := by
          have h1 := (memLp_two_iff_integrable_sq hw_l2.aestronglyMeasurable).mp hw_l2
          have h2 := h1.integrableOn (s := B)
          rwa [hw_eq_u] at h2
        have hint_LB : IntegrableOn (fun x ↦ u x * (u x - subMarkovOp Set.univ p h w volume x))
            B volume :=
          (hint_L.integrableOn (s := B)).congr_fun
            (fun x _ ↦ by dsimp only; rw [show w x = u x from congrFun hw_eq_u x]) hBm
        have hint_RB : IntegrableOn
            (fun x ↦ -(lam * h) * u x ^ 2 + h * Real.exp (lam * h) * u x) B volume :=
          (hu2_int_B.const_mul (-(lam * h))).add (hu_int_B.const_mul (h * Real.exp (lam * h)))
        have hmono : ∫ x in B, u x * (u x - subMarkovOp Set.univ p h w volume x) ≤
            ∫ x in B, (-(lam * h) * u x ^ 2 + h * Real.exp (lam * h) * u x) := by
          refine setIntegral_mono_on hint_LB hint_RB hBm fun x hx ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left (hstep_pt m x hx) (hu_nn x)
          refine h1.trans_eq (by ring)
        rw [integral_add (hu2_int_B.const_mul _) (hu_int_B.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hh.le)
        refine hmul.trans_eq ?_
        field_simp [hh.ne']; ring
      have hlim_rhs : Tendsto (fun m : ℕ ↦
          Real.exp (lam * (2 : ℝ)⁻¹ ^ m) * (∫ x in B, u x) - lam * ∫ x in B, u x ^ 2)
          atTop (nhds ((∫ x in B, u x) - lam * ∫ x in B, u x ^ 2)) := by
        have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hexp1 : Tendsto (fun m : ℕ ↦ Real.exp (lam * (2 : ℝ)⁻¹ ^ m)) atTop (nhds 1) := by
          have hlam0 : Tendsto (fun m : ℕ ↦ lam * (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) := by
            simpa only [mul_zero] using hpow.const_mul lam
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp hlam0
        simpa only [one_mul] using (hexp1.mul_const (∫ x in B, u x)).sub tendsto_const_nhds
      have hpow_ev : ∀ᶠ m : ℕ in atTop, (2 : ℝ)⁻¹ ^ m ≤ s :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iic_mem_nhds hs)
      refine ge_of_tendsto hlim_rhs (hpow_ev.mono fun m hm ↦ ?_)
      have hanti := hsys.antitoneOn_dirichletQuotient isOpen_univ
        (by simpa only [Measure.restrict_univ] using hw_l2)
      have hle_q := hanti (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m) hs hm
      simp only [Measure.restrict_univ, hsys.killedFamily.pD_univ] at hle_q
      exact hle_q.trans (hdyad_bd m)
    -- Dirichlet domain membership and energy bound for w
    have hM_nn : 0 ≤ (∫ x in B, u x) - lam * ∫ x in B, u x ^ 2 := by
      have h1 := hquot_all 1 zero_lt_one
      have h2 : 0 ≤ (1 : ℝ)⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p 1 w volume x) :=
        mul_nonneg (by norm_num) <| by
          simpa only [Measure.restrict_univ] using
            integral_mul_sub_subMarkovOp_nonneg hp zero_lt_one
              (by simpa only [Measure.restrict_univ] using hw_l2)
      linarith
    obtain ⟨hw_dom, hw_E_le⟩ := mem_dirichletDomain_and_form_le_of_quotient_le hsys
      (hw_eq_u ▸ hu_meas) hw_l2 hM_nn (eventually_nhdsWithin_of_forall fun s hs ↦ hquot_all s hs)
    -- Compare w against u_B = R_λ^B 1_B via nonnegativity of (I - P_h^B) on w - u_B
    let uB : EuclideanSpace ℝ (Fin d) → ℝ := subMarkovResolventLp hsys hB lam h1_B
    have huB_B : MemLp uB 2 (volume.restrict B) := Lp.memLp (subMarkovResolventLp hsys hB lam h1_B)
    have hbilin : ∀ {h : ℝ}, 0 < h →
        0 ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
          h⁻¹ * (∫ x in B, uB x * (uB x - subMarkovOp B (pD B) h uB volume x)) -
          2 * (h⁻¹ * ∫ x in B, w x * (uB x - subMarkovOp B (pD B) h uB volume x)) := fun {h} hh ↦ by
      have hnn : 0 ≤ h⁻¹ * ∫ x in B, (w x - uB x) *
          ((w x - uB x) - subMarkovOp B (pD B) h (fun y ↦ w y - uB y) volume x) :=
        mul_nonneg (inv_nonneg.mpr hh.le)
          (integral_mul_sub_subMarkovOp_nonneg hpB hh (hw_B.sub huB_B))
      have hPw_B := (memLp_two_subMarkovOp_and_le hpB h hw_B).1
      have hPuB_B := (memLp_two_subMarkovOp_and_le hpB h huB_B).1
      have hsub_op : ∀ x, subMarkovOp B (pD B) h (fun y ↦ w y - uB y) volume x =
          subMarkovOp B (pD B) h w volume x - subMarkovOp B (pD B) h uB volume x := fun x ↦ by
        rw [subMarkovOp_of_pos B (pD B) hh, subMarkovOp_of_pos B (pD B) hh,
          subMarkovOp_of_pos B (pD B) hh,
          ← integral_sub (hpB.integrableOn_mul_of_memLp_two hh x hw_B)
            (hpB.integrableOn_mul_of_memLp_two hh x huB_B)]
        exact setIntegral_congr_fun hBm fun y _ ↦ by ring
      have hsym : ∫ x in B, uB x * subMarkovOp B (pD B) h w volume x =
          ∫ x in B, w x * subMarkovOp B (pD B) h uB volume x := by
        simpa only [mul_comm] using integral_mul_subMarkovOp_eq hpB h huB_B hw_B
      have hexp : ∫ x in B, (w x - uB x) *
            ((w x - uB x) - subMarkovOp B (pD B) h (fun y ↦ w y - uB y) volume x) =
          (∫ x in B, w x * (w x - subMarkovOp B (pD B) h w volume x)) +
          (∫ x in B, uB x * (uB x - subMarkovOp B (pD B) h uB volume x)) -
          2 * ∫ x in B, w x * (uB x - subMarkovOp B (pD B) h uB volume x) := by
        simp_rw [hsub_op]
        have h1 : IntegrableOn (fun x ↦ w x * (w x - subMarkovOp B (pD B) h w volume x)) B volume :=
          hw_B.integrable_mul (hw_B.sub hPw_B)
        have h2 : IntegrableOn (fun x ↦ uB x * (uB x - subMarkovOp B (pD B) h uB volume x))
            B volume := huB_B.integrable_mul (huB_B.sub hPuB_B)
        have h3 : IntegrableOn (fun x ↦ w x * (uB x - subMarkovOp B (pD B) h uB volume x))
            B volume := hw_B.integrable_mul (huB_B.sub hPuB_B)
        have h4 : IntegrableOn (fun x ↦ uB x * (w x - subMarkovOp B (pD B) h w volume x))
            B volume := huB_B.integrable_mul (hw_B.sub hPw_B)
        have hpt : (fun x ↦ (w x - uB x) *
            ((w x - uB x) - (subMarkovOp B (pD B) h w volume x -
              subMarkovOp B (pD B) h uB volume x))) =
            fun x ↦ (w x * (w x - subMarkovOp B (pD B) h w volume x) +
              uB x * (uB x - subMarkovOp B (pD B) h uB volume x)) -
              (w x * (uB x - subMarkovOp B (pD B) h uB volume x) +
                uB x * (w x - subMarkovOp B (pD B) h w volume x)) := funext fun x ↦ by ring
        have h12 : IntegrableOn (fun x ↦ w x * (w x - subMarkovOp B (pD B) h w volume x) +
            uB x * (uB x - subMarkovOp B (pD B) h uB volume x)) B volume := h1.add h2
        have h34 : IntegrableOn (fun x ↦ w x * (uB x - subMarkovOp B (pD B) h uB volume x) +
            uB x * (w x - subMarkovOp B (pD B) h w volume x)) B volume := h3.add h4
        rw [hpt, integral_sub h12 h34, integral_add h1 h2, integral_add h3 h4]
        have hcross : ∫ x in B, uB x * (w x - subMarkovOp B (pD B) h w volume x) =
            ∫ x in B, w x * (uB x - subMarkovOp B (pD B) h uB volume x) := by
          have ha : (fun x ↦ uB x * (w x - subMarkovOp B (pD B) h w volume x)) =
              fun x ↦ uB x * w x - uB x * subMarkovOp B (pD B) h w volume x :=
            funext fun x ↦ by ring
          have hb : (fun x ↦ w x * (uB x - subMarkovOp B (pD B) h uB volume x)) =
              fun x ↦ w x * uB x - w x * subMarkovOp B (pD B) h uB volume x :=
            funext fun x ↦ by ring
          have huBw : IntegrableOn (fun x ↦ uB x * w x) B volume := huB_B.integrable_mul hw_B
          have huBPw : IntegrableOn (fun x ↦ uB x * subMarkovOp B (pD B) h w volume x) B volume :=
            huB_B.integrable_mul hPw_B
          have hwuB : IntegrableOn (fun x ↦ w x * uB x) B volume := hw_B.integrable_mul huB_B
          have hwPuB : IntegrableOn (fun x ↦ w x * subMarkovOp B (pD B) h uB volume x) B volume :=
            hw_B.integrable_mul hPuB_B
          rw [ha, hb, integral_sub huBw huBPw, integral_sub hwuB hwPuB, hsym]
          congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
        linarith
      rw [hexp] at hnn
      have hqw := inv_mul_integral_mul_sub_subMarkovOp_ball_le_dirichletForm hsys hr hw_l2 hw_dom
        (ae_of_all _ fun x hx ↦ Set.indicator_of_notMem hx u) hh
      linarith
    have hlim_self := tendsto_quotient_subMarkovResolventLp hsys hB hlam h1_B huB_B
    have hlim_w := tendsto_quotient_subMarkovResolventLp hsys hB hlam h1_B hw_B
    have hlim_comb : Tendsto (fun h : ℝ ↦
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
          h⁻¹ * (∫ x in B, uB x * (uB x - subMarkovOp B (pD B) h uB volume x)) -
          2 * (h⁻¹ * ∫ x in B, w x * (uB x - subMarkovOp B (pD B) h uB volume x)))
        (nhdsWithin 0 (Ioi 0))
        (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w +
          ((∫ x in B, uB x * 1) - lam * ∫ x in B, uB x * uB x) -
          2 * ((∫ x in B, w x * 1) - lam * ∫ x in B, w x * uB x))) :=
      (tendsto_const_nhds.add hlim_self).sub (hlim_w.const_mul 2)
    have hge0 := ge_of_tendsto hlim_comb (eventually_nhdsWithin_of_forall fun h hh ↦ hbilin hh)
    have hu_le_uB : ∫ x in B, u x ≤ ∫ x in B, uB x := by
      have hsq_nn : 0 ≤ ∫ x in B, (w x - uB x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_exp : ∫ x in B, (w x - uB x) ^ 2 =
          (∫ x in B, u x ^ 2) + (∫ x in B, uB x * uB x) - 2 * ∫ x in B, w x * uB x := by
        have h1 : (fun x ↦ (w x - uB x) ^ 2) =
            fun x ↦ w x ^ 2 + uB x * uB x - 2 * (w x * uB x) := funext fun x ↦ by ring
        have hsq1 : IntegrableOn (fun x ↦ w x ^ 2) B volume :=
          (memLp_two_iff_integrable_sq hw_B.aestronglyMeasurable).mp hw_B
        have hsq2 : IntegrableOn (fun x ↦ uB x * uB x) B volume := huB_B.integrable_mul huB_B
        have hsq12 : IntegrableOn (fun x ↦ w x ^ 2 + uB x * uB x) B volume := hsq1.add hsq2
        have h2wu : IntegrableOn (fun x ↦ 2 * (w x * uB x)) B volume :=
          (hw_B.integrable_mul huB_B).const_mul 2
        rw [h1, integral_sub hsq12 h2wu, integral_add hsq1 hsq2, integral_const_mul, hw_eq_u]
      have hw1 : ∫ x in B, w x * 1 = ∫ x in B, u x := by
        simp_rw [mul_one, hw_eq_u]
      have huB1 : ∫ x in B, uB x * 1 = ∫ x in B, uB x := by simp_rw [mul_one]
      rw [hw1, huB1] at hge0
      nlinarith [hge0, hw_E_le, hsq_nn, hsq_exp]
    -- Rewrite ∫_B u and ∫_B uB as Laplace transforms and combine with pointwise ≥
    have hL_eq : ∫ x in B, u x =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ∫ x in B, ballSurvLim p B s x := by
      have hprod_u : Integrable (Function.uncurry fun s x ↦
          Real.exp (-(lam * s)) * ballSurvLim p B s x)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) :=
        (hexp_int.mul_prod
          (integrableOn_const hBfin.ne (C := (1 : ℝ)))).mono'
          (((Real.continuous_exp.measurable.comp
            ((measurable_const.mul measurable_fst).neg)).mul hprops.1)).aestronglyMeasurable
          (ae_of_all _ fun ⟨s, x⟩ ↦ by
            dsimp only [Function.uncurry]
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x)), mul_one]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 s x))
      have hsw := integral_integral_swap hprod_u
      dsimp only [u]
      rw [← hsw]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ integral_const_mul _ _
    have hR_eq : ∫ x in B, uB x =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) *
          ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x := by
      have h1 := inner_subMarkovResolventLp hsys hB hlam h1_B h1_B
      simpa only [one_mul] using h1
    have hge_lap : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) *
          (∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x) ≤
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * ∫ x in B, ballSurvLim p B s x := by
      have hint_P : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) *
          ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x) (Ioi 0) volume := by
        have hcont : ContinuousOn (fun s ↦ ∫ x in B,
            (1 : ℝ) * subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x) (Ici 0) :=
          hsys.continuousOn_integral_mul_subMarkovOp_left hB h1_B h1_B
        refine (hexp_int.const_mul (volume.real B)).mono'
          (((Real.continuous_exp.measurable.comp
            ((measurable_const.mul measurable_id).neg)).aestronglyMeasurable).mul
            ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.congr
              (ae_of_all _ fun s ↦ by simp only [one_mul])))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
        have hnn : 0 ≤ ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x :=
          integral_nonneg fun x ↦ subMarkovOp_nonneg hpB s (fun _ _ ↦ zero_le_one) x
        have hle : ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x ≤ volume.real B := by
          calc ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x
              ≤ ∫ _ in B, (1 : ℝ) := setIntegral_mono_on
                ((memLp_two_subMarkovOp_and_le hpB s h1_B).1.integrable one_le_two)
                (integrableOn_const hBfin.ne (C := (1 : ℝ))) hBm fun x _ ↦ by
                  rw [subMarkovOp_one hs]; exact hpB.survivalProb_le_one hs x
            _ = volume.real B := by rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), mul_comm (volume.real B)]
        exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      have hint_V : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) *
          ∫ x in B, ballSurvLim p B s x) (Ioi 0) volume := by
        have hprod_u : Integrable (Function.uncurry fun s x ↦
            Real.exp (-(lam * s)) * ballSurvLim p B s x)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) :=
          (hexp_int.mul_prod (integrableOn_const hBfin.ne (C := (1 : ℝ)))).mono'
            (((Real.continuous_exp.measurable.comp
              ((measurable_const.mul measurable_fst).neg)).mul hprops.1)).aestronglyMeasurable
            (ae_of_all _ fun ⟨s, x⟩ ↦ by
              dsimp only [Function.uncurry]
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hprops.2.1 s x)), mul_one]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (hprops.2.2.1 s x))
        exact (hprod_u.integral_prod_left).congr (ae_of_all _ fun s ↦ by
          dsimp only [Function.uncurry]; rw [integral_const_mul])
      refine setIntegral_mono_on hint_P hint_V measurableSet_Ioi fun s hs ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine setIntegral_mono_on
        ((memLp_two_subMarkovOp_and_le hpB s h1_B).1.integrable one_le_two)
        ((integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
          (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (hprops.2.1 s x)]; exact hprops.2.2.1 s x))
        hBm fun x hx ↦ ?_
      rw [subMarkovOp_one hs]
      exact survivalProb_le_ballSurvLim hsys hB hs hx
    linarith [hu_le_uB, hL_eq, hR_eq, hge_lap]
  -- Step 2: Apply Laplace uniqueness for antitone functions
  let F : ℕ → ℝ → ℝ := fun _ s ↦ ∫ x in B, ballSurvLim p B s x
  let G : ℝ → ℝ := fun s ↦ ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x
  have hF_anti : ∀ i, AntitoneOn (F i) (Ici 0) := fun _ s hs t' ht' hst ↦
    setIntegral_mono_on
      ((integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
        (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (hprops.2.1 t' x)]; exact hprops.2.2.1 t' x))
      ((integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
        (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hprops.2.1 s x)]; exact hprops.2.2.1 s x))
      hBm fun x _ ↦ hprops.2.2.2.2.1 x hs ht' hst
  have hF_nn : ∀ i, ∀ s ≥ 0, 0 ≤ F i s := fun _ s _ ↦
    integral_nonneg fun x ↦ hprops.2.1 s x
  have hF_le : ∀ i, ∀ s ≥ 0, F i s ≤ volume.real B := fun _ s _ ↦ by
    calc ∫ x in B, ballSurvLim p B s x
        ≤ ∫ _ in B, (1 : ℝ) := setIntegral_mono_on
          ((integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
            (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (hprops.2.1 s x)]; exact hprops.2.2.1 s x))
          (integrableOn_const hBfin.ne (C := (1 : ℝ))) hBm fun x _ ↦ hprops.2.2.1 s x
      _ = volume.real B := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hG_cont : ContinuousOn G (Ici 0) := by
    have h1 := hsys.continuousOn_integral_mul_subMarkovOp_left hB h1_B h1_B
    refine h1.congr fun s _ ↦ ?_
    simp only [one_mul, G]
  have hG_nn : ∀ s ≥ 0, 0 ≤ G s := fun s _ ↦
    integral_nonneg fun x ↦ subMarkovOp_nonneg hpB s (fun _ _ ↦ zero_le_one) x
  have hG_le : ∀ s ≥ 0, G s ≤ volume.real B := fun s hs ↦ by
    calc ∫ x in B, subMarkovOp B (pD B) s (fun _ ↦ (1 : ℝ)) volume x
        ≤ ∫ _ in B, (1 : ℝ) := setIntegral_mono_on
          ((memLp_two_subMarkovOp_and_le hpB s h1_B).1.integrable one_le_two)
          (integrableOn_const hBfin.ne (C := (1 : ℝ))) hBm fun x _ ↦ by
            rcases eq_or_lt_of_le hs with rfl | hs_pos
            · rw [subMarkovOp_of_nonpos B (pD B) le_rfl]
              by_cases hx : x ∈ B
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx]; exact zero_le_one
            · rw [subMarkovOp_one hs_pos]; exact hpB.survivalProb_le_one hs_pos x
      _ = volume.real B := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hlim_t := tendsto_of_antitone_of_tendsto_laplace (l := (atTop : Filter ℕ))
    measureReal_nonneg hF_anti hF_nn hF_le hG_cont hG_nn hG_le
    (fun n ↦ by
      have h1 := hlap_eq ((n : ℝ) + 1) (by positivity)
      simpa only [F, G, h1] using tendsto_const_nhds) t ht
  have heq_t : F 0 t = G t := tendsto_nhds_unique tendsto_const_nhds hlim_t
  refine heq_t.trans ?_
  dsimp only [G]
  exact setIntegral_congr_fun hBm fun x _ ↦ subMarkovOp_one ht volume x

/-- **Uniform Small-Time Ball Survival Lower Bound**: there exists $c_1 > 0$ depending only on the
jump Hunt system such that for all $r > 0$, all $t \in (0, c_1 \Phi_{\beta,\alpha}(r)]$, all
$y_0 \in \mathbb{R}^d$, and all $x \in B(y_0, r/2)$,
$$\frac{1}{2} \le \mathrm{survivalProb}\,(p_{B(y_0, r)})\,B(y_0, r)\,t\,x.$$ -/
theorem exists_smallTime_ball_survival_ge_half (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c₁ > 0, ∀ r > 0, ∀ t ∈ Ioc 0 (c₁ * stableLikeScale β α r),
      ∀ y₀ : EuclideanSpace ℝ (Fin d), ∀ x ∈ Metric.ball y₀ (r / 2),
        (1 / 2 : ℝ) ≤ survivalProb (pD (Metric.ball y₀ r)) (Metric.ball y₀ r) t x volume := by
  have hα₂ := hsys.admissible.alpha_lt_two
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨c₀, hc₀, htail⟩ := exists_smallTime_exterior_transitionProb_le hsys (1 / 6) (by norm_num)
  let c₁ : ℝ := c₀ / 16
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁, fun r hr t ht y₀ x hx ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  have hB : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hB.measurableSet
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hΦ_cmp : stableLikeScale β α r ≤ 16 * stableLikeScale β α (r / 4) := by
    have h1 := stableLikeScale_mul_le β hα₂.le
      (by norm_num : (1 : ℝ) ≤ 4) (by positivity : 0 < r / 4)
    have h4 : 4 * (r / 4) = r := by ring
    rw [h4] at h1
    norm_num at h1
    exact h1
  have ht_le_quarter : t ≤ c₀ * stableLikeScale β α (r / 4) := by
    have h1 : t ≤ (c₀ / 16) * (16 * stableLikeScale β α (r / 4)) :=
      ht.2.trans (mul_le_mul_of_nonneg_left hΦ_cmp hc₁.le)
    linarith
  -- Step 1: Lower bound ballSurvLim ≥ 2/3 everywhere on B(y₀, r/2)
  have hv_ge : ∀ z ∈ Metric.ball y₀ (r / 2), (2 / 3 : ℝ) ≤ ballSurvLim p B t z := fun z hz ↦ by
    have h1 := ballSurvLim_ge_of_exterior_le hsys hr ht.1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (fun s hs w ↦ htail (r / 4) (by positivity) s ⟨hs.1, hs.2.trans ht_le_quarter⟩ w) hz
    linarith
  -- Step 2: Equal integrals + survivalProb ≤ ballSurvLim ⇒ equality a.e. on B
  have hdiff_zero : ∫ z in B, (ballSurvLim p B t z - survivalProb (pD B) B t z volume) = 0 := by
    have hprops := ballSurvLim_props hp hBm
    have hint_v : IntegrableOn (ballSurvLim p B t) B volume :=
      (integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
        (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hprops.2.1 t z)]; exact hprops.2.2.1 t z)
    have hint_s : IntegrableOn (fun z ↦ survivalProb (pD B) B t z volume) B volume := by
      have hfin_B : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBfin]⟩
      have h1_B : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict B) :=
        memLp_const 1
      refine ((memLp_two_subMarkovOp_and_le hpB t h1_B).1.integrable one_le_two).congr
        (ae_of_all _ fun z ↦ subMarkovOp_one ht.1 volume z)
    rw [integral_sub hint_v hint_s, integral_ballSurvLim_eq_integral_survivalProb hsys hr ht.1,
      sub_self]
  have hae_eq : ∀ᵐ z ∂(volume.restrict B),
      ballSurvLim p B t z - survivalProb (pD B) B t z volume = 0 := by
    have hprops := ballSurvLim_props hp hBm
    have hint_v : IntegrableOn (ballSurvLim p B t) B volume :=
      (integrableOn_const hBfin.ne (C := (1 : ℝ))).mono'
        (hprops.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hprops.2.1 t z)]; exact hprops.2.2.1 t z)
    have hint_s : IntegrableOn (fun z ↦ survivalProb (pD B) B t z volume) B volume := by
      have hfin_B : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBfin]⟩
      have h1_B : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict B) :=
        memLp_const 1
      refine ((memLp_two_subMarkovOp_and_le hpB t h1_B).1.integrable one_le_two).congr
        (ae_of_all _ fun z ↦ subMarkovOp_one ht.1 volume z)
    have hnn : 0 ≤ᵐ[volume.restrict B]
        fun z ↦ ballSurvLim p B t z - survivalProb (pD B) B t z volume :=
      ae_restrict_of_forall_mem hBm fun z hz ↦
        sub_nonneg.mpr (survivalProb_le_ballSurvLim hsys hB ht.1 hz)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (hint_v.sub hint_s)).mp hdiff_zero
  -- Step 3: Continuity of survivalProb on B upgrades a.e. ≥ 2/3 to pointwise on B(y₀, r/2)
  have hcont : ContinuousOn (fun z ↦ survivalProb (pD B) B t z volume) B :=
    continuousOn_survivalProb_of_isBounded hsys hB Metric.isBounded_ball ht.1
  by_contra hlt
  push Not at hlt
  have hlt23 : survivalProb (pD B) B t x volume < 2 / 3 := by linarith
  have hcont_at : ContinuousAt (fun z ↦ survivalProb (pD B) B t z volume) x :=
    hcont.continuousAt (hB.mem_nhds (Metric.ball_subset_ball (by linarith) hx))
  have hev_lt : ∀ᶠ z in nhds x, survivalProb (pD B) B t z volume < 2 / 3 :=
    hcont_at.eventually (Iio_mem_nhds hlt23)
  have hev_ball : ∀ᶠ z in nhds x, z ∈ Metric.ball y₀ (r / 2) :=
    Metric.isOpen_ball.mem_nhds hx
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (hev_lt.and hev_ball)
  have hpos_meas : 0 < volume (Metric.ball x δ) := Metric.measure_ball_pos volume x hδ
  have hsub_B : Metric.ball x δ ⊆ B := fun z hz ↦
    Metric.ball_subset_ball (by linarith) (hδ_sub hz).2
  have hnull : volume (Metric.ball x δ) = 0 := by
    have h1 : volume.restrict B (Metric.ball x δ) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae_eq)
      have ⟨hlt_z, hmem_z⟩ := hδ_sub hz
      have hge_z := hv_ge z hmem_z
      intro h0
      linarith
    rwa [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr hsub_B] at h1
  exact hpos_meas.ne' hnull

end BallSurvival

end ProbabilityTheory

end
