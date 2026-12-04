module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTiltedIteration
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Small-Time Exterior Transition Probability Tail Bound

This file proves the uniform small-time exterior transition probability bound for pure-jump
Hunt heat kernels (`ProbabilityTheory.exists_smallTime_exterior_transitionProb_le`):
for every $\eta > 0$ there exists $c_0 > 0$ such that for all $r > 0$, all
$t \in (0, c_0 \Phi_{\beta,\alpha}(r)]$, and all $x_0 \in \mathbb{R}^d$,
$$\mathrm{transitionProb}\,p\,t\,x_0\,B(x_0, r)^c \le \eta.$$

The proof combines:
1. The tilted Carlen–Kusuoka–Stroock $L^2 \to L^{2^K}$ ultracontractivity estimate
   `exists_tilted_band_l2_to_lpow_le` for the band-truncated jump kernel at scale $R = r / M$
   with bounded radial Lipschitz test weight $\psi_N(x) = -\lambda \min(\|x - x_0\|, N)$;
2. Duhamel perturbation (`abs_integral_mul_kernelSemigroup_sub_le`) restoring large jumps
   of size $> R$;
3. Successive limits $\varepsilon \downarrow 0$ (via
   `tendsto_integral_mul_kernelSemigroup_truncJumpKernel`), $K \to \infty$ (via Hölder
   pairing against ball averages), $\delta \downarrow 0$ (via `continuousOn_subMarkovOp_of_memLp`),
   and $N \to \infty$ (by dominated convergence against $p(t, x_0, \cdot)$).
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

section TailBound

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]

private lemma abs_sinh (u : ℝ) : |Real.sinh u| = Real.sinh |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sinh_nonneg_of_nonneg hu)]
  · have hneg : Real.sinh u ≤ 0 := by
      have h := sinh_nonneg_of_nonneg (neg_nonneg.mpr hu)
      rw [Real.sinh_neg] at h; linarith
    rw [abs_of_nonpos hu, Real.sinh_neg, abs_of_nonpos hneg]

private lemma sinh_sq_le_sq_mul_exp (u : ℝ) :
    Real.sinh u ^ 2 ≤ u ^ 2 * Real.exp (2 * |u|) := by
  have hv_nn : 0 ≤ |u| := abs_nonneg u
  have h1 : 1 - Real.exp (-2 * |u|) ≤ 2 * |u| := by
    have h := Real.add_one_le_exp (-2 * |u|)
    linarith
  have hsinh_le : Real.sinh |u| ≤ |u| * Real.exp |u| := by
    rw [Real.sinh_eq]
    have hrew : Real.exp |u| - Real.exp (-|u|) = (1 - Real.exp (-2 * |u|)) * Real.exp |u| := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 2; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos |u|).le
    linarith
  have hsq : Real.sinh u ^ 2 = |Real.sinh u| ^ 2 := (sq_abs _).symm
  rw [hsq, abs_sinh]
  have hle : Real.sinh |u| ^ 2 ≤ (|u| * Real.exp |u|) ^ 2 :=
    pow_le_pow_left₀ (sinh_nonneg_of_nonneg hv_nn) hsinh_le 2
  refine hle.trans_eq ?_
  rw [mul_pow, sq_abs, sq (Real.exp |u|), ← Real.exp_add]
  congr 2; ring

private lemma sq_mul_exp_two_le_exp_four {v : ℝ} (hv : 0 ≤ v) :
    v ^ 2 * Real.exp (2 * v) ≤ Real.exp (4 * v) := by
  have hv_le : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have hv2 : v ^ 2 ≤ Real.exp (2 * v) := by
    calc v ^ 2 ≤ Real.exp v ^ 2 := pow_le_pow_left₀ hv hv_le 2
      _ = Real.exp (2 * v) := by rw [sq, ← Real.exp_add]; congr 1; ring
  calc v ^ 2 * Real.exp (2 * v)
      ≤ Real.exp (2 * v) * Real.exp (2 * v) :=
        mul_le_mul_of_nonneg_right hv2 (Real.exp_pos _).le
    _ = Real.exp (4 * v) := by rw [← Real.exp_add]; congr 1; ring

private lemma exp_neg_le_factorial_mul_rpow (n : ℕ) {v : ℝ} (hv : 0 < v) :
    Real.exp (-v) ≤ (n.factorial : ℝ) * v ^ (-(n : ℝ)) := by
  have hterm : v ^ n / (n.factorial : ℝ) ≤ Real.exp v := by
    calc v ^ n / (n.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (n + 1), v ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ v ^ i / (i.factorial : ℝ))
            (fun i _ ↦ div_nonneg (pow_nonneg hv.le i) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self n))
      _ ≤ Real.exp v := Real.sum_le_exp_of_nonneg hv.le (n + 1)
  have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hvn : 0 < v ^ n := pow_pos hv n
  rw [Real.rpow_neg hv.le, Real.rpow_natCast, Real.exp_neg]
  have hinv := inv_anti₀ (div_pos hvn hfn) hterm
  refine hinv.trans_eq ?_
  field_simp [hfn.ne', hvn.ne']

private lemma abs_min_sub_min_le (a b N : ℝ) : |min a N - min b N| ≤ |a - b| := by
  rcases le_total a N with ha | ha <;> rcases le_total b N with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma tilted_cutoff_sinh_le (hadm : IsAdmissibleJumpKernel β α ψ κ) {C_M C_J : ℝ}
    (hsq : ∀ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R) volume ∧
      ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
        C_M * R ^ 2 / stableLikeScale β α R)
    (hK_band : ∀ ε > 0, ∀ R > 0, IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R)
      (C_J / stableLikeScale β α ε))
    (x₀ : EuclideanSpace ℝ (Fin d)) {lam R N : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hN : 0 ≤ N) :
    let ψN : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(lam * min ‖x - x₀‖ N)
    ∀ ε > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y ≤
        C_M * Real.exp (4 * lam * R) / stableLikeScale β α R := by
  intro ψN ε hε x
  have hK := hK_band ε hε R hR
  have hΦ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hsupp_eq : ∫ y, Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y =
      ∫ y in Metric.closedBall x R,
        Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall x R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have h0 : bandJumpKernel β α ψ κ ε R x y = 0 := by
        rw [bandJumpKernel_def, ite_eq_right_iff]
        intro h; rw [norm_sub_rev] at hy; linarith [h.2]
      dsimp only; rw [h0, mul_zero]
  have hlip : ∀ y, |ψN x - ψN y| ≤ lam * ‖y - x‖ := fun y ↦ by
    dsimp only [ψN]
    have heq : -(lam * min ‖x - x₀‖ N) - -(lam * min ‖y - x₀‖ N) =
        lam * (min ‖y - x₀‖ N - min ‖x - x₀‖ N) := by ring
    rw [heq, abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    calc |min ‖y - x₀‖ N - min ‖x - x₀‖ N|
        ≤ |‖y - x₀‖ - ‖x - x₀‖| := abs_min_sub_min_le _ _ _
      _ ≤ ‖(y - x₀) - (x - x₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - x‖ := by congr 1; abel
  have hψN_bdd : ∀ y, |ψN y| ≤ lam * N := fun y ↦ by
    dsimp only [ψN]
    rw [abs_neg, abs_mul, abs_of_pos hlam, abs_of_nonneg (le_min (norm_nonneg _) hN)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le
  have hlhs_int : IntegrableOn
      (fun y ↦ Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y)
      (Metric.closedBall x R) volume := by
    have hψm : Measurable ψN :=
      (measurable_const.mul ((continuous_norm.measurable.comp
        (measurable_id.sub measurable_const)).min measurable_const)).neg
    have hsinh_m : Measurable (fun y ↦ Real.sinh (ψN x - ψN y) ^ 2) :=
      (Real.continuous_sinh.measurable.comp (measurable_const.sub hψm)).pow_const 2
    have hdom : IntegrableOn
        (fun y ↦ Real.sinh (2 * lam * N) ^ 2 * bandJumpKernel β α ψ κ ε R x y)
        (Metric.closedBall x R) volume :=
      ((hK.integrable x).const_mul (Real.sinh (2 * lam * N) ^ 2)).integrableOn
    refine hdom.mono' (hsinh_m.aestronglyMeasurable.mul
      (hK.integrable x).aestronglyMeasurable.restrict) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hK.nonneg x y))]
    have hdiff : |ψN x - ψN y| ≤ 2 * lam * N := by
      calc |ψN x - ψN y| ≤ |ψN x| + |ψN y| := abs_sub _ _
        _ ≤ lam * N + lam * N := add_le_add (hψN_bdd x) (hψN_bdd y)
        _ = 2 * lam * N := by ring
    have hsh : Real.sinh (ψN x - ψN y) ^ 2 ≤ Real.sinh (2 * lam * N) ^ 2 := by
      rw [← sq_abs (Real.sinh (ψN x - ψN y)), abs_sinh]
      refine pow_le_pow_left₀ (sinh_nonneg_of_nonneg (abs_nonneg _)) ?_ 2
      rw [Real.sinh_eq, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr hdiff, Real.exp_le_exp.mpr (neg_le_neg hdiff)]
    exact mul_le_mul_of_nonneg_right hsh (hK.nonneg x y)
  have hsq_x := hsq R hR x
  rw [hsupp_eq]
  calc ∫ y in Metric.closedBall x R,
        Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y
      ≤ ∫ y in Metric.closedBall x R,
          (lam ^ 2 * Real.exp (2 * lam * R)) *
            (‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
        refine setIntegral_mono_on hlhs_int (hsq_x.1.const_mul _)
          Metric.isClosed_closedBall.measurableSet fun y hy ↦ ?_
        simp only [Metric.mem_closedBall, dist_eq_norm] at hy
        have hbd1 : Real.sinh (ψN x - ψN y) ^ 2 ≤
            (lam * ‖y - x‖) ^ 2 * Real.exp (2 * lam * R) := by
          calc Real.sinh (ψN x - ψN y) ^ 2
              ≤ (ψN x - ψN y) ^ 2 * Real.exp (2 * |ψN x - ψN y|) := sinh_sq_le_sq_mul_exp _
            _ ≤ (lam * ‖y - x‖) ^ 2 * Real.exp (2 * (lam * R)) := by
                refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith [hlip y]))
                  (Real.exp_pos _).le (sq_nonneg _)
                rw [← sq_abs (ψN x - ψN y)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hlip y) 2
            _ = (lam * ‖y - x‖) ^ 2 * Real.exp (2 * lam * R) := by congr 2; ring
        have hbd2 : bandJumpKernel β α ψ κ ε R x y ≤ stableLikeJumpKernel β α ψ κ x y :=
          (bandJumpKernel_le_truncJumpKernel hadm ε R x y).trans
            (truncJumpKernel_le_jumpKernel hadm ε x y)
        calc Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y
            ≤ ((lam * ‖y - x‖) ^ 2 * Real.exp (2 * lam * R)) *
                stableLikeJumpKernel β α ψ κ x y :=
              mul_le_mul hbd1 hbd2 (hK.nonneg x y) (by positivity)
          _ = (lam ^ 2 * Real.exp (2 * lam * R)) *
                (‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by ring
    _ = (lam ^ 2 * Real.exp (2 * lam * R)) *
          ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y :=
        integral_const_mul _ _
    _ ≤ (lam ^ 2 * Real.exp (2 * lam * R)) * (C_M * R ^ 2 / stableLikeScale β α R) :=
        mul_le_mul_of_nonneg_left hsq_x.2 (by positivity)
    _ = C_M * ((lam * R) ^ 2 * Real.exp (2 * (lam * R))) / stableLikeScale β α R := by
        rw [show 2 * lam * R = 2 * (lam * R) by ring]; ring
    _ ≤ C_M * Real.exp (4 * (lam * R)) / stableLikeScale β α R := by
        have hC_M : 0 ≤ C_M := by
          have h0 : 0 ≤ ∫ y in Metric.closedBall x R,
              ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y :=
            setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun y _ ↦
              mul_nonneg (sq_nonneg _) (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
                hadm.hasEllipticHolderJumpCoeff x y)
          have hle := h0.trans hsq_x.2
          have h1 : 0 ≤ C_M * R ^ 2 := by
            have := mul_nonneg hle hΦ.le
            rwa [div_mul_cancel₀ _ hΦ.ne'] at this
          exact nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hR)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sq_mul_exp_two_le_exp_four (by positivity)) hC_M) hΦ.le
    _ = C_M * Real.exp (4 * lam * R) / stableLikeScale β α R := by congr 3; ring

private lemma integral_fN_sq_le (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {r N lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hlamr : 1 ≤ lam * r) :
    let AN : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ N \ Metric.ball x₀ r
    let fN : EuclideanSpace ℝ (Fin d) → ℝ :=
      AN.indicator fun y ↦ Real.exp (-lam * ‖y - x₀‖)
    ∫ y, fN y ^ 2 ≤
      2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * r ^ d := by
  intro AN fN
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hAN_meas : MeasurableSet AN :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hAN_fin : volume AN < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_ball.measure_lt_top
  have hfN2_int : Integrable (fun y ↦ fN y ^ 2) volume := by
    have h1 : Integrable (AN.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) volume :=
      (integrableOn_const hAN_fin.ne).integrable_indicator hAN_meas
    have hm : Measurable (fun y ↦ fN y ^ 2) :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.comp (continuous_id.sub continuous_const)))).measurable).indicator
        hAN_meas).pow_const 2
    refine h1.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [fN]
    by_cases hy : y ∈ AN
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hle1 : Real.exp (-lam * ‖y - x₀‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x₀)])
      nlinarith [Real.exp_pos (-lam * ‖y - x₀‖)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_pow two_ne_zero]
  let S : Set (EuclideanSpace ℝ (Fin d)) := (Metric.closedBall x₀ (r / 2))ᶜ
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  let C_dom : ℝ := ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * lam ^ (-((d : ℝ) + 1))
  have hC_dom : 0 < C_dom := by positivity
  have hpow0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-((d : ℝ) + 1)))
      (Metric.closedBall 0 (r / 2))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by positivity : 0 < r / 2)).mpr
      (by rw [hfin]; linarith)
  have hind0 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2))ᶜ.indicator
      fun z ↦ ‖z‖ ^ (-((d : ℝ) + 1))) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).mpr hpow0
  have hshift_eq : S.indicator (fun y ↦ ‖y - x₀‖ ^ (-((d : ℝ) + 1))) =
      fun y ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2))ᶜ.indicator
        (fun z ↦ ‖z‖ ^ (-((d : ℝ) + 1))) (y - x₀) := by
    ext y; simp [S, Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  have hS_int : Integrable (S.indicator fun y ↦ ‖y - x₀‖ ^ (-((d : ℝ) + 1))) volume := by
    rw [hshift_eq]; exact hind0.comp_sub_right x₀
  have hS_val : ∫ y, S.indicator (fun y ↦ ‖y - x₀‖ ^ (-((d : ℝ) + 1))) y =
      2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r⁻¹ := by
    rw [hshift_eq, integral_sub_right_eq_self (μ := volume) _ x₀,
      integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
      integral_norm_rpow_compl_closedBall hd (s := -((d : ℝ) + 1)) (by linarith) (by positivity)]
    have hexp : (d : ℝ) + -((d : ℝ) + 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, inv_div]
    ring
  have hpt : ∀ y, fN y ^ 2 ≤
      C_dom * S.indicator (fun y ↦ ‖y - x₀‖ ^ (-((d : ℝ) + 1))) y := fun y ↦ by
    dsimp only [fN]
    by_cases hy : y ∈ AN
    · rw [Set.indicator_of_mem hy]
      have hy_ge : r ≤ ‖y - x₀‖ := by
        simp only [AN, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
        exact hy.2
      have hyS : y ∈ S := by
        simp only [S, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
        linarith
      rw [Set.indicator_of_mem hyS]
      have hpos : 0 < ‖y - x₀‖ := hr.trans_le hy_ge
      have hsq_exp : Real.exp (-lam * ‖y - x₀‖) ^ 2 =
          Real.exp (-lam * ‖y - x₀‖) * Real.exp (-(lam * ‖y - x₀‖)) := by
        rw [sq]; congr 2; ring
      rw [hsq_exp]
      have h1 : Real.exp (-lam * ‖y - x₀‖) ≤ Real.exp (-lam * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 := exp_neg_le_factorial_mul_rpow (d + 1) (mul_pos hlam hpos)
      rw [Nat.cast_add, Nat.cast_one, Real.mul_rpow hlam.le hpos.le] at h2
      calc Real.exp (-lam * ‖y - x₀‖) * Real.exp (-(lam * ‖y - x₀‖))
          ≤ Real.exp (-lam * r) *
              (((d + 1).factorial : ℝ) * (lam ^ (-((d : ℝ) + 1)) * ‖y - x₀‖ ^ (-((d : ℝ) + 1)))) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = C_dom * ‖y - x₀‖ ^ (-((d : ℝ) + 1)) := by dsimp only [C_dom]; ring
    · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]
      exact mul_nonneg hC_dom.le
        (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) y)
  have hmono := integral_mono hfN2_int (hS_int.const_mul C_dom) hpt
  rw [integral_const_mul, hS_val] at hmono
  have hlamr_le : (lam * r) ^ (-((d : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlamr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hrew : C_dom *
      (2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r⁻¹) =
      (2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * r ^ d) *
        (lam * r) ^ (-((d : ℝ) + 1)) := by
    dsimp only [C_dom]
    rw [Real.mul_rpow hlam.le hr.le]
    have hrpow : r ^ (d : ℝ) * r ^ (-((d : ℝ) + 1)) = r⁻¹ := by
      rw [← Real.rpow_add hr]
      have : (d : ℝ) + -((d : ℝ) + 1) = -1 := by ring
      rw [this, Real.rpow_neg_one]
    rw [← Real.rpow_natCast r d]
    calc ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * lam ^ (-((d : ℝ) + 1)) *
          (2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r⁻¹)
        = (2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * lam ^ (-((d : ℝ) + 1))) *
            (r ^ (d : ℝ) * r ^ (-((d : ℝ) + 1))) := by rw [hrpow]; ring
      _ = (2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * r ^ (d : ℝ)) *
            (lam ^ (-((d : ℝ) + 1)) * r ^ (-((d : ℝ) + 1))) := by ring
  rw [hrew] at hmono
  have hfac_nn : 0 ≤ 2 * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      ((d + 1).factorial : ℝ) * Real.exp (-lam * r) * r ^ d := by
    have hω := measureReal_unitBall_pos d
    positivity
  exact hmono.trans (mul_le_of_le_one_right hfac_nn hlamr_le)

private lemma integral_ballAvg_mul_le_lpow (x₀ : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_int : Integrable (fun x ↦ u x ^ (2 ^ K)) volume) :
    let V := volume.real (Metric.ball x₀ δ)
    let gδ : EuclideanSpace ℝ (Fin d) → ℝ :=
      (Metric.ball x₀ δ).indicator fun _ ↦ V⁻¹
    ∫ x, gδ x * u x ≤ V ^ (-(((2 : ℝ) ^ K)⁻¹)) * (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹) := by
  intro V gδ
  have hV_pos : 0 < V := by
    dsimp only [V]
    rw [measureReal_ball_euclidean hδ x₀]
    exact mul_pos (pow_pos hδ d) (measureReal_unitBall_pos d)
  let pE : ℝ := (2 : ℝ) ^ K
  have hpE_ge2 : (2 : ℝ) ≤ pE := by
    dsimp only [pE]
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
    simpa only [pow_one] using h1
  have hpE_gt1 : 1 < pE := by linarith
  let qE : ℝ := pE / (pE - 1)
  have hqE_pos : 0 < qE := div_pos (by linarith) (by linarith)
  have hconj : qE.HolderConjugate pE := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [qE]; rw [one_lt_div (by linarith)]; linarith, ?_⟩
    dsimp only [qE]
    have hp0 : pE ≠ 0 := by linarith
    have hp1 : pE - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]; ring
  have hg_nn : 0 ≤ᵐ[volume] gδ :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hV_pos.le) x
  have hu_ae_nn : 0 ≤ᵐ[volume] u := ae_of_all _ hu_nn
  have hg_mem : MemLp gδ (ENNReal.ofReal qE) volume := by
    have hq0 : ENNReal.ofReal qE ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hqE_pos
    have hq_top : ENNReal.ofReal qE ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (integrable_norm_rpow_iff
      (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      hq0 hq_top).mp ?_
    rw [ENNReal.toReal_ofReal hqE_pos.le]
    have heq : (fun x ↦ ‖gδ x‖ ^ qE) = (Metric.ball x₀ δ).indicator (fun _ ↦ (V⁻¹) ^ qE) := by
      ext x; dsimp only [gδ]
      by_cases hx : x ∈ Metric.ball x₀ δ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero,
          Real.zero_rpow hqE_pos.ne']
    rw [heq]
    exact (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne).integrable_indicator
      Metric.isOpen_ball.measurableSet
  have hu_mem : MemLp u (ENNReal.ofReal pE) volume := by
    have hp0 : ENNReal.ofReal pE ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    have hp_top : ENNReal.ofReal pE ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (integrable_norm_rpow_iff hu_meas.aestronglyMeasurable hp0 hp_top).mp ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    refine hu_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hu_nn x)]
    have hnat : pE = ((2 ^ K : ℕ) : ℝ) := by dsimp only [pE]; push_cast; rfl
    rw [hnat, Real.rpow_natCast]
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hg_nn hu_ae_nn hg_mem hu_mem
  have hg_eval : (∫ x, gδ x ^ qE) ^ (1 / qE) = V ^ (-pE⁻¹) := by
    have heq : (fun x ↦ gδ x ^ qE) = (Metric.ball x₀ δ).indicator (fun _ ↦ (V⁻¹) ^ qE) := by
      ext x; dsimp only [gδ]
      by_cases hx : x ∈ Metric.ball x₀ δ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.zero_rpow hqE_pos.ne']
    rw [heq, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      Real.inv_rpow hV_pos.le, ← Real.rpow_neg hV_pos.le,
      show V * V ^ (-qE) = V ^ (1 : ℝ) * V ^ (-qE) by rw [Real.rpow_one],
      ← Real.rpow_add hV_pos, ← Real.rpow_mul hV_pos.le]
    congr 1
    have hsum := hconj.inv_add_inv_eq_one
    have hqne : qE ≠ 0 := hqE_pos.ne'
    rw [one_div]
    have h1 : (1 + -qE) * qE⁻¹ = qE⁻¹ - 1 := by field_simp [hqne]; ring
    rw [h1]; linarith
  have hu_eval : ∫ x, u x ^ pE = ∫ x, u x ^ (2 ^ K) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hnat : pE = ((2 ^ K : ℕ) : ℝ) := by dsimp only [pE]; push_cast; rfl
    rw [hnat, Real.rpow_natCast]
  rw [hg_eval, hu_eval, one_div] at hhol
  exact hhol

/-- Annular transition probability bound obtained by combining the tilted band CKS iteration
with Duhamel restoration of large jumps, taking $\varepsilon \downarrow 0$, $K \to \infty$, and
ball-average radius $\delta \downarrow 0$. -/
private lemma annulus_integral_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {C_J C_M C_CKS C_exp R r t lam N : ℝ}
    (_hC_J : 0 < C_J) (hC_M : 0 < C_M) (hC_CKS : 0 < C_CKS) (_hC_exp : 0 < C_exp)
    (hK_trunc : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε))
    (hK_band : ∀ ε > 0, ∀ R' > 0, IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R')
      (C_J / stableLikeScale β α ε))
    (hsq : ∀ R' > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R') volume ∧
      ∫ y in Metric.closedBall x R', ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
        C_M * R' ^ 2 / stableLikeScale β α R')
    (hCKS : ∀ {R' t' L_ψ Γ' M' : ℝ}, 0 < R' → 0 < t' → 0 ≤ Γ' →
      ∀ {ψ_t : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable ψ_t → (∀ x, |ψ_t x| ≤ L_ψ) →
        (∀ ε > 0, ∀ x,
          ∫ y, Real.sinh (ψ_t x - ψ_t y) ^ 2 * bandJumpKernel β α ψ κ ε R' x y ≤ Γ') →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
          (∀ x, |f x| ≤ M') → Integrable f volume → ∀ K : ℕ, 1 ≤ K →
            ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
              let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
                Real.exp (ψ_t x) * kernelSemigroup (bandJumpKernel β α ψ κ ε R')
                  (C_J / stableLikeScale β α ε) t' (fun y ↦ Real.exp (-ψ_t y) * f y) x
              (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹) ≤
                C_CKS * Real.exp (C_exp * Γ' * t') *
                  (stableLikeScaleInv β α t' ^ (-(d : ℝ)) + R' ^ (-(d : ℝ))) ^
                    ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
                  Real.sqrt (∫ x, f x ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hR : 0 < R) (hr : 0 < r) (ht_pos : 0 < t) (hlam : 0 < lam) (hlamr_ge1 : 1 ≤ lam * r)
    (h4lamR : 4 * lam * R = Real.log (stableLikeScale β α R / t))
    (hNr : r < N) :
    let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let C_f2 : ℝ := Real.sqrt (2 * (d : ℝ) * ωd * ((d + 1).factorial : ℝ))
    ∫ y in Metric.ball x₀ N \ Metric.ball x₀ r, p t x₀ y ≤
      C_CKS * Real.exp (C_exp * C_M) *
        Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
        (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) +
      2 * C_J * t / stableLikeScale β α R := by
  intro ωd C_f2
  have hadm := hsys.admissible
  have hd := hadm.one_le_dim
  have hωd : 0 < ωd := measureReal_unitBall_pos d
  have hC_f2 : 0 ≤ C_f2 := Real.sqrt_nonneg _
  have hΦR : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hQ_pos : 0 < stableLikeScale β α R / t := div_pos hΦR ht_pos
  have hN : 0 < N := hr.trans hNr
  let Γ : ℝ := C_M / t
  have hΓ_nn : 0 ≤ Γ := div_nonneg hC_M.le ht_pos.le
  have hΓt : Γ * t = C_M := div_mul_cancel₀ C_M ht_pos.ne'
  let AN : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ N \ Metric.ball x₀ r
  have hAN_meas : MeasurableSet AN :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hAN_fin : volume AN < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_ball.measure_lt_top
  let indAN : EuclideanSpace ℝ (Fin d) → ℝ := AN.indicator fun _ ↦ (1 : ℝ)
  have hindAN_meas : Measurable indAN := measurable_const.indicator hAN_meas
  have hindAN_bdd : ∀ x, |indAN x| ≤ 1 := fun x ↦ by
    dsimp only [indAN]
    by_cases hx : x ∈ AN
    · rw [Set.indicator_of_mem hx, abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one
  have hindAN_int : Integrable indAN volume :=
    (integrableOn_const hAN_fin.ne).integrable_indicator hAN_meas
  let ψN : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(lam * min ‖x - x₀‖ N)
  have hψN_meas : Measurable ψN :=
    (measurable_const.mul ((continuous_norm.measurable.comp
      (measurable_id.sub measurable_const)).min measurable_const)).neg
  have hψN_bdd : ∀ x, |ψN x| ≤ lam * N := fun x ↦ by
    dsimp only [ψN]
    rw [abs_neg, abs_mul, abs_of_pos hlam, abs_of_nonneg (le_min (norm_nonneg _) hN.le)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le
  have hψN_sinh : ∀ ε > 0, ∀ x,
      ∫ y, Real.sinh (ψN x - ψN y) ^ 2 * bandJumpKernel β α ψ κ ε R x y ≤ Γ := fun ε hε x ↦ by
    have h1 := tilted_cutoff_sinh_le hadm hsq hK_band x₀ hlam hR hN.le ε hε x
    refine h1.trans_eq ?_
    rw [h4lamR, Real.exp_log hQ_pos]
    dsimp only [Γ]
    field_simp [hΦR.ne', ht_pos.ne']
  let fN : EuclideanSpace ℝ (Fin d) → ℝ := AN.indicator fun y ↦ Real.exp (-lam * ‖y - x₀‖)
  have hfN_meas : Measurable fN :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.comp (continuous_id.sub continuous_const)))).measurable.indicator hAN_meas
  have hfN_nn : ∀ y, 0 ≤ fN y := fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) y
  have hfN_bdd : ∀ y, |fN y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hfN_nn y)]
    dsimp only [fN]
    by_cases hy : y ∈ AN
    · rw [Set.indicator_of_mem hy]
      exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x₀)])
    · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  have hfN_int : Integrable fN volume :=
    hindAN_int.mono' hfN_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hfN_nn y)]
      dsimp only [fN, indAN]
      by_cases hy : y ∈ AN
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x₀)])
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
  have huntilt : (fun y ↦ Real.exp (-ψN y) * fN y) = indAN := by
    ext y; dsimp only [ψN, fN, indAN]
    by_cases hy : y ∈ AN
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hyN : ‖y - x₀‖ ≤ N := by
        simp only [AN, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm] at hy
        exact hy.1.le
      rw [min_eq_left hyN, neg_neg, ← Real.exp_add]
      have : lam * ‖y - x₀‖ + -lam * ‖y - x₀‖ = 0 := by ring
      rw [this, Real.exp_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  have hfN_sqrt_le : Real.sqrt (∫ y, fN y ^ 2) ≤
      C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d) := by
    have h1 := integral_fN_sq_le (N := N) hd x₀ hr hlam hlamr_ge1
    have h2 := Real.sqrt_le_sqrt h1
    refine h2.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  -- Step 1a: For every δ ∈ (0, N), average over B(x₀, δ) satisfies the K → ∞ bound
  have havg_bd : ∀ δ ∈ Ioo 0 N,
      let V := volume.real (Metric.ball x₀ δ)
      let gδ : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball x₀ δ).indicator fun _ ↦ V⁻¹
      ∫ x, gδ x * subMarkovOp Set.univ p t indAN volume x ≤
        Real.exp (lam * δ) * (C_CKS * Real.exp (C_exp * C_M) *
          Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
          (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) +
        2 * C_J * t / stableLikeScale β α R := fun δ hδ ↦ by
    intro V gδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < N := hδ.2
    have hV_pos : 0 < V := by
      dsimp only [V]; rw [measureReal_ball_euclidean hδ_pos x₀]
      exact mul_pos (pow_pos hδ_pos d) hωd
    have hgδ_meas : Measurable gδ := measurable_const.indicator Metric.isOpen_ball.measurableSet
    have hgδ_bdd : ∀ x, |gδ x| ≤ V⁻¹ := fun x ↦ by
      dsimp only [gδ]
      by_cases hx : x ∈ Metric.ball x₀ δ
      · rw [Set.indicator_of_mem hx, abs_of_pos (inv_pos.mpr hV_pos)]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact inv_nonneg.mpr hV_pos.le
    have hgδ_int : Integrable gδ volume :=
      (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne).integrable_indicator
        Metric.isOpen_ball.measurableSet
    have hgδ_l1 : ∫ x, |gδ x| = 1 := by
      have heq : (fun x ↦ |gδ x|) = gδ := by
        ext x; exact abs_of_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hV_pos.le) x)
      rw [heq, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
        smul_eq_mul, mul_inv_cancel₀ hV_pos.ne']
    let S_sc : ℝ := stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))
    have hS_sc : 0 < S_sc :=
      add_pos (Real.rpow_pos_of_pos (stableLikeScaleInv_pos β α ht_pos) _)
        (Real.rpow_pos_of_pos hR _)
    -- For every K ≥ 1, take ε ↓ 0
    have hK_bd : ∀ K : ℕ, 1 ≤ K →
        ∫ x, gδ x * subMarkovOp Set.univ p t indAN volume x ≤
          Real.exp (lam * δ) * V ^ (-(((2 : ℝ) ^ K)⁻¹)) *
            (C_CKS * Real.exp (C_exp * C_M) * S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
              (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) +
          2 * C_J * t / stableLikeScale β α R := fun K hK1 ↦ by
      obtain ⟨ε₀, hε₀, hCKS_bd⟩ :=
        hCKS hR ht_pos hΓ_nn hψN_meas hψN_bdd hψN_sinh hfN_meas hfN_nn hfN_bdd hfN_int K hK1
      have hlim_eps := tendsto_integral_mul_kernelSemigroup_truncJumpKernel hsys hK_trunc
        hindAN_meas hindAN_bdd hindAN_int hgδ_meas hgδ_bdd hgδ_int ht_pos
      refine le_of_tendsto hlim_eps ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hR)] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le0 : ε ≤ ε₀ := (hε.2.trans_le (min_le_left _ _)).le
      have hε_leR : ε ≤ R := (hε.2.trans_le (min_le_right _ _)).le
      let K_tr := truncJumpKernel β α ψ κ ε
      let K_bd := bandJumpKernel β α ψ κ ε R
      let Λ_ε := C_J / stableLikeScale β α ε
      have hKt := hK_trunc ε hε_pos
      have hKb := hK_band ε hε_pos R hR
      -- Duhamel difference between truncJumpKernel and bandJumpKernel
      have hdiff_rate : ∀ x,
          ∫ y, (K_tr x y - K_bd x y) ≤ C_J / stableLikeScale β α R := fun x ↦ by
        have heq : (fun y ↦ K_tr x y - K_bd x y) = fun y ↦ truncJumpKernel β α ψ κ R x y :=
          funext fun y ↦ truncJumpKernel_sub_bandJumpKernel_eq hε_leR x y
        rw [heq]
        exact (hK_trunc R hR).integral_le x
      have hduh := abs_integral_mul_kernelSemigroup_sub_le hKb hKt
        (fun x y ↦ bandJumpKernel_le_truncJumpKernel hadm ε R x y) hdiff_rate
        hgδ_meas hgδ_bdd hgδ_int hindAN_meas hindAN_bdd ht_pos.le
      rw [hgδ_l1, mul_one, mul_one] at hduh
      have hP_split : ∫ x, gδ x * kernelSemigroup K_tr Λ_ε t indAN x ≤
          (∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x) +
            2 * C_J * t / stableLikeScale β α R := by
        have hsub_eq : (∫ x, gδ x * kernelSemigroup K_tr Λ_ε t indAN x) -
            (∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x) =
            ∫ x, gδ x * (kernelSemigroup K_tr Λ_ε t indAN x -
              kernelSemigroup K_bd Λ_ε t indAN x) := by
          have hi1 : Integrable (fun x ↦ gδ x * kernelSemigroup K_tr Λ_ε t indAN x) volume :=
            (hgδ_int.abs.const_mul 1).mono'
              (hgδ_meas.mul (measurable_kernelSemigroup hKt hindAN_meas t)).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, one_mul]
                exact mul_le_of_le_one_right (abs_nonneg _)
                  (abs_kernelSemigroup_le hKt hindAN_meas hindAN_bdd ht_pos.le x))
          have hi2 : Integrable (fun x ↦ gδ x * kernelSemigroup K_bd Λ_ε t indAN x) volume :=
            (hgδ_int.abs.const_mul 1).mono'
              (hgδ_meas.mul (measurable_kernelSemigroup hKb hindAN_meas t)).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, one_mul]
                exact mul_le_of_le_one_right (abs_nonneg _)
                  (abs_kernelSemigroup_le hKb hindAN_meas hindAN_bdd ht_pos.le x))
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        have h1 : (∫ x, gδ x * kernelSemigroup K_tr Λ_ε t indAN x) -
            (∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x) ≤
            2 * (C_J / stableLikeScale β α R) * t := by
          rw [hsub_eq]; exact (le_abs_self _).trans hduh
        have h2 : 2 * (C_J / stableLikeScale β α R) * t =
            2 * C_J * t / stableLikeScale β α R := by ring
        linarith
      -- Bound ∫ gδ * P_t^{band} indAN via tilted u and Hölder
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        Real.exp (ψN x) * kernelSemigroup K_bd Λ_ε t (fun y ↦ Real.exp (-ψN y) * fN y) x
      have hu_meas : Measurable u :=
        (Real.continuous_exp.measurable.comp hψN_meas).mul
          (measurable_kernelSemigroup hKb
            ((Real.continuous_exp.measurable.comp hψN_meas.neg).mul hfN_meas) t)
      have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
        mul_nonneg (Real.exp_pos _).le (kernelSemigroup_nonneg hKb
          (fun y ↦ mul_nonneg (Real.exp_pos _).le (hfN_nn y)) ht_pos.le x)
      have hu_bdd : ∀ x, |u x| ≤ Real.exp (lam * N) := fun x ↦ by
        rw [abs_of_nonneg (hu_nn x)]
        dsimp only [u]; rw [huntilt]
        calc Real.exp (ψN x) * kernelSemigroup K_bd Λ_ε t indAN x
            ≤ Real.exp (lam * N) * 1 := mul_le_mul
              (Real.exp_le_exp.mpr ((le_abs_self _).trans (hψN_bdd x)))
              ((le_abs_self _).trans
                (abs_kernelSemigroup_le hKb hindAN_meas hindAN_bdd ht_pos.le x))
              (kernelSemigroup_nonneg hKb (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                ht_pos.le x) (Real.exp_pos _).le
          _ = Real.exp (lam * N) := mul_one _
      have hu_int1 : Integrable u volume := by
        have hi_raw := (integrable_kernelSemigroup_and_le hKb hindAN_meas hindAN_bdd hindAN_int
          ht_pos.le).1
        refine (hi_raw.abs.const_mul (Real.exp (lam * N))).mono' hu_meas.aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (hu_nn x)]
        dsimp only [u]; rw [huntilt]
        exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hψN_bdd x)))
          (le_abs_self _) (kernelSemigroup_nonneg hKb
            (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) ht_pos.le x)
          (Real.exp_pos _).le
      have hu_int_pow : Integrable (fun x ↦ u x ^ (2 ^ K)) volume := by
        have hpow_ge1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
        refine (hu_int1.abs.const_mul (Real.exp (lam * N) ^ (2 ^ K - 1))).mono'
          (hu_meas.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (hu_nn x) _), abs_of_nonneg (hu_nn x)]
        have hsp : u x ^ (2 ^ K) = u x ^ (2 ^ K - 1) * u x := by
          rw [← pow_succ, Nat.sub_add_cancel hpow_ge1]
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hu_nn x) (by simpa [abs_of_nonneg (hu_nn x)] using hu_bdd x) _)
          (hu_nn x)
      have hband_le_u : ∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x ≤
          Real.exp (lam * δ) * ∫ x, gδ x * u x := by
        rw [← integral_const_mul]
        have hi_lhs : Integrable (fun x ↦ gδ x * kernelSemigroup K_bd Λ_ε t indAN x) volume :=
          (hgδ_int.abs.const_mul 1).mono'
            (hgδ_meas.mul (measurable_kernelSemigroup hKb hindAN_meas t)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, one_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_kernelSemigroup_le hKb hindAN_meas hindAN_bdd ht_pos.le x))
        have hi_rhs : Integrable (fun x ↦ Real.exp (lam * δ) * (gδ x * u x)) volume :=
          ((hgδ_int.abs.const_mul (Real.exp (lam * N))).mono'
            (hgδ_meas.mul hu_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
              exact (mul_le_mul_of_nonneg_left (hu_bdd x) (abs_nonneg _)).trans_eq
                (mul_comm _ _))).const_mul _
        refine integral_mono hi_lhs hi_rhs fun x ↦ ?_
        dsimp only [gδ]
        by_cases hx : x ∈ Metric.ball x₀ δ
        · rw [Set.indicator_of_mem hx]
          have hxδ : ‖x - x₀‖ ≤ δ := by
            simp only [Metric.mem_ball, dist_eq_norm] at hx; exact hx.le
          have hxN : ‖x - x₀‖ ≤ N := hxδ.trans hδ_lt.le
          have hψx : ψN x = -(lam * ‖x - x₀‖) := by
            dsimp only [ψN]; rw [min_eq_left hxN]
          have hu_eq : u x = Real.exp (-(lam * ‖x - x₀‖)) *
              kernelSemigroup K_bd Λ_ε t indAN x := by
            dsimp only [u]; rw [huntilt, hψx]
          rw [hu_eq]
          have hKnn : 0 ≤ kernelSemigroup K_bd Λ_ε t indAN x :=
            kernelSemigroup_nonneg hKb
              (fun y ↦ Set.indicator_nonneg (s := AN) (fun _ _ ↦ zero_le_one) y) ht_pos.le x
          have hexp_ge : 1 ≤ Real.exp (lam * δ) * Real.exp (-(lam * ‖x - x₀‖)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          calc V⁻¹ * kernelSemigroup K_bd Λ_ε t indAN x
              = 1 * (V⁻¹ * kernelSemigroup K_bd Λ_ε t indAN x) := (one_mul _).symm
            _ ≤ (Real.exp (lam * δ) * Real.exp (-(lam * ‖x - x₀‖))) *
                  (V⁻¹ * kernelSemigroup K_bd Λ_ε t indAN x) :=
                mul_le_mul_of_nonneg_right hexp_ge (mul_nonneg (inv_nonneg.mpr hV_pos.le) hKnn)
            _ = Real.exp (lam * δ) *
                  (V⁻¹ * (Real.exp (-(lam * ‖x - x₀‖)) *
                    kernelSemigroup K_bd Λ_ε t indAN x)) := by ring
        · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, mul_zero]
      have hhol := integral_ballAvg_mul_le_lpow x₀ hδ_pos hK1 hu_meas hu_nn hu_int_pow
      have hcks := hCKS_bd ε ⟨hε_pos, hε_le0⟩
      dsimp only at hcks
      rw [mul_assoc C_exp Γ t, hΓt] at hcks
      have hcks2 : (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹) ≤
          C_CKS * Real.exp (C_exp * C_M) * S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
            (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) :=
        hcks.trans (mul_le_mul_of_nonneg_left hfN_sqrt_le (by positivity))
      have hband_bd : ∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x ≤
          Real.exp (lam * δ) * V ^ (-(((2 : ℝ) ^ K)⁻¹)) *
            (C_CKS * Real.exp (C_exp * C_M) * S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
              (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) := by
        calc ∫ x, gδ x * kernelSemigroup K_bd Λ_ε t indAN x
            ≤ Real.exp (lam * δ) * ∫ x, gδ x * u x := hband_le_u
          _ ≤ Real.exp (lam * δ) *
                (V ^ (-(((2 : ℝ) ^ K)⁻¹)) * (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹)) :=
              mul_le_mul_of_nonneg_left hhol (Real.exp_pos _).le
          _ = Real.exp (lam * δ) * V ^ (-(((2 : ℝ) ^ K)⁻¹)) *
                (∫ x, u x ^ (2 ^ K)) ^ (((2 : ℝ) ^ K)⁻¹) := by ring
          _ ≤ Real.exp (lam * δ) * V ^ (-(((2 : ℝ) ^ K)⁻¹)) *
                (C_CKS * Real.exp (C_exp * C_M) * S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
                  (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) :=
              mul_le_mul_of_nonneg_left hcks2 (by positivity)
      exact hP_split.trans (add_le_add hband_bd le_rfl)
    -- Take K → ∞ for fixed δ
    have hpow_lim : Tendsto (fun K : ℕ ↦ ((2 : ℝ) ^ K)⁻¹) atTop (nhds 0) := by
      have h1 : (fun K : ℕ ↦ ((2 : ℝ) ^ K)⁻¹) = fun K : ℕ ↦ ((1 / 2 : ℝ) ^ K) := by
        ext K; rw [one_div, inv_pow]
      rw [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hV_lim : Tendsto (fun K : ℕ ↦ V ^ (-(((2 : ℝ) ^ K)⁻¹))) atTop (nhds 1) := by
      have h1 : Tendsto (fun K : ℕ ↦ V ^ (-(((2 : ℝ) ^ K)⁻¹))) atTop (nhds (V ^ (-(0 : ℝ)))) :=
        (Real.continuousAt_const_rpow hV_pos.ne').tendsto.comp hpow_lim.neg
      rwa [neg_zero, Real.rpow_zero] at h1
    have hS_lim : Tendsto (fun K : ℕ ↦ S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹)) atTop
        (nhds (Real.sqrt S_sc)) := by
      have h1 : Tendsto (fun K : ℕ ↦ S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹)) atTop
          (nhds (S_sc ^ ((1 / 2 : ℝ) - 0))) :=
        (Real.continuousAt_const_rpow hS_sc.ne').tendsto.comp (tendsto_const_nhds.sub hpow_lim)
      rwa [sub_zero, ← Real.sqrt_eq_rpow] at h1
    have hrhs_lim : Tendsto (fun K : ℕ ↦
        Real.exp (lam * δ) * V ^ (-(((2 : ℝ) ^ K)⁻¹)) *
          (C_CKS * Real.exp (C_exp * C_M) * S_sc ^ ((1 / 2 : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
            (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) +
        2 * C_J * t / stableLikeScale β α R) atTop
        (nhds (Real.exp (lam * δ) * (C_CKS * Real.exp (C_exp * C_M) *
          Real.sqrt S_sc * (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) +
        2 * C_J * t / stableLikeScale β α R)) := by
      have h1 := (((tendsto_const_nhds (x := Real.exp (lam * δ))).mul hV_lim).mul
        (((tendsto_const_nhds (x := C_CKS * Real.exp (C_exp * C_M))).mul hS_lim).mul
          (tendsto_const_nhds
            (x := C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))))).add
        (tendsto_const_nhds (x := 2 * C_J * t / stableLikeScale β α R))
      simpa only [mul_one] using h1
    exact ge_of_tendsto hrhs_lim (eventually_atTop.mpr ⟨1, fun K hK1 ↦ hK_bd K hK1⟩)
  -- Step 1b: Take δ ↓ 0 using continuity of subMarkovOp Set.univ p t indAN
  have hindAN_l2 : MemLp indAN 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact memLp_two_of_bdd_integrable hindAN_meas hindAN_bdd hindAN_int
  have hP_cont : Continuous (subMarkovOp Set.univ p t indAN volume) := by
    have h1 := continuousOn_subMarkovOp_of_memLp hsys isOpen_univ ht_pos hindAN_l2
    rw [hsys.killedFamily.pD_univ, continuousOn_univ] at h1
    exact h1
  have havg_lim : Tendsto (fun δ : ℝ ↦
      ∫ x, ((Metric.ball x₀ δ).indicator fun _ ↦ (volume.real (Metric.ball x₀ δ))⁻¹) x *
        subMarkovOp Set.univ p t indAN volume x)
      (nhdsWithin 0 (Ioi 0)) (nhds (subMarkovOp Set.univ p t indAN volume x₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc := (Metric.tendsto_nhds.mp (hP_cont.tendsto x₀)) (ε / 2) (by positivity)
    rw [Metric.eventually_nhds_iff] at hc
    obtain ⟨δ₁, hδ₁, hball⟩ := hc
    filter_upwards [Ioo_mem_nhdsGT hδ₁] with δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hV_pos : 0 < volume.real (Metric.ball x₀ δ) := by
      rw [measureReal_ball_euclidean hδ_pos x₀]
      exact mul_pos (pow_pos hδ_pos d) hωd
    let V := volume.real (Metric.ball x₀ δ)
    let gδ : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball x₀ δ).indicator fun _ ↦ V⁻¹
    have hint_P : IntegrableOn (subMarkovOp Set.univ p t indAN volume)
        (Metric.ball x₀ δ) volume :=
      hP_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ δ) |>.mono_set
        Metric.ball_subset_closedBall
    have havg_eq : ∫ x, gδ x * subMarkovOp Set.univ p t indAN volume x =
        V⁻¹ * ∫ x in Metric.ball x₀ δ, subMarkovOp Set.univ p t indAN volume x := by
      have h1 : (fun x ↦ gδ x * subMarkovOp Set.univ p t indAN volume x) =
          (Metric.ball x₀ δ).indicator
            (fun x ↦ V⁻¹ * subMarkovOp Set.univ p t indAN volume x) := by
        ext x; dsimp only [gδ]
        by_cases hx : x ∈ Metric.ball x₀ δ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
      rw [h1, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
    rw [Real.dist_eq, havg_eq]
    have hdiff_eq : V⁻¹ * (∫ x in Metric.ball x₀ δ, subMarkovOp Set.univ p t indAN volume x) -
          subMarkovOp Set.univ p t indAN volume x₀ =
        V⁻¹ * ∫ x in Metric.ball x₀ δ,
          (subMarkovOp Set.univ p t indAN volume x -
            subMarkovOp Set.univ p t indAN volume x₀) := by
      rw [integral_sub hint_P (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne),
        setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hV_pos.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    have hlt_int : |∫ x in Metric.ball x₀ δ,
          (subMarkovOp Set.univ p t indAN volume x -
            subMarkovOp Set.univ p t indAN volume x₀)| ≤
        ∫ x in Metric.ball x₀ δ,
          |subMarkovOp Set.univ p t indAN volume x -
            subMarkovOp Set.univ p t indAN volume x₀| := abs_integral_le_integral_abs
    have hε2 : ∫ x in Metric.ball x₀ δ,
          |subMarkovOp Set.univ p t indAN volume x -
            subMarkovOp Set.univ p t indAN volume x₀| ≤ (ε / 2) * V := by
      have hint_abs : IntegrableOn (fun x ↦ |subMarkovOp Set.univ p t indAN volume x -
          subMarkovOp Set.univ p t indAN volume x₀|) (Metric.ball x₀ δ) volume :=
        (hint_P.sub (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)).abs
      have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε / 2)
          (Metric.ball x₀ δ) volume :=
        integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      refine (setIntegral_mono_on hint_abs hint_c Metric.isOpen_ball.measurableSet
        fun x hx ↦ ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
      have h1 := hball (lt_trans hx hδ.2)
      rw [Real.dist_eq] at h1
      exact h1.le
    calc V⁻¹ * |∫ x in Metric.ball x₀ δ,
            (subMarkovOp Set.univ p t indAN volume x -
              subMarkovOp Set.univ p t indAN volume x₀)|
        ≤ V⁻¹ * ((ε / 2) * V) :=
          mul_le_mul_of_nonneg_left (hlt_int.trans hε2) (inv_nonneg.mpr hV_pos.le)
      _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hV_pos.ne', mul_one]
      _ < ε := half_lt_self hε
  have hP_val : subMarkovOp Set.univ p t indAN volume x₀ =
      ∫ y in AN, p t x₀ y := by
    rw [subMarkovOp_of_pos Set.univ p ht_pos indAN volume x₀, Measure.restrict_univ]
    have h1 : (fun y ↦ p t x₀ y * indAN y) = AN.indicator (fun y ↦ p t x₀ y) := by
      ext y; dsimp only [indAN]
      by_cases hy : y ∈ AN
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    rw [h1, integral_indicator hAN_meas]
  rw [← hP_val]
  have hcont_rhs : Tendsto (fun δ : ℝ ↦
      Real.exp (lam * δ) * (C_CKS * Real.exp (C_exp * C_M) *
        Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
        (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))) +
      2 * C_J * t / stableLikeScale β α R)
      (nhdsWithin 0 (Ioi 0))
      (nhds (C_CKS * Real.exp (C_exp * C_M) *
        Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
        (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) +
      2 * C_J * t / stableLikeScale β α R)) := by
    have hexp0 : Tendsto (fun δ : ℝ ↦ Real.exp (lam * δ)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun δ : ℝ ↦ Real.exp (lam * δ)) (nhds 0) (nhds (Real.exp (lam * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, Real.exp_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using (hexp0.mul tendsto_const_nhds).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto havg_lim hcont_rhs
    (eventually_of_mem (Ioo_mem_nhdsGT hN) fun δ hδ ↦ havg_bd δ hδ)

/-- Uniform small-time exterior transition probability tail bound: for every $\eta > 0$ there
exists $c_0 > 0$ such that for all $r > 0$, all $t \in (0, c_0 \Phi_{\beta,\alpha}(r)]$, and
all $x_0 \in \mathbb{R}^d$, $\mathrm{transitionProb}\,p\,t\,x_0\,B(x_0, r)^c \le \eta$. -/
theorem exists_smallTime_exterior_transitionProb_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∀ η > 0, ∃ c₀ > 0, ∀ r > 0, ∀ t ∈ Ioc 0 (c₀ * stableLikeScale β α r),
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        transitionProb p t x₀ (Metric.ball x₀ r)ᶜ volume ≤ η := by
  have hadm := hsys.admissible
  have hd := hadm.one_le_dim
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨C_J, hC_J, hK_trunc, hK_band⟩ := exists_isBoundedSymmetricKernel_truncJumpKernel hadm
  obtain ⟨C_M, hC_M, hsq⟩ := exists_jumpKernel_sq_moment_le hadm
  obtain ⟨C_CKS, hC_CKS, C_exp, hC_exp, hCKS⟩ :=
    exists_tilted_band_l2_to_lpow_le hadm hK_band
  let M : ℕ := Nat.ceil (4 * (d : ℝ) / α) + 16
  have hM_ge16 : 16 ≤ M := Nat.le_add_left 16 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_exp : (d : ℝ) / (2 * α) + 2 ≤ (M : ℝ) / 8 := by
    have hceil : 4 * (d : ℝ) / α ≤ (Nat.ceil (4 * (d : ℝ) / α) : ℝ) := Nat.le_ceil _
    have hM_cast : (M : ℝ) = (Nat.ceil (4 * (d : ℝ) / α) : ℝ) + 16 := by
      dsimp only [M]; push_cast; rfl
    rw [hM_cast]
    have : 4 * (d : ℝ) / α / 8 = (d : ℝ) / (2 * α) := by ring
    linarith
  let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd : 0 < ωd := measureReal_unitBall_pos d
  let C_f2 : ℝ := Real.sqrt (2 * (d : ℝ) * ωd * ((d + 1).factorial : ℝ))
  have hC_f2 : 0 ≤ C_f2 := Real.sqrt_nonneg _
  let C_tot : ℝ := C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 *
      (M : ℝ) ^ ((d : ℝ) / 2) * C_f2 + 2 * C_J
  have hC_tot : 0 < C_tot := by
    have h1 : 0 ≤ C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 *
        (M : ℝ) ^ ((d : ℝ) / 2) * C_f2 := by positivity
    linarith
  intro η hη
  let c₀ : ℝ := min (((M : ℝ) ^ 2 * Real.exp 4)⁻¹) (η / (C_tot * (M : ℝ) ^ 2 + 1))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀, hc₀, fun r hr t ht x₀ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ c₀ * stableLikeScale β α r := ht.2
  let R : ℝ := r / (M : ℝ)
  have hR : 0 < R := div_pos hr hM_pos
  have hΦr : 0 < stableLikeScale β α r := stableLikeScale_pos β α hr
  have hΦR : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hΦ_cmp : stableLikeScale β α r ≤ (M : ℝ) ^ 2 * stableLikeScale β α R := by
    have h1 := stableLikeScale_mul_le β hα₂.le hM_ge1 hR
    have hMr : (M : ℝ) * R = r := mul_div_cancel₀ r hM_pos.ne'
    rw [hMr, Real.rpow_two] at h1
    exact h1
  let Q : ℝ := stableLikeScale β α R / t
  have hQ_ge_e4 : Real.exp 4 ≤ Q := by
    have hc1 : c₀ ≤ ((M : ℝ) ^ 2 * Real.exp 4)⁻¹ := min_le_left _ _
    have ht_bd : t ≤ ((M : ℝ) ^ 2 * Real.exp 4)⁻¹ * stableLikeScale β α r :=
      ht_le.trans (mul_le_mul_of_nonneg_right hc1 hΦr.le)
    have h1 : t * ((M : ℝ) ^ 2 * Real.exp 4) ≤ stableLikeScale β α r := by
      have hpos : 0 < (M : ℝ) ^ 2 * Real.exp 4 := by positivity
      have := mul_le_mul_of_nonneg_right ht_bd hpos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at this
    have h2 : t * Real.exp 4 ≤ stableLikeScale β α R := by
      have hM2 : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
      nlinarith [h1, hΦ_cmp]
    exact (le_div_iff₀ ht_pos).mpr (by linarith)
  have hQ_gt1 : 1 < Q := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hQ_ge_e4
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have ht_le_ΦR : t ≤ stableLikeScale β α R := (one_le_div ht_pos).mp hQ_gt1.le
  let lam : ℝ := (4 * R)⁻¹ * Real.log Q
  have hlogQ_ge4 : 4 ≤ Real.log Q := by
    have := Real.log_le_log (Real.exp_pos 4) hQ_ge_e4
    rwa [Real.log_exp] at this
  have hlamR_ge1 : 1 ≤ lam * R := by
    dsimp only [lam]
    have : (4 * R)⁻¹ * Real.log Q * R = Real.log Q / 4 := by field_simp [hR.ne']
    rw [this]; linarith
  have hlam : 0 < lam := pos_of_mul_pos_left (zero_lt_one.trans_le hlamR_ge1) hR.le
  have hlamr_ge1 : 1 ≤ lam * r := by
    have hr_eq : r = (M : ℝ) * R := (mul_div_cancel₀ r hM_pos.ne').symm
    rw [hr_eq, ← mul_assoc, mul_comm lam (M : ℝ), mul_assoc]
    nlinarith [hM_ge1, hlamR_ge1]
  have h4lamR : 4 * lam * R = Real.log Q := by
    dsimp only [lam]; field_simp [hR.ne']
  -- Step 1: Uniform bound on annular transition probabilities for all N > r
  have hann_bd : ∀ N : ℝ, r < N →
      ∫ y in Metric.ball x₀ N \ Metric.ball x₀ r, p t x₀ y ≤
        C_CKS * Real.exp (C_exp * C_M) *
          Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
          (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) +
        2 * C_J * t / stableLikeScale β α R := fun N hNr ↦
    annulus_integral_le hsys hC_J hC_M hC_CKS hC_exp hK_trunc hK_band hsq hCKS x₀
      hR hr ht_pos hlam hlamr_ge1 h4lamR hNr
  -- Step 2: Take N → ∞ by dominated convergence against p t x₀ ·
  have hp_int : Integrable (fun y ↦ p t x₀ y) volume := hp.integrable ht_pos x₀
  have hp_slice_meas : Measurable (fun y ↦ p t x₀ y) :=
    hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hN_lim : Tendsto (fun n : ℕ ↦
      ∫ y in Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r, p t x₀ y)
      atTop (nhds (transitionProb p t x₀ (Metric.ball x₀ r)ᶜ volume)) := by
    rw [transitionProb_apply, ← integral_indicator Metric.isOpen_ball.measurableSet.compl]
    have heq_n : ∀ n : ℕ,
        ∫ y in Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r, p t x₀ y =
        ∫ y, (Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r).indicator
          (fun y ↦ p t x₀ y) y := fun n ↦
      (integral_indicator (Metric.isOpen_ball.measurableSet.diff
        Metric.isOpen_ball.measurableSet)).symm
    simp_rw [heq_n]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ p t x₀ y)
      (fun n ↦ (hp_slice_meas.indicator
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet))
        |>.aestronglyMeasurable)
      hp_int
      (fun n ↦ ae_of_all _ fun y ↦ by
        have hnn := hp.nonneg ht_pos x₀ y
        by_cases hy : y ∈ Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r
        · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg hnn]
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact hnn)
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ (Metric.ball x₀ r)ᶜ
    · rw [Set.indicator_of_mem hy]
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖y - x₀‖) fun n hn ↦ ?_
      have hmem : y ∈ Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r := by
        refine ⟨?_, hy⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖y - x₀‖ ≤ (Nat.ceil ‖y - x₀‖ : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ‖y - x₀‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hy]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hnot : y ∉ Metric.ball x₀ (r + (n : ℝ) + 1) \ Metric.ball x₀ r := fun hm ↦ hy hm.2
      rw [Set.indicator_of_notMem hnot]
  have htrans_le : transitionProb p t x₀ (Metric.ball x₀ r)ᶜ volume ≤
      C_CKS * Real.exp (C_exp * C_M) *
        Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
        (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) +
      2 * C_J * t / stableLikeScale β α R :=
    le_of_tendsto hN_lim (Filter.Eventually.of_forall fun n ↦
      hann_bd (r + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  -- Step 3: Algebraic simplification of the scaling bound to ≤ η
  have hsc_le : stableLikeScaleInv β α t ≤ R := by
    have h1 := stableLikeScaleInv_mono β hα₀ ht_le_ΦR
    rwa [stableLikeScaleInv_stableLikeScale β hα₀ hR] at h1
  have hinv_pos : 0 < stableLikeScaleInv β α t := stableLikeScaleInv_pos β α ht_pos
  have hRpow_le : R ^ (-(d : ℝ)) ≤ stableLikeScaleInv β α t ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hinv_pos hsc_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hsqrt_sum : Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
      Real.sqrt (r ^ d) ≤ Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * Q ^ ((d : ℝ) / (2 * α)) := by
    have hsum_le : stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ)) ≤
        2 * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by linarith
    have hdiv_le : R / stableLikeScaleInv β α t ≤ Q ^ α⁻¹ :=
      div_stableLikeScaleInv_le β hα₀ hα₂.le hR ht_pos ht_le_ΦR
    have hratio : r / stableLikeScaleInv β α t ≤ (M : ℝ) * Q ^ α⁻¹ := by
      have hr_eq : r / stableLikeScaleInv β α t = (M : ℝ) * (R / stableLikeScaleInv β α t) := by
        dsimp only [R]; field_simp [hM_pos.ne', hinv_pos.ne']
      rw [hr_eq]
      exact mul_le_mul_of_nonneg_left hdiv_le hM_pos.le
    calc Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) * Real.sqrt (r ^ d)
        ≤ Real.sqrt (2 * stableLikeScaleInv β α t ^ (-(d : ℝ))) * Real.sqrt (r ^ d) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (r / stableLikeScaleInv β α t) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_mul (by norm_num), mul_assoc, ← Real.sqrt_mul (by positivity),
            ← Real.rpow_natCast r d, Real.rpow_neg hinv_pos.le,
            ← div_eq_inv_mul, ← Real.div_rpow hr.le hinv_pos.le,
            Real.sqrt_eq_rpow ((r / stableLikeScaleInv β α t) ^ (d : ℝ)),
            ← Real.rpow_mul (div_nonneg hr.le hinv_pos.le)]
          congr 2; ring
      _ ≤ Real.sqrt 2 * ((M : ℝ) * Q ^ α⁻¹) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hr.le hinv_pos.le) hratio (by positivity))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * Q ^ ((d : ℝ) / (2 * α)) := by
          rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hQ_pos.le _),
            ← Real.rpow_mul hQ_pos.le, mul_assoc]
          congr 2; field_simp [hα₀.ne']
  have hexp_dec : Real.sqrt (Real.exp (-lam * r)) = Q ^ (-((M : ℝ) / 8)) := by
    have h1 : -lam * r = -((M : ℝ) / 4) * Real.log Q := by
      dsimp only [lam, R]; field_simp [hr.ne', hM_pos.ne']
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, h1, Real.rpow_def_of_pos hQ_pos]
    congr 1; ring
  have hQ_comb : Q ^ ((d : ℝ) / (2 * α)) * Q ^ (-((M : ℝ) / 8)) ≤ Q⁻¹ := by
    rw [← Real.rpow_add hQ_pos, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQ_gt1.le (by linarith [hM_exp])
  have hQinv_le : Q⁻¹ ≤ (M : ℝ) ^ 2 * c₀ := by
    dsimp only [Q]
    rw [inv_div]
    have h1 : t ≤ c₀ * ((M : ℝ) ^ 2 * stableLikeScale β α R) :=
      ht_le.trans (mul_le_mul_of_nonneg_left hΦ_cmp hc₀.le)
    rw [div_le_iff₀ hΦR]
    linarith
  have hterm1 : C_CKS * Real.exp (C_exp * C_M) *
        Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
        (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d)) ≤
      (C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * C_f2) *
        ((M : ℝ) ^ 2 * c₀) := by
    calc C_CKS * Real.exp (C_exp * C_M) *
          Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
          (C_f2 * Real.sqrt (Real.exp (-lam * r)) * Real.sqrt (r ^ d))
        = (C_CKS * Real.exp (C_exp * C_M) * C_f2) *
            (Real.sqrt (stableLikeScaleInv β α t ^ (-(d : ℝ)) + R ^ (-(d : ℝ))) *
              Real.sqrt (r ^ d)) * Real.sqrt (Real.exp (-lam * r)) := by ring
      _ ≤ (C_CKS * Real.exp (C_exp * C_M) * C_f2) *
            (Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * Q ^ ((d : ℝ) / (2 * α))) *
            Q ^ (-((M : ℝ) / 8)) := by
          rw [hexp_dec]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_sum (by positivity))
            (Real.rpow_nonneg hQ_pos.le _)
      _ = (C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * C_f2) *
            (Q ^ ((d : ℝ) / (2 * α)) * Q ^ (-((M : ℝ) / 8))) := by ring
      _ ≤ (C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * C_f2) *
            ((M : ℝ) ^ 2 * c₀) :=
          mul_le_mul_of_nonneg_left (hQ_comb.trans hQinv_le) (by positivity)
  have hterm2 : 2 * C_J * t / stableLikeScale β α R ≤ 2 * C_J * ((M : ℝ) ^ 2 * c₀) := by
    have hrew : 2 * C_J * t / stableLikeScale β α R = 2 * C_J * Q⁻¹ := by
      dsimp only [Q]; rw [inv_div]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hQinv_le (by positivity)
  have hc2 : c₀ ≤ η / (C_tot * (M : ℝ) ^ 2 + 1) := min_le_right _ _
  have htot_bd : C_tot * ((M : ℝ) ^ 2 * c₀) ≤ η := by
    have hden : 0 < C_tot * (M : ℝ) ^ 2 + 1 := by positivity
    have h1 := (le_div_iff₀ hden).mp hc2
    have h2 : C_tot * ((M : ℝ) ^ 2 * c₀) ≤ c₀ * (C_tot * (M : ℝ) ^ 2 + 1) := by nlinarith
    exact h2.trans h1
  calc transitionProb p t x₀ (Metric.ball x₀ r)ᶜ volume
      ≤ (C_CKS * Real.exp (C_exp * C_M) * Real.sqrt 2 * (M : ℝ) ^ ((d : ℝ) / 2) * C_f2) *
          ((M : ℝ) ^ 2 * c₀) + 2 * C_J * ((M : ℝ) ^ 2 * c₀) := by
          linarith only [htrans_le, hterm1, hterm2]
    _ = C_tot * ((M : ℝ) ^ 2 * c₀) := by dsimp only [C_tot]; ring
    _ ≤ η := htot_bd

end TailBound

end ProbabilityTheory

end
