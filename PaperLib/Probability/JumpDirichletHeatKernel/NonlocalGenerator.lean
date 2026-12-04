module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticComparison

import PaperLib.Probability.JumpDirichletHeatKernel.JumpEnergyApprox
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Nonlocal Jump Generator and Green's Identity

Develops the (under standard Lean axioms) pointwise nonlocal generator toolkit for
`IsAdmissibleJumpKernel` needed
throughout the whole-space and boundary Dirichlet heat-kernel proofs:

1. Generalized radial profile moment bounds `radialProfile_rpow_tail_bound`,
   `radialProfile_ball_rpow_bound`, and `radialProfile_compl_ball_bound` for any exponent
   $q > \alpha$.
2. Pointwise nonlocal generator `nonlocalGenerator`, uniform pointwise generator bounds
   `nonlocalGenerator_integrable_and_bound`, and Green's identity
   `half_dirichletForm_eq_neg_integral_nonlocalGenerator`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Generalized Radial Profile Moment Bounds -/

section RadialMomentBounds

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integrable_min_rpow_one_rpow (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {q : ℝ} (hq : α < q) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      if z = 0 then (0 : ℝ) else min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)) volume := by
  have hq_pos : 0 < q := lt_trans hadm.alpha_pos hq
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      (((continuous_norm.measurable.pow_const q).min measurable_const).mul
        (continuous_norm.measurable.pow_const _))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hball_int : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) volume := by
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (q - (d : ℝ) - α))
        (Metric.ball 0 2) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [hfinrank]; linarith)
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs with hz
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ ‖z‖ ^ q * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hz_pos.le _)
        _ = ‖z‖ ^ (q - (d : ℝ) - α) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hcompl_int :
      IntegrableOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one).mpr
        (by rw [hfinrank]; linarith [hadm.alpha_pos])
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (one_mul _)
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = Set.univ := by
    ext z; simp only [mem_union, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true, not_le]
    rcases le_or_gt ‖z‖ 1 with h | h; exacts [Or.inl (by linarith), Or.inr h]
  have _ := hq_pos
  rw [← integrableOn_univ, ← hunion]; exact hball_int.union hcompl_int

/-- Quantitative scaling bound for the generalized radial jump-tail integral
$\int_{\mathbb{R}^d} \min((\|z\| / R)^q, 1)\, j(\|z\|)\, dz \le C R^{-\alpha}$ for any
$q > \alpha$ and $R > 0$. -/
theorem radialProfile_rpow_tail_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {q : ℝ} (hq : α < q) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R →
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin d),
        min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C * R ^ (-α) := by
  have hq_pos : 0 < q := lt_trans hadm.alpha_pos hq
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg₁_int : Integrable g₁ volume := integrable_min_rpow_one_rpow hadm hq
  have hg₁_nn : ∀ z, 0 ≤ g₁ z := fun z ↦ by
    dsimp only [g₁]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
        (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨∫ z, g₁ z, integral_nonneg hg₁_nn, fun {R} hR ↦ ?_⟩
  let gR : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min ((‖z‖ / R) ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hgR_meas : Measurable gR :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      ((((continuous_norm.div_const R).measurable.pow_const q).min measurable_const).mul
        (continuous_norm.measurable.pow_const _))
  have hgR_nn : ∀ z, 0 ≤ gR z := fun z ↦ by
    dsimp only [gR]; split_ifs
    · exact le_rfl
    · exact mul_nonneg
        (le_min (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _) zero_le_one)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hgR_int : Integrable gR volume := by
    refine (hg₁_int.const_mul (max (R⁻¹ ^ q) 1)).mono' hgR_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hgR_nn z)]
    dsimp only [gR, g₁]
    split_ifs
    · simp
    · have hmin : min ((‖z‖ / R) ^ q) 1 ≤ max (R⁻¹ ^ q) 1 * min (‖z‖ ^ q) 1 := by
        rcases le_total (‖z‖ ^ q) 1 with hz | hz
        · rw [min_eq_left hz]
          calc min ((‖z‖ / R) ^ q) 1 ≤ (‖z‖ / R) ^ q := min_le_left _ _
            _ = R⁻¹ ^ q * ‖z‖ ^ q := by
                rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hR.le), mul_comm]
            _ ≤ max (R⁻¹ ^ q) 1 * ‖z‖ ^ q :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [min_eq_right hz, mul_one]
          exact (min_le_right _ _).trans (le_max_right _ _)
      calc min ((‖z‖ / R) ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ max (R⁻¹ ^ q) 1 * min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg (norm_nonneg _) _)
        _ = max (R⁻¹ ^ q) 1 * (min (‖z‖ ^ q) 1 * ‖z‖ ^ (-(d : ℝ) - α)) := by ring
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖) :=
    (((continuous_norm.div_const R).measurable.pow_const q).min measurable_const).mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hf_le : ∀ z, min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤ gR z :=
    fun z ↦ by
      dsimp only [gR]; split_ifs with hz
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (norm_pos_iff.mpr hz))
          (le_min (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _) zero_le_one)
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume := by
    refine hgR_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg
      (le_min (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))]
    exact hf_le z
  refine ⟨hf_int, (integral_mono hf_int hgR_int hf_le).trans_eq ?_⟩
  have hcomp : ∫ w : EuclideanSpace ℝ (Fin d), gR (R • w) =
      (R ^ d)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d), gR z := by
    have h := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) gR R (hR := hR.le)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    simpa [hfin] using h
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d), gR (R • w) = R ^ (-(d : ℝ) - α) * g₁ w := fun w ↦ by
    dsimp only [gR, g₁]
    by_cases hw : w = 0
    · simp [hw]
    · have hRw : R • w ≠ 0 := smul_ne_zero hR.ne' hw
      simp only [hRw, hw, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne',
        Real.mul_rpow hR.le (norm_nonneg w)]
      ring
  have hscaled : ∫ w : EuclideanSpace ℝ (Fin d), gR (R • w) =
      R ^ (-(d : ℝ) - α) * ∫ w, g₁ w := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  have hEq : ∫ z, gR z = R ^ d * (R ^ (-(d : ℝ) - α) * ∫ w, g₁ w) := by
    calc ∫ z, gR z = R ^ d * ((R ^ d)⁻¹ * ∫ z, gR z) := by field_simp [hRd_ne]
      _ = R ^ d * ∫ w, gR (R • w) := by rw [hcomp]
      _ = R ^ d * (R ^ (-(d : ℝ) - α) * ∫ w, g₁ w) := by rw [hscaled]
  rw [hEq, ← mul_assoc, ← Real.rpow_natCast R d, ← Real.rpow_add hR]
  have hexp : (d : ℝ) + (-(d : ℝ) - α) = -α := by ring
  have _ := hq_pos
  rw [hexp, mul_comm]

/-- Small-jump moment bound: for any $q > \alpha$,
$\int_{B(0, R)} \|z\|^q j(\|z\|)\, dz \le C R^{q - \alpha}$ for all $R > 0$. -/
theorem radialProfile_ball_rpow_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {q : ℝ} (hq : α < q) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C * R ^ (q - α) := by
  have hq_pos : 0 < q := lt_trans hadm.alpha_pos hq
  obtain ⟨C, hC, htail⟩ := radialProfile_rpow_tail_bound hadm hq
  refine ⟨C, hC, fun {R} hR ↦ ?_⟩
  obtain ⟨hint, hbd⟩ := htail hR
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖) :=
    (continuous_norm.measurable.pow_const q).mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hdom : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖ =
        R ^ q * (min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hdiv_le : ‖z‖ / R ≤ 1 := (div_le_one hR).mpr hz.le
    have hrpow_le : (‖z‖ / R) ^ q ≤ 1 :=
      Real.rpow_le_one (div_nonneg (norm_nonneg z) hR.le) hdiv_le hq_pos.le
    rw [min_eq_left hrpow_le, Real.div_rpow (norm_nonneg z) hR.le]
    have hRq_ne : R ^ q ≠ 0 := (Real.rpow_pos_of_pos hR q).ne'
    field_simp [hRq_ne]
  have hint_ball : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R) volume := by
    refine ((hint.const_mul (R ^ q)).integrableOn).congr_fun ?_ Metric.isOpen_ball.measurableSet
    intro z hz; exact (hdom z hz).symm
  refine ⟨hint_ball, ?_⟩
  have h1 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖ =
      R ^ q * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet hdom
  have h2 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
      ∫ z : EuclideanSpace ℝ (Fin d),
        min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ := by
    refine setIntegral_le_integral hint (ae_of_all _ fun z ↦ ?_)
    exact mul_nonneg
      (le_min (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖z‖ ^ q * stableLikeRadialProfile β d α ψ ‖z‖
      = R ^ q * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          min ((‖z‖ / R) ^ q) 1 * stableLikeRadialProfile β d α ψ ‖z‖ := h1
    _ ≤ R ^ q * (C * R ^ (-α)) :=
        mul_le_mul_of_nonneg_left (h2.trans hbd) (Real.rpow_nonneg hR.le q)
    _ = C * (R ^ q * R ^ (-α)) := by ring
    _ = C * R ^ (q - α) := by rw [← Real.rpow_add hR, sub_eq_add_neg]

/-- Large-jump tail bound: $\int_{B(0, R)^c} j(\|z\|)\, dz \le C R^{-\alpha}$ for all $R > 0$. -/
theorem radialProfile_compl_ball_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R)ᶜ volume ∧
      ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        stableLikeRadialProfile β d α ψ ‖z‖ ≤ C * R ^ (-α) := by
  obtain ⟨C, hC, htail⟩ := radialProfile_cutoff_tail_bound hadm
  refine ⟨C, hC, fun {R} hR ↦ ?_⟩
  obtain ⟨hint, hbd⟩ := htail hR
  have hmeas_set : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ :=
    Metric.isOpen_ball.measurableSet.compl
  have hEq : ∀ z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
      stableLikeRadialProfile β d α ψ ‖z‖ =
        min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ := fun z hz ↦ by
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
    have hge1 : 1 ≤ ‖z‖ / R := (one_le_div hR).mpr hz
    have hsq1 : 1 ≤ (‖z‖ / R) ^ 2 := by nlinarith
    rw [min_eq_right hsq1, one_mul]
  have hint_c : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R)ᶜ volume :=
    hint.integrableOn.congr_fun (fun z hz ↦ (hEq z hz).symm) hmeas_set
  refine ⟨hint_c, ?_⟩
  calc ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        stableLikeRadialProfile β d α ψ ‖z‖
      = ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ :=
        setIntegral_congr_fun hmeas_set hEq
    _ ≤ ∫ z : EuclideanSpace ℝ (Fin d),
          min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ :=
        setIntegral_le_integral hint (ae_of_all _ fun z ↦
          mul_nonneg (le_min (sq_nonneg _) zero_le_one)
            (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))
    _ ≤ C * R ^ (-α) := hbd

end RadialMomentBounds

/-! ### 2. Pointwise Nonlocal Generator and Green's Identity -/

section PointwiseNonlocalGenerator

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise nonlocal jump generator
$$(\mathcal{L} u)(x) := \frac{1}{2}\kappa(x, x) \int_{\mathbb{R}^d}
  \bigl(u(x + h) + u(x - h) - 2 u(x)\bigr)\, j(\|h\|)\, dh
  + \int_{\mathbb{R}^d} \bigl(u(x + h) - u(x)\bigr)
  \bigl(\kappa(x, x + h) - \kappa(x, x)\bigr)\, j(\|h\|)\, dh.$$ -/
noncomputable def nonlocalGenerator (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * κ x x *
      (∫ h : EuclideanSpace ℝ (Fin d),
        (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
    ∫ h : EuclideanSpace ℝ (Fin d),
      (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖

lemma nonlocalGenerator_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGenerator β α ψ κ u x =
      (1 / 2 : ℝ) * κ x x *
          (∫ h : EuclideanSpace ℝ (Fin d),
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
        ∫ h : EuclideanSpace ℝ (Fin d),
          (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖ := rfl

/-- Integrability and explicit upper bound for the two integrals defining `nonlocalGenerator` at a
point $x$ where $u$ satisfies local first- and second-difference bounds of radius
$\delta \in (0, 1]$. -/
theorem nonlocalGenerator_integrable_and_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ) :
    ∃ C₂ ≥ 0, ∃ Cρ ≥ 0, ∃ Ctail ≥ 0,
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u →
      ∀ {M₀ M₁ M₂ δ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ → 0 < δ → δ ≤ 1 →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
        (∀ y, |u y| ≤ M₀) →
        (∀ h, ‖h‖ < δ → |u (x + h) - u x| ≤ M₁ * ‖h‖) →
        (∀ h, ‖h‖ < δ → |u (x + h) + u (x - h) - 2 * u x| ≤ M₂ * ‖h‖ ^ 2) →
        Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          |nonlocalGenerator β α ψ κ u x| ≤
            (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ ^ (2 - α) + 4 * M₀ * Ctail * δ ^ (-α)) +
              (M₁ * L₄ * Cρ * δ ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ ^ (-α)) := by
  have h1ρ : α < 1 + ρ := by linarith [hadm.alpha_lt_two, hκ.half_lt_rho]
  obtain ⟨C₂, hC₂, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cρ, hCρ, hballρ⟩ := radialProfile_ball_rpow_bound hadm h1ρ
  obtain ⟨Ctail, hCtail, hcompl⟩ := radialProfile_compl_ball_bound hadm
  refine ⟨C₂, hC₂, Cρ, hCρ, Ctail, hCtail,
    fun {u} hu_meas {M₀ M₁ M₂ δ} hM₀ hM₁ hM₂ hδ hδ1 {x} hu_bdd hu_lip hu_c2 ↦ ?_⟩
  have hψ := hadm.hasTemperingProfile
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  obtain ⟨hb2_int, hb2_le⟩ := hball2 hδ
  obtain ⟨hbρ_int, hbρ_le⟩ := hballρ hδ
  obtain ⟨hc_int, hc_le⟩ := hcompl hδ
  -- Term 1: second-difference integrand.
  let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖
  have hF₂_meas : Measurable F₂ :=
    (((hu_meas.comp (measurable_const.add measurable_id)).add
      (hu_meas.comp (measurable_const.sub measurable_id))).sub measurable_const).mul hj_meas
  have hF₂_ball : IntegrableOn F₂ (Metric.ball 0 δ) volume := by
    refine (hb2_int.const_mul M₂).mono' hF₂_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun h hh ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hh
    dsimp only [F₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
    have hle := mul_le_mul_of_nonneg_right (hu_c2 h hh) (hj_nn h)
    rw [← Real.rpow_two ‖h‖] at hle
    exact hle.trans_eq (by ring)
  have hF₂_compl : IntegrableOn F₂ (Metric.ball 0 δ)ᶜ volume := by
    refine (hc_int.const_mul (4 * M₀)).mono' hF₂_meas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    dsimp only [F₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
    have htri : |u (x + h) + u (x - h) - 2 * u x| ≤ 4 * M₀ := by
      have h1 := hu_bdd (x + h)
      have h2 := hu_bdd (x - h)
      have h3 := hu_bdd x
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right htri (hj_nn h))
  have hF₂_int : Integrable F₂ volume := by
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)]
    exact hF₂_ball.union hF₂_compl
  have hF₂_norm_le : |∫ h, F₂ h| ≤ M₂ * C₂ * δ ^ (2 - α) + 4 * M₀ * Ctail * δ ^ (-α) := by
    have hsplit : ∫ h, F₂ h =
        (∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h) +
          ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hF₂_ball hF₂_compl, union_compl_self, setIntegral_univ]
    rw [hsplit]
    have h1 : |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h| ≤
        M₂ * C₂ * δ ^ (2 - α) := by
      calc |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h|
          ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖F₂ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              M₂ * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            refine setIntegral_mono_on hF₂_ball.norm (hb2_int.const_mul M₂)
              Metric.isOpen_ball.measurableSet fun h hh ↦ ?_
            rw [Metric.mem_ball, dist_zero_right] at hh
            dsimp only [F₂]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
            have hle := mul_le_mul_of_nonneg_right (hu_c2 h hh) (hj_nn h)
            rw [← Real.rpow_two ‖h‖] at hle
            exact hle.trans_eq (by ring)
        _ = M₂ * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ M₂ * (C₂ * δ ^ (2 - α)) := mul_le_mul_of_nonneg_left hb2_le hM₂
        _ = M₂ * C₂ * δ ^ (2 - α) := by ring
    have h2 : |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h| ≤
        4 * M₀ * Ctail * δ ^ (-α) := by
      calc |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h|
          ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, ‖F₂ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              (4 * M₀) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine setIntegral_mono_on hF₂_compl.norm (hc_int.const_mul (4 * M₀))
              Metric.isOpen_ball.measurableSet.compl fun h _ ↦ ?_
            dsimp only [F₂]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
            have htri : |u (x + h) + u (x - h) - 2 * u x| ≤ 4 * M₀ := by
              have h1 := hu_bdd (x + h); have h2 := hu_bdd (x - h); have h3 := hu_bdd x
              rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
            exact mul_le_mul_of_nonneg_right htri (hj_nn h)
        _ = (4 * M₀) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ (4 * M₀) * (Ctail * δ ^ (-α)) := mul_le_mul_of_nonneg_left hc_le (by linarith)
        _ = 4 * M₀ * Ctail * δ ^ (-α) := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  -- Term 2: Hölder jump-coefficient difference integrand.
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖
  have hκ_meas_h : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h)) :=
    hκ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hF₁_meas : Measurable F₁ :=
    (((hu_meas.comp (measurable_const.add measurable_id)).sub measurable_const).mul
      (hκ_meas_h.sub measurable_const)).mul hj_meas
  have hF₁_ball : IntegrableOn F₁ (Metric.ball 0 δ) volume := by
    refine (hbρ_int.const_mul (M₁ * L₄)).mono' hF₁_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun h hh ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hh
    dsimp only [F₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    have hsub : ‖x - (x + h)‖ = ‖h‖ := by
      rw [show x - (x + h) = -h by abel, norm_neg]
    have hκh : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρ := by
      have hb := hκ.holder_bound (x := x) (y := x + h) (by rw [hsub]; exact hh.trans_le hδ1)
      rwa [hsub] at hb
    have hprod : |u (x + h) - u x| * |κ x (x + h) - κ x x| ≤ M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by
      by_cases hh0 : ‖h‖ = 0
      · have h0 : h = 0 := norm_eq_zero.mp hh0
        subst h0; simp only [add_zero, sub_self, abs_zero, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM₁ hκ.L₄_pos.le) (Real.rpow_nonneg le_rfl _)
      · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
        calc |u (x + h) - u x| * |κ x (x + h) - κ x x|
            ≤ (M₁ * ‖h‖) * (L₄ * ‖h‖ ^ ρ) :=
              mul_le_mul (hu_lip h hh) hκh (abs_nonneg _) (mul_nonneg hM₁ (norm_nonneg h))
          _ = M₁ * L₄ * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ ρ) := by rw [Real.rpow_one]; ring
          _ = M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by rw [← Real.rpow_add hh_pos]
    exact (mul_le_mul_of_nonneg_right hprod (hj_nn h)).trans_eq (by ring)
  have hF₁_compl : IntegrableOn F₁ (Metric.ball 0 δ)ᶜ volume := by
    refine (hc_int.const_mul (4 * M₀ * L₃)).mono' hF₁_meas.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    dsimp only [F₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    have hu2 : |u (x + h) - u x| ≤ 2 * M₀ := by
      have h1 := hu_bdd (x + h); have h2 := hu_bdd x
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    have hκ2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
      have h1 := hκ.le_upper x (x + h); have h2 := hκ.nonneg x (x + h)
      have h3 := hκ.le_upper x x; have h4 := hκ.nonneg x x
      rw [abs_le]; constructor <;> linarith
    have hprod : |u (x + h) - u x| * |κ x (x + h) - κ x x| ≤ 4 * M₀ * L₃ := by
      calc |u (x + h) - u x| * |κ x (x + h) - κ x x|
          ≤ (2 * M₀) * (2 * L₃) := mul_le_mul hu2 hκ2 (abs_nonneg _) (by linarith)
        _ = 4 * M₀ * L₃ := by ring
    exact mul_le_mul_of_nonneg_right hprod (hj_nn h)
  have hF₁_int : Integrable F₁ volume := by
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)]
    exact hF₁_ball.union hF₁_compl
  have hF₁_norm_le :
      |∫ h, F₁ h| ≤ M₁ * L₄ * Cρ * δ ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ ^ (-α) := by
    have hsplit : ∫ h, F₁ h =
        (∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₁ h) +
          ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₁ h := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hF₁_ball hF₁_compl, union_compl_self, setIntegral_univ]
    rw [hsplit]
    have h1 : |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₁ h| ≤
        M₁ * L₄ * Cρ * δ ^ (1 + ρ - α) := by
      calc |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₁ h|
          ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖F₁ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              (M₁ * L₄) * (‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            refine setIntegral_mono_on hF₁_ball.norm (hbρ_int.const_mul (M₁ * L₄))
              Metric.isOpen_ball.measurableSet fun h hh ↦ ?_
            rw [Metric.mem_ball, dist_zero_right] at hh
            dsimp only [F₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
            have hsub : ‖x - (x + h)‖ = ‖h‖ := by
              rw [show x - (x + h) = -h by abel, norm_neg]
            have hκh : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρ := by
              have hb := hκ.holder_bound (x := x) (y := x + h) (by rw [hsub]; exact hh.trans_le hδ1)
              rwa [hsub] at hb
            have hprod : |u (x + h) - u x| * |κ x (x + h) - κ x x| ≤ M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by
              by_cases hh0 : ‖h‖ = 0
              · have h0 : h = 0 := norm_eq_zero.mp hh0
                subst h0; simp only [add_zero, sub_self, abs_zero, mul_zero, norm_zero]
                exact mul_nonneg (mul_nonneg hM₁ hκ.L₄_pos.le) (Real.rpow_nonneg le_rfl _)
              · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
                calc |u (x + h) - u x| * |κ x (x + h) - κ x x|
                    ≤ (M₁ * ‖h‖) * (L₄ * ‖h‖ ^ ρ) :=
                      mul_le_mul (hu_lip h hh) hκh (abs_nonneg _) (mul_nonneg hM₁ (norm_nonneg h))
                  _ = M₁ * L₄ * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ ρ) := by rw [Real.rpow_one]; ring
                  _ = M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by rw [← Real.rpow_add hh_pos]
            exact (mul_le_mul_of_nonneg_right hprod (hj_nn h)).trans_eq (by ring)
        _ = (M₁ * L₄) * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              ‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ (M₁ * L₄) * (Cρ * δ ^ (1 + ρ - α)) :=
            mul_le_mul_of_nonneg_left hbρ_le (mul_nonneg hM₁ hκ.L₄_pos.le)
        _ = M₁ * L₄ * Cρ * δ ^ (1 + ρ - α) := by ring
    have h2 : |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₁ h| ≤
        4 * M₀ * L₃ * Ctail * δ ^ (-α) := by
      calc |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₁ h|
          ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, ‖F₁ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              (4 * M₀ * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine setIntegral_mono_on hF₁_compl.norm (hc_int.const_mul (4 * M₀ * L₃))
              Metric.isOpen_ball.measurableSet.compl fun h _ ↦ ?_
            dsimp only [F₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
            have hu2 : |u (x + h) - u x| ≤ 2 * M₀ := by
              have h1 := hu_bdd (x + h); have h2 := hu_bdd x
              rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
            have hκ2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
              have h1 := hκ.le_upper x (x + h); have h2 := hκ.nonneg x (x + h)
              have h3 := hκ.le_upper x x; have h4 := hκ.nonneg x x
              rw [abs_le]; constructor <;> linarith
            have hprod : |u (x + h) - u x| * |κ x (x + h) - κ x x| ≤ 4 * M₀ * L₃ := by
              calc |u (x + h) - u x| * |κ x (x + h) - κ x x|
                  ≤ (2 * M₀) * (2 * L₃) := mul_le_mul hu2 hκ2 (abs_nonneg _) (by linarith)
                _ = 4 * M₀ * L₃ := by ring
            exact mul_le_mul_of_nonneg_right hprod (hj_nn h)
        _ = (4 * M₀ * L₃) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ (4 * M₀ * L₃) * (Ctail * δ ^ (-α)) :=
            mul_le_mul_of_nonneg_left hc_le (by nlinarith [hκ.L₃_pos])
        _ = 4 * M₀ * L₃ * Ctail * δ ^ (-α) := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨hF₂_int, hF₁_int, ?_⟩
  rw [nonlocalGenerator_def]
  have h1 : |(1 / 2 : ℝ) * κ x x * ∫ h, F₂ h| ≤
      (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ ^ (2 - α) + 4 * M₀ * Ctail * δ ^ (-α)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hκ.nonneg x x))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hκ.le_upper x x) (by norm_num))
      hF₂_norm_le (abs_nonneg _) (mul_nonneg (by norm_num) hκ.L₃_pos.le)
  exact (abs_add_le _ _).trans (add_le_add h1 hF₁_norm_le)

/-- **Green's identity for the nonlocal jump Dirichlet form**: if
$u, v \in \mathcal{F}(\mathbb{R}^d)$ with $u$ bounded, $v \in L^1(\mathbb{R}^d)$ vanishing outside
a set $S$, and $u$ satisfies uniform local first- and second-difference bounds on $S$, then
$$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, v) =
  -\int_{\mathbb{R}^d} v(x)\, (\mathcal{L} u)(x)\, dx.$$ -/
theorem half_dirichletForm_eq_neg_integral_nonlocalGenerator
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_int : Integrable v volume)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hv_zero : ∀ x, x ∉ S → v x = 0)
    {M₀ M₁ M₂ δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u y| ≤ M₀)
    (hu_lip : ∀ x ∈ S, ∀ h, ‖h‖ < δ → |u (x + h) - u x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ x ∈ S, ∀ h, ‖h‖ < δ → |u (x + h) + u (x - h) - 2 * u x| ≤ M₂ * ‖h‖ ^ 2) :
    (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v =
      -∫ x : EuclideanSpace ℝ (Fin d), v x * nonlocalGenerator β α ψ κ u x := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  have h1ρ : α < 1 + ρ := by linarith [hadm.alpha_lt_two, hκ.half_lt_rho]
  obtain ⟨C₂, _, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cρ, _, hballρ⟩ := radialProfile_ball_rpow_bound hadm h1ρ
  obtain ⟨Ctail, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  -- Product integrability of the full Dirichlet form integrand.
  have hEF_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    simpa [Set.univ_prod_univ, integrableOn_univ] using
      integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ_has hu hv
  have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
    have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ_has hu hv
    simpa [Set.univ_prod_univ, Measure.restrict_univ] using h1
  -- Truncated energy integrals `I_n` for `ε_n = (n + 1)⁻¹`.
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {q | ε n ≤ ‖q.1 - q.2‖}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm |>.measurableSet
  -- Step A: `I_n → (1/2) * ℰ(u, v)` as `n → ∞` by dominated convergence.
  let I : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) *
    ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (A n).indicator (fun q ↦
        (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) q
        ∂(volume.prod volume)
  have hI_lim : Tendsto I atTop
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v)) := by
    rw [hE_eq]
    refine (tendsto_integral_of_dominated_convergence
      (fun q ↦ ‖(u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2‖)
      (fun n ↦ hEF_int.1.indicator (hA_meas n)) hEF_int.norm
      (fun n ↦ ae_of_all _ fun q ↦ by
        by_cases hq : q ∈ A n
        · rw [Set.indicator_of_mem hq]
        · rw [Set.indicator_of_notMem hq, norm_zero]; exact norm_nonneg _)
      (ae_of_all _ fun q ↦ ?_)).const_mul (1 / 2 : ℝ)
    by_cases h0 : ‖q.1 - q.2‖ = 0
    · have heq : q.1 = q.2 := sub_eq_zero.mp (norm_eq_zero.mp h0)
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hnot : q ∉ A n := by
        change ¬ (ε n ≤ ‖q.1 - q.2‖); rw [h0]; exact not_le.mpr (hε_pos n)
      rw [Set.indicator_of_notMem hnot, heq, sub_self, zero_mul, zero_mul]
    · have hpos : 0 < ‖q.1 - q.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      obtain ⟨N, hN⟩ := exists_nat_gt ‖q.1 - q.2‖⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hmem : q ∈ A n := by
        change ε n ≤ ‖q.1 - q.2‖
        dsimp only [ε]
        have hlt : ‖q.1 - q.2‖⁻¹ < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n))
        have h1 := (inv_lt_inv₀ (by positivity) (inv_pos.mpr hpos)).mpr hlt
        rw [inv_inv] at h1
        exact h1.le
      rw [Set.indicator_of_mem hmem]
  -- Step B & C: rewrite `I n = - ∫ x, v x * L_n x` for each `n`.
  let L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    (1 / 2 : ℝ) * κ x x *
        (∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
        (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖
  have hI_eq : ∀ n : ℕ, I n = -∫ x : EuclideanSpace ℝ (Fin d), v x * L n x := fun n ↦ by
    obtain ⟨hc_n, _⟩ := hcompl (hε_pos n)
    have hBn_meas : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ :=
      Metric.isOpen_ball.measurableSet.compl
    -- Integrability of `G_n(q) = 1_{A n}(q) * (u q.1 - u q.2) * v q.1 * J q.1 q.2`.
    let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      (A n).indicator (fun q ↦ (u q.1 - u q.2) * v q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2)
    have hG_meas : Measurable G :=
      ((((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).mul
        (hv.1.comp measurable_fst)).mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)).indicator (hA_meas n)
    have hG_int : Integrable G (volume.prod volume) := by
      let dom : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
        (2 * M₀ * L₃) * |v q.1| *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
            (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (q.2 - q.1)
      have hdom_meas : Measurable dom :=
        ((measurable_const.mul (continuous_abs.measurable.comp (hv.1.comp measurable_fst))).mul
          ((hj_meas.indicator hBn_meas).comp (measurable_snd.sub measurable_fst)))
      have hdom_int : Integrable dom (volume.prod volume) := by
        refine (integrable_prod_iff hdom_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
        · refine ae_of_all _ fun x ↦ ?_
          have hshift : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
                (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (y - x)) volume := by
            have h1 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
                (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖)) volume :=
              (integrable_indicator_iff hBn_meas).mpr hc_n
            exact h1.comp_sub_right x
          exact hshift.const_mul ((2 * M₀ * L₃) * |v x|)
        · have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin d),
              (∫ y : EuclideanSpace ℝ (Fin d), ‖dom (x, y)‖) =
                (2 * M₀ * L₃ * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
                  stableLikeRadialProfile β d α ψ ‖h‖) * |v x| := fun x ↦ by
            have hnn_y : ∀ y, 0 ≤ dom (x, y) := fun y ↦
              mul_nonneg (mul_nonneg (by nlinarith [hκ.L₃_pos]) (abs_nonneg _))
                (Set.indicator_nonneg (fun z _ ↦ hj_nn z) _)
            simp_rw [Real.norm_of_nonneg (hnn_y _)]
            dsimp only [dom]
            rw [integral_const_mul,
              integral_sub_right_eq_self
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
                  (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖)) x,
              integral_indicator hBn_meas]
            ring
          simp_rw [hnorm_eq]
          exact hv_int.abs.const_mul _
      refine hdom_int.mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      dsimp only [G, dom]
      by_cases hq : q ∈ A n
      · rw [Set.indicator_of_mem hq]
        have hmem_c : q.2 - q.1 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ := by
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_sub_rev, not_lt]
          exact hq
        rw [Set.indicator_of_mem hmem_c, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
        have hu2 : |u q.1 - u q.2| ≤ 2 * M₀ := by
          have h1 := hu_bdd q.1; have h2 := hu_bdd q.2
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        have hJ_le : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
            L₃ * stableLikeRadialProfile β d α ψ ‖q.2 - q.1‖ := by
          rw [norm_sub_rev]; exact (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
        calc |u q.1 - u q.2| * |v q.1| * stableLikeJumpKernel β α ψ κ q.1 q.2
            ≤ (2 * M₀) * |v q.1| * (L₃ * stableLikeRadialProfile β d α ψ ‖q.2 - q.1‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _)) hJ_le
                (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)
                (mul_nonneg (by linarith) (abs_nonneg _))
          _ = 2 * M₀ * L₃ * |v q.1| * stableLikeRadialProfile β d α ψ ‖q.2 - q.1‖ := by ring
      · rw [Set.indicator_of_notMem hq, norm_zero]
        exact mul_nonneg (mul_nonneg (by nlinarith [hκ.L₃_pos]) (abs_nonneg _))
          (Set.indicator_nonneg (fun z _ ↦ hj_nn z) _)
    -- Symmetry swap: `I n = ∫ q, G q`.
    have hI_eq_G : I n = ∫ q, G q ∂(volume.prod volume) := by
      let G' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        (A n).indicator (fun q ↦ (u q.1 - u q.2) * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      have hG'_eq : G' = fun q ↦ -(G q.swap) := by
        ext ⟨x, y⟩
        dsimp only [G', G, Prod.swap]
        have hmem_iff : (x, y) ∈ A n ↔ (y, x) ∈ A n := by
          change ε n ≤ ‖x - y‖ ↔ ε n ≤ ‖y - x‖; rw [norm_sub_rev]
        by_cases hxy : (x, y) ∈ A n
        · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (hmem_iff.mp hxy),
            stableLikeJumpKernel_symm hκ.symm x y]
          ring
        · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (mt hmem_iff.mpr hxy), neg_zero]
      have hG'_int : Integrable G' (volume.prod volume) := by
        rw [hG'_eq]
        exact (Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hG_int).neg
      have hG'_int_eq : ∫ q, G' q ∂(volume.prod volume) = -∫ q, G q ∂(volume.prod volume) := by
        rw [hG'_eq, integral_neg]
        congr 1
        exact Measure.measurePreserving_swap.integral_comp'
          (f := MeasurableEquiv.prodComm) (g := G)
      have hsub_eq : (A n).indicator (fun q ↦
          (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
          fun q ↦ G q - G' q := by
        ext q; dsimp only [G, G']
        by_cases hq : q ∈ A n
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hq]; ring
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq,
            sub_zero]
      dsimp only [I]
      rw [hsub_eq, integral_sub hG_int hG'_int, hG'_int_eq]
      ring
    -- Evaluate `∫ q, G q` by Fubini, translation `y = x + h`, and negation symmetry in `h`.
    rw [hI_eq_G, integral_prod G hG_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner_eq : ∫ y : EuclideanSpace ℝ (Fin d), G (x, y) = -(v x * L n x) := by
      have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ G (x, y)) =
          fun y ↦ v x * ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
            (fun h ↦ (u x - u (x + h)) * κ x (x + h) *
              stableLikeRadialProfile β d α ψ ‖h‖) (y - x)) := by
        ext y; dsimp only [G]
        have hmem_iff :
            (x, y) ∈ A n ↔ y - x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ := by
          change ε n ≤ ‖x - y‖ ↔ ¬ (dist (y - x) 0 < ε n)
          rw [dist_zero_right, norm_sub_rev, not_lt]
        by_cases hxy : (x, y) ∈ A n
        · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (hmem_iff.mp hxy),
            stableLikeJumpKernel_apply, add_sub_cancel, norm_sub_rev]
          ring
        · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (mt hmem_iff.mpr hxy), mul_zero]
      rw [h1, integral_const_mul, integral_sub_right_eq_self _ x, integral_indicator hBn_meas,
        ← mul_neg]
      congr 1
      -- Split `-(u x - u (x + h)) * κ x (x + h) = (u (x + h) - u x) * κ x x + ...`.
      have hterm1_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖)
          (Metric.ball 0 (ε n))ᶜ volume := by
        refine (hc_n.const_mul (2 * M₀)).mono'
          (((hu.1.comp (measurable_const.add measurable_id)).sub measurable_const).mul
            hj_meas).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
        have hu2 : |u (x + h) - u x| ≤ 2 * M₀ := by
          have h1 := hu_bdd (x + h); have h2 := hu_bdd x
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right hu2 (hj_nn h)
      have hterm1_neg_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖)
          (Metric.ball 0 (ε n))ᶜ volume := by
        refine (hc_n.const_mul (2 * M₀)).mono'
          (((hu.1.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
            hj_meas).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
        have hu2 : |u (x - h) - u x| ≤ 2 * M₀ := by
          have h1 := hu_bdd (x - h); have h2 := hu_bdd x
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right hu2 (hj_nn h)
      have hterm2_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖)
          (Metric.ball 0 (ε n))ᶜ volume := by
        have hκ_meas_h : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h)) :=
          hκ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.add measurable_id))
        refine (hc_n.const_mul (4 * M₀ * L₃)).mono'
          ((((hu.1.comp (measurable_const.add measurable_id)).sub measurable_const).mul
            (hκ_meas_h.sub measurable_const)).mul hj_meas).aestronglyMeasurable
          (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
        have hu2 : |u (x + h) - u x| ≤ 2 * M₀ := by
          have h1 := hu_bdd (x + h); have h2 := hu_bdd x
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        have hκ2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
          have h1 := hκ.le_upper x (x + h); have h2 := hκ.nonneg x (x + h)
          have h3 := hκ.le_upper x x; have h4 := hκ.nonneg x x
          rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hu2 hκ2 (abs_nonneg _) (by linarith)).trans_eq (by ring)) (hj_nn h)
      have hneg_eq : ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ =
          ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
            (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ := by
        rw [← integral_indicator hBn_meas, ← integral_indicator hBn_meas]
        have hcomp := Measure.measurePreserving_neg
          (volume : Measure (EuclideanSpace ℝ (Fin d)))
          |>.integral_comp' (f := MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))
            (g := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
              (fun h ↦ (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖))
        rw [← hcomp]
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        have hmem_neg : -h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ ↔
            h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ := by
          simp [Metric.mem_ball, dist_zero_right]
        change _ = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ.indicator
          (fun h ↦ (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) (-h)
        by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (hmem_neg.mpr hh), norm_neg,
            ← sub_eq_add_neg]
        · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (mt hmem_neg.mp hh)]
      have hsymm : ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ =
          (1 / 2 : ℝ) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖ := by
        have hadd : ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖ =
            (∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
              (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
            ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
              (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ := by
          rw [← integral_add hterm1_int hterm1_neg_int]
          exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
        rw [hadd, hneg_eq]; ring
      have hsplit_fn : (fun h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) - u x) * κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖) =
          fun h ↦ κ x x * ((u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖ := by
        ext h; ring
      have hneg_in : (∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u x - u (x + h)) * κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖) =
          -∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
            (u (x + h) - u x) * κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖ := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
      rw [hneg_in, hsplit_fn, integral_add (hterm1_int.const_mul (κ x x)) hterm2_int,
        integral_const_mul, hsymm]
      dsimp only [L]; ring
    exact hinner_eq
  -- Step D: Pass to the limit `n → ∞` in `- ∫ x, v x * L n x` via dominated convergence.
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_leδ : δ' ≤ δ := min_le_left δ 1
  obtain ⟨hb2_int, hb2_le⟩ := hball2 hδ'_pos
  obtain ⟨hbρ_int, hbρ_le⟩ := hballρ hδ'_pos
  obtain ⟨hc_int, hc_le⟩ := hcompl hδ'_pos
  set Cbd : ℝ := (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) +
    (M₁ * L₄ * Cρ * δ' ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α))
  have hL_meas : ∀ n : ℕ, Measurable (L n) := fun n ↦ by
    have hκ_diag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
      hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
    have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) := by
      have hj : Measurable (Function.uncurry (fun x h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖)) :=
        (((hu.1.comp (measurable_fst.add measurable_snd)).add
          (hu.1.comp (measurable_fst.sub measurable_snd))).sub
          (measurable_const.mul (hu.1.comp measurable_fst))).mul (hj_meas.comp measurable_snd)
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ,
          (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) := by
      have hκ_xh : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          κ q.1 (q.1 + q.2)) :=
        hκ.measurable_uncurry.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      have hj : Measurable (Function.uncurry (fun x h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖)) :=
        (((hu.1.comp (measurable_fst.add measurable_snd)).sub (hu.1.comp measurable_fst)).mul
          (hκ_xh.sub (hκ_diag.comp measurable_fst))).mul (hj_meas.comp measurable_snd)
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    exact ((measurable_const.mul hκ_diag).mul h1).add h2
  -- Uniform bound `|L n x| ≤ Cbd` and pointwise convergence `L n x → nonlocalGenerator u x` on `S`.
  have hS_bound_and_lim : ∀ x ∈ S,
      (∀ n : ℕ, |L n x| ≤ Cbd) ∧
        Tendsto (fun n ↦ L n x) atTop (nhds (nonlocalGenerator β α ψ κ u x)) := by
    intro x hx
    -- Majorants on `ℝᵈ` independent of `n` (matching `nonlocalGenerator_integrable_and_bound`).
    let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (Metric.ball 0 δ').indicator
        (fun z ↦ M₂ * (‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖)) h +
      (Metric.ball 0 δ')ᶜ.indicator
        (fun z ↦ (4 * M₀) * stableLikeRadialProfile β d α ψ ‖z‖) h
    let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (Metric.ball 0 δ').indicator
        (fun z ↦ (M₁ * L₄) * (‖z‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖z‖)) h +
      (Metric.ball 0 δ')ᶜ.indicator
        (fun z ↦ (4 * M₀ * L₃) * stableLikeRadialProfile β d α ψ ‖z‖) h
    have hg₂_int : Integrable g₂ volume :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hb2_int.const_mul M₂)).add
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
          (hc_int.const_mul (4 * M₀)))
    have hg₁_int : Integrable g₁ volume :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hbρ_int.const_mul (M₁ * L₄))).add
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
          (hc_int.const_mul (4 * M₀ * L₃)))
    have hg₂_le_int : ∫ h, g₂ h ≤ M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α) := by
      have hi1 := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hb2_int.const_mul M₂)
      have hi2 := (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
        (hc_int.const_mul (4 * M₀))
      dsimp only [g₂]
      rw [integral_add hi1 hi2, integral_indicator Metric.isOpen_ball.measurableSet,
        integral_indicator Metric.isOpen_ball.measurableSet.compl, integral_const_mul,
        integral_const_mul]
      have h1 : M₂ * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ',
          ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M₂ * C₂ * δ' ^ (2 - α) :=
        (mul_le_mul_of_nonneg_left hb2_le hM₂).trans_eq (by ring)
      have h2 : (4 * M₀) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ')ᶜ,
          stableLikeRadialProfile β d α ψ ‖h‖ ≤ 4 * M₀ * Ctail * δ' ^ (-α) :=
        (mul_le_mul_of_nonneg_left hc_le (by linarith)).trans_eq (by ring)
      exact add_le_add h1 h2
    have hg₁_le_int :
        ∫ h, g₁ h ≤ M₁ * L₄ * Cρ * δ' ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α) := by
      have hi1 := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hbρ_int.const_mul (M₁ * L₄))
      have hi2 := (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
        (hc_int.const_mul (4 * M₀ * L₃))
      dsimp only [g₁]
      rw [integral_add hi1 hi2, integral_indicator Metric.isOpen_ball.measurableSet,
        integral_indicator Metric.isOpen_ball.measurableSet.compl, integral_const_mul,
        integral_const_mul]
      have h1 : (M₁ * L₄) * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ',
          ‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
          M₁ * L₄ * Cρ * δ' ^ (1 + ρ - α) :=
        (mul_le_mul_of_nonneg_left hbρ_le (mul_nonneg hM₁ hκ.L₄_pos.le)).trans_eq (by ring)
      have h2 : (4 * M₀ * L₃) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ')ᶜ,
          stableLikeRadialProfile β d α ψ ‖h‖ ≤ 4 * M₀ * L₃ * Ctail * δ' ^ (-α) :=
        (mul_le_mul_of_nonneg_left hc_le (by nlinarith [hκ.L₃_pos])).trans_eq (by ring)
      exact add_le_add h1 h2
    let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖
    let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖
    have hF₂_le_g₂ : ∀ h, ‖F₂ h‖ ≤ g₂ h := fun h ↦ by
      dsimp only [F₂, g₂]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
      by_cases hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ'
      · rw [Set.indicator_of_mem hh, Set.indicator_of_notMem (by simp [hh]), add_zero]
        rw [Metric.mem_ball, dist_zero_right] at hh
        have hle := mul_le_mul_of_nonneg_right (hu_c2 x hx h (hh.trans_le hδ'_leδ)) (hj_nn h)
        rw [← Real.rpow_two ‖h‖] at hle
        exact hle.trans_eq (by ring)
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_mem hh, zero_add]
        have htri : |u (x + h) + u (x - h) - 2 * u x| ≤ 4 * M₀ := by
          have h1 := hu_bdd (x + h); have h2 := hu_bdd (x - h); have h3 := hu_bdd x
          rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right htri (hj_nn h)
    have hF₁_le_g₁ : ∀ h, ‖F₁ h‖ ≤ g₁ h := fun h ↦ by
      dsimp only [F₁, g₁]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
      by_cases hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ'
      · rw [Set.indicator_of_mem hh, Set.indicator_of_notMem (by simp [hh]), add_zero]
        rw [Metric.mem_ball, dist_zero_right] at hh
        have hsub : ‖x - (x + h)‖ = ‖h‖ := by
          rw [show x - (x + h) = -h by abel, norm_neg]
        have hκh : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρ := by
          have hb := hκ.holder_bound (x := x) (y := x + h) (by rw [hsub]; exact hh.trans_le hδ'_le1)
          rwa [hsub] at hb
        have hprod : |u (x + h) - u x| * |κ x (x + h) - κ x x| ≤ M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by
          by_cases hh0 : ‖h‖ = 0
          · have h0 : h = 0 := norm_eq_zero.mp hh0
            subst h0; simp only [add_zero, sub_self, abs_zero, mul_zero, norm_zero]
            exact mul_nonneg (mul_nonneg hM₁ hκ.L₄_pos.le) (Real.rpow_nonneg le_rfl _)
          · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
            calc |u (x + h) - u x| * |κ x (x + h) - κ x x|
                ≤ (M₁ * ‖h‖) * (L₄ * ‖h‖ ^ ρ) :=
                  mul_le_mul (hu_lip x hx h (hh.trans_le hδ'_leδ)) hκh (abs_nonneg _)
                    (mul_nonneg hM₁ (norm_nonneg h))
              _ = M₁ * L₄ * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ ρ) := by rw [Real.rpow_one]; ring
              _ = M₁ * L₄ * ‖h‖ ^ (1 + ρ) := by rw [← Real.rpow_add hh_pos]
        exact (mul_le_mul_of_nonneg_right hprod (hj_nn h)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_mem hh, zero_add]
        have hu2 : |u (x + h) - u x| ≤ 2 * M₀ := by
          have h1 := hu_bdd (x + h); have h2 := hu_bdd x
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        have hκ2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
          have h1 := hκ.le_upper x (x + h); have h2 := hκ.nonneg x (x + h)
          have h3 := hκ.le_upper x x; have h4 := hκ.nonneg x x
          rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hu2 hκ2 (abs_nonneg _) (by linarith)).trans_eq (by ring)) (hj_nn h)
    have hF₂_meas : Measurable F₂ :=
      (((hu.1.comp (measurable_const.add measurable_id)).add
        (hu.1.comp (measurable_const.sub measurable_id))).sub measurable_const).mul hj_meas
    have hκ_meas_h : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h)) :=
      hκ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have hF₁_meas : Measurable F₁ :=
      (((hu.1.comp (measurable_const.add measurable_id)).sub measurable_const).mul
        (hκ_meas_h.sub measurable_const)).mul hj_meas
    have hF₂_int : Integrable F₂ volume :=
      hg₂_int.mono' hF₂_meas.aestronglyMeasurable (ae_of_all _ hF₂_le_g₂)
    have hF₁_int : Integrable F₁ volume :=
      hg₁_int.mono' hF₁_meas.aestronglyMeasurable (ae_of_all _ hF₁_le_g₁)
    refine ⟨fun n ↦ ?_, ?_⟩
    · dsimp only [L]
      have hb2 : |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F₂ h| ≤
          M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α) := by
        calc |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F₂ h|
            ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, ‖F₂ h‖ :=
              Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          _ ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, g₂ h :=
              setIntegral_mono_on hF₂_int.norm.integrableOn hg₂_int.integrableOn
                Metric.isOpen_ball.measurableSet.compl fun h _ ↦ hF₂_le_g₂ h
          _ ≤ ∫ h, g₂ h :=
              setIntegral_le_integral hg₂_int
                (ae_of_all _ fun h ↦ (norm_nonneg _).trans (hF₂_le_g₂ h))
          _ ≤ M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α) := hg₂_le_int
      have hb1 : |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F₁ h| ≤
          M₁ * L₄ * Cρ * δ' ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α) := by
        calc |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F₁ h|
            ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, ‖F₁ h‖ :=
              Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          _ ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, g₁ h :=
              setIntegral_mono_on hF₁_int.norm.integrableOn hg₁_int.integrableOn
                Metric.isOpen_ball.measurableSet.compl fun h _ ↦ hF₁_le_g₁ h
          _ ≤ ∫ h, g₁ h :=
              setIntegral_le_integral hg₁_int
                (ae_of_all _ fun h ↦ (norm_nonneg _).trans (hF₁_le_g₁ h))
          _ ≤ M₁ * L₄ * Cρ * δ' ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α) := hg₁_le_int
      have hterm : |(1 / 2 : ℝ) * κ x x *
          ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F₂ h| ≤
          (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hκ.nonneg x x))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hκ.le_upper x x) (by norm_num))
          hb2 (abs_nonneg _) (mul_nonneg (by norm_num) hκ.L₃_pos.le)
      exact (abs_add_le _ _).trans (add_le_add hterm hb1)
    · -- Convergence of each truncated integral by DCT in `h`.
      have hlim_ind : ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable F → Integrable F volume → (F 0 = 0) →
          Tendsto (fun n : ℕ ↦
              ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ, F h)
            atTop (nhds (∫ h, F h)) := fun {F} hFm hFi hF0 ↦ by
        simp_rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl]
        refine tendsto_integral_of_dominated_convergence (fun h ↦ ‖F h‖)
          (fun n ↦ (hFm.indicator Metric.isOpen_ball.measurableSet.compl).aestronglyMeasurable)
          hFi.norm
          (fun n ↦ ae_of_all _ fun h ↦ by
            by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ
            · rw [Set.indicator_of_mem hh]
            · rw [Set.indicator_of_notMem hh, norm_zero]; exact norm_nonneg _)
          (ae_of_all _ fun h ↦ ?_)
        by_cases h0 : h = 0
        · subst h0
          refine tendsto_const_nhds.congr fun n ↦ ?_
          have hnot : (0 : EuclideanSpace ℝ (Fin d)) ∉
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ := by
            simp [Metric.mem_ball, hε_pos n]
          rw [Set.indicator_of_notMem hnot, hF0]
        · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
          obtain ⟨N, hN⟩ := exists_nat_gt ‖h‖⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hmem : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n))ᶜ := by
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
            dsimp only [ε]
            have hlt : ‖h‖⁻¹ < (n : ℝ) + 1 :=
              hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n))
            have h1 := (inv_lt_inv₀ (by positivity) (inv_pos.mpr hpos)).mpr hlt
            rw [inv_inv] at h1
            exact h1.le
          rw [Set.indicator_of_mem hmem]
      have hF₂_zero : F₂ 0 = 0 := by
        dsimp only [F₂]
        rw [add_zero, sub_zero]
        ring
      have hF₁_zero : F₁ 0 = 0 := by
        dsimp only [F₁]
        rw [add_zero, sub_self, zero_mul, zero_mul]
      rw [nonlocalGenerator_def]
      refine ((hlim_ind hF₂_meas hF₂_int hF₂_zero).const_mul ((1 / 2 : ℝ) * κ x x)).add
        (hlim_ind hF₁_meas hF₁_int hF₁_zero)
  have hRHS_lim : Tendsto I atTop
      (nhds (-∫ x : EuclideanSpace ℝ (Fin d), v x * nonlocalGenerator β α ψ κ u x)) := by
    refine Tendsto.congr (fun n ↦ (hI_eq n).symm) ?_
    refine (tendsto_integral_of_dominated_convergence (F := fun n x ↦ v x * L n x)
      (fun x ↦ |v x| * Cbd)
      (fun n ↦ (hv.1.mul (hL_meas n)).aestronglyMeasurable)
      (hv_int.abs.mul_const Cbd)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)).neg
    · by_cases hx : x ∈ S
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hS_bound_and_lim x hx).1 n) (abs_nonneg _)
      · rw [hv_zero x hx, zero_mul, norm_zero, abs_zero, zero_mul]
    · by_cases hx : x ∈ S
      · exact (hS_bound_and_lim x hx).2.const_mul (v x)
      · rw [hv_zero x hx, zero_mul]
        exact tendsto_const_nhds.congr fun n ↦ (zero_mul _).symm
  exact tendsto_nhds_unique hI_lim hRHS_lim

end PointwiseNonlocalGenerator

end ProbabilityTheory
