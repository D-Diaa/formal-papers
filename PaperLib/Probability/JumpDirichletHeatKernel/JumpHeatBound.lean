module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Semigroup Regularization, Energy Dissipation, and On-Diagonal Heat Kernel Upper Bounds

This module proves consequences under standard Lean axioms of the Euclidean Nash inequality in
`JumpNashBound`:

1. Spatial continuity of `subMarkovOp D (pD D) t f volume` for $f \in L^2(D)$ and $t > 0$,
   continuity of `survivalProb (pD D) D t · volume` on bounded open sets, and continuity of the
   exterior transition probability $x \mapsto P_t(x, B(x, r)^c)$.
2. General $L^2(D)$ Fatou Dirichlet energy lower bound for any $w \in L^2(D)$ with bounded
   Dirichlet quotients, and the semigroup energy dissipation inequality
   $(b - a)\,\mathcal{E}_{\mathbb{R}^d}(P_b f, P_b f) \le \|P_a f\|_{L^2}^2 - \|P_b f\|_{L^2}^2$.
3. Discrete power-ODE decay, unified two-regime $L^1 \to L^2$ Nash decay
   $\|P_t f\|_{L^2}^2 \le C_2\,\Phi_{\beta, \alpha}^{-1}(t)^{-d}\|f\|_{L^1}^2$, and uniform
   on-diagonal upper bounds
   $p_D(t, x, y) \le p(t, x, y) \le C_0\,\Phi_{\beta, \alpha}^{-1}(t)^{-d}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Spatial Continuity of Semigroup, Survival, and Exterior Transition Probabilities -/

section SpatialContinuity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Exact $L^2(D)$ distance between two heat-kernel slices $p_D(t, x, \cdot)$ and
$p_D(t, x_0, \cdot)$ via Chapman–Kolmogorov and symmetry. -/
private lemma integral_sq_sub_heatKernel_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2 =
      pD D (t + t) x x - 2 * pD D (t + t) x x₀ + pD D (t + t) x₀ x₀ := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hpx := hpD.memLp_two_slice ht x
  have hpx₀ := hpD.memLp_two_slice ht x₀
  have hx2 : IntegrableOn (fun y ↦ pD D t x y ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hpx.aestronglyMeasurable).mp hpx
  have hx₀2 : IntegrableOn (fun y ↦ pD D t x₀ y ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hpx₀.aestronglyMeasurable).mp hpx₀
  have hmul : IntegrableOn (fun y ↦ pD D t x y * pD D t x₀ y) D volume :=
    hpx.integrable_mul hpx₀
  have h12 : IntegrableOn (fun y ↦ pD D t x y ^ 2 - 2 * (pD D t x y * pD D t x₀ y)) D volume :=
    hx2.sub (hmul.const_mul 2)
  have hxx : ∫ y in D, pD D t x y ^ 2 = pD D (t + t) x x := by
    rw [hpD.chapmanKolmogorov ht ht x x]
    refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
    rw [sq, hpD.symm ht y x]
  have hxx₀ : ∫ y in D, pD D t x y * pD D t x₀ y = pD D (t + t) x x₀ := by
    rw [hpD.chapmanKolmogorov ht ht x x₀]
    refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
    rw [hpD.symm ht x₀ y]
  have hx₀x₀ : ∫ y in D, pD D t x₀ y ^ 2 = pD D (t + t) x₀ x₀ := by
    rw [hpD.chapmanKolmogorov ht ht x₀ x₀]
    refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
    rw [sq, hpD.symm ht y x₀]
  have hexp : (fun y ↦ (pD D t x y - pD D t x₀ y) ^ 2) =
      fun y ↦ (pD D t x y ^ 2 - 2 * (pD D t x y * pD D t x₀ y)) + pD D t x₀ y ^ 2 := by
    ext y; ring
  rw [hexp, integral_add h12 hx₀2, integral_sub hx2 (hmul.const_mul 2), integral_const_mul,
    hxx, hxx₀, hx₀x₀]

/-- $L^2(D)$ continuity of the heat-kernel slice map $x \mapsto p_D(t, x, \cdot)$ on an open
domain $D$. -/
private lemma tendsto_integral_sq_sub_heatKernel (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D) :
    Tendsto (fun x ↦ ∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2) (nhdsWithin x₀ D) (nhds 0) := by
  have hcont := hsys.killedFamily.continuousOn_space hD (add_pos ht ht)
  have hdiag : ContinuousOn (fun x ↦ pD D (t + t) x x) D :=
    hcont.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩
  have hcross : ContinuousOn (fun x ↦ pD D (t + t) x x₀) D :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hx₀⟩
  have hcomb : ContinuousOn
      (fun x ↦ pD D (t + t) x x - 2 * pD D (t + t) x x₀ + pD D (t + t) x₀ x₀) D :=
    (hdiag.sub (continuousOn_const.mul hcross)).add continuousOn_const
  have hlim := hcomb.continuousWithinAt hx₀
  have hval : pD D (t + t) x₀ x₀ - 2 * pD D (t + t) x₀ x₀ + pD D (t + t) x₀ x₀ = 0 := by ring
  rw [ContinuousWithinAt, hval] at hlim
  exact hlim.congr fun x ↦ (integral_sq_sub_heatKernel_eq hsys hD ht x x₀).symm

/-- For every $f \in L^2(D)$ and $t > 0$, the semigroup image $P_t^D f$ is continuous on the
open domain $D$. -/
theorem continuousOn_subMarkovOp_of_memLp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    ContinuousOn (subMarkovOp D (pD D) t f volume) D := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  intro x₀ hx₀
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun x ↦
      Real.sqrt (∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2) *
        Real.sqrt (∫ y in D, f y ^ 2)) (fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs, subMarkovOp_of_pos D (pD D) ht f volume x,
      subMarkovOp_of_pos D (pD D) ht f volume x₀,
      ← integral_sub (hpD.integrableOn_mul_of_memLp_two ht x hf)
        (hpD.integrableOn_mul_of_memLp_two ht x₀ hf)]
    have hsub : (fun y ↦ pD D t x y * f y - pD D t x₀ y * f y) =
        fun y ↦ (pD D t x y - pD D t x₀ y) * f y := by ext y; ring
    rw [hsub]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (μ := volume.restrict D) ((hpD.memLp_two_slice ht x).sub (hpD.memLp_two_slice ht x₀)) hf
    calc |∫ y in D, (pD D t x y - pD D t x₀ y) * f y|
        = Real.sqrt ((∫ y in D, (pD D t x y - pD D t x₀ y) * f y) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2) * ∫ y in D, f y ^ 2) :=
          Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2) *
            Real.sqrt (∫ y in D, f y ^ 2) :=
          Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _
  · have hlim : Tendsto (fun x ↦ Real.sqrt (∫ y in D, (pD D t x y - pD D t x₀ y) ^ 2))
        (nhdsWithin x₀ D) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_integral_sq_sub_heatKernel hsys hD ht hx₀)
    simpa only [Real.sqrt_zero, zero_mul] using
      hlim.mul_const (Real.sqrt (∫ y in D, f y ^ 2))

/-- On any bounded open set $D$, the survival probability $x \mapsto P_t^D \mathbf{1}_D(x)$ is
continuous on $D$ for every $t > 0$. -/
theorem continuousOn_survivalProb_of_isBounded (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ survivalProb (pD D) D t x volume) D := by
  have hDfin : volume D < ⊤ := hDbdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hDfin]⟩
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict D) :=
    memLp_const 1
  have hcont := continuousOn_subMarkovOp_of_memLp hsys hD ht h1
  refine hcont.congr fun x _ ↦ ?_
  rw [subMarkovOp_of_pos D (pD D) ht _ volume x, survivalProb_apply]
  simp only [mul_one]

/-- For every $t > 0$ and radius $r > 0$, the exterior transition probability
$x \mapsto P_t(x, B(x, r)^c)$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_exterior_transitionProb (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      transitionProb p t x (Metric.ball x r)ᶜ volume) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hcompl_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      transitionProb p t x (Metric.ball x r)ᶜ volume =
        1 - ∫ y in Metric.ball x r, p t x y := fun x ↦ by
    have hcons : ∫ y, p t x y = 1 := by
      have h1 := hsys.killedFamily.conservative ht x
      simpa only [survivalProb_apply, Measure.restrict_univ] using h1
    have hsplit := integral_add_compl (s := Metric.ball x r)
      Metric.isOpen_ball.measurableSet (hp.integrable ht x)
    rw [hcons] at hsplit
    rw [transitionProb_apply]
    linarith
  simp_rw [hcompl_eq]
  refine continuous_const.sub (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  have hV_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_ball_euclidean hr 0
  have hpx₀_l2 : MemLp (fun y ↦ p t x₀ y) 2 volume := by
    simpa only [Measure.restrict_univ] using hp.memLp_two_slice ht x₀
  have hpx₀_sq : ∫ y, p t x₀ y ^ 2 = p (t + t) x₀ x₀ := by
    have hck := hp.chapmanKolmogorov ht ht x₀ x₀
    simp only [Measure.restrict_univ] at hck
    rw [hck]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [sq, hp.symm ht y x₀]
  have hbound : ∀ᶠ x in nhds x₀,
      ‖(∫ y in Metric.ball x r, p t x y) - ∫ y in Metric.ball x₀ r, p t x₀ y‖ ≤
        Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) *
          Real.sqrt (∫ y, (p t x y - p t x₀ y) ^ 2) +
        Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d)) *
          Real.sqrt (p (t + t) x₀ x₀) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    have hδ_lt : ‖x - x₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hδ_nn : 0 ≤ ‖x - x₀‖ := norm_nonneg _
    have hr_minus : 0 < r - ‖x - x₀‖ := sub_pos.mpr hδ_lt
    have hr_plus : 0 < r + ‖x - x₀‖ := by linarith
    have hB_fin : volume (Metric.ball x r) < ⊤ := Metric.isBounded_ball.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) := ⟨by simp [hB_fin]⟩
    have hsplit : (∫ y in Metric.ball x r, p t x y) - ∫ y in Metric.ball x₀ r, p t x₀ y =
        (∫ y in Metric.ball x r, (p t x y - p t x₀ y)) +
        ((∫ y in Metric.ball x r, p t x₀ y) - ∫ y in Metric.ball x₀ r, p t x₀ y) := by
      rw [integral_sub (hp.integrableOn_set ht x _) (hp.integrableOn_set ht x₀ _)]; ring
    rw [Real.norm_eq_abs, hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hpx_l2 : MemLp (fun y ↦ p t x y) 2 volume := by
        simpa only [Measure.restrict_univ] using hp.memLp_two_slice ht x
      have hdiff_l2 : MemLp (fun y ↦ p t x y - p t x₀ y) 2 volume := hpx_l2.sub hpx₀_l2
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (μ := volume.restrict (Metric.ball x r)) (memLp_const (1 : ℝ))
        (hdiff_l2.restrict (Metric.ball x r))
      simp only [one_mul, one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one] at hcs
      have hvol_eq : volume.real (Metric.ball x r) =
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
        rw [measureReal_ball_euclidean hr x, measureReal_ball_euclidean hr 0]
      have hdiff_sq_int : Integrable (fun y ↦ (p t x y - p t x₀ y) ^ 2) volume :=
        (memLp_two_iff_integrable_sq hdiff_l2.aestronglyMeasurable).mp hdiff_l2
      have hle_univ : ∫ y in Metric.ball x r, (p t x y - p t x₀ y) ^ 2 ≤
          ∫ y, (p t x y - p t x₀ y) ^ 2 :=
        setIntegral_le_integral hdiff_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [hvol_eq] at hcs
      calc |∫ y in Metric.ball x r, (p t x y - p t x₀ y)|
          = Real.sqrt ((∫ y in Metric.ball x r, (p t x y - p t x₀ y)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) *
              ∫ y in Metric.ball x r, (p t x y - p t x₀ y) ^ 2) :=
            Real.sqrt_le_sqrt hcs
        _ ≤ Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) *
              ∫ y, (p t x y - p t x₀ y) ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_univ ENNReal.toReal_nonneg)
        _ = Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) *
              Real.sqrt (∫ y, (p t x y - p t x₀ y) ^ 2) :=
            Real.sqrt_mul ENNReal.toReal_nonneg _
    · let B_in : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (r - ‖x - x₀‖)
      let B_out : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (r + ‖x - x₀‖)
      let S : Set (EuclideanSpace ℝ (Fin d)) := B_out \ B_in
      have hsub1 : B_in ⊆ Metric.ball x r := fun y hy ↦ by
        simp only [B_in, Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y - x‖ ≤ ‖y - x₀‖ + ‖x - x₀‖ := by
          calc ‖y - x‖ = ‖(y - x₀) - (x - x₀)‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
        linarith
      have hsub2 : Metric.ball x r ⊆ B_out := fun y hy ↦ by
        simp only [B_out, Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
            _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        linarith
      have hsub3 : B_in ⊆ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith)
      have hsub4 : Metric.ball x₀ r ⊆ B_out := Metric.ball_subset_ball (by linarith)
      have hsub_in_out : B_in ⊆ B_out := hsub3.trans hsub4
      have hnn : ∀ y, 0 ≤ p t x₀ y := fun y ↦ hp.nonneg ht x₀ y
      have hle_x1 : ∫ y in B_in, p t x₀ y ≤ ∫ y in Metric.ball x r, p t x₀ y :=
        setIntegral_mono_set (hp.integrableOn_set ht x₀ _) (ae_of_all _ hnn) hsub1.eventuallySubset
      have hle_x2 : ∫ y in Metric.ball x r, p t x₀ y ≤ ∫ y in B_out, p t x₀ y :=
        setIntegral_mono_set (hp.integrableOn_set ht x₀ _) (ae_of_all _ hnn) hsub2.eventuallySubset
      have hle_01 : ∫ y in B_in, p t x₀ y ≤ ∫ y in Metric.ball x₀ r, p t x₀ y :=
        setIntegral_mono_set (hp.integrableOn_set ht x₀ _) (ae_of_all _ hnn) hsub3.eventuallySubset
      have hle_02 : ∫ y in Metric.ball x₀ r, p t x₀ y ≤ ∫ y in B_out, p t x₀ y :=
        setIntegral_mono_set (hp.integrableOn_set ht x₀ _) (ae_of_all _ hnn) hsub4.eventuallySubset
      have hdiff_shell :
          (∫ y in B_out, p t x₀ y) - ∫ y in B_in, p t x₀ y = ∫ y in S, p t x₀ y := by
        have hunion : B_out = B_in ∪ S := (union_sdiff_cancel hsub_in_out).symm
        have hdisj : Disjoint B_in S := disjoint_sdiff_self_right
        have hadd := setIntegral_union hdisj
          (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
          (hp.integrableOn_set ht x₀ _) (hp.integrableOn_set ht x₀ _)
        rw [← hunion] at hadd; linarith
      have habs_le : |(∫ y in Metric.ball x r, p t x₀ y) - ∫ y in Metric.ball x₀ r, p t x₀ y| ≤
          ∫ y in S, p t x₀ y := by
        rw [abs_le, ← hdiff_shell]; constructor <;> linarith
      have hS_fin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono sdiff_subset) Metric.isBounded_ball.measure_lt_top
      have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
      have hS_vol : volume.real S =
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d) := by
        rw [Measure.real, measure_sdiff hsub_in_out Metric.isOpen_ball.nullMeasurableSet
          Metric.isBounded_ball.measure_lt_top.ne,
          ENNReal.toReal_sub_of_le (measure_mono hsub_in_out)
            Metric.isBounded_ball.measure_lt_top.ne]
        change volume.real B_out - volume.real B_in = _
        rw [measureReal_ball_euclidean hr_plus x₀, measureReal_ball_euclidean hr_minus x₀]; ring
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (μ := volume.restrict S) (memLp_const (1 : ℝ)) (hpx₀_l2.restrict S)
      simp only [one_mul, one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one] at hcs
      have hpx₀_sq_int : Integrable (fun y ↦ p t x₀ y ^ 2) volume :=
        (memLp_two_iff_integrable_sq hpx₀_l2.aestronglyMeasurable).mp hpx₀_l2
      have hle_sq : ∫ y in S, p t x₀ y ^ 2 ≤ ∫ y, p t x₀ y ^ 2 :=
        setIntegral_le_integral hpx₀_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      calc |(∫ y in Metric.ball x r, p t x₀ y) - ∫ y in Metric.ball x₀ r, p t x₀ y|
          ≤ ∫ y in S, p t x₀ y := habs_le
        _ ≤ Real.sqrt ((∫ y in S, p t x₀ y) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
        _ ≤ Real.sqrt (volume.real S * ∫ y in S, p t x₀ y ^ 2) := Real.sqrt_le_sqrt hcs
        _ ≤ Real.sqrt (volume.real S * ∫ y, p t x₀ y ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_sq ENNReal.toReal_nonneg)
        _ = Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
              ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d)) *
            Real.sqrt (p (t + t) x₀ x₀) := by
            rw [hS_vol, hpx₀_sq, Real.sqrt_mul (by rw [← hS_vol]; exact ENNReal.toReal_nonneg)]
  refine squeeze_zero_norm' hbound ?_
  have hlim1 : Tendsto (fun x ↦
      Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) *
        Real.sqrt (∫ y, (p t x y - p t x₀ y) ^ 2)) (nhds x₀) (nhds 0) := by
    have hkern := tendsto_integral_sq_sub_heatKernel hsys isOpen_univ ht (mem_univ x₀)
    simp only [nhdsWithin_univ, Measure.restrict_univ, hsys.killedFamily.pD_univ] at hkern
    have hsq : Tendsto (fun x ↦ Real.sqrt (∫ y, (p t x y - p t x₀ y) ^ 2))
        (nhds x₀) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hkern
    simpa only [Real.sqrt_zero, mul_zero] using
      hsq.const_mul (Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)))
  have hlim2 : Tendsto (fun x ↦
      Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d)) *
        Real.sqrt (p (t + t) x₀ x₀)) (nhds x₀) (nhds 0) := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖) (nhds x₀) (nhds 0) := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖) :=
        (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero] using hc.tendsto x₀
    have hshell : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d)) (nhds x₀) (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := r)).add hnorm).pow d |>.sub
        (((tendsto_const_nhds (x := r)).sub hnorm).pow d)
      simp only [add_zero, sub_zero, sub_self] at h1
      simpa only [mul_zero] using h1.const_mul _
    have hsq2 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ((r + ‖x - x₀‖) ^ d - (r - ‖x - x₀‖) ^ d))) (nhds x₀) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hshell
    simpa only [Real.sqrt_zero, zero_mul] using hsq2.mul_const (Real.sqrt (p (t + t) x₀ x₀))
  simpa only [add_zero] using hlim1.add hlim2

end SpatialContinuity

/-! ### 2. General $L^2$ Fatou Dirichlet Energy Lower Bound and Energy Dissipation -/

section EnergyDissipation

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- General $L^2(D)$ Fatou energy lower bound: if $w \in L^2(D)$ has Dirichlet quotients on an
open set $D$ eventually bounded above by $M$, then
$\iint_{D \times D} (w(x) - w(y))^2 J(x, y)\,\mathrm{d}x\,\mathrm{d}y \le 2 M$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_sq_sub_mul_jumpKernel_le_of_quotient_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_l2 : MemLp w 2 (volume.restrict D))
    {M : ℝ}
    (hbound : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ x in D, w x * (w x - subMarkovOp D (pD D) t w volume x) ≤ M) :
    ∫⁻ z in D ×ˢ D,
        ENNReal.ofReal ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
        ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * M) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  let s_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n : ℕ, 0 < s_seq n := fun n ↦ inv_pos.mpr (by positivity)
  let wn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ subMarkovOp D (pD D) (s_seq n) w volume
  have hwn_cont : ∀ n, ContinuousOn (wn n) D := fun n ↦
    continuousOn_subMarkovOp_of_memLp hsys hD (hs_pos n) hw_l2
  have hwn_l2 : ∀ n, MemLp (wn n) 2 (volume.restrict D) := fun n ↦
    (memLp_two_subMarkovOp_and_le hpD (s_seq n) hw_l2).1
  have hwn_energy : ∀ n,
      ∫⁻ z in D ×ˢ D,
          ENNReal.ofReal ((wn n z.1 - wn n z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
          ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * M) := fun n ↦ by
    refine hsys.lintegral_sq_sub_mul_jumpKernel_le_of_continuousOn hD (hwn_cont n) (hwn_l2 n) ?_
    filter_upwards [self_mem_nhdsWithin, hbound] with t (ht : 0 < t) htM
    exact ((hsys.inv_mul_integral_mul_sub_subMarkovOp_self_le hD hw_l2 (hs_pos n) ht).trans
      (min_le_right _ _)).trans htM
  have hs_tendsto : Tendsto s_seq atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hs_pos)
  have hl2_zero : Tendsto (fun n ↦ ∫ x in D, (wn n x - w x) ^ 2) atTop (nhds 0) :=
    (hsys.tendsto_l2_subMarkovOp_zero hD hw_l2).comp hs_tendsto
  have htim : TendstoInMeasure (volume.restrict D) wn atTop w := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hdiv : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x in D, (wn n x - w x) ^ 2) / ε ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ (∫ x in D, (wn n x - w x) ^ 2) / ε ^ 2) atTop (nhds 0) := by
        simpa only [zero_div] using hl2_zero.div_const (ε ^ 2)
      have h2 : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x in D, (wn n x - w x) ^ 2) / ε ^ 2))
          atTop (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa only [ENNReal.ofReal_zero] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ bot_le) fun n ↦ ?_
    have hdiff_l2 : MemLp (fun x ↦ wn n x - w x) 2 (volume.restrict D) := (hwn_l2 n).sub hw_l2
    have hsq_int : Integrable (fun x ↦ (wn n x - w x) ^ 2) (volume.restrict D) :=
      (memLp_two_iff_integrable_sq hdiff_l2.aestronglyMeasurable).mp hdiff_l2
    have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict D)
      (ae_of_all _ fun x ↦ sq_nonneg (wn n x - w x)) hsq_int (ε ^ 2)
    have hset_eq : {x | ε ≤ ‖wn n x - w x‖} = {x | ε ^ 2 ≤ (wn n x - w x) ^ 2} := by
      ext x; simp only [mem_ofPred_eq, Real.norm_eq_abs, ← sq_abs (wn n x - w x)]
      exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
    rw [hset_eq]
    have hfin : (volume.restrict D) {x | ε ^ 2 ≤ (wn n x - w x) ^ 2} ≠ ⊤ := by
      have hlt : ENNReal.ofReal (ε ^ 2) * (volume.restrict D) {x | ε ^ 2 ≤ (wn n x - w x) ^ 2} <
          ⊤ := by
        have hmark := mul_meas_ge_le_lintegral₀
          hsq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ 2))
        have hset2 : {x | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((wn n x - w x) ^ 2)} =
            {x | ε ^ 2 ≤ (wn n x - w x) ^ 2} := by
          ext x; simp only [mem_ofPred_eq]
          exact ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)
        rw [hset2] at hmark
        exact lt_of_le_of_lt hmark (by
          rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_lt_top)
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'] at hlt
      exact lt_irrefl ⊤ hlt
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)),
      le_div_iff₀' (sq_pos_of_pos hε)]
    exact hcheb
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htim.exists_seq_tendsto_ae
  let μD : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  have hprod_ae : ∀ᵐ z ∂(μD.prod μD),
      Tendsto (fun k ↦ wn (φ k) z.1) atTop (nhds (w z.1)) ∧
        Tendsto (fun k ↦ wn (φ k) z.2) atTop (nhds (w z.2)) :=
    (Measure.quasiMeasurePreserving_fst.ae hφ_ae).and (Measure.quasiMeasurePreserving_snd.ae hφ_ae)
  have hJ_meas : Measurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ z.1 z.2) :=
    measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  have hterm_aem : ∀ k, AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((wn (φ k) z.1 - wn (φ k) z.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2)) (μD.prod μD) := fun k ↦ by
    have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (wn (φ k) z.1 - wn (φ k) z.2) ^ 2) (D ×ˢ D) :=
      (((hwn_cont (φ k)).comp continuousOn_fst fun z (hz : z ∈ D ×ˢ D) ↦ hz.1).sub
        ((hwn_cont (φ k)).comp continuousOn_snd fun z (hz : z ∈ D ×ˢ D) ↦ hz.2)).pow 2
    have h1_aem : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (wn (φ k) z.1 - wn (φ k) z.2) ^ 2) (μD.prod μD) := by
      rw [Measure.prod_restrict]
      exact h1.aemeasurable (hD.prod hD).measurableSet
    exact (h1_aem.mul hJ_meas.aemeasurable).ennreal_ofReal
  have hpt_lim : ∀ᵐ z ∂(μD.prod μD),
      ENNReal.ofReal ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) =
        liminf (fun k ↦ ENNReal.ofReal ((wn (φ k) z.1 - wn (φ k) z.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2)) atTop := by
    filter_upwards [hprod_ae] with z ⟨hz1, hz2⟩
    have hsub := ((hz1.sub hz2).pow 2).mul_const (stableLikeJumpKernel β α ψ κ z.1 z.2)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hsub).liminf_eq.symm
  rw [← Measure.prod_restrict]
  calc ∫⁻ z, ENNReal.ofReal ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
          ∂(μD.prod μD)
      = ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal ((wn (φ k) z.1 - wn (φ k) z.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2)) atTop ∂(μD.prod μD) :=
        lintegral_congr_ae hpt_lim
    _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal ((wn (φ k) z.1 - wn (φ k) z.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(μD.prod μD)) atTop :=
        lintegral_liminf_le' hterm_aem
    _ ≤ ENNReal.ofReal (2 * M) :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ by
          rw [Measure.prod_restrict]; exact hwn_energy (φ k))

/-- Ambient Dirichlet domain membership and energy bound from a Dirichlet quotient bound on
$\mathbb{R}^d$. -/
theorem mem_dirichletDomain_and_form_le_of_quotient_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w) (hw_l2 : MemLp w 2 volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ x, w x * (w x - subMarkovOp Set.univ p t w volume x) ≤ M) :
    w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w ≤ 2 * M := by
  have hbound' : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ x in Set.univ, w x * (w x - subMarkovOp Set.univ (pD Set.univ) t w volume x) ≤ M := by
    simpa only [Measure.restrict_univ, hsys.killedFamily.pD_univ] using hbound
  have hlint := lintegral_sq_sub_mul_jumpKernel_le_of_quotient_le hsys isOpen_univ
    (by simpa only [Measure.restrict_univ] using hw_l2) hbound'
  simp only [univ_prod_univ, Measure.restrict_univ] at hlint
  have hJ_meas : Measurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ z.1 z.2) :=
    measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) :=
    (((hw_meas.comp measurable_fst).sub (hw_meas.comp measurable_snd)).pow_const 2).mul hJ_meas
  have hf_nn : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2 := fun z ↦
    mul_nonneg (sq_nonneg _)
      (stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff z.1 z.2)
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hdom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    rw [mem_nonlocalEuclideanDirichletDomain_iff, univ_prod_univ, integrableOn_univ]
    exact ⟨hw_meas, hf_int⟩
  refine ⟨hdom, ?_⟩
  rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hdom, univ_prod_univ,
    Measure.restrict_univ]
  rw [← ENNReal.ofReal_le_ofReal_iff (by linarith),
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
  exact hlint

/-- Energy dissipation along the whole-space semigroup: for $f \in L^2(\mathbb{R}^d)$ and
$0 < a < b$, $P_b f$ lies in the Dirichlet domain and
$(b - a)\,\mathcal{E}_{\mathbb{R}^d}(P_b f, P_b f) \le \|P_a f\|_{L^2}^2 - \|P_b f\|_{L^2}^2$. -/
theorem energy_dissipation_subMarkovOp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    subMarkovOp Set.univ p b f volume ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (b - a) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (subMarkovOp Set.univ p b f volume) (subMarkovOp Set.univ p b f volume) ≤
        (∫ x, subMarkovOp Set.univ p a f volume x ^ 2) -
          ∫ x, subMarkovOp Set.univ p b f volume x ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hf_univ : MemLp f 2 (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hf
  have hconv := hsys.convexOn_integral_mul_subMarkovOp isOpen_univ hf_univ
  have hanti := antitoneOn_integral_mul_subMarkovOp hp hf_univ
  let G : ℝ → ℝ := fun t ↦ ∫ x, f x * subMarkovOp Set.univ p t f volume x
  have hconvG : ConvexOn ℝ (Ici 0) G := by
    simpa only [Measure.restrict_univ, hsys.killedFamily.pD_univ] using hconv
  have hantiG : AntitoneOn G (Ici 0) := by
    simpa only [Measure.restrict_univ] using hanti
  have hsq_eq : ∀ s > 0, ∫ x, subMarkovOp Set.univ p s f volume x ^ 2 = G (2 * s) := fun s hs ↦ by
    have h1 := integral_subMarkovOp_mul_subMarkovOp_eq hp hs.le hs.le hf_univ
    simp only [Measure.restrict_univ, ← sq, ← two_mul] at h1
    exact h1
  let Pb := subMarkovOp Set.univ p b f volume
  have hPb_cont : Continuous Pb := by
    have h1 := continuousOn_subMarkovOp_of_memLp hsys isOpen_univ hb hf_univ
    rw [hsys.killedFamily.pD_univ, continuousOn_univ] at h1
    exact h1
  have hPb_l2 : MemLp Pb 2 volume := by
    simpa only [Measure.restrict_univ] using (memLp_two_subMarkovOp_and_le hp b hf_univ).1
  have hM_nn : 0 ≤ (G (2 * a) - G (2 * b)) / (2 * (b - a)) :=
    div_nonneg (sub_nonneg.mpr (hantiG (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith))) (by linarith)
  have hquot : ∀ h > 0,
      h⁻¹ * ∫ x, Pb x * (Pb x - subMarkovOp Set.univ p h Pb volume x) ≤
        (G (2 * a) - G (2 * b)) / (2 * (b - a)) := fun h hh ↦ by
    have hPb_u : MemLp Pb 2 (volume.restrict Set.univ) := by
      simpa only [Measure.restrict_univ] using hPb_l2
    have hPhPb_l2 : MemLp (subMarkovOp Set.univ p h Pb volume) 2 volume := by
      simpa only [Measure.restrict_univ] using (memLp_two_subMarkovOp_and_le hp h hPb_u).1
    have hPb2_int : Integrable (fun x ↦ Pb x ^ 2) volume :=
      (memLp_two_iff_integrable_sq hPb_l2.aestronglyMeasurable).mp hPb_l2
    have hmul_int : Integrable (fun x ↦ Pb x * subMarkovOp Set.univ p h Pb volume x) volume :=
      hPb_l2.integrable_mul hPhPb_l2
    have hmul_eq : ∫ x, Pb x * subMarkovOp Set.univ p h Pb volume x = G (2 * b + h) := by
      have hcomp : subMarkovOp Set.univ p h Pb volume =
          subMarkovOp Set.univ p (h + b) f volume :=
        funext fun x ↦ (subMarkovOp_add_time hp hh hb hf_univ x).symm
      rw [hcomp]
      have h2 := integral_subMarkovOp_mul_subMarkovOp_eq hp hb.le (add_pos hh hb).le hf_univ
      simp only [Measure.restrict_univ] at h2
      have htime : b + (h + b) = 2 * b + h := by ring
      rw [h2, htime]
    have hsub_int : ∫ x, Pb x * (Pb x - subMarkovOp Set.univ p h Pb volume x) =
        G (2 * b) - G (2 * b + h) := by
      have h1 : (fun x ↦ Pb x * (Pb x - subMarkovOp Set.univ p h Pb volume x)) =
          fun x ↦ Pb x ^ 2 - Pb x * subMarkovOp Set.univ p h Pb volume x := by ext x; ring
      rw [h1, integral_sub hPb2_int hmul_int, hsq_eq b hb, hmul_eq]
    rw [hsub_int]
    have hsec := hconvG.secant_mono (a := 2 * b) (x := 2 * a) (y := 2 * b + h)
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith) (by linarith) (by linarith)
    have hsec_lhs : (G (2 * a) - G (2 * b)) / (2 * a - 2 * b) =
        -((G (2 * a) - G (2 * b)) / (2 * (b - a))) := by
      rw [← div_neg]; congr 1; ring
    have hsec_rhs : (G (2 * b + h) - G (2 * b)) / (2 * b + h - 2 * b) =
        -(h⁻¹ * (G (2 * b) - G (2 * b + h))) := by
      have hsub : 2 * b + h - 2 * b = h := by ring
      rw [hsub, div_eq_inv_mul]; ring
    rw [hsec_lhs, hsec_rhs, neg_le_neg_iff] at hsec
    exact hsec
  obtain ⟨hdom, hform⟩ := mem_dirichletDomain_and_form_le_of_quotient_le hsys hPb_cont.measurable
    hPb_l2 hM_nn (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ hquot h hh)
  refine ⟨hdom, ?_⟩
  rw [hsq_eq a ha, hsq_eq b hb]
  have h2M : 2 * ((G (2 * a) - G (2 * b)) / (2 * (b - a))) = (G (2 * a) - G (2 * b)) / (b - a) := by
    field_simp [(sub_pos.mpr hab).ne']
  rw [h2M, le_div_iff₀ (sub_pos.mpr hab)] at hform
  linarith

end EnergyDissipation

/-! ### 3. Discrete Power-ODE Decay, $L^1 \to L^2$ Nash Decay, and On-Diagonal Upper Bounds -/

section OnDiagonalUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Discrete power-ODE comparison: if $g$ is continuous, antitone, and nonnegative on $[a, b]$ and
satisfies $\kappa\,g(t)^{1 + \theta}(t - s) \le g(s) - g(t)$ for all $a \le s < t \le b$, then
$g(b) \le (\kappa\,\theta\,(b - a))^{-1/\theta}$. -/
theorem discrete_power_decay_le {a b κ θ : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hκ : 0 < κ) (hθ : 0 < θ)
    (hcont : ContinuousOn g (Icc a b)) (hanti : AntitoneOn g (Icc a b))
    (hnn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hdiff : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → κ * g t ^ (1 + θ) * (t - s) ≤ g s - g t) :
    g b ≤ (κ * θ * (b - a)) ^ (-1 / θ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hgb : g b = 0
  · rw [hgb]; exact Real.rpow_nonneg (by positivity) _
  have hgb_pos : 0 < g b := lt_of_le_of_ne (hnn b ⟨hab.le, le_rfl⟩) (Ne.symm hgb)
  have hpos_on : ∀ t ∈ Icc a b, g b ≤ g t := fun t ht ↦ hanti ht ⟨hab.le, le_rfl⟩ ht.2
  have hrpow_step : ∀ {y z : ℝ}, 0 < y → y ≤ z →
      θ * z ^ (-(1 + θ)) * (z - y) ≤ y ^ (-θ) - z ^ (-θ) := fun {y z} hy hyz ↦ by
    rcases eq_or_lt_of_le hyz with rfl | hlt
    · simp only [sub_self, mul_zero, le_rfl]
    have hderiv : ∀ x ∈ Icc y z,
        HasDerivAt (fun u : ℝ ↦ u ^ (-θ)) ((-θ) * x ^ (-θ - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hy hx.1).ne')
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-θ))
      (fun x ↦ (-θ) * x ^ (-θ - 1)) hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
    have hξ_pos : 0 < ξ := hy.trans hξ.1
    have hmv' : y ^ (-θ) - z ^ (-θ) = θ * ξ ^ (-(1 + θ)) * (z - y) := by
      have h1 := (eq_div_iff (sub_pos.mpr hlt).ne').mp hmv
      have hexp : -θ - 1 = -(1 + θ) := by ring
      rw [hexp] at h1
      linarith
    rw [hmv']
    have hpow : z ^ (-(1 + θ)) ≤ ξ ^ (-(1 + θ)) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hθ.le) (sub_nonneg.mpr hyz)
  have hmain : κ * θ * (b - a) ≤ g b ^ (-θ) := by
    by_contra hnot
    push Not at hnot
    have hε_pos : 0 < 1 - g b ^ (-θ) / (κ * θ * (b - a)) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hnot
    let ε : ℝ := (1 - g b ^ (-θ) / (κ * θ * (b - a))) / 2
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      have hgb_neg : 0 < g b ^ (-θ) / (κ * θ * (b - a)) := by positivity
      dsimp only [ε]; linarith
    have h1mε : 0 < 1 - ε := by linarith
    let c : ℝ := (1 - ε) ^ (-(1 / (1 + θ)))
    have hc_gt1 : 1 < c :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1mε (by linarith)
        (neg_neg_of_pos (div_pos one_pos (by linarith)))
    have hc_pow : c ^ (-(1 + θ)) = 1 - ε := by
      dsimp only [c]
      rw [← Real.rpow_mul h1mε.le]
      have hexp : -(1 / (1 + θ)) * -(1 + θ) = 1 := by field_simp [(by linarith : 1 + θ ≠ 0)]
      rw [hexp, Real.rpow_one]
    have huc : UniformContinuousOn g (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ((c - 1) * g b) (mul_pos (by linarith) hgb_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      rw [hN0, Nat.cast_zero] at hN
      linarith [div_pos hba hδ_pos]
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let hstep : ℝ := (b - a) / (N : ℝ)
    have hh_pos : 0 < hstep := div_pos hba hN_rpos
    have hh_lt : hstep < δ := by
      dsimp only [hstep]; rwa [div_lt_iff₀ hN_rpos, ← div_lt_iff₀' hδ_pos]
    let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * hstep
    have ht_mem : ∀ k ≤ N, t k ∈ Icc a b := fun k hk ↦ by
      dsimp only [t, hstep]
      constructor
      · have : (0 : ℝ) ≤ (k : ℝ) * ((b - a) / (N : ℝ)) := by positivity
        linarith
      · have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        have hle : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' (div_nonneg hba.le hN_rpos.le)
        rw [mul_div_cancel₀ _ hN_rpos.ne'] at hle
        linarith
    have hstep_ge : ∀ k ∈ Finset.range N,
        (1 - ε) * κ * θ * hstep ≤ g (t (k + 1)) ^ (-θ) - g (t k) ^ (-θ) := fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      have htk : t k ∈ Icc a b := ht_mem k hkN.le
      have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) hkN
      have htk_lt : t k < t (k + 1) := by
        dsimp only [t]; push_cast; linarith
      have hsub_t : t (k + 1) - t k = hstep := by
        dsimp only [t]; push_cast; ring
      have hdist : dist (t k) (t (k + 1)) < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr htk_lt), hsub_t]
        exact hh_lt
      have hg_anti : g (t (k + 1)) ≤ g (t k) := hanti htk htk1 htk_lt.le
      have hg_pos1 : 0 < g (t (k + 1)) := hgb_pos.trans_le (hpos_on _ htk1)
      have hg_close : g (t k) ≤ c * g (t (k + 1)) := by
        have h1 := hδ _ htk _ htk1 hdist
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hg_anti)] at h1
        have h2 : (c - 1) * g b ≤ (c - 1) * g (t (k + 1)) :=
          mul_le_mul_of_nonneg_left (hpos_on _ htk1) (by linarith)
        linarith
      have hpow_le : (c * g (t (k + 1))) ^ (-(1 + θ)) ≤ g (t k) ^ (-(1 + θ)) :=
        Real.rpow_le_rpow_of_nonpos (hgb_pos.trans_le (hpos_on _ htk)) hg_close (by linarith)
      have hdiff_k := hdiff _ htk _ htk1 htk_lt
      rw [hsub_t] at hdiff_k
      have hrp := hrpow_step hg_pos1 hg_anti
      have hprod_pow : (c * g (t (k + 1))) ^ (-(1 + θ)) * g (t (k + 1)) ^ (1 + θ) = 1 - ε := by
        rw [Real.mul_rpow (by linarith) hg_pos1.le, hc_pow, mul_assoc,
          ← Real.rpow_add hg_pos1, neg_add_cancel, Real.rpow_zero, mul_one]
      calc (1 - ε) * κ * θ * hstep
          = θ * ((c * g (t (k + 1))) ^ (-(1 + θ)) * g (t (k + 1)) ^ (1 + θ)) *
              (κ * hstep) := by rw [hprod_pow]; ring
        _ = θ * (c * g (t (k + 1))) ^ (-(1 + θ)) * (κ * g (t (k + 1)) ^ (1 + θ) * hstep) := by
            ring
        _ ≤ θ * g (t k) ^ (-(1 + θ)) * (g (t k) - g (t (k + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hθ.le) hdiff_k
              (by positivity) (mul_nonneg hθ.le (Real.rpow_nonneg (hnn _ htk) _))
        _ ≤ g (t (k + 1)) ^ (-θ) - g (t k) ^ (-θ) := hrp
    have hsum := Finset.sum_le_sum hstep_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun k ↦ g (t k) ^ (-θ)) N] at hsum
    have ht0 : t 0 = a := by simp [t]
    have htN : t N = b := by
      dsimp only [t, hstep]; rw [mul_div_cancel₀ _ hN_rpos.ne']; ring
    rw [ht0, htN] at hsum
    have hlhs : (N : ℝ) * ((1 - ε) * κ * θ * hstep) = (1 - ε) * (κ * θ * (b - a)) := by
      dsimp only [hstep]; field_simp [hN_rpos.ne']
    rw [hlhs] at hsum
    have hga_nn : 0 ≤ g a ^ (-θ) := Real.rpow_nonneg (hnn a ⟨le_rfl, hab.le⟩) _
    have hfinal : (1 - ε) * (κ * θ * (b - a)) ≤ g b ^ (-θ) := by linarith
    have hstrict : g b ^ (-θ) < (1 - ε) * (κ * θ * (b - a)) := by
      dsimp only [ε]
      have hpos_den : 0 < κ * θ * (b - a) := by positivity
      have h1 : (1 - (1 - g b ^ (-θ) / (κ * θ * (b - a))) / 2) * (κ * θ * (b - a)) =
          (κ * θ * (b - a) + g b ^ (-θ)) / 2 := by field_simp [hpos_den.ne']; ring
      rw [h1]; linarith
    linarith
  have hgb_inv : (g b ^ (-θ)) ^ (-1 / θ) = g b := by
    rw [← Real.rpow_mul hgb_pos.le]
    have hexp : (-θ) * (-1 / θ) = 1 := by field_simp [hθ.ne']
    rw [hexp, Real.rpow_one]
  rw [← hgb_inv]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hmain
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)

/-- Unified two-regime $L^1 \to L^2$ Nash decay for the whole-space semigroup:
$\|P_t f\|_{L^2}^2 \le C_2\,\Phi_{\beta, \alpha}^{-1}(t)^{-d}\|f\|_{L^1}^2$ for all $t > 0$. -/
theorem exists_l1_to_l2_decay_scaleInv (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C₂ > 0, ∀ t > 0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp f 2 volume → Integrable f volume →
      ∫ x, subMarkovOp Set.univ p t f volume x ^ 2 ≤
        C₂ * stableLikeScaleInv β α t ^ (-(d : ℝ)) * (∫ x, |f x|) ^ 2 := by
  have hd := hsys.admissible.one_le_dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hα₀ := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  obtain ⟨C_N, hCN, hnash⟩ := exists_euclidean_nash_inequality hsys.admissible
  let C_α : ℝ := ((2 * C_N) ^ (-1 - α / (d : ℝ)) * (α / (d : ℝ)) * (1 / 2)) ^ (-(d : ℝ) / α)
  have hC_α : 0 < C_α := by positivity
  let C_small : ℝ := max (2 * C_N) C_α
  have hC_small : 0 < C_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B₀ : ℝ := C_small * 2 ^ ((d : ℝ) / α)
  have hB₀_ge : 2 * C_N ≤ B₀ := by
    have h2_ge : 1 ≤ (2 : ℝ) ^ ((d : ℝ) / α) := Real.one_le_rpow (by norm_num) (by positivity)
    calc 2 * C_N ≤ C_small := le_max_left _ _
      _ = C_small * 1 := (mul_one _).symm
      _ ≤ C_small * 2 ^ ((d : ℝ) / α) := mul_le_mul_of_nonneg_left h2_ge hC_small.le
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by positivity) hB₀_ge
  let r₀ : ℝ := (2 * C_N / B₀) ^ (1 / (d : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le1 : r₀ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hB₀_pos).mpr hB₀_ge) (by positivity)
  let C_large : ℝ :=
    ((2 * C_N * r₀ ^ (-2 : ℝ) * (2 * C_N) ^ (2 / (d : ℝ)))⁻¹ * (2 / (d : ℝ)) * (1 / 2)) ^
      (-(d : ℝ) / 2)
  have hC_large : 0 < C_large := by positivity
  let C₂ : ℝ := max C_small C_large
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC_small (le_max_left _ _)
  refine ⟨C₂, hC₂, fun t ht f hf_l2 hf_l1 ↦ ?_⟩
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hf_u : MemLp f 2 (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hf_l2
  let M₁ : ℝ := ∫ x, |f x|
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hM₁_zero : M₁ = 0
  · have hf_ae : f =ᵐ[volume] 0 := by
      have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hf_l1.abs).mp hM₁_zero
      filter_upwards [h1] with x hx
      exact abs_eq_zero.mp hx
    have hPt0 : ∀ x, subMarkovOp Set.univ p t f volume x = 0 := fun x ↦ by
      rw [subMarkovOp_of_pos Set.univ p ht f volume x, Measure.restrict_univ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf_ae] with y hy
      simp only [Pi.zero_apply] at hy ⊢; rw [hy, mul_zero]
    simp only [hPt0, zero_pow two_ne_zero, integral_zero]
    exact mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (stableLikeScaleInv_nonneg β α t) _))
      (sq_nonneg _)
  have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hM₁_nn (Ne.symm hM₁_zero)
  let g : ℝ → ℝ := fun s ↦ ∫ x, subMarkovOp Set.univ p s f volume x ^ 2
  have hg_eq_G : ∀ s > 0,
      g s = ∫ x, f x * subMarkovOp Set.univ p (2 * s) f volume x := fun s hs ↦ by
    have h1 := integral_subMarkovOp_mul_subMarkovOp_eq hp hs.le hs.le hf_u
    simp only [Measure.restrict_univ, ← sq, ← two_mul] at h1
    exact h1
  have hg_cont : ∀ {a b : ℝ}, 0 < a → ContinuousOn g (Icc a b) := fun {a b} ha ↦ by
    have hG_cont := hsys.continuousOn_integral_mul_subMarkovOp_left isOpen_univ hf_u hf_u
    simp only [Measure.restrict_univ, hsys.killedFamily.pD_univ] at hG_cont
    have hcomp : ContinuousOn (fun s ↦ ∫ x, f x * subMarkovOp Set.univ p (2 * s) f volume x)
        (Icc a b) :=
      hG_cont.comp (continuousOn_const.mul continuousOn_id) fun s hs ↦
        Set.mem_Ici.mpr (by linarith [hs.1])
    exact hcomp.congr fun s hs ↦ hg_eq_G s (lt_of_lt_of_le ha hs.1)
  have hg_anti : ∀ {a b : ℝ}, 0 < a → AntitoneOn g (Icc a b) := fun {a b} ha ↦ by
    have hanti := antitoneOn_integral_mul_subMarkovOp hp hf_u
    simp only [Measure.restrict_univ] at hanti
    intro s hs u hu hsu
    rw [hg_eq_G s (lt_of_lt_of_le ha hs.1), hg_eq_G u (lt_of_lt_of_le ha hu.1)]
    exact hanti (Set.mem_Ici.mpr (by linarith [hs.1]))
      (Set.mem_Ici.mpr (by linarith [hu.1])) (by linarith)
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ {s u : ℝ}, 0 < s → s < u → 0 < g u →
      (u - s) * g u ≤
        2 * C_N * stableLikeScale β α ((2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ))) *
          (g s - g u) := fun {s u} hs hsu hgu ↦ by
    have hu : 0 < u := hs.trans hsu
    obtain ⟨hdom, hdiss⟩ := energy_dissipation_subMarkovOp hsys hf_l2 hs hsu
    have hPu_l2 : MemLp (subMarkovOp Set.univ p u f volume) 2 volume := by
      simpa only [Measure.restrict_univ] using (memLp_two_subMarkovOp_and_le hp u hf_u).1
    obtain ⟨hPu_l1, hPu_l1_le⟩ := integrableOn_subMarkovOp_and_le hp u (integrableOn_univ.mpr hf_l1)
    rw [integrableOn_univ] at hPu_l1
    rw [Measure.restrict_univ] at hPu_l1_le
    let R : ℝ := (2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ))
    have hR : 0 < R := by positivity
    have hR_neg : R ^ (-(d : ℝ)) = g u / (2 * C_N * M₁ ^ 2) := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity)]
      have hexp : 1 / (d : ℝ) * -(d : ℝ) = -1 := by field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_neg_one, inv_div]
    have hna := hnash R hR (subMarkovOp Set.univ p u f volume) hPu_l2 hPu_l1 hdom
    have hl1_sq : (∫ x, |subMarkovOp Set.univ p u f volume x|) ^ 2 ≤ M₁ ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hPu_l1_le 2
    have hl1_term : C_N * (R ^ (-(d : ℝ)) * (∫ x, |subMarkovOp Set.univ p u f volume x|) ^ 2) ≤
        (1 / 2) * g u := by
      calc C_N * (R ^ (-(d : ℝ)) * (∫ x, |subMarkovOp Set.univ p u f volume x|) ^ 2)
          ≤ C_N * (R ^ (-(d : ℝ)) * M₁ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hl1_sq (Real.rpow_nonneg hR.le _)) hCN.le
        _ = (1 / 2) * g u := by rw [hR_neg]; field_simp [hCN.ne', hM₁_pos.ne']
    have hhalf : g u ≤
        2 * C_N * (stableLikeScale β α R *
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (subMarkovOp Set.univ p u f volume) (subMarkovOp Set.univ p u f volume)) := by
      have hna' : g u ≤ C_N * (stableLikeScale β α R *
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (subMarkovOp Set.univ p u f volume) (subMarkovOp Set.univ p u f volume)) +
          C_N * (R ^ (-(d : ℝ)) * (∫ x, |subMarkovOp Set.univ p u f volume x|) ^ 2) := by
        simpa only [mul_add] using hna
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (sub_pos.mpr hsu).le
    calc (u - s) * g u
        ≤ (u - s) * (2 * C_N * (stableLikeScale β α R *
            nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (subMarkovOp Set.univ p u f volume) (subMarkovOp Set.univ p u f volume))) := hmul
      _ = 2 * C_N * stableLikeScale β α R *
            ((u - s) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (subMarkovOp Set.univ p u f volume) (subMarkovOp Set.univ p u f volume)) := by ring
      _ ≤ 2 * C_N * stableLikeScale β α R * (g s - g u) :=
          mul_le_mul_of_nonneg_left hdiss
            (mul_nonneg (by positivity) (stableLikeScale_nonneg β α R))
  have halpha_decay : ∀ {T : ℝ}, 0 < T → (β = 0 ∨ T ≤ 1) →
      g T ≤ C_small * T ^ (-(d : ℝ) / α) * M₁ ^ 2 := fun {T} hT hreg ↦ by
    by_cases hlow : g T ≤ 2 * C_N * M₁ ^ 2 ∧ β ≠ 0
    · rcases hreg with hβ₀ | hT1
      · exact absurd hβ₀ hlow.2
      · have hT_pow : 1 ≤ T ^ (-(d : ℝ) / α) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hα₀.le)
        calc g T ≤ 2 * C_N * M₁ ^ 2 := hlow.1
          _ ≤ C_small * M₁ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          _ ≤ C_small * T ^ (-(d : ℝ) / α) * M₁ ^ 2 := by
              have := mul_le_mul_of_nonneg_left hT_pow hC_small.le
              nlinarith [sq_nonneg M₁]
    · let θ : ℝ := α / (d : ℝ)
      have hθ : 0 < θ := div_pos hα₀ hd_pos
      let κ_α : ℝ := (2 * C_N) ^ (-1 - θ) * M₁ ^ (-2 * θ)
      have hκ_α : 0 < κ_α := by positivity
      have hode : ∀ s ∈ Icc (T / 2) T, ∀ u ∈ Icc (T / 2) T, s < u →
          κ_α * g u ^ (1 + θ) * (u - s) ≤ g s - g u := fun s hs u hu hsu ↦ by
        by_cases hgu0 : g u = 0
        · rw [hgu0, Real.zero_rpow (by positivity), mul_zero, zero_mul, sub_zero]
          exact hg_nn s
        have hgu : 0 < g u := lt_of_le_of_ne (hg_nn u) (Ne.symm hgu0)
        have hst := hstep (lt_of_lt_of_le (by positivity) hs.1) hsu hgu
        have hΦ : stableLikeScale β α ((2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ))) =
            ((2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ))) ^ α := by
          rcases hreg with hβ₀ | _
          · rw [hβ₀, stableLikeScale_zero_left,
              stableLikeAsymptoticScale_zero_of_pos α (by positivity)]
          · by_cases hβ₀ : β = 0
            · rw [hβ₀, stableLikeScale_zero_left,
                stableLikeAsymptoticScale_zero_of_pos α (by positivity)]
            · have hgt : 2 * C_N * M₁ ^ 2 < g T := by
                by_contra hle; push Not at hle; exact hlow ⟨hle, hβ₀⟩
              have hgu_gt : 2 * C_N * M₁ ^ 2 < g u :=
                hgt.trans_le (hg_anti (by positivity) hu ⟨by linarith, le_rfl⟩ hu.2)
              have hR_le1 : (2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ)) ≤ 1 :=
                Real.rpow_le_one (by positivity) ((div_le_one hgu).mpr hgu_gt.le) (by positivity)
              exact stableLikeScale_of_mem_Ioc β α ⟨by positivity, hR_le1⟩
        rw [hΦ, ← Real.rpow_mul (by positivity)] at hst
        have hexp : 1 / (d : ℝ) * α = θ := by dsimp only [θ]; ring
        rw [hexp, Real.div_rpow (by positivity) hgu.le,
          Real.mul_rpow (by positivity) (sq_nonneg M₁),
          ← Real.rpow_natCast M₁ 2, ← Real.rpow_mul hM₁_pos.le] at hst
        have hcoef : 2 * C_N * ((2 * C_N) ^ θ * M₁ ^ (2 * θ) / g u ^ θ) =
            (κ_α * g u ^ θ)⁻¹ := by
          dsimp only [κ_α]
          have h1 : (2 * C_N) ^ (-1 - θ) = ((2 * C_N) * (2 * C_N) ^ θ)⁻¹ := by
            rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one,
              Real.rpow_neg (by positivity), ← mul_inv]
          have h2 : M₁ ^ (-2 * θ) = (M₁ ^ (2 * θ))⁻¹ := by
            rw [show -2 * θ = -(2 * θ) by ring, Real.rpow_neg hM₁_pos.le]
          rw [h1, h2]
          have ha1 : (2 * C_N) * (2 * C_N) ^ θ ≠ 0 := by positivity
          have ha2 : M₁ ^ (2 * θ) ≠ 0 := by positivity
          have ha3 : g u ^ θ ≠ 0 := by positivity
          field_simp [ha1, ha2, ha3]
        have hst' : (u - s) * g u ≤ (κ_α * g u ^ θ)⁻¹ * (g s - g u) := by
          refine hst.trans_eq ?_
          rw [← hcoef]; push_cast; ring
        have hpos_den : 0 < κ_α * g u ^ θ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hst' hpos_den.le
        rw [mul_inv_cancel_left₀ hpos_den.ne'] at hmul
        refine le_trans ?_ hmul
        rw [Real.rpow_add hgu, Real.rpow_one]; ring_nf; exact le_rfl
      have hdec := discrete_power_decay_le (a := T / 2) (b := T) (by linarith) hκ_α hθ
        (hg_cont (by positivity)) (hg_anti (by positivity)) (fun s _ ↦ hg_nn s) hode
      have heval : (κ_α * θ * (T - T / 2)) ^ (-1 / θ) = C_α * T ^ (-(d : ℝ) / α) * M₁ ^ 2 := by
        have hsub : T - T / 2 = (1 / 2) * T := by ring
        rw [hsub]
        dsimp only [κ_α, C_α, θ]
        have hre : (2 * C_N) ^ (-1 - α / (d : ℝ)) * M₁ ^ (-2 * (α / (d : ℝ))) * (α / (d : ℝ)) *
            ((1 / 2) * T) =
            ((2 * C_N) ^ (-1 - α / (d : ℝ)) * (α / (d : ℝ)) * (1 / 2)) *
              (T * M₁ ^ (-2 * (α / (d : ℝ)))) := by ring
        have hexp1 : -1 / (α / (d : ℝ)) = -(d : ℝ) / α := by
          field_simp [hd_pos.ne', hα₀.ne']
        rw [hre, hexp1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul hM₁_pos.le]
        have hexp2 : -2 * (α / (d : ℝ)) * (-(d : ℝ) / α) = 2 := by
          field_simp [hd_pos.ne', hα₀.ne']
        rw [hexp2, Real.rpow_two]; ring
      rw [heval] at hdec
      exact hdec.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.le _)) (sq_nonneg _))
  by_cases hcase : β = 0 ∨ t ≤ 1
  · have hdec := halpha_decay ht hcase
    have hinv_eq : stableLikeScaleInv β α t ^ (-(d : ℝ)) = t ^ (-(d : ℝ) / α) := by
      have hsc : stableLikeScaleInv β α t = t ^ α⁻¹ := by
        rcases hcase with hβ₀ | ht1
        · by_cases ht1 : t ≤ 1
          · exact stableLikeScaleInv_of_mem_Ioc β α ⟨ht, ht1⟩
          · rw [hβ₀, stableLikeScaleInv_of_one_lt 0 α (not_le.mp ht1),
              stableLikeAsymptoticScaleInv_zero_of_pos α ht]
        · exact stableLikeScaleInv_of_mem_Ioc β α ⟨ht, ht1⟩
      rw [hsc, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [hinv_eq]
    exact hdec.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)) (sq_nonneg _))
  · push Not at hcase
    obtain ⟨hβ₀, ht1⟩ := hcase
    have hhalf_bd : g (1 / 2) ≤ B₀ * M₁ ^ 2 := by
      have h1 := halpha_decay (by norm_num : (0 : ℝ) < 1 / 2) (Or.inr (by norm_num))
      refine h1.trans_eq ?_
      dsimp only [B₀]
      have hpow : (1 / 2 : ℝ) ^ (-(d : ℝ) / α) = 2 ^ ((d : ℝ) / α) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [hpow]
    let θ₂ : ℝ := 2 / (d : ℝ)
    have hθ₂ : 0 < θ₂ := div_pos two_pos hd_pos
    let κ₂ : ℝ := (2 * C_N * r₀ ^ (-2 : ℝ) * (2 * C_N) ^ θ₂)⁻¹ * M₁ ^ (-2 * θ₂)
    have hκ₂ : 0 < κ₂ := by positivity
    have hode2 : ∀ s ∈ Icc (t / 2) t, ∀ u ∈ Icc (t / 2) t, s < u →
        κ₂ * g u ^ (1 + θ₂) * (u - s) ≤ g s - g u := fun s hs u hu hsu ↦ by
      by_cases hgu0 : g u = 0
      · rw [hgu0, Real.zero_rpow (by positivity), mul_zero, zero_mul, sub_zero]
        exact hg_nn s
      have hgu : 0 < g u := lt_of_le_of_ne (hg_nn u) (Ne.symm hgu0)
      have hgu_le : g u ≤ B₀ * M₁ ^ 2 := by
        have h12 : (1 / 2 : ℝ) ≤ u := by linarith [hs.1, hu.1]
        exact (hg_anti (by norm_num : (0 : ℝ) < 1 / 2) (a := 1 / 2) (b := t)
          ⟨le_rfl, by linarith⟩ ⟨h12, hu.2⟩ h12).trans hhalf_bd
      let R : ℝ := (2 * C_N * M₁ ^ 2 / g u) ^ (1 / (d : ℝ))
      have hR_ge : r₀ ≤ R := by
        dsimp only [r₀, R]
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [div_le_div_iff₀ hB₀_pos hgu]
        have := mul_le_mul_of_nonneg_left hgu_le (by positivity : (0 : ℝ) ≤ 2 * C_N)
        linarith
      have hΦ_le : stableLikeScale β α R ≤ r₀ ^ (-2 : ℝ) * R ^ (2 : ℝ) := by
        by_cases hR1 : R ≤ 1
        · rw [stableLikeScale_of_mem_Ioc β α ⟨hr₀_pos.trans_le hR_ge, hR1⟩]
          have h1 : R ^ α ≤ 1 := Real.rpow_le_one (hr₀_pos.trans_le hR_ge).le hR1 hα₀.le
          have h2 : (1 : ℝ) ≤ r₀ ^ (-2 : ℝ) * R ^ (2 : ℝ) := by
            calc (1 : ℝ) = r₀ ^ (-2 : ℝ) * r₀ ^ (2 : ℝ) := by
                  rw [← Real.rpow_add hr₀_pos, neg_add_cancel, Real.rpow_zero]
              _ ≤ r₀ ^ (-2 : ℝ) * R ^ (2 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hr₀_pos.le hR_ge (by norm_num)) (by positivity)
          exact h1.trans h2
        · push Not at hR1
          rw [stableLikeScale_of_one_lt β α hR1,
            stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α (hr₀_pos.trans_le hR_ge)]
          have hr₀_inv : 1 ≤ r₀ ^ (-2 : ℝ) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr₀_pos hr₀_le1 (by norm_num)
          calc R ^ (2 : ℝ) = 1 * R ^ (2 : ℝ) := (one_mul _).symm
            _ ≤ r₀ ^ (-2 : ℝ) * R ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_right hr₀_inv (Real.rpow_nonneg (hr₀_pos.trans_le hR_ge).le _)
      have hst := hstep (lt_of_lt_of_le (by positivity) hs.1) hsu hgu
      have hst2 : (u - s) * g u ≤ 2 * C_N * (r₀ ^ (-2 : ℝ) * R ^ (2 : ℝ)) * (g s - g u) :=
        hst.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΦ_le (by positivity))
          (sub_nonneg.mpr (hg_anti (by positivity) hs hu hsu.le)))
      have hR2 : R ^ (2 : ℝ) = (2 * C_N) ^ θ₂ * M₁ ^ (2 * θ₂) / g u ^ θ₂ := by
        dsimp only [R]
        rw [← Real.rpow_mul (by positivity)]
        have hexp : 1 / (d : ℝ) * 2 = θ₂ := by dsimp only [θ₂]; ring
        rw [hexp, Real.div_rpow (by positivity) hgu.le,
          Real.mul_rpow (by positivity) (sq_nonneg M₁),
          ← Real.rpow_natCast M₁ 2, ← Real.rpow_mul hM₁_pos.le]; push_cast; rfl
      rw [hR2] at hst2
      have hcoef : 2 * C_N * (r₀ ^ (-2 : ℝ) * ((2 * C_N) ^ θ₂ * M₁ ^ (2 * θ₂) / g u ^ θ₂)) =
          (κ₂ * g u ^ θ₂)⁻¹ := by
        dsimp only [κ₂]
        have hM : M₁ ^ (-2 * θ₂) = (M₁ ^ (2 * θ₂))⁻¹ := by
          rw [show -2 * θ₂ = -(2 * θ₂) by ring, Real.rpow_neg hM₁_pos.le]
        rw [hM]
        have ha1 : 2 * C_N * r₀ ^ (-2 : ℝ) * (2 * C_N) ^ θ₂ ≠ 0 := by positivity
        have ha2 : M₁ ^ (2 * θ₂) ≠ 0 := by positivity
        have ha3 : g u ^ θ₂ ≠ 0 := by positivity
        field_simp [ha1, ha2, ha3]
      rw [hcoef] at hst2
      have hpos_den : 0 < κ₂ * g u ^ θ₂ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hst2 hpos_den.le
      rw [mul_inv_cancel_left₀ hpos_den.ne'] at hmul
      refine le_trans ?_ hmul
      rw [Real.rpow_add hgu, Real.rpow_one]; ring_nf; exact le_rfl
    have hdec := discrete_power_decay_le (a := t / 2) (b := t) (by linarith) hκ₂ hθ₂
      (hg_cont (by positivity)) (hg_anti (by positivity)) (fun s _ ↦ hg_nn s) hode2
    have heval : (κ₂ * θ₂ * (t - t / 2)) ^ (-1 / θ₂) =
        C_large * t ^ (-(d : ℝ) / 2) * M₁ ^ 2 := by
      have hsub : t - t / 2 = (1 / 2) * t := by ring
      rw [hsub]
      dsimp only [κ₂, C_large, θ₂]
      have hre : (2 * C_N * r₀ ^ (-2 : ℝ) * (2 * C_N) ^ (2 / (d : ℝ)))⁻¹ *
          M₁ ^ (-2 * (2 / (d : ℝ))) * (2 / (d : ℝ)) * ((1 / 2) * t) =
          ((2 * C_N * r₀ ^ (-2 : ℝ) * (2 * C_N) ^ (2 / (d : ℝ)))⁻¹ * (2 / (d : ℝ)) * (1 / 2)) *
            (t * M₁ ^ (-2 * (2 / (d : ℝ)))) := by ring
      have hexp1 : -1 / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
      rw [hre, hexp1, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow ht.le (by positivity), ← Real.rpow_mul hM₁_pos.le]
      have hexp2 : -2 * (2 / (d : ℝ)) * (-(d : ℝ) / 2) = 2 := by field_simp [hd_pos.ne']
      rw [hexp2, Real.rpow_two]; ring
    have hinv_eq : stableLikeScaleInv β α t ^ (-(d : ℝ)) = t ^ (-(d : ℝ) / 2) := by
      rw [stableLikeScaleInv_of_one_lt β α ht1,
        stableLikeAsymptoticScaleInv_ne_zero_of_pos hβ₀ α ht, ← Real.rpow_mul ht.le]
      congr 1; ring
    rw [heval] at hdec
    rw [hinv_eq]
    exact hdec.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)) (sq_nonneg _))

/-- Uniform whole-space heat kernel on-diagonal upper bound:
$p(t, x, y) \le C_0\,\Phi_{\beta, \alpha}^{-1}(t)^{-d}$ for all $t > 0$ and
$x, y \in \mathbb{R}^d$. -/
theorem exists_heatKernel_le_scaleInv (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C₀ > 0, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by
  have hα₀ := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  obtain ⟨C₂, hC₂, hl12⟩ := exists_l1_to_l2_decay_scaleInv hsys
  let C₀ : ℝ := C₂ * 2 ^ ((d : ℝ) / α)
  have hC₀ : 0 < C₀ := by positivity
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hdiag : ∀ t > 0, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      p t x₀ x₀ ≤ C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)) := fun t ht x₀ ↦ by
    have hstep1 : p t x₀ x₀ ≤ C₂ * stableLikeScaleInv β α (t / 2) ^ (-(d : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont := hsys.killedFamily.continuousOn_space isOpen_univ ht
      rw [hsys.killedFamily.pD_univ, univ_prod_univ, continuousOn_univ] at hcont
      have hcat := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (x₀, x₀))) ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hcat
      let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ δ
      have hB_fin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
      have hV_pos : 0 < volume.real B :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ_pos).ne' hB_fin.ne
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (volume.real B)⁻¹
      have hφ_l1 : Integrable φ volume :=
        (integrableOn_const hB_fin.ne).integrable_indicator Metric.isOpen_ball.measurableSet
      have hφ_l2 : MemLp φ 2 volume := by
        have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
        exact (memLp_indicator_iff_restrict
          Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr (memLp_const _)
      have hφ_norm1 : ∫ x, |φ x| = 1 := by
        have h1 : (fun x ↦ |φ x|) = φ := by
          ext x; dsimp only [φ]
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx, abs_of_pos (inv_pos.mpr hV_pos)]
          · rw [Set.indicator_of_notMem hx, abs_zero]
        rw [h1, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
          smul_eq_mul, mul_inv_cancel₀ hV_pos.ne']
      have hbd := hl12 (t / 2) (half_pos ht) φ hφ_l2 hφ_l1
      rw [hφ_norm1, one_pow, mul_one] at hbd
      have hquad : ∫ z, subMarkovOp Set.univ p (t / 2) φ volume z ^ 2 =
          (volume.real B)⁻¹ * (volume.real B)⁻¹ * ∫ u in B, ∫ v in B, p t u v := by
        have h1 := integral_subMarkovOp_mul_subMarkovOp_eq hp (half_pos ht).le (half_pos ht).le
          (by simpa only [Measure.restrict_univ] using hφ_l2)
        simp only [Measure.restrict_univ, ← sq, add_halves] at h1
        rw [h1]
        have hPtφ : ∀ u, subMarkovOp Set.univ p t φ volume u =
            (volume.real B)⁻¹ * ∫ v in B, p t u v := fun u ↦ by
          rw [subMarkovOp_of_pos Set.univ p ht φ volume u, Measure.restrict_univ]
          have h2 : (fun v ↦ p t u v * φ v) = B.indicator fun v ↦ p t u v * (volume.real B)⁻¹ := by
            ext v; dsimp only [φ]
            by_cases hv : v ∈ B
            · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
            · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
          rw [h2, integral_indicator Metric.isOpen_ball.measurableSet, integral_mul_const,
            mul_comm]
        simp_rw [hPtφ]
        have h3 : (fun u ↦ φ u * ((volume.real B)⁻¹ * ∫ v in B, p t u v)) =
            B.indicator fun u ↦ ((volume.real B)⁻¹ * (volume.real B)⁻¹) * ∫ v in B, p t u v := by
          ext u; dsimp only [φ]
          by_cases hu : u ∈ B
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; ring
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
        rw [h3, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
      have hlow_pt : ∀ u ∈ B, p t x₀ x₀ - ε ≤ (volume.real B)⁻¹ * ∫ v in B, p t u v :=
        fun u hu ↦ by
          have hv_low : ∀ v ∈ B, p t x₀ x₀ - ε ≤ p t u v := fun v hv ↦ by
            have hdist : dist (u, v) (x₀, x₀) < δ :=
              max_lt (by simpa only [B, Metric.mem_ball] using hu)
                (by simpa only [B, Metric.mem_ball] using hv)
            have h1 := hδ hdist
            rw [Real.dist_eq, abs_lt] at h1
            linarith
          have hint_v := setIntegral_mono_on (integrableOn_const hB_fin.ne)
            (hp.integrableOn_set ht u B) Metric.isOpen_ball.measurableSet hv_low
          rw [setIntegral_const, smul_eq_mul] at hint_v
          rw [le_inv_mul_iff₀ hV_pos]; linarith
      have hint_u_int : IntegrableOn (fun u ↦ (volume.real B)⁻¹ * ∫ v in B, p t u v) B volume := by
        have h1 := hp.integrableOn_prod_mul_snd ht
          (integrableOn_univ.mpr hφ_l1)
        have h2 : Integrable (fun u ↦ ∫ v, p t u v * φ v) volume := by
          simpa only [Measure.restrict_univ] using h1.integral_prod_left
        have heq : (fun u ↦ ∫ v, p t u v * φ v) =
            fun u ↦ (volume.real B)⁻¹ * ∫ v in B, p t u v := by
          ext u
          have h3 : (fun v ↦ p t u v * φ v) = B.indicator fun v ↦ p t u v * (volume.real B)⁻¹ := by
            ext v; dsimp only [φ]
            by_cases hv : v ∈ B
            · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
            · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
          rw [h3, integral_indicator Metric.isOpen_ball.measurableSet, integral_mul_const,
            mul_comm]
        rw [heq] at h2
        exact h2.integrableOn
      have hint_u := setIntegral_mono_on (integrableOn_const hB_fin.ne) hint_u_int
        Metric.isOpen_ball.measurableSet hlow_pt
      rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hint_u
      have hlow_final : p t x₀ x₀ - ε ≤
          (volume.real B)⁻¹ * (volume.real B)⁻¹ * ∫ u in B, ∫ v in B, p t u v := by
        have h1 := mul_le_mul_of_nonneg_left hint_u (inv_nonneg.mpr hV_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at h1
        simpa only [mul_assoc] using h1
      rw [hquad] at hbd
      linarith
    have hhalf := stableLikeScaleInv_half_ge β hα₀ hα₂.le ht
    have hpow_le : stableLikeScaleInv β α (t / 2) ^ (-(d : ℝ)) ≤
        2 ^ ((d : ℝ) / α) * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (stableLikeScaleInv_pos β α ht))
        hhalf (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) d))
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (stableLikeScaleInv_nonneg β α t),
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    calc p t x₀ x₀ ≤ C₂ * stableLikeScaleInv β α (t / 2) ^ (-(d : ℝ)) := hstep1
      _ ≤ C₂ * (2 ^ ((d : ℝ) / α) * stableLikeScaleInv β α t ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le hC₂.le
      _ = C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by dsimp only [C₀]; ring
  refine ⟨C₀, hC₀, fun t ht x y ↦ ?_⟩
  have hcs := hp.sq_le_diag_mul_diag (half_pos ht) (half_pos ht) x y
  rw [add_halves, mul_div_cancel₀ _ two_ne_zero] at hcs
  have hx := hdiag t ht x
  have hy := hdiag t ht y
  have hsc_pos := stableLikeScaleInv_pos β α ht
  have hbd_nn : 0 ≤ C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by positivity
  have hsq : p t x y ^ 2 ≤ (C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ))) ^ 2 := by
    rw [sq (C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)))]
    exact hcs.trans (mul_le_mul hx hy (hp.nonneg ht y y) hbd_nn)
  exact le_of_sq_le_sq hsq hbd_nn

/-- Uniform killed Dirichlet heat kernel upper bound inherited from the ambient kernel:
$p_D(t, x, y) \le C_0\,\Phi_{\beta, \alpha}^{-1}(t)^{-d}$ for all open $D$, $t > 0$, and
$x, y \in \mathbb{R}^d$. -/
theorem exists_dirichletHeatKernel_le_scaleInv (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C₀ > 0, ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
      ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        pD D t x y ≤ C₀ * stableLikeScaleInv β α t ^ (-(d : ℝ)) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_heatKernel_le_scaleInv hsys
  exact ⟨C₀, hC₀, fun D hD t ht x y ↦ (hsys.killedFamily.le_ambient hD ht x y).trans (hle t ht x y)⟩

end OnDiagonalUpper

end ProbabilityTheory
