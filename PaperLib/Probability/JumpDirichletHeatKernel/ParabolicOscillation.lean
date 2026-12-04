module

public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceUpper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable-Set Hitting Bounds and Parabolic Oscillation Decay

Establishes the (under standard Lean axioms) measurable-set transition lower bound and Hölder
parabolic oscillation
decay for every Euclidean symmetric pure-jump Hunt heat-kernel system
`IsJumpHuntHeatKernel β α ψ κ p pD`:

1. **Measurable-set transition lower bound** (`exists_ball_measurable_transitionProb_lower`):
   combines the Ikeda–Watanabe Lévy-system inequality (`IsJumpHuntHeatKernel.ikedaWatanabe`) with
   a Cauchy–Schwarz $L^2$ overlap estimate on $B(x_0, r)$ to show that any measurable subset
   $A \subseteq B(x_0, r/2)$ of relative density $\ge 1/2$ is hit with uniform probability
   $\eta_0 > 0$ at time scale $h \asymp r^\alpha$.
2. **Parabolic oscillation decay** (`exists_parabolic_oscillation_decay`): iterates the
   measurable-set hitting bound across nested parabolic cylinders $Q_k$ using the quantitative
   ball survival tail from `exists_ball_survivalProb_ge_unitQuinticBump_sub`, yielding geometric
   oscillation decay $\mathrm{osc}_{Q_k} u \le \theta^k$ for any $[0, 1]$-valued caloric function.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Measurable-Set Transition Lower Bound via Ikeda–Watanabe and Cauchy–Schwarz -/

section MeasurableSetTransition

private lemma radialProfile_eq_rpow_of_le_one (hψ : HasTemperingProfile β ψ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    stableLikeRadialProfile β d α ψ s = s ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ
    exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hs0, hs1⟩
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hs0,
      hψ.eq_one_of_mem_Ioc ⟨hs0, hs1⟩, inv_one, mul_one]

/-- Cauchy–Schwarz $L^2$ overlap lower bound: if $A_1 \subseteq A \subseteq B(x_0, r/2)$ and every
point $w \in A_1$ survives in $B(x_0, r)$ up to time $\sigma / 2$ with probability $\ge 1/2$, then
$\frac{|A_1|^2}{4 |B(x_0, r)|} \le \int_{A_1} \mathrm{transitionProb}(p_D, \sigma, w, A)\,dw$. -/
private lemma integral_transitionProb_ge_sq_div
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D A₁ A : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {r σ : ℝ}
    (hD : IsOpen D) (hr : 0 < r) (hB_sub : Metric.ball x₀ r ⊆ D) (hσ : 0 < σ)
    (hA₁_meas : MeasurableSet A₁) (hA₁_sub_A : A₁ ⊆ A)
    (hA₁_sub_B : A₁ ⊆ Metric.ball x₀ r)
    (hsurv_half : ∀ w ∈ A₁,
      (1 / 2 : ℝ) ≤ ∫ q in Metric.ball x₀ r, pD D (σ / 2) w q) :
    ((1 / 2 : ℝ) * volume.real A₁) ^ 2 / volume.real (Metric.ball x₀ r) ≤
      ∫ w in A₁, transitionProb (pD D) σ w A volume := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hσ2 : 0 < σ / 2 := half_pos hσ
  have hB₁_fin : volume B₁ ≠ ⊤ := measure_ball_lt_top.ne
  have hA₁_fin : volume A₁ ≠ ⊤ :=
    ((measure_mono (μ := volume) hA₁_sub_B).trans_lt measure_ball_lt_top).ne
  have hB₁_vol_pos : 0 < volume.real B₁ := by
    rw [volume_real_ball_eq d x₀ hr]; exact mul_pos (pow_pos hr d) (volume_real_unitBall_pos d)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ ∫ w in A₁, pD D (σ / 2) w q
  have hp_meas : Measurable (fun qw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D (σ / 2) qw.2 qw.1) :=
    hp.measurable.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  have hF_meas : Measurable F :=
    hp_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hF_nn : ∀ q, 0 ≤ F q := fun q ↦
    setIntegral_nonneg hA₁_meas fun w _ ↦ hp.nonneg hσ2 w q
  have hF_le1 : ∀ q, F q ≤ 1 := fun q ↦ by
    have hsym : F q = ∫ w in A₁, pD D (σ / 2) q w := by
      dsimp only [F]
      exact integral_congr_ae (ae_of_all _ fun w ↦ hp.symm hσ2 w q)
    rw [hsym]
    exact hp.transitionProb_le_one hσ2 q A₁
  have hF_int_B₁ : IntegrableOn F B₁ volume :=
    (integrableOn_const hB₁_fin (C := (1 : ℝ))).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (hF_nn q)]; exact hF_le1 q)
  have hFsq_int_B₁ : IntegrableOn (fun q ↦ F q ^ 2) B₁ volume :=
    (integrableOn_const hB₁_fin (C := (1 : ℝ))).mono'
      (hF_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hF_nn q, hF_le1 q])
  -- Step 1: Cauchy–Schwarz on `B₁` via `0 ≤ ∫_{B₁} (F q - m)^2`.
  have hcs : (∫ q in B₁, F q) ^ 2 ≤ volume.real B₁ * ∫ q in B₁, F q ^ 2 := by
    set m : ℝ := (∫ q in B₁, F q) / volume.real B₁
    have hexp : (fun q ↦ (F q - m) ^ 2) = fun q ↦ F q ^ 2 - (2 * m) * F q + m ^ 2 := by
      ext q; ring
    have hnn_int : 0 ≤ ∫ q in B₁, (F q - m) ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun q _ ↦ sq_nonneg _
    have hsub_int : IntegrableOn (fun q ↦ F q ^ 2 - (2 * m) * F q) B₁ volume :=
      hFsq_int_B₁.sub (hF_int_B₁.const_mul (2 * m))
    rw [hexp, integral_add hsub_int (integrableOn_const hB₁_fin),
      integral_sub hFsq_int_B₁ (hF_int_B₁.const_mul (2 * m)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hnn_int
    have hm_mul : volume.real B₁ * m = ∫ q in B₁, F q := by
      dsimp only [m]; field_simp [hB₁_vol_pos.ne']
    have hmul := mul_nonneg hB₁_vol_pos.le hnn_int
    nlinarith [sq_nonneg (volume.real B₁ * m)]
  -- Step 2: Lower bound `∫_{B₁} F` via Tonelli (`lintegral_lintegral_swap`).
  have hswap1 : ∫ q in B₁, F q = ∫ w in A₁, ∫ q in B₁, pD D (σ / 2) w q := by
    have hnn_rhs : 0 ≤ ∫ w in A₁, ∫ q in B₁, pD D (σ / 2) w q :=
      setIntegral_nonneg hA₁_meas fun w _ ↦
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun q _ ↦ hp.nonneg hσ2 w q
    have hinner_meas : Measurable (fun w ↦ ∫ q in B₁, pD D (σ / 2) w q) :=
      (hp.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    have hinner_int : IntegrableOn (fun w ↦ ∫ q in B₁, pD D (σ / 2) w q) A₁ volume :=
      (integrableOn_const hA₁_fin (C := (1 : ℝ))).mono' hinner_meas.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet
            fun q _ ↦ hp.nonneg hσ2 w q)]
          exact hp.transitionProb_le_one hσ2 w B₁)
    rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg Metric.isOpen_ball.measurableSet
        fun q _ ↦ hF_nn q) hnn_rhs,
      ofReal_integral_eq_lintegral_ofReal hF_int_B₁ (ae_of_all _ hF_nn),
      ofReal_integral_eq_lintegral_ofReal hinner_int
        (ae_of_all _ fun w ↦ setIntegral_nonneg Metric.isOpen_ball.measurableSet
          fun q _ ↦ hp.nonneg hσ2 w q)]
    have hL : (∫⁻ q in B₁, ENNReal.ofReal (F q)) =
        ∫⁻ q in B₁, ∫⁻ w in A₁, ENNReal.ofReal (pD D (σ / 2) w q) := by
      refine lintegral_congr fun q ↦ ?_
      have hsym : IntegrableOn (fun w ↦ pD D (σ / 2) w q) A₁ volume :=
        (hp.integrableOn_set hσ2 q A₁).congr (ae_of_all _ fun w ↦ hp.symm hσ2 q w)
      exact ofReal_integral_eq_lintegral_ofReal hsym (ae_of_all _ fun w ↦ hp.nonneg hσ2 w q)
    have hR : (∫⁻ w in A₁, ENNReal.ofReal (∫ q in B₁, pD D (σ / 2) w q)) =
        ∫⁻ w in A₁, ∫⁻ q in B₁, ENNReal.ofReal (pD D (σ / 2) w q) :=
      lintegral_congr fun w ↦
        ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_set hσ2 w B₁)
          (ae_of_all _ fun q ↦ hp.nonneg hσ2 w q)
    rw [hL, hR]
    exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable
  have hF_lower : (1 / 2 : ℝ) * volume.real A₁ ≤ ∫ q in B₁, F q := by
    rw [hswap1]
    have hinner_meas : Measurable (fun w ↦ ∫ q in B₁, pD D (σ / 2) w q) :=
      (hp.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    have hinner_int : IntegrableOn (fun w ↦ ∫ q in B₁, pD D (σ / 2) w q) A₁ volume :=
      (integrableOn_const hA₁_fin (C := (1 : ℝ))).mono' hinner_meas.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet
            fun q _ ↦ hp.nonneg hσ2 w q)]
          exact hp.transitionProb_le_one hσ2 w B₁)
    have hmono := setIntegral_mono_on (integrableOn_const hA₁_fin (C := (1 / 2 : ℝ)))
      hinner_int hA₁_meas hsurv_half
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  -- Step 3: Upper bound `∫_{B₁} F^2 ≤ ∫_{A₁} transitionProb (pD D) σ w A` via Tonelli.
  have htrans_meas : Measurable (fun w ↦ transitionProb (pD D) σ w A volume) := by
    have heq : (fun w ↦ transitionProb (pD D) σ w A volume) =
        fun w ↦ ∫ v in A, pD D σ w v :=
      funext fun w ↦ transitionProb_apply _ _ _ _ _
    rw [heq]
    exact (hp.measurable.comp (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have htrans_int : IntegrableOn (fun w ↦ transitionProb (pD D) σ w A volume) A₁ volume :=
    (integrableOn_const hA₁_fin (C := (1 : ℝ))).mono' htrans_meas.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hp.transitionProb_nonneg hσ w A)]
        exact hp.transitionProb_le_one hσ w A)
  have hFsq_le : ∫ q in B₁, F q ^ 2 ≤ ∫ w in A₁, transitionProb (pD D) σ w A volume := by
    have hnn_rhs : 0 ≤ ∫ w in A₁, transitionProb (pD D) σ w A volume :=
      setIntegral_nonneg hA₁_meas fun w _ ↦ hp.transitionProb_nonneg hσ w A
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs,
      ofReal_integral_eq_lintegral_ofReal hFsq_int_B₁ (ae_of_all _ fun q ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal htrans_int
        (ae_of_all _ fun w ↦ hp.transitionProb_nonneg hσ w A)]
    have hF_lin : ∀ q, ENNReal.ofReal (F q ^ 2) =
        ∫⁻ w in A₁, ∫⁻ v in A₁,
          ENNReal.ofReal (pD D (σ / 2) w q * pD D (σ / 2) q v) := fun q ↦ by
      have hsym_int : IntegrableOn (fun w ↦ pD D (σ / 2) w q) A₁ volume :=
        (hp.integrableOn_set hσ2 q A₁).congr (ae_of_all _ fun w ↦ hp.symm hσ2 q w)
      have hFq1 : ENNReal.ofReal (F q) = ∫⁻ w in A₁, ENNReal.ofReal (pD D (σ / 2) w q) :=
        ofReal_integral_eq_lintegral_ofReal hsym_int (ae_of_all _ fun w ↦ hp.nonneg hσ2 w q)
      have hFq2 : ENNReal.ofReal (F q) = ∫⁻ v in A₁, ENNReal.ofReal (pD D (σ / 2) q v) := by
        rw [hFq1]; exact lintegral_congr fun v ↦ by rw [hp.symm hσ2 v q]
      have hmul_eq : ENNReal.ofReal (F q ^ 2) =
          (∫⁻ w in A₁, ENNReal.ofReal (pD D (σ / 2) w q)) *
            (∫⁻ v in A₁, ENNReal.ofReal (pD D (σ / 2) q v)) := by
        rw [sq, ENNReal.ofReal_mul (hF_nn q)]
        exact congrArg₂ (· * ·) hFq1 hFq2
      have hmeas_w : Measurable (fun w ↦ ENNReal.ofReal (pD D (σ / 2) w q)) :=
        ENNReal.measurable_ofReal.comp (hp.measurable.comp (measurable_const.prodMk
          (measurable_id.prodMk measurable_const)))
      have hmeas_v : Measurable (fun v ↦ ENNReal.ofReal (pD D (σ / 2) q v)) :=
        ENNReal.measurable_ofReal.comp (hp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      rw [hmul_eq, ← lintegral_mul_const _ hmeas_w]
      refine lintegral_congr fun w ↦ ?_
      rw [← lintegral_const_mul _ hmeas_v]
      exact lintegral_congr fun v ↦ (ENNReal.ofReal_mul (hp.nonneg hσ2 w q)).symm
    have hmeas_qw :
        Measurable (fun qw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫⁻ v in A₁, ENNReal.ofReal (pD D (σ / 2) qw.2 qw.1 * pD D (σ / 2) qw.1 v)) :=
      Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
        ((hp.measurable.comp (measurable_const.prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))).mul
         (hp.measurable.comp (measurable_const.prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))
    have hmeas_qv : ∀ w : EuclideanSpace ℝ (Fin d),
        Measurable (fun qv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pD D (σ / 2) w qv.1 * pD D (σ / 2) qv.1 qv.2)) := fun w ↦
      ENNReal.measurable_ofReal.comp
        ((hp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_fst))).mul
         (hp.measurable.comp (measurable_const.prodMk
          (measurable_fst.prodMk measurable_snd))))
    calc ∫⁻ q in B₁, ENNReal.ofReal (F q ^ 2)
        = ∫⁻ q in B₁, ∫⁻ w in A₁, ∫⁻ v in A₁,
            ENNReal.ofReal (pD D (σ / 2) w q * pD D (σ / 2) q v) := lintegral_congr hF_lin
      _ = ∫⁻ w in A₁, ∫⁻ q in B₁, ∫⁻ v in A₁,
            ENNReal.ofReal (pD D (σ / 2) w q * pD D (σ / 2) q v) :=
          lintegral_lintegral_swap hmeas_qw.aemeasurable
      _ = ∫⁻ w in A₁, ∫⁻ v in A₁, ∫⁻ q in B₁,
            ENNReal.ofReal (pD D (σ / 2) w q * pD D (σ / 2) q v) :=
          lintegral_congr fun w ↦ lintegral_lintegral_swap (hmeas_qv w).aemeasurable
      _ ≤ ∫⁻ w in A₁, ∫⁻ v in A₁, ENNReal.ofReal (pD D σ w v) := by
          refine lintegral_mono fun w ↦ lintegral_mono fun v ↦ ?_
          have hck : pD D σ w v = ∫ q in D, pD D (σ / 2) w q * pD D (σ / 2) q v := by
            simpa [add_halves] using hp.chapmanKolmogorov hσ2 hσ2 w v
          rw [hck, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_mul hσ2 hσ2 w v)
            (ae_of_all _ fun q ↦ mul_nonneg (hp.nonneg hσ2 w q) (hp.nonneg hσ2 q v))]
          exact lintegral_mono_set hB_sub
      _ ≤ ∫⁻ w in A₁, ∫⁻ v in A, ENNReal.ofReal (pD D σ w v) :=
          lintegral_mono fun w ↦ lintegral_mono_set hA₁_sub_A
      _ = ∫⁻ w in A₁, ENNReal.ofReal (transitionProb (pD D) σ w A volume) :=
          lintegral_congr fun w ↦
            (ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_set hσ w A)
              (ae_of_all _ fun v ↦ hp.nonneg hσ w v)).symm
  -- Combine Steps 1–3.
  have hsq : ((1 / 2 : ℝ) * volume.real A₁) ^ 2 ≤
      volume.real B₁ * ∫ w in A₁, transitionProb (pD D) σ w A volume :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) measureReal_nonneg) hF_lower 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hFsq_le hB₁_vol_pos.le))
  exact (div_le_iff₀ hB₁_vol_pos).mpr (by linarith)

/-- **Measurable-set transition probability lower bound**: there exist $c_1 > 0$ and
$\eta_0 \in (0, 1]$ depending only on the jump kernel such that whenever $B(x_0, r) \subseteq D$
($0 < r \le 1$), $h \in [c_1 r^\alpha, 2 c_1 r^\alpha]$, $z \in B(x_0, r/4)$, and
$A \subseteq B(x_0, r/2)$ is measurable with $|A| \ge \frac{1}{2}|B(x_0, r/2)|$, we have
$\eta_0 \le \mathrm{transitionProb}(p_D, h, z, A)$. -/
theorem exists_ball_measurable_transitionProb_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c₁ > 0, ∃ η₀ ∈ Ioc (0 : ℝ) 1,
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ},
          0 < r → r ≤ 1 → Metric.ball x₀ r ⊆ D →
          ∀ {h : ℝ}, h ∈ Icc (c₁ * r ^ α) (2 * c₁ * r ^ α) →
            ∀ z ∈ Metric.ball x₀ (r / 4),
              ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A →
                A ⊆ Metric.ball x₀ (r / 2) →
                (1 / 2 : ℝ) * volume.real (Metric.ball x₀ (r / 2)) ≤ volume.real A →
                  η₀ ≤ transitionProb (pD D) h z A volume := by
  have hd1 : 1 ≤ d := hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨c_s, hc_s_pos, hsurv⟩ := exists_uniform_ball_survival_lower hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  set c₁ : ℝ := (c_s / 2) * (1 / 16 : ℝ) ^ α
  have hc₁_pos : 0 < c₁ := by positivity
  set η_raw : ℝ := c₁ * (1 / 2 : ℝ) * L₃⁻¹ * (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d * ω_d
  have hη_raw_pos : 0 < η_raw := by have hL₃ := hκ.L₃_pos; positivity
  set η₀ : ℝ := min 1 η_raw
  refine ⟨c₁, hc₁_pos, η₀, ⟨lt_min zero_lt_one hη_raw_pos, min_le_left _ _⟩,
    fun {D} hD x₀ {r} hr hr1 hB_sub {h} hh z hz {A} hA_meas hA_sub hA_vol ↦ ?_⟩
  have hL₃_pos : 0 < L₃ := hκ.L₃_pos
  have hh_pos : 0 < h := lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr α)) hh.1
  set ρ : ℝ := r / 16
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by dsimp only [ρ]; linarith
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball z ρ
  let A₁ : Set (EuclideanSpace ℝ (Fin d)) := A \ Metric.ball z (2 * ρ)
  have hU_sub : U ⊆ D := fun q hq ↦ hB_sub <| by
    rw [Metric.mem_ball] at hq hz ⊢
    exact (dist_triangle q z x₀).trans_lt (by dsimp only [ρ] at hq; linarith)
  have hA₁_meas : MeasurableSet A₁ := hA_meas.diff Metric.isOpen_ball.measurableSet
  have hA₁_sub_A : A₁ ⊆ A := fun _ hw ↦ hw.1
  have hA_sub_D : A ⊆ D := (hA_sub.trans (Metric.ball_subset_ball (by linarith))).trans hB_sub
  have hA₁_sub_B : A₁ ⊆ Metric.ball x₀ r :=
    hA₁_sub_A.trans (hA_sub.trans (Metric.ball_subset_ball (by linarith)))
  have hA₁_fin : volume A₁ ≠ ⊤ :=
    ((measure_mono (μ := volume) hA₁_sub_B).trans_lt measure_ball_lt_top).ne
  have hdisj : Disjoint U A₁ := Set.disjoint_left.mpr fun q hqU hqA₁ ↦ by
    rw [Metric.mem_ball] at hqU
    exact hqA₁.2 (Metric.mem_ball.mpr (hqU.trans (by linarith)))
  -- Lower bound `volume.real A₁ ≥ (1 / 4) * volume.real (Metric.ball x₀ (r / 2))`.
  have hA₁_vol : (1 / 4 : ℝ) * volume.real (Metric.ball x₀ (r / 2)) ≤ volume.real A₁ := by
    have hcov : A ⊆ A₁ ∪ Metric.ball z (2 * ρ) := fun q hq ↦ by
      by_cases hq2 : q ∈ Metric.ball z (2 * ρ)
      · exact Or.inr hq2
      · exact Or.inl ⟨hq, hq2⟩
    have hsub_add : volume.real A ≤ volume.real A₁ + volume.real (Metric.ball z (2 * ρ)) := by
      have h1 := measure_mono (μ := volume) hcov
      have h2 := h1.trans (measure_union_le A₁ (Metric.ball z (2 * ρ)))
      have h3 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hA₁_fin, measure_ball_lt_top.ne⟩) h2
      rwa [ENNReal.toReal_add hA₁_fin measure_ball_lt_top.ne] at h3
    have hball_cmp : volume.real (Metric.ball z (2 * ρ)) ≤
        (1 / 4 : ℝ) * volume.real (Metric.ball x₀ (r / 2)) := by
      rw [volume_real_ball_eq d z (by positivity), volume_real_ball_eq d x₀ (half_pos hr)]
      have hpow4 : (1 / 4 : ℝ) ^ d ≤ 1 / 4 := by
        calc (1 / 4 : ℝ) ^ d ≤ (1 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
          _ = 1 / 4 := pow_one _
      have h2ρ : (2 * ρ) ^ d = (1 / 4 : ℝ) ^ d * (r / 2) ^ d := by
        rw [← mul_pow]; congr 1; dsimp only [ρ]; ring
      rw [h2ρ]
      nlinarith [mul_nonneg (pow_nonneg (half_pos hr).le d) hω_pos.le]
    linarith
  -- Jump kernel bounds on `U × A₁`.
  set j_lo : ℝ := L₃⁻¹ * r ^ (-(d : ℝ) - α)
  set j_hi : ℝ := L₃ * ρ ^ (-(d : ℝ) - α)
  have hj_lo_pos : 0 < j_lo := mul_pos (inv_pos.mpr hL₃_pos) (Real.rpow_pos_of_pos hr _)
  have hJ_bds : ∀ z' ∈ U, ∀ w ∈ A₁,
      j_lo ≤ stableLikeJumpKernel β α ψ κ z' w ∧
      stableLikeJumpKernel β α ψ κ z' w ≤ j_hi := by
    intro z' hz' w hw
    have hw_half : w ∈ Metric.ball x₀ (r / 2) := hA_sub hw.1
    rw [Metric.mem_ball, dist_eq_norm] at hz' hz hw_half
    have hzw_ge : ρ ≤ ‖z' - w‖ := by
      have hw_out : 2 * ρ ≤ ‖w - z‖ := by
        have hnot := hw.2; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot; exact hnot
      have htri := norm_sub_le_norm_sub_add_norm_sub w z' z
      rw [norm_sub_rev w z'] at htri; linarith
    have hzw_le : ‖z' - w‖ ≤ r := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x₀
      have h2 := norm_sub_le_norm_sub_add_norm_sub z' x₀ w
      rw [norm_sub_rev x₀ w] at h2
      dsimp only [ρ] at hz'; linarith
    have hzw_pos : 0 < ‖z' - w‖ := lt_of_lt_of_le hρ_pos hzw_ge
    have hrad : stableLikeRadialProfile β d α ψ ‖z' - w‖ =
        ‖z' - w‖ ^ (-(d : ℝ) - α) :=
      radialProfile_eq_rpow_of_le_one hψ hzw_pos (hzw_le.trans hr1)
    obtain ⟨h1, h2⟩ := stableLikeJumpKernel_bounds hψ hκ z' w
    rw [hrad] at h1 h2
    have hexp : -(d : ℝ) - α ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact ⟨(mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hzw_pos hzw_le hexp) (inv_nonneg.mpr hL₃_pos.le)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ_pos hzw_ge hexp) hL₃_pos.le)⟩
  -- Apply `hsys.ikedaWatanabe` to `(D, U, A₁, A)`.
  have hIW := hsys.ikedaWatanabe hD Metric.isOpen_ball hU_sub hA₁_meas hA_meas hA₁_sub_A
    hA_sub_D hdisj h hh_pos z (Metric.mem_ball_self hρ_pos)
  have hpU := hsys.killedFamily.isSymmetricSubMarkovDensity (D := U) Metric.isOpen_ball
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hψ
    hsys.admissible.hasEllipticHolderJumpCoeff
  -- Lower bound on inner `w`-integral for every `s' ∈ Ioo 0 h` and `z' ∈ U`.
  set c_ov : ℝ := (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d * ω_d * r ^ d
  have hc_ov_pos : 0 < c_ov := by positivity
  have hinner_ov : ∀ s' ∈ Ioo (0 : ℝ) h,
      c_ov ≤ ∫ w in A₁, transitionProb (pD D) (h - s') w A volume := fun s' hs' ↦ by
    have hσ_pos : 0 < h - s' := sub_pos.mpr hs'.2
    have hsurv_half : ∀ w ∈ A₁,
        (1 / 2 : ℝ) ≤ ∫ q in Metric.ball x₀ r, pD D ((h - s') / 2) w q := fun w hw ↦ by
      have hw_half : w ∈ Metric.ball x₀ (r / 2) := hA_sub hw.1
      have hbw_sub : Metric.ball w (r / 2) ⊆ Metric.ball x₀ r := fun q hq ↦ by
        rw [Metric.mem_ball] at hq hw_half ⊢
        exact (dist_triangle q w x₀).trans_lt (by linarith)
      have htime_le : (h - s') / 2 ≤ c_s * (min (r / 2) 1) ^ α := by
        rw [min_eq_left (by linarith : r / 2 ≤ 1)]
        have h1 : (h - s') / 2 ≤ h := by linarith [hs'.1]
        have h2 : 2 * c₁ * r ^ α = c_s * (r / 16) ^ α := by
          dsimp only [c₁]
          rw [show 2 * (c_s / 2 * (1 / 16 : ℝ) ^ α) * r ^ α =
              c_s * ((1 / 16 : ℝ) ^ α * r ^ α) by ring,
            ← Real.mul_rpow (by norm_num) hr.le, show (1 / 16 : ℝ) * r = r / 16 by ring]
        have h3 : (r / 16) ^ α ≤ (r / 2) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
        exact h1.trans (hh.2.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 hc_s_pos.le)))
      have hs1 := hsurv w (half_pos hr) ⟨half_pos hσ_pos, htime_le⟩ w
        (Metric.mem_ball_self (by positivity))
      rw [survivalProb_eq_transitionProb] at hs1
      exact hs1.trans ((hsys.killedFamily.isKilledSubMarkovFamily.transitionProb_mono_domain
        (Set.mem_ofPred.mpr Metric.isOpen_ball) (Set.mem_ofPred.mpr hD)
        (hbw_sub.trans hB_sub) (half_pos hσ_pos) w (Metric.ball w (r / 2))).trans
        (hpD.transitionProb_mono_set (half_pos hσ_pos) w hbw_sub))
    have hov := integral_transitionProb_ge_sq_div hsys hD hr hB_sub hσ_pos
      hA₁_meas hA₁_sub_A hA₁_sub_B hsurv_half
    have hratio :
        c_ov ≤ ((1 / 2 : ℝ) * volume.real A₁) ^ 2 / volume.real (Metric.ball x₀ r) := by
      have hBvol_pos : 0 < volume.real (Metric.ball x₀ r) := by
        rw [volume_real_ball_eq d x₀ hr]; exact mul_pos (pow_pos hr d) hω_pos
      rw [le_div_iff₀ hBvol_pos]
      have hA1_sq : ((1 / 8 : ℝ) * volume.real (Metric.ball x₀ (r / 2))) ^ 2 ≤
          ((1 / 2 : ℝ) * volume.real A₁) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) measureReal_nonneg) (by linarith) 2
      refine le_trans ?_ hA1_sq
      rw [volume_real_ball_eq d x₀ hr, volume_real_ball_eq d x₀ (half_pos hr)]
      have hdiv2 : (r / 2) ^ d = (1 / 2 : ℝ) ^ d * r ^ d := by
        rw [← mul_pow]; congr 1; ring
      rw [hdiv2]
      have h14 : ((1 / 2 : ℝ) ^ d) ^ 2 = (1 / 4 : ℝ) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact le_of_eq <| by
        calc c_ov * (r ^ d * ω_d)
            = (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ d) ^ 2 * r ^ d * r ^ d * ω_d * ω_d := by
              rw [h14]; dsimp only [c_ov]; ring
          _ = ((1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ d * r ^ d * ω_d)) ^ 2 := by ring
    exact hratio.trans hov
  -- Assemble the three nested `setIntegral_mono_on` bounds directly into `hIW`.
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s' z' ↦
    ∫ w in A₁, stableLikeJumpKernel β α ψ κ z' w * transitionProb (pD D) (h - s') w A volume
  let Fh : ℝ → ℝ := fun s' ↦ ∫ z' in U, pD U s' z z' * g s' z'
  have htrans_sm : StronglyMeasurable (fun sw : ℝ × EuclideanSpace ℝ (Fin d) ↦
      transitionProb (pD D) (h - sw.1) sw.2 A volume) := by
    have hcore : StronglyMeasurable (fun q :
        (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        pD D (h - q.1.1) q.1.2 q.2) :=
      (hpD.measurable.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    simpa only [transitionProb_apply] using hcore.integral_prod_right' (ν := volume.restrict A)
  have hg_sm : StronglyMeasurable (fun sz : ℝ × EuclideanSpace ℝ (Fin d) ↦ g sz.1 sz.2) := by
    have hcore : StronglyMeasurable (fun q :
        (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ q.1.2 q.2 *
          transitionProb (pD D) (h - q.1.1) q.2 A volume) :=
      (hJ_meas.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable.mul
        (htrans_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hcore.integral_prod_right' (ν := volume.restrict A₁)
  have hFh_sm : StronglyMeasurable Fh :=
    ((hpU.measurable.comp (measurable_fst.prodMk
      ((measurable_const (a := z)).prodMk measurable_snd))).stronglyMeasurable.mul
      hg_sm).integral_prod_right' (ν := volume.restrict U)
  have hg_bds : ∀ s' ∈ Ioo (0 : ℝ) h, ∀ z' ∈ U,
      j_lo * c_ov ≤ g s' z' ∧ g s' z' ≤ j_hi * volume.real A₁ := fun s' hs' z' hz' ↦ by
    have hts : 0 < h - s' := sub_pos.mpr hs'.2
    have htp_m : AEStronglyMeasurable (fun w ↦ transitionProb (pD D) (h - s') w A volume)
        (volume.restrict A₁) :=
      (htrans_sm.comp_measurable ((measurable_const (a := s')).prodMk
        measurable_id)).aestronglyMeasurable
    have htp_int : IntegrableOn (fun w ↦ transitionProb (pD D) (h - s') w A volume) A₁ volume :=
      (integrableOn_const hA₁_fin (C := (1 : ℝ))).mono' htp_m (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hpD.transitionProb_nonneg hts w A)]
        exact hpD.transitionProb_le_one hts w A)
    have hw_sm : AEStronglyMeasurable (fun w ↦ stableLikeJumpKernel β α ψ κ z' w *
        transitionProb (pD D) (h - s') w A volume) (volume.restrict A₁) :=
      ((hJ_meas.comp ((measurable_const (a := z')).prodMk measurable_id)).stronglyMeasurable.mul
        (htrans_sm.comp_measurable ((measurable_const (a := s')).prodMk
          measurable_id))).aestronglyMeasurable
    have hw_int : IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψ κ z' w *
        transitionProb (pD D) (h - s') w A volume) A₁ volume := by
      refine (integrableOn_const hA₁_fin (C := j_hi)).mono' hw_sm ?_
      filter_upwards [ae_restrict_mem hA₁_meas] with w hw
      have hJnn : 0 ≤ stableLikeJumpKernel β α ψ κ z' w :=
        hj_lo_pos.le.trans (hJ_bds z' hz' w hw).1
      rw [Real.norm_of_nonneg (mul_nonneg hJnn (hpD.transitionProb_nonneg hts w A))]
      exact (mul_le_of_le_one_right hJnn (hpD.transitionProb_le_one hts w A)).trans
        (hJ_bds z' hz' w hw).2
    refine ⟨?_, ?_⟩
    · have h1 := setIntegral_mono_on (htp_int.const_mul j_lo) hw_int hA₁_meas fun w hw ↦
        mul_le_mul_of_nonneg_right (hJ_bds z' hz' w hw).1 (hpD.transitionProb_nonneg hts w A)
      rw [integral_const_mul] at h1
      exact (mul_le_mul_of_nonneg_left (hinner_ov s' hs') hj_lo_pos.le).trans h1
    · have h2 := setIntegral_mono_on hw_int (integrableOn_const hA₁_fin (C := j_hi))
        hA₁_meas fun w hw ↦
        (mul_le_of_le_one_right (hj_lo_pos.le.trans (hJ_bds z' hz' w hw).1)
          (hpD.transitionProb_le_one hts w A)).trans (hJ_bds z' hz' w hw).2
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
      exact h2
  have hFh_bds : ∀ s' ∈ Ioo (0 : ℝ) h,
      (1 / 2 : ℝ) * (j_lo * c_ov) ≤ Fh s' ∧ Fh s' ≤ j_hi * volume.real A₁ :=
    fun s' hs' ↦ by
    have hs'_pos : 0 < s' := hs'.1
    have hU_surv : (1 / 2 : ℝ) ≤ survivalProb (pD U) U s' z volume := by
      have ht_le : s' ≤ c_s * (min ρ 1) ^ α := by
        rw [min_eq_left hρ_le1]
        have h2c : 2 * c₁ * r ^ α = c_s * ρ ^ α := by
          dsimp only [c₁, ρ]
          rw [show 2 * (c_s / 2 * (1 / 16 : ℝ) ^ α) * r ^ α =
              c_s * ((1 / 16 : ℝ) ^ α * r ^ α) by ring,
            ← Real.mul_rpow (by norm_num) hr.le, show (1 / 16 : ℝ) * r = r / 16 by ring]
        exact hs'.2.le.trans (hh.2.trans h2c.le)
      exact hsurv z hρ_pos ⟨hs'_pos, ht_le⟩ z (Metric.mem_ball_self (half_pos hρ_pos))
    have hz_sm : AEStronglyMeasurable (fun z' ↦ pD U s' z z' * g s' z') (volume.restrict U) :=
      ((hpU.measurable.comp ((measurable_const (a := s')).prodMk
        ((measurable_const (a := z)).prodMk measurable_id))).stronglyMeasurable.mul
        (hg_sm.comp_measurable ((measurable_const (a := s')).prodMk
          measurable_id))).aestronglyMeasurable
    have hz_int : IntegrableOn (fun z' ↦ pD U s' z z' * g s' z') U volume := by
      refine ((hpU.integrableOn hs'_pos z).mul_const (j_hi * volume.real A₁)).mono' hz_sm ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z' hz'
      have hgb := hg_bds s' hs' z' hz'
      rw [Real.norm_of_nonneg (mul_nonneg (hpU.nonneg hs'_pos z z')
        ((mul_pos hj_lo_pos hc_ov_pos).le.trans hgb.1))]
      exact mul_le_mul_of_nonneg_left hgb.2 (hpU.nonneg hs'_pos z z')
    refine ⟨?_, ?_⟩
    · have h1 := setIntegral_mono_on ((hpU.integrableOn hs'_pos z).mul_const (j_lo * c_ov))
        hz_int Metric.isOpen_ball.measurableSet fun z' hz' ↦
        mul_le_mul_of_nonneg_left (hg_bds s' hs' z' hz').1 (hpU.nonneg hs'_pos z z')
      rw [integral_mul_const] at h1
      exact (mul_le_mul_of_nonneg_right hU_surv (mul_pos hj_lo_pos hc_ov_pos).le).trans h1
    · have h2 := setIntegral_mono_on hz_int
        ((hpU.integrableOn hs'_pos z).mul_const (j_hi * volume.real A₁))
        Metric.isOpen_ball.measurableSet fun z' hz' ↦
        mul_le_mul_of_nonneg_left (hg_bds s' hs' z' hz').2 (hpU.nonneg hs'_pos z z')
      rw [integral_mul_const] at h2
      have hjhi_nn : 0 ≤ j_hi * volume.real A₁ :=
        mul_nonneg (mul_nonneg hL₃_pos.le (Real.rpow_pos_of_pos hρ_pos _).le) measureReal_nonneg
      exact h2.trans (mul_le_of_le_one_left hjhi_nn (hpU.survivalProb_le_one hs'_pos z))
  have hFh_int : IntegrableOn Fh (Ioo 0 h) volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := j_hi * volume.real A₁)).mono'
      hFh_sm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s' hs'
    have hfb := hFh_bds s' hs'
    rw [Real.norm_of_nonneg ((mul_pos (by norm_num) (mul_pos hj_lo_pos hc_ov_pos)).le.trans hfb.1)]
    exact hfb.2
  have houter := setIntegral_mono_on
    (integrableOn_const measure_Ioo_lt_top.ne (C := (1 / 2 : ℝ) * (j_lo * c_ov)))
    hFh_int measurableSet_Ioo fun s' hs' ↦ (hFh_bds s' hs').1
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hh_pos.le, sub_zero, smul_eq_mul] at houter
  have hcancel : r ^ α * (r ^ (-(d : ℝ) - α) * r ^ d) = 1 := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, ← Real.rpow_add hr]
    convert Real.rpow_zero r using 2; ring
  have hfinal : η_raw ≤ h * ((1 / 2 : ℝ) * (j_lo * c_ov)) := by
    have h1 : (c₁ * r ^ α) * ((1 / 2 : ℝ) * (j_lo * c_ov)) ≤
        h * ((1 / 2 : ℝ) * (j_lo * c_ov)) :=
      mul_le_mul_of_nonneg_right hh.1 (by positivity)
    refine le_trans (le_of_eq ?_) h1
    dsimp only [η_raw, j_lo, c_ov]
    calc c₁ * (1 / 2 : ℝ) * L₃⁻¹ * (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d * ω_d
        = (c₁ * (1 / 2 : ℝ) * L₃⁻¹ * (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d * ω_d) *
            (r ^ α * (r ^ (-(d : ℝ) - α) * r ^ d)) := by rw [hcancel, mul_one]
      _ = c₁ * r ^ α * ((1 / 2 : ℝ) * (L₃⁻¹ * r ^ (-(d : ℝ) - α) *
            ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d * ω_d * r ^ d))) := by ring
  exact (min_le_right _ _).trans (hfinal.trans (houter.trans hIW))

end MeasurableSetTransition

/-! ### 2. Parabolic Oscillation Decay for Caloric Functions -/

section ParabolicOscillationDecay

/-- Elementary pointwise simple-function domination on a nested sequence of balls
$B_k \subseteq B_{k-1} \subseteq \cdots \subseteq B_0 \subseteq B$. -/
private lemma integral_nested_balls_le
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : IntegrableOn g B volume)
    (hg_nn : ∀ w, 0 ≤ g w) {k : ℕ}
    {Ball : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hBall_meas : ∀ i, MeasurableSet (Ball i))
    (hBall_anti : ∀ i, Ball (i + 1) ⊆ Ball i)
    (hBall_sub : Ball 0 ⊆ B)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ball k)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {ω : ℕ → ℝ} (hω_nn : ∀ i, 0 ≤ ω i)
    (hφ_A : ∀ w ∈ A, φ w ≤ -(ω k / 2))
    (hφ_Bk : ∀ w ∈ Ball k, φ w ≤ 0)
    (hφ_Bi : ∀ i ≤ k, ∀ w ∈ Ball i, φ w ≤ ω i)
    (hφ_B : ∀ w ∈ B, φ w ≤ 1)
    (hφ_lo : ∃ M_lo : ℝ, ∀ w ∈ B, M_lo ≤ φ w) :
    ∫ w in B, g w * φ w ≤
      -(ω k / 2) * (∫ w in A, g w) +
        (∑ j ∈ Finset.Icc 1 k, ω (k - j) * ∫ w in B \ Ball (k - j + 1), g w) +
        ∫ w in B \ Ball 0, g w := by
  have hBall_mono : ∀ {a b : ℕ}, a ≤ b → Ball b ⊆ Ball a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | step _ ih => exact (hBall_anti _).trans ih
  let ind1 : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun E ↦ E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    -(ω k / 2) * ind1 A w +
      (∑ j ∈ Finset.Icc 1 k, ω (k - j) * ind1 (B \ Ball (k - j + 1)) w) +
      ind1 (B \ Ball 0) w
  have hgφ_int : IntegrableOn (fun w ↦ g w * φ w) B volume := by
    obtain ⟨M_lo, hM_lo⟩ := hφ_lo
    set M_bd : ℝ := max 1 |M_lo|
    refine (hg_int.const_mul M_bd).mono' (hg_int.1.mul hφ_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hB] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn w), mul_comm M_bd]
    refine mul_le_mul_of_nonneg_left ?_ (hg_nn w)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le M_lo, hM_lo w hw, le_max_right (1 : ℝ) |M_lo|],
      (hφ_B w hw).trans (le_max_left 1 |M_lo|)⟩
  have hind_int : ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
      IntegrableOn (fun w ↦ g w * ind1 E w) B volume := fun {E} hE ↦
    hg_int.mono' (hg_int.1.mul (measurable_const.indicator hE).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        dsimp only [ind1]
        by_cases hw : w ∈ E
        · simp [Set.indicator_of_mem hw, Real.norm_of_nonneg (hg_nn w)]
        · simp [Set.indicator_of_notMem hw, hg_nn w])
  have hind_eval : ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E → E ⊆ B →
      ∫ w in B, g w * ind1 E w = ∫ w in E, g w := fun {E} hE hEB ↦ by
    have heq : (fun w ↦ g w * ind1 E w) = E.indicator g := by
      ext w; dsimp only [ind1]; by_cases hw : w ∈ E <;> simp [hw]
    rw [heq, setIntegral_indicator hE, inter_eq_right.mpr hEB]
  have hS_int : IntegrableOn (fun w ↦ g w * S w) B volume := by
    have heq : (fun w ↦ g w * S w) = fun w ↦
        (-(ω k / 2)) * (g w * ind1 A w) +
          (∑ j ∈ Finset.Icc 1 k, ω (k - j) * (g w * ind1 (B \ Ball (k - j + 1)) w)) +
          g w * ind1 (B \ Ball 0) w := by
      ext w; dsimp only [S]; rw [mul_add, mul_add, Finset.mul_sum]
      congr 1; congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (((hind_int hA_meas).const_mul _).add ?_).add
      (hind_int (hB.diff (hBall_meas 0)))
    exact integrable_finsetSum _ fun j _ ↦
      (hind_int (hB.diff (hBall_meas (k - j + 1)))).const_mul _
  have hpt : ∀ w ∈ B, g w * φ w ≤ g w * S w := fun w hw ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hg_nn w)
    have hsum_nn : ∀ j ∈ Finset.Icc 1 k,
        0 ≤ ω (k - j) * ind1 (B \ Ball (k - j + 1)) w := fun j _ ↦
      mul_nonneg (hω_nn (k - j)) (by
        dsimp only [ind1]; by_cases h : w ∈ B \ Ball (k - j + 1) <;> simp [h])
    have htail_nn : 0 ≤ ind1 (B \ Ball 0) w := by
      dsimp only [ind1]; by_cases h : w ∈ B \ Ball 0 <;> simp [h]
    by_cases hwA : w ∈ A
    · have hwBk : w ∈ Ball k := hA_sub hwA
      have hwB0 : w ∈ Ball 0 := hBall_mono (Nat.zero_le k) hwBk
      have hsum0 :
          ∑ j ∈ Finset.Icc 1 k, ω (k - j) * ind1 (B \ Ball (k - j + 1)) w = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hw_in : w ∈ Ball (k - j + 1) := hBall_mono (by omega) hwBk
        dsimp only [ind1]; simp [hw_in]
      have hnotB0 : w ∉ B \ Ball 0 := fun hm ↦ hm.2 hwB0
      dsimp only [S, ind1]
      rw [Set.indicator_of_mem hwA, Pi.one_apply, mul_one, hsum0,
        Set.indicator_of_notMem hnotB0, add_zero, add_zero]
      exact hφ_A w hwA
    · have hindA0 : -(ω k / 2) * ind1 A w = 0 := by
        dsimp only [ind1]; rw [Set.indicator_of_notMem hwA, mul_zero]
      by_cases hwBk : w ∈ Ball k
      · dsimp only [S]
        rw [hindA0, zero_add]
        exact (hφ_Bk w hwBk).trans (add_nonneg (Finset.sum_nonneg hsum_nn) htail_nn)
      · by_cases hwB0 : w ∈ Ball 0
        · -- Find the largest index `i₀ < k` such that `w ∈ Ball i₀`.
          have hex : ∃ i, i < k ∧ w ∈ Ball i ∧ w ∉ Ball (i + 1) := by
            by_contra hnone
            push Not at hnone
            have hall : ∀ i ≤ k, w ∈ Ball i := fun i ↦ by
              induction i with
              | zero => intro _; exact hwB0
              | succ m ihm =>
                  intro hm
                  have hm_lt : m < k := Nat.lt_of_succ_le hm
                  exact hnone m hm_lt (ihm (Nat.le_of_lt hm_lt))
            exact hwBk (hall k le_rfl)
          obtain ⟨i₀, hi₀_lt, hwi₀, hwi₀_not⟩ := hex
          let j₀ : ℕ := k - i₀
          have hj₀_mem : j₀ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hk_sub : k - j₀ = i₀ := by dsimp only [j₀]; omega
          have hmem_sdiff : w ∈ B \ Ball (i₀ + 1) := ⟨hw, hwi₀_not⟩
          have hterm : ω i₀ ≤ ∑ j ∈ Finset.Icc 1 k,
              ω (k - j) * ind1 (B \ Ball (k - j + 1)) w := by
            have hle := Finset.single_le_sum hsum_nn hj₀_mem
            dsimp only [ind1] at hle ⊢
            rw [hk_sub, Set.indicator_of_mem hmem_sdiff, Pi.one_apply, mul_one] at hle
            exact hle
          dsimp only [S]
          rw [hindA0, zero_add]
          exact (hφ_Bi i₀ hi₀_lt.le w hwi₀).trans (le_add_of_le_of_nonneg hterm htail_nn)
        · have hmem0 : w ∈ B \ Ball 0 := ⟨hw, hwB0⟩
          dsimp only [S]
          rw [hindA0, zero_add]
          have hind0 : ind1 (B \ Ball 0) w = 1 := by
            dsimp only [ind1]; rw [Set.indicator_of_mem hmem0, Pi.one_apply]
          rw [hind0]
          exact (hφ_B w hw).trans (le_add_of_nonneg_left (Finset.sum_nonneg hsum_nn))
  have hmono := setIntegral_mono_on hgφ_int hS_int hB hpt
  have hS_eval : ∫ w in B, g w * S w =
      -(ω k / 2) * (∫ w in A, g w) +
        (∑ j ∈ Finset.Icc 1 k, ω (k - j) * ∫ w in B \ Ball (k - j + 1), g w) +
        ∫ w in B \ Ball 0, g w := by
    have heq : (fun w ↦ g w * S w) = fun w ↦
        (-(ω k / 2)) * (g w * ind1 A w) +
          (∑ j ∈ Finset.Icc 1 k, ω (k - j) * (g w * ind1 (B \ Ball (k - j + 1)) w)) +
          g w * ind1 (B \ Ball 0) w := by
      ext w; dsimp only [S]; rw [mul_add, mul_add, Finset.mul_sum]
      congr 1; congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h1_int : IntegrableOn (fun w ↦ -(ω k / 2) * (g w * ind1 A w)) B volume :=
      (hind_int hA_meas).const_mul _
    have h2_int : IntegrableOn
        (fun w ↦ ∑ j ∈ Finset.Icc 1 k, ω (k - j) * (g w * ind1 (B \ Ball (k - j + 1)) w))
        B volume :=
      integrable_finsetSum _ fun j _ ↦
        (hind_int (hB.diff (hBall_meas (k - j + 1)))).const_mul _
    have h12_int : IntegrableOn
        (fun w ↦ -(ω k / 2) * (g w * ind1 A w) +
          ∑ j ∈ Finset.Icc 1 k, ω (k - j) * (g w * ind1 (B \ Ball (k - j + 1)) w))
        B volume := h1_int.add h2_int
    rw [heq, integral_add h12_int (hind_int (hB.diff (hBall_meas 0))),
      integral_add h1_int h2_int,
      integral_const_mul,
      hind_eval hA_meas (hA_sub.trans ((hBall_mono (Nat.zero_le k)).trans hBall_sub)),
      hind_eval (hB.diff (hBall_meas 0)) (fun _ hm ↦ hm.1),
      integral_finsetSum _ fun j _ ↦
        (hind_int (hB.diff (hBall_meas (k - j + 1)))).const_mul _]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hind_eval (hB.diff (hBall_meas (k - j + 1))) (fun _ hm ↦ hm.1)]
  exact hmono.trans_eq hS_eval

/-- Combined tail-and-hitting step bound from `integral_nested_balls_le`, shared by both the
lower (`mk`) and upper (`Mk`) cases of parabolic oscillation decay. -/
private lemma integral_oscillation_step_le
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : IntegrableOn g B volume)
    (hg_nn : ∀ w, 0 ≤ g w) (hg_le1 : ∫ w in B, g w ≤ 1) {k : ℕ}
    {Ball : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hBall_meas : ∀ i, MeasurableSet (Ball i))
    (hBall_anti : ∀ i, Ball (i + 1) ⊆ Ball i) (hBall_sub : Ball 0 ⊆ B)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ball k)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {ω : ℕ → ℝ} (hω_nn : ∀ i, 0 ≤ ω i)
    (hφ_A : ∀ w ∈ A, φ w ≤ -(ω k / 2))
    (hφ_Bk : ∀ w ∈ Ball k, φ w ≤ 0)
    (hφ_Bi : ∀ i ≤ k, ∀ w ∈ Ball i, φ w ≤ ω i)
    (hφ_B : ∀ w ∈ B, φ w ≤ 1)
    (hφ_lo : ∃ M_lo : ℝ, ∀ w ∈ B, M_lo ≤ φ w)
    {c_rem η₀ : ℝ} (hc_le1 : c_rem ≤ 1) (hhit_A : η₀ ≤ ∫ w in A, g w)
    {T : ℕ → ℝ}
    (htail : ∀ j ∈ Icc 1 (k + 1), 1 - ∫ w in Ball (k + 1 - j), g w ≤ T j) :
    c_rem * (1 - ∫ w in B, g w) + ∫ w in B, g w * φ w ≤
      -(η₀ / 2) * ω k + (∑ j ∈ Finset.Icc 1 k, ω (k - j) * T j) + T (k + 1) := by
  have hBall_mono : ∀ {a b : ℕ}, a ≤ b → Ball b ⊆ Ball a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | step _ ih => exact (hBall_anti _).trans ih
  have hnest := integral_nested_balls_le hB hg_int hg_nn hBall_meas hBall_anti hBall_sub
    hA_meas hA_sub hφ_meas hω_nn hφ_A hφ_Bk hφ_Bi hφ_B hφ_lo
  have hsurv_sub : ∀ i, ∫ w in B \ Ball i, g w = (∫ w in B, g w) - ∫ w in Ball i, g w := by
    intro i
    have hBi_sub : Ball i ⊆ B := (hBall_mono (Nat.zero_le i)).trans hBall_sub
    have hadd := setIntegral_union disjoint_sdiff_self_left (hBall_meas i)
      (hg_int.mono_set (fun _ hm ↦ hm.1)) (hg_int.mono_set hBi_sub)
    rw [sdiff_union_of_subset hBi_sub] at hadd; linarith
  have htail0 : c_rem * (1 - ∫ w in B, g w) + ∫ w in B \ Ball 0, g w ≤ T (k + 1) := by
    have h1B_nn : 0 ≤ 1 - ∫ w in B, g w := sub_nonneg.mpr hg_le1
    have hle1 : c_rem * (1 - ∫ w in B, g w) ≤ 1 - ∫ w in B, g w :=
      mul_le_of_le_one_left h1B_nn hc_le1
    rw [hsurv_sub 0]
    have hsub0 := htail (k + 1) ⟨by omega, le_rfl⟩
    rw [Nat.sub_self] at hsub0; linarith
  have hsum_tail : ∑ j ∈ Finset.Icc 1 k, ω (k - j) * ∫ w in B \ Ball (k - j + 1), g w ≤
      ∑ j ∈ Finset.Icc 1 k, ω (k - j) * T j := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hω_nn (k - j))
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [hsurv_sub (k - j + 1)]
    have ht := htail j ⟨hj1, by omega⟩
    have heq_idx : k + 1 - j = k - j + 1 := by omega
    rw [heq_idx] at ht; linarith
  have hneg_term : -(ω k / 2) * (∫ w in A, g w) ≤ -(η₀ / 2) * ω k := by
    nlinarith [hω_nn k]
  linarith

/-- **Parabolic oscillation decay** for any $[0, 1]$-valued caloric function on $[0, s_0] \times B$:
there exist constants $c_1 > 0$, $\kappa \ge 8$, and $\theta \in (0, 1)$ depending only on the jump
kernel such that on the nested cylinders
$Q_k = [s_0 - c_1 r_k^\alpha, s_0] \times B(x, r_k)$ ($r_k = r_0 / \kappa^k$), the oscillation
satisfies $\mathrm{osc}_{Q_k} u \le \theta^k$. -/
theorem exists_parabolic_oscillation_decay (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c₁ > 0, ∃ κ_s ≥ (8 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, IsOpen B →
        ∀ (x : EuclideanSpace ℝ (Fin d)) {r₀ s₀ : ℝ},
          0 < r₀ → r₀ ≤ 1 / 2 → Metric.ball x r₀ ⊆ B → c₁ * r₀ ^ α ≤ s₀ →
          ∀ {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
            (∀ s ∈ Icc 0 s₀, Measurable (u s)) →
            (∀ s ∈ Icc 0 s₀, ∀ w ∈ B, 0 ≤ u s w ∧ u s w ≤ 1) →
            (∀ s₁ ∈ Icc 0 s₀, ∀ s₂ ∈ Icc 0 s₀, s₁ < s₂ → ∀ z ∈ B,
              u s₂ z = ∫ w in B, pD B (s₂ - s₁) z w * u s₁ w) →
            ∀ (k : ℕ) (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin d)),
              p₁ ∈ Icc (s₀ - c₁ * (r₀ / κ_s ^ k) ^ α) s₀ ×ˢ
                Metric.ball x (r₀ / κ_s ^ k) →
              p₂ ∈ Icc (s₀ - c₁ * (r₀ / κ_s ^ k) ^ α) s₀ ×ˢ
                Metric.ball x (r₀ / κ_s ^ k) →
              |u p₁.1 p₁.2 - u p₂.1 p₂.2| ≤ θ ^ k := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨c₁_hit, hc₁_hit_pos, η₀, ⟨hη₀_pos, hη₀_le1⟩, hhit⟩ :=
    exists_ball_measurable_transitionProb_lower hsys
  obtain ⟨C_surv, hC_surv_nn, hsurv_qb⟩ :=
    exists_ball_survivalProb_ge_unitQuinticBump_sub hsys
  -- Set `c₁ = c₁_hit * 4 ^ α` so that on `r = 4 * r_{k+1}`,
  -- `c₁ * r_{k+1}^α = c₁_hit * r^α`.
  set c₁ : ℝ := c₁_hit * (4 : ℝ) ^ α
  have hc₁_pos : 0 < c₁ := by positivity
  set θ : ℝ := 1 - η₀ / 4
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  set C_tail : ℝ := 2 ^ (1 + α) * C_surv * c₁
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  -- Pick `κ_s ≥ 8` so that `κ_s ^ (-α) ≤ min (θ / 2) (η₀ * θ / (12 * max C_tail 1))`.
  set ε_k : ℝ := min (θ / 2) (η₀ * θ / (12 * max C_tail 1))
  have hε_k_pos : 0 < ε_k := lt_min (half_pos hθ_pos)
    (div_pos (mul_pos hη₀_pos hθ_pos) (by positivity))
  set κ_s : ℝ := max 8 (ε_k ^ (-α⁻¹))
  have hκ_ge8 : 8 ≤ κ_s := le_max_left _ _
  have hκ_pos : 0 < κ_s := by linarith
  have hκ_pow_le : κ_s ^ (-α) ≤ ε_k := by
    have h1 : ε_k ^ (-α⁻¹) ≤ κ_s := le_max_right _ _
    have h2 : κ_s ^ (-α) ≤ (ε_k ^ (-α⁻¹)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε_k_pos _) h1 (neg_nonpos.mpr hα_pos.le)
    rw [← Real.rpow_mul hε_k_pos.le, neg_mul_neg, inv_mul_cancel₀ hα_pos.ne',
      Real.rpow_one] at h2
    exact h2
  have hq_le_half : κ_s ^ (-α) / θ ≤ 1 / 2 := by
    rw [div_le_iff₀ hθ_pos]
    exact (hκ_pow_le.trans (min_le_left _ _)).trans_eq (by ring)
  have htail_small : 3 * C_tail * (κ_s ^ (-α) / θ) ≤ η₀ / 4 := by
    have h1 : κ_s ^ (-α) ≤ η₀ * θ / (12 * max C_tail 1) :=
      hκ_pow_le.trans (min_le_right _ _)
    have hM_pos : 0 < max C_tail 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2 : κ_s ^ (-α) / θ ≤ η₀ / (12 * max C_tail 1) := by
      rw [div_le_iff₀ hθ_pos]
      calc κ_s ^ (-α) ≤ η₀ * θ / (12 * max C_tail 1) := h1
        _ = η₀ / (12 * max C_tail 1) * θ := by ring
    calc 3 * C_tail * (κ_s ^ (-α) / θ)
        ≤ 3 * max C_tail 1 * (η₀ / (12 * max C_tail 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) h2
            (div_nonneg (Real.rpow_pos_of_pos hκ_pos _).le hθ_pos.le) (by positivity)
      _ = η₀ / 4 := by field_simp [hM_pos.ne']; ring
  have h2_le_κa : 2 ≤ κ_s ^ α := by
    have h1 : κ_s ^ (-α) ≤ 1 / 2 := (hκ_pow_le.trans (min_le_left _ _)).trans (by linarith)
    rw [Real.rpow_neg hκ_pos.le] at h1
    have h2 :=
      (inv_le_comm₀ (Real.rpow_pos_of_pos hκ_pos α) (by norm_num : (0 : ℝ) < 1 / 2)).mp h1
    norm_num at h2; exact h2
  refine ⟨c₁, hc₁_pos, κ_s, hκ_ge8, θ, ⟨hθ_pos, hθ_lt1⟩,
    fun {B} hB x {r₀ s₀} hr₀ hr₀_half hBr₀ hs₀ {u} hu_meas hu_bds hu_rep ↦ ?_⟩
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  let rk : ℕ → ℝ := fun i ↦ r₀ / κ_s ^ i
  have hrk_pos : ∀ i, 0 < rk i := fun i ↦ div_pos hr₀ (pow_pos hκ_pos i)
  have hrk_anti : ∀ i, rk (i + 1) ≤ rk i := fun i ↦ by
    dsimp only [rk]; rw [pow_succ]
    exact div_le_div_of_nonneg_left hr₀.le (pow_pos hκ_pos i)
      (le_mul_of_one_le_right (pow_nonneg hκ_pos.le i) (by linarith))
  have hrk_le_r0 : ∀ i, rk i ≤ r₀ := fun i ↦ by
    induction i with
    | zero => simp [rk]
    | succ m ihm => exact (hrk_anti m).trans ihm
  let Ball : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ Metric.ball x (rk i)
  let Q : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) := fun i ↦
    Icc (s₀ - c₁ * (rk i) ^ α) s₀ ×ˢ Ball i
  have hQ_ne : ∀ i, (Q i).Nonempty := fun i ↦
    ⟨(s₀, x),
      ⟨by linarith [mul_pos hc₁_pos (Real.rpow_pos_of_pos (hrk_pos i) α)], le_rfl⟩,
      Metric.mem_ball_self (hrk_pos i)⟩
  have hQ_sub : ∀ i, Q i ⊆ Icc 0 s₀ ×ˢ B := fun i q hq ↦ by
    have hpow : (rk i) ^ α ≤ r₀ ^ α :=
      Real.rpow_le_rpow (hrk_pos i).le (hrk_le_r0 i) hα_pos.le
    refine ⟨⟨by nlinarith [hq.1.1], hq.1.2⟩,
      hBr₀ (Metric.ball_subset_ball (hrk_le_r0 i) hq.2)⟩
  have hQ_anti : ∀ i, Q (i + 1) ⊆ Q i := fun i q hq ↦ by
    have hpow : (rk (i + 1)) ^ α ≤ (rk i) ^ α :=
      Real.rpow_le_rpow (hrk_pos _).le (hrk_anti i) hα_pos.le
    exact ⟨⟨by nlinarith [hq.1.1], hq.1.2⟩, Metric.ball_subset_ball (hrk_anti i) hq.2⟩
  have hQ_mono : ∀ {a b : ℕ}, a ≤ b → Q b ⊆ Q a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | step _ ih => exact (hQ_anti _).trans ih
  let vals : ℕ → Set ℝ :=
    fun i ↦ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2) '' Q i
  let Mk : ℕ → ℝ := fun i ↦ sSup (vals i)
  let mk : ℕ → ℝ := fun i ↦ sInf (vals i)
  let ωk : ℕ → ℝ := fun i ↦ Mk i - mk i
  have hvals_ne : ∀ i, (vals i).Nonempty := fun i ↦ (hQ_ne i).image _
  have hvals_bddA : ∀ i, BddAbove (vals i) := fun i ↦
    ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact (hu_bds q.1 (hQ_sub i hq).1 q.2 (hQ_sub i hq).2).2⟩
  have hvals_bddB : ∀ i, BddBelow (vals i) := fun i ↦
    ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact (hu_bds q.1 (hQ_sub i hq).1 q.2 (hQ_sub i hq).2).1⟩
  have hmk_le_u : ∀ i, ∀ q ∈ Q i, mk i ≤ u q.1 q.2 := fun i q hq ↦
    csInf_le (hvals_bddB i) ⟨q, hq, rfl⟩
  have hu_le_Mk : ∀ i, ∀ q ∈ Q i, u q.1 q.2 ≤ Mk i := fun i q hq ↦
    le_csSup (hvals_bddA i) ⟨q, hq, rfl⟩
  have hmk_nn : ∀ i, 0 ≤ mk i := fun i ↦
    le_csInf (hvals_ne i) (by rintro _ ⟨q, hq, rfl⟩; exact (hu_bds q.1 (hQ_sub i hq).1 q.2
      (hQ_sub i hq).2).1)
  have hMk_le1 : ∀ i, Mk i ≤ 1 := fun i ↦
    csSup_le (hvals_ne i) (by rintro _ ⟨q, hq, rfl⟩; exact (hu_bds q.1 (hQ_sub i hq).1 q.2
      (hQ_sub i hq).2).2)
  have hmk_le_Mk : ∀ i, mk i ≤ Mk i := fun i ↦ by
    obtain ⟨q, hq⟩ := hQ_ne i; exact (hmk_le_u i q hq).trans (hu_le_Mk i q hq)
  have hω_nn : ∀ i, 0 ≤ ωk i := fun i ↦ sub_nonneg.mpr (hmk_le_Mk i)
  have hmk_mono : ∀ {a b : ℕ}, a ≤ b → mk a ≤ mk b := fun hab ↦
    csInf_le_csInf (hvals_bddB _) (hvals_ne _) (image_mono (hQ_mono hab))
  have hMk_anti : ∀ {a b : ℕ}, a ≤ b → Mk b ≤ Mk a := fun hab ↦
    csSup_le_csSup (hvals_bddA _) (hvals_ne _) (image_mono (hQ_mono hab))
  -- Main strong induction: `ωk k ≤ θ ^ k` for all `k : ℕ`.
  have hosc : ∀ k : ℕ, ωk k ≤ θ ^ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · rw [pow_zero]; dsimp only [ωk]; linarith [hmk_nn 0, hMk_le1 0]
      · set s₁ : ℝ := s₀ - 2 * c₁ * (rk (k + 1)) ^ α
        have hrk_ratio : (rk (k + 1)) ^ α = κ_s ^ (-α) * (rk k) ^ α := by
          dsimp only [rk]
          rw [pow_succ, ← div_div,
            Real.div_rpow (div_nonneg hr₀.le (pow_nonneg hκ_pos.le k)) hκ_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hκ_pos.le, mul_comm]
        have hs₁_ge : s₀ - c₁ * (rk k) ^ α ≤ s₁ := by
          dsimp only [s₁]
          have h2 : 2 * (rk (k + 1)) ^ α ≤ (rk k) ^ α := by
            rw [hrk_ratio, ← mul_assoc]
            have hle1 : 2 * κ_s ^ (-α) ≤ 1 := by
              rw [Real.rpow_neg hκ_pos.le, ← div_eq_mul_inv, div_le_one
                (Real.rpow_pos_of_pos hκ_pos α)]
              exact h2_le_κa
            exact (mul_le_mul_of_nonneg_right hle1
              (Real.rpow_pos_of_pos (hrk_pos k) α).le).trans_eq (one_mul _)
          nlinarith
        have hs₁_mem_Icc : s₁ ∈ Icc 0 s₀ := by
          have hpow : (rk k) ^ α ≤ r₀ ^ α :=
            Real.rpow_le_rpow (hrk_pos k).le (hrk_le_r0 k) hα_pos.le
          exact ⟨by nlinarith,
            by dsimp only [s₁]; nlinarith [Real.rpow_pos_of_pos (hrk_pos (k + 1)) α]⟩
        have hs₁_in_Qi : ∀ i ≤ k, ∀ w ∈ Ball i, (s₁, w) ∈ Q i := fun i hi w hw ↦
          ⟨⟨(by
            have hpow : (rk k) ^ α ≤ (rk i) ^ α := by
              have hle : rk k ≤ rk i := by
                dsimp only [rk]
                exact div_le_div_of_nonneg_left hr₀.le (pow_pos hκ_pos i)
                  (pow_le_pow_right₀ (by linarith) hi)
              exact Real.rpow_le_rpow (hrk_pos k).le hle hα_pos.le
            nlinarith : s₀ - c₁ * (rk i) ^ α ≤ s₁), hs₁_mem_Icc.2⟩, hw⟩
        -- Tail survival bound on nested balls `Ball (k + 1 - j)`.
        have htail_bd : ∀ z ∈ Ball (k + 1),
            ∀ {h : ℝ}, h ∈ Icc (c₁ * (rk (k + 1)) ^ α) (2 * c₁ * (rk (k + 1)) ^ α) →
            ∀ j ∈ Icc 1 (k + 1),
              1 - ∫ w in Ball (k + 1 - j), pD B h z w ≤ C_tail * (κ_s ^ (-α)) ^ j := by
          intro z hz h hh j hj
          rcases hj with ⟨hj1, hjk⟩
          have hh_pos : 0 < h :=
            lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos (hrk_pos (k + 1)) α)) hh.1
          set i : ℕ := k + 1 - j
          have hki : i + j = k + 1 := by dsimp only [i]; omega
          have hκj_ge8 : (8 : ℝ) ≤ κ_s ^ j :=
            hκ_ge8.trans (le_self_pow₀ (by linarith) (by omega))
          have hrk_rel : rk (k + 1) = rk i / κ_s ^ j := by
            dsimp only [rk]; rw [div_div, ← pow_add, hki]
          have hr_half_sub : Metric.ball z (rk i / 2) ⊆ Ball i := fun q hq ↦ by
            rw [Metric.mem_ball] at hq hz ⊢
            have h1 : rk (k + 1) ≤ rk i / 8 := by
              rw [hrk_rel]; exact div_le_div_of_nonneg_left (hrk_pos i).le (by norm_num) hκj_ge8
            exact (dist_triangle q z x).trans_lt (by linarith [hrk_pos i])
          have hr_half_le1 : rk i / 2 ≤ 1 := by linarith [hrk_le_r0 i]
          have hqb := hsurv_qb z (half_pos (hrk_pos i)) hr_half_le1 hh_pos z
            (Metric.mem_ball_self (half_pos (hrk_pos i)))
          have hu1 : unitQuinticBump z (rk i / 2) z = 1 :=
            unitQuinticBump_eq_one_of_norm_le (half_pos (hrk_pos i))
              (by rw [sub_self, norm_zero]; positivity)
          rw [hu1, survivalProb_eq_transitionProb] at hqb
          have hmono_b : transitionProb (pD (Metric.ball z (rk i / 2))) h z
                (Metric.ball z (rk i / 2)) volume ≤ ∫ w in Ball i, pD B h z w := by
            have hBi_sub : Ball i ⊆ B :=
              (Metric.ball_subset_ball (hrk_le_r0 i)).trans hBr₀
            exact (hsys.killedFamily.isKilledSubMarkovFamily.transitionProb_mono_domain
              (Set.mem_ofPred.mpr Metric.isOpen_ball) (Set.mem_ofPred.mpr hB)
              (hr_half_sub.trans hBi_sub) hh_pos z (Metric.ball z (rk i / 2))).trans
              (hpB.transitionProb_mono_set hh_pos z hr_half_sub)
          have herr_le : C_surv * (rk i / 2) ^ (-α) * h ≤ C_tail * (κ_s ^ (-α)) ^ j := by
            have hdiv : (rk i / 2) ^ (-α) * (rk (k + 1)) ^ α =
                2 ^ α * (κ_s ^ (-α)) ^ j := by
              rw [hrk_rel, Real.div_rpow (hrk_pos i).le (by norm_num),
                Real.div_rpow (hrk_pos i).le (pow_nonneg hκ_pos.le j),
                div_eq_mul_inv, div_eq_mul_inv,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
                Real.rpow_neg (hrk_pos i).le, ← Real.rpow_natCast κ_s j,
                ← Real.rpow_mul hκ_pos.le, ← Real.rpow_neg hκ_pos.le,
                mul_comm (j : ℝ), ← neg_mul, Real.rpow_mul hκ_pos.le,
                Real.rpow_natCast]
              have hne : (rk i) ^ α ≠ 0 := (Real.rpow_pos_of_pos (hrk_pos i) α).ne'
              field_simp [hne]
            calc C_surv * (rk i / 2) ^ (-α) * h
                ≤ C_surv * (rk i / 2) ^ (-α) * (2 * c₁ * (rk (k + 1)) ^ α) :=
                  mul_le_mul_of_nonneg_left hh.2 (by positivity)
              _ = 2 * C_surv * c₁ * ((rk i / 2) ^ (-α) * (rk (k + 1)) ^ α) := by ring
              _ = 2 * C_surv * c₁ * (2 ^ α * (κ_s ^ (-α)) ^ j) := by rw [hdiv]
              _ = C_tail * (κ_s ^ (-α)) ^ j := by
                  dsimp only [C_tail]
                  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
          linarith
        -- Geometric tail sum bound using the strong IH `ωk (k - j) ≤ θ ^ (k - j)`.
        have hgeom_sum :
            (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
              C_tail * (κ_s ^ (-α)) ^ (k + 1) ≤ (η₀ / 4) * θ ^ k := by
          set q : ℝ := κ_s ^ (-α) / θ
          have hq_nn : 0 ≤ q := div_nonneg (Real.rpow_pos_of_pos hκ_pos _).le hθ_pos.le
          have hsum_le : ∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j) ≤
              C_tail * θ ^ k * (2 * q) := by
            have h1 : ∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j) ≤
                ∑ j ∈ Finset.Icc 1 k, C_tail * θ ^ k * q ^ j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              have hih : ωk (k - j) ≤ θ ^ (k - j) := ih (k - j) (by omega)
              have hpow_eq : θ ^ (k - j) * (κ_s ^ (-α)) ^ j = θ ^ k * q ^ j := by
                dsimp only [q]
                rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero j hθ_pos.ne')]
                rw [show θ ^ (k - j) * (κ_s ^ (-α)) ^ j * θ ^ j =
                    (θ ^ (k - j) * θ ^ j) * (κ_s ^ (-α)) ^ j by ring,
                  ← pow_add, Nat.sub_add_cancel hjk]
              calc ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)
                  ≤ θ ^ (k - j) * (C_tail * (κ_s ^ (-α)) ^ j) :=
                    mul_le_mul_of_nonneg_right hih (by positivity)
                _ = C_tail * (θ ^ (k - j) * (κ_s ^ (-α)) ^ j) := by ring
                _ = C_tail * θ ^ k * q ^ j := by rw [hpow_eq]; ring
            have h2 : ∑ j ∈ Finset.Icc 1 k, q ^ j ≤ 2 * q := by
              have hsub :
                  ∑ j ∈ Finset.Icc 1 k, q ^ j ≤ q * ∑ i ∈ Finset.range k, q ^ i := by
                rw [Finset.mul_sum]
                have hbij : ∑ j ∈ Finset.Icc 1 k, q ^ j =
                    ∑ i ∈ Finset.range k, q ^ (i + 1) := by
                  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
                  · intro j hj; simp only [Finset.mem_Icc] at hj
                    simp only [Finset.mem_range]; omega
                  · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
                  · intro i hi; simp only [Finset.mem_range] at hi
                    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
                rw [hbij]
                exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ'])
              have hgeom : ∑ i ∈ Finset.range k, q ^ i ≤ 2 := by
                have h1q : 0 < 1 - q := by linarith
                have hsum_eq :=
                  geom_sum_eq (ne_of_lt (lt_of_le_of_lt hq_le_half (by norm_num))) k
                rw [hsum_eq, show (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) by
                  rw [← neg_div_neg_eq]; ring_nf]
                rw [div_le_iff₀ h1q]
                have hqk_nn : 0 ≤ q ^ k := pow_nonneg hq_nn k
                linarith
              exact hsub.trans ((mul_le_mul_of_nonneg_left hgeom hq_nn).trans_eq (mul_comm q 2))
            calc ∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)
                ≤ ∑ j ∈ Finset.Icc 1 k, C_tail * θ ^ k * q ^ j := h1
              _ = C_tail * θ ^ k * ∑ j ∈ Finset.Icc 1 k, q ^ j := by rw [← Finset.mul_sum]
              _ ≤ C_tail * θ ^ k * (2 * q) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
          have hlast_le : C_tail * (κ_s ^ (-α)) ^ (k + 1) ≤ C_tail * θ ^ k * q := by
            have h1 : (κ_s ^ (-α)) ^ (k + 1) = θ ^ k * q ^ k * κ_s ^ (-α) := by
              rw [pow_succ]
              have : (κ_s ^ (-α)) ^ k = θ ^ k * q ^ k := by
                dsimp only [q]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hθ_pos.ne')]
              rw [this]
            have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq_nn (hq_le_half.trans (by norm_num))
            have h2 : θ ^ k * q ^ k * κ_s ^ (-α) ≤ θ ^ k * q := by
              have hq_ge : κ_s ^ (-α) ≤ q := by
                dsimp only [q]; rw [le_div_iff₀ hθ_pos]
                exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hκ_pos _).le hθ_lt1.le
              calc θ ^ k * q ^ k * κ_s ^ (-α)
                  ≤ θ ^ k * 1 * q :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hqk1 (pow_nonneg hθ_pos.le k))
                      hq_ge (Real.rpow_pos_of_pos hκ_pos _).le (by positivity)
                _ = θ ^ k * q := by ring
            rw [h1]
            exact (mul_le_mul_of_nonneg_left h2 hC_tail_nn).trans_eq (mul_assoc _ _ _).symm
          calc (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
                C_tail * (κ_s ^ (-α)) ^ (k + 1)
              ≤ C_tail * θ ^ k * (2 * q) + C_tail * θ ^ k * q := add_le_add hsum_le hlast_le
            _ = (3 * C_tail * q) * θ ^ k := by ring
            _ ≤ (η₀ / 4) * θ ^ k :=
                mul_le_mul_of_nonneg_right htail_small (pow_nonneg hθ_pos.le k)
        -- Split at `mid = (Mk k + mk k) / 2` on `Metric.ball x (2 * rk (k + 1))`.
        set r_step : ℝ := 4 * rk (k + 1)
        have hr_step_pos : 0 < r_step := by positivity
        have hr_step_le_rk : r_step ≤ rk k := by
          dsimp only [r_step, rk]; rw [pow_succ, ← div_div]
          rw [show 4 * (r₀ / κ_s ^ k / κ_s) = (r₀ / κ_s ^ k) * (4 / κ_s) by ring]
          exact mul_le_of_le_one_right (div_nonneg hr₀.le (pow_nonneg hκ_pos.le k))
            ((div_le_one hκ_pos).mpr (by linarith))
        have hr_step_le1 : r_step ≤ 1 := hr_step_le_rk.trans ((hrk_le_r0 k).trans (by linarith))
        have hBstep_sub : Metric.ball x r_step ⊆ B :=
          (Metric.ball_subset_ball (hr_step_le_rk.trans (hrk_le_r0 k))).trans hBr₀
        set mid : ℝ := (Mk k + mk k) / 2
        let A_hi : Set (EuclideanSpace ℝ (Fin d)) :=
          Metric.ball x (r_step / 2) ∩ {w | mid ≤ u s₁ w}
        let A_lo : Set (EuclideanSpace ℝ (Fin d)) :=
          Metric.ball x (r_step / 2) ∩ {w | u s₁ w ≤ mid}
        have hA_hi_meas : MeasurableSet A_hi :=
          Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const
            (hu_meas s₁ hs₁_mem_Icc))
        have hA_lo_meas : MeasurableSet A_lo :=
          Metric.isOpen_ball.measurableSet.inter (measurableSet_le (hu_meas s₁ hs₁_mem_Icc)
            measurable_const)
        have hhalf_or :
            (1 / 2 : ℝ) * volume.real (Metric.ball x (r_step / 2)) ≤ volume.real A_hi ∨
            (1 / 2 : ℝ) * volume.real (Metric.ball x (r_step / 2)) ≤ volume.real A_lo := by
          have hcov : Metric.ball x (r_step / 2) ⊆ A_hi ∪ A_lo := fun w hw ↦ by
            rcases le_total mid (u s₁ w) with h | h
            · exact Or.inl ⟨hw, h⟩
            · exact Or.inr ⟨hw, h⟩
          have hfin1 : volume A_hi ≠ ⊤ :=
            ((measure_mono (μ := volume) inter_subset_left).trans_lt measure_ball_lt_top).ne
          have hfin2 : volume A_lo ≠ ⊤ :=
            ((measure_mono (μ := volume) inter_subset_left).trans_lt measure_ball_lt_top).ne
          have hsum : volume.real (Metric.ball x (r_step / 2)) ≤
              volume.real A_hi + volume.real A_lo := by
            have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
              ((measure_mono (μ := volume) hcov).trans (measure_union_le A_hi A_lo))
            rwa [ENNReal.toReal_add hfin1 hfin2] at h1
          rcases le_or_gt ((1 / 2 : ℝ) * volume.real (Metric.ball x (r_step / 2)))
            (volume.real A_hi) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by linarith)
        have hhit_inst : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A →
            A ⊆ Metric.ball x (r_step / 2) →
            (1 / 2 : ℝ) * volume.real (Metric.ball x (r_step / 2)) ≤ volume.real A →
            ∀ q ∈ Q (k + 1), η₀ ≤ transitionProb (pD B) (q.1 - s₁) q.2 A volume := by
          intro A hA_m hA_s hA_v q hq
          have hh_mem :
              q.1 - s₁ ∈ Icc (c₁_hit * r_step ^ α) (2 * c₁_hit * r_step ^ α) := by
            have hr_eq : c₁_hit * r_step ^ α = c₁ * (rk (k + 1)) ^ α := by
              dsimp only [r_step, c₁]
              rw [Real.mul_rpow (by norm_num) (hrk_pos (k + 1)).le]; ring
            rw [hr_eq, show 2 * c₁_hit * r_step ^ α = 2 * c₁ * (rk (k + 1)) ^ α by linarith]
            exact ⟨by dsimp only [s₁]; linarith [hq.1.1],
              by dsimp only [s₁]; linarith [hq.1.2]⟩
          have hz_mem : q.2 ∈ Metric.ball x (r_step / 4) := by
            have : r_step / 4 = rk (k + 1) := by dsimp only [r_step]; ring
            rw [this]; exact hq.2
          exact hhit hB x hr_step_pos hr_step_le1 hBstep_sub hh_mem q.2 hz_mem hA_m hA_s hA_v
        have hA_sub_Bk : ∀ {A : Set (EuclideanSpace ℝ (Fin d))},
            A ⊆ Metric.ball x (r_step / 2) → A ⊆ Ball k := fun hAs ↦
          hAs.trans (Metric.ball_subset_ball (by linarith))
        have hstep_ineq : ωk (k + 1) ≤ (1 - η₀ / 2) * ωk k +
            (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
            C_tail * (κ_s ^ (-α)) ^ (k + 1) := by
          have hBall0_sub : Ball 0 ⊆ B := by simpa [Ball, rk] using hBr₀
          rcases hhalf_or with hhi | hlo
          · -- Case 1: lower bound `mk (k + 1)` using `A_hi`.
            have hlow_pt : ∀ q ∈ Q (k + 1),
                mk k + (η₀ / 2) * ωk k -
                  (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) -
                  C_tail * (κ_s ^ (-α)) ^ (k + 1) ≤ u q.1 q.2 := by
              intro q hq
              have hh_mem :
                  q.1 - s₁ ∈ Icc (c₁ * (rk (k + 1)) ^ α) (2 * c₁ * (rk (k + 1)) ^ α) :=
                ⟨by dsimp only [s₁]; linarith [hq.1.1],
                  by dsimp only [s₁]; linarith [hq.1.2]⟩
              have hh_pos : 0 < q.1 - s₁ :=
                lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos (hrk_pos (k + 1)) α))
                  hh_mem.1
              have hrep := hu_rep s₁ hs₁_mem_Icc q.1 (hQ_sub (k + 1) hq).1
                (sub_pos.mp hh_pos) q.2 (hQ_sub (k + 1) hq).2
              have h1B : ∫ w in B, pD B (q.1 - s₁) q.2 w ≤ 1 := by
                simpa [survivalProb_apply] using hpB.survivalProb_le_one hh_pos q.2
              have hdiff_eq : mk k - u q.1 q.2 =
                  mk k * (1 - ∫ w in B, pD B (q.1 - s₁) q.2 w) +
                    ∫ w in B, pD B (q.1 - s₁) q.2 w * (mk k - u s₁ w) := by
                have hmul_int : IntegrableOn (fun w ↦ pD B (q.1 - s₁) q.2 w * u s₁ w) B
                    volume :=
                  (hpB.integrableOn hh_pos q.2).mono'
                    ((hpB.integrableOn hh_pos q.2).1.mul
                      (hu_meas s₁ hs₁_mem_Icc).aestronglyMeasurable)
                    ((ae_restrict_iff' hB.measurableSet).mpr (ae_of_all _ fun w hw ↦ by
                      rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hh_pos q.2 w)
                        (hu_bds s₁ hs₁_mem_Icc w hw).1)]
                      exact (mul_le_mul_of_nonneg_left (hu_bds s₁ hs₁_mem_Icc w hw).2
                        (hpB.nonneg hh_pos q.2 w)).trans_eq (mul_one _)))
                have heq : (fun w ↦ pD B (q.1 - s₁) q.2 w * (mk k - u s₁ w)) =
                    fun w ↦ mk k * pD B (q.1 - s₁) q.2 w -
                      pD B (q.1 - s₁) q.2 w * u s₁ w := by
                  ext w; ring
                have h1 : ∫ w in B, pD B (q.1 - s₁) q.2 w * (mk k - u s₁ w) =
                    mk k * (∫ w in B, pD B (q.1 - s₁) q.2 w) -
                      ∫ w in B, pD B (q.1 - s₁) q.2 w * u s₁ w := by
                  rw [heq,
                    integral_sub ((hpB.integrableOn hh_pos q.2).const_mul (mk k)) hmul_int,
                    integral_const_mul]
                rw [h1, ← hrep]; ring
              have hstep := integral_oscillation_step_le (φ := fun w ↦ mk k - u s₁ w)
                (T := fun j ↦ C_tail * (κ_s ^ (-α)) ^ j)
                hB.measurableSet (hpB.integrableOn hh_pos q.2) (hpB.nonneg hh_pos q.2) h1B
                (fun _ ↦ Metric.isOpen_ball.measurableSet)
                (fun i ↦ Metric.ball_subset_ball (hrk_anti i)) hBall0_sub hA_hi_meas
                (hA_sub_Bk inter_subset_left)
                (measurable_const.sub (hu_meas s₁ hs₁_mem_Icc)) hω_nn
                (fun w hw ↦ by
                  have hmid : (Mk k + mk k) / 2 ≤ u s₁ w := hw.2
                  dsimp only [ωk]; linarith)
                (fun w hw ↦ by linarith [hmk_le_u k (s₁, w) (hs₁_in_Qi k le_rfl w hw)])
                (fun i hi w hw ↦ by
                  have h1 := hmk_le_u i (s₁, w) (hs₁_in_Qi i hi w hw)
                  have h2 : mk k ≤ Mk i := (hmk_le_Mk k).trans (hMk_anti hi)
                  dsimp only [ωk]; linarith)
                (fun w hw ↦ by
                  linarith [(hu_bds s₁ hs₁_mem_Icc w hw).1, hmk_le_Mk k, hMk_le1 k])
                ⟨-1, fun w hw ↦ by linarith [(hu_bds s₁ hs₁_mem_Icc w hw).2, hmk_nn k]⟩
                ((hmk_le_Mk k).trans (hMk_le1 k))
                (hhit_inst hA_hi_meas inter_subset_left hhi q hq)
                (fun j hj ↦ htail_bd q.2 hq.2 hh_mem j hj)
              rw [← hdiff_eq] at hstep
              linarith
            have hmk_ge : mk k + (η₀ / 2) * ωk k -
                (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) -
                C_tail * (κ_s ^ (-α)) ^ (k + 1) ≤ mk (k + 1) :=
              le_csInf (hvals_ne (k + 1)) (by rintro _ ⟨q, hq, rfl⟩; exact hlow_pt q hq)
            have hMk_le : Mk (k + 1) ≤ Mk k := hMk_anti (Nat.le_succ k)
            dsimp only [ωk] at hmk_ge ⊢; linarith
          · -- Case 2: upper bound `Mk (k + 1)` using `A_lo`.
            have hup_pt : ∀ q ∈ Q (k + 1),
                u q.1 q.2 ≤ Mk k - (η₀ / 2) * ωk k +
                  (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
                  C_tail * (κ_s ^ (-α)) ^ (k + 1) := by
              intro q hq
              have hh_mem :
                  q.1 - s₁ ∈ Icc (c₁ * (rk (k + 1)) ^ α) (2 * c₁ * (rk (k + 1)) ^ α) :=
                ⟨by dsimp only [s₁]; linarith [hq.1.1],
                  by dsimp only [s₁]; linarith [hq.1.2]⟩
              have hh_pos : 0 < q.1 - s₁ :=
                lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos (hrk_pos (k + 1)) α))
                  hh_mem.1
              have hrep := hu_rep s₁ hs₁_mem_Icc q.1 (hQ_sub (k + 1) hq).1
                (sub_pos.mp hh_pos) q.2 (hQ_sub (k + 1) hq).2
              have h1B : ∫ w in B, pD B (q.1 - s₁) q.2 w ≤ 1 := by
                simpa [survivalProb_apply] using hpB.survivalProb_le_one hh_pos q.2
              have hdiff_le : u q.1 q.2 - Mk k ≤
                  (0 : ℝ) * (1 - ∫ w in B, pD B (q.1 - s₁) q.2 w) +
                    ∫ w in B, pD B (q.1 - s₁) q.2 w * (u s₁ w - Mk k) := by
                have hmul_int : IntegrableOn (fun w ↦ pD B (q.1 - s₁) q.2 w * u s₁ w) B
                    volume :=
                  (hpB.integrableOn hh_pos q.2).mono'
                    ((hpB.integrableOn hh_pos q.2).1.mul
                      (hu_meas s₁ hs₁_mem_Icc).aestronglyMeasurable)
                    ((ae_restrict_iff' hB.measurableSet).mpr (ae_of_all _ fun w hw ↦ by
                      rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hh_pos q.2 w)
                        (hu_bds s₁ hs₁_mem_Icc w hw).1)]
                      exact (mul_le_mul_of_nonneg_left (hu_bds s₁ hs₁_mem_Icc w hw).2
                        (hpB.nonneg hh_pos q.2 w)).trans_eq (mul_one _)))
                have heq : (fun w ↦ pD B (q.1 - s₁) q.2 w * (u s₁ w - Mk k)) =
                    fun w ↦ pD B (q.1 - s₁) q.2 w * u s₁ w -
                      Mk k * pD B (q.1 - s₁) q.2 w := by
                  ext w; ring
                have h1 : ∫ w in B, pD B (q.1 - s₁) q.2 w * (u s₁ w - Mk k) =
                    (∫ w in B, pD B (q.1 - s₁) q.2 w * u s₁ w) -
                      Mk k * (∫ w in B, pD B (q.1 - s₁) q.2 w) := by
                  rw [heq,
                    integral_sub hmul_int ((hpB.integrableOn hh_pos q.2).const_mul (Mk k)),
                    integral_const_mul]
                have hMk_nn : 0 ≤ Mk k := (hmk_nn k).trans (hmk_le_Mk k)
                rw [h1, ← hrep, zero_mul, zero_add]
                nlinarith
              have hstep := integral_oscillation_step_le (φ := fun w ↦ u s₁ w - Mk k)
                (T := fun j ↦ C_tail * (κ_s ^ (-α)) ^ j)
                hB.measurableSet (hpB.integrableOn hh_pos q.2) (hpB.nonneg hh_pos q.2) h1B
                (fun _ ↦ Metric.isOpen_ball.measurableSet)
                (fun i ↦ Metric.ball_subset_ball (hrk_anti i)) hBall0_sub hA_lo_meas
                (hA_sub_Bk inter_subset_left)
                ((hu_meas s₁ hs₁_mem_Icc).sub measurable_const) hω_nn
                (fun w hw ↦ by
                  have hmid : u s₁ w ≤ (Mk k + mk k) / 2 := hw.2
                  dsimp only [ωk]; linarith)
                (fun w hw ↦ by linarith [hu_le_Mk k (s₁, w) (hs₁_in_Qi k le_rfl w hw)])
                (fun i hi w hw ↦ by
                  have h1 := hu_le_Mk i (s₁, w) (hs₁_in_Qi i hi w hw)
                  have h2 : mk i ≤ Mk k := (hmk_mono hi).trans (hmk_le_Mk k)
                  dsimp only [ωk]; linarith)
                (fun w hw ↦ by
                  linarith [(hu_bds s₁ hs₁_mem_Icc w hw).2, hmk_nn k, hmk_le_Mk k])
                ⟨-1, fun w hw ↦ by linarith [(hu_bds s₁ hs₁_mem_Icc w hw).1, hMk_le1 k]⟩
                zero_le_one
                (hhit_inst hA_lo_meas inter_subset_left hlo q hq)
                (fun j hj ↦ htail_bd q.2 hq.2 hh_mem j hj)
              linarith
            have hMk_le : Mk (k + 1) ≤ Mk k - (η₀ / 2) * ωk k +
                (∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
                C_tail * (κ_s ^ (-α)) ^ (k + 1) :=
              csSup_le (hvals_ne (k + 1)) (by rintro _ ⟨q, hq, rfl⟩; exact hup_pt q hq)
            have hmk_ge : mk k ≤ mk (k + 1) := hmk_mono (Nat.le_succ k)
            dsimp only [ωk] at hMk_le ⊢; linarith
        have hih_k : ωk k ≤ θ ^ k := ih k (Nat.lt_succ_self k)
        have h1η_nn : 0 ≤ 1 - η₀ / 2 := by linarith
        calc ωk (k + 1)
            ≤ (1 - η₀ / 2) * ωk k +
                ((∑ j ∈ Finset.Icc 1 k, ωk (k - j) * (C_tail * (κ_s ^ (-α)) ^ j)) +
                  C_tail * (κ_s ^ (-α)) ^ (k + 1)) := by linarith
          _ ≤ (1 - η₀ / 2) * θ ^ k + (η₀ / 4) * θ ^ k :=
              add_le_add (mul_le_mul_of_nonneg_left hih_k h1η_nn) hgeom_sum
          _ = θ ^ (k + 1) := by dsimp only [θ]; rw [pow_succ]; ring
  intro k p₁ p₂ hp₁ hp₂
  rw [abs_le]
  have h1 := hmk_le_u k p₁ hp₁; have h2 := hu_le_Mk k p₁ hp₁
  have h3 := hmk_le_u k p₂ hp₂; have h4 := hu_le_Mk k p₂ hp₂
  have h5 := hosc k; dsimp only [ωk] at h5
  exact ⟨by linarith, by linarith⟩

end ParabolicOscillationDecay

end ProbabilityTheory
