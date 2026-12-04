module

public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Area Mean-Value Inequality and Whitney Polar-Box Oscillation Energy Bounds

Unconditional $L^2$ area mean-value inequality for $f'$ and Whitney polar-box oscillation energy
lower bounds over $1/4$-pseudohyperbolic neighborhoods on `Metric.ball (0 : ℂ) 1` under standard
Lean axioms.

## Main declarations

- `Complex.norm_deriv_sq_le_setLIntegral_ball`
- `Complex.oscillationEnergy_garnettPolarBox_ge`
- `Complex.oscillationEnergy_garnettPolarBox_ge_of_aspectRatio`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology
open scoped ENNReal

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma measurable_open_indicator_of_continuousOn {s : Set ℂ} {g : ℂ → ℝ≥0∞}
    (hs : IsOpen s) (hg : ContinuousOn g s) : Measurable (s.indicator g) :=
  measurable_of_isOpen fun u hu ↦ by
    rw [show s.indicator g ⁻¹' u =
        (s ∩ g ⁻¹' u) ∪ (sᶜ ∩ (fun _ : ℂ ↦ (0 : ℝ≥0∞)) ⁻¹' u) by
      ext x; by_cases hx : x ∈ s <;> simp [hx]]
    exact (hg.isOpen_inter_preimage hs hu).measurableSet.union
      (hs.measurableSet.compl.inter (measurable_const hu.measurableSet))

private lemma hasDerivAt_f_comp_pcirc_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (pcirc s θ))
      (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r θ)) r := by
  have hp : HasDerivAt (fun s : ℝ ↦ pcirc s θ) (Complex.exp ((θ : ℂ) * Complex.I)) r := by
    simpa [pcirc] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
      (Complex.exp ((θ : ℂ) * Complex.I))
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r
    hp).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_f_comp_pcirc_angular {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ f (pcirc r φ))
      (Complex.I * pcirc r θ * deriv f (pcirc r θ)) θ := by
  have hp : HasDerivAt (fun φ : ℝ ↦ pcirc r φ) (Complex.I * pcirc r θ) θ := by
    simpa [pcirc, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp.const_mul (r : ℂ)
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
    hp).congr_deriv (by simp [mul_comm])

private lemma setLIntegral_Ioo_neg_pi_pi_eq_Ioc_two_pi {F : ℝ → ℝ≥0∞}
    (hper : ∀ θ : ℝ, F (θ + 2 * π) = F θ) :
    (∫⁻ θ in Ioo (-π) π, F θ) = ∫⁻ θ in Ioc 0 (2 * π), F θ := by
  have h1 : (∫⁻ θ in Ioo (-π) π, F θ) = (∫⁻ θ in Ioc (-π) 0, F θ) + ∫⁻ θ in Ioc 0 π, F θ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le) pi_pos.le,
      lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.2, b.1])]
  have h2 : (∫⁻ θ in Ioc 0 (2 * π), F θ) =
      (∫⁻ θ in Ioc 0 π, F θ) + ∫⁻ θ in Ioc π (2 * π), F θ := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc pi_pos.le (by linarith [pi_pos]),
      lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.2, b.1])]
  have hshift : (∫⁻ θ in Ioc π (2 * π), F θ) = ∫⁻ θ in Ioc (-π) 0, F θ := by
    rw [← (measurePreserving_add_left (volume : Measure ℝ) (2 * π)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft (2 * π)) F (Ioc π (2 * π))]
    have hpre : (fun θ : ℝ ↦ 2 * π + θ) ⁻¹' Ioc π (2 * π) = Ioc (-π) 0 := by
      ext θ; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨ha, hb⟩ <;> constructor <;>
        linarith
    rw [hpre]
    exact setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by rw [add_comm, hper θ]
  rw [h1, h2, hshift, add_comm]

private lemma setLIntegral_ball_eq_polar {z₀ : ℂ} {R : ℝ} {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w in ball z₀ R, F w) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal r * ∫⁻ θ in Ioc 0 (2 * π), F (z₀ + pcirc r θ) := by
  have htrans : (∫⁻ w in ball z₀ R, F w) = ∫⁻ u in ball (0 : ℂ) R, F (z₀ + u) := by
    rw [← (measurePreserving_add_left (volume : Measure ℂ) z₀).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft z₀) F (ball z₀ R),
      show (fun u : ℂ ↦ z₀ + u) ⁻¹' ball z₀ R = ball 0 R by ext u; simp [mem_ball, dist_eq_norm]]
  rw [htrans, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hsym : Measurable Complex.polarCoord.symm :=
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).measurable
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun u ↦ F (z₀ + u))
        (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (((hF.comp (measurable_const.add measurable_id)).indicator measurableSet_ball).comp hsym)
  rw [show _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r • (ball (0 : ℂ) R).indicator (fun u ↦ F (z₀ + u))
        (Complex.polarCoord.symm (r, θ))) =
      (Ioo 0 R).indicator (fun r ↦ ENNReal.ofReal r *
        ∫⁻ θ in Ioc 0 (2 * π), F (z₀ + pcirc r θ)) r := fun r hr ↦ by
    by_cases hrR : r < R
    · rw [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr, hrR⟩)]
      simp_rw [smul_eq_mul]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      have hcongr : ∀ θ : ℝ, (ball (0 : ℂ) R).indicator (fun u ↦ F (z₀ + u))
          (Complex.polarCoord.symm (r, θ)) = F (z₀ + pcirc r θ) := fun θ ↦ by
        have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hrR
        rw [indicator_of_mem hmem, Complex.polarCoord_symm_apply, pcirc, Complex.exp_mul_I]
        simp [mul_add]
      simp_rw [hcongr]
      refine setLIntegral_Ioo_neg_pi_pi_eq_Ioc_two_pi fun θ ↦ ?_
      dsimp [pcirc]
      rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [indicator_of_notMem (fun (h : r ∈ Ioo 0 R) ↦ hrR h.2)]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_).trans lintegral_zero
      have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hrR
      rw [indicator_of_notMem hnot, smul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

/-- **Area mean-value inequality for $f'$ ($L^2$ form)**: if $f$ is holomorphic on $\mathbb{D}$
and $0 < \rho < 1 - \|z_0\|$, then
$\|f'(z_0)\|^2 \le (\pi \rho^2)^{-1} \int_{B(z_0, \rho)} \|f'(w)\|^2 \, dA(w)$. -/
theorem norm_deriv_sq_le_setLIntegral_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1 - ‖z₀‖) :
    ENNReal.ofReal (‖deriv f z₀‖ ^ 2) ≤
      (ENNReal.ofReal (π * ρ ^ 2))⁻¹ *
        ∫⁻ w in ball z₀ ρ, ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
  have hsub : ball z₀ (1 - ‖z₀‖) ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add w z₀,
      show ‖w - z₀‖ < 1 - ‖z₀‖ by simpa [mem_ball, dist_eq_norm] using hw]
  have hg : DifferentiableOn ℂ (deriv f) (ball z₀ (1 - ‖z₀‖)) :=
    (hf.deriv isOpen_ball).mono hsub
  have hcirc : ∀ r ∈ Ioo 0 ρ,
      ENNReal.ofReal (2 * π * r) * ENNReal.ofReal (‖deriv f z₀‖ ^ 2) ≤
        ENNReal.ofReal r *
          ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (‖deriv f (z₀ + pcirc r θ)‖ ^ 2) := by
    intro r hr
    have hcb : closedBall z₀ |r| ⊆ ball z₀ (1 - ‖z₀‖) := by
      rw [abs_of_pos hr.1]; exact closedBall_subset_ball (hr.2.trans hρ1)
    have hdiff_cl : DiffContOnCl ℂ (deriv f) (ball z₀ |r|) :=
      ⟨hg.mono (ball_subset_closedBall.trans hcb),
       hg.continuousOn.mono ((closure_ball_subset_closedBall).trans hcb)⟩
    have havg := hdiff_cl.circleAverage
    rw [Real.circleAverage_def] at havg
    let u : ℝ → ℝ := fun θ ↦ ‖deriv f (circleMap z₀ r θ)‖
    let μ : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u θ
    have hu_cont : Continuous u := continuous_norm.comp
      (hg.continuousOn.comp_continuous (by fun_prop) fun θ ↦ hcb <| by
        rw [mem_closedBall, dist_eq_norm, circleMap]; simp [abs_of_pos hr.1])
    have hu_int : IntervalIntegrable u volume 0 (2 * π) := hu_cont.intervalIntegrable 0 (2 * π)
    have hu2_int : IntervalIntegrable (fun θ ↦ u θ ^ 2) volume 0 (2 * π) :=
      (hu_cont.pow 2).intervalIntegrable 0 (2 * π)
    have hnorm_le : ‖deriv f z₀‖ ≤ μ := by
      rw [← havg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        (inv_nonneg.mpr Real.two_pi_pos.le)
    have hvar : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (u θ - μ) ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have hexp : (fun θ : ℝ ↦ (u θ - μ) ^ 2) =
        fun θ ↦ u θ ^ 2 - 2 * μ * u θ + μ ^ 2 := funext fun θ ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hu2_int.sub (hu_int.const_mul (2 * μ)))
        (continuousOn_const.intervalIntegrable),
      intervalIntegral.integral_sub hu2_int (hu_int.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at hvar
    have hmu_eq : ∫ θ in (0 : ℝ)..(2 * π), u θ = 2 * π * μ := by
      dsimp [μ]; field_simp [Real.two_pi_pos.ne']
    have hsq_le : 2 * π * ‖deriv f z₀‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), u θ ^ 2 := by
      have h1 : ‖deriv f z₀‖ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [hmu_eq] at hvar
      nlinarith [Real.two_pi_pos]
    have hrew_u : ∀ θ, u θ ^ 2 = ‖deriv f (z₀ + pcirc r θ)‖ ^ 2 := fun θ ↦ by
      simp [u, circleMap, pcirc]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hsq_le
    simp_rw [hrew_u] at hsq_le
    have hint_ioc : IntegrableOn (fun θ ↦ ‖deriv f (z₀ + pcirc r θ)‖ ^ 2) (Ioc 0 (2 * π)) :=
      ((hu_cont.pow 2).congr fun θ ↦
        by simp [u, circleMap, pcirc]).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmul := mul_le_mul_of_nonneg_right hsq_le hr.1.le
    rw [← ENNReal.ofReal_mul (mul_nonneg Real.two_pi_pos.le hr.1.le),
      ← ofReal_integral_eq_lintegral_ofReal hint_ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul hr.1.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcb_ρ : closedBall z₀ ρ ⊆ ball z₀ (1 - ‖z₀‖) := closedBall_subset_ball hρ1
  let F : ℂ → ℝ≥0∞ := (ball z₀ ρ).indicator fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2)
  have hF_meas : Measurable F := measurable_open_indicator_of_continuousOn isOpen_ball
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuous_norm.comp_continuousOn
        (hg.continuousOn.mono (ball_subset_closedBall.trans hcb_ρ))).pow 2))
  have harea : (∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (2 * π * r)) = ENNReal.ofReal (π * ρ ^ 2) := by
    have hint : IntegrableOn (fun r : ℝ ↦ 2 * π * r) (Ioo 0 ρ) :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg Real.two_pi_pos.le hr.1.le),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hρ.le,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  have hmain : ENNReal.ofReal (π * ρ ^ 2) * ENNReal.ofReal (‖deriv f z₀‖ ^ 2) ≤
      ∫⁻ w in ball z₀ ρ, ENNReal.ofReal (‖deriv f w‖ ^ 2) :=
    calc ENNReal.ofReal (π * ρ ^ 2) * ENNReal.ofReal (‖deriv f z₀‖ ^ 2)
        = ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (2 * π * r) * ENNReal.ofReal (‖deriv f z₀‖ ^ 2) := by
          rw [← harea, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r *
            ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (‖deriv f (z₀ + pcirc r θ)‖ ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hcirc
      _ = ∫⁻ w in ball z₀ ρ, F w := by
          rw [setLIntegral_ball_eq_polar hF_meas]
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          have hmem : z₀ + pcirc r θ ∈ ball z₀ ρ := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pcirc hr.1.le]; exact hr.2
          simp [F, hmem]
      _ = ∫⁻ w in ball z₀ ρ, ENNReal.ofReal (‖deriv f w‖ ^ 2) :=
          setLIntegral_congr_fun measurableSet_ball fun w hw ↦ indicator_of_mem hw _
  have hpi_ne0 : ENNReal.ofReal (π * ρ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hpi_ne0 ENNReal.ofReal_ne_top, ← mul_assoc,
    ENNReal.mul_inv_cancel hpi_ne0 ENNReal.ofReal_ne_top, one_mul]
  exact hmain

/-- **Whitney-box oscillation energy lower bound**: if $f$ is holomorphic on $\mathbb{D}$ and
$z_1, z_2 \in \mathrm{garnettPolarBox}(r_1, r_2, \theta_1, \theta_2)$ ($0 < r_1 \le r_2 < 1$,
$\theta_1 \le \theta_2$) satisfy $\eta \le |\|f(z_1)\| - \|f(z_2)\||$ with $\eta \ge 0$, then
$\frac{4 \pi (1 - r_2)^3}{125 ((r_2 - r_1) + (\theta_2 - \theta_1))^2} \eta^2 \le
\int_{\widetilde{B}} (1 - \|z\|) \|f'(z)\|^2 \, dA(z)$ on the $1/4$-hyperbolic neighborhood
$\widetilde{B}$ of the box. -/
theorem oscillationEnergy_garnettPolarBox_ge {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ θ₁ θ₂ η : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hθ₁₂ : θ₁ ≤ θ₂) (hη : 0 ≤ η) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ garnettPolarBox r₁ r₂ θ₁ θ₂) (hz₂ : z₂ ∈ garnettPolarBox r₁ r₂ θ₁ θ₂)
    (hosc : η ≤ |‖f z₁‖ - ‖f z₂‖|) :
    ENNReal.ofReal (4 * π * (1 - r₂) ^ 3 / (125 * ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2) * η ^ 2) ≤
      ∫⁻ z in diskHyperbolicNbhd (garnettPolarBox r₁ r₂ θ₁ θ₂) (1 / 4),
        ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
  set B : Set ℂ := garnettPolarBox r₁ r₂ θ₁ θ₂
  set E : ℝ≥0∞ :=
    ∫⁻ z in diskHyperbolicNbhd B (1 / 4), ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)
  rcases eq_or_ne E ⊤ with htop | hfin
  · rw [htop]; exact le_top
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.mpr hr₁₂) (sub_nonneg.mpr hθ₁₂)) with h0 | hlen
  · have h1 : r₂ - r₁ = 0 := by linarith
    have h2 : θ₂ - θ₁ = 0 := by linarith
    simp [h1, h2]
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂
  have hpt : ∀ z ∈ B, ‖deriv f z‖ ^ 2 ≤ 125 / (4 * π * (1 - r₂) ^ 3) * E.toReal :=
    fun z hz ↦ by
      rcases mem_garnettPolarBox_iff.mp hz with ⟨r, ⟨hr1, hr2⟩, θ, _, rfl⟩
      have hr_nn : 0 ≤ r := hr₁.le.trans hr1
      have hz_disc := pcirc_mem_ball hr_nn (hr2.trans_lt hr₂) θ
      have h1z : 1 - r₂ ≤ 1 - ‖pcirc r θ‖ := by rw [norm_pcirc hr_nn]; linarith
      set ρ : ℝ := (1 - r₂) / 5
      have hball_sub : ball (pcirc r θ) ρ ⊆ diskHyperbolicNbhd B (1 / 4) :=
        (ball_subset_ball (by dsimp [ρ]; linarith : ρ ≤ (1 / 5) * (1 - ‖pcirc r θ‖))).trans
          (ball_subset_diskHyperbolicNbhd_of_mem_closure (subset_closure hz) hz_disc
            (by norm_num) (by norm_num))
      have hmv := norm_deriv_sq_le_setLIntegral_ball hf (z₀ := pcirc r θ) (ρ := ρ)
        (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith)
      have hint_le : (∫⁻ w in ball (pcirc r θ) ρ, ENNReal.ofReal (‖deriv f w‖ ^ 2)) ≤
          ENNReal.ofReal (5 / (4 * (1 - r₂))) * E :=
        (setLIntegral_mono' measurableSet_ball fun w hw ↦ by
          have hdist : ‖w - pcirc r θ‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
          have h1w : 4 / 5 * (1 - r₂) ≤ 1 - ‖w‖ := by
            have htri := norm_le_norm_sub_add w (pcirc r θ)
            rw [norm_pcirc hr_nn] at htri; dsimp [ρ] at hdist; linarith
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 1 ≤ 5 / (4 * (1 - r₂)) * (1 - ‖w‖) := by
            rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
          nlinarith [sq_nonneg ‖deriv f w‖]).trans <|
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
            (mul_le_mul_right (lintegral_mono_set hball_sub) _)
      have hcomb : ENNReal.ofReal (‖deriv f (pcirc r θ)‖ ^ 2) ≤
          ENNReal.ofReal (125 / (4 * π * (1 - r₂) ^ 3) * E.toReal) := by
        refine hmv.trans ((mul_le_mul_right hint_le _).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal <| le_of_eq <| by
          dsimp [ρ]; field_simp [pi_ne_zero, h1r₂.ne']; ring
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  set K : ℝ := √(125 / (4 * π * (1 - r₂) ^ 3) * E.toReal)
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hK_bound : ∀ z ∈ B, ‖deriv f z‖ ≤ K := fun z hz ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (deriv f z))]; exact Real.sqrt_le_sqrt (hpt z hz)
  rcases mem_garnettPolarBox_iff.mp hz₁ with ⟨ρ₁, hρ₁, φ₁, hφ₁, rfl⟩
  rcases mem_garnettPolarBox_iff.mp hz₂ with ⟨ρ₂, hρ₂, φ₂, hφ₂, rfl⟩
  have hdiff_rad : ‖f (pcirc ρ₂ φ₁) - f (pcirc ρ₁ φ₁)‖ ≤ (r₂ - r₁) * K := by
    have hint_r : IntervalIntegrable
        (fun r : ℝ ↦ Complex.exp ((φ₁ : ℂ) * Complex.I) * deriv f (pcirc r φ₁)) volume ρ₁ ρ₂ :=
      (continuousOn_const.mul ((hf.deriv isOpen_ball).continuousOn.comp
        (by fun_prop : Continuous fun r : ℝ ↦ pcirc r φ₁).continuousOn fun r hr ↦
          let hrI := uIcc_subset_Icc hρ₁ hρ₂ hr
          pcirc_mem_ball (hr₁.le.trans hrI.1) (hrI.2.trans_lt hr₂) φ₁)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ f (pcirc r φ₁))
      (f' := fun r : ℝ ↦ Complex.exp ((φ₁ : ℂ) * Complex.I) * deriv f (pcirc r φ₁))
      (fun r hr ↦ let hrI := uIcc_subset_Icc hρ₁ hρ₂ hr
        hasDerivAt_f_comp_pcirc_radial hf (hr₁.le.trans hrI.1) (hrI.2.trans_lt hr₂) φ₁) hint_r
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ₁) (b := ρ₂) (C := K)
      (f := fun r : ℝ ↦ Complex.exp ((φ₁ : ℂ) * Complex.I) * deriv f (pcirc r φ₁)) fun r hr ↦ by
      have hrI := uIcc_subset_Icc hρ₁ hρ₂ (uIoc_subset_uIcc hr)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hK_bound _ (mem_garnettPolarBox_iff.mpr ⟨r, hrI, φ₁, hφ₁, rfl⟩)
    have habs : |ρ₂ - ρ₁| ≤ r₂ - r₁ :=
      abs_le.mpr ⟨by linarith [hρ₁.2, hρ₂.1], by linarith [hρ₁.1, hρ₂.2]⟩
    exact hle.trans (by nlinarith)
  have hdiff_ang : ‖f (pcirc ρ₂ φ₂) - f (pcirc ρ₂ φ₁)‖ ≤ (θ₂ - θ₁) * K := by
    have hint_θ : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.I * pcirc ρ₂ θ * deriv f (pcirc ρ₂ θ)) volume φ₁ φ₂ :=
      ((continuousOn_const.mul (by fun_prop : Continuous fun θ : ℝ ↦ pcirc ρ₂ θ).continuousOn).mul
        ((hf.deriv isOpen_ball).continuousOn.comp
          (by fun_prop : Continuous fun θ : ℝ ↦ pcirc ρ₂ θ).continuousOn fun θ _ ↦
            pcirc_mem_ball (hr₁.le.trans hρ₂.1) (hρ₂.2.trans_lt hr₂) θ)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ ↦ f (pcirc ρ₂ θ))
      (f' := fun θ : ℝ ↦ Complex.I * pcirc ρ₂ θ * deriv f (pcirc ρ₂ θ))
      (fun θ _ ↦ hasDerivAt_f_comp_pcirc_angular hf (hr₁.le.trans hρ₂.1) (hρ₂.2.trans_lt hr₂) θ)
      hint_θ
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := φ₁) (b := φ₂) (C := K)
      (f := fun θ : ℝ ↦ Complex.I * pcirc ρ₂ θ * deriv f (pcirc ρ₂ θ)) fun θ hθ ↦ by
      have hθI := uIcc_subset_Icc hφ₁ hφ₂ (uIoc_subset_uIcc hθ)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pcirc (hr₁.le.trans hρ₂.1)]
      have hK' := hK_bound _ (mem_garnettPolarBox_iff.mpr ⟨ρ₂, hρ₂, θ, hθI, rfl⟩)
      nlinarith [hρ₂.2, hr₂, norm_nonneg (deriv f (pcirc ρ₂ θ))]
    have habs : |φ₂ - φ₁| ≤ θ₂ - θ₁ :=
      abs_le.mpr ⟨by linarith [hφ₁.2, hφ₂.1], by linarith [hφ₁.1, hφ₂.2]⟩
    exact hle.trans (by nlinarith)
  have hη_le : η ≤ ((r₂ - r₁) + (θ₂ - θ₁)) * K := by
    have h1 : |‖f (pcirc ρ₁ φ₁)‖ - ‖f (pcirc ρ₂ φ₂)‖| ≤ ‖f (pcirc ρ₂ φ₂) - f (pcirc ρ₁ φ₁)‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    have h2 : ‖f (pcirc ρ₂ φ₂) - f (pcirc ρ₁ φ₁)‖ ≤
        ‖f (pcirc ρ₂ φ₂) - f (pcirc ρ₂ φ₁)‖ + ‖f (pcirc ρ₂ φ₁) - f (pcirc ρ₁ φ₁)‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (f (pcirc ρ₂ φ₂)) (f (pcirc ρ₂ φ₁))
        (f (pcirc ρ₁ φ₁))
    linarith
  have hsq : η ^ 2 ≤ ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2 * (125 / (4 * π * (1 - r₂) ^ 3) * E.toReal) := by
    have h1 := pow_le_pow_left₀ hη hη_le 2; rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  rw [← ENNReal.ofReal_toReal hfin]; refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * π * (1 - r₂) ^ 3)
  have hrhs_eq : 4 * π * (1 - r₂) ^ 3 *
      (((r₂ - r₁) + (θ₂ - θ₁)) ^ 2 * (125 / (4 * π * (1 - r₂) ^ 3) * E.toReal)) =
      E.toReal * (125 * ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2) := by
    field_simp [pi_ne_zero, h1r₂.ne']
  linarith

/-- **Aspect-ratio Whitney-box oscillation energy bound**: if $r_2 - r_1 \le A (1 - r_2)$ and
$\theta_2 - \theta_1 \le A (1 - r_2)$ for $A > 0$, then any oscillation
$\eta \le |\|f(z_1)\| - \|f(z_2)\||$ inside `garnettPolarBox r₁ r₂ θ₁ θ₂` yields energy
$\ge \frac{\pi}{125 A^3} \eta^2 (\theta_2 - \theta_1)$ on its $1/4$-hyperbolic neighborhood. -/
theorem oscillationEnergy_garnettPolarBox_ge_of_aspectRatio {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ θ₁ θ₂ η A : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hθ₁₂ : θ₁ ≤ θ₂) (hη : 0 ≤ η) (hA : 0 < A)
    (hr_ar : r₂ - r₁ ≤ A * (1 - r₂)) (hθ_ar : θ₂ - θ₁ ≤ A * (1 - r₂)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ garnettPolarBox r₁ r₂ θ₁ θ₂) (hz₂ : z₂ ∈ garnettPolarBox r₁ r₂ θ₁ θ₂)
    (hosc : η ≤ |‖f z₁‖ - ‖f z₂‖|) :
    ENNReal.ofReal (π / (125 * A ^ 3) * η ^ 2 * (θ₂ - θ₁)) ≤
      ∫⁻ z in diskHyperbolicNbhd (garnettPolarBox r₁ r₂ θ₁ θ₂) (1 / 4),
        ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (oscillationEnergy_garnettPolarBox_ge hf hr₁ hr₁₂ hr₂ hθ₁₂ hη hz₁ hz₂ hosc)
  rcases eq_or_lt_of_le (sub_nonneg.mpr hθ₁₂) with hθ0 | hθ_pos
  · rw [← hθ0, mul_zero]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (sq_nonneg η)
  have hlen : 0 < (r₂ - r₁) + (θ₂ - θ₁) := by linarith
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂
  have hsq : ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2 ≤ 4 * A ^ 2 * (1 - r₂) ^ 2 := by
    have hsum : (r₂ - r₁) + (θ₂ - θ₁) ≤ 2 * A * (1 - r₂) := by linarith
    have := pow_le_pow_left₀ hlen.le hsum 2; linarith
  have hquot : π / (125 * A ^ 3) * (θ₂ - θ₁) ≤
      4 * π * (1 - r₂) ^ 3 / (125 * ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : π * (θ₂ - θ₁) * (125 * ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2) ≤
        π * (A * (1 - r₂)) * (125 * (4 * A ^ 2 * (1 - r₂) ^ 2)) := by gcongr
    linarith
  calc π / (125 * A ^ 3) * η ^ 2 * (θ₂ - θ₁)
      = (π / (125 * A ^ 3) * (θ₂ - θ₁)) * η ^ 2 := by ring
    _ ≤ (4 * π * (1 - r₂) ^ 3 / (125 * ((r₂ - r₁) + (θ₂ - θ₁)) ^ 2)) * η ^ 2 :=
        mul_le_mul_of_nonneg_right hquot (sq_nonneg η)

end Complex
