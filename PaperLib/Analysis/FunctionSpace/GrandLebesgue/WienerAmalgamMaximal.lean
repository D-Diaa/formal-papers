module

public import PaperLib.Analysis.FunctionSpace.GrandLebesgue.WienerAmalgam
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Maximal Operator on Continuous-Window Wiener Amalgam Spaces

This module establishes the boundedness of the centered Hardy–Littlewood maximal operator
`TauCeti.maximalFunction` on the continuous-window Wiener amalgam spaces $W_Q(L^r, L^q)(E, \mu)$
for $1 < r, q < \infty$, together with the positive-dimension $L^1$ counterexample showing that
`TauCeti.maximalFunction` maps the unit closed-ball indicator out of $L^1(E, \mu)$.

## Main declarations

* `PaperLib.MeasureTheory.exists_eWienerAmalgamNorm_maximalFunction_le`: for a compact window `Q`
  with nonempty interior, an additive Haar measure `μ`, and `1 < r < ⊤`, `1 < q < ⊤`, there exists
  `C > 0` such that `eWienerAmalgamNorm μ Q r q (TauCeti.maximalFunction μ f)` is bounded by
  `ENNReal.ofReal C * eWienerAmalgamNorm μ Q r q f` for every `AEStronglyMeasurable f μ`.
* `PaperLib.MeasureTheory.memLp_one_indicator_closedBall`: membership of
  `(closedBall 0 1).indicator 1` in `L^1(E, μ)`.
* `PaperLib.MeasureTheory.eLpNorm_one_maximalFunction_indicator_closedBall_eq_top`: when
  `[Nontrivial E]` and `μ` is an additive Haar measure, the `L^1` seminorm of
  `TauCeti.maximalFunction μ ((closedBall 0 1).indicator 1)` equals `⊤`.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Applied and Numerical Harmonic Analysis,
  Birkhäuser, 2001, DOI `10.1007/978-1-4612-0003-1`.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* H. G. Feichtinger and F. Weisz, *Wiener amalgams and pointwise summability of Fourier transforms
  and Fourier series*, Math. Proc. Cambridge Philos. Soc. 140(3) (2006), 509–536,
  DOI `10.1017/s0305004106009273`.
* E. Cordero and F. Nicola, *Metaplectic representation on Wiener amalgam spaces and applications
  to the Schrödinger equation*, J. Funct. Anal. 254(2) (2007), 506–534,
  DOI `10.1016/j.jfa.2007.09.015`.
* H. G. Feichtinger, *Wiener Amalgams over Euclidean Spaces and Some of Their Applications*, in
  *Function Spaces*, CRC Press, 2020, 123–138, DOI `10.1201/9781003066804-13`.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section MaximalFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def localMaximalFunction {F : Type*} [ENorm F] (μ : Measure E)
    (f : E → F) (t : E) : ℝ≥0∞ := ⨆ ρ ∈ Ioc (0 : ℝ) 1, ⨍⁻ y in ball t ρ, ‖f y‖ₑ ∂μ

private noncomputable def globalMaximalFunction {F : Type*} [ENorm F] (μ : Measure E)
    (f : E → F) (t : E) : ℝ≥0∞ := ⨆ ρ ∈ Ioi (1 : ℝ), ⨍⁻ y in ball t ρ, ‖f y‖ₑ ∂μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma maximalFunction_le_local_add_global {F : Type*} [ENorm F] (μ : Measure E)
    (f : E → F) (t : E) :
    TauCeti.maximalFunction μ f t ≤ localMaximalFunction μ f t + globalMaximalFunction μ f t :=
  TauCeti.maximalFunction_le fun ρ hρ ↦ by
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · exact le_add_right (le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 1) ↦ ⨍⁻ y in ball t r, ‖f y‖ₑ ∂μ)
        ρ ⟨hρ, hρ1⟩)
    · exact le_add_left (le_iSup₂ (f := fun r (_ : r ∈ Ioi 1) ↦ ⨍⁻ y in ball t r, ‖f y‖ₑ ∂μ)
        ρ hρ1)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma localMaximalFunction_le_maximalFunction_indicator {F : Type*} [ENorm F]
    (μ : Measure E) {R : ℝ} {Q : Set E} (hQR : Q ⊆ closedBall (0 : E) R) (f : E → F)
    {x t : E} (ht : t ∈ windowShift Q x) :
    localMaximalFunction μ f t ≤
      TauCeti.maximalFunction μ ((windowShift (closedBall (0 : E) (R + 1)) x).indicator
        (fun y ↦ ‖f y‖ₑ)) t := by
  refine iSup₂_le fun ρ hρ ↦ ?_
  have hsub : ball t ρ ⊆ windowShift (closedBall (0 : E) (R + 1)) x := fun y hy ↦ by
    rw [mem_windowShift_iff] at ht ⊢; rw [mem_closedBall, dist_zero_right]
    have htx : ‖t - x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hQR ht
    have hyt : ‖y - t‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y - x‖ = ‖(y - t) + (t - x)‖ := by abel_nf
      _ ≤ ‖y - t‖ + ‖t - x‖ := norm_add_le _ _
      _ ≤ ρ + R := add_le_add hyt.le htx
      _ ≤ 1 + R := add_le_add hρ.2 le_rfl
      _ = R + 1 := add_comm 1 R
  have h_eq : ⨍⁻ y in ball t ρ, ‖f y‖ₑ ∂μ =
      ⨍⁻ y in ball t ρ,
        ‖(windowShift (closedBall (0 : E) (R + 1)) x).indicator (fun y ↦ ‖f y‖ₑ) y‖ₑ ∂μ :=
    setLAverage_congr_fun measurableSet_ball fun y hy ↦ by
      simp [indicator_of_mem (hsub hy)]
  rw [h_eq]
  exact TauCeti.setLAverage_le_maximalFunction μ _ t hρ.1

private lemma globalMaximalFunction_le_const_mul_maximalFunction_control {F : Type*}
    [TopologicalSpace F] [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 1 ≤ R) {Q : Set E} (hQR : Q ⊆ closedBall (0 : E) R)
    {r : ℝ≥0∞} (hr : 1 < r) {f : E → F} (hf : AEStronglyMeasurable f μ)
    {x t : E} (ht : t ∈ windowShift Q x) :
    globalMaximalFunction μ f t ≤
      ((μ (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (2 + R)) ^ finrank ℝ E *
        (μ (closedBall (0 : E) 1)) ^ (1 - 1 / r.toReal)) *
        TauCeti.maximalFunction μ (wienerControlFun μ (closedBall (0 : E) 1) r f) x := by
  let Q₀ : Set E := closedBall (0 : E) 1
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_closedBall
  have h_ball1_pos : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ (0 : E) one_pos
  have h_ball1_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h_ctrl_meas := measurable_wienerControlFun hQ₀_meas r hf
  let g : E → F := hf.mk f
  have hg_meas : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have h_holder_z : ∀ z : E, ∫⁻ y in windowShift Q₀ z, ‖g y‖ₑ ∂μ ≤
      (μ Q₀) ^ (1 - 1 / r.toReal) * wienerControlFun μ Q₀ r f z := fun z ↦ by
    rw [wienerControlFun_congr_ae hfg, wienerControlFun_apply]
    have hg_ae : AEStronglyMeasurable g (μ.restrict (windowShift Q₀ z)) :=
      hg_meas.aestronglyMeasurable
    have h_comp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ.restrict (windowShift Q₀ z)) hr.le hg_ae
    rw [eLpNorm_one_eq_lintegral_eNorm hg_ae, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, measure_windowShift, ENNReal.toReal_one, div_one] at h_comp
    exact h_comp.trans (by rw [mul_comm])
  refine iSup₂_le fun ρ (hρ : 1 < ρ) ↦ ?_
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have h_2R_pos : 0 < 2 + R := by positivity
  have h_2R_rho_pos : 0 < (2 + R) * ρ := mul_pos h_2R_pos hρ_pos
  have h_tx : ‖t - x‖ ≤ R := by
    rw [mem_windowShift_iff] at ht; simpa [mem_closedBall, dist_zero_right] using hQR ht
  let S : Set (E × E) := {yz : E × E | yz.1 ∈ ball t ρ ∧ yz.2 ∈ ball yz.1 1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {yz : E × E | yz.1 ∈ ball t ρ} :=
      measurableSet_ball.preimage measurable_fst
    have h2 : MeasurableSet {yz : E × E | dist yz.2 yz.1 < 1} :=
      isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_fst)) continuous_const
        |>.measurableSet
    exact h1.inter h2
  have h_lhs_tonelli : μ (ball (0 : E) 1) * ∫⁻ y in ball t ρ, ‖f y‖ₑ ∂μ =
      ∫⁻ y : E, ∫⁻ z : E, S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z) ∂μ ∂μ := by
    rw [lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy ↦ congrArg eNorm hy))]
    have h_inner_y : ∀ y : E, ∫⁻ z : E, S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z) ∂μ =
        (ball t ρ).indicator (fun w ↦ μ (ball (0 : E) 1) * ‖g w‖ₑ) y := fun y ↦ by
      by_cases hy : y ∈ ball t ρ
      · have hslice : (fun z : E ↦ S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z)) =
            (ball y 1).indicator (fun _ ↦ ‖g y‖ₑ) := by
          ext z
          by_cases hz : z ∈ ball y 1
          · rw [indicator_of_mem (show (y, z) ∈ S from ⟨hy, hz⟩), indicator_of_mem hz]
          · rw [indicator_of_notMem (show (y, z) ∉ S from fun h ↦ hz h.2), indicator_of_notMem hz]
        have h_ball_y : μ (ball y 1) = μ (ball (0 : E) 1) := by
          have hpre : ball (0 : E) 1 = (y + ·) ⁻¹' ball y 1 := by simp
          rw [hpre, measure_preimage_add]
        rw [hslice, lintegral_indicator measurableSet_ball, setLIntegral_const, h_ball_y,
          indicator_of_mem hy, mul_comm]
      · have hslice : (fun z : E ↦ S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z)) = 0 := by
          ext z; exact indicator_of_notMem (show (y, z) ∉ S from fun h ↦ hy h.1) _
        rw [hslice, indicator_of_notMem hy]; exact lintegral_zero
    simp_rw [h_inner_y, lintegral_indicator measurableSet_ball]
    exact (lintegral_const_mul _ hg_meas.eNorm).symm
  have h_rhs_tonelli : ∫⁻ y : E, ∫⁻ z : E, S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z) ∂μ ∂μ ≤
      ∫⁻ z in ball x ((2 + R) * ρ), ∫⁻ y in windowShift Q₀ z, ‖g y‖ₑ ∂μ ∂μ := by
    have h_meas_S : Measurable (Function.uncurry fun y z : E ↦
        S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z)) :=
      (hg_meas.eNorm.comp measurable_fst).indicator hS_meas
    rw [lintegral_lintegral_swap h_meas_S.aemeasurable, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ ball x ((2 + R) * ρ)
    · rw [indicator_of_mem hz, ← lintegral_indicator (measurableSet_windowShift hQ₀_meas z)]
      refine lintegral_mono fun y ↦ ?_
      by_cases hyz : (y, z) ∈ S
      · have hyQ : y ∈ windowShift Q₀ z := by
          rw [mem_windowShift_iff, mem_closedBall, dist_zero_right]
          have hzy : dist z y < 1 := by simpa [S, mem_ball] using hyz.2
          rw [dist_eq_norm, norm_sub_rev] at hzy; exact hzy.le
        rw [indicator_of_mem hyz, indicator_of_mem hyQ]
      · rw [indicator_of_notMem hyz]; exact bot_le
    · rw [indicator_of_notMem hz]
      have h_zero : ∀ y : E, (y, z) ∉ S := fun y ⟨hy_ball, hz_ball⟩ ↦ hz <| by
        rw [mem_ball, dist_eq_norm] at hy_ball hz_ball ⊢
        have hR_le : R ≤ R * ρ := le_mul_of_one_le_right (by positivity) hρ.le
        have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - t‖ + ‖t - x‖ := by
          calc ‖z - x‖ = ‖(z - y) + ((y - t) + (t - x))‖ := by abel_nf
            _ ≤ ‖z - y‖ + ‖(y - t) + (t - x)‖ := norm_add_le _ _
            _ ≤ ‖z - y‖ + (‖y - t‖ + ‖t - x‖) := add_le_add_right (norm_add_le _ _) _
            _ = ‖z - y‖ + ‖y - t‖ + ‖t - x‖ := (add_assoc _ _ _).symm
        linarith
      simp [indicator_of_notMem (h_zero _)]
  have h_int_bound : μ (ball (0 : E) 1) * ∫⁻ y in ball t ρ, ‖f y‖ₑ ∂μ ≤
      (μ Q₀) ^ (1 - 1 / r.toReal) *
        ∫⁻ z in ball x ((2 + R) * ρ), wienerControlFun μ Q₀ r f z ∂μ := by
    calc μ (ball (0 : E) 1) * ∫⁻ y in ball t ρ, ‖f y‖ₑ ∂μ
        = ∫⁻ y : E, ∫⁻ z : E, S.indicator (fun p ↦ ‖g p.1‖ₑ) (y, z) ∂μ ∂μ := h_lhs_tonelli
      _ ≤ ∫⁻ z in ball x ((2 + R) * ρ), ∫⁻ y in windowShift Q₀ z, ‖g y‖ₑ ∂μ ∂μ := h_rhs_tonelli
      _ ≤ ∫⁻ z in ball x ((2 + R) * ρ), (μ Q₀) ^ (1 - 1 / r.toReal) *
            wienerControlFun μ Q₀ r f z ∂μ :=
          setLIntegral_mono' measurableSet_ball fun z _ ↦ h_holder_z z
      _ = (μ Q₀) ^ (1 - 1 / r.toReal) *
            ∫⁻ z in ball x ((2 + R) * ρ), wienerControlFun μ Q₀ r f z ∂μ := by
          rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
          have h_ind_eq : (fun z ↦ (ball x ((2 + R) * ρ)).indicator
              (fun w ↦ (μ Q₀) ^ (1 - 1 / r.toReal) * wienerControlFun μ Q₀ r f w) z) =
              fun z ↦ (μ Q₀) ^ (1 - 1 / r.toReal) *
                (ball x ((2 + R) * ρ)).indicator (wienerControlFun μ Q₀ r f) z := by
            ext z; by_cases hz : z ∈ ball x ((2 + R) * ρ) <;> simp [hz]
          rw [h_ind_eq, lintegral_const_mul _ (h_ctrl_meas.indicator measurableSet_ball)]
  have h_ball_x_bound : ∫⁻ z in ball x ((2 + R) * ρ), wienerControlFun μ Q₀ r f z ∂μ ≤
      ((ENNReal.ofReal (2 + R)) ^ finrank ℝ E * μ (ball t ρ)) *
        TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x := by
    have h_meas_ratio : μ (ball x ((2 + R) * ρ)) =
        (ENNReal.ofReal (2 + R)) ^ finrank ℝ E * μ (ball t ρ) := by
      rw [Measure.addHaar_ball_of_pos μ x h_2R_rho_pos, Measure.addHaar_ball_of_pos μ t hρ_pos,
        mul_pow, ENNReal.ofReal_mul (pow_nonneg h_2R_pos.le _),
        ENNReal.ofReal_pow h_2R_pos.le, mul_assoc]
    simpa [eNorm_eq_self, h_meas_ratio] using
      TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (μ := μ)
        (f := wienerControlFun μ Q₀ r f) (x := x) (r := (2 + R) * ρ) h_2R_rho_pos
        measure_ball_lt_top.ne
  have h_ball_t_pos : 0 < μ (ball t ρ) := measure_ball_pos μ t hρ_pos
  have h_ball_t_top : μ (ball t ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have h_cancel : μ (ball (0 : E) 1) * (μ (ball (0 : E) 1))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel h_ball1_pos.ne' h_ball1_top
  have h_prod_bound : (μ (ball (0 : E) 1) * μ (ball t ρ)) * (⨍⁻ y in ball t ρ, ‖f y‖ₑ ∂μ) ≤
      (μ (ball (0 : E) 1) * μ (ball t ρ)) *
        (((μ (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (2 + R)) ^ finrank ℝ E *
          (μ Q₀) ^ (1 - 1 / r.toReal)) *
          TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) := by
    calc (μ (ball (0 : E) 1) * μ (ball t ρ)) * (⨍⁻ y in ball t ρ, ‖f y‖ₑ ∂μ)
        = μ (ball (0 : E) 1) * ∫⁻ y in ball t ρ, ‖f y‖ₑ ∂μ := by
          rw [mul_assoc, measure_mul_setLAverage _ h_ball_t_top]
      _ ≤ (μ Q₀) ^ (1 - 1 / r.toReal) *
            ∫⁻ z in ball x ((2 + R) * ρ), wienerControlFun μ Q₀ r f z ∂μ := h_int_bound
      _ ≤ (μ Q₀) ^ (1 - 1 / r.toReal) *
            (((ENNReal.ofReal (2 + R)) ^ finrank ℝ E * μ (ball t ρ)) *
              TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) :=
          mul_le_mul_right h_ball_x_bound _
      _ = (μ (ball (0 : E) 1) * μ (ball t ρ)) *
            (((μ (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (2 + R)) ^ finrank ℝ E *
              (μ Q₀) ^ (1 - 1 / r.toReal)) *
              TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) := by
          have h_left : (μ Q₀) ^ (1 - 1 / r.toReal) *
                (((ENNReal.ofReal (2 + R)) ^ finrank ℝ E * μ (ball t ρ)) *
                  TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) =
              1 * (μ (ball t ρ) * ((ENNReal.ofReal (2 + R)) ^ finrank ℝ E *
                (μ Q₀) ^ (1 - 1 / r.toReal) *
                TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x)) := by ring
          rw [h_left, ← h_cancel]; ring
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero h_ball1_pos.ne' h_ball_t_pos.ne')
    (ENNReal.mul_ne_top h_ball1_top h_ball_t_top)).mp h_prod_bound

/-- **Boundedness of the centered Hardy–Littlewood maximal operator on $W_Q(L^r, L^q)$**
(`\label{thm:gl-wiener-maximal}`): for a compact window `Q` with nonempty interior, an additive Haar
measure `μ`, exponents `1 < r < ⊤` and `1 < q < ⊤`, there exists `C > 0` such that
`eWienerAmalgamNorm μ Q r q (TauCeti.maximalFunction μ f)` is bounded by
`ENNReal.ofReal C * eWienerAmalgamNorm μ Q r q f` for every `AEStronglyMeasurable f μ`. -/
theorem exists_eWienerAmalgamNorm_maximalFunction_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] [PseudoMetrizableSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Set E} (hQc : IsCompact Q) (hQi : (interior Q).Nonempty) {r q : ℝ≥0∞}
    (hr : 1 < r) (hr_top : r ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eWienerAmalgamNorm μ Q r q (TauCeti.maximalFunction μ f) ≤
        ENNReal.ofReal C * eWienerAmalgamNorm μ Q r q f := by
  obtain ⟨R₀, hQR₀⟩ := hQc.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  have hQR : Q ⊆ closedBall (0 : E) R :=
    hQR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
  let Qstar : Set E := closedBall (0 : E) (R + 1)
  let Q₀ : Set E := closedBall (0 : E) 1
  have hQ_meas : MeasurableSet Q := hQc.isClosed.measurableSet
  have hQstar_cpt : IsCompact Qstar := isCompact_closedBall (0 : E) (R + 1)
  have hQ₀_cpt : IsCompact Q₀ := isCompact_closedBall (0 : E) 1
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_eWienerAmalgamNorm_le_of_isCompact (F := F) (μ := μ)
    hQstar_cpt hQ_meas hQi hr.le hq.le
  obtain ⟨N₀, _, hN₀⟩ := exists_eWienerAmalgamNorm_le_of_isCompact (F := F) (μ := μ)
    hQ₀_cpt hQ_meas hQi hr.le hq.le
  let C_loc_r : ℝ≥0∞ := (ENNReal.ofReal (2 * r.toReal * 2 ^ (r.toReal - 1) / (r.toReal - 1)) *
    4 ^ finrank ℝ E) ^ (1 / r.toReal)
  let C_glob_q : ℝ≥0∞ := (ENNReal.ofReal (2 * q.toReal * 2 ^ (q.toReal - 1) / (q.toReal - 1)) *
    4 ^ finrank ℝ E) ^ (1 / q.toReal)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1 : 1 < r.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).2 hr
  have h_ball1_pos : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ (0 : E) one_pos
  have h_Q_pos : 0 < μ Q := Measure.measure_pos_of_nonempty_interior μ hQi
  let c_geom : ℝ≥0∞ := (μ (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (2 + R)) ^ finrank ℝ E *
    (μ Q₀) ^ (1 - 1 / r.toReal)
  let c_glob : ℝ≥0∞ := c_geom * (μ Q) ^ (1 / r.toReal)
  let C_total : ℝ≥0∞ := C_loc_r * (N₁ : ℝ≥0∞) + c_glob * C_glob_q * (N₀ : ℝ≥0∞)
  have hC_loc_pos : 0 < C_loc_r := by
    have h_sub : 0 < r.toReal - 1 := sub_pos.mpr hr1
    refine ENNReal.rpow_pos ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (by norm_num)))
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos (by positivity) h_sub)).ne'
      (pow_ne_zero _ (by norm_num))
  have h_C_loc_top : C_loc_r < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num)))
  have h_C_glob_q_top : C_glob_q < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num)))
  have h_c_geom_top : c_geom < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr h_ball1_pos)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
      (ENNReal.rpow_lt_top_of_nonneg
        (sub_nonneg.mpr (div_le_one_of_le₀ hr1.le (zero_lt_one.trans hr1).le))
        measure_closedBall_lt_top.ne)
  have hC_total_pos : 0 < C_total :=
    lt_of_lt_of_le (ENNReal.mul_pos hC_loc_pos.ne' (Nat.cast_ne_zero.mpr hN₁_pos.ne')) le_self_add
  have hC_total_top : C_total < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top h_C_loc_top (ENNReal.natCast_ne_top N₁).lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top h_c_geom_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hQc.measure_lt_top.ne)) h_C_glob_q_top)
        (ENNReal.natCast_ne_top N₀).lt_top⟩
  refine ⟨C_total.toReal, ENNReal.toReal_pos hC_total_pos.ne' hC_total_top.ne, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hC_total_top.ne]
  have h_M_meas := TauCeti.measurable_maximalFunction μ f
  have h_ctrl_split : ∀ x : E, wienerControlFun μ Q r (TauCeti.maximalFunction μ f) x ≤
      C_loc_r * wienerControlFun μ Qstar r f x +
        c_glob * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x := fun x ↦ by
    let g_loc : E → ℝ≥0∞ := (windowShift Qstar x).indicator (fun y ↦ ‖f y‖ₑ)
    let φ₁ : E → ℝ≥0∞ := fun _ ↦ c_geom * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x
    have h_ae_pt : ∀ᵐ t ∂μ.restrict (windowShift Q x),
        ‖TauCeti.maximalFunction μ f t‖ₑ ≤ ‖TauCeti.maximalFunction μ g_loc t‖ₑ + ‖φ₁ t‖ₑ :=
      (ae_restrict_iff' (measurableSet_windowShift hQ_meas x)).mpr (.of_forall fun t ht ↦ by
        simpa only [eNorm_eq_self] using (maximalFunction_le_local_add_global μ f t).trans
          (add_le_add (localMaximalFunction_le_maximalFunction_indicator μ hQR f ht)
            (globalMaximalFunction_le_const_mul_maximalFunction_control μ hR hQR hr hf ht)))
    have h_sum_eLp : eLpNorm (TauCeti.maximalFunction μ f) r (μ.restrict (windowShift Q x)) ≤
        eLpNorm (TauCeti.maximalFunction μ g_loc) r (μ.restrict (windowShift Q x)) +
          eLpNorm φ₁ r (μ.restrict (windowShift Q x)) :=
      (eLpNorm_mono_eNorm_ae h_M_meas.aestronglyMeasurable.restrict
        (h_ae_pt.mono fun t ht ↦ by simpa using ht)).trans (eLpNorm_add_le hr.le)
    have h_loc_term :
        eLpNorm (TauCeti.maximalFunction μ g_loc) r (μ.restrict (windowShift Q x)) ≤
          C_loc_r * wienerControlFun μ Qstar r f x := by
      have hg_loc_meas : AEMeasurable (fun y ↦ ‖g_loc y‖ₑ) μ :=
        (hf.eNorm.indicator (measurableSet_windowShift hQstar_cpt.isClosed.measurableSet x)).eNorm
      calc eLpNorm (TauCeti.maximalFunction μ g_loc) r (μ.restrict (windowShift Q x))
          ≤ eLpNorm (TauCeti.maximalFunction μ g_loc) r μ :=
            eLpNorm_restrict_le _ r μ (windowShift Q x)
        _ ≤ C_loc_r * eLpNorm g_loc r μ := by
            simpa only [TauCeti.maximalFunctionConst_def] using
              TauCeti.eLpNorm_maximalFunction_le μ hg_loc_meas hr hr_top
        _ = C_loc_r * wienerControlFun μ Qstar r f x := by
            congr 1
            have h1 : eLpNorm g_loc r μ = eLpNorm (fun y ↦ ‖f y‖ₑ) r
                (μ.restrict (windowShift Qstar x)) :=
              eLpNorm_indicator_eq_eLpNorm_restrict
                (measurableSet_windowShift hQstar_cpt.isClosed.measurableSet x).nullMeasurableSet
            rw [h1, eLpNorm_eNorm f hf.restrict]; rfl
    have h_glob_term : eLpNorm φ₁ r (μ.restrict (windowShift Q x)) =
        c_glob * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x := by
      have hν : μ.restrict (windowShift Q x) ≠ 0 := by simp [Measure.restrict_eq_zero, h_Q_pos.ne']
      rw [eLpNorm_const _ hr_pos.ne' hν, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        measure_windowShift]
      dsimp only [φ₁, c_glob]
      rw [eNorm_eq_self]
      ring
    calc wienerControlFun μ Q r (TauCeti.maximalFunction μ f) x
        ≤ eLpNorm (TauCeti.maximalFunction μ g_loc) r (μ.restrict (windowShift Q x)) +
            eLpNorm φ₁ r (μ.restrict (windowShift Q x)) := h_sum_eLp
      _ ≤ C_loc_r * wienerControlFun μ Qstar r f x +
            c_glob * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x := by
          rw [h_glob_term]; exact add_le_add_left h_loc_term _
  have h_meas_M_ctrl := measurable_wienerControlFun (μ_loc := μ) hQ_meas r
    h_M_meas.aestronglyMeasurable
  have h_meas_loc_ctrl := measurable_wienerControlFun hQstar_cpt.isClosed.measurableSet r hf
  have h_meas_Q₀_ctrl := measurable_wienerControlFun hQ₀_cpt.isClosed.measurableSet r hf
  have h_meas_MQ₀ := TauCeti.measurable_maximalFunction μ (wienerControlFun μ Q₀ r f)
  calc eWienerAmalgamNorm μ Q r q (TauCeti.maximalFunction μ f)
      ≤ eLpNorm (fun x ↦ C_loc_r * wienerControlFun μ Qstar r f x +
          c_glob * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) q μ :=
        eLpNorm_mono_eNorm h_meas_M_ctrl.aestronglyMeasurable fun x ↦ by simpa using h_ctrl_split x
    _ ≤ eLpNorm (fun x ↦ C_loc_r * wienerControlFun μ Qstar r f x) q μ +
          eLpNorm (fun x ↦ c_glob * TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f) x) q μ :=
        eLpNorm_add_le hq.le
    _ = C_loc_r * eWienerAmalgamNorm μ Qstar r q f +
          c_glob * eLpNorm (TauCeti.maximalFunction μ (wienerControlFun μ Q₀ r f)) q μ := by
        rw [eLpNorm_const_mul_ennreal h_meas_loc_ctrl.aestronglyMeasurable,
          eLpNorm_const_mul_ennreal h_meas_MQ₀.aestronglyMeasurable]; rfl
    _ ≤ C_loc_r * ((N₁ : ℝ≥0∞) * eWienerAmalgamNorm μ Q r q f) +
          c_glob * (C_glob_q * eWienerAmalgamNorm μ Q₀ r q f) := by
        refine add_le_add (mul_le_mul_right (hN₁ f hf) C_loc_r) (mul_le_mul_right ?_ c_glob)
        have hM_glob :=
          TauCeti.eLpNorm_maximalFunction_le μ (h_meas_Q₀_ctrl.eNorm.aemeasurable) hq hq_top
        rw [TauCeti.maximalFunctionConst_def] at hM_glob
        exact hM_glob
    _ ≤ C_loc_r * ((N₁ : ℝ≥0∞) * eWienerAmalgamNorm μ Q r q f) +
          c_glob * (C_glob_q * ((N₀ : ℝ≥0∞) * eWienerAmalgamNorm μ Q r q f)) := by
        gcongr
        exact hN₀ f hf
    _ = C_total * eWienerAmalgamNorm μ Q r q f := by
        dsimp only [C_total]; ring

/-- Membership of `(Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ))` in $L^1(E, \mu)$. -/
theorem memLp_one_indicator_closedBall (μ : Measure E) [μ.IsAddHaarMeasure] :
    MemLp ((Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ))) 1 μ :=
  memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet 1
    (Or.inr measure_closedBall_lt_top.ne)

/-- **Unboundedness of `TauCeti.maximalFunction` on $L^1(E, \mu)$ in positive dimension**
(`\label{thm:gl-wiener-maximal}`): when `[Nontrivial E]` and `μ` is an additive Haar measure,
the $L^1$ norm of `TauCeti.maximalFunction μ ((closedBall 0 1).indicator 1)` is `⊤`. -/
theorem eLpNorm_one_maximalFunction_indicator_closedBall_eq_top [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    eLpNorm (TauCeti.maximalFunction μ
      ((Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)))) 1 μ = ⊤ := by
  let f₀ : E → ℝ := (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ))
  rw [eLpNorm_one_eq_lintegral_eNorm (TauCeti.measurable_maximalFunction μ f₀).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  let A : ℕ → Set E := fun k ↦ ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ ball (0 : E) ((2 : ℝ) ^ k)
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_left.mpr fun x hxi hxj ↦
        hxj.2 (ball_subset_ball (pow_le_pow_right₀ (by norm_num) hlt) hxi.1)
    · exact disjoint_left.mpr fun x hxi hxj ↦
        hxi.2 (ball_subset_ball (pow_le_pow_right₀ (by norm_num) hgt) hxj.1)
  have h_ball1_pos : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ (0 : E) one_pos
  have h_ball1_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h_cb1_pos : 0 < μ (closedBall (0 : E) 1) := measure_closedBall_pos μ (0 : E) one_pos
  have h_annulus_meas : ∀ k : ℕ,
      μ (A k) = ((2 ^ finrank ℝ E) ^ (k + 1) - (2 ^ finrank ℝ E) ^ k : ℝ≥0∞) *
        μ (ball (0 : E) 1) := fun k ↦ by
    have hsub : ball (0 : E) ((2 : ℝ) ^ k) ⊆ ball (0 : E) ((2 : ℝ) ^ (k + 1)) :=
      ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
    have h_ball_pow : ∀ m : ℕ, μ (ball (0 : E) ((2 : ℝ) ^ m)) =
        (2 ^ finrank ℝ E : ℝ≥0∞) ^ m * μ (ball (0 : E) 1) := fun m ↦ by
      rw [Measure.addHaar_ball_of_pos μ 0 (by positivity), ← pow_mul, mul_comm m (finrank ℝ E),
        pow_mul, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      h_ball_pow (k + 1), h_ball_pow k, ENNReal.sub_mul (fun _ _ ↦ h_ball1_top)]
  have h_pt_bound : ∀ k : ℕ, ∀ x ∈ A k,
      μ (closedBall (0 : E) 1) /
        (ENNReal.ofReal ((2 ^ (k + 1) + 2 : ℝ) ^ finrank ℝ E) * μ (ball (0 : E) 1)) ≤
        TauCeti.maximalFunction μ f₀ x := fun k x hx ↦ by
    let r_k : ℝ := (2 : ℝ) ^ (k + 1) + 2
    have h_cb_sub : closedBall (0 : E) 1 ⊆ ball x r_k := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm]
      have hx_norm : ‖x‖ < (2 : ℝ) ^ (k + 1) := by simpa [mem_ball, dist_zero_right] using hx.1
      have hy_norm : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ < 1 + (2 : ℝ) ^ (k + 1) := add_lt_add_of_le_of_lt hy_norm hx_norm
        _ < r_k := by dsimp [r_k]; linarith
    have h_lint : μ (closedBall (0 : E) 1) ≤ ∫⁻ y in ball x r_k, ‖f₀ y‖ₑ ∂μ := by
      have h_cb_eq : μ (closedBall (0 : E) 1) = ∫⁻ y in closedBall (0 : E) 1, ‖f₀ y‖ₑ ∂μ := by
        have h_one : ∀ y ∈ closedBall (0 : E) 1, ‖f₀ y‖ₑ = (1 : ℝ≥0∞) := fun y hy ↦ by
          simp [f₀, indicator_of_mem hy]
        rw [setLIntegral_congr_fun measurableSet_closedBall h_one, setLIntegral_const, one_mul]
      exact h_cb_eq.trans_le (lintegral_mono_set h_cb_sub)
    have h_r_pos : 0 < r_k := by positivity
    have h_avg := ENNReal.div_le_div_right h_lint (μ (ball x r_k))
    rw [← setLAverage_eq, Measure.addHaar_ball_of_pos μ x h_r_pos] at h_avg
    exact h_avg.trans (TauCeti.setLAverage_le_maximalFunction μ f₀ x h_r_pos)
  let c₀ : ℝ≥0∞ := (1 / (4 : ℝ≥0∞) ^ finrank ℝ E) * μ (closedBall (0 : E) 1)
  have hc₀_pos : 0 < c₀ := by
    refine ENNReal.mul_pos (ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top ?_)).ne' h_cb1_pos.ne'
    exact ENNReal.ofNat_ne_top
  have h_annulus_lower :
      ∀ k : ℕ, c₀ / 2 ≤ ∫⁻ x in A k, TauCeti.maximalFunction μ f₀ x ∂μ := fun k ↦ by
    have h_r_le : (2 ^ (k + 1) + 2 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (k + 1) + 2 = 2 * (2 : ℝ) ^ k + 2 := by ring
        _ ≤ 4 * (2 : ℝ) ^ k := by linarith
    have h_pow_le : ENNReal.ofReal ((2 ^ (k + 1) + 2 : ℝ) ^ finrank ℝ E) ≤
        (4 : ℝ≥0∞) ^ finrank ℝ E * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k := by
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h_r_le _)).trans_eq ?_
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ← pow_mul, mul_comm k (finrank ℝ E), pow_mul, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have h_int_A : (μ (closedBall (0 : E) 1) /
          ((4 : ℝ≥0∞) ^ finrank ℝ E * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k * μ (ball (0 : E) 1))) *
          μ (A k) ≤ ∫⁻ x in A k, TauCeti.maximalFunction μ f₀ x ∂μ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (hA_meas k) fun x hx ↦ ?_
      have h_denom : ENNReal.ofReal ((2 ^ (k + 1) + 2 : ℝ) ^ finrank ℝ E) * μ (ball (0 : E) 1) ≤
          (4 : ℝ≥0∞) ^ finrank ℝ E * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k * μ (ball (0 : E) 1) :=
        mul_le_mul_left h_pow_le _
      exact (ENNReal.div_le_div_left h_denom _).trans (h_pt_bound k x hx)
    refine le_trans ?_ h_int_A
    rw [h_annulus_meas k]
    have h_sub_ge : ((2 ^ finrank ℝ E : ℝ≥0∞) ^ k : ℝ≥0∞) ≤
        ((2 ^ finrank ℝ E) ^ (k + 1) - (2 ^ finrank ℝ E) ^ k : ℝ≥0∞) := by
      have h2d : (2 : ℝ≥0∞) ≤ 2 ^ finrank ℝ E := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) Module.finrank_pos
      refine ENNReal.le_sub_of_add_le_left
        (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) ?_
      calc (2 ^ finrank ℝ E : ℝ≥0∞) ^ k + (2 ^ finrank ℝ E) ^ k
          = 2 * (2 ^ finrank ℝ E) ^ k := (two_mul _).symm
        _ ≤ 2 ^ finrank ℝ E * (2 ^ finrank ℝ E) ^ k := mul_le_mul_left h2d _
        _ = (2 ^ finrank ℝ E) ^ (k + 1) := (pow_succ' _ _).symm
    have h_eq : (μ (closedBall (0 : E) 1) /
          ((4 : ℝ≥0∞) ^ finrank ℝ E * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k * μ (ball (0 : E) 1))) *
          ((2 ^ finrank ℝ E : ℝ≥0∞) ^ k * μ (ball (0 : E) 1)) = c₀ := by
      have h_k_cancel : ((2 ^ finrank ℝ E : ℝ≥0∞) ^ k)⁻¹ * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k = 1 :=
        ENNReal.inv_mul_cancel (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
          (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num)))
      have h_mu_cancel : (μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1) = 1 :=
        ENNReal.inv_mul_cancel h_ball1_pos.ne' h_ball1_top
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (mul_ne_zero
        (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))))
        (Or.inl (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
          (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))))),
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
          (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      calc (((4 : ℝ≥0∞) ^ finrank ℝ E)⁻¹ * ((2 ^ finrank ℝ E : ℝ≥0∞) ^ k)⁻¹ *
              (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1)) *
            ((2 ^ finrank ℝ E : ℝ≥0∞) ^ k * μ (ball (0 : E) 1))
          = ((4 : ℝ≥0∞) ^ finrank ℝ E)⁻¹ * μ (closedBall (0 : E) 1) *
              ((((2 ^ finrank ℝ E : ℝ≥0∞) ^ k)⁻¹ * (2 ^ finrank ℝ E : ℝ≥0∞) ^ k) *
                ((μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1))) := by ring
        _ = c₀ := by rw [h_k_cancel, h_mu_cancel]; simp [c₀]
    have h_div : c₀ / 2 ≤ c₀ := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num))
    exact h_div.trans (h_eq.symm.trans_le (mul_le_mul_right (mul_le_mul_left h_sub_ge _) _))
  have h_sum_le : ∑' k : ℕ, ∫⁻ x in A k, TauCeti.maximalFunction μ f₀ x ∂μ ≤
      ∫⁻ x, TauCeti.maximalFunction μ f₀ x ∂μ := by
    rw [← lintegral_iUnion hA_meas hA_disj]; exact setLIntegral_le_lintegral _ _
  have h_tsum_top : ∑' k : ℕ, ∫⁻ x in A k, TauCeti.maximalFunction μ f₀ x ∂μ = ⊤ :=
    top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.div_pos hc₀_pos.ne' (by norm_num)).ne').symm.trans_le
      (tsum_le_tsum h_annulus_lower)
  exact top_unique (h_tsum_top.symm.le.trans h_sum_le)

end MaximalFunction

end PaperLib.MeasureTheory
